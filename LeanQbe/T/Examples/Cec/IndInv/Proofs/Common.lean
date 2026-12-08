/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Core
public import LeanQbe.T.Examples.Cec.IndInv.Spec.HdrRecord
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# Inductive-Invariant Memory Bridges & Init/Rd32 WPs (`IndInv/Proofs/Common.lean`)

Provides:
- `IndInvCtxState` ↔ `Spec.IndInvCtx` bijection (`indInvCtxMem_eq_At`) and `region`/`bytesMem`
  conversions.
- Shared pure lemmas (`rd32LE_of_le`, `iiPairsFlat_length`, `iiPairsFlat_append`, `eq_iiPairsFlat`,
  `pair_pref_step`).
- FrameCalc V2 WP proofs `ii_rd32_wp` and `ii_init_wp` (`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

/-! ## 1. Byte-Level & `IndInvCtxState` ↔ `Spec.IndInvCtx` Bridges -/

@[expose] public def toIndInvCtx (ix : IndInvCtxState) : Spec.IndInvCtx :=
  { gate0 := ix.gate0, out0 := ix.out0, prop := ix.prop, n_clauses := ix.n_clauses
  , n_lits := ix.n_lits, n_pi := ix.n_pi, n_gates := ix.n_gates, n_out := ix.n_out }

@[expose] public def ofIndInvCtx (r : Spec.IndInvCtx) : IndInvCtxState :=
  { gate0 := r.gate0, out0 := r.out0, prop := r.prop, n_clauses := r.n_clauses
  , n_lits := r.n_lits, n_pi := r.n_pi, n_gates := r.n_gates, n_out := r.n_out }

@[simp] public theorem ofIndInvCtx_toIndInvCtx (ix : IndInvCtxState) :
    ofIndInvCtx (toIndInvCtx ix) = ix := by
  cases ix; rfl
@[simp] public theorem toIndInvCtx_ofIndInvCtx (r : Spec.IndInvCtx) :
    toIndInvCtx (ofIndInvCtx r) = r := by
  cases r; rfl
@[simp] public theorem indInvCtxState_u64s_len (ix : IndInvCtxState) : ix.u64s.length = 2 := rfl
@[simp] public theorem indInvCtxState_u32s_len (ix : IndInvCtxState) : ix.u32s.length = 6 := rfl
@[simp] public theorem toIndInvCtx_toBytes_len (ix : IndInvCtxState) :
    (toIndInvCtx ix).toBytes.length = indInvCtxBytesNat :=
  Spec.IndInvCtx.toBytes_length (toIndInvCtx ix)

public theorem indInvCtxMem_eq_At (ixPtr : BitVec 64) (ix : IndInvCtxState) :
    indInvCtxMem ixPtr ix = Eq ((toIndInvCtx ix).At ixPtr) := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) ix.u64s).length = 16 := by
    rw [bytesOf_length, hb8, indInvCtxState_u64s_len]
  have hl2 : (bytesOf (t := i32) ix.u32s).length = 24 := by
    rw [bytesOf_length, hb4, indInvCtxState_u32s_len]
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (bytesOf (t := i64) ix.u64s).length := by
    rw [hl1]
  unfold indInvCtxMem
  rw [FC.RegionBytes.array64_eq_bytes ixPtr ix.u64s (by simp),
    FC.RegionBytes.array_i32_eq_bytes (ixPtr + 16#64) ix.u32s (by simp)]
  rw [← bytesMem_eq_bytes ixPtr _ (by omega), ← bytesMem_eq_bytes (ixPtr + 16#64) _ (by omega)]
  rw [h16, ← bytesMem_append, bytesMem_eq_bytes ixPtr _ (by simp [hl1, hl2])]
  have hby : bytesOf (t := i64) ix.u64s ++ bytesOf (t := i32) ix.u32s =
      (toIndInvCtx ix).toBytes := by
    simp only [IndInvCtxState.u64s, IndInvCtxState.u32s, bytesOf, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, FC.RegionBytes.toInt_i64_setWidth,
      FC.RegionBytes.toInt_i32_setWidth, hb8, hb4, Spec.IndInvCtx.toBytes, toIndInvCtx,
      List.append_assoc]
  rw [hby]; rfl

public theorem region_to_indInvCtxMem_frame {ixPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ixPtr indInvCtxBytesNat ⋆ R) m) :
    ∃ ix : IndInvCtxState, (indInvCtxMem ixPtr ix ⋆ R) m := by
  obtain ⟨r, hr⟩ := Spec.IndInvCtx.of_region_frame hm
  refine ⟨ofIndInvCtx r, ?_⟩
  rwa [indInvCtxMem_eq_At, toIndInvCtx_ofIndInvCtx]

public theorem indInvCtxMem_to_bytesMem_frame {ixPtr : BitVec 64} {ix : IndInvCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = indInvCtxBytesNat ∧ (bytesMem ixPtr bs ⋆ R) m := by
  refine ⟨(toIndInvCtx ix).toBytes, toIndInvCtx_toBytes_len ix, ?_⟩
  rw [indInvCtxMem_eq_At] at hm
  exact sep_mono (fun _ h => bytes_to_bytesMem (by simp [indInvCtxBytesNat]) h) hm

/-! ## 2. Shared Pure List & `rd32LE` Helpers -/

public theorem rd32LE_of_le {bs : List UInt8} {pos : Nat} (h : pos + 4 ≤ bs.length) :
    rd32LE bs pos = some (rd32Val bs pos, pos + 4) := by
  unfold rd32Val rd32LE
  simp only [h, ↓reduceDIte]

public theorem rd32Val_eq_of_le {bs : List UInt8} {pos : Nat} (h : pos + 4 ≤ bs.length) :
    rd32Val bs pos =
      (bs[pos]'(by omega)).toUInt32 |||
      ((bs[pos + 1]'(by omega)).toUInt32 <<< 8) |||
      ((bs[pos + 2]'(by omega)).toUInt32 <<< 16) |||
      ((bs[pos + 3]'(by omega)).toUInt32 <<< 24) := by
  unfold rd32Val rd32LE
  simp only [h, ↓reduceDIte]

public theorem iiPairsFlat_cons (p : UInt32 × UInt32) (ps : List (UInt32 × UInt32)) :
    iiPairsFlat (p :: ps) = p.1.toBitVec :: p.2.toBitVec :: iiPairsFlat ps := by
  rcases p with ⟨a, b⟩; simp [iiPairsFlat]

public theorem iiPairsFlat_length (ps : List (UInt32 × UInt32)) :
    (iiPairsFlat ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [iiPairsFlat_cons]; simp [ih]; omega

public theorem iiPairsFlat_append (xs ys : List (UInt32 × UInt32)) :
    iiPairsFlat (xs ++ ys) = iiPairsFlat xs ++ iiPairsFlat ys := by
  simp only [iiPairsFlat, List.flatMap_append]

public theorem eq_iiPairsFlat {ps : List (UInt32 × UInt32)} :
    ∀ {xs : List (BitVec 32)}, xs.length = 2 * ps.length →
      (∀ k (hk : k < ps.length),
        xs[2 * k]? = some (ps[k].1.toBitVec) ∧ xs[2 * k + 1]? = some (ps[k].2.toBitVec)) →
      xs = iiPairsFlat ps := by
  induction ps with
  | nil => intro xs hLen _; simpa [iiPairsFlat] using hLen
  | cons p ps ih =>
    intro xs hLen hPref
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hLen
    · simp at hLen; omega
    · rw [iiPairsFlat_cons]
      have ⟨h0, h1⟩ := hPref 0 (by simp)
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, List.getElem_cons_zero] at h0 h1
      rw [h0, h1]
      congr 2
      refine ih (by simp at hLen; omega) (fun k hk => ?_)
      have ⟨e0, e1⟩ := hPref (k + 1) (by simp; omega)
      simp only [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        List.getElem?_cons_succ, List.getElem_cons_succ] at e0 e1
      exact ⟨e0, e1⟩

public theorem pair_pref_step {α : Type} {xs : List α} {f g : Nat → α} {j : Nat}
    (hj : 2 * j + 1 < xs.length)
    (hPref : ∀ k < j, xs[2 * k]? = some (f k) ∧ xs[2 * k + 1]? = some (g k)) :
    ∀ k < j + 1, ((xs.set (2 * j) (f j)).set (2 * j + 1) (g j))[2 * k]? = some (f k) ∧
      ((xs.set (2 * j) (f j)).set (2 * j + 1) (g j))[2 * k + 1]? = some (g k) := by
  c0_grind

/-! ## 3. `ii_rd32_wp` -/

/-- FrameCalc V2 WP soundness for `ii_rd32`. -/
public theorem ii_rd32_wp (Γ : Env) :
    ∀ xs m Q X, iiRd32Spec xs m Q X → Func.wp Γ ii_rd32_body xs m Q X := by
  rintro ⟨bPtr, pos, ⟨⟩⟩ m Q X ⟨bs, R, hPos4, hFit, hm, hQ⟩
  rw [bytesMem_eq_bytes bPtr bs (by omega)] at hm
  have hb (k : Nat) (hk : k < 4) :
      BitVec.ofInt 8 (Int.ofBytes ((bs.drop (pos + BitVec.ofNat 64 k).toNat).take 1)) =
        BitVec.ofNat 8 (bs[pos.toNat + k]'(by omega)).toNat := by
    have hpk : (pos + BitVec.ofNat 64 k).toNat = pos.toNat + k := by wnf_omega
    simpa only [hpk] using ofInt8_ofBytes_take1 bs (pos.toNat + k) (by omega)
  sym =>
    fsteps
    ftactic =>
      rename_i ld0 ld1 ld2 ld3
      dsimp only [ld0, ld1, ld2, ld3]
      rw [ofInt8_ofBytes_take1 bs pos.toNat (by omega),
        hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), u32OfBytesLE_pack]
      have hEq : BitVec.ofNat 32 (u32OfBytesLE (bs[pos.toNat]'(by omega))
            (bs[pos.toNat + 1]'(by omega)) (bs[pos.toNat + 2]'(by omega))
            (bs[pos.toNat + 3]'(by omega))) =
          (rd32Val bs pos.toNat).toBitVec := by
        rw [rd32Val_eq_of_le hPos4, ← u32OfBytesLE_pack]; c0_bv_pack
      rwa [hEq]

/-! ## 4. `ii_init_wp` -/

private theorem bv64_pad_eq (wp : BitVec 64) :
    ((8#64 - (wp &&& 7#64)) &&& 7#64).toNat = (8 - wp.toNat % 8) % 8 := by
  c0_bv_pack

private theorem iiPad64_le8 (wp : BitVec 64) : iiPad64 wp ≤ 8 := by
  unfold iiPad64; split <;> omega

private theorem iiPad64_mod8 (wp : BitVec 64) (_hFit : wp.toNat + iiPad64 wp < 2 ^ 64) :
    (wp + BitVec.ofNat 64 (iiPad64 wp)).toNat % 8 = 0 := by
  have := iiPad64_le8 wp
  unfold iiPad64 at *; split <;> c0_grind

private theorem iiPad64_nz (wp : BitVec 64) (_hFit : wp.toNat + iiPad64 wp < 2 ^ 64) :
    wp + BitVec.ofNat 64 (iiPad64 wp) ≠ 0#64 := by
  have := iiPad64_le8 wp
  unfold iiPad64 at *; split <;> c0_grind

private theorem ii_init_split_mem {workPtr workCap padBv : BitVec 64}
    {workBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hWorkLen : workBs.length = workCap.toNat)
    (hPad : padBv.toNat = iiPad64 workPtr)
    (_hWkNw : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hCap : padBv.toNat + wcCtxBytesNat ≤ workCap.toNat)
    (hm : (bytesMem workPtr workBs ⋆ R) m) :
    ∃ s0 : WcCtxState,
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
        Eq ((toWcCtx s0).At (workPtr + padBv)) ⋆
        region (workPtr + padBv + BitVec.ofNat 64 wcCtxBytesNat)
          (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) ⋆ R) m := by
  have hPadEq : padBv = BitVec.ofNat 64 (iiPad64 workPtr) := by
    have := iiPad64_le8 workPtr; c0_grind
  rw [hPadEq]
  rw [bytesMem_split workPtr workBs (by omega : iiPad64 workPtr ≤ workBs.length)] at hm
  have hm1 : (bytesMem (workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
      (workBs.drop (iiPad64 workPtr)) ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm1 with ⟨mW, mRest, hun, hd, hW, hRest⟩
  have hRegAll : region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
      (workCap.toNat - iiPad64 workPtr) mW :=
    bytesMem_to_region_len (by simp [hWorkLen]) (by omega) hW
  have hSplit := region_split (a := workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
    (n1 := wcCtxBytesNat) (n2 := workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) (by omega)
  rw [show wcCtxBytesNat + (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) =
    workCap.toNat - iiPad64 workPtr from by omega] at hSplit
  rw [hSplit] at hRegAll
  have hJoin := sep_iff.mpr ⟨mW, mRest, hun, hd, hRegAll, hRest⟩
  have hmReg : (region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr)) wcCtxBytesNat ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
        region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr) + BitVec.ofNat 64 wcCtxBytesNat)
          (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) ⋆ R)) m := by framecalc using hJoin
  obtain ⟨s0, hm0⟩ := region_to_wcCtxMem_frame hmReg
  rw [wcCtxMem_eq_At] at hm0
  exact ⟨s0, by framecalc using hm0⟩

/-- FrameCalc V2 WP soundness for `ii_init`. -/
public theorem ii_init_wp (Γ : Env) :
    ∀ xs m Q X, iiInitSpec xs m Q X → Func.wp Γ ii_init_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨workBs, R, hWorkLen, hm, hQ⟩
  have hFinish0 : ∀ m', (bytesMem workPtr workBs ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (fun _ => ⟨workBs, hWorkLen, hm'⟩) (fun h => absurd rfl h)
  have hPost : ∀ {padBv : BitVec 64} {s0 : WcCtxState} {m' : Mem 64},
      padBv.toNat = iiPad64 workPtr →
      aigPtr.toNat + aigLen.toNat < 2 ^ 64 →
      invPtr.toNat + invLen.toNat < 2 ^ 64 →
      workPtr.toNat + workCap.toNat < 2 ^ 64 →
      padBv.toNat + wcCtxBytesNat ≤ workCap.toNat →
      (Eq (((((((((toWcCtx s0).set_aig_ptr aigPtr).set_aig_len aigLen).set_aig_pos
            0#64).set_wit_ptr invPtr).set_wit_len invLen).set_wit_pos
              0#64).set_work_ptr (workPtr + padBv)).set_work_cap (workCap - padBv) |>.At
            (workPtr + padBv)) ⋆
          (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
            region (workPtr + padBv + BitVec.ofNat 64 wcCtxBytesNat)
              (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) ⋆ R)) m' →
      Q (workPtr + padBv, ()) m' := by
    intro padBv s0 m' hPadN hAigNw hInvNw hWkNw hCap hm'
    have hPadEq : padBv = BitVec.ofNat 64 (iiPad64 workPtr) := by
      have := iiPad64_le8 workPtr; c0_grind
    have hRetNz : workPtr + padBv ≠ 0#64 := hPadEq ▸ iiPad64_nz workPtr (by omega)
    refine hQ (workPtr + padBv) m' (fun h => absurd h hRetNz) (fun _ => ?_)
    let s1 : WcCtxState := {
      s0 with
      aig_ptr := aigPtr, aig_len := aigLen, aig_pos := 0#64
      wit_ptr := invPtr, wit_len := invLen, wit_pos := 0#64
      work_ptr := workPtr + padBv, work_cap := workCap - padBv
    }
    have hWcap : workCap - padBv = BitVec.ofNat 64 (workCap.toNat - iiPad64 workPtr) := by
      c0_grind
    refine ⟨by omega, congrArg (workPtr + ·) hPadEq, hPadEq ▸ iiPad64_mod8 workPtr (by omega),
      hAigNw, hInvNw, hWkNw, s1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hWcap, ?_⟩
    rw [wcCtxMem_eq_At]
    exact (by framecalc using hm')
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact hFinish0 m hm)
    tactic =>
      have hAigNw : aigPtr.toNat + aigLen.toNat < 2 ^ 64 := by c0_grind
      have hInvNw : invPtr.toNat + invLen.toNat < 2 ^ 64 := by c0_grind
      have hWkNw : workPtr.toNat + workCap.toNat < 2 ^ 64 := by c0_grind
      sym =>
        fsteps
        all_goals try (ftactic => exact hFinish0 m hm)
        · tactic =>
            have hPadN : (8#64 : BitVec 64).toNat = iiPad64 workPtr := by
              have hW0 : workPtr = 0#64 := ‹_›; rw [hW0]; rfl
            have hCap : (8#64 : BitVec 64).toNat + wcCtxBytesNat ≤ workCap.toNat := by
              c0_grind [wcCtxBytesNat]
            obtain ⟨s0, hm0⟩ := ii_init_split_mem hWorkLen hPadN hWkNw hCap hm
            clear hm
            sym =>
              fsteps_nogrp
              ftactic => exact hPost hPadN hAigNw hInvNw hWkNw hCap (by framecalc)
        · tactic =>
            have hPadN : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat = iiPad64 workPtr := by
              have hWnz : workPtr ≠ 0#64 := ‹_›
              unfold iiPad64; simp only [hWnz, ↓reduceIte]; exact bv64_pad_eq workPtr
            have hCap : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat + wcCtxBytesNat ≤
                workCap.toNat := by
              have := iiPad64_le8 workPtr; c0_grind [wcCtxBytesNat]
            obtain ⟨s0, hm0⟩ := ii_init_split_mem hWorkLen hPadN hWkNw hCap hm
            clear hm
            sym =>
              fsteps_nogrp
              ftactic => exact hPost hPadN hAigNw hInvNw hWkNw hCap (by framecalc)

end LeanQbe.T.Examples.Cec.IndInv.Proofs
