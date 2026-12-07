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
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# Inductive-Invariant Memory Bridges, Accessors & Init/Rd32 WPs (`IndInv/Proofs/Common.lean`)

Provides:
- `IndInvCtxState` ↔ `Spec.IndInvCtx` bijection (`indInvCtxMem_eq_At`), `region`/`bytesMem`
  conversions, and `@[c0_load]`/`@[c0_store]` accessors for all `IndInvCtx` fields.
- Shared pure lemmas (`rd32LE_of_le`, `iiPairsFlat_length`, `iiPairsFlat_append`, `eq_iiPairsFlat`,
  `pair_pref_step`).
- FrameCalc V2 WP proofs `ii_rd32_wp` and `ii_init_wp` (`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

/-! ## 1. Byte-Level & `IndInvCtxState` ↔ `Spec.IndInvCtx` Bridges -/

private theorem array64_eq_bytes_ii (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesOf (t := i64) xs) := by
  have hb8 : i64.bytes = 8 := by decide
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact (array_eq_bytesOf (t := i64) a xs (hb8 ▸ hfit) hm).symm
  · intro hm
    rw [← hm, array64_eq_array]
    exact array_bytes (t := i64) a xs (hb8 ▸ hfit)

private theorem array32_eq_bytes_ii (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

private theorem toInt_i64_ii (x : BitVec 64) :
    ((toBits i64 x).setWidth (8 * i64.bytes)).toInt = x.toInt := rfl

private theorem toInt_i32_ii (x : BitVec 32) :
    ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := rfl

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
  rw [array64_eq_bytes_ii ixPtr ix.u64s (by simp),
    array32_eq_bytes_ii (ixPtr + 16#64) ix.u32s (by simp)]
  rw [← bytesMem_eq_bytes ixPtr _ (by omega), ← bytesMem_eq_bytes (ixPtr + 16#64) _ (by omega)]
  rw [h16, ← bytesMem_append]
  rw [bytesMem_eq_bytes ixPtr _ (by simp [hl1, hl2])]
  have hby : bytesOf (t := i64) ix.u64s ++ bytesOf (t := i32) ix.u32s =
      (toIndInvCtx ix).toBytes := by
    simp only [IndInvCtxState.u64s, IndInvCtxState.u32s, bytesOf, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, toInt_i64_ii, toInt_i32_ii, hb8, hb4,
      Spec.IndInvCtx.toBytes, toIndInvCtx, List.append_assoc]
  rw [hby]
  rfl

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

/-! ## 2. `@[c0_load]` / `@[c0_store]` Accessors for `IndInvCtxState` -/

section IndInvCtxAccessors
variable {ixPtr : BitVec 64} {ix : IndInvCtxState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_ii_u64 (i : Nat) (hi : i < 2) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i64 (ixPtr + off) =
      some (ix.u64s[i]'(by rw [indInvCtxState_u64s_len]; exact hi)) := by
  unfold indInvCtxMem at hm; rw [sep_assoc] at hm
  exact hoff ▸ loadVal_array64 (by rw [indInvCtxState_u64s_len]; exact hi) hm

private theorem load_ii_u32 (i : Nat) (hi : i < 6) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (16 + 4 * i)) (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + off) =
      some (ix.u32s[i]'(by rw [indInvCtxState_u32s_len]; exact hi)) := by
  have hb4 : i32.bytes = 4 := by decide
  unfold indInvCtxMem at hm
  rw [sep_comm (array64 ixPtr ix.u64s), sep_assoc] at hm
  have hL := loadVal_array (t := i32) (by decide)
    (by rw [indInvCtxState_u32s_len]; exact hi) hm
  rw [hb4, ptr_add_ofNat_assoc, ← hoff] at hL
  exact hL

@[c0_load] public theorem load_ii_gate0 (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i64 ixPtr = some ix.gate0 := by
  have h := load_ii_u64 0 (by decide) 0 rfl hm
  rwa [show ixPtr + 0 = ixPtr from BitVec.add_zero ixPtr] at h
@[c0_load] public theorem load_ii_gate0_off0 (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i64 (ixPtr + 0) = some ix.gate0 := load_ii_u64 0 (by decide) 0 rfl hm
@[c0_load] public theorem load_ii_out0 (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i64 (ixPtr + 8) = some ix.out0 := load_ii_u64 1 (by decide) 8 rfl hm
@[c0_load] public theorem load_ii_prop (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + 16) = some ix.prop := load_ii_u32 0 (by decide) 16 rfl hm
@[c0_load] public theorem load_ii_n_clauses (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + 20) = some ix.n_clauses := load_ii_u32 1 (by decide) 20 rfl hm
@[c0_load] public theorem load_ii_n_lits (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + 24) = some ix.n_lits := load_ii_u32 2 (by decide) 24 rfl hm
@[c0_load] public theorem load_ii_n_pi (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + 28) = some ix.n_pi := load_ii_u32 3 (by decide) 28 rfl hm
@[c0_load] public theorem load_ii_n_gates (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + 32) = some ix.n_gates := load_ii_u32 4 (by decide) 32 rfl hm
@[c0_load] public theorem load_ii_n_out (hm : (indInvCtxMem ixPtr ix ⋆ R) m) :
    loadVal m i32 (ixPtr + 36) = some ix.n_out := load_ii_u32 5 (by decide) 36 rfl hm

end IndInvCtxAccessors

/-! ## 3. Shared Pure List & `rd32LE` Helpers -/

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
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_self (by simp; omega)]
  · have ⟨h1, h2⟩ := hPref k (by omega)
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h1]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h2]

/-! ## 4. `ii_rd32_wp` -/

private theorem bv32_le_bytes_eq_nat (b0 b1 b2 b3 : UInt8) :
    (BitVec.setWidth 32 b0.toBitVec |||
      BitVec.setWidth 32 b1.toBitVec <<< (8 : Nat) |||
      BitVec.setWidth 32 b2.toBitVec <<< (16 : Nat) |||
      BitVec.setWidth 32 b3.toBitVec <<< (24 : Nat)) =
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec := by
  rfl

/-- FrameCalc V2 WP soundness for `ii_rd32`. -/
public theorem ii_rd32_wp (Γ : Env) :
    ∀ xs m Q X, iiRd32Spec xs m Q X → Func.wp Γ ii_rd32_body xs m Q X := by
  rintro ⟨bPtr, pos, ⟨⟩⟩ m Q X ⟨bs, R, hPos4, hFit, hm, hQ⟩
  have hLenFit : bs.length ≤ 2 ^ 64 := by omega
  rw [bytesMem_eq_bytes bPtr bs hLenFit] at hm
  have h0 : pos.toNat < bs.length := by omega
  have h1 : (pos + 1#64).toNat = pos.toNat + 1 := by
    have := pos.isLt; c0_bv_omega [hPos4, hFit]
  have h2 : (pos + 2#64).toNat = pos.toNat + 2 := by
    have := pos.isLt; c0_bv_omega [hPos4, hFit]
  have h3 : (pos + 3#64).toNat = pos.toNat + 3 := by
    have := pos.isLt; c0_bv_omega [hPos4, hFit]
  have h1lt : (pos + 1#64).toNat < bs.length := by omega
  have h2lt : (pos + 2#64).toNat < bs.length := by omega
  have h3lt : (pos + 3#64).toNat < bs.length := by omega
  have hb0 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop pos.toNat bs))) =
      (bs[pos.toNat]'h0).toBitVec := FC.ofInt_ofBytes_take1 bs pos.toNat h0
  have hb1 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop (pos + 1#64).toNat bs))) =
      (bs[pos.toNat + 1]'(by omega)).toBitVec := by
    rw [FC.ofInt_ofBytes_take1 bs _ h1lt]; simp [h1]
  have hb2 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop (pos + 2#64).toNat bs))) =
      (bs[pos.toNat + 2]'(by omega)).toBitVec := by
    rw [FC.ofInt_ofBytes_take1 bs _ h2lt]; simp [h2]
  have hb3 : BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop (pos + 3#64).toNat bs))) =
      (bs[pos.toNat + 3]'(by omega)).toBitVec := by
    rw [FC.ofInt_ofBytes_take1 bs _ h3lt]; simp [h3]
  sym =>
    fsteps
    ftactic =>
      rename_i ld0 ld1 ld2 ld3
      dsimp only [ld0, ld1, ld2, ld3]
      rw [hb0, hb1, hb2, hb3, bv32_le_bytes_eq_nat, ← rd32Val_eq_of_le hPos4]
      exact hQ

/-! ## 5. `ii_init_wp` -/

private theorem bv64_pad_eq (wp : BitVec 64) :
    ((8#64 - (wp &&& 7#64)) &&& 7#64).toNat = (8 - wp.toNat % 8) % 8 := by
  have hmod : (wp &&& 7#64).toNat = wp.toNat % 8 := by
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl]
    have := Nat.and_two_pow_sub_one_eq_mod wp.toNat 3
    simpa using this
  have hsub : (8#64 - (wp &&& 7#64)).toNat = 8 - wp.toNat % 8 := by
    rw [BitVec.toNat_sub, hmod, show (8#64 : BitVec 64).toNat = 8 from rfl]
    omega
  rw [BitVec.toNat_and, hsub, show (7#64 : BitVec 64).toNat = 7 from rfl]
  have := Nat.and_two_pow_sub_one_eq_mod (8 - wp.toNat % 8) 3
  simpa using this

private theorem iiPad64_le8 (wp : BitVec 64) : iiPad64 wp ≤ 8 := by
  unfold iiPad64; split <;> omega

private theorem iiPad64_mod8 (wp : BitVec 64) (hFit : wp.toNat + iiPad64 wp < 2 ^ 64) :
    (wp + BitVec.ofNat 64 (iiPad64 wp)).toNat % 8 = 0 := by
  have hLe : iiPad64 wp < 2 ^ 64 := by have := iiPad64_le8 wp; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLe, Nat.mod_eq_of_lt hFit]
  unfold iiPad64; split
  · next h0 => subst h0; decide
  · omega

private theorem iiPad64_nz (wp : BitVec 64) (hFit : wp.toNat + iiPad64 wp < 2 ^ 64) :
    wp + BitVec.ofNat 64 (iiPad64 wp) ≠ 0#64 := by
  intro h0
  have hLe : iiPad64 wp < 2 ^ 64 := by have := iiPad64_le8 wp; omega
  have h := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLe, Nat.mod_eq_of_lt hFit] at h
  change wp.toNat + iiPad64 wp = 0 at h
  unfold iiPad64 at h
  split at h
  · omega
  · next hne =>
    have hwp : wp.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    omega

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
    apply BitVec.eq_of_toNat_eq
    rw [hPad, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := iiPad64_le8 workPtr; omega)]
  rw [hPadEq]
  have hPadLe : iiPad64 workPtr ≤ workBs.length := by omega
  rw [bytesMem_split workPtr workBs hPadLe] at hm
  have hDropLen : (workBs.drop (iiPad64 workPtr)).length = workCap.toNat - iiPad64 workPtr := by
    rw [List.length_drop, hWorkLen]
  have hm1 : (bytesMem (workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
      (workBs.drop (iiPad64 workPtr)) ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆ R)) m := by
    framecalc using hm
  rcases sep_iff.mp hm1 with ⟨mW, mRest, hun, hd, hW, hRest⟩
  have hRegAll : region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
      (workCap.toNat - iiPad64 workPtr) mW :=
    bytesMem_to_region_len hDropLen (by omega) hW
  have hSplit : region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
        (workCap.toNat - iiPad64 workPtr) =
      region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr)) wcCtxBytesNat ⋆
      region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr) + BitVec.ofNat 64 wcCtxBytesNat)
        (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) := by
    have h := region_split (a := workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
      (n1 := wcCtxBytesNat) (n2 := workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) (by omega)
    rwa [show wcCtxBytesNat + (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) =
      workCap.toNat - iiPad64 workPtr from by omega] at h
  rw [hSplit] at hRegAll
  have hJoin := sep_iff.mpr ⟨mW, mRest, hun, hd, hRegAll, hRest⟩
  have hmReg : (region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr)) wcCtxBytesNat ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
        region (workPtr + BitVec.ofNat 64 (iiPad64 workPtr) + BitVec.ofNat 64 wcCtxBytesNat)
          (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) ⋆ R)) m := by
    framecalc using hJoin
  obtain ⟨s0, hm0⟩ := region_to_wcCtxMem_frame hmReg
  rw [wcCtxMem_eq_At] at hm0
  exact ⟨s0, by framecalc using hm0⟩

private theorem ii_init_post {aigPtr aigLen invPtr invLen workPtr workCap padBv : BitVec 64}
    {workBs : List UInt8} {R : Mem 64 → Prop} {s0 : WcCtxState} {m' : Mem 64}
    {Q : Post [i64]}
    (hPadN : padBv.toNat = iiPad64 workPtr)
    (hAigNw : aigPtr.toNat + aigLen.toNat < 2 ^ 64)
    (hInvNw : invPtr.toNat + invLen.toNat < 2 ^ 64)
    (hWkNw : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hCap : padBv.toNat + wcCtxBytesNat ≤ workCap.toNat)
    (hQ : ∀ (ret : BitVec 64) m',
      (ret = 0#64 →
        ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
          (bytesMem workPtr workBs' ⋆ R) m') →
      (ret ≠ 0#64 →
        let pad := iiPad64 workPtr
        pad + wcCtxBytesNat ≤ workCap.toNat ∧
        ret = workPtr + BitVec.ofNat 64 pad ∧
        ret.toNat % 8 = 0 ∧
        aigPtr.toNat + aigLen.toNat < 2 ^ 64 ∧
        invPtr.toNat + invLen.toNat < 2 ^ 64 ∧
        workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
        ∃ s : WcCtxState,
          s.aig_ptr = aigPtr ∧ s.aig_len = aigLen ∧ s.aig_pos = 0#64 ∧
          s.wit_ptr = invPtr ∧ s.wit_len = invLen ∧ s.wit_pos = 0#64 ∧
          s.work_ptr = ret ∧ s.work_cap = BitVec.ofNat 64 (workCap.toNat - pad) ∧
          (bytesMem workPtr (workBs.take pad) ⋆ wcCtxMem ret s ⋆
            region (ret + BitVec.ofNat 64 wcCtxBytesNat)
              (workCap.toNat - pad - wcCtxBytesNat) ⋆ R) m') →
      Q (ret, ()) m')
    (hm' : (Eq (((((((((toWcCtx s0).set_aig_ptr aigPtr).set_aig_len aigLen).set_aig_pos
          0#64).set_wit_ptr invPtr).set_wit_len invLen).set_wit_pos
            0#64).set_work_ptr (workPtr + padBv)).set_work_cap (workCap - padBv) |>.At
          (workPtr + padBv)) ⋆
        (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
          region (workPtr + padBv + BitVec.ofNat 64 wcCtxBytesNat)
            (workCap.toNat - iiPad64 workPtr - wcCtxBytesNat) ⋆ R)) m') :
    Q (workPtr + padBv, ()) m' := by
  have hPadEq : padBv = BitVec.ofNat 64 (iiPad64 workPtr) := by
    apply BitVec.eq_of_toNat_eq
    rw [hPadN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := iiPad64_le8 workPtr; omega)]
  have hRetNz : workPtr + padBv ≠ 0#64 := hPadEq ▸ iiPad64_nz workPtr (by omega)
  refine hQ (workPtr + padBv) m' (fun h => absurd h hRetNz) (fun _ => ?_)
  let s1 : WcCtxState := {
    s0 with
    aig_ptr := aigPtr, aig_len := aigLen, aig_pos := 0#64
    wit_ptr := invPtr, wit_len := invLen, wit_pos := 0#64
    work_ptr := workPtr + padBv, work_cap := workCap - padBv
  }
  have hWcap : workCap - padBv = BitVec.ofNat 64 (workCap.toNat - iiPad64 workPtr) := by
    apply BitVec.eq_of_toNat_eq
    have hLe : padBv ≤ workCap := by rw [BitVec.le_def]; omega
    rw [BitVec.toNat_sub_of_le hLe, hPadN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := workCap.isLt; omega)]
  refine ⟨by omega, congrArg (workPtr + ·) hPadEq,
    hPadEq ▸ iiPad64_mod8 workPtr (by omega),
    hAigNw, hInvNw, hWkNw, s1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hWcap, ?_⟩
  rw [wcCtxMem_eq_At]
  have hEq : toWcCtx s1 =
      ((((((((toWcCtx s0).set_aig_ptr aigPtr).set_aig_len aigLen).set_aig_pos
        0#64).set_wit_ptr invPtr).set_wit_len invLen).set_wit_pos
          0#64).set_work_ptr (workPtr + padBv)).set_work_cap (workCap - padBv) := rfl
  rw [hEq]
  framecalc using hm'

/-- FrameCalc V2 WP soundness for `ii_init`. -/
public theorem ii_init_wp (Γ : Env) :
    ∀ xs m Q X, iiInitSpec xs m Q X → Func.wp Γ ii_init_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨workBs, R, hWorkLen, hm, hQ⟩
  have hFinish0 : ∀ m', (bytesMem workPtr workBs ⋆ R) m' → Q (0#64, ()) m' := by
    intro m' hm'
    exact hQ 0#64 m' (fun _ => ⟨workBs, hWorkLen, hm'⟩) (fun h => absurd rfl h)
  sym =>
    fsteps_nogrp
    all_goals
      try (ftactic => exact hFinish0 m hm)
    tactic =>
      have hAigNw : aigPtr.toNat + aigLen.toNat < 2 ^ 64 := by
        have h : ¬(aigPtr.toNat + aigLen.toNat) % 2 ^ 64 < aigPtr.toNat := ‹_›
        have := aigPtr.isLt; have := aigLen.isLt; omega
      have hInvNw : invPtr.toNat + invLen.toNat < 2 ^ 64 := by
        have h : ¬(invPtr.toNat + invLen.toNat) % 2 ^ 64 < invPtr.toNat := ‹_›
        have := invPtr.isLt; have := invLen.isLt; omega
      have hWkNw : workPtr.toNat + workCap.toNat < 2 ^ 64 := by
        have h : ¬(workPtr.toNat + workCap.toNat) % 2 ^ 64 < workPtr.toNat := ‹_›
        have := workPtr.isLt; have := workCap.isLt; omega
      sym =>
        fsteps
        all_goals
          try (ftactic => exact hFinish0 m hm)
        · tactic =>
            have hW0 : workPtr = 0#64 := ‹_›
            have hPadN : (8#64 : BitVec 64).toNat = iiPad64 workPtr := by rw [hW0]; rfl
            have hCap : (8#64 : BitVec 64).toNat + wcCtxBytesNat ≤ workCap.toNat := by
              have hNlt : ¬ workCap.toNat < (8#64 + 168#64 : BitVec 64).toNat := ‹_›
              change ¬ workCap.toNat < 176 at hNlt
              change 8 + 168 ≤ workCap.toNat; omega
            obtain ⟨s0, hm0⟩ := ii_init_split_mem hWorkLen hPadN hWkNw hCap hm
            clear hm
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ii_init_post hPadN hAigNw hInvNw hWkNw hCap hQ (by framecalc)
        · tactic =>
            have hWnz : workPtr ≠ 0#64 := ‹_›
            have hPadN : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat = iiPad64 workPtr := by
              unfold iiPad64; simp only [hWnz, ↓reduceIte]; exact bv64_pad_eq workPtr
            have hCap : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat + wcCtxBytesNat ≤
                workCap.toNat := by
              have hNlt : ¬ workCap.toNat <
                  (((8#64 - (workPtr &&& 7#64)) &&& 7#64) + 168#64).toNat := ‹_›
              have hP8 : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat ≤ 8 := by
                rw [hPadN]; exact iiPad64_le8 workPtr
              have hAdd : (((8#64 - (workPtr &&& 7#64)) &&& 7#64) + 168#64).toNat =
                  ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat + 168 := by
                rw [BitVec.toNat_add, show (168#64 : BitVec 64).toNat = 168 from rfl]; omega
              change ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat + 168 ≤ workCap.toNat; omega
            obtain ⟨s0, hm0⟩ := ii_init_split_mem hWorkLen hPadN hWkNw hCap hm
            clear hm
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ii_init_post hPadN hAigNw hInvNw hWkNw hCap hQ (by framecalc)

end LeanQbe.T.Examples.Cec.IndInv.Proofs
