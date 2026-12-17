/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Positive Concrete Non-Vacuity Witness & Allocator Bridge (`SingleFile/UnivTcInferCoreWpWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Round-3 `[R2-P2-1]` witness and real-spec bridge:

1. **`u64VecAlloc_grow_ok_of_c0MheapReallocSpec`**: proves directly from literal
   `lkTcU64VecAllocSpec` (`c0MheapMallocSpec` / `c0MheapReallocSpec`) that the byte-capacity
   `capB`-parameterized `u64VecAlloc_grow_ok` contract (`[R2-P0-2]`) is satisfied verbatim by the
   verified C0 multi-heap allocator!
2. **`nv_tcLowerDeepInferFramed_concrete`**: unconditional (`0`-hypothesis) concrete witness
   jointly inhabiting `TcInferLowerExt`, `TcInferCicMeta`, `TcEnvProjMeta`, and all `8` fields of
   `TcLowerDeepInferFramed` where:
   - `"lk_ctor_get"` is backed by **literal `lkCtorGetSpec`** over real in-memory object field
     cells (`nvConstP + 8#64 ↦ nvNameP`, `nvConstP + 16#64 ↦ 1#64`) guarded by `CtorGetValid`;
   - `"lk_dec"` performs a **real `H.erase`** on an `rc = 1#32` leaf object `nvTempP = 0x3300#64`
     (`nvH1 ↦ nvH1.erase nvTempP = nvH0`), guarded by exact `LkWorklistDropOomSafe`;
   - `"lk_tc_u64_vec_alloc"` performs a **real non-null byte-copying grow** from `nvVec1 = 0x4000`
     (`cap = 1, capB = 16`) to `nvVec2 = 0x4020` (`cap = 3, newCapB = 32`), preserving `[nvConstP]`,
     followed by `u64VecMem_getElem_cell` read-back and `lk_tc_u64_vec_free`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpWitness leaked arch imports: {arch.toList}"

/-! ## 1. Literal `c0MheapReallocSpec` / `lkTcU64VecAllocSpec` Bridge (`[R2-P0-2]`, `[R2-P2-1]`) -/

private theorem bv_mul8_eq_ofNat {x : BitVec 64} (hx : x.toNat * 8 < 2 ^ 64) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt hx]

private theorem bv_shl3_toNat {x : BitVec 64} (hx : x.toNat ≤ 0x01000000) :
    (x <<< (3 : Nat)).toNat = x.toNat * 8 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide,
    Nat.mod_eq_of_lt (by omega)]

private theorem u64VecMem_to_bytes {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {m : Mem 64} (hc : cap ≠ 0#64)
    (hv : u64VecMem data sz cap capB ptrs m) :
    ∃ bs : List UInt8, bs.length = capB ∧
      bs.take (sz.toNat * 8) = bytesOf (t := i64) ptrs ∧ bytes data bs m := by
  simp only [u64VecMem, hc, ↓reduceIte] at hv
  rcases hv with ⟨_, _, hlen, hszLe, _, _, _, hcapAc, hfit, hsep⟩
  have hsz8 : sz.toNat * 8 ≤ capB := by omega
  have hfitP : 8 * ptrs.length ≤ 2 ^ 64 := by omega
  have hmul : data + sz * 8#64 = data + BitVec.ofNat 64 (sz.toNat * 8) := by
    rw [bv_mul8_eq_ofNat (by omega)]
  rw [array64_eq_bytes data ptrs hfitP, hmul] at hsep
  obtain ⟨m1, m2, hu, hd, h1, ⟨tail, htailLen, h2⟩⟩ := sep_iff.mp hsep
  have hprefLen : (bytesOf (t := i64) ptrs).length = sz.toNat * 8 := by
    rw [bytesOf_length]; change 8 * ptrs.length = sz.toNat * 8; omega
  refine ⟨bytesOf (t := i64) ptrs ++ tail, by simp [hprefLen, htailLen]; omega,
    by rw [← hprefLen, List.take_left], ?_⟩
  exact bytes_append_imp_len data (bytesOf (t := i64) ptrs) tail (sz.toNat * 8) hprefLen
    (by omega) m (sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2.symm⟩)

public section

/-- **Literal `lkTcU64VecAllocSpec` (`c0MheapMallocSpec` / `c0MheapReallocSpec`) Bridge
(`[R2-P0-2]`, `[R2-P2-1]`)**: proves directly from the real verified C0 multi-heap allocator specs
that `u64VecAlloc_grow_ok` holds with exact byte capacity `capB` (`ncap * 8 ≤ newCapB ≤ max capB
(allocCap (ncap * 8))`, `16 ≤ newCapB`, `newCapB % 16 = 0`)! -/
theorem u64VecAlloc_grow_ok_of_c0MheapReallocSpec
    {mh data sz cap ncap : BitVec 64} {capB : Nat} {regs : List RegionEntry}
    {extBase : AllocMap} {ptrs : List (BitVec 64)} {m : Mem 64} {F : Mem 64 → Prop}
    {Q : Post t1}
    (hnone : cap ≠ 0#64 → extBase data = none)
    (hm : (MultiHeapInv mh regs (allocMapAdd extBase data cap capB) ⋆
      u64VecMem data sz cap capB ptrs ⋆ F) m)
    (hlt : cap.toNat < ncap.toNat) (hnc8 : ncap.toNat * 8 < 2 ^ 64)
    (hQ : ∀ raw m',
      (raw = 0#64 →
        (MultiHeapInv mh regs (allocMapAdd extBase data cap capB) ⋆
          u64VecMem data sz cap capB ptrs ⋆ F) m') →
      (raw ≠ 0#64 → ∃ regs' newCapB,
        SameRegionsGeom regs regs' ∧
        ncap.toNat * 8 ≤ newCapB ∧ newCapB ≤ max capB (allocCap (ncap.toNat * 8)) ∧
        16 ≤ newCapB ∧ newCapB % 16 = 0 ∧ extBase raw = none ∧
        (MultiHeapInv mh regs' (allocMapAdd extBase raw ncap newCapB) ⋆
          u64VecMem raw sz ncap newCapB ptrs ⋆ F) m') →
      Q (raw, ()) m') :
    lkTcU64VecAllocSpec (mh, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcU64VecAllocSpec, lkCps]
  have hnc0 : ncap ≠ 0#64 := fun h => by subst h; simp at hlt
  by_cases hovf : (0x01000000#64 : BitVec 64).ult ncap = true
  · rw [ite_eq_left hovf]; exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)
  · rw [ite_eq_right hovf]
    have hncMax : ncap.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hovf))
      change ¬ ((0x01000000#64 : BitVec 64).toNat < ncap.toNat) at h
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl : (ncap <<< (3 : Nat)).toNat = ncap.toNat * 8 := bv_shl3_toNat hncMax
    have hnewSzNe0 : (ncap <<< (3 : Nat)) ≠ 0#64 := fun h => by
      have h0 := congrArg BitVec.toNat h
      rw [hshl] at h0; simp at h0; omega
    by_cases hc0 : cap = 0#64
    · subst hc0
      obtain ⟨m1, m2, hu, hd, hMV, hF⟩ := sep_iff.mp hm
      obtain ⟨mM, mV, huM, hdM, hM, hV⟩ := sep_iff.mp hMV
      simp only [u64VecMem, ↓reduceIte] at hV
      rcases hV with ⟨rfl, rfl, rfl, hEmp⟩
      rw [allocMapAdd_zero] at hM
      have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
      have hmM : mM = m1 := by
        rw [← huM]; apply Std.ExtHashMap.ext_getElem?; intro a
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
      subst hmM
      rw [ite_eq_left rfl]
      refine ⟨regs, extBase, F, sep_iff.mpr ⟨mM, m2, hu, hd, hM, hF⟩, fun p m' hres => ?_⟩
      rcases hres with ⟨rfl, _, hm'⟩ |
          ⟨regs', newCap, hgeom, hp0, halign, hszLe, hcapEq, hge16, hmod16, hfit, hnoneP, hm'⟩
      · refine hQ 0#64 m' (fun _ => ?_) (fun h => (h rfl).elim)
        have t := u64VecMem_empty_intro hm'
        rw [sep_assoc, sep_comm F, ← sep_assoc] at t
        simpa only [allocMapAdd_zero, u64VecMem, ↓reduceIte] using t
      · refine hQ p m' (fun h => (hp0 h).elim) fun _ =>
          ⟨regs', newCap, hgeom, hshl ▸ hszLe, by rw [hcapEq, hshl]; exact Nat.le_max_right _ _,
            hge16, hmod16, hnoneP, ?_⟩
        have hm'' : (MultiHeapInv mh regs' (allocMapAdd extBase p ncap newCap) ⋆
            u64VecMem p 0#64 ncap newCap [] ⋆ F) m' := by
          rw [allocMapAdd, ite_eq_right hnc0]
          have hstep : ((MultiHeapInv mh regs' (extBase.insert p newCap) ⋆ F) ⋆
              region p newCap) m' := by
            rw [sep_assoc, sep_comm (region p newCap), ← sep_assoc] at hm'; exact hm'
          have hstep2 : ((MultiHeapInv mh regs' (extBase.insert p newCap) ⋆ F) ⋆
              u64VecMem p 0#64 ncap newCap []) m' := by
            refine sep_mono_r (fun _ hR => ?_) hstep
            simp only [u64VecMem, hnc0, ↓reduceIte]
            exact ⟨hp0, halign, rfl, Nat.zero_le _, hncMax, hge16, hmod16, hshl ▸ hszLe, hfit,
              by simpa [array64_nil, emp_sep] using hR⟩
          rw [sep_assoc, sep_comm F, ← sep_assoc] at hstep2; exact hstep2
        exact hm''
    · obtain ⟨m1, m2, hu, hd, hMV, hF⟩ := sep_iff.mp hm
      obtain ⟨mM, mV, huM, hdM, hM, hV⟩ := sep_iff.mp hMV
      have hV' := hV
      simp only [u64VecMem, hc0, ↓reduceIte] at hV'
      rcases hV' with ⟨hdata0, _, hlen, hszLe, _, _, _, hcapAc, _, _⟩
      obtain ⟨bs, hbsLen, hbsTake, hbytes⟩ := u64VecMem_to_bytes hc0 hV
      rw [ite_eq_right hdata0]
      dsimp only [c0MheapReallocSpec]
      rw [ite_eq_right hdata0]
      refine ⟨regs, allocMapAdd extBase data cap capB, F, capB, bs,
        allocMapAdd_lookup_self hc0, hbsLen,
        sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mM, mV, huM, hdM, hM, hbytes⟩, hF⟩,
        ?_⟩
      rw [ite_eq_right hnewSzNe0]
      intro p' m' hres
      rcases hres with ⟨rfl, _, hm'⟩ |
          ⟨regs', newCap, bs', hgeom, hp0, halign, hszLeN, hcapUb, hge16, hmod16, hfit,
            hnoneEr, hbs'Len, hbs'Take, hm'⟩
      · refine hQ 0#64 m' (fun _ => ?_) (fun h => (h rfl).elim)
        have hswap : ((MultiHeapInv mh regs (allocMapAdd extBase data cap capB) ⋆ F) ⋆
            bytes data bs) m' := by
          rw [sep_assoc, sep_comm (bytes data bs), ← sep_assoc] at hm'; exact hm'
        have hrest : ((MultiHeapInv mh regs (allocMapAdd extBase data cap capB) ⋆ F) ⋆
            u64VecMem data sz cap capB ptrs) m' :=
          sep_mono_r (fun mx hmx => by
            have hEq : mx = mV := by
              have h1 : bs.At data = mx := hmx
              have h2 : bs.At data = mV := hbytes
              exact h1.symm.trans h2
            exact hEq ▸ hV) hswap
        rw [sep_assoc, sep_comm F, ← sep_assoc] at hrest; exact hrest
      · have her : (allocMapAdd extBase data cap capB).erase data = extBase := by
          have h1 := allocMapAdd_erase_self (ext := extBase) (data := data) (cap := cap)
            (capB := capB) hnone
          rwa [ite_eq_right hc0] at h1
        rw [her] at hnoneEr hm'
        refine hQ p' m' (fun h => (hp0 h).elim) fun _ =>
          ⟨regs', newCap, hgeom, hshl ▸ hszLeN, hshl ▸ hcapUb, hge16, hmod16, hnoneEr, ?_⟩
        have hminLe : sz.toNat * 8 ≤ min capB (ncap <<< (3 : Nat)).toNat := by
          rw [hshl]; omega
        have htakeEq : bs'.take (sz.toNat * 8) = bytesOf (t := i64) ptrs := by
          have h1 := congrArg (List.take (sz.toNat * 8)) hbs'Take
          rw [List.take_take, List.take_take, Nat.min_eq_left hminLe] at h1
          exact h1.trans hbsTake
        have hsz8Le : sz.toNat * 8 ≤ newCap := by rw [hshl] at hszLeN; omega
        have hsplit : bytes p' bs' =
            (bytes p' (bs'.take (sz.toNat * 8)) ⋆
              bytes (p' + BitVec.ofNat 64 (sz.toNat * 8)) (bs'.drop (sz.toNat * 8))) := by
          have hcat : bs'.take (sz.toNat * 8) ++ bs'.drop (sz.toNat * 8) = bs' :=
            List.take_append_drop _ _
          have hlt : (bs'.take (sz.toNat * 8)).length = sz.toNat * 8 := by
            rw [List.length_take, hbs'Len]; omega
          have h1 := bytes_append_split p' (bs'.take (sz.toNat * 8)) (bs'.drop (sz.toNat * 8))
            (sz.toNat * 8) hlt (by rw [hcat, hbs'Len]; omega)
          rwa [hcat] at h1
        have hstep : ((MultiHeapInv mh regs' (extBase.insert p' newCap) ⋆ F) ⋆
            bytes p' bs') m' := by
          rw [sep_assoc, sep_comm (bytes p' bs'), ← sep_assoc] at hm'; exact hm'
        have hstep2 : ((MultiHeapInv mh regs' (extBase.insert p' newCap) ⋆ F) ⋆
            u64VecMem p' sz ncap newCap ptrs) m' := by
          refine sep_mono_r (fun mx hmx => ?_) hstep
          rw [hsplit, htakeEq] at hmx
          simp only [u64VecMem, hnc0, ↓reduceIte]
          refine ⟨hp0, halign, hlen, by omega, hncMax, hge16, hmod16, hshl ▸ hszLeN, hfit, ?_⟩
          rw [array64_eq_bytes p' ptrs (by omega), bv_mul8_eq_ofNat (by omega)]
          exact sep_mono_r (fun _ hdrop =>
            ⟨bs'.drop (sz.toNat * 8), by rw [List.length_drop, hbs'Len], hdrop.symm⟩) hmx
        rw [allocMapAdd, ite_eq_right hnc0]
        rw [sep_assoc, sep_comm F, ← sep_assoc] at hstep2; exact hstep2

end

/-! ## 2. Concrete Non-Vacuity Witness with Literal `lkCtorGetSpec`, Real `H.erase`, and Grow -/

private abbrev nvTc : BitVec 64 := 0x1000#64
private abbrev nvTcSt : BitVec 64 := 0x1100#64
private abbrev nvPool : BitVec 64 := 0x1200#64
private abbrev nvEnvP : BitVec 64 := 0x1300#64
private abbrev nvRt : BitVec 64 := 0x2000#64
private abbrev nvConstP : BitVec 64 := 0x3000#64
private abbrev nvLvl0 : BitVec 64 := 0x3100#64
private abbrev nvNameP : BitVec 64 := 0x3200#64
private abbrev nvTempP : BitVec 64 := 0x3300#64
private abbrev nvTempMeta : BitVec 64 := 0x3fe0#64
private abbrev nvVecMeta : BitVec 64 := 0x3ff0#64
private abbrev nvVec1 : BitVec 64 := 0x4000#64
private abbrev nvVec2 : BitVec 64 := 0x4020#64

private def nvConstNm : LkName := .str .anonymous [99]

private def nvEnv : Spec.VEnv :=
  VEnv.empty.addConstRaw (lkNameToVName nvConstNm) ⟨0, .sort .zero⟩

private theorem nvEnv_wf : nvEnv.WF :=
  .decl .empty (.ax (u := .succ .zero) rfl (.sortDF trivial trivial (fun _ => rfl))
    ⟨trivial, trivial⟩)

private def nvObjLvl0 : LkHeapObj :=
  { hdr := { lkMkCtorHdr 0 0 0 with rc := lkRcStuckSt }, cap := 16, pay := .ctor [] [] }

private def nvObjName : LkHeapObj :=
  { hdr := { lkMkCtorHdr 1 2 8 with rc := lkRcStuckSt }, cap := 32, pay := .ctor [1#64, 1#64] [] }

private def nvObjConst : LkHeapObj :=
  { hdr := { lkMkCtorHdr 4 2 8 with rc := lkRcStuckSt }, cap := 32,
    pay := .ctor [nvNameP, 1#64] (scalarToBytes i64 (LkExpr.const nvConstNm []).data) }

/-- Real `rc = 1#32` leaf object freed via `nvH1.erase nvTempP = nvH0` in `lk_dec` (`[R2-P2-1]`). -/
private def nvObjTemp : LkHeapObj :=
  { hdr := lkMkCtorHdr 0 0 0, cap := 16, pay := .ctor [] [] }

/-- Sticky variant of `nvObjTemp` reached if `lk_inc` is called on `nvTempP`. -/
private def nvObjTempStuck : LkHeapObj :=
  { nvObjTemp with hdr := { nvObjTemp.hdr with rc := lkRcStuckSt } }

private def nvH0 : LkHeapMap :=
  ((LkHeapMap.empty.insert nvLvl0 nvObjLvl0).insert nvNameP nvObjName).insert nvConstP nvObjConst

private def nvH1 : LkHeapMap := nvH0.insert nvTempP nvObjTemp

private def nvH2 : LkHeapMap := nvH0.insert nvTempP nvObjTempStuck

private theorem nvH1_erase_temp : nvH1.erase nvTempP = nvH0 := by
  funext q; unfold LkHeapMap.erase nvH1 LkHeapMap.insert
  by_cases hq : q = nvTempP
  · subst hq
    simp [nvH0, LkHeapMap.insert, LkHeapMap.empty, show nvTempP ≠ nvConstP by decide,
      show nvTempP ≠ nvNameP by decide, show nvTempP ≠ nvLvl0 by decide]
  · simp [hq]

private theorem nvH0_const : nvH0 nvConstP = some nvObjConst := by simp [nvH0, LkHeapMap.insert]
private theorem nvH0_name : nvH0 nvNameP = some nvObjName := by
  simp [nvH0, LkHeapMap.insert, show nvNameP ≠ nvConstP by decide]
private theorem nvH0_lvl0 : nvH0 nvLvl0 = some nvObjLvl0 := by
  simp [nvH0, LkHeapMap.insert, show nvLvl0 ≠ nvConstP by decide, show nvLvl0 ≠ nvNameP by decide]
private theorem nvH0_temp : nvH0 nvTempP = none := by
  simp [nvH0, LkHeapMap.insert, LkHeapMap.empty, show nvTempP ≠ nvConstP by decide,
    show nvTempP ≠ nvNameP by decide, show nvTempP ≠ nvLvl0 by decide]
private theorem nvH1_temp : nvH1 nvTempP = some nvObjTemp := by simp [nvH1, LkHeapMap.insert]
private theorem nvH2_temp : nvH2 nvTempP = some nvObjTempStuck := by simp [nvH2, LkHeapMap.insert]

private theorem nvH_const {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1 ∨ H = nvH2) :
    H nvConstP = some nvObjConst := by
  rcases h with rfl | rfl | rfl
  · exact nvH0_const
  · simp [nvH1, LkHeapMap.insert, show nvConstP ≠ nvTempP by decide, nvH0_const]
  · simp [nvH2, LkHeapMap.insert, show nvConstP ≠ nvTempP by decide, nvH0_const]

private theorem nvH_name {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1 ∨ H = nvH2) :
    H nvNameP = some nvObjName := by
  rcases h with rfl | rfl | rfl
  · exact nvH0_name
  · simp [nvH1, LkHeapMap.insert, show nvNameP ≠ nvTempP by decide, nvH0_name]
  · simp [nvH2, LkHeapMap.insert, show nvNameP ≠ nvTempP by decide, nvH0_name]

private theorem nvH_lvl0 {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1 ∨ H = nvH2) :
    H nvLvl0 = some nvObjLvl0 := by
  rcases h with rfl | rfl | rfl
  · exact nvH0_lvl0
  · simp [nvH1, LkHeapMap.insert, show nvLvl0 ≠ nvTempP by decide, nvH0_lvl0]
  · simp [nvH2, LkHeapMap.insert, show nvLvl0 ≠ nvTempP by decide, nvH0_lvl0]

private theorem nvH_cases {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1 ∨ H = nvH2)
    {p : BitVec 64} {obj : LkHeapObj} (hp : H p = some obj) :
    (p = nvConstP ∧ obj = nvObjConst) ∨ (p = nvNameP ∧ obj = nvObjName) ∨
    (p = nvLvl0 ∧ obj = nvObjLvl0) ∨
    (p = nvTempP ∧ ((H = nvH1 ∧ obj = nvObjTemp) ∨ (H = nvH2 ∧ obj = nvObjTempStuck))) := by
  have h0 : ∀ {q o}, nvH0 q = some o →
      (q = nvConstP ∧ o = nvObjConst) ∨ (q = nvNameP ∧ o = nvObjName) ∨
      (q = nvLvl0 ∧ o = nvObjLvl0) := fun {q o} hq => by
    simp only [nvH0, LkHeapMap.insert, LkHeapMap.empty] at hq
    by_cases h1 : q = nvConstP
    · rw [ite_eq_left h1] at hq; cases hq; exact Or.inl ⟨h1, rfl⟩
    · rw [ite_eq_right h1] at hq
      by_cases h2 : q = nvNameP
      · rw [ite_eq_left h2] at hq; cases hq; exact Or.inr (Or.inl ⟨h2, rfl⟩)
      · rw [ite_eq_right h2] at hq
        by_cases h3 : q = nvLvl0
        · rw [ite_eq_left h3] at hq; cases hq; exact Or.inr (Or.inr ⟨h3, rfl⟩)
        · rw [ite_eq_right h3] at hq; cases hq
  rcases h with rfl | rfl | rfl
  · rcases h0 hp with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
  · simp only [nvH1, LkHeapMap.insert] at hp
    by_cases ht : p = nvTempP
    · rw [ite_eq_left ht] at hp; cases hp
      exact Or.inr (Or.inr (Or.inr ⟨ht, Or.inl ⟨rfl, rfl⟩⟩))
    · rw [ite_eq_right ht] at hp
      rcases h0 hp with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
  · simp only [nvH2, LkHeapMap.insert] at hp
    by_cases ht : p = nvTempP
    · rw [ite_eq_left ht] at hp; cases hp
      exact Or.inr (Or.inr (Or.inr ⟨ht, Or.inr ⟨rfl, rfl⟩⟩))
    · rw [ite_eq_right ht] at hp
      rcases h0 hp with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))

private theorem nvH_wf {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1 ∨ H = nvH2) :
    LkHeapWf H ∧ LkHeapNoDanglingH H := by
  refine ⟨fun p obj hp => ?_, fun p obj hp q hmem => ?_⟩
  · rcases nvH_cases h hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      exact ⟨by decide, by decide⟩
  · rcases nvH_cases h hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · simp only [nvObjConst, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr (Or.inr ⟨nvObjName, nvH_name h⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [nvObjName, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    · simp only [nvObjLvl0, LkObjPayload.children, List.not_mem_nil] at hmem
    · simp only [nvObjTemp, LkObjPayload.children, List.not_mem_nil] at hmem
    · simp only [nvObjTempStuck, nvObjTemp, LkObjPayload.children, List.not_mem_nil] at hmem

private theorem nv_stuck_subgraph {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1 ∨ H = nvH2)
    {o : BitVec 64}
    (ho : o = nvConstP ∨ o = nvNameP ∨ o = nvLvl0 ∨ (o = nvTempP ∧ H = nvH2)) :
    StuckSubgraphH H o := by
  intro q hq
  induction hq with
  | root hr =>
    subst hr
    rcases ho with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨nvObjConst, nvH_const h, rfl⟩)
    · exact Or.inr (Or.inr ⟨nvObjName, nvH_name h, rfl⟩)
    · exact Or.inr (Or.inr ⟨nvObjLvl0, nvH_lvl0 h, rfl⟩)
    · exact Or.inr (Or.inr ⟨nvObjTempStuck, nvH2_temp, rfl⟩)
  | @step a b _ he ih =>
    rcases he with ⟨_, _, _, ⟨ha0, hans, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨op, _, hop, _, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩, _⟩
    · rcases nvH_cases h hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · simp only [nvObjConst, LkObjPayload.ctor.injEq] at hpay
        rw [← hpay.1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact Or.inr (Or.inr ⟨nvObjName, nvH_name h, rfl⟩)
        · exact Or.inr (Or.inl (by decide))
      · simp only [nvObjName, LkObjPayload.ctor.injEq] at hpay
        rw [← hpay.1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
      · simp only [nvObjLvl0, LkObjPayload.ctor.injEq] at hpay; rw [← hpay.1] at hmem; cases hmem
      · simp only [nvObjTemp, LkObjPayload.ctor.injEq] at hpay; rw [← hpay.1] at hmem; cases hmem
      · simp only [nvObjTempStuck, nvObjTemp, LkObjPayload.ctor.injEq] at hpay
        rw [← hpay.1] at hmem; cases hmem
    · cases hpers
    · rcases nvH_cases h hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> cases hpay
    · cases hpers

private theorem nvH1_ext_nvH2 : LkHeapExt nvH1 nvH2 := by
  refine ⟨fun p obj _ hp => ?_, fun p obj obj' n hp hp' hrc => ?_⟩
  · rcases nvH_cases (Or.inr (Or.inl rfl)) hp with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨hc, _⟩⟩
    · exact ⟨nvObjConst, nvH_const (Or.inr (Or.inr rfl)), rfl, rfl, rfl, rfl⟩
    · exact ⟨nvObjName, nvH_name (Or.inr (Or.inr rfl)), rfl, rfl, rfl, rfl⟩
    · exact ⟨nvObjLvl0, nvH_lvl0 (Or.inr (Or.inr rfl)), rfl, rfl, rfl, rfl⟩
    · exact ⟨nvObjTempStuck, nvH2_temp, rfl, rfl, rfl, rfl⟩
    · exfalso; have h1 := congrFun hc nvTempP; rw [nvH1_temp, nvH2_temp] at h1; cases h1
  · rcases nvH_cases (Or.inr (Or.inl rfl)) hp with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨hc, _⟩⟩
    · rw [nvH_const (Or.inr (Or.inr rfl))] at hp'; cases hp'; exact hrc
    · rw [nvH_name (Or.inr (Or.inr rfl))] at hp'; cases hp'; exact hrc
    · rw [nvH_lvl0 (Or.inr (Or.inr rfl))] at hp'; cases hp'; exact hrc
    · rw [nvH2_temp] at hp'; cases hp'; exact Or.inr rfl
    · exfalso; have h1 := congrFun hc nvTempP; rw [nvH1_temp, nvH2_temp] at h1; cases h1

private def nvInvBase : LkHeapMap → BitVec 64 → Prop := fun _ _ => False

private def nvDen : TcHeapDen where
  expr  := fun H p e  =>
    (∃ o, H nvConstP = some o ∧ o.pay = nvObjConst.pay ∧ o.hdr.tag = 4) ∧
    p = nvConstP ∧ e = .const nvConstNm []
  level := fun H p u  =>
    (∃ o, H nvLvl0 = some o ∧ o.pay = nvObjLvl0.pay ∧ o.hdr.tag = 0) ∧
    p = nvLvl0 ∧ LkLevelEquivIn [] .zero u
  lit   := fun _ _ _  => False
  lps   := fun _ p xs => p = 1#64 ∧ xs = []
  name  := fun H p nm =>
    (∃ o, H nvNameP = some o ∧ o.pay = nvObjName.pay ∧ o.hdr.tag = 1) ∧
    p = nvNameP ∧ nm = nvConstNm
  nat   := fun _ b n  => b = (BitVec.ofNat 64 n <<< 1#64) ||| 1#64 ∧ n < 2 ^ 63

private def nvByteAt (addr : BitVec 64) (b : UInt8) : Mem 64 := (∅ : Mem 64).insert addr b

private def nvCellsMem (head : BitVec 64) : Mem 64 → Prop :=
  cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) head ⋆ (cell64 (nvTc + 16#64) 0#64 ⋆
  (cell (t := i32) (nvTc + 32#64) 0#32 ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
  (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆ (cell64 (nvTcSt + 16#64) nvEnvP ⋆
  (cell64 (nvConstP + 8#64) nvNameP ⋆ cell64 (nvConstP + 16#64) 1#64))))))))

private def nvTempMem (H : LkHeapMap) (m : Mem 64) : Prop :=
  (H = nvH0 ∧ nvByteAt nvTempMeta 0 = m) ∨
  (H = nvH1 ∧ nvByteAt nvTempMeta 1 = m) ∨
  (H = nvH2 ∧ nvByteAt nvTempMeta 2 = m)

private def nvSlabMem (ext : AllocMap) (m : Mem 64) : Prop :=
  (ext = AllocMap.empty ∧ (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) m) ∨
  (ext = allocMapAdd AllocMap.empty nvVec1 1#64 16 ∧
    (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32) m) ∨
  (ext = allocMapAdd AllocMap.empty nvVec2 3#64 32 ∧
    (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) m)

private def nvInvH (H : LkHeapMap) (ext : AllocMap) (head : BitVec 64) (Δ : VLCtx)
    (lps : List LkName) (_k : Nat) (m : Mem 64) : Prop :=
  (H = nvH0 ∨ H = nvH1 ∨ H = nvH2) ∧ head = 1#64 ∧ Δ = .empty ∧ lps = [] ∧
  (ext = AllocMap.empty ∨ ext = allocMapAdd AllocMap.empty nvVec1 1#64 16 ∨
    ext = allocMapAdd AllocMap.empty nvVec2 3#64 32) ∧
  (nvCellsMem head ⋆ (nvTempMem H ⋆ nvSlabMem ext)) m

private theorem nv_lvl0_equiv {u : LkLevel} (h : LkLevelEquivIn [] .zero u) :
    (∀ ρ, u.eval ρ = 0) ∧ ∃ u', lkLevelToVLevel [] u = some u' := by
  rcases h with rfl | ⟨hev, _, hu2⟩
  · exact ⟨fun _ => rfl, .zero, rfl⟩
  · exact ⟨fun ρ => (hev ρ).symm, hu2⟩

private theorem nv_byte_get_set {addr : BitVec 64} {b0 b1 : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq (nvByteAt addr b0) ⋆ R) m) :
    m[addr]? = some b0 ∧ (Eq (nvByteAt addr b1) ⋆ R) (m.insert addr b1) := by
  obtain ⟨m1, m2, hu, hd, rfl, hR⟩ := sep_iff.mp h
  have hmem1 : addr ∈ nvByteAt addr b0 := by simp [nvByteAt]
  have hnm2 : addr ∉ m2 := fun h2 =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd addr)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem1, h2⟩)
  have hget : m[addr]? = some b0 := by
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnm2]; simp [nvByteAt]
  refine ⟨hget, sep_iff.mpr ⟨nvByteAt addr b1, m2, ?_, ?_, rfl, hR⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_insert]
    by_cases hk : addr = k
    · subst hk
      rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none hnm2]
      simp [nvByteAt]
    · simp [nvByteAt, hk, Std.ExtHashMap.getElem?_union]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have hkEq : addr = k := by simpa [nvByteAt] using hk.1
    exact hnm2 (hkEq ▸ hk.2)

private theorem nv_box_and_one (x : BitVec 64) :
    (((x <<< 1#64) ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases k with
  | zero => simp
  | succ k' => simp [BitVec.getLsbD_one]

private theorem nv_box_isTaggedScalar (x : BitVec 64) :
    isTaggedScalar ((x <<< 1#64) ||| 1#64) = true := by
  unfold isTaggedScalar; rw [nv_box_and_one]; decide

private theorem nv_box_unbox (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (((x <<< 1#64) ||| 1#64) >>> 1#64) = x := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< 1#64).toNat = x.toNat * 2 := by
    change (x <<< 1).toNat = x.toNat * 2
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hor : ((x <<< 1#64) ||| 1#64).toNat = x.toNat * 2 + 1 := by
    rw [BitVec.toNat_or, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i' =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (x.toNat * 2) / 2 = x.toNat := by omega
      have h2 : (1 : Nat) / 2 = 0 := rfl
      have h3 : (x.toNat * 2 + 1) / 2 = x.toNat := by omega
      rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]
  change ((x <<< 1#64 ||| 1#64) >>> 1).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

private theorem nv_lkApps_ne_const : ∀ {hd : LkExpr} {args : List LkExpr} {nm us},
    args ≠ [] → lkApps hd args ≠ .const nm us
  | _, [], _, _, h => (h rfl).elim
  | _, [_], _, _, _ => by simp [lkApps]
  | hd, a :: _ :: _, _, _, _ => nv_lkApps_ne_const (hd := .app hd a) (by simp)

private theorem nv_u64VecMem_to_region {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {m : Mem 64} (hc : cap ≠ 0#64)
    (hv : u64VecMem data sz cap capB ptrs m) : region data capB m := by
  obtain ⟨bs, hbsLen, _, hbytes⟩ := u64VecMem_to_bytes hc hv
  exact ⟨bs, hbsLen, hbytes.symm⟩

private def nvCopyAt (m0 m : Mem 64) (src dst : BitVec 64) : Nat → Mem 64
  | 0 => m
  | k + 1 =>
    let m' := nvCopyAt m0 m src dst k
    match m0[src + BitVec.ofNat 64 k]? with
    | some b => m'.insert (dst + BitVec.ofNat 64 k) b
    | none => m'

private theorem nvCopyAt_getElem? (m0 m : Mem 64) (src dst : BitVec 64)
    (hfit : dst.toNat + 16 < 2 ^ 64) :
    ∀ (k : Nat) (_hk : k ≤ 16) (a : BitVec 64),
      (∀ (j : Nat), j < k → a = dst + BitVec.ofNat 64 j →
        ∀ b, m0[src + BitVec.ofNat 64 j]? = some b →
          (nvCopyAt m0 m src dst k)[a]? = some b) ∧
      ((∀ (j : Nat), j < k → a ≠ dst + BitVec.ofNat 64 j) →
        (nvCopyAt m0 m src dst k)[a]? = m[a]?)
  | 0, _, a => ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk, a => by
    have ih := nvCopyAt_getElem? m0 m src dst hfit k (by omega) a
    have hinj : ∀ j < k, dst + BitVec.ofNat 64 k ≠ dst + BitVec.ofNat 64 j := fun j hj heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    dsimp only [nvCopyAt]
    refine ⟨fun j hj ha b hb => ?_, fun hne => ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        rw [hb, Std.ExtHashMap.getElem?_insert, beq_iff_eq.mpr ha.symm]; rfl
      · have hjlt : j < k := by omega
        have hneK : dst + BitVec.ofNat 64 k ≠ a := by rw [ha]; exact hinj j hjlt
        cases hmk : m0[src + BitVec.ofNat 64 k]? with
        | none => exact ih.1 j hjlt ha b hb
        | some bk =>
          rw [Std.ExtHashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hneK]
          exact ih.1 j hjlt ha b hb
    · have hneK : dst + BitVec.ofNat 64 k ≠ a := (hne k (Nat.lt_succ_self k)).symm
      cases hmk : m0[src + BitVec.ofNat 64 k]? with
      | none => exact ih.2 fun j hj => hne j (Nat.lt_succ_of_lt hj)
      | some bk =>
        rw [Std.ExtHashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hneK]
        exact ih.2 fun j hj => hne j (Nat.lt_succ_of_lt hj)

private theorem nv_at_getElem? {bs : List UInt8} {base : BitVec 64}
    (hfit : bs.length ≤ 2 ^ 64) {j : Nat} (hj : j < bs.length) :
    (bs.At base)[base + BitVec.ofNat 64 j]? = some bs[j] := by
  rw [← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs base j (by omega) hfit,
    List.getElem?_eq_getElem hj]

private theorem nv_copy16_sep {bs1 bs2a : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : bs1.length = 16) (h2 : bs2a.length = 16)
    (hm : (bytes nvVec1 bs1 ⋆ (bytes nvVec2 bs2a ⋆ R)) m) :
    (bytes nvVec1 bs1 ⋆ (bytes nvVec2 bs1 ⋆ R)) (nvCopyAt m m nvVec1 nvVec2 16) := by
  obtain ⟨m1, m23, hu1, hd1, hb1, hm23⟩ := sep_iff.mp hm
  obtain ⟨m2, mR, hu2, hd2, hb2, hR⟩ := sep_iff.mp hm23
  have hm1Eq : m1 = bs1.At nvVec1 := hb1.symm
  have hm2Eq : m2 = bs2a.At nvVec2 := hb2.symm
  have hnm : ∀ a, a ∈ bs2a.At nvVec2 ↔ a ∈ bs1.At nvVec2 := fun a => by
    simp [mem_At_iff, h1, h2]
  have hd2' : bs1.At nvVec2 ∩ mR = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 a)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
          exact ⟨hm2Eq ▸ (hnm a).mpr ha.1, ha.2⟩)
  have hd1' : m1 ∩ (bs1.At nvVec2 ∪ mR) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    have ha23 : a ∈ m23 := by
      have hs := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha.2
      rw [Std.ExtHashMap.getElem?_union] at hs
      rw [← hu2, Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union]
      cases hmR : mR[a]? with
      | some v => simp
      | none =>
        rw [hmR] at hs
        have h1a : a ∈ bs1.At nvVec2 :=
          Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa using hs)
        have h2a : a ∈ m2 := hm2Eq ▸ (hnm a).mpr h1a
        simpa using Std.ExtHashMap.mem_iff_isSome_getElem?.mp h2a
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 a)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha.1, ha23⟩)
  refine sep_iff.mpr ⟨m1, bs1.At nvVec2 ∪ mR, ?_, hd1', hb1,
    sep_iff.mpr ⟨bs1.At nvVec2, mR, rfl, hd2', rfl, hR⟩⟩
  apply Std.ExtHashMap.ext_getElem?; intro a
  have hcopy := nvCopyAt_getElem? m m nvVec1 nvVec2 (by decide) 16 (Nat.le_refl _) a
  by_cases ha2 : a ∈ bs1.At nvVec2
  · rw [mem_At_iff] at ha2; obtain ⟨j, hj, rfl⟩ := ha2
    have hsrc : m[nvVec1 + BitVec.ofNat 64 j]? = some bs1[j] := by
      have ha1 : nvVec1 + BitVec.ofNat 64 j ∈ m1 :=
        hm1Eq ▸ ((mem_At_iff bs1 nvVec1 _).mpr ⟨j, hj, rfl⟩)
      have hna23 : nvVec1 + BitVec.ofNat 64 j ∉ m23 := fun hx =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 _)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha1, hx⟩)
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hna23, hm1Eq]
      exact nv_at_getElem? (by rw [h1]; decide) hj
    rw [hcopy.1 j (by omega) rfl _ hsrc]
    have hnaR : nvVec2 + BitVec.ofNat 64 j ∉ mR := fun hx =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2' _)
        (by rw [Std.ExtHashMap.mem_inter_iff]
            exact ⟨(mem_At_iff bs1 nvVec2 _).mpr ⟨j, hj, rfl⟩, hx⟩)
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnaR, nv_at_getElem? (by rw [h1]; decide) hj]
    rfl
  · have hne : ∀ j < 16, a ≠ nvVec2 + BitVec.ofNat 64 j := fun j hj heq =>
      ha2 ((mem_At_iff bs1 nvVec2 _).mpr ⟨j, by omega, heq⟩)
    rw [hcopy.2 hne, ← hu1, ← hu2]
    have hna2 : a ∉ m2 := fun hx => ha2 ((hnm a).mp (hm2Eq ▸ hx))
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    rw [Std.ExtHashMap.getElem?_eq_none hna2, Std.ExtHashMap.getElem?_eq_none ha2]

private def nvCellEqTemp (m : Mem 64) (a : BitVec 64) : Bool :=
  (List.range 8).all fun i => m[a + BitVec.ofNat 64 i]? == (scalarToBytes i64 nvTempP)[i]?

private def nvSliceHasTemp (m : Mem 64) (data : BitVec 64) : Nat → Bool
  | 0 => false
  | k + 1 => nvCellEqTemp m (data + BitVec.ofNat 64 (k * 8)) || nvSliceHasTemp m data k

private theorem nv_scalarToBytes_inj {x y : BitVec 64}
    (h : scalarToBytes i64 x = scalarToBytes i64 y) : x = y := by
  have h1 := congrArg (scalarFromBytes i64) h
  rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h1

private theorem nv_cellEqTemp_iff {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : nvCellEqTemp m a = decide (v = nvTempP) := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  have hget : ∀ i (hi : i < 8), m[a + BitVec.ofNat 64 i]? = (scalarToBytes i64 v)[i]? :=
    fun i hi => by
      have hlen : (scalarToBytes i64 v).length = 8 := by rw [scalarToBytes_length]; rfl
      have hm1Eq : m1 = (scalarToBytes i64 v).At a := h1.symm
      have hmem1 : a + BitVec.ofNat 64 i ∈ m1 :=
        hm1Eq ▸ (mem_At_iff (scalarToBytes i64 v) a _).mpr ⟨i, by omega, rfl⟩
      have hnm2 : a + BitVec.ofNat 64 i ∉ m2 := fun h2 =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem1, h2⟩)
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hnm2, hm1Eq,
        nv_at_getElem? (by rw [hlen]; decide) (by omega),
        List.getElem?_eq_getElem (by omega)]
      rfl
  unfold nvCellEqTemp
  by_cases hv : v = nvTempP
  · subst hv; rw [decide_eq_true rfl, List.all_eq_true]
    intro i hi; rw [List.mem_range] at hi; rw [hget i hi]; simp
  · rw [decide_eq_false hv]; apply Bool.eq_false_iff.mpr; intro hall
    rw [List.all_eq_true] at hall
    have heq : scalarToBytes i64 v = scalarToBytes i64 nvTempP := by
      apply List.ext_getElem (by simp [scalarToBytes_length])
      intro i hi1 hi2
      have hi8 : i < 8 := by rw [scalarToBytes_length] at hi1; exact hi1
      have hbi := hall i (List.mem_range.mpr hi8)
      rw [hget i hi8, beq_iff_eq, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hbi
      exact Option.some.inj hbi
    exact hv (nv_scalarToBytes_inj heq)

private theorem nv_sliceHasTemp_iff {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hc : cap ≠ 0#64) (hm : (u64VecMem data sz cap capB ptrs ⋆ F) m) :
    nvSliceHasTemp m data sz.toNat = decide (nvTempP ∈ ptrs) := by
  obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hm
  simp only [u64VecMem, hc, ↓reduceIte] at hv
  rcases hv with ⟨_, _, hlen, hszLe, _, _, _, hcapAc, hfit, _⟩
  have haux : ∀ k (hk : k ≤ ptrs.length),
      nvSliceHasTemp m data k = decide (nvTempP ∈ ptrs.take k) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hk
      have hjLt : j < ptrs.length := by omega
      have htake : ptrs.take (j + 1) = ptrs.take j ++ [ptrs[j]'hjLt] :=
        List.take_succ_eq_append_getElem hjLt
      have hbj : (BitVec.ofNat 64 j).toNat = j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨R, hcell⟩ := u64VecMem_getElem_cell (i := BitVec.ofNat 64 j) hm (by omega)
      have hmul : BitVec.ofNat 64 j * 8#64 = BitVec.ofNat 64 (j * 8) := by
        rw [bv_mul8_eq_ofNat (by omega), hbj]
      have hget : ptrs[(BitVec.ofNat 64 j).toNat]'(by omega) = ptrs[j]'hjLt := by
        simp [hbj]
      rw [hmul, hget] at hcell
      have h1 := nv_cellEqTemp_iff hcell
      simp only [nvSliceHasTemp, h1, ih (by omega), htake, List.mem_append, List.mem_singleton]
      by_cases hA : ptrs[j]'hjLt = nvTempP <;> by_cases hB : nvTempP ∈ ptrs.take j
      · simp [hA, hB]
      · simp [hA, hB]
      · simp [hA, hB, Ne.symm hA]
      · simp [hA, hB, Ne.symm hA]
  rw [← hlen, haux ptrs.length (Nat.le_refl _), List.take_length]

private theorem nv_mem_disj_union {P Q : Mem 64 → Prop} {lo1 hi1 lo2 hi2 : Nat} {m1 m2 : Mem 64}
    (h1 : P m1) (h2 : Q m2)
    (hb1 : ∀ a ∈ m1, lo1 ≤ a.toNat ∧ a.toNat < hi1)
    (hb2 : ∀ a ∈ m2, lo2 ≤ a.toNat ∧ a.toNat < hi2)
    (hle1 : lo1 ≤ hi1) (hle2 : lo2 ≤ hi2) (hdisj : hi1 ≤ lo2) :
    (P ⋆ Q) (m1 ∪ m2) ∧ ∀ a ∈ (m1 ∪ m2), lo1 ≤ a.toNat ∧ a.toNat < hi2 := by
  have hd : m1 ∩ m2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    have := hb1 a ha.1; have := hb2 a ha.2; omega
  refine ⟨sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩, fun a ha => ?_⟩
  have hsome : (m1 ∪ m2)[a]?.isSome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
  rw [Std.ExtHashMap.getElem?_union] at hsome
  cases hm2 : m2[a]? with
  | some v2 =>
    have ha2 : a ∈ m2 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2])
    have := hb2 a ha2; omega
  | none =>
    rw [hm2] at hsome
    have ha1 : a ∈ m1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa using hsome)
    have := hb1 a ha1; omega

private theorem nv_at_range {bs : List UInt8} {base : BitVec 64}
    (hfit : base.toNat + bs.length < 2 ^ 64) :
    ∀ a ∈ bs.At base, base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  intro a ha
  rw [mem_At_iff] at ha; obtain ⟨i, hi, rfl⟩ := ha
  have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem nv_m1_exists : ∃ m1 : Mem 64, nvInvH nvH1 AllocMap.empty 1#64 .empty [] 0 m1 := by
  have c1 := nv_at_range (bs := scalarToBytes i64 nvTcSt) (base := nvTc)
    (by rw [scalarToBytes_length]; decide)
  have c2 := nv_at_range (bs := scalarToBytes i64 1#64) (base := nvTc + 8#64)
    (by rw [scalarToBytes_length]; decide)
  have c3 := nv_at_range (bs := scalarToBytes i64 0#64) (base := nvTc + 16#64)
    (by rw [scalarToBytes_length]; decide)
  have c4 := nv_at_range (bs := scalarToBytes i32 0#32) (base := nvTc + 32#64)
    (by rw [scalarToBytes_length]; decide)
  have c5 := nv_at_range (bs := scalarToBytes i32 0#32) (base := nvTc + 72#64)
    (by rw [scalarToBytes_length]; decide)
  have c6 := nv_at_range (bs := scalarToBytes i64 nvRt) (base := nvTcSt)
    (by rw [scalarToBytes_length]; decide)
  have c7 := nv_at_range (bs := scalarToBytes i64 nvPool) (base := nvTcSt + 8#64)
    (by rw [scalarToBytes_length]; decide)
  have c8 := nv_at_range (bs := scalarToBytes i64 nvEnvP) (base := nvTcSt + 16#64)
    (by rw [scalarToBytes_length]; decide)
  have c9 := nv_at_range (bs := scalarToBytes i64 nvNameP) (base := nvConstP + 8#64)
    (by rw [scalarToBytes_length]; decide)
  have c10 := nv_at_range (bs := scalarToBytes i64 1#64) (base := nvConstP + 16#64)
    (by rw [scalarToBytes_length]; decide)
  have ct : ∀ a ∈ nvByteAt nvTempMeta 1,
      nvTempMeta.toNat ≤ a.toNat ∧ a.toNat < nvTempMeta.toNat + 1 := by
    intro a ha; have heq : nvTempMeta = a := by simpa [nvByteAt] using ha
    subst heq; omega
  have cm : ∀ a ∈ nvByteAt nvVecMeta 0,
      nvVecMeta.toNat ≤ a.toNat ∧ a.toNat < nvVecMeta.toNat + 1 := by
    intro a ha; have heq : nvVecMeta = a := by simpa [nvByteAt] using ha
    subst heq; omega
  have cv1 := nv_at_range (bs := List.replicate 16 0) (base := nvVec1) (by decide)
  have cv2 := nv_at_range (bs := List.replicate 32 0) (base := nvVec2) (by decide)
  simp only [scalarToBytes_length, Ty.bytes] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  simp only [List.length_replicate] at cv1 cv2
  have h12 := nv_mem_disj_union (P := cell64 nvTc nvTcSt) (Q := cell64 (nvTc + 8#64) 1#64)
    rfl rfl c1 c2 (by decide) (by decide) (by decide)
  have h13 := nv_mem_disj_union (Q := cell64 (nvTc + 16#64) 0#64) h12.1 rfl h12.2 c3
    (by decide) (by decide) (by decide)
  have h14 := nv_mem_disj_union (Q := cell (t := i32) (nvTc + 32#64) 0#32)
    h13.1 rfl h13.2 c4 (by decide) (by decide) (by decide)
  have h15 := nv_mem_disj_union (Q := cell (t := i32) (nvTc + 72#64) 0#32)
    h14.1 rfl h14.2 c5 (by decide) (by decide) (by decide)
  have h16 := nv_mem_disj_union (Q := cell64 nvTcSt nvRt) h15.1 rfl h15.2 c6
    (by decide) (by decide) (by decide)
  have h17 := nv_mem_disj_union (Q := cell64 (nvTcSt + 8#64) nvPool) h16.1 rfl h16.2 c7
    (by decide) (by decide) (by decide)
  have h18 := nv_mem_disj_union (Q := cell64 (nvTcSt + 16#64) nvEnvP) h17.1 rfl h17.2 c8
    (by decide) (by decide) (by decide)
  have h19 := nv_mem_disj_union (Q := cell64 (nvConstP + 8#64) nvNameP) h18.1 rfl h18.2 c9
    (by decide) (by decide) (by decide)
  have h20 := nv_mem_disj_union (Q := cell64 (nvConstP + 16#64) 1#64) h19.1 rfl h19.2 c10
    (by decide) (by decide) (by decide)
  have hv12 := nv_mem_disj_union (P := region nvVec1 16) (Q := region nvVec2 32)
    ⟨List.replicate 16 0, List.length_replicate, rfl⟩
    ⟨List.replicate 32 0, List.length_replicate, rfl⟩ cv1 cv2 (by decide) (by decide) (by decide)
  have hmv := nv_mem_disj_union (P := Eq (nvByteAt nvVecMeta 0)) rfl hv12.1 cm hv12.2
    (by decide) (by decide) (by decide)
  have htmv := nv_mem_disj_union (P := Eq (nvByteAt nvTempMeta 1)) rfl hmv.1 ct hmv.2
    (by decide) (by decide) (by decide)
  have hall := nv_mem_disj_union h20.1 htmv.1 h20.2 htmv.2 (by decide) (by decide) (by decide)
  have hex : ∃ m1 : Mem 64, (nvCellsMem 1#64 ⋆ (Eq (nvByteAt nvTempMeta 1) ⋆
      (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)))) m1 :=
    ⟨_, by simpa only [nvCellsMem, sep_assoc] using hall.1⟩
  obtain ⟨m1, h1⟩ := hex
  refine ⟨m1, Or.inr (Or.inl rfl), rfl, rfl, rfl, Or.inl rfl, ?_⟩
  exact sep_mono_r (fun _ ht =>
    sep_mono (fun _ h => Or.inr (Or.inl ⟨rfl, h⟩))
      (sep_mono_r (fun _ hs => Or.inl ⟨rfl, hs⟩) ht)) h1

private def nvGammaExt : Env := fun nm as bs xs m Q _ =>
  match nm with
  | "lk_inc" =>
    if h1 : as = [i64] then if h2 : bs = [] then
      let o := (h1 ▸ xs).1
      if o = nvTempP ∧ m[nvTempMeta]? = some 1 then (h2 ▸ Q) () (m.insert nvTempMeta 2)
      else (h2 ▸ Q) () m
    else False else False
  | "lk_dec" =>
    if h1 : as = [i64, i64] then if h2 : bs = [i32] then
      let (_, o, ()) := h1 ▸ xs
      if o = nvTempP ∧ m[nvTempMeta]? = some 1 then (h2 ▸ Q) (0#32, ()) (m.insert nvTempMeta 0)
      else (h2 ▸ Q) (0#32, ()) m
    else False else False
  | "lk_tc_set_err" => if h : bs = [] then (h ▸ Q) () m else False
  | "lk_obj_tag" => if h : bs = [i32] then (h ▸ Q) (4#32, ()) m else False
  | "lk_ctor_get" =>
    if h1 : as = [i64, i32] then if h2 : bs = [i64] then
      lkCtorGetSpec (h1 ▸ xs) m (h2 ▸ Q) (fun _ _ _ _ => False)
    else False else False
  | "lk_expr_binder_info" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_expr_has_loose_bvars" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_list_length" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_check_level" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_name_eq" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_env_find_rt" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_to_proj_idx" =>
    if h1 : as = [i64] then if h2 : bs = [i64] then
      let x := (h1 ▸ xs).1
      (h2 ▸ Q) (if (x &&& 1#64) = 0#64 then 0xFFFFFFFFFFFFFFFF#64 else x >>> 1#64, ()) m
    else False else False
  | "lk_box" =>
    if h1 : as = [i64] then if h2 : bs = [i64] then
      let i := (h1 ▸ xs).1
      (h2 ▸ Q) ((i <<< 1#64) ||| 1#64, ()) m
    else False else False
  | "lk_expr_mk_proj" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_mk_sort" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_level_mk_imax" => if h : bs = [i64] then (h ▸ Q) (nvLvl0, ()) m else False
  | "lk_expr_instantiate_lparams" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_cheap_beta_reduce" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_expr_instantiate1" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_expr_instantiate_rev" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_lctx_mk_cdecl_fresh" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_ldecl_fresh" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_pi" => if h : bs = [i64] then (h ▸ Q) (nvConstP, ()) m else False
  | "lk_lctx_validate_fvars" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_tc_vec_next_cap" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_get_app_num_args" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_u64_vec_alloc" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [i64] then
      let (_, d, n, ()) := h1 ▸ xs
      if d = 0#64 ∧ n = 1#64 ∧ m[nvVecMeta]? = some 0 then
        (h2 ▸ Q) (nvVec1, ()) (m.insert nvVecMeta 1)
      else if d = nvVec1 ∧ n = 3#64 ∧ m[nvVecMeta]? = some 1 then
        (h2 ▸ Q) (nvVec2, ()) ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2)
      else (h2 ▸ Q) (0#64, ()) m
    else False else False
  | "lk_tc_u64_vec_free" =>
    if h1 : as = [i64, i64] then if h2 : bs = [] then
      let (_, d, ()) := h1 ▸ xs
      if (d = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨ (d = nvVec2 ∧ m[nvVecMeta]? = some 2) then
        (h2 ▸ Q) () (m.insert nvVecMeta 0)
      else (h2 ▸ Q) () m
    else False else False
  | "lk_tc_obj_vec_free" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [] then
      let (_, d, sz, ()) := h1 ▸ xs
      let m1 :=
        if (d = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨ (d = nvVec2 ∧ m[nvVecMeta]? = some 2) then
          m.insert nvVecMeta 0
        else m
      let m2 :=
        if d ≠ 0#64 ∧ m[nvTempMeta]? = some 1 ∧ nvSliceHasTemp m d sz.toNat then
          m1.insert nvTempMeta 0
        else m1
      (h2 ▸ Q) () m2
    else False else False
  | _ => False

private theorem nv_inv_ptrs {H ext head Δ lps k m} (h : nvInvH H ext head Δ lps k m) :
    (∃ R1, (cell64 nvTc nvTcSt ⋆ R1) m) ∧
    (∃ R2, (cell64 nvTcSt nvRt ⋆ R2) m) ∧
    (∃ R3, (cell64 (nvTcSt + 8#64) nvPool ⋆ R3) m) ∧
    (∃ R4, (cell64 (nvTcSt + 16#64) nvEnvP ⋆ R4) m) ∧
    (∃ ds R5, (cell (t := i32) (nvTc + 32#64) ds ⋆ R5) m) ∧
    (∃ err R6, (cell (t := i32) (nvTc + 72#64) err ⋆ R6) m) := by
  obtain ⟨_, _, _, _, _, hmem⟩ := h
  unfold nvCellsMem at hmem
  simp only [sep_assoc] at hmem
  have peel : ∀ {A B X : Mem 64 → Prop} {mx : Mem 64},
      (A ⋆ B) mx → (∀ m', B m' → ∃ R, (X ⋆ R) m') → ∃ R, (X ⋆ R) mx :=
    fun {A B X mx} hm hk => by
    obtain ⟨m1, m2, hu, hd, hA, hB⟩ := sep_iff.mp hm
    obtain ⟨R, hXR⟩ := hk m2 hB
    exact ⟨A ⋆ R, by
      have t : (A ⋆ (X ⋆ R)) _ := sep_iff.mpr ⟨m1, m2, hu, hd, hA, hXR⟩
      rwa [sep_comm_l] at t⟩
  have p1 : ∃ R, (cell64 nvTc nvTcSt ⋆ R) m := ⟨_, hmem⟩
  have p4 : ∃ R, (cell (t := i32) (nvTc + 32#64) 0#32 ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => ⟨_, h⟩
  have p5 : ∃ R, (cell (t := i32) (nvTc + 72#64) 0#32 ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => ⟨_, h⟩
  have p6 : ∃ R, (cell64 nvTcSt nvRt ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
      ⟨_, h⟩
  have p7 : ∃ R, (cell64 (nvTcSt + 8#64) nvPool ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
      peel h fun _ h => ⟨_, h⟩
  have p8 : ∃ R, (cell64 (nvTcSt + 16#64) nvEnvP ⋆ R) m :=
    peel hmem fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
      peel h fun _ h => peel h fun _ h => ⟨_, h⟩
  exact ⟨p1, p6, p7, p8, ⟨0#32, p4⟩, ⟨0#32, p5⟩⟩

private theorem nv_const_cells {H ext head Δ lps k m} {F : Mem 64 → Prop}
    (hm : (nvInvH H ext head Δ lps k ⋆ F) m) :
    (∃ R0, (cell64 (nvConstP + 8#64) nvNameP ⋆ R0) m) ∧
    (∃ R1, (cell64 (nvConstP + 16#64) 1#64 ⋆ R1) m) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, hmem⟩, hF⟩ := sep_iff.mp hm
  have hm' : (nvCellsMem head ⋆ (nvTempMem H ⋆ nvSlabMem ext ⋆ F)) m := by
    have t : ((nvCellsMem head ⋆ (nvTempMem H ⋆ nvSlabMem ext)) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    simpa only [sep_assoc] using t
  unfold nvCellsMem at hm'
  simp only [sep_assoc] at hm'
  have peel : ∀ {A B X : Mem 64 → Prop} {mx : Mem 64},
      (A ⋆ B) mx → (∀ m', B m' → ∃ R, (X ⋆ R) m') → ∃ R, (X ⋆ R) mx :=
    fun {A B X mx} hm hk => by
    obtain ⟨ma, mb, hua, hda, hA, hB⟩ := sep_iff.mp hm
    obtain ⟨R, hXR⟩ := hk mb hB
    exact ⟨A ⋆ R, by
      have t : (A ⋆ (X ⋆ R)) _ := sep_iff.mpr ⟨ma, mb, hua, hda, hA, hXR⟩
      rwa [sep_comm_l] at t⟩
  refine ⟨peel hm' fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
            peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h => ⟨_, h⟩,
          peel hm' fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
            peel h fun _ h => peel h fun _ h => peel h fun _ h => peel h fun _ h =>
            peel h fun _ h => ⟨_, h⟩⟩

private theorem nv_inv_lctx_save {H ext head Δ lps k m} {F : Mem 64 → Prop}
    (hm : (nvInvH H ext head Δ lps k ⋆ F) m) :
    LiveAnyIn H head ∧
    ∃ sn R, (cell64 (nvTc + 8#64) head ⋆ cell64 (nvTc + 16#64) sn ⋆ R) m ∧
      ∀ H' ext' head' Δ' k' m' (S : BitVec 64 → Prop) (F' : Mem 64 → Prop),
        HeapClosed H S → S head → LkHeapLeOn S H H' →
        (nvInvH H' ext' head' Δ' lps k' ⋆ F') m' →
        LiveAnyIn H' head' ∧
        ∃ oldN R', (cell64 (nvTc + 8#64) head' ⋆ cell64 (nvTc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (nvTc + 8#64) head ⋆ cell64 (nvTc + 16#64) sn ⋆ R') m'' →
            (nvInvH H' ext' head Δ lps k' ⋆ F') m'' := by
  have hsplit : ∀ {Hx extx headx Δx lpsx kx mx} {Fx : Mem 64 → Prop},
      (nvInvH Hx extx headx Δx lpsx kx ⋆ Fx) mx →
      ∃ Rx, (cell64 (nvTc + 8#64) headx ⋆ cell64 (nvTc + 16#64) 0#64 ⋆ Rx) mx ∧
        ∀ m'', (cell64 (nvTc + 8#64) headx ⋆ cell64 (nvTc + 16#64) 0#64 ⋆ Rx) m'' →
          (nvInvH Hx extx headx Δx lpsx kx ⋆ Fx) m'' := by
    intro Hx extx headx Δx lpsx kx mx Fx hmx
    obtain ⟨m1, m2, hu, hd, ⟨hHx, rfl, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hmx
    let Tail : Mem 64 → Prop :=
      cell (t := i32) (nvTc + 32#64) 0#32 ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
      (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆ (cell64 (nvTcSt + 16#64) nvEnvP ⋆
      (cell64 (nvConstP + 8#64) nvNameP ⋆ (cell64 (nvConstP + 16#64) 1#64 ⋆
      ((nvTempMem Hx ⋆ nvSlabMem extx) ⋆ Fx)))))))
    have h0 : (cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) 1#64 ⋆
        (cell64 (nvTc + 16#64) 0#64 ⋆ Tail))) mx := by
      have t : ((nvCellsMem 1#64 ⋆ (nvTempMem Hx ⋆ nvSlabMem extx)) ⋆ Fx) mx :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
      simpa only [nvCellsMem, Tail, sep_assoc] using t
    have h1 : (cell64 (nvTc + 8#64) 1#64 ⋆ cell64 (nvTc + 16#64) 0#64 ⋆
        (cell64 nvTc nvTcSt ⋆ Tail)) mx := by
      rw [← sep_assoc (cell64 (nvTc + 8#64) 1#64) (cell64 (nvTc + 16#64) 0#64),
        sep_comm_l] at h0
      exact h0
    refine ⟨cell64 nvTc nvTcSt ⋆ Tail, h1, fun m'' hm'' => ?_⟩
    have h2 : (cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) 1#64 ⋆
        (cell64 (nvTc + 16#64) 0#64 ⋆ Tail))) m'' := by
      rw [sep_comm_l, sep_assoc] at hm''; exact hm''
    have h3 : ((nvCellsMem 1#64 ⋆ (nvTempMem Hx ⋆ nvSlabMem extx)) ⋆ Fx) m'' := by
      simpa only [nvCellsMem, Tail, sep_assoc] using h2
    exact sep_mono (fun _ h => ⟨hHx, rfl, rfl, rfl, hext, h⟩) h3
  obtain ⟨_, _, _, _, ⟨_, hhead, hΔ, hlps, _, _⟩, _⟩ := sep_iff.mp hm
  subst hhead; subst hΔ; subst hlps
  obtain ⟨R, hR, _⟩ := hsplit hm
  refine ⟨liveAnyIn_one H, 0#64, R, hR, fun H' ext' head' Δ' k' m' _ F' _ _ _ hm' => ?_⟩
  obtain ⟨_, _, _, _, ⟨_, hhead', hΔ', _, _, _⟩, _⟩ := sep_iff.mp hm'
  subst hhead'; subst hΔ'
  obtain ⟨R', hR', hback⟩ := hsplit hm'
  exact ⟨liveAnyIn_one H', 0#64, R', hR', hback⟩

private theorem nv_temp_meta_get_set {H H' : LkHeapMap} {ext head Δ lps k m} {b0 b1 : UInt8}
    {F : Mem 64 → Prop} (hH' : H' = nvH0 ∨ H' = nvH1 ∨ H' = nvH2)
    (hb0 : nvTempMem H = Eq (nvByteAt nvTempMeta b0))
    (hb1 : nvTempMem H' = Eq (nvByteAt nvTempMeta b1))
    (hm : (nvInvH H ext head Δ lps k ⋆ F) m) :
    m[nvTempMeta]? = some b0 ∧ (nvInvH H' ext head Δ lps k ⋆ F) (m.insert nvTempMeta b1) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, rfl, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hm
  rw [hb0] at hmem
  have hmS : (Eq (nvByteAt nvTempMeta b0) ⋆ (nvCellsMem 1#64 ⋆ (nvSlabMem ext ⋆ F))) m := by
    have t : ((nvCellsMem 1#64 ⋆ (Eq (nvByteAt nvTempMeta b0) ⋆ nvSlabMem ext)) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    rw [sep_assoc, sep_assoc, sep_comm_l] at t; exact t
  obtain ⟨hget, hmUpd⟩ := nv_byte_get_set (b1 := b1) hmS
  refine ⟨hget, ?_⟩
  have hmFin : ((nvCellsMem 1#64 ⋆ (Eq (nvByteAt nvTempMeta b1) ⋆ nvSlabMem ext)) ⋆ F)
      (m.insert nvTempMeta b1) := by
    rw [sep_comm_l, ← sep_assoc (Eq (nvByteAt nvTempMeta b1)),
      ← sep_assoc (nvCellsMem 1#64)] at hmUpd
    exact hmUpd
  exact sep_mono (fun _ h => ⟨hH', rfl, rfl, rfl, hext, by rw [hb1]; exact h⟩) hmFin

private theorem nv_h1_ne_h0 : nvH1 ≠ nvH0 := fun h => by
  have h1 := congrFun h nvTempP; rw [nvH1_temp, nvH0_temp] at h1; cases h1

private theorem nv_h2_ne_h0 : nvH2 ≠ nvH0 := fun h => by
  have h1 := congrFun h nvTempP; rw [nvH2_temp, nvH0_temp] at h1; cases h1

private theorem nv_h2_ne_h1 : nvH2 ≠ nvH1 := fun h => by
  have h1 := congrFun h nvTempP; rw [nvH2_temp, nvH1_temp] at h1; cases h1

private theorem nv_tempMem_eq0 : nvTempMem nvH0 = Eq (nvByteAt nvTempMeta 0) := by
  funext m; apply propext
  exact ⟨fun h => by
    rcases h with ⟨_, h⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · exact h
    · exact (nv_h1_ne_h0 hc.symm).elim
    · exact (nv_h2_ne_h0 hc.symm).elim, fun h => Or.inl ⟨rfl, h⟩⟩

private theorem nv_tempMem_eq1 : nvTempMem nvH1 = Eq (nvByteAt nvTempMeta 1) := by
  funext m; apply propext
  exact ⟨fun h => by
    rcases h with ⟨hc, _⟩ | ⟨_, h⟩ | ⟨hc, _⟩
    · exact (nv_h1_ne_h0 hc).elim
    · exact h
    · exact (nv_h2_ne_h1 hc.symm).elim, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩

private theorem nv_tempMem_eq2 : nvTempMem nvH2 = Eq (nvByteAt nvTempMeta 2) := by
  funext m; apply propext
  exact ⟨fun h => by
    rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, h⟩
    · exact (nv_h2_ne_h0 hc).elim
    · exact (nv_h2_ne_h1 hc).elim
    · exact h, fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩

private theorem nv_ext1_ne_empty : allocMapAdd AllocMap.empty nvVec1 1#64 16 ≠ AllocMap.empty :=
  fun h => by have h1 := congrFun h nvVec1; rw [allocMapAdd_lookup_self (by decide)] at h1; cases h1

private theorem nv_ext2_ne_empty : allocMapAdd AllocMap.empty nvVec2 3#64 32 ≠ AllocMap.empty :=
  fun h => by have h1 := congrFun h nvVec2; rw [allocMapAdd_lookup_self (by decide)] at h1; cases h1

private theorem nv_ext2_ne_ext1 :
    allocMapAdd AllocMap.empty nvVec2 3#64 32 ≠ allocMapAdd AllocMap.empty nvVec1 1#64 16 := by
  intro h; have h1 := congrFun h nvVec2
  rw [allocMapAdd_lookup_self (by decide)] at h1
  simp [allocMapAdd, AllocMap.insert, AllocMap.empty, show nvVec2 ≠ nvVec1 by decide] at h1

private theorem nv_slabMem_0 :
    nvSlabMem AllocMap.empty =
      (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) := by
  funext m; apply propext
  exact ⟨fun h => by
    rcases h with ⟨_, h⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · exact h
    · exact (nv_ext1_ne_empty hc.symm).elim
    · exact (nv_ext2_ne_empty hc.symm).elim, fun h => Or.inl ⟨rfl, h⟩⟩

private theorem nv_slabMem_1 :
    nvSlabMem (allocMapAdd AllocMap.empty nvVec1 1#64 16) =
      (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32) := by
  funext m; apply propext
  exact ⟨fun h => by
    rcases h with ⟨hc, _⟩ | ⟨_, h⟩ | ⟨hc, _⟩
    · exact (nv_ext1_ne_empty hc).elim
    · exact h
    · exact (nv_ext2_ne_ext1 hc.symm).elim, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩

private theorem nv_slabMem_2 :
    nvSlabMem (allocMapAdd AllocMap.empty nvVec2 3#64 32) =
      (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) := by
  funext m; apply propext
  exact ⟨fun h => by
    rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, h⟩
    · exact (nv_ext2_ne_empty hc).elim
    · exact (nv_ext2_ne_ext1 hc).elim
    · exact h, fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩

private theorem nv_alloc_fresh_step {H k m} {F : Mem 64 → Prop}
    (hm : (nvInvH H AllocMap.empty 1#64 .empty [] k ⋆ F) m) :
    m[nvVecMeta]? = some 0 ∧
    (nvInvH H (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] k ⋆
      region nvVec1 16 ⋆ F) (m.insert nvVecMeta 1) := by
  obtain ⟨m1, m2, hu, hd, ⟨hH, _, _, _, _, hmem⟩, hF⟩ := sep_iff.mp hm
  rw [nv_slabMem_0] at hmem
  have hmS : (Eq (nvByteAt nvVecMeta 0) ⋆
      (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (region nvVec1 16 ⋆ (region nvVec2 32 ⋆ F))))) m := by
    have t : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)))) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
      sep_comm_l (nvCellsMem 1#64)] at t
    simpa only [sep_assoc] using t
  obtain ⟨hget0, hmUpd⟩ := nv_byte_get_set (b1 := 1) hmS
  refine ⟨hget0, ?_⟩
  have hmFin : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆
      (region nvVec1 16 ⋆ F)) (m.insert nvVecMeta 1) := by
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at hmUpd
    have hA : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        ((Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32) ⋆ (region nvVec1 16 ⋆ F))))
        (m.insert nvVecMeta 1) := by
      refine sep_mono_r (fun _ h1 => ?_) hmUpd
      rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at h1
      refine sep_mono_r (fun _ h2 => ?_) h1
      have h3 : (Eq (nvByteAt nvVecMeta 1) ⋆ (region nvVec2 32 ⋆ (region nvVec1 16 ⋆ F))) _ :=
        sep_mono_r (fun _ h4 => by rw [sep_comm_l (region nvVec1 16)] at h4; exact h4) h2
      rw [← sep_assoc (Eq (nvByteAt nvVecMeta 1))] at h3; exact h3
    simpa only [sep_assoc] using hA
  exact sep_reassoc_l <| sep_mono (fun _ h => ⟨hH, rfl, rfl, rfl, Or.inr (Or.inl rfl),
    by rw [nv_slabMem_1]; exact h⟩) hmFin

private theorem nv_alloc_grow_step {H k sz cap ptrs m} {F : Mem 64 → Prop} (hc : cap ≠ 0#64)
    (hm : (nvInvH H (allocMapAdd AllocMap.empty nvVec1 cap 16) 1#64 .empty [] k ⋆
      u64VecMem nvVec1 sz cap 16 ptrs ⋆ F) m) :
    m[nvVecMeta]? = some 1 ∧
    (nvInvH H (allocMapAdd AllocMap.empty nvVec2 3#64 32) 1#64 .empty [] k ⋆
      u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F)
      ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
  have heqExt1 : allocMapAdd AllocMap.empty nvVec1 cap 16 =
      allocMapAdd AllocMap.empty nvVec1 1#64 16 := by
    simp [allocMapAdd, hc, show (1#64 : BitVec 64) ≠ 0#64 by decide]
  rw [heqExt1] at hm
  obtain ⟨m1, m2, hu, hd, hIV, hF⟩ := sep_iff.mp hm
  obtain ⟨mI, mV, huI, hdI, ⟨hH, _, _, _, _, hmemI⟩, hV⟩ := sep_iff.mp hIV
  have hV' := hV
  simp only [u64VecMem, hc, ↓reduceIte] at hV'
  rcases hV' with ⟨_, _, hlen, hszLe, _, _, _, hcap16, _, _⟩
  obtain ⟨bs1, hbs1Len, hbs1Take, hbytes1⟩ := u64VecMem_to_bytes hc hV
  rw [nv_slabMem_1] at hmemI
  let R0 : Mem 64 → Prop := nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ F)
  have hmA : (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆ (region nvVec2 32 ⋆ R0))) m := by
    have t0 : (((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆ bytes nvVec1 bs1) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mI, mV, huI, hdI, hmemI, hbytes1⟩, hF⟩
    have t1 : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆ (region nvVec2 32 ⋆ F))))) m := by
      rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_comm_l (region nvVec2 32)] at t0
      simpa only [sep_assoc] using t0
    rw [sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at t1
    have t2 : (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆
        (region nvVec2 32 ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ F))))) m := by
      refine sep_mono_r (fun _ hx => ?_) t1
      rw [sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at hx
      refine sep_mono_r (fun _ hy => ?_) hx
      rw [sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at hy
      exact hy
    exact t2
  have hget1 : m[nvVecMeta]? = some 1 := (nv_byte_get_set (b1 := 1) hmA).1
  refine ⟨hget1, ?_⟩
  have hmB : (bytes nvVec1 bs1 ⋆ (region nvVec2 32 ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ R0))) m := by
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at hmA
    refine sep_mono_r (fun _ hx => ?_) hmA
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at hx; exact hx
  have hmSplit : (bytes nvVec1 bs1 ⋆ (region nvVec2 16 ⋆
      (region (nvVec2 + 16#64) 16 ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ R0)))) m := by
    refine sep_mono_r (fun _ hx => ?_) hmB
    have hsp : region nvVec2 32 = (region nvVec2 16 ⋆ region (nvVec2 + BitVec.ofNat 64 16) 16) :=
      region_split (a := nvVec2) (n1 := 16) (n2 := 16) (by decide)
    rw [hsp, sep_assoc] at hx; exact hx
  obtain ⟨ma, mb, hua, hda, hba, hmb⟩ := sep_iff.mp hmSplit
  obtain ⟨mc, md, huc, hdc, ⟨bs2a, hbs2aLen, hbc⟩, hmd⟩ := sep_iff.mp hmb
  have hmPre : (bytes nvVec1 bs1 ⋆ (bytes nvVec2 bs2a ⋆
      (region (nvVec2 + 16#64) 16 ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ R0)))) m :=
    sep_iff.mpr ⟨ma, mb, hua, hda, hba, sep_iff.mpr ⟨mc, md, huc, hdc, hbc.symm, hmd⟩⟩
  have hmCopied := nv_copy16_sep hbs1Len hbs2aLen hmPre
  have hmMeta1 : (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆
      (bytes nvVec2 bs1 ⋆ (region (nvVec2 + 16#64) 16 ⋆ R0)))) (nvCopyAt m m nvVec1 nvVec2 16) := by
    have t := hmCopied
    rw [sep_comm_l (region (nvVec2 + 16#64) 16), sep_comm_l (bytes nvVec2 bs1),
      sep_comm_l (bytes nvVec1 bs1)] at t
    exact t
  have hmMeta2 := (nv_byte_get_set (b1 := 2) hmMeta1).2
  have hmVec2 : (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆
      (Eq (nvByteAt nvVecMeta 2) ⋆ (region nvVec1 16 ⋆ R0)))
      ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
    have h1 : ((bytes nvVec2 bs1 ⋆ region (nvVec2 + 16#64) 16) ⋆
        (Eq (nvByteAt nvVecMeta 2) ⋆ (region nvVec1 16 ⋆ R0)))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      have t1 : (Eq (nvByteAt nvVecMeta 2) ⋆ (region nvVec1 16 ⋆
          ((bytes nvVec2 bs1 ⋆ region (nvVec2 + 16#64) 16) ⋆ R0)))
          ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
        refine sep_mono_r (fun _ hx => sep_mono (fun _ (h1 : bytes nvVec1 bs1 _) =>
          ⟨bs1, hbs1Len, h1.symm⟩) ?_) hmMeta2
        refine sep_mono_r (fun _ hy => ?_) hx; rw [← sep_assoc] at hy; exact hy
      rw [sep_comm_l (region nvVec1 16), sep_comm_l (Eq (nvByteAt nvVecMeta 2))] at t1
      exact t1
    refine sep_mono (fun mx hmx => ?_) h1
    have hsz8 : sz.toNat * 8 ≤ 16 := by omega
    have hsp1 : bytes nvVec2 bs1 =
        (bytes nvVec2 (bs1.take (sz.toNat * 8)) ⋆
          bytes (nvVec2 + BitVec.ofNat 64 (sz.toNat * 8)) (bs1.drop (sz.toNat * 8))) := by
      have hcat : bs1.take (sz.toNat * 8) ++ bs1.drop (sz.toNat * 8) = bs1 :=
        List.take_append_drop _ _
      have hlt : (bs1.take (sz.toNat * 8)).length = sz.toNat * 8 := by
        rw [List.length_take, hbs1Len]; omega
      have hb := bytes_append_split nvVec2 (bs1.take (sz.toNat * 8)) (bs1.drop (sz.toNat * 8))
        (sz.toNat * 8) hlt (by rw [hcat, hbs1Len]; decide)
      rwa [hcat] at hb
    rw [hsp1, hbs1Take, sep_assoc] at hmx
    have hjoin : (bytes nvVec2 (bytesOf (t := i64) ptrs) ⋆
        region (nvVec2 + BitVec.ofNat 64 (sz.toNat * 8)) (32 - sz.toNat * 8)) mx := by
      refine sep_mono_r (fun my hmy => ?_) hmx
      have hr : (region (nvVec2 + BitVec.ofNat 64 (sz.toNat * 8)) (16 - sz.toNat * 8) ⋆
          region (nvVec2 + 16#64) 16) my :=
        sep_mono (fun _ hd => ⟨bs1.drop (sz.toNat * 8), by rw [List.length_drop, hbs1Len], hd.symm⟩)
          hmy
      have haddr : nvVec2 + 16#64 =
          nvVec2 + BitVec.ofNat 64 (sz.toNat * 8) + BitVec.ofNat 64 (16 - sz.toNat * 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [haddr, ← region_split (by omega), show (16 - sz.toNat * 8) + 16 = 32 - sz.toNat * 8
        by omega] at hr
      exact hr
    simp only [u64VecMem, show (3#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    have hszLe3 : sz.toNat ≤ (3#64 : BitVec 64).toNat := by
      have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
      omega
    refine ⟨by decide, by decide, hlen, hszLe3, by decide, by decide, by decide, by decide,
      by decide, ?_⟩
    rw [array64_eq_bytes nvVec2 ptrs (by omega), bv_mul8_eq_ofNat (by omega)]
    exact hjoin
  have hmFin : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆
      (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F))
      ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
    have t1 : (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆
        ((Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) ⋆
          (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ F))))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      refine sep_mono_r (fun _ hx => ?_) hmVec2
      rw [← sep_assoc] at hx; exact hx
    rw [sep_comm_l (u64VecMem nvVec2 sz 3#64 32 ptrs)] at t1
    have t2 : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        ((Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) ⋆
          (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F))))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      have t1' : ((Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) ⋆
          (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F))))
          ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
        refine sep_mono_r (fun _ hx => ?_) t1
        rw [sep_comm_l (u64VecMem nvVec2 sz 3#64 32 ptrs)] at hx
        refine sep_mono_r (fun _ hy => ?_) hx
        rw [sep_comm_l (u64VecMem nvVec2 sz 3#64 32 ptrs)] at hy; exact hy
      rw [sep_comm_l (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16)] at t1'
      refine sep_mono_r (fun _ hx => ?_) t1'
      rw [sep_comm_l (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16)] at hx; exact hx
    simpa only [sep_assoc] using t2
  exact sep_reassoc_l <| sep_mono (fun _ h => ⟨hH, rfl, rfl, rfl, Or.inr (Or.inr rfl),
    by rw [nv_slabMem_2]; exact h⟩) hmFin

private theorem nv_free_common {H extBase head Δ lps k data sz cap capB ptrs m} {F : Mem 64 → Prop}
    (hnone : cap ≠ 0#64 → extBase data = none)
    (hm : (nvInvH H (allocMapAdd extBase data cap capB) head Δ lps k ⋆
      u64VecMem data sz cap capB ptrs ⋆ F) m) :
    ∃ m',
      m' = (if (data = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨ (data = nvVec2 ∧ m[nvVecMeta]? = some 2)
            then m.insert nvVecMeta 0 else m) ∧
      (nvInvH H extBase head Δ lps k ⋆ F) m' := by
  obtain ⟨m1, m2, hu, hd, hIV, hF⟩ := sep_iff.mp hm
  obtain ⟨mI, mV, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hV⟩ := sep_iff.mp hIV
  by_cases hc0 : cap = 0#64
  · subst hc0
    rw [allocMapAdd_zero] at hext hmemI
    simp only [u64VecMem, ↓reduceIte] at hV
    rcases hV with ⟨rfl, _, _, hEmp⟩
    have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
    have hmI : mI = m1 := by
      rw [← huI]; apply Std.ExtHashMap.ext_getElem?; intro a
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
    subst hmI
    refine ⟨m, by simp [show (0#64 : BitVec 64) ≠ nvVec1 by decide,
      show (0#64 : BitVec 64) ≠ nvVec2 by decide],
      sep_iff.mpr ⟨mI, m2, hu, hd, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hF⟩⟩
  · have hneEmp : allocMapAdd extBase data cap capB ≠ AllocMap.empty := fun heq => by
      have h1 := congrFun heq data; rw [allocMapAdd_lookup_self hc0] at h1; cases h1
    rcases hext.resolve_left hneEmp with heq1 | heq2
    · have hdata : data = nvVec1 ∧ capB = 16 := by
        have h1 := congrFun heq1 data; rw [allocMapAdd_lookup_self hc0] at h1
        simp only [allocMapAdd, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte,
          AllocMap.insert, AllocMap.empty] at h1
        by_cases hdV : data = nvVec1
        · subst hdV; simp only [↓reduceIte, Option.some.injEq] at h1; exact ⟨rfl, h1⟩
        · simp [hdV] at h1
      rcases hdata with ⟨rfl, rfl⟩
      have hextB : extBase = AllocMap.empty := by
        have h1 := congrArg (fun a => a.erase nvVec1) heq1
        have ha1 := allocMapAdd_erase_self (ext := extBase) (data := nvVec1) (cap := cap)
          (capB := 16) hnone
        rw [ite_eq_right hc0] at ha1
        have ha2 := allocMapAdd_erase_self (ext := AllocMap.empty) (data := nvVec1) (cap := 1#64)
          (capB := 16) (fun _ => rfl)
        rw [ite_eq_right (by decide)] at ha2
        rw [ha1, ha2] at h1; exact h1
      subst hextB
      have hreg : region nvVec1 16 mV := nv_u64VecMem_to_region hc0 hV
      rw [heq1, nv_slabMem_1] at hmemI
      have hmS : (Eq (nvByteAt nvVecMeta 1) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
          (region nvVec1 16 ⋆ (region nvVec2 32 ⋆ F))))) m := by
        have t0 : (((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆ region nvVec1 16) ⋆ F) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mI, mV, huI, hdI, hmemI, hreg⟩, hF⟩
        rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_comm_l (region nvVec2 32),
          sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at t0
        simpa only [sep_assoc] using t0
      obtain ⟨hget1, hmUpd⟩ := nv_byte_get_set (b1 := 0) hmS
      refine ⟨m.insert nvVecMeta 0, by simp [hget1], ?_⟩
      have hmFin : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
          (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)))) ⋆ F)
          (m.insert nvVecMeta 0) := by
        rw [sep_comm_l (Eq (nvByteAt nvVecMeta 0))] at hmUpd
        have hA : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            ((Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) ⋆ F)))
            (m.insert nvVecMeta 0) := by
          refine sep_mono_r (fun _ h1 => ?_) hmUpd
          rw [sep_comm_l (Eq (nvByteAt nvVecMeta 0))] at h1
          refine sep_mono_r (fun _ h2 => ?_) h1
          rw [← sep_assoc (region nvVec1 16), ← sep_assoc (Eq (nvByteAt nvVecMeta 0))] at h2
          exact h2
        simpa only [sep_assoc] using hA
      exact sep_mono (fun _ h =>
        ⟨hH, rfl, rfl, rfl, Or.inl rfl, by rw [nv_slabMem_0]; exact h⟩) hmFin
    · have hdata : data = nvVec2 ∧ capB = 32 := by
        have h1 := congrFun heq2 data; rw [allocMapAdd_lookup_self hc0] at h1
        simp only [allocMapAdd, show (3#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte,
          AllocMap.insert, AllocMap.empty] at h1
        by_cases hdV : data = nvVec2
        · subst hdV; simp only [↓reduceIte, Option.some.injEq] at h1; exact ⟨rfl, h1⟩
        · simp [hdV] at h1
      rcases hdata with ⟨rfl, rfl⟩
      have hextB : extBase = AllocMap.empty := by
        have h1 := congrArg (fun a => a.erase nvVec2) heq2
        have ha1 := allocMapAdd_erase_self (ext := extBase) (data := nvVec2) (cap := cap)
          (capB := 32) hnone
        rw [ite_eq_right hc0] at ha1
        have ha2 := allocMapAdd_erase_self (ext := AllocMap.empty) (data := nvVec2) (cap := 3#64)
          (capB := 32) (fun _ => rfl)
        rw [ite_eq_right (by decide)] at ha2
        rw [ha1, ha2] at h1; exact h1
      subst hextB
      have hreg : region nvVec2 32 mV := nv_u64VecMem_to_region hc0 hV
      rw [heq2, nv_slabMem_2] at hmemI
      have hmS : (Eq (nvByteAt nvVecMeta 2) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
          (region nvVec1 16 ⋆ (region nvVec2 32 ⋆ F))))) m := by
        have t0 : (((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆ region nvVec2 32) ⋆ F) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mI, mV, huI, hdI, hmemI, hreg⟩, hF⟩
        rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc,
          sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at t0
        simpa only [sep_assoc] using t0
      obtain ⟨hget2, hmUpd⟩ := nv_byte_get_set (b1 := 0) hmS
      refine ⟨m.insert nvVecMeta 0, by simp [hget2], ?_⟩
      have hmFin : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
          (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)))) ⋆ F)
          (m.insert nvVecMeta 0) := by
        rw [sep_comm_l (Eq (nvByteAt nvVecMeta 0))] at hmUpd
        have hA : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            ((Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) ⋆ F)))
            (m.insert nvVecMeta 0) := by
          refine sep_mono_r (fun _ h1 => ?_) hmUpd
          rw [sep_comm_l (Eq (nvByteAt nvVecMeta 0))] at h1
          refine sep_mono_r (fun _ h2 => ?_) h1
          rw [← sep_assoc (region nvVec1 16), ← sep_assoc (Eq (nvByteAt nvVecMeta 0))] at h2
          exact h2
        simpa only [sep_assoc] using hA
      exact sep_mono (fun _ h =>
        ⟨hH, rfl, rfl, rfl, Or.inl rfl, by rw [nv_slabMem_0]; exact h⟩) hmFin

private theorem nv_dec_step_of_dropSafe {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hH : H = nvH0 ∨ H = nvH1 ∨ H = nvH2) (hDrop : LkDecDropSafe H S o) :
    (o = nvTempP ∧ H = nvH1 → LkDecStep S o nvH1 nvH0) ∧
    (¬ (o = nvTempP ∧ H = nvH1) → LkDecStep S o H H) := by
  refine ⟨fun ⟨ho, hEq⟩ => ?_, fun hnot => ?_⟩
  · subst ho; subst hEq
    rcases hDrop with h0 | hsc | ⟨obj, hop, hgt⟩ | ⟨eo, steps, hop, _, hwork⟩
    · exact absurd h0 (by decide)
    · exact absurd hsc (by decide)
    · rw [nvH1_temp] at hop; cases hop
      rcases hgt with ⟨hgt1, _⟩ | hst
      · exact absurd hgt1 (by decide)
      · exact absurd hst (by decide)
    · rw [nvH1_temp] at hop; cases hop
      cases steps with
      | zero =>
        simp only [LkWorklistDropOomSafe, LkDecChildrenOomPost, nvObjTemp,
          LkObjPayload.children] at hwork
        obtain ⟨_, _, hst⟩ := hwork
        rwa [nvH1_erase_temp] at hst
      | succ _ =>
        simp only [LkWorklistDropOomSafe, LkDecChildrenOomPost, nvObjTemp,
          LkObjPayload.children] at hwork
        rcases hwork with ⟨_, _, hst⟩ | ⟨_, _, _, hq, _, _⟩
        · rwa [nvH1_erase_temp] at hst
        · simp at hq
  · cases ho : H o with
    | none => exact lkDecStep_of_noop ho
    | some obj =>
      rcases nvH_cases hH ho with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
      · exact lkDecStep_of_stuck ho rfl
      · exact lkDecStep_of_stuck ho rfl
      · exact lkDecStep_of_stuck ho rfl
      · exact (hnot ⟨rfl, h1⟩).elim
      · exact lkDecStep_of_stuck ho rfl

private theorem nv_handles_step_all {S : BitVec 64 → Prop} :
    ∀ {ptrs : List (BitVec 64)} {H : LkHeapMap},
      (H = nvH0 ∨ H = nvH1 ∨ H = nvH2) →
      LkHandlesSafeR nvInvBase H S ptrs →
      ∃ H', (H = nvH1 ∧ nvTempP ∈ ptrs → H' = nvH0) ∧
        (¬ (H = nvH1 ∧ nvTempP ∈ ptrs) → H' = H) ∧
        LkHandlesStep nvInvBase S ptrs H H'
  | [], H, _, _ => ⟨H, (fun ⟨_, hc⟩ => by cases hc), fun _ => rfl, .nil⟩
  | o :: rest, H, hH, hSafe => by
    have ⟨hwfH, hndH⟩ := nvH_wf hH
    have hDrop := lkHandlesSafeR_head_dropSafe hwfH hndH hSafe
    have ⟨hFree, hKeep⟩ := nv_dec_step_of_dropSafe hH hDrop
    by_cases hHit : o = nvTempP ∧ H = nvH1
    · rcases hHit with ⟨rfl, rfl⟩
      have hst : LkDecStep (HeapReach nvH1 (fun p => S p ∨ nvInvBase nvH1 p ∨ p ∈ rest))
          nvTempP nvH1 nvH0 := hFree ⟨rfl, rfl⟩
      have ⟨hwf0, hnd0⟩ := nvH_wf (Or.inl rfl)
      have hRest := lkHandlesSafeR_step_tail hwfH hndH hwf0 hnd0 hSafe hst
      obtain ⟨H', _, hKeep', hRec⟩ := nv_handles_step_all (Or.inl rfl) hRest
      have hEq : H' = nvH0 := hKeep' fun ⟨hc, _⟩ => nv_h1_ne_h0 hc.symm
      subst hEq
      exact ⟨nvH0, fun _ => rfl, fun h => (h ⟨rfl, List.mem_cons_self⟩).elim,
        .cons hwfH hndH hst hwf0 hnd0 hRec⟩
    · have hst : LkDecStep (HeapReach H (fun p => S p ∨ nvInvBase H p ∨ p ∈ rest)) o H H :=
        hKeep hHit
      have hRest := lkHandlesSafeR_step_tail hwfH hndH hwfH hndH hSafe hst
      obtain ⟨H', h1', h2', hRec⟩ := nv_handles_step_all hH hRest
      refine ⟨H', fun ⟨h1, hmem⟩ => ?_, fun hnot => ?_, .cons hwfH hndH hst hwfH hndH hRec⟩
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact (hHit ⟨rfl, h1⟩).elim
        · exact h1' ⟨h1, htl⟩
      · exact h2' fun ⟨h1, htl⟩ => hnot ⟨h1, List.mem_cons_of_mem _ htl⟩

private theorem nv_u64VecAlloc_grow_ok :
    ∀ H extBase head Δ lps k data sz cap capB ptrs ncap m (F : Mem 64 → Prop) (Q : Post t1),
      (cap ≠ 0#64 → extBase data = none) →
      (nvInvH H (allocMapAdd extBase data cap capB) head Δ lps k ⋆
        u64VecMem data sz cap capB ptrs ⋆ F) m →
      cap.toNat < ncap.toNat → ncap.toNat * 8 < 2 ^ 64 →
      (∀ raw m',
        (raw = 0#64 →
          (nvInvH H (allocMapAdd extBase data cap capB) head Δ lps k ⋆
            u64VecMem data sz cap capB ptrs ⋆ F) m') →
        (raw ≠ 0#64 → ∃ newCapB,
          ncap.toNat * 8 ≤ newCapB ∧ newCapB ≤ max capB (allocCap (ncap.toNat * 8)) ∧
          16 ≤ newCapB ∧ newCapB % 16 = 0 ∧ extBase raw = none ∧
          (nvInvH H (allocMapAdd extBase raw ncap newCapB) head Δ lps k ⋆
            u64VecMem raw sz ncap newCapB ptrs ⋆ F) m') →
        Q (raw, ()) m') →
      nvGammaExt "lk_tc_u64_vec_alloc" t3 t1 (nvRt, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  intro H extBase head Δ lps k data sz cap capB ptrs ncap m F Q hnone hm _ _ hQ
  dsimp only [nvGammaExt]
  by_cases hcan1 : data = 0#64 ∧ ncap = 1#64 ∧ m[nvVecMeta]? = some 0
  · rcases hcan1 with ⟨rfl, rfl, hget0⟩
    rw [ite_eq_left ⟨rfl, rfl, hget0⟩]
    obtain ⟨m1, m2, hu, hd, hIV, hF⟩ := sep_iff.mp hm
    obtain ⟨mI, mV, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hV⟩ := sep_iff.mp hIV
    have hc0 : cap = 0#64 := by
      by_cases hc : cap = 0#64
      · exact hc
      · simp only [u64VecMem, hc, ↓reduceIte] at hV; exact absurd rfl hV.1
    subst hc0
    rw [allocMapAdd_zero] at hext hmemI
    simp only [u64VecMem, ↓reduceIte] at hV
    rcases hV with ⟨_, rfl, rfl, hEmp⟩
    have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
    have hmI : mI = m1 := by
      rw [← huI]; apply Std.ExtHashMap.ext_getElem?; intro a
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
    subst hmI
    have hemp : extBase = AllocMap.empty := by
      rcases hext with rfl | heq1 | heq2
      · rfl
      · exfalso; rw [heq1, nv_slabMem_1] at hmemI
        have hmMeta : (Eq (nvByteAt nvVecMeta 1) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            (region nvVec2 32 ⋆ F)))) m := by
          have t : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
              (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆ F) m :=
            sep_iff.mpr ⟨mI, m2, hu, hd, hmemI, hF⟩
          rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
            sep_comm_l (nvCellsMem 1#64)] at t; exact t
        have h1 := (nv_byte_get_set (b1 := 1) hmMeta).1; rw [h1] at hget0; cases hget0
      · exfalso; rw [heq2, nv_slabMem_2] at hmemI
        have hmMeta : (Eq (nvByteAt nvVecMeta 2) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            (region nvVec1 16 ⋆ F)))) m := by
          have t : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
              (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆ F) m :=
            sep_iff.mpr ⟨mI, m2, hu, hd, hmemI, hF⟩
          rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
            sep_comm_l (nvCellsMem 1#64)] at t; exact t
        have h2 := (nv_byte_get_set (b1 := 2) hmMeta).1; rw [h2] at hget0; cases hget0
    subst hemp
    have hmInv : (nvInvH H AllocMap.empty 1#64 .empty [] k ⋆ F) m :=
      sep_iff.mpr ⟨mI, m2, hu, hd, ⟨hH, rfl, rfl, rfl, Or.inl rfl, hmemI⟩, hF⟩
    obtain ⟨_, hmStep⟩ := nv_alloc_fresh_step hmInv
    refine hQ nvVec1 (m.insert nvVecMeta 1) (fun h => by cases h) fun _ =>
      ⟨16, by decide, by
        rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, show allocCap 8 = 16 by decide]
        exact Nat.le_max_right _ _, by decide, by decide, rfl, ?_⟩
    have h1 : ((region nvVec1 16 ⋆ F) ⋆
        nvInvH H (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] k)
        (m.insert nvVecMeta 1) := by rw [sep_comm]; exact sep_reassoc_r hmStep
    have h2 : ((u64VecMem nvVec1 0#64 1#64 16 [] ⋆ F) ⋆
        nvInvH H (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] k)
        (m.insert nvVecMeta 1) := by
      refine sep_mono (fun _ hRF => sep_mono (fun _ hR => ?_) hRF) h1
      simp only [u64VecMem, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
      exact ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide,
        by decide, by simpa [array64_nil, emp_sep] using hR⟩
    rw [sep_comm] at h2; exact sep_reassoc_l h2
  · rw [ite_eq_right hcan1]
    by_cases hcan2 : data = nvVec1 ∧ ncap = 3#64 ∧ m[nvVecMeta]? = some 1
    · rcases hcan2 with ⟨rfl, rfl, hget1⟩
      rw [ite_eq_left ⟨rfl, rfl, hget1⟩]
      obtain ⟨m1, m2, hu, hd, hIV, hF⟩ := sep_iff.mp hm
      obtain ⟨mI, mV, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hV⟩ := sep_iff.mp hIV
      have hcNe0 : cap ≠ 0#64 := fun hc => by
        subst hc; simp only [u64VecMem, ↓reduceIte] at hV; exact absurd hV.1 (by decide)
      have heq1 : allocMapAdd extBase nvVec1 cap capB =
          allocMapAdd AllocMap.empty nvVec1 1#64 16 := by
        rcases hext with hemp | h1 | h2
        · exfalso; have h := congrFun hemp nvVec1; rw [allocMapAdd_lookup_self hcNe0] at h
          cases h
        · exact h1
        · exfalso; rw [h2, nv_slabMem_2] at hmemI
          have hmMeta : (Eq (nvByteAt nvVecMeta 2) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
              (region nvVec1 16 ⋆ (u64VecMem nvVec1 sz cap capB ptrs ⋆ F))))) m := by
            have t : (((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
                (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆
                u64VecMem nvVec1 sz cap capB ptrs) ⋆ F) m :=
              sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨mI, mV, huI, hdI, hmemI, hV⟩, hF⟩
            rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
              sep_comm_l (nvCellsMem 1#64)] at t; exact t
          have h2' := (nv_byte_get_set (b1 := 2) hmMeta).1; rw [h2'] at hget1; cases hget1
      have hcapB16 : capB = 16 := by
        have h := congrFun heq1 nvVec1
        rw [allocMapAdd_lookup_self hcNe0, allocMapAdd_lookup_self (by decide)] at h
        cases h; rfl
      subst hcapB16
      have hextB : extBase = AllocMap.empty := by
        have h1 := congrArg (fun a => a.erase nvVec1) heq1
        have ha1 := allocMapAdd_erase_self (ext := extBase) (data := nvVec1) (cap := cap)
          (capB := 16) hnone
        rw [ite_eq_right hcNe0] at ha1
        have ha2 := allocMapAdd_erase_self (ext := AllocMap.empty) (data := nvVec1)
          (cap := 1#64) (capB := 16) (fun _ => rfl)
        rw [ite_eq_right (by decide)] at ha2
        rw [ha1, ha2] at h1; exact h1
      subst hextB
      obtain ⟨_, hmGrow⟩ := nv_alloc_grow_step hcNe0 hm
      refine hQ nvVec2 ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2)
        (fun h => by cases h) fun _ =>
        ⟨32, by decide, by
          rw [show (3#64 : BitVec 64).toNat * 8 = 24 by decide, show allocCap 24 = 32 by decide]
          exact Nat.le_max_right _ _, by decide, by decide, rfl, hmGrow⟩
    · rw [ite_eq_right hcan2]; exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)

private theorem nv_objVecFree_ok :
    ∀ H extBase head Δ lps k data sz cap capB ptrs m (S : BitVec 64 → Prop) (F : Mem 64 → Prop)
      (Q : Post []),
      (cap ≠ 0#64 → extBase data = none) →
      LkHandlesSafeR nvInvBase H (fun p => S p ∨ p = head) ptrs →
      (nvInvH H (allocMapAdd extBase data cap capB) head Δ lps k ⋆
        u64VecMem data sz cap capB ptrs ⋆ F) m →
      (∀ H' m', LkHandlesStep nvInvBase (fun p => S p ∨ p = head) ptrs H H' →
        (nvInvH H' extBase head Δ lps k ⋆ F) m' → Q () m') →
      nvGammaExt "lk_tc_obj_vec_free" t3 [] (nvRt, data, sz, ()) m Q (fun _ _ _ _ => False) := by
  intro H extBase head Δ lps k data sz cap capB ptrs m S F Q hnone hSafe hm hQ
  dsimp only [nvGammaExt]
  obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hIV
  obtain ⟨m1, hm1Eq, hm1⟩ := nv_free_common hnone hm
  obtain ⟨H', hH'Hit, hH'Keep, hStep⟩ := nv_handles_step_all hH hSafe
  by_cases hc0 : cap = 0#64
  · subst hc0
    obtain ⟨_, _, _, _, _, hV⟩ := sep_iff.mp hIV
    simp only [u64VecMem, ↓reduceIte] at hV
    rcases hV with ⟨rfl, rfl, rfl, _⟩
    have hEqH : H' = H := hH'Keep fun ⟨_, hc⟩ => by cases hc
    cases hEqH
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [← hm1Eq]; exact hQ H m1 hStep hm1
  · have hdataNe0 : data ≠ 0#64 := by
      obtain ⟨_, _, _, _, _, hV⟩ := sep_iff.mp hIV
      simp only [u64VecMem, hc0, ↓reduceIte] at hV; exact hV.1
    have hslice : nvSliceHasTemp m data sz.toNat = decide (nvTempP ∈ ptrs) := by
      have hmV : (u64VecMem data sz cap capB ptrs ⋆
          (nvInvH H (allocMapAdd extBase data cap capB) head Δ lps k ⋆ F)) m := by
        have t := sep_reassoc_r hm
        rw [sep_comm_l (nvInvH H (allocMapAdd extBase data cap capB) head Δ lps k)] at t
        exact t
      exact nv_sliceHasTemp_iff hc0 hmV
    rw [hslice]
    by_cases hHit : H = nvH1 ∧ nvTempP ∈ ptrs
    · rcases hHit with ⟨rfl, hmem⟩
      have hEqH : H' = nvH0 := hH'Hit ⟨rfl, hmem⟩
      subst hEqH
      have hget1_m : m[nvTempMeta]? = some 1 :=
        (nv_temp_meta_get_set (H' := nvH1) (Or.inr (Or.inl rfl)) nv_tempMem_eq1 nv_tempMem_eq1
          (sep_reassoc_r hm)).1
      obtain ⟨_, hm2⟩ := nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl)
        nv_tempMem_eq1 nv_tempMem_eq0 hm1
      have hcond : data ≠ 0#64 ∧ m[nvTempMeta]? = some 1 ∧ decide (nvTempP ∈ ptrs) = true :=
        ⟨hdataNe0, hget1_m, decide_eq_true hmem⟩
      rw [ite_eq_left hcond, ← hm1Eq]
      exact hQ nvH0 (m1.insert nvTempMeta 0) hStep hm2
    · have hEqH : H' = H := hH'Keep hHit
      cases hEqH
      have hnotCond : ¬ (data ≠ 0#64 ∧ m[nvTempMeta]? = some 1 ∧
          decide (nvTempP ∈ ptrs) = true) := by
        intro ⟨_, hget1, hdec⟩
        have hmem := of_decide_eq_true hdec
        rcases hH with rfl | rfl | rfl
        · have h0 := (nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl) nv_tempMem_eq0
            nv_tempMem_eq0 (sep_reassoc_r hm)).1
          rw [h0] at hget1; cases hget1
        · exact hHit ⟨rfl, hmem⟩
        · have h2 := (nv_temp_meta_get_set (H' := nvH2) (Or.inr (Or.inr rfl)) nv_tempMem_eq2
            nv_tempMem_eq2 (sep_reassoc_r hm)).1
          rw [h2] at hget1; cases hget1
      rw [ite_eq_right hnotCond, ← hm1Eq]
      exact hQ H m1 hStep hm1

private def nv_lower_ext :
    TcInferLowerExt nvEnv {} nvTc nvRt nvInvH nvInvBase nvDen nvGammaExt :=
  { tcSt := nvTcSt, pool := nvPool, envP := nvEnvP, lpsDecl := []
    invHeap := fun H => H = nvH0 ∨ H = nvH1 ∨ H = nvH2
    denLvls := fun _ p us => p = 1#64 ∧ us = []
    denCInfo := fun _ _ _ => False
    denIndVal := fun _ _ _ => False, denDefnVal := fun _ _ _ => False
    invH_heap := fun _ _ _ _ _ _ _ h => h.1
    invH_wf := fun _ _ _ _ _ _ _ ⟨hH, hhd, _, _, _, _⟩ =>
      let ⟨hwf, hnd⟩ := nvH_wf hH; ⟨hwf, hnd, hhd ▸ liveAnyIn_one _⟩
    invH_lps := fun _ _ _ _ _ _ _ h => h.2.2.2.1
    invH_ctx_wf := fun _ _ _ _ _ _ _ ⟨_, _, hΔ, _, _, _⟩ => hΔ ▸ .nil
    den_levelEquiv := fun _ _ _ _ _ ⟨hH, hp, he1⟩ heq => by
      subst he1; cases heq with | const _ hrel =>
      cases hrel; exact ⟨hH, hp, rfl⟩
    denExpr_mono_on := fun hle _ hS ⟨⟨o, hH, hpay, htag⟩, hp, he⟩ => by
      subst hp; obtain ⟨o', h', hp', ht', _, _⟩ := hle nvConstP o hS hH
      exact ⟨⟨o', h', hp'.trans hpay, ht'.trans htag⟩, rfl, he⟩
    denLevel_mono_on := fun hle _ hS ⟨⟨o, hH, hpay, htag⟩, hp, hlu⟩ => by
      subst hp; obtain ⟨o', h', hp', ht', _, _⟩ := hle nvLvl0 o hS hH
      exact ⟨⟨o', h', hp'.trans hpay, ht'.trans htag⟩, rfl, hlu⟩
    denName_mono_on := fun hle _ hS ⟨⟨o, hH, hpay, htag⟩, hp, hnm⟩ => by
      subst hp; obtain ⟨o', h', hp', ht', _, _⟩ := hle nvNameP o hS hH
      exact ⟨⟨o', h', hp'.trans hpay, ht'.trans htag⟩, rfl, hnm⟩
    denNat_mono_on := fun _ _ h => h
    denLps_mono_on := fun _ _ _ h => h
    denLvls_mono_on := fun _ _ _ h => h
    denCInfo_mono_on := fun _ _ _ h => False.elim h
    denExpr_liveAny := fun ⟨⟨o, hH, _, _⟩, hp, _⟩ => Or.inr (Or.inr ⟨o, hp ▸ hH⟩)
    denLevel_liveAny := fun ⟨⟨o, hH, _, _⟩, hp, _⟩ => Or.inr (Or.inr ⟨o, hp ▸ hH⟩)
    denName_liveAny := fun ⟨⟨o, hH, _, _⟩, hp, _⟩ => Or.inr (Or.inr ⟨o, hp ▸ hH⟩)
    denExpr_app_children := fun ⟨_, _, h⟩ => by cases h
    denExpr_appNumArgs_lt := fun _ ⟨_, _, h⟩ => by subst h; simp [lkExprAppNumArgs]
    denCInfo_levels_wf := fun _ h => False.elim h
    denLvls_offset_lt := fun _ ⟨_, hus⟩ _ hv => by subst hus; cases hv
    inv_ptrs := fun _ _ _ _ _ _ _ h => nv_inv_ptrs h
    inv_lctx_save := fun _ _ _ _ _ _ _ _ hm => nv_inv_lctx_save hm
    inc_ok := fun H ext head Δ lps k o m F Q hm hlive hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      by_cases hTmp : o = nvTempP ∧ H = nvH1
      · rcases hTmp with ⟨rfl, rfl⟩
        obtain ⟨hget1, hm2⟩ := nv_temp_meta_get_set (H' := nvH2) (Or.inr (Or.inr rfl))
          nv_tempMem_eq1 nv_tempMem_eq2 hm
        rw [ite_eq_left ⟨rfl, hget1⟩]
        exact hQ nvH2 (m.insert nvTempMeta 2) nvH1_ext_nvH2
          (fun _ => freshOwnedH_of_stuck nvH1_ext_nvH2
            (nv_stuck_subgraph (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) hm2
      · have hnotCond : ¬ (o = nvTempP ∧ m[nvTempMeta]? = some 1) := by
          intro ⟨ho, hget1⟩; subst ho
          rcases hH with rfl | rfl | rfl
          · have h0 := (nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl) nv_tempMem_eq0
              nv_tempMem_eq0 hm).1
            rw [h0] at hget1; cases hget1
          · exact hTmp ⟨rfl, rfl⟩
          · have h2 := (nv_temp_meta_get_set (H' := nvH2) (Or.inr (Or.inr rfl)) nv_tempMem_eq2
              nv_tempMem_eq2 hm).1
            rw [h2] at hget1; cases hget1
        rw [ite_eq_right hnotCond]
        refine hQ H m (LkHeapExt.refl H) (fun _ => ?_) hm
        rcases hlive with rfl | hsc | ⟨obj, hop⟩
        · exact freshOwnedH_of_scalar (LkHeapExt.refl H) (Or.inl rfl)
        · exact freshOwnedH_of_scalar (LkHeapExt.refl H) (Or.inr hsc)
        · rcases nvH_cases hH hop with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
          · exact freshOwnedH_of_stuck (LkHeapExt.refl H) (nv_stuck_subgraph hH (Or.inl rfl))
          · exact freshOwnedH_of_stuck (LkHeapExt.refl H)
              (nv_stuck_subgraph hH (Or.inr (Or.inl rfl)))
          · exact freshOwnedH_of_stuck (LkHeapExt.refl H)
              (nv_stuck_subgraph hH (Or.inr (Or.inr (Or.inl rfl))))
          · exact (hTmp ⟨rfl, h1⟩).elim
          · exact freshOwnedH_of_stuck (LkHeapExt.refl H)
              (nv_stuck_subgraph hH (Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))))
    dec_ok := fun H ext head Δ lps k o m S F Q hm hDrop hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      have ⟨hFree, hKeep⟩ := nv_dec_step_of_dropSafe hH hDrop
      by_cases hTmp : o = nvTempP ∧ H = nvH1
      · rcases hTmp with ⟨rfl, rfl⟩
        obtain ⟨hget1, hm0⟩ := nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl)
          nv_tempMem_eq1 nv_tempMem_eq0 hm
        rw [ite_eq_left ⟨rfl, hget1⟩]
        exact hQ (0#32, ()) nvH0 (m.insert nvTempMeta 0) (hFree ⟨rfl, rfl⟩) hm0
      · have hnotCond : ¬ (o = nvTempP ∧ m[nvTempMeta]? = some 1) := by
          intro ⟨ho, hget1⟩; subst ho
          rcases hH with rfl | rfl | rfl
          · have h0 := (nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl) nv_tempMem_eq0
              nv_tempMem_eq0 hm).1
            rw [h0] at hget1; cases hget1
          · exact hTmp ⟨rfl, rfl⟩
          · have h2 := (nv_temp_meta_get_set (H' := nvH2) (Or.inr (Or.inr rfl)) nv_tempMem_eq2
              nv_tempMem_eq2 hm).1
            rw [h2] at hget1; cases hget1
        rw [ite_eq_right hnotCond]
        exact hQ (0#32, ()) H m (hKeep hTmp) hm
    setErr_ok := fun H _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ hQ => hQ H m (LkHeapExt.refl H) hm
    tag_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he
      exact hQ 4#32 m hm (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ => ⟨nvConstNm, [], rfl⟩) (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    ctorGet_ok := fun H _ _ _ _ _ o _ idx m _ _ hm ⟨_, ho, he⟩ hval hQ => by
      subst ho; subst he; dsimp only [nvGammaExt, lkCtorGetSpec]
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      obtain ⟨⟨R0, hR0⟩, ⟨R1, hR1⟩⟩ := nv_const_cells hm
      have hCtor : LkTwoZoneCtor H LkPersistMap.empty nvConstP 4 [nvNameP, 1#64]
          (scalarToBytes i64 (LkExpr.const nvConstNm []).data) :=
        ⟨by decide, by decide, Or.inl ⟨nvObjConst, nvH_const hH, rfl, rfl, rfl⟩⟩
      rcases hval with rfl | rfl
      · refine ⟨nvNameP, R0, by simpa using hR0, ?_⟩
        exact hQ nvNameP m hm
          (fun S hcl hS => hcl nvConstP nvNameP hS (Or.inl ⟨4, [nvNameP, 1#64], _, hCtor,
            List.mem_cons_self⟩))
          (fun _ _ h => by cases h)
          (fun _ _ _ heq => by
            injection heq with h1 _; subst h1; exact ⟨⟨nvObjName, nvH_name hH, rfl, rfl⟩, rfl, rfl⟩)
          (fun h1 _ _ _ => by cases h1)
          (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h)
      · refine ⟨1#64, R1, ?_, ?_⟩
        · have ha : nvConstP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) =
              nvConstP + 16#64 := by decide
          rwa [ha]
        · exact hQ 1#64 m hm
            (fun S hcl hS => hcl nvConstP 1#64 hS (Or.inl ⟨4, [nvNameP, 1#64], _, hCtor,
              List.mem_cons_of_mem _ List.mem_cons_self⟩))
            (fun _ _ h => by cases h) (fun h0 _ _ _ => by cases h0)
            (fun _ _ _ heq => by injection heq with _ h2; subst h2; exact ⟨rfl, rfl⟩)
            (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h)
    binderInfo_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, he⟩ h => by
      subst he; rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    hasLooseBvars_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he; exact hQ 0#32 m hm fun _ => rfl
    listLen_ok := fun _ _ _ _ _ _ _ m _ _ hm _ hQ =>
      hQ 0#64 m hm (fun _ h => by rw [h.2]; rfl) (fun _ h => by rw [h.2]; rfl)
    listHead_ok := fun _ _ _ _ _ _ _ _ _ _ _ h => by
      rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    listTail_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h.2
    denLvls_cons_iff := fun _ _ _ ⟨hp, hus⟩ => by
      subst hp; subst hus
      exact ⟨fun h => absurd h.2 (by decide), fun ⟨_, _, h⟩ => by cases h⟩
    denLps_cons_iff := fun _ _ _ ⟨hp, hxs⟩ => by
      subst hp; subst hxs
      exact ⟨fun h => absurd (Or.inr (by decide)) h, fun ⟨_, _, h⟩ => by cases h⟩
    checkLevel_ok := fun H _ _ _ _ _ _ _ m _ _ hm ⟨_, _, hlu⟩ hQ => by
      obtain ⟨_, _, _, _, ⟨_, _, _, rfl, _, _⟩, _⟩ := sep_iff.mp hm
      exact hQ 1#32 H m (LkHeapExt.refl H) hm fun _ => (nv_lvl0_equiv hlu).2
    nameEq_ok := fun _ _ _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, h1⟩ ⟨_, _, h2⟩ hQ => by
      subst h1; subst h2; exact hQ 1#32 m hm fun _ => rfl
    denName_eq_of_ptr := fun _ _ _ _ _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => h1.trans h2.symm
    envFind_ok := fun H _ _ _ _ _ _ _ m _ _ hm _ _ hQ =>
      hQ 0#64 H m (LkHeapExt.refl H) hm fun h => (h rfl).elim
    cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoType_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoIsUnsafe_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoIsDefn_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    defnValSafety_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    indHasProjs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    indNparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    indCtors_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    toProjIdx_ok := fun _ _ _ _ _ _ _ n m _ _ hm ⟨hb, hn⟩ hQ => by
      subst hb; dsimp only [nvGammaExt]; rw [nv_box_and_one, ite_eq_right (by decide)]
      have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
      exact hQ _ m hm fun _ => by
        rw [nv_box_unbox _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hn⟩
    box_ok := fun _ _ _ _ _ _ i m _ _ hm hi hQ => by
      dsimp only [nvGammaExt]
      exact hQ ((i <<< 1#64) ||| 1#64) m hm ⟨by simp, hi⟩ (nv_box_isTaggedScalar i)
    mkProj_ok := fun H _ _ _ _ _ snP bi peP _ idx _ m _ _ _ hm ⟨_, hsn, _⟩ ⟨hbi, _⟩ ⟨_, hpe, _⟩ _
        hQ => by
      subst hsn; subst hbi; subst hpe
      dsimp only [nvGammaExt]
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      have ⟨hwfH, hndH⟩ := nvH_wf hH
      have hbiNone : H ((BitVec.ofNat 64 idx <<< 1#64) ||| 1#64) = none := by
        cases h : H ((BitVec.ofNat 64 idx <<< 1#64) ||| 1#64) with
        | none => rfl
        | some obj =>
          have hns := (hwfH _ obj h).2; rw [nv_box_isTaggedScalar] at hns; cases hns
      exact hQ 0#64 H m hm
        (fun _ => .cons hwfH hndH (lkDecStep_of_stuck (nvH_name hH) rfl) hwfH hndH
          (.cons hwfH hndH (lkDecStep_of_noop hbiNone) hwfH hndH
            (.cons hwfH hndH (lkDecStep_of_stuck (nvH_const hH) rfl) hwfH hndH .nil)))
        (fun h => (h rfl).elim)
    mkSort_ok := fun H _ _ _ _ _ u _ m _ _ _ hm ⟨_, hu, _⟩ _ hQ => by
      subst hu
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      exact hQ 0#64 H m hm (fun _ => lkDecStep_of_stuck (nvH_lvl0 hH) rfl) (fun h => (h rfl).elim)
    levelMkIMax_ok := fun H _ _ _ _ _ _ _ uE vE _ _ m _ _ _ _ hm ⟨_, _, hu⟩ ⟨_, _, hv⟩ _ _ hQ => by
      obtain ⟨_, _, _, _, ⟨hH, _, _, rfl, _, _⟩, _⟩ := sep_iff.mp hm
      have heu := (nv_lvl0_equiv hu).1; have hev := (nv_lvl0_equiv hv).1
      exact hQ nvLvl0 H m (borrowStepH_refl _ _ _) hm fun _ =>
        ⟨freshOwnedH_of_stuck (LkHeapExt.refl H)
          (nv_stuck_subgraph hH (Or.inr (Or.inr (Or.inl rfl)))),
         .zero, .zero, ⟨⟨nvObjLvl0, nvH_lvl0 hH, rfl, rfl⟩, rfl, lkLevelEquivIn_refl [] .zero⟩,
          rfl, fun ρ => by simp [LkLevel.eval, lkNatIMax, hev ρ]⟩
    instLParams_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ hm _ _ _ _ _ _ _ hQ =>
      hQ 0#64 H m (borrowStepH_refl _ _ _) hm fun h => (h rfl).elim
    inst1_ok := fun H _ _ _ _ _ _ _ _ _ m _ _ _ _ hm ⟨hH', _, he⟩ _ hQ => by
      subst he
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      exact hQ nvConstP H m (borrowStepH_refl _ _ _) hm fun _ =>
        ⟨freshOwnedH_of_stuck (LkHeapExt.refl H) (nv_stuck_subgraph hH (Or.inl rfl)),
          ⟨hH', rfl, rfl⟩⟩
    instRev_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ es j len m _ _ _ _ hm ⟨hH', _, he⟩ _ _ hQ => by
      subst he
      obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hIV
      exact hQ nvConstP H m (borrowStepH_refl _ _ _) hm fun _ =>
        ⟨freshOwnedH_of_stuck (LkHeapExt.refl H) (nv_stuck_subgraph hH (Or.inl rfl)),
          ⟨hH', rfl, by cases ((es.drop j.toNat).take len.toNat) <;> rfl⟩⟩
    cheapBeta_ok := fun H _ _ _ _ _ _ _ _ _ m _ _ _ _ hm ⟨hH', _, he⟩ _ _ htr hrU hQ => by
      subst he
      obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
      exact hQ nvConstP H m (borrowStepH_refl _ _ _) hm fun _ =>
        ⟨freshOwnedH_of_stuck (LkHeapExt.refl H) (nv_stuck_subgraph hH (Or.inl rfl)),
          .const nvConstNm [], _, ⟨hH', rfl, rfl⟩, rfl, htr, hrU⟩
    mkCdeclFresh_ok := by
      intro H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ hm _ _ _ _ _ _ hQ
      exact hQ 0#64 H m (fun _ => ⟨borrowStepH_refl _ _ _, hm⟩) (fun h => (h rfl).elim)
    mkLdeclFresh_ok := by
      intro H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ hm _ _ _ _ _ _ _ _ hQ
      exact hQ 0#64 H m (fun _ => ⟨borrowStepH_refl _ _ _, hm⟩) (fun h => (h rfl).elim)
    mkPiLam_ok := by
      intro H ext head sh Δ0 lps k fd fs fc fCapB fvPtrs r1 r1E bs m S F Q bsV fvs decls bsRec
        _ hm hbind _ _ ⟨hH', _, he⟩ _ hQ
      subst he
      obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, ⟨hH, rfl, _, _, _, _⟩, _⟩ := sep_iff.mp hIV
      have hbsNil : bs = [] := by
        cases hrev : bs.reverse with
        | nil => exact List.reverse_eq_nil_iff.mp hrev
        | cons _ _ =>
          dsimp only [bsRec] at hbind
          rw [hrev] at hbind
          obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hbind
          exact absurd hc.2.1 (by decide)
      subst hbsNil
      exact hQ nvConstP H m (borrowStepH_refl _ _ _) hm fun _ =>
        ⟨freshOwnedH_of_stuck (LkHeapExt.refl H) (nv_stuck_subgraph hH (Or.inl rfl)),
          ⟨hH', rfl, by simp [decls, fvs, lkMkPiLamPure, LkExpr.abstractPure]⟩⟩
    mkPiLet_ok := by
      intro H ext head sh Δ0 lps k fd fs fc fCapB fvPtrs r1 r1E bs m S F Q bsV fvs decls bsRec
        _ hm hbind _ _ ⟨hH', _, he⟩ _ hQ
      subst he
      obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, ⟨hH, rfl, _, _, _, _⟩, _⟩ := sep_iff.mp hIV
      have hbsNil : bs = [] := by
        cases hrev : bs.reverse with
        | nil => exact List.reverse_eq_nil_iff.mp hrev
        | cons _ _ =>
          dsimp only [bsRec] at hbind
          rw [hrev] at hbind
          obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hbind
          exact absurd hc.2.1 (by decide)
      subst hbsNil
      exact hQ nvConstP H m (borrowStepH_refl _ _ _) hm fun _ =>
        ⟨freshOwnedH_of_stuck (LkHeapExt.refl H) (nv_stuck_subgraph hH (Or.inl rfl)),
          ⟨hH', rfl, by simp [decls, fvs, lkMkPiLetPure, LkExpr.abstractPure]⟩⟩
    validateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ hQ => hQ 1#32 m hm
    vecNextCap_ok := fun _ _ _ _ _ _ _ _ m _ _ hm hQ => hQ 0#64 m hm fun h => (h rfl).elim
    u64VecAlloc_grow_ok := nv_u64VecAlloc_grow_ok
    u64VecAlloc_fresh_ok := fun H ext head Δ lps k n m F Q hm hn0 hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨m1, m2, hu, hd, ⟨hH, rfl, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hm
      by_cases hcan : n = 1#64 ∧ ext = AllocMap.empty
      · rcases hcan with ⟨rfl, rfl⟩
        obtain ⟨hget0, hmStep⟩ := nv_alloc_fresh_step hm
        rw [ite_eq_left ⟨rfl, rfl, hget0⟩]
        exact hQ nvVec1 (m.insert nvVecMeta 1) (fun h => by cases h) fun _ =>
          ⟨16, by decide, by decide, by decide, by decide, by decide,
            by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, show allocCap 8 = 16 by decide]
               exact Nat.le_refl _,
            by decide, rfl, hmStep⟩
      · have hfalse1 : ¬ (0#64 = 0#64 ∧ n = 1#64 ∧ m[nvVecMeta]? = some 0) := by
          intro ⟨_, hn1, hget0⟩
          rcases hext.resolve_left (fun hemp => hcan ⟨hn1, hemp⟩) with heq1 | heq2
          · subst heq1; rw [nv_slabMem_1] at hmem
            have hmMeta : (Eq (nvByteAt nvVecMeta 1) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
                (region nvVec2 32 ⋆ F)))) m := by
              have t : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
                  (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆ F) m :=
                sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
              rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
                sep_comm_l (nvCellsMem 1#64)] at t; exact t
            have h1 := (nv_byte_get_set (b1 := 1) hmMeta).1; rw [h1] at hget0; cases hget0
          · subst heq2; rw [nv_slabMem_2] at hmem
            have hmMeta : (Eq (nvByteAt nvVecMeta 2) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
                (region nvVec1 16 ⋆ F)))) m := by
              have t : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
                  (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆ F) m :=
                sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
              rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
                sep_comm_l (nvCellsMem 1#64)] at t; exact t
            have h2 := (nv_byte_get_set (b1 := 2) hmMeta).1; rw [h2] at hget0; cases hget0
        have hfalse2 : ¬ (0#64 = nvVec1 ∧ n = 3#64 ∧ m[nvVecMeta]? = some 1) :=
          fun ⟨h, _⟩ => absurd h (by decide)
        rw [ite_eq_right hfalse1, ite_eq_right hfalse2]
        exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)
    u64VecFree_ok := fun _ _ _ _ _ _ data _ _ _ _ m _ _ hnone hm hQ => by
      dsimp only [nvGammaExt]
      obtain ⟨m', hmEq, hm'⟩ := nv_free_common hnone hm
      by_cases hcond : (data = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨
          (data = nvVec2 ∧ m[nvVecMeta]? = some 2)
      · rw [ite_eq_left hcond] at hmEq ⊢; rw [← hmEq]; exact hQ m' hm'
      · rw [ite_eq_right hcond] at hmEq ⊢; rw [← hmEq]; exact hQ m' hm'
    objVecFree_ok := nv_objVecFree_ok
    getAppNumArgs_ok := fun _ _ _ _ _ _ _ _ m _ _ hm ⟨_, _, he⟩ hQ => by
      subst he; exact hQ 0#64 m hm ⟨.const nvConstNm [], [], rfl, rfl, fun _ _ h => by cases h⟩
    fillFwd_ok := by
      intro _ _ _ _ _ _ _ _ _ args _ _ _ _ _ _ _ ⟨_, _, he⟩ hsp hlen hn0
      subst he
      have hne : args ≠ [] := fun hnil => hn0 (BitVec.eq_of_toNat_eq (by rw [hlen, hnil]; rfl))
      exact absurd hsp.symm (nv_lkApps_ne_const hne) }

private theorem nv_trExprS_const {lps Δ v'}
    (htr : TrExprS nvEnv {} lps Δ (.const nvConstNm []) v') :
    v' = .const (lkNameToVName nvConstNm) [] := by
  cases htr with | const hls => cases hls; rfl

private theorem nv_cic_meta :
    TcInferCicMeta nvEnv {} (nvDen.toUnion nv_lower_ext.invHeap).expr where
  closed := ⟨(fun c ci hc => by
      simp only [nvEnv, VEnv.addConstRaw, VEnv.empty] at hc
      split at hc
      · injection hc with heq; subst heq; exact ⟨trivial, trivial⟩
      · cases hc),
    (fun _ h => by cases h)⟩
  defeq_cast := fun _ ⟨_, ⟨_, _, _, _, he1⟩, htr1⟩ ⟨_, ⟨_, _, _, _, he2⟩, htr2⟩ _ ht => by
    subst he1; subst he2
    rw [nv_trExprS_const htr1] at ht ⊢; rw [nv_trExprS_const htr2]; exact ht
  pi_inv := fun _ ⟨_, ⟨_, _, _, _, he⟩, htr⟩ _ => by subst he; cases htr
  tr_defeq := fun _ ⟨_, _, _, _, he⟩ h1 h2 ht => by
    subst he; rw [nv_trExprS_const h1] at ht ⊢; rw [nv_trExprS_const h2]; exact ht
  pi_inv_cod := fun _ ⟨_, _, _, _, he⟩ _ => by cases he
  lam_inv := fun _ ⟨_, ⟨_, _, _, _, he⟩, htr⟩ _ => by subst he; cases htr
  app_inv := fun _ ⟨_, ⟨_, _, _, _, he⟩, htr⟩ _ => by subst he; cases htr
  pi_app_type_isType := fun _ ⟨_, _, _, _, he⟩ htrBody _ _ _ => by
    subst he; rw [nv_trExprS_const htrBody]
    refine ⟨.zero, ?_⟩
    simpa [VEnv.HasType, VExpr.inst, VExpr.instL, VLevel.inst] using
      VEnv.IsDefEq.constDF (env := nvEnv) (c := lkNameToVName nvConstNm)
        (ci := ⟨0, .sort .zero⟩) (ls1 := []) (ls2 := [])
        (by simp [nvEnv, VEnv.addConstRaw]) rfl rfl (by simp) (by simp) .nil
  pi_dom_eq := fun _ ⟨_, _, _, _, he⟩ _ _ => by cases he

private theorem nv_env_proj_meta : TcEnvProjMeta nvEnv {} where
  trEnv := ⟨nvEnv_wf, (fun _ _ h => by cases h), (fun h => by cases h), (fun _ _ h => by cases h)⟩
  const_proj_instL := fun _ _ => fun {_ _ _ _ _ _ _} htr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hfind, _⟩ := htr; cases hfind
  hasProj_wf := fun hfind => by cases hfind
  hasProj_param_wellTyped := fun _ hfind => by cases hfind
  hasProj_field_rec := fun _ hfind => by cases hfind

public section

/-- **Unconditional (`0`-hypothesis) Positive Concrete Non-Vacuity Witness (`[R2-P2-1]`)**:
Jointly inhabits `TcInferLowerExt`, `TcInferCicMeta`, `TcEnvProjMeta`, and all `8` fields of
`TcLowerDeepInferFramed` on a concrete well-formed `VEnv`, finite `Mem 64`, and non-empty
`LkHeapMap`, AND positively executes:
1. Literal `lkCtorGetSpec` via `Γext "lk_ctor_get"` on `(0x3000#64, 0#32)` → `0x3200#64` and
   `(0x3000#64, 1#32)` → `1#64`;
2. Real `H.erase` leaf free via `Γext "lk_dec"` on `rc = 1#32` `0x3300#64` (`H1 ↦ H1.erase 0x3300`);
3. Non-OOM `lk_level_mk_imax`, `lk_expr_cheap_beta_reduce`, and `lk_box`/`lk_tc_to_proj_idx`;
4. Full `u64Vec` lifecycle: fresh alloc (`0x4000#64`, `cap = 1, capB = 16`) → write `[0x3000#64]` →
   **non-null grow `lk_tc_u64_vec_alloc (0x2000#64, 0x4000#64, 3#64)` returning `0x4020#64 ≠ 0#64`
   with `newCapB = 32` preserving `u64VecMem 0x4020#64 1#64 3#64 32 [0x3000#64]`** → read-back
   `cell64 0x4020#64 0x3000#64` → `lk_tc_u64_vec_free`! -/
theorem nv_tcLowerDeepInferFramed_concrete :
    ∃ (env : Spec.VEnv) (H1 : LkHeapMap) (m1 : Mem 64)
      (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (invBase : LkHeapMap → BitVec 64 → Prop) (den : TcHeapDen) (Γext : Env),
      ∃ (hl : TcInferLowerExt env {} 0x1000#64 0x2000#64 invH invBase den Γext),
        env.WF ∧
        TcInferCicMeta env {} (den.toUnion hl.invHeap).expr ∧
        TcEnvProjMeta env {} ∧
        TcLowerDeepInferFramed env {} 0x1000#64 0x2000#64 invH invBase den Γext ∧
        invH H1 AllocMap.empty 1#64 .empty [] 0 m1 ∧
        (∃ eo, H1 0x3300#64 = some eo ∧ eo.hdr.rc = 1#32) ∧
        den.expr H1 0x3000#64 (.const (.str .anonymous [99]) []) ∧
        den.level H1 0x3100#64 .zero ∧
        -- 1. Literal `lkCtorGetSpec` execution on fields 0 and 1
        (Γext "lk_ctor_get" [i64, i32] t1 (0x3000#64, 0#32, ()) m1
          (fun (v, ()) _ => v = 0x3200#64 ∧ den.name H1 v (.str .anonymous [99]))
          (fun _ _ _ _ => False)) ∧
        (Γext "lk_ctor_get" [i64, i32] t1 (0x3000#64, 1#32, ()) m1
          (fun (v, ()) _ => v = 1#64) (fun _ _ _ _ => False)) ∧
        -- 2. Real `H.erase` leaf free on `rc = 1#32` object `0x3300#64`
        (Γext "lk_dec" t2 [i32] (0x2000#64, 0x3300#64, ()) m1
          (fun (_, ()) m0 =>
            (H1.erase 0x3300#64) 0x3300#64 = none ∧
            invH (H1.erase 0x3300#64) AllocMap.empty 1#64 .empty [] 0 m0 ∧
            -- 3. Non-OOM `lk_level_mk_imax`, `lk_expr_cheap_beta_reduce`, `lk_box`/`to_proj_idx`
            Γext "lk_level_mk_imax" t4 t1 (0x2000#64, 0x1200#64, 0x3100#64, 0x3100#64, ()) m0
              (fun (r, ()) _ => r = 0x3100#64 ∧ r ≠ 0#64 ∧ den.level (H1.erase 0x3300#64) r .zero)
              (fun _ _ _ _ => False) ∧
            Γext "lk_expr_cheap_beta_reduce" t2 t1 (0x2000#64, 0x3000#64, ()) m0
              (fun (r, ()) _ => r = 0x3000#64 ∧ r ≠ 0#64 ∧
                den.expr (H1.erase 0x3300#64) r (.const (.str .anonymous [99]) []))
              (fun _ _ _ _ => False) ∧
            Γext "lk_box" t1 t1 (3#64, ()) m0
              (fun (b, ()) mb => b = 7#64 ∧
                Γext "lk_tc_to_proj_idx" t1 t1 (b, ()) mb
                  (fun (idx, ()) _ => idx = 3#64 ∧ idx.toNat < 2 ^ 63) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False) ∧
            -- 4. Full `u64Vec` lifecycle including non-null GROW `capB = 16 → newCapB = 32`!
            Γext "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, 0#64, 1#64, ()) m0
              (fun (raw1, ()) ma => raw1 = 0x4000#64 ∧ raw1 ≠ 0#64 ∧
                (invH (H1.erase 0x3300#64) (allocMapAdd AllocMap.empty raw1 1#64 16) 1#64 .empty
                  [] 0 ⋆ u64VecMem raw1 0#64 1#64 16 []) ma ∧
                ∃ mb, (invH (H1.erase 0x3300#64) (allocMapAdd AllocMap.empty raw1 1#64 16) 1#64
                    .empty [] 0 ⋆ u64VecMem raw1 1#64 1#64 16 [0x3000#64]) mb ∧
                  Γext "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, raw1, 3#64, ()) mb
                    (fun (raw2, ()) mc => raw2 = 0x4020#64 ∧ raw2 ≠ 0#64 ∧
                      (invH (H1.erase 0x3300#64) (allocMapAdd AllocMap.empty raw2 3#64 32) 1#64
                        .empty [] 0 ⋆ u64VecMem raw2 1#64 3#64 32 [0x3000#64]) mc ∧
                      (∃ R, (cell64 raw2 0x3000#64 ⋆ R) mc) ∧
                      Γext "lk_tc_u64_vec_free" t2 [] (0x2000#64, raw2, ()) mc
                        (fun () md => invH (H1.erase 0x3300#64) AllocMap.empty 1#64 .empty [] 0 md)
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) := by
  obtain ⟨m1, hm1⟩ := nv_m1_exists
  have hH1 : nvH1 = nvH0 ∨ nvH1 = nvH1 ∨ nvH1 = nvH2 := Or.inr (Or.inl rfl)
  have hH0 : nvH0 = nvH0 ∨ nvH0 = nvH1 ∨ nvH0 = nvH2 := Or.inl rfl
  have hdConst1 : nvDen.expr nvH1 nvConstP (.const nvConstNm []) :=
    ⟨⟨nvObjConst, nvH_const hH1, rfl, rfl⟩, rfl, rfl⟩
  have hdLvl1 : nvDen.level nvH1 nvLvl0 .zero :=
    ⟨⟨nvObjLvl0, nvH_lvl0 hH1, rfl, rfl⟩, rfl, lkLevelEquivIn_refl [] .zero⟩
  have hdConst0 : nvDen.expr nvH0 nvConstP (.const nvConstNm []) :=
    ⟨⟨nvObjConst, nvH_const hH0, rfl, rfl⟩, rfl, rfl⟩
  have hdLvl0 : nvDen.level nvH0 nvLvl0 .zero :=
    ⟨⟨nvObjLvl0, nvH_lvl0 hH0, rfl, rfl⟩, rfl, lkLevelEquivIn_refl [] .zero⟩
  refine ⟨nvEnv, nvH1, m1, nvInvH, nvInvBase, nvDen, nvGammaExt, nv_lower_ext, nvEnv_wf,
    nv_cic_meta, nv_env_proj_meta,
    tcLowerDeepInferFramed_of_lower nv_lower_ext nv_cic_meta nv_env_proj_meta,
    hm1, ⟨nvObjTemp, nvH1_temp, rfl⟩, hdConst1, hdLvl1, ?_, ?_, ?_⟩
  · have hm1E : (nvInvH nvH1 AllocMap.empty 1#64 .empty [] 0 ⋆ emp) m1 := by rwa [sep_emp]
    exact nv_lower_ext.ctorGet_ok nvH1 AllocMap.empty 1#64 .empty [] 0 nvConstP
      (.const nvConstNm []) 0#32 m1 emp _ hm1E hdConst1 (Or.inl rfl)
      fun v _ _ _ _ hnm _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have hdn := hnm rfl nvConstNm [] rfl
        ⟨hdn.2.1, hdn⟩
  · have hm1E : (nvInvH nvH1 AllocMap.empty 1#64 .empty [] 0 ⋆ emp) m1 := by rwa [sep_emp]
    exact nv_lower_ext.ctorGet_ok nvH1 AllocMap.empty 1#64 .empty [] 0 nvConstP
      (.const nvConstNm []) 1#32 m1 emp _ hm1E hdConst1 (Or.inr rfl)
      fun v _ _ _ _ _ hls _ _ _ _ _ _ _ _ _ _ _ _ _ => (hls rfl nvConstNm [] rfl).1
  · have hm1E : (nvInvH nvH1 AllocMap.empty 1#64 .empty [] 0 ⋆ emp) m1 := by rwa [sep_emp]
    obtain ⟨hget1, hm0E⟩ := nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl)
      nv_tempMem_eq1 nv_tempMem_eq0 hm1E
    have hDecEq : ∀ Q E, nvGammaExt "lk_dec" t2 [i32] (0x2000#64, 0x3300#64, ()) m1 Q E =
        Q (0#32, ()) (m1.insert nvTempMeta 0) := fun _ _ => by
      simp only [nvGammaExt, t2, nvTempP, hget1, and_self, ↓reduceDIte, ↓reduceIte]
    rw [hDecEq]
    let m0 := m1.insert nvTempMeta 0
    have hm0 : nvInvH nvH0 AllocMap.empty 1#64 .empty [] 0 m0 := by rwa [sep_emp] at hm0E
    rw [nvH1_erase_temp]
    refine ⟨nvH0_temp, hm0, ?_, ?_, ?_, ?_⟩
    · simp only [nvGammaExt, t1, ↓reduceDIte]
      exact ⟨trivial, by decide, hdLvl0⟩
    · simp only [nvGammaExt, t1, ↓reduceDIte]
      exact ⟨trivial, by decide, hdConst0⟩
    · have hBoxEq : ∀ Q E, nvGammaExt "lk_box" t1 t1 (3#64, ()) m0 Q E =
          Q (((3#64 : BitVec 64) <<< 1#64) ||| 1#64, ()) m0 := fun _ _ => by
        simp only [nvGammaExt, t1, ↓reduceDIte]
      rw [hBoxEq]
      have h7 : ((3#64 : BitVec 64) <<< 1#64 ||| 1#64) = 7#64 := by decide
      refine ⟨h7, ?_⟩
      rw [h7]; simp only [nvGammaExt, t1, ↓reduceDIte]
      exact ⟨by decide, by decide⟩
    · obtain ⟨hget0, hmStep⟩ := nv_alloc_fresh_step hm0E
      have hFreshEq : ∀ Q E, nvGammaExt "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, 0#64, 1#64, ())
          m0 Q E = Q (nvVec1, ()) (m0.insert nvVecMeta 1) := fun _ _ => by
        simp only [nvGammaExt, t3, t1, ↓reduceDIte]
        exact ite_eq_left ⟨trivial, trivial, hget0⟩
      rw [hFreshEq]
      let ma := m0.insert nvVecMeta 1
      have hma : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] 0 ⋆
          u64VecMem nvVec1 0#64 1#64 16 []) ma := by
        rw [sep_emp] at hmStep
        have hmStepC : (region nvVec1 16 ⋆
            nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] 0) ma := by
          rw [sep_comm]; exact hmStep
        have hmaC : (u64VecMem nvVec1 0#64 1#64 16 [] ⋆
            nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] 0) ma := by
          refine sep_mono (fun _ hR => ?_) hmStepC
          simp only [u64VecMem, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
          exact ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide,
            by decide, by simpa [array64_nil, emp_sep] using hR⟩
        rw [sep_comm]; exact hmaC
      obtain ⟨old, Rw, hcellW, hupdW⟩ := u64VecMem_push_write (o := nvConstP) (by decide) hma
      obtain ⟨mOld, mR, _, hdW, h1W, hRW⟩ := sep_iff.mp hcellW
      let mb := (scalarToBytes i64 nvConstP).At (nvVec1 + 0#64 * 8#64) ∪ mR
      have hmbCell : (cell64 (nvVec1 + 0#64 * 8#64) nvConstP ⋆ Rw) mb := by
        refine sep_iff.mpr ⟨_, mR, rfl, ?_, rfl, hRW⟩
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at ha
        have hmemOld : a ∈ mOld := by
          have h1' : mOld = (scalarToBytes i64 old).At (nvVec1 + 0#64 * 8#64) := h1W.symm
          rw [h1', mem_At_iff, scalarToBytes_length]
          have ha1 := ha.1; rw [mem_At_iff] at ha1
          obtain ⟨i, hi, rfl⟩ := ha1
          rw [scalarToBytes_length] at hi; exact ⟨i, hi, rfl⟩
        exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdW a)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmemOld, ha.2⟩)
      have hmb : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] 0 ⋆
          u64VecMem nvVec1 1#64 1#64 16 [nvConstP]) mb := hupdW mb hmbCell
      have hmbE : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] 0 ⋆
          u64VecMem nvVec1 1#64 1#64 16 [nvConstP] ⋆ emp) mb := by rwa [sep_emp]
      refine ⟨rfl, by decide, hma, mb, hmb, ?_⟩
      obtain ⟨hget1b, hmcE⟩ := nv_alloc_grow_step (by decide) hmbE
      have hnotFresh : ¬ (nvVec1 = 0#64 ∧ 3#64 = 1#64 ∧ mb[nvVecMeta]? = some 0) :=
        fun ⟨h, _⟩ => absurd h (by decide)
      have hGrowEq : ∀ Q E, nvGammaExt "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, nvVec1, 3#64, ())
          mb Q E = Q (nvVec2, ()) ((nvCopyAt mb mb nvVec1 nvVec2 16).insert nvVecMeta 2) :=
        fun _ _ => by
          simp only [nvGammaExt, t3, t1, ↓reduceDIte, ite_eq_right hnotFresh]
          exact ite_eq_left ⟨trivial, trivial, hget1b⟩
      rw [hGrowEq]
      let mc := (nvCopyAt mb mb nvVec1 nvVec2 16).insert nvVecMeta 2
      have hmc : (nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec2 3#64 32) 1#64 .empty [] 0 ⋆
          u64VecMem nvVec2 1#64 3#64 32 [nvConstP]) mc := by rwa [sep_emp] at hmcE
      have hmcR : (u64VecMem nvVec2 1#64 3#64 32 [nvConstP] ⋆
          nvInvH nvH0 (allocMapAdd AllocMap.empty nvVec2 3#64 32) 1#64 .empty [] 0) mc := by
        rw [sep_comm]; exact hmc
      obtain ⟨Rg, hRg⟩ := u64VecMem_getElem_cell (i := 0#64) hmcR (by decide)
      refine ⟨rfl, by decide, hmc, ⟨Rg, by simpa using hRg⟩, ?_⟩
      exact nv_lower_ext.u64VecFree_ok nvH0 AllocMap.empty 1#64 .empty [] 0 nvVec2 1#64 3#64 32
        [nvConstP] mc emp (fun () md => nvInvH nvH0 AllocMap.empty 1#64 .empty [] 0 md)
        (fun _ => rfl) hmcE fun md hmd => by rwa [sep_emp] at hmd

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 u64VecAlloc_grow_ok_of_c0MheapReallocSpec
#assert_std3 nv_tcLowerDeepInferFramed_concrete

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpWitness
