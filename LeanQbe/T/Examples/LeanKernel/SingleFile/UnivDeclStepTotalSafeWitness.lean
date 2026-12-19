/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitnessBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Concrete Finite-`Mem 64` Non-Vacuity Witnesses
(`SingleFile/UnivDeclStepTotalSafeWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) constructive
non-vacuity witnesses verified with **`0` hypotheses (`isForall = false` checked at compile time)**:

1. **`wit_stepSafe_delCap16_quotInitFalse_zero_hyp` (`0` hyps, `isForall = false`!):**
   Concrete finite `Mem 64` with **`rm.delCap = 16 > 0`** (`LkDelStackIdleMem`) and non-empty
   16-slot `sfSafeEnvInv` with **`quotInit = false`**, simultaneously inhabiting
   `lkDecodeModel.inv`, `sfSafeEnvInv`, `sfSafeTcInv`, and
   `lkDecodeModel.denDecl st 9#64 .quotDecl`!
2. **`wit_checkDeclHooks_accepted_rc0_zero_hyp` (`0` hyps, `isForall = false`!):**
   Executes **REAL COMPILED `lk_sf_check_decl_hooks.body`** inside `witRealC0Γ` (`30` real compiled
   C0 functions over `c0MultiHeapMod_moduleOk`, `0` mocks!) on `.quotDecl` (`decl = 9#64`,
   `check = 1#32`, `qi = 1#32`, `rm.delCap = 16 > 0`), returning **EXACT `rc = 0#32`** AND
   preserving `lkDecodeModel.inv` (`MultiHeapInv`), `sfSafeEnvInv`, and `sfSafeTcInv`!
3. **`wit_checkDeclHooks_rejected_rcNe0_zero_hyp` (`0` hyps, `isForall = false`!):**
   Executes **REAL COMPILED `lk_sf_check_decl_hooks.body`** inside `witRealC0Γ` on BOTH:
   - **(a) Rejected `.mutualDefnDecl []`** (`check = 1#32`, `rm.delCap = 16 > 0`,
     `quotInit = false`) → **EXACT `rc = 13#32` (`≠ 0#32`)**, AND
   - **(b) Rejected duplicate-name `.axDecl`** (`axiom anon : Sort 0` against non-empty 16-slot
     `sfSafeEnvInv`, `check = 1#32`, `rm.delCap = 16 > 0`, `quotInit = false`) →
     **EXACT `rc = 2#32`**,
   preserving `lkDecodeModel.inv` (`MultiHeapInv`), `sfSafeEnvInv`, and `sfSafeTcInv` in BOTH! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase Env.AddDeclProofs
open Env.QuotProofs FullWpCanon
open Kernel Wp FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open UnivDeclStepTotalSafeAddDeclBase UnivDeclStepTotalSafeAddDeclHelpers
open UnivDeclStepTotalSafeAddDecl UnivDeclStepTotalSafeAll
open UnivDeclStepTotalSafeWitnessBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] witRealC0Γ witMheapBaseΓ witRealC0TopFns

/-! ## 3. Complete Witness State (`rm.delCap = 16 > 0`, `16`-Slot Table, `axDecl` & `mutEmpty`) -/

private def witAxCval : LkConstantVal := ⟨.anonymous, [], .sort .zero⟩
private def witAxVal : LkAxiomVal := ⟨witAxCval, false⟩
private def witAxDecl : LkDecl := .axDecl witAxVal
private def witAxCInfo : LkConstInfo := .axInfo witAxVal
private def witMutDecl : LkDecl := .mutualDefnDecl []

private def witSortObj : LkHeapObj :=
  ⟨⟨1#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)⟩
private def witCvalObj (pSort : BitVec 64) : LkHeapObj :=
  ⟨⟨1#32, 32#16, 3#8, 0#8⟩, 32, .ctor [1#64, 1#64, pSort] []⟩
private def witAxValObj (pCval : BitVec 64) : LkHeapObj :=
  ⟨⟨1#32, 17#16, 1#8, 0#8⟩, 32, .ctor [pCval] [0]⟩
private def witAxDeclObj (pAxVal : BitVec 64) : LkHeapObj :=
  ⟨⟨2#32, 16#16, 1#8, 0#8⟩, 16, .ctor [pAxVal] []⟩
private def witMutObj : LkHeapObj :=
  ⟨⟨1#32, 16#16, 1#8, 5#8⟩, 16, .ctor [1#64] []⟩

public section

@[expose] def witEnvSlotIdx : Nat := (LkName.anonymous.hash &&& 15#64).toNat

@[expose] def witEnvSlots (pAxDecl : BitVec 64) : List LkEnvSlot :=
  (List.replicate 16 LkEnvSlot.empty).set witEnvSlotIdx
    ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩

@[expose] def witEnvData (pSlots pAxDecl : BitVec 64) (qi : BitVec 32) : LkDecodeEnvData :=
  { es := pSlots, cap := 16#64, len := 1#64, tombs := 0#64, qi := qi, tl := 0#32,
    ver := 0#64, upGen := 0#64, slots := witEnvSlots pAxDecl, tokEs := some 512 }

end

private theorem list_set_replicate_getElem {α : Type} :
    ∀ (n k : Nat) (a b : α), k < n →
      ∀ (i : Nat) (hi : i < ((List.replicate n a).set k b).length),
        ((List.replicate n a).set k b)[i]'hi = if i = k then b else a
  | 0, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, a, b, _, 0, _ => rfl
  | n + 1, 0, a, b, _, i + 1, hi => by
    simp only [List.replicate_succ, List.set_cons_zero, List.getElem_cons_succ,
      List.getElem_replicate, Nat.add_one_ne_zero, ↓reduceIte]
  | n + 1, k + 1, a, b, _, 0, _ => by
    simp only [List.replicate_succ, List.set_cons_succ, List.getElem_cons_zero,
      Nat.zero_ne_add_one, ↓reduceIte]
  | n + 1, k + 1, a, b, hk, i + 1, hi => by
    simp only [List.replicate_succ, List.set_cons_succ, List.getElem_cons_succ]
    rw [list_set_replicate_getElem n k a b (by omega) i
      (by simp only [List.length_set, List.length_replicate] at hi ⊢; omega)]
    by_cases h : i = k <;> simp [h]

private theorem countP_set_replicate {α : Type} (p : α → Bool) (a b : α)
    (ha : p a = false) :
    ∀ (n k : Nat), k < n → ((List.replicate n a).set k b).countP p = if p b then 1 else 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    have h0 : ∀ m, (List.replicate m a).countP p = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp only [List.replicate_succ, List.countP_cons, ha, Bool.false_eq_true,
          ↓reduceIte, ihm]
    simp only [List.replicate_succ, List.set_cons_zero, List.countP_cons, h0 n]
    cases p b <;> rfl
  | n + 1, k + 1, hk => by
    simp only [List.replicate_succ, List.set_cons_succ, List.countP_cons, ha, Bool.false_eq_true,
      ↓reduceIte]
    exact countP_set_replicate p a b ha n k (by omega)

private theorem wit_envData_ok {st : DecodeSt} {pSlots pAxDecl : BitVec 64} {qi : BitVec 32}
    (hSl0 : pSlots ≠ 0#64)
    (hDenAxCInfo : LiveCInfoIn st.1 pAxDecl witAxCInfo) :
    (witEnvData pSlots pAxDecl qi).bag = bagAdd (bagSingle 1#64) (bagSingle pAxDecl) ∧
    sfSafeEnvInv st witEnvRaw (witEnvData pSlots pAxDecl qi) := by
  have hSlLen : (witEnvSlots pAxDecl).length = 16 := by simp [witEnvSlots]
  have hIdxLt : witEnvSlotIdx < 16 := by decide
  have hEdBag : (witEnvData pSlots pAxDecl qi).bag =
      bagAdd (bagSingle 1#64) (bagSingle pAxDecl) := by
    have hSlotEq : ∀ (n k : Nat) (e : LkEnvSlot), k < n → (e.state &&& 3#64) = 1#64 →
        bagOfEnvSlots ((List.replicate n LkEnvSlot.empty).set k e) =
          bagAdd (bagSingle e.name) (bagSingle e.cinfo) := by
      intro n; induction n with
      | zero => intro _ _ hk; omega
      | succ n ih =>
        intro k e hk he1
        cases k with
        | zero =>
          simp only [List.replicate_succ, List.set_cons_zero, bagOfEnvSlots, he1, ↓reduceIte]
          have hRep : ∀ m, bagOfEnvSlots (List.replicate m LkEnvSlot.empty) = bagEmpty := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              simp only [List.replicate_succ, bagOfEnvSlots, LkEnvSlot.empty]
              rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) &&& 3#64) = 1#64)]; exact ihm
          rw [hRep n]; funext q; simp [bagAdd, bagEmpty]
        | succ k =>
          simp only [List.replicate_succ, List.set_cons_succ, bagOfEnvSlots, LkEnvSlot.empty]
          rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) &&& 3#64) = 1#64)]
          exact ih k e (by omega) he1
    exact hSlotEq 16 witEnvSlotIdx ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ hIdxLt
      (by show ((1#64 : BitVec 64) &&& 3#64) = 1#64; decide)
  refine ⟨hEdBag, by decide, fun h => absurd h hSl0, fun _ => ?_⟩
  dsimp only [witEnvData]
  have hSlotAt : ∀ (i : Nat) (hi : i < (witEnvSlots pAxDecl).length),
      (witEnvSlots pAxDecl)[i]'hi =
        if i = witEnvSlotIdx then ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩
        else LkEnvSlot.empty :=
    fun i hi => list_set_replicate_getElem 16 witEnvSlotIdx _ _ hIdxLt i hi
  have hUsed : lkEnvCountUsed (witEnvSlots pAxDecl) = 1 := by
    have h := countP_set_replicate (fun s : LkEnvSlot => (s.state &&& 3#64) == 1#64)
      LkEnvSlot.empty ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ (by decide)
      16 witEnvSlotIdx hIdxLt
    dsimp only [lkEnvCountUsed, witEnvSlots]; rw [h]
    rw [ite_eq_left (by show ((1#64 : BitVec 64) &&& 3#64 == 1#64) = true; decide)]
  have hTombs : lkEnvCountTombs (witEnvSlots pAxDecl) = 0 := by
    have h := countP_set_replicate (fun s : LkEnvSlot => (s.state &&& 3#64) == 2#64)
      LkEnvSlot.empty ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ (by decide)
      16 witEnvSlotIdx hIdxLt
    dsimp only [lkEnvCountTombs, witEnvSlots]; rw [h]
    rw [ite_eq_right (by show ¬ ((1#64 : BitVec 64) &&& 3#64 == 2#64) = true; decide)]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hSlLen, hUsed,
    hTombs, ?_, ?_, ?_, ?_⟩
  · intro i hi hst1; dsimp only; intro d hdist
    rw [hSlotAt i hi] at hst1
    by_cases hix : i = witEnvSlotIdx
    · subst hix; rw [ite_eq_left rfl] at hst1
      have hStart : (LkName.anonymous.hash.toNat) % 16 = witEnvSlotIdx := by decide
      rw [hSlotAt witEnvSlotIdx hi, ite_eq_left rfl, hSlLen] at hdist
      dsimp only at hdist; rw [hStart] at hdist
      simp [UnivAddDeclOwned.probeDist] at hdist; omega
    · rw [ite_eq_right hix] at hst1; simp [LkEnvSlot.empty] at hst1
  · intro s hs hst1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [hSlotAt i hi] at hst1 ⊢
    by_cases hix : i = witEnvSlotIdx
    · rw [ite_eq_left hix]
      exact ⟨.anonymous, witAxCInfo, rfl, rfl, hDenAxCInfo, rfl⟩
    · rw [ite_eq_right hix] at hst1; simp [LkEnvSlot.empty] at hst1
  · intro s hs hstN
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [hSlotAt i hi] at hstN ⊢
    by_cases hix : i = witEnvSlotIdx
    · rw [ite_eq_left hix] at hstN
      exact absurd (by show ((1#64 : BitVec 64) &&& 3#64) = 1#64; decide) hstN
    · rw [ite_eq_right hix]; rfl
  · intro i j hi hj hsi hsj _ _ _
    rw [hSlotAt i hi] at hsi; rw [hSlotAt j hj] at hsj
    by_cases hix : i = witEnvSlotIdx
    · by_cases hjx : j = witEnvSlotIdx
      · exact hix.trans hjx.symm
      · rw [ite_eq_right hjx] at hsj; simp [LkEnvSlot.empty] at hsj
    · rw [ite_eq_right hix] at hsi; simp [LkEnvSlot.empty] at hsi

private theorem wit_build_zone_w {pDs pMut pSort pCval pAxVal pAxDecl pSlots : BitVec 64}
    {regs : List RegionEntry} {dsRest : List (BitVec 64)}
    (hDs0 : pDs ≠ 0#64) (hdsLen : dsRest.length = 16)
    (hMut0 : pMut ≠ 0#64) (hMutAl : pMut.toNat % 16 = 0) (hMutNs : isTaggedScalar pMut = false)
    (hSort0 : pSort ≠ 0#64) (hSortAl : pSort.toNat % 16 = 0)
    (hSortNs : isTaggedScalar pSort = false)
    (hCv0 : pCval ≠ 0#64) (hCvAl : pCval.toNat % 16 = 0) (hCvNs : isTaggedScalar pCval = false)
    (hAv0 : pAxVal ≠ 0#64) (hAvAl : pAxVal.toNat % 16 = 0) (hAvNs : isTaggedScalar pAxVal = false)
    (hAd0 : pAxDecl ≠ 0#64) (hAdAl : pAxDecl.toNat % 16 = 0)
    (hAdNs : isTaggedScalar pAxDecl = false)
    (hnd7 : [pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots].Nodup) :
    let oMut := witMutObj
    let oSort := witSortObj
    let oCval := witCvalObj pSort
    let oAxVal := witAxValObj pCval
    let oAxDecl := witAxDeclObj pAxVal
    let H : LkHeapMap := fun q =>
      if q = pMut then some oMut
      else if q = pSort then some oSort
      else if q = pCval then some oCval
      else if q = pAxVal then some oAxVal
      else if q = pAxDecl then some oAxDecl
      else none
    let raw : RawMap := AllocMap.empty.insert pSlots 512
    let live : AllocMap :=
      ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert pCval 32).insert
        pAxVal 32).insert pAxDecl 16).insert pSlots 512
    let rm : LkRtMeta := ⟨pDs, 0, 16, 5, 0, 0⟩
    let addrs : List (BitVec 64) := [pMut, pSort, pCval, pAxVal, pAxDecl]
    ∃ w : LkDecodeZoneData witRt H LkHeapMap.empty [] raw 0 AllocMap.empty,
      w.regs = regs ∧ w.live = live ∧ w.rm = rm ∧ w.addrs = addrs ∧
      w.dsRest = dsRest ∧ w.dsCapBytes = 128 := by
  intro oMut oSort oCval oAxVal oAxDecl H raw live rm addrs
  have hne : pDs ≠ pMut ∧ pDs ≠ pSort ∧ pDs ≠ pCval ∧ pDs ≠ pAxVal ∧ pDs ≠ pAxDecl ∧
      pDs ≠ pSlots ∧ pMut ≠ pSort ∧ pMut ≠ pCval ∧ pMut ≠ pAxVal ∧ pMut ≠ pAxDecl ∧
      pMut ≠ pSlots ∧ pSort ≠ pCval ∧ pSort ≠ pAxVal ∧ pSort ≠ pAxDecl ∧ pSort ≠ pSlots ∧
      pCval ≠ pAxVal ∧ pCval ≠ pAxDecl ∧ pCval ≠ pSlots ∧ pAxVal ≠ pAxDecl ∧ pAxVal ≠ pSlots ∧
      pAxDecl ≠ pSlots := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd7
    exact ⟨hnd7.1.1, hnd7.1.2.1, hnd7.1.2.2.1, hnd7.1.2.2.2.1, hnd7.1.2.2.2.2.1, hnd7.1.2.2.2.2.2,
      hnd7.2.1.1, hnd7.2.1.2.1, hnd7.2.1.2.2.1, hnd7.2.1.2.2.2.1, hnd7.2.1.2.2.2.2,
      hnd7.2.2.1.1, hnd7.2.2.1.2.1, hnd7.2.2.1.2.2.1, hnd7.2.2.1.2.2.2,
      hnd7.2.2.2.1.1, hnd7.2.2.2.1.2.1, hnd7.2.2.2.1.2.2,
      hnd7.2.2.2.2.1.1, hnd7.2.2.2.2.1.2, hnd7.2.2.2.2.2.1⟩
  have hAddrsNd : addrs.Nodup := by
    simp only [addrs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hLiveLook : live pDs = some 128 ∧ live pMut = some 16 ∧ live pSort = some 32 ∧
      live pCval = some 32 ∧ live pAxVal = some 32 ∧ live pAxDecl = some 16 ∧
      live pSlots = some 512 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [live, AllocMap.insert, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2.1]
    · simp [live, AllocMap.insert, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1]
    · simp [live, AllocMap.insert, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · simp [live, AllocMap.insert, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · simp [live, AllocMap.insert, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · simp [live, AllocMap.insert, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    · simp only [live, AllocMap.insert, ↓reduceIte]
  refine ⟨
    { regs := regs, live := live, rm := rm, addrs := addrs, dsRest := dsRest, dsCapBytes := 128
      nd := hAddrsNd, qnd := List.nodup_nil
      disjHQ := fun _ => Or.inr rfl
      domH := fun p => by
        dsimp only [H, addrs]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        by_cases h1 : p = pMut; · subst h1; simp
        by_cases h2 : p = pSort; · subst h2; simp [h1]
        by_cases h3 : p = pCval; · subst h3; simp [h1, h2]
        by_cases h4 : p = pAxVal; · subst h4; simp [h1, h2, h3]
        by_cases h5 : p = pAxDecl; · subst h5; simp [h1, h2, h3, h4]
        simp [h1, h2, h3, h4, h5]
      domQ := fun _ => by simp [LkHeapMap.empty]
      delLen := rfl, delLe := by dsimp [rm]; decide, liveObjs := rfl
      cap0 := fun h => by cases h
      capPos := fun _ => ⟨hDs0, hLiveLook.1, by dsimp [rm]; decide, by decide,
        by simp [hdsLen, rm]⟩
      rawInLive := fun p c hp => by
        dsimp only [raw, AllocMap.insert, AllocMap.empty] at hp
        split at hp
        · rename_i heq; subst heq; cases hp; exact hLiveLook.2.2.2.2.2.2
        · cases hp
      popInLive := fun _ _ h => by cases h
      rawDisj := fun p c hp => by
        dsimp only [raw, AllocMap.insert, AllocMap.empty] at hp
        split at hp
        · rename_i heq; subst heq
          refine ⟨?_, rfl, fun _ => hne.2.2.2.2.2.1.symm, fun q o lc hq => by
            rcases hq with hq | hq
            · dsimp only [H] at hq
              split at hq <;> try (cases hq; intro h; cases h)
              split at hq <;> try (cases hq; intro h; cases h)
              split at hq <;> try (cases hq; intro h; cases h)
              split at hq <;> try (cases hq; intro h; cases h)
              split at hq <;> try (cases hq; intro h; cases h)
              cases hq
            · cases hq⟩
          dsimp only [H]
          simp [hne.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
            hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
            hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
            hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
        · cases hp
      rawDisjPop := fun _ _ _ => rfl
      objWf := fun p o ho => by
        rcases ho with ho | ho
        · dsimp only [H] at ho
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [oMut, witMutObj]
            refine ⟨hMut0, hMutNs, hMutAl, by decide, hLiveLook.2.1,
              ⟨by decide, by decide, by decide, by decide, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by decide, by decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [oSort, witSortObj]
            refine ⟨hSort0, hSortNs, hSortAl, by decide, hLiveLook.2.2.1,
              ⟨by decide, by decide, by decide, by decide, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by decide, by decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [oCval, witCvalObj]
            refine ⟨hCv0, hCvNs, hCvAl, by decide, hLiveLook.2.2.2.1,
              ⟨by decide, by simp, by simp; decide, by simp, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by simp, by dsimp; decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [oAxVal, witAxValObj]
            refine ⟨hAv0, hAvNs, hAvAl, by decide, hLiveLook.2.2.2.2.1,
              ⟨by decide, by simp, by simp; decide, by simp, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by simp, by dsimp; decide⟩,
              fun _ _ hp => by cases hp⟩
          split at ho
          · rename_i h; subst h; cases ho
            dsimp only [oAxDecl, witAxDeclObj]
            refine ⟨hAd0, hAdNs, hAdAl, by decide, hLiveLook.2.2.2.2.2.1,
              ⟨by decide, by simp, by simp; decide, by simp, by decide⟩,
              fun _ _ hp => by cases hp; exact ⟨by simp, by dsimp; decide⟩,
              fun _ _ hp => by cases hp⟩
          cases ho
        · cases ho
      mpzWf := fun _ _ _ _ _ _ _ ho hpay => by
        rcases ho with ho | ho
        · dsimp only [H] at ho
          repeat (split at ho; · (cases ho; cases hpay))
          cases ho
        · cases ho
      liveDom := fun p => by
        dsimp only [live, addrs, rm, raw, AllocMap.insert, AllocMap.empty]
        simp only [List.mem_cons, List.not_mem_nil, or_false, show (0 : Nat) < 16 by decide,
          true_and]
        constructor
        · rintro ⟨c, hc⟩
          by_cases h7 : p = pSlots; · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨512, by simp [h7]⟩)))
          simp only [h7, ↓reduceIte] at hc
          by_cases h6 : p = pAxDecl; · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h6))))
          simp only [h6, ↓reduceIte] at hc
          by_cases h5 : p = pAxVal; · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h5))))
          simp only [h5, ↓reduceIte] at hc
          by_cases h4 : p = pCval; · exact Or.inl (Or.inr (Or.inr (Or.inl h4)))
          simp only [h4, ↓reduceIte] at hc
          by_cases h3 : p = pSort; · exact Or.inl (Or.inr (Or.inl h3))
          simp only [h3, ↓reduceIte] at hc
          by_cases h2 : p = pMut; · exact Or.inl (Or.inl h2)
          simp only [h2, ↓reduceIte] at hc
          by_cases h1 : p = pDs; · exact Or.inr (Or.inr (Or.inl h1))
          simp only [h1, ↓reduceIte] at hc; cases hc
        · rintro (hA | hQ | hDs | ⟨c, hc⟩ | ⟨_, hp⟩ | ⟨q, o, _, hq, hmpz⟩)
          · rcases hA with rfl | rfl | rfl | rfl | rfl
            · exact ⟨16, hLiveLook.2.1⟩
            · exact ⟨32, hLiveLook.2.2.1⟩
            · exact ⟨32, hLiveLook.2.2.2.1⟩
            · exact ⟨32, hLiveLook.2.2.2.2.1⟩
            · exact ⟨16, hLiveLook.2.2.2.2.2.1⟩
          · cases hQ
          · subst hDs; exact ⟨128, hLiveLook.1⟩
          · split at hc
            · rename_i heq; subst heq; exact ⟨512, hLiveLook.2.2.2.2.2.2⟩
            · cases hc
          · cases hp
          · rcases hq with hq | hq
            · dsimp only [H] at hq
              repeat (split at hq; · (cases hq; cases hmpz))
              cases hq
            · cases hq },
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wit_populate_mem {pDs pMut pSort pCval pAxVal pAxDecl pSlots : BitVec 64}
    {qi : BitVec 32} {regs : List RegionEntry} {live : AllocMap} {st : DecodeSt} {m0 : Mem 64}
    (hm0 : (MultiHeapInv witRt regs live ⋆
       region (witRt + 1552#64) 48 ⋆ region witEnvRaw 64 ⋆ region witStRaw 216 ⋆
       region pDs 128 ⋆ region pMut 16 ⋆ region pSort 32 ⋆ region pCval 32 ⋆
       region pAxVal 32 ⋆ region pAxDecl 16 ⋆ region pSlots 512) m0) :
    let rm : LkRtMeta := ⟨pDs, 0, 16, 5, 0, 0⟩
    ∃ (dsRest : List (BitVec 64)) (m9 : Mem 64), dsRest.length = 16 ∧
      (lkDelStackMem rm [] dsRest 128 ⋆
       (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
        witMutObj.atPtr pMut ⋆ witSortObj.atPtr pSort ⋆ (witCvalObj pSort).atPtr pCval ⋆
        (witAxValObj pCval).atPtr pAxVal ⋆ (witAxDeclObj pAxVal).atPtr pAxDecl ⋆
        lkEnvFullMem witEnvRaw pSlots 16#64 1#64 0#64 qi 0#32 0#64 0#64 0#64 ⋆
        lkEnvSlots pSlots (witEnvSlots pAxDecl) ⋆
        (LkDecodeTcStateData.init 1#64
          (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st witStRaw witRt
          0#64 witEnvRaw)) m9 := by
  let rm : LkRtMeta := ⟨pDs, 0, 16, 5, 0, 0⟩
  obtain ⟨mRm, hmRm, hRegRm⟩ := rtMeta_mem_bytes_w witRt rm
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hm0) mRm hmRm hRegRm
  obtain ⟨mE, hmE, hRegE⟩ :=
    envStruct_mem_bytes_w witEnvRaw pSlots 16#64 1#64 0#64 qi 0#32 0#64 0#64
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mE hmE hRegE
  obtain ⟨mT, hmT, hRegT⟩ := tcInit_mem_bytes_w st witStRaw witRt witEnvRaw 1#64
    (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2) mT hmT hRegT
  obtain ⟨mMut, hmMut, hRegMut⟩ :=
    ctorObj_mem_bytes_w (p := pMut) (hdr := witMutObj.hdr) (cap := 16)
    (objs := [1#64]) (sc := []) (by decide) (by decide)
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mMut hmMut hRegMut
  obtain ⟨mSort, hmSort, hRegSort⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := witSortObj.hdr)
    (cap := 32) (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data)
    (by decide) (by decide)
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mSort hmSort hRegSort
  obtain ⟨mCv, hmCv, hRegCv⟩ := ctorObj_mem_bytes_w (p := pCval) (hdr := (witCvalObj pSort).hdr)
    (cap := 32) (objs := [1#64, 1#64, pSort]) (sc := []) (by simp) (by decide)
  obtain ⟨m6, hm6⟩ := region_replace_w (by fperm hm5) mCv hmCv hRegCv
  obtain ⟨mAv, hmAv, hRegAv⟩ := ctorObj_mem_bytes_w (p := pAxVal) (hdr := (witAxValObj pCval).hdr)
    (cap := 32) (objs := [pCval]) (sc := [0]) (by simp) (by decide)
  obtain ⟨m7, hm7⟩ := region_replace_w (by fperm hm6) mAv hmAv hRegAv
  obtain ⟨mAd, hmAd, hRegAd⟩ :=
    ctorObj_mem_bytes_w (p := pAxDecl) (hdr := (witAxDeclObj pAxVal).hdr)
    (cap := 16) (objs := [pAxVal]) (sc := []) (by simp) (by decide)
  obtain ⟨m8, hm8⟩ := region_replace_w (by fperm hm7) mAd hmAd hRegAd
  have hSlLen : (witEnvSlots pAxDecl).length = 16 := by simp [witEnvSlots]
  obtain ⟨mSl, hmSl, hRegSl⟩ := envSlots_mem_bytes_w (p := pSlots) (slots := witEnvSlots pAxDecl)
    (by rw [hSlLen]; decide)
  rw [hSlLen] at hRegSl
  obtain ⟨m9, hm9⟩ := region_replace_w (by fperm hm8) mSl hmSl hRegSl
  obtain ⟨mDs, mRest9, hu9, hd9, hDsReg, hRest9⟩ := sep_iff.mp (by fperm hm9 :
    (region pDs 128 ⋆
      (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
       witMutObj.atPtr pMut ⋆ witSortObj.atPtr pSort ⋆ (witCvalObj pSort).atPtr pCval ⋆
       (witAxValObj pCval).atPtr pAxVal ⋆ (witAxDeclObj pAxVal).atPtr pAxDecl ⋆
       lkEnvFullMem witEnvRaw pSlots 16#64 1#64 0#64 qi 0#32 0#64 0#64 0#64 ⋆
       lkEnvSlots pSlots (witEnvSlots pAxDecl) ⋆
       (LkDecodeTcStateData.init 1#64
         (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st witStRaw witRt
         0#64 witEnvRaw)) m9)
  obtain ⟨dsRest, hdsLen, hdsArr⟩ := region_to_array64 16 (by decide) hDsReg
  have hDelMem : lkDelStackMem rm [] dsRest 128 mDs := by
    unfold lkDelStackMem; rw [ite_eq_right (by decide : (16 : Nat) ≠ 0)]
    simp only [List.nil_append]
    rw [show (128 - 16 * 8 : Nat) = 0 from rfl, region_zero, sep_emp]; exact hdsArr
  exact ⟨dsRest, m9, hdsLen, sep_iff.mpr ⟨mDs, mRest9, hu9, hd9, hDelMem, hRest9⟩⟩

/-- Complete `0`-hyp concrete witness state builder supporting arbitrary `qi : BitVec 32`
(`0#32` for `quotInit = false`, `1#32` for `quotInit = true`) with **`rm.delCap = 16 > 0`**,
non-empty 16-slot `sfSafeEnvInv`, `sfSafeTcInv`, live `pMut` (`.mutualDefnDecl []`), live
`pAxDecl` (`.axDecl witAxVal`), AND 2 fresh 33500 B regions preventing OOM on BOTH `ctx` & `ops`! -/
private theorem wit_full_state_builder (qi : BitVec 32) :
    ∃ (pMut pAxDecl pSlots : BitVec 64) (st : DecodeSt) (regs : List RegionEntry)
      (m : Mem 64) (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty),
      let ed := witEnvData pSlots pAxDecl qi
      let td := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      w.rm.delCap = 16 ∧ w.regs = regs ∧
      (∀ p c, w.live p = some c → p.toNat < 0x200000) ∧
      (∃ i, ∃ hi : i < regs.length,
        (regs[i]'hi).base = 0x200000#64 ∧ (regs[i]'hi).cap = 33500 ∧
        (regs[i]'hi).live = AllocMap.empty) ∧
      (∃ j, ∃ hj : j < regs.length,
        (regs[j]'hj).base = 0x220000#64 ∧ (regs[j]'hj).cap = 33500 ∧
        (regs[j]'hj).live = AllocMap.empty) ∧
      (∀ q, 0 < bagAdd ed.bag (bagAdd td.bag restRoots) q → LkDecodeLiveAt st.1 q) ∧
      LkDecodeNoDangling st.1 ∧
      LkDecodeRcCons st.1 w.addrs (bagAdd ed.bag (bagAdd td.bag restRoots)) ∧
      sfSafeEnvInv st witEnvRaw ed ∧
      sfSafeTcInv st witStRaw witEnvRaw td ∧
      lkDecodeModel.denDecl st 9#64 .quotDecl ∧
      lkDecodeModel.denDecl st pMut witMutDecl ∧
      lkDecodeModel.denDecl st pAxDecl witAxDecl ∧
      (w.mem ⋆ ed.mem st witEnvRaw ⋆ td.mem st witStRaw witRt 0#64 witEnvRaw) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, hDsAl, hDsNw, hDsLt, hMut0, hMutAl, hMutNs, hMutLt,
    hSort0, hSortAl, hSortNs, hSortLt, hCv0, hCvAl, hCvNs, hCvLt,
    hAv0, hAvAl, hAvNs, hAvLt, hAd0, hAdAl, hAdNs, hAdLt,
    hSl0, hSlAl, hSlNw, hSlLt, hnd7, hR1, hR2, hm0⟩ := wit_base_9reg_heap
  have hne : pDs ≠ pMut ∧ pDs ≠ pSort ∧ pDs ≠ pCval ∧ pDs ≠ pAxVal ∧ pDs ≠ pAxDecl ∧
      pDs ≠ pSlots ∧ pMut ≠ pSort ∧ pMut ≠ pCval ∧ pMut ≠ pAxVal ∧ pMut ≠ pAxDecl ∧
      pMut ≠ pSlots ∧ pSort ≠ pCval ∧ pSort ≠ pAxVal ∧ pSort ≠ pAxDecl ∧ pSort ≠ pSlots ∧
      pCval ≠ pAxVal ∧ pCval ≠ pAxDecl ∧ pCval ≠ pSlots ∧ pAxVal ≠ pAxDecl ∧ pAxVal ≠ pSlots ∧
      pAxDecl ≠ pSlots := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd7
    exact ⟨hnd7.1.1, hnd7.1.2.1, hnd7.1.2.2.1, hnd7.1.2.2.2.1, hnd7.1.2.2.2.2.1, hnd7.1.2.2.2.2.2,
      hnd7.2.1.1, hnd7.2.1.2.1, hnd7.2.1.2.2.1, hnd7.2.1.2.2.2.1, hnd7.2.1.2.2.2.2,
      hnd7.2.2.1.1, hnd7.2.2.1.2.1, hnd7.2.2.1.2.2.1, hnd7.2.2.1.2.2.2,
      hnd7.2.2.2.1.1, hnd7.2.2.2.1.2.1, hnd7.2.2.2.1.2.2,
      hnd7.2.2.2.2.1.1, hnd7.2.2.2.2.1.2, hnd7.2.2.2.2.2.1⟩
  let oMut := witMutObj
  let oSort := witSortObj
  let oCval := witCvalObj pSort
  let oAxVal := witAxValObj pCval
  let oAxDecl := witAxDeclObj pAxVal
  let H : LkHeapMap := fun q =>
    if q = pMut then some oMut
    else if q = pSort then some oSort
    else if q = pCval then some oCval
    else if q = pAxVal then some oAxVal
    else if q = pAxDecl then some oAxDecl
    else none
  let raw : RawMap := AllocMap.empty.insert pSlots 512
  let st : DecodeSt := (H, raw)
  let live : AllocMap :=
    ((((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert pCval 32).insert
      pAxVal 32).insert pAxDecl 16).insert pSlots 512
  let rm : LkRtMeta := ⟨pDs, 0, 16, 5, 0, 0⟩
  let addrs : List (BitVec 64) := [pMut, pSort, pCval, pAxVal, pAxDecl]
  -- Populate all raw regions via `wit_populate_mem`:
  have hSlLen : (witEnvSlots pAxDecl).length = 16 := by simp [witEnvSlots]
  obtain ⟨dsRest, m9, hdsLen, hm9a⟩ := wit_populate_mem (qi := qi) (st := st) hm0
  -- Check `H` lookups & `lkHeapObjsMem H addrs`:
  have hHMut : H pMut = some oMut := by simp [H]
  have hHSort : H pSort = some oSort := by simp [H, hne.2.2.2.2.2.2.1.symm]
  have hHCv : H pCval = some oCval := by
    simp [H, hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hHAv : H pAxVal = some oAxVal := by
    simp [H, hne.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hHAd : H pAxDecl = some oAxDecl := by
    simp [H, hne.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hObjsEq : lkHeapObjsMem H addrs =
      (oMut.atPtr pMut ⋆ oSort.atPtr pSort ⋆ oCval.atPtr pCval ⋆ oAxVal.atPtr pAxVal ⋆
       oAxDecl.atPtr pAxDecl) := by
    dsimp only [addrs, lkHeapObjsMem]
    rw [hHMut, hHSort, hHCv, hHAv, hHAd, sep_emp]; funext mx; apply propext
    exact ⟨fun h => by fperm h, fun h => by fperm h⟩
  -- Build `LkDecodeZoneData` with `rm.delCap = 16 > 0` via opaque `wit_build_zone_w`!
  obtain ⟨w, hwRegs, hwLive, hwRm, hwAddrs, hwDsRest, hwDsCap⟩ :=
    wit_build_zone_w (regs := regs) hDs0 hdsLen hMut0 hMutAl hMutNs hSort0 hSortAl hSortNs
      hCv0 hCvAl hCvNs hAv0 hAvAl hAvNs hAd0 hAdAl hAdNs hnd7
  let ed := witEnvData pSlots pAxDecl qi
  let td := LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
  -- Realizations of `pMut` and `pAxDecl`:
  have hDenMut : lkDecodeModel.denDecl st pMut witMutDecl :=
    ⟨hMut0, 1#64, ⟨hMut0, hMutNs, Or.inl ⟨oMut, hHMut, rfl, rfl, rfl⟩⟩, rfl⟩
  have hDenSort : LiveExprIn st.1 pSort (.sort .zero) :=
    ⟨1#64, ⟨hSort0, hSortNs, Or.inl ⟨oSort, hHSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hDenCval : witAxCval.Realizes st.1 LkPersistMap.empty pCval :=
    ⟨1#64, 1#64, pSort, ⟨hCv0, hCvNs, Or.inl ⟨oCval, hHCv, rfl, rfl, rfl⟩⟩, rfl, rfl, hDenSort⟩
  have hDenAxVal : witAxVal.Realizes st.1 LkPersistMap.empty pAxVal :=
    ⟨pCval, ⟨hAv0, hAvNs, Or.inl ⟨oAxVal, hHAv, rfl, rfl, rfl⟩⟩, hDenCval⟩
  have hDenAxDecl : lkDecodeModel.denDecl st pAxDecl witAxDecl :=
    ⟨hAd0, pAxVal, ⟨hAd0, hAdNs, Or.inl ⟨oAxDecl, hHAd, rfl, rfl, rfl⟩⟩, hDenAxVal⟩
  have hDenAxCInfo : LiveCInfoIn st.1 pAxDecl witAxCInfo :=
    ⟨pAxVal, ⟨hAd0, hAdNs, Or.inl ⟨oAxDecl, hHAd, rfl, rfl, rfl⟩⟩, hDenAxVal⟩
  have ⟨hEdBag, hEnvInv⟩ := wit_envData_ok (qi := qi) hSl0 hDenAxCInfo
  have hTdBag : td.bag = bagSingle 1#64 := LkDecodeTcStateData.init_bag _ _
  -- Check `LkDecodeNoDangling st.1` & `LkDecodeRcCons st.1 addrs totalBag`:
  have hNoDang : LkDecodeNoDangling st.1 := by
    intro p o hp c hc
    dsimp only [st, H] at hp
    split at hp
    · cases hp; simp [oMut, witMutObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inl (by decide))
    split at hp
    · cases hp; simp [oSort, witSortObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inl (by decide))
    split at hp
    · cases hp; simp [oCval, witCvalObj, LkObjPayload.children] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨oSort, hHSort⟩)
    split at hp
    · cases hp; simp [oAxVal, witAxValObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inr ⟨oCval, hHCv⟩)
    split at hp
    · cases hp; simp [oAxDecl, witAxDeclObj, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inr ⟨oAxVal, hHAv⟩)
    cases hp
  have hRcCons : LkDecodeRcCons st.1 addrs (bagAdd ed.bag (bagAdd td.bag restRoots)) := by
    intro p o hp
    have hInCount : ∀ q, internalRefsAux st.1 q addrs =
        (if q = pSort then 1 else 0) + (if q = pCval then 1 else 0) +
        (if q = pAxVal then 1 else 0) +
        (if q = 1#64 then 4 else 0) := by
      intro q
      simp only [internalRefsAux, addrs, st, hHMut, hHSort, hHCv, hHAv, hHAd,
        oMut, oSort, oCval, oAxVal, oAxDecl, witMutObj, witSortObj, witCvalObj, witAxValObj,
        witAxDeclObj, LkObjPayload.children, countPtr]
      have h1 : ∀ a : BitVec 64, (if a = q then (1 : Nat) else 0) = if q == a then 1 else 0 :=
        fun a => by
          by_cases h : a = q
          · subst h; simp
          · simp [h, Ne.symm h]
      have h2 : ∀ a : BitVec 64, (if q = a then (1 : Nat) else 0) = if q == a then 1 else 0 :=
        fun a => by
          by_cases h : q = a
          · subst h; simp
          · simp [h]
      have h4 : (if q = 1#64 then (4 : Nat) else 0) = if q == 1#64 then 4 else 0 := by
        by_cases h : q = 1#64
        · subst h; simp
        · simp [h]
      simp only [h1, h2, h4]
      cases (q == 1#64) <;> cases (q == pSort) <;> cases (q == pCval) <;> cases (q == pAxVal) <;>
        decide
    have h1Ne : pMut ≠ 1#64 ∧ pSort ≠ 1#64 ∧ pCval ≠ 1#64 ∧ pAxVal ≠ 1#64 ∧ pAxDecl ≠ 1#64 :=
      ⟨fun h => by rw [h] at hMutNs; simp [isTaggedScalar] at hMutNs,
       fun h => by rw [h] at hSortNs; simp [isTaggedScalar] at hSortNs,
       fun h => by rw [h] at hCvNs; simp [isTaggedScalar] at hCvNs,
       fun h => by rw [h] at hAvNs; simp [isTaggedScalar] at hAvNs,
       fun h => by rw [h] at hAdNs; simp [isTaggedScalar] at hAdNs⟩
    dsimp only [st, H] at hp
    split at hp
    · rename_i h; subst h; cases hp; dsimp only [oMut, witMutObj]
      refine Or.inr ⟨?_, by decide, by decide⟩
      rw [hInCount, hEdBag, hTdBag]; dsimp only [restRoots, bagAdd, bagSingle]
      simp [hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.1, h1Ne.1]
    split at hp
    · rename_i h; subst h; cases hp; dsimp only [oSort, witSortObj]
      refine Or.inr ⟨?_, by decide, by decide⟩
      rw [hInCount, hEdBag, hTdBag]; dsimp only [restRoots, bagAdd, bagSingle]
      simp [hne.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1Ne.2.1]
    split at hp
    · rename_i h; subst h; cases hp; dsimp only [oCval, witCvalObj]
      refine Or.inr ⟨?_, by decide, by decide⟩
      rw [hInCount, hEdBag, hTdBag]; dsimp only [restRoots, bagAdd, bagSingle]
      simp [hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1Ne.2.2.1]
    split at hp
    · rename_i h; subst h; cases hp; dsimp only [oAxVal, witAxValObj]
      refine Or.inr ⟨?_, by decide, by decide⟩
      rw [hInCount, hEdBag, hTdBag]; dsimp only [restRoots, bagAdd, bagSingle]
      simp [hne.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h1Ne.2.2.2.1]
    split at hp
    · rename_i h; subst h; cases hp; dsimp only [oAxDecl, witAxDeclObj]
      refine Or.inr ⟨?_, by decide, by decide⟩
      rw [hInCount, hEdBag, hTdBag]; dsimp only [restRoots, bagAdd, bagSingle]
      simp [hne.2.2.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, h1Ne.2.2.2.2]
    cases hp
  -- Check `sfSafeTcInv st witStRaw witEnvRaw td`:
  have hTcInv : sfSafeTcInv st witStRaw witEnvRaw td :=
    ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩,
     sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
     sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
     sfSafeExprPsetInv_empty st, sfSafeExprPsetInv_empty st⟩
  have hRootLive : ∀ q, 0 < bagAdd ed.bag (bagAdd td.bag restRoots) q → LkDecodeLiveAt st.1 q := by
    intro q hq; rw [hEdBag, hTdBag] at hq; dsimp only [restRoots, bagAdd, bagSingle] at hq
    by_cases h1 : q = pAxDecl; · subst h1; exact Or.inr (Or.inr ⟨oAxDecl, hHAd⟩)
    by_cases h2 : q = 1#64; · subst h2; exact Or.inr (Or.inl (by decide))
    by_cases h3 : q = pMut; · subst h3; exact Or.inr (Or.inr ⟨oMut, hHMut⟩)
    simp [h1, h2, h3] at hq
  have hFinalMem : (w.mem ⋆ ed.mem st witEnvRaw ⋆ td.mem st witStRaw witRt 0#64 witEnvRaw) m9 := by
    have hSlLive : lkDecodeRawLive st pSlots 512 512 :=
      ⟨by simp [st, raw], hSl0, by decide, by decide, hSlNw⟩
    have hEMem : ∀ mx, (lkEnvFullMem witEnvRaw pSlots 16#64 1#64 0#64 qi 0#32 0#64 0#64 0#64 ⋆
        lkEnvSlots pSlots (witEnvSlots pAxDecl)) mx → ed.mem st witEnvRaw mx := fun mx hmx => by
      unfold LkDecodeEnvData.mem; dsimp only [ed, witEnvData]
      simp only [hSl0, ↓reduceIte]
      refine ⟨hSlLen, hSlLive, ?_⟩
      unfold lkDecodeModel; dsimp only [lkDecodeRawSlack]
      rw [show (512 - (16#64 : BitVec 64).toNat * 32 : Nat) = 0 from rfl, region_zero, sep_emp]
      fperm hmx
    have hWMem : ∀ mx, (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
        lkDelStackMem rm [] dsRest 128 ⋆
        oMut.atPtr pMut ⋆ oSort.atPtr pSort ⋆ oCval.atPtr pCval ⋆ oAxVal.atPtr pAxVal ⋆
        oAxDecl.atPtr pAxDecl) mx → w.mem mx := fun mx hmx => by
      unfold LkDecodeZoneData.mem; rw [hwRegs, hwLive, hwRm, hwAddrs, hwDsRest, hwDsCap]
      rw [hObjsEq]; dsimp only [lkHeapObjsMem]; rw [sep_emp]; fperm hmx
    have s1 := sep_mono hEMem (by fperm hm9a)
    have s2 := sep_mono hWMem (by fperm s1)
    fperm s2
  have hLiveLt : ∀ p c, w.live p = some c → p.toNat < 0x200000 := by
    intro p c hc; rw [hwLive] at hc; dsimp only [live, AllocMap.insert, AllocMap.empty] at hc
    by_cases h7 : p = pSlots; · subst h7; exact hSlLt
    simp only [h7, ↓reduceIte] at hc
    by_cases h6 : p = pAxDecl; · subst h6; exact hAdLt
    simp only [h6, ↓reduceIte] at hc
    by_cases h5 : p = pAxVal; · subst h5; exact hAvLt
    simp only [h5, ↓reduceIte] at hc
    by_cases h4 : p = pCval; · subst h4; exact hCvLt
    simp only [h4, ↓reduceIte] at hc
    by_cases h3 : p = pSort; · subst h3; exact hSortLt
    simp only [h3, ↓reduceIte] at hc
    by_cases h2 : p = pMut; · subst h2; exact hMutLt
    simp only [h2, ↓reduceIte] at hc
    by_cases h1 : p = pDs; · subst h1; exact hDsLt
    simp only [h1, ↓reduceIte] at hc; cases hc
  exact ⟨pMut, pAxDecl, pSlots, st, regs, m9, w, by rw [hwRm], hwRegs, hLiveLt, hR1, hR2,
    hRootLive, hNoDang, by rw [hwAddrs]; exact hRcCons, hEnvInv, hTcInv, ⟨by decide, rfl⟩,
    hDenMut, hDenAxDecl, hFinalMem⟩

/-! ## 4. Shared No-OOM `lk_sf_check_decl_hooks` Execution Helper (for Witness 2 & Witness 3) -/

private theorem wit_zone_insert2 {st0 : DecodeSt}
    (w0 : LkDecodeZoneData witRt st0.1 LkHeapMap.empty [] st0.2 0 AllocMap.empty)
    {regs2 : List RegionEntry} {ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    (hctxNeOps : ctxRaw ≠ opsRaw)
    (hnoneC : w0.live ctxRaw = none) (hnoneO : (w0.live.insert ctxRaw cCap) opsRaw = none) :
    ∃ w1 : LkDecodeZoneData witRt st0.1 LkHeapMap.empty []
        ((st0.2.insert ctxRaw cCap).insert opsRaw oCap) 0 AllocMap.empty,
      w1.regs = regs2 ∧ w1.live = (w0.live.insert ctxRaw cCap).insert opsRaw oCap ∧
      w1.rm = w0.rm ∧ w1.addrs = w0.addrs ∧ w1.dsRest = w0.dsRest ∧
      w1.dsCapBytes = w0.dsCapBytes := by
  refine ⟨
    { regs := regs2, live := (w0.live.insert ctxRaw cCap).insert opsRaw oCap
      rm := w0.rm, addrs := w0.addrs, dsRest := w0.dsRest, dsCapBytes := w0.dsCapBytes
      nd := w0.nd, qnd := w0.qnd, disjHQ := w0.disjHQ, domH := w0.domH, domQ := w0.domQ
      delLen := w0.delLen, delLe := w0.delLe, liveObjs := w0.liveObjs, cap0 := w0.cap0
      capPos := fun hpos => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := w0.capPos hpos
        have hdNeC : w0.rm.delStack ≠ ctxRaw := fun heq => by rw [heq, hnoneC] at h2; cases h2
        have hdNeO : w0.rm.delStack ≠ opsRaw := fun heq => by
          rw [← heq, AllocMap.insert_ne _ hdNeC, h2] at hnoneO; cases hnoneO
        exact ⟨h1, by simp [AllocMap.insert, hdNeO, hdNeC, h2], h3, h4, h5⟩
      rawInLive := fun p c hp => by
        by_cases hO : p = opsRaw
        · subst hO; simpa [AllocMap.insert] using hp
        by_cases hC : p = ctxRaw
        · subst hC; simpa [AllocMap.insert, hO] using hp
        simp only [AllocMap.insert, hO, hC, ↓reduceIte] at hp ⊢
        exact w0.rawInLive p c hp
      popInLive := fun _ _ h => by cases h
      rawDisj := fun p c hp => by
        have hNotIn : ∀ q, w0.live q = none →
            st0.1 q = none ∧ LkHeapMap.empty q = none ∧ (0 < w0.rm.delCap → q ≠ w0.rm.delStack) ∧
            ∀ r o lcap, (st0.1 r = some o ∨ LkHeapMap.empty r = some o) →
              o.pay.mpzBuf? ≠ some (q, lcap) := fun q hq => by
          have hnd : ¬ ∃ c, w0.live q = some c := by rw [hq]; simp
          rw [w0.liveDom q] at hnd
          refine ⟨?_, rfl, fun hpos heq => hnd (Or.inr (Or.inr (Or.inl ⟨hpos, heq⟩))),
            fun r o lcap hro hmpz => hnd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨r, o, lcap, hro, hmpz⟩)))))⟩
          cases hstq : st0.1 q with
          | none => rfl
          | some o => exact absurd (Or.inl ((w0.domH q).mp ⟨o, hstq⟩)) hnd
        dsimp only [AllocMap.insert] at hp
        split at hp
        · rename_i heq; subst heq
          have h0 : w0.live p = none := by
            rw [AllocMap.insert_ne _ (Ne.symm hctxNeOps)] at hnoneO; exact hnoneO
          exact hNotIn p h0
        · split at hp
          · rename_i heq; subst heq; exact hNotIn p hnoneC
          · exact w0.rawDisj p c hp
      rawDisjPop := fun _ _ _ => rfl
      objWf := fun p o ho => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := w0.objWf p o ho
        have hpNeC : p ≠ ctxRaw := fun heq => by rw [heq, hnoneC] at h5; cases h5
        have hpNeO : p ≠ opsRaw := fun heq => by
          rw [← heq, AllocMap.insert_ne _ hpNeC, h5] at hnoneO; cases hnoneO
        exact ⟨h1, h2, h3, h4, by simp [AllocMap.insert, hpNeO, hpNeC, h5], h6, h7,
          fun mpD lcap hmp => by
            obtain ⟨m1, m2, m3⟩ := h8 mpD lcap hmp
            have hmNeC : mpD ≠ ctxRaw := fun heq => by rw [heq, hnoneC] at m3; cases m3
            have hmNeO : mpD ≠ opsRaw := fun heq => by
              rw [← heq, AllocMap.insert_ne _ hmNeC, m3] at hnoneO; cases hnoneO
            exact ⟨m1, m2, by simp [AllocMap.insert, hmNeO, hmNeC, m3]⟩⟩
      mpzWf := w0.mpzWf
      liveDom := fun p => by
        by_cases hO : p = opsRaw
        · subst hO; simp [AllocMap.insert]
        by_cases hC : p = ctxRaw
        · subst hC; simp [AllocMap.insert, hO]
        simpa [AllocMap.insert, hO, hC] using w0.liveDom p },
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wit_exec_checkDeclHooks_free2 {qi wantRc : BitVec 32}
    {pMut pAxDecl pSlots ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {st1 : DecodeSt} {m4 : Mem 64}
    (hctxNeOps : ctxRaw ≠ opsRaw) (hSlNeO : pSlots ≠ opsRaw) (hSlNeC : pSlots ≠ ctxRaw)
    (hctxLive1 : lkDecodeModel.rawLive st1 ctxRaw 40 cCap)
    (hopsLive1 : lkDecodeModel.rawLive st1 opsRaw 56 oCap)
    (hEnv1 : sfSafeEnvInv st1 witEnvRaw (witEnvData pSlots pAxDecl qi))
    (hTc1 : sfSafeTcInv st1 witStRaw witEnvRaw
      (LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)))
    (hm4 : (lkDecodeModel.inv witRt st1
        (bagAdd (witEnvData pSlots pAxDecl qi).bag
          (bagAdd (LkDecodeTcStateData.init 1#64
            (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
            (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
      (witEnvData pSlots pAxDecl qi).mem st1 witEnvRaw ⋆
      (LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
        witEnvRaw ⋆
      lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
        witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
      lkDecodeModel.rawSlack opsRaw 56 oCap) m4) :
    let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
    c0MheapFreeSpec (witRt, opsRaw, ()) m4
      (fun () m5 =>
        c0MheapFreeSpec (witRt, ctxRaw, ()) m5
          (fun () m6 =>
            wantRc = wantRc ∧
            ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
              sfSafeEnvInv st' witEnvRaw ed' ∧ sfSafeTcInv st' witStRaw witEnvRaw td' ∧
              (lkDecodeModel.inv witRt st'
                  (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag restRoots))) ⋆
               ed'.mem st' witEnvRaw ⋆ td'.mem st' witStRaw witRt 0#64 witEnvRaw) m6)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  let ed0 := witEnvData pSlots pAxDecl qi
  let td0 := LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
  have hm4r : (lkDecodeModel.inv witRt st1 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
      region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
      region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw) m4 := by
    have s1 := sf_adOps_to_region56 (by fperm [lkAddDeclTcOpsMem, sfAdOpsMem] hm4)
    have s2 := sf_ctx_to_region40 (by fperm [lkSfCtxMem, sfCtxMem] s1 :
      (sfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
        (lkDecodeModel.inv witRt st1 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
         ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw ⋆
         lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
         region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap)) m4)
    fperm s2
  refine lkDecodeInv_mheap_free_eqH (st := st1) (roots := bagAdd ed0.bag (bagAdd td0.bag restRoots))
    (sz := 56) (cap := oCap)
    (R := region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw)
    hopsLive1 (by fperm hm4r) (fun st2 m5 hH2 hp2 hm5 => ?_)
  refine lkDecodeInv_mheap_free_eqH (st := st2) (roots := bagAdd ed0.bag (bagAdd td0.bag restRoots))
    (sz := 40) (cap := cCap)
    (R := ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw)
    (hp2.2 ctxRaw 40 cCap hctxNeOps hctxLive1) (by fperm hm5) (fun st3 m6 hH3 hp3 hm6 => ?_)
  have hpRaw13 : ∀ p sz tk, p ≠ opsRaw → p ≠ ctxRaw →
      lkDecodeModel.rawLive st1 p sz tk → lkDecodeModel.rawLive st3 p sz tk :=
    fun p sz tk h1 h2 hl => hp3.2 p sz tk h2 (hp2.2 p sz tk h1 hl)
  have hEdMem3 : ∀ mx, ed0.mem st1 witEnvRaw mx → ed0.mem st3 witEnvRaw mx :=
    fun mx hmx => by
      unfold LkDecodeEnvData.mem at hmx ⊢; dsimp only [ed0, witEnvData] at hmx ⊢
      by_cases h0 : pSlots = 0#64
      · simp only [h0, ↓reduceIte] at hmx ⊢; exact hmx
      · simp only [h0, ↓reduceIte] at hmx ⊢
        exact ⟨hmx.1, hpRaw13 _ _ _ hSlNeO hSlNeC hmx.2.1, hmx.2.2⟩
  have hTdMem3 : ∀ mx, td0.mem st1 witStRaw witRt 0#64 witEnvRaw mx →
      td0.mem st3 witStRaw witRt 0#64 witEnvRaw mx :=
    fun mx hmx => by
      dsimp only [td0] at hmx ⊢
      unfold LkDecodeTcStateData.mem LkDecodeTcStateData.init LkDecodeExprMapData.mem
        LkDecodeExprMapData.empty LkDecodeExprPsetData.mem LkDecodeExprPsetData.empty at hmx ⊢
      exact hmx
  have hEnv3 : sfSafeEnvInv st3 witEnvRaw ed0 := by
    unfold sfSafeEnvInv at hEnv1 ⊢; rw [hH3, hH2]; exact hEnv1
  have hTc3 : sfSafeTcInv st3 witStRaw witEnvRaw td0 := by
    unfold sfSafeTcInv at hTc1 ⊢
    refine ⟨hTc1.1, hTc1.2.1, ?_, sfSafeExprMapInv_empty st3, sfSafeExprMapInv_empty st3,
      sfSafeExprMapInv_empty st3, sfSafeExprMapInv_empty st3, sfSafeExprMapInv_empty st3,
      sfSafeExprPsetInv_empty st3, sfSafeExprPsetInv_empty st3⟩
    exact ⟨.anonymous, by decide, rfl⟩
  have s1 := sep_mono hEdMem3 (by fperm hm6)
  have s2 := sep_mono hTdMem3 (by fperm s1)
  refine ⟨rfl, st3, bagEmpty, ed0, td0, hEnv3, hTc3, ?_⟩
  rw [bagAdd_empty_left]; fperm s2

private theorem witAddDeclSpec_mono : SpecMono witAddDeclSpec := by
  have hBotM : SpecMono (as := [i64, i64, i64, i64, i32, i64]) (bs := [.bool, i32])
      (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ h _ => False.elim h
  have hAxM := lkLeanAddAxiomGenSpec_mono lkCheckCvDupSpec_mono
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hLdM := lkLeanAddDeclExtSpec_mono sfBotCodeSpec lkQuotInitTrueSpec_mono hAxM hBotM hBotM
    hBotM lkAddMutEmptySpec_mono
  exact fun _ _ _ _ _ _ h hi => lkCps_mono hLdM h fun _ _ h' => hi _ _ h'

private theorem wit_exec_checkDeclHooks_split2 {qi : BitVec 32}
    {pMut pAxDecl pSlots ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {st0 : DecodeSt} {regs2 : List RegionEntry} {m2 : Mem 64}
    {w0 : LkDecodeZoneData witRt st0.1 LkHeapMap.empty [] st0.2 0 AllocMap.empty}
    (hctxNe : ctxRaw ≠ 0#64) (hopsNe : opsRaw ≠ 0#64)
    (hge40 : 40 ≤ cCap) (hge16c : 16 ≤ cCap) (hnwC : ctxRaw.toNat + cCap < 2 ^ 64)
    (hge56 : 56 ≤ oCap) (hge16o : 16 ≤ oCap) (hnwO : opsRaw.toNat + oCap < 2 ^ 64)
    (hnoneC : w0.live ctxRaw = none) (hnoneO : (w0.live.insert ctxRaw cCap) opsRaw = none)
    (hRL0 : ∀ q, 0 < bagAdd (witEnvData pSlots pAxDecl qi).bag
        (bagAdd (LkDecodeTcStateData.init 1#64
          (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
          (bagAdd (bagSingle pMut) (bagSingle pAxDecl))) q → LkDecodeLiveAt st0.1 q)
    (hND0 : LkDecodeNoDangling st0.1)
    (hRC0 : LkDecodeRcCons st0.1 w0.addrs
      (bagAdd (witEnvData pSlots pAxDecl qi).bag
        (bagAdd (LkDecodeTcStateData.init 1#64
          (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
          (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))))
    (hm2 : (MultiHeapInv witRt regs2 ((w0.live.insert ctxRaw cCap).insert opsRaw oCap) ⋆
      region opsRaw oCap ⋆ region ctxRaw cCap ⋆
      lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      (witEnvData pSlots pAxDecl qi).mem st0 witEnvRaw ⋆
      (LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st0 witStRaw witRt 0#64
        witEnvRaw) m2)
    {K : Mem 64 → Prop}
    (hk : ∀ m3,
      let st1 : DecodeSt := (st0.1, (st0.2.insert ctxRaw cCap).insert opsRaw oCap)
      let ed0 := witEnvData pSlots pAxDecl qi
      let td0 := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      ctxRaw ≠ opsRaw →
      lkDecodeModel.rawLive st1 ctxRaw 40 cCap → lkDecodeModel.rawLive st1 opsRaw 56 oCap →
      (lkDecodeModel.inv witRt st1 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
        ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw ⋆
        lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
        lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
          witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap) m3 → K m3) :
    ∃ fChk fEs fProp fDeq fInd c0 c1 c2 c3 c4 c5 o0 o1 o2 o3 o4 o5 o6 o7 R,
      witStepSafeRo.codeAddr "lk_sf_ad_check" = some fChk ∧
      witStepSafeRo.codeAddr "lk_sf_ad_ensure_sort" = some fEs ∧
      witStepSafeRo.codeAddr "lk_sf_ad_is_prop" = some fProp ∧
      witStepSafeRo.codeAddr "lk_sf_ad_is_def_eq" = some fDeq ∧
      witStepSafeRo.codeAddr "lk_sf_ad_add_inductive" = some fInd ∧
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
        lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ R) m2 ∧
      ∀ m3,
        (lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw fChk fEs fProp fDeq fInd ctxRaw 0#32 0#32 ⋆ R) m3 →
        K m3 := by
  let ed0 := witEnvData pSlots pAxDecl qi
  let td0 := LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
  have hctxNeOps : ctxRaw ≠ opsRaw := fun heq => by
    subst heq; rw [AllocMap.insert_self] at hnoneO; cases hnoneO
  have hSpC : (region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
      (MultiHeapInv witRt regs2 ((w0.live.insert ctxRaw cCap).insert opsRaw oCap) ⋆
       region opsRaw oCap ⋆ lkRtMetaMem witRt w0.rm ⋆
       lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
       lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw)) m2 := by
    have hr := sep_mono (P := region ctxRaw cCap)
      (P' := region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40))
      (fun _ hx => by
        rw [show cCap = 40 + (cCap - 40) by omega] at hx
        rw [region_split (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega)] at hx
        exact hx)
      (by fperm hm2)
    fperm hr
  obtain ⟨c0, c1, c2, c3, c4, c5, hm2a⟩ := sf_region40_to_ctx (ctx := ctxRaw) (by fperm hSpC)
  have hSpO : (region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56) ⋆
      (MultiHeapInv witRt regs2 ((w0.live.insert ctxRaw cCap).insert opsRaw oCap) ⋆
       sfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
       lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
       lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw)) m2 := by
    have hr := sep_mono (P := region opsRaw oCap)
      (P' := region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56))
      (fun _ hx => by
        rw [show oCap = 56 + (oCap - 56) by omega] at hx
        rw [region_split (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega)] at hx
        exact hx)
      (by fperm hm2a)
    fperm hr
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2b⟩ :=
    sf_region56_to_adOps (ops := opsRaw) (by fperm hSpO)
  refine ⟨witStepSafeAdAddrs.pChk, witStepSafeAdAddrs.pES, witStepSafeAdAddrs.pIP,
    witStepSafeAdAddrs.pDE, witStepSafeAdAddrs.pAI,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    MultiHeapInv witRt regs2 ((w0.live.insert ctxRaw cCap).insert opsRaw oCap) ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56) ⋆
      lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw,
    witStepSafeAdAddrs.hChk, witStepSafeAdAddrs.hES, witStepSafeAdAddrs.hIP,
    witStepSafeAdAddrs.hDE, witStepSafeAdAddrs.hAI,
    by
      have hCtxEq : sfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 = lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 := rfl
      have hOpsEq : sfAdOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 =
          lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 := rfl
      rw [hCtxEq, hOpsEq] at hm2b; fperm hm2b,
    fun m3 hm3 => ?_⟩
  let st1 : DecodeSt := (st0.1, (st0.2.insert ctxRaw cCap).insert opsRaw oCap)
  have hctxLive1 : lkDecodeModel.rawLive st1 ctxRaw 40 cCap :=
    ⟨by simp [st1, AllocMap.insert, hctxNeOps], hctxNe, hge40, hge16c, hnwC⟩
  have hopsLive1 : lkDecodeModel.rawLive st1 opsRaw 56 oCap :=
    ⟨by simp [st1, AllocMap.insert], hopsNe, hge56, hge16o, hnwO⟩
  have hstRaw : ∀ p sz tk, lkDecodeModel.rawLive st0 p sz tk →
      lkDecodeModel.rawLive st1 p sz tk := by
    intro p sz tk hl
    have hpLive0 : w0.live p = some tk := w0.rawInLive p tk hl.1
    have hpNeC : p ≠ ctxRaw := fun heq => by subst heq; rw [hpLive0] at hnoneC; cases hnoneC
    have hpNeO : p ≠ opsRaw := fun heq => by
      subst heq; rw [AllocMap.insert_ne _ hpNeC, hpLive0] at hnoneO; cases hnoneO
    exact ⟨by simp [st1, AllocMap.insert, hpNeO, hpNeC, hl.1], hl.2⟩
  obtain ⟨w1, hw1Regs, hw1Live, hw1Rm, hw1Addrs, hw1DsRest, hw1DsCap⟩ :=
    wit_zone_insert2 w0 (regs2 := regs2) hctxNeOps hnoneC hnoneO
  have hm3Inv : (lkDecodeModel.inv witRt st1 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
      ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw ⋆
      lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
        witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
      lkDecodeModel.rawSlack opsRaw 56 oCap) m3 := by
    have hW1 : ∀ mx, (MultiHeapInv witRt regs2 ((w0.live.insert ctxRaw cCap).insert opsRaw oCap) ⋆
        lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
        lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) mx →
        lkDecodeModel.inv witRt st1 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) mx := fun mx hmx =>
      ⟨w1, hRL0, hND0, by rw [hw1Addrs]; exact hRC0, by
        unfold LkDecodeZoneData.mem
        rw [hw1Regs, hw1Live, hw1Rm, hw1Addrs, hw1DsRest, hw1DsCap]; fperm hmx⟩
    have s1 := sep_mono hW1 (by fperm hm3)
    have s2 := sep_mono (fun _ => envMem_mono_ad (d := ed0) (envRaw := witEnvRaw) hstRaw)
      (by fperm s1)
    have s3 := sep_mono (fun _ => tcMem_mono_ad (d := td0) (stRaw := witStRaw) (rt := witRt)
      (pool := 0#64) (envRaw := witEnvRaw) hstRaw) (by fperm s2)
    change (lkDecodeModel.inv witRt st1 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
        ed0.mem st1 witEnvRaw ⋆ td0.mem st1 witStRaw witRt 0#64 witEnvRaw ⋆
        lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
        region (ctxRaw + 40#64) (cCap - 40) ⋆
        lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
          witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
        region (opsRaw + 56#64) (oCap - 56)) m3
    fperm s3
  exact hk m3 hctxNeOps hctxLive1 hopsLive1 hm3Inv

private theorem wit_exec_checkDeclHooks_cells0 {qi : BitVec 32}
    {pAxDecl pSlots : BitVec 64} {st0 : DecodeSt} {m0 : Mem 64}
    {w0 : LkDecodeZoneData witRt st0.1 LkHeapMap.empty [] st0.2 0 AllocMap.empty}
    (hSlNe0 : pSlots ≠ 0#64)
    (hm0 : (w0.mem ⋆ (witEnvData pSlots pAxDecl qi).mem st0 witEnvRaw ⋆
      (LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st0 witStRaw witRt 0#64
        witEnvRaw) m0) :
    ∃ R0 : Mem 64 → Prop,
      (cell64 (witStRaw + 16#64) witEnvRaw ⋆ cell64 (witEnvRaw + 48#64) 0#64 ⋆ R0) m0 := by
  let ed0 := witEnvData pSlots pAxDecl qi
  let td0 := LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  obtain ⟨mW, mET, hu1, hd1, hW, hET⟩ := sep_iff.mp (by fperm hm0 :
    (w0.mem ⋆ (ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw)) m0)
  obtain ⟨mE, mT, hu2, hd2, hE, hT⟩ := sep_iff.mp hET
  unfold LkDecodeEnvData.mem at hE; dsimp only [ed0, witEnvData] at hE
  simp only [hSlNe0, ↓reduceIte] at hE
  have hE2 : ∃ Re, (cell64 (witEnvRaw + 48#64) 0#64 ⋆ Re) mE := by
    have hEm := hE.2.2; unfold lkEnvFullMem at hEm
    exact ⟨_, by fperm hEm⟩
  have hT2 : ∃ Rt, (cell64 (witStRaw + 16#64) witEnvRaw ⋆ Rt) mT := by
    unfold LkDecodeTcStateData.mem at hT
    exact ⟨_, by fperm hT⟩
  obtain ⟨Re, hRe⟩ := hE2
  obtain ⟨Rt, hRt⟩ := hT2
  have hComb := sep_iff.mpr ⟨mW, mET, hu1, hd1, hW, sep_iff.mpr ⟨mE, mT, hu2, hd2, hRe, hRt⟩⟩
  exact ⟨w0.mem ⋆ Re ⋆ Rt, by fperm hComb⟩

private theorem wit_exec_checkDeclHooks_mal2 {qi : BitVec 32}
    {pAxDecl pSlots : BitVec 64} {st0 : DecodeSt} {regs0 : List RegionEntry} {m0 : Mem 64}
    {w0 : LkDecodeZoneData witRt st0.1 LkHeapMap.empty [] st0.2 0 AllocMap.empty}
    (hRegs0 : w0.regs = regs0)
    (hLiveLt : ∀ p c, w0.live p = some c → p.toNat < 0x200000)
    (hR1 : ∃ i, ∃ hi : i < regs0.length,
      (regs0[i]'hi).base = 0x200000#64 ∧ (regs0[i]'hi).cap = 33500 ∧
      (regs0[i]'hi).live = AllocMap.empty)
    (hR2 : ∃ j, ∃ hj : j < regs0.length,
      (regs0[j]'hj).base = 0x220000#64 ∧ (regs0[j]'hj).cap = 33500 ∧
      (regs0[j]'hj).live = AllocMap.empty)
    (hm0 : (w0.mem ⋆ (witEnvData pSlots pAxDecl qi).mem st0 witEnvRaw ⋆
      (LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st0 witStRaw witRt 0#64
        witEnvRaw) m0)
    {Q1 : Mem 64 → Prop} {Q2 : BitVec 64 → Mem 64 → Prop}
    {K : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hk : ∀ (ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (regs2 : List RegionEntry) (m2 : Mem 64),
      ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 →
      40 ≤ cCap → 16 ≤ cCap → ctxRaw.toNat + cCap < 2 ^ 64 →
      56 ≤ oCap → 16 ≤ oCap → opsRaw.toNat + oCap < 2 ^ 64 →
      w0.live ctxRaw = none → (w0.live.insert ctxRaw cCap) opsRaw = none →
      (MultiHeapInv witRt regs2 ((w0.live.insert ctxRaw cCap).insert opsRaw oCap) ⋆
        region opsRaw oCap ⋆ region ctxRaw cCap ⋆
        lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
        lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        (witEnvData pSlots pAxDecl qi).mem st0 witEnvRaw ⋆
        (LkDecodeTcStateData.init 1#64
          (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st0 witStRaw witRt 0#64
          witEnvRaw) m2 →
      K ctxRaw opsRaw m2) :
    TypeChecker.EngineWpState.lkCps c0MheapMallocSpec (witRt, 40#64, ())
      (fun (ctxRaw, ()) m1 =>
        if ctxRaw = 0#64 then Q1 m1
        else TypeChecker.EngineWpState.lkCps c0MheapMallocSpec (witRt, 56#64, ())
          (fun (opsRaw, ()) m2 =>
            if opsRaw = 0#64 then Q2 ctxRaw m2 else K ctxRaw opsRaw m2) m1) m0 := by
  let ed0 := witEnvData pSlots pAxDecl qi
  let td0 := LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  refine ⟨w0.regs, w0.live,
    lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw,
    by unfold LkDecodeZoneData.mem at hm0; fperm hm0, fun ctxRaw m1 hmal1 => ?_⟩
  rcases hmal1 with ⟨rfl, hoom1, _⟩ |
    ⟨regs1, cCap, hgeom1, hctxNe, _, hge40, _, hge16c, _, hnwC, hnoneC, hm1⟩
  · exfalso; obtain ⟨i, hi, _, hc1, hl1⟩ := hR1
    have hi0 : i < w0.regs.length := hRegs0 ▸ hi
    have hmo := hoom1 (w0.regs[i]'hi0) (List.getElem_mem hi0)
    have heqR : w0.regs[i]'hi0 = regs0[i]'hi := by cases hRegs0; rfl
    rw [heqR, hl1, hc1] at hmo
    exact not_mayOom_small_empty (by decide) hmo
  dsimp only; rw [ite_eq_right hctxNe]
  refine ⟨regs1, w0.live.insert ctxRaw cCap, region ctxRaw cCap ⋆
    lkRtMetaMem witRt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem st0.1 w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw,
    by fperm hm1, fun opsRaw m2 hmal2 => ?_⟩
  rcases hmal2 with ⟨rfl, hoom2, hm2⟩ |
    ⟨regs2, oCap, hgeom2, hopsNe, _, hge56, _, hge16o, _, hnwO, hnoneO, hm2⟩
  · exfalso
    obtain ⟨i, hi, hb1, hc1, _⟩ := hR1
    obtain ⟨j, hj, hb2, hc2, _⟩ := hR2
    exact not_oom_of_two_fresh_regions_w (by decide) ⟨i, hi, hb1, hc1⟩ ⟨j, hj, hb2, hc2⟩
      hLiveLt (hRegs0 ▸ hgeom1) (by fperm hm2) hoom2
  dsimp only; rw [ite_eq_right hopsNe]
  exact hk ctxRaw opsRaw cCap oCap regs2 m2 hctxNe hopsNe hge40 hge16c hnwC hge56 hge16o hnwO
    hnoneC hnoneO (by fperm hm2)

private theorem wit_exec_checkDeclHooks_spec
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hAdM : SpecMono S_addDecl)
    (qi : BitVec 32)
    (declSel : BitVec 64 → BitVec 64 → BitVec 64)
    (hDeclNe : ∀ a b, a ≠ 0#64 → b ≠ 0#64 → declSel a b ≠ 0#64)
    (wantRc : BitVec 32)
    (hBody : ∀ (pMut pAxDecl pSlots : BitVec 64) (st1 : DecodeSt) (ctxRaw opsRaw : BitVec 64)
        (cCap oCap : Nat) (m3 : Mem 64),
      ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 →
      lkDecodeModel.rawLive st1 ctxRaw 40 cCap → lkDecodeModel.rawLive st1 opsRaw 56 oCap →
      sfSafeEnvInv st1 witEnvRaw (witEnvData pSlots pAxDecl qi) →
      sfSafeTcInv st1 witStRaw witEnvRaw
        (LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)) →
      lkDecodeModel.denDecl st1 pMut witMutDecl → lkDecodeModel.denDecl st1 pAxDecl witAxDecl →
      (lkDecodeModel.inv witRt st1
          (bagAdd (witEnvData pSlots pAxDecl qi).bag
            (bagAdd (LkDecodeTcStateData.init 1#64
              (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
              (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
       (witEnvData pSlots pAxDecl qi).mem st1 witEnvRaw ⋆
       (LkDecodeTcStateData.init 1#64
         (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
         witEnvRaw ⋆
       lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
       lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
       lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
         witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
       lkDecodeModel.rawSlack opsRaw 56 oCap) m3 →
      S_addDecl
        (witRt, 0#64, witEnvRaw, declSel pMut pAxDecl, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          rc = wantRc ∧
          (lkDecodeModel.inv witRt st1
              (bagAdd (witEnvData pSlots pAxDecl qi).bag
                (bagAdd (LkDecodeTcStateData.init 1#64
                  (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
                  (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
           (witEnvData pSlots pAxDecl qi).mem st1 witEnvRaw ⋆
           (LkDecodeTcStateData.init 1#64
             (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
             witEnvRaw ⋆
           lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
           lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
           lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
             witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
           lkDecodeModel.rawSlack opsRaw 56 oCap) m4)
        (fun _ _ _ _ => False)) :
    ∃ (pMut pAxDecl pSlots : BitVec 64) (st0 : DecodeSt) (m0 : Mem 64),
      let ed0 := witEnvData pSlots pAxDecl qi
      let td0 := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      sfSafeEnvInv st0 witEnvRaw ed0 ∧ sfSafeTcInv st0 witStRaw witEnvRaw td0 ∧
      (lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw) m0 ∧
      lkSfCheckDeclHooksSpec witStepSafeRo c0MheapMallocSpec c0MheapFreeSpec S_addDecl
        (witRt, 0#64, witStRaw, declSel pMut pAxDecl, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' =>
          rc = wantRc ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
            sfSafeEnvInv st' witEnvRaw ed' ∧ sfSafeTcInv st' witStRaw witEnvRaw td' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag restRoots))) ⋆
             ed'.mem st' witEnvRaw ⋆ td'.mem st' witStRaw witRt 0#64 witEnvRaw) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pMut, pAxDecl, pSlots, st0, regs0, m0, w0,
    _, hRegs0, hLiveLt, hR1, hR2, hRL0, hND0, hRC0, hEnv0, hTc0, _, hDM0, hDA0, hm0⟩ :=
    wit_full_state_builder qi
  let ed0 := witEnvData pSlots pAxDecl qi
  let td0 := LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
  have hInv0 : (lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
      ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw) m0 := by
    have h0 := sep_mono (P := w0.mem)
      (P' := lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)))
      (fun _ hw => ⟨w0, hRL0, hND0, hRC0, hw⟩)
      (by fperm hm0 : (w0.mem ⋆ (ed0.mem st0 witEnvRaw ⋆
        td0.mem st0 witStRaw witRt 0#64 witEnvRaw)) m0)
    fperm h0
  refine ⟨pMut, pAxDecl, pSlots, st0, m0, hEnv0, hTc0, hInv0, ?_⟩
  dsimp only [lkSfCheckDeclHooksSpec]
  rw [ite_eq_right (by decide : ¬ (witRt = 0#64 ∨ witStRaw = 0#64))]
  have hSlNe0 : pSlots ≠ 0#64 := fun hz => by have h0 := hEnv0.2.1 hz; cases h0.1
  obtain ⟨R0, hR0⟩ := wit_exec_checkDeclHooks_cells0 hSlNe0 hm0
  refine ⟨witEnvRaw, 0#64, R0, by rw [ite_eq_right (by decide : witEnvRaw ≠ 0#64)]; exact hR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨by decide, not_or.mpr ⟨hDeclNe pMut pAxDecl hDM0.1 hDA0.1,
    by decide⟩⟩)]
  refine wit_exec_checkDeclHooks_mal2 hRegs0 hLiveLt hR1 hR2 hm0
    fun ctxRaw opsRaw cCap oCap regs2 m2 hctxNe hopsNe hge40 hge16c hnwC hge56 hge16o hnwO
      hnoneC hnoneO hm2 => ?_
  refine wit_exec_checkDeclHooks_split2 (qi := qi) (w0 := w0)
    hctxNe hopsNe hge40 hge16c hnwC hge56 hge16o hnwO hnoneC hnoneO hRL0 hND0 hRC0
    hm2 fun m3 hctxNeOps hctxLive1 hopsLive1 hm3Inv => ?_
  let st1 : DecodeSt := (st0.1, (st0.2.insert ctxRaw cCap).insert opsRaw oCap)
  have hEnv1 : sfSafeEnvInv st1 witEnvRaw ed0 := hEnv0
  have hTc1 : sfSafeTcInv st1 witStRaw witEnvRaw td0 := hTc0
  -- Step 3: Run `S_addDecl` via `hBody`!
  refine hAdM (witRt, 0#64, witEnvRaw, declSel pMut pAxDecl, 1#32, opsRaw, ()) m3
    _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    (hBody pMut pAxDecl pSlots st1 ctxRaw opsRaw cCap oCap m3 hctxNe hopsNe
      hctxLive1 hopsLive1 hEnv1 hTc1 hDM0 hDA0 hm3Inv) ?_
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨rfl, hm4⟩
  -- Step 4: Free `opsRaw` (56B + slack) and `ctxRaw` (40B + slack) cleanly!
  have hSlLive0 : w0.live pSlots = some 512 := by
    obtain ⟨_, mET, _, _, _, hET⟩ := sep_iff.mp (by fperm hm0 :
      (w0.mem ⋆ (ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw)) m0)
    obtain ⟨_, _, _, _, hE, _⟩ := sep_iff.mp hET
    unfold LkDecodeEnvData.mem at hE; dsimp only [ed0, witEnvData] at hE
    simp only [hSlNe0, ↓reduceIte] at hE
    exact w0.rawInLive pSlots 512 hE.2.1.1
  have hSlNeC : pSlots ≠ ctxRaw := fun heq => by rw [heq, hnoneC] at hSlLive0; cases hSlLive0
  have hSlNeO : pSlots ≠ opsRaw := fun heq => by
    rw [← heq, AllocMap.insert_ne _ hSlNeC, hSlLive0] at hnoneO; cases hnoneO
  exact wit_exec_checkDeclHooks_free2 (qi := qi) (wantRc := rc)
    hctxNeOps hSlNeO hSlNeC hctxLive1 hopsLive1 hEnv1 hTc1 hm4

/-- Execute real compiled `lk_sf_check_decl_hooks` inside `witRealC0Γ` starting from
`wit_full_state_builder`, ruling out OOM on BOTH `c0_mheap_malloc(40)` AND `c0_mheap_malloc(56)`
via the two fresh regions `0x200000#64` and `0x220000#64`, running real compiled
`lk_env_add_decl`, freeing BOTH `opsRaw` and `ctxRaw`, and preserving `lkDecodeModel.inv` +
`sfSafeEnvInv` + `sfSafeTcInv`! -/
private theorem wit_exec_checkDeclHooks_noOom (qi : BitVec 32)
    (declSel : BitVec 64 → BitVec 64 → BitVec 64)
    (hDeclNe : ∀ a b, a ≠ 0#64 → b ≠ 0#64 → declSel a b ≠ 0#64)
    (wantRc : BitVec 32)
    (hBody : ∀ (pMut pAxDecl pSlots : BitVec 64) (st1 : DecodeSt) (ctxRaw opsRaw : BitVec 64)
        (cCap oCap : Nat) (m3 : Mem 64),
      ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 →
      lkDecodeModel.rawLive st1 ctxRaw 40 cCap → lkDecodeModel.rawLive st1 opsRaw 56 oCap →
      sfSafeEnvInv st1 witEnvRaw (witEnvData pSlots pAxDecl qi) →
      sfSafeTcInv st1 witStRaw witEnvRaw
        (LkDecodeTcStateData.init 1#64 (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)) →
      lkDecodeModel.denDecl st1 pMut witMutDecl → lkDecodeModel.denDecl st1 pAxDecl witAxDecl →
      (lkDecodeModel.inv witRt st1
          (bagAdd (witEnvData pSlots pAxDecl qi).bag
            (bagAdd (LkDecodeTcStateData.init 1#64
              (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
              (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
       (witEnvData pSlots pAxDecl qi).mem st1 witEnvRaw ⋆
       (LkDecodeTcStateData.init 1#64
         (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
         witEnvRaw ⋆
       lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
       lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
       lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
         witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
       lkDecodeModel.rawSlack opsRaw 56 oCap) m3 →
      witAddDeclSpec
        (witRt, 0#64, witEnvRaw, declSel pMut pAxDecl, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          rc = wantRc ∧
          (lkDecodeModel.inv witRt st1
              (bagAdd (witEnvData pSlots pAxDecl qi).bag
                (bagAdd (LkDecodeTcStateData.init 1#64
                  (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
                  (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
           (witEnvData pSlots pAxDecl qi).mem st1 witEnvRaw ⋆
           (LkDecodeTcStateData.init 1#64
             (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
             witEnvRaw ⋆
           lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
           lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
           lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
             witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
           lkDecodeModel.rawSlack opsRaw 56 oCap) m4)
        (fun _ _ _ _ => False)) :
    ∃ (pMut pAxDecl pSlots : BitVec 64) (st0 : DecodeSt) (m0 : Mem 64),
      let ed0 := witEnvData pSlots pAxDecl qi
      let td0 := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      sfSafeEnvInv st0 witEnvRaw ed0 ∧ sfSafeTcInv st0 witStRaw witEnvRaw td0 ∧
      (lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw) m0 ∧
      witRealC0Γ "lk_sf_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (witRt, 0#64, witStRaw, declSel pMut pAxDecl, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' =>
          rc = wantRc ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
            sfSafeEnvInv st' witEnvRaw ed' ∧ sfSafeTcInv st' witStRaw witEnvRaw td' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag restRoots))) ⋆
             ed'.mem st' witEnvRaw ⋆ td'.mem st' witStRaw witRt 0#64 witEnvRaw) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pMut, pAxDecl, pSlots, st0, m0, hEnv0, hTc0, hInv0, hSpec⟩ :=
    wit_exec_checkDeclHooks_spec witAddDeclSpec_mono qi declSel hDeclNe wantRc hBody
  exact ⟨pMut, pAxDecl, pSlots, st0, m0, hEnv0, hTc0, hInv0,
    witRealC0Γ_has_check_decl_hooks _ _ _ _ hSpec⟩

/-! ## 5. Three Master `0`-Hypothesis (`isForall = false`) Non-Vacuity Witness Theorems -/

public section

/-- **Master `0`-Hypothesis Witness 1 (`wit_stepSafe_delCap16_quotInitFalse_zero_hyp`,
`isForall = false`!):** concrete finite `Mem 64` simultaneously inhabiting `lkDecodeModel.inv`
with **`rm.delCap = 16 > 0`** (`LkDelStackIdleMem` backed by a real 128 B `c0_mheap_malloc`
buffer), `sfSafeEnvInv` with **`quotInit = false`** (non-empty 16-slot hash table containing
`axiom anon : Sort 0`), `sfSafeTcInv`, and `lkDecodeModel.denDecl st 9#64 .quotDecl`! -/
theorem wit_stepSafe_delCap16_quotInitFalse_zero_hyp :
    ∃ (pMut pAxDecl pSlots : BitVec 64) (st : DecodeSt) (m : Mem 64)
      (w : LkDecodeZoneData witRt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty),
      let ed := witEnvData pSlots pAxDecl 0#32
      let td := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      w.rm.delCap = 16 ∧ ed.qi = 0#32 ∧ ed.len = 1#64 ∧ ed.cap = 16#64 ∧
      sfSafeEnvInv st witEnvRaw ed ∧ sfSafeTcInv st witStRaw witEnvRaw td ∧
      lkDecodeModel.denDecl st 9#64 .quotDecl ∧
      (lkDecodeModel.inv witRt st (bagAdd ed.bag (bagAdd td.bag restRoots)) ⋆
       ed.mem st witEnvRaw ⋆ td.mem st witStRaw witRt 0#64 witEnvRaw) m := by
  obtain ⟨pMut, pAxDecl, pSlots, st, _, m, w, hCap, _, _, _, _,
    hRL, hND, hRC, hEnv, hTc, hQ, _, _, hm⟩ := wit_full_state_builder 0#32
  exact ⟨pMut, pAxDecl, pSlots, st, m, w, hCap, rfl, rfl, rfl, hEnv, hTc, hQ, by
    have h0 := sep_mono (P := w.mem)
      (P' := lkDecodeModel.inv witRt st (bagAdd (witEnvData pSlots pAxDecl 0#32).bag
        (bagAdd (LkDecodeTcStateData.init 1#64
          (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
          (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))))
      (fun _ hw => ⟨w, hRL, hND, hRC, hw⟩)
      (by fperm hm : (w.mem ⋆ ((witEnvData pSlots pAxDecl 0#32).mem st witEnvRaw ⋆
        (LkDecodeTcStateData.init 1#64
          (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st witStRaw witRt
          0#64 witEnvRaw)) m)
    fperm h0⟩

/-- **Master `0`-Hypothesis Witness 2 (`wit_checkDeclHooks_accepted_rc0_zero_hyp`,
`isForall = false`!):** executes **REAL COMPILED `lk_sf_check_decl_hooks.body`** inside
`witRealC0Γ` on `.quotDecl` (`decl = 9#64`, `check = 1#32`, `qi = 1#32`, `rm.delCap = 16 > 0`),
returning **EXACT `rc = 0#32`** (accepted!) AND preserving `lkDecodeModel.inv` (`MultiHeapInv`),
`sfSafeEnvInv`, and `sfSafeTcInv`! -/
theorem wit_checkDeclHooks_accepted_rc0_zero_hyp :
    ∃ (pMut pAxDecl pSlots : BitVec 64) (st0 : DecodeSt) (m0 : Mem 64),
      let ed0 := witEnvData pSlots pAxDecl 1#32
      let td0 := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      sfSafeEnvInv st0 witEnvRaw ed0 ∧ sfSafeTcInv st0 witStRaw witEnvRaw td0 ∧
      (lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw) m0 ∧
      witRealC0Γ "lk_sf_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (witRt, 0#64, witStRaw, 9#64, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' =>
          rc = 0#32 ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
            sfSafeEnvInv st' witEnvRaw ed' ∧ sfSafeTcInv st' witStRaw witEnvRaw td' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag restRoots))) ⋆
             ed'.mem st' witEnvRaw ⋆ td'.mem st' witStRaw witRt 0#64 witEnvRaw) m')
        (fun _ _ _ _ => False) := by
  refine wit_exec_checkDeclHooks_noOom 1#32 (fun _ _ => 9#64) (fun _ _ _ _ => by decide) 0#32 ?_
  intro pMut pAxDecl pSlots st1 ctxRaw opsRaw cCap oCap m3 _ _ _ _ hEnv1 _ _ _ hm3
  dsimp only [witAddDeclSpec, TypeChecker.EngineWpState.lkCps, lkCps,
    lkCWrapVoidSpec, lkLeanAddDeclExtSpec]
  rw [ite_eq_right (by decide : ¬ (witRt = 0#64 ∨ witEnvRaw = 0#64 ∨ 9#64 = 0#64))]
  dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)]
  rw [ite_eq_left (by decide : BitVec.setWidth 32 (lkUnbox 9#64) = 4#32),
    ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)]
  dsimp only [lkQuotInitTrueSpec]
  have hCellQi : ∃ Rqi : Mem 64 → Prop, (cell (t := i32) (witEnvRaw + 32#64) 1#32 ⋆ Rqi) m3 := by
    have hSlNe : pSlots ≠ 0#64 := fun hz => by
      have h0 := hEnv1.2.1 hz; cases h0.1
    obtain ⟨m1, m2, hu, hd, hmE, hRest⟩ := sep_iff.mp (by fperm hm3 :
      ((witEnvData pSlots pAxDecl 1#32).mem st1 witEnvRaw ⋆
        (lkDecodeModel.inv witRt st1
          (bagAdd (witEnvData pSlots pAxDecl 1#32).bag
            (bagAdd (LkDecodeTcStateData.init 1#64
              (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
              (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
         (LkDecodeTcStateData.init 1#64
           (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
           witEnvRaw ⋆
         lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
         lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
         lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
           witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
         lkDecodeModel.rawSlack opsRaw 56 oCap)) m3)
    unfold LkDecodeEnvData.mem at hmE; dsimp only [witEnvData] at hmE
    simp only [hSlNe, ↓reduceIte] at hmE
    have hFull := hmE.2.2; unfold lkEnvFullMem lkEnvStructMem at hFull
    have hComb := sep_iff.mpr ⟨m1, m2, hu, hd, hFull, hRest⟩
    exact ⟨_, by fperm hComb⟩
  obtain ⟨Rqi, hRqi⟩ := hCellQi
  refine ⟨by decide, by decide, 1#32, Rqi, hRqi, by decide, ?_⟩
  dsimp only [lkCps, lkExpectOkRcSpec]
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  exact ⟨rfl, hm3⟩

/-- **Master `0`-Hypothesis Witness 3 (`wit_checkDeclHooks_rejected_rcNe0_zero_hyp`,
`isForall = false`!):** executes **REAL COMPILED `lk_sf_check_decl_hooks.body`** inside
`witRealC0Γ` on BOTH:
- **(a) Rejected `.mutualDefnDecl []`** (`check = 1#32`, `rm.delCap = 16 > 0`, `quotInit = false`)
  → **EXACT `rc = 13#32` (`≠ 0#32`)**, AND
- **(b) Rejected duplicate-name `.axDecl`** (`axiom anon : Sort 0` against a **non-empty 16-slot
  `sfSafeEnvInv` hash table**, `check = 1#32`, `rm.delCap = 16 > 0`, `quotInit = false`)
  → **EXACT `rc = 2#32` (`≠ 0#32`)**,
preserving `lkDecodeModel.inv` (`MultiHeapInv`), `sfSafeEnvInv`, and `sfSafeTcInv` in BOTH! -/
theorem wit_checkDeclHooks_rejected_rcNe0_zero_hyp :
    (∃ (pMut pAxDecl pSlots : BitVec 64) (st0 : DecodeSt) (m0 : Mem 64),
      let ed0 := witEnvData pSlots pAxDecl 0#32
      let td0 := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      sfSafeEnvInv st0 witEnvRaw ed0 ∧ sfSafeTcInv st0 witStRaw witEnvRaw td0 ∧
      (lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw) m0 ∧
      witRealC0Γ "lk_sf_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (witRt, 0#64, witStRaw, pMut, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' =>
          rc = 13#32 ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
            sfSafeEnvInv st' witEnvRaw ed' ∧ sfSafeTcInv st' witStRaw witEnvRaw td' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag restRoots))) ⋆
             ed'.mem st' witEnvRaw ⋆ td'.mem st' witStRaw witRt 0#64 witEnvRaw) m')
        (fun _ _ _ _ => False)) ∧
    (∃ (pMut pAxDecl pSlots : BitVec 64) (st0 : DecodeSt) (m0 : Mem 64),
      let ed0 := witEnvData pSlots pAxDecl 0#32
      let td0 := LkDecodeTcStateData.init 1#64
        (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
      let restRoots := bagAdd (bagSingle pMut) (bagSingle pAxDecl)
      sfSafeEnvInv st0 witEnvRaw ed0 ∧ sfSafeTcInv st0 witStRaw witEnvRaw td0 ∧
      (lkDecodeModel.inv witRt st0 (bagAdd ed0.bag (bagAdd td0.bag restRoots)) ⋆
       ed0.mem st0 witEnvRaw ⋆ td0.mem st0 witStRaw witRt 0#64 witEnvRaw) m0 ∧
      witRealC0Γ "lk_sf_check_decl_hooks" [i64, i64, i64, i64, i32, i64] [i32]
        (witRt, 0#64, witStRaw, pAxDecl, 1#32, 0#64, ()) m0
        (fun (rc, ()) m' =>
          rc = 2#32 ∧
          ∃ (st' : DecodeSt) (ex' : Bag) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData),
            sfSafeEnvInv st' witEnvRaw ed' ∧ sfSafeTcInv st' witStRaw witEnvRaw td' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag restRoots))) ⋆
             ed'.mem st' witEnvRaw ⋆ td'.mem st' witStRaw witRt 0#64 witEnvRaw) m')
        (fun _ _ _ _ => False)) := by
  constructor
  · -- (a) Rejected `.mutualDefnDecl []` → exact `rc = 13#32`!
    refine wit_exec_checkDeclHooks_noOom 0#32 (fun pMut _ => pMut) (fun _ _ ha _ => ha) 13#32 ?_
    intro pMut pAxDecl pSlots st1 ctxRaw opsRaw cCap oCap m3 _ _ _ _ _ _ hDM _ hm3
    rcases hDM with ⟨hMutNe, vsP, hMutC, hNil⟩
    have hNil1 : vsP = 1#64 := hNil; subst hNil1
    dsimp only [witAddDeclSpec, TypeChecker.EngineWpState.lkCps, lkCps,
      lkCWrapVoidSpec, lkLeanAddDeclExtSpec]
    rw [ite_eq_right (not_or.mpr ⟨by decide, not_or.mpr ⟨by decide, hMutNe⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by decide) (by fperm hm3) hMutC ?_
    dsimp only; rw [ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hMutC.2.1]; decide),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 1#32),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (5#32 : BitVec 32) ≠ 3#32), ite_eq_left rfl]
    refine ⟨by decide, by decide, hMutNe, hMutC.2.1, ?_⟩
    refine lkDecode_objTag_ctor_ad (by decide) (by fperm hm3) hMutC ?_
    refine ⟨rfl, ?_⟩
    refine lkDecode_fieldGet0_ctor_ad (by fperm hm3) hMutC ?_
    exact ⟨Or.inr (by decide : isTaggedScalar 1#64 = true), rfl, hm3⟩
  · -- (b) Rejected duplicate-name `.axDecl` against 16-slot `sfSafeEnvInv` → exact `rc = 2#32`!
    refine wit_exec_checkDeclHooks_noOom 0#32 (fun _ pAxDecl => pAxDecl)
      (fun _ _ _ hb => hb) 2#32 ?_
    intro pMut pAxDecl pSlots st1 ctxRaw opsRaw cCap oCap m3 _ hOpsNe _ _ hEnv1 _ _ hDA hm3
    rcases hDA with ⟨hAdNe, vp, hAdC, cvp, hvC, np, lp, tp, hcvC, hnm, _, _⟩
    have hnp1 : np = 1#64 := hnm; subst hnp1
    dsimp only [witAddDeclSpec, TypeChecker.EngineWpState.lkCps, lkCps,
      lkCWrapVoidSpec, lkLeanAddDeclExtSpec]
    rw [ite_eq_right (not_or.mpr ⟨by decide, not_or.mpr ⟨by decide, hAdNe⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by decide) (by fperm hm3) hAdC ?_
    dsimp only; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 4#32),
      ite_eq_right (by rw [hAdC.2.1]; decide), ite_eq_left rfl]
    dsimp only [lkLeanAddAxiomGenSpec]
    rw [ite_eq_right (not_or.mpr ⟨by decide, not_or.mpr ⟨by decide,
      not_or.mpr ⟨hAdNe, by rw [hAdC.2.1]; decide⟩⟩⟩)]
    refine lkDecode_objTag_ctor_ad (by decide) (by fperm hm3) hAdC ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_fieldGet0_ctor_ad (by fperm hm3) hAdC ?_
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine lkDecode_ctorGet0_ctor_ad (by fperm hm3) hvC ?_
    refine lkDecode_scalarU8_ctor_ad (by fperm hm3) hvC ?_
    dsimp only [lkCps, lkExpVoidCps, lkCheckCvDupSpec]
    refine ⟨by decide, by decide, hcvC.1, hcvC.2.1, hOpsNe,
      witStepSafeAdAddrs.pChk, witStepSafeAdAddrs.pES, _,
      by unfold lkAddDeclTcOpsMem at hm3; fperm hm3, by decide, by decide, ?_⟩
    refine lkDecode_fieldGet0_ctor_ad (by fperm hm3) hcvC ?_
    refine lkDecode_fieldGet1_ctor_ad (by fperm hm3) hcvC ?_
    refine lkDecode_fieldGet2_ctor_ad (by fperm hm3) hcvC ?_
    -- `lk_check_name` → `lk_sf_env_contains_local` finds `LkName.anonymous` in 16-slot table!
    dsimp only [lkCps, lkCheckNameLocalSpec]
    rw [ite_eq_right (by decide : ¬ (witEnvRaw = 0#64 ∨ 1#64 = 0#64))]
    dsimp only [lkSfEnvContainsLocalSpec, TypeChecker.EngineWpState.lkCps, lkSfEnvFindLocalSpec]
    rw [ite_eq_right (by decide : ¬ (witEnvRaw = 0#64 ∨ 1#64 = 0#64))]
    have hSlNe : pSlots ≠ 0#64 := fun hz => by
      have h0 := hEnv1.2.1 hz; cases h0.1
    obtain ⟨m1, m2, hu, hd, hmE, hRest⟩ := sep_iff.mp (by fperm hm3 :
      ((witEnvData pSlots pAxDecl 0#32).mem st1 witEnvRaw ⋆
        (lkDecodeModel.inv witRt st1
          (bagAdd (witEnvData pSlots pAxDecl 0#32).bag
            (bagAdd (LkDecodeTcStateData.init 1#64
              (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).bag
              (bagAdd (bagSingle pMut) (bagSingle pAxDecl)))) ⋆
         (LkDecodeTcStateData.init 1#64
           (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)).mem st1 witStRaw witRt 0#64
           witEnvRaw ⋆
         lkSfCtxMem ctxRaw witStRaw 0#64 0#64 0#64 0#32 0#32 ⋆
         lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
         lkAddDeclTcOpsMem opsRaw witStepSafeAdAddrs.pChk witStepSafeAdAddrs.pES
           witStepSafeAdAddrs.pIP witStepSafeAdAddrs.pDE witStepSafeAdAddrs.pAI ctxRaw 0#32 0#32 ⋆
         lkDecodeModel.rawSlack opsRaw 56 oCap)) m3)
    unfold LkDecodeEnvData.mem at hmE; dsimp only [witEnvData] at hmE
    simp only [hSlNe, ↓reduceIte] at hmE
    have hFull := hmE.2.2; unfold lkEnvFullMem lkEnvStructMem at hFull
    have hComb := sep_iff.mpr ⟨m1, m2, hu, hd, hFull, hRest⟩
    let kns : Nat → Option LkName := fun i => if i = witEnvSlotIdx then some .anonymous else none
    refine ⟨pSlots, 16#64, _, by fperm hComb, ?_⟩
    rw [ite_eq_left ⟨by decide, hSlNe⟩]
    refine ⟨witEnvSlots pAxDecl, kns, .anonymous, _, by decide, by decide,
      by simp [witEnvSlots], by fperm hComb, by dsimp [UpNameAt], ?_, ?_⟩
    · intro i hi
      have hAtI := list_set_replicate_getElem 16 witEnvSlotIdx LkEnvSlot.empty
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ (by decide) i hi
      dsimp only [witEnvSlots, kns] at hAtI ⊢
      rw [hAtI]
      by_cases hix : i = witEnvSlotIdx
      · rw [ite_eq_left hix, ite_eq_left hix]
        exact fun _ => ⟨.anonymous, rfl, by show (1#64 : BitVec 64) ≠ 0#64; decide,
          by dsimp [UpNameAt]⟩
      · rw [ite_eq_right hix, ite_eq_right hix]
        exact fun h => by simp [LkEnvSlot.empty] at h
    · have hIdxLt16 : witEnvSlotIdx < (witEnvSlots pAxDecl).length := by
        simp only [witEnvSlots, List.length_set, List.length_replicate]; decide
      have hAtEq : (witEnvSlots pAxDecl)[witEnvSlotIdx]'hIdxLt16 =
          ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ := by
        have h := list_set_replicate_getElem 16 witEnvSlotIdx LkEnvSlot.empty
          ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ (by decide) witEnvSlotIdx hIdxLt16
        rw [ite_eq_left rfl] at h; exact h
      have hAt : (witEnvSlots pAxDecl)[witEnvSlotIdx]? =
          some ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ := by
        rw [List.getElem?_eq_getElem hIdxLt16, hAtEq]
      have hAtBang : (witEnvSlots pAxDecl)[witEnvSlotIdx]! =
          ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ := by
        rw [getElem!_pos (witEnvSlots pAxDecl) witEnvSlotIdx hIdxLt16, hAtEq]
      have hFind : lkEnvFindSlot (witEnvSlots pAxDecl) kns LkName.anonymous.hash .anonymous
          (16#64 - 1#64) (LkName.anonymous.hash &&& (16#64 - 1#64)) (16#64 : BitVec 64).toNat =
          some witEnvSlotIdx := by
        have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
        have hidx : (LkName.anonymous.hash &&& (16#64 - 1#64)).toNat = witEnvSlotIdx := rfl
        rw [h16]; unfold lkEnvFindSlot; rw [hidx, hAt]; dsimp only
        rw [ite_eq_right (by decide : ¬ ((1#64 : BitVec 64) &&& 3#64) = 0#64),
          ite_eq_left ⟨by decide, rfl, by simp [kns]⟩]
      rw [hFind]; dsimp only; rw [hAtBang]; dsimp only
      rw [ite_eq_left hAdNe]
      simp only [↓reduceIte]
      exact ⟨by decide, rfl, hm3⟩

/-- **Master `0`-Hypothesis Witness 4 (`wit_tcInv_populatedCache_sharedNgPfx_zero_hyp`,
`isForall = false`!):** concrete non-trivial `DecodeSt` + `LkDecodeTcStateData` inhabiting the
strengthened `[P0-2]` `sfSafeTcInv` (`sfExprMapCountUsed ≤ len`, `s.st ∈ {0#32, 1#32}`,
`sfExprPsetCountUsed ≤ len`, `s.st ∈ {0#64, 1#64}`, `cap < 2^58`) with:
- **shared heap `ngPfx`** (`isTaggedScalar td.ngPfx = false`, `oNg.hdr.rc = 2#32`, denoting
  `LkName.num .anonymous 0`, shared between `td.ngPfx` and `pConst`),
- **populated `LkExprMap` cache `td.c0`** (`st = 1#32` and `st = 0#32` slots),
- **populated `LkExprPairSet` cache `td.s0`** (`st = 1#64` and `st = 0#64` slots), AND
- exact `LkDecodeNoDangling` and `LkDecodeRcCons`! -/
theorem wit_tcInv_populatedCache_sharedNgPfx_zero_hyp :
    ∃ (st : DecodeSt) (td : LkDecodeTcStateData) (addrs : List (BitVec 64)) (oNg : LkHeapObj),
      isTaggedScalar td.ngPfx = false ∧
      st.1 td.ngPfx = some oNg ∧ oNg.hdr.rc = 2#32 ∧
      td.c0.es ≠ 0#64 ∧ sfExprMapCountUsed td.c0.slots = 1 ∧
      td.s0.es ≠ 0#64 ∧ sfExprPsetCountUsed td.s0.slots = 1 ∧
      sfSafeTcInv st witStRaw witEnvRaw td ∧
      LkDecodeNoDangling st.1 ∧ LkDecodeRcCons st.1 addrs td.bag := by
  let pNg : BitVec 64 := 0x100000#64
  let pConst : BitVec 64 := 0x100040#64
  let pSort : BitVec 64 := 0x100080#64
  let pMap : BitVec 64 := 0x100100#64
  let pPset : BitVec 64 := 0x100200#64
  let nmV : LkName := .num .anonymous 0
  let eConstV : LkExpr := .const nmV []
  let eSortV : LkExpr := .sort .zero
  let oNg : LkHeapObj :=
    ⟨⟨2#32, 32#16, 2#8, 2#8⟩, 32, .ctor [1#64, 1#64] (scalarToBytes i64 nmV.hash)⟩
  let oConst : LkHeapObj :=
    ⟨⟨2#32, 32#16, 2#8, 4#8⟩, 32, .ctor [pNg, 1#64] (scalarToBytes i64 eConstV.data)⟩
  let oSort : LkHeapObj :=
    ⟨⟨2#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 eSortV.data)⟩
  let H : LkHeapMap := fun q =>
    if q = pNg then some oNg
    else if q = pConst then some oConst
    else if q = pSort then some oSort
    else none
  let raw : RawMap := (AllocMap.empty.insert pMap (allocCap 48)).insert pPset (allocCap 64)
  let st : DecodeSt := (H, raw)
  let c0 : LkDecodeExprMapData :=
    { es := pMap, cap := 2#64, len := 1#64
      slots := [⟨pConst, pSort, 0#32, 1#32⟩, ⟨0#64, 0#64, 0#32, 0#32⟩]
      tokEs := some (allocCap 48) }
  let s0 : LkDecodeExprPsetData :=
    { es := pPset, cap := 2#64, len := 1#64
      slots := [⟨pConst, pSort, 0#32, 0#32, 1#64⟩, ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩]
      tokEs := some (allocCap 64) }
  let td : LkDecodeTcStateData :=
    { ngPfx := pNg, ngIdx := 0#64, c0 := c0, c1 := .empty, c2 := .empty, c3 := .empty,
      c4 := .empty, s0 := s0, s1 := .empty, envVer := 0#64 }
  have hNm : LkName.Realizes st.1 LkPersistMap.empty nmV pNg := by
    refine ⟨1#64, 1#64, ⟨by decide, by decide, Or.inl ⟨oNg, rfl, by decide, rfl, rfl⟩⟩, rfl, ?_⟩
    exact Or.inl (Or.inl ⟨by decide, by decide⟩)
  have hConst : LiveExprIn st.1 pConst eConstV :=
    ⟨pNg, 1#64, ⟨by decide, by decide,
      Or.inl ⟨oConst, by simp [st, H, pConst, pNg], by decide, rfl, rfl⟩⟩, hNm,
      rfl, fun _ h => nomatch h⟩
  have hSort : LiveExprIn st.1 pSort eSortV :=
    ⟨1#64, ⟨by decide, by decide,
      Or.inl ⟨oSort, by simp [st, H, pSort, pConst, pNg], by decide, rfl, rfl⟩⟩, rfl,
      by unfold LkLevel.DepthBounded; decide⟩
  have hC0 : sfSafeExprMapInv st c0 := by
    refine ⟨fun h => absurd h (by decide), fun _ =>
      ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide,
       ?_, ?_⟩⟩
    · intro s hs; simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro s hs h1; simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨⟨eConstV, hConst⟩, ⟨eSortV, hSort⟩⟩
      · exact absurd h1 (by decide)
  have hS0 : sfSafeExprPsetInv st s0 := by
    refine ⟨fun h => absurd h (by decide), fun _ =>
      ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide,
       ?_, ?_⟩⟩
    · intro s hs; simp only [s0, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro s hs h1; simp only [s0, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨⟨eConstV, hConst⟩, ⟨eSortV, hSort⟩⟩
      · exact absurd h1 (by decide)
  have hNoDang : LkDecodeNoDangling st.1 := by
    intro p o hp c hc
    by_cases h1 : p = pNg
    · subst h1; simp only [st, H, ↓reduceIte] at hp; cases hp
      simp only [oNg, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    by_cases h2 : p = pConst
    · subst h2; simp only [st, H, show pConst ≠ pNg by decide, ↓reduceIte] at hp; cases hp
      simp only [oConst, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨oNg, rfl⟩)
      · exact Or.inr (Or.inl (by decide))
    by_cases h3 : p = pSort
    · subst h3
      simp only [st, H, show pSort ≠ pNg by decide, show pSort ≠ pConst by decide, ↓reduceIte] at hp
      cases hp
      simp only [oSort, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    simp only [st, H, h1, h2, h3, ↓reduceIte] at hp; cases hp
  have hRc : LkDecodeRcCons st.1 [pNg, pConst, pSort] td.bag := by
    intro p o hp
    by_cases h1 : p = pNg
    · subst h1; simp only [st, H, ↓reduceIte] at hp; cases hp
      refine Or.inr ⟨?_, by decide, by decide⟩
      change 2 = td.bag pNg + internalRefsAux H pNg [pNg, pConst, pSort]
      simp only [internalRefsAux, H, oNg, oConst, oSort, LkObjPayload.children,
        LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, LkDecodeExprPsetData.bag,
        LkDecodeExprMapData.empty, LkDecodeExprPsetData.empty, bagOfExprMapSlots,
        bagOfExprPsetSlots, bagAdd, bagSingle, bagEmpty, td, c0, s0, pNg, pConst, pSort]
      decide
    by_cases h2 : p = pConst
    · subst h2; simp only [st, H, show pConst ≠ pNg by decide, ↓reduceIte] at hp; cases hp
      refine Or.inr ⟨?_, by decide, by decide⟩
      change 2 = td.bag pConst + internalRefsAux H pConst [pNg, pConst, pSort]
      simp only [internalRefsAux, H, oNg, oConst, oSort, LkObjPayload.children,
        LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, LkDecodeExprPsetData.bag,
        LkDecodeExprMapData.empty, LkDecodeExprPsetData.empty, bagOfExprMapSlots,
        bagOfExprPsetSlots, bagAdd, bagSingle, bagEmpty, td, c0, s0, pNg, pConst, pSort]
      decide
    by_cases h3 : p = pSort
    · subst h3
      simp only [st, H, show pSort ≠ pNg by decide, show pSort ≠ pConst by decide, ↓reduceIte] at hp
      cases hp
      refine Or.inr ⟨?_, by decide, by decide⟩
      change 2 = td.bag pSort + internalRefsAux H pSort [pNg, pConst, pSort]
      simp only [internalRefsAux, H, oNg, oConst, oSort, LkObjPayload.children,
        LkDecodeTcStateData.bag, LkDecodeExprMapData.bag, LkDecodeExprPsetData.bag,
        LkDecodeExprMapData.empty, LkDecodeExprPsetData.empty, bagOfExprMapSlots,
        bagOfExprPsetSlots, bagAdd, bagSingle, bagEmpty, td, c0, s0, pNg, pConst, pSort]
      decide
    simp only [st, H, h1, h2, h3, ↓reduceIte] at hp; cases hp
  exact ⟨st, td, [pNg, pConst, pSort], oNg, by decide, rfl, rfl, by decide, by decide, by decide,
    by decide,
    ⟨by decide, by decide, ⟨nmV, by decide, hNm⟩, hC0, sfSafeExprMapInv_empty st,
     sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
     hS0, sfSafeExprPsetInv_empty st⟩, hNoDang, hRc⟩

end

/-! ## 6. Compile-Time `0`-Hypothesis (`isForall = false`) & `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_stepSafe_delCap16_quotInitFalse_zero_hyp,
             ``wit_checkDeclHooks_accepted_rc0_zero_hyp,
             ``wit_checkDeclHooks_rejected_rcNe0_zero_hyp,
             ``wit_tcInv_populatedCache_sharedNgPfx_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 witEnvSlotIdx
#assert_std3 witEnvSlots
#assert_std3 witEnvData
#assert_std3 wit_stepSafe_delCap16_quotInitFalse_zero_hyp
#assert_std3 wit_checkDeclHooks_accepted_rc0_zero_hyp
#assert_std3 wit_checkDeclHooks_rejected_rcNe0_zero_hyp
#assert_std3 wit_tcInv_populatedCache_sharedNgPfx_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness
