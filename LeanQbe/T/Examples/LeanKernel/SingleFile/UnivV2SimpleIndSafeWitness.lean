/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Concrete Non-Vacuity Witnesses for `SimpleInductV2`
(`SingleFile/UnivV2SimpleIndSafeWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) constructive `0`-hypothesis (`isForall = false`
verified at compile time by `#eval` MetaM guard) non-vacuity witnesses:

1. **`witV2SimpleIndRealC0Γ`:**
   Real compiled C0 environment layering `lk_is_scalar` + ALL `32` real compiled C0 functions of
   `lkSfV2SimpleIndMod` over `witMheapBaseΓ` (`c0MultiHeapMod_moduleOk`, `0` mocks, `0`
   `Env.override`).
2. **`wit_v2_plain_tc5_budgetApi_m0_8MiB_zero_hyp` (`isForall = false`):**
   Constructs a concrete finite `Mem 64` (`rm.delCap = 16`, live `.sort .zero`, `sfSafeEnvInv`,
   `sfSafeTcInv`, `v2EnvRecArityOk`, `v2HeapInv`, `v2ExtFramedSplit`, `sfTcMem` inside genuine
   `MultiHeapInv`) and fires ALL `5` real compiled C0 TC entry points (`lk_tc_whnf`,
   `lk_tc_infer`, `lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_def_eq`) directly inside
   `sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)` at
   `M = 0`, `fuel = 128`, `maxB = 3,670,016 ≤ 8 MiB` via `v2PlainTc5_budgetApi_5entries_uncond`!
3. **`wit_v2_simple_ind_add_inductive_zero_hyp` (`isForall = false`):**
   Constructs a concrete finite `Mem 64` inhabiting EVERY precondition of
   `lkSfV2AdAddInductiveSpec witRt 0#64` and executes **REAL COMPILED
   `lk_sf_v2_ad_add_inductive.body`** inside `witV2SimpleIndRealC0Γ` on tagged-scalar
   `decl = 9#64` (`.quotDecl` non-inductive early-reject branch), returning `rc = 13#32`
   (`LK_V2_AD_OTHER`), writing `*out_err = 13#32`, and preserving `LkTwoZoneExtInv`,
   `sfSafeEnvInv`, `sfSafeTcInv`, `v2EnvRecArityOk`, `v2HeapInv`, and `v2ExtFramedSplit` with
   `0` leaks and `XPost := False`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeWitness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeWitnessBase UnivDeclStepTotalSafeWitness
open UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH lkInDeg rcAdd1 rcSupp)
open UnivTcTotalTermBase (SfTcMemSafeCfg LiveLctxChainMemSafe MsStep)
open UnivMpzBoundLeBase (lkHeapReachPart)
open UnivMpzBoundLeReach (SfTcMemSafeInvAtMemReachCleanEx lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepMemSafeWitness (sfBudgetWitSemL2 sfBudgetWitM0PlainMaxB sfBudgetWitApi)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeAddInd UnivV2SimpleIndSafeTop
open UnivTcCacheExitBase UnivTcCacheExitSafe
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeWitness leaked arch imports: {arch.toList}"

/-! ## 0. Private Concrete State & Byte-Layout Helpers -/

private def witV2SortObj : LkHeapObj :=
  ⟨⟨1#32, 24#16, 1#8, 3#8⟩, 32, .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data)⟩

private theorem wit_v2_mheap_run {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem wit_v2_cell32_bytes (p : BitVec 64) (v : BitVec 32) :
    ∃ mC : Mem 64, cell (t := i32) p v mC ∧ region p 4 mC :=
  ⟨(scalarToBytes i32 v).At p, rfl, ⟨scalarToBytes i32 v, scalarToBytes_length i32 v, rfl⟩⟩

private theorem wit_v2_cell64_zero_split (a : BitVec 64) :
    cell64 a 0#64 = (cell (t := i32) a 0#32 ⋆ cell (t := i32) (a + 4#64) 0#32) := by
  let b4 := Int.toBytes i32.bytes
    (BitVec.setWidth (8 * i32.bytes) (toBits i32 (0#32 : BitVec 32))).toInt
  have hBytes : Int.toBytes 8 (0#64 : BitVec 64).toInt = b4 ++ b4 := by decide
  have hLen4 : b4.length = 4 := by decide
  have hDisj : (b4.At a).inter (b4.At (a + 4#64)) = ∅ := by
    ext k v; simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases h1 : k ∈ b4.At a
    · by_cases h2 : k ∈ b4.At (a + 4#64)
      · exfalso
        obtain ⟨i, hi, heqi⟩ := (mem_At_iff b4 a k).mp h1
        obtain ⟨j, hj, heqj⟩ := (mem_At_iff b4 (a + 4#64) k).mp h2
        rw [hLen4] at hi hj
        have heq : a + BitVec.ofNat 64 i = a + (4#64 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]; exact heqi.symm.trans heqj
        have hEq0 : BitVec.ofNat 64 i = 4#64 + BitVec.ofNat 64 j := by
          have := congrArg (· - a) heq; bv_omega
        have h0 := congrArg BitVec.toNat hEq0
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h0
        omega
      · simp [h2]
    · simp [ExtHashMap.getElem?_eq_none h1]
  funext mx; apply propext
  unfold cell64 cell; change (Int.toBytes 8 (0#64 : BitVec 64).toInt).At a = mx ↔
    (Eq (b4.At a) ⋆ Eq (b4.At (a + 4#64))) mx
  rw [hBytes, List.At_append, hLen4]
  · constructor
    · intro h; exact sep_iff.mpr ⟨b4.At a, b4.At (a + 4#64), h, hDisj, rfl, rfl⟩
    · intro h; obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp h; exact hu
  · rw [hLen4]; decide

private theorem wit_v2_sfTcMem_bytes (tcRaw stRaw : BitVec 64) :
    ∃ mT : Mem 64,
      sfTcMem tcRaw stRaw 1#64 0#64 0#64 0#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) mT ∧
      region tcRaw 120 mT := by
  let ws : List (BitVec 64) :=
    [stRaw, 1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 64#64, 128#64, 0#64,
     0#64, 0#64, 0#64, 0#64, 128#64 * 1024#64 * 1024#64]
  have hArr := array64_bytes tcRaw ws (by simp [ws])
  have hRegA : region tcRaw 120 ((bytes64 ws).At tcRaw) :=
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩
  have hSplit32 : ∀ (a : BitVec 64) (R : Mem 64 → Prop) (m0 : Mem 64),
      (cell64 a 0#64 ⋆ R) m0 →
      (cell (t := i32) a 0#32 ⋆ cell (t := i32) (a + 4#64) 0#32 ⋆ R) m0 := by
    intro a R m0 hm0; rw [wit_v2_cell64_zero_split a] at hm0; fperm hm0
  have ha : ∀ (a b c : BitVec 64), a + b + c = a + (b + c) := fun a b c => BitVec.add_assoc a b c
  dsimp only [ws] at hArr; simp only [array64_cons, array64_nil, sep_emp, ha] at hArr
  rw [show (8 : BitVec 64) = 8#64 from rfl,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
      show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
      show (8#64 : BitVec 64) + 24#64 = 32#64 by decide,
      show (8#64 : BitVec 64) + 32#64 = 40#64 by decide,
      show (8#64 : BitVec 64) + 40#64 = 48#64 by decide,
      show (8#64 : BitVec 64) + 48#64 = 56#64 by decide,
      show (8#64 : BitVec 64) + 56#64 = 64#64 by decide,
      show (8#64 : BitVec 64) + 64#64 = 72#64 by decide,
      show (8#64 : BitVec 64) + 72#64 = 80#64 by decide,
      show (8#64 : BitVec 64) + 80#64 = 88#64 by decide,
      show (8#64 : BitVec 64) + 88#64 = 96#64 by decide,
      show (8#64 : BitVec 64) + 96#64 = 104#64 by decide,
      show (8#64 : BitVec 64) + 104#64 = 112#64 by decide] at hArr
  have h32 := hSplit32 (tcRaw + 32#64) _ ((bytes64 ws).At tcRaw) (by fperm hArr)
  have h72 := hSplit32 (tcRaw + 72#64) _ ((bytes64 ws).At tcRaw) (by fperm h32)
  refine ⟨(bytes64 ws).At tcRaw, ?_, hRegA⟩
  unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem
  simp only [ha] at h72 ⊢
  rw [show (32#64 : BitVec 64) + 4#64 = 36#64 by decide,
      show (72#64 : BitVec 64) + 4#64 = 76#64 by decide] at h72
  rw [show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
      show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
      show (72#64 : BitVec 64) + 4#64 = 76#64 by decide,
      show (72#64 : BitVec 64) + 8#64 = 80#64 by decide,
      show (72#64 : BitVec 64) + 16#64 = 88#64 by decide,
      show (72#64 : BitVec 64) + 24#64 = 96#64 by decide]
  fperm h72

private theorem wit_v2_sfCtxOut_bytes (ctxRaw stRaw : BitVec 64) :
    ∃ mC : Mem 64,
      (sfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell (t := i32) (ctxRaw + 40#64) 0#32) mC ∧
      region ctxRaw 44 mC := by
  let ws : List (BitVec 64) := [stRaw, 0#64, 64#64, 128#64, 0#64]
  have hmA := array64_bytes ctxRaw ws (by simp [ws])
  have hRegA : region ctxRaw 40 ((bytes64 ws).At ctxRaw) :=
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩
  let mA := (bytes64 ws).At ctxRaw
  obtain ⟨mO, hmO, hRegO⟩ := wit_v2_cell32_bytes (ctxRaw + 40#64) 0#32
  have hDisj : mA.inter mO = ∅ := by
    obtain ⟨bsA, hlenA, hEqA⟩ := hRegA
    obtain ⟨bsO, hlenO, hEqO⟩ := hRegO
    dsimp only [mA] at hEqA ⊢
    rw [hEqA, hEqO]
    ext k a; simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases h1 : k ∈ bsA.At ctxRaw
    · by_cases h2 : k ∈ bsO.At (ctxRaw + 40#64)
      · exfalso
        obtain ⟨i, hi, heqi⟩ := (mem_At_iff bsA ctxRaw k).mp h1
        obtain ⟨j, hj, heqj⟩ := (mem_At_iff bsO (ctxRaw + 40#64) k).mp h2
        rw [hlenA] at hi; rw [hlenO] at hj
        have heq : ctxRaw + BitVec.ofNat 64 i = ctxRaw + (40#64 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]; exact heqi.symm.trans heqj
        have hEq0 : BitVec.ofNat 64 i = 40#64 + BitVec.ofNat 64 j := by
          have := congrArg (· - ctxRaw) heq; bv_omega
        have h0 := congrArg BitVec.toNat hEq0
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h0
        omega
      · simp [h2]
    · simp [ExtHashMap.getElem?_eq_none h1]
  have hReg44 : region ctxRaw 44 (mA.union mO) := by
    have hsep : (region ctxRaw 40 ⋆ region (ctxRaw + 40#64) 4) (mA.union mO) :=
      sep_iff.mpr ⟨mA, mO, rfl, hDisj, hRegA, hRegO⟩
    rw [region_merge_eq (n1 := 40) (n2 := 4) (n := 44) (by decide) (by decide)] at hsep
    exact hsep
  have hmA1 : (array64 ctxRaw ws ⋆ cell (t := i32) (ctxRaw + 40#64) 0#32) (mA.union mO) :=
    sep_iff.mpr ⟨mA, mO, rfl, hDisj, hmA, hmO⟩
  refine ⟨mA.union mO, ?_, hReg44⟩
  have ha : ∀ (a b c : BitVec 64), a + b + c = a + (b + c) := fun a b c => BitVec.add_assoc a b c
  dsimp only [ws] at hmA1; simp only [array64_cons, array64_nil, sep_emp, ha] at hmA1
  rw [show (8 : BitVec 64) = 8#64 from rfl,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
      show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
      show (8#64 : BitVec 64) + 24#64 = 32#64 by decide,
      wit_v2_cell64_zero_split (ctxRaw + 32#64), ha,
      show (32#64 : BitVec 64) + 4#64 = 36#64 by decide] at hmA1
  unfold sfCtxMem; fperm hmA1

private theorem wit_v2_base_state_builder :
    ∃ (pSort pExtra pMut pCval pAxVal pAxDecl pSlots : BitVec 64)
      (H : LkHeapMap) (ext : AllocMap) (m : Mem 64),
      let ed := LkDecodeEnvData.empty
      let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let F_extra := region pMut 16 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆
        region pAxDecl 16 ⋆ region pSlots 512
      pExtra ≠ 0#64 ∧ pExtra + 8#64 ≠ 0#64 ∧ pExtra.toNat + 128 < 2 ^ 64 ∧
      pExtra + 40#64 ≠ 0#64 ∧
      ext pExtra = some 128 ∧
      (∀ q c, ext q = some c → q = pExtra ∨ (∀ mF, F_extra mF → q ∈ mF)) ∧
      sfSafeEnvInv (H, ext) witEnvRaw ed ∧
      sfSafeTcInv (H, ext) witStRaw witEnvRaw td ∧
      v2EnvRecArityOk (H, ext) ed ∧
      LiveExprIn H pSort (.sort .zero) ∧
      HeapReach H (fun q => 0 < bagAdd ed.bag (bagSingle pSort) q) pSort ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd td.bag (bagAdd ed.bag (bagSingle pSort)))) ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagSingle pSort))) ∧
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
       region pExtra 128 ⋆ td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
       ed.mem (H, ext) witEnvRaw ⋆ F_extra) m := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, hDsAl, hDsNw, hDsLt, hMut0, _, _, hMutLt,
    hSort0, hSortAl, hSortNs, hSortLt, hCv0, _, _, hCvLt,
    hAv0, _, _, hAvLt, hAd0, _, _, hAdLt,
    hSl0, _, _, hSlLt, hnd7, hR1, hR2, hm0⟩ := wit_base_9reg_heap
  -- Allocate fresh `128`-byte buffer `pExtra` via real `c0_mheap_malloc` (0 OOM via 2 empty
  -- regions!)
  let live0 :=
    (((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert
      pCval 32).insert pAxVal 32).insert pAxDecl 16 |>.insert pSlots 512
  have hSat := c0MultiHeapEnv_sat.right
  have hMalWp := has_c0_mheap_malloc hSat (witRt, 120#64, ()) m0
    (fun (pExtra, ()) m1 =>
      ∃ (regs1 : List RegionEntry) (cap : Nat),
        pExtra ≠ 0#64 ∧ cap = 128 ∧ pExtra.toNat + 128 < 2 ^ 64 ∧ live0 pExtra = none ∧
        (MultiHeapInv witRt regs1 (live0.insert pExtra 128) ⋆ region pExtra 128 ⋆
         region (witRt + 1552#64) 48 ⋆ region witEnvRaw 64 ⋆ region witStRaw 216 ⋆
         region pDs 128 ⋆ region pMut 16 ⋆ region pSort 32 ⋆ region pCval 32 ⋆
         region pAxVal 32 ⋆ region pAxDecl 16 ⋆ region pSlots 512) m1)
    (fun _ _ _ _ => False)
    ⟨regs, live0, _, by fperm hm0, fun pExtra m1 hres => by
      rcases hres with ⟨rfl, hOom, _⟩ |
        ⟨regs1, cap, _, hp0, _, _, hcapAc, _, _, hpFit, hNone, hm1⟩
      · exfalso
        obtain ⟨i, hi, _, hc1, hle1⟩ := hR1
        have hM := hOom (regs[i]'hi) (List.getElem_mem hi)
        rw [hc1, hle1] at hM
        exact not_mayOom_small_empty (sz := (120#64 : BitVec 64).toNat) (by decide) hM
      · have h128 : cap = 128 := by
          have : allocCap (120#64 : BitVec 64).toNat = 128 := by decide
          omega
        subst h128
        exact ⟨regs1, 128, hp0, rfl, hpFit, hNone, by fperm hm1⟩⟩
  obtain ⟨⟨pExtra, ⟨⟩⟩, m1, regs1, _, hpEx0, _, hpExFit, hpExNone, hm1⟩ :=
    wit_v2_mheap_run (fn := c0_mheap_malloc) (by
      rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ (by simp [c0_mheap_fns])) hMalWp
  -- Populate `lkRtMetaMem`, `LkDecodeEnvData.empty.mem`, `td.mem`, `oSort`, and `lkDelStackMem`
  let rm : LkRtMeta := ⟨pDs, 0, 16, 1, 0, 0⟩
  let H : LkHeapMap := fun q => if q = pSort then some witV2SortObj else none
  let ext : AllocMap :=
    (((((AllocMap.empty.insert pMut 16).insert pCval 32).insert pAxVal 32).insert
      pAxDecl 16).insert pSlots 512).insert pExtra 128
  let ed := LkDecodeEnvData.empty
  let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  let F_extra := region pMut 16 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆
    region pAxDecl 16 ⋆ region pSlots 512
  obtain ⟨mRm, hmRm, hRegRm⟩ := rtMeta_mem_bytes_w witRt rm
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mRm hmRm hRegRm
  obtain ⟨mE, hmE, hRegE⟩ :=
    envStruct_mem_bytes_w witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2) mE hmE hRegE
  obtain ⟨mT, hmT, hRegT⟩ := tcInit_mem_bytes_w (H, ext) witStRaw witRt witEnvRaw 1#64
    (lkTcEnvVerTag witEnvRaw 0#64)
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mT hmT hRegT
  obtain ⟨mSort, hmSort, hRegSort⟩ := ctorObj_mem_bytes_w (p := pSort) (hdr := witV2SortObj.hdr)
    (cap := 32) (objs := [1#64]) (sc := scalarToBytes i64 (LkExpr.sort .zero).data)
    (by decide) (by decide)
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4) mSort hmSort hRegSort
  obtain ⟨mDs, mRest5, hu5, hd5, hDsReg, hRest5⟩ := sep_iff.mp (by fperm hm5 :
    (region pDs 128 ⋆ _) m5)
  obtain ⟨dsRest, hdsLen, hdsArr⟩ := region_to_array64 16 (by decide) hDsReg
  have hDelMem : lkDelStackMem rm [] dsRest 128 mDs := by
    unfold lkDelStackMem; rw [ite_eq_right (by decide : (16 : Nat) ≠ 0)]
    simp only [List.nil_append]
    rw [show (128 - 16 * 8 : Nat) = 0 from rfl, region_zero, sep_emp]; exact hdsArr
  have hm6 := sep_iff.mpr ⟨mDs, mRest5, hu5, hd5, hDelMem, hRest5⟩
  -- Prove distinctness of the 7 pointers + `pExtra`
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd7
  have hLiveEq : ∀ q, (live0.insert pExtra 128) q =
      if q = pExtra then some 128
      else if q = pSlots then some 512
      else if q = pAxDecl then some 16
      else if q = pAxVal then some 32
      else if q = pCval then some 32
      else if q = pSort then some 32
      else if q = pMut then some 16
      else if q = pDs then some 128
      else none := fun q => by
    simp [live0, AllocMap.insert, AllocMap.empty]
  have hpExNe : pExtra ≠ pSlots ∧ pExtra ≠ pAxDecl ∧ pExtra ≠ pAxVal ∧ pExtra ≠ pCval ∧
      pExtra ≠ pSort ∧ pExtra ≠ pMut ∧ pExtra ≠ pDs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
      simp [live0, AllocMap.insert, hnd7] at hpExNone
  have hExtSub : ∀ p c, ext p = some c → (live0.insert pExtra 128) p = some c := by
    intro p c hp
    simp only [ext, AllocMap.insert, AllocMap.empty] at hp
    rw [hLiveEq]
    split at hp; · subst_vars; simp [hp]
    split at hp; · subst_vars; simp [hp, hpExNe.1.symm]
    split at hp; · subst_vars; simp [hp, hpExNe.2.1.symm, hnd7.2.2.2.2.2.1]
    split at hp; · subst_vars; simp [hp, hpExNe.2.2.1.symm, hnd7.2.2.2.2.1.1, hnd7.2.2.2.2.1.2]
    split at hp; · subst_vars; simp [hp, hpExNe.2.2.2.1.symm, hnd7.2.2.2.1.1, hnd7.2.2.2.1.2.1,
      hnd7.2.2.2.1.2.2]
    split at hp
    · subst_vars
      simp [hp, hpExNe.2.2.2.2.2.1.symm, hnd7.2.1.1, hnd7.2.1.2.1, hnd7.2.1.2.2.1,
        hnd7.2.1.2.2.2.1, hnd7.2.1.2.2.2.2]
    · cases hp
  have hLiveIff : ∀ p, (∃ c, (live0.insert pExtra 128) p = some c) ↔
      (p ∈ [pSort] ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
       (∃ c, ext p = some c) ∨
       ∃ q o lcap, (H q = some o ∨ LkHeapMap.empty q = some o) ∧
         o.pay.mpzBuf? = some (p, lcap)) := by
    intro p; constructor
    · rintro ⟨c, hc⟩; rw [hLiveEq] at hc
      by_cases h1 : p = pExtra; · subst h1; right; right; right; left; exact ⟨128, by simp [ext]⟩
      by_cases h2 : p = pSlots; · subst h2; right; right; right; left; exact ⟨512, by
        simp [ext, AllocMap.insert, hpExNe.1.symm]⟩
      by_cases h3 : p = pAxDecl; · subst h3; right; right; right; left; exact ⟨16, by
        simp [ext, AllocMap.insert, hpExNe.2.1.symm, hnd7.2.2.2.2.2.1]⟩
      by_cases h4 : p = pAxVal; · subst h4; right; right; right; left; exact ⟨32, by
        simp [ext, AllocMap.insert, hpExNe.2.2.1.symm, hnd7.2.2.2.2.1.1, hnd7.2.2.2.2.1.2]⟩
      by_cases h5 : p = pCval; · subst h5; right; right; right; left; exact ⟨32, by
        simp [ext, AllocMap.insert, hpExNe.2.2.2.1.symm, hnd7.2.2.2.1.1, hnd7.2.2.2.1.2.1,
        hnd7.2.2.2.1.2.2]⟩
      by_cases h6 : p = pSort; · subst h6; left; simp
      by_cases h7 : p = pMut; · subst h7; right; right; right; left; exact ⟨16, by
        simp [ext, AllocMap.insert, hpExNe.2.2.2.2.2.1.symm, hnd7.2.1.2.1, hnd7.2.1.2.2.1,
        hnd7.2.1.2.2.2.1, hnd7.2.1.2.2.2.2]⟩
      by_cases h8 : p = pDs; · subst h8; right; right; left; exact ⟨by simp [rm], rfl⟩
      simp [h1, h2, h3, h4, h5, h6, h7, h8] at hc
    · rintro (hpS | hpQ | ⟨_, rfl⟩ | ⟨c, hc⟩ | ⟨q, o, lcap, hq | hq, hmpz⟩)
      · simp at hpS; subst hpS
        exact ⟨32, by
          rw [hLiveEq]; simp [hpExNe.2.2.2.2.1.symm, hnd7.2.2.1.1, hnd7.2.2.1.2.1,
            hnd7.2.2.1.2.2.1, hnd7.2.2.1.2.2.2]⟩
      · cases hpQ
      · exact ⟨128, by
        rw [hLiveEq]; simp [hpExNe.2.2.2.2.2.2.symm, hnd7.1.1, hnd7.1.2.1,
          hnd7.1.2.2.1, hnd7.1.2.2.2.1, hnd7.1.2.2.2.2.1, hnd7.1.2.2.2.2.2]⟩
      · exact ⟨c, hExtSub p c hc⟩
      · dsimp only [H] at hq; split at hq; · cases hq; simp [witV2SortObj,
          LkObjPayload.mpzBuf?] at hmpz
        · cases hq
      · cases hq
  have hTZ : (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
      region pExtra 128 ⋆ td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
      ed.mem (H, ext) witEnvRaw ⋆ F_extra) m5 := by
    have hCore : (LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 ⋆
        (region pExtra 128 ⋆ td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
         ed.mem (H, ext) witEnvRaw ⋆ F_extra)) m5 := by
      have hmSplit : ((MultiHeapInv witRt regs1 (live0.insert pExtra 128) ⋆ lkRtMetaMem witRt rm ⋆
          lkDelStackMem rm [] dsRest 128 ⋆ lkHeapObjsMem H [pSort] ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆
          (region pExtra 128 ⋆ td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
           ed.mem (H, ext) witEnvRaw ⋆ F_extra)) m5 := by
        have hObjs : lkHeapObjsMem H [pSort] = witV2SortObj.atPtr pSort := by
          funext mx; simp [lkHeapObjsMem, H, sep_emp]
        have hEdMem : ed.mem (H, ext) witEnvRaw =
            lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 := by
          funext mx; apply propext
          unfold LkDecodeEnvData.mem ed LkDecodeEnvData.empty
          simp [↓reduceIte]
        rw [hObjs, hEdMem]; simp only [lkHeapObjsMem, sep_emp]
        dsimp only [F_extra, td]; fperm hm6
      refine sep_mono (fun mx hmx => ?_) hmSplit
      refine ⟨regs1, live0.insert pExtra 128, rm, [pSort], dsRest, 128,
        by simp, by simp, fun _ => Or.inr rfl,
        fun p => by simp [H], fun _ => by simp [LkHeapMap.empty],
        by simp [rm], by simp [rm], by simp [rm], by simp [rm],
        fun h => by simp [rm] at h,
        fun _ => ⟨hDs0, by
          rw [hLiveEq]; simp [rm, hpExNe.2.2.2.2.2.2.symm, hnd7.1.1, hnd7.1.2.1,
            hnd7.1.2.2.1, hnd7.1.2.2.2.1, hnd7.1.2.2.2.2.1, hnd7.1.2.2.2.2.2],
          by simp [rm], by decide, by simp [hdsLen, rm]⟩,
        hExtSub,
        (fun p o hpo => by
          rcases hpo with hp | hp
          · dsimp only [H] at hp; split at hp
            · subst_vars; cases hp
              exact ⟨hSort0, hSortNs, hSortAl, by decide,
                by
                  rw [hLiveEq]; simp [witV2SortObj, hpExNe.2.2.2.2.1.symm, hnd7.2.2.1.1,
                    hnd7.2.2.1.2.1, hnd7.2.2.1.2.2.1, hnd7.2.2.1.2.2.2],
                ⟨by decide, by decide, by decide, by decide⟩,
                fun _ _ h => by simp [witV2SortObj, LkObjPayload.mpzBuf?] at h⟩
            · cases hp
          · cases hp),
        hLiveIff, hmx⟩
    have hPers : LkTwoZoneExtInv witRt H LkPersistMap.empty ext =
        LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 := by
      funext mx; apply propext; unfold LkTwoZoneExtInv
      have hP0 : LkPersistMem LkPersistMap.empty = emp := by
        funext my; apply propext
        constructor
        · rintro ⟨pAddrs, _, hdom, _, hmem⟩
          have hnil : pAddrs = [] := by
            cases pAddrs with
            | nil => rfl
            | cons x _ =>
              obtain ⟨o, ho⟩ := (hdom x).mpr List.mem_cons_self
              cases ho
          subst hnil; exact hmem
        · intro hmy
          exact ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
            (fun _ _ h => by cases h), hmy⟩
      rw [hP0, sep_emp]; exact ⟨fun h => h.2, fun h => ⟨fun _ => Or.inr rfl, h⟩⟩
    rw [hPers]; fperm hCore
  -- Prove `LiveExprIn`, `v2HeapInv`, `sfSafeEnvInv`, `sfSafeTcInv`, `v2EnvRecArityOk`
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hSort0, hSortNs, Or.inl ⟨witV2SortObj, by simp [H], rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hTdBag : td.bag = bagSingle 1#64 := LkDecodeTcStateData.init_bag _ _
  have hEdBag : ed.bag = bagEmpty := rfl
  have hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd td.bag (bagAdd ed.bag (bagSingle pSort)))) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p o hp; dsimp only [H] at hp; split at hp; subst_vars; cases hp; exact ⟨hSort0,
        hSortNs⟩; cases hp
    · intro p o hp c hc; dsimp only [H] at hp; split at hp
      · subst_vars; cases hp; simp [witV2SortObj, LkObjPayload.children] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · cases hp
    · intro p e he
      have hBadTag : ∀ tg objs sc, LkTwoZoneCtor H LkPersistMap.empty p tg objs sc → tg = 3 := by
        intro tg objs sc hc
        rcases hc.2.2 with ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩
        · dsimp only [H] at ho; split at ho; cases ho; simpa [witV2SortObj] using htg.symm; cases ho
        · cases hp
      cases e with
      | sort u => exact ⟨by simp [lkMDataDepth], trivial⟩
      | bvar _ => rcases he with ⟨_, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | fvar _ => rcases he with ⟨_, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | mvar _ => rcases he with ⟨_, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | const _ _ => rcases he with ⟨_, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | app _ _ => rcases he with ⟨_, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | lit _ => rcases he with ⟨_, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
      | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; have := hBadTag _ _ _ hc; omega
    · intro p o _ _ _ _ _ hp hpay; dsimp only [H] at hp; split at hp; cases hp; cases hpay; cases hp
    · intro p o _ _ _ _ _ hp hpay; dsimp only [H] at hp; split at hp; cases hp; cases hpay; cases hp
    · intro p o hp objs sc hpay; dsimp only [H] at hp; split at hp
      · cases hp; injection hpay with h1 h2; subst h1; subst h2
        exact ⟨(by simp [witV2SortObj, scalarToBytes_length]; decide), by decide⟩
      · cases hp
    · refine ⟨[pSort], by simp, fun p => by simp [H], fun p o hp => ?_⟩
      dsimp only [H] at hp; split at hp
      · rename_i hpeq; subst hpeq; cases hp; right
        have h1ne : p ≠ 1#64 := fun h => by rw [h] at hSortNs; exact absurd hSortNs (by decide)
        have hInDeg : lkInDeg H [p] p = 0 := by
          simp [lkInDeg, H, witV2SortObj, LkObjPayload.children, Ne.symm h1ne]
        have hBag : bagAdd (v2BagOfOptPtr 1#64) (bagAdd td.bag (bagAdd ed.bag (bagSingle p)))
            p = 1 := by
          rw [hTdBag, hEdBag]
          simp [bagAdd, v2BagOfOptPtr, bagSingle, bagEmpty, h1ne]
        rw [hInDeg, hBag]; simp [witV2SortObj]
      · cases hp
    · intro p hp
      rw [hTdBag, hEdBag] at hp
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, bagSingle, bagEmpty] at hp
      by_cases h1 : p = 1#64
      · subst h1; exact Or.inr (Or.inl (by decide))
      · by_cases hS : p = pSort
        · subst hS; exact Or.inr (Or.inr ⟨witV2SortObj, by simp [H]⟩)
        · simp [bagSingle, h1, hS] at hp
    · intro p o _ _ _ _ _ hp hpay; dsimp only [H] at hp; split at hp; cases hp; cases hpay; cases hp
    · intro p o _ _ _ _ _ _ hp hpay; dsimp only [H] at hp; split at hp; cases hp; cases hpay;
        cases hp
  have hInvNoLh : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagSingle pSort))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hInv
  have hExtSplit : ∀ q c, ext q = some c → q = pExtra ∨ (∀ mF, F_extra mF → q ∈ mF) := by
    intro q c hq
    simp only [ext, AllocMap.insert, AllocMap.empty] at hq
    split at hq; · left; assumption
    split at hq
    · right; intro mF hmF; subst_vars
      exact sep_mem_of_left (by dsimp only [F_extra] at hmF; fperm hmF : (region q 512 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    split at hq
    · right; intro mF hmF; subst_vars
      exact sep_mem_of_left (by dsimp only [F_extra] at hmF; fperm hmF : (region q 16 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    split at hq
    · right; intro mF hmF; subst_vars
      exact sep_mem_of_left (by dsimp only [F_extra] at hmF; fperm hmF : (region q 32 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    split at hq
    · right; intro mF hmF; subst_vars
      exact sep_mem_of_left (by dsimp only [F_extra] at hmF; fperm hmF : (region q 32 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    split at hq
    · right; intro mF hmF; subst_vars
      exact sep_mem_of_left (by dsimp only [F_extra] at hmF; fperm hmF : (region q 16 ⋆ _) mF)
        (fun _ => mem_dom_of_region_pos (by decide))
    · cases hq
  have hpEx8 : pExtra + 8#64 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pExtra.toNat + 8 < 2 ^ 64)] at this
  have hpEx40 : pExtra + 40#64 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pExtra.toNat + 40 < 2 ^ 64)] at this
  refine ⟨pSort, pExtra, pMut, pCval, pAxVal, pAxDecl, pSlots, H, ext, m5,
    hpEx0, hpEx8, hpExFit, hpEx40, by simp [ext], hExtSplit,
    sfSafeEnvInv_empty (H, ext) witEnvRaw (by decide),
    ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩,
     sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
     sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
     sfSafeExprPsetInv_empty _, sfSafeExprPsetInv_empty _⟩,
    (fun _ _ hm => nomatch hm), hLiveSort,
    TwoZoneReach.root (by simp [ed, hEdBag, bagAdd, bagEmpty, bagSingle]),
    hInv, hInvNoLh, hTZ⟩

public section

/-! ## 1. Real Compiled C0 `SimpleInductV2` Execution Environment (`witV2SimpleIndRealC0Γ`) -/

/-- Closed `100%` real compiled C0 environment executing `lk_is_scalar` + ALL `32` real compiled
C0 functions of `lkSfV2SimpleIndMod` layered over `witMheapBaseΓ` (`0` mocks, `0` `Env.override`).
-/
@[expose] def witV2SimpleIndRealC0Γ : Env :=
  sfV2SimpleIndEnv witStepSafeRo sfBotCodeSpec
    (extendFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ lk_is_scalar)

/-! ## 2. Zero-Hypothesis (`isForall = false`) `8 MiB` MR 128 TC-5 Witness -/

/-- **Master `0`-Hypothesis Witness 1 (`wit_v2_plain_tc5_budgetApi_m0_8MiB_zero_hyp`,
`isForall = false`!):**
constructs a concrete finite `Mem 64` (`rm.delCap = 16`, live `Sort 0`, `sfSafeEnvInv`,
`sfSafeTcInv`, `v2EnvRecArityOk`, `v2HeapInv`, `v2ExtFramedSplit`, `sfTcMem` inside real
`MultiHeapInv`) and fires ALL `5` real compiled C0 TC entry points (`lk_tc_whnf`, `lk_tc_infer`,
`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_def_eq`) directly inside `sfBudgetWitSemL2` at
`M = 0`, `fuel = 128`, `maxB = 3,670,016 ≤ 8 MiB` via `v2PlainTc5_budgetApi_5entries_uncond`! -/
theorem wit_v2_plain_tc5_budgetApi_m0_8MiB_zero_hyp :
    let ΓPlain := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
      (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    4096 + tcMemSafeDagConst 0 * (128 + 1) * 1024 ≤ sfBudgetWitM0PlainMaxB ∧
    sfBudgetWitM0PlainMaxB ≤ 8 * 1024 * 1024 ∧
    ∃ (pSort tcRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
      (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
      (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
      (m : Mem 64),
      let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
      let ed := LkDecodeEnvData.empty
      let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let R_all := bagAdd (v2BagOfOptPtr 1#64) (bagAdd td.bag (bagAdd ed.bag (bagSingle pSort)))
      let H_clean := lkHeapMaskTwoZone (lkHeapReachPart H (rcSupp R_all))
      tcRaw ≠ 0#64 ∧ cfg.tc = tcRaw ∧ cfg.M = 0 ∧ cfg.hooks = 0#64 ∧
      sfSafeEnvInv (H, ext) witEnvRaw ed ∧ sfSafeTcInv (H, ext) witStRaw witEnvRaw td ∧
      v2EnvRecArityOk (H, ext) ed ∧ LiveExprIn H pSort (.sort .zero) ∧
      invMs H_clean (fun _ => 0) AllocMap.empty emp 0 128 m ∧
      ΓPlain "lk_tc_whnf" [i64, i64] [i64] (tcRaw, pSort, ()) m
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env (fun _ => 0) H_clean H' ∧
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_infer" [i64, i64] [i64] (tcRaw, pSort, ()) m
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env (fun _ => 0) H_clean H' ∧
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_check" [i64, i64, i64] [i64] (tcRaw, pSort, 1#64, ()) m
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env (fun _ => 0) H_clean H' ∧
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE)) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tcRaw, pSort, 0#64, ()) m
        (fun (r, ()) m' => ∃ H', MsStep cfg.R_env (fun _ => 0) H_clean H' ∧
          invMs H' (if r = 0#64 then (fun _ => 0) else rcAdd1 (fun _ => 0) r)
            AllocMap.empty emp 0 128 m' ∧
          (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE))) (fun _ _ _ _ => False) ∧
      ΓPlain "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tcRaw, pSort, pSort, ()) m
        (fun (_, ()) m' => ∃ H', MsStep cfg.R_env (fun _ => 0) H_clean H' ∧
          invMs H' (fun _ => 0) AllocMap.empty emp 0 128 m') (fun _ _ _ _ => False) := by
  obtain ⟨pSort, tcRaw, pMut, pCval, pAxVal, pAxDecl, pSlots, H, ext, m0,
    htc0, htc8, htcFit, _, _, hExtSp, hEnv, hTc, hAr, hSort, hSortR, hInv, _, hm0⟩ :=
    wit_v2_base_state_builder
  let F_extra := region pMut 16 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆
    region pAxDecl 16 ⋆ region pSlots 512
  have hmSp : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) 8) ⋆
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
       (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
         0#64 witEnvRaw ⋆
       LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F_extra)) m0 := by
    have h0 : (region tcRaw 128 ⋆
        (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
         (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
           0#64 witEnvRaw ⋆
         LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F_extra)) m0 := by fperm hm0
    rw [region_split_at (a := 120) (b := 128) (by decide) (by omega)] at h0
    exact h0
  obtain ⟨mTc, hmTc, hRegTc⟩ := wit_v2_sfTcMem_bytes tcRaw witStRaw
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hmSp) mTc hmTc hRegTc
  have hSplit : v2ExtFramedSplit ext tcRaw witStRaw witEnvRaw LkDecodeEnvData.empty
      (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)) F_extra := by
    intro q c hq
    rcases hExtSp q c hq with rfl | hF
    · exact Or.inl ⟨htc0, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hF))))
  have hApiP := sfBudgetWitApi (stepCost := 1024) (minFloor := 4096)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  obtain ⟨lkenv, cfg, rawBase, extInv, htc, _, _, _, _, _, hhk, hM, _, _, _, hInvC,
    hWhnf, hInfer, hCheck, hSortE, hDefEq⟩ :=
    v2PlainTc5_budgetApi_5entries_uncond (rt := witRt) (pool := 0#64) (fuel := 128#64)
      (F_slack := region (tcRaw + 120#64) 8) (F := F_extra)
      hApiP sfMissCodeSpecEnv (Env.le_refl _) (by decide)
      (by decide) htc8 (by decide) hEnv hTc rfl hAr (by decide)
      LiveLctxChainMemSafe.nil hInv hSplit (by fperm hm1)
  obtain ⟨up, hcSort, hup0, hDb⟩ := hSort
  have hUp1 : up = 1#64 := hup0
  subst hUp1
  have hSort' : LiveExprIn H pSort (.sort .zero) := ⟨1#64, hcSort, rfl, hDb⟩
  exact ⟨by decide, by decide, pSort, tcRaw, H, ext, cfg, rawBase, extInv, m1,
    htc0, htc, hM, hhk, hEnv, hTc, hAr, hSort', hInvC,
    hWhnf hSort' hSortR (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hInfer hSort' hSortR (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hCheck hSort' hSortR (lps := []) rfl
      (TwoZoneReach.step hSortR (Or.inl ⟨3, [1#64], scalarToBytes i64 (LkExpr.sort .zero).data,
        hcSort, by simp⟩))
      (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hSortE hSort' hSortR (Or.inl rfl) (Or.inl rfl) (fun r H' m' hst hm' hr => ⟨H', hst, hm', hr⟩),
    hDefEq hSort' hSortR hSort' hSortR (fun _ H' m' hst hm' => ⟨H', hst, hm'⟩)⟩

/-! ## 3. Zero-Hypothesis (`isForall = false`) Real-C0 `lk_sf_v2_ad_add_inductive` Execution Witness
  -/

/-- **Master `0`-Hypothesis Witness 2 (`wit_v2_simple_ind_add_inductive_zero_hyp`,
`isForall = false`!):**
constructs a concrete finite `Mem 64` inhabiting EVERY precondition of
`lkSfV2AdAddInductiveSpec witRt 0#64` (`rm.delCap = 16`, live `Sort 0`, `sfSafeEnvInv`,
`sfSafeTcInv`, `v2EnvRecArityOk`, `v2HeapInv`, `v2ExtFramedSplit`, `sfCtxMem` + `outErr` cell
inside genuine `MultiHeapInv`) and executes **REAL COMPILED `lk_sf_v2_ad_add_inductive.body`**
inside `witV2SimpleIndRealC0Γ` (`sfV2SimpleIndEnv` layering ALL `32` real C0 functions, `0`
mocks!) on tagged-scalar `decl = 9#64` (`.quotDecl` non-inductive early-reject branch), returning
`rc = 13#32` (`LK_V2_AD_OTHER`), writing `*(ctxRaw + 40) = 13#32`, and preserving ALL invariants
with `0` leaks and `XPost := False`! -/
theorem wit_v2_simple_ind_add_inductive_zero_hyp :
    ∃ (pSort ctxRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
      (F : Mem 64 → Prop) (m0 : Mem 64),
      let ed := LkDecodeEnvData.empty
      let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
      let outErr := ctxRaw + 40#64
      let F_call : BitVec 32 → Mem 64 → Prop := fun oe =>
        sfCtxMem ctxRaw witStRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      ctxRaw ≠ 0#64 ∧ outErr ≠ 0#64 ∧
      sfSafeEnvInv (H, ext) witEnvRaw ed ∧ sfSafeTcInv (H, ext) witStRaw witEnvRaw td ∧
      v2EnvRecArityOk (H, ext) ed ∧ LiveDeclIn H 9#64 .quotDecl ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagSingle pSort))) ∧
      v2ExtFramedSplit ext 0#64 witStRaw witEnvRaw ed td (F_call 0#32) ∧
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
       ed.mem (H, ext) witEnvRaw ⋆ F_call 0#32) m0 ∧
      witV2SimpleIndRealC0Γ "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, witRt, 0#64, witEnvRaw, 9#64, outErr, ()) m0
        (fun (rc, ()) m' =>
          rc = 13#32 ∧
          ∃ mF', F_call 13#32 mF' ∧
            v2ExtFramedSplit ext 0#64 witStRaw witEnvRaw ed td (Eq mF') ∧
            (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
             td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
             ed.mem (H, ext) witEnvRaw ⋆ Eq mF') m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, ctxRaw, pMut, pCval, pAxVal, pAxDecl, pSlots, H, ext, m0,
    hctx0, _, hctxFit, hOut0, _, hExtSp, hEnv, hTc, hAr, _, _, _, hInv, hm0⟩ :=
    wit_v2_base_state_builder
  let F_extra := region pMut 16 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆
    region pAxDecl 16 ⋆ region pSlots 512
  let F := region (ctxRaw + 44#64) 84 ⋆ F_extra
  have hmSp : ((region ctxRaw 44 ⋆ region (ctxRaw + 44#64) 84) ⋆
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
       (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
         0#64 witEnvRaw ⋆
       LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F_extra)) m0 := by
    have h0 : (region ctxRaw 128 ⋆
        (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
         (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
           0#64 witEnvRaw ⋆
         LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F_extra)) m0 := by fperm hm0
    rw [region_split_at (a := 44) (b := 128) (by decide) (by omega)] at h0
    exact h0
  obtain ⟨mCtx, hmCtx, hRegCtx⟩ := wit_v2_sfCtxOut_bytes ctxRaw witStRaw
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hmSp) mCtx hmCtx hRegCtx
  let outErr := ctxRaw + 40#64
  let F_call : BitVec 32 → Mem 64 → Prop := fun oe =>
    sfCtxMem ctxRaw witStRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
  have hm1' : (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
      (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
        0#64 witEnvRaw ⋆
      LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ F_call 0#32) m1 := by
    dsimp only [F_call, F]; rw [ite_eq_right hOut0]; fperm hm1
  have hSplit : v2ExtFramedSplit ext 0#64 witStRaw witEnvRaw LkDecodeEnvData.empty
      (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)) (F_call 0#32) := by
    intro q c hq
    right; right; right; right; right
    intro mF hmF
    rcases hExtSp q c hq with rfl | hF
    · exact sep_mem_of_left
        (by
          dsimp only [F_call] at hmF; unfold sfCtxMem at hmF; fperm hmF : (cell64 q witStRaw ⋆
            _) mF)
        (fun _ hmC => by
          have h1 : _ = (Int.toBytes 8 witStRaw.toInt).At q := hmC.symm
          rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
            get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
          simp [BitVec.sub_self, Int.toBytes_length])
    · exact sep_mem_of_left
        (by dsimp only [F_call, F] at hmF; fperm hmF : (F_extra ⋆ _) mF) hF
  -- Execute REAL compiled `lk_sf_v2_ad_add_inductive.body` inside `witV2SimpleIndRealC0Γ`!
  have hExec : witV2SimpleIndRealC0Γ "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32]
      (ctxRaw, witRt, 0#64, witEnvRaw, 9#64, outErr, ()) m1
      (fun (rc, ()) m' =>
        rc = 13#32 ∧
        ∃ mF', F_call 13#32 mF' ∧
          v2ExtFramedSplit ext 0#64 witStRaw witEnvRaw LkDecodeEnvData.empty
            (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)) (Eq mF') ∧
          (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
           (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H,
             ext) witStRaw witRt
             0#64 witEnvRaw ⋆
           LkDecodeEnvData.empty.mem (H, ext) witEnvRaw ⋆ Eq mF') m')
      (fun _ _ _ _ => False) := by
    unfold witV2SimpleIndRealC0Γ sfV2SimpleIndEnv
    have hLast : lkSfV2SimpleInd_fns =
        (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++
         lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) ++
        [lk_sf_v2_ad_add_inductive] := by
      simp only [lkSfV2SimpleInd_fns, lkSfV2IndEntrySrc_fns, List.append_assoc]; rfl
    rw [hLast]
    rw [foldFnEnv_append witStepSafeRo sfBotCodeSpec (extendFnEnv_xFree _ _ _ _)]
    dsimp only [foldFnEnv, extendFnEnv]
    have hNm : lk_sf_v2_ad_add_inductive.name = "lk_sf_v2_ad_add_inductive" := rfl
    rw [hNm, ite_eq_left rfl]
    refine ⟨rfl, rfl, func_wp_to_wpRoInd ?_⟩
    -- Inside `lk_sf_v2_ad_add_inductive.body`: Guard 1 calls `lk_is_scalar(9#64)` = `1#32` →
    -- `*outErr = 13#32; return 13#32`!
    let ΓPre := foldFnEnv witStepSafeRo sfBotCodeSpec
      (extendFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ lk_is_scalar)
      (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++
       lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec])
    have hScalPre : ΓPre.Has "lk_is_scalar" lkIsScalarSpec := by
      have hBase : (extendFnEnv witStepSafeRo sfBotCodeSpec witMheapBaseΓ lk_is_scalar).Has
          "lk_is_scalar" lkIsScalarSpec := fun xs m Q _ hs => by
        dsimp only [extendFnEnv]
        have hScNm : lk_is_scalar.name = "lk_is_scalar" := rfl
        rw [hScNm, ite_eq_left rfl]
        exact ⟨rfl, rfl, func_wp_to_wpRoInd (lk_is_scalar_wp _ xs m Q _ hs)⟩
      exact fun xs m Q X hs =>
        (foldFnEnv_eq_of_not_mem (by decide)).mpr (hBase xs m Q (fun _ _ _ _ => False) hs)
    -- Split `m1` into `mZ1 ∪ mF1` where `F_call 0#32 mF1`
    obtain ⟨mZ1, mF1, hu1, hd1, hmZ1, hmF1⟩ := sep_iff.mp (by fperm hm1' :
      ((LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
        (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
          0#64 witEnvRaw ⋆
        LkDecodeEnvData.empty.mem (H, ext) witEnvRaw) ⋆ F_call 0#32) m1)
    have hmF_oe : (cell (t := i32) outErr 0#32 ⋆
        (sfCtxMem ctxRaw witStRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) mF1 := by
      dsimp only [F_call] at hmF1; rw [ite_eq_right hOut0] at hmF1; fperm hmF1
    obtain ⟨hStOk, hmF_out⟩ := store_cell (t := i32) 13#32 (by decide) hmF_oe
    let mF' := storeMem mF1 i32 outErr 13#32
    have hDom' : ∀ q, q ∈ mF1 → q ∈ mF' := fun q hq => by
      dsimp only [mF', storeMem]
      rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl hq
    have hM1 : (Eq mF1 ⋆ (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
        (LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)).mem (H, ext) witStRaw witRt
          0#64 witEnvRaw ⋆
        LkDecodeEnvData.empty.mem (H, ext) witEnvRaw)) m1 := by
      have h0 := sep_iff.mpr ⟨mZ1, mF1, hu1, hd1, hmZ1, rfl⟩
      fperm h0
    have hStOk1 : storeOk m1 i32 outErr := storeOk_frame hM1 hStOk
    have hStore1 := storeMem_frame hM1 hStOk 13#32
    dsimp only [lk_sf_v2_ad_add_inductive, Func.wp, lk_sf_v2_ad_add_inductive_body]
    refine wp_join_group (ts := []) (fun () mx => mx = m1)
      (fun _J1 () mx hmx => by
        rw [hmx]
        refine wp_join_group (ts := [])
          (fun () m' => m' = storeMem m1 i32 outErr 13#32)
          (fun _Jo () m' hm' => by
            subst hm'
            refine ⟨rfl, mF', ?_, ?_, by fperm hStore1⟩
            · dsimp only [F_call]; rw [ite_eq_right hOut0]; fperm hmF_out
            · intro q c hq
              rcases hSplit q c hq with h | h | h | h | h | hF
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  fun mx hmx => hmx ▸ hDom' q (hF mF1 hmF1))))))
          (fun Jo hJo => by
            rw [wp_let]
            refine ⟨fun _ => ?_,
              fun h => by simp [Arg.val, liftCmp, CmpOp.evalBits, outErr, hOut0] at h⟩
            rw [wp_store]; refine ⟨hStOk1, ?_⟩
            exact hJo () _ rfl))
      (fun J1 hJ1 => by
        have h9ne : (9#64 : BitVec 64) ≠ 0#64 := by decide
        have hrtNe : witRt ≠ 0#64 := by decide
        have henvNe : witEnvRaw ≠ 0#64 := by decide
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hScalPre; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)]
          sym => fsteps_nogrp; ftactic => rfl)
  exact ⟨pSort, ctxRaw, H, ext, F, m1, hctx0, hOut0, hEnv, hTc, hAr, rfl, hInv, hSplit, hm1', hExec⟩

/-! ## 3b. Zero-Hypothesis (`isForall = false` Raw & `Meta.whnf`) Cache-Exit & Teardown Witness -/

/-- **Master `0`-Hypothesis Witness 3 (`wit_v2_plain_tc5_cache_exit_zero_hyp`,
`isForall = false` raw & `Meta.whnf`!):**
proves the strengthened cache-exit contract (`v2Mr128CacheExitBridge_holds` +
`v2PlainTc5SafeEx_of_budgetApi` with `0` cache-exit hypotheses +
`sfMemSafeCachesWf_clear_caches_safe` + `sfMemSafeCachesWf_destroy_safe`) is inhabited and
discharges cleanly back to `LkDecodeTcStateData` (`0` leaks, `0` double-free, `XPost := False`) on
a concrete live `Sort 0` TC state inside genuine `MultiHeapInv`! -/
theorem wit_v2_plain_tc5_cache_exit_zero_hyp :
    let ΓPlain := sfBudgetWitSemL2 1024 sfBudgetWitM0PlainMaxB
      (sfMpzBoundLeCompiledEnv sfMissCodeSpecEnv)
    v2Mr128CacheExitBridge witRt 0#64 ∧
    v2PlainTc5SafeEx ΓPlain witRt 0#64 ∧
    ∃ (pSort tcRaw : BitVec 64) (ext : AllocMap)
      (F_slack F : Mem 64 → Prop) (m1 m0 : Mem 64),
      let ed := LkDecodeEnvData.empty
      tcRaw ≠ 0#64 ∧
      ΓPlain "lk_tc_whnf" [i64, i64] [i64] (tcRaw, pSort, ()) m1
        (fun (r, ()) m' =>
          ∃ (H' : LkHeapMap) (ext' : AllocMap)
            (lh' ln' lp' : BitVec 64) (ds' er' : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
            (err' pad' : BitVec 32) (de1' de2' dnm' hooks' nms' : BitVec 64)
            (td' : LkDecodeTcStateData),
            sfSafeEnvInv (H', ext') witEnvRaw ed ∧ sfSafeTcInv (H', ext') witStRaw witEnvRaw td' ∧
            v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
              (bagAdd td'.bag (bagAdd ed.bag (bagSingle pSort))))) ∧
            v2ExtFramedSplit ext' tcRaw witStRaw witEnvRaw ed td' F ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext' ⋆
             sfTcMem tcRaw witStRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
               de1' de2' dnm' hooks' nms' ⋆
             td'.mem (H', ext') witStRaw witRt 0#64 witEnvRaw ⋆
             ed.mem (H', ext') witEnvRaw ⋆ F_slack ⋆ F) m')
        (fun _ _ _ _ => False) ∧
      lkTcStateClearCachesExt2Spec (witStRaw, ()) m0
        (fun () m' =>
          ∃ (H' : LkHeapMap) (td' : LkDecodeTcStateData),
            sfSafeTcInv (H', ext) witStRaw witEnvRaw td' ∧
            v2HeapInv H' (bagAdd td'.bag (bagAdd ed.bag (bagSingle pSort))) ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆
             td'.mem (H', ext) witStRaw witRt 0#64 witEnvRaw ⋆
             (ed.mem (H', ext) witEnvRaw ⋆ region tcRaw 128 ⋆ F)) m')
        (fun _ _ _ _ => False) ∧
      lkTcStateDestroyExtSpec (witStRaw, ()) m0
        (fun () m' =>
          ∃ (H' : LkHeapMap),
            v2HeapInv H' (bagAdd ed.bag (bagSingle pSort)) ∧
            (LkTwoZoneExtInv witRt H' LkPersistMap.empty ext ⋆
             (LkDecodeTcStateData.init 1#64 0#64).mem (H', ext) witStRaw witRt 0#64 0#64 ⋆
             (ed.mem (H', ext) witEnvRaw ⋆ region tcRaw 128 ⋆ F)) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, tcRaw, pMut, pCval, pAxVal, pAxDecl, pSlots, H, ext, m0,
    htc0, htc8, htcFit, _, _, hExtSp, hEnv, hTc, hAr, hSort, hSortR, hInv, hInv0, hm0⟩ :=
    wit_v2_base_state_builder
  let ed := LkDecodeEnvData.empty
  let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  let F_extra := region pMut 16 ⋆ region pCval 32 ⋆ region pAxVal 32 ⋆
    region pAxDecl 16 ⋆ region pSlots 512
  let F_slack := region (tcRaw + 120#64) 8
  have hmSp : ((region tcRaw 120 ⋆ F_slack) ⋆
      (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
       ed.mem (H, ext) witEnvRaw ⋆ F_extra)) m0 := by
    have h0 : (region tcRaw 128 ⋆
        (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
         td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
         ed.mem (H, ext) witEnvRaw ⋆ F_extra)) m0 := by fperm hm0
    rw [region_split_at (a := 120) (b := 128) (by decide) (by omega)] at h0
    exact h0
  obtain ⟨mTc, hmTc, hRegTc⟩ := wit_v2_sfTcMem_bytes tcRaw witStRaw
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hmSp) mTc hmTc hRegTc
  have hSplit : v2ExtFramedSplit ext tcRaw witStRaw witEnvRaw ed td F_extra := by
    intro q c hq
    rcases hExtSp q c hq with rfl | hF
    · exact Or.inl ⟨htc0, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hF))))
  have hExtFr1 : LkExtFramed ext
      (sfTcMem tcRaw witStRaw 1#64 0#64 0#64 0#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
       ed.mem (H, ext) witEnvRaw ⋆ F_slack ⋆ F_extra) := by
    intro q c hq mx hmx
    rcases hExtSp q c hq with rfl | hF
    · exact sep_mem_of_left
        (by unfold sfTcMem at hmx; fperm hmx : (cell64 q witStRaw ⋆ _) mx)
        (fun _ hc => by
          have h1 : _ = (Int.toBytes 8 witStRaw.toInt).At q := hc.symm
          rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
            get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
          simp [BitVec.sub_self, Int.toBytes_length])
    · exact sep_mem_of_left (by fperm hmx : (F_extra ⋆ _) mx) hF
  have hApiP := sfBudgetWitApi (stepCost := 1024) (minFloor := 4096)
    (maxB := sfBudgetWitM0PlainMaxB) (by decide)
  have hTc5 := v2PlainTc5SafeEx_of_budgetApi hApiP sfMissCodeSpecEnv witRt 0#64
    (Env.le_refl _) (by decide)
  -- Discharge `sfMemSafeCachesWf_clear_caches_safe` & `sfMemSafeCachesWf_destroy_safe` on `m0`
  obtain ⟨mZ0, mR0, hu0, hd0, hmZ0, hmR0⟩ := sep_iff.mp (by fperm hm0 :
    (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
      (td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆
       (ed.mem (H, ext) witEnvRaw ⋆ region tcRaw 128 ⋆ F_extra))) m0)
  obtain ⟨mTd0, mRest0, huT0, hdT0, hmTd0, hmRest0⟩ := sep_iff.mp hmR0
  obtain ⟨hCsWf0, hBufEq0, hRcEq0, hmTdCs0⟩ :=
    UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmTd0
  let cs0 := UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td
  have hBufEmpty0 : cs0.bufLive = AllocMap.empty := by
    rw [hBufEq0]; funext q; rfl
  have hInvCs0 : v2HeapInv H (bagAdd (fun p => UnivTcCicUnifiedWpBase.sfTcCachesMapRc cs0 p +
      bagAdd td.s0.bag td.s1.bag p + UnivTcCicUnifiedWpBase.rcUnit 1#64 p)
      (bagAdd ed.bag (bagSingle pSort))) := by
    have hEq : (fun p => UnivTcCicUnifiedWpBase.sfTcCachesMapRc cs0 p +
        bagAdd td.s0.bag td.s1.bag p + UnivTcCicUnifiedWpBase.rcUnit 1#64 p) = td.bag := by
      funext p; exact hRcEq0 p
    rw [hEq]; exact hInv0
  have hFrRest0 : LkExtFramed ext (ed.mem (H, ext) witEnvRaw ⋆ region tcRaw 128 ⋆ F_extra) := by
    intro q c hq mx hmx
    rcases hExtSp q c hq with rfl | hF
    · exact sep_mem_of_left (by fperm hmx : (region q 128 ⋆ _) mx)
        (fun _ hr => mem_dom_of_region_pos (by decide) hr)
    · exact sep_mem_of_left (by fperm hmx : (F_extra ⋆ _) mx) hF
  have hm0Cs : (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
      (cell64 witStRaw witRt ⋆ cell64 (witStRaw + 8#64) 0#64 ⋆
       cell64 (witStRaw + 16#64) witEnvRaw ⋆ lkNameGenMem (witStRaw + 24#64) 1#64 0#64 ⋆
       cs0.mem witStRaw ⋆ cell64 (witStRaw + 208#64) (lkTcEnvVerTag witEnvRaw 0#64)) ⋆
      (ed.mem (H, ext) witEnvRaw ⋆ region tcRaw 128 ⋆ F_extra)) m0 := by
    have h0 := sep_iff.mpr ⟨mZ0, mR0, hu0, hd0, hmZ0,
      sep_iff.mpr ⟨mTd0, mRest0, huT0, hdT0, hmTdCs0, hmRest0⟩⟩
    fperm h0
  have hEnvMemEq : ∀ (H' : LkHeapMap) {mx : Mem 64},
      ed.mem (H, ext) witEnvRaw mx → ed.mem (H', ext) witEnvRaw mx := fun _ _ hx => hx
  have hUnionEq0 : UnivTcWhnfDeepWpInstBase.allocMapUnion ext cs0.bufLive = ext := by
    rw [hBufEmpty0]; funext q; unfold UnivTcWhnfDeepWpInstBase.allocMapUnion AllocMap.empty
    cases ext q <;> rfl
  refine ⟨v2Mr128CacheExitBridge_holds witRt 0#64, hTc5,
    pSort, tcRaw, ext, F_slack, F_extra, m1, m0, htc0, ?_, ?_, ?_⟩
  · dsimp only [v2PlainTc5SafeEx] at hTc5
    refine hTc5.1 ⟨by decide, htc0, htc8, by decide, hEnv, hTc, rfl, hAr, by decide,
      LiveLctxChainMemSafe.nil, hInv, hSplit, hExtFr1, by fperm hm1⟩ hSort hSortR ?_
    intro r H' ext' m' hPost _
    rcases hPost with ⟨lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
      de1', de2', dnm', hooks', nms', td', _, _, hEnv', hTc', _, _, hInv', hSplit', _, hm'⟩
    exact ⟨H', ext', lh', ln', lp', ds', er', lps', rd', mrd', fuel', err', pad',
      de1', de2', dnm', hooks', nms', td', hEnv', hTc', hInv', hSplit', hm'⟩
  · refine sfMemSafeCachesWf_clear_caches_safe (pfxNm := .anonymous)
      (by decide) rfl hCsWf0 (fun q c hq => by rw [hBufEmpty0] at hq; simp [AllocMap.empty] at hq)
      hInvCs0 (lkExtFramed_sep_right hFrRest0) hm0Cs
      fun H' td' m' _ _ _ _ hTc' hInv' _ hm' =>
        ⟨H', td', hTc', hInv',
          by have h1 := sep_mono (P := ed.mem (H, ext) witEnvRaw) (fun _ hx => hEnvMemEq H' hx)
               (by fperm hm' : (ed.mem (H, ext) witEnvRaw ⋆ _) m')
             fperm h1⟩
  · refine sfMemSafeCachesWf_destroy_safe (pfxNm := .anonymous)
      (by decide) rfl hCsWf0 (fun q => Or.inr (by rw [hBufEmpty0]; rfl)) hFrRest0 hInvCs0
      (hUnionEq0.symm ▸ hm0Cs) fun H' m' _ hInv' hm' =>
        ⟨H', hInv',
          by have h1 := sep_mono (P := ed.mem (H, ext) witEnvRaw) (fun _ hx => hEnvMemEq H' hx)
               (by fperm hm' : (ed.mem (H, ext) witEnvRaw ⋆ _) m')
             fperm h1⟩

end

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & Direct `#assert_std3`
  Guards -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_v2_plain_tc5_budgetApi_m0_8MiB_zero_hyp,
             ``wit_v2_simple_ind_add_inductive_zero_hyp,
             ``wit_v2_plain_tc5_cache_exit_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false` raw), got: {info.type}"
    let tyW ← Lean.Meta.whnf info.type
    if tyW.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false` whnf), got: {tyW}"

#assert_std3 witV2SimpleIndRealC0Γ
#assert_std3 wit_v2_plain_tc5_budgetApi_m0_8MiB_zero_hyp
#assert_std3 wit_v2_simple_ind_add_inductive_zero_hyp
#assert_std3 wit_v2_plain_tc5_cache_exit_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeWitness
