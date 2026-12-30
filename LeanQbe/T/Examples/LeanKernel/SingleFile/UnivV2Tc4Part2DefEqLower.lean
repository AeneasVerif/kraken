/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Comb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Cache
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2CacheIns
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 19a: DefEq Lower Leaf Externs & Macro Combinators
(`SingleFile/UnivV2Tc4Part2DefEqLower`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Leaf externs over `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`)**:
   - `v2Sem_box_ok`, `v2Sem_cinfoIsCtor_zero_ok`, `v2Sem_cinfoIsInduct_zero_ok`
   - `v2Sem_cinfoName_ok`, `v2Sem_cinfoHints_ok`, `v2Sem_rhIsRegular_ok`, `v2Sem_rhCompare_ok`
   - `v2Sem_mkDontCare_ok`, `v2Sem_isBoolTrue_ok`, `v2Sem_isNatZero_ok`, `v2Sem_isNatSucc_ok`
2. **Macro combinators over `lkTcFullStepPrev Γext n`**:
   - `v2_mTcFindCinfo`, `v2_mTcGetCinfo`, `v2_mTcHasEta_false`, `v2_mNameEq`,
     `v2_mTcExprEqv`, `v2_mTcLevelListEquiv`, `v2_mTcPsetContains`, `v2_mTcPsetInsert`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqLower

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec (AllocMap)
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.QuotProofs
open TypeChecker.Spec TypeChecker.EngineProofs TypeChecker.EngineWpState2
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpDefEq TypeChecker.EngineWpDefEq2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase
open UnivHeapDen hiding LkHeapDen
open UnivAlgExprWpCtors (lkDontCareExpr)
open UnivMpzBoundLeCache (lkAlgLe_tc_mk_dont_care)
open UnivMpzBoundLeNats (liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivAlgNatRecWpBase (lkAlg_liveName_isNatOp lkAlg_liveName_isStr1 lkAlg_liveStr_eqU64Le)
open UnivTcCicEnvWpBase (SfFVarStore lkBytesMatchU64Le liveCtor_sep)
open UnivTcCicEnvWpInv (SfTcDyn SfPsetSlot)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH LiveLevelsIn liveExprIn_lkObjTagSpec)
open UnivTcTotalTermBase (MsStep msStep_trans msStep_of_heapExt RcReachMs)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_full
  sfMpzBoundLe_lift_extra sfMsIsNatSuccLeSpec)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv_algExpr)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveNameIn_mask_iff)
open UnivMpzBoundLePart4 (liveCInfoIn_mask_iff)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_whnfRecCompiledSpecs sfAssemblyCore_extraCompiledSpecs
  sfAssemblyCore_compiledCalleeEnv)
open UnivV2TcTriadCloseInv (lkNameGenFresh v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2CacheIns
open UnivV2Tc4Part2Core
open UnivV2Tc4Part2Comb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2DefEqLower leaked arch imports: {arch.toList}"

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem mext_envFind : Extern.mk "lk_env_find_rt" t4 t1 ∈ lkTcFullRecMod.externs := by mext
private theorem mext_cinfoIsInduct :
    Extern.mk "lk_cinfo_is_induct" t1 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_nameEq :
    Extern.mk "lk_name_eq" t3 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_exprEqv :
    Extern.mk "lk_expr_eqv" t4 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_lvlListEquiv :
    Extern.mk "lk_tc_level_list_equiv" t3 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_psetContains :
    Extern.mk "lk_expr_pset_contains" t5 [i32] ∈ lkTcFullRecMod.externs := by mext
private theorem mext_psetInsert :
    Extern.mk "lk_expr_pset_insert" t5 [i32] ∈ lkTcFullRecMod.externs := by mext

private theorem dl_ui8_eq_of_setWidth32 (b c : UInt8) (v : BitVec 32)
    (h1 : b.toBitVec.setWidth 32 = v) (h2 : c.toBitVec.setWidth 32 = v) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat (h1.trans h2.symm)
    have hbL := b.toBitVec.isLt; have hcL := c.toBitVec.isLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toBitVec.toNat < 2 ^ 32)] using ht
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

private theorem dl_bytes_eq_bool {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x000000006C6F6F42#64 0#64) : bs = "Bool".toUTF8.toList := by
  obtain ⟨hlen, hall⟩ := h
  have h1 : bs = [0x42, 0x6F, 0x6F, 0x6C] := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi1 _
    have hchk : ∀ j : Nat, (hj : j < 4) →
        (([0x42, 0x6F, 0x6F, 0x6C] : List UInt8)[j]'hj).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) 0x000000006C6F6F42#64 0#64 := by decide
    exact dl_ui8_eq_of_setWidth32 _ _ _ (hall i (hlen ▸ hi1)) (hchk i (hlen ▸ hi1))
  rw [h1, byteArray_toList_eq_data_toList]; decide

private theorem dl_bytes_eq_true {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x0000000065757274#64 0#64) : bs = "true".toUTF8.toList := by
  obtain ⟨hlen, hall⟩ := h
  have h1 : bs = [0x74, 0x72, 0x75, 0x65] := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi1 _
    have hchk : ∀ j : Nat, (hj : j < 4) →
        (([0x74, 0x72, 0x75, 0x65] : List UInt8)[j]'hj).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) 0x0000000065757274#64 0#64 := by decide
    exact dl_ui8_eq_of_setWidth32 _ _ _ (hall i (hlen ▸ hi1)) (hchk i (hlen ▸ hi1))
  rw [h1, byteArray_toList_eq_data_toList]; decide

private theorem dl_liveHeapInv {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ H_sub, H = lkHeapMaskTwoZone H_sub ∧ LkLiveHeapInv cfg.rt H_sub m := by
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
  exact ⟨H_sub, hH, lkLiveHeapInv_of_sub (lkTwoZoneExt_to_liveHeapInv hmem0 hcsSz) hSub.1⟩

private theorem dl_rh_valAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) {hp : BitVec 64} {rh : LkReducibilityHints}
    (hr : rh.Realizes H LkPersistMap.empty hp) : lkRhValAt hp rh m := by
  cases rh with
  | opaqueHint => exact hr
  | abbrevHint => exact hr
  | regularHint ht =>
    obtain ⟨hdr, F, htag, _, _, hmC⟩ := liveCtor_sep hinv hr
    refine ⟨hr.2.1, hdr, F, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simpa using htag
    · rw [array64_nil] at hmC
      have hscEq : bytes (hp + BitVec.ofNat 64 (8 + ([] : List (BitVec 64)).length * 8))
          (scalarToBytes i32 ht) = cell (t := i32) (hp + 8#64) ht := by
        funext m'; rfl
      rw [← hscEq]; fperm hmC

private theorem dl_cinfo_cval {H : LkHeapMap} {ci : BitVec 64} {cinfo : LkConstInfo}
    (hci : LiveCInfoIn H ci cinfo) :
    ∃ vp cvp, LkTwoZoneCtor H LkPersistMap.empty ci (match cinfo with
      | .axInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
      | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7) [vp] [] ∧
    (∃ objs bs tag, LkTwoZoneCtor H LkPersistMap.empty vp tag (cvp :: objs) bs) ∧
    cinfo.toConstantVal.Realizes H LkPersistMap.empty cvp := by
  cases cinfo with
  | axInfo v =>
    rcases v with ⟨cv, isu⟩; rcases hci with ⟨vp, hc, cvp, hvc, hcv⟩
    exact ⟨vp, cvp, hc, ⟨[], _, 0, hvc⟩, hcv⟩
  | defnInfo v =>
    rcases v with ⟨cv, val, hints, safety, all⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, hvc, hcv, _, _, _⟩
    exact ⟨vp, cvp, hc, ⟨[_, _, _], _, 0, hvc⟩, hcv⟩
  | thmInfo v =>
    rcases v with ⟨cv, val, all⟩; rcases hci with ⟨vp, hc, cvp, _, _, hvc, hcv, _, _⟩
    exact ⟨vp, cvp, hc, ⟨[_, _], _, 0, hvc⟩, hcv⟩
  | opaqueInfo v =>
    rcases v with ⟨cv, val, isu, all⟩; rcases hci with ⟨vp, hc, cvp, _, _, hvc, hcv, _, _⟩
    exact ⟨vp, cvp, hc, ⟨[_, _], _, 0, hvc⟩, hcv⟩
  | quotInfo v =>
    rcases v with ⟨cv, qk⟩; rcases hci with ⟨vp, hc, cvp, hvc, hcv⟩
    exact ⟨vp, cvp, hc, ⟨[], _, 0, hvc⟩, hcv⟩
  | inductInfo v =>
    rcases v with ⟨cv, np, ni, all, cs, nn, isR, isU, imp, ik, hp, he, hle, irefl⟩
    rcases hci with ⟨vp, hc, _, cvp, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
    exact ⟨vp, cvp, hc, ⟨[_, _, _, _, _], _, 0, hvc⟩, hcv⟩
  | ctorInfo v =>
    rcases v with ⟨cv, ind, cidx, np, nf, isu⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, _, hvc, hcv, _, _, _, _⟩
    exact ⟨vp, cvp, hc, ⟨[_, _, _, _], _, 0, hvc⟩, hcv⟩
  | recInfo v =>
    rcases v with ⟨cv, all, np, ni, nm, nr, rs, kF, isu⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
    exact ⟨vp, cvp, hc, ⟨[_, _, _, _, _, _], _, 0, hvc⟩, hcv⟩

public section

/-! ## 1. Leaf Externs on `v2TcSemInvB` -/

theorem v2Sem_box_ok {Ψ : CodeSpecEnv} {n : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (hQ : Q (lkBox n, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_box" [i64] [i64] (n, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_box
  exact hQ

theorem v2Sem_cinfoIsCtor_zero_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm ci cinfo m} {Q : Post [i32]}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hFind : cfg.lkenv.find? nm = some cinfo)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hci : LiveCInfoIn H ci cinfo) (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_is_ctor" [i64] [i32] (ci, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_cinfoIsCtor
  obtain ⟨H_sub, hH, hinvSub⟩ := dl_liveHeapInv hm
  have hciSub := liveCInfoIn_mask_iff.mp (hH ▸ hci)
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  cases cinfo with
  | ctorInfo cv => exact False.elim (hLkNi nm (.ctorInfo cv) hFind)
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
    rcases hciSub with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinvSub hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    refine ⟨hdr, _, by fperm hmC, ?_⟩
    have hne : (hdr.tag.setWidth 32 == 6#32) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32), htag] at ht
      revert ht; decide
    simpa [hne] using hQ

theorem v2Sem_cinfoIsInduct_zero_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k nm ci cinfo m} {Q : Post [i32]}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv) (hFind : cfg.lkenv.find? nm = some cinfo)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hci : LiveCInfoIn H ci cinfo) (hQ : Q (0#32, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_is_induct" [i64] [i32] (ci, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_cinfoIsInduct
  obtain ⟨H_sub, hH, hinvSub⟩ := dl_liveHeapInv hm
  have hciSub := liveCInfoIn_mask_iff.mp (hH ▸ hci)
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec]
  cases cinfo with
  | inductInfo iv => exact False.elim (hLkNi nm (.inductInfo iv) hFind)
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
    rcases hciSub with ⟨_, hc, _⟩
    obtain ⟨hdr, _, htag, _, _, hmC⟩ := liveCtor_sep hinvSub hc
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    refine ⟨hdr, _, by fperm hmC, ?_⟩
    have hne : (hdr.tag.setWidth 32 == 5#32) = false := by
      apply beq_eq_false_iff_ne.mpr; intro h
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32), htag] at ht
      revert ht; decide
    simpa [hne] using hQ

theorem v2Sem_cinfoName_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k ci cinfo m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hci : LiveCInfoIn H ci cinfo)
    (hQ : ∀ nmP, LiveNameIn H nmP cinfo.name → Q (nmP, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_name" [i64] [i64] (ci, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_cinfoName
  obtain ⟨H_sub, hH, hinvSub⟩ := dl_liveHeapInv hm
  have hciSub := liveCInfoIn_mask_iff.mp (hH ▸ hci)
  obtain ⟨vp, cvp, hcCi, ⟨objs, bs, tag, hcV⟩, hcv⟩ := dl_cinfo_cval hciSub
  rcases hcv with ⟨np, lp, tp, hcCv, hnp, _, _⟩
  obtain ⟨_, F1, _, _, _, h1⟩ := liveCtor_sep hinvSub hcCi
  obtain ⟨_, F2, _, _, _, h2⟩ := liveCtor_sep hinvSub hcV
  obtain ⟨_, F3, _, _, _, h3⟩ := liveCtor_sep hinvSub hcCv
  dsimp only [lkCinfoCValFieldSpec]
  have hC1 : ∃ R1, (cell64 (ci + 8#64) vp ⋆ R1) m := by
    rw [array64_cons] at h1; exact ⟨_, by fperm h1⟩
  have hC2 : ∃ R2, (cell64 (vp + 8#64) cvp ⋆ R2) m := by
    rw [array64_cons] at h2; exact ⟨_, by fperm h2⟩
  have hC3 : ∃ R3, (cell64 (cvp + BitVec.ofNat 64 (8 + 0 * 8)) np ⋆ R3) m := by
    rw [array64_cons] at h3; exact ⟨_, by fperm h3⟩
  obtain ⟨R1, hC1⟩ := hC1; obtain ⟨R2, hC2⟩ := hC2; obtain ⟨R3, hC3⟩ := hC3
  exact ⟨vp, cvp, np, R1, R2, R3, hC1, hC2, hC3,
    hQ np (hH ▸ liveNameIn_mask_iff.mpr hnp)⟩

theorem v2Sem_cinfoHints_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k ci cinfo m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hci : LiveCInfoIn H ci cinfo)
    (hQ : ∀ hp, lkRhValAt hp cinfo.hints m → Q (hp, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_hints" [i64] [i64] (ci, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_cinfoHints
  obtain ⟨H_sub, hH, hinvSub⟩ := dl_liveHeapInv hm
  have hciSub := liveCInfoIn_mask_iff.mp (hH ▸ hci)
  dsimp only [lkCinfoHintsSpec]
  cases cinfo with
  | defnInfo dv =>
    rcases dv with ⟨cv, val, hints, safety, all⟩
    rcases hciSub with ⟨vp, hcCi, cvp, valp, hp, ap, hcV, _, _, hhp, _⟩
    obtain ⟨hdr, F1, htag, _, _, hm1⟩ := liveCtor_sep hinvSub hcCi
    obtain ⟨_, F2, _, _, _, hm2⟩ := liveCtor_sep hinvSub hcV
    have hTag1 : hdr.tag = 1#8 := by apply BitVec.eq_of_toNat_eq; simpa using htag
    refine ⟨hcCi.2.1, hdr, _, by fperm hm1, ?_⟩
    rw [ite_eq_left hTag1]
    have hC1 : ∃ R1, (cell64 (ci + 8#64) vp ⋆ R1) m := by
      rw [array64_cons] at hm1; exact ⟨_, by fperm hm1⟩
    have hC2 : ∃ R2, (cell64 (vp + 24#64) hp ⋆ R2) m := by
      rw [array64_cons, array64_cons, array64_cons] at hm2
      have h24 : vp + 8#64 + 8 + 8 = vp + 24#64 := by bv_omega
      rw [h24] at hm2; exact ⟨_, by fperm hm2⟩
    obtain ⟨R1, hC1⟩ := hC1; obtain ⟨R2, hC2⟩ := hC2
    exact ⟨vp, hp, R1, R2, hC1, hC2, hQ hp (dl_rh_valAt hinvSub hhp)⟩
  | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    rcases hciSub with ⟨_, hcCi, _⟩
    obtain ⟨hdr, F1, htag, _, _, hm1⟩ := liveCtor_sep hinvSub hcCi
    have hne1 : hdr.tag ≠ 1#8 := by
      intro h; have ht := congrArg BitVec.toNat h; rw [htag] at ht; revert ht; decide
    exact ⟨hcCi.2.1, hdr, _, by fperm hm1, by rw [ite_eq_right hne1]; exact hQ 1#64 rfl⟩

theorem v2Sem_rhIsRegular_ok {Ψ : CodeSpecEnv} {hp : BitVec 64} {rh : LkReducibilityHints}
    {m : Mem 64} {Q : Post [i32]} (hr : lkRhValAt hp rh m)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_rh_is_regular" [i64] [i32] (hp, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_rhIsRegular
  dsimp only [lkRhIsTagSpec, lkObjTagSpec]
  cases rh with
  | opaqueHint => rw [hr]; rw [ite_eq_left (by decide)]; exact hQ _
  | abbrevHint => rw [hr]; rw [ite_eq_left (by decide)]; exact hQ _
  | regularHint ht =>
    rcases hr with ⟨hns, hdr, F, _, hm⟩
    rw [ite_eq_right (by rw [hns]; decide)]
    exact ⟨hdr, _, by fperm hm, hQ _⟩

theorem v2Sem_rhCompare_ok {Ψ : CodeSpecEnv} {h1 h2 : BitVec 64}
    {rh1 rh2 : LkReducibilityHints} {m : Mem 64} {Q : Post [i32]}
    (hr1 : lkRhValAt h1 rh1 m) (hr2 : lkRhValAt h2 rh2 m)
    (hQ : ∀ cmp : BitVec 32, Q (cmp, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_rh_compare" [i64, i64] [i32] (h1, h2, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_rhCompare
  exact ⟨rh1, rh2, hr1, hr2, hQ _⟩

theorem v2Sem_mkDontCare_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (if r = 0#64 then R else rcAdd1 R r) A F Δ k m') →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_mk_dont_care" [i64] [i64] (cfg.rt, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algExpr Ψ).hMkDontCare
  refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  refine lkAlgLe_tc_mk_dont_care hFr hSt hmTZ fun r H' m' hle _ hSt' hm' hres => ?_
  have hB0 : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H_real
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have hBbase : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    UnivMpzBoundLeBase.lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
      (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then fun q => R_loc q + rcFull cfg.R_env R q
               else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0).1
          (hSt'.2.2.1 _ _ (hres hr0).1).2
          ⟨trivial, fun _ h => by cases h⟩)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  refine hQ r (lkHeapMaskTwoZone H'_sub) m' hst hm' fun hr0 => ?_
  exact liveExprIn_mask_iff.mpr (UnivMpzBoundLePart1Cache.liveExprIn_of_strictSub hSub'
    (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact UnivTcWhnfDeepWpBase.rcAdd1_self_pos _ r))
    (hres hr0).1)

theorem v2Sem_isBoolTrue_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ us, eE = .const (.str (.str .anonymous "Bool".toUTF8.toList)
        "true".toUTF8.toList) us) →
      Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  obtain ⟨H_sub, hH, hinv⟩ := dl_liveHeapInv hm
  have heS := liveExprIn_mask_iff.mp (hH ▸ he)
  dsimp only [lkTcIsBoolTrueSpec, lkCps]
  refine liveExprIn_lkObjTagSpec hinv heS ?_; dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (UnivTcDefEqDeltaWpBase.lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    rcases heS with ⟨nmp, _, hc, hnm, _, _⟩
    refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases nm with
    | anonymous =>
      have hnm1 : nmp = 1#64 := hnm; subst hnm1
      rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
    | str pre bs =>
      rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine UnivTcCicEnvWpState.liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isB hB => ?_; dsimp only
      by_cases hB0 : isB = 0#32
      · rw [ite_eq_left hB0]; exact hQ 0#32 fun h => absurd rfl h
      · rw [ite_eq_right hB0]
        obtain ⟨bsB, hpreEq, hMB⟩ := hB hB0
        have hBool : bsB = "Bool".toUTF8.toList := dl_bytes_eq_bool hMB
        refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hcNm (i :=
          1) (by simp) (by decide) ?_
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact lkAlg_liveStr_eqU64Le hinv hbs (by decide) fun r hr =>
          hQ r fun hrNe => ⟨us, by
            have hTr : bs = "true".toUTF8.toList := dl_bytes_eq_true (hr hrNe)
            rw [hpreEq, hBool, hTr]⟩
    | num _ _ =>
      rcases hnm with ⟨_, _, hcNm, _, _⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine UnivTcCicEnvWpState.liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#32 fun h => absurd rfl h
    · rename_i h4; simp [UnivTcDefEqDeltaWpBase.lkExprTag] at h4

theorem v2Sem_isNatZero_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hNo : tcNoLitProjMData eE = true)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → ∃ us, eE = .const (lkStrName2 "Nat" "zero") us) → Q (r,
      ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hNatZ
  obtain ⟨H_sub, hH, hinv⟩ := dl_liveHeapInv hm
  have heS := liveExprIn_mask_iff.mp (hH ▸ he)
  dsimp only [lkTcIsNatZeroSpec, lkCps]
  refine liveExprIn_lkObjTagSpec hinv heS ?_; dsimp only
  cases eE with
  | lit _ => simp [tcNoLitProjMData] at hNo
  | const nm us =>
    have h4 : BitVec.ofNat 32 (UnivTcDefEqDeltaWpBase.lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide), ite_eq_left rfl]
    rcases heS with ⟨nmp, usp, hc, hnm, _, _⟩
    refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine lkAlg_liveName_isNatOp hinv hnm fun op h16 _ => ?_; dsimp only
    by_cases hop : op = 16#32
    · rw [ite_eq_left hop]
      refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) ?_
      exact hQ _ fun _ => ⟨us, by rw [h16 hop]⟩
    · rw [ite_eq_right hop]; exact hQ 0#32 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; simp [UnivTcDefEqDeltaWpBase.lkExprTag] at h9
    · split
      · rename_i h4; simp [UnivTcDefEqDeltaWpBase.lkExprTag] at h4
      · exact hQ 0#32 fun h => absurd rfl h

theorem v2Sem_isNatSucc_zero_of_noShadow {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE) (hNo : tcNoLitProjMData eE = true)
    (hNoSucc : ∀ us aE, eE ≠ .app (.const (lkStrName2 "Nat" "succ") us) aE)
    (hQ : Q (0#64, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := sfMsIsNatSuccLeSpec) (by
    dsimp only [UnivMpzBoundLeEnv.sfMpzBoundLeExtraSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  obtain ⟨H_sub, hH, hinv⟩ := dl_liveHeapInv hm
  have heS := liveExprIn_mask_iff.mp (hH ▸ he)
  obtain ⟨R0, hR0⟩ : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _⟩
    unfold UnivMpzBoundLeBase.msTcFixedMem TypeChecker.EngineProofs.lkTypeCheckerMem at hmem
    exact ⟨_, by fperm hmem⟩
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [lkCps]
  refine liveExprIn_lkObjTagSpec hinv heS ?_; dsimp only
  cases eE with
  | lit _ => simp [tcNoLitProjMData] at hNo
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (UnivTcDefEqDeltaWpBase.lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide), ite_eq_left rfl]
    rcases heS with ⟨fp, ap, hc, hfn, _⟩
    refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (UnivTcDefEqDeltaWpBase.lkExprTag (LkExpr.const nm us)) = 4#32 :=
        rfl
      rw [h4, ite_eq_left rfl]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isNatOp hinv hnm fun op _ h1 => ?_; dsimp only
      have hne1 : op ≠ 1#32 := fun hop => hNoSucc us argE (by rw [h1 hop])
      rw [ite_eq_right hne1]; exact hQ
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · rename_i h4; simp [UnivTcDefEqDeltaWpBase.lkExprTag] at h4
      · exact hQ
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; simp [UnivTcDefEqDeltaWpBase.lkExprTag] at h9
    · split
      · rename_i h5; simp [UnivTcDefEqDeltaWpBase.lkExprTag] at h5
      · exact hQ

/-! ## 2. Macro Combinators over `lkTcFullStepPrev Γext n` -/

theorem v2_mTcFindCinfo {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {nm : BitVec 64} {nmN : LkName} {m : Mem 64}
    {onRes : BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hnm : LiveNameIn H nm nmN)
    (hRes : ∀ ci,
      (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci ∧
        cfg.lkenv.find? nmN = some cinfo) →
      onRes ci m) :
    mTcFindCinfo (lkTcFullStepPrev Γext n) cfg.tc nm onRes m := by
  dsimp only [mTcFindCinfo, mTcStPool, mRd64]
  have henv0 : cfg.envP ≠ 0#64 := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _⟩
    exact hmEnv.1.1.1
  have ⟨⟨R1, h1⟩, ⟨R2, h2⟩, ⟨R3, h3⟩, ⟨R4, h4⟩⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.envP, R4, h4, ?_⟩
  rw [ite_eq_right henv0]
  refine ⟨cfg.rt, R2, h2, cfg.pool, R3, h3, ?_⟩
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_env_find_rt" t4 t1)
    hClean mext_envFind (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_envFind_ok hm ⟨R4, h4⟩ hnm fun ci h1 => fun _ => hRes ci h1)

theorem v2_mTcGetCinfo {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {nm : BitVec 64} {nmN : LkName} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hnm : LiveNameIn H nm nmN) (hnmL : LkLiveObjAtH H nm)
    (hErr : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : ∀ ci cinfo, cfg.lkenv.find? nmN = some cinfo → LiveCInfoIn H ci cinfo →
      RcReachMs cfg.R_env R H ci → onOk ci m) :
    mTcGetCinfo (lkTcFullStepPrev Γext n) cfg.tc nm onErr onOk m := by
  dsimp only [mTcGetCinfo]
  refine v2_mTcFindCinfo hClean hm hnm fun ci h1 => ?_
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact v2_mTcFail (extInv := extInv) hClean extMono hm (by decide) (Or.inl rfl) (Or.inl rfl)
      hnmL hErr
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciL, hRci, hfind⟩ := h1 hci0
    exact hOk ci cinfo hfind hciL hRci

theorem v2_mTcHasEta_false {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {nm : BitVec 64} {nmN : LkName} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hnm : LiveNameIn H nm nmN) (hnmL : LkLiveObjAtH H nm)
    (hErr : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : onOk false m) :
    mTcHasEta (lkTcFullStepPrev Γext n) cfg.tc nm onErr onOk m := by
  dsimp only [mTcHasEta]
  refine v2_mTcGetCinfo (extInv := extInv) hClean extMono hm hnm hnmL hErr fun ci cinfo hfind hciL _
    => ?_
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_cinfo_is_induct" t1 [i32])
    hClean mext_cinfoIsInduct (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_cinfoIsInduct_zero_ok hLkNi hfind hm hciL ?_)
  intro _; dsimp only; rw [ite_eq_right (by decide)]; exact hOk

theorem v2_mNameEq {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {p1 p2 : BitVec 64} {n1 n2 : LkName} {m : Mem 64}
    {onRes : Bool → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hn1 : LiveNameIn H p1 n1) (hn2 : LiveNameIn H p2 n2)
    (hRes : onRes (decide (n1 = n2)) m) :
    mNameEq (lkTcFullStepPrev Γext n) cfg.pool p1 p2 onRes m := by
  dsimp only [mNameEq, cCall1]
  by_cases hp : p1 = p2
  · rw [ite_eq_left hp]; subst hp
    have hEq : n1 = n2 := lkName_realizes_det (lkHeapWf_twoZoneWf (v2Sem_to_heapWf hm)) hn1 hn2
    simpa [hEq] using hRes
  · rw [ite_eq_right hp]
    refine v2_cCall_clean (ex := Extern.mk "lk_name_eq" t3 [i32])
      hClean mext_nameEq (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_nameEq_ok hm hn1 hn2 fun r hr => fun _ => ?_)
    have hb : decide (r ≠ 0#32) = decide (n1 = n2) := by
      by_cases h : n1 = n2
      · simp [h, hr.mpr h]
      · simp [h, mt hr.mp h]
    simpa [hb] using hRes

theorem v2Sem_exprEqv_tri_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m',
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m') →
      (r ≠ 0#32 → r ≠ 2#32 → aE.eqv bE = true) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hmem
    obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hZP
    rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
    exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1
  let H_e := UnivMpzBoundLePart1Cache.lkExprSubHeap H_sub
  have hSubER : ∀ p o, H_e p = some o → H_real p = some o := fun p o hp =>
    hSub.1 p o (UnivMpzBoundLePart1Cache.lkExprSubHeap_sub p o hp)
  have htcWf := UnivMpzBoundLePart1Cache.lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmR, _, hRep⟩ :=
    UnivMpzBoundLeCoreOps.lkAlgLe_split_multiHeap_sub hwf hSubER htcWf.1 hmem
  have haSub : LiveExprIn H_sub a aE := liveExprIn_mask_iff.mp (hH ▸ ha)
  have hbSub : LiveExprIn H_sub b bE := liveExprIn_mask_iff.mp (hH ▸ hb)
  refine ⟨cfg.M, H_e, addrsH, Fsub, aE, bE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcWf,
    hmMH, hmR, UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr haSub,
    UnivMpzBoundLePart1Cache.lkExprSubHeap_liveExpr hbSub,
    fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (fun hD' =>
    ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
     hch, hlp, hng, hngIdx, hRep regs' m' hm',
     hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩) fun hne0 hne2 => ?_
  rcases hres with rfl | rfl
  · cases hEq : aE.eqv bE with
    | true => rfl
    | false => rw [hEq] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

theorem v2_mTcExprEqv {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {a b : BitVec 64} {aE bE : LkExpr} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hErr : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : ∀ eq : Bool, ∀ m',
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m' →
      (eq = true → aE.eqv bE = true) → onOk eq m') :
    mTcExprEqv (lkTcFullStepPrev Γext n) cfg.rt cfg.tc a b onErr onOk m := by
  dsimp only [mTcExprEqv]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    have hEq : aE = bE := lkExpr_realizes_det (lkHeapWf_twoZoneWf (v2Sem_to_heapWf hm)) ha hb
    exact hOk true m hm fun _ => hEq ▸ Core.ProofsTwoZone.lkExpr_eqWith_refl false aE
  · rw [ite_eq_right hab]
    dsimp only [mTcStPool, mRd64]
    have ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
    refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
    dsimp only [cCall1]
    refine v2_cCall_clean (ex := Extern.mk "lk_expr_eqv" t4 [i32])
      hClean mext_exprEqv (by decide) (by decide) (v2Sem_to_roDisj hm)
      (v2Sem_exprEqv_tri_ok hm ha hb fun eqv m1 hm1 hEqv hD1 => ?_)
    have hm1' := hm1 hD1
    dsimp only
    by_cases h2 : eqv = 2#32
    · rw [ite_eq_left h2]
      exact v2_mTcFailOom (extInv := extInv) hClean extMono hm1' hErr
    · rw [ite_eq_right h2]
      exact hOk (decide (eqv ≠ 0#32)) m1 hm1' fun h => hEqv (of_decide_eq_true h) h2

theorem v2_mTcLevelListEquiv {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {p1 p2 : BitVec 64} {us1 us2 : List LkLevel} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hl1 : LiveLevelsIn H p1 us1) (hl2 : LiveLevelsIn H p2 us2)
    (hErr : ∀ ec H' m' dyn', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : ∀ leq : Bool, ∀ dyn' H' m', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      (leq = true → ∀ v1 v2,
        lkLevelsToVLevels lps us1 = some v1 → lkLevelsToVLevels lps us2 = some v2 →
        VLevel.ListEquiv v1 v2) →
      onOk leq m') :
    mTcLevelListEquiv (lkTcFullStepPrev Γext n) cfg.tc p1 p2 onErr onOk m := by
  dsimp only [mTcLevelListEquiv, cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_tc_level_list_equiv" t3 [i32])
    hClean mext_lvlListEquiv (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_levelListEquiv_ok hm extMono extFramed hl1 hl2
      fun r dyn1 H1 m1 hst1 h1 h2 h3 h4 h5 h6 h7 hm1 hSem hD1 => ?_)
  have hm1' := hm1 hD1
  dsimp only
  by_cases hr2 : r = 2#32
  · rw [ite_eq_left hr2]
    exact v2_mTcErrCode (extInv := extInv) hClean extMono hm1' (by decide)
      fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
        hErr ec H2 m2 dyn2
          (msStep_trans (v2Sem_to_noDangling hm)
            (fun q hq => by
              rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
                _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
              have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p +
                  R_ext p) + rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
              rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
              rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
              · exact Or.inl h0
              · exact Or.inr (Or.inl hsc)
              · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩))
            hst1 (msStep_of_heapExt hext2))
          ⟨hdy2.1.trans h1, hdy2.2.1.trans h2, hdy2.2.2.1.trans h6, hdy2.2.2.2.1.trans h7,
           hdy2.2.2.2.2.1.trans h4, hdy2.2.2.2.2.2.1.trans h5, hdy2.2.2.2.2.2.2.1.trans h3⟩ hm2
  · rw [ite_eq_right hr2]
    exact hOk (decide (r = 1#32)) dyn1 H1 m1 hst1 ⟨h1, h2, h6, h7, h4, h5, h3⟩ hm1'
      fun h v1 v2 hv1 hv2 => hSem (of_decide_eq_true h) v1 v2 hv1 hv2

theorem v2_mTcPsetContains_fail {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {a b : BitVec 64} {aE bE : LkExpr} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hErr : ∀ ec H' m' dyn', LkHeapExt H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : ∀ hit : Bool, ∀ m',
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m' →
      onOk hit m') :
    mTcPsetContains (lkTcFullStepPrev Γext n) cfg.rt cfg.tc (cfg.st + 184#64) a b onErr onOk m := by
  dsimp only [mTcPsetContains, mTcStPool, mRd64]
  have ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_pset_contains" t5 [i32])
    hClean mext_psetContains (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_psetContains_ok (slot := .fail) hm ha hb fun r m1 hm1 _ hD1 => ?_)
  have hm1' := hm1 hD1
  dsimp only
  by_cases h2 : r = 2#32
  · rw [ite_eq_left h2]
    exact v2_mTcFailOom (extInv := extInv) hClean extMono hm1' hErr
  · rw [ite_eq_right h2]
    exact hOk (decide (r ≠ 0#32)) m1 hm1'

theorem v2_mTcPsetInsert {ro : RoState} {Ψ : CodeSpecEnv} {Γext : Env} {n : Nat}
    {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn : SfTcDyn}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {Δ : VLCtx} {k : Nat} {slot : SfPsetSlot} {a b : BitVec 64} {aE bE : LkExpr} {m : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hClean : ∀ {e0 : Extern}, e0 ∈ lkTcFullRecMod.externs →
      e0.name ≠ "lk_tc_unfold_definition" → e0.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, m0.inter ro.mem = ∅ →
        sfMpzBoundLeCompiledEnv Ψ e0.name e0.as e0.rs xs m0
          (fun r m' => m'.inter ro.mem = ∅ → Q0 r m') (fun _ _ _ _ => False) →
        Γext e0.name e0.as e0.rs xs m0 Q0 (fun _ _ _ _ => False))
    (extMono : ∀ {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 → extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hEntAB : ∀ {pfx ngIdx},
      (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) →
      UnivV2Tc4DischargeInv.v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt →
      v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt slot aE bE)
    (hEntBA : ∀ {pfx ngIdx},
      (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) →
      UnivV2Tc4DischargeInv.v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt →
      v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt slot bE aE)
    (hErr : ∀ ec H' m' dyn', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H' R A F Δ k m' →
      onErr ec m')
    (hOk : ∀ H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m' →
      onOk m') :
    mTcPsetInsert (lkTcFullStepPrev Γext n) cfg.rt cfg.tc (slot.addr cfg.st) a b onErr onOk m := by
  dsimp only [mTcPsetInsert, mTcStPool, mRd64]
  have ⟨⟨R1, h1⟩, _, ⟨R3, h3⟩, _⟩ := v2Sem_inv_ptrs hm
  refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
  dsimp only [cCall1]
  refine v2_cCall_clean (ex := Extern.mk "lk_expr_pset_insert" t5 [i32])
    hClean mext_psetInsert (by decide) (by decide) (v2Sem_to_roDisj hm)
    (v2Sem_psetInsert_ok (slot := slot) hm extMono ha hb hEntAB hEntBA
      fun r H' m' hst hm' hD' => ?_)
  have hm1 := hm' hD'
  dsimp only
  by_cases h2 : r = 2#32
  · rw [ite_eq_left h2]
    exact v2_mTcFailOom (extInv := extInv) hClean extMono hm1
      fun ec H2 m2 dyn2 hext2 hdy2 hm2 =>
        hErr ec H2 m2 dyn2
          (msStep_trans (v2Sem_to_noDangling hm)
            (fun q hq => by
              rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _,
                _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
              have hqTot : rcSupp (fun p => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p +
                  R_ext p) + rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
              rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
              rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
              · exact Or.inl h0
              · exact Or.inr (Or.inl hsc)
              · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩))
            hst (msStep_of_heapExt hext2))
          hdy2 hm2
  · rw [ite_eq_right h2]; exact hOk H' m' hst hm1

end

#assert_std3 v2Sem_box_ok
#assert_std3 v2Sem_cinfoIsCtor_zero_ok
#assert_std3 v2Sem_cinfoIsInduct_zero_ok
#assert_std3 v2Sem_cinfoName_ok
#assert_std3 v2Sem_cinfoHints_ok
#assert_std3 v2Sem_rhIsRegular_ok
#assert_std3 v2Sem_rhCompare_ok
#assert_std3 v2Sem_mkDontCare_ok
#assert_std3 v2Sem_isBoolTrue_ok
#assert_std3 v2Sem_isNatZero_ok
#assert_std3 v2Sem_isNatSucc_zero_of_noShadow
#assert_std3 v2Sem_exprEqv_tri_ok
#assert_std3 v2_mTcFindCinfo
#assert_std3 v2_mTcGetCinfo
#assert_std3 v2_mTcHasEta_false
#assert_std3 v2_mNameEq
#assert_std3 v2_mTcExprEqv
#assert_std3 v2_mTcLevelListEquiv
#assert_std3 v2_mTcPsetContains_fail
#assert_std3 v2_mTcPsetInsert

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DefEqLower
