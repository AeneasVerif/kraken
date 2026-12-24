/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Main
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRecBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRecBase
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Compiled Stage-4 Extraction (`SingleFile/UnivV2IndObsStage4`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compiled
observation extraction for **Stage 4 (`lk_v2_ind_declare_ind_ctors`)** of `SimpleInductV2`:

1. **Pure Layer-1 Environment & `lkExprInferImplicitN` Lemmas**:
   - `v2Obs_trExprS_inferImplicit`, `v2Obs_lkenv_setConst_quotInit`,
     `v2Obs_lkenv_setConst_ne_s4`, `v2Obs_lkenv_setConst_self_s4`.
2. **Value-Preserving Decl-Ctor Specs & Shared `lk_v2_ind_add_const` Stepper**:
   - `v2ObsInductValFinishSpec`, `v2ObsCtorValSetUnsafeSpec`, `v2ObsRecValFinishSpec`,
     `v2Obs_addConst_step`.
3. **Constructive Stage-4 Walk (`v2Obs_stage4_declare_ind_ctors`) — ZERO `hSpecTriv`**:
   - Constructively walks compiled `v2IndDeclareIndCtorsSpec` (`v2IndBuildCnListLoop`,
     `v2IndDeclIndTail` inserting `.inductInfo iv`, `v2IndDeclareCtorsLoop` +
     `v2IndCtorArityLoop` + `v2IndDeclOneCtor` inserting every `.ctorInfo cv`), tracking
     `V2IndObsEnvTableAligned` across every `lk_v2_ind_add_const`, and conjoins with caller
     `Q3` via `v2ObsEnvConj Γc`, directly matching `UnivV2SimpleIndExtractTop.v2IndStagesObs.4`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsStage4: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgImplicit
open Env.Spec Env.ProofsEnv Env.ProofsDeclCtors
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundRec UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeDeclInd UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeCheckRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos UnivV2IndObsStage3Walk
open UnivV2IndObsStage3TeleBase UnivV2IndObsStage3Tele UnivV2IndObsStage3Main

/-! ## 1. Pure Layer-1 Environment & `lkExprInferImplicitN` Lemmas -/

public section

/-- `TrExprS` is completely invariant under `lkExprInferImplicitN` (which modifies only
`LkBinderInfo` annotations on leading `.forallE` binders). -/
theorem v2Obs_trExprS_inferImplicit {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {n : Nat} {s : Bool} {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' →
      TrExprS env lkenv lps Δ (lkExprInferImplicitN e n s) e'
  | 0, _, _, e, _, h => by cases e <;> exact h
  | n + 1, s, _, .forallE _ _ _ _, _, .forallE hd hb => by
    unfold lkExprInferImplicitN
    exact .forallE hd (v2Obs_trExprS_inferImplicit (n := n) (s := s) hb)
  | _ + 1, _, _, .bvar _, _, h => h
  | _ + 1, _, _, .fvar _, _, h => h
  | _ + 1, _, _, .mvar _, _, h => h
  | _ + 1, _, _, .sort _, _, h => h
  | _ + 1, _, _, .const _ _, _, h => h
  | _ + 1, _, _, .app _ _, _, h => h
  | _ + 1, _, _, .lam _ _ _ _, _, h => h
  | _ + 1, _, _, .letE _ _ _ _ _, _, h => h
  | _ + 1, _, _, .lit _, _, h => h
  | _ + 1, _, _, .mdata _ _, _, h => h
  | _ + 1, _, _, .proj _ _ _, _, h => h

/-- `LkEnv.setConst` preserves `quotInit` identically. -/
theorem v2Obs_lkenv_setConst_quotInit (lkenv : LkEnv) (ci : LkConstInfo) :
    (lkenv.setConst ci).quotInit = lkenv.quotInit := rfl

/-- `LkEnv.setConst` preserves `find?` at every distinct name `nm ≠ ci.name`. -/
theorem v2Obs_lkenv_setConst_ne_s4 {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst
  simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]
  congr 1
  generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hpeq : p.1 = ci.name := eq_of_beq hp
      have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']
      exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

/-- `LkEnv.setConst` returns `some ci` at `ci.name`. -/
theorem v2Obs_lkenv_setConst_self_s4 {lkenv : LkEnv} {ci : LkConstInfo} :
    (lkenv.setConst ci).find? ci.name = some ci := by
  unfold LkEnv.find? LkEnv.setConst; simp

/-- Value-preserving `lk_induct_val_finish` spec tracking `iv'.toConstantVal = iv.toConstantVal`.
-/
@[expose] def v2ObsInductValFinishSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, o, nnP, _flags, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nn : Nat) (iv : LkInductiveVal)
      (F : Mem 64 → Prop),
      (o = 0#64 ∨ (LkInductiveVal.Realizes H LkPersistMap.empty iv o ∧
        ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32)) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) (rcAdd1 R nnP)) ∧
      LkExtFramed ext F ∧ LiveNatIn H nnP nn ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ iv' : LkInductiveVal,
          iv'.toConstantVal = iv.toConstantVal ∧
          LkInductiveVal.Realizes H' LkPersistMap.empty iv' r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- Value-preserving `lk_ctor_val_set_unsafe` spec tracking `cv'.toConstantVal = cv.toConstantVal`.
-/
@[expose] def v2ObsCtorValSetUnsafeSpec : Spec [i64, i32] [i64] :=
  fun (o, _isu, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstructorVal)
      (F : Mem 64 → Prop),
      (o = 0#64 ∨ (LkConstructorVal.Realizes H LkPersistMap.empty cv o ∧
        ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32)) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) R) ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr o) R) →
        (o ≠ 0#64 → ∃ cv' : LkConstructorVal,
          cv'.toConstantVal = cv.toConstantVal ∧
          LkConstructorVal.Realizes H' LkPersistMap.empty cv' o) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (o, ()) m'

/-- Value-preserving `lk_rec_val_finish` spec tracking exact `toConstantVal`, `rules`, and `k`
(`flags &&& 1#32 ≠ 0#32`). -/
@[expose] def v2ObsRecValFinishSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, o, nminP, rulesP, flags, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmin : Nat) (rv : LkRecursorVal)
      (rulesV : List LkRecursorRule) (F : Mem 64 → Prop),
      (o = 0#64 ∨ (LkRecursorVal.Realizes H LkPersistMap.empty rv o ∧
        rv.numParams + rv.numMotives + nmin + rv.numIndices < 2 ^ 64 ∧
        ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32)) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) (rcAdd1 (rcAdd1 R nminP) rulesP)) ∧
      LkExtFramed ext F ∧ LiveNatIn H nminP nmin ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
        rulesV rulesP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rv' : LkRecursorVal,
          rv'.toConstantVal = rv.toConstantVal ∧
          rv'.rules = rulesV ∧
          rv'.k = ((flags &&& 1#32) ≠ 0#32) ∧
          LkRecursorVal.Realizes H' LkPersistMap.empty rv' r ∧
          rv'.numParams + rv'.numMotives + rv'.numMinors + rv'.numIndices < 2 ^ 64) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- Pure-`Prop` Stage-4 declared-environment semantic state (`lkenv4` extends `lkenv` with
`.inductInfo iv` and every `.ctorInfo cv`, preserving `quotInit` and all prior constants). -/
@[expose] def V2IndObsSt4Sem (env : Spec.VEnv) (lkenv lkenv4 : LkEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (vCtors : List VInductCtor) (isKB hasLEB : Bool) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB ∧
  lkenv4.quotInit = lkenv.quotInit ∧
  (∀ nm ci, lkenv.find? nm = some ci → lkenv4.find? nm = some ci) ∧
  (∀ nm ci, lkenv4.find? nm = some ci →
    lkenv.find? nm = some ci ∨
    (nm = lkIt.name ∧ ∃ iv, ci = .inductInfo iv) ∨
    (∃ (cidx : Nat) (lkC : LkConstructor),
      lkIt.ctors[cidx]? = some lkC ∧ nm = lkC.name ∧ ∃ cv, ci = .ctorInfo cv)) ∧
  lkenv4.find? (vNameToLkName vIt.name.mkRec) = none ∧
  (∃ iv : LkInductiveVal, lkenv4.find? lkIt.name = some (.inductInfo iv) ∧
    iv.toConstantVal.levelParams.Nodup ∧ vd.uvars = iv.toConstantVal.levelParams.length ∧
    TrExprS (vd.addIndTypes env) lkenv4 iv.toConstantVal.levelParams .empty
      iv.toConstantVal.type (vd.indTypeExpr vIt)) ∧
  (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
    lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
    lkNameToVName lkC.name = vC.name ∧
    ∃ cv : LkConstructorVal, lkenv4.find? lkC.name = some (.ctorInfo cv) ∧
      cv.toConstantVal.levelParams.Nodup ∧ vd.uvars = cv.toConstantVal.levelParams.length ∧
      TrExprS (vd.addIndTypes env) lkenv4 cv.toConstantVal.levelParams .empty
        cv.toConstantVal.type (vd.ctorTypeExpr vIt vC))

/-- Pure-`Prop` Stage-4 post-state invariant `V2IndObsSt4` immediately after
`lk_v2_ind_declare_ind_ctors` returns `0#32`. -/
@[expose] def V2IndObsSt4 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (_okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m4 : Mem 64) : Prop :=
  ∃ lkenv4 : LkEnv,
    V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB ∧
    ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx' : BitVec 64)
      (lh' ln' ic' nindices lv' rl' rn' elimLvl' nAdd4 : BitVec 64)
      (isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32)
      (par' ta' seen' added4 idx0 min0 : List (BitVec 64))
      (H4 : LkHeapMap) (ext4 : AllocMap) (envData4 : LkDecodeEnvData) (td4 : LkDecodeTcStateData)
      (lctxN' : List (BitVec 64)) (pfxNm : LkName) (uRes : LkLevel) (rest : Bag)
      (F : Mem 64 → Prop),
      let Rown := bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
      let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
      let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 nAdd4 0#64 idx0 min0 added4 seen' F
      st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nparams.toNat = params.length ∧
      nctors.toNat = lkIt.ctors.length ∧ lkIt.ctors.length ≤ 64 ∧
      nindices.toNat = indices.length ∧ nindices.toNat ≤ 16 ∧
      nAdd4.toNat ≤ 1 + lkIt.ctors.length ∧
      par'.length = 16 ∧ ta'.length = 32 ∧ seen'.length = 64 ∧ added4.length = 68 ∧
      idx0.length = 16 ∧ min0.length = 64 ∧
      ngIdx'.toNat + 2700000 ≤ 0xFFFFFFFF ∧
      (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      LiveLpsIn H4 lparams lps ∧ HeapReach H4 (rcSupp Rkeep) lparams ∧
      LiveNameIn H4 indName lkIt.name ∧ HeapReach H4 (rcSupp Rkeep) indName ∧
      LiveExprIn H4 origTy lkIt.type ∧ HeapReach H4 (rcSupp Rkeep) origTy ∧
      LkListRealizes H4 LkPersistMap.empty (LkConstructor.Realizes H4 LkPersistMap.empty)
        lkIt.ctors ctors ∧ HeapReach H4 (rcSupp Rkeep) ctors ∧
      LiveNameIn H4 ngPfx pfxNm ∧
      rn' ≠ 0#64 ∧ LiveNameIn H4 rn' (LkName.str lkIt.name "rec".toUTF8.toList) ∧
      lv' ≠ 0#64 ∧ LiveLevelsIn H4 lv' (lps.map LkLevel.param) ∧
      rl' ≠ 0#64 ∧ LiveLevelIn H4 rl' uRes ∧ HeapReach H4 (rcSupp Rkeep) rl' ∧
      ic' ≠ 0#64 ∧ LiveExprIn H4 ic' (.const lkIt.name (lps.map LkLevel.param)) ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length),
        ∃ fid, LiveExprIn H4 (par'[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H4 lctxN' fid) ∧
      V2IndObsParLctxOk env lkenv lps params H4 lctxN' par' ∧
      v2ObsLctxFreshAt pfxNm ngIdx' H4 lctxN' ∧ v2ObsLctxNoDup H4 lctxN' ∧
      v2ObsIsPiSort lkIt.type = true ∧
      elimLvl' ≠ 0#64 ∧
      ((hasLEB = false ∧ elimLvl' = 1#64 ∧ LiveLevelIn H4 elimLvl' .zero) ∨
        (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H4 elimLvl' (.param uNm))) ∧
      ((isRec' ≠ 0#32) ↔ isRecB = true) ∧
      ((isImp' ≠ 0#32) ↔ isImpredB = true) ∧
      ((isK' ≠ 0#32) ↔ isKB = true) ∧
      ((hasPrj' ≠ 0#32) ↔ hasProjsB = true) ∧
      ((hasEta' ≠ 0#32) ↔ hasEtaB = true) ∧
      ((hasLE' ≠ 0#32) ↔ hasLEB = true) ∧
      ((isNz ≠ 0#32) ↔ isNotZeroB = true) ∧
      isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H4 ext4 envData4 td4 lctxN' Rown
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
             cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
             cell (t := i32) (st + 160#64) isRec' ⋆ F36))) m4 ∧
      V2IndObsEnvTableAligned m4 envData4 lkenv4 ∧
      V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

/-- Pure-`Prop` Stage-4 callee bundle for `lk_v2_ind_declare_ind_ctors` (ZERO `hSpecTriv`!). -/
@[expose] def V2IndObsStage4Callees (rt pool : BitVec 64) (Γc : Env) : Prop :=
  v2ObsEnvPostMono Γc ∧ v2ObsEnvAll Γc ∧
  Γc.Has "lk_v2_ind_declare_ind_ctors" (v2IndDeclareIndCtorsSpec Γc) ∧
  Γc.Has "lk_v2_ind_add_const" (v2IndAddConstSpec Γc) ∧
  Γc.Has "lk_inc" lkIncSpec ∧
  Γc.Has "lk_dec" lkDecExtCoreSpec ∧
  Γc.Has "lk_is_scalar" lkIsScalarSpec ∧
  Γc.Has "lk_obj_tag" lkObjTagSpec ∧
  Γc.Has "lk_ctor_get" lkCtorGetSpec ∧
  Γc.Has "lk_ctor_decl_name" (lkFieldGetSpec 0) ∧
  Γc.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) ∧
  Γc.Has "lk_list_nil" lkListNilSpec ∧
  Γc.Has "lk_list_cons" (v2ListConsSpec (fun H p nm => LiveNameIn H p nm)) ∧
  Γc.Has "lk_box" lkBoxSpec ∧
  Γc.Has "lk_cval_mk" v2CvalMkSpec ∧
  Γc.Has "lk_induct_val_mk" v2InductValMkSpec ∧
  Γc.Has "lk_induct_val_finish" v2ObsInductValFinishSpec ∧
  Γc.Has "lk_cinfo_mk_induct"
    (v2CinfoMkSpec (fun H v p => LkInductiveVal.Realizes H LkPersistMap.empty v p)
      LkConstInfo.inductInfo) ∧
  Γc.Has "lk_ctor_val_mk" v2CtorValMkSpec ∧
  Γc.Has "lk_ctor_val_set_unsafe" v2ObsCtorValSetUnsafeSpec ∧
  Γc.Has "lk_cinfo_mk_ctor"
    (v2CinfoMkSpec (fun H v p => LkConstructorVal.Realizes H LkPersistMap.empty v p)
      LkConstInfo.ctorInfo) ∧
  -- Generic table-aligned `lk_env_add_const` for any `lkenvC` and `ci`:
  (∀ {envRaw ciPtr H ext R ci envData lkenvC F m},
    rt ≠ 0#64 → sfSafeEnvInv (H, ext) envRaw envData → v2EnvRecArityOk (H, ext) envData →
    (∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) →
    LiveCInfoIn H ciPtr ci → HeapReach H (rcSupp R) ciPtr →
    v2HeapInv H (bagAdd envData.bag R) →
    v2EnvExtSplit ext envRaw envData F →
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m →
    V2IndObsEnvTableAligned m envData lkenvC →
    v2Call1 Γc "lk_env_add_const" [i64, i64, i64, i64] i32 (rt, pool, envRaw, ciPtr, ())
      (fun arc m' => ∃ H' ext' envData',
        H ⊆_heap H' ∧
        (∀ q c, (∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) ∧
        (∀ q c, ext' q = some c →
          (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) ∧
        sfSafeEnvInv (H', ext') envRaw envData' ∧ v2EnvRecArityOk (H', ext') envData' ∧
        v2HeapInv H' (bagAdd envData'.bag R) ∧
        LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' ∧
        (arc = 0#32 → V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci))) m)

/-- Constructive `lk_v2_ind_add_const` stepper preserving `v2IndTcPre` and advancing
`V2IndObsEnvTableAligned` from `lkenvC` to `lkenvC.setConst ci`! -/
theorem v2Obs_addConst_step {Γc : Env} {st rt pool envRaw stRaw lh ln nAdd ciPtr nmPtr : BitVec 64}
    {te : BitVec 32} {added : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {Rown : Bag} {ci : LkConstInfo} {lkenvC : LkEnv} {F : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → Mem 64 → Prop}
    (hCal : V2IndObsStage4Callees rt pool Γc)
    (hAddedL : added.length = 68) (hAddLt : nAdd.toNat < 68)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hCi : LiveCInfoIn H ciPtr ci) (hCiNe : ciPtr ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ciPtr) Rown)
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenvC)
    (hErr : ∀ rc H' ext' envData' m', rc ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' envData' td lctxN
        (bagAdd (v2BagOfOptPtr ciPtr) Rown)
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          F) m' →
      k rc m')
    (hOk : ∀ H' ext' envData' m',
      H ⊆_heap H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' envData' td lctxN
        (bagAdd (v2BagOfOptPtr ciPtr) Rown)
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
          array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F) m' →
      V2IndObsEnvTableAligned m' envData' (lkenvC.setConst ci) →
      k 0#32 m') :
    v2Call1 Γc "lk_v2_ind_add_const" [i64, i64, i64] i32 (st, ciPtr, nmPtr, ()) k m := by
  rcases hCal with ⟨_, _, _, hAddSpec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAddAl⟩
  refine v2Obs_call1_of_has hAddSpec ?_
  dsimp only [v2IndAddConstSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨nAdd, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩
  dsimp only
  have hUlt : nAdd.ult 68#64 = true := by simp [BitVec.ult, hAddLt]
  rw [ite_eq_right (by simp [hUlt])]
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
    ⟨pool, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0,
    ⟨envRaw, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩⟩⟩
  dsimp only
  let RnonEnv := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown))
  have hInvS : v2HeapInv H (bagAdd envData.bag RnonEnv) := by
    have hEq : bagAdd envData.bag RnonEnv = bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown))) := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hCiR : HeapReach H (rcSupp RnonEnv) ciPtr := TwoZoneReach.root (by
    simp only [RnonEnv, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCiNe]
    simp only [bagSingle, ↓reduceIte]; omega)
  let Fadd := td.mem (H, ext) stRaw rt pool envRaw ⋆
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F)
  have hSpAdd : v2EnvExtSplit ext envRaw envData Fadd :=
    v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit (H := H) hPre.2.2.2.2.2.2.2.2.2.1)
      fun _ hq mx hmx => hq mx (by dsimp only [Fadd] at hmx; fperm hmx)
  have hmAdd : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆
    Fadd) m := by
    unfold v2IndTcSliceMem at hm0; dsimp only [Fadd]; fperm hm0
  refine v2Call1_mono (hAddAl hPre.1 hPre.2.2.2.1 hPre.2.2.2.2.2.1 hRecAr hCi hCiR hInvS hSpAdd
    hmAdd hAl)
    fun arc m1 ⟨H1, ext1, envData1, hSub, hExtKeep, hExtNew, hEnv1, hAr1, hInv1, _, hm1, hAl1Of⟩ =>
      ?_
  have hInv1' : v2HeapInv H1 (bagAdd td.bag (bagAdd envData1.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown)))) := by
    have hEq : bagAdd envData1.bag RnonEnv = bagAdd td.bag (bagAdd envData1.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ciPtr) Rown))) := by
      funext q; simp only [RnonEnv, bagAdd]; omega
    exact hEq ▸ hInv1
  have hTc1 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
    (lkDecodePreservesOn_of_heapLeOn (hSub.anti fun _ _ => trivial) fun _ _ _ h => h)
  have hLctx1 : LiveLctxChainMemSafe H1 lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons hnin hc hEnt hRest =>
      exact liveLctxChainMemSafe_mono_on (S := fun _ => True) (hSub.anti fun _ _ => trivial)
        (fun _ _ _ _ => trivial) trivial (.cons hnin hc hEnt hRest)
  have hSp1 : v2ExtFramedSplit ext1 0#64 stRaw envRaw envData1 td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          F)) := by
    intro q c hq
    rcases hExtNew q c hq with ⟨hes1, rfl⟩ | ⟨hne0, hq0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes1, rfl⟩)))
    · rcases hPre.2.2.2.2.2.2.2.2.2.1 q c hq0 with h | h | h | ⟨h0, rfl⟩ | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd rfl (hne0 h0)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hm1Tc : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext1 envData1 td
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          F)) m1 := by
    have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HB := H1) (extB := ext1)
      (fun q c hmem hq => hExtKeep q c (fun mx hmx => by
        dsimp only [Fadd] at hmx
        exact sep_mem_of_left (by fperm hmx) fun _ => hmem _) hq))
      (by dsimp only [Fadd] at hm1; fperm hm1 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m1)
    unfold v2IndTcSliceMem; fperm h1
  have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext1 envData1 td lctxN
      (bagAdd (v2BagOfOptPtr ciPtr) Rown)
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ F) m1 :=
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv1, hTc1, hAr1, hPre.2.2.2.2.2.2.1, hLctx1, hInv1', hSp1,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
       hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm1Tc⟩
  by_cases h1 : arc = 1#32
  · rw [ite_eq_left h1]; exact hErr 2#32 H1 ext1 envData1 m1 (by decide) hPre1
  · rw [ite_eq_right h1]
    by_cases h0 : arc ≠ 0#32
    · rw [ite_eq_left h0]; exact hErr 15#32 H1 ext1 envData1 m1 (by decide) hPre1
    · rw [ite_eq_right h0]
      have harc0 : arc = 0#32 := Classical.not_not.mp h0
      have hAl1 := hAl1Of harc0
      have hAddrA : st + 1040#64 + nAdd * 8#64 =
          st + 1040#64 + BitVec.ofNat 64 (nAdd.toNat * 8) :=
        congrArg (st + 1040#64 + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : nAdd.toNat * 8 < 2 ^ 64)])
      obtain ⟨Ra, hA1, hA2⟩ :=
        v2Obs_array64_split_idx added (st + 1040#64) nAdd.toNat (by omega) nmPtr
      refine ⟨nAdd, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1Tc; fperm hm1Tc, ?_⟩
      dsimp only
      have hm1A : (cell64 (st + 1040#64 + nAdd * 8#64) (added[nAdd.toNat]'(by omega)) ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
           td.mem (H1, ext1) stRaw rt pool envRaw ⋆ envData1.mem (H1, ext1) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ Ra ⋆ F)) m1 := by
        rw [hAddrA]; unfold v2IndTcSliceMem v2IndTcOuterMem at hm1Tc; rw [hA1] at hm1Tc; fperm hm1Tc
      refine ⟨added[nAdd.toNat]'(by omega), _, hm1A, fun m2 hm2 => ?_⟩
      have hm2' : (cell64 (st + 256#64) nAdd ⋆
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
           td.mem (H1, ext1) stRaw rt pool envRaw ⋆ envData1.mem (H1, ext1) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆
             F)) m2 := by
        rw [hA2]; rw [hAddrA] at hm2; fperm hm2
      refine ⟨nAdd, _, hm2', ⟨nAdd, _, hm2', fun m3 hm3 => ?_⟩⟩
      have hDomAdd : ∀ q mx,
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
              array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F) mx →
          (∀ my, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆
              array64 (st + 1040#64) added ⋆ F) my → q ∈ my) → q ∈ mx := fun q mx hmx hmy =>
        v2Obs_cell64_dom_eq (st + 256#64) nAdd (nAdd + 1#64)
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F)
          mx (by unfold v2IndTcOuterMem at hmx; fperm hmx) fun mA hmA =>
          v2Obs_cell64_dom_eq (st + 1040#64 + BitVec.ofNat 64 (nAdd.toNat * 8))
            (added[nAdd.toNat]'(by omega)) nmPtr
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ Ra ⋆ F)
            mA (by rw [hA2] at hmA; fperm hmA) fun mB hmB =>
            hmy mB (by unfold v2IndTcOuterMem; rw [hA1]; fperm hmB)
      have hSp3 := v2Obs_extSplit_dom_eq hSp1 hDomAdd
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext1 envData1 td lctxN
          (bagAdd (v2BagOfOptPtr ciPtr) Rown)
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
            array64 (st + 1040#64) (added.set nAdd.toNat nmPtr) ⋆ F) m3 :=
        ⟨hPre1.1, hPre1.2.1, hPre1.2.2.1, hEnv1, hTc1, hAr1, hPre1.2.2.2.2.2.2.1, hLctx1, hInv1',
         hSp3, fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
           hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
         by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm3⟩
      have hAl3 : V2IndObsEnvTableAligned m3 envData1 (lkenvC.setConst ci) := by
        have hSw : ∀ (a b c : Bag), bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
          fun a b c => by funext q; simp only [bagAdd]; omega
        exact v2Obs_envTableAligned_of_leOn hEnv1 (fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩)
          (hSw _ _ _ ▸ hInv1') (hSw _ _ _ ▸ hInv1')
          (by unfold v2IndTcSliceMem at hm1Tc; fperm hm1Tc)
          (by have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem at hm3'; fperm hm3')
          hAl1
      exact hOk H1 ext1 envData1 m3 hSub hPre3 hAl3

end

/-! ## 2. Stage-4 Loop Helpers (`CtorArityLoop`, `BuildCnListLoop`, `DeclareCtorsLoop`) -/

private theorem v2Obs_ctorArityLoop_walk {Γc : Env} {rt : BitVec 64} {H : LkHeapMap}
    {m : Mem 64}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hLh : LkLiveHeapInv rt H m) :
    ∀ (e : LkExpr) (p ar : BitVec 64) (onDone : BitVec 64 → Mem 64 → Prop),
      LiveExprIn H p e →
      ar.toNat + v2ForallArity e < 2 ^ 64 →
      onDone (ar + BitVec.ofNat 64 (v2ForallArity e)) m →
      v2IndCtorArityLoop Γc onDone (v2ForallArity e) p ar m := by
  intro e; induction e with
  | forallE un d b bi _ ihb =>
    intro p ar onDone hLive hBd hDone
    have hLive' := hLive
    rcases hLive' with ⟨nmP, domP, bdP, hcPi, _, _, hBdL⟩
    have ⟨_, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh hLive
    have ht7 : tag = 7#32 := hTagIff.mpr ⟨un, d, b, bi, rfl⟩
    have hArS : v2ForallArity (.forallE un d b bi) = v2ForallArity b + 1 := by
      simp [v2ForallArity]; omega
    rw [hArS] at hDone ⊢; unfold v2IndCtorArityLoop
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcPi.2.1]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tag ∧ m' = m) hTag hTagSpec)
      fun t m2 ⟨ht, hm2⟩ => ?_
    cases ht; cases hm2; rw [ht7, ite_eq_right (by decide)]
    refine v2Obs_call1_of_has hGet (hGetBd (by decide) m hLh _ _ ?_)
    have hAr1 : (ar + 1#64) + BitVec.ofNat 64 (v2ForallArity b) =
        ar + BitVec.ofNat 64 (v2ForallArity b + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : ar.toNat + 1 < 2 ^ 64 := by omega
      have h2 : v2ForallArity b < 2 ^ 64 := by omega
      have h3 : v2ForallArity b + 1 < 2 ^ 64 := by omega
      simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
      omega
    exact ihb bdP (ar + 1#64) onDone hBdL (by
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : ar.toNat + 1 < 2 ^ 64)]; omega)
      (hAr1.symm ▸ hDone)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro p ar onDone hLive _ hDone
    have hScF := (v2Obs_liveExpr_ctor_s1 hLive).2.1
    obtain ⟨tag, hTagSpec, hTagIff⟩ := v2Obs_ctor_tag_of_liveExpr hLh hLive
    have htNe : tag ≠ 7#32 := fun h7 => by
      obtain ⟨_, _, _, _, heq⟩ := hTagIff.mp h7; cases heq
    dsimp only [v2ForallArity, v2IndCtorArityLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hScF]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t m' => t = tag ∧ m' = m) hTag hTagSpec)
      fun t m2 ⟨ht, hm2⟩ => ?_
    cases ht; cases hm2
    exact ⟨htNe, by simpa [v2ForallArity] using hDone⟩

private theorem v2Obs_buildCnList_walk {Γc : Env} {st rt pool envRaw stRaw lh ln allP : BitVec 64}
    {te : BitVec 32} {seen : List (BitVec 64)} {H0 : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {Rown : Bag} {lkIt : LkInductiveType} {allNms : List LkName} {F : Mem 64 → Prop}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hCons : Γc.Has "lk_list_cons" (v2ListConsSpec (fun H p nm => LiveNameIn H p nm)))
    (hAllNe : allP ≠ 0#64) (hseenL : seen.length = 64) (hncLe : lkIt.ctors.length ≤ 64)
    (hSeen0 : ∀ k (hk : k < lkIt.ctors.length) (hkl : k < seen.length),
      LiveNameIn H0 (seen[k]'hkl) (lkIt.ctors[k]'hk).name ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) (seen[k]'hkl)) :
    let RkeepE := bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rown)
    ∀ (k : Nat) (ci_idx cnP : BitVec 64) (accNms : List LkName) (H : LkHeapMap) (m : Mem 64)
      (onDone : BitVec 64 → Mem 64 → Prop) (onOom : Mem 64 → Prop),
      ci_idx.toNat ≤ lkIt.ctors.length → ci_idx.toNat ≤ k →
      LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H →
      LiveLpsIn H allP allNms →
      LiveLpsIn H cnP accNms →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnP) Rown))
        (array64 (st + 1584#64) seen ⋆ F) m →
      (∀ m', onOom m') →
      (∀ cnF (nmsF : List LkName) HF mF,
        LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 HF →
        LiveLpsIn HF allP allNms →
        LiveLpsIn HF cnF nmsF →
        v2IndTcPre st rt pool envRaw stRaw lh ln te HF ext envData td lctxN
          (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnF) Rown))
          (array64 (st + 1584#64) seen ⋆ F) mF →
        onDone cnF mF) →
      v2IndBuildCnListLoop Γc st rt allP onDone onOom k ci_idx cnP m := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let RkeepE := bagAdd envData.bag Rkeep
  dsimp only
  intro k; induction k with
  | zero =>
    intro ci_idx cnP accNms H m onDone _ _ hle hLe0 hAllL hCnL hPre _ hDone
    have h0 : ci_idx.toNat = 0 := Nat.eq_zero_of_le_zero hle
    exact ⟨by simp [BitVec.ult, h0], hDone cnP accNms H m hLe0 hAllL hCnL hPre⟩
  | succ k ih =>
    intro ci_idx cnP accNms H m onDone onOom hCiLe hle hLe0 hAllL hCnL hPre hOom hDone
    unfold v2IndBuildCnListLoop
    by_cases hgt : (0#64 : BitVec 64).ult ci_idx = true
    · rw [ite_eq_left hgt]
      have hPos : 0 < ci_idx.toNat := by simpa [BitVec.ult] using hgt
      have hjNat : (ci_idx - 1#64).toNat = ci_idx.toNat - 1 :=
        BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
      have hjLt : (ci_idx - 1#64).toNat < lkIt.ctors.length := by omega
      have hjS : (ci_idx - 1#64).toNat < seen.length := by omega
      have hAddr : st + 1584#64 + (ci_idx - 1#64) * 8#64 =
          st + 1584#64 + BitVec.ofNat 64 ((ci_idx - 1#64).toNat * 8) :=
        congrArg (st + 1584#64 + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_mul])
      obtain ⟨Rs, hS1, _⟩ :=
        v2Obs_array64_split_idx seen (st + 1584#64) (ci_idx - 1#64).toNat hjS 0#64
      refine ⟨seen[(ci_idx - 1#64).toNat]'hjS, _, by
          rw [hAddr]; have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm; rw [hS1] at hm; fperm hm, ?_⟩
      dsimp only
      obtain ⟨hNm0, hNmR0⟩ := hSeen0 (ci_idx - 1#64).toNat hjLt hjS
      have hNmR0E : HeapReach H0 (rcSupp RkeepE) (seen[(ci_idx - 1#64).toNat]'hjS) :=
        heapReach_mono_roots (fun q hq =>
          by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hNmR0
      have hNmH := liveNameIn_mono_on hLe0 (heapClosed_reach H0 _) hNmR0E hNm0
      have hNmNe : seen[(ci_idx - 1#64).toNat]'hjS ≠ 0#64 := v2_pos_liveName_ne_zero hNmH
      have hNmRH : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr allP)
            (bagAdd (v2BagOfOptPtr cnP) Rown)))))) (seen[(ci_idx - 1#64).toNat]'hjS) :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
            (fun _ hq => TwoZoneReach.root hq) _ hNmR0E)
      refine ⟨_, v2_pos_inc_step hInc hNmNe hPre (v2_liveName_liveObj hNmH)
          (Or.inr (Or.inr hNmRH)) fun m1 hLeH1 hPre1 => ?_, fun _ _ h => h⟩
      let H1 := H.incAtN (seen[(ci_idx - 1#64).toNat]'hjS) 1
      have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H1 :=
        LkHeapLeOn.trans hLe0 (hLeH1.anti fun p hp =>
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hCnNe : cnP ≠ 0#64 := (v2_liveLps_liveObj hCnL).1
      let Rcons := bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr allP) Rown)))
      have hInvC : v2HeapInv H1 (rcAdd1 (rcAdd1 Rcons (seen[(ci_idx - 1#64).toNat]'hjS)) cnP) := by
        have hEq : rcAdd1 (rcAdd1 Rcons (seen[(ci_idx - 1#64).toNat]'hjS)) cnP =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr (seen[(ci_idx - 1#64).toNat]'hjS))
                (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnP) Rown))))) := by
          funext q; simp only [Rcons, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hNmNe,
            ite_eq_right hCnNe]; simp only [bagSingle]; split <;> split <;> omega
        exact hEq ▸ hPre1.2.2.2.2.2.2.2.2.1
      have hNm1 := liveNameIn_mono_on hLe01 (heapClosed_reach H0 _) hNmR0E hNm0
      have hAll1 := liveLpsIn_mono_on hLeH1 (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hAllNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hAllL
      have hCn1 := liveLpsIn_mono_on hLeH1 (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCnNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hCnL
      refine v2Obs_call1_of_has hCons ⟨H1, ext, Rcons,
        (lkIt.ctors[(ci_idx - 1#64).toNat]'hjLt).name,
        accNms, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H1 ext envData td
          (array64 (st + 1584#64) seen ⋆ F),
        hInvC, hPre1.2.2.2.2.2.2.2.2.2.2.1, hNm1, hCn1, hPre1.2.2.2.2.2.2.2.2.2.2.2,
        fun node H2 m2 hLe12 hInv2 hNodeL hm2 => ?_⟩
      dsimp only
      have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE)) H0 H2 :=
        LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp =>
          heapReach_mono_roots (fun q hq =>
            by simp only [Rcons, RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hAll2 := liveLpsIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [Rcons, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hAllNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hAll1
      by_cases hn0 : node = 0#64
      · rw [ite_eq_left hn0]
        rw [ite_eq_left hn0] at hInv2
        have hInv2D : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag Rkeep)) allP) := by
          have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag Rkeep)) allP = Rcons := by
            funext q; simp only [Rcons, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hAllNe]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv2
        exact ⟨_, hDec (rt, allP, ()) m2 _ _ (v2HeapInv_dec hPre1.2.2.2.2.2.2.2.2.2.2.1 hInv2D hm2
          fun _ _ m3 _ _ _ _ => hOom m3), fun _ _ h => h⟩
      · rw [ite_eq_right hn0]
        rw [ite_eq_right hn0] at hInv2
        have hInv2' : v2HeapInv H2 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr node) Rown))))) := by
          have hEq : rcAdd1 Rcons node =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr node) Rown)))) := by
            funext q; simp only [Rcons, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hn0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv2
        have hPre2 := v2_cc_tcPre_of_baseStep (restBase := bagAdd (v2BagOfOptPtr allP) Rown)
          hPre1 hLe12 hInv2' hm2
        exact ih (ci_idx - 1#64) node ((lkIt.ctors[(ci_idx - 1#64).toNat]'hjLt).name :: accNms)
          H2 m2 onDone onOom (by omega) (by omega) hLe02 hAll2 (hNodeL hn0) hPre2 hOom hDone
    · rw [ite_eq_right hgt]
      exact hDone cnP accNms H m hLe0 hAllL hCnL hPre

private theorem v2Obs_declOneCtor_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln lparams nparams indName cs c0P tlP cidx cnmP ctyP arity nAdd :
      BitVec 64} {te : BitVec 32} {added : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {Rown : Bag} {lps : List LkName} {lkIt : LkInductiveType} {c0 : LkConstructor}
    {lkenvC : LkEnv} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    {onNext : BitVec 64 → Mem 64 → Prop}
    (hCal : V2IndObsStage4Callees rt pool Γc)
    (hnpLe : nparams.toNat ≤ 16) (hAddedL : added.length = 68) (hAddLt : nAdd.toNat < 68)
    (hcidxLt : cidx.toNat < 64)
    (hArEq : arity.toNat = v2ForallArity c0.type)
    (hArGe : nparams.toNat ≤ v2ForallArity c0.type)
    (hArLe : v2ForallArity c0.type ≤ nparams.toNat + 64)
    (hLps : LiveLpsIn H lparams lps) (hLpsR :
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hCnm : LiveNameIn H cnmP c0.name)
    (hCnmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cnmP)
    (hCty : LiveExprIn H ctyP c0.type)
    (hCtyR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) ctyP)
    (hCsCons : LkTwoZoneCtor H LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hCsR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) cs)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN Rown
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        F) m)
    (hAl : V2IndObsEnvTableAligned m envData lkenvC)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkNext : ∀ (cv' : LkConstructorVal) (H' : LkHeapMap) (ext' : AllocMap)
      (envData' : LkDecodeEnvData) (m' : Mem 64),
      cv'.toConstantVal = ⟨c0.name, lps, c0.type⟩ →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' envData' td lctxN Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
          array64 (st + 1040#64) (added.set nAdd.toNat cnmP) ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          F) m' →
      V2IndObsEnvTableAligned m' envData' (lkenvC.setConst (.ctorInfo cv')) →
      onNext tlP m') :
    v2IndDeclOneCtor Γc st rt cs cidx cnmP ctyP arity Q onNext m := by
  have hCal' := hCal
  rcases hCal' with ⟨_, _, _, _, hInc, hDec, _, _, hGet, _, _, _, _, hBox, hCval, _, _, _,
    hCvMk, hCvUns, hCiCtor, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let Ffull (naV : BitVec 64) (addV : List (BitVec 64)) :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ F
  have hCnmNe : cnmP ≠ 0#64 := v2_pos_liveName_ne_zero hCnm
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLps).1
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCty).1
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm
  unfold v2IndDeclOneCtor
  refine ⟨nparams, _, by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩
  dsimp only
  rw [ite_eq_right (by simp [BitVec.ult]; omega)]
  have hCnmRa : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag Rkeep))) cnmP :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCnmR
  refine ⟨_, v2_pos_inc_step hInc hCnmNe hPre (v2_liveName_liveObj hCnm)
      (Or.inr (Or.inr hCnmRa)) fun m1 hLe01 hPre1 => ?_, fun _ _ h => h⟩
  let H1 := H.incAtN cnmP 1
  refine ⟨lparams, _, by
      have hm := hPre1.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm, ?_⟩
  dsimp only
  have hLps1 := liveLpsIn_mono_on hLe01 (heapClosed_reach H _)
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR) hLps
  have hLpsR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cnmP) Rown))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq =>
          by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPre1 (v2_liveLps_liveObj hLps1).2
      (Or.inr (Or.inr hLpsR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
  let H2 := H1.incAtN lparams 1
  have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rkeep))) H H2 :=
    LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
  have hCty2 := liveExprIn_mono_on hLe02 (heapClosed_reach H _)
    (heapReach_mono_roots (fun q hq =>
      by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCtyR) hCty
  have hCtyR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr cnmP) Rown)))))) ctyP :=
    heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq => TwoZoneReach.root hq)
        ctyP (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCtyR))
  refine ⟨_, v2_pos_inc_step hInc hCtyNe hPre2 (liveExprIn_liveObjAtH hCty2)
      (Or.inr (Or.inr hCtyR2)) fun m3 hLe23 hPre3 => ?_, fun _ _ h => h⟩
  let H3 := H2.incAtN ctyP 1
  have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rkeep))) H H3 :=
    LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hq =>
          TwoZoneReach.root hq) p hp))
  have hPre3' : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cnmP) (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr ctyP) Rown))) (Ffull nAdd added) m3 := by
    have hBag : bagAdd (v2BagOfOptPtr ctyP) (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr cnmP) Rown)) =
        bagAdd (v2BagOfOptPtr cnmP) (bagAdd (v2BagOfOptPtr lparams)
          (bagAdd (v2BagOfOptPtr ctyP) Rown)) := by funext q; simp only [bagAdd]; omega
    exact hBag ▸ hPre3
  refine ⟨lparams, _, by
      have hm := hPre3'.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Ffull] at hm; fperm hm, ?_⟩
  dsimp only
  refine ⟨_, v2_cc_cval_mk_step hCval hCnmNe hLpsNe hCtyNe hPre3'
      (liveNameIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCnmR) hCnm)
      (liveLpsIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hLpsR) hLps)
      (liveExprIn_mono_on hLe03 (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq =>
          by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hCtyR) hCty)
      fun ccval H4 m4 hLe34 hccval hPre4 => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcv0 : ccval = 0#64
  · rw [ite_eq_left hcv0]; exact hErrQ 15#32 m4 (by decide)
  · rw [ite_eq_right hcv0]
    have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rkeep))) H H4 :=
      LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hq =>
            TwoZoneReach.root hq) p hp))
    refine ⟨indName, _, by
        have hm := hPre4.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Ffull] at hm; fperm hm, ?_⟩
    dsimp only
    have hIndNm4 := liveNameIn_mono_on hLe04 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq =>
        by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR)
      hIndNm
    have hIndNmR4 : HeapReach H4 (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ccval) Rown))))) indName :=
      heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq => TwoZoneReach.root hq)
          indName (heapReach_mono_roots (fun q hq =>
            by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR))
    refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPre4 (v2_liveName_liveObj hIndNm4)
        (Or.inr (Or.inr hIndNmR4)) fun m5 hLe45 hPre5 => ?_, fun _ _ h => h⟩
    let H5 := H4.incAtN indName 1
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rkeep))) H H5 :=
      LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hq =>
            TwoZoneReach.root hq) p hp))
    refine ⟨indName, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Ffull] at hm; fperm hm, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bc mx => bc = lkBox cidx ∧ mx = m5) hBox
        ⟨rfl, rfl⟩) fun bc mx ⟨hbc, hmx⟩ => ?_
    cases hbc; cases hmx
    refine ⟨nparams, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Ffull] at hm; fperm hm, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnp mx => bnp = lkBox nparams ∧ mx = m5) hBox
        ⟨rfl, rfl⟩) fun bnp mx ⟨hbnp, hmx⟩ => ?_
    cases hbnp; cases hmx
    refine ⟨nparams, _, by
        have hm := hPre5.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Ffull] at hm; fperm hm, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun bnf mx => bnf = lkBox (arity - nparams) ∧ mx = m5) hBox ⟨rfl, rfl⟩)
      fun bnf mx ⟨hbnf, hmx⟩ => ?_
    cases hbnf; cases hmx
    let Rbase := bagAdd td.bag (bagAdd envData.bag Rkeep)
    have hInvCv : v2HeapInv H5 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rbase ccval) indName)
        (lkBox cidx)) (lkBox nparams)) (lkBox (arity - nparams))) := by
      have h1 := v2_di_add_box_scalar (arity - nparams)
        (v2_di_add_box_scalar nparams (v2_di_add_box_scalar cidx hPre5.2.2.2.2.2.2.2.2.1))
      have hEq : rcAdd1 (rcAdd1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd
        (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr ccval) Rown))))) (lkBox cidx))
          (lkBox nparams)) (lkBox (arity - nparams)) =
          rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rbase ccval) indName)
            (lkBox cidx)) (lkBox nparams)) (lkBox (arity - nparams)) := by
        funext q; simp only [Rbase, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hIndNmNe, ite_eq_right hcv0]; simp only [bagSingle]
        split <;> split <;> split <;> split <;> split <;> omega
      exact hEq ▸ h1
    have hCval5 : LkConstantVal.Realizes H5 LkPersistMap.empty ⟨c0.name, lps, c0.type⟩ ccval :=
      v2Obs_cval_realizes_monoOn hLe45 (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcv0]
        simp only [bagSingle, ↓reduceIte]; omega)) (hccval hcv0)
    have hInd5 := liveNameIn_mono_on hLe05 (heapClosed_reach H _)
      (heapReach_mono_roots (fun q hq =>
        by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR)
      hIndNm
    refine v2Obs_call1_of_has hCvMk ⟨H5, ext, Rbase, ⟨c0.name, lps, c0.type⟩, lkIt.name,
      cidx.toNat, nparams.toNat, (arity - nparams).toNat,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext envData td (Ffull nAdd added),
      hInvCv, hPre5.2.2.2.2.2.2.2.2.2.2.1, hCval5, hInd5,
      v2_di_liveNat_lkBox cidx (by omega), v2_di_liveNat_lkBox nparams (by omega),
      v2_di_liveNat_lkBox (arity - nparams) (by
        have hsub : (arity - nparams).toNat = arity.toNat - nparams.toNat :=
          BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
        omega),
      hPre5.2.2.2.2.2.2.2.2.2.2.2, fun cv0 H6 m6 hLe56 hInv6 hCv0 hm6 => ?_⟩
    dsimp only
    have hInv6b : v2HeapInv H6 (bagAdd (v2BagOfOptPtr cv0) Rbase) := by
      by_cases hc0z : cv0 = 0#64
      · subst hc0z; rw [ite_eq_left rfl] at hInv6
        have hEq : Rbase = bagAdd (v2BagOfOptPtr 0#64) Rbase := by
          funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact hEq ▸ hInv6
      · rw [ite_eq_right hc0z] at hInv6
        have hEq : rcAdd1 Rbase cv0 = bagAdd (v2BagOfOptPtr cv0) Rbase := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc0z]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv6
    refine v2Obs_call1_of_has hCvUns ⟨rt, H6, ext, Rbase,
      ⟨⟨c0.name, lps, c0.type⟩, lkIt.name, cidx.toNat, nparams.toNat, (arity - nparams).toNat,
        false⟩,
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext envData td (Ffull nAdd added),
      if hc0z : cv0 = 0#64 then Or.inl hc0z else Or.inr (hCv0 hc0z),
      hInv6b, hPre5.2.2.2.2.2.2.2.2.2.2.1, hm6, fun H7 m7 hLe67 hInv7 hCv1 hm7 => ?_⟩
    dsimp only
    by_cases hcv1z : cv0 = 0#64
    · rw [ite_eq_left hcv1z]; exact hErrQ 15#32 m7 (by decide)
    · rw [ite_eq_right hcv1z]
      obtain ⟨cv', hCv'Eq, hCv'Real⟩ := hCv1 hcv1z
      have hInv7r : v2HeapInv H7 (rcAdd1 Rbase cv0) := by
        have hEq : bagAdd (v2BagOfOptPtr cv0) Rbase = rcAdd1 Rbase cv0 := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcv1z]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv7
      refine v2Obs_call1_of_has hCiCtor ⟨H7, ext, Rbase, cv',
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H5 ext envData td (Ffull nAdd added),
        hInv7r, hPre5.2.2.2.2.2.2.2.2.2.2.1, hCv'Real, hm7, fun cci H8 m8 hLe78 hInv8 hCci hm8 =>
          ?_⟩
      dsimp only
      by_cases hcci0 : cci = 0#64
      · rw [ite_eq_left hcci0]; exact hErrQ 15#32 m8 (by decide)
      · rw [ite_eq_right hcci0]
        rw [ite_eq_right hcci0] at hInv8
        have hLe58 : LkHeapLeOn (HeapReach H5 (rcSupp Rbase)) H5 H8 :=
          LkHeapLeOn.trans hLe56 (LkHeapLeOn.trans
            (hLe67.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe56
              (fun _ hq => TwoZoneReach.root hq) p hp)
            (hLe78.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe67
              (fun _ hq => TwoZoneReach.root hq) p
              (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe56
                (fun _ hq => TwoZoneReach.root hq) p hp)))
        have hLe08 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag Rkeep))) H H8 :=
          LkHeapLeOn.trans hLe05 (hLe58.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hInv8' : v2HeapInv H8 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cci) Rown)))) := by
          have hEq : rcAdd1 Rbase cci = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cci) Rown))) := by
            funext q; simp only [Rbase, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hcci0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv8
        have hPre8_raw := v2_cc_tcPre_of_baseStep (restBase := Rown) hPre5 hLe58 hInv8' hm8
        have hF8Eq : Ffull nAdd added =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
              (cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ F)) := by
          funext mx; apply propext; dsimp only [Ffull]; constructor <;> intro h <;> fperm h
        have hPre8 := hF8Eq ▸ hPre8_raw
        have hAl8 := v2Obs_al_of_tcPre hPre hPre8 (hLe08.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
        refine v2Obs_addConst_step hCal hAddedL hAddLt (fun _ h => by cases h)
          (hCci hcci0) hcci0 hPre8 hAl8
          (fun rc H9 ext9 envData9 m9 hrc hPre9 =>
            ⟨_, v2_pos_dec_extra_step hDec hcci0 hPre9 fun _ _ m10 _ _ => by
              rw [ite_eq_left hrc]; exact hErrQ rc m10 hrc, fun _ _ h => h⟩)
          fun H9 ext9 envData9 m9 hSub89 hPre9 hAl9 => ?_
        have hF9Eq : (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
              array64 (st + 1040#64) (added.set nAdd.toNat cnmP) ⋆
              (cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ F)) =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (nAdd + 1#64) ⋆
              array64 (st + 1040#64) (added.set nAdd.toNat cnmP) ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ F) := by
          funext mx; apply propext; constructor <;> intro h <;> fperm h
        refine ⟨_, v2_pos_dec_extra_step hDec hcci0 (hF9Eq ▸ hPre9) fun _ H10 m10 hLe910 hPre10 =>
          ?_,
          fun _ _ h => h⟩
        rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
        have hLe010 : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H10 :=
          LkHeapLeOn.trans
            (hLe08.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            (LkHeapLeOn.trans (hSub89.anti fun _ _ => trivial)
              (hLe910.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H8 _) (hSub89.anti fun _ _ => trivial)
                  (fun _ hq => TwoZoneReach.root hq) p
                  (heapReach_mono_leOn_sub (heapClosed_reach H _)
                    (hLe08.anti fun p' hp' => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
                    (fun _ hq => TwoZoneReach.root hq) p hp))))
        have hAl10 := v2Obs_al_of_tcPre hPre9 hPre10 (hLe910.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl9
        have hLh10 : LkLiveHeapInv rt H10 m10 :=
          lkTwoZoneExt_to_liveHeapInv (by have hm := hPre10.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
            (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext9 ⋆ _) m10)
            hPre10.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hCs10 := lkTwoZoneCtor_monoOn hLe010.to_lkHeapMonoOn hCsR hCsCons
        have ⟨_, _, _, hGetTl10⟩ := v2_ctor_obj_cell64 (rt := rt) hCs10 (k := 1) (by simp) (by simp)
        exact v2Obs_call1_of_has hGet (hGetTl10 (by decide) m10 hLh10 _ _
          (hOkNext cv' H10 ext9 envData9 m10 hCv'Eq hLe010 hPre10 hAl10))
where
  v2Obs_cval_realizes_monoOn {H H' : LkHeapMap} {S : BitVec 64 → Prop} {cv : LkConstantVal}
      {p : BitVec 64} (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
      (h : LkConstantVal.Realizes H LkPersistMap.empty cv p) :
      LkConstantVal.Realizes H' LkPersistMap.empty cv p := by
    rcases h with ⟨np, lp, tp, hc, hn, hl, ht⟩
    have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
    have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
    have ⟨h3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 2) (by simp) (by simp)
    exact ⟨np, lp, tp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc,
      liveNameIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hp h1) hn,
      liveLpsIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hp h2) hl,
      liveExprIn_mono_on hle (heapClosed_reach H _) (TwoZoneReach.step hp h3) ht⟩

/-! ## 3. Master Stage-4 Extraction (`v2Obs_stage4_declare_ind_ctors`) -/

private theorem v2Obs_declCtorsLoop_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv : LkEnv} {st rt pool envRaw stRaw lh ln lparams nparams indName :
      BitVec 64} {te : BitVec 32} {H0 : LkHeapMap} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {Rown : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hCal : V2IndObsStage4Callees rt pool Γc)
    (hSem3 : V2IndObsSt3Sem env lkenv lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hnpLe : nparams.toNat ≤ 16) (hParLen : nparams.toNat = params.length)
    (hncLe : lkIt.ctors.length ≤ 64)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) lparams)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) Rown)) indName)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m') :
    let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∀ (csRem : List LkConstructor) (csP cidx nAdd : BitVec 64) (added : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (envData : LkDecodeEnvData) (lkenvC : LkEnv)
      (m : Mem 64),
      cidx.toNat + csRem.length = lkIt.ctors.length →
      lkIt.ctors.drop cidx.toNat = csRem →
      added.length = 68 → nAdd.toNat = 1 + cidx.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) csRem csP →
      HeapReach H (rcSupp Rkeep) csP →
      lkenvC.quotInit = lkenv.quotInit →
      (∀ nm ci, lkenv.find? nm = some ci → lkenvC.find? nm = some ci) →
      (∀ nm ci, lkenvC.find? nm = some ci →
        lkenv.find? nm = some ci ∨
        (nm = lkIt.name ∧ ∃ iv, ci = .inductInfo iv) ∨
        (∃ (j : Nat) (lkC : LkConstructor),
          j < cidx.toNat ∧ lkIt.ctors[j]? = some lkC ∧ nm = lkC.name ∧ ∃ cv, ci = .ctorInfo cv)) →
      lkenvC.find? (vNameToLkName vIt.name.mkRec) = none →
      (∃ iv : LkInductiveVal, lkenvC.find? lkIt.name = some (.inductInfo iv) ∧
        iv.toConstantVal.levelParams.Nodup ∧ vd.uvars = iv.toConstantVal.levelParams.length ∧
        TrExprS (vd.addIndTypes env) lkenvC iv.toConstantVal.levelParams .empty
          iv.toConstantVal.type (vd.indTypeExpr vIt)) →
      (∀ (j : Nat) (lkC : LkConstructor) (vC : VInductCtor),
        j < cidx.toNat → lkIt.ctors[j]? = some lkC → vIt.ctors[j]? = some vC →
        lkNameToVName lkC.name = vC.name ∧
        ∃ cv : LkConstructorVal, lkenvC.find? lkC.name = some (.ctorInfo cv) ∧
          cv.toConstantVal.levelParams.Nodup ∧ vd.uvars = cv.toConstantVal.levelParams.length ∧
          TrExprS (vd.addIndTypes env) lkenvC cv.toConstantVal.levelParams .empty
            cv.toConstantVal.type (vd.ctorTypeExpr vIt vC)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          F) m →
      V2IndObsEnvTableAligned m envData lkenvC →
      (∀ (lkenv4 : LkEnv) (nAdd4 : BitVec 64) (added4 : List (BitVec 64)) (H4 : LkHeapMap)
        (ext4 : AllocMap) (envData4 : LkDecodeEnvData) (m4 : Mem 64),
        V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
        added4.length = 68 → nAdd4.toNat ≤ 1 + lkIt.ctors.length →
        LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H4 →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H4 ext4 envData4 td lctxN Rown
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd4 ⋆ array64 (st + 1040#64) added4 ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
            cell64 (st + 64#64) indName ⋆ F) m4 →
        V2IndObsEnvTableAligned m4 envData4 lkenv4 →
        Q (0#32, ()) m4) →
      v2IndDeclareCtorsLoop Γc st rt Q csRem.length csP cidx m := by
  have hCal' := hCal
  rcases hCal' with ⟨_, _, _, _, _, _, hIsSc, hTag, hGet, hCtorNm, hCtorTy, _, _, _, _, _, _, _, _,
    _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh) Rown
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl :=
    { uvars := lps.length, params := params, types := [vIt], level := resLvl
    , largeElim := hasLEB, isK := isKB }
  have hNd := hSem3.1
  have hCtorNd := hSem3.2.2.2.1
  have hCtorsFr := hSem3.2.2.2.2.1
  have hCtorTr := hSem3.2.2.2.2.2.2.2
  dsimp only
  intro csRem; induction csRem with
  | nil =>
    intro csP cidx nAdd added H ext envData lkenvC m hSum _ hAddL hnAdd hLe0 hCsL _
      hQi hOld hDom hRecAbs hIv hPrev hPre hAl hDone
    have h1 : csP = 1#64 := hCsL; subst h1
    have hcEq : cidx.toNat = lkIt.ctors.length := by simp at hSum; omega
    dsimp only [List.length, v2IndDeclareCtorsLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 1#32 ∧ m' = m) hIsSc
      (by dsimp only [lkIsScalarSpec, show isTaggedScalar 1#64 = true by decide, ↓reduceIte]
          exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ => ?_
    cases hsc; cases hm'
    refine ⟨by decide, hDone lkenvC nAdd added H ext envData m
      ⟨hSem3, hQi, hOld, fun nm ci hfind => by
        rcases hDom nm ci hfind with h | h | ⟨j, lkC, _, hget, hnm, hcv⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j, lkC, hget, hnm, hcv⟩),
       hRecAbs, hIv, fun ci lkC vC hlk hv =>
        hPrev ci lkC vC (by have := (List.getElem?_eq_some_iff.mp hlk).1; omega) hlk hv⟩
      hAddL (by omega) hLe0 hPre hAl⟩
  | cons c0 csTl ih =>
    intro csP cidx nAdd added H ext envData lkenvC m hSum hDrop hAddL hnAdd hLe0 hCsL hCsR
      hQi hOld hDom hRecAbs hIv hPrev hPre hAl hDone
    rcases hCsL with ⟨c0P, tlP, hcCons, ⟨cnmP, ctyP, hcCtor, hCnmL, hCtyL⟩, hTlL⟩
    dsimp only [List.length, v2IndDeclareCtorsLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m' => sc = 0#32 ∧ m' = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcCons.2.1]; exact ⟨rfl, rfl⟩)) fun sc m' ⟨hsc, hm'⟩ =>
        ?_
    cases hsc; cases hm'; rw [ite_eq_right (by decide)]
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have ⟨hedC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
    have ⟨hedTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
    have ⟨hedCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k :=
      0) (by simp) (by simp)
    have ⟨hedCty, _, hGetCty, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k :=
      1) (by simp) (by simp)
    have hCnmR : HeapReach H (rcSupp Rkeep) cnmP :=
      TwoZoneReach.step (TwoZoneReach.step hCsR hedC0) hedCnm
    have hCtyR : HeapReach H (rcSupp Rkeep) ctyP :=
      TwoZoneReach.step (TwoZoneReach.step hCsR hedC0) hedCty
    have hTlR : HeapReach H (rcSupp Rkeep) tlP := TwoZoneReach.step hCsR hedTl
    have hcLt : cidx.toNat < lkIt.ctors.length := by simp at hSum; omega
    have hc0Eq : lkIt.ctors[cidx.toNat]'hcLt = c0 := by
      have h1 := List.drop_eq_getElem_cons hcLt; rw [hDrop] at h1; exact (List.cons.inj h1).1.symm
    have hc0Mem : c0 ∈ lkIt.ctors := hc0Eq ▸ List.getElem_mem hcLt
    have hAr0 := hArOk c0 hc0Mem
    refine v2Obs_call1_of_has hGet (hGetC0 (by decide) m hLh _ _ ?_)
    refine v2Obs_call1_of_has hCtorNm (hGetCnm m hLh _ _ ?_)
    refine v2Obs_call1_of_has hCtorTy (hGetCty m hLh _ _ ?_)
    refine ⟨v2ForallArity c0.type, v2Obs_ctorArityLoop_walk hIsSc hTag hGet hLh c0.type ctyP 0#64 _
      hCtyL (by simp; omega) ?_⟩
    have hArBv : (0#64 + BitVec.ofNat 64 (v2ForallArity c0.type)).toNat =
      v2ForallArity c0.type := by
      simp [Nat.mod_eq_of_lt (by omega : v2ForallArity c0.type < 2 ^ 64)]
    refine v2Obs_declOneCtor_step hCal hnpLe hAddL (by omega) (by omega) hArBv hAr0.1 hAr0.2
      (liveLpsIn_mono_on hLe0 (heapClosed_reach H0 _) hLpsR0 hLps0)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
        lparams hLpsR0)
      (liveNameIn_mono_on hLe0 (heapClosed_reach H0 _) hIndNmR0 hIndNm0)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq)
        indName hIndNmR0)
      hCnmL hCnmR hCtyL hCtyR hcCons hCsR hPre hAl hErrQ
      fun cv' H' ext' envData' m' hCv'Eq hLe' hPre' hAl' => ?_
    have hLe0' : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H' :=
      LkHeapLeOn.trans hLe0 (hLe'.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq =>
          TwoZoneReach.root hq) p hp)
    have hc1 : (cidx + 1#64).toNat = cidx.toNat + 1 := by
      rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : cidx.toNat + 1 < 2 ^ 64)]
    have hDrop' : lkIt.ctors.drop (cidx + 1#64).toNat = csTl := by
      rw [hc1]; have h1 :=
        List.drop_eq_getElem_cons hcLt; rw [hDrop] at h1; exact (List.cons.inj h1).2.symm
    have hFr0 := hCtorsFr c0 hc0Mem
    have hc0Cname : (LkConstInfo.ctorInfo cv').name = c0.name := by
      simp [LkConstInfo.name, LkConstInfo.toConstantVal, hCv'Eq]
    have hLkMono : ∀ nm ci, lkenvC.find? nm = some ci →
        (lkenvC.setConst (.ctorInfo cv')).find? nm = some ci := fun nm ci hfind => by
      have hne : nm ≠ (LkConstInfo.ctorInfo cv').name := by
        rw [hc0Cname]; intro heq; subst heq
        rcases hDom c0.name ci hfind with h0 | ⟨h1, _⟩ | ⟨j, lkC, hjLt, hget, hnm, _⟩
        · rw [hFr0.1] at h0; cases h0
        · exact hFr0.2.1 h1
        · have hjL : j < lkIt.ctors.length := (List.getElem?_eq_some_iff.mp hget).1
          have hEqJ : lkIt.ctors[j]'hjL = lkC := by
            rw [List.getElem?_eq_getElem hjL] at hget; exact Option.some.inj hget
          have hNeN := (List.pairwise_iff_getElem.mp hCtorNd) j cidx.toNat (by simp; omega)
            (by simp; omega) hjLt
          simp only [List.getElem_map, hEqJ, hc0Eq] at hNeN
          exact hNeN hnm.symm
      rw [v2Obs_lkenv_setConst_ne_s4 hne]; exact hfind
    have hRecNe : vNameToLkName vIt.name.mkRec ≠ (LkConstInfo.ctorInfo cv').name := by
      rw [hc0Cname]; intro heq; apply hFr0.2.2
      rw [← heq, lkNameToVName_vNameToLkName]
    exact ih tlP (cidx + 1#64) (nAdd + 1#64) (added.set nAdd.toNat cnmP) H' ext' envData'
      (lkenvC.setConst (.ctorInfo cv')) m' (by simp at hSum ⊢; omega) hDrop'
      (by simp [hAddL]) (by rw [BitVec.toNat_add, hc1]; simp [Nat.mod_eq_of_lt (by omega :
        nAdd.toNat + 1 < 2 ^ 64)]; omega)
      hLe0'
      (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLe' (heapClosed_reach H _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe' (heapClosed_reach H _) hq) hTlR hTlL)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe' (fun _ hq =>
        TwoZoneReach.root hq) tlP hTlR)
      (by rw [v2Obs_lkenv_setConst_quotInit]; exact hQi)
      (fun nm ci hf => hLkMono nm ci (hOld nm ci hf))
      (fun nm ci hf => by
        by_cases hEq : nm = (LkConstInfo.ctorInfo cv').name
        · rw [hEq, v2Obs_lkenv_setConst_self_s4] at hf; injection hf with hci; subst hci
          exact Or.inr (Or.inr ⟨cidx.toNat, c0, by omega,
            by rw [List.getElem?_eq_getElem hcLt, hc0Eq], by rw [hEq, hc0Cname], cv', rfl⟩)
        · rw [v2Obs_lkenv_setConst_ne_s4 hEq] at hf
          rcases hDom nm ci hf with h | h | ⟨j, lkC, hj, hget, hnm, hcv⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨j, lkC, by omega, hget, hnm, hcv⟩))
      (by rw [v2Obs_lkenv_setConst_ne_s4 hRecNe]; exact hRecAbs)
      (by obtain ⟨iv, hiv1, hiv2, hiv3, hiv4⟩ := hIv
          exact ⟨iv, hLkMono _ _ hiv1, hiv2, hiv3,
            trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hLkMono hiv4⟩)
      (fun j lkC vC hj hlk hv => by
        rw [hc1] at hj
        by_cases hjc : j = cidx.toNat
        · subst hjc
          have hlkEq : lkC = c0 := by
            rw [List.getElem?_eq_getElem hcLt, hc0Eq] at hlk; exact (Option.some.inj hlk).symm
          subst lkC
          obtain ⟨hnmV, htr0⟩ := hCtorTr cidx.toNat c0 vC hlk hv
          refine ⟨hnmV, cv', hc0Cname ▸ v2Obs_lkenv_setConst_self_s4,
            by rw [hCv'Eq]; exact hNd, by rw [hCv'Eq], ?_⟩
          · rw [hCv'Eq]
            exact trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩
              (fun nm ci hf => hLkMono nm ci (hOld nm ci hf)) htr0
        · obtain ⟨hnmV, cv0, hcv1, hcv2, hcv3, hcv4⟩ := hPrev j lkC vC (by omega) hlk hv
          exact ⟨hnmV, cv0, hLkMono _ _ hcv1, hcv2, hcv3,
            trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hLkMono hcv4⟩)
      hPre' hAl' hDone

private theorem v2Obs_declIndTail_step {Γc : Env}
    {st rt pool envRaw stRaw lh' ln' lparams nparams indName origTy nindices allP cnList :
      BitVec 64} {tmpErr' isRec' isImp' isK' hasPrj' hasEta' hasLE' : BitVec 32}
    {added0 : List (BitVec 64)} {HC : LkHeapMap} {ext3 : AllocMap}
    {envData3 : LkDecodeEnvData} {td3 : LkDecodeTcStateData} {lctxN' : List (BitVec 64)}
    {Rown : Bag} {lps cnNms : List LkName} {lkIt : LkInductiveType} {lkenv : LkEnv}
    {F : Mem 64 → Prop} {mC : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsStage4Callees rt pool Γc)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hadded0L : added0.length = 68)
    (hall0 : allP ≠ 0#64) (hLpsC : LiveLpsIn HC lparams lps)
    (hLpsRC : HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh') Rown)) lparams)
    (hIndNmC : LiveNameIn HC indName lkIt.name)
    (hIndNmRC : HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh') Rown)) indName)
    (hOrigC : LiveExprIn HC origTy lkIt.type)
    (hOrigRC : HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh') Rown)) origTy)
    (hAllLC : LiveLpsIn HC allP [lkIt.name]) (hCnLC : LiveLpsIn HC cnList cnNms)
    (hPreC : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HC ext3 envData3 td3 lctxN'
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown))
      (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
        cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
        cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
        cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ F) mC)
    (hAlC : V2IndObsEnvTableAligned mC envData3 lkenv)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hOkTail : ∀ (iv' : LkInductiveVal) (HL : LkHeapMap) (extL : AllocMap)
      (envDataL : LkDecodeEnvData) (mL : Mem 64),
      iv'.toConstantVal = ⟨lkIt.name, lps, lkIt.type⟩ →
      LkHeapLeOn (HeapReach HC (rcSupp (bagAdd (v2BagOfOptPtr lh') Rown))) HC HL →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HL extL envDataL td3 lctxN' Rown
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
          array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ F) mL →
      V2IndObsEnvTableAligned mL envDataL (lkenv.setConst (.inductInfo iv')) →
      v2Rd64 (st + 80#64) (fun cs0 m19 => ∃ kc, v2IndDeclareCtorsLoop Γc st rt Q kc cs0 0#64 m19)
        mL) :
    v2IndDeclIndTail Γc st rt allP Q cnList mC := by
  have hCal' := hCal
  rcases hCal' with ⟨_, _, _, _, hInc, hDec, _, _, _, _, _, _, _, hBox, hCval, hIvMk, hIvFin,
    hCiInd, _, _, _, _⟩
  let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
  let RkeepE := bagAdd envData3.bag Rkeep
  let Rall0 := bagAdd td3.bag RkeepE
  let Ffull (na : BitVec 64) (addV : List (BitVec 64)) :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) na ⋆ array64 (st + 1040#64) addV ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
    cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ F
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNmC
  have hLpsNe : lparams ≠ 0#64 := (v2_liveLps_liveObj hLpsC).1
  have hOrigNe : origTy ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hOrigC).1
  have hCnNe : cnList ≠ 0#64 := (v2_liveLps_liveObj hCnLC).1
  unfold v2IndDeclIndTail
  refine ⟨indName, _, by
      have hm := hPreC.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ?_⟩
  dsimp only
  have hIndNmRCa : HeapReach HC (rcSupp (bagAdd td3.bag (bagAdd envData3.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr allP)
        (bagAdd (v2BagOfOptPtr cnList) Rown)))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmRC
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPreC (v2_liveName_liveObj hIndNmC)
      (Or.inr (Or.inr hIndNmRCa)) fun mD hLeCD hPreD => ?_, fun _ _ h => h⟩
  let HD := HC.incAtN indName 1
  refine ⟨lparams, _, by
      have hm := hPreD.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ?_⟩
  dsimp only
  have hLpsD := liveLpsIn_mono_on hLeCD (heapClosed_reach HC _)
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsRC) hLpsC
  have hLpsRD : HeapReach HD (rcSupp (bagAdd td3.bag (bagAdd envData3.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr indName)
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown))))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCD (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLpsRC))
  refine ⟨_, v2_pos_inc_step hInc hLpsNe hPreD (v2_liveLps_liveObj hLpsD).2
      (Or.inr (Or.inr hLpsRD)) fun mE hLeDE hPreE => ?_, fun _ _ h => h⟩
  let HE := HD.incAtN lparams 1
  have hLeCE : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))) HC HE :=
    LkHeapLeOn.trans hLeCD (hLeDE.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCD (fun _ hq =>
        TwoZoneReach.root hq) p hp))
  refine ⟨origTy, _, by
      have hm := hPreE.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ?_⟩
  dsimp only
  have hOrigE := liveExprIn_mono_on hLeCE (heapClosed_reach HC _)
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigRC)
    hOrigC
  have hOrigRE : HeapReach HE (rcSupp (bagAdd td3.bag (bagAdd envData3.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr allP)
          (bagAdd (v2BagOfOptPtr cnList) Rown)))))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCE (fun _ hq => TwoZoneReach.root hq)
        origTy (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hOrigRC))
  refine ⟨_, v2_pos_inc_step hInc hOrigNe hPreE (liveExprIn_liveObjAtH hOrigE)
      (Or.inr (Or.inr hOrigRE)) fun mF hLeEF hPreF => ?_, fun _ _ h => h⟩
  let HF := HE.incAtN origTy 1
  have hLeCF : LkHeapLeOn (HeapReach HC (rcSupp (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))) HC HF :=
    LkHeapLeOn.trans hLeCE (hLeEF.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCE (fun _ hq =>
        TwoZoneReach.root hq) p hp))
  have hPreF' : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HF ext3 envData3 td3 lctxN'
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy)
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))))
      (Ffull 0#64 added0) mF := by
    have hBag : bagAdd (v2BagOfOptPtr origTy) (bagAdd (v2BagOfOptPtr lparams)
        (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr allP)
          (bagAdd (v2BagOfOptPtr cnList) Rown)))) =
        bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr lparams) (bagAdd
          (v2BagOfOptPtr origTy)
          (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown)))) := by
      funext q; simp only [bagAdd]; omega
    exact hBag ▸ hPreF
  refine ⟨indName, _, by
      have hm := hPreF'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm
        hm,
    ⟨lparams, _, by
      have hm := hPreF'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm
        hm,
    ⟨origTy, _, by
      have hm := hPreF'.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm
        hm,
    ?_⟩⟩⟩
  dsimp only
  refine ⟨_, v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hPreF'
      (liveNameIn_mono_on hLeCF (heapClosed_reach HC _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmRC) hIndNmC)
      (liveLpsIn_mono_on hLeCF (heapClosed_reach HC _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLpsRC) hLpsC)
      (liveExprIn_mono_on hLeCF (heapClosed_reach HC _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hOrigRC) hOrigC)
      fun cval HG mG hLeFG hcval hPreG => ?_, fun _ _ h => h⟩
  dsimp only
  by_cases hcv0 : cval = 0#64
  · rw [ite_eq_left hcv0]
    have hPreG' : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HG ext3 envData3 td3 lctxN'
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown))
        (Ffull 0#64 added0) mG := by
      have hBag : bagAdd (v2BagOfOptPtr cval) (bagAdd (v2BagOfOptPtr allP)
          (bagAdd (v2BagOfOptPtr cnList) Rown)) =
          bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown) := by
        funext q; simp only [hcv0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
      exact hBag ▸ hPreG
    refine ⟨_, v2_pos_dec_extra_step hDec hall0 hPreG' fun _ _ mG1 _ hPreG1 => ?_, fun _ _ h => h⟩
    exact ⟨_, v2_pos_dec_extra_step hDec hCnNe hPreG1 fun _ _ mG2 _ _ =>
      hErrQ 15#32 mG2 (by decide),
      fun _ _ h => h⟩
  · rw [ite_eq_right hcv0]
    have hLeCG : LkHeapLeOn (HeapReach HC (rcSupp RkeepE)) HC HG :=
      LkHeapLeOn.trans (hLeCF.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hLeFG.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach HC _) (hLeCF.anti fun p' hp' =>
            heapReach_mono_roots (fun q hq =>
              by simp only [RkeepE, Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hp') (fun _ hq => TwoZoneReach.root hq) p hp))
    have hAllLG := liveLpsIn_mono_on hLeFG (heapClosed_reach HF _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
      simp only [bagSingle, ↓reduceIte]; omega))
      (liveLpsIn_mono_on hLeCF (heapClosed_reach HC _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hall0]
        simp only [bagSingle, ↓reduceIte]; omega)) hAllLC)
    have hCnLG := liveLpsIn_mono_on hLeFG (heapClosed_reach HF _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCnNe]
      simp only [bagSingle, ↓reduceIte]; omega))
      (liveLpsIn_mono_on hLeCF (heapClosed_reach HC _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCnNe]
        simp only [bagSingle, ↓reduceIte]; omega)) hCnLC)
    have hmG := hPreG.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨isRec', _,
      by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ⟨isImp', _,
        by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ⟨isK', _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ⟨hasPrj', _,
        by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ⟨hasEta', _,
        by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ⟨hasLE', _,
        by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ⟨nparams, _,
        by unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG,
      ?_⟩⟩⟩⟩⟩⟩⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bnp mx => bnp = lkBox nparams ∧ mx = mG)
        hBox ⟨rfl, rfl⟩) fun bnp mx ⟨hbnp, hmx⟩ => ?_
    cases hbnp; cases hmx
    refine ⟨nindices, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem at hmG; dsimp only [Ffull] at hmG; fperm hmG, ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun bni mx => bni = lkBox nindices ∧ mx = mG)
        hBox ⟨rfl, rfl⟩) fun bni mx ⟨hbni, hmx⟩ => ?_
    cases hbni; cases hmx
    have hInvIv : v2HeapInv HG (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rall0 cval)
        (lkBox nparams)) (lkBox nindices)) allP) cnList) := by
      have h1 := v2_di_add_box_scalar nindices
        (v2_di_add_box_scalar nparams hPreG.2.2.2.2.2.2.2.2.1)
      have hEq : rcAdd1 (rcAdd1 (bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr cval) (bagAdd (v2BagOfOptPtr allP)
            (bagAdd (v2BagOfOptPtr cnList) Rown)))))) (lkBox nparams)) (lkBox nindices) =
          rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 Rall0 cval) (lkBox nparams)) (lkBox nindices))
            allP) cnList := by
        funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hcv0, ite_eq_right hall0, ite_eq_right hCnNe]; simp only [bagSingle]
        split <;> split <;> split <;> split <;> split <;> omega
      exact hEq ▸ h1
    refine v2Obs_call1_of_has hIvMk ⟨HG, ext3, Rall0, ⟨lkIt.name, lps, lkIt.type⟩,
      nparams.toNat, nindices.toNat, [lkIt.name], cnNms,
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HG ext3 envData3 td3
        (Ffull 0#64 added0),
      hInvIv, hPreG.2.2.2.2.2.2.2.2.2.2.1, hcval hcv0, v2_di_liveNat_lkBox nparams (by omega),
      v2_di_liveNat_lkBox nindices (by omega), hAllLG, hCnLG, hmG,
      fun iv0 HH mH hLeGH hInvH hIv0L hmH => ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun b0 mx => b0 = lkBox 0#64 ∧ mx = mH)
        hBox ⟨rfl, rfl⟩) fun b0 mx ⟨hb0, hmx⟩ => ?_
    cases hb0; cases hmx
    have hInvFin : v2HeapInv HH (bagAdd (v2BagOfOptPtr iv0) (rcAdd1 Rall0 (lkBox 0#64))) := by
      have h1 := v2_di_add_box_scalar 0#64 hInvH
      by_cases h0 : iv0 = 0#64
      · rw [ite_eq_left h0] at h1
        have hEq : rcAdd1 Rall0 (lkBox 0#64) =
          bagAdd (v2BagOfOptPtr iv0) (rcAdd1 Rall0 (lkBox 0#64)) := by
          funext q; simp only [h0, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega
        exact hEq ▸ h1
      · rw [ite_eq_right h0] at h1
        have hEq : rcAdd1 (rcAdd1 Rall0 iv0) (lkBox 0#64) =
            bagAdd (v2BagOfOptPtr iv0) (rcAdd1 Rall0 (lkBox 0#64)) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right h0]
          simp only [bagSingle]; split <;> split <;> omega
        exact hEq ▸ h1
    have hFrH : LkExtFramed ext3
        (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HH ext3 envData3 td3
          (Ffull 0#64 added0)) :=
      fun q c hq mx hmx => hPreG.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HH) (HB := HG))
          (by unfold v2IndTcSliceMem at hmx; fperm hmx)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HH) (HB := HG)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2)
    have hmH' : (LkTwoZoneExtInv rt HH LkPersistMap.empty ext3 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HH ext3 envData3 td3
          (Ffull 0#64 added0)) mH := by
      have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HG) (HB := HH))
        (by unfold v2IndTcSliceMem at hmH; fperm hmH)
      have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HG) (HB := HH)) (by fperm h1)
      unfold v2IndTcSliceMem; fperm h2
    refine v2Obs_call1_of_has hIvFin ⟨HH, ext3, Rall0, 0,
      { toConstantVal := ⟨lkIt.name, lps, lkIt.type⟩, numParams := nparams.toNat,
        numIndices := nindices.toNat, all := [lkIt.name], ctors := cnNms,
        numNested := 0, isRec := false, isUnsafe := false },
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HH ext3 envData3 td3
        (Ffull 0#64 added0),
      by by_cases h0 : iv0 = 0#64; exact Or.inl h0; exact Or.inr (hIv0L h0),
      hInvFin, hFrH, v2_di_liveNat_lkBox 0#64 (by decide), hmH',
      fun iv1 HI mI hLeHI hInvI hIv1L hmI => ?_⟩
    dsimp only
    by_cases hiv1 : iv1 = 0#64
    · rw [ite_eq_left hiv1]; exact hErrQ 15#32 mI (by decide)
    · rw [ite_eq_right hiv1]
      rw [ite_eq_right hiv1] at hInvI
      obtain ⟨iv', hIv'Eq, hIv'L⟩ := hIv1L hiv1
      have hFrI : LkExtFramed ext3
          (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HI ext3 envData3 td3
            (Ffull 0#64 added0)) :=
        fun q c hq mx hmx => hFrH q c hq mx (by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HI) (HB := HH))
            (by unfold v2IndTcSliceMem at hmx; fperm hmx)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HI) (HB := HH)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2)
      have hmI' : (LkTwoZoneExtInv rt HI LkPersistMap.empty ext3 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HI ext3 envData3 td3
            (Ffull 0#64 added0)) mI := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HH) (HB := HI))
          (by unfold v2IndTcSliceMem at hmI; fperm hmI)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HH) (HB := HI)) (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      refine v2Obs_call1_of_has hCiInd ⟨HI, ext3, Rall0, iv',
        v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HI ext3 envData3 td3
          (Ffull 0#64 added0),
        hInvI, hFrI, hIv'L, hmI', fun ici HJ mJ hLeIJ hInvJ hIciL hmJ => ?_⟩
      dsimp only
      by_cases hici0 : ici = 0#64
      · rw [ite_eq_left hici0]; exact hErrQ 15#32 mJ (by decide)
      · rw [ite_eq_right hici0]
        rw [ite_eq_right hici0] at hInvJ
        have hLeGJ : LkHeapLeOn (HeapReach HG (rcSupp Rall0)) HG HJ :=
          LkHeapLeOn.trans hLeGH (LkHeapLeOn.trans
            (hLeHI.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HG _) hLeGH
              (fun _ hq => TwoZoneReach.root hq) p hp)
            (hLeIJ.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HG _)
              (LkHeapLeOn.trans hLeGH (hLeHI.anti fun p' hp' =>
                heapReach_mono_leOn_sub (heapClosed_reach HG _) hLeGH
                  (fun _ hq => TwoZoneReach.root hq) p' hp'))
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLeCJ : LkHeapLeOn (HeapReach HC (rcSupp RkeepE)) HC HJ :=
          LkHeapLeOn.trans hLeCG (hLeGJ.anti fun p hp =>
            heapReach_mono_roots (fun q hq =>
              by simp only [Rall0, RkeepE, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach HC _) hLeCG
                (fun _ hq => TwoZoneReach.root hq) p hp))
        have hInvJ' : v2HeapInv HJ (bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
            (bagAdd (v2BagOfOptPtr ici) Rown)))) := by
          have hEq : rcAdd1 Rall0 ici =
            bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
              (bagAdd (v2BagOfOptPtr ici) Rown))) := by
            funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hici0]; simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInvJ
        have hmJ' : (LkTwoZoneExtInv rt HJ LkPersistMap.empty ext3 ⋆
            v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HG ext3 envData3 td3
              (Ffull 0#64 added0)) mJ := by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := HI) (HB := HG))
            (by unfold v2IndTcSliceMem at hmJ; fperm hmJ)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HI) (HB := HG)) (by fperm h1)
          unfold v2IndTcSliceMem; fperm h2
        have hPreJ_raw := v2_cc_tcPre_of_baseStep (restBase := Rown) hPreG hLeGJ hInvJ' hmJ'
        have hFJEq : Ffull 0#64 added0 =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
              (cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 216#64) nindices ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
                cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
                cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
                cell (t := i32) (st + 160#64) isRec' ⋆ F)) := by
          funext mx; apply propext; dsimp only [Ffull]; constructor <;> intro h <;> fperm h
        have hPreJ := hFJEq ▸ hPreJ_raw
        have hAlJ := v2Obs_al_of_tcPre hPreC hPreJ
          (hLeCJ.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp) hAlC
        refine ⟨indName, _, by
            have hm := hPreJ.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
            fperm hm, ?_⟩
        dsimp only
        refine v2Obs_addConst_step hCal hadded0L (by decide) (fun _ h => by cases h)
          (hIciL hici0) hici0 hPreJ hAlJ
          (fun rc _ _ _ _ hrc hPreK =>
            ⟨_, v2_pos_dec_extra_step hDec hici0 hPreK fun _ _ mL _ _ => by
              rw [ite_eq_left hrc]; exact hErrQ rc mL hrc, fun _ _ h => h⟩)
          fun HK extK envDataK mK hSubJK hPreK hAlK => ?_
        have hFKEq : (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
            array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
            (cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 216#64) nindices ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
              cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
              cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
              cell (t := i32) (st + 160#64) isRec' ⋆ F)) =
            (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
              array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 216#64) nindices ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
              cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
              cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
              cell (t := i32) (st + 160#64) isRec' ⋆ F) := by
          funext mx; apply propext; constructor <;> intro h <;> fperm h
        refine ⟨_, v2_pos_dec_extra_step hDec hici0 (hFKEq ▸ hPreK) fun _ HL mL hLeKL hPreL => ?_,
          fun _ _ h => h⟩
        rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
        have hLeCL : LkHeapLeOn (HeapReach HC (rcSupp Rkeep)) HC HL :=
          LkHeapLeOn.trans (hLeCJ.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (LkHeapLeOn.trans (hSubJK.anti fun _ _ => trivial)
              (hLeKL.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach HC _)
                  (LkHeapLeOn.trans (hLeCJ.anti fun p' hp' => heapReach_mono_roots
                    (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp')
                    (hSubJK.anti fun _ _ => trivial))
                  (fun _ hq => TwoZoneReach.root hq) p hp)))
        have hAlL := v2Obs_al_of_tcPre hPreK hPreL
          (hLeKL.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAlK
        exact hOkTail iv' HL extK envDataK mL hIv'Eq hLeCL hPreL hAlL

public section

/-- **Compiled Stage-4 (`lk_v2_ind_declare_ind_ctors`) Extraction (`v2Obs_stage4_declare_ind_ctors`)
— ZERO `hSpecTriv`**: constructively walks `v2IndDeclareIndCtorsSpec` (`v2IndBuildCnListLoop`,
`.inductInfo iv` insertion via `lk_v2_ind_add_const`, `v2IndDeclareCtorsLoop` inserting every
`.ctorInfo cv`) and conjoins with caller `Q3` via `v2ObsEnvConj Γc`, directly matching
`UnivV2SimpleIndExtractTop.v2IndStagesObs.4`! -/
theorem v2Obs_stage4_declare_ind_ctors {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m3 : Mem 64} {Q3 : Post [i32]} {Γc : Env}
    (hCal : V2IndObsStage4Callees rt pool Γc)
    (hSt3 : V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
    (hQ3 : Γc "lk_v2_ind_declare_ind_ctors" [i64] [i32] (st, ()) m3 Q3 (fun _ _ _ _ => False)) :
    Γc "lk_v2_ind_declare_ind_ctors" [i64] [i32] (st, ()) m3
      (fun r m4 => Q3 r m4 ∧ (r.1 = 0#32 →
        V2IndObsSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
          isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4))
      (fun _ _ _ _ => False) := by
  have hCal' := hCal
  rcases hCal' with ⟨hMono, hAll, hSpec, _, hInc, hDec, _, _, _, _, _, hNil, hCons, _, _, _, _, _,
    _, _, _, _⟩
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  refine hConj hQ3 (hSpec (st, ()) m3 _ _ ?_)
  rcases hSt3 with ⟨hSem3, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors,
    nctors, h⟩
  rcases h with ⟨ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', h⟩
  rcases h with ⟨isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta', h⟩
  rcases h with ⟨seen', added0, idx0, min0, H3, ext3, envData3, td3, lctxN', pfxNm, uRes, rest,
    F, h⟩
  rcases h with ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hparL, h⟩
  rcases h with ⟨htaL, hseenL, hadded0L, hidx0L, hmin0L, hngLe, hArOk, hSeen3, h⟩
  rcases h with ⟨hLps3, hLpsR3, _, _, hIndNm3, hIndNmR3, hOrig3, hOrigR3, hCtors3, hCtorsR3, h⟩
  rcases h with ⟨hPfx3, hRnNe, hRn3, hLvNe, hLv3, hRlNe, hRl3, hRlR3, _, hIcNe, hIc3, hParFv3,
    hParOk3, hFrL3, hNdL3, hPiSort, h⟩
  rcases h with ⟨hElNe, hElLive3, hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, h⟩
  rcases h with ⟨hKeq, hLEeq, hPre3, hAl3, hHook⟩
  let Rown := bagAdd (v2BagOfOptPtr elimLvl')
    (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
  let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
  let RkeepE := bagAdd envData3.bag Rkeep
  let Rall0 := bagAdd td3.bag RkeepE
  let Ftail := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 104#64) ic' ⋆ cell64 (st + 112#64) rl' ⋆
    cell64 (st + 120#64) elimLvl' ⋆ cell64 (st + 128#64) rn' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ cell64 (st + 208#64) nparams ⋆
    cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 2096#64) ta' ⋆ v2ObsRecScratchMem st F
  let Fhdr (naV : BitVec 64) (addV : List (BitVec 64)) :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) naV ⋆ array64 (st + 1040#64) addV ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
    cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆ Ftail
  have hF3Eq : v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
      (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
        (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
         cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
         cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
         cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
         cell (t := i32) (st + 160#64) isRec' ⋆
         v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen' F)) =
      (array64 (st + 1584#64) seen' ⋆ Fhdr 0#64 added0) := by
    funext mx; apply propext
    unfold v2IndPosExtraMem v2CtExtraMem v2ObsStage36TailMem; dsimp only [Fhdr, Ftail]
    constructor <;> intro h <;> fperm h
  have hPre3F := hF3Eq ▸ hPre3
  have hIndNmNe : indName ≠ 0#64 := v2_pos_liveName_ne_zero hIndNm3
  unfold v2IndDeclareIndCtorsSpec; dsimp only
  refine ⟨rt, _, by
      have hm := hPre3F.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      fperm hm,
    ⟨indName, _, by
      have hm := hPre3F.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      dsimp only [Fhdr] at hm; fperm hm, ?_⟩⟩
  dsimp only
  have hIndNmRa : HeapReach H3 (rcSupp Rall0) indName :=
    heapReach_mono_roots (fun q hq =>
      by simp only [Rall0, RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
      hIndNmR3
  refine ⟨_, v2_pos_inc_step hInc hIndNmNe hPre3F (v2_liveName_liveObj hIndNm3)
      (Or.inr (Or.inr hIndNmRa)) fun mA hLe3A hPreA => ?_, fun _ _ h => h⟩
  let HA := H3.incAtN indName 1
  refine ⟨indName, _, by
      have hm := hPreA.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem at hm
      dsimp only [Fhdr] at hm; fperm hm, ?_⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun nil0 m' => nil0 = 1#64 ∧
    m' = mA) hNil ⟨rfl, rfl⟩)
    fun nil0 m' ⟨hnil, hm'⟩ => ?_
  cases hnil; cases hm'
  have hInvAll : v2HeapInv HA (rcAdd1 (rcAdd1 Rall0 indName) 1#64) := by
    have h1 := v2HeapInv_add_scalar hPreA.2.2.2.2.2.2.2.2.1 (Or.inr (by decide :
        isTaggedScalar 1#64 = true))
    have hEq : rcAdd1 (rcAdd1 Rall0 indName) 1#64 =
        rcAdd1 (bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr indName) Rown)))) 1#64 := by
      funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hIndNmNe]; simp only [bagSingle]; split <;> split <;> omega
    exact hEq ▸ h1
  refine v2Obs_call1_of_has hCons ⟨HA, ext3, Rall0, lkIt.name, [],
    v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' HA ext3 envData3 td3
      (array64 (st + 1584#64) seen' ⋆ Fhdr 0#64 added0),
    hInvAll, hPreA.2.2.2.2.2.2.2.2.2.2.1,
    liveNameIn_mono_on hLe3A (heapClosed_reach H3 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR3) hIndNm3,
    rfl, hPreA.2.2.2.2.2.2.2.2.2.2.2, fun allP HB mB hLeAB hInvB hAllL hmB => ?_⟩
  dsimp only
  by_cases hall0 : allP = 0#64
  · rw [ite_eq_left hall0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hall0]
    rw [ite_eq_right hall0] at hInvB
    have hLe3B : LkHeapLeOn (HeapReach H3 (rcSupp RkeepE)) H3 HB :=
      LkHeapLeOn.trans hLe3A (hLeAB.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by
          simp only [Rall0, RkeepE, Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3A
            (fun _ hq => TwoZoneReach.root hq) p hp))
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun cn0 m' => cn0 = 1#64 ∧
      m' = mB) hNil ⟨rfl, rfl⟩)
      fun cn0 m' ⟨hcn0, hm'⟩ => ?_
    cases hcn0; cases hm'
    have hInvB' : v2HeapInv HB (bagAdd td3.bag (bagAdd envData3.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr 1#64) Rown))))) := by
      have h1 := v2HeapInv_add_scalar hInvB (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq : rcAdd1 (rcAdd1 Rall0 allP) 1#64 = bagAdd td3.bag (bagAdd envData3.bag
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr allP)
            (bagAdd (v2BagOfOptPtr 1#64) Rown)))) := by
        funext q; simp only [Rall0, RkeepE, Rkeep, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hall0, ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
        simp only [bagSingle]; split <;> split <;> omega
      exact hEq ▸ h1
    have hPreB := v2_cc_tcPre_of_baseStep (restBase := Rown) hPreA hLeAB hInvB' hmB
    refine ⟨nctors, _, by
        have hm := hPreB.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Fhdr, Ftail] at hm; fperm hm,
      ⟨nctors.toNat, ?_⟩⟩
    refine v2Obs_buildCnList_walk hInc hDec hCons hall0 hseenL hncLe hSeen3
      nctors.toNat nctors 1#64 [] HB mB _ _ (by omega) (Nat.le_refl _) hLe3B (hAllL hall0) rfl hPreB
      (fun _ h0 => absurd h0 (by decide))
      fun cnList cnNms HC mC hLe3C hAllLC hCnLC hPreC => ?_
    have hLe3C_k : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 HC :=
      hLe3C.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep, Rown, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hAlC := v2Obs_al_of_tcPre hPre3F hPreC
      (hLe3C.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl3
    have hPreC' : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' HC ext3 envData3 td3 lctxN'
        (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr cnList) Rown))
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
          (array64 (st + 1584#64) seen' ⋆ Ftail)) mC := by
      have hEq : (array64 (st + 1584#64) seen' ⋆ Fhdr 0#64 added0) =
          (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) 0#64 ⋆ array64 (st + 1040#64) added0 ⋆
            cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆
            cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
            cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
            cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
            cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
            (array64 (st + 1584#64) seen' ⋆ Ftail)) := by
        funext mx; apply propext; dsimp only [Fhdr]; constructor <;> intro h <;> fperm h
      exact hEq ▸ hPreC
    refine v2Obs_declIndTail_step hCal hnpLe hniLe hadded0L hall0
      (liveLpsIn_mono_on hLe3C_k (heapClosed_reach H3 _) hLpsR3 hLps3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k
        (fun _ hq => TwoZoneReach.root hq) lparams hLpsR3)
      (liveNameIn_mono_on hLe3C_k (heapClosed_reach H3 _) hIndNmR3 hIndNm3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR3)
      (liveExprIn_mono_on hLe3C_k (heapClosed_reach H3 _) hOrigR3 hOrig3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k
        (fun _ hq => TwoZoneReach.root hq) origTy hOrigR3)
      hAllLC hCnLC hPreC' hAlC (fun rc _ hrc h0 => absurd h0 hrc)
      fun iv' HL extL envDataL mL hIv'Eq hLeCL hPreL hAlL => ?_
    have hLe3L : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 HL :=
      LkHeapLeOn.trans hLe3C_k (hLeCL.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3C_k
          (fun _ hq => TwoZoneReach.root hq) p hp)
    refine ⟨ctors, _, by
        have hm := hPreL.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Ftail] at hm; fperm hm,
      ⟨lkIt.ctors.length, ?_⟩⟩
    have hIvCname : (LkConstInfo.inductInfo iv').name = lkIt.name := by
      simp [LkConstInfo.name, LkConstInfo.toConstantVal, hIv'Eq]
    have hOld1 : ∀ nm ci, lkenv.find? nm = some ci →
        (lkenv.setConst (.inductInfo iv')).find? nm = some ci := fun nm ci hf => by
      have hne : nm ≠ (LkConstInfo.inductInfo iv').name := by
        rw [hIvCname]; intro heq; subst heq; rw [hSem3.2.1] at hf; cases hf
      rw [v2Obs_lkenv_setConst_ne_s4 hne]; exact hf
    have hRecNe1 : vNameToLkName (lkNameToVName lkIt.name).mkRec ≠
        (LkConstInfo.inductInfo iv').name := by
      rw [hIvCname, ← lkMkRecName_eq_vNameMkRec]
      have hNe : ∀ (nm : LkName) (s : List UInt8), LkName.str nm s ≠ nm := fun nm => by
        induction nm with
        | anonymous => intro _ h; cases h
        | str p _ ih => intro _ h; injection h with hp _; exact ih _ hp
        | num _ _ => intro _ h; cases h
      exact hNe lkIt.name "rec".toUTF8.toList
    have hPreLEq : (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
        array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
        cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
        cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
        cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
        (array64 (st + 1584#64) seen' ⋆ Ftail)) =
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) (0#64 + 1#64) ⋆
        array64 (st + 1040#64) (added0.set (0#64).toNat indName) ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        (cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
          (array64 (st + 1584#64) seen' ⋆ Ftail))) := by
      funext mx; apply propext; constructor <;> intro h <;> fperm h
    refine v2Obs_declCtorsLoop_walk
      (F := cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
        cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
        cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
        cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
        (array64 (st + 1584#64) seen' ⋆ Ftail))
      hCal hSem3 hnpLe hParLen hncLe hArOk
      hLps3 hLpsR3 hIndNm3 hIndNmR3 (fun rc _ hrc h0 => absurd h0 hrc)
      lkIt.ctors ctors 0#64 (0#64 + 1#64) (added0.set (0#64).toNat indName) HL extL
      envDataL (lkenv.setConst (.inductInfo iv')) mL (by simp) (by simp)
      (by simp [hadded0L]) (by decide) hLe3L
      (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLe3L (heapClosed_reach H3 _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe3L (heapClosed_reach H3 _) hq)
        hCtorsR3 hCtors3)
      (heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe3L
        (fun _ hq => TwoZoneReach.root hq) ctors hCtorsR3)
      (v2Obs_lkenv_setConst_quotInit _ _) hOld1
      (fun nm ci hf => by
        by_cases hEq : nm = (LkConstInfo.inductInfo iv').name
        · rw [hEq, v2Obs_lkenv_setConst_self_s4] at hf; injection hf with hci; subst hci
          exact Or.inr (Or.inl ⟨by rw [hEq, hIvCname], iv', rfl⟩)
        · rw [v2Obs_lkenv_setConst_ne_s4 hEq] at hf; exact Or.inl hf)
      (by rw [v2Obs_lkenv_setConst_ne_s4 hRecNe1]; exact hSem3.2.2.1)
      ⟨iv', hIvCname ▸ v2Obs_lkenv_setConst_self_s4,
        by rw [hIv'Eq]; exact hSem3.1, by rw [hIv'Eq],
        by rw [hIv'Eq]; exact trExprS_mono_env ⟨fun _ _ h => h, fun _ h =>
          h⟩ hOld1 hSem3.2.2.2.2.2.2.1⟩
      (fun _ _ _ hj => by simp at hj) (hPreLEq ▸ hPreL) hAlL
      fun lkenv4 nAdd4 added4 H4 ext4 envData4 m4 hSem4 hAdd4L hnAdd4 hLe34 hPre4 hAl4 _ => ?_
    have hF4Eq : (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd4 ⋆
        array64 (st + 1040#64) added4 ⋆ cell64 (st + 40#64) lparams ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        (cell64 (st + 72#64) origTy ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
          cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
          cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
          (array64 (st + 1584#64) seen' ⋆ Ftail))) =
        v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
             cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 nAdd4 0#64 idx0 min0 added4 seen' F)) := by
      funext mx; apply propext
      unfold v2IndPosExtraMem v2CtExtraMem v2ObsStage36TailMem; dsimp only [Ftail]
      constructor <;> intro h <;> fperm h
    refine ⟨lkenv4, hSem4, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors,
      nctors, ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', nAdd4,
      isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta', seen',
      added4, idx0, min0, H4, ext4, envData4, td3, lctxN', pfxNm, uRes, rest, F,
      hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hnAdd4,
      hparL, htaL, hseenL, hAdd4L, hidx0L, hmin0L, hngLe, hArOk,
      liveLpsIn_mono_on hLe34 (heapClosed_reach H3 _) hLpsR3 hLps3,
      heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
        (fun _ hq => TwoZoneReach.root hq) lparams hLpsR3,
      liveNameIn_mono_on hLe34 (heapClosed_reach H3 _) hIndNmR3 hIndNm3,
      heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
        (fun _ hq => TwoZoneReach.root hq) indName hIndNmR3,
      liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) hOrigR3 hOrig3,
      heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
        (fun _ hq => TwoZoneReach.root hq) origTy hOrigR3,
      v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLe34 (heapClosed_reach H3 _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe34 (heapClosed_reach H3 _) hq)
        hCtorsR3 hCtors3,
      heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
        (fun _ hq => TwoZoneReach.root hq) ctors hCtorsR3,
      liveNameIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx3
        simp only [v2CtOwnedBag, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx3,
      hRnNe, liveNameIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
        simp only [v2CtOwnedBag, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hRnNe]; simp only [bagSingle, ↓reduceIte]; omega)) hRn3,
      hLvNe, liveLevelsIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
        simp only [v2CtOwnedBag, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hLvNe]; simp only [bagSingle, ↓reduceIte]; omega)) hLv3,
      hRlNe, liveLevelIn_mono_on hLe34 (heapClosed_reach H3 _) hRlR3 hRl3,
      heapReach_mono_leOn_sub (heapClosed_reach H3 _) hLe34
        (fun _ hq => TwoZoneReach.root hq) rl' hRlR3,
      hIcNe, liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
        simp only [v2CtOwnedBag, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hIcNe]; simp only [bagSingle, ↓reduceIte]; omega)) hIc3,
      (fun k hk hkl => by
        obtain ⟨fid, hfv, hmem⟩ := hParFv3 k hk hkl
        have hpkNe : par'[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv).1
        have hpkR : HeapReach H3 (rcSupp Rkeep) (par'[k]'hkl) := TwoZoneReach.root (by
          have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hpkNe
          simp only [Rkeep, Rown, v2CtOwnedBag, rcSupp, bagAdd]; omega)
        refine ⟨fid, liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) hpkR hfv, ?_⟩
        exact v2FvarInLctx_mono hLe34 hPre3.2.2.2.2.2.2.2.1 (fun hne => by
          cases hPre3.2.2.2.2.2.2.2.1 with
          | nil => exact absurd rfl hne
          | cons _ hc _ _ =>
            exact TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
              simp only [bagSingle, ↓reduceIte]; omega)) hmem),
      v2Obs_parLctxOk_mono hLe34 hPre3.2.2.2.2.2.2.2.1 (fun hne => by
        cases hPre3.2.2.2.2.2.2.2.1 with
        | nil => exact absurd rfl hne
        | cons _ hc _ _ =>
          exact TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega))
        (fun k hk hkl => by
          obtain ⟨_, hfv, _⟩ := hParFv3 k (hParLen ▸ hk) hkl
          have hpkNe : par'[k]'hkl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hfv).1
          exact TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos (hParLen ▸ hk) hkl hpkNe
            simp only [v2CtOwnedBag, rcSupp, bagAdd]; omega)) hParOk3,
      v2ObsLctxFreshAt_mono hLe34 hPre4.2.2.2.2.2.2.2.2.1.1.1 hPre3.2.2.2.2.2.2.2.1 (fun hne => by
        cases hPre3.2.2.2.2.2.2.2.1 with
        | nil => exact absurd rfl hne
        | cons _ hc _ _ =>
          exact TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) (Nat.le_refl _) hFrL3,
      v2ObsLctxNoDup_mono hLe34 hPre4.2.2.2.2.2.2.2.2.1.1.1 hPre3.2.2.2.2.2.2.2.1 (fun hne => by
        cases hPre3.2.2.2.2.2.2.2.1 with
        | nil => exact absurd rfl hne
        | cons _ hc _ _ =>
          exact TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)) hNdL3,
      hPiSort,
      hElNe, ?_, hRecIff, hImpIff, hKIff, hPrjIff, hEtaIff, hLEIff, hNzIff, hKeq, hLEeq,
      hF4Eq ▸ hPre4, hAl4, hHook⟩
    rcases hElLive3 with ⟨hF, h1, hL⟩ | ⟨hT, uNm, hnin, hL⟩
    · exact Or.inl ⟨hF, h1, liveLevelIn_mono_on hLe34 (heapClosed_reach H3 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hElNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hL⟩
    · exact Or.inr ⟨hT, uNm, hnin, liveLevelIn_mono_on hLe34 (heapClosed_reach H3 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hElNe]
          simp only [bagSingle, ↓reduceIte]; omega)) hL⟩

end

#assert_std3 v2Obs_trExprS_inferImplicit
#assert_std3 v2Obs_lkenv_setConst_quotInit
#assert_std3 v2Obs_lkenv_setConst_ne_s4
#assert_std3 v2Obs_lkenv_setConst_self_s4
#assert_std3 v2ObsInductValFinishSpec
#assert_std3 v2ObsCtorValSetUnsafeSpec
#assert_std3 v2ObsRecValFinishSpec
#assert_std3 V2IndObsSt4Sem
#assert_std3 V2IndObsSt4
#assert_std3 V2IndObsStage4Callees
#assert_std3 v2Obs_addConst_step
#assert_std3 v2Obs_stage4_declare_ind_ctors

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
