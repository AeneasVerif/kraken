/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Complete Real-C0 Total-Safety WP for `lk_env_update_clean_single`
(`SingleFile/UnivLeafUpdQuotSafeUpd`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`) discharging `lk_env_update_clean_single` directly from real
compiled C0 (`0` mocks, `0` `Env.override`) inside `sfCanonΓL1 lkSfRtLiveMod ro`, matching
`SfAddDeclLeafTotalSafe.hUpdSafe` / `SfSafeSnapLeaf2Slot.hUpdSafe`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.HashMap Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon
open Env.Environment Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivModeVTotalSafeRo
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl UnivAddDeclLeafTotalSafeStructBase
open UnivLeafUpdQuotSafeUpdRo UnivLeafUpdQuotSafeUpdDeps
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafUpdQuotSafeUpd leaked arch imports: {arch.toList}"

public section

/-! ## 1. Master `lk_env_update_clean_single` Total-Safety WP & `sfCanonΓL1` Lifts -/

@[expose] def lkEnvUpdateCleanSingleSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, ci, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (d : LkDecodeEnvData) (ciV : LkConstInfo) (F : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveCInfoIn st.1 ci ciV ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag rest) ⋆ d.mem st envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32) (d' : LkDecodeEnvData) (m' : Mem 64),
        d'.bag = d.bag → sfSafeEnvInv st envRaw d' →
        (lkDecodeModel.inv rt st (bagAdd d'.bag rest) ⋆ d'.mem st envRaw ⋆ F) m' → Q (rc, ()) m'

theorem lkEnvUpdateCleanSingleSafeSpec_mono : SpecMono lkEnvUpdateCleanSingleSafeSpec := by
  rintro ⟨rt, pool, envRaw, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, d, ciV, F, hE, hC, hm, hQ⟩ hi
  exact ⟨st, rest, d, ciV, F, hE, hC, hm,
    fun rc d' m' hb hE' hm' => hi _ _ (hQ rc d' m' hb hE' hm')⟩

theorem lkEnvUpdateCleanSingleSafeSpec_hUpdSafe {rt pool envRaw ci : BitVec 64}
    {ciV : LkConstInfo} {envData : LkDecodeEnvData} {st : DecodeSt} {rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw envData) (hCi : LiveCInfoIn st.1 ci ciV)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData)
      (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
       envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') :
    lkEnvUpdateCleanSingleSafeSpec (rt, pool, envRaw, ci, ()) m Q (fun _ _ _ _ => False) :=
  ⟨st, rest, envData, ciV, F, hEnv, hCi, hm, fun rc d' m' _ hEnv' hm' =>
    hQ rc st bagEmpty d' m' (LkDecodePreservesReach.refl _ _ _) hEnv'
      (by rwa [bagAdd_empty_left])⟩

private theorem ro_cinfo_cval_field {H : LkHeapMap} {mObj m : Mem 64}
    {ci vp cvp v : BitVec 64} {tag : Nat} {vs : List (BitVec 64)} {sc : List UInt8}
    {v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkDecodeObjsRo H mObj)
    (hCi : LkTwoZoneCtor H LkPersistMap.empty ci tag [vp] [])
    (hV : LkTwoZoneCtor H LkPersistMap.empty vp 0 (cvp :: vs) sc)
    (hCv : LkTwoZoneCtor H LkPersistMap.empty cvp 0 [v0, v1, v2] [])
    (hm : (Eq mObj ⋆ R) m) (idx : Nat) (hidx : idx < 3) (hv : ([v0, v1, v2][idx]'hidx) = v)
    (hQ : Q (v, ()) m) : lkCinfoCValFieldSpec idx (ci, ()) m Q X := by
  have hc1 := ro_ctor_get0 hRo hCi hm (Q := fun (x, ()) _ => x = vp) (X := X) rfl
  have hc2 := ro_ctor_get0 hRo hV hm (Q := fun (x, ()) _ => x = cvp) (X := X) rfl
  have hc3 := ro_ctor_get hRo hCv hm idx hidx (by omega)
    (Q := fun (x, ()) _ => x = v) (X := X) hv
  dsimp only [lkCtorGetSpec] at hc1 hc2 hc3
  obtain ⟨v1, R1, h1, hv1⟩ := hc1
  obtain ⟨v2, R2, h2, hv2⟩ := hc2
  obtain ⟨v3, R3, h3, hv3⟩ := hc3
  dsimp only [lkCinfoCValFieldSpec]
  have ha1 : ci + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = ci + 8#64 := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have ha2 : vp + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = vp + 8#64 := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have ha3 : cvp + 8#64 + ((BitVec.ofNat 32 idx).setWidth 64 <<< 3) =
      cvp + BitVec.ofNat 64 (8 + idx * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  rw [ha1, hv1] at h1; rw [ha2, hv2] at h2; rw [ha3, hv3] at h3
  exact ⟨vp, cvp, v, R1, R2, R3, h1, h2, h3, hQ⟩

theorem lk_env_update_clean_single_safe_wp (Γ : Env)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0))
    (hClp : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hCty : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hFind : Γ.Has "lk_sc_env_find_local" lkScEnvFindLocalRoSpec)
    (hSafe : Γ.Has "lk_sc_cinfo_is_safe_decl" lkScCinfoIsSafeDeclRoSpec)
    (hNok : Γ.Has "lk_sc_cinfo_names_ok" lkScCinfoNamesOkSingleRoSpec)
    (hDeps : Γ.Has "lk_sc_expr_deps_clean" lkScExprDepsCleanNullSpec)
    (hSet : Γ.Has "lk_env_set_entry_clean" lkEnvSetEntryCleanRoSpec) :
    ∀ xs m Q X, lkEnvUpdateCleanSingleSafeSpec xs m Q X →
      Func.wp Γ lk_env_update_clean_single.body xs m Q X := by
  dsimp [lk_env_update_clean_single]
  rintro ⟨rt, pool, envRaw, ci, ⟨⟩⟩ m Q X ⟨st, rest, d, ciV, F, hEnv, hCi, hm0, hQ⟩
  unfold Func.wp lk_env_update_clean_single_body
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ :=
    lkDecodeInv_split_mObj (rt := rt) (st := st) (roots := bagAdd d.bag rest)
      (F := d.mem st envRaw ⋆ F) (m := m) (by framecalc using hm0)
  let Rmeta : Mem 64 → Prop := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ F
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ Rmeta) m := by
    dsimp only [Rmeta]; framecalc using hmSp
  have hRet0 : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' w.live ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ Rmeta) m' → Q (0#32, ()) m' :=
    fun regs' m' hm' => hQ 0#32 d m' rfl hEnv (by
      have h1 := hRepack regs' (d.mem st envRaw ⋆ F) m'
        (by dsimp only [Rmeta] at hm'; framecalc using hm')
      framecalc using h1)
  obtain ⟨hci0, hciE⟩ := ro_liveCInfo_ne0_even hCi
  have hCvCall : lkEnvCleanValidSpec (envRaw, ()) m
      (fun (cv, ()) m1 => m1 = m ∧ (cv = 0#32 ∨ cv = 1#32)) (fun _ _ _ _ => False) := by
    dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right hEnv.1]
    obtain ⟨mE, mR, hu, hd, hEm, _⟩ :=
      sep_iff.mp (by framecalc using hmUnp : (d.mem st envRaw ⋆ _) m)
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have hM : (lkEnvFullMem envRaw 0#64 d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          Eq mR) m :=
        sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩
      refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, rfl, ?_⟩
      by_cases h : (d.qi &&& 0x100#32) ≠ 0#32 <;> simp [h]
    · rw [ite_eq_right hes] at hEm
      cases htok' : d.tokEs with
      | none =>
        have htok := (hEnv.2.2 hes).2.2.2.2.2.1; rw [htok'] at htok; cases htok
      | some allocSz =>
        rw [htok'] at hEm
        have hM : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            lkEnvSlots d.es d.slots ⋆ lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz ⋆
            Eq mR) m := by
          have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩; framecalc using t
        refine ⟨0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, ?_⟩
        rw [ite_eq_right (by decide)]
        refine ⟨d.qi, _, by unfold lkEnvFullMem lkEnvStructMem at hM; framecalc using hM, rfl, ?_⟩
        by_cases h : (d.qi &&& 0x100#32) ≠ 0#32 <;> simp [h]
  apply wp_call_of_spec; apply hCv; dsimp only [vals, Arg.val]
  refine lkEnvCleanValidSpec_mono (envRaw, ()) m _ _ _ _ hCvCall fun ⟨cv, ⟨⟩⟩ m1 ⟨hm1, hcv⟩ => ?_
  subst m1; rcases hcv with rfl | rfl
  · sym => fsteps; ftactic => exact hRet0 w.regs m hmUnp
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    cases hciEq : ciV with
    | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
      subst hciEq; rcases hCi with ⟨vp, hC, _⟩
      refine ro_ctor_tag hRo hC (by framecalc using hmUnp) ?_
      sym => fsteps; ftactic => exact hRet0 w.regs m hmUnp
    | axInfo v | defnInfo v | thmInfo v =>
      have hmObj : (Eq mObj ⋆ (MultiHeapInv rt w.regs w.live ⋆ d.mem st envRaw ⋆ Rmeta)) m := by
        framecalc using hmUnp
      -- Unified path for axInfo (tag 0), defnInfo (tag 1), thmInfo (tag 2)
      have hExt : ∃ (vp cvp nm lps ty : BitVec 64) (nmV : LkName) (lpsV : List LkName)
          (tyV : LkExpr),
          (∀ {Q1 : Post [i32]} {X1}, Q1 (lkCInfoTag ciV, ()) m → lkObjTagSpec (ci, ()) m Q1 X1) ∧
          (∀ {Q1 : Post [i64]} {X1}, Q1 (nm, ()) m → lkCinfoCValFieldSpec 0 (ci, ()) m Q1 X1) ∧
          (∀ {Q1 : Post [i64]} {X1}, Q1 (lps, ()) m → lkCinfoCValFieldSpec 1 (ci, ()) m Q1 X1) ∧
          (∀ {Q1 : Post [i64]} {X1}, Q1 (ty, ()) m → lkCinfoCValFieldSpec 2 (ci, ()) m Q1 X1) ∧
          LiveNameIn st.1 nm nmV ∧
          LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
            lpsV lps ∧
          LiveExprIn st.1 ty tyV ∧
          (lkCInfoTag ciV ≠ 0#32 → ∃ (val : BitVec 64) (valV : LkExpr),
            (∀ {mA : Mem 64} {R : Mem 64 → Prop} {Q1 : Post [i64]} {X1},
              (Eq mObj ⋆ R) mA → Q1 (vp, ()) mA → lkCtorGetSpec (ci, 0#32, ()) mA Q1 X1) ∧
            (∀ {mA : Mem 64} {R : Mem 64 → Prop} {Q1 : Post [i64]} {X1},
              (Eq mObj ⋆ R) mA → Q1 (val, ()) mA → lkCtorGetSpec (vp, 1#32, ()) mA Q1 X1) ∧
            LiveExprIn st.1 val valV) := by
        subst hciEq
        first
        | (rcases v with ⟨⟨nmV, lpsV, tyV⟩, _⟩
           rcases hCi with ⟨vp, hC, cvp, hV, nm, lps, ty, hCv, hnm, hlps, hty⟩
           exact ⟨vp, cvp, nm, lps, ty, nmV, lpsV, tyV,
             fun h => ro_ctor_tag hRo hC hmObj h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 0 (by decide) rfl h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 1 (by decide) rfl h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 2 (by decide) rfl h,
             hnm, hlps, hty, fun hne => absurd rfl hne⟩)
        | (rcases v with ⟨⟨nmV, lpsV, tyV⟩, valV, _, _, _⟩
           rcases hCi with
             ⟨vp, hC, cvp, val, _, _, hV, ⟨nm, lps, ty, hCv, hnm, hlps, hty⟩, hval, _, _⟩
           exact ⟨vp, cvp, nm, lps, ty, nmV, lpsV, tyV,
             fun h => ro_ctor_tag hRo hC hmObj h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 0 (by decide) rfl h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 1 (by decide) rfl h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 2 (by decide) rfl h,
             hnm, hlps, hty, fun _ => ⟨val, valV,
               fun hmA h => ro_ctor_get0 hRo hC hmA h,
               fun hmA h => ro_ctor_get1 hRo hV hmA h, hval⟩⟩)
        | (rcases v with ⟨⟨nmV, lpsV, tyV⟩, valV, _⟩
           rcases hCi with ⟨vp, hC, cvp, val, _, hV, ⟨nm, lps, ty, hCv, hnm, hlps, hty⟩, hval, _⟩
           exact ⟨vp, cvp, nm, lps, ty, nmV, lpsV, tyV,
             fun h => ro_ctor_tag hRo hC hmObj h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 0 (by decide) rfl h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 1 (by decide) rfl h,
             fun h => ro_cinfo_cval_field hRo hC hV hCv hmObj 2 (by decide) rfl h,
             hnm, hlps, hty, fun _ => ⟨val, valV,
               fun hmA h => ro_ctor_get0 hRo hC hmA h,
               fun hmA h => ro_ctor_get1 hRo hV hmA h, hval⟩⟩)
      obtain ⟨vp, cvp, nm, lps, ty, nmV, lpsV, tyV, hTci, hFnm, hFlp, hFty, hnm, hlps, hty,
        hVal⟩ := hExt
      refine hTci ?_
      subst hciEq; dsimp only [lkCInfoTag] at hVal ⊢
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hCnm; dsimp only [vals, Arg.val]
        refine hFnm ?_
        apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val, lkScEnvFindLocalRoSpec]
        refine ⟨st, d, nmV, mObj, _, _, hEnv, hRo, hnm,
          by framecalc using hmUnp, by framecalc using hmUnp, fun found => ?_⟩
        by_cases hfEq : found = ci
        · rw [hfEq]; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hSafe
            dsimp only [vals, Arg.val, lkScCinfoIsSafeDeclRoSpec]
            refine ⟨st.1, mObj, nmV, _, _, hRo, hnm, hCi,
              by framecalc using hmUnp, fun rS hrS => ?_⟩
            rcases hrS with rfl | rfl
            · sym => fsteps; ftactic => exact hRet0 w.regs m hmUnp
            sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hNok
            dsimp only [vals, Arg.val, lkScCinfoNamesOkSingleRoSpec]
            refine ⟨rfl, st, d, nmV, _, mObj, _, _, trivial, hEnv, hRo, hnm, hCi,
              by framecalc using hmUnp, by framecalc using hmUnp, fun rN hrN => ?_⟩
            rcases hrN with rfl | rfl
            · sym => fsteps; ftactic => exact hRet0 w.regs m hmUnp
            sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hClp; dsimp only [vals, Arg.val]
            refine hFlp ?_
            apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
            refine hFty ?_
            apply wp_call_of_spec; apply hDeps
            dsimp only [vals, Arg.val, lkScExprDepsCleanNullSpec]
            refine ⟨rfl, st, d, mObj, w.regs, w.live, tyV, lpsV, Rmeta, hEnv, hRo, hty, hlps,
              hmUnp, fun rT regs1 m1 hrT hm1 => ?_⟩
            rcases hrT with rfl | rfl
            · sym => fsteps; ftactic => exact hRet0 regs1 m1 hm1
            have hTail : ∀ (regsT : List RegionEntry) (mT : Mem 64),
                (MultiHeapInv rt regsT w.live ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ Rmeta) mT →
                wp Γ Q X
                  (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_env_set_entry_clean"
                    (Arg.var pool, Arg.var envRaw, Arg.var nm, ()) fun p =>
                    (.ret (Arg.var p.fst, PUnit.unit) : Expr Val Cont [i32])) mT :=
              fun regsT mT hmT => by
                apply wp_call_of_spec; apply hSet
                dsimp only [vals, Arg.val, lkEnvSetEntryCleanRoSpec]
                refine ⟨st, d, nmV, mObj, _, MultiHeapInv rt regsT w.live ⋆ Eq mObj ⋆ Rmeta,
                  hEnv, hRo, hnm, by framecalc using hmT, by framecalc using hmT,
                  fun rc d' m2 hbag' hEnv' hm2 => ?_⟩
                sym => fsteps; ftactic =>
                  refine hQ rc d' m2 hbag' hEnv' ?_
                  rw [hbag']
                  have h1 := hRepack regsT (d'.mem st envRaw ⋆ F) m2
                    (by dsimp only [Rmeta] at hm2; framecalc using hm2)
                  framecalc using h1
            first
            | (sym => fsteps; ftactic => exact hTail regs1 m1 hm1)
            | (obtain ⟨val, valV, hGv, hGval, hval⟩ := hVal (by decide)
               sym => fsteps; ftactic =>
                 have hmObj1 :
                     (Eq mObj ⋆ (MultiHeapInv rt regs1 w.live ⋆ d.mem st envRaw ⋆ Rmeta)) m1 := by
                   framecalc using hm1
                 apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                 refine hGv hmObj1 ?_
                 apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                 refine hGval hmObj1 ?_
                 apply wp_call_of_spec; apply hDeps
                 dsimp only [vals, Arg.val, lkScExprDepsCleanNullSpec]
                 refine ⟨rfl, st, d, mObj, regs1, w.live, valV, lpsV, Rmeta, hEnv, hRo, hval, hlps,
                   hm1, fun rV regs2 m2 hrV hm2 => ?_⟩
                 rcases hrV with rfl | rfl
                 · sym => fsteps; ftactic => exact hRet0 regs2 m2 hm2
                 · sym => fsteps; ftactic => exact hTail regs2 m2 hm2)
        · sym => fsteps; ftactic => exact hRet0 w.regs m hmUnp

private abbrev updCoreCallees : List Fn :=
  [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
   lk_name_hash, lk_name_eq, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]

private abbrev updDeclCallees : List Fn :=
  [lk_cinfo_name, lk_cinfo_lparams, lk_cinfo_type]

private abbrev updFlagsCallees : List Fn :=
  [lk_env_clean_valid, lk_env_is_entry_clean, lk_env_set_entry_clean]

private theorem updCore_sub_lt : List.Sublist updCoreCallees lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hH : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_hmap_init", "lk_hmap_destroy", "lk_hmap_get_or",
        "lk_hmap_insert"] : List Sym).contains f.name) rfl
  have h := lkCore_sub_of_parts hM hO hN (List.nil_sublist _) (List.nil_sublist _) hH
    (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem updDecl_sub_lt : List.Sublist updDeclCallees lkDecl_fns :=
  list_sublist_of_filter_eq_lt (fun f =>
    (["lk_cinfo_name", "lk_cinfo_lparams", "lk_cinfo_type"] : List Sym).contains f.name) rfl

private theorem updFlags_sub_lt : List.Sublist updFlagsCallees lkStd3CleanFlags_fns :=
  list_sublist_of_filter_eq_lt (fun f =>
    (["lk_env_clean_valid", "lk_env_is_entry_clean",
      "lk_env_set_entry_clean"] : List Sym).contains f.name) rfl

private theorem updAx_sub_lt : List.Sublist [lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns :=
  list_sublist_of_filter_eq_lt (·.name == "lk_sc_cinfo_is_safe_decl") rfl

private abbrev updBaseCallees : List Fn :=
  updCoreCallees ++ updDeclCallees ++ updFlagsCallees ++ [lk_sc_cinfo_is_safe_decl]

private theorem sfScChk_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) {f : Fn} {S : Spec f.as f.rs}
    (htake : lkStd3CleanCheck_fns.take (k + 1) = lkStd3CleanCheck_fns.take k ++ [f])
    (hlive : (((updBaseCallees ++ lkStd3CleanCheck_fns.take k) ++ [f]).map Fn.name).all
      FullWpEmbed.sfIsLiveName = true)
    (hwf : f.Wf)
    (hcalls : Module.checkFnsCallsOk []
      ((updBaseCallees ++ lkStd3CleanCheck_fns.take k).map Fn.sig) [] [f] = true)
    (hnoind : fnNoCallInd f = true) (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub : List.Sublist ((updBaseCallees ++ lkStd3CleanCheck_fns.take k) ++ [f])
      lkSfRtCoreEnv_fns := by
    have hSc := std3Clean_parts_sub updFlags_sub_lt updAx_sub_lt (List.take_sublist (k + 1) _)
    have hAll := std3Clean_sub_l1 updCore_sub_lt updDecl_sub_lt hSc
    rw [htake] at hAll; simpa only [updBaseCallees, List.append_assoc] using hAll
  exact sfL1_has_of_sub_d2 ro hnd (callees := updBaseCallees ++ lkStd3CleanCheck_fns.take k)
    (f := f) hSub hlive hwf hcalls hnoind hxf hwp

theorem sfCanonΓL1_has_env_set_entry_clean_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_set_entry_clean" lkEnvSetEntryCleanRoSpec := by
  have hN : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) hN
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil] using h
  have hF : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanFlags_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_set_entry_clean") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_set_entry_clean] lkStd3CleanCache_fns := by
    have h := std3Clean_parts_sub hF (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq, lk_env_clean_valid])
    (f := lk_env_set_entry_clean)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      std3Clean_sub_l1 hCore (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_env_set_entry_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_env_set_entry_clean_ro_wp _ (sfCanonΓL1_has_env_clean_valid_full ro hnd)
        (sfCanonΓL1_has_name_hash ro hnd) (sfCanonΓL1_has_name_eq_ro_gen ro hnd) xs m Q _ hs)

/-- Lifts real compiled `lk_env_update_clean_single` (`lkEnvUpdateCleanSingleSafeSpec`) directly
into `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`)! -/
theorem sfCanonΓL1_has_env_update_clean_single_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single"
      lkEnvUpdateCleanSingleSafeSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hRea := sfCanonΓL1_has_mheap_realloc ro hnd
  have hFre := sfCanonΓL1_has_mheap_free ro hnd
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hHsh := sfCanonΓL1_has_name_hash ro hnd
  have hNeq := sfCanonΓL1_has_name_eq_ro_gen ro hnd
  have hHi := sfCanonΓL1_has_hmap_init ro hnd
  have hHd := sfCanonΓL1_has_hmap_destroy ro hnd
  have hHg := sfCanonΓL1_has_hmap_get_or ro hnd
  have hHs := sfCanonΓL1_has_hmap_insert_sem ro hnd
  have hCv := sfCanonΓL1_has_env_clean_valid_full ro hnd
  have hSet := sfCanonΓL1_has_env_set_entry_clean_ro ro hnd
  have hSafe := sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro ro hnd
  have hInL := sfCanonΓL1_has_sc_name_in_list_ro ro hnd
  have hNok := sfCanonΓL1_has_sc_name_ok_null_ro ro hnd
  have hNls := sfCanonΓL1_has_sc_name_list_ok_null_ro ro hnd
  have hFind := sfScChk_has ro hnd 0 (f := lk_sc_env_find_local) rfl (by t_kernel_rfl)
    lk_sc_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_env_find_local_ro_wp _ hHsh hNeq xs m Q _ hs)
  have hCno := sfScChk_has ro hnd 4 (f := lk_sc_cinfo_names_ok) rfl (by t_kernel_rfl)
    lk_sc_cinfo_names_ok_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_cinfo_names_ok_single_ro_wp _ hTag hGet hNls xs m Q _ hs)
  have hLc := sfScChk_has ro hnd 5 (f := lk_sc_level_closed) rfl (by t_kernel_rfl)
    lk_sc_level_closed_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_level_closed_ro_wp _ hMal hRea hFre hTag hGet hInL xs m Q hs)
  have hLlc := sfScChk_has ro hnd 6 (f := lk_sc_level_list_closed) rfl (by t_kernel_rfl)
    lk_sc_level_list_closed_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_level_list_closed_ro_wp _ hTag hGet hLc xs m Q _ hs)
  have hDeps := sfScChk_has ro hnd 7 (f := lk_sc_expr_deps_clean) rfl (by t_kernel_rfl)
    lk_sc_expr_deps_clean_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sc_expr_deps_clean_null_wp _ hMal hRea hFre hHi hHd hHg hHs hTag hGet hNok hLc hLlc
        xs m Q hs)
  exact sfScChk_has ro hnd 8 (f := lk_env_update_clean_single) rfl (by t_kernel_rfl)
    lk_env_update_clean_single_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_env_update_clean_single_safe_wp _ hCv hTag hGet (sfCanonΓL1_has_cinfo_name ro hnd)
        (sfCanonΓL1_has_cinfo_lparams_ro ro hnd) (sfCanonΓL1_has_cinfo_type_ro ro hnd)
        hFind hSafe hCno hDeps hSet xs m Q _ hs)

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkEnvUpdateCleanSingleSafeSpec
#assert_std3 lkEnvUpdateCleanSingleSafeSpec_mono
#assert_std3 lkEnvUpdateCleanSingleSafeSpec_hUpdSafe
#assert_std3 lk_env_update_clean_single_safe_wp
#assert_std3 sfCanonΓL1_has_env_set_entry_clean_ro
#assert_std3 sfCanonΓL1_has_env_update_clean_single_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
