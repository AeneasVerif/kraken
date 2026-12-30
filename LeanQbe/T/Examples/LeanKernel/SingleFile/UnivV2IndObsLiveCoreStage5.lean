/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePass5a
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreAfterRecTy
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Full Compiled Stage-5 `lk_v2_ind_declare_rec` Closure
  (`SingleFile/UnivV2IndObsLiveCoreStage5`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2LiveCore_stage5_declare_rec_of_canon` (`0` `hFieldBr`, `0` `hSync`, `0` Semantic TC):**
   constructively walks ALL 4 passes of compiled `lk_v2_ind_declare_rec` (Pass 5a `origTy` WHNF
   via `v2Obs_whnfInertAt_of_canon` + `idxLoop` via `v2Obs_mkLocalForExact_of_canon` + motive
   builder via `v2Obs_lctxMkCdeclExact_of_canon` → Pass 5b `minorsLoop` via MR 200's
   `v2Obs_buildMinorInert_of_canon` → Pass 5c `recTy` builder via `v2ObsWire_pass5c_of_canon` →
   Pass 5d rules & `.recInfo` builder via `v2LiveCore_declRecAfterRecTy_of_canon` +
   `v2Obs_buildRule_of_canon`) directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod
   semL2Plain ro` starting from `V2IndObsWireSt4` directly into `V2LiveCoreSt5` (`∃ lkenv',
   v2Stage6DeclOk ...`) for ALL WHNF-normal field-bearing & recursive inductives (`False`, `True`,
   `Bool`, `Nat`, `Option`, `Prod`, `List`, `Vec`, `Eq`, `W`, `Tree`, etc.)!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCoreStage5 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage5

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundRec UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsDischargePass5a
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsFieldBridgeMinorIh
open UnivV2IndObsWireBase UnivV2IndObsWirePass5b UnivV2IndObsLiveCorePass5a
open UnivV2IndObsLiveCorePass5d UnivV2IndObsLiveCoreAfterRecTy
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Pure Layer-1 Helpers -/

private theorem wp5_isPiSort_to_whnfInert {H : LkHeapMap} {ed : LkDecodeEnvData} {e : LkExpr}
    (h : v2ObsIsPiSort e = true) : v2ObsWhnfInert H ed e := by
  cases e <;> simp [v2ObsIsPiSort, v2ObsWhnfInert] at h ⊢

private theorem wp5_eqv_isPiSort : ∀ {e1 e2 : LkExpr},
    e1.eqv e2 = true → v2ObsIsPiSort e1 = true → v2ObsIsPiSort e2 = true
  | .sort _, .sort _, _, _ => rfl
  | .forallE _ _ bd1 _, .forallE _ _ bd2 _, heq, h => by
    simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
      Bool.and_eq_true] at heq
    exact wp5_eqv_isPiSort (e1 := bd1) (e2 := bd2) heq.2 h
  | .sort _, .bvar _, h, _ | .sort _, .fvar _, h, _ | .sort _, .mvar _, h, _
  | .sort _, .const _ _, h, _ | .sort _, .app _ _, h, _ | .sort _, .lam _ _ _ _, h, _
  | .sort _, .forallE _ _ _ _, h, _ | .sort _, .letE _ _ _ _ _, h, _ | .sort _, .lit _, h, _
  | .sort _, .mdata _ _, h, _ | .sort _, .proj _ _ _, h, _
  | .forallE _ _ _ _, .bvar _, h, _ | .forallE _ _ _ _, .fvar _, h, _
  | .forallE _ _ _ _, .mvar _, h, _ | .forallE _ _ _ _, .sort _, h, _
  | .forallE _ _ _ _, .const _ _, h, _ | .forallE _ _ _ _, .app _ _, h, _
  | .forallE _ _ _ _, .lam _ _ _ _, h, _ | .forallE _ _ _ _, .letE _ _ _ _ _, h, _
  | .forallE _ _ _ _, .lit _, h, _ | .forallE _ _ _ _, .mdata _ _, h, _
  | .forallE _ _ _ _, .proj _ _ _, h, _ => by cases h
  | .bvar _, _, _, h | .fvar _, _, _, h | .mvar _, _, _, h | .const _ _, _, _, h
  | .app _ _, _, _, h | .lam _ _ _ _, _, _, h | .letE _ _ _ _ _, _, _, h
  | .lit _, _, _, h | .mdata _ _, _, _, h | .proj _ _ _, _, _, h => by cases h

private theorem wp5_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    lh ≠ 1#64 → HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

private theorem wp5_vlctx_ext {a b : VLCtx} (h : a.entries = b.entries) : a = b := by
  cases a; cases b; exact congrArg VLCtx.mk h

private theorem wp5_foralls_instL (sh : List VLevel) (xs : List VExpr) (body : VExpr) :
    (VExpr.foralls xs body).instL sh = VExpr.foralls (xs.map (VExpr.instL sh)) (body.instL sh) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (VExpr.forallE x (VExpr.foralls xs body)).instL sh =
      VExpr.forallE (x.instL sh) (VExpr.foralls (xs.map (VExpr.instL sh)) (body.instL sh))
    simp only [VExpr.instL, ih]

private theorem wp5_foralls_shiftRec (vd : VInductDecl) (xs : List VExpr) (body : VExpr) :
    vd.shiftRec (VExpr.foralls xs body) =
      VExpr.foralls (xs.map vd.shiftRec) (vd.shiftRec body) := by
  unfold VInductDecl.shiftRec
  by_cases h : vd.largeElim = true
  · simp [h, wp5_foralls_instL]
  · simp [h]

private theorem wp5_foralls_levelWF {U : Nat} {xs : List VExpr} {body : VExpr}
    (h : (VExpr.foralls xs body).LevelWF U) :
    (∀ x ∈ xs, x.LevelWF U) ∧ body.LevelWF U := by
  induction xs with
  | nil => exact ⟨fun _ hx => (nomatch hx), h⟩
  | cons x xs ih =>
    have h1 : x.LevelWF U ∧ (VExpr.foralls xs body).LevelWF U := h
    refine ⟨fun y hy => ?_, (ih h1.2).2⟩
    rcases List.mem_cons.mp hy with rfl | htl
    · exact h1.1
    · exact (ih h1.2).1 y htl

private theorem wp5_env_le_addIndTypes {env : Spec.VEnv} {vd : VInductDecl} {vIt : VInductType}
    (hTys : vd.types = [vIt]) (hFresh : env.constants vIt.name = none) :
    env.LE (vd.addIndTypes env) := by
  refine ⟨fun nm ci hci => ?_, fun df hdf => by
    simpa [VInductDecl.addIndTypes, hTys, Spec.VEnv.addConstRaw] using hdf⟩
  have hne : nm ≠ vIt.name := fun heq => by rw [heq, hFresh] at hci; cases hci
  simp [VInductDecl.addIndTypes, hTys, Spec.VEnv.addConstRaw, hne, hci]

private theorem wp5_pushLams_fresh {fs : List LkName} {ds : List VExpr} {fid : LkName}
    (hni : fid ∉ fs) : vLCtxFreshFVar (v2ObsPushLams .empty fs ds) fid := by
  intro entry hent
  rw [v2ObsPushLams_entries] at hent
  simp only [VLCtx.empty, List.append_nil, List.mem_map, List.mem_reverse] at hent
  obtain ⟨p, hp, rfl⟩ := hent
  intro heq; cases heq
  exact hni (List.of_mem_zip hp).1

private theorem wp5_pushLams_mapInstL (sh : List VLevel) (fs : List LkName)
    (ds : List VExpr) :
    (⟨(v2ObsPushLams .empty fs ds).entries.map fun p => (p.1, match p.2 with
      | .vlam ty => .vlam (ty.instL sh)
      | .vlet ty val => .vlet (ty.instL sh) (val.instL sh))⟩ : VLCtx) =
      v2ObsPushLams .empty fs (ds.map (VExpr.instL sh)) := by
  apply wp5_vlctx_ext
  simp only [v2ObsPushLams_entries, VLCtx.empty, List.append_nil, List.map_map]
  have hz : (fs.zip (ds.map (VExpr.instL sh))) =
      (fs.zip ds).map (fun p => (p.1, p.2.instL sh)) := by
    induction fs generalizing ds with
    | nil => rfl
    | cons f fs ih => cases ds <;> simp [ih]
  rw [hz, ← List.map_reverse, List.map_map]; rfl

private theorem wp5_trExprS_foralls_step {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {xs : List VExpr} {body : VExpr} {i : Nat} {fid : LkName}
    (hLc : (LkExpr.forallE un domE bdE bi).structLooseBVarRange = 0)
    (hTr : TrExprS env lkenv lps Δ (.forallE un domE bdE bi) (VExpr.foralls (xs.drop i) body))
    (hBodyNotPi : ∀ d b, body ≠ .forallE d b)
    (hFresh : vLCtxFreshFVar Δ fid) :
    ∃ hi : i < xs.length,
      domE.structLooseBVarRange = 0 ∧
      TrExprS env lkenv lps Δ domE (xs[i]'hi) ∧
      TrExprS env lkenv lps (Δ.pushLam (some fid) (xs[i]'hi))
        (bdE.instantiatePure 0 [.fvar fid] false) (VExpr.foralls (xs.drop (i + 1)) body) := by
  have hi : i < xs.length := by
    cases Nat.lt_or_ge i xs.length with
    | inl hlt => exact hlt
    | inr hge =>
      have hdrop : xs.drop i = [] := List.drop_eq_nil_of_le hge
      rw [hdrop] at hTr
      change TrExprS env lkenv lps Δ (.forallE un domE bdE bi) body at hTr
      cases hTr; exact False.elim (hBodyNotPi _ _ rfl)
  refine ⟨hi, ?_, ?_, ?_⟩
  · simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hLc; exact hLc.1
  · rw [List.drop_eq_getElem_cons hi] at hTr
    change TrExprS env lkenv lps Δ (.forallE un domE bdE bi)
      (.forallE (xs[i]'hi) (VExpr.foralls (xs.drop (i + 1)) body)) at hTr
    cases hTr with | forallE hDom _ => exact hDom
  · rw [List.drop_eq_getElem_cons hi] at hTr
    change TrExprS env lkenv lps Δ (.forallE un domE bdE bi)
      (.forallE (xs[i]'hi) (VExpr.foralls (xs.drop (i + 1)) body)) at hTr
    cases hTr with
    | forallE _ hBd =>
      have hbv : bdE.structLooseBVarRange ≤ 1 := by
        simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hLc; omega
      exact trExprS_open_fvar hFresh hbv hBd

private theorem wp5_instPure_bvarRange_le (fid : LkName) (rev : Bool) :
    ∀ (e : LkExpr) (off k : Nat),
      e.structLooseBVarRange ≤ off + 1 + k →
      (e.instantiatePure off [.fvar fid] rev).structLooseBVarRange ≤ off + k
  | .bvar i, off, k, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil, Nat.zero_add]
    split
    · simp only [LkExpr.structLooseBVarRange]; omega
    · split
      · have hrel : i - off = 0 := by omega
        have hidx : (if rev = true then 1 - 1 - (i - off) else i - off) = 0 := by
          rw [hrel]; cases rev <;> rfl
        simp only [hidx, List.getD_cons_zero]
        split
        · simp [LkExpr.structLooseBVarRange]
        · simp [LkExpr.liftLooseBVarsPure, LkExpr.structLooseBVarRange]
      · simp only [LkExpr.structLooseBVarRange]; omega
  | .fvar _, _, _, _ | .mvar _, _, _, _ | .sort _, _, _, _
  | .const _ _, _, _, _ | .lit _, _, _, _ => by
    unfold LkExpr.instantiatePure; simp [LkExpr.structLooseBVarRange]
  | .app f a, off, k, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange,
      Nat.max_le]
    exact ⟨wp5_instPure_bvarRange_le fid rev f off k h.1,
      wp5_instPure_bvarRange_le fid rev a off k h.2⟩
  | .lam _ ty bd _, off, k, h | .forallE _ ty bd _, off, k, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange,
      Nat.max_le]
    have hb := wp5_instPure_bvarRange_le fid rev bd (off + 1) k (by omega)
    exact ⟨wp5_instPure_bvarRange_le fid rev ty off k h.1, by omega⟩
  | .letE _ ty val bd _, off, k, h => by
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at h
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange,
      Nat.max_le]
    have hb := wp5_instPure_bvarRange_le fid rev bd (off + 1) k (by omega)
    exact ⟨⟨wp5_instPure_bvarRange_le fid rev ty off k h.1.1,
      wp5_instPure_bvarRange_le fid rev val off k h.1.2⟩, by omega⟩
  | .mdata _ inner, off, k, h | .proj _ _ inner, off, k, h => by
    simp only [LkExpr.structLooseBVarRange] at h
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange]
    exact wp5_instPure_bvarRange_le fid rev inner off k h

private theorem wp5_trExprS_bvarRange {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' → e.structLooseBVarRange ≤ Δ.entries.length := by
  have hLuLt : ∀ (es : List (Option LkName × VLocalDecl)) (k : Nat) (r : VExpr),
      vLCtxLookupBVar es k = some r → k < es.length := by
    intro es; induction es with
    | nil => intro _ _ h; cases h
    | cons en rest ih =>
      intro k r h; rcases en with ⟨_, ld⟩; cases ld with
      | vlam _ =>
        cases k with
        | zero => simp
        | succ k' =>
          simp only [vLCtxLookupBVar] at h
          cases hm : vLCtxLookupBVar rest k' with
          | none => rw [hm] at h; cases h
          | some r' => exact Nat.succ_lt_succ (ih k' r' hm)
      | vlet _ _ =>
        cases k with
        | zero => simp
        | succ k' => simp only [vLCtxLookupBVar] at h; exact Nat.succ_lt_succ (ih k' r h)
  intro Δ e e' h; induction h with
  | @bvar Δ0 k _ hlu => simp only [LkExpr.structLooseBVarRange]; exact hLuLt Δ0.entries k _ hlu
  | fvar _ | sort _ | const _ | lit => simp [LkExpr.structLooseBVarRange]
  | app _ _ ihf iha => simp only [LkExpr.structLooseBVarRange, Nat.max_le]; exact ⟨ihf, iha⟩
  | lam _ _ ihd ihb | forallE _ _ ihd ihb =>
    simp only [LkExpr.structLooseBVarRange, VLCtx.pushLam, Nat.max_le] at ihb ⊢
    simp at ihb; exact ⟨ihd, by omega⟩
  | letE _ _ _ _ _ ihd ihv ihb =>
    simp only [LkExpr.structLooseBVarRange, VLCtx.pushLet, Nat.max_le] at ihb ⊢
    simp at ihb; exact ⟨⟨ihd, ihv⟩, by omega⟩
  | mdata _ ihe | proj _ _ _ ihe => exact ihe

/-! ## 2. Pass-5a Index-Loop Walkers (`v2Obs_whnfInertAt_of_canon` + `mkLocalForExact`) -/

private theorem wp5_afterArg_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd cur i idxK' argFv ng' lh' ln' : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr' added rulesArr lctxN' : List (BitVec 64)}
    {H H' : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase Rkeep RkeepE : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm argFid : LkName}
    {parFids idxFids' : List LkName} {parDomEs idxDomEs' : List LkExpr} {elimU : LkLevel}
    {unP domP bdP : BitVec 64} {bdE : LkExpr}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i32]} {k : Nat}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hWhnf : Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ng' rt pool))
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32) (hidxL' : idxArr'.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL' : idxFids'.length = idxK'.toNat) (hIdxDL' : idxDomEs'.length = idxK'.toNat)
    (hParIdxNd' : (parFids ++ idxFids').Nodup)
    (hk : (nparams.toNat + nindices.toNat - i.toNat) + 1 ≤ k + 1)
    (hiLe' : i.toNat + 1 ≤ nparams.toNat + nindices.toNat)
    (hiPar' : i.toNat + 1 < nparams.toNat → idxK'.toNat = 0)
    (hiIdx' : nparams.toNat ≤ i.toNat + 1 → i.toNat + 1 = nparams.toNat + idxK'.toNat)
    (hngB' : ng'.toNat + (nindices.toNat - idxK'.toNat) + 2 +
      lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hCurNe : cur ≠ 0#64)
    (hRkeepE : RkeepE = bagAdd ed.bag Rkeep)
    (hLe0' : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H')
    (hLift0' : ∀ p, HeapReach H (rcSupp Rkeep) p →
      HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
        (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) p)
    (hLps : LiveLpsIn H lparams lps) (hLpsR : HeapReach H (rcSupp Rkeep) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name) (hIndNmR : HeapReach H (rcSupp Rkeep) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp Rkeep) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp Rkeep) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPfxR : HeapReach H (rcSupp Rkeep) ngPfx)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp Rkeep) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param)) (hLvR : HeapReach H (rcSupp Rkeep) lv)
    (hPar' : ∀ j (hj : j < nparams.toNat) (hjl : j < par.length),
      LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
      v2ObsLctxFvarTy H' lctxN' (parFids[j]'(by omega)) (parDomEs[j]'(by omega)) ∧
      HeapReach H' (rcSupp Rbase) (par[j]'hjl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧ HeapReach H (rcSupp Rkeep) elimLvl))
    (hPi' : ∃ sc, LkTwoZoneCtor H' LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (hBdL' : LiveExprIn H' bdP bdE)
    (hArgL' : LiveExprIn H' argFv (.fvar argFid))
    (hArgR' : HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
      (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) argFv)
    (hIdx' : ∀ j (hj : j < idxK'.toNat) (hjl : j < idxArr'.length),
      LiveExprIn H' (idxArr'[j]'hjl) (.fvar (idxFids'[j]'(by omega))) ∧
      v2ObsLctxFvarTy H' lctxN' (idxFids'[j]'(by omega)) (idxDomEs'[j]'(by omega)) ∧
      HeapReach H' (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))
        (idxArr'[j]'hjl))
    (hIdxTr' :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids'.length) (hjd : j < idxDomEs'.length) (hji : j < idxsRec.length),
        (idxDomEs'[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids'.take j) (idxsRec.take j))
          (idxDomEs'[j]'hjd) (idxsRec[j]'hji))
    (hSlot' : v2ObsEnvSlotsMatch H' ed lkenv4) (hCd' : v2ObsLctxAllCdecl H' lctxN')
    (hFrL' : v2ObsLctxFreshAt pfxNm ng' H' lctxN') (hNdL' : v2ObsLctxNoDup H' lctxN')
    (hRdy' : v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td)
    (hBdPiS' : v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar argFid] false) = true)
    (hBdLc' : (bdE.instantiatePure 0 [.fvar argFid] false).structLooseBVarRange = 0)
    (hInstTr' :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let teleRec := (params ++ indices).map vd.shiftRec
      let curFids' := parFids.take (min (i.toNat + 1) params.length) ++ idxFids'
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams .empty curFids' (teleRec.take (i.toNat + 1)))
        (bdE.instantiatePure 0 [.fvar argFid] false)
        (VExpr.foralls (teleRec.drop (i.toNat + 1)) (vd.shiftRec (.sort resLvl))))
    (hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
            idxArr' added rulesArr F))) m2)
    (hAl' : V2IndObsEnvTableAligned m2 ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (ih : ∀ (cur i idxK ngC lh ln : BitVec 64) (teC : BitVec 32)
      (ta ti ui bu uv vv xs idxArr lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (curE : LkExpr) (idxFids : List LkName) (idxDomEs : List LkExpr) (m : Mem 64),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      let teleRec := (params ++ indices).map vd.shiftRec
      let curFids := parFids.take (min i.toNat params.length) ++ idxFids
      (nparams.toNat + nindices.toNat - i.toNat) + 1 ≤ k →
      i.toNat ≤ nparams.toNat + nindices.toNat →
      (i.toNat < nparams.toNat → idxK.toNat = 0) →
      (nparams.toNat ≤ i.toNat → i.toNat = nparams.toNat + idxK.toNat) →
      ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
      uv.length = 64 → vv.length = 64 → xs.length = 32 → idxArr.length = 16 →
      idxFids.length = idxK.toNat → idxDomEs.length = idxK.toNat →
      (parFids ++ idxFids).Nodup →
      ngC.toNat + (nindices.toNat - idxK.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      v2ObsIsPiSort curE = true → curE.structLooseBVarRange = 0 →
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams .empty curFids (teleRec.take i.toNat))
        curE (VExpr.foralls (teleRec.drop i.toNat) (vd.shiftRec (.sort resLvl))) →
      LiveLpsIn H lparams lps →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lparams →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ic →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
        lkIt.ctors ctors →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ctors →
      LiveNameIn H ngPfx pfxNm →
      v2ObsEnvSlotsMatch H ed lkenv4 → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ngC H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) rn →
      LiveLevelsIn H lv (lps.map LkLevel.param) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lv →
      (∀ j (hj : j < nparams.toNat) (hjl : j < par.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
        v2ObsLctxFvarTy H lctxN (parFids[j]'(by omega)) (parDomEs[j]'(by omega)) ∧
        HeapReach H (rcSupp Rbase) (par[j]'hjl)) →
      (∀ j (_hj : j < idxK.toNat) (hjl : j < idxArr.length) (hjf : j < idxFids.length)
          (hjd : j < idxDomEs.length),
        LiveExprIn H (idxArr[j]'hjl) (.fvar (idxFids[j]'hjf)) ∧
        v2ObsLctxFvarTy H lctxN (idxFids[j]'hjf) (idxDomEs[j]'hjd) ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase))
          (idxArr[j]'hjl)) →
      (∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji)) →
      ((hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
          LiveLevelIn H elimLvl .zero) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
          Rbase))) elimLvl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
              idxArr added rulesArr F))) m →
      V2IndObsEnvTableAligned m ed lkenv4 →
      v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur i idxK m) :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, argFv, ()) (fun inst m4 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
          if inst = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' 15#32 m5
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
              if cur2 = 0#64 then
                v2Rd32 (st + 164#64) (fun te => v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' te) m7
              else v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur2
                (i + 1#64) idxK' m7) m6) m5) m4) m3) m2 := by
  let Ridx' := bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase
  let Rkeep' := v2ObsRecRkeep lh' ngPfx Ridx'
  let RkeepE' := bagAdd ed.bag Rkeep'
  let RkeepT' := bagAdd td.bag RkeepE'
  have hLh2 : LkLiveHeapInv rt H' m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨_, hcPi'⟩ := hPi'
  have ⟨eBd', _, _, hGetBd'⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi' (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m2) hGet
    (hGetBd' (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
  cases hbEq; cases hmx
  have hCurR2 : HeapReach H' (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))))) cur :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)
  refine ⟨_, v2Obs_p5_inst1_step hInst hPre' hBdL' (TwoZoneReach.step hCurR2 eBd') hArgL'
    (heapReach_mono_roots (fun q hq => by
      simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hArgR')
    fun inst H4 m4 hLe'4 hInstL4 hPre4 => ?_, fun _ _ h => h⟩
  have hPre4Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))
    (fun q => by simp only [Ridx', bagAdd]; omega) hPre4
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre4Sw fun _ H5 m5 hLe45 hPre5 => ?_,
    fun _ _ h => h⟩
  by_cases hinst0 : inst = 0#64
  · rw [ite_eq_left hinst0]
    unfold v2IndDeclRecAfterIdx v2IndDecOpt; rw [ite_eq_right (by decide)]; dsimp only
    rw [ite_eq_left (by decide)]; exact hErrQ 15#32 m5 (by decide)
  · rw [ite_eq_right hinst0]
    have hInstL5 : LiveExprIn H5 inst (bdE.instantiatePure 0 [.fvar argFid] false) :=
      liveExprIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
        simp only [bagSingle, ↓reduceIte]; omega)) (hInstL4 hinst0)
    have hInstR5 : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))))) inst :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
        simp only [bagSingle, ↓reduceIte]; omega)
    have hLe'5T : LkHeapLeOn (HeapReach H' (rcSupp RkeepT')) H' H5 :=
      LkHeapLeOn.trans
        (hLe'4.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT', RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hp)
        (hLe45.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT', RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H' _)
            (hLe'4.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
              simp only [RkeepT', RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
              omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe'5E : LkHeapLeOn (HeapReach H' (rcSupp RkeepE')) H' H5 :=
      hLe'5T.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [RkeepT', rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLhR' : lh' ≠ 1#64 → HeapReach H' (rcSupp RkeepE') lh' := fun hne =>
      heapReach_mono_roots (fun q hq => by
        simp only [RkeepE', Rkeep', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (wp5_lctx_lh_reach hPre'.2.2.2.2.2.2.2.1 hne)
    have hWf5 : LkHeapWf H5 := hPre5.2.2.2.2.2.2.2.2.1.1.1
    have hCd5 := v2Obs_lctxAllCdecl_mono hLe'5E hPre'.2.2.2.2.2.2.2.1 hLhR' hCd'
    have hRdy5 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Ridx')
      hPre'.2.2.2.2.1 hPre'.2.2.2.2.2.2.2.1 hWf5 (hLe'5T.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT', RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd]
                        at hq ⊢; omega) hp) (Nat.le_refl _) hRdy'
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun cur2 m6 => ∃ te6 H6 ext6 td6,
        v2IndTcPost st rt pool envRaw stRaw lh' ln' cur2 te6 H5 H6 ext ext6 ed td6 lctxN'
          (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
            (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
                idxArr' added rulesArr F))) m6 ∧
        v2ObsTcCachesReadyAt pfxNm ng' H6 envRaw ed lctxN' td6 ∧
        (cur2 = 0#64 → te6 ≠ 0#32) ∧
        (cur2 ≠ 0#64 → te6 = 0#32 ∧ ∃ cur2E, LiveExprIn H6 cur2 cur2E ∧
          (bdE.instantiatePure 0 [.fvar argFid] false).eqv cur2E = true))
      hWhnf ⟨envRaw, stRaw, lh', ln', teC, H5, ext, ed, td, lctxN',
        bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'),
        bdE.instantiatePure 0 [.fvar argFid] false, _, hPre5, hInstL5,
        wp5_isPiSort_to_whnfInert hBdPiS', hCd5, hRdy5, hInstR5,
        fun cur2 te6 H6 ext6 td6 m6 hp hrdy6 h0 hne => ⟨te6, H6, ext6, td6, hp, hrdy6, h0, hne⟩⟩)
      fun cur2 m6 ⟨te6, H6, ext6, td6, hPost6, hRdy6, hc20, hc2Ne⟩ => ?_
    have hPre6 := v2Obs_tcPost_to_tcPre hPre5.1 hPre5.2.1 hPre5.2.2.1 hPost6
    have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
      (bagAdd (v2BagOfOptPtr cur2) (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))
      (fun q => by simp only [bagAdd]; omega) hPre6
    refine ⟨_, v2_pos_dec_extra_step hDec hinst0 hPre6Sw fun _ H7 m7 hLe67 hPre7 => ?_,
      fun _ _ h => h⟩
    by_cases hcur2 : cur2 = 0#64
    · rw [ite_eq_left hcur2]
      exact ⟨te6, _, (by
          have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm7; fperm hm7),
        by dsimp only; unfold v2IndDeclRecAfterIdx v2IndDecOpt
           rw [ite_eq_right (by decide)]; dsimp only; rw [ite_eq_left (hc20 hcur2)]
           exact hErrQ te6 m7 (hc20 hcur2)⟩
    · rw [ite_eq_right hcur2]
      obtain ⟨_, cur2E, hCur2L6, hEqv⟩ := hc2Ne hcur2
      have hLe'7 : LkHeapLeOn (HeapReach H' (rcSupp RkeepE')) H' H7 :=
        LkHeapLeOn.trans hLe'5E (LkHeapLeOn.trans
          (hPost6.1.2.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H' _) hLe'5E
              (fun _ hq => TwoZoneReach.root hq) p hp))
          (hLe67.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H' _)
              (LkHeapLeOn.trans hLe'5E (hPost6.1.2.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by
                  simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H' _) hLe'5E
                  (fun _ hq => TwoZoneReach.root hq) p' hp')))
              (fun _ hq => TwoZoneReach.root hq) p hp)))
      have hLe07_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H7 :=
        LkHeapLeOn.trans (hLe0'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by rw [hRkeepE]; simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLe'7.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (hLift0' p hp))
      have hLift07 : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach H7 (rcSupp Rkeep') p :=
        fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H' _)
          (hLe'7.anti fun p' hp' => heapReach_mono_roots
            (fun q hq => by simp only [RkeepE', rcSupp, bagAdd] at hq ⊢; omega) hp')
          (fun _ hq => TwoZoneReach.root hq) p (hLift0' p hp)
      have hAl7 := v2Obs_al_of_tcPre hPre' hPre7
        (hLe'7.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE', rcSupp, bagAdd] at hq ⊢; omega) hp) hAl'
      have hI1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hWf7 : LkHeapWf H7 := hPre7.2.2.2.2.2.2.2.2.1.1.1
      have hRdy7 := v2Obs_tcCachesReadyAt_mono
        (R := bagAdd (v2BagOfOptPtr cur2) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
        hPre6.2.2.2.2.1 hPre6.2.2.2.2.2.2.2.1 hWf7
        (hLe67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (Nat.le_refl _) hRdy6
      exact ih cur2 (i + 1#64) idxK' ng' lh' ln' te6 ta ti ui bu uv vv xs idxArr' lctxN'
        H7 ext6 td6 cur2E idxFids' idxDomEs' m7 (by omega) (by omega)
        (fun h => hiPar' (by omega)) (fun h => by rw [hI1]; exact hiIdx' (by omega))
        htaL htiL huiL hbuL huvL hvvL hxsL hidxL' hIdxFL' hIdxDL' hParIdxNd' hngB' hcur2
        (liveExprIn_mono_on hLe67 (heapClosed_reach H6 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcur2]
          simp only [bagSingle, ↓reduceIte]; omega)) hCur2L6)
        (wp5_eqv_isPiSort hEqv hBdPiS')
        ((v2Obs_eqv_bvarRange hEqv).symm.trans hBdLc')
        (by rw [hI1]; exact v2Obs_eqv_trExprS hEqv hInstTr')
        (liveLpsIn_mono_on hLe07_k (heapClosed_reach H _) hLpsR hLps) (hLift07 _ hLpsR)
        (liveNameIn_mono_on hLe07_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift07 _ hIndNmR)
        (liveExprIn_mono_on hLe07_k (heapClosed_reach H _) hIcR hIc) (hLift07 _ hIcR)
        (v2Obs_listRealizes_monoOn_s1
          (P := fun H => LkConstructor.Realizes H LkPersistMap.empty) hLe07_k
          (heapClosed_reach H _)
          (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe07_k (heapClosed_reach H _) hq)
          hCtorsR hCtors) (hLift07 _ hCtorsR)
        (liveNameIn_mono_on hLe07_k (heapClosed_reach H _) hPfxR hPfx)
        (v2Obs_envSlotsMatch_mono (R := Rkeep') hPre'.2.2.2.1 hWf7 hLe'7 hSlot')
        (v2Obs_lctxAllCdecl_mono hLe'7 hPre'.2.2.2.2.2.2.2.1 hLhR' hCd')
        (v2ObsLctxFreshAt_mono hLe'7 hWf7 hPre'.2.2.2.2.2.2.2.1 hLhR' (Nat.le_refl _) hFrL')
        (v2ObsLctxNoDup_mono hLe'7 hWf7 hPre'.2.2.2.2.2.2.2.1 hLhR' hNdL')
        hRdy7
        (liveNameIn_mono_on hLe07_k (heapClosed_reach H _) hRnR hRn) (hLift07 _ hRnR)
        (liveLevelsIn_mono_on hLe07_k (heapClosed_reach H _) hLvR hLv) (hLift07 _ hLvR)
        (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hPar' j hj hjl
          ⟨liveExprIn_mono_on hLe'7 (heapClosed_reach H' _) (heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hR) hL,
           v2ObsLctxFvarTy_mono hLe'7 hPre'.2.2.2.2.2.2.2.1 hLhR' hTy,
           heapReach_mono_leOn_sub (heapClosed_reach H' _)
            (hLe'7.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
        (fun j hj hjl _ _ => let ⟨hL, hTy, hR⟩ := hIdx' j hj hjl
          ⟨liveExprIn_mono_on hLe'7 (heapClosed_reach H' _) (heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hR) hL,
           v2ObsLctxFvarTy_mono hLe'7 hPre'.2.2.2.2.2.2.2.1 hLhR' hTy,
           heapReach_mono_leOn_sub (heapClosed_reach H' _)
            (hLe'7.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
        hIdxTr'
        (by rcases hElim with ⟨hF, hlE, huE, h1, hZ⟩ | ⟨hT, uNm, hnin, hlE, huE, hP, hR⟩
            · exact Or.inl ⟨hF, hlE, huE, h1, hZ⟩
            · exact Or.inr ⟨hT, uNm, hnin, hlE, huE, liveLevelIn_mono_on hLe07_k
                (heapClosed_reach H _) hR hP, hLift07 _ hR⟩)
        hPre7 hAl7

private theorem wp5_idxLoop_idx_branch
    {Γc : Env} {env : Spec.VEnv} {lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd cur i idxK ngC lh ln unP domP bdP : BitVec 64}
    {isK' hasLE' teC : BitVec 32} {sc : List UInt8}
    {par minors added rulesArr ta ti ui bu uv vv xs idxArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {parFids idxFids : List LkName} {parDomEs idxDomEs : List LkExpr}
    {F : Mem 64 → Prop} {Q : Post [i32]} {k : Nat}
    {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hBodyNotPi :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ d b, vd.shiftRec (.sort resLvl) ≠ .forallE d b)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = idxK.toNat) (hIdxDL : idxDomEs.length = idxK.toNat)
    (hParIdxNd : (parFids ++ idxFids).Nodup)
    (hiGeP : nparams.toNat ≤ i.toNat) (hIdxLt : idxK.toNat < nindices.toNat)
    (hiIdx : nparams.toNat ≤ i.toNat → i.toNat = nparams.toNat + idxK.toNat)
    (hngB : ngC.toNat + (nindices.toNat - idxK.toNat) + 2 +
      lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hCurNe : cur ≠ 0#64)
    (hCurL : LiveExprIn H cur (.forallE un domE bdE bi))
    (hcPi : LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (hBdL : LiveExprIn H bdP bdE)
    (eBd : TwoZoneEdge H LkPersistMap.empty cur bdP)
    (hCurPiS : v2ObsIsPiSort (.forallE un domE bdE bi) = true)
    (hCurLc : (LkExpr.forallE un domE bdE bi).structLooseBVarRange = 0)
    (hCurTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let teleRec := (params ++ indices).map vd.shiftRec
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams .empty (parFids.take (min i.toNat params.length) ++ idxFids)
          (teleRec.take i.toNat))
        (.forallE un domE bdE bi)
        (VExpr.foralls (teleRec.drop i.toNat) (vd.shiftRec (.sort resLvl))))
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hCd : v2ObsLctxAllCdecl H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ngC H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td)
    (hPar : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[j]'(by omega)) (parDomEs[j]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[j]'hjl))
    (hIdx : ∀ j (_hj : j < idxK.toNat) (hjl : j < idxArr.length) (hjf : j < idxFids.length)
        (hjd : j < idxDomEs.length),
      LiveExprIn H (idxArr[j]'hjl) (.fvar (idxFids[j]'hjf)) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[j]'hjf) (idxDomEs[j]'hjd) ∧
      HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)) (idxArr[j]'hjl))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfterArg :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      let teleRec := (params ++ indices).map vd.shiftRec
      let Rkeep := v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)
      let RkeepE := bagAdd ed.bag Rkeep
      ∀ (idxK' argFv ng' lh' ln' : BitVec 64)
        (idxArr' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (argFid : LkName)
        (idxFids' : List LkName) (idxDomEs' : List LkExpr) (m2 : Mem 64),
        (i.toNat + 1 ≤ nparams.toNat + nindices.toNat) →
        (i.toNat + 1 < nparams.toNat → idxK'.toNat = 0) →
        (nparams.toNat ≤ i.toNat + 1 → i.toNat + 1 = nparams.toNat + idxK'.toNat) →
        idxArr'.length = 16 → idxFids'.length = idxK'.toNat → idxDomEs'.length = idxK'.toNat →
        (parFids ++ idxFids').Nodup →
        ng'.toNat + (nindices.toNat - idxK'.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
        LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H' →
        (∀ p, HeapReach H (rcSupp Rkeep) p →
          HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
            (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) p) →
        (∃ sc, LkTwoZoneCtor H' LkPersistMap.empty cur 7 [unP, domP, bdP] sc) →
        LiveExprIn H' bdP bdE → LiveExprIn H' argFv (.fvar argFid) →
        HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
          (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) argFv →
        (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
          LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
          v2ObsLctxFvarTy H' lctxN' (parFids[j]'(by omega)) (parDomEs[j]'(by omega)) ∧
          HeapReach H' (rcSupp Rbase) (par[j]'hjl)) →
        (∀ j (_hj : j < idxK'.toNat) (hjl : j < idxArr'.length) (hjf : j < idxFids'.length)
            (hjd : j < idxDomEs'.length),
          LiveExprIn H' (idxArr'[j]'hjl) (.fvar (idxFids'[j]'hjf)) ∧
          v2ObsLctxFvarTy H' lctxN' (idxFids'[j]'hjf) (idxDomEs'[j]'hjd) ∧
          HeapReach H' (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))
            (idxArr'[j]'hjl)) →
        (∀ j (_hjf : j < idxFids'.length) (hjd : j < idxDomEs'.length) (hji : j < idxsRec.length),
          (idxDomEs'[j]'hjd).structLooseBVarRange = 0 ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
              (idxFids'.take j) (idxsRec.take j))
            (idxDomEs'[j]'hjd) (idxsRec[j]'hji)) →
        v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td →
        v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar argFid] false) = true →
        (bdE.instantiatePure 0 [.fvar argFid] false).structLooseBVarRange = 0 →
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take (min (i.toNat + 1) params.length) ++ idxFids')
            (teleRec.take (i.toNat + 1)))
          (bdE.instantiatePure 0 [.fvar argFid] false)
          (VExpr.foralls (teleRec.drop (i.toNat + 1)) (vd.shiftRec (.sort resLvl))) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase)))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
            (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
                idxArr' added rulesArr F))) m2 →
        V2IndObsEnvTableAligned m2 ed lkenv4 →
        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
          v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, argFv, ())
            (fun inst m4 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                if inst = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' 15#32 m5
                else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6 =>
                  v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                    if cur2 = 0#64 then
                      v2Rd32 (st + 164#64)
                        (fun te => v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' te) m7
                    else v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur2
                      (i + 1#64) idxK' m7) m6) m5) m4) m3) m2) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun ifv m4 =>
      if ifv = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q cur idxK 15#32 m4
      else v2Wr64 (st + 400#64 + idxK * 8#64) ifv (fun m5 =>
        v2Wr64 (st + 224#64) (idxK + 1#64) (fun m6 =>
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, ifv, ())
              (fun inst m4' =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5' =>
                  if inst = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q 0#64 (idxK + 1#64) 15#32 m5'
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6' =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                      if cur2 = 0#64 then
                        v2Rd32 (st + 164#64)
                          (fun te => v2IndDeclRecAfterIdx Γc st rt Q 0#64 (idxK + 1#64) te) m7
                      else v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur2
                        (i + 1#64) (idxK + 1#64) m7) m6') m5') m4') m3) m6) m5) m4) m := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let idxsRec := indices.map vd.shiftRec
  let teleRec := (params ++ indices).map vd.shiftRec
  let Ridx := bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase
  let Rkeep := v2ObsRecRkeep lh ngPfx Ridx
  let RkeepE := bagAdd ed.bag Rkeep
  have hPreNg := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
    (bagAdd (v2BagOfOptPtr cur) Ridx)) (fun q => by simp only [Ridx, bagAdd]; omega) hPre
  refine v2Obs_bm_mkLocalForExact_step hMkLoc hst192 (by omega) hPfx hSlot hCd hFrL hNdL
    hRdy hCurL
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega))
    hPreNg fun ifv lh' ln' ng' H' lctxN' m4 hLe04 hng' hSlot' hCd' hFrL' hNdL' hRdy'
      _ hIfvNe hPre4 => ?_
  by_cases hifv0 : ifv = 0#64
  · rw [ite_eq_left hifv0]
    have hPre4' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr ngPfx) Ridx))
      (fun q => by
        subst hifv0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre4
    exact v2Obs_p5_decOpt_step hDec hPre4' fun _ m5 _ _ => by
      rw [ite_eq_left (by decide)]; exact hErrQ 15#32 m5 (by decide)
  · rw [ite_eq_right hifv0]
    obtain ⟨_, hIfvL, hPush', _, hIfvTy, hFreshIfv⟩ := hIfvNe hifv0
    let ifvFid : LkName := .num pfxNm ngC.toNat
    have hIdxArrLt : idxK.toNat < idxArr.length := by omega
    have hOffIdx : BitVec.ofNat 64 (idxK.toNat * 8) = idxK * 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : idxK.toNat * 8 < 2 ^ 64)]
    obtain ⟨RsI, hSI1, hSI2⟩ := v2Obs_array64_split_idx idxArr (st + 400#64) idxK.toNat
      hIdxArrLt ifv
    have hm4u := hPre4.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      v2RecBuildExtraMem v2RecFullExtraMem at hm4u
    rw [hSI1, hOffIdx] at hm4u
    refine ⟨idxArr[idxK.toNat]'hIdxArrLt, _, by fperm hm4u, fun m5 hm5 => ?_⟩
    refine ⟨idxK, _, by fperm hm5, fun m6 hm6 => ?_⟩
    have hIdxK1 : (idxK + 1#64).toNat = idxK.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let idxArr' := idxArr.set idxK.toNat ifv
    let Ridx' := bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat idxArr') Rbase
    let Rkeep' := v2ObsRecRkeep lh' ngPfx Ridx'
    have hBagEq : bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx') =
        bagAdd (v2BagOfOptPtr ifv) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfOptPtr cur) Ridx)) := by
      dsimp only [Ridx', Ridx, idxArr']
      rw [hIdxK1, v2Obs_p5_bagArr_set_append hIdxArrLt]
      funext q; simp only [bagAdd]; omega
    have hPre4Reb := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
      (fun q => (congrFun hBagEq q).symm) hPre4
    have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' (idxK + 1#64)
              0#64 nAdd idxArr' added rulesArr F))) m6 :=
      v2_rec_full_tcPre_upd (nIdx2 := idxK + 1#64) (idx2 := idxArr')
        rfl rfl rfl rfl rfl rfl rfl rfl (by simp [idxArr']) rfl rfl
        hPre4Reb hPre4Reb.2.2.2.2.2.2.2.1 hPre4Reb.2.2.2.2.2.2.2.2.1
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              v2RecFullExtraMem; dsimp only [idxArr']; rw [hSI2, hOffIdx]; fperm hm6)
    have hLe04E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H' :=
      hLe04.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLift04 : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach H' (rcSupp Rkeep') p :=
      v2Obs_p5_lift_lctx_push (fun q hq => by
        have hSub : v2BagOfArrPrefix idxK.toNat idxArr q ≤
            v2BagOfArrPrefix (idxK + 1#64).toNat idxArr' q := by
          dsimp only [idxArr']; rw [hIdxK1, v2Obs_p5_bagArr_set_append hIdxArrLt]
          simp only [bagAdd]; omega
        simp only [Ridx', Ridx, rcSupp, bagAdd] at hq ⊢; omega)
        hPre.2.2.2.2.2.2.2.1 hPush' hPre6.2.2.2.2.2.2.2.1
        (hLe04E.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
    have hLiftTy04 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
        v2ObsLctxFvarTy H' lctxN' f tyE := fun f tyE hty =>
      v2Obs_p5_lctxFvarTy_push hLe04E hPre.2.2.2.2.2.2.2.1 (fun hne =>
        heapReach_mono_roots (fun q hq => by
          simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (wp5_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)) hPush' hty
    have hIfvNotOld : ifvFid ∉ parFids ++ idxFids := by
      intro hmem
      rcases List.mem_append.mp hmem with hP | hI
      · obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hP
        exact hFreshIfv _ _ (hPar j (by omega) (by omega)).2.1 hEq
      · obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hI
        exact hFreshIfv _ _ (hIdx j (by omega) (by omega) (by omega) (by omega)).2.1 hEq
    have hParIdxNd' : (parFids ++ (idxFids ++ [ifvFid])).Nodup := by
      have hPerm : (parFids ++ (idxFids ++ [ifvFid])).Perm (ifvFid :: (parFids ++ idxFids)) := by
        rw [← List.append_assoc]; exact List.perm_append_singleton ifvFid (parFids ++ idxFids)
      exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hIfvNotOld, hParIdxNd⟩)
    have hiEqPI : i.toNat = params.length + idxK.toNat := by have := hiIdx hiGeP; omega
    have hMinEqP : min i.toNat params.length = params.length := Nat.min_eq_right (by omega)
    have hParTake : parFids.take (min i.toNat params.length) = parFids := by
      rw [hMinEqP, List.take_of_length_le (by omega)]
    obtain ⟨hiTele, hDomLc, hDomTr, hInstTr0⟩ := wp5_trExprS_foralls_step hCurLc hCurTr
      hBodyNotPi (wp5_pushLams_fresh (by rw [hParTake]; exact hIfvNotOld))
    have hTeleEq : teleRec = paramsRec ++ idxsRec := by
      simp [teleRec, paramsRec, idxsRec, List.map_append]
    have hTeleGet : teleRec[i.toNat]'hiTele = idxsRec[idxK.toNat]'(by simp [idxsRec]; omega) := by
      have h1 : (paramsRec ++ idxsRec)[params.length + idxK.toNat]'(by
          simp [paramsRec, idxsRec]; omega) =
          idxsRec[idxK.toNat]'(by simp [idxsRec]; omega) := by
        rw [List.getElem_append_right (by simp [paramsRec])]; simp [paramsRec]
      simp only [hTeleEq, hiEqPI]; exact h1
    have hCtxPrevEq :
        v2ObsPushLams .empty (parFids.take (min i.toNat params.length) ++ idxFids)
          (teleRec.take i.toNat) =
        v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
          idxFids (idxsRec.take idxK.toNat) := by
      have h1 : (paramsRec ++ idxsRec).take (params.length + idxK.toNat) =
          paramsRec ++ idxsRec.take idxK.toNat := by
        rw [List.take_append, List.take_of_length_le (by simp [paramsRec])]; simp [paramsRec]
      rw [hParTake, hTeleEq, hiEqPI, h1,
        v2ObsPushLams_append .empty (by simp [paramsRec, hParFL])]
    have hCtxNextEq : (v2ObsPushLams .empty
        (parFids.take (min i.toNat params.length) ++ idxFids) (teleRec.take i.toNat)).pushLam
        (some ifvFid) (teleRec[i.toNat]'hiTele) =
        v2ObsPushLams .empty
          (parFids.take (min (i.toNat + 1) params.length) ++ (idxFids ++ [ifvFid]))
          (teleRec.take (i.toNat + 1)) := by
      rw [Nat.min_eq_right (by omega : params.length ≤ i.toNat + 1),
        List.take_of_length_le (by omega : parFids.length ≤ params.length),
        hParTake, List.take_succ_eq_append_getElem hiTele, ← List.append_assoc,
        v2ObsPushLams_append .empty (by
          simp only [List.length_append, List.length_take, hParFL, hIdxFL]; omega)]
      rfl
    have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur) Ridx)))))) cur :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
        omega)
    have hAl6 := v2Obs_al_of_tcPre hPre hPre6 (hLe04E.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
    have hNgB6 : ng'.toNat + (nindices.toNat - (idxK + 1#64).toNat) + 2 +
        lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF := by
      rcases hng' with rfl | rfl
      · omega
      · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hIdxArrLen' : idxK.toNat < idxArr'.length := by simp [idxArr', hIdxArrLt]
    have hIdxSetSelf : idxArr'[idxK.toNat]'hIdxArrLen' = ifv := List.getElem_set_self hIdxArrLen'
    exact hAfterArg (idxK + 1#64) ifv ng' lh' ln' idxArr' lctxN' H' ifvFid
      (idxFids ++ [ifvFid]) (idxDomEs ++ [domE]) m6 (by omega) (fun h => by omega)
      (fun _ => by omega) (by simp [idxArr', hidxL]) (by simp [hIdxFL, hIdxK1])
      (by simp [hIdxDL, hIdxK1]) hParIdxNd' hNgB6 hLe04E hLift04
      ⟨_, lkTwoZoneCtor_monoOn hLe04.to_lkHeapMonoOn hCurR0 hcPi⟩
      (liveExprIn_mono_on hLe04 (heapClosed_reach H _) (TwoZoneReach.step hCurR0 eBd) hBdL)
      hIfvL (TwoZoneReach.root (by
        have hpos := v2Obs_bagOfArrPrefix_pos (n := (idxK + 1#64).toNat)
          (by omega) hIdxArrLen' (by rw [hIdxSetSelf]; exact hifv0)
        rw [hIdxSetSelf] at hpos; simp only [v2ObsRecRkeep, rcSupp, bagAdd]; omega))
      (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hPar j hj hjl
        ⟨liveExprIn_mono_on hLe04E (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
            simp only [RkeepE, Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         hLiftTy04 _ _ hTy, heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe04E.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [RkeepE, Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
      (fun j hj hjl _ _ => by
        by_cases hjlt : j < idxK.toNat
        · have hget : idxArr'[j]'hjl = idxArr[j]'(by simp [idxArr'] at hjl; exact hjl) :=
            List.getElem_set_ne (by omega) hjl
          obtain ⟨hL, hTy, hR⟩ :=
            hIdx j hjlt (by simp [idxArr'] at hjl; exact hjl) (by omega) (by omega)
          rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact ⟨liveExprIn_mono_on hLe04E (heapClosed_reach H _) (heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE, Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
           hLiftTy04 _ _ hTy, heapReach_mono_roots (fun q hq => by
             have hSub : v2BagOfArrPrefix idxK.toNat idxArr q ≤
                 v2BagOfArrPrefix (idxK + 1#64).toNat idxArr' q := by
               dsimp only [idxArr']; rw [hIdxK1, v2Obs_p5_bagArr_set_append hIdxArrLt]
               simp only [bagAdd]; omega
             simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) (hLe04E.anti fun _ =>
              heapReach_mono_roots fun q hq => by
                simp only [RkeepE, Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (fun _ hq => TwoZoneReach.root hq) _ hR)⟩
        · have hjeq : j = idxK.toNat := by omega
          subst hjeq; have hget : idxArr'[idxK.toNat]'hjl = ifv := List.getElem_set_self hjl
          rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [hIdxFL, hIdxDL, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hIfvL, hIfvTy, TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos (n := (idxK + 1#64).toNat)
              (by omega) hjl (by rw [hget]; exact hifv0)
            rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)⟩)
      (fun j hjf hjd hji => by
        by_cases hjlt : j < idxK.toNat
        · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
          exact hIdxTr j (by omega) (by omega) hji
        · have hjeq : j = idxK.toNat := by simp [hIdxFL] at hjf; omega
          subst hjeq; rw [List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega), List.getElem_append_right (by omega)]
          simp only [hIdxDL, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hDomLc, hCtxPrevEq ▸ hTeleGet ▸ hDomTr⟩)
      hSlot' hCd' hFrL' hNdL' hRdy' (v2Obs_isPiSort_instPure hCurPiS)
      (Nat.eq_zero_of_le_zero (wp5_instPure_bvarRange_le ifvFid _ bdE 0 0 (by
        simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc; omega)))
      (hCtxNextEq ▸ hInstTr0) hPre6 hAl6

private theorem wp5_idxLoop_walk
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd : BitVec 64}
    {isK' hasLE' : BitVec 32}
    {par minors added rulesArr : List (BitVec 64)}
    {ed : LkDecodeEnvData} {Rbase : Bag}
    {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm : LkName}
    {parFids : List LkName} {parDomEs : List LkExpr} {elimU : LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true)
    (hNonZ : lkNameToVName lkIt.name ≠ vNameNatZero)
    (hNonS : lkNameToVName lkIt.name ≠ vNameNatSucc)
    (hNonStr : lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosAll :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (hminL : minors.length = 64)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : ∀ (lhF lnF ngF mCF nMinF tmpFvF mMajF recTy : BitVec 64) (teF : BitVec 32)
      (taF minorsF tiF uiF buF uvF vvF xsF idxArrF lctxNF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData)
      (RbaseF : Bag) (recTyE : LkExpr) (mCFid : LkName) (mF : Mem 64),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let RkeepF := v2ObsRecRkeep lhF ngPfx RbaseF
      nMinF.toNat = lkIt.ctors.length →
      taF.length = 32 → minorsF.length = 64 → tiF.length = 16 → uiF.length = 16 →
      buF.length = 64 → uvF.length = 64 → vvF.length = 64 → xsF.length = 32 →
      idxArrF.length = 16 →
      ngF.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
      LiveLpsIn HF lparams lps → HeapReach HF (rcSupp RkeepF) lparams →
      LiveNameIn HF indName lkIt.name → HeapReach HF (rcSupp RkeepF) indName →
      LiveExprIn HF ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach HF (rcSupp RkeepF) ic →
      LkListRealizes HF LkPersistMap.empty (LkConstructor.Realizes HF LkPersistMap.empty)
        lkIt.ctors ctors → HeapReach HF (rcSupp RkeepF) ctors →
      LiveNameIn HF ngPfx pfxNm →
      LiveNameIn HF rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach HF (rcSupp RkeepF) rn →
      LiveLevelsIn HF lv (lps.map LkLevel.param) → HeapReach HF (rcSupp RkeepF) lv →
      LiveExprIn HF mCF (.fvar mCFid) → HeapReach HF (rcSupp RkeepF) mCF →
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
        ∃ fid, LiveExprIn HF (par[k]'hkl) (.fvar fid) ∧
          HeapReach HF (rcSupp RkeepF) (par[k]'hkl)) →
      (∀ k (_hk : k < nMinF.toNat) (hkl : k < minorsF.length),
        ∃ fid, LiveExprIn HF (minorsF[k]'hkl) (.fvar fid) ∧
          HeapReach HF (rcSupp RkeepF) (minorsF[k]'hkl)) →
      recTy ≠ 0#64 → LiveExprIn HF recTy recTyE →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn HF elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn HF elimLvl (.param uNm) ∧
        HeapReach HF (rcSupp RkeepF) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt))) →
      v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HF extF ed tdF lctxNF
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) RbaseF))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par taF
          (v2RecBuildExtraMem st lv rn mCF nMinF tmpFvF minorsF tiF uiF buF uvF vvF xsF
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMajF nAdd
              idxArrF added rulesArr F))) mF →
      V2IndObsEnvTableAligned mF ed lkenv4 →
      v2ObsEnvSlotsMatch HF ed lkenv4 →
      v2IndDeclRecAfterRecTy (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        st rt Q recTy mF) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let idxsRec := indices.map vd.shiftRec
    let teleRec := (params ++ indices).map vd.shiftRec
    ∀ (k : Nat) (cur i idxK ngC lh ln : BitVec 64) (teC : BitVec 32)
      (ta ti ui bu uv vv xs idxArr lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (curE : LkExpr) (idxFids : List LkName) (idxDomEs : List LkExpr) (m : Mem 64),
      let curFids := parFids.take (min i.toNat params.length) ++ idxFids
      (nparams.toNat + nindices.toNat - i.toNat) + 1 ≤ k →
      i.toNat ≤ nparams.toNat + nindices.toNat →
      (i.toNat < nparams.toNat → idxK.toNat = 0) →
      (nparams.toNat ≤ i.toNat → i.toNat = nparams.toNat + idxK.toNat) →
      ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
      uv.length = 64 → vv.length = 64 → xs.length = 32 → idxArr.length = 16 →
      idxFids.length = idxK.toNat → idxDomEs.length = idxK.toNat →
      (parFids ++ idxFids).Nodup →
      ngC.toNat + (nindices.toNat - idxK.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      v2ObsIsPiSort curE = true → curE.structLooseBVarRange = 0 →
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams .empty curFids (teleRec.take i.toNat))
        curE (VExpr.foralls (teleRec.drop i.toNat) (vd.shiftRec (.sort resLvl))) →
      LiveLpsIn H lparams lps →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lparams →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ic →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
        lkIt.ctors ctors →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ctors →
      LiveNameIn H ngPfx pfxNm →
      v2ObsEnvSlotsMatch H ed lkenv4 → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ngC H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) rn →
      LiveLevelsIn H lv (lps.map LkLevel.param) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lv →
      (∀ j (hj : j < nparams.toNat) (hjl : j < par.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
        v2ObsLctxFvarTy H lctxN (parFids[j]'(by omega)) (parDomEs[j]'(by omega)) ∧
        HeapReach H (rcSupp Rbase) (par[j]'hjl)) →
      (∀ j (_hj : j < idxK.toNat) (hjl : j < idxArr.length) (hjf : j < idxFids.length)
          (hjd : j < idxDomEs.length),
        LiveExprIn H (idxArr[j]'hjl) (.fvar (idxFids[j]'hjf)) ∧
        v2ObsLctxFvarTy H lctxN (idxFids[j]'hjf) (idxDomEs[j]'hjd) ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase))
          (idxArr[j]'hjl)) →
      (∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji)) →
      ((hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
          LiveLevelIn H elimLvl .zero) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
          Rbase))) elimLvl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
              idxArr added rulesArr F))) m →
      V2IndObsEnvTableAligned m ed lkenv4 →
      v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur i idxK m := by
  dsimp only
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let idxsRec := indices.map vd.shiftRec
  let teleRec := (params ++ indices).map vd.shiftRec
  have hBodyNotPi : ∀ d b, vd.shiftRec (.sort resLvl) ≠ .forallE d b := by
    intro d b; unfold VInductDecl.shiftRec; split <;> simp [VExpr.instL]
  have hL12 := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hTag : Γc.Has "lk_obj_tag" lkObjTagSpec := hL12.1.2.2.2.1
  have hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec := hL12.1.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hL12.1.2.2.2.2.2.2.1
  have hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec :=
    hL12.2.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec :=
    v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro cur i idxK ngC lh ln teC ta ti ui bu uv vv xs idxArr lctxN H ext td curE
      idxFids idxDomEs m hk hiLe hiPar hiIdx htaL htiL huiL hbuL huvL hvvL hxsL hidxL
      hIdxFL hIdxDL hParIdxNd hngB hCurNe hCurL hCurPiS hCurLc hCurTr hLps hLpsR hIndNm hIndNmR
      hIc hIcR hCtors hCtorsR hPfx hSlot hCd hFrL hNdL hRdy hRn hRnR hLv hLvR hPar hIdx hIdxTr
      hElim hPre hAl
    let Ridx := bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase
    let Rkeep := v2ObsRecRkeep lh ngPfx Ridx
    let RkeepE := bagAdd ed.bag Rkeep
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨_, _, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hCurL
    obtain ⟨hdrC, _, htgC, _, _, hmHdrC⟩ := liveCtor_sep hLh hcCur
    unfold v2IndDeclRecIdxLoop
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun tag m1 => tag = BitVec.ofNat 32 tg ∧ m1 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcCur.2.1]; decide)]
          exact ⟨hdrC, _, by fperm hmHdrC,
            BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, htgC]), rfl⟩))
      fun tag m1 ⟨htag, hm1⟩ => ?_
    cases htag; cases hm1
    have hRunDone : ∀ (rcD : BitVec 32),
        v2IndDeclRecAfterIdx Γc st rt Q cur idxK rcD m := fun rcD =>
      v2LiveCore_pass5a_motive_walk (Rbase := Ridx) (lpsRec := lpsRec)
        (parFids := parFids) (idxFids := idxFids) (parDomEs := parDomEs) (idxDomEs := idxDomEs)
        (elimU := elimU) deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSem4 hEnvIndCl
        hClean4 hNonZ hNonS hNonStr hPosAll hst192 hst2352 hst2480 hnpLe hniLe hParEq hIdxEq
        hctLe hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL hidxL hParFL hParDL hIdxFL hIdxDL
        hParIdxNd (by omega) hArOk hLps hLpsR hIndNm hIndNmR hIc hIcR hCtors hCtorsR hPfx
        hSlot hCd hFrL hNdL hRdy hRn hRnR hLv hLvR
        (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hPar j hj hjl
          ⟨hL, hTy, heapReach_mono_roots (fun q hq => by
            simp only [Ridx, rcSupp, bagAdd] at hq ⊢; omega) hR⟩)
        (fun j hj hjl => hIdx j hj hjl (by omega) (by omega))
        hElim hParTr hIdxTr hPre hAl hErrQ
        (fun lhF lnF ngF mCF nMinF tmpFvF mMajF recTy teF taF minorsF tiF uiF buF uvF vvF xsF
          lctxNF HF extF tdF RbaseF recTyE mCFid mF hnMinF htaF hminF htiF huiF hbuF huvF hvvF
          hxsF =>
          hAfter lhF lnF ngF mCF nMinF tmpFvF mMajF recTy teF taF minorsF tiF uiF buF uvF vvF xsF
            idxArr lctxNF HF extF tdF RbaseF recTyE mCFid mF hnMinF htaF hminF htiF huiF hbuF
            huvF hvvF hxsF hidxL)
    by_cases htgNe : BitVec.ofNat 32 tg ≠ 7#32
    · rw [ite_eq_left htgNe]; exact hRunDone 0#32
    · rw [ite_eq_right htgNe]
      have htg7 : tg = 7 := by
        have hlt : tg < 256 := by rw [← htgC]; exact hdrC.tag.isLt
        have h1 := congrArg BitVec.toNat (Classical.not_not.mp htgNe)
        simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
      obtain ⟨un, domE, bdE, bi, hCurEq⟩ := v2Obs_liveExprIn_tag7_s1 hCurL (htg7 ▸ hcCur)
      subst hCurEq
      have hCurL0 : LiveExprIn H cur (.forallE un domE bdE bi) := hCurL
      rcases hCurL with ⟨unP, domP, bdP, hcPi, _, _, hBdL⟩
      have ⟨eBd, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
      have hAfterArg : ∀ (idxK' argFv ng' lh' ln' : BitVec 64)
          (idxArr' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (argFid : LkName)
          (idxFids' : List LkName) (idxDomEs' : List LkExpr) (m2 : Mem 64),
          (i.toNat + 1 ≤ nparams.toNat + nindices.toNat) →
          (i.toNat + 1 < nparams.toNat → idxK'.toNat = 0) →
          (nparams.toNat ≤ i.toNat + 1 → i.toNat + 1 = nparams.toNat + idxK'.toNat) →
          idxArr'.length = 16 →
          idxFids'.length = idxK'.toNat → idxDomEs'.length = idxK'.toNat →
          (parFids ++ idxFids').Nodup →
          ng'.toNat + (nindices.toNat - idxK'.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
          LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H' →
          (∀ p, HeapReach H (rcSupp Rkeep) p →
            HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
              (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) p) →
          (∃ sc, LkTwoZoneCtor H' LkPersistMap.empty cur 7 [unP, domP, bdP] sc) →
          LiveExprIn H' bdP bdE → LiveExprIn H' argFv (.fvar argFid) →
          HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
            (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) argFv →
          (∀ j (hj : j < nparams.toNat) (hjl : j < par.length),
            LiveExprIn H' (par[j]'hjl) (.fvar (parFids[j]'(by omega))) ∧
            v2ObsLctxFvarTy H' lctxN' (parFids[j]'(by omega)) (parDomEs[j]'(by omega)) ∧
            HeapReach H' (rcSupp Rbase) (par[j]'hjl)) →
          (∀ j (_hj : j < idxK'.toNat) (hjl : j < idxArr'.length) (hjf : j < idxFids'.length)
              (hjd : j < idxDomEs'.length),
            LiveExprIn H' (idxArr'[j]'hjl) (.fvar (idxFids'[j]'hjf)) ∧
            v2ObsLctxFvarTy H' lctxN' (idxFids'[j]'hjf) (idxDomEs'[j]'hjd) ∧
            HeapReach H' (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))
              (idxArr'[j]'hjl)) →
          (∀ j (_hjf : j < idxFids'.length) (hjd : j < idxDomEs'.length) (hji : j < idxsRec.length),
            (idxDomEs'[j]'hjd).structLooseBVarRange = 0 ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec
              (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
                (idxFids'.take j) (idxsRec.take j))
              (idxDomEs'[j]'hjd) (idxsRec[j]'hji)) →
          v2ObsEnvSlotsMatch H' ed lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
          v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
          v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed lctxN' td →
          v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar argFid] false) = true →
          (bdE.instantiatePure 0 [.fvar argFid] false).structLooseBVarRange = 0 →
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams .empty (parFids.take (min (i.toNat + 1) params.length) ++ idxFids')
              (teleRec.take (i.toNat + 1)))
            (bdE.instantiatePure 0 [.fvar argFid] false)
            (VExpr.foralls (teleRec.drop (i.toNat + 1)) (vd.shiftRec (.sort resLvl))) →
          v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase)))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
              (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
                  idxArr' added rulesArr F))) m2 →
          V2IndObsEnvTableAligned m2 ed lkenv4 →
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, argFv, ())
              (fun inst m4 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                  if inst = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' 15#32 m5
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                      if cur2 = 0#64 then
                        v2Rd32 (st + 164#64)
                          (fun te => v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' te) m7
                      else v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur2
                        (i + 1#64) idxK' m7) m6) m5) m4) m3) m2 := by
        intro idxK' argFv ng' lh' ln' idxArr' lctxN' H' argFid idxFids' idxDomEs' m2
          hiLe' hiPar' hiIdx' hidxL' hIdxFL' hIdxDL' hNd' hngB' hLe0' hLift0' hPi' hBdL'
          hArgL' hArgR' hPar' hIdx' hIdxTr' hSlot' hCd' hFrL' hNdL' hRdy' hBdPiS' hBdLc' hInstTr'
          hPre' hAl'
        exact wp5_afterArg_walk hGet hDec hInst
          (v2Obs_whnfInertAt_of_canon deps api hL2Sub ro pfxNm ng' rt pool hL1Le hB128)
          hnpLe hniLe hParEq hIdxEq htaL htiL huiL hbuL huvL hvvL hxsL hidxL' hParFL hParDL
          hIdxFL' hIdxDL' hNd' hk hiLe' hiPar' hiIdx' hngB' hCurNe rfl hLe0' hLift0' hLps hLpsR
          hIndNm hIndNmR hIc hIcR hCtors hCtorsR hPfx
          (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega))
          hRn hRnR hLv hLvR hPar' hElim hPi' hBdL' hArgL' hArgR'
          (fun j hj hjl => hIdx' j hj hjl (by omega) (by omega)) hIdxTr' hSlot' hCd' hFrL' hNdL'
          hRdy' hBdPiS' hBdLc' hInstTr' hPre' hAl' hErrQ ih
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
            v2RecBuildExtraMem v2RecFullExtraMem at hm0; fperm hm0), ?_⟩
      dsimp only
      by_cases hultP : i.ult nparams = true
      · rw [ite_eq_left hultP]
        have hiLtP : i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hultP
        have hiLtArr : i.toNat < par.length := by omega
        have hIdx0 : idxK.toNat = 0 := hiPar hiLtP
        have hIdxFEmpty : idxFids = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hSpP := array64_split_idx (a := st + 272#64) (xs := par) (i := i.toNat) hiLtArr
          (by omega) (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm0; fperm hm0)
        rw [show BitVec.ofNat 64 i.toNat = i from by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hSpP
        obtain ⟨hParL, _, hParR⟩ := hPar i.toNat hiLtP hiLtArr
        have hParNd : parFids.Nodup := (List.nodup_append.mp hParIdxNd).1
        have hNotInTake : parFids[i.toNat]'(by omega) ∉
            parFids.take (min i.toNat params.length) ++ idxFids := by
          rw [hIdxFEmpty, List.append_nil, Nat.min_eq_left (by omega)]
          intro hmem
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
          simp only [List.length_take, Nat.min_eq_left (by omega : i.toNat ≤ parFids.length)] at hj
          rw [List.getElem_take] at heq
          have hne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hParNd)
            j i.toNat (by omega) (by omega) (by omega)
          exact hne heq
        obtain ⟨hiTele, _, _, hInstTr0⟩ := wp5_trExprS_foralls_step hCurLc hCurTr hBodyNotPi
          (wp5_pushLams_fresh hNotInTake)
        have hCtxEq : (v2ObsPushLams .empty (parFids.take (min i.toNat params.length) ++ idxFids)
              (teleRec.take i.toNat)).pushLam (some (parFids[i.toNat]'(by omega)))
              (teleRec[i.toNat]'hiTele) =
            v2ObsPushLams .empty (parFids.take (min (i.toNat + 1) params.length) ++ idxFids)
              (teleRec.take (i.toNat + 1)) := by
          rw [hIdxFEmpty, List.append_nil, List.append_nil,
            Nat.min_eq_left (by omega : i.toNat ≤ params.length),
            Nat.min_eq_left (by omega : i.toNat + 1 ≤ params.length),
            List.take_succ_eq_append_getElem (by omega : i.toNat < parFids.length),
            List.take_succ_eq_append_getElem hiTele,
            v2ObsPushLams_append .empty (by simp [hParFL]; omega)]
          rfl
        exact ⟨par[i.toNat]'hiLtArr, _, by fperm hSpP,
          hAfterArg idxK (par[i.toNat]'hiLtArr) ngC lh ln idxArr lctxN H
            (parFids[i.toNat]'(by omega)) idxFids idxDomEs m
            (by omega) (fun _ => hIdx0) (fun h => by omega)
            hidxL hIdxFL hIdxDL hParIdxNd hngB (LkHeapLeOn.refl _ H) (fun _ hp => hp)
            ⟨_, hcPi⟩ hBdL hParL
            (heapReach_mono_roots (fun q hq => by
              simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hParR)
            hPar hIdx hIdxTr hSlot hCd hFrL hNdL hRdy (v2Obs_isPiSort_instPure hCurPiS)
            (Nat.eq_zero_of_le_zero (wp5_instPure_bvarRange_le (parFids[i.toNat]'(by omega)) _
              bdE 0 0 (by
              simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc; omega)))
            (hCtxEq ▸ hInstTr0) hPre hAl⟩
      · rw [ite_eq_right hultP]
        have hiGeP : nparams.toNat ≤ i.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq, not_lt] at hultP; exact hultP
        refine ⟨nindices, _, (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm0; fperm hm0), ?_⟩
        dsimp only
        by_cases hultI : idxK.ult nindices = false
        · rw [ite_eq_left hultI]; exact hRunDone 13#32
        · rw [ite_eq_right hultI]
          have hIdxLt : idxK.toNat < nindices.toNat := by
            cases hb : idxK.ult nindices
            · exact absurd hb hultI
            · simpa [BitVec.ult, decide_eq_true_eq] using hb
          exact wp5_idxLoop_idx_branch hDec hMkLoc hBodyNotPi hst192 hnpLe hniLe hParEq hIdxEq
            hparL hidxL hParFL hParDL hIdxFL hIdxDL hParIdxNd hiGeP hIdxLt hiIdx hngB hCurNe hCurL0
            hcPi hBdL eBd hCurPiS hCurLc hCurTr hPfx hSlot hCd hFrL hNdL hRdy hPar hIdx hIdxTr hPre
            hAl hErrQ hAfterArg

private theorem wp5_unpack_scratch
    {st rt pool envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx'
      lh' ln' ic' nindices lv' rl' rn' elimLvl' nAdd4 : BitVec 64}
    {isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32}
    {par' ta' seen' added4 idx0 min0 lctxN' : List (BitVec 64)}
    {H4 : LkHeapMap} {ext4 : AllocMap} {envData4 : LkDecodeEnvData} {td4 : LkDecodeTcStateData}
    {rest : Bag} {F0 : Mem 64 → Prop} {m4 : Mem 64}
    (hPre4 : v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H4 ext4 envData4 td4 lctxN'
      (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
        (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl' ⋆
           cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
           cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
           cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 nAdd4 0#64 idx0 min0 added4 seen' F0))) m4) :
    ∃ (ti0 ui0 bu0 uv0 vv0 xs0 ra0 : List (BitVec 64)),
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧ ra0.length = 64 ∧
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H4 ext4 envData4 td4 lctxN'
        (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfOptPtr elimLvl')
            (bagAdd (v2BagOfArrPrefix nparams.toNat par')
              (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
                (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2RecBuildExtraMem st lv' rn' 0#64 0#64 0#64 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl' isK' hasLE' 0#64 0#64 nAdd4
              idx0 added4 ra0
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 112#64) rl' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
               cell64 (st + 208#64) nparams ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
               cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
               cell (t := i32) (st + 160#64) isRec' ⋆ array64 (st + 1584#64) seen' ⋆ F0)))) m4 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hm4⟩ := hPre4
  let Rrest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) tmpErr' ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par' ⋆
    array64 (st + 2096#64) ta' ⋆ cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 112#64) rl' ⋆ cell64 (st + 128#64) rn' ⋆
    cell (t := i32) (st + 136#64) isNz ⋆ cell64 (st + 208#64) nparams ⋆
    cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
    cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
    cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
    cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 224#64) 0#64 ⋆
    cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
    cell64 (st + 256#64) nAdd4 ⋆ cell64 (st + 264#64) 0#64 ⋆
    array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
    array64 (st + 1040#64) added4 ⋆ array64 (st + 1584#64) seen'
  have hmScr : (v2ObsRecScratchMem st F0 ⋆
      (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext4 ⋆
       td4.mem (H4, ext4) stRaw rt pool envRaw ⋆ envData4.mem (H4, ext4) envRaw ⋆ Rrest)) m4 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
      v2ObsStage36TailMem at hm4
    dsimp only [Rrest]; fperm hm4
  obtain ⟨mS, mR, huS, hdS, ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0,
    hti, hui, hbu, huv, hvv, hxs, hra, hmS'⟩, hmR⟩ := sep_iff.mp hmScr
  let Fext := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 112#64) rl' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 160#64) isRec' ⋆ array64 (st + 1584#64) seen' ⋆ F0
  have hBagEq : bagAdd td4.bag (bagAdd envData4.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2BagOfArrPrefix nparams.toNat par') (bagAdd (v2BagOfOptPtr rn')
          (bagAdd (v2BagOfOptPtr rl') (bagAdd (v2BagOfOptPtr ic')
            (bagAdd (v2BagOfOptPtr lv') rest))))))))) =
      bagAdd td4.bag (bagAdd envData4.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr elimLvl')
          (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)))) := by
    funext q; unfold v2CtOwnedBag; simp only [bagAdd]; omega
  have hImpMem : ∀ mx, v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
        (v2RecBuildExtraMem st lv' rn' 0#64 0#64 0#64 min0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl' isK' hasLE' 0#64 0#64 nAdd4
            idx0 added4 ra0 Fext))) mx →
      v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl' ⋆
             cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
             cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
             cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 nAdd4 0#64 idx0 min0 added4 seen' F0)))
        mx := fun mx hmx => by
    have h1 : ((array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
        array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
        array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
        array64 (st + 4400#64) ra0 ⋆ F0) ⋆ Rrest) mx := by
      unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem at hmx
      dsimp only [Fext, Rrest] at hmx ⊢; fperm hmx
    have h2 : (v2ObsRecScratchMem st F0 ⋆ Rrest) mx :=
      sep_mono (fun _ ha => ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0,
        hti, hui, hbu, huv, hvv, hxs, hra, ha⟩) h1
    unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem v2ObsStage36TailMem
    dsimp only [Rrest] at h2; fperm h2
  have hSp' : v2ExtFramedSplit ext4 0#64 stRaw envRaw envData4 td4 _ :=
    v2Obs_extSplit_dom_eq b10 fun q mx hmx h0 => h0 mx (hImpMem mx hmx)
  refine ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0, hti, hui, hbu, huv, hvv, hxs, hra,
    b1, b2, b3, b4, b5, b6, b7, b8, (by rw [hBagEq]; exact b9), hSp',
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp' q c hq
      mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), ?_⟩
  have hmFull := sep_iff.mpr ⟨mS, mR, huS, hdS, hmS', hmR⟩
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
  dsimp only [Rrest] at hmFull; fperm hmFull

/-! ## 3. Master Stage-5 Compiled Closure (`v2LiveCore_stage5_declare_rec_of_canon`) -/

public section

/-- **Full Compiled Stage-5 (`lk_v2_ind_declare_rec`) Closure on Real `sfV2IndCanonPreEnv`
(`v2LiveCore_stage5_declare_rec_of_canon` — `0` `hFieldBr`, `0` `hSync`, `0` Semantic TC Hyps!):**
constructively discharges compiled `lk_v2_ind_declare_rec` (`lk_v2_ind_build_minor`,
`lk_v2_ind_is_rec_arg`, `lk_v2_ind_build_rule`, `lk_v2_ind_declare_rec`) directly from
`V2IndObsWireSt4` into `V2LiveCoreSt5` (`∃ lkenv', v2Stage6DeclOk ...`) for ALL WHNF-normal
field-bearing & recursive inductives (`False`, `True`, `Bool`, `Nat`, `Option`, `Prod`, `List`,
`Vec`, `Eq`, `W`, `Tree`, etc.)! -/
theorem v2LiveCore_stage5_declare_rec_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {vCtors : List VInductCtor} {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m4 : Mem 64} {Q4 : Post [i32]}
    (hEnvFresh : env.constants (lkNameToVName lkIt.name) = none)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hSt4 : V2IndObsWireSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
    (hMeta4 : ∀ (envRaw : BitVec 64) (H4 : LkHeapMap) (ext4 : AllocMap) (ed4 : LkDecodeEnvData)
        (R_c R_e : Mem 64 → Prop),
      (cell64 (st + 16#64) envRaw ⋆ R_c) m4 →
      sfSafeEnvInv (H4, ext4) envRaw ed4 →
      (ed4.mem (H4, ext4) envRaw ⋆ R_e) m4 →
      v2ObsEnvMetaMatch ed4 lkenv)
    (hQ4 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_declare_rec" [i64] [i32]
      (st, ()) m4 Q4 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_declare_rec" [i64] [i32]
      (st, ()) m4
      (fun r m5 => Q4 r m5 ∧ (r.1 = 0#32 →
        V2LiveCoreSt5 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
          isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m5))
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hSpec : Γc.Has "lk_v2_ind_declare_rec" (v2IndDeclareRecSpec Γc) :=
    (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.2.2.2
  refine hConj hQ4 (hSpec (st, ()) m4 _ _ ?_)
  rcases hSt4 with ⟨lkenv4_raw, hSem4_raw, hClean4_raw, hNonZ, hNonS, hNonStr, hPosAll,
    envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors, ngPfx, ngIdx',
    lh', ln', ic', nindices, lv', rl', rn', elimLvl', nAdd4,
    isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta', seen', added4,
    idx0, min0, H4, ext4, envData4, td4, lctxN', pfxNm, uRes, rest, F0, h⟩
  rcases h with ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hnAdd4,
    hparL, htaL, _, hadd4L, hidx0L, hmin0L, hngLe, hArOk, hLps4, hLpsR4, hIndNm4, hIndNmR4,
    hOrig4, hOrigR4, hCtors4, hCtorsR4, hPfx4, hRnNe, hRn4, hLvNe, hLv4, hRlNe, _, _, hIcNe,
    hIc4, _, hParOk4, hSlot4_raw, hCd4, hFrL4, hNdL4, hRdy4, hPiSort, hElNe, hElLive4, _, _, hKIff,
    _, _, hLEIff, _, hKeq, hLEeq, hPre4, hAl4_raw, hHook⟩
  rcases lkenv4_raw with ⟨cs4, qi4, tl4⟩
  let lkenv4 : LkEnv := ⟨cs4, qi4, lkenv.trustLevel⟩
  have hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB
      hasLEB := by
    rcases hSem4_raw with ⟨h1, h2, h3, h4, h5, ⟨iv, hi1, hi2, hi3, hi4⟩, h7⟩
    refine ⟨h1, h2, h3, h4, h5, ⟨iv, hi1, hi2, hi3,
      Env.QuotProofs.trExprS_mono_env (lkenv := ⟨cs4, qi4, tl4⟩) (lkenv' := lkenv4)
        ⟨fun _ _ h => h, fun _ h => h⟩ (fun _ _ h => h) hi4⟩,
      fun ci lkC vC hlk hv => let ⟨hn, cv, hc1, hc2, hc3, hc4⟩ := h7 ci lkC vC hlk hv
        ⟨hn, cv, hc1, hc2, hc3,
          Env.QuotProofs.trExprS_mono_env (lkenv := ⟨cs4, qi4, tl4⟩) (lkenv' := lkenv4)
            ⟨fun _ _ h => h, fun _ h => h⟩ (fun _ _ h => h) hc4⟩⟩
  have hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true := by
    have hIn : ∀ e, v2ObsWhnfInertOpenOn ⟨cs4, qi4, tl4⟩ e = v2ObsWhnfInertOpenOn lkenv4 e := by
      intro e; cases e <;> rfl
    have hSp : ∀ e, v2ObsPiSpineInert ⟨cs4, qi4, tl4⟩ e = v2ObsPiSpineInert lkenv4 e := by
      intro e; induction e with
      | forallE _ _ bd _ _ ih => exact ih
      | _ => exact hIn _
    have hCt : ∀ e, v2ObsCtorTypeClean ⟨cs4, qi4, tl4⟩ e = v2ObsCtorTypeClean lkenv4 e := by
      intro e; induction e with
      | forallE _ dom bd _ _ ih => simp only [v2ObsCtorTypeClean, hSp dom, ih]
      | _ => simp only [v2ObsCtorTypeClean, hIn]
    simpa only [v2ObsCtorFieldsClean, hCt] using hClean4_raw
  have hSlot4 : v2ObsEnvSlotsMatch H4 envData4 lkenv4 := hSlot4_raw
  have hAl4 : V2IndObsEnvTableAligned m4 envData4 lkenv4 := hAl4_raw
  have hMeta4' : v2ObsEnvMetaMatch envData4 lkenv4 := by
    have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
    have hM := hMeta4 envRaw H4 ext4 envData4 _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm4; fperm hm4) hPre4.2.2.2.1
      (by unfold v2IndTcSliceMem at hm4; fperm hm4)
    exact ⟨hM.1.trans hSem4.2.1.symm, hM.2⟩
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let teleRec := (params ++ indices).map vd.shiftRec
  obtain ⟨parFids, parDomEs, hParFL, hParDL, hParNd, hParEach4⟩ := hParOk4
  have hParamsWf : ∀ p ∈ params, p.LevelWF lps.length := by
    have hConst : (vd.addIndTypes env).constants vIt.name =
        some ⟨lps.length, vd.indTypeExpr vIt⟩ := by
      simp [VInductDecl.addIndTypes, vd, v2Obs_singleVd, Spec.VEnv.addConstRaw]
    have hTyWf : (vd.indTypeExpr vIt).LevelWF lps.length := (hEnvIndCl.1 _ _ hConst).1
    exact fun p hp => (wp5_foralls_levelWF hTyWf).1 p (List.mem_append_left indices hp)
  have hEnvLe : env.LE (vd.addIndTypes env) := wp5_env_le_addIndTypes rfl hEnvFresh
  have hLkMono : ∀ nm ci, lkenv.find? nm = some ci → lkenv4.find? nm = some ci := hSem4.2.2.1
  have hElPack : ∃ (lpsRec : List LkName) (elimU : LkLevel),
      ((hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl' = 1#64 ∧
          LiveLevelIn H4 elimLvl' .zero) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
          LiveLevelIn H4 elimLvl' (.param uNm))) ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec .empty lkIt.type
        (VExpr.foralls teleRec (vd.shiftRec (.sort resLvl))) ∧
      (∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp)) := by
    have hIndTr4 : TrExprS (vd.addIndTypes env) lkenv4 lps .empty lkIt.type
        (VExpr.foralls (params ++ indices) (.sort resLvl)) :=
      Env.QuotProofs.trExprS_mono_env ⟨fun _ _ h => h, fun _ h => h⟩ hLkMono
        hSem4.1.2.2.2.2.2.2.1
    have hParTr4 : ∀ k (hkf : k < parFids.length) (hkd : k < parDomEs.length)
        (hkp : k < params.length),
        TrExprS (vd.addIndTypes env) lkenv4 lps
          (v2ObsPushLams .empty (parFids.take k) (params.take k))
          (parDomEs[k]'hkd) (params[k]'hkp) := by
      intro k hkf hkd hkp
      have hTr0 := (hParEach4 k hkp (by omega) hkf hkd).2.2
      have hCtxEq : v2ObsPushLams .empty (parFids.take k) (params.take k) =
          ⟨((parFids.take k).zip (params.take k)).reverse.map
            (fun p => (some p.1, .vlam p.2))⟩ := by
        apply wp5_vlctx_ext; simp [v2ObsPushLams_entries, VLCtx.empty]
      rw [hCtxEq]; exact Env.QuotProofs.trExprS_mono_env hEnvLe hLkMono hTr0
    rcases hElLive4 with ⟨hLEf, hEl1, hElZ⟩ | ⟨hLEt, uNm, huNin, hElP⟩
    · refine ⟨lps, .zero, Or.inl ⟨hLEf, rfl, rfl, hEl1, hElZ⟩, ?_, ?_⟩
      · have hShId : ∀ e, vd.shiftRec e = e := fun e => by
          simp [VInductDecl.shiftRec, vd, v2Obs_singleVd, hLEf]
        have hTeq : teleRec = params ++ indices :=
          (List.map_congr_left fun x _ => hShId x).trans (List.map_id' (params ++ indices))
        rw [hTeq, hShId]; exact hIndTr4
      · intro k hkf hkd hkp
        have hShId : ∀ e, vd.shiftRec e = e := fun e => by
          simp [VInductDecl.shiftRec, vd, v2Obs_singleVd, hLEf]
        have hPeq : paramsRec = params :=
          (List.map_congr_left fun x _ => hShId x).trans (List.map_id' params)
        have hkp0 : k < params.length := hPeq ▸ hkp
        simpa only [hPeq] using hParTr4 k hkf hkd hkp0
    · refine ⟨uNm :: lps, .param uNm, Or.inr ⟨hLEt, uNm, huNin, rfl, rfl, hElP⟩, ?_, ?_⟩
      · have hLifted := v2Obs_trExprS_cons_fresh hEnvIndCl huNin
          (fun _ h => by cases h) (fun _ h => by cases h) hIndTr4
        have hShEq : ∀ e, e.instL ((VLevel.params lps.length).map (VLevel.shift 1)) =
            vd.shiftRec e := fun e => by
          simp [VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VLevel.params,
            vd, v2Obs_singleVd, hLEt]
        change TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty lkIt.type
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL
            ((VLevel.params lps.length).map (VLevel.shift 1))) at hLifted
        rw [hShEq, wp5_foralls_shiftRec] at hLifted; exact hLifted
      · intro k hkf hkd hkp
        have hkp0 : k < params.length := by simpa [paramsRec] using hkp
        have hTr0 := hParTr4 k hkf hkd hkp0
        have hΔWf : ∀ g ∈ (v2ObsPushLams .empty (parFids.take k) (params.take k)).toVCtx,
            g.LevelWF lps.length := by
          intro g hg
          simp only [VLCtx.toVCtx, v2ObsPushLams_entries, VLCtx.empty, List.append_nil] at hg
          have hSub : ∀ ps : List (LkName × VExpr),
              (∀ p ∈ ps, p.2.LevelWF lps.length) →
              ∀ x ∈ vLCtxToVCtx (ps.map (fun p => (some p.1, VLocalDecl.vlam p.2))),
                x.LevelWF lps.length := by
            intro ps; induction ps with
            | nil => intro _ _ hx; cases hx
            | cons p ps ih =>
              intro hall x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact hall p List.mem_cons_self
              · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) x htl
          exact hSub _ (fun p hp => hParamsWf p.2
            (List.mem_of_mem_take (List.of_mem_zip (List.mem_reverse.mp hp)).2)) g hg
        have hΔV : ∀ p ∈ (v2ObsPushLams .empty (parFids.take k) (params.take k)).entries,
            match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length := by
          intro p hp; rw [v2ObsPushLams_entries] at hp
          simp only [VLCtx.empty, List.append_nil, List.mem_map] at hp
          obtain ⟨_, _, rfl⟩ := hp; trivial
        have hLifted := v2Obs_trExprS_cons_fresh hEnvIndCl huNin hΔWf hΔV hTr0
        have hMapCtx := wp5_pushLams_mapInstL
          ((VLevel.params lps.length).map (VLevel.shift 1)) (parFids.take k) (params.take k)
        have hLifted1 : TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps)
            (v2ObsPushLams .empty (parFids.take k)
              ((params.take k).map (VExpr.instL ((VLevel.params lps.length).map (VLevel.shift 1)))))
            (parDomEs[k]'hkd)
            ((params[k]'hkp0).instL ((VLevel.params lps.length).map (VLevel.shift 1))) :=
          hMapCtx ▸ hLifted
        have hShEq : ∀ e, e.instL ((VLevel.params lps.length).map (VLevel.shift 1)) =
            vd.shiftRec e := fun e => by
          simp [VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VLevel.params,
            vd, v2Obs_singleVd, hLEt]
        have hMapTake : (params.take k).map (VExpr.instL
            ((VLevel.params lps.length).map (VLevel.shift 1))) = paramsRec.take k := by
          rw [← List.map_take]; exact List.map_congr_left fun x _ => hShEq x
        rw [hMapTake, hShEq] at hLifted1; simpa [paramsRec] using hLifted1
  obtain ⟨lpsRec, elimU, hElLiveRec, hOrigTrRec, hParTrRec⟩ := hElPack
  obtain ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0, hti0, hui0, hbu0, huv0, hvv0, hxs0, hra0,
    hPre4'⟩ := wp5_unpack_scratch hPre4
  let Rbase0 := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
    (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
      (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Fext := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 112#64) rl' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 160#64) isRec' ⋆ array64 (st + 1584#64) seen' ⋆ F0
  let Rkeep0 := v2ObsRecRkeep lh' ngPfx Rbase0
  have hRkEq : bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)) = Rkeep0 := by
    funext q; unfold v2CtOwnedBag; simp only [Rkeep0, Rbase0, v2ObsRecRkeep, bagAdd]; omega
  dsimp only [v2IndDeclareRecSpec]
  have hm4' := hPre4'.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨rt, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm4'; fperm hm4'),
    ⟨origTy, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm4'; fperm hm4'), ?_⟩⟩
  dsimp only
  have hWhnf0 := v2Obs_whnfInertAt_of_canon deps api hL2Sub ro pfxNm ngIdx' rt pool hL1Le hB128
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun cur0 m1 => ∃ te1 H1 ext1 td1,
      v2IndTcPost st rt pool envRaw stRaw lh' ln' cur0 te1 H4 H1 ext4 ext1 envData4 td1 lctxN'
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase0)
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2RecBuildExtraMem st lv' rn' 0#64 0#64 0#64 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl' isK' hasLE' 0#64 0#64 nAdd4
              idx0 added4 ra0 Fext))) m1 ∧
      v2ObsTcCachesReadyAt pfxNm ngIdx' H1 envRaw envData4 lctxN' td1 ∧
      (cur0 = 0#64 → te1 ≠ 0#32) ∧
      (cur0 ≠ 0#64 → te1 = 0#32 ∧ ∃ c0E, LiveExprIn H1 cur0 c0E ∧ lkIt.type.eqv c0E = true))
    hWhnf0 ⟨envRaw, stRaw, lh', ln', tmpErr', H4, ext4, envData4, td4, lctxN',
      bagAdd (v2BagOfOptPtr ngPfx) Rbase0, lkIt.type, _, hPre4', hOrig4,
      wp5_isPiSort_to_whnfInert hPiSort, hCd4, hRdy4,
      heapReach_mono_roots (fun q hq => by
        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) (hRkEq ▸ hOrigR4),
      fun cur0 te1 H1 ext1 td1 m1 hp hrdy1 h0 hne => ⟨te1, H1, ext1, td1, hp, hrdy1, h0, hne⟩⟩)
    fun cur0 m1 ⟨te1, H1, ext1, td1, hPost1, hRdy1, hc0, hcNe⟩ => ?_
  have hPre1 := v2Obs_tcPost_to_tcPre hPre4'.1 hPre4'.2.1 hPre4'.2.2.1 hPost1
  by_cases hcur0 : cur0 = 0#64
  · rw [ite_eq_left hcur0]
    exact ⟨te1, _, (by
        have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1),
      fun h0 => absurd h0 (hc0 hcur0)⟩
  · rw [ite_eq_right hcur0]
    obtain ⟨_, cur0E, hCur0L, hEqv0⟩ := hcNe hcur0
    have hLe41 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd envData4.bag Rkeep0))) H4 H1 :=
      hPost1.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLe41_k : LkHeapLeOn (HeapReach H4 (rcSupp Rkeep0)) H4 H1 :=
      hLe41.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLift41 : ∀ p, HeapReach H4 (rcSupp Rkeep0) p →
        HeapReach H1 (rcSupp (v2ObsRecRkeep lh' ngPfx
          (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat idx0) Rbase0))) p := fun p hp =>
      heapReach_mono_roots (fun q hq => by
        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H4 _) hLe41_k
          (fun _ hq => TwoZoneReach.root hq) p hp)
    have hAl1 := v2Obs_al_of_tcPre hPre4' hPre1
      (hLe41.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl4
    have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur0)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat idx0)
        Rbase0))) (fun q => by
      have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
      simp only [h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre1
    have hLhR4 : lh' ≠ 1#64 → HeapReach H4 (rcSupp (bagAdd envData4.bag Rkeep0)) lh' := fun hne =>
      heapReach_mono_roots (fun q hq => by
        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (wp5_lctx_lh_reach hPre4'.2.2.2.2.2.2.2.1 hne)
    have hWf1 : LkHeapWf H1 := hPre1'.2.2.2.2.2.2.2.2.1.1.1
    refine ⟨nparams.toNat + nindices.toNat + 1,
      wp5_idxLoop_walk (Rbase := Rbase0) (lpsRec := lpsRec)
        (parFids := parFids) (parDomEs := parDomEs) (elimU := elimU) (F := Fext)
        deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSem4 hEnvIndCl hClean4 hNonZ hNonS
        hNonStr hPosAll hst192 hst2352 hst2480 hnpLe hniLe hParLen hniEq hncLe hparL hmin0L
        hParFL hParDL hParTrRec hArOk (fun rc _ hrc h0 => absurd h0 hrc)
        (fun lhF lnF ngF mCF nMinF tmpFvF mMajF recTy teF taF minorsF tiF uiF buF uvF vvF xsF
          idxArrF lctxNF HF extF tdF RbaseF recTyE mCFid mF hnMinF htaF hminF htiF huiF hbuF huvF
          hvvF hxsF hidxF hngF hLpsF hLpsRF hIndNmF hIndNmRF hIcF hIcRF hCtorsF hCtorsRF hPfxF
          hRnF hRnRF hLvF hLvRF hMcF hMcRF hParF hMinF hRecNe hRecL hElimF hPreF hAlF hSlotF =>
          v2LiveCore_declRecAfterRecTy_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
            hSem4 hst192 hst2480 hnpLe hniLe hnMinF (by omega) (by omega) hparL htaF hminF
            htiF huiF hbuF huvF hvvF hxsF hadd4L hra0 hngF hArOk hLpsF hLpsRF hIndNmF hIndNmRF
            hIcF hIcRF hCtorsF hCtorsRF hPfxF hRnF hRnRF hLvNe hLvF hLvRF hMcF hMcRF hParF hMinF
            hRecNe hRecL hElimF hKIff hLEIff hKeq hLEeq hHook hPreF hAlF hSlotF hMeta4'
            (fun rc _ hrc h0 => absurd h0 hrc)
            (fun lkenv5 _ hOk hAt _ => ⟨lkenv5, hOk, hAt⟩))
        (nparams.toNat + nindices.toNat + 1) cur0 0#64 0#64 ngIdx' lh' ln' te1 ta' ti0 ui0 bu0 uv0
        vv0 xs0 idx0 lctxN' H1 ext1 td1 cur0E [] [] m1
        (by have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0n]; omega)
        (by have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0n]; omega)
        (fun _ => rfl) (fun h => by simp at h ⊢; omega) htaL hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0L
        rfl rfl (by simpa using hParNd)
        (by have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0n]; omega) hcur0 hCur0L
        (wp5_eqv_isPiSort hEqv0 hPiSort)
        ((v2Obs_eqv_bvarRange hEqv0).symm.trans (Nat.eq_zero_of_le_zero (wp5_trExprS_bvarRange
          hOrigTrRec)))
        (by simpa [v2ObsPushLams, teleRec] using v2Obs_eqv_trExprS hEqv0 hOrigTrRec)
        (liveLpsIn_mono_on hLe41_k (heapClosed_reach H4 _) (hRkEq ▸ hLpsR4) hLps4)
        (hLift41 _ (hRkEq ▸ hLpsR4))
        (liveNameIn_mono_on hLe41_k (heapClosed_reach H4 _) (hRkEq ▸ hIndNmR4) hIndNm4)
        (hLift41 _ (hRkEq ▸ hIndNmR4))
        (liveExprIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hIcNe]; simp only [bagSingle, ↓reduceIte]; omega)) hIc4)
        (hLift41 _ (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hIcNe]; simp only [bagSingle, ↓reduceIte]; omega)))
        (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
          hLe41_k (heapClosed_reach H4 _)
          (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe41_k (heapClosed_reach H4 _) hq)
          (hRkEq ▸ hCtorsR4) hCtors4)
        (hLift41 _ (hRkEq ▸ hCtorsR4))
        (liveNameIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx4
          simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx4)
        (v2Obs_envSlotsMatch_mono (R := Rkeep0) hPre4'.2.2.2.1 hWf1 hLe41 hSlot4)
        (v2Obs_lctxAllCdecl_mono hLe41 hPre4'.2.2.2.2.2.2.2.1 hLhR4 hCd4)
        (v2ObsLctxFreshAt_mono hLe41 hWf1 hPre4'.2.2.2.2.2.2.2.1 hLhR4 (Nat.le_refl _) hFrL4)
        (v2ObsLctxNoDup_mono hLe41 hWf1 hPre4'.2.2.2.2.2.2.2.1 hLhR4 hNdL4)
        hRdy1
        (liveNameIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRnNe]; simp only [bagSingle, ↓reduceIte]; omega)) hRn4)
        (hLift41 _ (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRnNe]; simp only [bagSingle, ↓reduceIte]; omega)))
        (liveLevelsIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hLvNe]; simp only [bagSingle, ↓reduceIte]; omega)) hLv4)
        (hLift41 _ (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hLvNe]; simp only [bagSingle, ↓reduceIte]; omega)))
        (fun j hj hjl => by
          obtain ⟨hL, hTy, _⟩ := hParEach4 j (by omega) hjl (by omega) (by omega)
          have hne : par'[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hL).1
          have hR : HeapReach H4 (rcSupp Rbase0) (par'[j]'hjl) := TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
            simp only [Rbase0, rcSupp, bagAdd]; omega)
          exact ⟨liveExprIn_mono_on hLe41_k (heapClosed_reach H4 _)
            (heapReach_mono_roots (fun q hq => by
              simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
           v2ObsLctxFvarTy_mono hLe41_k hPre4'.2.2.2.2.2.2.2.1 (fun hneL =>
             heapReach_mono_roots (fun q hq => by
               simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
               (wp5_lctx_lh_reach hPre4'.2.2.2.2.2.2.2.1 hneL)) hTy,
           heapReach_mono_leOn_sub (heapClosed_reach H4 _)
            (hLe41_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
        (fun _ hj => by simp at hj) (fun _ hj => by simp at hj)
        (by rcases hElLiveRec with ⟨hF, hlE, huE, h1, hZ⟩ | ⟨hT, uNm, hnin, hlE, huE, hP⟩
            · exact Or.inl ⟨hF, hlE, huE, h1, hZ⟩
            · have hR : HeapReach H4 (rcSupp Rkeep0) elimLvl' := TwoZoneReach.root (by
                simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
                rw [ite_eq_right hElNe]; simp only [bagSingle, ↓reduceIte]; omega)
              exact Or.inr ⟨hT, uNm, hnin, hlE, huE, liveLevelIn_mono_on hLe41_k
                (heapClosed_reach H4 _) hR hP, hLift41 _ hR⟩)
        hPre1' hAl1⟩

end

#assert_std3 v2LiveCore_stage5_declare_rec_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage5
