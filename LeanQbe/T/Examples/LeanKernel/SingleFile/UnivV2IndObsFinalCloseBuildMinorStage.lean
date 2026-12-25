/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTail
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — `v2IndBuildMinorAfterTele`/`AfterVid` & Field Bridge
(`SingleFile/UnivV2IndObsFinalCloseBuildMinorStage`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`V2ObsBuildMinorFieldBridge`:** pure-`Prop` per-field `lk_v2_ind_is_rec_arg` + per-recursive-
   field IH-loop semantic bridge for constructor fields.
2. **`v2Obs_bmMinorQ`:** postcondition predicate for compiled `lk_v2_ind_build_minor` stage walks.
3. **`v2Obs_bm_afterTele_walk`:** constructive Stage-B (`v2IndBuildMinorAfterTele` →
   `v2IndBuildMinorAfterVid` → `v2IndBuildMinorIhLoop` → `v2IndBuildMinorTail`) walker.
4. **Pure Stage-A/B helper lemmas (`v2Obs_bm_*`):** exported for `UnivV2IndObsFinalCloseBuildMinor`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFinalCloseBuildMinorStage leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorStage



open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFullyClosedLctx UnivV2IndObsFullyClosedTcEasy UnivV2IndObsFinalClosePass5Rule
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorTail
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Pure Helper Lemmas -/

/-! ## 0. Pure Helper Lemmas -/

public section

theorem v2Obs_bm_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    lh ≠ 1#64 → HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)


end

private theorem bm_liveLevels_obj {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  cases us with
  | nil =>
    have hp : p = 1#64 := h
    subst hp; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | cons _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    exact ⟨hc.1, Or.inr (Or.inr (by
      rcases hc.2.2 with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp))⟩

private theorem bm_liveName_obj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    have hp : p = 1#64 := h
    subst hp; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | str _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    exact ⟨hc.1, Or.inr (Or.inr (by
      rcases hc.2.2 with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp))⟩
  | num _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    exact ⟨hc.1, Or.inr (Or.inr (by
      rcases hc.2.2 with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp))⟩


public section

theorem v2Obs_bm_inc_opt_step {Γc : Env} {st rt pool envRaw stRaw lh ln x : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag}
    {F K : Mem 64 → Prop} {m : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hx0 : x ≠ 0#64) (hxObj : LkLiveObjAtH H x)
    (hxR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R)))) x)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN R F m)
    (hK : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr x) R) F m' → K m') :
    v2Call0 Γc "lk_inc" [i64] (x, ()) K m := by
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) R))
  refine ⟨_, hInc (x, ()) m _ _ (v2HeapInv_inc hPre.2.2.2.2.2.2.2.2.1 hxObj (Or.inr (Or.inr hxR))
    hPre.2.2.2.2.2.2.2.2.2.2.2 fun m' hSub hInv' hm' => ?_), fun _ _ h => h⟩
  have hle : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H (H.incAtN x 1) :=
    hSub.anti fun _ _ => trivial
  have hInv'' : v2HeapInv (H.incAtN x 1) (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr x) R)))) := by
    have hEq : rcAdd1 Rbase x = bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr x) R))) := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hx0]
      simp only [bagSingle]; split <;> omega
    exact hEq ▸ hInv'
  exact hK (H.incAtN x 1) m' hle (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2Obs_bm_inst1_fvar_bvarRange (fid : LkName) :
    ∀ (e : LkExpr) (k : Nat),
      e.structLooseBVarRange ≤ k + 1 →
      (e.instantiatePure k [.fvar fid] false).structLooseBVarRange ≤ k := by
  intro e; induction e with
  | bvar i =>
    intro k h; simp only [LkExpr.structLooseBVarRange] at h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [LkExpr.structLooseBVarRange]; omega
    · split
      · rename_i hge hlt
        simp only [List.length_singleton] at hlt
        have h0 : i - k = 0 := by omega
        split <;> simp [h0, LkExpr.structLooseBVarRange, LkExpr.liftLooseBVarsPure]
      · rename_i hge hlt; simp only [List.length_singleton] at hlt; omega
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro k _; exact Nat.zero_le _
  | app a b iha ihb =>
    intro k h; obtain ⟨h1, h2⟩ := Nat.max_le.mp h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExpr.structLooseBVarRange]
    exact Nat.max_le.mpr ⟨iha k h1, ihb k h2⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro k h; obtain ⟨h1, h2⟩ := Nat.max_le.mp h
    have hb := ihb (k + 1) (by omega)
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExpr.structLooseBVarRange]
    exact Nat.max_le.mpr ⟨ihd k h1, by omega⟩
  | letE _ t v b _ iht ihv ihb =>
    intro k h; obtain ⟨h12, h3⟩ := Nat.max_le.mp h; obtain ⟨h1, h2⟩ := Nat.max_le.mp h12
    have hb := ihb (k + 1) (by omega)
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExpr.structLooseBVarRange]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht k h1, ihv k h2⟩, by omega⟩
  | mdata _ a iha | proj _ _ a iha =>
    intro k h
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      LkExpr.structLooseBVarRange]
    exact iha k h

theorem v2Obs_bm_forallArity_inst1 (fid : LkName) :
    ∀ (e : LkExpr) (k : Nat), v2ForallArity (e.instantiatePure k [.fvar fid] false) = v2ForallArity
      e := by
  intro e; induction e with
  | forallE _ _ bd _ _ ihb =>
    intro k
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ForallArity, ihb (k + 1)]
  | bvar i =>
    intro k
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rename_i _ hlt
        simp only [List.length_singleton] at hlt
        have h0 : i - k = 0 := by omega
        split <;> simp [h0, v2ForallArity, LkExpr.liftLooseBVarsPure]
      · simp [v2ForallArity]
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _
    | lit _ | mdata _ _ | proj _ _ _ =>
    intro _
    simp [LkExpr.instantiatePure, List.isEmpty_cons, v2ForallArity]


end

private theorem bm_trExprS_apps_not_forallE {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {ls : List LkLevel} {args : List LkExpr} {d b : VExpr}
    (h : TrExprS env lkenv lps Δ (v2Obs_lkMkAppN (.const nm ls) args) (.forallE d b)) : False := by
  have hSnoc : ∀ (f : LkExpr) (xs : List LkExpr) (x : LkExpr),
      v2Obs_lkMkAppN f (xs ++ [x]) = .app (v2Obs_lkMkAppN f xs) x := by
    intro f xs x; induction xs generalizing f with
    | nil => rfl
    | cons a as ih => exact ih (.app f a)
  have go : ∀ (r : List LkExpr),
      TrExprS env lkenv lps Δ (v2Obs_lkMkAppN (.const nm ls) r.reverse) (.forallE d b) → False := by
    intro r; cases r with
    | nil => intro h0; cases h0
    | cons x xs => intro h1; rw [List.reverse_cons, hSnoc] at h1; cases h1
  exact go args.reverse (by simpa using h)


public section

theorem v2Obs_bm_liveExpr_ne_forallE_tag {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {e : LkExpr}
    (hLh : LkLiveHeapInv rt H m) (hL : LiveExprIn H p e)
    (hNotPi : ∀ un dom bd bi, e ≠ .forallE un dom bd bi) :
    ∃ (tg : BitVec 32), tg ≠ 7#32 ∧ lkObjTagSpec (p, ()) m (fun r m' => r.1 = tg ∧ m' = m)
      (fun _ _ _ _ => False) := by
  obtain ⟨_, hNs, tg, _, _, hc⟩ := v2Obs_liveExpr_ctor_s1 hL
  obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hc
  have hTE : ∀ t0 objs0 sc0, LkTwoZoneCtor H LkPersistMap.empty p t0 objs0 sc0 → tg = t0 := by
    intro t0 objs0 sc0 hc0
    rcases hc.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp, _⟩
    · rcases hc0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩
      · rw [ho1] at ho2; cases ho2; omega
      · cases hp2
    · cases hp
  have hNe7 : tg ≠ 7 := by
    cases e with
    | forallE un dom bd bi => exact absurd rfl (hNotPi un dom bd bi)
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | letE _ _ _ _ _
      | lit _ | mdata _ _ | proj _ _ _ =>
      first
      | (rcases hL with ⟨_, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hL with ⟨_, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hL with ⟨_, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hL with ⟨_, _, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
  have hlt256 : tg < 256 := by rw [← htgEq]; exact hdr.tag.isLt
  refine ⟨BitVec.ofNat 32 tg, fun h => hNe7 (by
    have h1 := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1), ?_⟩
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hNs]; decide)]
  refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]

theorem v2Obs_bm_pushLams_fresh_of_notin {Δ : VLCtx} {fs : List LkName} {ds : List VExpr}
    {fid : LkName} (hΔ : vLCtxFreshFVar Δ fid) (hni : fid ∉ fs) :
    vLCtxFreshFVar (v2ObsPushLams Δ fs ds) fid := by
  intro entry hent
  rw [v2ObsPushLams_entries] at hent
  rcases List.mem_append.mp hent with h1 | h2
  · simp only [List.mem_map, List.mem_reverse] at h1
    obtain ⟨p, hp, rfl⟩ := h1; intro heq; cases heq
    exact hni (List.of_mem_zip hp).1
  · exact hΔ entry h2


theorem v2Obs_bm_liftN_apps (fn : VExpr) (args : List VExpr) (d c : Nat) :
    (VExpr.apps fn args).liftN d c =
      VExpr.apps (fn.liftN d c) (args.map (fun e => e.liftN d c)) := by
  induction args generalizing fn with
  | nil => rfl
  | cons a rest ih =>
    simp only [VExpr.apps, List.foldl_cons, List.map_cons]
    simpa only [VExpr.apps, VExpr.liftN] using ih (.app fn a)

theorem v2Obs_bm_bvars_liftN_ge (n off d c : Nat) (hge : c ≤ off) :
    (VExpr.bvars n off).map (fun e => e.liftN d c) = VExpr.bvars n (off + d) := by
  have hGet : ∀ (m o k : Nat) (hk : k < m),
      (VExpr.bvars m o)[k]'(by rw [VExpr.bvars_length]; exact hk) = .bvar (o + (m - 1 - k)) := by
    intro m; induction m with
    | zero => intro _ _ hk; cases hk
    | succ m ih =>
      intro o k hk; cases k with
      | zero => simp [VExpr.bvars]
      | succ k' =>
        simp only [VExpr.bvars, List.getElem_cons_succ, ih o k' (Nat.lt_of_succ_lt_succ hk)]
        congr 1; omega
  apply List.ext_getElem (by simp [VExpr.bvars_length])
  intro k hk1 hk2
  have hk : k < n := by simp [VExpr.bvars_length] at hk2; exact hk2
  simp only [List.getElem_map, hGet n off k hk, hGet n (off + d) k hk, VExpr.liftN]
  rw [ite_eq_left (by omega)]; congr 1; omega


theorem v2Obs_bm_ctor_const_shiftRec (vd : VInductDecl) (nm : VName) :
    vd.shiftRec (.const nm vd.indLvls) = .const nm vd.indLvlsInRec := by
  unfold VInductDecl.shiftRec VInductDecl.indLvls VInductDecl.indLvlsInRec
  by_cases h : vd.largeElim = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [VExpr.instL]; congr 1
    apply List.ext_getElem (by simp [VLevel.params])
    intro k h1 h2
    have hk : k < vd.uvars := by simp [VLevel.params] at h2; exact h2
    simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.inst, VLevel.shift]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hk] : k < (List.map (VLevel.shift 1)
        (List.map VLevel.param (List.range vd.uvars))).length)]
    simp [VLevel.shift]
  · rw [ite_eq_right h, ite_eq_right h]

theorem v2Obs_bm_nodup_not_mem_take {α : Type} :
    ∀ {xs : List α} {i : Nat}, xs.Nodup → ∀ (hi : i < xs.length), xs[i]'hi ∉ xs.take i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by
    simp | x :: xs, i + 1, hnd, hi => by
    rw [List.nodup_cons] at hnd
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.mem_cons, not_or]
    exact ⟨fun heq => hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)),
      v2Obs_bm_nodup_not_mem_take hnd.2 (Nat.lt_of_succ_lt_succ hi)⟩

theorem v2Obs_bm_countP_take_succ (vd : VInductDecl) (fs : List VExpr) (n : Nat)
    (hn : n < fs.length) :
    ((fs.take (n + 1)).zipIdx 0).countP
      (fun p => vd.hasIndOcc p.1 && (vd.parseRecField p.2 p.1).isSome) =
    ((fs.take n).zipIdx 0).countP
      (fun p => vd.hasIndOcc p.1 && (vd.parseRecField p.2 p.1).isSome) +
      if vd.hasIndOcc (fs[n]'hn) = true ∧ (vd.parseRecField n (fs[n]'hn)).isSome = true
      then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hn, List.zipIdx_append, List.countP_append]
  have hZ : ([fs[n]'hn].zipIdx (0 + (fs.take n).length)) = [(fs[n]'hn, n)] := by
    simp [List.length_take_of_le (Nat.le_of_lt hn)]
  rw [hZ, List.countP_cons, List.countP_nil]
  cases h1 : vd.hasIndOcc (fs[n]'hn) <;> cases h2 : (vd.parseRecField n (fs[n]'hn)).isSome <;>
    simp

theorem v2Obs_bm_recFieldsOf_go_len (vd : VInductDecl) :
    ∀ (fi : Nat) (fs : List VExpr),
      (VInductDecl.recFieldsOf.go vd fi fs).length =
        (fs.zipIdx fi).countP (fun p => vd.hasIndOcc p.1 && (vd.parseRecField p.2 p.1).isSome) := by
  intro fi fs; induction fs generalizing fi with
  | nil => rfl
  | cons f fs ih =>
    simp only [VInductDecl.recFieldsOf.go, List.zipIdx_cons, List.countP_cons]
    by_cases ho : vd.hasIndOcc f = true
    · simp only [ho, ↓reduceIte, Bool.true_and]
      cases hp : vd.parseRecField fi f <;> simp [ih (fi + 1), Nat.add_comm]
    · have hf : vd.hasIndOcc f = false := Bool.eq_false_iff.mpr ho
      simp [hf, ih (fi + 1)]


end

/-! ## 1. Minor Postcondition & Per-Field Rec-Arg / IH-Loop Bridge -/

public section

@[expose] def v2Obs_bmMinorQ (env : Spec.VEnv) (lps lpsRec : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isKB hasLEB : Bool) (lkenv4 : LkEnv) (parFids minFids : List LkName) (mCFid pfxNm : LkName)
    (j : Nat) (hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices,
      vCtors⟩
      resLvl hasLEB isKB).minorTele.length)
    (st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv : BitVec 64)
    (par minors lctx0 : List (BitVec 64)) (H0 : LkHeapMap) (ed0 : LkDecodeEnvData)
    (rest : Bag) (F : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
    (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  ∀ (mfv lh' ln' ng' : BitVec 64) (te' : BitVec 32)
    (ta' ti' ui' bu' uv' vv' xs' lctxN' : List (BitVec 64))
    (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
    ta'.length = 32 → ti'.length = 16 → ui'.length = 16 → bu'.length = 64 →
    uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
    ng'.toNat ≤ ng0.toNat + 20000 →
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
    v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
    (mfv = 0#64 → te' ≠ 0#32 ∧ lh' = lh0 ∧ lctxN' = lctx0) →
    (mfv ≠ 0#64 → ∃ fid domE, LiveExprIn H' mfv (.fvar fid) ∧ lctxN' = lh' :: lctx0 ∧
      v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
      (∀ fid' ty', v2ObsLctxFvarTy H0 lctx0 fid' ty' → fid' ≠ fid) ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δcur domE (vd.minorTele[j]'hjm)) →
    v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
      (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui' bu' uv' vv' xs' F))
      m' → Q (mfv, ()) m'

/-- Pure-`Prop` per-field semantic bridge for `lk_v2_ind_build_minor` on `vCtors` (ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`!):
1. On each checked constructor field `k < vC.fields.length` linked via `TrExprS` to the exact
   shifted field `((vd.shiftRec (vC.fields[k]'hk)).liftN 1 k).liftN j k`,
   `lk_v2_ind_is_rec_arg(st, dom)` preserves `ngIdx` monotonicity and agrees with syntactic
   `vd.recFieldsOf vC` (`vd.hasIndOcc ∧ parseRecField.isSome`).
2. On each checked recursive constructor (`0 < (vd.recFieldsOf vC).length`), given the full
   Stage-B state invariants (`capp`, `bu`, `uv`, `ihStr`, `cnm`, `indName`, `TrExprS`, `lctx`, and
   `v2Obs_bmMinorQ ... Q`), `v2IndBuildMinorIhLoop` walks the IH loop into `v2IndBuildMinorTail`!
BOTH conjuncts hold vacuously (`0` hyps) whenever `∀ vC ∈ vCtors, vC.fields = []` (e.g., `False`,
`True`, `Unit`, `Bool`), and conjunct 2 holds vacuously for EVERY non-recursive inductive! -/
@[expose] def V2ObsBuildMinorFieldBridge (env : Spec.VEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (params indices : List VExpr) (resLvl : VLevel)
    (vCtors : List VInductCtor) (isKB hasLEB : Bool) (rt pool : BitVec 64) (Γc : Env) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  (∀ (j : Nat) (c0 : LkConstructor) (vC : VInductCtor) (k : Nat)
    (lkenv4 : LkEnv) (lpsRec : List LkName) (Δ : VLCtx),
    lkIt.ctors[j]? = some c0 → vCtors[j]? = some vC →
    lkNameToVName c0.name = vC.name → lps.Nodup →
    ((hasLEB = false ∧ lpsRec = lps) ∨
     (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) →
    TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC) →
    ∀ (hk : k < vC.fields.length),
    ∀ {st envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices dom : BitVec 64}
      {te : BitVec 32} {par ta lctxN : List (BitVec 64)}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {rest : Bag} {pfxNm : LkName} {domE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndPosPre st rt pool envRaw stRaw lh ln te nparams indName indConst ngPfx ng nindices
        par ta H ext ed td lctxN rest pfxNm lkIt.name (.const lkIt.name (lps.map LkLevel.param))
        F m →
      LiveExprIn H dom domE →
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δ domE
        (((vd.shiftRec (vC.fields[k]'hk)).liftN 1 k).liftN j k) →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) dom →
      v2Call1 Γc "lk_v2_ind_is_rec_arg" [i64, i64] i32 (st, dom, ())
        (fun isr m' => ∃ te' ng' ta' H' ext' td',
          (isr = 0#32 ∨ isr = 1#32) ∧ ng.toNat ≤ ng'.toNat ∧
          (te' = 0#32 → (isr ≠ 0#32 ↔
            (vd.hasIndOcc (vC.fields[k]'hk) = true ∧
             (vd.parseRecField k (vC.fields[k]'hk)).isSome = true))) ∧
          v2IndPosPost st rt pool envRaw stRaw lh ln te' nparams indName indConst ngPfx ng ng'
            nindices par ta' H H' ext ext' ed td' lctxN rest F m') m) ∧
  (∀ (j : Nat) (hjm : j < vd.minorTele.length) (c0 : LkConstructor) (vC : VInductCtor)
    (lkenv4 : LkEnv) (lpsRec parFids minFids bFids : List LkName) (mCFid pfxNm : LkName)
    (bDomEs idxEs : List LkExpr) (ihBs : List UInt8),
    lkIt.ctors[j]? = some c0 → vCtors[j]? = some vC →
    0 < (vd.recFieldsOf vC).length →
    lkNameToVName c0.name = vC.name → lps.Nodup →
    ((hasLEB = false ∧ lpsRec = lps) ∨
     (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) →
    TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC) →
    ∀ {st envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
        levels recNm mC nMin tmpFv ihStr cnm cur nbu nu capp : BitVec 64}
      {te rc2 : BitVec 32}
      {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
      {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64},
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      rc2 = 0#32 → st + 192#64 ≠ 0#64 →
      ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
      uv.length = 64 → vv.length = 64 → xs.length = 32 →
      parFids.length = params.length → minFids.length = j →
      nbu.toNat = vC.fields.length → nbu.toNat ≤ 64 →
      bFids.length = vC.fields.length → bDomEs.length = vC.fields.length →
      nu.toNat = (vd.recFieldsOf vC).length → idxEs.length = vC.indices.length →
      ng.toNat + 1 ≤ ng0.toNat + 20000 → ng0.toNat + 20000 ≤ 0xFFFFFFFF → ng0.toNat ≤ ng.toNat →
      (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
      LiveLctxChainMemSafe H0 lctx0 lh0 →
      v2ObsLctxFreshAt pfxNm ng0 H0 lctx0 → v2ObsLctxNoDup H0 lctx0 →
      v2ObsLctxNoDup H lctxN →
      LiveNameIn H0 ngPfx pfxNm → LiveNameIn H0 indName lkIt.name →
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName →
      LiveNameIn H0 cnm c0.name →
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm →
      LiveStrIn H0 ihStr ihBs →
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr →
      capp ≠ 0#64 →
      LiveExprIn H capp (.app (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
        (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar))) →
      (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
          (hkd : k < bDomEs.length),
        LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) →
      (∀ r (_hr : r < nu.toNat) (hrl : r < uv.length),
        ∃ k, k < nbu.toNat ∧ ∃ (hkl : k < bu.length), uv[r]'hrl = bu[k]'hkl) →
      (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) →
      (∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu (idxEs[q]'h1)
          (((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN j
            vC.fields.length)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix 0 vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m →
      v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
        parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
        indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q →
      (∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
        (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q) kih 0#64 0#64 rc2 m))

end

/-! ## 2. Stage B — `v2IndBuildMinorAfterVid` & `v2IndBuildMinorAfterTele` Walkers -/

private theorem bm_afterVid_errExit {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs idxEs : List LkExpr} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu capp : BitVec 64}
    {te rc2 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 Hx : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {mx : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hst192 : st + 192#64 ≠ 0#64)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32) (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hrcNe : rc2 ≠ 0#32)
    (hLeX : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 Hx)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hPreX : v2IndTcPre st rt pool envRaw stRaw lh ln te Hx ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) mx)
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
      (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q) kih 0#64 0#64 rc2 mx := by
  refine ⟨0, fun h => hrcNe h.2, ?_⟩
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hPreX' := v2_pos_tcPre_rebag
    (R2 := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat vv)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))
    (fun q => by
      have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
      simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPreX
  exact v2Obs_bm_tail_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
    (bFids := bFids) (vFids := []) (bDomEs := bDomEs) (vDomEs := []) (idxEs := idxEs)
    hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe
    (by decide) hngLe hngB hngGe hLeX hLctx0 hFr0 hNd0 (fun h => absurd h hrcNe)
    hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun h => absurd h hrcNe) hPreX' hQ


private theorem bm_afterVid_onIntro {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs idxEs : List LkExpr} {ihBs : List UInt8} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu ca0 intro : BitVec 64}
    {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H H2 H7 : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {m7 : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hIhBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc)
    (hst192 : st + 192#64 ≠ 0#64)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32) (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hLctxH : LiveLctxChainMemSafe H lctxN lh)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hIh0 : LiveStrIn H0 ihStr ihBs)
    (hIhR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hC0Get : lkIt.ctors[j]? = some c0)
    (hVCGet : vCtors[j]? = some vC) (hCnmV : lkNameToVName c0.name = vC.name)
    (hLpsNd : lps.Nodup)
    (hCtorTr0 :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC))
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hnbuEq : nbu.toNat = vC.fields.length) (hBFidsL : bFids.length = vC.fields.length)
    (hBDomL : bDomEs.length = vC.fields.length)
    (hnuEq : nu.toNat = ((v2Obs_singleVd lps.length params
      ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).recFieldsOf vC).length)
    (hIdxLen : idxEs.length = vC.indices.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup)
    (hBuLive : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length),
      LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd))
    (hUvInBu : ∀ r (_hr : r < nu.toNat) (hrl : r < uv.length),
      ∃ k, k < nbu.toNat ∧ ∃ (hkl : k < bu.length), uv[r]'hrl = bu[k]'hkl)
    (hBDomTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      ∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      ∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu (idxEs[q]'h1)
          (((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN j vC.fields.length))
    (hCa0L : ca0 ≠ 0#64 → LiveExprIn H2 ca0 (v2Obs_lkMkAppN (.fvar mCFid) idxEs))
    (hLeH7 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))) H H7)
    (hLe27 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ca0) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H2 H7)
    (hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H7)
    (hIntroL : intro ≠ 0#64 → LiveExprIn H7 intro
      (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
        (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar)))
    (hPre7 : v2IndTcPre st rt pool envRaw stRaw lh ln te H7 ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr intro) (bagAdd (v2BagOfOptPtr ca0) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m7)
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    (if ca0 = 0#64 ∨ intro = 0#64 then
      v2IndDecOpt Γc rt ca0 (v2IndDecOpt Γc rt intro (fun m' =>
        ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
          (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu 0#64 Q) kih 0#64 0#64 15#32 m')) m7
     else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ()) (fun cap m8 =>
        ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
          (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu cap Q) kih 0#64 0#64
          (if cap = 0#64 then 15#32 else 0#32) m8) m7) := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rmid := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)
  by_cases hci : ca0 = 0#64 ∨ intro = 0#64
  · rw [ite_eq_left hci]
    have hPre7Sw := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr ca0) (bagAdd (v2BagOfOptPtr intro) Rmid))
      (fun q => by simp only [Rmid, Rkeep0, bagAdd]; omega) hPre7
    refine v2Obs_bm_decOpt_step hDec hPre7Sw fun H8 m8 hLe8 hPre8 => ?_
    refine v2Obs_bm_decOpt_step hDec hPre8 fun H9 m9 hLe9 hPre9 => ?_
    have hLe09 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H9 :=
      LkHeapLeOn.trans hLe07 (LkHeapLeOn.trans
        (hLe8.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe07 (fun _ hx => TwoZoneReach.root hx)
            p hp))
        (hLe9.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H7 _)
            (hLe8.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
              simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hx => TwoZoneReach.root hx) p
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe07 (fun _ hx => TwoZoneReach.root
              hx) p hp))))
    exact bm_afterVid_errExit (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
      (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs)
      hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL
      hnbuLe hngLe hngB hngGe (by decide) hLe09 hLctx0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0
      hCnm0 hCnmR0
      ((v2Obs_p5_bagAdd_zero_left Rmid).symm ▸ hPre9) hQ
  · rw [ite_eq_right hci]
    have hca0Ne : ca0 ≠ 0#64 := fun h => hci (Or.inl h)
    have hintNe : intro ≠ 0#64 := fun h => hci (Or.inr h)
    have hCa0L7 : LiveExprIn H7 ca0 (v2Obs_lkMkAppN (.fvar mCFid) idxEs) :=
      liveExprIn_mono_on hLe27 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hca0Ne]
          simp only [bagSingle, ↓reduceIte]; omega)) (hCa0L hca0Ne)
    have hPre7Sw := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr ca0) (bagAdd (v2BagOfOptPtr intro) Rmid))
      (fun q => by simp only [Rmid, Rkeep0, bagAdd]; omega) hPre7
    refine ⟨_, v2_rec_expr_mk_app_step hMkApp hca0Ne hintNe hPre7Sw hCa0L7
      (hIntroL hintNe) (fun cap H8 m8 hLe8 hCapL hPre8 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLeH8 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd
      (v2BagOfOptPtr lh) Rmid))))) H H8 :=
      LkHeapLeOn.trans hLeH7 (hLe8.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _)
        hLeH7 (fun _ hx => TwoZoneReach.root hx) p hp)
    have hLe08 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H8 :=
      LkHeapLeOn.trans hLe07 (hLe8.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe07 (fun _ hx => TwoZoneReach.root hx) p
          hp))
    by_cases hcap0 : cap = 0#64
    · rw [ite_eq_left hcap0]
      exact bm_afterVid_errExit (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs)
        hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL
        hnbuLe hngLe hngB hngGe (by decide) hLe08 hLctx0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0
        hCnm0 hCnmR0 hPre8 hQ
    · rw [ite_eq_right hcap0]
      have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr lh) Rmid)))) lh := fun hne =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2Obs_bm_lctx_lh_reach hLctxH hne)
      have hBuLive8 : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
          (hkd : k < bDomEs.length),
          LiveExprIn H8 (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
          v2ObsLctxFvarTy H8 lctxN (bFids[k]'hkf) (bDomEs[k]'hkd) := fun k hk hkl hkf hkd =>
        let ⟨hL, hTy⟩ := hBuLive k hk hkl hkf hkd
        have hne := (v2Obs_liveExpr_ctor_s1 hL).1
        have hR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
            (bagAdd (v2BagOfOptPtr lh) Rmid)))) (bu[k]'hkl) :=
          TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
            simp only [Rmid, rcSupp, bagAdd]; omega)
        ⟨liveExprIn_mono_on hLeH8 (heapClosed_reach H _) hR hL,
         v2ObsLctxFvarTy_mono hLeH8 hLctxH hLhR hTy⟩
      by_cases hRec0 : (vd.recFieldsOf vC).length = 0
      · have hnu0 : nu = 0#64 := BitVec.eq_of_toNat_eq (by rw [hnuEq, hRec0]; rfl)
        rw [hnu0]
        refine ⟨0, fun h => absurd h.1 (by decide), ?_⟩
        have hPre8' := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfOptPtr cap) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat vv)
              (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))
          (fun q => by
            have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
            simp only [Rmid, Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre8
        refine v2Obs_bm_tail_walk (c0 := c0) (vC := vC) (parFids := parFids)
          (minFids := minFids) (bFids := bFids) (vFids := []) (bDomEs := bDomEs) (vDomEs := [])
          (idxEs := idxEs) hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL
          huvL hvvL hxsL hnbuLe (by decide) hngLe hngB hngGe hLe08 hLctx0 hFr0 hNd0
          (fun _ => v2ObsLctxNoDup_mono hLeH8 hPre8'.2.2.2.2.2.2.2.2.1.1.1
            hLctxH hLhR hNdL)
          hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun _ => ?_) hPre8' hQ
        have hEqR : ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
            resLvl hasLEB isKB).recFieldsOf vC).length = 0 := hRec0
        refine ⟨hVCGet, hCnmV, hLpsNd, hElim, hParFL, hMinFL, hnbuEq, hBFidsL, hBDomL,
          by simp [hEqR], by simp [hEqR], by simp [hEqR], hIdxLen,
          by simpa using hAllNd, hcap0, hCapL hcap0, hBuLive8,
          fun _ hk => by simp at hk, hBDomTr, fun _ h1 => by simp at h1, fun q h1 h2 => ?_⟩
        have hTr0 := hIdxTr q h1 h2
        rw [hEqR]; simpa [v2ObsPushLams, VExpr.liftN_zero] using hTr0
      · have hRecPos : 0 < (vd.recFieldsOf vC).length := Nat.pos_of_ne_zero hRec0
        have hPre8' := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfOptPtr cap) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix 0 vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))
          (fun q => by simp only [Rmid, Rkeep0, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre8
        have hNd8 := v2ObsLctxNoDup_mono hLeH8 hPre8'.2.2.2.2.2.2.2.2.1.1.1 hLctxH hLhR hNdL
        exact hIhBr.2 j hjm c0 vC lkenv4 lpsRec parFids minFids bFids mCFid pfxNm bDomEs idxEs
          ihBs hC0Get hVCGet hRecPos hCnmV hLpsNd hElim hCtorTr0 rfl hst192 htaL htiL huiL hbuL
          huvL hvvL hxsL hParFL hMinFL hnbuEq hnbuLe hBFidsL hBDomL hnuEq hIdxLen hngLe hngB hngGe
          hAllNd hLe08 hLctx0 hFr0 hNd0 hNd8 hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 hIh0 hIhR0 hcap0
          (hCapL hcap0) hBuLive8 hUvInBu hBDomTr hIdxTr hPre8' hQ


private theorem bm_afterVid_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs idxEs : List LkExpr} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu : BitVec 64}
    {te rc1 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hIhBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc)
    (hst192 : st + 192#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (htiL : ti.length = 16)
    (huiL : ui.length = 16) (hbuL : bu.length = 64) (huvL : uv.length = 64)
    (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hOk : rc1 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      let R := (vd.recFieldsOf vC).length
      (∃ ihBs, LiveStrIn H0 ihStr ihBs ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr) ∧
      lkIt.ctors[j]? = some c0 ∧ vCtors[j]? = some vC ∧ lkNameToVName c0.name = vC.name ∧
      lps.Nodup ∧
      TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC) ∧
      ((hasLEB = false ∧ lpsRec = lps) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
      parFids.length = params.length ∧ minFids.length = j ∧
      nbu.toNat = vC.fields.length ∧ bFids.length = vC.fields.length ∧
      bDomEs.length = vC.fields.length ∧ nu.toNat = R ∧
      idxEs.length = vC.indices.length ∧ idxEs.length = nindices.toNat ∧
      (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup ∧
      (∀ q (_hq : q < nindices.toNat) (hql : q < ti.length) (hqi : q < idxEs.length),
        LiveExprIn H (ti[q]'hql) (idxEs[q]'hqi) ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) (ti[q]'hql)) ∧
      (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
          (hkd : k < bDomEs.length),
        LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
      (∀ r (_hr : r < nu.toNat) (hrl : r < uv.length),
        ∃ k, k < nbu.toNat ∧ ∃ (hkl : k < bu.length), uv[r]'hrl = bu[k]'hkl) ∧
      (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) ∧
      (∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu (idxEs[q]'h1)
          (((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN j vC.fields.length)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    v2IndBuildMinorAfterVid Γc st rt cnm nbu
      (fun capp rc2 mC => ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
        (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q) kih 0#64 0#64 rc2 mC)
      rc1 m := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rmid := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)
  unfold v2IndBuildMinorAfterVid
  by_cases hrc : rc1 = 0#32
  · rw [ite_eq_left hrc]
    obtain ⟨⟨ihBs, hIh0, hIhR0⟩, hC0Get, hVCGet, hCnmV, hLpsNd, hCtorTr0, hElim, hParFL, hMinFL,
      hnbuEq, hBFidsL, hBDomL, hnuEq, hIdxLen, hIdxNi, hAllNd, hTiLive, hBuLive, hUvInBu,
      hBDomTr, hIdxTr⟩ := hOk hrc
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hMcNe : mC ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hMc0).1
    have hMcL : LiveExprIn H mC (.fvar mCFid) :=
      liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hMcR0) hMc0
    have hMcR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      Rmid)))) mC :=
      heapReach_mono_roots (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq) mC
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hMcR0))
    refine ⟨mC, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm0
      fperm hm0, ?_⟩
    refine v2Obs_bm_inc_opt_step hInc hMcNe (liveExprIn_liveObjAtH hMcL) hMcR hPre fun H1 m1 hLe1
      hPre1 => ?_
    have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H1 :=
      LkHeapLeOn.trans hLe0 (hLe1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hq => TwoZoneReach.root hq) p
          hp))
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨mC, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm1; fperm hm1,
      ⟨nindices, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1; fperm hm1,
        ?_⟩⟩
    dsimp only
    -- ca0 := mk_app_n(rt, mC, ni, st+2352)
    refine ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 2352#64) (argPtrs := ti)
      (fnE := .fvar mCFid) (argEs := idxEs) hMkAppN hMcNe (by omega) hIdxNi (by omega) hPre1
      (liveExprIn_mono_on hLe1 (heapClosed_reach H _) hMcR hMcL)
      (fun q hq hql hqi => let ⟨hL, hR⟩ := hTiLive q hq hql hqi
        ⟨liveExprIn_mono_on hLe1 (heapClosed_reach H _) hR hL,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe1 (fun _ hx => TwoZoneReach.root hx) _
           hR⟩)
      (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
        array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
        td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext) envRaw)
      (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    constructor <;> intro hm <;> fperm hm)
      (fun ca0 H2 m2 hLe2 hCa0L hPre2 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe12 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd
      (v2BagOfOptPtr lh) Rmid))))) H H2 :=
      LkHeapLeOn.trans hLe1 (hLe2.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _)
        hLe1 (fun _ hx => TwoZoneReach.root hx) p hp)
    have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H2 :=
      LkHeapLeOn.trans hLe01 (hLe2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root hx) p
          hp))
    -- lk_inc(cnm); lk_inc(levels); in0 := mk_const(cnm, levels)
    have hCnmL2 : LiveNameIn H2 cnm c0.name :=
      liveNameIn_mono_on hLe02 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          hCnmR0) hCnm0
    obtain ⟨hCnmNe, hCnmObj2⟩ := bm_liveName_obj hCnmL2
    have hCnmR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ca0) Rmid))))) cnm :=
      heapReach_mono_roots (fun q hq => by
        simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx)
          cnm
          (heapReach_mono_roots (fun q hq => by
            simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hCnmR0))
    refine v2Obs_bm_inc_opt_step hInc hCnmNe hCnmObj2 hCnmR2 hPre2 fun H3 m3 hLe3 hPre3 => ?_
    have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H3 :=
      LkHeapLeOn.trans hLe02 (hLe3.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx) p
          hp))
    have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
    have hLvL3 : LiveLevelsIn H3 levels (lps.map LkLevel.param) :=
      liveLevelsIn_mono_on hLe03 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          hLvR0) hLv0
    obtain ⟨hLvNe, hLvObj3⟩ := bm_liveLevels_obj hLvL3
    have hLvR3 : HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cnm) (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) levels :=
      heapReach_mono_roots (fun q hq => by
        simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hx => TwoZoneReach.root hx)
          levels
          (heapReach_mono_roots (fun q hq => by
            simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hLvR0))
    refine ⟨levels, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm3
      fperm hm3), ?_⟩
    refine v2Obs_bm_inc_opt_step hInc hLvNe hLvObj3 hLvR3 hPre3 fun H4 m4 hLe4 hPre4 => ?_
    have hLe04 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H4 :=
      LkHeapLeOn.trans hLe03 (hLe4.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hx => TwoZoneReach.root hx) p
          hp))
    have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨levels, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm4
      fperm hm4), ?_⟩
    have hPre4Sw := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr cnm) (bagAdd (v2BagOfOptPtr levels)
        (bagAdd (v2BagOfOptPtr ca0) Rmid)))
      (fun q => by simp only [Rmid, Rkeep0, bagAdd]; omega) hPre4
    refine ⟨_, v2_rec_expr_mk_const_step hMkC hCnmNe hLvNe hPre4Sw
      (liveNameIn_mono_on hLe04 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hCnmR0) hCnm0)
      (liveLevelsIn_mono_on hLe04 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hLvR0) hLv0)
      hLvDb (fun in0 H5 m5 hLe5 hIn0L hPre5 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) H2 H5 :=
      LkHeapLeOn.trans hLe3 (LkHeapLeOn.trans
        (hLe4.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3 (fun _ hx => TwoZoneReach.root hx) p
            hp))
        (hLe5.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H3 _)
          (hLe4.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
          (fun _ hx => TwoZoneReach.root hx) p
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3 (fun _ hx => TwoZoneReach.root hx) p
            hp)))
    have hLe05 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H5 :=
      LkHeapLeOn.trans hLe02 (hLe25.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx) p
          hp))
    -- in0 → in1 → intro → hOnIntro
    have hOnIn1 : ∀ (in1 : BitVec 64) (H6 : LkHeapMap) (m6 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          Rmid))))) H H6 →
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) H2 H6 →
        LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H6 →
        (in1 ≠ 0#64 → LiveExprIn H6 in1 (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar))) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H6 ext ed0 td lctxN
          (bagAdd (v2BagOfOptPtr in1) (bagAdd (v2BagOfOptPtr ca0) Rmid))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m6 →
        (if in1 ≠ 0#64 then
          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64 (rt, in1, nbu, st + 2608#64, ())
            (fun intro m7 =>
              if ca0 = 0#64 ∨ intro = 0#64 then
                v2IndDecOpt Γc rt ca0 (v2IndDecOpt Γc rt intro (fun m' =>
                  ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
                    (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu 0#64 Q) kih 0#64 0#64 15#32
                      m')) m7
              else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ()) (fun cap m8
                =>
                ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
                  (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu cap Q) kih 0#64 0#64
                  (if cap = 0#64 then 15#32 else 0#32) m8) m7) m6
         else (if ca0 = 0#64 ∨ 0#64 = 0#64 then
                v2IndDecOpt Γc rt ca0 (v2IndDecOpt Γc rt 0#64 (fun m' =>
                  ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
                    (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu 0#64 Q) kih 0#64 0#64 15#32
                      m')) m6
              else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, 0#64, ()) (fun cap m8
                =>
                ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
                  (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu cap Q) kih 0#64 0#64
                  (if cap = 0#64 then 15#32 else 0#32) m8) m6)) := by
      intro in1 H6 m6 hLeH6 hLe26 hLe06 hIn1L hPre6
      by_cases hi1 : in1 ≠ 0#64
      · rw [ite_eq_left hi1]
        refine ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 2608#64) (argPtrs := bu)
          (fnE := v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param)) (parFids.map LkExpr.fvar))
          (argEs := bFids.map LkExpr.fvar) hMkAppN hi1 (by omega) (by simp [hBFidsL, hnbuEq])
          (by omega) hPre6 (hIn1L hi1)
          (fun k hk hkl hka =>
            let ⟨hL, _⟩ := hBuLive k hk hkl (by omega) (by omega)
            have hne := (v2Obs_liveExpr_ctor_s1 hL).1
            have hR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr lh) Rmid)))) (bu[k]'hkl) :=
              TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
                simp only [Rmid, rcSupp, bagAdd]; omega)
            ⟨by rw [List.getElem_map]; exact liveExprIn_mono_on hLeH6 (heapClosed_reach H _) hR hL,
             TwoZoneReach.root (by
               have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
               simp only [Rmid, rcSupp, bagAdd]; omega)⟩)
          (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
            cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
            cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
            array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 3120#64) uv ⋆
            array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
            td.mem (H6, ext) stRaw rt pool envRaw ⋆ ed0.mem (H6, ext) envRaw)
          (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        constructor <;> intro hm <;> fperm hm)
          (fun intro H7 m7 hLe7 hIntroL hPre7 =>
            bm_afterVid_onIntro hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkApp hIhBr hst192
              htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hngLe hngB hngGe hLctx0
              hPre.2.2.2.2.2.2.2.1 hFr0 hNd0 hNdL hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 hIh0 hIhR0
              hC0Get hVCGet hCnmV hLpsNd hCtorTr0 hElim hParFL hMinFL hnbuEq hBFidsL hBDomL hnuEq
              hIdxLen hAllNd hBuLive hUvInBu hBDomTr hIdxTr hCa0L
              (LkHeapLeOn.trans hLeH6 (hLe7.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH6 (fun _ hx => TwoZoneReach.root
                  hx) p hp)))
              (LkHeapLeOn.trans hLe26 (hLe7.anti fun p hp =>
                heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe26 (fun _ hx => TwoZoneReach.root
                  hx) p hp))
              (LkHeapLeOn.trans hLe06 (hLe7.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe06 (fun _ hx =>
                  TwoZoneReach.root hx) p hp)))
              hIntroL hPre7 hQ), fun _ _ h => h⟩
      · rw [ite_eq_right hi1]
        have hi0 : in1 = 0#64 := Classical.not_not.mp hi1
        exact bm_afterVid_onIntro hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkApp hIhBr hst192
          htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe hngLe hngB hngGe hLctx0
          hPre.2.2.2.2.2.2.2.1 hFr0 hNd0 hNdL hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 hIh0 hIhR0
          hC0Get hVCGet hCnmV hLpsNd hCtorTr0 hElim hParFL hMinFL hnbuEq hBFidsL hBDomL hnuEq
          hIdxLen hAllNd hBuLive hUvInBu hBDomTr hIdxTr hCa0L hLeH6 hLe26 hLe06
          (fun h => absurd rfl h) (hi0 ▸ hPre6) hQ
    have hLeH5 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd
      (v2BagOfOptPtr lh) Rmid))))) H H5 :=
      LkHeapLeOn.trans hLe12 (hLe25.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe12 (fun _ hx => TwoZoneReach.root hx) p
          hp))
    by_cases hi0 : in0 ≠ 0#64
    · rw [ite_eq_left hi0]
      have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5; fperm hm5), ?_⟩
      refine ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 272#64) (argPtrs := par)
        (fnE := .const c0.name (lps.map LkLevel.param)) (argEs := parFids.map LkExpr.fvar)
        hMkAppN hi0 (by omega) (by simp [hParFL, hParEq]) (by omega) hPre5 (hIn0L hi0)
        (fun k hk hkl hka =>
          let ⟨hL, hR⟩ := hPar0 k hk hkl (by omega)
          have hR0 : HeapReach H0 (rcSupp RkeepE0) (par[k]'hkl) :=
            heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hR
          ⟨by rw [List.getElem_map]; exact liveExprIn_mono_on hLe05 (heapClosed_reach H0 _) hR0 hL,
           heapReach_mono_roots (fun q hq => by
             simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
             (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hx => TwoZoneReach.root
               hx) _ hR0)⟩)
        (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta ⋆
          cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
          cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
          array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
          array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
          td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed0.mem (H5, ext) envRaw)
        (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      constructor <;> intro hm <;> fperm hm)
        (fun in1 H6 m6 hLe6 hIn1L hPre6 =>
          hOnIn1 in1 H6 m6
            (LkHeapLeOn.trans hLeH5 (hLe6.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH5 (fun _ hx => TwoZoneReach.root
                hx) p hp)))
            (LkHeapLeOn.trans hLe25 (hLe6.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe25 (fun _ hx => TwoZoneReach.root
                hx) p hp))
            (LkHeapLeOn.trans hLe05 (hLe6.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rmid, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe05 (fun _ hx => TwoZoneReach.root
                hx) p hp)))
            hIn1L hPre6), fun _ _ h => h⟩
    · rw [ite_eq_right hi0]
      have h0 : in0 = 0#64 := Classical.not_not.mp hi0
      exact hOnIn1 0#64 H5 m5 hLeH5 hLe25 hLe05 (fun h => absurd rfl h) (h0 ▸ hPre5)
  · rw [ite_eq_right hrc]
    exact bm_afterVid_errExit (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
      (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs)
      hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL
      hnbuLe hngLe hngB hngGe hrc hLe0 hLctx0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hCnm0
      hCnmR0 (v2_pos_tcPre_rebag (fun q => by
        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre) hQ


public section

theorem v2Obs_bm_afterTele_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName} {bDomEs : List LkExpr} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu : BitVec 64}
    {te rc0 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {curE : LkExpr} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hIhBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (htiL : ti.length = 16)
    (huiL : ui.length = 16) (hbuL : bu.length = 64) (huvL : uv.length = 64)
    (hvvL : vv.length = 64) (hxsL : xs.length = 32) (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hNdL : v2ObsLctxNoDup H lctxN)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hParFL : parFids.length = params.length)
    (hCurOk : rc0 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      let R := (vd.recFieldsOf vC).length
      cur ≠ 0#64 ∧ LiveExprIn H cur curE ∧
      ((∃ Δx d b, TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δx curE (.forallE d b)) ∨
       ((∃ ihBs, LiveStrIn H0 ihStr ihBs ∧
          HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr) ∧
        lkIt.ctors[j]? = some c0 ∧ vCtors[j]? = some vC ∧ lkNameToVName c0.name = vC.name ∧
        lps.Nodup ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC) ∧
        ((hasLEB = false ∧ lpsRec = lps) ∨
         (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
        minFids.length = j ∧ nbu.toNat = vC.fields.length ∧ bFids.length = vC.fields.length ∧
        bDomEs.length = vC.fields.length ∧ nu.toNat = R ∧
        (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup ∧
        (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
            (hkd : k < bDomEs.length),
          LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
          v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
        (∀ r (_hr : r < nu.toNat) (hrl : r < uv.length),
          ∃ k, k < nbu.toNat ∧ ∃ (hkl : k < bu.length), uv[r]'hrl = bu[k]'hkl) ∧
        (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
            (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu curE
          (VExpr.apps (.const vIt.name vd.indLvlsInRec)
            (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
              vC.indices.map (fun idx =>
                ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))))))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q cur nbu nu rc0 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rall := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))
  unfold v2IndBuildMinorAfterTele
  by_cases hrc : rc0 = 0#32
  · rw [ite_eq_left hrc]
    obtain ⟨hCurNe, hCurL, hCurCase⟩ := hCurOk hrc
    have hLift0 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach H (rcSupp Rall) p := fun p hp =>
      heapReach_mono_roots (fun q hq => by simp only [Rall, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
          (heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            hp))
    have hVa := v2Obs_validAppOut_walk (R := Rall) (lps := lps) (parFids := parFids)
      (indNm := lkIt.name) (tE := curE)
      (F := td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        sfNameGenMem (st + 192#64) ngPfx ng ⋆ cell64 (st + 96#64) levels ⋆
        cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆
        cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
        array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F)
      hPosHelp hEqvH hst2352 hnpLe hniLe hparL htaL htiL (by omega)
      hPre.2.2.2.2.2.2.2.2.1 hCurL
      (TwoZoneReach.root (by
        simp only [Rall, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle, ↓reduceIte]; omega))
      (liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIcR0)
          hIc0)
      (hLift0 indConst hIcR0)
      (liveNameIn_mono_on hLe0 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0)
          hIndNm0)
      (hLift0 indName hIndNmR0)
      (fun k hk hkl => let ⟨hL, hR⟩ := hPar0 k hk hkl (by omega)
        ⟨liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         hLift0 _ hR⟩)
      (fun ta' ti' hta'L hti'L q c hq mx hmx =>
        v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
          (v2_rec_build_split_upd (ta2 := ta') (ti2 := ti') (by omega) (by omega) rfl rfl rfl rfl
            rfl
            hPre.2.2.2.2.2.2.2.2.2.1) q c hq mx
          (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hmx))
      (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; fperm
            hm)
    refine v2Call1_mono hVa fun vid m1 ⟨_, ta', ti', hta'L, hti'L, hm1, hVid1⟩ => ?_
    have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta'
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui bu uv vv xs F)) m1 :=
      v2_rec_build_tcPre_upd (ta2 := ta') (ti2 := ti') (by omega) (by omega) rfl rfl rfl rfl rfl
        hPre
        hPre.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm1)
    by_cases hvid : vid ≠ 1#32
    · rw [ite_eq_left hvid]
      exact bm_afterVid_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := bFids) (bDomEs := bDomEs) (idxEs := [])
        hInc hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192
        hnpLe hniLe hParEq hIdxEq hparL hta'L hti'L huiL hbuL huvL hvvL hxsL hnbuLe
        hngLe hngB hngGe hLe0 hLctx0 hFr0 hNd0 hNdL hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
        hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0
        (fun h => by split at h <;> exact absurd h (by decide)) hPre1 hQ
    · rw [ite_eq_right hvid]
      have hvid1 : vid = 1#32 := Classical.not_not.mp hvid
      obtain ⟨idxEs, hIdxNi, hCurEq, _, hTiL⟩ := hVid1 hvid1
      rcases hCurCase with ⟨Δx, d, b, hPiTr⟩ |
        ⟨hIhEx, hC0Get, hVCGet, hCnmV, hLpsNd, hCtorTr0, hElim, hMinFL, hnbuEq, hBFidsL, hBDomL,
         hnuEq, hAllNd, hBuLive, hUvInBu, hBDomTr, hRetTr⟩
      · rw [hCurEq] at hPiTr
        exact False.elim (bm_trExprS_apps_not_forallE hPiTr)
      · rw [hCurEq] at hRetTr
        obtain ⟨hArgLen, hArgPt⟩ := v2Obs_bm_trExprS_apps_inv hRetTr
        have hIdxLen : idxEs.length = vC.indices.length := by
          simp [List.length_append, VExpr.bvars_length, hParFL] at hArgLen; omega
        refine bm_afterVid_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
          (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs)
          hInc hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192
          hnpLe hniLe hParEq hIdxEq hparL hta'L hti'L huiL hbuL huvL hvvL hxsL hnbuLe
          hngLe hngB hngGe hLe0 hLctx0 hFr0 hNd0 hNdL hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
          hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 (fun _ => ?_) hPre1 hQ
        refine ⟨hIhEx, hC0Get, hVCGet, hCnmV, hLpsNd, hCtorTr0, hElim, hParFL, hMinFL, hnbuEq,
          hBFidsL, hBDomL, hnuEq, hIdxLen, hIdxNi, hAllNd, hTiL, hBuLive, hUvInBu, hBDomTr,
          fun q h1 h2 => ?_⟩
        have hPt := hArgPt (params.length + q)
          (by simp [List.length_append, hParFL]; omega)
          (by simp [List.length_append, VExpr.bvars_length]; omega)
        rw [List.getElem_append_right (by simp [hParFL]),
          List.getElem_append_right (by simp [VExpr.bvars_length])] at hPt
        simpa [hParFL, VExpr.bvars_length] using hPt
  · rw [ite_eq_right hrc]
    exact bm_afterVid_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
      (bFids := bFids) (bDomEs := bDomEs) (idxEs := [])
      hInc hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192
      hnpLe hniLe hParEq hIdxEq hparL htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe
      hngLe hngB hngGe hLe0 hLctx0 hFr0 hNd0 hNdL hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
      hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 (fun h => absurd h hrc) hPre hQ

/-! ## 3. Stage A — Field Loop & Parameter Loop Walkers (`v2IndBuildTeleLoop`) -/


end

#assert_std3 v2Obs_bm_lctx_lh_reach
#assert_std3 v2Obs_bm_inc_opt_step
#assert_std3 v2Obs_bm_inst1_fvar_bvarRange
#assert_std3 v2Obs_bm_forallArity_inst1
#assert_std3 v2Obs_bm_liveExpr_ne_forallE_tag
#assert_std3 v2Obs_bm_pushLams_fresh_of_notin
#assert_std3 v2Obs_bm_liftN_apps
#assert_std3 v2Obs_bm_bvars_liftN_ge
#assert_std3 V2ObsBuildMinorFieldBridge
#assert_std3 v2Obs_bmMinorQ
#assert_std3 v2Obs_bm_afterTele_walk
#assert_std3 v2Obs_bm_ctor_const_shiftRec
#assert_std3 v2Obs_bm_nodup_not_mem_take
#assert_std3 v2Obs_bm_countP_take_succ
#assert_std3 v2Obs_bm_recFieldsOf_go_len

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorStage
