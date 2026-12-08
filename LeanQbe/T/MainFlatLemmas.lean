module

public import LeanQbe.T.MainFlat
public import LeanQbe.T.Main
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.LegalFlatLemmas
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.MemLoadLemmas
import LeanQbe.T.LegalLemmas
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.OptFlatPlanKitLemmas
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.OptFlatMemLemmas
import LeanQbe.T.OptFlatLoadGatherFlatLemmas
import LeanQbe.T.OptFlatCfgLemmas
import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.OptFlatPathCondLemmas
import LeanQbe.T.OptFlatBranchLemmas
import LeanQbe.T.OptFlatLoopLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.PeelLemmas
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.CopyWidenLemmas

/-!
# Simulation Proofs for `MainFlat` (`compileModule_of_compileModuleFlat`)

Establishes exact `=` correspondence (`std3` axioms only) between every pass and driver entry
point in `LeanQbe.T.MainFlat` and its PHOAS counterpart in `Opt` / `Main`:

* Generic `reifyFunc` / `Func.renorm` bridges (`wfCheck_reifyBridge`, `denoteFunc_reifyBridge`)
* Direct `TFlat` pass simulation: `assumeElimFlat_eq`, `mergeRetsFlat_eq`,
  `simplifyGroupFastFlat_eq`, `peelFastFlat_eq`, `licmFlat_eq`, `loopRotateFlat_eq`
* Staged mid-end simulation (`OptFlatValue` + `OptFlatMem` + `OptFlatCfg`): `earlyOptFlat_toFn`,
  `midStageFlat_toFn`
* End-to-end compilation parity: `compileFlatFn_eq_compileFn`, `compileModule_of_compileModuleFlat`
-/

set_option autoImplicit false

namespace LeanQbe.T

open PassFlatKit (listGet?_append_left listGet?_append_right pushTup_append)
open OptFlatSimKit
  (listGet?_append_self wf_let wf_load wf_store wf_call wf_jnz wf_jump wf_group wf_cons)
open OptFlatPlanKit (ctxTypes_pushTup_rev)

private theorem listGet?_lt_length {α : Type} :
    (l : List α) → {i : Nat} → {x : α} → listGet? l i = some x → i < l.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (listGet?_lt_length xs h)

/-! ## Private `assumeElim` Proofs -/

private theorem denoteArg_ex {V : Ty → Type} {Γ vs} (hΓ : CtxTypes Γ vs)
    {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ a' : Arg V t, denoteArg vs a = some a' :=
  Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)

private theorem denoteArgs_ex {V : Ty → Type} {Γ vs} (hΓ : CtxTypes Γ vs)
    {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    ∃ args' : Tup (Arg V) ts, denoteArgs vs args = some args' :=
  Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hc)

private theorem tupImm?_denoteArgs {V : Ty → Type} {vs : List ((u : Ty) × V u)} :
    {ts : List Ty} → {a : Tup (Arg K) ts} → {a' : Tup (Arg V) ts} →
    denoteArgs vs a = some a' → tupImm? a' = tupImm? a
  | [], (), (), _ => rfl
  | _ :: _, (.var _, _), (_, _), h => by
    dsimp only [denoteArgs, denoteArg] at h
    cases hl : lookupV vs _ _ with
    | none => rw [hl] at h; cases h
    | some v =>
      rw [hl] at h; dsimp only at h
      cases hr : denoteArgs vs _ with
      | none => rw [hr] at h; cases h
      | some r => rw [hr] at h; injection h with h; injection h with h1 _; subst h1; rfl
  | _ :: _, (.imm c, rest), (_, _), h => by
    dsimp only [denoteArgs, denoteArg] at h
    cases hr : denoteArgs vs rest with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h; injection h with h; injection h with h1 h2; subst h1; subst h2
      dsimp only [tupImm?]
      rw [tupImm?_denoteArgs hr]

/-! ## Public Pass-Level and End-to-End Simulation Theorems -/

public section

/-- Any relational-`Wf`-preserving PHOAS pass yields a `wfCheck`-valid reified `TFlat`. -/
theorem wfCheck_reifyBridge {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (reifyFunc f).wfCheck (pushTypes as []) [] = true :=
  PassFlatKit.reifyFunc_wfCheck hf

/-- Composing `denoteFunc ∘ reifyFunc ∘ P ∘ denoteFunc` equals `P ∘ denoteFunc` whenever `P`
preserves `Func.Wf`. -/
theorem denoteFunc_reifyBridge {as rs : List Ty} {P : Func as rs → Func as rs}
    (hP : ∀ {g : Func as rs}, g.Wf → (P g).Wf) (tf : TFlat rs) :
    denoteFunc (as := as) (reifyFunc (P (denoteFunc tf))) = P (denoteFunc (as := as) tf) :=
  Func.renorm_eq_self (hP (Func.wf_of_denote tf rfl))

private theorem reifyBridge_wfCheck {as rs : List Ty} {P : Func as rs → Func as rs}
    (hP : ∀ {g : Func as rs}, g.Wf → (P g).Wf) (tf : TFlat rs) :
    (reifyFunc (P (denoteFunc (as := as) tf))).wfCheck (pushTypes as []) [] = true :=
  wfCheck_reifyBridge (hP (Func.wf_of_denote tf rfl))

/-- `denoteFunc (assumeElimFlat tf) = Func.assumeElim (denoteFunc tf)` under `wfCheck = true`. -/
theorem denoteFunc_assumeElimFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (assumeElimFlat tf) = Func.assumeElim (denoteFunc (as := as) tf) := by
  dsimp only [assumeElimFlat, Func.assumeElim]
  rw [reifyFunc_denoteFunc_eq tf hwf]

/-- `assumeElimFlat tf = reifyFunc (Func.assumeElim (denoteFunc tf))` under `wfCheck = true`. -/
theorem assumeElimFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    assumeElimFlat tf = reifyFunc (Func.assumeElim (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_assumeElimFlat tf hwf]
  exact (reifyFunc_denoteFunc_eq (assumeElimFlat tf) (TFlat.wfCheck_assumeElim hwf)).symm

/-- `denoteFunc (mergeRetsFlat tf) = Func.mergeRets (denoteFunc tf)` under `wfCheck = true`. -/
theorem denoteFunc_mergeRetsFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (mergeRetsFlat tf) = Func.mergeRets (denoteFunc (as := as) tf) := by
  rw [Func.mergeRets_eq, reifyFunc_denoteFunc_eq tf hwf]
  dsimp only [mergeRetsFlat]
  dsimp only [TFlat.mergeRets]
  by_cases hc : tflatRets tf ≥ 2 <;> simp only [hc, ↓reduceIte] <;> rfl

/-- `mergeRetsFlat tf = reifyFunc (Func.mergeRets (denoteFunc tf))` under `wfCheck = true`. -/
theorem mergeRetsFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    mergeRetsFlat tf = reifyFunc (Func.mergeRets (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_mergeRetsFlat tf hwf]
  exact (reifyFunc_denoteFunc_eq (mergeRetsFlat tf) (TFlat.wfCheck_mergeRets hwf)).symm

/-- `simplifyGroupFastFlat` preserves `wfCheck`. -/
theorem simplifyGroupFastFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (simplifyGroupFastFlat as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [simplifyGroupFastFlat]
  split
  · exact SgpImpl.simplifyGroupPlanFlat_wfCheck tf hwf
  · exact hwf

/-- `denoteFunc (simplifyGroupFastFlat as tf) = Func.simplifyGroupFast (denoteFunc tf)` under
`wfCheck = true`. -/
theorem denoteFunc_simplifyGroupFastFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (simplifyGroupFastFlat as tf) =
      Func.simplifyGroupFast (denoteFunc (as := as) tf) := by
  rw [Func.simplifyGroupFast_eq, reifyFunc_denoteFunc_eq tf hwf]
  dsimp only [simplifyGroupFastFlat]
  by_cases hsg : hasSimpGroup tf = true <;>
    simp only [hsg, ↓reduceIte, Bool.false_eq_true]

/-- `simplifyGroupFastFlat as tf = reifyFunc (Func.simplifyGroupFast (denoteFunc tf))`. -/
theorem simplifyGroupFastFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    simplifyGroupFastFlat as tf =
      reifyFunc (Func.simplifyGroupFast (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_simplifyGroupFastFlat tf hwf,
    reifyFunc_denoteFunc_eq _ (simplifyGroupFastFlat_wfCheck tf hwf)]

/-- `peelFastWithFlat` preserves `wfCheck`. -/
theorem peelFastWithFlat_wfCheck (budget maxSize : Nat) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (peelFastWithFlat budget maxSize as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [peelFastWithFlat]
  split
  · exact Peel.peelFlat_wfCheck tf budget hwf
  · exact hwf

/-- `denoteFunc (peelFastWithFlat budget maxSize as tf) =
Func.peelFastWith budget maxSize (denoteFunc tf)` under `wfCheck = true`. -/
theorem denoteFunc_peelFastWithFlat (budget maxSize : Nat) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (peelFastWithFlat budget maxSize as tf) =
      Func.peelFastWith budget maxSize (denoteFunc (as := as) tf) := by
  rw [Func.peelFastWith_eq budget maxSize, reifyFunc_denoteFunc_eq tf hwf]
  dsimp only [peelFastWithFlat]
  split <;> rfl

/-- `peelFastFlat` preserves `wfCheck`. -/
theorem peelFastFlat_wfCheck {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 24)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (peelFastFlat as tf budget).wfCheck (pushTypes as []) [] = true :=
  peelFastWithFlat_wfCheck budget 40 tf hwf

/-- `denoteFunc (peelFastFlat as tf budget) = Func.peelFast (denoteFunc tf) budget` under
`wfCheck = true`. -/
theorem denoteFunc_peelFastFlat {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 24)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (peelFastFlat as tf budget) =
      Func.peelFast (denoteFunc (as := as) tf) budget := by
  rw [Func.peelFast_def _ budget]
  exact denoteFunc_peelFastWithFlat budget 40 tf hwf

/-- `peelFastFlat as tf budget = reifyFunc (Func.peelFast (denoteFunc tf) budget)`. -/
theorem peelFastFlat_eq {as rs : List Ty} (tf : TFlat rs) (budget : Nat := 24)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    peelFastFlat as tf budget = reifyFunc (Func.peelFast (denoteFunc (as := as) tf) budget) := by
  rw [← denoteFunc_peelFastFlat tf budget hwf,
    reifyFunc_denoteFunc_eq _ (peelFastFlat_wfCheck tf budget hwf)]

/-- `dcePFlatCfg` preserves `wfCheck`. -/
theorem dcePFlatCfg_wfCheck (cfg : OptConfig) (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (dcePFlatCfg cfg as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [dcePFlatCfg]
  split
  · exact OptFlatCfg.dcePWithFlat_wfCheck true false _ tf hwf
  · exact hwf

/-- `denoteFunc (dcePFlatCfg cfg as tf)` matches config-gated multi-round `Func.dceP`. -/
theorem denoteFunc_dcePFlatCfg (cfg : OptConfig) (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (dcePFlatCfg cfg as tf) =
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc (denoteFunc (as := as) tf)) then 0
          else cfg.dcePRounds
        Func.dceP (denoteFunc (as := as) tf) rds
      else denoteFunc (as := as) tf := by
  rw [reifyFunc_denoteFunc_eq tf hwf]
  dsimp only [dcePFlatCfg]
  cases cfg.dceP
  · rfl
  · exact OptFlatCfg.denoteFunc_dcePWithFlat true false _ tf hwf

local macro "delegate_flat_pass" flat:ident phoas:ident
    twf:ident tden:ident teq:ident swf:ident sden:ident seq:ident : command => `(
  theorem $twf:ident (as : List Ty) {rs : List Ty} (tf : TFlat rs)
      (hwf : tf.wfCheck (pushTypes as []) [] = true) :
      ($flat as tf).wfCheck (pushTypes as []) [] = true := $swf tf hwf
  theorem $tden:ident (as : List Ty) {rs : List Ty} (tf : TFlat rs)
      (hwf : tf.wfCheck (pushTypes as []) [] = true) :
      denoteFunc (as := as) ($flat as tf) = $phoas (denoteFunc (as := as) tf) := $sden tf hwf
  theorem $teq:ident (as : List Ty) {rs : List Ty} (tf : TFlat rs)
      (hwf : tf.wfCheck (pushTypes as []) [] = true) :
      $flat as tf = reifyFunc ($phoas (denoteFunc (as := as) tf)) := $seq tf hwf)

local macro "delegate_flat_pass_cfg" flat:ident phoas:ident cfgTy:term "," dflt:term ","
    twf:ident tden:ident teq:ident swf:ident sden:ident seq:ident : command => `(
  theorem $twf:ident (as : List Ty) {rs : List Ty} (tf : TFlat rs) (cfg : $cfgTy := $dflt)
      (hwf : tf.wfCheck (pushTypes as []) [] = true) :
      ($flat as tf cfg).wfCheck (pushTypes as []) [] = true := $swf tf cfg hwf
  theorem $tden:ident (as : List Ty) {rs : List Ty} (tf : TFlat rs) (cfg : $cfgTy := $dflt)
      (hwf : tf.wfCheck (pushTypes as []) [] = true) :
      denoteFunc (as := as) ($flat as tf cfg) = $phoas (denoteFunc (as := as) tf) cfg :=
    $sden tf cfg hwf
  theorem $teq:ident (as : List Ty) {rs : List Ty} (tf : TFlat rs) (cfg : $cfgTy := $dflt)
      (hwf : tf.wfCheck (pushTypes as []) [] = true) :
      $flat as tf cfg = reifyFunc ($phoas (denoteFunc (as := as) tf) cfg) := $seq tf cfg hwf)

delegate_flat_pass licmFlat Func.licm
  licmFlat_wfCheck denoteFunc_licmFlat licmFlat_eq
  OptFlatLoop.licmFlat_wfCheck OptFlatLoop.denoteFunc_licmFlat OptFlatLoop.licmFlat_eq

delegate_flat_pass_cfg loopRotateFlat Func.loopRotate
  LoopRotate.RotConfig, LoopRotate.defaultRotConfig,
  loopRotateFlat_wfCheck denoteFunc_loopRotateFlat loopRotateFlat_eq
  OptFlatLoop.loopRotateFlat_wfCheck OptFlatLoop.denoteFunc_loopRotateFlat
  OptFlatLoop.loopRotateFlat_eq

private theorem wfCheck_zeroPeelCfg (zcfg : ZeroPeelConfig) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (TFlat.zeroPeelWith zcfg tf).wfCheck (pushTypes as []) [] = true :=
  TFlat.wfCheck_zeroPeelWith zcfg hwf

private theorem denoteFunc_zeroPeelCfg (zcfg : ZeroPeelConfig) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (TFlat.zeroPeelWith zcfg tf) =
      Func.zeroPeelWith zcfg (denoteFunc (as := as) tf) := by
  dsimp only [TFlat.zeroPeelWith, Func.zeroPeelWith]
  rw [reifyFunc_denoteFunc_eq tf hwf, hwf, Bool.true_and]
  by_cases hsz : ZeroPeel.zpSize tf < zcfg.maxFnSize
  · simp [hsz]
  · simp [hsz]

private theorem wfCheck_copyWidenCfg (cwcfg : CopyWidenConfig) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (TFlat.copyWidenWith cwcfg tf).wfCheck (pushTypes as []) [] = true :=
  TFlat.wfCheck_copyWidenWith cwcfg hwf

private theorem denoteFunc_copyWidenCfg (cwcfg : CopyWidenConfig) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (TFlat.copyWidenWith cwcfg tf) =
      Func.copyWidenWith cwcfg (denoteFunc (as := as) tf) := by
  dsimp only [TFlat.copyWidenWith, Func.copyWidenWith]
  rw [reifyFunc_denoteFunc_eq tf hwf, hwf, Bool.true_and]
  by_cases hsz : ZeroPeel.zpSize tf < cwcfg.maxFnSize
  · simp [hsz]
  · simp [hsz]

theorem addrRangeOptFlatWith_wfCheck (foldDisp : Bool) (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (addrRangeOptFlatWith foldDisp as tf).wfCheck (pushTypes as []) [] = true :=
  AddrRangeOpt.addrRangeOptFlatWith_wfCheck foldDisp tf hwf

theorem denoteFunc_addrRangeOptFlatWith (foldDisp : Bool) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (addrRangeOptFlatWith foldDisp as tf) =
      Func.addrRangeOptWith foldDisp (denoteFunc (as := as) tf) :=
  AddrRangeOpt.denoteFunc_addrRangeOptFlatWith foldDisp tf hwf

delegate_flat_pass addrRangeOptFlat Func.addrRangeOpt
  addrRangeOptFlat_wfCheck denoteFunc_addrRangeOptFlat addrRangeOptFlat_eq
  AddrRangeOpt.addrRangeOptFlat_wfCheck AddrRangeOpt.denoteFunc_addrRangeOptFlat
  AddrRangeOpt.addrRangeOptFlat_eq

delegate_flat_pass pathCondOptFlat Func.pathCondOpt
  pathCondOptFlat_wfCheck denoteFunc_pathCondOptFlat pathCondOptFlat_eq
  OptFlatPathCond.pathCondOptFlat_wfCheck OptFlatPathCond.denoteFunc_pathCondOptFlat
  OptFlatPathCond.pathCondOptFlat_eq

delegate_flat_pass condThreadPassFlat Func.condThreadPass
  condThreadPassFlat_wfCheck denoteFunc_condThreadPassFlat condThreadPassFlat_eq
  OptFlatBranch.condThreadPassFlat_wfCheck OptFlatBranch.denoteFunc_condThreadPassFlat
  OptFlatBranch.condThreadPassFlat_eq

/-- `condThreadLateOptFlatWith` preserves `wfCheck`. -/
theorem condThreadLateOptFlatWith_wfCheck
    (plans? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (condThreadLateOptFlatWith plans? as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [condThreadLateOptFlatWith]
  exact condThreadPassFlat_wfCheck as _
    (OptFlatPathCond.pathCondOptFlatWith_wfCheck plans? tf hwf)

private theorem pathCondOptWith_none {as rs : List Ty} (f : Func as rs) :
    Func.pathCondOptWith none f = Func.pathCondOpt f := by
  unfold Func.pathCondOptWith; rfl

/-- `denoteFunc (condThreadLateOptFlatWith plans? as tf) =
Func.condThreadLateOptWith plans? (denoteFunc tf)` under `wfCheck = true`. -/
theorem denoteFunc_condThreadLateOptFlatWith
    (plans? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (condThreadLateOptFlatWith plans? as tf) =
      Func.condThreadLateOptWith plans? (denoteFunc (as := as) tf) := by
  have hwf1 := OptFlatPathCond.pathCondOptFlatWith_wfCheck plans? tf hwf
  have hrm := (Func.renorm_eq_self (Func.condThreadPass_wf
    (Func.pathCondOptWith_wf plans? (Func.wf_of_denote (as := as) tf rfl)))).symm
  dsimp only [condThreadLateOptFlatWith]
  rw [denoteFunc_condThreadPassFlat as _ hwf1,
    OptFlatPathCond.denoteFunc_pathCondOptFlatWith plans? tf hwf]
  cases plans?
  · rw [pathCondOptWith_none] at hrm ⊢
    dsimp only [Func.condThreadLateOptWith, Func.condThreadLateOpt, Func.condThreadOpt]
    exact hrm
  · dsimp only [Func.condThreadLateOptWith, Func.condThreadOptWith]
    exact hrm

/-- `condThreadLateOptFlat` preserves `wfCheck`. -/
theorem condThreadLateOptFlat_wfCheck (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (condThreadLateOptFlat as tf).wfCheck (pushTypes as []) [] = true :=
  condThreadLateOptFlatWith_wfCheck none as tf hwf

/-- `denoteFunc (condThreadLateOptFlat as tf) = Func.condThreadLateOpt (denoteFunc tf)` under
`wfCheck = true`. -/
theorem denoteFunc_condThreadLateOptFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (condThreadLateOptFlat as tf) =
      Func.condThreadLateOpt (denoteFunc (as := as) tf) :=
  denoteFunc_condThreadLateOptFlatWith none as tf hwf

/-- `condThreadLateOptFlat as tf = reifyFunc (Func.condThreadLateOpt (denoteFunc tf))` under
`wfCheck = true`. -/
theorem condThreadLateOptFlat_eq (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    condThreadLateOptFlat as tf =
      reifyFunc (Func.condThreadLateOpt (denoteFunc (as := as) tf)) := by
  rw [← denoteFunc_condThreadLateOptFlat as tf hwf,
    reifyFunc_denoteFunc_eq _ (condThreadLateOptFlat_wfCheck as tf hwf)]

delegate_flat_pass_cfg tailDupFlat Func.tailDup TailDup.TailDupConfig, {},
  tailDupFlat_wfCheck denoteFunc_tailDupFlat tailDupFlat_eq
  OptFlatBranch.tailDupFlat_wfCheck OptFlatBranch.denoteFunc_tailDupFlat
  OptFlatBranch.tailDupFlat_eq

section PipelineProofs

private abbrev mkFS {as rs : List Ty} (flat : TFlat rs → TFlat rs) (phoas : Func as rs → Func as rs)
    (wf : ∀ tf, tf.wfCheck (pushTypes as []) [] = true →
      (flat tf).wfCheck (pushTypes as []) [] = true)
    (den : ∀ tf, tf.wfCheck (pushTypes as []) [] = true →
      denoteFunc (as := as) (flat tf) = phoas (denoteFunc (as := as) tf)) :
    OptFlatSimKit.FlatStage as rs := ⟨flat, phoas, wf, den⟩

private abbrev fsFold (as rs : List Ty) : OptFlatSimKit.FlatStage as rs :=
  mkFS (OptFlatValue.foldFlat as) Func.fold
    OptFlatValue.foldFlat_wfCheck OptFlatValue.denoteFunc_foldFlat

private abbrev fsCanon (as rs : List Ty) : OptFlatSimKit.FlatStage as rs :=
  mkFS (OptFlatValue.canonFlat as) Func.canon
    OptFlatValue.canonFlat_wfCheck OptFlatValue.denoteFunc_canonFlat

private abbrev fsCopy (as rs : List Ty) : OptFlatSimKit.FlatStage as rs :=
  mkFS (OptFlatValue.copyFlat as) Func.copy
    OptFlatValue.copyFlat_wfCheck OptFlatValue.denoteFunc_copyFlat

private abbrev fsGvn (as rs : List Ty) : OptFlatSimKit.FlatStage as rs :=
  mkFS (OptFlatValue.gvnFlat as) Func.gvn
    OptFlatValue.gvnFlat_wfCheck OptFlatValue.denoteFunc_gvnFlat

private abbrev fsDcePCfg (cfg : OptConfig) (as rs : List Ty) : OptFlatSimKit.FlatStage as rs :=
  mkFS (dcePFlatCfg cfg as)
    (fun f =>
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f) then 0 else cfg.dcePRounds
        Func.dceP f rds
      else f)
    (dcePFlatCfg_wfCheck cfg as) (denoteFunc_dcePFlatCfg cfg as)

private theorem denoteFunc_licmPureFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (OptFlatLoop.licmPureFlat as tf) =
      Func.licmPure (denoteFunc (as := as) tf) :=
  OptFlatSimKit.denoteFunc_of_flat_eq Func.licmPure_wf tf hwf
    (OptFlatLoop.licmPureFlat_eq tf hwf)

private abbrev lateTailCleanStages (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (loops size : Nat) (hasG : Bool) (as rs : List Ty) : List (OptFlatSimKit.FlatStage as rs) :=
  [ OptFlatSimKit.FlatStage.when cfg.gvn (fsGvn as rs)
  , OptFlatSimKit.FlatStage.when cfg.memLoad
      (mkFS (OptFlatMem.memLoadFlat as) Func.memLoad
        OptFlatMem.memLoadFlat_wfCheck OptFlatMem.denoteFunc_memLoadFlat)
  , OptFlatSimKit.FlatStage.when (cfg.licm && (!cfg.skipLeafLoopPasses || hasG))
      (mkFS (OptFlatLoop.licmPureFlat as) Func.licmPure
        OptFlatLoop.licmPureFlat_wfCheck (denoteFunc_licmPureFlat as))
  , fsFold as rs
  , OptFlatSimKit.FlatStage.when (cfg.pathCond && loops > 0 && size ≥ cfg.pathCondMinSize)
      (mkFS (fun t => OptFlatValue.foldFlat as (OptFlatPathCond.pathCondOptFlatWith p34? as t))
        (fun g => Func.fold (Func.pathCondOptWith p34? g))
        (fun t h => OptFlatValue.foldFlat_wfCheck _
          (OptFlatPathCond.pathCondOptFlatWith_wfCheck p34? t h))
        (fun t h => by
          rw [OptFlatValue.denoteFunc_foldFlat _
            (OptFlatPathCond.pathCondOptFlatWith_wfCheck p34? t h),
            OptFlatPathCond.denoteFunc_pathCondOptFlatWith p34? t h]))
  , OptFlatSimKit.FlatStage.when cfg.dceP
      (mkFS
        (OptFlatCfg.dcePWithFlat true false
          (if cfg.skipLeafLoopPasses && !hasG then 0 else cfg.dcePRounds) as)
        (Func.dceP · (if cfg.skipLeafLoopPasses && !hasG then 0 else cfg.dcePRounds))
        (OptFlatCfg.dcePWithFlat_wfCheck true false _)
        (OptFlatCfg.denoteFunc_dcePWithFlat true false _)) ]

theorem lateTailCleanFlatWithCfg_wfCheck (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (lateTailCleanFlatWithCfg cfg p34? as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [lateTailCleanFlatWithCfg]
  split
  · exact OptFlatSimKit.FlatStage.run_wfCheck
      (lateTailCleanStages cfg p34? (tflatLoops tf) (tflatSize tf) (hasAnyGroup tf) as rs) tf hwf
  · exact hwf

theorem denoteFunc_lateTailCleanFlatWithCfg (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (lateTailCleanFlatWithCfg cfg p34? as tf) =
      Func.lateTailCleanWithCfg cfg p34? (denoteFunc (as := as) tf) := by
  rw [Func.lateTailCleanWithCfg_eq, reifyFunc_denoteFunc_eq tf hwf]
  dsimp only [lateTailCleanFlatWithCfg]
  by_cases hg : (tflatLoops tf > 0 || tflatSize tf ≥ cfg.lateTailMinSize) = true
  · simp only [hg, ↓reduceIte]
    let st := lateTailCleanStages cfg p34? (tflatLoops tf) (tflatSize tf) (hasAnyGroup tf) as rs
    have hrun := OptFlatSimKit.FlatStage.run_denoteFunc st tf hwf
    have hEq : OptFlatSimKit.FlatStage.runPhoas st (denoteFunc (as := as) tf) =
        denoteFunc (as := as) (OptFlatSimKit.FlatStage.run st tf) := hrun.symm
    change denoteFunc (as := as) (OptFlatSimKit.FlatStage.run st tf) =
      Func.renorm (OptFlatSimKit.FlatStage.runPhoas st (denoteFunc (as := as) tf))
    rw [hEq]
    exact (Func.renorm_eq_self (Func.wf_of_denote _ rfl)).symm
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]

theorem lateTailCleanFlatWith_wfCheck
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (lateTailCleanFlatWith p34? as tf).wfCheck (pushTypes as []) [] = true :=
  lateTailCleanFlatWithCfg_wfCheck {} p34? as tf hwf

theorem denoteFunc_lateTailCleanFlatWith
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (lateTailCleanFlatWith p34? as tf) =
      Func.lateTailCleanWith p34? (denoteFunc (as := as) tf) := by
  rw [Func.lateTailCleanWith_eq]
  exact denoteFunc_lateTailCleanFlatWithCfg {} p34? as tf hwf

theorem lateTailCleanFlat_wfCheck (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (lateTailCleanFlat as tf).wfCheck (pushTypes as []) [] = true :=
  lateTailCleanFlatWith_wfCheck none as tf hwf

theorem denoteFunc_lateTailCleanFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (lateTailCleanFlat as tf) =
      Func.lateTailClean (denoteFunc (as := as) tf) := by
  rw [Func.lateTailClean_eq]
  exact denoteFunc_lateTailCleanFlatWithCfg {} none as tf hwf

private theorem synthesizePathCondCrossFlat_snd_eq (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    (synthesizePathCondCrossFlat as tf).2 = OptFlatPathCond.pathCondOptFlat as tf := by
  dsimp only [synthesizePathCondCrossFlat, OptFlatPathCond.pathCondOptFlat,
    OptFlatPathCond.crossOptOnceFlat]
  split <;> rfl

/-- `lateTailCleanSynthesizeCrossFlatWithCfg` produces the exact same `TFlat` as
`lateTailCleanFlatWithCfg cfg none`. -/
theorem lateTailCleanSynthesizeCrossFlatWithCfg_snd_eq (cfg : OptConfig)
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    (lateTailCleanSynthesizeCrossFlatWithCfg cfg as tf).2 =
      lateTailCleanFlatWithCfg cfg none as tf := by
  dsimp only [lateTailCleanSynthesizeCrossFlatWithCfg, lateTailCleanFlatWithCfg,
    OptFlatPathCond.pathCondOptFlatWith]
  cases (tflatLoops tf > 0 || tflatSize tf ≥ cfg.lateTailMinSize : Bool)
  · rfl
  · simp only [↓reduceIte]
    cases (cfg.pathCond && tflatLoops tf > 0 && tflatSize tf ≥ cfg.pathCondMinSize : Bool)
    · rfl
    · simp only [↓reduceIte, synthesizePathCondCrossFlat_snd_eq]

private theorem midStageSynthesizeCrossFlat_fst_aux (cfg : OptConfig) (lt : LegalTarget)
    (emitCross : Bool) (ef : TFlatFn) (tf4 : TFlat (lt.legalSig ef.rs))
    (hlate : cfg.enableLate = true) :
    (midStageSynthesizeCrossFlat cfg lt emitCross ef tf4).1 =
      ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs,
        let as' := lt.legalSig ef.as
        let tf5a := if cfg.condThread then condThreadLateOptFlatWith none as' tf4 else tf4
        let tf5b := OptFlatValue.foldFlat as' tf5a
        let tf5c := dcePFlatCfg cfg as' tf5b
        let tf5d :=
          if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup tf5c) then
            tailDupFlat as' tf5c
          else tf5c
        let tf5e := lateTailCleanFlatWithCfg cfg none as' tf5d
        if cfg.mergeRets then mergeRetsFlat tf5e else tf5e⟩ := by
  dsimp only [midStageSynthesizeCrossFlat]
  rw [hlate]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hc : (emitCross && cfg.condThread && CondThreadOpt.tflatHasGroup tf4)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · have h1 := Bool.and_eq_true_iff.mp hc
    have hct : cfg.condThread = true := (Bool.and_eq_true_iff.mp h1.1).2
    have hhg : CondThreadOpt.tflatHasGroup tf4 = true := h1.2
    simp only [hct, ↓reduceIte, condThreadLateOptFlatWith,
      OptFlatPathCond.pathCondOptFlatWith, OptFlatPathCond.pathCondOptFlat,
      OptFlatPathCond.crossOptOnceFlat, hhg,
      lateTailCleanSynthesizeCrossFlatWithCfg_snd_eq]

/-- `midStagePreCrossFlat` + `midStageSynthesizeCrossFlat` produces the exact same `TFlatFn` as
`midStageFlatCore cfg lt none none ef` regardless of `emitCross`, preventing oracle pipeline
drift. -/
theorem midStageSynthesizeCrossFlat_fst_eq (cfg : OptConfig) (lt : LegalTarget)
    (emitCross : Bool) (ef : TFlatFn) :
    (midStageSynthesizeCrossFlat cfg lt emitCross ef (midStagePreCrossFlat cfg lt ef)).1 =
      midStageFlatCore cfg lt none none ef := by
  cases hlate : cfg.enableLate
  · dsimp only [midStageSynthesizeCrossFlat, midStagePreCrossFlat, midStageFlatCore]
    simp only [hlate, Bool.not_false, ↓reduceIte]
  · rw [midStageSynthesizeCrossFlat_fst_aux cfg lt emitCross ef _ hlate]
    dsimp only [midStagePreCrossFlat, midStageFlatCore]
    simp only [hlate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

attribute [local irreducible]
  OptFlatValue.foldFlat OptFlatValue.copyFlat OptFlatValue.canonFlat OptFlatValue.gvnFlat
  OptFlatMem.memLoadFlat OptFlatMem.assumeBitsFlat OptFlatMem.divConstFlat
  OptFlatLoadGather.loadGatherFlat
  OptFlatCfg.dcePFlat OptFlatCfg.deadLoadElimFlat OptFlatCfg.ifOptFlat
  simplifyGroupFastFlat peelFastWithFlat peelFastFlat dcePFlatCfg licmFlat loopRotateFlat
  TFlat.zeroPeelWith TFlat.copyWidenWith legalFlat addrRangeOptFlatWith addrRangeOptFlat
  condThreadLateOptFlat
  condThreadLateOptFlatWith tailDupFlat lateTailCleanFlat lateTailCleanFlatWith
  lateTailCleanFlatWithCfg

private abbrev earlyStagesWith (cfg : OptConfig) (as rs : List Ty) :
    List (OptFlatSimKit.FlatStage as rs) :=
  [ fsFold as rs, fsCanon as rs, fsCopy as rs, fsGvn as rs, fsCopy as rs, fsFold as rs,
    OptFlatSimKit.FlatStage.whenPred
      (fun t => cfg.ifOpt && (!cfg.skipLeafLoopPasses || hasAnyGroup t))
      (mkFS (OptFlatCfg.ifOptFlat false as) (Func.ifOptWith false)
        (OptFlatCfg.ifOptFlat_wfCheck false) OptFlatCfg.denoteFunc_ifOptFlat_false),
    OptFlatSimKit.FlatStage.when cfg.simplifyGroup
      (mkFS (simplifyGroupFastFlat as) Func.simplifyGroupFast
        simplifyGroupFastFlat_wfCheck denoteFunc_simplifyGroupFastFlat),
    OptFlatSimKit.FlatStage.when cfg.peel
      (mkFS (peelFastWithFlat cfg.peelBudget cfg.peelMaxSize as)
        (Func.peelFastWith cfg.peelBudget cfg.peelMaxSize)
        (peelFastWithFlat_wfCheck cfg.peelBudget cfg.peelMaxSize)
        (denoteFunc_peelFastWithFlat cfg.peelBudget cfg.peelMaxSize)),
    OptFlatSimKit.FlatStage.whenPred
      (fun t => cfg.zeroPeel && (!cfg.skipLeafLoopPasses || hasAnyGroup t))
      (mkFS (TFlat.zeroPeelWith { peelBudget := cfg.zeroPeelBudget })
        (Func.zeroPeelWith { peelBudget := cfg.zeroPeelBudget })
        (wfCheck_zeroPeelCfg _) (denoteFunc_zeroPeelCfg _)),
    fsCopy as rs, fsFold as rs, fsDcePCfg cfg as rs ]

private abbrev midStagesWithCfg (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (as rs : List Ty) :
    List (OptFlatSimKit.FlatStage as rs) :=
  [ fsFold as rs, fsCanon as rs,
    OptFlatSimKit.FlatStage.when cfg.divConst
      (mkFS (OptFlatMem.divConstFlat as) Func.divConst
        OptFlatMem.divConstFlat_wfCheck OptFlatMem.denoteFunc_divConstFlat),
    fsCopy as rs,
    OptFlatSimKit.FlatStage.when cfg.memLoad
      (mkFS (OptFlatMem.memLoadFlat as) Func.memLoad
        OptFlatMem.memLoadFlat_wfCheck OptFlatMem.denoteFunc_memLoadFlat),
    OptFlatSimKit.FlatStage.when cfg.loadGather
      (mkFS (OptFlatLoadGather.loadGatherFlat as) Func.loadGather
        OptFlatLoadGather.loadGatherFlat_wfCheck OptFlatLoadGather.denoteFunc_loadGatherFlat),
    OptFlatSimKit.FlatStage.when cfg.gvn (fsGvn as rs),
    OptFlatSimKit.FlatStage.when cfg.assumeBits
      (mkFS (OptFlatMem.assumeBitsFlat as) Func.assumeBits
        OptFlatMem.assumeBitsFlat_wfCheck OptFlatMem.denoteFunc_assumeBitsFlat),
    fsFold as rs,
    OptFlatSimKit.FlatStage.when cfg.ifOpt
      (mkFS (OptFlatCfg.ifOptFlat true as) (Func.ifOptWith true)
        (OptFlatCfg.ifOptFlat_wfCheck true) OptFlatCfg.denoteFunc_ifOptFlat_true),
    OptFlatSimKit.FlatStage.when cfg.simplifyGroup
      (mkFS (simplifyGroupFastFlat as) Func.simplifyGroupFast
        simplifyGroupFastFlat_wfCheck denoteFunc_simplifyGroupFastFlat),
    OptFlatSimKit.FlatStage.when cfg.assumeElim
      (mkFS assumeElimFlat Func.assumeElim
        (fun _ => TFlat.wfCheck_assumeElim) denoteFunc_assumeElimFlat),
    OptFlatSimKit.FlatStage.when cfg.deadLoadElim
      (mkFS (OptFlatCfg.deadLoadElimFlat as) Func.deadLoadElim
        OptFlatCfg.deadLoadElimFlat_wfCheck OptFlatCfg.denoteFunc_deadLoadElimFlat),
    fsFold as rs,
    OptFlatSimKit.FlatStage.whenPred
      (fun t => cfg.copyWiden && (!cfg.skipLeafLoopPasses || hasAnyGroup t))
      (mkFS (TFlat.copyWidenWith { useVec16 }) (Func.copyWidenWith { useVec16 })
        (wfCheck_copyWidenCfg _) (denoteFunc_copyWidenCfg _)),
    OptFlatSimKit.FlatStage.when cfg.addrRange
      (mkFS (addrRangeOptFlatWith foldAddrDisp as) (Func.addrRangeOptWith foldAddrDisp)
        (addrRangeOptFlatWith_wfCheck foldAddrDisp as)
        (denoteFunc_addrRangeOptFlatWith foldAddrDisp as)),
    OptFlatSimKit.FlatStage.when cfg.gvn (fsGvn as rs),
    OptFlatSimKit.FlatStage.whenPred
      (fun t => cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup t))
      (mkFS (licmFlat as) Func.licm (licmFlat_wfCheck as) (denoteFunc_licmFlat as)),
    fsDcePCfg cfg as rs,
    OptFlatSimKit.FlatStage.whenPred
      (fun t => cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops t))
      (mkFS (loopRotateFlat as · LoopRotate.defaultRotConfig)
        (Func.loopRotate · LoopRotate.defaultRotConfig)
        (loopRotateFlat_wfCheck as · LoopRotate.defaultRotConfig)
        (denoteFunc_loopRotateFlat as · LoopRotate.defaultRotConfig)),
    OptFlatSimKit.FlatStage.when cfg.condThread
      (mkFS (condThreadLateOptFlatWith p12? as) (Func.condThreadLateOptWith p12?)
        (condThreadLateOptFlatWith_wfCheck p12? as) (denoteFunc_condThreadLateOptFlatWith p12? as)),
    fsFold as rs, fsDcePCfg cfg as rs,
    OptFlatSimKit.FlatStage.whenPred
      (fun t => cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup t))
      (mkFS (tailDupFlat as · {}) (Func.tailDup · {})
        (tailDupFlat_wfCheck as · {}) (denoteFunc_tailDupFlat as · {})),
    mkFS (lateTailCleanFlatWithCfg cfg p34? as) (Func.lateTailCleanWithCfg cfg p34?)
      (lateTailCleanFlatWithCfg_wfCheck cfg p34? as)
      (denoteFunc_lateTailCleanFlatWithCfg cfg p34? as),
    OptFlatSimKit.FlatStage.when cfg.mergeRets
      (mkFS mergeRetsFlat Func.mergeRets (fun _ => TFlat.wfCheck_mergeRets)
        denoteFunc_mergeRetsFlat) ]

/-- `earlyOptFlatWith` preserves `TFlatFn.wfCheck`. -/
theorem earlyOptFlatWith_wfCheck (cfg : OptConfig) (f : TFlatFn) (hwf : f.wfCheck = true) :
    (earlyOptFlatWith cfg f).wfCheck = true := by
  dsimp only [earlyOptFlatWith, TFlatFn.wfCheck]
  by_cases he : cfg.enableEarly = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact OptFlatSimKit.FlatStage.run_wfCheck (earlyStagesWith cfg f.as f.rs) f.body hwf
  · simp only [he, Bool.not_false, ↓reduceIte]
    exact hwf

/-- `(earlyOptFlatWith cfg f).toFn = f.toFn.earlyOptWith cfg` whenever `f.wfCheck = true`. -/
theorem earlyOptFlatWith_toFn (cfg : OptConfig) (f : TFlatFn) (hwf : f.wfCheck = true) :
    (earlyOptFlatWith cfg f).toFn = f.toFn.earlyOptWith cfg := by
  dsimp only [TFlatFn.toFn, Fn.earlyOptWith, earlyOptFlatWith]
  rw [Func.earlyOptWith_eq]
  by_cases he : cfg.enableEarly = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Func.earlyCore_eq]
    refine congrArg (Fn.mk f.name f.as f.rs) ?_
    let st := earlyStagesWith cfg f.as f.rs
    have hrun := OptFlatSimKit.FlatStage.run_denoteFunc st f.body hwf
    change denoteFunc (as := f.as) (OptFlatSimKit.FlatStage.run st f.body) =
      Func.renorm (OptFlatSimKit.FlatStage.runPhoas st (denoteFunc (as := f.as) f.body))
    rw [← hrun]
    exact (Func.renorm_eq_self (Func.wf_of_denote _ rfl)).symm
  · simp only [he, Bool.not_false, ↓reduceIte]
    refine congrArg (Fn.mk f.name f.as f.rs) ?_
    exact (Func.renorm_eq_self (Func.wf_of_denote f.body rfl)).symm

/-- `earlyOptFlat` preserves `TFlatFn.wfCheck`. -/
theorem earlyOptFlat_wfCheck (f : TFlatFn) (hwf : f.wfCheck = true) :
    (earlyOptFlat f).wfCheck = true :=
  earlyOptFlatWith_wfCheck {} f hwf

/-- `(earlyOptFlat f).toFn = f.toFn.earlyOpt` whenever `f.wfCheck = true`. -/
theorem earlyOptFlat_toFn (f : TFlatFn) (hwf : f.wfCheck = true) :
    (earlyOptFlat f).toFn = f.toFn.earlyOpt := by
  dsimp only [earlyOptFlat, Fn.earlyOpt]
  rw [Func.earlyOpt_eq]
  exact earlyOptFlatWith_toFn {} f hwf

/-- `midStageFlatCore` preserves `TFlatFn.wfCheck`. -/
theorem midStageFlatCore_wfCheck (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (ef : TFlatFn) (hwf : ef.wfCheck = true) :
    (midStageFlatCore cfg lt p12? p34? ef).wfCheck = true := by
  let as' := lt.legalSig ef.as
  let tf0 := legalFlat lt (as := ef.as) ef.body
  have h0 : tf0.wfCheck (pushTypes as' []) [] = true := by
    dsimp only [tf0]
    rw [legalFlat_eq lt ef.body hwf]
    exact wfCheck_reifyBridge (Func.legal_wf lt (Func.wf_of_denote ef.body rfl))
  dsimp only [midStageFlatCore, TFlatFn.wfCheck]
  by_cases hl : cfg.enableLate = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact OptFlatSimKit.FlatStage.run_wfCheck
      (midStagesWithCfg cfg lt.foldAddrDisp (lt.keepsPacked v4i32) p12? p34? as'
        (lt.legalSig ef.rs))
      tf0 h0
  · simp only [hl, Bool.not_false, ↓reduceIte]
    exact h0

/-- `(midStageFlatCore cfg lt p12? p34? ef).toFn` matches `Fn.midStageWithCfg cfg lt p12? p34?`. -/
theorem midStageFlatCore_toFn (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (ef : TFlatFn) (hwf : ef.wfCheck = true) :
    (midStageFlatCore cfg lt p12? p34? ef).toFn =
      ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs,
        (Fn.midStageWithCfg cfg lt p12? p34? ef.toFn).body⟩ := by
  let as' := lt.legalSig ef.as
  let tf0 := legalFlat lt (as := ef.as) ef.body
  have h0 : tf0.wfCheck (pushTypes as' []) [] = true := by
    dsimp only [tf0]
    rw [legalFlat_eq lt ef.body hwf]
    exact wfCheck_reifyBridge (Func.legal_wf lt (Func.wf_of_denote ef.body rfl))
  have d0 : denoteFunc (as := as') tf0 = Func.legal lt (denoteFunc (as := ef.as) ef.body) := by
    dsimp only [tf0]
    rw [legalFlat_eq lt ef.body hwf]
    exact Func.renorm_eq_self (Func.legal_wf lt (Func.wf_of_denote ef.body rfl))
  dsimp only [TFlatFn.toFn, midStageFlatCore]
  rw [Fn.midStageWithCfg_eq]
  by_cases hl : cfg.enableLate = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine congrArg (Fn.mk ef.name as' (lt.legalSig ef.rs)) ?_
    have hwfLeg : (Func.legal lt (denoteFunc (as := ef.as) ef.body)).Wf :=
      Func.legal_wf lt (Func.wf_of_denote (as := ef.as) ef.body rfl)
    have hwf1 := Func.lateCorePreWith_wf cfg hwfLeg
    have hwf2 := Func.lateCorePostWith_wf cfg hwf1
    have hwf3 := Func.lateCfgPreWithCfg_wf cfg lt.foldAddrDisp (lt.keepsPacked v4i32) hwf2
    have hwf4 := Func.lateLoopRotateWith_wf cfg hwf3
    have hwf5 := Func.lateCondThreadWithCfg_wf cfg p12? p34? hwf4
    rw [Func.renorm_eq_self hwf1, Func.renorm_eq_self hwf2, Func.renorm_eq_self hwf3,
      Func.renorm_eq_self hwf4, Func.renorm_eq_self hwf5,
      Func.lateCondThreadWithCfg_eq, Func.lateLoopRotateWith_eq, Func.lateCfgPostWith_eq,
      Func.lateCfgPreWithCfg_eq, Func.lateCorePostWith_eq, Func.lateCorePreWith_eq]
    let st := midStagesWithCfg cfg lt.foldAddrDisp (lt.keepsPacked v4i32) p12? p34? as'
      (lt.legalSig ef.rs)
    change denoteFunc (as := as') (OptFlatSimKit.FlatStage.run st tf0) = _
    rw [OptFlatSimKit.FlatStage.run_denoteFunc st tf0 h0, d0]
    dsimp only [OptFlatSimKit.FlatStage.runPhoas, List.foldl]
    rfl
  · simp only [hl, Bool.not_false, ↓reduceIte]
    refine congrArg (Fn.mk ef.name as' (lt.legalSig ef.rs)) ?_
    rw [d0]
    exact (Func.renorm_eq_self (Func.legal_wf lt (Func.wf_of_denote ef.body rfl))).symm

/-- `midStageFlatWithCfg` preserves `TFlatFn.wfCheck`. -/
theorem midStageFlatWithCfg_wfCheck (cfg : OptConfig) (lt : LegalTarget) (cd : List Nat)
    (ef : TFlatFn) (hwf : ef.wfCheck = true) :
    (midStageFlatWithCfg cfg lt cd ef).wfCheck = true := by
  dsimp only [midStageFlatWithCfg]
  split
  · exact midStageFlatCore_wfCheck cfg lt none none ef hwf
  · cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact midStageFlatCore_wfCheck cfg lt none none ef hwf
    | some p => exact midStageFlatCore_wfCheck cfg lt (some (p.1, p.2.1)) p.2.2 ef hwf

/-- `(midStageFlatWithCfg cfg lt cd ef).toFn = Fn.midFromEarlyWithCfg cfg lt cd ef.toFn`
whenever `ef.wfCheck = true`. -/
theorem midStageFlatWithCfg_toFn (cfg : OptConfig) (lt : LegalTarget) (cd : List Nat)
    (ef : TFlatFn) (hwf : ef.wfCheck = true) :
    (midStageFlatWithCfg cfg lt cd ef).toFn = Fn.midFromEarlyWithCfg cfg lt cd ef.toFn := by
  dsimp only [midStageFlatWithCfg, Fn.midFromEarlyWithCfg]
  split
  · exact midStageFlatCore_toFn cfg lt none none ef hwf
  · cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact midStageFlatCore_toFn cfg lt none none ef hwf
    | some p => exact midStageFlatCore_toFn cfg lt (some (p.1, p.2.1)) p.2.2 ef hwf

private theorem midStageWithCfg_default_eq (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    (Fn.midStageWithCfg {} lt p12? p34? ef).body = (Fn.midStageWith lt p12? p34? ef).body := by
  rw [Fn.midStageWithCfg_eq, Fn.midStageWith_eq]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Func.lateCorePre_def, Func.lateCorePost_def, Func.lateCfgPreWith_eq,
    Func.lateLoopRotate_eq, Func.lateCondThreadWith_eq]

/-- `midStageFlat` preserves `TFlatFn.wfCheck`. -/
theorem midStageFlat_wfCheck (lt : LegalTarget) (ef : TFlatFn) (hwf : ef.wfCheck = true) :
    (midStageFlat lt ef).wfCheck = true :=
  midStageFlatCore_wfCheck {} lt none none ef hwf

/-- `(midStageFlat lt ef).toFn = Fn.midFromEarly lt ef.toFn` whenever `ef.wfCheck = true`. -/
theorem midStageFlat_toFn (lt : LegalTarget) (ef : TFlatFn) (hwf : ef.wfCheck = true) :
    (midStageFlat lt ef).toFn = Fn.midFromEarly lt ef.toFn := by
  dsimp only [midStageFlat, Fn.midFromEarly]
  rw [midStageFlatCore_toFn {} lt none none ef hwf, midStageWithCfg_default_eq]
  refine congrArg (Fn.mk ef.name (lt.legalSig ef.as) (lt.legalSig ef.rs)) ?_
  rw [Fn.midStageWith_eq, Fn.midStage_eq, Func.lateCondThreadWith_eq, Func.lateCondThread_eq]

/-- `midStageFlatWith` preserves `TFlatFn.wfCheck`. -/
theorem midStageFlatWith_wfCheck (lt : LegalTarget) (cd : List Nat) (ef : TFlatFn)
    (hwf : ef.wfCheck = true) :
    (midStageFlatWith lt cd ef).wfCheck = true :=
  midStageFlatWithCfg_wfCheck {} lt cd ef hwf

/-- `(midStageFlatWith lt cd ef).toFn = Fn.midFromEarlyWith lt cd ef.toFn` whenever
`ef.wfCheck = true`. -/
theorem midStageFlatWith_toFn (lt : LegalTarget) (cd : List Nat) (ef : TFlatFn)
    (hwf : ef.wfCheck = true) :
    (midStageFlatWith lt cd ef).toFn = Fn.midFromEarlyWith lt cd ef.toFn := by
  dsimp only [midStageFlatWith, midStageFlatWithCfg, Fn.midFromEarlyWith]
  simp only [Bool.not_true, Bool.false_or]
  split
  · exact midStageFlat_toFn lt ef hwf
  · cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact midStageFlat_toFn lt ef hwf
    | some p =>
      rcases p with ⟨p1, p2, p34?⟩
      rw [midStageFlatCore_toFn {} lt (some (p1, p2)) p34? ef hwf, midStageWithCfg_default_eq]
      rfl

end PipelineProofs

section EndToEnd

attribute [local irreducible]
  earlyOptFlatWith earlyOptFlat midStageFlatCore midStageFlatWithCfg midStageFlat midStageFlatWith

/-- `compileFlatFnWithCfg cfg I lt h f = compileFnWithCfg cfg I lt h f.toFn` whenever
`f.wfCheck = true`. -/
theorem compileFlatFnWithCfg_eq_compileFnWithCfg (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (h : I.Hints) (f : TFlatFn) (hwf : f.wfCheck = true) :
    compileFlatFnWithCfg cfg I lt h f = compileFnWithCfg cfg I lt h f.toFn := by
  dsimp only [compileFlatFnWithCfg, lowerFlatFnPost, compileFnWithCfg, compileFnWithMid,
    Fn.midWithCfg]
  rw [hwf]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have heowf := earlyOptFlatWith_wfCheck cfg f hwf
  have heoto := earlyOptFlatWith_toFn cfg f hwf
  have hmwf := midStageFlatWithCfg_wfCheck cfg lt h.crossData (earlyOptFlatWith cfg f) heowf
  have hmto := midStageFlatWithCfg_toFn cfg lt h.crossData (earlyOptFlatWith cfg f) heowf
  rw [← heoto, ← hmto, TFlat.ext_eq_fn_ext _ hmwf,
    Rega.lowerFlatFn_eq_lowerFn I h
      (Fn.ext (midStageFlatWithCfg cfg lt h.crossData (earlyOptFlatWith cfg f)).toFn)
      (midStageFlatWithCfg cfg lt h.crossData (earlyOptFlatWith cfg f)) hmwf]
  rfl

/-- `compileFlatFn I lt h f = compileFn I lt h f.toFn` whenever `f.wfCheck = true`. -/
theorem compileFlatFn_eq_compileFn (I : Isa) (lt : LegalTarget) (h : I.Hints)
    (f : TFlatFn) (hwf : f.wfCheck = true) :
    compileFlatFn I lt h f = compileFn I lt h f.toFn := by
  dsimp only [compileFlatFn, lowerFlatFnPost, compileFn, compileFnWithMid, Fn.mid]
  rw [hwf]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have heowf := earlyOptFlat_wfCheck f hwf
  have heoto := earlyOptFlat_toFn f hwf
  have hmwf := midStageFlat_wfCheck lt (earlyOptFlat f) heowf
  have hmto := midStageFlat_toFn lt (earlyOptFlat f) heowf
  rw [← heoto, ← hmto, TFlat.ext_eq_fn_ext _ hmwf,
    Rega.lowerFlatFn_eq_lowerFn I h (Fn.ext (midStageFlat lt (earlyOptFlat f)).toFn)
      (midStageFlat lt (earlyOptFlat f)) hmwf]
  rfl

/-- Any successful `compileModuleFlatWithCfg` run implies the exact same output on
`compileModuleWithCfg` over `fs.map TFlatFn.toFn` (`std3` axioms only). -/
theorem compileModuleWithCfg_of_compileModuleFlatWithCfg (cfg : OptConfig) (I : Isa)
    (lt : LegalTarget) (raBytes : Nat) :
    ∀ (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
      (fs : List TFlatFn) (hs : List I.Hints)
      (code : List I.Directive) (bounds : List (Sym × Nat)),
      compileModuleFlatWithCfg cfg I lt raBytes extCallees exits nX fs hs = .ok (code, bounds) →
      compileModuleWithCfg cfg I lt raBytes extCallees exits nX (fs.map TFlatFn.toFn) hs =
        .ok (code, bounds)
  | _, _, _, [], [], _, _, h => h
  | _, _, _, [], _ :: _, _, _, h => by
    dsimp only [compileModuleFlatWithCfg] at h; cases h
  | _, _, _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleFlatWithCfg] at h; cases h
  | extCallees, exits, nX, f :: fs, h :: hs, code, bounds, hok => by
    dsimp only [compileModuleFlatWithCfg] at hok
    cases hwf : f.wfCheck
    · simp only [hwf, Bool.not_false, ↓reduceIte] at hok; cases hok
    · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have heowf := earlyOptFlatWith_wfCheck cfg f hwf
      have heoto := earlyOptFlatWith_toFn cfg f hwf
      have hsupp_eq : (f.toFn.earlyOptWith cfg).body.supportsSource lt =
          (earlyOptFlatWith cfg f).supportsSource lt := by
        rw [← heoto]
        exact TFlatFn.supportsSource_eq lt (earlyOptFlatWith cfg f) heowf
      cases hsup : (earlyOptFlatWith cfg f).supportsSource lt
      · simp only [hsup, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
      · simp only [hsup, ↓reduceIte] at hok
        have hmwf :=
          midStageFlatWithCfg_wfCheck cfg lt h.crossData (earlyOptFlatWith cfg f) heowf
        have hmto :=
          midStageFlatWithCfg_toFn cfg lt h.crossData (earlyOptFlatWith cfg f) heowf
        let ef := earlyOptFlatWith cfg f
        let mf := midStageFlatWithCfg cfg lt h.crossData ef
        have hext : TFlat.ext mf.body =
            Fn.ext (Fn.midFromEarlyWithCfg cfg lt h.crossData (f.toFn.earlyOptWith cfg)) := by
          rw [TFlat.ext_eq_fn_ext mf hmwf, hmto, heoto]
        have hlow : Rega.lowerFlatFn I h (TFlat.ext mf.body) mf =
            Rega.lowerFn I h
              (Fn.ext (Fn.midFromEarlyWithCfg cfg lt h.crossData (f.toFn.earlyOptWith cfg)))
              (Fn.midFromEarlyWithCfg cfg lt h.crossData (f.toFn.earlyOptWith cfg)) := by
          rw [hext]
          have h1 := Rega.lowerFlatFn_eq_lowerFn I h
            (Fn.ext (Fn.midFromEarlyWithCfg cfg lt h.crossData (f.toFn.earlyOptWith cfg))) mf hmwf
          rwa [hmto, heoto] at h1
        have hsig : (mf.name, mf.as, mf.rs) =
            (Fn.midFromEarlyWithCfg cfg lt h.crossData (f.toFn.earlyOptWith cfg)).sig := by
          have h1 : mf.toFn =
              Fn.midFromEarlyWithCfg cfg lt h.crossData (f.toFn.earlyOptWith cfg) := by
            rw [hmto, heoto]
          exact congrArg Fn.sig h1
        dsimp only [List.map, compileModuleWithCfg]
        simp only [hsupp_eq, hsup, ↓reduceIte]
        rw [← hlow, ← hext]
        split at hok
        · rename_i c b hlowOk hcbOk
          split at hok
          · rename_i cs bs hrest
            rw [hlowOk, hcbOk]
            dsimp only
            rw [← hsig]
            have ih := compileModuleWithCfg_of_compileModuleFlatWithCfg cfg I lt raBytes
              (((mf.name, mf.as, mf.rs), b) :: extCallees) exits nX fs hs cs bs hrest
            rw [ih]
            exact hok
          · simp at hok
        · cases hok
        · cases hok

/-- Any successful `compileModuleFlat` run implies the exact same output on `compileModule` over
`fs.map TFlatFn.toFn` (`std3` axioms only). -/
theorem compileModule_of_compileModuleFlat (I : Isa) (lt : LegalTarget) (raBytes : Nat) :
    ∀ (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
      (fs : List TFlatFn) (hs : List I.Hints)
      (code : List I.Directive) (bounds : List (Sym × Nat)),
      compileModuleFlat I lt raBytes extCallees exits nX fs hs = .ok (code, bounds) →
      compileModule I lt raBytes extCallees exits nX (fs.map TFlatFn.toFn) hs =
        .ok (code, bounds)
  | _, _, _, [], [], _, _, h => h
  | _, _, _, [], _ :: _, _, _, h => by
    dsimp only [compileModuleFlat] at h; cases h
  | _, _, _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleFlat] at h; cases h
  | extCallees, exits, nX, f :: fs, h :: hs, code, bounds, hok => by
    dsimp only [compileModuleFlat] at hok
    cases hwf : f.wfCheck
    · simp only [hwf, Bool.not_false, ↓reduceIte] at hok; cases hok
    · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have heowf := earlyOptFlat_wfCheck f hwf
      have heoto := earlyOptFlat_toFn f hwf
      have hsupp_eq : (f.toFn.earlyOpt).body.supportsSource lt =
          (earlyOptFlat f).supportsSource lt := by
        rw [← heoto]
        exact TFlatFn.supportsSource_eq lt (earlyOptFlat f) heowf
      cases hsup : (earlyOptFlat f).supportsSource lt
      · simp only [hsup, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
      · simp only [hsup, ↓reduceIte] at hok
        have hmwf := midStageFlatWith_wfCheck lt h.crossData (earlyOptFlat f) heowf
        have hmto := midStageFlatWith_toFn lt h.crossData (earlyOptFlat f) heowf
        let ef := earlyOptFlat f
        let mf := midStageFlatWith lt h.crossData ef
        have hext : TFlat.ext mf.body =
            Fn.ext (Fn.midFromEarlyWith lt h.crossData f.toFn.earlyOpt) := by
          rw [TFlat.ext_eq_fn_ext mf hmwf, hmto, heoto]
        have hlow : Rega.lowerFlatFn I h (TFlat.ext mf.body) mf =
            Rega.lowerFn I h (Fn.ext (Fn.midFromEarlyWith lt h.crossData f.toFn.earlyOpt))
              (Fn.midFromEarlyWith lt h.crossData f.toFn.earlyOpt) := by
          rw [hext]
          have h1 := Rega.lowerFlatFn_eq_lowerFn I h
            (Fn.ext (Fn.midFromEarlyWith lt h.crossData f.toFn.earlyOpt)) mf hmwf
          rwa [hmto, heoto] at h1
        have hsig : (mf.name, mf.as, mf.rs) =
            (Fn.midFromEarlyWith lt h.crossData f.toFn.earlyOpt).sig := by
          have h1 : mf.toFn = Fn.midFromEarlyWith lt h.crossData f.toFn.earlyOpt := by
            rw [hmto, heoto]
          exact congrArg Fn.sig h1
        dsimp only [List.map, compileModule]
        simp only [hsupp_eq, hsup, ↓reduceIte]
        rw [← hlow, ← hext]
        split at hok
        · rename_i c b hlowOk hcbOk
          split at hok
          · rename_i cs bs hrest
            rw [hlowOk, hcbOk]
            dsimp only
            rw [← hsig]
            have ih := compileModule_of_compileModuleFlat I lt raBytes
              (((mf.name, mf.as, mf.rs), b) :: extCallees) exits nX fs hs cs bs hrest
            rw [ih]
            exact hok
          · simp at hok
        · cases hok
        · cases hok

end EndToEnd

end

end LeanQbe.T
