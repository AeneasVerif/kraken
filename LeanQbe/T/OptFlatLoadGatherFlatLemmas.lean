/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatLoadGather
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.Module
import LeanQbe.T.OptFlatLoadGatherLemmas1
import LeanQbe.T.OptFlatCfgLemmas0
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.DceLemmas
import LeanQbe.T.MainLinkReuseCalls

/-!
# Native `TFlat` Bridge Soundness for `OptFlatLoadGather.loadGatherFlat`

Composes `OptFlatLoadGatherCore.loadGatherCoreFlat` soundness (`OptFlatLoadGatherLemmas1`) with
`OptFlatCfg.dceWithFlat true true` (`OptFlatCfgLemmas0`, `DceLemmas`, `MainLinkReuseCalls`) to
provide `loadGatherFlat_wfCheck`, `loadGatherFlat_callsOk`, `loadGatherFlat_spec`, and
`denoteFunc_loadGatherFlat` for `MainFlatLemmas`, `FastInterp.IrPrepassLemmas`, and
`OptFlatLoadGatherLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatLoadGather

/-- Express `loadGatherFlat` in terms of `loadGatherCoreFlat` and `OptFlatCfg.dceWithFlat`. -/
public theorem loadGatherFlat_eq_dceCore (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    loadGatherFlat as tf =
      if (planLoadGather as.length .empty .empty tf).2.2 then
        OptFlatCfg.dceWithFlat true true as (loadGatherCoreFlat as tf)
      else tf := by
  dsimp only [loadGatherFlat, loadGatherCoreFlat]
  rcases hpl : planLoadGather as.length .empty .empty tf with ⟨_, plan, anyRw⟩
  cases anyRw <;> rfl

/-- `loadGatherFlat` preserves `TFlat.wfCheck`. -/
public theorem loadGatherFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (loadGatherFlat as tf).wfCheck (pushTypes as []) [] = true := by
  rw [loadGatherFlat_eq_dceCore]
  cases (planLoadGather as.length .empty .empty tf).2.2 with
  | false => exact hwf
  | true =>
    exact OptFlatCfg.dceWithFlat_wfCheck true true _ (loadGatherCoreFlat_wfCheck tf hwf)

/-- `loadGatherFlat` preserves `Expr.callsOk` on `denoteFunc`. -/
public theorem loadGatherFlat_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : (denoteFunc (as := as) tf (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits) :
    (denoteFunc (as := as) (loadGatherFlat as tf) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  rw [loadGatherFlat_eq_dceCore]
  cases (planLoadGather as.length .empty .empty tf).2.2 with
  | false => exact hc
  | true =>
    simp only [↓reduceIte]
    have hwf1 := loadGatherCoreFlat_wfCheck tf hwf
    rw [OptFlatCfg.denoteFunc_dceWithFlat true true _ hwf1]
    exact Func.dceWith_callsOk true true (Func.wf_of_denote _ rfl)
      (loadGatherCoreFlat_callsOk tf hwf hc)

/-- `loadGatherFlat` preserves `Func.wp`. -/
public theorem loadGatherFlat_spec {Γ : Env} {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.wp Γ (denoteFunc (as := as) (loadGatherFlat as tf)) xs m Q X := by
  rw [loadGatherFlat_eq_dceCore]
  cases (planLoadGather as.length .empty .empty tf).2.2 with
  | false => exact hwp
  | true =>
    simp only [↓reduceIte]
    have hwf1 := loadGatherCoreFlat_wfCheck tf hwf
    rw [OptFlatCfg.denoteFunc_dceWithFlat true true _ hwf1]
    exact Func.dceWith_spec true true (Func.wf_of_denote _ rfl)
      (loadGatherCoreFlat_spec tf hwf xs m Q X hwp)

/-- `denoteFunc (loadGatherFlat as tf) = Func.loadGather (denoteFunc tf)` under `wfCheck`. -/
public theorem denoteFunc_loadGatherFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (loadGatherFlat as tf) =
      Func.loadGather (denoteFunc (as := as) tf) := by
  dsimp only [Func.loadGather]
  rw [reifyFunc_denoteFunc_eq tf hwf, loadGatherFlat_eq_dceCore]
  cases (planLoadGather as.length .empty .empty tf).2.2 with
  | false => rfl
  | true =>
    exact OptFlatCfg.denoteFunc_dceWithFlat true true _ (loadGatherCoreFlat_wfCheck tf hwf)

end OptFlatLoadGather
end LeanQbe.T
