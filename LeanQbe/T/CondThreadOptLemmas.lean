module

public import LeanQbe.T.CondThreadOptLemmas0
public import LeanQbe.T.CondThreadOptLemmas1
public import LeanQbe.T.CondThreadOptLemmas3
public import LeanQbe.T.CondThreadOptLemmas4
public import LeanQbe.T.CondThreadOptCrossLemmas
public import LeanQbe.T.CondThreadOptLemmas2
import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for `CondThreadOpt`

Proves relational well-formedness (`*_wf`), weakest-precondition semantics preservation (`*_spec`
and `condThread_ok`), and call/exit well-scopedness (`*_callsOk`) for:

* `Func.pathCondOpt` (lexical identity tracking, symbolic `zext`/`sext` keys, comparison
  implication tables `cmpImplies` / `cmpConstImplies` / `factImpliesCmpBits`, and dominating edge
  fact refutation),
* `Func.condThreadWithPlan` / `Func.condThreadPass` (verified `validateCTPlan` + bool-parameter
  splitting and depth-1 bounded constant-arg head threading), and
* Combined entrypoints `Func.condThreadOpt`, `condThread_ok`, `Fn.condThreadOpt`, and
  `Func.condThreadLateOpt`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open CondThreadOpt CondThreadOptImpl

/-- `Func.condThreadOpt` preserves relational well-formedness `Func.Wf`. -/
theorem Func.condThreadOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.condThreadOpt f).Wf :=
  Func.condThreadPass_wf (Func.pathCondOpt_wf hf)

/-- `Func.condThreadOpt` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.condThreadOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.condThreadOpt f) xs m Q X :=
  Func.condThreadPass_spec (Func.pathCondOpt_wf hf) (Func.pathCondOpt_spec hf h)

/-- Full semantic preservation of `Func.condThreadOpt` under `Func.wp` / `Func.spec`. -/
theorem condThread_ok {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wp Γ (Func.condThreadOpt f) xs m Q X :=
  Func.condThreadOpt_spec hf h

/-- `Func.condThreadOpt` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.condThreadOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadOpt f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  Func.condThreadPass_callsOk (Func.pathCondOpt_wf hf) (Func.pathCondOpt_callsOk hf hc)

/-- `Fn.condThreadOpt` preserves `Fn.Wf`. -/
theorem Fn.condThreadOpt_wf {fn : Fn} (hf : fn.Wf) : (fn.condThreadOpt).Wf :=
  Func.condThreadOpt_wf hf

/-- `Fn.condThreadOpt` refines `Func.spec`. -/
theorem Fn.condThreadOpt_spec {fn : Fn} (hf : fn.Wf)
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (fn.condThreadOpt).body xs m Q X :=
  Func.condThreadOpt_spec hf h

/-- `Fn.condThreadOpt` preserves `Fn.callsOk`. -/
theorem Fn.condThreadOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hf : fn.Wf) (hc : fn.callsOk allowed exits) :
    (fn.condThreadOpt).callsOk allowed exits :=
  Func.condThreadOpt_callsOk hf hc

/-- `Func.condThreadLateOpt` preserves relational well-formedness `Func.Wf`. -/
theorem Func.condThreadLateOpt_wf {as rs : List Ty} (f : Func as rs) :
    (Func.condThreadLateOpt f).Wf :=
  Func.renorm_wf _

/-- `Func.condThreadLateOpt` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.condThreadLateOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.condThreadLateOpt f) xs m Q X :=
  Func.renorm_spec (Func.condThreadOpt_wf hf) (Func.condThreadOpt_spec hf h)

/-- `Func.condThreadLateOpt` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.condThreadLateOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadLateOpt f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  simpa [Func.condThreadLateOpt, Func.renorm, denoteFunc, reifyFunc] using
    denote_toTFlat_callsOk
      ((Func.condThreadOpt_wf hf) K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
      as.length 0 (pushTup (Tup.units as) []) [] (Func.condThreadOpt_callsOk hf hc)

/-- `Func.condThreadOptWith` preserves relational well-formedness `Func.Wf`. -/
theorem Func.condThreadOptWith_wf (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.condThreadOptWith plans? f).Wf :=
  Func.condThreadPass_wf (Func.pathCondOptWith_wf plans? hf)

/-- `Func.condThreadOptWith` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.condThreadOptWith_spec (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.condThreadOptWith plans? f) xs m Q X :=
  Func.condThreadPass_spec (Func.pathCondOptWith_wf plans? hf)
    (Func.pathCondOptWith_spec plans? hf h)

/-- `Func.condThreadOptWith` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.condThreadOptWith_callsOk {allowed : List SigEntry} {exits : List Sym}
    (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadOptWith plans? f) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
  Func.condThreadPass_callsOk (Func.pathCondOptWith_wf plans? hf)
    (Func.pathCondOptWith_callsOk plans? hf hc)

/-- `Func.condThreadLateOptWith` preserves relational well-formedness `Func.Wf`. -/
theorem Func.condThreadLateOptWith_wf (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    (Func.condThreadLateOptWith plans? f).Wf := by
  unfold Func.condThreadLateOptWith
  cases plans? with
  | none => exact Func.condThreadLateOpt_wf f
  | some _ => exact Func.renorm_wf _

/-- `Func.condThreadLateOptWith` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.condThreadLateOptWith_spec (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.condThreadLateOptWith plans? f) xs m Q X := by
  unfold Func.condThreadLateOptWith
  cases plans? with
  | none => exact Func.condThreadLateOpt_spec hf h
  | some ps =>
    exact Func.renorm_spec (Func.condThreadOptWith_wf (some ps) hf)
      (Func.condThreadOptWith_spec (some ps) hf h)

/-- `Func.condThreadLateOptWith` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.condThreadLateOptWith_callsOk {allowed : List SigEntry} {exits : List Sym}
    (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadLateOptWith plans? f) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  unfold Func.condThreadLateOptWith
  cases plans? with
  | none => exact Func.condThreadLateOpt_callsOk hf hc
  | some ps =>
    simpa [Func.renorm, denoteFunc, reifyFunc] using
      denote_toTFlat_callsOk
        ((Func.condThreadOptWith_wf (some ps) hf) K UnitV KL (fun _ => Unit)
          (Tup.levels as 0) (Tup.units as))
        as.length 0 (pushTup (Tup.units as) []) [] (Func.condThreadOptWith_callsOk (some ps) hf hc)

end LeanQbe.T
