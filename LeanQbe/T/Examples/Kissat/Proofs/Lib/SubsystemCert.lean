/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Pure Leaf Subsystem Certificate Fold & Table Lookup (`Kissat.Proofs.Lib.SubsystemCert`)

Pure `CanonicalEnv` assembly utilities with ZERO `Src.*`, ZERO `FullMem`, and ZERO `HdrRecord`
dependencies:
1. `SpecTable.has_at`: O(1)-style indexed capability projection from `Γ.Sat tbl`.
2. `SubsystemCert` and `SubsystemCert.fold`: composable segment certificate bundle and fold.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib

open LeanQbe.T

/-- Project an `XFree` capability from `Γ.Sat tbl` using an explicit table index `i`. -/
public theorem SpecTable.has_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (i : Nat) {e : SpecEntry} (hi : tbl[i]? = some e) (hX : e.spec.XFree) :
    Γ.Has e.name e.spec :=
  Env.Sat.has hSat (List.mem_of_getElem? hi) hX

/-- Lift a weakened callee row `e_dep` from a stronger canonical row `e_canon ∈ tbl`. -/
public theorem Env.Sat.has_of_le {Γ : Env} {tbl : List SpecEntry} (hTotal : Γ.Sat tbl)
    {name : Sym} {as rs : List Ty} {S_dep S_canon : Spec as rs} {b : Bool}
    (hmem : (⟨name, as, rs, S_canon, b⟩ : SpecEntry) ∈ tbl)
    (hle : S_dep.Le S_canon) :
    Γ.Has name (⟨name, as, rs, S_dep, b⟩ : SpecEntry).eff :=
  fun xs m Q X h => hTotal _ hmem xs m Q X (hle xs m Q _ h)

/-- Self-contained certificate bundle for one subsystem (`Cert.lean` / `Proofs/<File>.lean`). -/
public structure SubsystemCert where
  fns          : List Fn
  specs        : List SpecEntry
  deps         : List SpecEntry
  specs_sigs   : specs.map SpecEntry.sig = fns.map Fn.sig
  specs_noExit : specs.all SpecEntry.noExit = true
  cert         : SegCert deps fns specs

namespace SubsystemCert

/-- Concatenated `Fn` list across a list of subsystem certificates. -/
@[expose] public def allFns (certs : List SubsystemCert) : List Fn :=
  certs.flatMap SubsystemCert.fns

/-- Concatenated `SpecEntry` table across a list of subsystem certificates. -/
@[expose] public def allSpecs (certs : List SubsystemCert) : List SpecEntry :=
  certs.flatMap SubsystemCert.specs

public theorem noExit_mem (c : SubsystemCert) : ∀ e ∈ c.specs, e.noExit = true :=
  fun e he => List.all_eq_true.mp c.specs_noExit e he

public theorem names (c : SubsystemCert) : c.specs.map SpecEntry.name = c.fns.map Fn.name :=
  names_eq_of_sigs_eq c.specs_sigs

public theorem allSpecs_sigs :
    ∀ certs : List SubsystemCert,
      (allSpecs certs).map SpecEntry.sig = (allFns certs).map Fn.sig
  | [] => rfl
  | c :: cs => by
    simp only [allSpecs, allFns, List.flatMap_cons, List.map_append, c.specs_sigs]
    exact congrArg (_ ++ ·) (allSpecs_sigs cs)

public theorem allSpecs_noExit :
    ∀ certs : List SubsystemCert, (allSpecs certs).all SpecEntry.noExit = true
  | [] => rfl
  | c :: cs => by
    simp only [allSpecs, List.flatMap_cons, List.all_append, c.specs_noExit, Bool.true_and]
    exact allSpecs_noExit cs

public theorem fold_tableImpl_aux {Γ : Env} {totalSpecs : List SpecEntry}
    (hTotal : Γ.Sat totalSpecs) :
    ∀ cs : List SubsystemCert,
      (∀ c ∈ cs, ∀ e ∈ c.deps, e ∈ totalSpecs) →
      Γ.Sat (allSpecs cs) →
      TableImpl Γ (allFns cs) (allSpecs cs)
  | [], _, _ => trivial
  | c :: cs, hdeps, hSat => by
    have hSat' : Γ.Sat (c.specs ++ allSpecs cs) := by
      simpa [allSpecs, List.flatMap_cons] using hSat
    have hdeps_c : Γ.Sat c.deps := fun e he => hTotal e (hdeps c List.mem_cons_self e he)
    have himpl_c := c.cert Γ hdeps_c hSat'.left
    have himpl_cs := fold_tableImpl_aux hTotal cs
      (fun c' hc' => hdeps c' (List.mem_cons_of_mem _ hc')) hSat'.right
    simpa [allFns, allSpecs, List.flatMap_cons] using
      TableImpl.append_sigs himpl_c c.specs_sigs himpl_cs

/-- Fold a list of subsystem certificates into a single closed `SubsystemCert` (`deps := []`),
replacing manual `sigs_append` / `noExit_append` / `t1..tN` chains. -/
@[expose] public def fold (certs : List SubsystemCert)
    (hdeps : ∀ c ∈ certs, ∀ e ∈ c.deps, e ∈ allSpecs certs) : SubsystemCert where
  fns := allFns certs
  specs := allSpecs certs
  deps := []
  specs_sigs := allSpecs_sigs certs
  specs_noExit := allSpecs_noExit certs
  cert := fun _ _ hSat => fold_tableImpl_aux hSat certs hdeps hSat

/-- Recursive `TableImpl` helper for `foldSat` with `Env.Sat`-level callee weakening. -/
public theorem foldSat_tableImpl_aux {Γ : Env} :
    ∀ cs : List SubsystemCert,
      (∀ c ∈ cs, Γ.Sat c.deps) →
      Γ.Sat (allSpecs cs) →
      TableImpl Γ (allFns cs) (allSpecs cs)
  | [], _, _ => trivial
  | c :: cs, hdeps, hSat => by
    have hSat' : Γ.Sat (c.specs ++ allSpecs cs) := by
      simpa [allSpecs, List.flatMap_cons] using hSat
    have himpl_c := c.cert Γ (hdeps c List.mem_cons_self) hSat'.left
    have himpl_cs := foldSat_tableImpl_aux cs
      (fun c' hc' => hdeps c' (List.mem_cons_of_mem _ hc')) hSat'.right
    simpa [allFns, allSpecs, List.flatMap_cons] using
      TableImpl.append_sigs himpl_c c.specs_sigs himpl_cs

/-- Generalized `fold` allowing `Spec.Le` / `Env.Sat` callee weakening across subsystems. -/
@[expose] public def foldSat (certs : List SubsystemCert)
    (hdeps : ∀ (Γ : Env), Γ.Sat (allSpecs certs) → ∀ c ∈ certs, Γ.Sat c.deps) :
    SubsystemCert where
  fns := allFns certs
  specs := allSpecs certs
  deps := []
  specs_sigs := allSpecs_sigs certs
  specs_noExit := allSpecs_noExit certs
  cert := fun Γ _ hSat => foldSat_tableImpl_aux certs (hdeps Γ hSat) hSat

end SubsystemCert

end LeanQbe.T.Examples.Kissat.Proofs.Lib
