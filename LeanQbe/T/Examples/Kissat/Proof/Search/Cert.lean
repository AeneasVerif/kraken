/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Search.CalleeShim0
public import LeanQbe.T.Examples.Kissat.Proof.Search.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.Examples.Kissat.Proof.Search.CalleeShim1

/-!
# Segment Certificate for `Src.Search` (`Proof.Search.Cert`)

Defines `deps` (`searchDeps`), table metadata (`specs_sigs`, `specs_nodup`, `specs_noExit`),
`cert : SegCert deps Src.Search.fns Spec.specs`, and concrete UNSAT non-vacuity (`cert_unsat_nv`)
for `kissat_solve_bytes_body` by delegating all `5` functions (`kissat_preprocess`,
`kissat_simplify`, `kissat_search`, `kissat_solve_bytes_seeded`, `kissat_solve_bytes`) to the
FrameCalc WP proofs in `Proofs.Search.*` via `Proof.Search.{Shim, CalleeShim0, CalleeShim1}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Search

open Std Std.Sat Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Src.Search
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-- Combined upstream specification table across the `19` `Proof.*.Spec` callees of
`Src.Search.fns` (`165` distinct symbols). -/
@[expose] def deps : List SpecEntry := searchDeps

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Search.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : Spec.specs.all SpecEntry.noExit = true := rfl

theorem cert : SegCert deps Src.Search.fns Spec.specs := search_cert

theorem cert_unsat_nv {Γ : Env} (hSat : Γ.Sat Spec.specs) :
    Func.wp Γ kissat_solve_bytes_body
      (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
        nvM6UnsatWorkPtr, BitVec.ofNat 64 nvM6WorkLen, 16#64, ())
      nvM6UnsatInitMem
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          r = 20#64 ∧ nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen) m')
      (fun _ _ _ _ => False) :=
  search_cert_unsat_nv hSat

end LeanQbe.T.Examples.Kissat.Proof.Search
