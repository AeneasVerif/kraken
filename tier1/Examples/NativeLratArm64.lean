module

public import Tier1.Host.Arm64
public import Examples.NativeLrat
public meta import Lean
public meta import Tier1.Host.Arm64
public meta import Examples.NativeLrat

/-! Native AArch64 Binary LRAT showcase (`Tier1.Host.Arm64` + `Examples.NativeLrat`). -/

set_option autoImplicit false

namespace Examples.NativeLratArm64

open Std.Sat LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes LratDemo

public section

public theorem rup_del_unsat :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  rw [LratDemo.nvDimacsBytes_eq]
  native_lrat_unsat 512 nvDimacsLit nvLratAcceptBytes

public theorem non_rup_rat_bytes_unsat :
    ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
  rw [nvRatDimacsBytes_eq]
  change ∃ cnf, parseDimacs nvRatDimacsLit = some cnf ∧ cnf.Unsat
  native_lrat_unsat 1024 nvRatDimacsLit nvRatAcceptBytes

public theorem nvRatCnf_unsat_attested : nvRatCnf.Unsat := by
  obtain ⟨cnf, hp, hu⟩ := non_rup_rat_bytes_unsat
  have hparse : parseDimacs nvRatDimacsBytes = some nvRatCnf :=
    parseDimacs_encodeDimacs nvRatCnf_valid
  rw [hparse] at hp
  exact Option.some.inj hp ▸ hu

public theorem invalid_rup_rejected : True := by
  fail_if_success
    have : ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
      rw [LratDemo.nvDimacsBytes_eq]
      native_lrat_unsat 512 nvDimacsLit nvLratRejectBytes
  trivial

public theorem omitted_rat_hint_rejected : True := by
  fail_if_success
    have : ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
      rw [nvRatDimacsBytes_eq]
      change ∃ cnf, parseDimacs nvRatDimacsLit = some cnf ∧ cnf.Unsat
      native_lrat_unsat 1024 nvRatDimacsLit nvRatRejectOmitBytes
  trivial

end

run_meta do
  auditLratDemo
    [``rup_del_unsat, ``non_rup_rat_bytes_unsat, ``nvRatCnf_unsat_attested]
    [``invalid_rup_rejected, ``omitted_rat_hint_rejected]

#print axioms rup_del_unsat
#print axioms non_rup_rat_bytes_unsat
#print axioms nvRatCnf_unsat_attested
#print axioms invalid_rup_rejected
#print axioms omitted_rat_hint_rejected

end Examples.NativeLratArm64
