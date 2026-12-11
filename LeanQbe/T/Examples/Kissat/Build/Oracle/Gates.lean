module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Gates

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_eliminate_variable_score", ["kissat_count_watches"]),
  ("kissat_elim_heap_push", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_bve_elim_clause", ["kissat_dec_clause_count"])
]

@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64s_add", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 112)]

@[expose] def sigs_kissat_bve_elim_clause : List SigEntry :=
  [("kissat_elim_heap_push", [i64, i64, i32], [i64])]

@[expose] def sigs_kissat_find_and_gate : List SigEntry :=
  [("kissat_bve_elim_clause", [i64, i32, i32], [])]

@[expose] def sigs_kissat_bve_get_ternary_clause : List SigEntry := sigs_kissat_find_and_gate

@[expose] def sigs_kissat_match_ternary_clause : List SigEntry := sigs_kissat_find_and_gate

@[expose] def sigs_kissat_find_ite_gate_side : List SigEntry :=
  [("kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool]),
   ("kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32])]

@[expose] def ext : List (SigEntry × Nat) := ext_kissat_eliminate_variable_score

end LeanQbe.T.Examples.Kissat.Build.Oracle.Gates
