module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Float64

open LeanQbe.T

@[expose] def plan : InlPlan := [("f64s_add", ["f64u_add"]), ("f64u_log10_u64", ["u64_mul128"])]

@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := [(("f64u_msb64", [i64], [i64]), 0)]

@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def ext_f64u_add : List (SigEntry × Nat) := [(("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_f64u_sub : List (SigEntry × Nat) := ext_f64u_add_slow

@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def ext_f64u_div : List (SigEntry × Nat) := ext_f64u_mul

@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) := ext_f64u_mul

@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := ext_f64u_round_pack

@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) := ext_f64u_mul

@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Float64
