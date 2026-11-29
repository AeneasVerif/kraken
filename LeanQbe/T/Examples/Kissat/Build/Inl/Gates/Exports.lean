module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_find_if_then_else_gate_fallback",
  as := [i64, i32, i32, i32],
  rs := [.bool],
  body :=
    TFlat.call "kissat_find_ite_gate_side_fallback" (as := [i64, i32, i32, i32, .bool]) [.bool]
      (.var 3, .var 2, .var 1, .var 0, .imm false, ()) <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm true, ())) <|
    TFlat.call "kissat_find_ite_gate_side_fallback" (as := [i64, i32, i32, i32, .bool]) [.bool]
      (.var 4, .var 3, .var 2, .var 1, .imm true, ()) <|
    TFlat.ret (.var 0, ()) }

@[expose] def flat1 : TFlatFn := {
  name := "kissat_find_if_then_else_gate",
  as := [i64, i32, i32, i32],
  rs := [.bool],
  body :=
    TFlat.call "kissat_find_ite_gate_side" (as := [i64, i32, i32, i32, .bool]) [.bool]
      (.var 3, .var 2, .var 1, .var 0, .imm false, ()) <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm true, ())) <|
    TFlat.call "kissat_find_ite_gate_side" (as := [i64, i32, i32, i32, .bool]) [.bool]
      (.var 4, .var 3, .var 2, .var 1, .imm true, ()) <|
    TFlat.ret (.var 0, ()) }

@[expose] def fns : List Fn := [flat0.toFn, flat1.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports
