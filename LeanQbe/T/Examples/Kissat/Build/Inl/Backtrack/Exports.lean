module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_assign",
  as := [i64, i32, i32],
  rs := [],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .imm (BitVec.ofNat 64 160), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 0, ())⟩ <|
    TFlat.call "kissat_assign_at_level" (as := [i64, i32, i32, i32]) []
      (.var 5, .var 4, .var 3, .var 0, ()) <|
    TFlat.ret () }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack.Exports
