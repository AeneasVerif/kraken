module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_propagate_ignore",
  as := [i64, i64],
  rs := [i64],
  body :=
    TFlat.call "kissat_propagate_ignore_hot" (as := [i64, i64]) [i64] (.var 1, .var 0, ()) <|
    TFlat.ret (.var 0, ()) }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch.Exports
