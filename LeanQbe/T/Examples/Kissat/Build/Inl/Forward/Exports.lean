module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Forward.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_forward_flush_large",
  as := [i64],
  rs := [],
  body :=
    TFlat.call "kissat_factor_flush_large" (as := [i64]) [] (.var 0, ()) <|
    TFlat.ret () }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Forward.Exports
