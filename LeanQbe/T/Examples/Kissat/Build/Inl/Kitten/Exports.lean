module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Kitten.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kitten_max_vars",
  as := [i64],
  rs := [i64],
  body :=
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl,
      (.var 0, .imm (BitVec.ofNat 64 24576), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm (BitVec.ofNat 64 0), ())) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl,
      (.var 1, .imm (BitVec.ofNat 64 524288), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm (BitVec.ofNat 64 8192), ())) <|
    TFlat.let_ (ts := [i64]) ⟨.sub i64, (.var 2, .imm (BitVec.ofNat 64 1312), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.udiv 64, (.var 0, .imm (BitVec.ofNat 64 45), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.and i64,
      (.var 0, .imm (BitVec.ofNat 64 18446744073709551552), ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl,
      (.var 0, .imm (BitVec.ofNat 64 512), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm (BitVec.ofNat 64 512), ())) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl,
      (.var 1, .imm (BitVec.ofNat 64 8192), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm (BitVec.ofNat 64 8192), ())) <|
    TFlat.ret (.var 2, ()) }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Kitten.Exports
