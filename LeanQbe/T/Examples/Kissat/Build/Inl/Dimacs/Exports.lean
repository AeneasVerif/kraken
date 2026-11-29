module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Dimacs.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_skip_ws_comments",
  as := [i64, i64],
  rs := [i64],
  body :=
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.ret (.var 0, ())) <|
      TBlocks.nil) <|
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 1, ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.load i8 (.var 1) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 8 64, (.var 0, ())⟩ <|
          TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.jump (ts := [i64]) 1 (.var 0, ())) <|
            TBlocks.nil) <|
          TFlat.group (sig := [[.bool]])
            (TBlocks.cons (ts := [.bool])
            (TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 4, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.jump (ts := [i64]) 1 (.var 0, ())) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 1, .imm (BitVec.ofNat 64 99), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 5, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.jump (ts := [i64]) 2 (.var 0, ())) <|
            TBlocks.nil) <|
            TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 8, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.load i8 (.var 1) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 8 64, (.var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 3, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 1, .imm (BitVec.ofNat 64 10), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 1 (.var 1, ())) <|
            TFlat.jump (ts := [i64]) 0 (.var 1, ())) <|
            TFlat.jump (ts := [i64]) 1 (.var 1, ())) <|
            TBlocks.nil) <|
            TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
            TFlat.jump (ts := [i64]) 3 (.var 5, ())) <|
            TBlocks.nil) <|
          TFlat.group (sig := [[.bool]])
            (TBlocks.cons (ts := [.bool])
            (TFlat.jump (ts := [.bool]) 1 (.var 0, ())) <|
            TBlocks.nil) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 32), ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [.bool]) 0 (.imm true, ())) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl,
            (.var 1, .imm (BitVec.ofNat 64 9), ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [.bool]) ⟨.cmp .ule i64 .bool rfl,
            (.var 2, .imm (BitVec.ofNat 64 13), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [.bool]) 0 (.imm true, ())) <|
            TFlat.jump (ts := [.bool]) 0 (.imm false, ())) <|
          TFlat.jump (ts := [.bool]) 0 (.imm false, ())) <|
        TFlat.jump (ts := [i64]) 1 (.var 1, ())) <|
      TBlocks.nil) <|
    TFlat.jump (ts := [i64]) 0 (.var 1, ()) }

@[expose] def flat1 : TFlatFn := {
  name := "kissat_skip_clause",
  as := [i64, i64],
  rs := [.bool],
  body :=
    TFlat.group (sig := [[]])
      (TBlocks.cons (ts := [])
        (TFlat.jnz (.imm true)
          (TFlat.call "kissat_next_lit" (as := [i64, i64]) [i64] (.var 1, .var 0, ()) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 0), ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.ret (.imm false, ())) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 1, .imm (BitVec.ofNat 64 1), ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.ret (.imm true, ())) <|
          TFlat.jump (ts := []) 0 ()) <|
        TFlat.hlt) <|
      TBlocks.nil) <|
    TFlat.jump (ts := []) 0 () }

@[expose] def fns : List Fn := [flat0.toFn, flat1.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Dimacs.Exports
