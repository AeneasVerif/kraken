module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_restarting",
  as := [i64],
  rs := [i64],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 160), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
      (.var 0, .imm (BitVec.ofNat 64 0), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm (BitVec.ofNat 64 0), ())) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 3, .imm (BitVec.ofNat 64 336), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 5, .imm (BitVec.ofNat 64 720), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 2, .var 0, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm (BitVec.ofNat 64 0), ())) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 8, .imm (BitVec.ofNat 64 552), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i64 .bool rfl,
      (.var 0, .imm (BitVec.ofNat 64 0), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 11, .imm (BitVec.ofNat 64 328), ())⟩ <|
      TFlat.load i64 (.var 0) <|
      TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i64 .bool rfl,
        (.var 0, .imm (BitVec.ofNat 64 0), ())⟩ <|
      TFlat.jnz (.var 0)
        (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 14, .imm (BitVec.ofNat 64 328), ())⟩ <|
        TFlat.store (t := i64) (.imm (BitVec.ofNat 64 0)) (.var 0) <|
        TFlat.ret (.imm (BitVec.ofNat 64 1), ())) <|
      TFlat.ret (.imm (BitVec.ofNat 64 0), ())) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 11, .imm (BitVec.ofNat 64 736), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 13, .imm (BitVec.ofNat 64 752), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 15, .imm (BitVec.ofNat 64 728), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 17, .imm (BitVec.ofNat 64 744), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.group (sig := [[.bool]])
      (TBlocks.cons (ts := [.bool])
        (TFlat.jnz (.var 0)
          (TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 9), ())⟩ <|
            TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 24, .imm (BitVec.ofNat 64 336), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .var 2, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 27, .imm (BitVec.ofNat 64 720), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.ret (.imm (BitVec.ofNat 64 1), ())) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 0 (.imm (BitVec.ofNat 64 1), ())) <|
            TFlat.jump (ts := [i64]) 0 (.var 1, ())) <|
            TBlocks.nil) <|
            TFlat.group (sig := [[i64, i64]])
            (TBlocks.cons (ts := [i64, i64])
            (TFlat.let_ (ts := [i64]) ⟨.udiv 64, (.var 2, .imm (BitVec.ofNat 64 10), ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 1, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl,
            (.var 3, .imm (BitVec.ofNat 64 19), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 4, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 4, .imm (BitVec.ofNat 64 10), ())⟩ <|
            TFlat.jump (ts := [i64, i64]) 0 (.var 1, .var 0, ())) <|
            TFlat.jump (ts := [i64]) 1 (.var 4, ())) <|
            TFlat.jump (ts := [i64]) 1 (.var 3, ())) <|
            TBlocks.nil) <|
            TFlat.jump (ts := [i64, i64]) 0
            (.imm (BitVec.ofNat 64 1), .imm (BitVec.ofNat 64 10), ())) <|
            TBlocks.nil) <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 20, .imm (BitVec.ofNat 64 712), ())⟩ <|
          TFlat.load i64 (.var 0) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 1000000000000), ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 23, .imm (BitVec.ofNat 64 712), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
          TFlat.jump (ts := [i64]) 0 (.imm (BitVec.ofNat 64 1000000000000), ())) <|
        TFlat.ret (.imm (BitVec.ofNat 64 0), ())) <|
      TBlocks.nil) <|
    TFlat.group (sig := [[]])
      (TBlocks.cons (ts := [])
        (TFlat.group (sig := [[i64]])
          (TBlocks.cons (ts := [i64])
            (TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.group (sig := [[.bool]])
            (TBlocks.cons (ts := [.bool])
            (TFlat.jump (ts := [.bool]) 4 (.var 0, ())) <|
            TBlocks.nil) <|
            TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.group (sig := [[.bool]])
            (TBlocks.cons (ts := [.bool])
            (TFlat.jump (ts := [.bool]) 2 (.var 0, ())) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 0), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [.bool]) 0 (.imm true, ())) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 3, .imm (BitVec.ofNat 64 0), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [.bool]) 0 (.imm true, ())) <|
            TFlat.jump (ts := [.bool]) 0 (.imm false, ())) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 1, .imm (BitVec.ofNat 64 0), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := []) 0 ()) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 1, .imm (BitVec.ofNat 64 0), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := []) 0 ()) <|
            TFlat.call "f64u_mul" (as := [i64, i64]) [i64]
            (.imm (BitVec.ofNat 64 4607632778762754458), .var 4, ()) <|
            TFlat.call "f64u_mul" (as := [i64, i64]) [i64] (.var 0, .var 4, ()) <|
            TFlat.call "f64u_mul" (as := [i64, i64]) [i64] (.var 8, .var 4, ()) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ule i64 .bool rfl, (.var 1, .var 0, ())⟩ <|
            TFlat.jump (ts := [.bool]) 1 (.var 0, ())) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
            (.var 5, .imm (BitVec.ofNat 64 0), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 0 (.imm (BitVec.ofNat 64 4607182418800017408), ())) <|
            TFlat.call "f64u_sub" (as := [i64, i64]) [i64]
            (.imm (BitVec.ofNat 64 4607182418800017408), .var 6, ()) <|
            TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
          TBlocks.nil) <|
        TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
          (.var 6, .imm (BitVec.ofNat 64 0), ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.jump (ts := [i64]) 0 (.imm (BitVec.ofNat 64 4607182418800017408), ())) <|
        TFlat.call "f64u_sub" (as := [i64, i64]) [i64]
          (.imm (BitVec.ofNat 64 4607182418800017408), .var 7, ()) <|
        TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
      TBlocks.nil) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
      (.var 6, .imm (BitVec.ofNat 64 0), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl,
        (.var 5, .imm (BitVec.ofNat 64 0), ())⟩ <|
      TFlat.jnz (.var 0)
        (TFlat.call "f64u_mul" (as := [i64, i64]) [i64]
          (.imm (BitVec.ofNat 64 4607632778762754458), .var 2, ()) <|
        TFlat.let_ (ts := [.bool]) ⟨.cmp .ule i64 .bool rfl, (.var 0, .var 5, ())⟩ <|
        TFlat.jump (ts := [.bool]) 1 (.var 0, ())) <|
      TFlat.jump (ts := []) 0 ()) <|
    TFlat.jump (ts := []) 0 () }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports
