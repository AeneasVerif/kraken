module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbe.T.Main
import LeanQbe.T.Spill
import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbe.T.Main
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainHints

/-!
# Spill-Hints High-Pressure Multi-Local Regression & Determinism Tests (`Spill.hints`)

Covers the fast `Array`-backed coloring, rank-1 jump anti-affinity, single-pass sink/evict/regIn
refinement, and `fastAddDeferHints` paths on `45+`-local multi-block loop/branch PHOAS functions
and representative `Kissat.Plain` functions.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SpillHintsSpeedTest

open LeanQbe.T LeanQbe.T.Amd64

meta def adds {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (a : V i64) :
    Nat → (List (V i64) → Expr V L rs) → Expr V L rs
  | 0, body => body []
  | n + 1, body =>
    .let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 (n + 1)))) fun (x, ()) =>
      adds a n fun xs => body (x :: xs)

meta def mix {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (V i64) → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | [], acc, k => k acc
  | x :: xs, acc, k =>
    .let_ (op2 (.xor i64) (.var acc) (.var x)) fun (y, ()) =>
    .let_ (op2 (.add i64) (.var y) (.var x)) fun (z, ()) => mix xs z k

/-- `46+`-local loop + asymmetric `jnz` + multi-arg join function exercising pressure points,
rematerializable base+disp offsets, and jump-pair anti-affinity. -/
meta def manyLocals46Fn : Fn :=
  ⟨"manyLocals46", [i64, i64, i64], [i64], fun _ _ (a, b, q, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 13)) fun (base1, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 29)) fun (base2, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 40)) fun (rem1, ()) =>
    .group (sig := [[i64, i64], [i64, i64, i64]])
      (fun (doneL, loopL, ()) =>
        .cons (fun (r0, r1, ()) =>
          .let_ (op2 (.add i64) (.var r0) (.var r1)) fun (s0, ()) =>
          .let_ (op2 (.xor i64) (.var s0) (.var rem1)) fun (s1, ()) =>
          .ret (.var s1, ()))
        (.cons (fun (i, acc0, acc1, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var i) (.var q)) fun (cond, ()) =>
          .jnz (.var cond)
            (adds base1 22 fun xs =>
              adds base2 22 fun ys =>
              mix xs acc0 fun mx =>
              mix ys acc1 fun my =>
              .let_ (op2 (.add i64) (.var mx) (.var rem1)) fun (nx0, ()) =>
              .let_ (op2 (.cmp .eq i64) (.var nx0) (.var q)) fun (stopC, ()) =>
              .jnz (.var stopC)
                (.jump doneL (.var nx0, .var my, ()))
                (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
                  .jump loopL (.var i', .var my, .var nx0, ())))
            (.jump doneL (.var acc0, .var acc1, ()))) .nil))
      (fun (_, loopL, ()) => .jump loopL (.imm 0, .var base1, .var base2, ()))⟩

meta def lowersX64 (f : Fn) : Bool :=
  let h := Spill.hints x64Target.toIsa f
  (Rega.lowerFn x64Target.toIsa h f.ext f).isOk

meta def hintsStable (f : Fn) : Bool :=
  let h1 := Spill.hints x64Target.toIsa f
  let h2 := Spill.hints x64Target.toIsa f
  h1.nslots == h2.nslots && h1.saved.length == h2.saved.length && 0 < h1.nslots

#guard lowersX64 manyLocals46Fn
#guard hintsStable manyLocals46Fn
#guard (compile x64Target.toIsa x64LegalTarget [manyLocals46Fn]
  [Fn.computeHints x64Target.toIsa x64LegalTarget manyLocals46Fn]).isOk = true

#guard lowersX64 Examples.Kissat.Plain.plain_prop_lit
#guard lowersX64 Examples.Kissat.Plain.plain_sweep
#guard lowersX64 Examples.Kissat.Plain.plain_zero_tables
#guard lowersX64 Examples.Kissat.Plain.plain_analyze
#guard hintsStable Examples.Kissat.Plain.plain_sweep

end LeanQbeTest.T.SpillHintsSpeedTest

end
