module

import LeanQbe.T.Amd64.TargLegal
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Spill
import LeanQbeTest.T.X64DirPreds
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.X64DirPreds

/-!
# `%rdx` Fixed-Register Affinity for Loop `.umulw` / `.mulxFast` (`MulxRdxAffinityTest`)

Regression tests for Batch 2a (`Spill.lean` / `SpillEmit.lean`) on `x64Isa`:
1. `mul1Arg4`: 4× unrolled + tail loop with `n` in `%rdx` and multiplier `v` in `%rcx` assigns `v`
   to `%rdx` with `0` extra `%rdx`/`%r10` wrapper moves around all `5` `mulx` instructions and
   `0` spills / `0` callee-saved registers.
2. `mul1Arg4_1x`: 1× loop where counter `rem` (`%rdx` entry param) has higher base use count than
   `v` still prioritizes `v` into `%rdx` with `0` wrapper moves around `mulx`.
3. `mulBaseNested`: `mul_base`-shaped nested loop (`b[0]` 4× + tail, outer `j` loading `b[j]` into
   inner loop) lowers all `7` `mulx` instructions with `0` `%rdx`/`%r10` wrapper moves.
4. `sqrDiagLoop`: `sqr_base`-shaped diagonal `a[i] * a[i]` loop loads `a[i]` directly into `%rdx`
   with `0` wrapper moves around `mulx` and `0` spills.
5. Straight-line `Bignum.mul4x4` keeps `16 mulx`, `12 adcx`, `12 adox`, `0 setcc`, and `0`
   regression in instruction/spill count.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MulxRdxAffinityTest

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.X64DirPreds

meta def isRdxOrR10RegMov : Directive → Bool
  | .instr (.regular _ _ (.mov (.reg (.low r1 _)) (.regOrMem (.reg (.low r2 _))))) =>
    r1 == .rdx || r2 == .rdx || r1 == .r10 || r2 == .r10
  | _ => false

meta def isAdcxDir : Directive → Bool
  | .instr (.regular _ _ (.adcx _ _)) => true
  | _ => false

meta def isAdoxDir : Directive → Bool
  | .instr (.regular _ _ (.adox _ _)) => true
  | _ => false

meta def isInsnDir : Directive → Bool
  | .instr _ => true
  | _ => false

/-- Count `%rdx`/`%r10` register-to-register wrapper moves immediately adjacent to `mulx`
(matching `opMulwFastIns`'s `mov %rdx, %r10; mov %src, %rdx; mulx ...; mov %r10, %rdx`). -/
meta def countMulxWrapperMovs (ds : List Directive) : Nat :=
  let arr := ds.toArray
  let isM (i : Nat) : Bool := match arr[i]? with | some d => isMulxDir d | none => false
  let isR (i : Nat) : Bool := match arr[i]? with | some d => isRdxOrR10RegMov d | none => false
  Id.run do
    let mut extra : Nat := 0
    for i in [0:arr.size] do
      if isM i then
        if 1 ≤ i && isR (i - 1) then
          extra := extra + 1
          if 2 ≤ i && isR (i - 2) then
            extra := extra + 1
        if i + 1 < arr.size && isR (i + 1) then
          extra := extra + 1
    return extra

/-! ## 1. 4× unrolled + tail `mul_1` with `n` in `%rdx` and `v` in `%rcx` -/

meta def mul1Arg4Fn : Fn :=
  ⟨"mul1Arg4", [i64, i64, i64, i64], [i64],
    fun _ _ (dst, a, n, v, ()) =>
      .group (sig := [[i64, i64, i64, i64], [i64, i64, i64, i64], [i64]])
        (fun (loop4, tail, done, ()) =>
          .cons (fun (dp, ap, rem, carry, ()) =>
            .let_ (op2 (.cmp .ult i64) (.var rem) (.imm 4)) fun (small, ()) =>
            .jnz (.var small)
              (.jump tail (.var dp, .var ap, .var rem, .var carry, ()))
              (.load i64 (.var ap) fun a0 =>
               .let_ (op2 (.umulw 64) (.var a0) (.var v)) fun (lo0, hi0, ()) =>
               .let_ (op3 (.addc 64) (.var lo0) (.var carry) (.imm false)) fun (r0, c0, ()) =>
               .store (t := i64) (.var r0) (.var dp) (
               .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (ap1, ()) =>
               .load i64 (.var ap1) fun a1 =>
               .let_ (op2 (.umulw 64) (.var a1) (.var v)) fun (lo1, hi1, ()) =>
               .let_ (op3 (.addc 64) (.var lo1) (.var hi0) (.var c0)) fun (r1, c1, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dp1, ()) =>
               .store (t := i64) (.var r1) (.var dp1) (
               .let_ (op2 (.add i64) (.var ap) (.imm 16)) fun (ap2, ()) =>
               .load i64 (.var ap2) fun a2 =>
               .let_ (op2 (.umulw 64) (.var a2) (.var v)) fun (lo2, hi2, ()) =>
               .let_ (op3 (.addc 64) (.var lo2) (.var hi1) (.var c1)) fun (r2, c2, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 16)) fun (dp2, ()) =>
               .store (t := i64) (.var r2) (.var dp2) (
               .let_ (op2 (.add i64) (.var ap) (.imm 24)) fun (ap3, ()) =>
               .load i64 (.var ap3) fun a3 =>
               .let_ (op2 (.umulw 64) (.var a3) (.var v)) fun (lo3, hi3, ()) =>
               .let_ (op3 (.addc 64) (.var lo3) (.var hi2) (.var c2)) fun (r3, c3, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 24)) fun (dp3, ()) =>
               .store (t := i64) (.var r3) (.var dp3) (
               .let_ (op3 (.addc 64) (.var hi3) (.imm 0) (.var c3)) fun (cNext, _, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 32)) fun (dpN, ()) =>
               .let_ (op2 (.add i64) (.var ap) (.imm 32)) fun (apN, ()) =>
               .let_ (op2 (.sub i64) (.var rem) (.imm 4)) fun (remN, ()) =>
               .jump loop4 (.var dpN, .var apN, .var remN, .var cNext, ())))))))
          (.cons (fun (dp, ap, rem, carry, ()) =>
            .let_ (op2 (.cmp .eq i64) (.var rem) (.imm 0)) fun (z, ()) =>
            .jnz (.var z)
              (.jump done (.var carry, ()))
              (.load i64 (.var ap) fun a0 =>
               .let_ (op2 (.umulw 64) (.var a0) (.var v)) fun (lo0, hi0, ()) =>
               .let_ (op3 (.addc 64) (.var lo0) (.var carry) (.imm false)) fun (r0, c0, ()) =>
               .store (t := i64) (.var r0) (.var dp) (
               .let_ (op3 (.addc 64) (.var hi0) (.imm 0) (.var c0)) fun (cNext, _, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dpN, ()) =>
               .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (apN, ()) =>
               .let_ (op2 (.sub i64) (.var rem) (.imm 1)) fun (remN, ()) =>
               .jump tail (.var dpN, .var apN, .var remN, .var cNext, ()))))
          (.cons (fun (carry, ()) => .ret (.var carry, ())) .nil)))
        (fun (loop4, _, _, ()) =>
          .jump loop4 (.var dst, .var a, .var n, .imm 0, ()))⟩

meta def mul1Arg4Code : List Directive := x64Code [mul1Arg4Fn]
meta def mul1Arg4Hints : x64Isa.Hints := Fn.computeHints x64Isa x64LegalTarget mul1Arg4Fn

#guard x64Chk [mul1Arg4Fn]
#guard countDirs isMulxDir mul1Arg4Code == 5
#guard countMulxWrapperMovs mul1Arg4Code == 0
#guard mul1Arg4Hints.nslots == 0
#guard mul1Arg4Hints.saved.isEmpty

/-! ## 2. 1× loop where counter `rem` (`%rdx`) has higher base use count than `v` (`%rcx`) -/

meta def mul1Arg4_1xFn : Fn :=
  ⟨"mul1Arg4_1x", [i64, i64, i64, i64], [i64],
    fun _ _ (dst, a, n, v, ()) =>
      .group (sig := [[i64, i64, i64, i64], [i64]])
        (fun (loopL, done, ()) =>
          .cons (fun (dp, ap, rem, carry, ()) =>
            .let_ (op2 (.cmp .eq i64) (.var rem) (.imm 0)) fun (z, ()) =>
            .jnz (.var z)
              (.jump done (.var carry, ()))
              (.load i64 (.var ap) fun a0 =>
               .let_ (op2 (.umulw 64) (.var a0) (.var v)) fun (lo0, hi0, ()) =>
               .let_ (op3 (.addc 64) (.var lo0) (.var carry) (.imm false)) fun (r0, c0, ()) =>
               .store (t := i64) (.var r0) (.var dp) (
               .let_ (op3 (.addc 64) (.var hi0) (.imm 0) (.var c0)) fun (cNext, _, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dpN, ()) =>
               .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (apN, ()) =>
               .let_ (op2 (.sub i64) (.var rem) (.imm 1)) fun (remN, ()) =>
               .jump loopL (.var dpN, .var apN, .var remN, .var cNext, ()))))
          (.cons (fun (carry, ()) => .ret (.var carry, ())) .nil))
        (fun (loopL, _, ()) =>
          .jump loopL (.var dst, .var a, .var n, .imm 0, ()))⟩

meta def mul1Arg4_1xCode : List Directive := x64Code [mul1Arg4_1xFn]
meta def mul1Arg4_1xHints : x64Isa.Hints := Fn.computeHints x64Isa x64LegalTarget mul1Arg4_1xFn

#guard x64Chk [mul1Arg4_1xFn]
#guard countDirs isMulxDir mul1Arg4_1xCode == 1
#guard countMulxWrapperMovs mul1Arg4_1xCode == 0
#guard mul1Arg4_1xHints.nslots == 0
#guard mul1Arg4_1xHints.saved.isEmpty

/-! ## 3. `mul_base`-shaped nested loop (`b[0]` 4× + tail, outer `j` loading `b[j]`) -/

meta def mulBaseNestedFn : Fn :=
  ⟨"mulBaseNested", [i64, i64, i64, i64, i64], [],
    fun _ _ (dst, a, na, b, nb, ()) =>
      .load i64 (.var b) fun v0 =>
      .group (sig := [
          [i64, i64, i64, i64],
          [i64, i64, i64, i64],
          [i64, i64, i64],
          []
        ])
        (fun (l4_0, tail_0, outer, done, ()) =>
          .cons (fun (dp, ap, rem, carry, ()) =>
            .let_ (op2 (.cmp .ult i64) (.var rem) (.imm 4)) fun (small, ()) =>
            .jnz (.var small)
              (.jump tail_0 (.var dp, .var ap, .var rem, .var carry, ()))
              (.load i64 (.var ap) fun a0 =>
               .let_ (op2 (.umulw 64) (.var a0) (.var v0)) fun (lo0, hi0, ()) =>
               .let_ (op3 (.addc 64) (.var lo0) (.var carry) (.imm false)) fun (r0, c0, ()) =>
               .store (t := i64) (.var r0) (.var dp) (
               .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (ap1, ()) =>
               .load i64 (.var ap1) fun a1 =>
               .let_ (op2 (.umulw 64) (.var a1) (.var v0)) fun (lo1, hi1, ()) =>
               .let_ (op3 (.addc 64) (.var lo1) (.var hi0) (.var c0)) fun (r1, c1, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dp1, ()) =>
               .store (t := i64) (.var r1) (.var dp1) (
               .let_ (op2 (.add i64) (.var ap) (.imm 16)) fun (ap2, ()) =>
               .load i64 (.var ap2) fun a2 =>
               .let_ (op2 (.umulw 64) (.var a2) (.var v0)) fun (lo2, hi2, ()) =>
               .let_ (op3 (.addc 64) (.var lo2) (.var hi1) (.var c1)) fun (r2, c2, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 16)) fun (dp2, ()) =>
               .store (t := i64) (.var r2) (.var dp2) (
               .let_ (op2 (.add i64) (.var ap) (.imm 24)) fun (ap3, ()) =>
               .load i64 (.var ap3) fun a3 =>
               .let_ (op2 (.umulw 64) (.var a3) (.var v0)) fun (lo3, hi3, ()) =>
               .let_ (op3 (.addc 64) (.var lo3) (.var hi2) (.var c2)) fun (r3, c3, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 24)) fun (dp3, ()) =>
               .store (t := i64) (.var r3) (.var dp3) (
               .let_ (op3 (.addc 64) (.var hi3) (.imm 0) (.var c3)) fun (cNext, _, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 32)) fun (dpN, ()) =>
               .let_ (op2 (.add i64) (.var ap) (.imm 32)) fun (apN, ()) =>
               .let_ (op2 (.sub i64) (.var rem) (.imm 4)) fun (remN, ()) =>
               .jump l4_0 (.var dpN, .var apN, .var remN, .var cNext, ())))))))
          (.cons (fun (dp, ap, rem, carry, ()) =>
            .let_ (op2 (.cmp .eq i64) (.var rem) (.imm 0)) fun (z, ()) =>
            .jnz (.var z)
              (.store (t := i64) (.var carry) (.var dp) (
               .let_ (op2 (.add i64) (.var b) (.imm 8)) fun (b1, ()) =>
               .let_ (op2 (.add i64) (.var dst) (.imm 8)) fun (d1, ()) =>
               .jump outer (.imm 1, .var b1, .var d1, ())))
              (.load i64 (.var ap) fun a0 =>
               .let_ (op2 (.umulw 64) (.var a0) (.var v0)) fun (lo0, hi0, ()) =>
               .let_ (op3 (.addc 64) (.var lo0) (.var carry) (.imm false)) fun (r0, c0, ()) =>
               .store (t := i64) (.var r0) (.var dp) (
               .let_ (op3 (.addc 64) (.var hi0) (.imm 0) (.var c0)) fun (cNext, _, ()) =>
               .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dpN, ()) =>
               .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (apN, ()) =>
               .let_ (op2 (.sub i64) (.var rem) (.imm 1)) fun (remN, ()) =>
               .jump tail_0 (.var dpN, .var apN, .var remN, .var cNext, ()))))
          (.cons (fun (j, bp, dpBase, ()) =>
            .let_ (op2 (.cmp .ult i64) (.var j) (.var nb)) fun (cont, ()) =>
            .jnz (.var cont)
              (.load i64 (.var bp) fun vj =>
               .group (sig := [[i64, i64, i64, i64]])
                 (fun (in1, ()) =>
                   .cons (fun (dp, ap, rem, carry, ()) =>
                     .let_ (op2 (.cmp .eq i64) (.var rem) (.imm 0)) fun (z, ()) =>
                     .jnz (.var z)
                       (.store (t := i64) (.var carry) (.var dp) (
                        .let_ (op2 (.add i64) (.var j) (.imm 1)) fun (jN, ()) =>
                        .let_ (op2 (.add i64) (.var bp) (.imm 8)) fun (bpN, ()) =>
                        .let_ (op2 (.add i64) (.var dpBase) (.imm 8)) fun (dpBaseN, ()) =>
                        .jump outer (.var jN, .var bpN, .var dpBaseN, ())))
                       (.load i64 (.var ap) fun a0 =>
                        .let_ (op2 (.umulw 64) (.var a0) (.var vj)) fun (lo0, hi0, ()) =>
                        .load i64 (.var dp) fun d0 =>
                        .let_ (op3 (.addc 64) (.var lo0) (.var carry) (.imm false))
                          fun (t0, c0, ()) =>
                        .let_ (op3 (.addc 64) (.var d0) (.var t0) (.imm false))
                          fun (r0, o0, ()) =>
                        .store (t := i64) (.var r0) (.var dp) (
                        .let_ (op3 (.addc 64) (.var hi0) (.imm 0) (.var c0)) fun (h0a, _, ()) =>
                        .let_ (op3 (.addc 64) (.var h0a) (.imm 0) (.var o0)) fun (cNext, _, ()) =>
                        .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dpN, ()) =>
                        .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (apN, ()) =>
                        .let_ (op2 (.sub i64) (.var rem) (.imm 1)) fun (remN, ()) =>
                        .jump in1 (.var dpN, .var apN, .var remN, .var cNext, ())))) .nil)
                 (fun (in1, ()) =>
                   .jump in1 (.var dpBase, .var a, .var na, .imm 0, ())))
              (.jump done ()))
          (.cons (fun () => .ret ()) .nil))))
        (fun (l4_0, _, _, _, ()) =>
          .jump l4_0 (.var dst, .var a, .var na, .imm 0, ()))⟩

meta def mulBaseNestedCode : List Directive := x64Code [mulBaseNestedFn]
meta def mulBaseNestedHints : x64Isa.Hints := Fn.computeHints x64Isa x64LegalTarget mulBaseNestedFn

#guard x64Chk [mulBaseNestedFn]
#guard countDirs isMulxDir mulBaseNestedCode == 7
#guard countMulxWrapperMovs mulBaseNestedCode == 0
#guard mulBaseNestedHints.nslots ≤ 4

/-! ## 4. `sqr_base` diagonal `a[i] * a[i]` loop -/

meta def sqrDiagLoopFn : Fn :=
  ⟨"sqrDiagLoop", [i64, i64, i64], [],
    fun _ _ (dst, a, n, ()) =>
      .group (sig := [[i64, i64, i64], []])
        (fun (loopL, done, ()) =>
          .cons (fun (dp, ap, rem, ()) =>
            .let_ (op2 (.cmp .eq i64) (.var rem) (.imm 0)) fun (z, ()) =>
            .jnz (.var z)
              (.jump done ())
              (.load i64 (.var ap) fun ai =>
               .let_ (op2 (.umulw 64) (.var ai) (.var ai)) fun (lo, hi, ()) =>
               .store (t := i64) (.var lo) (.var dp) (
               .let_ (op2 (.add i64) (.var dp) (.imm 8)) fun (dp1, ()) =>
               .store (t := i64) (.var hi) (.var dp1) (
               .let_ (op2 (.add i64) (.var dp) (.imm 16)) fun (dpN, ()) =>
               .let_ (op2 (.add i64) (.var ap) (.imm 8)) fun (apN, ()) =>
               .let_ (op2 (.sub i64) (.var rem) (.imm 1)) fun (remN, ()) =>
               .jump loopL (.var dpN, .var apN, .var remN, ())))))
          (.cons (fun () => .ret ()) .nil))
        (fun (loopL, _, ()) => .jump loopL (.var dst, .var a, .var n, ()))⟩

meta def sqrDiagCode : List Directive := x64Code [sqrDiagLoopFn]
meta def sqrDiagHints : x64Isa.Hints := Fn.computeHints x64Isa x64LegalTarget sqrDiagLoopFn

#guard x64Chk [sqrDiagLoopFn]
#guard countDirs isMulxDir sqrDiagCode == 1
#guard countMulxWrapperMovs sqrDiagCode == 0
#guard sqrDiagHints.nslots == 0
#guard sqrDiagHints.saved.isEmpty

/-! ## 5. Straight-line `Bignum.mul4x4` stays regression-free -/

meta def mul4x4Code : List Directive := x64Code Examples.Bignum.mul4x4Module.fns
meta def mul4x4Hints : x64Isa.Hints :=
  Fn.computeHints x64Isa x64LegalTarget Examples.Bignum.mul4x4Fn

#guard x64Chk Examples.Bignum.mul4x4Module.fns
#guard countDirs isMulxDir mul4x4Code == 16
#guard countDirs isAdcxDir mul4x4Code == 12
#guard countDirs isAdoxDir mul4x4Code == 12
#guard countDirs isSetccDir mul4x4Code == 0
#guard countDirs isInsnDir mul4x4Code ≤ 147
#guard mul4x4Hints.nslots ≤ 5

end LeanQbeTest.T.MulxRdxAffinityTest

end
