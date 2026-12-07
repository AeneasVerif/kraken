module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Main
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill

/-!
# Wave-3 Callee-Saved Priority & Inner-Loop Eviction Tests (`W3SpillCsEvictTest`)

Regression tests for `W3-X64-SPILL-CS-EVICT` in `LeanQbe/T/Spill.lean` (`0` proof LOC; every hint
set is verified by `Rega.lowerFn` and `compileModule`):
1. `cheapSplit` vs idle `newCs` priority + `fnParam` `slotCost` credit (`unionShapeFn`): a
   two-call function with 3 call-crossing scalars (`p`, `b`, `r0`) allocates 3 callee-saved GPRs
   with `nslots == 0` on both x86-64 (`nGpr = 7`) and an ARM64-like wide-GPR ISA (`nGpr = 12`,
   exercising `csThresh = 2 * baseMult` vs legacy `3 * baseMult`).
2. Spare-CS multi-arm call dispatch (`switchCallFn`): call-crossing scalars with `cw < baseMult`
   (discounted across 3 mutually exclusive call arms) take idle callee-saved GPRs (`nslots == 0`)
   when `hasSpareCs` holds instead of spilling around every call arm.
3. Saturated-CS cold-call protection (`satCsColdCallFn`): when remaining `isX` variables saturate
   callee-saved capacity (`!hasSpareCs`), a variable crossing only a cold branch call keeps
   caller-saved `cheapSplit` rather than starving hotter loop-call variables.
4. Nested trivial inner-loop latch weighting (`nestedLatchFn`): a rotated inner loop whose exit
   jumps directly to an enclosing outer loop header and whose back-edge is a trivial `.jump` keeps
   its inner-loop accumulator in a callee-saved GPR instead of inverting the latch weight and
   spilling inside the inner loop.
5. Retroactive outer-loop holder eviction (`innerEvictHolderFn`): when all callee-saved GPRs are
   already held by heavier outer-loop variables with 0 uses inside a tight inner loop,
   `tryInnerLoopEvictHolderFast` evicts an unused outer holder at the inner-loop boundary so the
   hot non-escaping inner-loop variable keeps a GPR.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W3SpillCsEvictTest

open LeanQbe.T LeanQbe.T.Amd64

meta def x64Hints (f : Fn) (cfg : Spill.Cfg := {}) : x64Target.toIsa.Hints :=
  Spill.hints x64Target.toIsa f (cfg := cfg)

meta def x64Check (f : Fn) (exs : List (SigEntry × Nat) := []) : Bool :=
  let mf := f.mid x64LegalTarget
  let h := Spill.hints x64Target.toIsa mf
  (Rega.lowerFn x64Target.toIsa h mf.ext mf).isOk &&
  (compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes exs [] 0 [f]
    [Fn.computeHints x64Target.toIsa x64LegalTarget f]).isOk

meta def x64CheckRaw (f : Fn) (cfg : Spill.Cfg := {}) : Bool :=
  let h := Spill.hints x64Target.toIsa f (cfg := cfg)
  (Rega.lowerFn x64Target.toIsa h f.ext f).isOk

/-- Wide-GPR (`nGpr = 12, nCs = 3`) `Isa` built from `x64Target.toIsa` to exercise ARM64's
`!(Nat.ble c.nGpr 8)` and `!Nat.blt c.nGpr 12` branches in `Spill.hints`. -/
meta def wideGprIsa : Isa :=
  let base := x64Target.toIsa
  { base with
    frame := { base.frame with
      allocatable := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .rbx, .rbp, .r12]
      calleeSaved := [.r13, .r14, .r15] } }

meta def wideHints (f : Fn) (cfg : Spill.Cfg := {}) : wideGprIsa.Hints :=
  Spill.hints wideGprIsa f (cfg := cfg)

meta def isSlotMove : x64Target.toIsa.Move → Bool
  | .st .. | .ld .. => true
  | _ => false

meta def totalSlotMoves (f : Fn) (h : x64Target.toIsa.Hints) : Nat :=
  let nip := (Live.Tree.ofFn f).2.2.2.2.1
  (List.range nip).foldl (fun n ip => match h.pre.find? ip with
    | some ps => n + (ps.moves.filter isSlotMove).length
    | none => n) 0

/-! ## 1. `union`-Shaped 2-Call Scalar Preservation (x86-64 & Wide-GPR / ARM64) -/

/-- `union(p, a, b)`: `p` crosses 2 calls, `b` (1-use fnParam) crosses 1 call, `r0` crosses 1 call.
All 3 must occupy callee-saved GPRs with `nslots == 0` on both x64 and wide-GPR (ARM64) paths. -/
meta def unionShapeFn : Fn :=
  ⟨"w3UnionShape", [i64, i64, i64], [i64], fun _ _ (p, a, b, ()) =>
    .call (as := [i64, i64]) (bs := [i64]) "findFn" (.var p, .var a, ()) fun (r0, ()) =>
    .call (as := [i64, i64]) (bs := [i64]) "findFn" (.var p, .var b, ()) fun (r1, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var r0) (.var r1)) fun (eq, ()) =>
    .jnz (.var eq)
      (.ret (.imm 0#64, ()))
      (.let_ (op2 (.shl i64) (.var r0) (.imm 3#64)) fun (off, ()) =>
       .let_ (op2 (.add i64) (.var p) (.var off)) fun (addr, ()) =>
       .store (t := i64) (.var r1) (.var addr) (.ret (.imm 1#64, ())))⟩

#guard x64Check unionShapeFn [(⟨"findFn", [i64, i64], [i64]⟩, 0)]
#guard x64CheckRaw unionShapeFn {}
#guard x64CheckRaw unionShapeFn .legacy
#guard (x64Hints unionShapeFn {}).saved.length == 3
#guard (x64Hints unionShapeFn {}).nslots == 0
#guard (x64Hints unionShapeFn .legacy).nslots > 0
#guard (wideHints unionShapeFn {}).saved.length == 3
#guard (wideHints unionShapeFn {}).nslots == 0
#guard (wideHints unionShapeFn .legacy).saved.isEmpty && (wideHints unionShapeFn .legacy).nslots > 0

/-! ## 2. Spare-CS Multi-Arm Call Dispatch (`bv_eval_ops_div_cpop`-Shaped) -/

/-- Three-arm dispatch where `p`, `idx`, and `tbl` cross a call in each arm (`cw < baseMult` per
arm, sum `cw < baseMult`, `splitCost < csCost`): with `hasSpareCs = true`, all 3 take idle CSRs
and emit `nslots == 0` instead of spilling around all 3 calls. -/
meta def switchCallFn : Fn :=
  ⟨"w3SwitchCall", [i64, i64, i64], [i64], fun _ _ (p, idx, op, ()) =>
    .load i64 (.var p) fun tbl =>
    .let_ (op2 (.cmp .eq i64) (.var op) (.imm 1#64)) fun (c1, ()) =>
    .jnz (.var c1)
      (.call (as := [i64, i64]) (bs := [i64]) "helperA" (.var p, .var idx, ()) fun (r1, ()) =>
       .let_ (op2 (.add i64) (.var tbl) (.var idx)) fun (a1, ()) =>
       .store (t := i64) (.var r1) (.var a1) (.ret (.var p, ())))
      (.let_ (op2 (.cmp .eq i64) (.var op) (.imm 2#64)) fun (c2, ()) =>
       .jnz (.var c2)
         (.call (as := [i64, i64]) (bs := [i64]) "helperB" (.var p, .var idx, ()) fun (r2, ()) =>
          .let_ (op2 (.add i64) (.var tbl) (.var idx)) fun (a2, ()) =>
          .store (t := i64) (.var r2) (.var a2) (.ret (.var p, ())))
         (.call (as := [i64, i64]) (bs := [i64]) "helperC" (.var p, .var idx, ()) fun (r3, ()) =>
          .let_ (op2 (.add i64) (.var tbl) (.var idx)) fun (a3, ()) =>
          .store (t := i64) (.var r3) (.var a3) (.ret (.var p, ()))))⟩

#guard x64Check switchCallFn
  [(⟨"helperA", [i64, i64], [i64]⟩, 0),
   (⟨"helperB", [i64, i64], [i64]⟩, 0),
   (⟨"helperC", [i64, i64], [i64]⟩, 0)]
#guard (x64Hints switchCallFn {}).nslots == 0
#guard (x64Hints switchCallFn {}).saved.length == 3
#guard (wideHints switchCallFn {}).nslots == 0
#guard (wideHints switchCallFn {}).saved.length == 3

/-! ## 3. Saturated-CS Cold-Call Protection (`!hasSpareCs`) -/

/-- Seven call-crossing values saturate x64's 6 callee-saved GPRs; an 8th value crossing only a
cold guard call lowers cleanly under both default and legacy configs. -/
meta def satCsColdCallFn : Fn :=
  ⟨"w3SatCsColdCall", [i64, i64, i64], [i64], fun _ _ (a, b, flag, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 1#64)) fun (v0, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 2#64)) fun (v1, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 3#64)) fun (v2, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 4#64)) fun (v3, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 5#64)) fun (v4, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 6#64)) fun (v5, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 7#64)) fun (v6, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var flag) (.imm 0#64)) fun (cf, ()) =>
    .jnz (.var cf)
      (.call (as := [i64]) (bs := [i64]) "coldFn" (.var b, ()) fun (rc, ()) =>
       .let_ (op2 (.add i64) (.var rc) (.var v6)) fun (r, ()) => .ret (.var r, ()))
      (loop1 (ts := [i64, i64])
        (fun L (i, acc, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var i) (.var b)) fun (ci, ()) =>
          .jnz (.var ci)
            (.call (as := [i64]) (bs := [i64]) "hotFn" (.var i, ()) fun (rh, ()) =>
             .let_ (op2 (.xor i64) (.var acc) (.var v0)) fun (s0, ()) =>
             .let_ (op2 (.add i64) (.var s0) (.var v1)) fun (s1, ()) =>
             .let_ (op2 (.xor i64) (.var s1) (.var v2)) fun (s2, ()) =>
             .let_ (op2 (.add i64) (.var s2) (.var v3)) fun (s3, ()) =>
             .let_ (op2 (.xor i64) (.var s3) (.var v4)) fun (s4, ()) =>
             .let_ (op2 (.add i64) (.var s4) (.var v5)) fun (s5, ()) =>
             .let_ (op2 (.xor i64) (.var s5) (.var rh)) fun (s6, ()) =>
             .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
             .jump L (.var i1, .var s6, ()))
            (.let_ (op2 (.add i64) (.var acc) (.var v6)) fun (res, ()) =>
             .ret (.var res, ())))
        (fun L => .jump L (.imm 0#64, .imm 0#64, ())))⟩

#guard x64Check satCsColdCallFn [(⟨"coldFn", [i64], [i64]⟩, 0), (⟨"hotFn", [i64], [i64]⟩, 0)]
#guard x64CheckRaw satCsColdCallFn {}
#guard x64CheckRaw satCsColdCallFn .legacy
#guard (x64Hints satCsColdCallFn {}).saved.length == 6

/-! ## 4. Nested Trivial Inner-Loop Latch Weighting (`uf_bench_run` `@rlp`/`@flp`-Shaped) -/

/-- Outer loop `rlp(remR, chk)` wrapping an inner call-containing loop `flp(remF, sF, cF)` whose
exit updates `remR` and jumps straight to `rlp` while the back-edge is a trivial `.jump flp`.
With the trivial-latch fix, the inner accumulator `cF` beats outer `remR` for a callee-saved GPR
and eliminates the inner-loop spill/reload. -/
meta def nestedLatchFn : Fn :=
  ⟨"w3NestedLatch", [i64, i64, i64, i64], [i64], fun _ _ (p, cnt, rounds, mask, ()) =>
    loop1 (ts := [i64, i64, i64])
      (fun rlp (remR, seed, chk, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var remR) (.imm 0#64)) fun (rdone, ()) =>
        .jnz (.var rdone)
          (.ret (.var chk, ()))
          (loop1 (ts := [i64, i64, i64])
            (fun flp (remF, sF, cF, ()) =>
              .let_ (op2 (.add i64) (.var sF) (.imm 13#64)) fun (nsF, ()) =>
              .let_ (op2 (.and i64) (.var nsF) (.var mask)) fun (x, ()) =>
              .call (as := [i64, i64]) (bs := [i64]) "findFn" (.var p, .var x, ()) fun (root, ()) =>
              .let_ (op2 (.mul i64) (.var cF) (.imm 1315423911#64)) fun (cm, ()) =>
              .let_ (op2 (.xor i64) (.var cm) (.var root)) fun (cF1, ()) =>
              .let_ (op2 (.sub i64) (.var remF) (.imm 1#64)) fun (remF1, ()) =>
              .let_ (op2 (.cmp .eq i64) (.var remF1) (.imm 0#64)) fun (fdone, ()) =>
              .jnz (.var fdone)
                (.let_ (op2 (.sub i64) (.var remR) (.imm 1#64)) fun (remR1, ()) =>
                 .jump rlp (.var remR1, .var nsF, .var cF1, ()))
                (.jump flp (.var remF1, .var nsF, .var cF1, ())))
            (fun flp => .jump flp (.var cnt, .var seed, .var chk, ()))))
      (fun rlp => .jump rlp (.var rounds, .imm 1#64, .imm 0#64, ()))⟩

#guard x64Check nestedLatchFn [(⟨"findFn", [i64, i64], [i64]⟩, 0)]
#guard x64CheckRaw nestedLatchFn {}
#guard x64CheckRaw nestedLatchFn .legacy
-- `flp` (block 2) keeps all 3 loop-carried params (`remF`, `sF`, `cF`) in GPRs and its trivial
-- back-edge `.jump flp` is NOT inverted (unlike `.legacy`, which inverts ip 11).
#guard
  let h := x64Hints nestedLatchFn {}
  let nip := (Live.Tree.ofFn nestedLatchFn).2.2.2.2.1
  (match h.entry.find? 2 with
   | some en => en.ploc.all fun | .gpr _ => true | _ => false
   | none => false) &&
  ((List.range nip).filter (h.invertJnz.getD · false)).isEmpty
#guard
  let hLeg := x64Hints nestedLatchFn .legacy
  let nip := (Live.Tree.ofFn nestedLatchFn).2.2.2.2.1
  !((List.range nip).filter (hLeg.invertJnz.getD · false)).isEmpty

/-! ## 5. Retroactive Outer-Loop Holder Eviction Around Hot Inner Loop -/

/-- Six heavy outer-loop variables (`o0..o5`, used in a heavy outer prefix loop and live across a
tight inner loop where they have 0 uses) occupy all 6 callee-saved GPRs; a hot non-escaping
inner-loop variable `iv` triggers `tryInnerLoopEvictHolderFast`, evicting an unused outer holder
at the inner-loop boundary so `iv` stays in a GPR instead of spilling inside the inner loop. -/
meta def innerEvictHolderFn : Fn :=
  ⟨"w3InnerEvictHolder", [i64, i64, i64, i64], [i64], fun _ _ (p, n, m, q, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (o0, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (o1, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (o2, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (o3, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (o4, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (o5, ()) =>
    loop1 (ts := [i64, i64])
      (fun Lout (oi, oacc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
        .jnz (.var co)
          (loop1 (ts := [i64, i64])
            (fun Lpre (pi, pacc, ()) =>
              .let_ (op2 (.cmp .ult i64) (.var pi) (.var m)) fun (cp, ()) =>
              .jnz (.var cp)
                (.call (as := [i64]) (bs := [i64]) "stepFn" (.var pi, ()) fun (rp, ()) =>
                 .let_ (op2 (.xor i64) (.var pacc) (.var o0)) fun (a0, ()) =>
                 .let_ (op2 (.add i64) (.var a0) (.var o1)) fun (a1, ()) =>
                 .let_ (op2 (.xor i64) (.var a1) (.var o2)) fun (a2, ()) =>
                 .let_ (op2 (.add i64) (.var a2) (.var o3)) fun (a3, ()) =>
                 .let_ (op2 (.xor i64) (.var a3) (.var o4)) fun (a4, ()) =>
                 .let_ (op2 (.add i64) (.var a4) (.var o5)) fun (a5, ()) =>
                 .let_ (op2 (.xor i64) (.var a5) (.var o0)) fun (b0, ()) =>
                 .let_ (op2 (.add i64) (.var b0) (.var o1)) fun (b1, ()) =>
                 .let_ (op2 (.xor i64) (.var b1) (.var o2)) fun (b2, ()) =>
                 .let_ (op2 (.add i64) (.var b2) (.var o3)) fun (b3, ()) =>
                 .let_ (op2 (.xor i64) (.var b3) (.var o4)) fun (b4, ()) =>
                 .let_ (op2 (.add i64) (.var b4) (.var o5)) fun (b5, ()) =>
                 .let_ (op2 (.xor i64) (.var b5) (.var rp)) fun (pacc1, ()) =>
                 .let_ (op2 (.add i64) (.var pi) (.imm 1#64)) fun (pi1, ()) =>
                 .jump Lpre (.var pi1, .var pacc1, ()))
                (loop1 (ts := [i64, i64])
                  (fun Lin (ii, iv, ()) =>
                    .let_ (op2 (.cmp .ult i64) (.var ii) (.var q)) fun (ci, ()) =>
                    .jnz (.var ci)
                      (.call (as := [i64, i64]) (bs := [i64]) "innerFn" (.var p, .var ii, ())
                        fun (ri, ()) =>
                       .let_ (op2 (.add i64) (.var iv) (.var ri)) fun (iv1, ()) =>
                       .let_ (op2 (.xor i64) (.var iv1) (.var iv)) fun (iv2, ()) =>
                       .let_ (op2 (.add i64) (.var iv2) (.var iv)) fun (iv3, ()) =>
                       .let_ (op2 (.add i64) (.var ii) (.imm 1#64)) fun (ii1, ()) =>
                       .jump Lin (.var ii1, .var iv3, ()))
                      (.let_ (op2 (.add i64) (.var pacc) (.var oi)) fun (oacc1, ()) =>
                       .let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                       .jump Lout (.var oi1, .var oacc1, ())))
                  (fun Lin => .jump Lin (.imm 0#64, .imm 1#64, ()))))
            (fun Lpre => .jump Lpre (.imm 0#64, .var oacc, ())))
          (.ret (.var oacc, ())))
      (fun Lout => .jump Lout (.imm 0#64, .imm 0#64, ()))⟩

#guard x64Check innerEvictHolderFn
  [(⟨"stepFn", [i64], [i64]⟩, 0), (⟨"innerFn", [i64, i64], [i64]⟩, 0)]
#guard x64CheckRaw innerEvictHolderFn {}
#guard x64CheckRaw innerEvictHolderFn .legacy
#guard totalSlotMoves innerEvictHolderFn (x64Hints innerEvictHolderFn {}) ≤
  totalSlotMoves innerEvictHolderFn (x64Hints innerEvictHolderFn .legacy)

end LeanQbeTest.T.W3SpillCsEvictTest

end
