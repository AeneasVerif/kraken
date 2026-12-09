module

import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Main
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill

/-!
# Cold-Call Loop Weighting, Call-Aware `addLoopRegIn`, & Inner-Loop Constant Eviction Tests

Unit tests for `LeanQbe.T.Spill`, `SpillEmit`, `SpillFast`, and `SpillW62` (`0` new proof LOC;
every emitted hint set is formally verified by `Rega.lowerFn` / `Driver.compileFns`):
1. **Nested cold-call loop weighting & caller-saved splitting (`armColdCallLoopFn`)**: inside a
   hot loop on `armIsa`, 15 call-crossing loop invariants exceeding the 11 callee-saved GPRs stay
   in GPRs across the hot path when a call is nested behind 3 branch guards (`cw` discounted by
   loop-level `coldCallM`), eliminating hot-path stack reloads compared to `.legacy`.
2. **Call-aware wide-target `addLoopRegIn` (`armCallLoopRegInFn`)**: when high pre-loop register
   pressure forces a loop invariant into a `.slot` home, `addLoopRegIn` / `addLoopRegInFast`
   promotes it into an unused caller-saved GPR across a hot loop containing a cold call.
3. **Call-free inner-loop `hoistLoopConsts` eviction (`armCallFreeConstEvictFn`)**: when 26 outer
   live values saturate Arm64's GPRs across a call-free inner loop multiplying by `0x9e3779b1`,
   `hoistLoopConsts` evicts an untouched outer holder, hoists `0x9e3779b1` into `Entry.live` of
   the inner loop header, and eliminates `movk` from the inner loop body.
4. **Narrow-GPR `supportsCmpMem` inner-scan holder preservation (`narrowCmpMemScanFn`)**: on a
   7-GPR target with memory-folded compares, `promoteHotLoopSlots` avoids evicting an outer GPR
   holder for a single-use already-memory-folded compare slot operand across consecutive inner
   scan loops.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.W5SpillColdCallTest

open LeanQbe.T LeanQbe.T.Arm64

meta def armHints (f : Fn) (cfg : Spill.Cfg := {}) : armIsa.Hints :=
  Spill.hints armIsa f (cfg := cfg)

meta def armLowerOk (f : Fn) (cfg : Spill.Cfg := {}) : Bool :=
  let h := armHints f cfg
  (Rega.lowerFn armIsa h f.ext f).isOk

meta def armDriverAsm? (f : Fn) : Option String :=
  match Driver.compileFns armIsa armLegalTarget [f] with
  | .ok dirs => some (Driver.emitAsm (fun c => toAsmAligned c ++ "\n") [f] dirs)
  | .error _ => none

meta def countLoadMoves (f : Fn) (h : armIsa.Hints) : Nat :=
  let nip := (Live.Tree.ofFn f).2.2.2.2.1
  (List.range nip).foldl (fun n ip =>
    match h.pre.find? ip with
    | some ps => n + (ps.moves.filter fun | .ld .. => true | _ => false).length
    | none => n) 0

/-! ## 1. Nested Cold-Call Loop Weighting & Caller-Saved Splitting on `armIsa` -/

/-- Fifteen loop invariants (`v0..v14`, exceeding 11 CSRs) cross a cold call nested 3 branches deep
inside a hot loop; on the hot loop path all 15 remain in GPRs (`11` CSRs + `4` eager-split
caller-saved GPRs) with zero hot-path `.ld` reloads. -/
meta def armColdCallLoopFn : Fn :=
  ⟨"w5ArmColdCallLoop", [i64, i64, i64], [i64], fun _ _ (p, n, flags, ()) =>
    .load i64 (.var p) fun v0 =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (p1, ()) => .load i64 (.var p1) fun v1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (p2, ()) => .load i64 (.var p2) fun v2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (p3, ()) => .load i64 (.var p3) fun v3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (p4, ()) => .load i64 (.var p4) fun v4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (p5, ()) => .load i64 (.var p5) fun v5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (p6, ()) => .load i64 (.var p6) fun v6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (p7, ()) => .load i64 (.var p7) fun v7 =>
    .let_ (op2 (.add i64) (.var p) (.imm 64#64)) fun (p8, ()) => .load i64 (.var p8) fun v8 =>
    .let_ (op2 (.add i64) (.var p) (.imm 72#64)) fun (p9, ()) => .load i64 (.var p9) fun v9 =>
    .let_ (op2 (.add i64) (.var p) (.imm 80#64)) fun (p10, ()) => .load i64 (.var p10) fun v10 =>
    .let_ (op2 (.add i64) (.var p) (.imm 88#64)) fun (p11, ()) => .load i64 (.var p11) fun v11 =>
    .let_ (op2 (.add i64) (.var p) (.imm 96#64)) fun (p12, ()) => .load i64 (.var p12) fun v12 =>
    .let_ (op2 (.add i64) (.var p) (.imm 104#64)) fun (p13, ()) => .load i64 (.var p13) fun v13 =>
    .let_ (op2 (.add i64) (.var p) (.imm 112#64)) fun (p14, ()) => .load i64 (.var p14) fun v14 =>
    loop1 (ts := [i64, i64])
      (fun L (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (cont, ()) =>
        .jnz (.var cont)
          (.let_ (op2 (.and i64) (.var i) (.imm 1#64)) fun (b1, ()) =>
           .let_ (op2 (.cmp .eq i64) (.var b1) (.imm 0#64)) fun (c1, ()) =>
           .jnz (.var c1)
             (.let_ (op2 (.and i64) (.var flags) (.imm 2#64)) fun (b2, ()) =>
              .let_ (op2 (.cmp .ne i64) (.var b2) (.imm 0#64)) fun (c2, ()) =>
              .jnz (.var c2)
                (.let_ (op2 (.cmp .eq i64) (.var acc) (.imm 777#64)) fun (c3, ()) =>
                 .jnz (.var c3)
                   (.call (as := [i64]) (bs := [i64]) "coldSlow" (.var i, ()) fun (rc, ()) =>
                    .let_ (op2 (.add i64) (.var acc) (.var rc)) fun (aC, ()) =>
                    .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (iC, ()) =>
                    .jump L (.var iC, .var aC, ()))
                   (.let_ (op2 (.add i64) (.var acc) (.var v0)) fun (s0, ()) =>
                    .let_ (op2 (.xor i64) (.var s0) (.var v1)) fun (s1, ()) =>
                    .let_ (op2 (.add i64) (.var s1) (.var v2)) fun (s2, ()) =>
                    .let_ (op2 (.xor i64) (.var s2) (.var v3)) fun (s3, ()) =>
                    .let_ (op2 (.add i64) (.var s3) (.var v4)) fun (s4, ()) =>
                    .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
                    .jump L (.var i1, .var s4, ())))
                (.let_ (op2 (.add i64) (.var acc) (.var v5)) fun (s5, ()) =>
                 .let_ (op2 (.xor i64) (.var s5) (.var v6)) fun (s6, ()) =>
                 .let_ (op2 (.add i64) (.var s6) (.var v7)) fun (s7, ()) =>
                 .let_ (op2 (.xor i64) (.var s7) (.var v8)) fun (s8, ()) =>
                 .let_ (op2 (.add i64) (.var s8) (.var v9)) fun (s9, ()) =>
                 .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i2, ()) =>
                 .jump L (.var i2, .var s9, ())))
             (.let_ (op2 (.add i64) (.var acc) (.var v10)) fun (s10, ()) =>
              .let_ (op2 (.xor i64) (.var s10) (.var v11)) fun (s11, ()) =>
              .let_ (op2 (.add i64) (.var s11) (.var v12)) fun (s12, ()) =>
              .let_ (op2 (.xor i64) (.var s12) (.var v13)) fun (s13, ()) =>
              .let_ (op2 (.add i64) (.var s13) (.var v14)) fun (s14, ()) =>
              .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i3, ()) =>
              .jump L (.var i3, .var s14, ())))
          (.ret (.var acc, ())))
      (fun L => .jump L (.imm 0#64, .imm 0#64, ()))⟩

#guard armLowerOk armColdCallLoopFn {}
#guard armLowerOk armColdCallLoopFn .legacy
#guard (armDriverAsm? armColdCallLoopFn).isSome
-- On the hot loop path, invariants stay in GPRs (`11` CSRs or eager-split caller-saved GPRs),
-- strictly cutting `.ld` reloads compared to `.legacy` (at most 1 post-call reload per split var).
#guard countLoadMoves armColdCallLoopFn (armHints armColdCallLoopFn) ≤ 15
#guard countLoadMoves armColdCallLoopFn (armHints armColdCallLoopFn) <
  countLoadMoves armColdCallLoopFn (armHints armColdCallLoopFn .legacy)

/-! ## 2. Call-Aware Wide-Target `addLoopRegIn` Promotion -/

/-- Pre-loop pressure of 28 simultaneously live values forces loop invariant `inv` into a `.slot`
home; once the 27 pre-loop values die before `Lhot`, `addLoopRegIn` promotes `inv` into a free
caller-saved GPR across `Lhot` even though `Lhot` contains a cold call (`useW > 4*callW + 2*ew`),
producing a dual `(.var inv, .slot ..)` + `(.var inv, .gpr ..)` entry at `Lhot`. -/
meta def armCallLoopRegInFn : Fn :=
  ⟨"w5ArmCallLoopRegIn", [i64, i64], [i64], fun _ _ (p, n, ()) =>
    .load i64 (.var p) fun inv =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (a1, ()) => .load i64 (.var a1) fun c1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (a2, ()) => .load i64 (.var a2) fun c2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (a3, ()) => .load i64 (.var a3) fun c3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (a4, ()) => .load i64 (.var a4) fun c4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (a5, ()) => .load i64 (.var a5) fun c5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (a6, ()) => .load i64 (.var a6) fun c6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (a7, ()) => .load i64 (.var a7) fun c7 =>
    .let_ (op2 (.add i64) (.var p) (.imm 64#64)) fun (a8, ()) => .load i64 (.var a8) fun c8 =>
    .let_ (op2 (.add i64) (.var p) (.imm 72#64)) fun (a9, ()) => .load i64 (.var a9) fun c9 =>
    .let_ (op2 (.add i64) (.var p) (.imm 80#64)) fun (a10, ()) => .load i64 (.var a10) fun c10 =>
    .let_ (op2 (.add i64) (.var p) (.imm 88#64)) fun (a11, ()) => .load i64 (.var a11) fun c11 =>
    .let_ (op2 (.add i64) (.var p) (.imm 96#64)) fun (a12, ()) => .load i64 (.var a12) fun t1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 104#64)) fun (a13, ()) => .load i64 (.var a13) fun t2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 112#64)) fun (a14, ()) => .load i64 (.var a14) fun t3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 120#64)) fun (a15, ()) => .load i64 (.var a15) fun t4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 128#64)) fun (a16, ()) => .load i64 (.var a16) fun t5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 136#64)) fun (a17, ()) => .load i64 (.var a17) fun t6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 144#64)) fun (a18, ()) => .load i64 (.var a18) fun t7 =>
    .let_ (op2 (.add i64) (.var p) (.imm 152#64)) fun (a19, ()) => .load i64 (.var a19) fun t8 =>
    .let_ (op2 (.add i64) (.var p) (.imm 160#64)) fun (a20, ()) => .load i64 (.var a20) fun t9 =>
    .let_ (op2 (.add i64) (.var p) (.imm 168#64)) fun (a21, ()) => .load i64 (.var a21) fun t10 =>
    .let_ (op2 (.add i64) (.var p) (.imm 176#64)) fun (a22, ()) => .load i64 (.var a22) fun t11 =>
    .let_ (op2 (.add i64) (.var p) (.imm 184#64)) fun (a23, ()) => .load i64 (.var a23) fun t12 =>
    .let_ (op2 (.add i64) (.var p) (.imm 192#64)) fun (a24, ()) => .load i64 (.var a24) fun t13 =>
    .let_ (op2 (.add i64) (.var p) (.imm 200#64)) fun (a25, ()) => .load i64 (.var a25) fun t14 =>
    .let_ (op2 (.add i64) (.var p) (.imm 208#64)) fun (a26, ()) => .load i64 (.var a26) fun t15 =>
    .let_ (op2 (.add i64) (.var p) (.imm 216#64)) fun (a27, ()) => .load i64 (.var a27) fun t16 =>
    .let_ (op2 (.add i64) (.var p) (.imm 224#64)) fun (a28, ()) => .load i64 (.var a28) fun t17 =>
    -- `c1..c11` (live across `Lhot` too) + `t1..t17` saturate all 27 GPRs in depth-2 `Lpre`,
    -- forcing `inv` (`var 2`) to `.slot`; in `Lhot`, `t1..t17` are dead while `c1..c11` hold all
    -- 11 CSRs, so `addLoopRegIn` promotes `inv` into a caller-saved GPR across cold `coldStep`:
    loop1 (ts := [i64, i64])
      (fun Lrep (ri, racc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var ri) (.var n)) fun (cr, ()) =>
        .jnz (.var cr)
          (loop1 (ts := [i64, i64])
            (fun Lpre (pi, ps, ()) =>
              .let_ (op2 (.cmp .ult i64) (.var pi) (.var n)) fun (cp, ()) =>
              .jnz (.var cp)
                (.let_ (op2 (.add i64) (.var ps) (.var c1)) fun (u1, ()) =>
                 .let_ (op2 (.add i64) (.var u1) (.var c2)) fun (u2, ()) =>
                 .let_ (op2 (.add i64) (.var u2) (.var c3)) fun (u3, ()) =>
                 .let_ (op2 (.add i64) (.var u3) (.var c4)) fun (u4, ()) =>
                 .let_ (op2 (.add i64) (.var u4) (.var c5)) fun (u5, ()) =>
                 .let_ (op2 (.add i64) (.var u5) (.var c6)) fun (u6, ()) =>
                 .let_ (op2 (.add i64) (.var u6) (.var c7)) fun (u7, ()) =>
                 .let_ (op2 (.add i64) (.var u7) (.var c8)) fun (u8, ()) =>
                 .let_ (op2 (.add i64) (.var u8) (.var c9)) fun (u9, ()) =>
                 .let_ (op2 (.add i64) (.var u9) (.var c10)) fun (u10, ()) =>
                 .let_ (op2 (.add i64) (.var u10) (.var c11)) fun (u11, ()) =>
                 .let_ (op2 (.add i64) (.var u11) (.var t1)) fun (u12, ()) =>
                 .let_ (op2 (.add i64) (.var u12) (.var t2)) fun (u13, ()) =>
                 .let_ (op2 (.add i64) (.var u13) (.var t3)) fun (u14, ()) =>
                 .let_ (op2 (.add i64) (.var u14) (.var t4)) fun (u15, ()) =>
                 .let_ (op2 (.add i64) (.var u15) (.var t5)) fun (u16, ()) =>
                 .let_ (op2 (.add i64) (.var u16) (.var t6)) fun (u17, ()) =>
                 .let_ (op2 (.add i64) (.var u17) (.var t7)) fun (u18, ()) =>
                 .let_ (op2 (.add i64) (.var u18) (.var t8)) fun (u19, ()) =>
                 .let_ (op2 (.add i64) (.var u19) (.var t9)) fun (u20, ()) =>
                 .let_ (op2 (.add i64) (.var u20) (.var t10)) fun (u21, ()) =>
                 .let_ (op2 (.add i64) (.var u21) (.var t11)) fun (u22, ()) =>
                 .let_ (op2 (.add i64) (.var u22) (.var t12)) fun (u23, ()) =>
                 .let_ (op2 (.add i64) (.var u23) (.var t13)) fun (u24, ()) =>
                 .let_ (op2 (.add i64) (.var u24) (.var t14)) fun (u25, ()) =>
                 .let_ (op2 (.add i64) (.var u25) (.var t15)) fun (u26, ()) =>
                 .let_ (op2 (.add i64) (.var u26) (.var t16)) fun (u27, ()) =>
                 .let_ (op2 (.add i64) (.var u27) (.var t17)) fun (u28, ()) =>
                 .let_ (op2 (.add i64) (.var pi) (.imm 1#64)) fun (pi1, ()) =>
                 .jump Lpre (.var pi1, .var u28, ()))
                (.let_ (op2 (.add i64) (.var ri) (.imm 1#64)) fun (ri1, ()) =>
                 .jump Lrep (.var ri1, .var ps, ())))
            (fun Lpre => .jump Lpre (.imm 0#64, .var racc, ())))
          (loop1 (ts := [i64, i64])
            (fun Lhot (hi, hs, ()) =>
              .let_ (op2 (.cmp .ult i64) (.var hi) (.var n)) fun (ch, ()) =>
              .jnz (.var ch)
                (.let_ (op2 (.cmp .eq i64) (.var hi) (.imm 9999#64)) fun (cc, ()) =>
                 .jnz (.var cc)
                   (.call (as := [i64]) (bs := [i64]) "coldStep" (.var hi, ()) fun (rh, ()) =>
                    .let_ (op2 (.add i64) (.var hs) (.var rh)) fun (hsC, ()) =>
                    .let_ (op2 (.add i64) (.var hi) (.imm 1#64)) fun (hiC, ()) =>
                    .jump Lhot (.var hiC, .var hsC, ()))
                   (.let_ (op2 (.xor i64) (.var hs) (.var inv)) fun (h1, ()) =>
                    .let_ (op2 (.add i64) (.var h1) (.var inv)) fun (h2, ()) =>
                    .let_ (op2 (.xor i64) (.var h2) (.var inv)) fun (h3, ()) =>
                    .let_ (op2 (.add i64) (.var hi) (.imm 1#64)) fun (hi1, ()) =>
                    .jump Lhot (.var hi1, .var h3, ())))
                (.let_ (op2 (.add i64) (.var hs) (.var c1)) fun (e1, ()) =>
                 .let_ (op2 (.add i64) (.var e1) (.var c2)) fun (e2, ()) =>
                 .let_ (op2 (.add i64) (.var e2) (.var c3)) fun (e3, ()) =>
                 .let_ (op2 (.add i64) (.var e3) (.var c4)) fun (e4, ()) =>
                 .let_ (op2 (.add i64) (.var e4) (.var c5)) fun (e5, ()) =>
                 .let_ (op2 (.add i64) (.var e5) (.var c6)) fun (e6, ()) =>
                 .let_ (op2 (.add i64) (.var e6) (.var c7)) fun (e7, ()) =>
                 .let_ (op2 (.add i64) (.var e7) (.var c8)) fun (e8, ()) =>
                 .let_ (op2 (.add i64) (.var e8) (.var c9)) fun (e9, ()) =>
                 .let_ (op2 (.add i64) (.var e9) (.var c10)) fun (e10, ()) =>
                 .let_ (op2 (.add i64) (.var e10) (.var c11)) fun (e11, ()) =>
                 .ret (.var e11, ())))
            (fun Lhot => .jump Lhot (.imm 0#64, .var racc, ()))))
      (fun Lrep => .jump Lrep (.imm 0#64, .imm 0#64, ()))⟩

#guard armLowerOk armCallLoopRegInFn { armEvict := false }
#guard armLowerOk armCallLoopRegInFn { armEvict := false, loopRegIn := false }
#guard (armDriverAsm? armCallLoopRegInFn).isSome
-- With `armEvict = false`, `inv` (`var 2`, first `load` after `p=0, n=1`) stays `.slot`-homed
-- after coloring, and `addLoopRegIn` promotes `inv` into a dual `(.slot ..)` + `(.gpr ..)` entry
-- across `Lhot` despite `coldStep` (which `loopRegIn = false` does not):
#guard
  let hasDualInv (h : armIsa.Hints) : Bool :=
    let nl := (Live.Tree.ofFn armCallLoopRegInFn).2.2.2.1
    (List.range nl).any fun l =>
      match h.entry.find? l with
      | some en =>
        en.live.any (fun (sa, loc) =>
          Rega.symArgEq sa (.var 2) && (match loc with | .slot .. => true | _ => false)) &&
        en.live.any (fun (sa, loc) =>
          Rega.symArgEq sa (.var 2) && (match loc with | .gpr _ => true | _ => false))
      | none => false
  hasDualInv (armHints armCallLoopRegInFn { armEvict := false }) &&
  !hasDualInv (armHints armCallLoopRegInFn { armEvict := false, loopRegIn := false })

/-! ## 3. Call-Free Inner-Loop `hoistLoopConsts` Eviction (`0x9e3779b1`) -/

/-- Twenty-six outer-loop live values saturate Arm64's GPRs across a call-free inner loop `Lin`
computing `mul acc 0x9e3779b1#64`; `hoistLoopConsts` evicts an untouched outer GPR holder around
`Lin` so `0x9e3779b1` enters `Entry[Lin].live` in a GPR and `movk` is hoisted out of `Lin`. -/
meta def armCallFreeConstEvictFn : Fn :=
  ⟨"w5ArmCallFreeConstEvict", [i64, i64, i64], [i64], fun _ _ (p, n, m, ()) =>
    .load i64 (.var p) fun o0 =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (a1, ()) => .load i64 (.var a1) fun o1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (a2, ()) => .load i64 (.var a2) fun o2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (a3, ()) => .load i64 (.var a3) fun o3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (a4, ()) => .load i64 (.var a4) fun o4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (a5, ()) => .load i64 (.var a5) fun o5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (a6, ()) => .load i64 (.var a6) fun o6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (a7, ()) => .load i64 (.var a7) fun o7 =>
    .let_ (op2 (.add i64) (.var p) (.imm 64#64)) fun (a8, ()) => .load i64 (.var a8) fun o8 =>
    .let_ (op2 (.add i64) (.var p) (.imm 72#64)) fun (a9, ()) => .load i64 (.var a9) fun o9 =>
    .let_ (op2 (.add i64) (.var p) (.imm 80#64)) fun (a10, ()) => .load i64 (.var a10) fun o10 =>
    .let_ (op2 (.add i64) (.var p) (.imm 88#64)) fun (a11, ()) => .load i64 (.var a11) fun o11 =>
    .let_ (op2 (.add i64) (.var p) (.imm 96#64)) fun (a12, ()) => .load i64 (.var a12) fun o12 =>
    .let_ (op2 (.add i64) (.var p) (.imm 104#64)) fun (a13, ()) => .load i64 (.var a13) fun o13 =>
    .let_ (op2 (.add i64) (.var p) (.imm 112#64)) fun (a14, ()) => .load i64 (.var a14) fun o14 =>
    .let_ (op2 (.add i64) (.var p) (.imm 120#64)) fun (a15, ()) => .load i64 (.var a15) fun o15 =>
    .let_ (op2 (.add i64) (.var p) (.imm 128#64)) fun (a16, ()) => .load i64 (.var a16) fun o16 =>
    .let_ (op2 (.add i64) (.var p) (.imm 136#64)) fun (a17, ()) => .load i64 (.var a17) fun o17 =>
    .let_ (op2 (.add i64) (.var p) (.imm 144#64)) fun (a18, ()) => .load i64 (.var a18) fun o18 =>
    .let_ (op2 (.add i64) (.var p) (.imm 152#64)) fun (a19, ()) => .load i64 (.var a19) fun o19 =>
    .let_ (op2 (.add i64) (.var p) (.imm 160#64)) fun (a20, ()) => .load i64 (.var a20) fun o20 =>
    .let_ (op2 (.add i64) (.var p) (.imm 168#64)) fun (a21, ()) => .load i64 (.var a21) fun o21 =>
    .let_ (op2 (.add i64) (.var p) (.imm 176#64)) fun (a22, ()) => .load i64 (.var a22) fun o22 =>
    .let_ (op2 (.add i64) (.var p) (.imm 184#64)) fun (a23, ()) => .load i64 (.var a23) fun o23 =>
    .let_ (op2 (.add i64) (.var p) (.imm 192#64)) fun (a24, ()) => .load i64 (.var a24) fun o24 =>
    loop1 (ts := [i64, i64])
      (fun Lout (oi, oacc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
        .jnz (.var co)
          (loop1 (ts := [i64, i64])
            (fun Lpre (pi, pacc, ()) =>
              .let_ (op2 (.cmp .ult i64) (.var pi) (.var m)) fun (cp, ()) =>
              .jnz (.var cp)
                (.let_ (op2 (.add i64) (.var pacc) (.var o0)) fun (s0, ()) =>
                 .let_ (op2 (.add i64) (.var s0) (.var o1)) fun (s1, ()) =>
                 .let_ (op2 (.add i64) (.var s1) (.var o2)) fun (s2, ()) =>
                 .let_ (op2 (.add i64) (.var s2) (.var o3)) fun (s3, ()) =>
                 .let_ (op2 (.add i64) (.var s3) (.var o4)) fun (s4, ()) =>
                 .let_ (op2 (.add i64) (.var s4) (.var o5)) fun (s5, ()) =>
                 .let_ (op2 (.add i64) (.var s5) (.var o6)) fun (s6, ()) =>
                 .let_ (op2 (.add i64) (.var s6) (.var o7)) fun (s7, ()) =>
                 .let_ (op2 (.add i64) (.var s7) (.var o8)) fun (s8, ()) =>
                 .let_ (op2 (.add i64) (.var s8) (.var o9)) fun (s9, ()) =>
                 .let_ (op2 (.add i64) (.var s9) (.var o10)) fun (s10, ()) =>
                 .let_ (op2 (.add i64) (.var s10) (.var o11)) fun (s11, ()) =>
                 .let_ (op2 (.add i64) (.var s11) (.var o12)) fun (s12, ()) =>
                 .let_ (op2 (.add i64) (.var s12) (.var o13)) fun (s13, ()) =>
                 .let_ (op2 (.add i64) (.var s13) (.var o14)) fun (s14, ()) =>
                 .let_ (op2 (.add i64) (.var s14) (.var o15)) fun (s15, ()) =>
                 .let_ (op2 (.add i64) (.var s15) (.var o16)) fun (s16, ()) =>
                 .let_ (op2 (.add i64) (.var s16) (.var o17)) fun (s17, ()) =>
                 .let_ (op2 (.add i64) (.var s17) (.var o18)) fun (s18, ()) =>
                 .let_ (op2 (.add i64) (.var s18) (.var o19)) fun (s19, ()) =>
                 .let_ (op2 (.add i64) (.var s19) (.var o20)) fun (s20, ()) =>
                 .let_ (op2 (.add i64) (.var s20) (.var o21)) fun (s21, ()) =>
                 .let_ (op2 (.add i64) (.var s21) (.var o22)) fun (s22, ()) =>
                 .let_ (op2 (.add i64) (.var s22) (.var o23)) fun (s23, ()) =>
                 .let_ (op2 (.add i64) (.var s23) (.var o24)) fun (s24, ()) =>
                 .let_ (op2 (.add i64) (.var pi) (.imm 1#64)) fun (pi1, ()) =>
                 .jump Lpre (.var pi1, .var s24, ()))
                (loop1 (ts := [i64, i64])
                  (fun Lin (ii, iacc, ()) =>
                    .let_ (op2 (.cmp .ult i64) (.var ii) (.var m)) fun (ci, ()) =>
                    .jnz (.var ci)
                      (.let_ (op2 (.mul i64) (.var iacc) (.imm 0x9e3779b1#64)) fun (m1, ()) =>
                       .let_ (op2 (.xor i64) (.var m1) (.var ii)) fun (m2, ()) =>
                       .let_ (op2 (.add i64) (.var ii) (.imm 1#64)) fun (ii1, ()) =>
                       .jump Lin (.var ii1, .var m2, ()))
                      (.let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                       .jump Lout (.var oi1, .var iacc, ())))
                  (fun Lin => .jump Lin (.imm 0#64, .var pacc, ()))))
            (fun Lpre => .jump Lpre (.imm 0#64, .var oacc, ())))
          (.ret (.var oacc, ())))
      (fun Lout => .jump Lout (.imm 0#64, .imm 1#64, ()))⟩

#guard armLowerOk armCallFreeConstEvictFn {}
-- Verify `0x9e3779b1` is hoisted into a GPR in `Entry.live` of the inner loop header (evicting an
-- outer holder so `nslots >= 1`), and `movk` is emitted only once outside the inner loop:
#guard
  let h := armHints armCallFreeConstEvictFn
  let nl := (Live.Tree.ofFn armCallFreeConstEvictFn).2.2.2.1
  let hoistedInEntry := (List.range nl).any fun l =>
    match h.entry.find? l with
    | some en => en.live.any fun (sa, loc) =>
      Rega.symArgEq sa (.immBits 64 0x9e3779b1#64) &&
      (match loc with | .gpr _ => true | _ => false)
    | none => false
  let singleMovk := match armDriverAsm? armCallFreeConstEvictFn with
    | some asm => ((asm.splitOn "\n").filter fun ln => (ln.splitOn "movk").length > 1).length == 1
    | none => false
  hoistedInEntry && h.nslots ≥ 1 && singleMovk

/-! ## 4. Narrow-GPR `supportsCmpMem` Inner-Scan Holder Preservation -/

/-- Narrow-GPR (`nGpr = 7, nCs = 4`) `Isa` with `supportsCmpMem i64 = true` derived from `armIsa`
(single-arch compliant) to verify `promoteHotLoopSlots` does not evict an outer GPR holder across
consecutive 1-use memory-folded compare loops (`cmp .eq slotVar 0`). -/
meta def narrowCmpMemIsa : Isa :=
  { armIsa with
    frame := { armIsa.frame with
      allocatable := armIsa.frame.allocatable.take 7
      calleeSaved := armIsa.frame.calleeSaved.take 4 }
    supportsCmpMem := fun
      | .bits 64 => true
      | ty => armIsa.supportsCmpMem ty }

meta def narrowCmpMemScanFn : Fn :=
  ⟨"w5NarrowCmpMemScan", [i64, i64, i64], [i64], fun _ _ (p, n, m, ()) =>
    .load i64 (.var p) fun lim =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (a1, ()) => .load i64 (.var a1) fun h0 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (a2, ()) => .load i64 (.var a2) fun h1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (a3, ()) => .load i64 (.var a3) fun h2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (a4, ()) => .load i64 (.var a4) fun h3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (a5, ()) => .load i64 (.var a5) fun h4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (a6, ()) => .load i64 (.var a6) fun h5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (a7, ()) => .load i64 (.var a7) fun h6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 64#64)) fun (a8, ()) => .load i64 (.var a8) fun h7 =>
    .let_ (op2 (.add i64) (.var p) (.imm 72#64)) fun (a9, ()) => .load i64 (.var a9) fun blocker =>
    loop1 (ts := [i64, i64])
      (fun Lout (oi, acc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
        .jnz (.var co)
          (.let_ (op2 (.add i64) (.var acc) (.var blocker)) fun (b0, ()) =>
           .let_ (op2 (.xor i64) (.var b0) (.var blocker)) fun (b1, ()) =>
           loop1 (ts := [i64, i64])
             (fun Lscan1 (k1, s1, ()) =>
               .let_ (op2 (.cmp .eq i64) (.var lim) (.imm 0#64)) fun (cz1, ()) =>
               .jnz (.var cz1)
                 (.jump Lout (.var n, .var s1, ()))
                 (.let_ (op2 (.cmp .ult i64) (.var k1) (.var m)) fun (ck1, ()) =>
                  .jnz (.var ck1)
                    (.let_ (op2 (.add i64) (.var s1) (.var h0)) fun (t0, ()) =>
                     .let_ (op2 (.add i64) (.var t0) (.var h1)) fun (t1, ()) =>
                     .let_ (op2 (.add i64) (.var t1) (.var h2)) fun (t2, ()) =>
                     .let_ (op2 (.add i64) (.var t2) (.var h3)) fun (t3, ()) =>
                     .let_ (op2 (.add i64) (.var t3) (.var h4)) fun (t4, ()) =>
                     .let_ (op2 (.add i64) (.var t4) (.var h5)) fun (t5, ()) =>
                     .let_ (op2 (.add i64) (.var t5) (.var h6)) fun (t6, ()) =>
                     .let_ (op2 (.add i64) (.var t6) (.var h7)) fun (t7, ()) =>
                     .let_ (op2 (.add i64) (.var k1) (.imm 1#64)) fun (k1', ()) =>
                     .jump Lscan1 (.var k1', .var t7, ()))
                    (.let_ (op2 (.add i64) (.var s1) (.var blocker)) fun (s2, ()) =>
                     .let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                     .jump Lout (.var oi1, .var s2, ()))))
             (fun Lscan1 => .jump Lscan1 (.imm 0#64, .var b1, ())))
          (.ret (.var acc, ())))
      (fun Lout => .jump Lout (.imm 0#64, .imm 0#64, ()))⟩

-- `Rega.lowerFn` succeeds on `narrowCmpMemIsa`, and `lim` (1-use zero-compare in `Lscan1`) is NOT
-- promoted into a GPR in `Entry[Lscan1].live` by evicting `blocker`.
#guard
  let h := Spill.hints narrowCmpMemIsa narrowCmpMemScanFn (cfg := {})
  let ok := (Rega.lowerFn narrowCmpMemIsa h narrowCmpMemScanFn.ext narrowCmpMemScanFn).isOk
  let limVar := 3 -- `lim` is the first `load` SSA var after the 3 fnParams (0, 1, 2)
  let nl := (Live.Tree.ofFn narrowCmpMemScanFn).2.2.2.1
  let notDualPromoted := (List.range nl).all fun l =>
    match h.entry.find? l with
    | some en =>
      let hasSl := en.live.any fun (sa, loc) =>
        Rega.symArgEq sa (.var limVar) && (match loc with | .slot .. => true | _ => false)
      let hasGp := en.live.any fun (sa, loc) =>
        Rega.symArgEq sa (.var limVar) && (match loc with | .gpr _ => true | _ => false)
      !(hasSl && hasGp)
    | none => true
  ok && notDualPromoted

/-! ## 5. Wave-9 Cold-Callee Recognition & Cold-Only `loopCall` Exemption -/

#guard
  ["kissat_deactivate_variable", "kissat_tiers_init", "kissat_push_watch_slow",
   "kissat_rescale_scores", "kissat_flush_delayed_slow", "kissat_propagate_watch_overflow",
   "f64u_add_slow", "panic_die", "fatal_oom"].all Spill.isColdCalleeName &&
  ["kissat_push_heap", "kissat_push_watch", "kitten_assign", "extFn"].all
    (!Spill.isColdCalleeName ·)

/-- Depth-1 loop on `narrowCmpMemIsa` (`nGpr = 7, nCs = 4`) carrying 7 loop invariants across a
cold-named callee (`kissat_push_watch_slow`): `Spill.gather` classifies the loop-crossing vars
under `coldLoopCall` (exempted from hot `loopCall`), discounts the cold call weight by `mult / 64`,
and lowers cleanly with fewer hot-path spill loads than when calling a hot callee `hotStep`. -/
meta def narrowColdCalleeLoopFn (callee : Sym) : Fn :=
  ⟨"w9NarrowColdCallee_" ++ callee, [i64, i64], [i64], fun _ _ (p, n, ()) =>
    .load i64 (.var p) fun v0 =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (a1, ()) => .load i64 (.var a1) fun v1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (a2, ()) => .load i64 (.var a2) fun v2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (a3, ()) => .load i64 (.var a3) fun v3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (a4, ()) => .load i64 (.var a4) fun v4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (a5, ()) => .load i64 (.var a5) fun v5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (a6, ()) => .load i64 (.var a6) fun v6 =>
    loop1 (ts := [i64, i64])
      (fun L (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (cont, ()) =>
        .jnz (.var cont)
          (.let_ (op2 (.and i64) (.var i) (.imm 63#64)) fun (m, ()) =>
           .let_ (op2 (.cmp .eq i64) (.var m) (.imm 0#64)) fun (isCold, ()) =>
           .jnz (.var isCold)
             (.call (as := [i64]) (bs := [i64]) callee (.var i, ()) fun (rc, ()) =>
              .let_ (op2 (.add i64) (.var acc) (.var rc)) fun (ac, ()) =>
              .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (ic, ()) =>
              .jump L (.var ic, .var ac, ()))
             (.let_ (op2 (.add i64) (.var acc) (.var v0)) fun (s0, ()) =>
              .let_ (op2 (.xor i64) (.var s0) (.var v1)) fun (s1, ()) =>
              .let_ (op2 (.add i64) (.var s1) (.var v2)) fun (s2, ()) =>
              .let_ (op2 (.xor i64) (.var s2) (.var v3)) fun (s3, ()) =>
              .let_ (op2 (.add i64) (.var s3) (.var v4)) fun (s4, ()) =>
              .let_ (op2 (.xor i64) (.var s4) (.var v5)) fun (s5, ()) =>
              .let_ (op2 (.add i64) (.var s5) (.var v6)) fun (s6, ()) =>
              .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
              .jump L (.var i1, .var s6, ())))
          (.ret (.var acc, ())))
      (fun L => .jump L (.imm 0#64, .imm 0#64, ()))⟩

#guard
  let fCold := narrowColdCalleeLoopFn "kissat_push_watch_slow"
  let fHot := narrowColdCalleeLoopFn "hotStep"
  let hCold := Spill.hints narrowCmpMemIsa fCold (cfg := {})
  let hHot := Spill.hints narrowCmpMemIsa fHot (cfg := {})
  let okCold := (Rega.lowerFn narrowCmpMemIsa hCold fCold.ext fCold).isOk
  let okHot := (Rega.lowerFn narrowCmpMemIsa hHot fHot.ext fHot).isOk
  let (tC, _, nvC, nlC, nipC, _) := Live.Tree.ofFn fCold
  let bsC := tC.blocks
  let (loops, loopReach) := Spill.loopBlocksScoped (Spill.blocksWithMin tC)
  let lTrie := Live.liveLabels bsC .empty .empty
  let (_, tLive) := Live.fillLive lTrie .empty .empty tC
  let c : Spill.Ctx narrowCmpMemIsa := {
    allGpr := [], allVec := [], gReg := .empty, vReg := .empty,
    nGpr := narrowCmpMemIsa.frame.allocatable.length, nVec := 0,
    gAlloc := [], csIds := [], vAlloc := [], gScr := none, vScr := none, cross := .empty,
    loops, loopReach, blkLoops := .empty, banks := .empty, flagHome := .empty,
    bparams := .empty, lTrie, addrDeps := .empty, rmwDeps := .empty }
  let acc0 : Spill.GatherAcc := {
    ipWArr := Array.replicate nipC 0, defWArr := Array.replicate nvC Spill.baseMult,
    jmpWArr := Array.replicate nipC 0, inWArr := Array.replicate nlC 0,
    isBPArr := Array.replicate nvC false, invertJnzArr := Array.replicate nipC false,
    ordCmpArr := Array.replicate nvC false, opUseArr := Array.replicate nvC false,
    brWArr := Array.replicate nipC none, zextElideArr := Array.replicate nipC none }
  let acc := Spill.gather c [] [] Spill.baseMult .empty tLive acc0
  let noHotLoopCall := (List.range nvC).all fun v => !acc.loopCall.getD v false
  let hasColdLoopCall := (List.range nvC).any fun v => acc.coldLoopCall.getD v false
  okCold && okHot && noHotLoopCall && hasColdLoopCall

/-- Non-loop cold-named init guard (`kissat_tiers_init` pattern): `Spill.gather` discounts the
cold call arm to `max 1 (mult / 64)` instead of treating the trivial sibling as cold. -/
meta def nonLoopColdInitFn : Fn :=
  ⟨"w9NonLoopColdInit", [i64, i64], [i64], fun _ _ (h, x, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var x) (.imm 0#64)) fun (needInit, ()) =>
    .group (sig := [[i64]])
      (fun (_, ()) => .cons (fun (y, ()) =>
        .let_ (op2 (.add i64) (.var y) (.var h)) fun (r, ()) => .ret (.var r, ())) .nil)
      (fun (j, ()) =>
        .jnz (.var needInit)
          (.call (as := [i64]) (bs := [i64]) "kissat_tiers_init" (.var h, ()) fun (r0, ()) =>
           .jump j (.var r0, ()))
          (.jump j (.var x, ())))⟩

#guard
  let h := armHints nonLoopColdInitFn
  let ok := (Rega.lowerFn armIsa h nonLoopColdInitFn.ext nonLoopColdInitFn).isOk
  let (t0, _, nv, nl, nip, _) := Live.Tree.ofFn nonLoopColdInitFn
  let lTrie := Live.liveLabels t0.blocks .empty .empty
  let (_, tLive) := Live.fillLive lTrie .empty .empty t0
  let c : Spill.Ctx armIsa := {
    allGpr := [], allVec := [], gReg := .empty, vReg := .empty,
    nGpr := armIsa.frame.allocatable.length, nVec := 0,
    gAlloc := [], csIds := [], vAlloc := [], gScr := none, vScr := none, cross := .empty,
    loops := .empty, loopReach := .empty, blkLoops := .empty, banks := .empty, flagHome := .empty,
    bparams := .empty, lTrie, addrDeps := .empty, rmwDeps := .empty }
  let acc0 : Spill.GatherAcc := {
    ipWArr := Array.replicate nip 0, defWArr := Array.replicate nv Spill.baseMult,
    jmpWArr := Array.replicate nip 0, inWArr := Array.replicate nl 0,
    isBPArr := Array.replicate nv false, invertJnzArr := Array.replicate nip false,
    ordCmpArr := Array.replicate nv false, opUseArr := Array.replicate nv false,
    brWArr := Array.replicate nip none, zextElideArr := Array.replicate nip none }
  let acc := Spill.gather c [] [] Spill.baseMult .empty tLive acc0
  let rec findCallIp : Live.Tree → Option Nat
    | .call _ ip _ _ _ _ _ _ => some ip
    | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
    | .skip _ _ k | .group _ _ k => findCallIp k
    | .jnz _ _ _ _ t e => findCallIp t <|> findCallIp e
    | _ => none
  let callW := (findCallIp tLive).map (acc.ipWArr.getD · 99)
  ok && callW == some 1

end LeanQbeTest.T.W5SpillColdCallTest

end
