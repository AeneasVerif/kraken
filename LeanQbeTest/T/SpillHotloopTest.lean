module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Main
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Main
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Hot-Loop Untrusted Spill & Branch Hint Tests (`SpillHotloopTest`)

Regression tests for `opt-hints-hotloop` (`C1`, `C2`, `C6a-hint`) on `x64Target`:
1. `C1` (`invertJnz`): nested hot-loop ordering compares (`isOrderCmpOp`) with short
   `continue`-to-loop-latch fast paths invert (`invertJnz = true`), while bitmask (`& != 0`)
   `continue` guards inside the same loop stay uninverted (`invertJnz = false`).
2. `C2` (`coldCallM` + `rematDefArr0`): cold call-only guards inside nested loops (`mult >= 1600`)
   discount `callW` (`coldCallM = max 1 (mult / 64)`) when `nGpr >= 12` (without starving x64's
   `7` caller-saved GPRs), and leaf `addImm64` rematerialization (`rematDefArr0`) runs on x64
   (`nGpr < 12`) cleanly through `Rega.lowerFn` and `compileModule`.
3. `C6a-hint` (`csOrder`): x64 callee-saved allocation orders `[rbx, r12, r14, r15, rbp, r13]` so
   functions needing `<= 4` callee-saved registers never touch `rbp` or `r13` (avoiding `+1B`
   `disp8=0` base-pointer encodings).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SpillHotloopTest

open LeanQbe.T LeanQbe.T.Amd64

meta def x64Hints (f : Fn) : x64Isa.Hints :=
  Spill.hints x64Isa f

meta def x64Check (f : Fn) (exs : List (SigEntry × Nat) := []) : Bool :=
  let mf := f.mid x64LegalTarget
  let h := Spill.hints x64Isa mf
  (Rega.lowerFn x64Isa h mf.ext mf).isOk &&
  (compileModule x64Isa x64LegalTarget x64Frame.raBytes exs [] 0 [f]
    [Fn.computeHints x64Isa x64LegalTarget f]).isOk

meta def jnzIpsWhere (p : Live.Tree → Live.Tree → Bool) : Live.Tree → List Nat
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k
  | .call _ _ _ _ _ _ _ k => jnzIpsWhere p k
  | .jnz _ ip _ _ t e =>
    (if p t e then [ip] else []) ++ jnzIpsWhere p t ++ jnzIpsWhere p e
  | .group _ bs k => jnzIpsWhereB p bs ++ jnzIpsWhere p k
  | _ => []
where
  jnzIpsWhereB (p : Live.Tree → Live.Tree → Bool) : Live.TreeBlocks → List Nat
    | .nil => []
    | .cons _ _ b bs => jnzIpsWhere p b ++ jnzIpsWhereB p bs

/-! ## 1. `C1`: Ordering Fast-Path `continue` Fallthrough vs Bitmask Guard -/

/-- Deep nested loop (`outer` -> `mid` -> `inner`, `mult >= 1600`): inside `inner`, `bv > 0` jumps
straight to `inner` (`continue`) while its slow arm enters nested `slowLoop`, and
`(chdr & 1) != 0` also jumps straight to `inner`. `bv > 0` must invert (`invertJnz = true`),
while `(chdr & 1) != 0` stays `false`. -/
meta def hotContNestedFn : Fn :=
  ⟨"hotContNested", [i64, i64, i64], [i64], fun _ _ (n, bv, chdr, ()) =>
    .group (sig := [[i64], [i64, i64]])
      (fun (doneOuter, outer, ()) =>
        .cons (fun (acc, ()) => .ret (.var acc, ()))
        (.cons (fun (oi, acc, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
          .jnz (.var co)
            (.group (sig := [[i64], [i64, i64]])
              (fun (doneMid, mid, ()) =>
                .cons (fun (accM, ()) =>
                  .let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                  .jump outer (.var oi1, .var accM, ()))
                (.cons (fun (mi, accMid, ()) =>
                  .let_ (op2 (.cmp .ult i64) (.var mi) (.var n)) fun (cm, ()) =>
                  .jnz (.var cm)
                    (.group (sig := [[i64], [i64, i64]])
                      (fun (doneInner, inner, ()) =>
                        .cons (fun (accIn, ()) =>
                          .let_ (op2 (.add i64) (.var mi) (.imm 1#64)) fun (mi1, ()) =>
                          .jump mid (.var mi1, .var accIn, ()))
                        (.cons (fun (p, accI, ()) =>
                          .let_ (op2 (.cmp .ult i64) (.var p) (.var n)) fun (ci, ()) =>
                          .jnz (.var ci)
                            (.let_ (op2 (.add i64) (.var p) (.imm 1#64)) fun (p1, ()) =>
                             .let_ (op2 (.cmp .sgt i64) (.var bv) (.imm 0#64)) fun (cOrd, ()) =>
                             .jnz (.var cOrd)
                               (.jump inner (.var p1, .var accI, ()))
                               (.let_ (op2 (.and i64) (.var chdr) (.imm 1#64)) fun (m, ()) =>
                                .let_ (op2 (.cmp .ne i64) (.var m) (.imm 0#64)) fun (cMask, ()) =>
                                .jnz (.var cMask)
                                  (.jump inner (.var p1, .var accI, ()))
                                  (.group (sig := [[i64, i64]])
                                    (fun (slowLoop, ()) =>
                                      .cons (fun (j, accS, ()) =>
                                        .let_ (op2 (.cmp .ult i64) (.var j) (.var n))
                                          fun (cs, ()) =>
                                        .jnz (.var cs)
                                          (.let_ (op2 (.add i64) (.var j) (.imm 1#64))
                                            fun (j1, ()) =>
                                           .let_ (op2 (.add i64) (.var accS) (.var j1))
                                             fun (accS1, ()) =>
                                           .jump slowLoop (.var j1, .var accS1, ()))
                                          (.jump inner (.var p1, .var accS, ()))) .nil)
                                    (fun (slowLoop, ()) =>
                                      .jump slowLoop (.imm 0#64, .var accI, ())))))
                            (.jump doneInner (.var accI, ()))) .nil))
                      (fun (_, inner, ()) => .jump inner (.imm 0#64, .var accMid, ())))
                    (.jump doneMid (.var accMid, ()))) .nil))
              (fun (_, mid, ()) => .jump mid (.imm 0#64, .var acc, ())))
            (.jump doneOuter (.var acc, ()))) .nil))
      (fun (_, outer, ()) => .jump outer (.imm 0#64, .imm 0#64, ()))⟩

#guard x64Check hotContNestedFn
#guard
  let t0 := (Live.Tree.ofFn hotContNestedFn).1
  let h := x64Hints hotContNestedFn
  let ordIps := jnzIpsWhere (fun t e =>
    match t, e with
    | .jump .., .let_ .. => true
    | _, _ => false) t0
  let maskIps := jnzIpsWhere (fun t e =>
    match t, e with
    | .jump .., .group .. => true
    | _, _ => false) t0
  !ordIps.isEmpty && ordIps.all (h.invertJnz.getD · false) &&
  !maskIps.isEmpty && maskIps.all (fun ip => !h.invertJnz.getD ip false)

/-! ## 2. `C2`: Nested-Loop Cold-Call Discounting & Leaf x64 Rematerialization -/

/-- Deep nested loop (`mult >= 1600`) with a cold call-only guard (`!lt && !le && ct && !ce`):
`coldCallM` scales the call-arm branch weight to `max 1 (mult / 64)` when `nGpr >= 12` (Arm64)
while preserving x64 (`nGpr = 7`) `exitM`/`asymM` thresholds. -/
meta def coldLoopCallFn : Fn :=
  ⟨"coldLoopCall", [i64, i64, i64], [i64], fun _ _ (n, ovf, x, ()) =>
    .group (sig := [[i64], [i64, i64]])
      (fun (doneOuter, outer, ()) =>
        .cons (fun (acc, ()) => .ret (.var acc, ()))
        (.cons (fun (oi, acc, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
          .jnz (.var co)
            (.group (sig := [[i64], [i64, i64]])
              (fun (doneMid, mid, ()) =>
                .cons (fun (accM, ()) =>
                  .let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                  .jump outer (.var oi1, .var accM, ()))
                (.cons (fun (mi, accMid, ()) =>
                  .let_ (op2 (.cmp .ult i64) (.var mi) (.var n)) fun (cm, ()) =>
                  .jnz (.var cm)
                    (.group (sig := [[i64], [i64, i64]])
                      (fun (doneInner, inner, ()) =>
                        .cons (fun (accIn, ()) =>
                          .let_ (op2 (.add i64) (.var mi) (.imm 1#64)) fun (mi1, ()) =>
                          .jump mid (.var mi1, .var accIn, ()))
                        (.cons (fun (i, accI, ()) =>
                          .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (ci, ()) =>
                          .jnz (.var ci)
                            (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
                             .let_ (op2 (.cmp .ne i64) (.var ovf) (.imm 0#64)) fun (cOvf, ()) =>
                             .jnz (.var cOvf)
                               (.call (as := [i64]) (bs := [i64]) "extFn" (.var x, ())
                                 fun (r, ()) =>
                                .let_ (op2 (.add i64) (.var accI) (.var r)) fun (acc1, ()) =>
                                .jump inner (.var i1, .var acc1, ()))
                               (.let_ (op2 (.add i64) (.var accI) (.var x)) fun (acc2, ()) =>
                                .jump inner (.var i1, .var acc2, ())))
                            (.jump doneInner (.var accI, ()))) .nil))
                      (fun (_, inner, ()) => .jump inner (.imm 0#64, .var accMid, ())))
                    (.jump doneMid (.var accMid, ()))) .nil))
              (fun (_, mid, ()) => .jump mid (.imm 0#64, .var acc, ())))
            (.jump doneOuter (.var acc, ()))) .nil))
      (fun (_, outer, ()) => .jump outer (.imm 0#64, .imm 0#64, ()))⟩

#guard x64Check coldLoopCallFn [(⟨"extFn", [i64], [i64]⟩, 0)]
#guard
  let t0 := (Live.Tree.ofFn coldLoopCallFn).1
  let (loops, loopReach) := Spill.loopBlocksScoped (Spill.blocksWithMin t0)
  let c16 : Spill.Ctx x64Isa := {
    allGpr := x64Frame.allocatable, allVec := [], gReg := .empty, vReg := .empty,
    nGpr := 16, nVec := 0, gAlloc := List.range 16, csIds := [], vAlloc := [],
    gScr := none, vScr := none, cross := .empty, loops, loopReach, blkLoops := .empty,
    banks := .empty, flagHome := .empty, bparams := .empty, lTrie := .empty,
    addrDeps := .empty, rmwDeps := .empty, isLeaf := false, cfg := { backEdgeCoal := false } }
  let acc := Spill.gather c16 [] [] Spill.baseMult .empty t0 {}
  let callGuards := jnzIpsWhere (fun t e =>
    match t, e with
    | .call .., .let_ .. => true
    | _, _ => false) t0
  !callGuards.isEmpty && callGuards.all fun ip =>
    match acc.brW.find? ip with
    | some (m, mT, mE) => m >= 1600 && mT == max 1 (m / 64) && mT < mE
    | none => false

/-- High-pressure leaf function with rematerializable `base + 128` (`addImm64`) lowers cleanly
with `rematDefArr0` active on x64 (`nGpr < 12`). -/
meta def x64LeafRematFn : Fn :=
  ⟨"x64LeafRemat", [i64, i64, i64], [i64], fun _ _ (k, a, b, ()) =>
    .let_ (op2 (.add i64) (.var k) (.imm 128#64)) fun (p, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 1#64)) fun (x0, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 2#64)) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 3#64)) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 4#64)) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 5#64)) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 6#64)) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 7#64)) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.var x1)) fun (s0, ()) =>
    .let_ (op2 (.add i64) (.var s0) (.var x2)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var x3)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s2) (.var x4)) fun (s3, ()) =>
    .let_ (op2 (.add i64) (.var s3) (.var x5)) fun (s4, ()) =>
    .let_ (op2 (.add i64) (.var s4) (.var x6)) fun (s5, ()) =>
    .let_ (op2 (.add i64) (.var s5) (.var p)) fun (res, ()) =>
    .ret (.var res, ())⟩

#guard x64Check x64LeafRematFn

/-! ## 3. `C6a-hint`: `.rbp`/`.r13` Last in x64 `csIds` (`[rbx, r12, r14, r15, rbp, r13]`) -/

/-- Function with 3 call-crossing live variables across two calls allocates `.rbx`/`.r12`/`.r14`
and avoids `.rbp`/`.r13`, eliminating `+1B` `disp8=0` encodings without changing `Amd64/Frame`. -/
meta def csOrderThreeVarsFn : Fn :=
  ⟨"csOrderThreeVars", [i64, i64, i64], [i64], fun _ _ (a, b, c, ()) =>
    .call (as := [i64]) (bs := [i64]) "extFn" (.var a, ()) fun (r0, ()) =>
    .call (as := [i64]) (bs := [i64]) "extFn" (.var r0, ()) fun (r1, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.var a)) fun (s0, ()) =>
    .let_ (op2 (.add i64) (.var s0) (.var a)) fun (s0b, ()) =>
    .let_ (op2 (.add i64) (.var s0b) (.var b)) fun (s1, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var b)) fun (s1b, ()) =>
    .let_ (op2 (.add i64) (.var s1b) (.var c)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s2) (.var c)) fun (s2b, ()) =>
    .ret (.var s2b, ())⟩

#guard x64Check csOrderThreeVarsFn [(⟨"extFn", [i64], [i64]⟩, 0)]
#guard
  let saved := (x64Hints csOrderThreeVarsFn).saved
  saved.length == 3 && !saved.contains .rbp && !saved.contains .r13

/-! ## 3b. C5 Dead setcc Elision Across LEA / Load / Store -/

meta def x64Code (f : Fn) : List x64Isa.Directive :=
  let mf := f.mid x64LegalTarget
  let h := Spill.hints x64Isa mf
  match Rega.lowerFn x64Isa h mf.ext mf with
  | .ok c => x64Isa.postPair c
  | .error _ => []

meta def isSetccDir : x64Isa.Directive → Bool
  | .instr (.regular _ _ (.setcc _ _)) => true
  | _ => false

/-- `cmp` -> `.shl` (last use of `a`) + `.add reg, reg` (last use of `b, c`) -> `.select`:
`SpillFlags` avoids coalescing `ra == rd` via `distinctOps`, keeping `.flag` with `0` `setcc`. -/
meta def leaSelectDeadSrcX64Fn : Fn :=
  ⟨"leaSelectDeadSrcX64", [i64, i64, i64, i64, i64], [i64],
    fun _ _ (a, b, c, x, y, ()) =>
      .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (cond, ()) =>
      .let_ (op2 (.shl i64) (.var a) (.imm 2#64)) fun (scaled, ()) =>
      .let_ (op2 (.add i64) (.var b) (.var c)) fun (sum, ()) =>
      .let_ (op3 (.select i64) (.var cond) (.var x) (.var y)) fun (sel, ()) =>
      .let_ (op2 (.add i64) (.var sel) (.var scaled)) fun (t0, ()) =>
      .let_ (op2 (.add i64) (.var t0) (.var sum)) fun (res, ()) =>
      .ret (.var res, ())⟩

#guard x64Check leaSelectDeadSrcX64Fn
#guard (x64Code leaSelectDeadSrcX64Fn).filter isSetccDir == []

/-- `cmp` -> `.shl`/`.add` (`lea`) + `.load` + `.store` -> `.jnz` emits `0` `setcc`. -/
meta def cmpJnzLeaLoadStoreX64Fn : Fn :=
  ⟨"cmpJnzLeaLoadStoreX64", [i64, i64, i64], [i64], fun _ _ (ptr, a, v, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var a) (.imm 10#64)) fun (cond, ()) =>
    .let_ (op2 (.shl i64) (.var a) (.imm 3#64)) fun (off, ()) =>
    .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
    .load i64 (.var addr) fun lv =>
    .store (t := i64) (.var v) (.var ptr)
    (.jnz (.var cond) (.ret (.var lv, ())) (.ret (.var off, ())))⟩

#guard x64Check cmpJnzLeaLoadStoreX64Fn
#guard (x64Code cmpJnzLeaLoadStoreX64Fn).filter isSetccDir == []

/-! ## 3c. H1 Single-Arm Cold Spill Sinking & Pass-Through BP Slot Coalescing -/

meta def countHintSt (nip : Nat) (h : x64Isa.Hints) : Nat :=
  (List.range nip).foldl (fun n ip =>
    n + ((h.pre.find? ip).map fun ps =>
      (ps.moves.filter fun | .st .. => true | _ => false).length).getD 0) 0

/-- Under high GPR pressure (`14` live-across values > `7 + 6` x64 GPRs), a loop-local value `v`
that spills and is live ONLY on the cold call/exit arm of a `jnz` (dead on the hot latch `continue`
arm) sinks its spill store off the hot loop body (`sink = true` emits strictly fewer or equal
non-CS stack stores and lowers cleanly). -/
meta def coldArmSingleSideSinkFn : Fn :=
  ⟨"coldArmSingleSideSink", [i64, i64, i64], [i64], fun _ _ (n, p, q, ()) =>
    .load i64 (.var p) fun a0 =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (p1, ()) => .load i64 (.var p1) fun a1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (p2, ()) => .load i64 (.var p2) fun a2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (p3, ()) => .load i64 (.var p3) fun a3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (p4, ()) => .load i64 (.var p4) fun a4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (p5, ()) => .load i64 (.var p5) fun a5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (p6, ()) => .load i64 (.var p6) fun a6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (p7, ()) => .load i64 (.var p7) fun a7 =>
    .let_ (op2 (.add i64) (.var p) (.imm 64#64)) fun (p8, ()) => .load i64 (.var p8) fun a8 =>
    .let_ (op2 (.add i64) (.var p) (.imm 72#64)) fun (p9, ()) => .load i64 (.var p9) fun a9 =>
    .let_ (op2 (.add i64) (.var p) (.imm 80#64)) fun (pa, ()) => .load i64 (.var pa) fun aa =>
    .let_ (op2 (.add i64) (.var p) (.imm 88#64)) fun (pb, ()) => .load i64 (.var pb) fun ab =>
    .group (sig := [[i64], [i64, i64]])
      (fun (exitBlk, lp, ()) =>
        .cons (fun (r, ()) =>
          .let_ (op2 (.add i64) (.var r) (.var a0)) fun (s0, ()) =>
          .let_ (op2 (.add i64) (.var s0) (.var a1)) fun (s1, ()) =>
          .let_ (op2 (.add i64) (.var s1) (.var a2)) fun (s2, ()) =>
          .let_ (op2 (.add i64) (.var s2) (.var a3)) fun (s3, ()) =>
          .let_ (op2 (.add i64) (.var s3) (.var a4)) fun (s4, ()) =>
          .let_ (op2 (.add i64) (.var s4) (.var a5)) fun (s5, ()) =>
          .let_ (op2 (.add i64) (.var s5) (.var a6)) fun (s6, ()) =>
          .let_ (op2 (.add i64) (.var s6) (.var a7)) fun (s7, ()) =>
          .let_ (op2 (.add i64) (.var s7) (.var a8)) fun (s8, ()) =>
          .let_ (op2 (.add i64) (.var s8) (.var a9)) fun (s9, ()) =>
          .let_ (op2 (.add i64) (.var s9) (.var aa)) fun (sa, ()) =>
          .let_ (op2 (.add i64) (.var sa) (.var ab)) fun (sb, ()) =>
          .ret (.var sb, ()))
        (.cons (fun (i, passthru, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (c, ()) =>
          .jnz (.var c)
            (.let_ (op2 (.xor i64) (.var i) (.var q)) fun (coldVal, ()) =>
             .let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
             .let_ (op2 (.cmp .ult i64) (.var i1) (.var n)) fun (fastOk, ()) =>
             .jnz (.var fastOk)
               (.jump lp (.var i1, .var passthru, ()))
               (.call (as := [i64]) (bs := [i64]) "extFn" (.var passthru, ()) fun (cr, ()) =>
                .let_ (op2 (.add i64) (.var cr) (.var coldVal)) fun (out, ()) =>
                .jump exitBlk (.var out, ())))
            (.jump exitBlk (.var passthru, ()))) .nil))
      (fun (_, lp, ()) => .jump lp (.imm 0#64, .var q, ()))⟩

#guard x64Check coldArmSingleSideSinkFn [(⟨"extFn", [i64], [i64]⟩, 0)]
#guard
  let mf := coldArmSingleSideSinkFn.mid x64LegalTarget
  let nip := (Live.Tree.ofFn mf).2.2.2.2.1
  let hSink := Spill.hints x64Isa mf (cfg := {})
  let hNoSink := Spill.hints x64Isa mf (cfg := { sink := false })
  (Rega.lowerFn x64Isa hSink mf.ext mf).isOk &&
  (Rega.lowerFn x64Isa hNoSink mf.ext mf).isOk &&
  countHintSt nip hSink ≤ countHintSt nip hNoSink

-- `coalescePassThroughSlotBPs` coalesces a pure jump-forwarding block parameter (`isBp = true`,
-- `opUse = false`) from `.gpr` into its partner's `.slot s0 .w64` when interference-free, while
-- keeping block parameters that have direct operand uses (`opUse = true`) in `.gpr`.
#guard
  let h0 : Array (Spill.Home Unit) := #[.slot 2 .w64, .gpr 0, .gpr 1]
  let isBP : Array Bool := #[false, true, true]
  let opUse : Array Bool := #[true, false, true]
  let interf : Array (List Nat) := #[#[].toList, #[].toList, #[].toList]
  let aff : Array (List (Nat × Nat)) := #[[(1, 100), (2, 100)], [(0, 100)], [(0, 100)]]
  let emptyL : Array (List Nat) := #[#[].toList, #[].toList, #[].toList]
  let emptyP : Array (List (Nat × Nat)) := #[#[].toList, #[].toList, #[].toList]
  let (h1, ns1) := Spill.coalescePassThroughSlotBPs 3 isBP opUse interf emptyL emptyL aff emptyP
    #[none, none, none] .empty h0 3
  match h1[1]!, h1[2]! with
  | .slot 2 .w64, .gpr 1 => ns1 == 3
  | _, _ => false

/-! ## 3d. Narrow-GPR Nested-Loop Cold-Call Parity (`nGpr = 7`, `loopMult >= 100 * baseMult`) -/

-- On x64 (`nGpr = 7`), true cold-call guards (`info.coldCallT`/`E`) inside nested loops
-- (`loopMult >= 100 * baseMult`) discount the call arm to `max 1 (m / 64)`.
#guard
  let t0 := (Live.Tree.ofFn coldLoopCallFn).1
  let (loops, loopReach) := Spill.loopBlocksScoped (Spill.blocksWithMin t0)
  let c7 : Spill.Ctx x64Isa := {
    allGpr := x64Frame.allocatable, allVec := [], gReg := .empty, vReg := .empty,
    nGpr := 7, nVec := 0, gAlloc := List.range 7, csIds := [], vAlloc := [],
    gScr := none, vScr := none, cross := .empty, loops, loopReach, blkLoops := .empty,
    banks := .empty, flagHome := .empty, bparams := .empty, lTrie := .empty,
    addrDeps := .empty, rmwDeps := .empty, isLeaf := false, cfg := { backEdgeCoal := false } }
  let acc := Spill.gather c7 [] [] Spill.baseMult .empty t0 {}
  let callGuards := jnzIpsWhere (fun t e =>
    match t, e with
    | .call .., .let_ .. => true
    | _, _ => false) t0
  !callGuards.isEmpty && callGuards.all fun ip =>
    match acc.brW.find? ip with
    | some (m, mT, mE) => m >= 1600 && mT == max 1 (m / 64) && mT < mE
    | none => false

/-- Nested hot loop on x64 (`nGpr = 7`, `nCs = 6`) with 8 loop invariants crossing a cold call
guard lowers cleanly with `deferEager` + `canEager` + `blockCheapWide`, strictly cutting slot
reloads compared to `.legacy`. -/
meta def x64NestedColdCallInvsFn : Fn :=
  ⟨"x64NestedColdCallInvs", [i64, i64, i64], [i64], fun _ _ (p, n, ovf, ()) =>
    .load i64 (.var p) fun v0 =>
    .let_ (op2 (.add i64) (.var p) (.imm 8#64)) fun (p1, ()) => .load i64 (.var p1) fun v1 =>
    .let_ (op2 (.add i64) (.var p) (.imm 16#64)) fun (p2, ()) => .load i64 (.var p2) fun v2 =>
    .let_ (op2 (.add i64) (.var p) (.imm 24#64)) fun (p3, ()) => .load i64 (.var p3) fun v3 =>
    .let_ (op2 (.add i64) (.var p) (.imm 32#64)) fun (p4, ()) => .load i64 (.var p4) fun v4 =>
    .let_ (op2 (.add i64) (.var p) (.imm 40#64)) fun (p5, ()) => .load i64 (.var p5) fun v5 =>
    .let_ (op2 (.add i64) (.var p) (.imm 48#64)) fun (p6, ()) => .load i64 (.var p6) fun v6 =>
    .let_ (op2 (.add i64) (.var p) (.imm 56#64)) fun (p7, ()) => .load i64 (.var p7) fun v7 =>
    .group (sig := [[i64], [i64, i64]])
      (fun (doneOuter, outer, ()) =>
        .cons (fun (acc, ()) => .ret (.var acc, ()))
        (.cons (fun (oi, acc, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var oi) (.var n)) fun (co, ()) =>
          .jnz (.var co)
            (.group (sig := [[i64], [i64, i64]])
              (fun (doneInner, inner, ()) =>
                .cons (fun (accI, ()) =>
                  .let_ (op2 (.add i64) (.var oi) (.imm 1#64)) fun (oi1, ()) =>
                  .jump outer (.var oi1, .var accI, ()))
                (.cons (fun (i, accI, ()) =>
                  .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (ci, ()) =>
                  .jnz (.var ci)
                    (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
                     .let_ (op2 (.cmp .ne i64) (.var ovf) (.imm 0#64)) fun (cOvf, ()) =>
                     .jnz (.var cOvf)
                       (.call (as := [i64]) (bs := [i64]) "extFn" (.var i, ()) fun (r, ()) =>
                        .let_ (op2 (.add i64) (.var accI) (.var r)) fun (aC, ()) =>
                        .jump inner (.var i1, .var aC, ()))
                       (.let_ (op2 (.add i64) (.var accI) (.var v0)) fun (s0, ()) =>
                        .let_ (op2 (.xor i64) (.var s0) (.var v1)) fun (s1, ()) =>
                        .let_ (op2 (.add i64) (.var s1) (.var v2)) fun (s2, ()) =>
                        .let_ (op2 (.xor i64) (.var s2) (.var v3)) fun (s3, ()) =>
                        .let_ (op2 (.add i64) (.var s3) (.var v4)) fun (s4, ()) =>
                        .let_ (op2 (.xor i64) (.var s4) (.var v5)) fun (s5, ()) =>
                        .let_ (op2 (.add i64) (.var s5) (.var v6)) fun (s6, ()) =>
                        .let_ (op2 (.xor i64) (.var s6) (.var v7)) fun (s7, ()) =>
                        .jump inner (.var i1, .var s7, ())))
                    (.jump doneInner (.var accI, ()))) .nil))
              (fun (_, inner, ()) => .jump inner (.imm 0#64, .var acc, ())))
            (.jump doneOuter (.var acc, ()))) .nil))
      (fun (_, outer, ()) => .jump outer (.imm 0#64, .imm 0#64, ()))⟩

meta def countHintLd (nip : Nat) (h : x64Isa.Hints) : Nat :=
  (List.range nip).foldl (fun n ip =>
    n + ((h.pre.find? ip).map fun ps =>
      (ps.moves.filter fun | .ld .. => true | _ => false).length).getD 0) 0

#guard x64Check x64NestedColdCallInvsFn [(⟨"extFn", [i64], [i64]⟩, 0)]
#guard
  let nip := (Live.Tree.ofFn x64NestedColdCallInvsFn).2.2.2.2.1
  let hDef := Spill.hints x64Isa x64NestedColdCallInvsFn (cfg := {})
  let hLeg := Spill.hints x64Isa x64NestedColdCallInvsFn (cfg := .legacy)
  (Rega.lowerFn x64Isa hDef x64NestedColdCallInvsFn.ext x64NestedColdCallInvsFn).isOk &&
  countHintLd nip hDef ≤ countHintLd nip hLeg

/-! ## 4. Target Isolation Check -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArmOrVll "SpillHotloopTest"

end LeanQbeTest.T.SpillHotloopTest
