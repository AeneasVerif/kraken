module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Driver
import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbe.T.SpillW62
import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Examples.Kissat.Src.Parse
import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Spill
meta import LeanQbe.T.SpillW62
meta import LeanQbe.T.Examples.Arisca.Src.Driver
meta import LeanQbe.T.Examples.Kissat.Src.Congruence
meta import LeanQbe.T.Examples.Kissat.Src.Parse
meta import LeanQbe.T.Examples.Kissat.Src.Transitive
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unreachable-Block `Spill` Regression Tests (`SpillUnreachZextTest`)

Regression tests for unreachable-block edge cases in `SpillW62`, `SpillFast`, and `Spill`:
1. `unreachSibFn`: zero-predecessor unreachable block using an elided `zext 32 64` SIB
   `load`/`store` retains `liveZ = true` and lowers cleanly without `load: dst/addr`.
2. `unreachPoisonLoopSpillFn`: unreachable zero-predecessor block jumping into a spilled hot
   loop using an elided `zext 32 64` SIB `store` does NOT poison the loop's `Entry.liveZ`
   (keeps `.slot _ .w64` `liveZ = true`, avoiding `store: op/addr`).
3. `nonCanonSextFn`: negative guard confirming reachable `sext 16 32` predecessors still clamp
   downstream `liveZ = false`.
4. `unreachForceEvFn`: `SpillFast.pickEvInFast` preserves `forceEv` on empty-arrival
   unreachable blocks (`es.isEmpty`) so arm-evicted backup-slot variables stay evicted inside
   unreachable arms rather than exceeding GPR capacity or colliding.
5. `unreachOuterParamFn` & `unreachOuterLetFn`: `Spill.gatherAtFastB` / `gatherAtFastGo` keep
   enclosing block parameters and local defs whose only live uses lie inside unreachable inner
   blocks in `defInterf` (and `unreachLiveVars`) so `homeArr != .none` and `Entry.live` includes
   them cleanly.
6. Real C0 end-to-end checks on `x64Isa`: `kissat_transitive_reduce_literal`,
   `kissat_parse_dimacs_body_impl`, `kissat_congruence_eval_gate`, and `ar_ttsim` under
   default, `no-if-opt`, `no-cond-thread`, and `no-tail-dup`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SpillUnreachZextTest

open LeanQbe.T LeanQbe.T.Amd64

private meta def x64NoZOnlyIsa : Isa :=
  { x64Isa with addrZextGprZOnly := false }

private meta def entryVarZ? (h : x64Isa.Hints) (lbl varId : Nat) :
    Option (x64Isa.Loc × Bool) :=
  (h.entry.find? lbl).bind fun en =>
    (en.live.zip en.liveZ).findSome? fun ((sa, loc), z) =>
      if sa == .var varId then some (loc, z) else none

private meta def entryHasVar (h : x64Isa.Hints) (lbl varId : Nat) : Bool :=
  match h.entry.find? lbl with
  | some en => en.live.any fun (sa, _) => sa == .var varId
  | none => false

private meta def entryVarLocs (h : x64Isa.Hints) (lbl varId : Nat) : List x64Isa.Loc :=
  match h.entry.find? lbl with
  | some en => en.live.filterMap fun (sa, loc) => if sa == .var varId then some loc else none
  | none => []

private meta def entryLiveGprCount (h : x64Isa.Hints) (lbl : Nat) : Nat :=
  match h.entry.find? lbl with
  | some en =>
    (en.live.filter fun
      | (_, .gpr _) => true
      | _ => false).length
  | none => 0

private meta def checkRawAndFlat (I : Isa) (lt : LegalTarget) (fn : Fn) : Bool :=
  let h := Spill.hints I fn
  (Rega.lowerFn I h fn.ext fn).isOk &&
    (Driver.compileFnFlatWith OptConfig.o3 I lt fn).isOk

private meta def checkFnOptFlag (I : Isa) (lt : LegalTarget)
    (fns : List Fn) (name optSpec : String) : Bool :=
  match fns.find? (·.name == name), Driver.parseOptFlags {} optSpec with
  | some fn, .ok cfg => (Driver.compileFnFlatWith cfg I lt fn).isOk
  | _, _ => false

/-! ## 1. Unreachable Zero-Pred Block with Elided `zext 32 64` SIB Load/Store -/

meta def unreachSibFn : Fn :=
  ⟨"unreach_sib", [i64, i64, i64], [i32], fun _ _ (base, ptrIdx, outPtr, ()) =>
    .load i32 (.var ptrIdx) fun idx =>
    .group (sig := [[], []])
      (fun (_, _reachBlk, ()) =>
        .cons (fun () =>
          .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
          .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (off, ()) =>
          .let_ (op2 (.add i64) (.var base) (.var off)) fun (addr, ()) =>
          .load i32 (.var addr) fun v =>
          .store (t := i32) (.var v) (.var outPtr)
          (.ret (.var v, ())))
        (.cons (fun () =>
          .ret (.var idx, ())) .nil))
      (fun (_, reachBlk, ()) =>
        .jump reachBlk ())⟩

#guard checkRawAndFlat x64Isa x64LegalTarget unreachSibFn
#guard
  let (t0, fnPs, _, _, _, tys) := Live.Tree.ofFn unreachSibFn
  let lTrie := Live.liveLabels t0.blocks .empty .empty
  let (inZ, _) := Spill.computeBlockInZ32 x64NoZOnlyIsa x64Frame.allocatable.head? tys fnPs
    .empty .empty .empty lTrie t0 t0.blocks
  (inZ.getD 0 .empty).getD 3 false && (inZ.getD 1 .empty).getD 3 false
#guard
  let h := Spill.hints x64Isa unreachSibFn
  match entryVarZ? h 0 3 with
  | some (_, z) => z
  | none => false

/-! ## 2. Unreachable -> Reachable Spilled Loop Poison Regression -/

meta def unreachPoisonLoopSpillFn : Fn :=
  ⟨"unreach_poison_loop_spill", [i64, i64, i64, i64], [i64],
    fun _ _ (base, ptrIdx, n, pExtra, ()) =>
    .load i32 (.var ptrIdx) fun idx =>
    .load i64 (.var pExtra) fun x0 =>
    .let_ (op2 (.add i64) (.var x0) (.imm 1#64)) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 2#64)) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 3#64)) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 4#64)) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 5#64)) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 6#64)) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 7#64)) fun (x7, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 8#64)) fun (x8, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 9#64)) fun (x9, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 10#64)) fun (x10, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 11#64)) fun (x11, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 12#64)) fun (x12, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 13#64)) fun (x13, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm 14#64)) fun (x14, ()) =>
    .group (sig := [[], [i64, i64], [i64]])
      (fun (_, loopBlk, exitBlk, ()) =>
        .cons (fun () => .jump loopBlk (.imm 0#64, .imm 0#64, ()))
        (.cons (fun (i, acc, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (c, ()) =>
          .jnz (.var c)
            (.let_ (op2 (.add i64) (.var acc) (.var x0)) fun (s0, ()) =>
             .let_ (op2 (.add i64) (.var s0) (.var x1)) fun (s1, ()) =>
             .let_ (op2 (.add i64) (.var s1) (.var x2)) fun (s2, ()) =>
             .let_ (op2 (.add i64) (.var s2) (.var x3)) fun (s3, ()) =>
             .let_ (op2 (.add i64) (.var s3) (.var x4)) fun (s4, ()) =>
             .let_ (op2 (.add i64) (.var s4) (.var x5)) fun (s5, ()) =>
             .let_ (op2 (.add i64) (.var s5) (.var x6)) fun (s6, ()) =>
             .let_ (op2 (.add i64) (.var s6) (.var x7)) fun (s7, ()) =>
             .let_ (op2 (.add i64) (.var s7) (.var x8)) fun (s8, ()) =>
             .let_ (op2 (.add i64) (.var s8) (.var x9)) fun (s9, ()) =>
             .let_ (op2 (.add i64) (.var s9) (.var x10)) fun (s10, ()) =>
             .let_ (op2 (.add i64) (.var s10) (.var x11)) fun (s11, ()) =>
             .let_ (op2 (.add i64) (.var s11) (.var x12)) fun (s12, ()) =>
             .let_ (op2 (.add i64) (.var s12) (.var x13)) fun (s13, ()) =>
             .let_ (op2 (.add i64) (.var s13) (.var x14)) fun (s14, ()) =>
             .let_ (op2 (.xor i64) (.var s14) (.var x0)) fun (t0, ()) =>
             .let_ (op2 (.xor i64) (.var t0) (.var x1)) fun (t1, ()) =>
             .let_ (op2 (.xor i64) (.var t1) (.var x2)) fun (t2, ()) =>
             .let_ (op2 (.xor i64) (.var t2) (.var x3)) fun (t3, ()) =>
             .let_ (op2 (.xor i64) (.var t3) (.var x4)) fun (t4, ()) =>
             .let_ (op2 (.xor i64) (.var t4) (.var x5)) fun (t5, ()) =>
             .let_ (op2 (.xor i64) (.var t5) (.var x6)) fun (t6, ()) =>
             .let_ (op2 (.xor i64) (.var t6) (.var x7)) fun (t7, ()) =>
             .let_ (op2 (.xor i64) (.var t7) (.var x8)) fun (t8, ()) =>
             .let_ (op2 (.xor i64) (.var t8) (.var x9)) fun (t9, ()) =>
             .let_ (op2 (.xor i64) (.var t9) (.var x10)) fun (t10, ()) =>
             .let_ (op2 (.xor i64) (.var t10) (.var x11)) fun (t11, ()) =>
             .let_ (op2 (.xor i64) (.var t11) (.var x12)) fun (t12, ()) =>
             .let_ (op2 (.xor i64) (.var t12) (.var x13)) fun (t13, ()) =>
             .let_ (op2 (.xor i64) (.var t13) (.var x14)) fun (t14, ()) =>
             .let_ (op2 (.cmp .eq i64) (.var t14) (.imm 99#64)) fun (coldC, ()) =>
             .jnz (.var coldC)
               (.let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
                .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (off, ()) =>
                .let_ (op2 (.add i64) (.var base) (.var off)) fun (addr, ()) =>
                .let_ (op1 (.trunc 64 32) (.var t14)) fun (v32, ()) =>
                .store (t := i32) (.var v32) (.var addr)
                (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
                 .jump loopBlk (.var i1, .var t14, ())))
               (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i1, ()) =>
                .jump loopBlk (.var i1, .var t14, ())))
            (.jump exitBlk (.var acc, ())))
        (.cons (fun (res, ()) =>
          .let_ (op2 (.add i64) (.var res) (.var x0)) fun (s0, ()) =>
          .let_ (op2 (.add i64) (.var s0) (.var x1)) fun (s1, ()) =>
          .let_ (op2 (.add i64) (.var s1) (.var x2)) fun (s2, ()) =>
          .let_ (op2 (.add i64) (.var s2) (.var x3)) fun (s3, ()) =>
          .let_ (op2 (.add i64) (.var s3) (.var x4)) fun (s4, ()) =>
          .let_ (op2 (.add i64) (.var s4) (.var x5)) fun (s5, ()) =>
          .let_ (op2 (.add i64) (.var s5) (.var x6)) fun (s6, ()) =>
          .let_ (op2 (.add i64) (.var s6) (.var x7)) fun (s7, ()) =>
          .let_ (op2 (.add i64) (.var s7) (.var x8)) fun (s8, ()) =>
          .let_ (op2 (.add i64) (.var s8) (.var x9)) fun (s9, ()) =>
          .let_ (op2 (.add i64) (.var s9) (.var x10)) fun (s10, ()) =>
          .let_ (op2 (.add i64) (.var s10) (.var x11)) fun (s11, ()) =>
          .let_ (op2 (.add i64) (.var s11) (.var x12)) fun (s12, ()) =>
          .let_ (op2 (.add i64) (.var s12) (.var x13)) fun (s13, ()) =>
          .let_ (op2 (.add i64) (.var s13) (.var x14)) fun (s14, ()) =>
          .ret (.var s14, ())) .nil)))
      (fun (_, loopBlk, _, ()) =>
        .jump loopBlk (.imm 0#64, .imm 0#64, ()))⟩

#guard checkRawAndFlat x64Isa x64LegalTarget unreachPoisonLoopSpillFn
#guard
  let (t0, fnPs, _, _, _, tys) := Live.Tree.ofFn unreachPoisonLoopSpillFn
  let lTrie := Live.liveLabels t0.blocks .empty .empty
  let (inZ, _) := Spill.computeBlockInZ32 x64NoZOnlyIsa x64Frame.allocatable.head? tys fnPs
    .empty .empty .empty lTrie t0 t0.blocks
  (inZ.getD 0 .empty).getD 4 false && (inZ.getD 1 .empty).getD 4 false
#guard
  let h := Spill.hints x64Isa unreachPoisonLoopSpillFn
  match entryVarZ? h 1 4 with
  | some (.slot _ .w64, true) => true
  | _ => false

/-! ## 3. Negative Guard: Non-Canonical `sext 16 32` Still Clamps Reachable Successor -/

meta def nonCanonSextFn : Fn :=
  ⟨"non_canon_sext", [i64, i16], [i32], fun _ _ (base, s16, ()) =>
    .let_ (op1 (.sext 16 32) (.var s16)) fun (idx, ()) =>
    .group (sig := [[], []])
      (fun (_, reachBlk, ()) =>
        .cons (fun () => .jump reachBlk ())
        (.cons (fun () =>
          .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
          .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (off, ()) =>
          .let_ (op2 (.add i64) (.var base) (.var off)) fun (addr, ()) =>
          .load i32 (.var addr) fun v =>
          .ret (.var v, ())) .nil))
      (fun (_, reachBlk, ()) => .jump reachBlk ())⟩

#guard checkRawAndFlat x64Isa x64LegalTarget nonCanonSextFn
#guard
  let h := Spill.hints x64Isa nonCanonSextFn
  match entryVarZ? h 1 2 with
  | some (_, false) => true
  | _ => false

/-! ## 4. Unreachable Empty-Arrival Block `forceEv` Retention (`SpillFast.pickEvInFast`) -/

meta def unreachForceEvFn : Fn :=
  ⟨"unreach_force_ev", [i64, i64, i64, i64], [i64],
    fun _ _ (p0, p1, p2, p3, ()) =>
    .load i64 (.var p0) fun x0 =>
    .load i64 (.var p1) fun x1 =>
    .load i64 (.var p2) fun x2 =>
    .load i64 (.var p3) fun x3 =>
    .let_ (op2 (.add i64) (.var p0) (.imm 8#64)) fun (p4, ()) =>
    .load i64 (.var p4) fun x4 =>
    .let_ (op2 (.add i64) (.var p1) (.imm 8#64)) fun (p5, ()) =>
    .load i64 (.var p5) fun x5 =>
    .let_ (op2 (.add i64) (.var p2) (.imm 8#64)) fun (p6, ()) =>
    .load i64 (.var p6) fun x6 =>
    .let_ (op2 (.add i64) (.var p3) (.imm 8#64)) fun (p7, ()) =>
    .load i64 (.var p7) fun x7 =>
    .let_ (op2 (.add i64) (.var p0) (.imm 16#64)) fun (p8, ()) =>
    .load i64 (.var p8) fun x8 =>
    .let_ (op2 (.add i64) (.var p1) (.imm 16#64)) fun (p9, ()) =>
    .load i64 (.var p9) fun x9 =>
    .let_ (op2 (.add i64) (.var p2) (.imm 16#64)) fun (p10, ()) =>
    .load i64 (.var p10) fun x10 =>
    .let_ (op2 (.add i64) (.var p3) (.imm 16#64)) fun (p11, ()) =>
    .load i64 (.var p11) fun x11 =>
    .call (as := [i64]) (bs := [i64]) "extFn" (.var p0, ()) fun (c0, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var c0) (.imm 0#64)) fun (cond, ()) =>
    .group (sig := [[i64]])
      (fun (joinBlk, ()) =>
        .cons (fun (jv, ()) =>
          .let_ (op2 (.add i64) (.var jv) (.var x0)) fun (s0, ()) =>
          .let_ (op2 (.add i64) (.var s0) (.var x0)) fun (s0b, ()) =>
          .let_ (op2 (.add i64) (.var s0b) (.var x0)) fun (s0c, ()) =>
          .let_ (op2 (.add i64) (.var s0c) (.var x1)) fun (s1, ()) =>
          .let_ (op2 (.add i64) (.var s1) (.var x2)) fun (s2, ()) =>
          .let_ (op2 (.add i64) (.var s2) (.var x3)) fun (s3, ()) =>
          .let_ (op2 (.add i64) (.var s3) (.var x4)) fun (s4, ()) =>
          .let_ (op2 (.add i64) (.var s4) (.var x5)) fun (s5, ()) =>
          .let_ (op2 (.add i64) (.var s5) (.var x6)) fun (s6, ()) =>
          .let_ (op2 (.add i64) (.var s6) (.var x7)) fun (s7, ()) =>
          .let_ (op2 (.add i64) (.var s7) (.var x8)) fun (s8, ()) =>
          .let_ (op2 (.add i64) (.var s8) (.var x9)) fun (s9, ()) =>
          .let_ (op2 (.add i64) (.var s9) (.var x10)) fun (s10, ()) =>
          .let_ (op2 (.add i64) (.var s10) (.var x11)) fun (s11, ()) =>
          .ret (.var s11, ())) .nil)
      (fun (joinBlk, ()) =>
        .jnz (.var cond)
          (.let_ (op2 (.add i64) (.var c0) (.imm 1#64)) fun (y0, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 2#64)) fun (y1, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 3#64)) fun (y2, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 4#64)) fun (y3, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 5#64)) fun (y4, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 6#64)) fun (y5, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 7#64)) fun (y6, ()) =>
           .let_ (op2 (.add i64) (.var c0) (.imm 8#64)) fun (y7, ()) =>
           .group (sig := [[]])
             (fun (_, ()) =>
               .cons (fun () =>
                 .let_ (op2 (.add i64) (.var y0) (.var y1)) fun (u0, ()) =>
                 .let_ (op2 (.add i64) (.var u0) (.var y2)) fun (u1, ()) =>
                 .let_ (op2 (.add i64) (.var u1) (.var y3)) fun (u2, ()) =>
                 .let_ (op2 (.add i64) (.var u2) (.var y4)) fun (u3, ()) =>
                 .let_ (op2 (.add i64) (.var u3) (.var y5)) fun (u4, ()) =>
                 .let_ (op2 (.add i64) (.var u4) (.var y6)) fun (u5, ()) =>
                 .let_ (op2 (.add i64) (.var u5) (.var y7)) fun (u6, ()) =>
                 .jump joinBlk (.var u6, ())) .nil)
             (fun (_, ()) =>
               .let_ (op2 (.add i64) (.var y0) (.var y1)) fun (v0, ()) =>
               .let_ (op2 (.add i64) (.var v0) (.var y2)) fun (v1, ()) =>
               .let_ (op2 (.add i64) (.var v1) (.var y3)) fun (v2, ()) =>
               .let_ (op2 (.add i64) (.var v2) (.var y4)) fun (v3, ()) =>
               .let_ (op2 (.add i64) (.var v3) (.var y5)) fun (v4, ()) =>
               .let_ (op2 (.add i64) (.var v4) (.var y6)) fun (v5, ()) =>
               .let_ (op2 (.add i64) (.var v5) (.var y7)) fun (v6, ()) =>
               .jump joinBlk (.var v6, ())))
          (.jump joinBlk (.var c0, ())))⟩

#guard checkRawAndFlat x64Isa x64LegalTarget unreachForceEvFn
#guard
  let h := Spill.hints x64Isa unreachForceEvFn
  let hasSlotOnly : Bool := match entryVarLocs h 2 17 with
    | [.slot _ .w64] => true
    | _ => false
  entryLiveGprCount h 2 ≤ 13 && hasSlotOnly && (entryVarLocs h 0 17).length == 2

/-! ## 5. Enclosing Block Params & Defs Live Only in Unreachable Inner Blocks -/

meta def unreachOuterParamFn : Fn :=
  ⟨"unreach_outer_param", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .group (sig := [[i64, i64], []])
      (fun (outerBlk, _entryBlk, ()) =>
        .cons (fun (pDead, pLive, ()) =>
          .let_ (op2 (.add i64) (.var pLive) (.imm 5#64)) fun (xLive, ()) =>
          .group (sig := [[]])
            (fun (_, ()) =>
              .cons (fun () =>
                .let_ (op2 (.add i64) (.var pDead) (.var xLive)) fun (r, ()) =>
                .ret (.var r, ())) .nil)
            (fun (_, ()) =>
              .let_ (op2 (.add i64) (.var xLive) (.imm 2#64)) fun (res, ()) =>
              .ret (.var res, ())))
        (.cons (fun () =>
          .jump outerBlk (.var a, .var b, ())) .nil))
      (fun (_, entryBlk, ()) => .jump entryBlk ())⟩

#guard checkRawAndFlat x64Isa x64LegalTarget unreachOuterParamFn
#guard
  let h := Spill.hints x64Isa unreachOuterParamFn
  entryHasVar h 2 2 && entryHasVar h 2 4

meta def unreachOuterLetFn : Fn :=
  ⟨"unreach_outer_let", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 7#64)) fun (xDead, ()) =>
    .let_ (op2 (.add i64) (.var b) (.imm 3#64)) fun (xLive, ()) =>
    .group (sig := [[]])
      (fun (_, ()) =>
        .cons (fun () =>
          .let_ (op2 (.add i64) (.var xDead) (.var xLive)) fun (r, ()) =>
          .ret (.var r, ())) .nil)
      (fun (_, ()) =>
        .let_ (op2 (.add i64) (.var xLive) (.imm 1#64)) fun (res, ()) =>
        .ret (.var res, ()))⟩

#guard checkRawAndFlat x64Isa x64LegalTarget unreachOuterLetFn
#guard
  let h := Spill.hints x64Isa unreachOuterLetFn
  entryHasVar h 0 2 && entryHasVar h 0 3

/-! ## 6. End-to-End Kissat / Arisca `x64Isa` `--opt-flags` Regressions -/

#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Transitive.fns
    "kissat_transitive_reduce_literal" ""
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Transitive.fns
    "kissat_transitive_reduce_literal" "no-if-opt"
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Transitive.fns
    "kissat_transitive_reduce_literal" "no-cond-thread"
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Transitive.fns
    "kissat_transitive_reduce_literal" "no-tail-dup"

#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Parse.fns
    "kissat_parse_dimacs_body_impl" ""
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Parse.fns
    "kissat_parse_dimacs_body_impl" "no-if-opt"
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Parse.fns
    "kissat_parse_dimacs_body_impl" "no-cond-thread"
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Parse.fns
    "kissat_parse_dimacs_body_impl" "no-tail-dup"

#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Congruence.fns
    "kissat_congruence_eval_gate" ""
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Kissat.Src.Congruence.fns
    "kissat_congruence_eval_gate" "no-tail-dup"

#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Arisca.Src.Driver.fns
    "ar_ttsim" ""
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Arisca.Src.Driver.fns
    "ar_ttsim" "no-if-opt"
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Arisca.Src.Driver.fns
    "ar_ttsim" "no-cond-thread"
#guard
  checkFnOptFlag x64Isa x64LegalTarget LeanQbe.T.Examples.Arisca.Src.Driver.fns
    "ar_ttsim" "no-tail-dup"

/-! ## 7. Axiom & Target-Isolation Audits (`<= std3`, `0` Arm64/Vll) -/

#assert_std3 LeanQbe.T.Amd64.x64Target
#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.compile_soundWithCfg
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArmOrVll "SpillUnreachZextTest"

end LeanQbeTest.T.SpillUnreachZextTest
