module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Driver
import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Spill
import LeanQbe.T.SpillW62
import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Spill
meta import LeanQbe.T.SpillW62
meta import LeanQbe.T.Examples.Arisca.Src.Driver
meta import LeanQbe.T.Examples.Kissat.Src.Transitive
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unreachable-Block `SpillW62.computeBlockInZ32` Regression Tests (`SpillUnreachZextTest`)

Regression tests for the `SpillW62.computeBlockInZ32` fix (removing the `!hasIn[i]!` clamp to
`false` on zero-predecessor unreachable blocks):
1. `unreachSibFn`: zero-predecessor unreachable block using an elided `zext 32 64` SIB
   `load`/`store` retains `liveZ = true` and lowers cleanly without `load: dst/addr`.
2. `unreachPoisonLoopSpillFn`: unreachable zero-predecessor block jumping into a spilled hot
   loop using an elided `zext 32 64` SIB `store` does NOT poison the loop's `Entry.liveZ`
   (keeps `.slot _ .w64` `liveZ = true`, avoiding `store: op/addr`).
3. `nonCanonSextFn`: negative guard confirming reachable `sext 16 32` predecessors still clamp
   downstream `liveZ = false`.
4. Real C0 end-to-end checks on `x64Isa`: `kissat_transitive_reduce_literal` and `ar_ttsim`
   under default, `no-if-opt`, `no-cond-thread`, and `no-tail-dup`.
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

/-! ## 4. End-to-End Kissat / Arisca `x64Isa` `--opt-flags` Regressions -/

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

/-! ## 5. Axiom & Target-Isolation Audits (`<= std3`, `0` Arm64/Vll) -/

#assert_std3 LeanQbe.T.Amd64.x64Target
#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.compile_soundWithCfg
#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArmOrVll "SpillUnreachZextTest"

end LeanQbeTest.T.SpillUnreachZextTest
