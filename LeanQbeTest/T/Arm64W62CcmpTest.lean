module

import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.IselCcmpLemmas
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.Driver
import LeanQbeTest.T.KissatSrcCorpusCommon
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.IselCcmpLemmas
meta import LeanQbe.T.RegaLemmas4
meta import LeanQbe.T.RegaFlatLemmas
meta import LeanQbe.T.MainLemmas
meta import LeanQbe.T.Driver
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit
meta import Kraken.AArch64.Print

/-!
# Arm64 Wave 6.2-B (`OPT-8`: `CCMP`/`CCMN` + `CSNEG`) Activation Tests

End-to-end `Live` -> `Spill` -> `Rega` -> `Arm64.Isel` activation `#guard`s for the verified
Arm64 Wave 6.2-B bundle (`OPT-8` conditional compare `CCMP`/`CCMN` and conditional negation
`CSNEG`), checked against the same compiler with the `OPT-8` `GprIsa` hooks switched off
(`armIsaNoOpt8`):

* **`CCMP_imm` / `CCMP_reg` / `CCMN_imm`**: flag-chained multi-branch compare lowering (`||` and
  `&&` short-circuit patterns) without intermediate branches or `cset`.
* **`CSNEG`**: conditional negation for `select c x (-x)` / `select c (-x) x` at 32-bit and
  64-bit widths (both flag-condition and GPR-bool inputs).
* Real `Kissat.Src` hot functions emit strictly fewer instructions with `OPT-8` on, and `#print
  axioms` confirms `std3`-only soundness.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.Arm64W62CcmpTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

/-! ## 1. Compilation & Inspection Helpers -/

/-- `armIsa` with Wave 6.2-B `OPT-8` (`ccmp?`, `selectNeg?`) switched off. -/
meta def armIsaNoOpt8 : Isa :=
  { armIsa with
    gpr :=
      { armGpr with
        ccmp? := none
        selectNeg? := none } }

meta def regaCodeWith (isa : Isa) (fs : List Fn) : List isa.Directive :=
  fs.flatMap fun f =>
    match Rega.lowerFn isa (Spill.hints isa f) f.ext f with
    | .ok ds => ds
    | .error _ => []

meta def regaCode (fs : List Fn) : List Directive :=
  regaCodeWith armIsa fs

meta def armCodeOff (fs : List Fn) : List Directive :=
  regaCodeWith armIsaNoOpt8 fs

meta def isCcmpRegDir : Directive → Bool
  | .instr { operation := .CCMP_reg .., .. } => true
  | _ => false

meta def isCcmpImmDir : Directive → Bool
  | .instr { operation := .CCMP_imm .., .. } => true
  | _ => false

meta def isCcmnImmDir : Directive → Bool
  | .instr { operation := .CCMN_imm .., .. } => true
  | _ => false

meta def isCcmpOrCcmnDir (d : Directive) : Bool :=
  isCcmpRegDir d || isCcmpImmDir d || isCcmnImmDir d

meta def isCsnegDir : Directive → Bool
  | .instr { operation := .CSNEG .., .. } => true
  | _ => false

/-! ## 2. `CCMP` / `CCMN` Conditional Compare Chains -/

/-- 3-way short-circuit `||`: `a == 5 || b < c || d == -1` emits `CCMP_reg` + `CCMN_imm`. -/
def ccmpOr3WayFn : Fn :=
  let neg1 : BitVec 64 := BitVec.ofInt 64 (-1)
  ⟨"ccmp_or3", [i64, i64, i64, i64], [i64], fun _ _ (a, b, c, d, ()) =>
    .group (sig := [[]])
      (fun (_, ()) => .cons (ts := []) (fun () =>
        .ret (.imm (10 : BitVec 64), ())) .nil)
      (fun (lblTrue, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var a) (.imm 5)) fun (c1, ()) =>
        .jnz (.var c1)
          (.jump lblTrue ())
          (.let_ (op2 (.cmp .ult i64) (.var b) (.var c)) fun (c2, ()) =>
           .jnz (.var c2)
             (.jump lblTrue ())
             (.let_ (op2 (.cmp .eq i64) (.var d) (.imm neg1)) fun (c3, ()) =>
              .jnz (.var c3)
                (.jump lblTrue ())
                (.ret (.imm (20 : BitVec 64), ())))))⟩

#guard armChk [ccmpOr3WayFn]
#guard countDirs isCcmpRegDir (regaCode [ccmpOr3WayFn]) == 1
#guard countDirs isCcmnImmDir (regaCode [ccmpOr3WayFn]) == 1
#guard countDirs isCcmpOrCcmnDir (armCodeOff [ccmpOr3WayFn]) == 0
#guard insnCount (regaCode [ccmpOr3WayFn]) < insnCount (armCodeOff [ccmpOr3WayFn])

/-- Short-circuit `&&` (`a != 5 && b == 3`) emits `CCMP_imm` and fewer instructions. -/
def ccmpAnd2Way32Fn : Fn :=
  ⟨"ccmp_and2_32", [i32, i32, i32], [i32], fun _ _ (a, b, r, ()) =>
    .group (sig := [[]])
      (fun (_, ()) => .cons (ts := []) (fun () =>
        .ret (.var r, ())) .nil)
      (fun (lblFalse, ()) =>
        .let_ (op2 (.cmp .ne i32) (.var a) (.imm 5)) fun (c1, ()) =>
        .jnz (.var c1)
          (.let_ (op2 (.cmp .eq i32) (.var b) (.imm 3)) fun (c2, ()) =>
           .jnz (.var c2)
             (.ret (.imm (42 : BitVec 32), ()))
             (.jump lblFalse ()))
          (.jump lblFalse ()))⟩

#guard armChk [ccmpAnd2Way32Fn]
#guard countDirs isCcmpImmDir (regaCode [ccmpAnd2Way32Fn]) == 1
#guard countDirs isCcmpOrCcmnDir (armCodeOff [ccmpAnd2Way32Fn]) == 0
#guard insnCount (regaCode [ccmpAnd2Way32Fn]) < insnCount (armCodeOff [ccmpAnd2Way32Fn])

/-- Large-immediate `||` (`a == 100 || b == 200`, `|imm| > 31`): materializes `#200` into `.X17`
(preserving live NZCV flags) and emits `CCMP_reg`, eliminating one conditional branch. -/
def ccmpOrLargeImm64Fn : Fn :=
  ⟨"ccmp_or_large_imm64", [i64, i64, i64], [i64], fun _ _ (a, b, r, ()) =>
    .group (sig := [[]])
      (fun (_, ()) => .cons (ts := []) (fun () =>
        .ret (.var r, ())) .nil)
      (fun (lblTrue, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var a) (.imm 100)) fun (c1, ()) =>
        .jnz (.var c1)
          (.jump lblTrue ())
          (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 200)) fun (c2, ()) =>
           .jnz (.var c2)
             (.jump lblTrue ())
             (.ret (.imm (0 : BitVec 64), ()))))⟩

/-- Large negative-immediate `&&` at 32-bit (`a != 5 && b == -100`, `|imm| > 31`): materializes
`-100` into `.X17` and emits 32-bit `CCMP_reg`. -/
def ccmpAndLargeNegImm32Fn : Fn :=
  let neg100 : BitVec 32 := BitVec.ofInt 32 (-100)
  ⟨"ccmp_and_large_neg32", [i32, i32, i32], [i32], fun _ _ (a, b, r, ()) =>
    .group (sig := [[]])
      (fun (_, ()) => .cons (ts := []) (fun () =>
        .ret (.var r, ())) .nil)
      (fun (lblFalse, ()) =>
        .let_ (op2 (.cmp .ne i32) (.var a) (.imm 5)) fun (c1, ()) =>
        .jnz (.var c1)
          (.let_ (op2 (.cmp .eq i32) (.var b) (.imm neg100)) fun (c2, ()) =>
           .jnz (.var c2)
             (.ret (.imm (7 : BitVec 32), ()))
             (.jump lblFalse ()))
          (.jump lblFalse ()))⟩

#guard armChk [ccmpOrLargeImm64Fn, ccmpAndLargeNegImm32Fn]
#guard countDirs isCcmpRegDir (regaCode [ccmpOrLargeImm64Fn]) == 1
#guard countDirs isCcmpOrCcmnDir (armCodeOff [ccmpOrLargeImm64Fn]) == 0
#guard countDirs isBcondDir (regaCode [ccmpOrLargeImm64Fn]) <
       countDirs isBcondDir (armCodeOff [ccmpOrLargeImm64Fn])
#guard countDirs isCcmpRegDir (regaCode [ccmpAndLargeNegImm32Fn]) == 1
#guard countDirs isCcmpOrCcmnDir (armCodeOff [ccmpAndLargeNegImm32Fn]) == 0
#guard countDirs isBcondDir (regaCode [ccmpAndLargeNegImm32Fn]) <
       countDirs isBcondDir (armCodeOff [ccmpAndLargeNegImm32Fn])

/-! ## 3. `CSNEG` Dynamic Conditional Negation -/

/-- 64-bit `select c x (-x)` from flag comparison lowers to single `CSNEG`. -/
def csneg64PosNegFn : Fn :=
  ⟨"csneg64_pos_neg", [i64, i64, i64], [i64], fun _ _ (a, b, x, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.neg i64) (.var x)) fun (nx, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var x) (.var nx)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- 32-bit `select c (-x) x` from flag comparison lowers to single 32-bit `CSNEG`. -/
def csneg32NegPosFn : Fn :=
  ⟨"csneg32_neg_pos", [i32, i32, i32], [i32], fun _ _ (a, b, x, ()) =>
    .let_ (op2 (.cmp .eq i32) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.neg i32) (.var x)) fun (nx, ()) =>
    .let_ (op3 (.select i32) (.var c) (.var nx) (.var x)) fun (r, ()) =>
    .ret (.var r, ())⟩

/-- GPR-bool argument feeding `select c x (-x)` lowers to `ANDS #1` + `CSNEG`. -/
def csnegGprBoolFn : Fn :=
  ⟨"csneg_gpr_bool", [.bool, i64], [i64], fun _ _ (c, x, ()) =>
    .let_ (op1 (.neg i64) (.var x)) fun (nx, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var x) (.var nx)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard armChk [csneg64PosNegFn, csneg32NegPosFn, csnegGprBoolFn]
#guard countDirs isCsnegDir (regaCode [csneg64PosNegFn]) == 1
#guard countDirs isCsnegDir (regaCode [csneg32NegPosFn]) == 1
#guard countDirs isCsnegDir (regaCode [csnegGprBoolFn]) == 1
#guard insnCount (regaCode [csneg64PosNegFn]) ≤ insnCount (armCodeOff [csneg64PosNegFn])
#guard insnCount (regaCode [csneg32NegPosFn]) ≤ insnCount (armCodeOff [csneg32NegPosFn])
#guard insnCount (regaCode [csnegGprBoolFn]) < insnCount (armCodeOff [csnegGprBoolFn])

/-! ## 4. Real `Kissat.Src` Activation -/

meta def srcCorpus : List Fn :=
  LeanQbeTest.T.KissatSrcCorpusCommon.srcCorpusFns

meta def okCcmpCount : Except String (List Directive) → Nat
  | .ok ds => countDirs isCcmpOrCcmnDir ds
  | .error _ => 0

meta def okCsnegCount : Except String (List Directive) → Nat
  | .ok ds => countDirs isCsnegDir ds
  | .error _ => 0

meta def hotStats (nm : Sym) : Nat × Nat × Nat × Nat :=
  match srcCorpus.find? (·.name == nm) with
  | some f =>
    let onRes := Driver.compileFnFlat armIsa armLegalTarget f
    let offRes := Driver.compileFnFlat armIsaNoOpt8 armLegalTarget f
    (okInsns onRes, okInsns offRes, okCcmpCount onRes, okCsnegCount onRes)
  | none => (0, 0, 0, 0)

meta def hotWins (nm : Sym) : Bool :=
  let (on, off, ccmp, csneg) := hotStats nm
  0 < on && on < off && 0 < ccmp + csneg

#guard hotWins "kissat_push_watch_slow"
#guard hotWins "kissat_push_watch_impl"
#guard hotWins "kissat_bubble_up"
#guard hotWins "kissat_bubble_down"
#guard hotWins "kissat_has_binary"
#guard hotWins "kissat_has_ternary"
#guard hotWins "kissat_reduce"
#guard hotWins "kissat_binary_on_the_fly_strengthen"
#guard hotWins "kissat_on_the_fly_subsume"
#guard hotWins "kissat_deduce_first_uip_clause"
#guard hotWins "kissat_skip_ws_comments"
#guard (hotStats "kissat_reduce").2.2.1 >= 2
#guard (hotStats "kissat_assign_at_level").2.2.2 >= 1

#eval
  let hots := ["kissat_push_watch_impl", "kissat_bubble_up",
    "kissat_bubble_down", "kissat_has_ternary", "kissat_reduce", "kissat_assign_at_level"]
  hots.map fun nm => (nm, hotStats nm)

/-! ## 5. Axiom Audit (`std3` only) -/

#assert_std3 LeanQbe.T.Arm64.armTarget
#assert_std3 LeanQbe.T.Arm64.armLabelClean
#assert_std3 LeanQbe.T.compile_sound
#assert_std3 LeanQbe.T.Arm64.armCcmp_spec
#assert_std3 LeanQbe.T.Arm64.armSelectNeg_spec
#assert_std3 LeanQbe.T.Rega.lowerFn_correct
#assert_std3 LeanQbe.T.Rega.lowerFlatFn_eq_lowerFn

end LeanQbeTest.T.Arm64W62CcmpTest
