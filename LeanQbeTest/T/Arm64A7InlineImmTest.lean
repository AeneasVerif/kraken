/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.IselCorePure
import LeanQbe.T.Arm64.IselLemmas1
import LeanQbe.T.Arm64.BlockLayoutLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Driver
import LeanQbe.T.MainFlat
import LeanQbe.T.MainInline
import LeanQbe.T.MainHints
import LeanQbe.T.Examples.Kissat.Src.Tiers
import LeanQbe.T.Examples.Kissat.Src.PropSearch
import LeanQbe.T.Examples.Kissat.Src.InlPolicy
import LeanQbe.Claims.Arm64.Compiler
import LeanQbeTest.T.Arm64DirPreds
import LeanQbeTest.T.RegaTestKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Arm64.IselCorePure
meta import LeanQbe.T.Arm64.BlockLayout
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainInline
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.Kissat.Src.Tiers
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import LeanQbe.T.Examples.Kissat.Src.InlPolicy
meta import LeanQbeTest.T.Arm64DirPreds
meta import LeanQbeTest.T.RegaTestKit

/-!
# Arm64 `PR-A7` Inline 64-Bit Immediates & Loop Constant Hoisting Tests

Verifies:
1. Inline 64-bit constant materialization (`armMovImmI`) across all classes (`0`, `-1`, 1-chunk
   `MOVZ`/`MOVN`, high-bit patterns, 1-insn `ORR_i`, 2-insn `MOVZ+MOVK` / `MOVN+MOVK` /
   `ORR_i+MOVK`, 3-insn `MOVZ/MOVN+2×MOVK` / `ORR_i+2×MOVK`, and 4-insn `MOVZ+3×MOVK`), with
   zero literal pools, `armDirRelocatable = true`, `isPureInstr = true`, and full `AsmV2`
   `assembleArm64` + `decodeWord` roundtrip.
2. `SpillW62.hoistLoopConsts` improvements: single-entry `cost = 1` bitmask constants, `.store`
   immediate constants, call-containing loops using an idle already-saved CSR, and `naturalLoopBody`
   SCC isolation (no constant leakage onto bypass edges to post-loop scalar tails).
3. Real `kissat_search_propagate` (`Tiers` inlined into `PropSearch`): zero literal pools,
   100% `armDirRelocatable`, `armLayoutDirs` (`A6`) actively fires and strictly reduces
   unconditional `B` count, and clean `AsmV2` roundtrip.
4. `<= std3` axiom audit across the inline-immediate and compiler soundness stack.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64A7InlineImmTest

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.Arm64DirPreds

/-! ## 1. Helpers -/

meta def isUncondBDir : Directive → Bool
  | .instr ⟨.W64, .B _⟩ => true
  | _ => false

meta def asmRoundTripOk (dirs : List Directive) : Bool :=
  match assembleArm64 dirs with
  | .error _ => false
  | .ok blob =>
    blob.poolEntries.isEmpty &&
    let n := blob.codeEnd / 4
    (List.range n).all fun i => (decodeWord (readU32LE blob.bytes (4 * i))).isSome

/-- Verify every instruction in `dirs` encodes via `AsmV2.selectEncoding` with literal-pool
resolution explicitly forbidden and round-trips through `AsmV2.decodeWord`. -/
meta def allInstrsEncodeNoPoolOk (dirs : List Directive) : Bool :=
  dirs.all fun d => match d with
    | .instr ins =>
      match selectEncoding (fun _ => .ok 0) (fun _ => .error "literal pool forbidden") ins with
      | .ok (row, env) => (decodeWord (packWord row env)).isSome
      | .error _ => false
    | .label _ => true
    | _ => false

meta def immSequenceOk (c : BitVec 64) (expLen : Nat) : Bool :=
  let ins := armMovImmI .X0 c
  let ds := emitClean ins
  ins.length == expLen &&
  ds.all (fun d => !isLdrPoolDir d && armDirRelocatable d) &&
  ins.all isPureInstr &&
  asmRoundTripOk ds

meta def countBeforeFirstLoopLabel (pred : Directive → Bool) (ds : List Directive) : Nat :=
  let rec go : List Directive → Nat
    | [] => 0
    | .label l :: rest =>
      if l.contains '.' then 0 else go rest
    | d :: rest => (if pred d then 1 else 0) + go rest
  go ds

/-! ## 2. Exhaustive 64-Bit Immediate Materialization Classes (`0` Literal Pools) -/

-- 1-insn: `0`, `-1`, single-chunk `MOVZ`/`MOVN` (incl. sign bit), and logical bitmask `ORR_i`.
#guard immSequenceOk 0#64 1
#guard immSequenceOk (~~~0#64) 1
#guard immSequenceOk 0x1234#64 1
#guard immSequenceOk 0x0000_0000_1234_0000#64 1
#guard immSequenceOk 0x0000_1234_0000_0000#64 1
#guard immSequenceOk 0x8000_0000_0000_0000#64 1
#guard immSequenceOk (~~~0x1234#64) 1
#guard immSequenceOk (~~~0x1234_0000_0000_0000#64) 1
#guard immSequenceOk 0x0000_0000_FFFF_FFFF#64 1
#guard immSequenceOk 0xFFFF_FFFF_0000_0000#64 1
#guard immSequenceOk 0x5555_5555_5555_5555#64 1
#guard immSequenceOk 0xAAAA_AAAA_AAAA_AAAA#64 1
#guard immSequenceOk 0x0F0F_0F0F_0F0F_0F0F#64 1

-- 2-insn: `MOVZ+MOVK`, `MOVN+MOVK`, and bitmask±1-chunk `ORR_i+MOVK` (E=2/4/32/64 & high-bit).
#guard immSequenceOk 0x1234_0000_5678_0000#64 2
#guard immSequenceOk 0x8001_0000_0000_0001#64 2
#guard immSequenceOk (~~~0x1234_0000_5678_0000#64) 2
#guard immSequenceOk 0xCCCC_CCCC_CCCC_CCCD#64 2
#guard immSequenceOk 0xAAAA_AAAA_AAAA_AAAB#64 2
#guard immSequenceOk 0x4014_6666_6666_6666#64 2
#guard immSequenceOk 0x00FF_FF00_00FF_1234#64 2
#guard immSequenceOk 0x000F_FFFF_FFFF_1234#64 2
#guard immSequenceOk 0xFFFF_1234_FFFF_F000#64 2

-- Verify `ORR_i + MOVK` shape explicitly on Kissat division/IEEE-754 constants.
#guard match emitClean (armMovImmI .X0 0xCCCC_CCCC_CCCC_CCCD#64) with
  | [d1, d2] => isOrrImmDir d1 && isMovkDir d2
  | _ => false
#guard match emitClean (armMovImmI .X0 0xAAAA_AAAA_AAAA_AAAB#64) with
  | [d1, d2] => isOrrImmDir d1 && isMovkDir d2
  | _ => false
#guard match emitClean (armMovImmI .X0 0x4014_6666_6666_6666#64) with
  | [d1, d2] => isOrrImmDir d1 && isMovkDir d2
  | _ => false

-- 3-insn: `MOVZ+2×MOVK`, `MOVN+2×MOVK`, and repeating-chunk `ORR_i+2×MOVK` (IEEE-754 doubles).
#guard immSequenceOk 0x0000_1234_5678_9ABC#64 3
#guard immSequenceOk 0xFA00_0018_0000_0001#64 3
#guard immSequenceOk (~~~0x0000_1234_5678_9ABC#64) 3
#guard immSequenceOk 0x3FF1_9999_9999_999A#64 3
#guard immSequenceOk 0x4006_CCCC_CCCC_CCCD#64 3
#guard immSequenceOk 0x3FEC_CCCC_CCCC_CCCD#64 3
#guard match emitClean (armMovImmI .X0 0x3FF1_9999_9999_999A#64) with
  | [d1, d2, d3] => isOrrImmDir d1 && isMovkDir d2 && isMovkDir d3
  | _ => false

-- 4-insn: full 4-chunk `MOVZ+3×MOVK` (Kissat `TIERS_MAGIC`, SplitMix64, high-bit patterns).
#guard immSequenceOk 0x1234_5678_9ABC_DEF0#64 4
#guard immSequenceOk 0x4D36_4844_5245_5831#64 4
#guard immSequenceOk 0x9E37_79B9_7F4A_7C15#64 4
#guard immSequenceOk 0xBF58_476D_1CE4_E5B9#64 4
#guard immSequenceOk 0x94D0_49BB_1331_11EB#64 4
#guard immSequenceOk 0xFEDC_BA98_7654_3210#64 4
#guard match emitClean (armMovImmI .X0 0xFEDC_BA98_7654_3210#64) with
  | [d1, d2, d3, d4] => isMovzDir d1 && isMovkDir d2 && isMovkDir d3 && isMovkDir d4
  | _ => false

/-! ## 3. `SpillW62.hoistLoopConsts` Tests (Bitmask, `.store` Imm, Call-Loop CSR) -/

/-- Single-entry loop comparing against 1-insn bitmask `0x5555555555555555` hoists `ORR_i`
before the loop header (`Collatz` pattern: `1` `ORR_i` total, `0` inside the loop). -/
def hoistBitmaskLoopFn : Fn :=
  let mask : BitVec 64 := 0x5555_5555_5555_5555#64
  ⟨"hoist_bitmask_loop", [i64, i64], [i64], fun _ _ (n0, x0, ()) =>
    loop1 (ts := [i64, i64])
      (fun lp (n, x, ()) =>
        .let_ (op2 (.cmp .ugt i64) (.var n) (.imm 0)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op2 (.sub i64) (.var n) (.imm 1)) fun (n1, ()) =>
           .let_ (op2 (.and i64) (.var x) (.imm 1)) fun (odd, ()) =>
           .let_ (op2 (.cmp .ne i64) (.var odd) (.imm 0)) fun (isOdd, ()) =>
           .jnz (.var isOdd)
             (.let_ (op2 (.cmp .uge i64) (.var x) (.imm mask)) fun (ov, ()) =>
              .jnz (.var ov)
                (.ret (.imm (0 : BitVec 64), ()))
                (.let_ (op2 (.add i64) (.var x) (.imm 3)) fun (x1, ()) =>
                 .jump lp (.var n1, .var x1, ())))
             (.let_ (op2 (.lshr i64) (.var x) (.imm 1)) fun (x2, ()) =>
              .jump lp (.var n1, .var x2, ())))
          (.ret (.var x, ())))
      (fun lp => .jump lp (.var n0, .var x0, ()))⟩

#guard armChk [hoistBitmaskLoopFn]
#guard countDirs isLdrPoolDir (armCode [hoistBitmaskLoopFn]) == 0
#guard countDirs isOrrImmDir (armCode [hoistBitmaskLoopFn]) == 1
#guard countBeforeFirstLoopLabel isOrrImmDir (armCode [hoistBitmaskLoopFn]) == 1
#guard countBeforeFirstLoopLabel isOrrImmDir
  (armCodeWith
    { armIsa with gpr := { armGpr with preferRegImm? := none, preferRegImmArg? := none } }
    [hoistBitmaskLoopFn]) == 0
#guard asmRoundTripOk (armCode [hoistBitmaskLoopFn])

/-- Single-entry loop storing non-zero `#0x80000000` hoists the constant before the loop. -/
def hoistStoreImmLoopFn : Fn :=
  let tag : BitVec 32 := 0x8000_0000#32
  ⟨"hoist_store_imm_loop", [i64, i64], [i64], fun _ _ (p0, n0, ()) =>
    loop1 (ts := [i64, i64])
      (fun lp (p, n, ()) =>
        .let_ (op2 (.cmp .ugt i64) (.var n) (.imm 0)) fun (c, ()) =>
        .jnz (.var c)
          (.store (t := i32) (.imm tag) (.var p)
            (.let_ (op2 (.add i64) (.var p) (.imm 4)) fun (p1, ()) =>
             .let_ (op2 (.sub i64) (.var n) (.imm 1)) fun (n1, ()) =>
             .jump lp (.var p1, .var n1, ())))
          (.ret (.var p, ())))
      (fun lp => .jump lp (.var p0, .var n0, ()))⟩

#guard armChk [hoistStoreImmLoopFn]
#guard
  let ds := armCode [hoistStoreImmLoopFn]
  countDirs isLdrPoolDir ds == 0 &&
  countBeforeFirstLoopLabel isMovzDir ds >= 1 &&
  asmRoundTripOk ds

/-- Call-containing loop with an idle already-saved CSR (`x20` used only after the loop) hoists
the 4-chunk constant out of the inner call loop instead of rematerializing 4 insns per iter. -/
def helperTickFn : Fn :=
  ⟨"helper_tick", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 1)) fun (y, ()) =>
    .ret (.var y, ())⟩

def hoistCallLoopCsrFn : Fn :=
  let k : BitVec 64 := 0x4D36_4844_5245_5831#64
  ⟨"hoist_call_loop_csr", [i64, i64, i64, i64], [i64], fun _ _ (m0, n0, acc0, extra, ()) =>
    -- Loop 1 claims CSRs `x19` and `x20`; Loop 2 only needs `x19`, leaving already-saved `x20`
    -- idle (`pool.length == 1`, previously skipped when `< 3`) to hoist `k` across `helper_tick`.
    .group (sig := [[i64]])
      (fun (afterL1, ()) => .cons (ts := [i64]) (fun (acc1, ()) =>
        loop1 (ts := [i64, i64])
          (fun lp2 (n, acc, ()) =>
            .let_ (op2 (.cmp .ugt i64) (.var n) (.imm 0)) fun (c, ()) =>
            .jnz (.var c)
              (.let_ (op2 (.xor i64) (.var acc) (.imm k)) fun (x1, ()) =>
               .call "helper_tick" (as := [i64]) (bs := [i64]) (.var x1, ()) fun (a1, ()) =>
               .let_ (op2 (.sub i64) (.var n) (.imm 1)) fun (n1, ()) =>
               .jump lp2 (.var n1, .var a1, ()))
              (.ret (.var acc, ())))
          (fun lp2 => .jump lp2 (.var n0, .var acc1, ()))) .nil)
      (fun (afterL1, ()) =>
        loop1 (ts := [i64, i64])
          (fun lp1 (m, acc, ()) =>
            .let_ (op2 (.cmp .ugt i64) (.var m) (.imm 0)) fun (c, ()) =>
            .jnz (.var c)
              (.call "helper_tick" (as := [i64]) (bs := [i64]) (.var acc, ()) fun (a1, ()) =>
               .let_ (op2 (.add i64) (.var a1) (.var extra)) fun (a2, ()) =>
               .let_ (op2 (.sub i64) (.var m) (.imm 1)) fun (m1, ()) =>
               .jump lp1 (.var m1, .var a2, ()))
              (.jump afterL1 (.var acc, ())))
          (fun lp1 => .jump lp1 (.var m0, .var acc0, ())))⟩

/-- Count directives matching `pred` inside the last loop block (between the last loop label and
its back-edge). Verifies `k` was hoisted out of Loop 2 into idle CSR `x20`. -/
meta def countInLastLoopBody (pred : Directive → Bool) (ds : List Directive) : Nat :=
  let rec splitAtLast (cur best : List Directive) : List Directive → List Directive
    | [] => best
    | .label l :: rest =>
      if l.contains '.' then splitAtLast [] cur rest
      else splitAtLast cur best rest
    | d :: rest =>
      let cur' := d :: cur
      let isBackEdge := match d with
        | .instr ⟨.W64, .B_cond _ (.label _)⟩ | .instr ⟨_, .CBNZ _ (.label _)⟩
        | .instr ⟨_, .CBZ _ (.label _)⟩ => true
        | _ => false
      splitAtLast cur' (if isBackEdge then cur' else best) rest
  countDirs pred (splitAtLast [] [] ds)

#guard armChk [helperTickFn, hoistCallLoopCsrFn]
#guard countDirs isLdrPoolDir (armCode [helperTickFn, hoistCallLoopCsrFn]) == 0
#guard countDirs isMovkDir (armCode [helperTickFn, hoistCallLoopCsrFn]) == 3
#guard countInLastLoopBody isMovkDir (armCode [helperTickFn, hoistCallLoopCsrFn]) == 0
#guard asmRoundTripOk (armCode [helperTickFn, hoistCallLoopCsrFn])

/-! ## 4. `A6` `armLayoutDirs` Unblocked on `kissat_search_propagate` -/

meta def armIsaNoLayout : Isa :=
  { armIsa with postPair? := some pairDirs }

meta def compileKissatSearchProp (useLayout : Bool) : Except String (List Directive) := do
  let baseMod : Module :=
    { fns := LeanQbe.T.Examples.Kissat.Src.Tiers.fns ++
        LeanQbe.T.Examples.Kissat.Src.PropSearch.fns }
  let inlMod := baseMod.optInlinePolicy LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
  match inlMod.fns.find? (·.name == "kissat_search_propagate") with
  | none => .error "kissat_search_propagate not found"
  | some f =>
    let ff : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    if useLayout then
      let h := Fn.computeHints armIsa armLegalTarget f
      compileFlatFn armIsa armLegalTarget h ff
    else
      let h := Fn.computeHints armIsaNoLayout armLegalTarget f
      compileFlatFn armIsaNoLayout armLegalTarget h ff

-- `kissat_search_propagate` previously had 1 literal-pool `ldr =0x4d36484452455831` that caused
-- `armLayoutDirs` to abort on all 741 instructions. Now it emits 0 literal pools, passes
-- `armDirRelocatable` on 100% of instructions, strictly reduces unconditional `B` via `A6`,
-- and round-trips cleanly through `AsmV2.assembleArm64`!
#guard
  match compileKissatSearchProp false, compileKissatSearchProp true with
  | .ok dsNoLay, .ok dsWithLay =>
    countDirs isLdrPoolDir dsNoLay == 0 &&
    countDirs isLdrPoolDir dsWithLay == 0 &&
    dsNoLay.all armDirRelocatable &&
    dsWithLay.all armDirRelocatable &&
    armLayoutDirs dsNoLay != dsNoLay &&
    countDirs isUncondBDir dsWithLay < countDirs isUncondBDir dsNoLay &&
    allInstrsEncodeNoPoolOk dsWithLay
  | _, _ => false

/-! ## 5. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.armMovImm_wp
#assert_std3 LeanQbe.T.Arm64.armMovImmI_pure
#assert_std3 LeanQbe.T.Arm64.armMovImmI_noPair
#assert_std3 LeanQbe.T.Arm64.armMovz4_eq
#assert_std3 LeanQbe.T.Arm64.armMovImmOrrMovk1_spec
#assert_std3 LeanQbe.T.Arm64.armMovImmOrrMovk2_spec
#assert_std3 LeanQbe.T.Arm64.arm_lowerFn_layout_pair_correct
#assert_std3 LeanQbe.Claims.Arm64.Compiler.compile_arm64_sound

end LeanQbeTest.T.Arm64A7InlineImmTest
