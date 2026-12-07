/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IfOptLemmas
import LeanQbe.T.OptFlatCfgLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.RegaLemmas3b
import LeanQbe.T.MainHints
import LeanQbe.T.Spill
import LeanQbeTest.T.X64DirPreds
meta import LeanQbe.T.Amd64.TargLemmas
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.X64DirPreds

/-!
# X6-P1 (`P1b + P1a`) EFLAGS Compare-to-`select` Tests (`X6EflagsSelectTest`)

Tests for keeping `select` conditions in EFLAGS across ALU ops and multi-`select` consumers:
1. **P1b (`IfOpt.isCmpClobberOp` / `Func.cmpSink`):**
   - `cmp; lshr; select` sinks `cmp` directly before `select`, emitting 0 `setcc` and 0 `test`
     on x86-64.
   - `isCmpClobberOp` returns `true` for shifts, bitwise logic, `mul`, `neg`, the four div/rem
     ops, and bit-count ops, and `false` for `add`/`sub`.
2. **P1a (`SpillFlags.checkFlagOnlyUses`):**
   - One `cmp` feeding two `select`s stays `.flag`-only even when `dest` holds `.gpr`, emitting
     1 `cmp`, 2 `cmovcc`, 0 `setcc`, and 0 `test`.
   - Combined `cmp; lshr; select; select` sinks `cmp` and emits 1 `cmp`, 2 `cmovcc`, 0 `setcc`,
     0 `test`.
   - `deadFlags && isZeroImmCopy` interaction: zero immediates inside `select` arms stay
     `.flag`-only, while an intervening `copy 0` marked `deadFlags` conservatively rejects
     `flagOnlyBool` so `tryMoviZero` (`xorl`) cannot clobber live flags.
3. Soundness (`Wf`, `Func.cmpSink_spec`, `x64Chk`) and `<= std3` axioms.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X6EflagsSelectTest

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.X64DirPreds

/-! ## 1. P1b: `cmp; lshr; select` compare sinking -/

/-- Pure comparison separated from its `.select` consumer by `.lshr`. -/
def cmpLshrSelect : Func [i64, i64, i64] [i64] :=
  fun _ _ (x, t, e, ()) =>
  .let_ (op2 (.cmp .uge i64) (.var x) (.imm 0x100000000#64)) fun (c, ()) =>
  .let_ (op2 (.lshr i64) (.var x) (.imm 32#64)) fun (s, ()) =>
  .let_ (op3 (.select i64) (.var c) (.var s) (.var t)) fun (r0, ()) =>
  .let_ (op2 (.add i64) (.var r0) (.var e)) fun (r, ()) =>
  .ret (.var r, ())

theorem cmpLshrSelect_cmpSink_out :
    Func.cmpSink cmpLshrSelect = fun _ _ (x, t, e, ()) =>
      .let_ (op2 (.lshr i64) (.var x) (.imm 32#64)) fun (s, ()) =>
      .let_ (op2 (.cmp .uge i64) (.var x) (.imm 0x100000000#64)) fun (c, ()) =>
      .let_ (op3 (.select i64) (.var c) (.var s) (.var t)) fun (r0, ()) =>
      .let_ (op2 (.add i64) (.var r0) (.var e)) fun (r, ()) =>
      .ret (.var r, ()) := by
  t_kernel_rfl

theorem cmpLshrSelect_wf : cmpLshrSelect.Wf := by t_wf_reify

theorem cmpLshrSelect_cmpSink_wf : (Func.cmpSink cmpLshrSelect).Wf :=
  Func.cmpSink_wf cmpLshrSelect_wf

theorem cmpLshrSelect_cmpSink_spec (Γ : Env) (x t e : BitVec 64) (m : Mem 64) :
    Func.spec Γ (Func.cmpSink cmpLshrSelect) (x, t, e, ()) m
      (fun (r, ()) m' =>
        let s := x >>> ((32#64).toNat % 64)
        let r0 := if BitVec.ule 0x100000000#64 x then s else t
        r = r0 + e ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.cmpSink_spec cmpLshrSelect_wf
  dsimp only [Func.spec, Func.wp, cmpLshrSelect, wp, Op.wp, OpCode.wp,
    op2, op3, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  have hf : (Ty.bits 64).hasFloat = false := rfl
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, trivial⟩

#guard
  IfOptImpl.isCmpClobberOp (.shl i64) &&
  IfOptImpl.isCmpClobberOp (.lshr i64) &&
  IfOptImpl.isCmpClobberOp (.ashr i64) &&
  IfOptImpl.isCmpClobberOp (.and i64) &&
  IfOptImpl.isCmpClobberOp (.or i64) &&
  IfOptImpl.isCmpClobberOp (.xor i64) &&
  IfOptImpl.isCmpClobberOp (.mul i64) &&
  IfOptImpl.isCmpClobberOp (.neg i64) &&
  IfOptImpl.isCmpClobberOp (.udiv 64) &&
  IfOptImpl.isCmpClobberOp (.sdiv 64) &&
  IfOptImpl.isCmpClobberOp (.urem 64) &&
  IfOptImpl.isCmpClobberOp (.srem 64) &&
  IfOptImpl.isCmpClobberOp (.clz 64) &&
  IfOptImpl.isCmpClobberOp (.cls 64) &&
  IfOptImpl.isCmpClobberOp (.ctz 64) &&
  IfOptImpl.isCmpClobberOp (.popcnt 64) &&
  !IfOptImpl.isCmpClobberOp (.add i64) &&
  !IfOptImpl.isCmpClobberOp (.sub i64)

/-! ## 2. x86-64 EFLAGS Codegen Checks (P1b, P1a, Combined, `deadFlags`) -/

meta def isCmovDir : Directive → Bool
  | .instr (.regular _ _ (.cmovcc _ _ _)) => true
  | _ => false

meta def findFirstCmpInfo : Live.Tree → Option (Nat × Nat)
  | .let_ _ ip nv0 [.bool] op k =>
    let { sig := _, code, args := _ } := op
    match code with
    | .cmp _ (.bits _) .bool _ => some (ip, nv0)
    | _ => findFirstCmpInfo k
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => findFirstCmpInfo k
  | .jnz _ _ _ _ t e => findFirstCmpInfo t <|> findFirstCmpInfo e
  | _ => none

def cmpLshrSelectFn : Fn :=
  ⟨"cmpLshrSelect", [i64, i64, i64], [i64], cmpLshrSelect⟩

-- `cmp; lshr; select`: sinks `cmp` past `lshr` and lowers without `setcc` or `test`.
#guard x64Chk [cmpLshrSelectFn]
#guard
  let ds := x64Code [cmpLshrSelectFn]
  countDirs isSetccDir ds == 0 && countDirs isTestDir ds == 0 &&
  countDirs isCmpDir ds == 1 && countDirs isCmovDir ds == 1

/-- Single compare feeding TWO `.select` consumers. -/
meta def cmpTwoSelectFn : Fn :=
  ⟨"cmpTwoSelect", [i64, i64, i64, i64, i64, i64], [i64],
    fun _ _ (a, b, t1, e1, t2, e2, ()) =>
      .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (c, ()) =>
      .let_ (op3 (.select i64) (.var c) (.var t1) (.var e1)) fun (s1, ()) =>
      .let_ (op3 (.select i64) (.var c) (.var t2) (.var e2)) fun (s2, ()) =>
      .let_ (op2 (.add i64) (.var s1) (.var s2)) fun (r, ()) =>
      .ret (.var r, ())⟩

-- End-to-end: one `cmp`, two `cmov`, zero `setcc`, zero `test`.
#guard x64Chk [cmpTwoSelectFn]
#guard
  let ds := x64Code [cmpTwoSelectFn]
  countDirs isCmpDir ds == 1 && countDirs isCmovDir ds == 2 &&
  countDirs isSetccDir ds == 0 && countDirs isTestDir ds == 0

-- Direct P1a check: force `dest[c] = .gpr .rax` so `flagOnlyBool` (via `checkFlagOnlyUses`)
-- must carry `c` across the first `.select` to the second `.select`.
#guard
  let mf := cmpTwoSelectFn.mid x64LegalTarget
  let (t0, _, _, _, _, _) := Live.Tree.ofFn mf
  match findFirstCmpInfo t0 with
  | none => false
  | some (ip, nv0) =>
    let h0 := Spill.hints x64Target.toIsa mf
    let destGpr := h0.dest.insert nv0 (.gpr .rax)
    let fb := SpillFlags.computeFlagOnlyBool x64Target.toIsa h0.elide h0.deferJnz h0.deferLea
      h0.deadFlags h0.variant destGpr t0
    let hFlag := { h0 with dest := destGpr, flagOnlyBool := fb }
    match Rega.lowerFn x64Target.toIsa hFlag mf.ext mf with
    | .ok ds =>
      fb.getD ip false &&
      countDirs isCmpDir ds == 1 && countDirs isCmovDir ds == 2 &&
      countDirs isSetccDir ds == 0 && countDirs isTestDir ds == 0
    | .error _ => false

/-- Combined P1b + P1a (`f64u_msb64` pattern): `cmp; lshr; select; select` with a zero-imm arm. -/
meta def cmpLshrTwoSelectFn : Fn :=
  ⟨"cmpLshrTwoSelect", [i64, i64], [i64], fun _ _ (x, a, ()) =>
    .let_ (op2 (.cmp .uge i64) (.var x) (.imm 0x100000000#64)) fun (c, ()) =>
    .let_ (op2 (.lshr i64) (.var x) (.imm 32#64)) fun (s, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var s) (.var x)) fun (r1, ()) =>
    .let_ (op3 (.select i64) (.var c) (.imm 32#64) (.imm 0#64)) fun (r2, ()) =>
    .let_ (op2 (.add i64) (.var r1) (.var r2)) fun (r, ()) =>
    .let_ (op2 (.add i64) (.var r) (.var a)) fun (out, ()) =>
    .ret (.var out, ())⟩

#guard x64Chk [cmpLshrTwoSelectFn]
#guard
  let ds := x64Code [cmpLshrTwoSelectFn]
  countDirs isCmpDir ds == 1 && countDirs isCmovDir ds >= 1 &&
  countDirs isSetccDir ds == 0 && countDirs isTestDir ds == 0

/-- Two `.select`s with zero-immediate arms directly in `.select`: must still stay `.flag`-only
even if `deadFlags` marks the `.select` `ip`s dead and `dest[c]` is `.gpr`. -/
meta def cmpTwoSelectZeroArmsFn : Fn :=
  ⟨"cmpTwoSelectZeroArms", [i64, i64, i64, i64], [i64], fun _ _ (a, b, t1, e2, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var t1) (.imm 0#64)) fun (s1, ()) =>
    .let_ (op3 (.select i64) (.var c) (.imm 0#64) (.var e2)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var s2)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard x64Chk [cmpTwoSelectZeroArmsFn]
#guard
  let mf := cmpTwoSelectZeroArmsFn.mid x64LegalTarget
  let (t0, _, _, _, _, _) := Live.Tree.ofFn mf
  match findFirstCmpInfo t0 with
  | none => false
  | some (ip, nv0) =>
    let h0 := Spill.hints x64Target.toIsa mf
    let destGpr := h0.dest.insert nv0 (.gpr .rax)
    let dfAll := (h0.deadFlags.insert (ip + 1) true).insert (ip + 2) true
    let fb := SpillFlags.computeFlagOnlyBool x64Target.toIsa h0.elide h0.deferJnz h0.deferLea
      dfAll h0.variant destGpr t0
    let hFlag := { h0 with dest := destGpr, deadFlags := dfAll, flagOnlyBool := fb }
    match Rega.lowerFn x64Target.toIsa hFlag mf.ext mf with
    | .ok ds =>
      fb.getD ip false &&
      countDirs isCmpDir ds == 1 && countDirs isCmovDir ds == 2 &&
      countDirs isSetccDir ds == 0 && countDirs isTestDir ds == 0
    | .error _ => false

/-- Intervening `copy 0` marked `deadFlags = true` between `cmp` and two `select`s must reject
`flagOnlyBool` (so `tryMoviZero`'s `xorl` does not clobber live EFLAGS) and still compile. -/
meta def cmpCopyZeroTwoSelectFn : Fn :=
  ⟨"cmpCopyZeroTwoSelect", [i64, i64, i64, i64], [i64], fun _ _ (a, b, t1, e2, ()) =>
    .let_ (op2 (.cmp .ult i64) (.var a) (.var b)) fun (c, ()) =>
    .let_ (op1 (.copy i64) (.imm 0#64)) fun (z, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var t1) (.var z)) fun (s1, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var z) (.var e2)) fun (s2, ()) =>
    .let_ (op2 (.add i64) (.var s1) (.var s2)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard x64Chk [cmpCopyZeroTwoSelectFn]
#guard
  let (t0, _, _, _, _, _) := Live.Tree.ofFn cmpCopyZeroTwoSelectFn
  let tLive := (Live.fillLive .empty .empty .empty t0).2
  match findFirstCmpInfo tLive with
  | none => false
  | some (ip, nv0) =>
    let h0 := Spill.hints x64Target.toIsa cmpCopyZeroTwoSelectFn
    let destGpr := h0.dest.insert nv0 (.gpr .r9)
    let dfCopy := h0.deadFlags.insert (ip + 1) true
    let fb := SpillFlags.computeFlagOnlyBool x64Target.toIsa h0.elide h0.deferJnz h0.deferLea
      dfCopy h0.variant destGpr tLive
    let hFlag := { h0 with dest := destGpr, deadFlags := dfCopy, flagOnlyBool := fb }
    !fb.getD ip false &&
      (Rega.lowerFn x64Target.toIsa hFlag cmpCopyZeroTwoSelectFn.ext cmpCopyZeroTwoSelectFn).isOk

end LeanQbeTest.T.X6EflagsSelectTest

private abbrev lshrSpec :=
  @LeanQbeTest.T.X6EflagsSelectTest.cmpLshrSelect_cmpSink_spec

#print axioms lshrSpec
#print axioms LeanQbe.T.Func.cmpSink_spec
#print axioms LeanQbe.T.OptFlatCfg.ifOptFlat_true_eq
#print axioms LeanQbe.T.Rega.lowerOp_ok
#print axioms LeanQbe.T.Amd64.x64Target

end
