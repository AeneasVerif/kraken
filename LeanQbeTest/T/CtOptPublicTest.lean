module

import LeanQbe.T.CT.OptPublic
import LeanQbe.T.CT.SmoothCT
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Static `PublicFlow` & `OptPublic` Public-Only Optimizations Test Suite (`CtOptPublicTest`)

End-to-end verification and `#assert_std3` audit of `LeanQbe/T/CT/{PublicFlow,OptPublic}`:
1. **`PublicFlow` Static Analysis & `PublicFlow.sound` / `PublicFlow.sound_two_runs`**:
   - Verifies CT-by-default (`false`) on function parameters, memory `.load` values, `.call`
     outputs, and nondeterministic IEEE-754 `fadd` NaN outputs.
   - Verifies public (`true`) propagation from `.imm`, `OpCode.declassify`, flow-sensitive
     architectural `.load`/`.store`/`.prefetch`/`.jnz` leaks, deterministic ALU chains, and
     `.group` loop greatest-fixpoint parameter-mask inference.
   - Instantiates `PublicFlow.sound` and `PublicFlow.sound_two_runs` on a concrete mixed
     public+secret function.
2. **Positive Firing Tests (`t_kernel_rfl` / `rfl`) on `declassify`ed Values (All 3 Passes)**:
   - `selectToBranchPublic`: rewrites terminal and non-terminal (`.group` join) `select` on
     `declassify`ed conditions into `.jnz`.
   - `boolShortcircuitPublic`: rewrites `jnz (or/and a b)` into short-circuiting `.jnz` when either
     `a` or `b` is `declassify`ed (including commuted `(secA, pubB)` and `.group` arm sharing).
   - `ctScanToIndexedLoadPublic`: collapses a 4-entry CT linear memory table scan on a
     `declassify`ed lookup index into a single bounds-clamped `emitIndexedLoad`.
3. **Negative Secret-Refusal Tests (`rfl`) + `secret_cannot_leak` Impossibility Proof**:
   - Proves all 3 `OptPublic` transforms (and composed `Func.optPublic`) REFUSE to fire on
     un-declassified secret inputs, leaving `reifyFunc` ASTs bit-for-bit identical.
   - Proves via `secret_cannot_leak_eq` that un-gated `boolShortcircuit` on secret `or` violates
     `PassLeakRefines`.
4. **End-to-End `Func.IsSmoothCT` & 2-Run `smoothCT_noninterference` Preservation**:
   - Proves a mixed secret+public kernel combining secret `select` with `declassify`ed `select`
     fires `Func.optPublic` while preserving `Func.IsSmoothCT` and 2-run constant-time
     noninterference (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.CtOptPublicTest

open LeanQbe.T LeanQbe.T.CT

/-! ## 1. `PublicFlow` Static Analysis & `PublicFlow.sound` / `PublicFlow.sound_two_runs` -/

/-- Mixed function returning `(declassify(x) + 7, sec + 1, loadVal, faddNan)`:
only lane 0 is statically public (`[true, false, false, false]`). -/
def pubVsSecLanesFn : Func [i64, i64, i64, f64] [i64, i64, i64, f64] :=
  fun _ _ (x, sec, ptr, fp, ()) =>
    .let_ (op1 (.declassify i64) (.var x)) fun (pubX, ()) =>
    .let_ (op2 (.add i64) (.var pubX) (.imm 7#64)) fun (pubOut, ()) =>
    .let_ (op2 (.add i64) (.var sec) (.imm 1#64)) fun (secOut, ()) =>
    .load i64 (.var ptr) fun valMem =>
    .let_ (op2 (.fadd f64) (.var fp) (.var fp)) fun (fpNan, ()) =>
    .ret (.var pubOut, .var secOut, .var valMem, .var fpNan, ())

theorem pubVsSecLanesFn_publicReturnMask :
    publicReturnMask pubVsSecLanesFn = [true, false, false, false] := rfl

/-- Flow-sensitive address leakage: loading from `ptr` upgrades `ptr` to public in the continuation,
while the loaded value `v` itself remains secret! -/
def flowSensitiveAddrLeakFn : Func [i64] [i64, i64] :=
  fun _ _ (ptr, ()) =>
    .load i64 (.var ptr) fun v =>
    .let_ (op2 (.add i64) (.var ptr) (.imm 8#64)) fun (nextPtr, ()) =>
    .ret (.var nextPtr, .var v, ())

theorem flowSensitiveAddrLeakFn_publicReturnMask :
    publicReturnMask flowSensitiveAddrLeakFn = [true, false] := rfl

/-- `.group` loop greatest-fixpoint parameter-mask inference: loop counter `i` starts at `0#64` and
increments by `1#64` (inferred `true`), while `acc` mixes `sec` via `xor` (inferred `false`). -/
def loopPubCounterSecAccFn : Func [i64] [i64, i64] :=
  fun _ _ (sec, ()) =>
    .group (sig := [[i64, i64]])
      (fun (loopLbl, ()) => .cons (fun (i, acc, ()) =>
        .let_ (op2 (.eq i64) (.var i) (.imm 4#64)) fun (done, ()) =>
        .jnz (.var done)
          (.ret (.var i, .var acc, ()))
          (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (iNext, ()) =>
           .let_ (op2 (.xor i64) (.var acc) (.var sec)) fun (accNext, ()) =>
           .jump loopLbl (.var iNext, .var accNext, ()))) .nil)
      (fun (loopLbl, ()) => .jump loopLbl (.imm 0#64, .var sec, ()))

theorem loopPubCounterSecAccFn_publicReturnMask :
    publicReturnMask loopPubCounterSecAccFn = [true, false] := rfl

/-- Concrete 2-output function returning `(declassify(pubIn) ^^^ 0x55, secIn + 1)`. -/
def twoOutPubSecFn : Func [i64, i64] [i64, i64] :=
  fun _ _ (pubIn, secIn, ()) =>
    .let_ (op1 (.declassify i64) (.var pubIn)) fun (p, ()) =>
    .let_ (op2 (.xor i64) (.var p) (.imm 0x55#64)) fun (pubOut, ()) =>
    .let_ (op2 (.add i64) (.var secIn) (.imm 1#64)) fun (secOut, ()) =>
    .ret (.var pubOut, .var secOut, ())

theorem twoOutPubSecFn_wf : twoOutPubSecFn.Wf := by t_wf_reify

theorem twoOutPubSecFn_two_runs_agree_on_public (prof : DoitProfile)
    (p₁ p₂ s₁ s₂ : BitVec 64) (m₁ m₂ : Mem 64) :
    twoOutPubSecFn.wpCt prof WpEnvG.empty (p₁, s₁, ()) m₁ []
      (fun r₁ _ Δ₁ =>
        r₁.1 = (p₁ ^^^ 0x55#64) ∧
        twoOutPubSecFn.wpCt prof WpEnvG.empty (p₂, s₂, ()) m₂ []
          (fun r₂ _ Δ₂ =>
            r₂.1 = (p₂ ^^^ 0x55#64) ∧
            (Δ₁ = Δ₂ →
              maskReturnTuple (publicReturnMask twoOutPubSecFn) r₁ =
              maskReturnTuple (publicReturnMask twoOutPubSecFn) r₂))
          (fun _ _ _ _ _ => False))
      (fun _ _ _ _ _ => False) := by
  have h1 : twoOutPubSecFn.wpCt prof WpEnvG.empty (p₁, s₁, ()) m₁ []
      (fun r₁ _ _ => r₁.1 = (p₁ ^^^ 0x55#64)) (fun _ _ _ _ _ => False) := by
    dsimp only [Func.wpCt, Func.wpGen, twoOutPubSecFn, wpGen, op1, op2, Op.wp, OpCode.wp, vals,
      Arg.val, ObsSem.ctDefault]
    rfl
  have h2 : twoOutPubSecFn.wpCt prof WpEnvG.empty (p₂, s₂, ()) m₂ []
      (fun r₂ _ _ => r₂.1 = (p₂ ^^^ 0x55#64)) (fun _ _ _ _ _ => False) := by
    dsimp only [Func.wpCt, Func.wpGen, twoOutPubSecFn, wpGen, op1, op2, Op.wp, OpCode.wp, vals,
      Arg.val, ObsSem.ctDefault]
    rfl
  exact PublicFlow.sound_two_runs prof WpEnvG.empty_ctWf twoOutPubSecFn_wf h1 h2

/-! ## 2. Positive Firing Unit Tests on `declassify`ed Values (All 4 `OptPublic` Passes) -/

/-! ### 2.1 `selectToBranchPublic` Positive Firing Tests (Terminal & Non-Terminal Join) -/

def pubSelectFn : Func [.bool, i64, i64] [i64] :=
  fun _ _ (c, a, b, ()) =>
    .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
    .let_ (op3 (.select i64) (.var pubC) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())

theorem pubSelectFn_fires_to_jnz :
    pubSelectFn.selectToBranchPublic .portable =
      fun _ _ (c, a, b, ()) =>
        .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
        .jnz (.var pubC) (.ret (.var a, ())) (.ret (.var b, ())) := by
  t_kernel_rfl

def pubSelectNonTermFn : Func [.bool, i64, i64] [i64] :=
  fun _ _ (c, a, b, ()) =>
    .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
    .let_ (op3 (.select i64) (.var pubC) (.var a) (.var b)) fun (r, ()) =>
    .let_ (op2 (.add i64) (.var r) (.imm 1#64)) fun (out, ()) =>
    .ret (.var out, ())

theorem pubSelectNonTermFn_fires_to_group_join :
    pubSelectNonTermFn.selectToBranchPublic .portable =
      fun _ _ (c, a, b, ()) =>
        .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
        .group (sig := [[i64]])
          (fun _ => .cons (fun (r, ()) =>
            .let_ (op2 (.add i64) (.var r) (.imm 1#64)) fun (out, ()) =>
            .ret (.var out, ())) .nil)
          (fun (joinLbl, ()) =>
            .jnz (.var pubC) (.jump joinLbl (.var a, ())) (.jump joinLbl (.var b, ()))) := by
  t_kernel_rfl

/-! ### 2.2 `boolShortcircuitPublic` Positive Firing Tests (`or` & Commuted `and` + `.group`) -/

def pubOrJnzFn : Func [.bool, .bool, i64, i64] [i64] :=
  fun _ _ (a, secB, x, y, ()) =>
    .let_ (op1 (.declassify .bool) (.var a)) fun (pubA, ()) =>
    .let_ (op2 (.or .bool) (.var pubA) (.var secB)) fun (w, ()) =>
    .jnz (.var w) (.ret (.var x, ())) (.ret (.var y, ()))

theorem pubOrJnzFn_fires_shortcircuit :
    pubOrJnzFn.boolShortcircuitPublic .portable =
      fun _ _ (a, secB, x, y, ()) =>
        .let_ (op1 (.declassify .bool) (.var a)) fun (pubA, ()) =>
        .jnz (.var pubA)
          (.ret (.var x, ()))
          (.jnz (.var secB) (.ret (.var x, ())) (.ret (.var y, ()))) := by
  t_kernel_rfl

/-- Second operand `b` is `declassify`ed while first operand `secA` is secret, and false-arm `F` is
non-small: `boolShortcircuitPublic` commutes `pubB` first and shares `F` via a 0-arg `.group`! -/
def pubAndCommutedJnzFn : Func [.bool, .bool, i64, i64] [i64] :=
  fun _ _ (secA, b, x, y, ()) =>
    .let_ (op1 (.declassify .bool) (.var b)) fun (pubB, ()) =>
    .let_ (op2 (.and .bool) (.var secA) (.var pubB)) fun (w, ()) =>
    .jnz (.var w)
      (.ret (.var x, ()))
      (.let_ (op2 (.add i64) (.var y) (.imm 9#64)) fun (y1, ()) => .ret (.var y1, ()))

theorem pubAndCommutedJnzFn_fires_commuted_group_join :
    pubAndCommutedJnzFn.boolShortcircuitPublic .portable =
      fun _ _ (secA, b, x, y, ()) =>
        .let_ (op1 (.declassify .bool) (.var b)) fun (pubB, ()) =>
        .group (sig := [[]])
          (fun _ => .cons (fun () =>
            .let_ (op2 (.add i64) (.var y) (.imm 9#64)) fun (y1, ()) =>
            .ret (.var y1, ())) .nil)
          (fun (joinF, ()) =>
            .jnz (.var pubB)
              (.jnz (.var secA) (.ret (.var x, ())) (.jump joinF ()))
              (.jump joinF ())) := by
  t_kernel_rfl

/-! ### 2.3 `ctScanToIndexedLoadPublic` Positive Firing Test (4-Entry CT Table Scan) -/

/-- 4-entry constant-time linear memory table scan over `i64` entries at `base + 8*j` (`j = 0..3`)
using a `declassify`ed index `pubIdx`. -/
def pubCtScan4Fn : Func [i64, i64] [i64] :=
  fun _ _ (base, idx, ()) =>
    .let_ (op1 (.declassify i64) (.var idx)) fun (pubIdx, ()) =>
    .load i64 (.var base) fun v0 =>
    .let_ (op2 (.add i64) (.var base) (.imm 8#64)) fun (a1, ()) =>
    .load i64 (.var a1) fun v1 =>
    .let_ (op2 (.eq i64) (.var pubIdx) (.imm 1#64)) fun (e1, ()) =>
    .let_ (op3 (.select i64) (.var e1) (.var v1) (.var v0)) fun (acc1, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 16#64)) fun (a2, ()) =>
    .load i64 (.var a2) fun v2 =>
    .let_ (op2 (.eq i64) (.var pubIdx) (.imm 2#64)) fun (e2, ()) =>
    .let_ (op3 (.select i64) (.var e2) (.var v2) (.var acc1)) fun (acc2, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 24#64)) fun (a3, ()) =>
    .load i64 (.var a3) fun v3 =>
    .let_ (op2 (.eq i64) (.var pubIdx) (.imm 3#64)) fun (e3, ()) =>
    .let_ (op3 (.select i64) (.var e3) (.var v3) (.var acc2)) fun (acc3, ()) =>
    .ret (.var acc3, ())

theorem pubCtScan4Fn_fires_to_single_indexed_load :
    ctScanToIndexedLoadPublicFlat .portable [i64, i64] (reifyFunc pubCtScan4Fn) =
      .let_ ⟨.declassify i64, (.var 0, ())⟩
        (emitIndexedLoad i64 (.var 2) (.var 0) 4 (.ret (.var 0, ()))) := by
  t_kernel_rfl

/-! ## 3. Negative Secret-Refusal Tests (All 3 Passes Refuse Un-Declassified Secrets!) -/

/-- Un-declassified secret `select`: `selectToBranchPublic` and `OptPublic` REFUSE to fire! -/
def secSelectFn : Func [.bool, i64, i64] [i64] :=
  fun _ _ (secC, a, b, ()) =>
    .let_ (op3 (.select i64) (.var secC) (.var a) (.var b)) fun (r, ()) =>
    .ret (.var r, ())

theorem secSelectFn_refused_by_selectToBranchPublic :
    selectToBranchPublicFlat .portable [.bool, i64, i64] (reifyFunc secSelectFn) =
      reifyFunc secSelectFn := by t_kernel_rfl

theorem secSelectFn_refused_by_optPublic :
    reifyFunc (secSelectFn.optPublic .portable) = reifyFunc secSelectFn := by t_kernel_rfl

/-- Un-declassified secret `or`: `boolShortcircuitPublic` and `OptPublic` REFUSE to fire! -/
def secOrJnzFn : Func [.bool, .bool, i64, i64] [i64] :=
  fun _ _ (secA, secB, x, y, ()) =>
    .let_ (op2 (.or .bool) (.var secA) (.var secB)) fun (w, ()) =>
    .jnz (.var w) (.ret (.var x, ())) (.ret (.var y, ()))

theorem secOrJnzFn_refused_by_boolShortcircuitPublic :
    boolShortcircuitPublicFlat .portable [.bool, .bool, i64, i64] (reifyFunc secOrJnzFn) =
      reifyFunc secOrJnzFn := by t_kernel_rfl

theorem secOrJnzFn_refused_by_optPublic :
    reifyFunc (secOrJnzFn.optPublic .portable) = reifyFunc secOrJnzFn := by t_kernel_rfl

/-- Un-declassified secret 4-entry CT table scan: `ctScanToIndexedLoadPublic` and `OptPublic`
REFUSE to fire! -/
def secCtScan4Fn : Func [i64, i64] [i64] :=
  fun _ _ (base, secIdx, ()) =>
    .load i64 (.var base) fun v0 =>
    .let_ (op2 (.add i64) (.var base) (.imm 8#64)) fun (a1, ()) =>
    .load i64 (.var a1) fun v1 =>
    .let_ (op2 (.eq i64) (.var secIdx) (.imm 1#64)) fun (e1, ()) =>
    .let_ (op3 (.select i64) (.var e1) (.var v1) (.var v0)) fun (acc1, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 16#64)) fun (a2, ()) =>
    .load i64 (.var a2) fun v2 =>
    .let_ (op2 (.eq i64) (.var secIdx) (.imm 2#64)) fun (e2, ()) =>
    .let_ (op3 (.select i64) (.var e2) (.var v2) (.var acc1)) fun (acc2, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 24#64)) fun (a3, ()) =>
    .load i64 (.var a3) fun v3 =>
    .let_ (op2 (.eq i64) (.var secIdx) (.imm 3#64)) fun (e3, ()) =>
    .let_ (op3 (.select i64) (.var e3) (.var v3) (.var acc2)) fun (acc3, ()) =>
    .ret (.var acc3, ())

theorem secCtScan4Fn_refused_by_ctScanToIndexedLoadPublic :
    ctScanToIndexedLoadPublicFlat .portable [i64, i64] (reifyFunc secCtScan4Fn) =
      reifyFunc secCtScan4Fn := by t_kernel_rfl

theorem secCtScan4Fn_refused_by_optPublic :
    reifyFunc (secCtScan4Fn.optPublic .portable) = reifyFunc secCtScan4Fn := by t_kernel_rfl

/-- Negative impossibility proof (Gap 1): an un-gated `boolShortcircuit` pass that short-circuits
`secOrJnzFn` on un-declassified secrets `(secA, secB)` is provably rejected by `PassLeakRefines`!
When `(secA, secB) ∈ {(true, false), (false, true)}`, `secA || secB` is publicly `true` (so source
emits `[.branch true, .retFn]`), whereas short-circuiting emits `[.branch true, .retFn]` vs
`[.branch false, .branch true, .retFn]`, leaking `secA`! -/
def leakyShortcircuitOrFn : Func [.bool, .bool, i64, i64] [i64] :=
  fun _ _ (secA, secB, x, y, ()) =>
    .jnz (.var secA)
      (.ret (.var x, ()))
      (.jnz (.var secB) (.ret (.var x, ())) (.ret (.var y, ())))

def badUngatedShortcircuitPass {as rs : List Ty} (f : Func as rs) : Func as rs :=
  if h : as = [.bool, .bool, i64, i64] ∧ rs = [i64] then
    h.1 ▸ h.2 ▸ leakyShortcircuitOrFn
  else f

theorem secOrJnzFn_wf : secOrJnzFn.Wf := by t_wf_reify

theorem secOrJnzFn_true_pair_isSmoothCT (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := BitVec 64 × BitVec 64) (Sec := Bool × Bool) prof Γ secOrJnzFn
      (fun (x, y) (sA, sB) => (sA, sB, x, y, ()))
      (fun _ _ => m₀)
      (fun _ (sA, sB) => (sA || sB) = true)
      (fun (x, _) _ (r, ()) m' => r = x ∧ m' = m₀)
      (fun _ => [.branch true, .retFn]) := by
  rintro ⟨x, y⟩ ⟨sA, sB⟩ tr₀ hv
  dsimp only at hv
  dsimp only [Func.wpCt, Func.wpGen, secOrJnzFn, wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val,
    lift2, ObsSem.ctDefault, OpCode.leakEvents]
  refine ⟨fun _ => ⟨⟨rfl, rfl⟩,
      by simp only [hv, List.nil_append, List.append_assoc, List.singleton_append]⟩,
    fun hf => absurd hv (by rw [hf]; decide)⟩

theorem neg_badUngatedShortcircuitPass_not_passLeakRefines (prof : DoitProfile) :
    ¬ PassLeakRefines prof badUngatedShortcircuitPass := by
  have hct := secOrJnzFn_true_pair_isSmoothCT prof WpEnvG.empty (∅ : Mem 64)
  refine secret_cannot_leak_eq WpEnvG.empty_ctWf secOrJnzFn_wf (fun _ => id) hct
    (pub := (10#64, 20#64)) (sec₁ := (true, false)) (sec₂ := (false, true)) rfl rfl
    (L₁ := [.branch true, .retFn]) (L₂ := [.branch false, .branch true, .retFn])
    (by decide) ?_ ?_
  · intro L h
    change leakyShortcircuitOrFn.wpCt prof _ _ _ _ _ _ at h
    dsimp only [Func.wpCt, Func.wpGen, leakyShortcircuitOrFn, wpGen, vals, Arg.val,
      ObsSem.ctDefault] at h
    exact (h.1 rfl).2.symm
  · intro L h
    change leakyShortcircuitOrFn.wpCt prof _ _ _ _ _ _ at h
    dsimp only [Func.wpCt, Func.wpGen, leakyShortcircuitOrFn, wpGen, vals, Arg.val,
      ObsSem.ctDefault] at h
    have h2 := (h.2 rfl).1 rfl
    simpa using h2.2.symm

/-! ## 4. End-to-End Composed `Func.optPublic` `IsSmoothCT` & 2-Run Noninterference Preservation -/

/-- Mixed secret+public kernel combining:
1. `pubX = declassify i64 x` → `q = pubX + 7#64`,
2. `pubC = declassify .bool c` → `select i64 pubC q 42#64` (rewritten to `.jnz` `.group` join!),
3. un-declassified secret `select i64 secBit secA secB` (kept 100% branchless CT!),
returning `pubBranchRes ^^^ secMask`. -/
def mixedCtAndPublicKernel : Func [i64, .bool, .bool, i64, i64] [i64] :=
  fun _ _ (x, c, secBit, secA, secB, ()) =>
    .let_ (op1 (.declassify i64) (.var x)) fun (pubX, ()) =>
    .let_ (op2 (.add i64) (.var pubX) (.imm 7#64)) fun (q, ()) =>
    .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
    .let_ (op3 (.select i64) (.var pubC) (.var q) (.imm 42#64)) fun (pubSel, ()) =>
    .let_ (op3 (.select i64) (.var secBit) (.var secA) (.var secB)) fun (secSel, ()) =>
    .let_ (op2 (.xor i64) (.var pubSel) (.var secSel)) fun (out, ()) =>
    .ret (.var out, ())

theorem mixedCtAndPublicKernel_wf : mixedCtAndPublicKernel.Wf := by t_wf_reify

theorem mixedCtAndPublicKernel_optPublic_ast :
    mixedCtAndPublicKernel.optPublic .portable =
      fun _ _ (x, c, secBit, secA, secB, ()) =>
        .let_ (op1 (.declassify i64) (.var x)) fun (pubX, ()) =>
        .let_ (op2 (.add i64) (.var pubX) (.imm 7#64)) fun (q, ()) =>
        .let_ (op1 (.declassify .bool) (.var c)) fun (pubC, ()) =>
        .group (sig := [[i64]])
          (fun _ => .cons (fun (pubSel, ()) =>
            .let_ (op3 (.select i64) (.var secBit) (.var secA) (.var secB)) fun (secSel, ()) =>
            .let_ (op2 (.xor i64) (.var pubSel) (.var secSel)) fun (out, ()) =>
            .ret (.var out, ())) .nil)
          (fun (joinLbl, ()) =>
            .jnz (.var pubC) (.jump joinLbl (.var q, ())) (.jump joinLbl (.imm 42#64, ()))) := by
  t_kernel_rfl

theorem mixedCtAndPublicKernel_isSmoothCT (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := BitVec 64 × Bool) (Sec := Bool × BitVec 64 × BitVec 64)
      prof Γ mixedCtAndPublicKernel
      (fun (x, c) (sb, sa, sc) => (x, c, sb, sa, sc, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun (x, c) (sb, sa, sc) (r, ()) m' =>
        r = ((if c then x + 7#64 else 42#64) ^^^ (if sb then sa else sc)) ∧ m' = m₀)
      (fun (x, c) =>
        [.publicVal i64 (toBits i64 x), .publicVal .bool (toBits .bool c), .retFn]) := by
  rintro ⟨x, c⟩ ⟨sb, sa, sc⟩ tr₀ _
  dsimp only [Func.wpCt, Func.wpGen, mixedCtAndPublicKernel, wpGen, op1, op2, op3, Op.wp,
    OpCode.wp, vals, Arg.val, lift2, ObsSem.ctDefault, OpCode.leakEvents]
  exact ⟨⟨rfl, rfl⟩, by simp⟩

/-- **Headline End-to-End Preservation (`mixedCtAndPublicKernel_compiled_isSmoothCT`)**:
`mixedCtAndPublicKernel.optPublic prof` preserves `Func.IsSmoothCT` even though it replaced
the `pubC` `.select` with `.jnz`! -/
theorem mixedCtAndPublicKernel_compiled_isSmoothCT (prof : DoitProfile) (m₀ : Mem 64) :
    ∃ σ : LeakTrace → LeakTrace,
      Func.IsSmoothCT (Pub := BitVec 64 × Bool) (Sec := Bool × BitVec 64 × BitVec 64)
        prof (WpEnvG.empty.mapLeak (fun _ => id))
        (mixedCtAndPublicKernel.optPublic prof)
        (fun (x, c) (sb, sa, sc) => (x, c, sb, sa, sc, ()))
        (fun _ _ => m₀)
        (fun _ _ => True)
        (fun (x, c) (sb, sa, sc) (r, ()) m' =>
          r = ((if c then x + 7#64 else 42#64) ^^^ (if sb then sa else sc)) ∧ m' = m₀)
        (σ ∘ fun (x, c) =>
          [.publicVal i64 (toBits i64 x), .publicVal .bool (toBits .bool c), .retFn]) :=
  PassLeakRefines.preserves_isSmoothCT (Func.optPublic_passLeakRefines prof)
    WpEnvG.empty_ctWf mixedCtAndPublicKernel_wf (fun _ => id)
    (mixedCtAndPublicKernel_isSmoothCT prof WpEnvG.empty m₀)

/-- **Compiled 2-Run Noninterference (`mixedCtAndPublicKernel_compiled_noninterference`)**:
for any two secret triples `sec₁, sec₂` under the same `(x, c)`, `mixedCtAndPublicKernel.optPublic`
emits the exact same `LeakTrace` `L` while satisfying its functional specification! -/
theorem mixedCtAndPublicKernel_compiled_noninterference (prof : DoitProfile) (m₀ : Mem 64)
    (pub : BitVec 64 × Bool) (sec₁ sec₂ : Bool × BitVec 64 × BitVec 64) :
    ∃ L : LeakTrace,
      (mixedCtAndPublicKernel.optPublic prof).wpCt prof (WpEnvG.empty.mapLeak (fun _ => id))
        (pub.1, pub.2, sec₁.1, sec₁.2.1, sec₁.2.2, ()) m₀ []
        (fun (r, ()) m' tr' =>
          (r = ((if pub.2 then pub.1 + 7#64 else 42#64) ^^^
            (if sec₁.1 then sec₁.2.1 else sec₁.2.2)) ∧ m' = m₀) ∧ tr' = L)
        (fun _ _ _ _ _ => False) ∧
      (mixedCtAndPublicKernel.optPublic prof).wpCt prof (WpEnvG.empty.mapLeak (fun _ => id))
        (pub.1, pub.2, sec₂.1, sec₂.2.1, sec₂.2.2, ()) m₀ []
        (fun (r, ()) m' tr' =>
          (r = ((if pub.2 then pub.1 + 7#64 else 42#64) ^^^
            (if sec₂.1 then sec₂.2.1 else sec₂.2.2)) ∧ m' = m₀) ∧ tr' = L)
        (fun _ _ _ _ _ => False) := by
  have h := PassLeakRefines.smoothCT_noninterference (Func.optPublic_passLeakRefines prof)
    WpEnvG.empty_ctWf mixedCtAndPublicKernel_wf (fun _ => id)
    (mixedCtAndPublicKernel_isSmoothCT prof WpEnvG.empty m₀)
    (pub := pub) (sec₁ := sec₁) (sec₂ := sec₂) trivial trivial []
  simpa only [List.nil_append] using h

/-! ## 5. `#assert_std3` Assurance Audit (`<= std3` Across `PublicFlow` & `OptPublic`) -/

-- `LeanQbe.T.CT.PublicFlow`
#assert_std3 LeanQbe.T.OpCode.wp_evalDet_of_isDeterministic
#assert_std3 LeanQbe.T.OpCode.leakEvents_singleton_of_not_isZeroLeak
#assert_std3 LeanQbe.T.CT.inferPublicPlan_valid
#assert_std3 LeanQbe.T.CT.PublicFlow_evalPubArg_sound
#assert_std3 LeanQbe.T.CT.PublicFlow_evalPubArgs_sound
#assert_std3 LeanQbe.T.CT.stepLetRecon_sound
#assert_std3 LeanQbe.T.CT.TraceRecon.unique
#assert_std3 LeanQbe.T.CT.reconstructPublic
#assert_std3 LeanQbe.T.CT.reconstructPublic_spec
#assert_std3 LeanQbe.T.CT.PublicFlow.sound
#assert_std3 LeanQbe.T.CT.PublicFlow.sound_two_runs
#assert_std3 LeanQbe.T.CT.GroupLabelInv.resolve
#assert_std3 LeanQbe.T.CT.denote_collapseTFlat

-- `LeanQbe.T.CT.OptPublic`
#assert_std3 LeanQbe.T.CT.SimSuffix.unique
#assert_std3 LeanQbe.T.CT.emitSelectBranch_wpCt
#assert_std3 LeanQbe.T.CT.emitShortcircuitPublic_wpCt
#assert_std3 LeanQbe.T.CT.matchCtScanRoot?_wpCt
#assert_std3 LeanQbe.T.CT.emitIndexedLoad_wpCt
#assert_std3 LeanQbe.T.CT.optPublicWith_wf
#assert_std3 LeanQbe.T.CT.optPublicWith_passLeakRefines
#assert_std3 LeanQbe.T.CT.selectToBranchPublic_wf
#assert_std3 LeanQbe.T.CT.selectToBranchPublic_passLeakRefines
#assert_std3 LeanQbe.T.CT.boolShortcircuitPublic_wf
#assert_std3 LeanQbe.T.CT.boolShortcircuitPublic_passLeakRefines
#assert_std3 LeanQbe.T.CT.ctScanToIndexedLoadPublic_wf
#assert_std3 LeanQbe.T.CT.ctScanToIndexedLoadPublic_passLeakRefines
#assert_std3 LeanQbe.T.CT.OptPublic_wf
#assert_std3 LeanQbe.T.CT.OptPublic_passLeakRefines
#assert_std3 LeanQbe.T.Func.selectToBranchPublic_passLeakRefines
#assert_std3 LeanQbe.T.Func.boolShortcircuitPublic_passLeakRefines
#assert_std3 LeanQbe.T.Func.ctScanToIndexedLoadPublic_passLeakRefines
#assert_std3 LeanQbe.T.Func.optPublic_wf
#assert_std3 LeanQbe.T.Func.optPublic_passLeakRefines

-- `CtOptPublicTest`
#assert_std3 pubVsSecLanesFn_publicReturnMask
#assert_std3 flowSensitiveAddrLeakFn_publicReturnMask
#assert_std3 loopPubCounterSecAccFn_publicReturnMask
#assert_std3 twoOutPubSecFn_two_runs_agree_on_public
#assert_std3 pubSelectFn_fires_to_jnz
#assert_std3 pubSelectNonTermFn_fires_to_group_join
#assert_std3 pubOrJnzFn_fires_shortcircuit
#assert_std3 pubAndCommutedJnzFn_fires_commuted_group_join
#assert_std3 pubCtScan4Fn_fires_to_single_indexed_load
#assert_std3 secSelectFn_refused_by_selectToBranchPublic
#assert_std3 secSelectFn_refused_by_optPublic
#assert_std3 secOrJnzFn_refused_by_boolShortcircuitPublic
#assert_std3 secOrJnzFn_refused_by_optPublic
#assert_std3 secCtScan4Fn_refused_by_ctScanToIndexedLoadPublic
#assert_std3 secCtScan4Fn_refused_by_optPublic
#assert_std3 neg_badUngatedShortcircuitPass_not_passLeakRefines
#assert_std3 mixedCtAndPublicKernel_optPublic_ast
#assert_std3 mixedCtAndPublicKernel_isSmoothCT
#assert_std3 mixedCtAndPublicKernel_compiled_isSmoothCT
#assert_std3 mixedCtAndPublicKernel_compiled_noninterference

end LeanQbeTest.T.CtOptPublicTest
end
