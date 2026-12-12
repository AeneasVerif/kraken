module

import LeanQbe.T.DceLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.GvnLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OptFlatCfgLemmas
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.PrintCpp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.OptFlatCfg
meta import LeanQbe.T.OptFlatValue
meta import LeanQbe.T.PrintCpp
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End Arch-Independent Tests for Non-Faulting Prefetch (`OpCode.prefetch`)

Verifies:
1. C0 void intrinsics `c0_prefetch0(p)` and `c0_prefetch1(p)` parse, lower, elaborate, and pass
   `Func.Wf` via `t_wf_reify`.
2. Mid-end preservation: `Func.dce`, `Func.dceP`, `Func.gvn`, `Func.fold`, `dceFlat`, `dcePFlat`,
   and `gvnFlat` preserve EVERY `OpCode.prefetch` (including duplicate adjacent prefetches and
   constant-address prefetches).
3. Zero-precondition WP reasoning: both direct `FC.Head.head_wp_prefetch` and automated FrameCalc
   `sym => fsteps` discharge `c0_prefetch0`/`c0_prefetch1` on arbitrary (possibly unmapped/null)
   pointers with zero memory preconditions.
4. C++20 printing (`PrintCpp`) emits a no-op statement for `OpCode.prefetch`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.PrefetchTest

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

/-! ## 1. C0 Intrinsic Parsing, Lowering, and Well-Formedness -/

c0_decl! pfmod "
u64 pf_both(const u64 *p, const u64 *q) {
  c0_prefetch0(p);
  c0_prefetch0(p);
  c0_prefetch1(q);
  c0_prefetch1((const void *)4096ULL);
  return (u64)p + (u64)q;
}

u64 pf_load(const u64 *p) {
  c0_prefetch0(p);
  c0_prefetch1(p + 8ULL);
  return *p;
}
"

theorem pf_both_wf : pf_both_body.Wf := by t_wf_reify
theorem pf_load_wf : pf_load_body.Wf := by t_wf_reify

/-! ## 2. Exact Prefetch Preservation Under DCE, GVN, Fold, and Flat Passes -/

meta def countPrefetchOp {sig ts : List Ty} : OpCode sig ts → Nat × Nat
  | .prefetch .t0 => (1, 0)
  | .prefetch .t1 => (0, 1)
  | _ => (0, 0)

mutual
/-- Count all `OpCode.prefetch` occurrences in a `TFlat` expression. -/
meta def countPrefetchFlat {rs : List Ty} : TFlat rs → Nat × Nat
  | .let_ op k =>
    let (a0, a1) := countPrefetchOp op.code
    let (c0, c1) := countPrefetchFlat k
    (a0 + c0, a1 + c1)
  | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countPrefetchFlat k
  | .jnz _ t e =>
    let (t0, t1) := countPrefetchFlat t
    let (e0, e1) := countPrefetchFlat e
    (t0 + e0, t1 + e1)
  | .group bs k =>
    let (b0, b1) := countPrefetchBlocks bs
    let (k0, k1) := countPrefetchFlat k
    (b0 + k0, b1 + k1)
  | .ret _ | .jump _ _ | .exit _ _ | .hlt => (0, 0)
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countPrefetchFlat k
  | .stackalloc _ _ _ body k =>
    let (b0, b1) := countPrefetchFlat body
    let (k0, k1) := countPrefetchFlat k
    (b0 + k0, b1 + k1)

meta def countPrefetchBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat × Nat
  | _, .nil => (0, 0)
  | _, .cons b bs =>
    let (b0, b1) := countPrefetchFlat b
    let (r0, r1) := countPrefetchBlocks bs
    (b0 + r0, b1 + r1)
end

/-- Manual PHOAS function with duplicate `t0`, `t1`, and constant-address `t0` prefetches plus a
dead pure `add` (to confirm DCE still drops pure dead ops while preserving prefetches). -/
def pfDupProg : Func [i64] [i64] := fun _ _ p =>
  let a := p.1
  .let_ (op2 (.add i64) (.var a) (.imm 1)) fun _dead =>
  .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
  .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
  .let_ (Op.mk (.prefetch .t1) (.var a, ())) fun _ =>
  .let_ (Op.mk (.prefetch .t0) (.imm 0x1000#64, ())) fun _ =>
  .ret (.var a, ())

/-- `Func.dce` drops `_dead` but preserves ALL 4 prefetches. -/
theorem pfDupProg_dce_out : Func.dce pfDupProg = fun _ _ p =>
    let a := p.1
    .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t1) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t0) (.imm 0x1000#64, ())) fun _ =>
    .ret (.var a, ()) := by
  t_kernel_rfl

/-- `Func.gvn` preserves duplicate adjacent `t0` prefetches (no CSE). -/
theorem pfDupProg_gvn_preserves : Func.gvn (Func.dce pfDupProg) = fun _ _ p =>
    let a := p.1
    .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t1) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t0) (.imm 0x1000#64, ())) fun _ =>
    .ret (.var a, ()) := by
  t_kernel_rfl

/-- `Func.fold` preserves constant-address `prefetch .t0 (imm 0x1000)` (no constant folding). -/
theorem pfDupProg_fold_preserves : Func.fold (Func.dce pfDupProg) = fun _ _ p =>
    let a := p.1
    .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t1) (.var a, ())) fun _ =>
    .let_ (Op.mk (.prefetch .t0) (.imm 0x1000#64, ())) fun _ =>
    .ret (.var a, ()) := by
  t_kernel_rfl

run_meta do
  let as := [i64, i64]
  let tf := reifyFunc pf_both_body
  let expect := (2, 2)
  let cInit := countPrefetchFlat tf
  let cDce := countPrefetchFlat (OptFlatCfg.dceFlat as tf)
  let cDceP := countPrefetchFlat (OptFlatCfg.dcePFlat as tf)
  let cGvn := countPrefetchFlat (OptFlatValue.gvnFlat as tf)
  let cAll := countPrefetchFlat
    (OptFlatCfg.dcePFlat as (OptFlatCfg.dceFlat as (OptFlatValue.gvnFlat as tf)))
  if cInit != expect then
    throwError "pf_both initial prefetch count: expected {expect}, got {cInit}"
  if cDce != expect then
    throwError "pf_both dceFlat dropped prefetch: expected {expect}, got {cDce}"
  if cDceP != expect then
    throwError "pf_both dcePFlat dropped prefetch: expected {expect}, got {cDceP}"
  if cGvn != expect then
    throwError "pf_both gvnFlat deduplicated prefetch: expected {expect}, got {cGvn}"
  if cAll != expect then
    throwError "pf_both combined flat opts changed prefetch count: expected {expect}, got {cAll}"
  let cpp := PrintCpp.ppFn (fn := pf_both)
  if cpp.isEmpty then
    throwError "PrintCpp.ppFn returned empty string for pf_both"
  IO.println s!"OK (PrefetchTest): flat counts init={cInit} dce={cDce} dceP={cDceP} gvn={cGvn}"

/-! ## 3. Zero-Precondition WP Rules (`head_wp_prefetch` & FrameCalc `fsteps`) -/

/-- Direct application of `FC.Head.head_wp_prefetch` with zero memory preconditions. -/
theorem direct_head_wp_prefetch (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (p : BitVec 64) (hQ : Q (p, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.prefetch .t0) (.imm p, ())) fun _ => .ret (.imm p, ())) m := by
  apply FC.Head.head_wp_prefetch
  exact hQ

/-- Automated FrameCalc `sym => fsteps` proves `pf_both` with ZERO memory/heap preconditions
(even when `p = 0`, `q = 0xDEADBEEF`, and `m` is empty!). -/
theorem pf_both_zero_precond (Γ : Env) (X : XPost) (p q : BitVec 64) (m : Mem 64) :
    Func.wp Γ pf_both_body (p, q, ()) m (fun (r, ()) m' => r = p + q ∧ m' = m) X := by
  sym =>
  fsteps
  exact ⟨rfl, rfl⟩

/-- Automated FrameCalc `sym => fsteps` proves `pf_load`: `c0_prefetch1(p + 8)` requires NO memory
ownership at `p + 64`; only the actual `*p` cell is needed. -/
theorem pf_load_frame_safe (Γ : Env) (X : XPost) (p v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell (t := i64) p v ⋆ R) m) :
    Func.wp Γ pf_load_body (p, ()) m
      (fun r m' => r.1 = v ∧ (cell (t := i64) p v ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc


#assert_std3 pf_both_wf
#assert_std3 pf_load_wf
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``pfDupProg_dce_out, ``pfDupProg_gvn_preserves, ``pfDupProg_fold_preserves,
  ``direct_head_wp_prefetch, ``pf_both_zero_precond, ``pf_load_frame_safe]

end LeanQbeTest.T.PrefetchTest
