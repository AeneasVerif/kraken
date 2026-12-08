module

import LeanQbe.T.OptLemmas
import LeanQbe.T.MainInline
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Examples.UnionFind
import LeanQbe.T.Examples.UnionFindLemmas
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.CopyWiden

/-!
# Tests of `LeanQbe.T.Opt`

Exercises the `Fold → Copy → Gvn → Fold → Dce` optimization pipeline and staged mid-end passes:
- Baseline `prog`: constant fold + CSE (`opt_prog_out`, `prog_opt_wf`, `prog_opt_spec`),
- Multi-pass synergy (`synergyProg`): constant fold → `mkpair`/`unpair` projection forwarding →
  GVN deduplication → second-pass self-subtraction fold (`sub x1 x2 → 0`) → dead code cleanup
  collapsing an entire chain down to `ret 0`,
- Combined vector (`v4i32`), multi-result (`addc`), `load`/`store` effect preservation, and
  `group` loop optimization (`fullOptProg`),
- Kernel evaluation (`t_kernel_rfl`), well-formedness (`t_wf_reify`, `Func.opt_wf`), and WP
  refinement (`Func.opt_spec`).
-/

set_option autoImplicit false

section

namespace LeanQbe.T.OptTest

open LeanQbe.T

/-! ## 1. Baseline `prog` (constant fold + CSE) -/

/-- `x = add 1 2; y = add a x; z = add a 3; ret [y, z]`: folding exposes the common subexpression,
and DCE removes the unused `x`. -/
def prog : Func [i64] [i64, i64] := fun _ _ p =>
  let a := p.1
  .let_ (op2 (.add i64) (.imm 1) (.imm 2)) fun x =>
  .let_ (op2 (.add i64) (.var a) (.var x.1)) fun y =>
  .let_ (op2 (.add i64) (.var a) (.imm 3)) fun z =>
  .ret (.var y.1, .var z.1, ())

theorem opt_prog_out : Func.opt prog = fun _ _ p =>
    .let_ (op2 (.add i64) (.var p.1) (.imm 3)) fun y =>
    .ret (.var y.1, .var y.1, ()) := by
  t_kernel_rfl

theorem prog_wf : prog.Wf := by t_wf_reify

theorem opt_prog_wf : (Func.opt prog).Wf := Func.opt_wf prog_wf

theorem prog_opt_spec (Γ : Env) (a : BitVec 64) (m : Mem 64) :
    Func.spec Γ (Func.opt prog) (a, ()) m
      (fun (r0, r1, ()) m' => r0 = a + 3#64 ∧ r1 = a + 3#64 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.opt_spec prog_wf
  dsimp only [Func.spec, Func.wp, prog, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift1, lift2, lift3, Closed]
  simp

/-! ## 2. Five-pass synergy (`Fold → Copy → Gvn → Fold → Dce`) -/

/-- `c = add 10 20` (`30`) → `p = mkpair a c` → `u, v = unpair p` (`Copy`: `a, 30`) →
`x1 = add u v; x2 = add a 30` (`Gvn`: share `x1`) → `d = sub x1 x2` (second `Fold`: `0`) →
`Dce`: drops unused `p`, `x1`, collapsing the entire function to `ret 0`. -/
def synergyProg : Func [i64] [i64] := fun _ _ p =>
  let a := p.1
  .let_ (op2 (.add i64) (.imm 10) (.imm 20)) fun c =>
  .let_ (op2 (.mkpair i64 i64) (.var a) (.var c.1)) fun pr =>
  .let_ (op1 (.unpair i64 i64) (.var pr.1)) fun uv =>
  .let_ (op2 (.add i64) (.var uv.1) (.var uv.2.1)) fun x1 =>
  .let_ (op2 (.add i64) (.var a) (.imm 30)) fun x2 =>
  .let_ (op2 (.sub i64) (.var x1.1) (.var x2.1)) fun d =>
  .ret (.var d.1, ())

theorem opt_synergyProg_out : Func.opt synergyProg = fun _ _ _ =>
    .ret (.imm 0, ()) := by
  t_kernel_rfl

theorem synergyProg_wf : synergyProg.Wf := by t_wf_reify

theorem opt_synergyProg_wf : (Func.opt synergyProg).Wf := Func.opt_wf synergyProg_wf

theorem synergyProg_opt_spec (Γ : Env) (a : BitVec 64) (m : Mem 64) :
    Func.spec Γ (Func.opt synergyProg) (a, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.opt_spec synergyProg_wf
  dsimp only [Func.spec, Func.wp, synergyProg, wp, Op.wp, OpCode.wp, op1, op2, vals, Arg.val,
    lift1, lift2, lift3, Closed]
  simp [BitVec.sub_self]

/-! ## 3. End-to-end vector, multi-result, memory, and `group` pipeline test -/

def fullOptProg : Func [i64, i64, v4i32] [i64, v4i32] := fun _ _ p =>
  let a := p.1
  let ptr := p.2.1
  let v := p.2.2.1
  .let_ (op2 (.xor v4i32) (.var v) (.imm ((0#32, 0#32), (0#32, 0#32)))) fun v0 =>
  .let_ (op1 (.copy v4i32) (.var v0.1)) fun v1 =>
  .let_ (op2 (.add v4i32) (.var v1.1) (.imm ((1#32, 1#32), (1#32, 1#32)))) fun _va =>
  .let_ (op2 (.add v4i32) (.var v) (.imm ((1#32, 1#32), (1#32, 1#32)))) fun vb =>
  .let_ (op3 (.addc 64) (.var a) (.imm 0) (.imm false)) fun ac =>
  .group (sig := [[i64]])
    (fun (_blk, ()) =>
      .cons (fun x =>
        .load i64 (.var ptr) fun mval =>
        .let_ (op2 (.mul i64) (.var ac.1) (.imm 8)) fun scaled =>
        .let_ (op2 (.add i64) (.var x.1) (.var scaled.1)) fun sum =>
        .let_ (op2 (.add i64) (.var sum.1) (.var mval)) fun res =>
        .let_ (op2 (.sub i64) (.var x.1) (.imm 99)) fun _dead =>
        .ret (.var res.1, .var vb.1, ()))
      .nil)
    (fun (blk, ()) =>
      .store (.var a) (.var ptr)
        (.jump blk (.var a, ())))

theorem opt_fullOptProg_out : Func.opt fullOptProg = fun _ _ p =>
    let a := p.1
    let ptr := p.2.1
    let v := p.2.2.1
    .let_ (op2 (.add v4i32) (.var v) (.imm ((1#32, 1#32), (1#32, 1#32)))) fun va =>
    .group (sig := [[i64]])
      (fun (_blk, ()) =>
        .cons (fun x =>
          .load i64 (.var ptr) fun mval =>
          .let_ (op2 (.shl i64) (.var a) (.imm 3)) fun scaled =>
          .let_ (op2 (.add i64) (.var x.1) (.var scaled.1)) fun sum =>
          .let_ (op2 (.add i64) (.var sum.1) (.var mval)) fun res =>
          .ret (.var res.1, .var va.1, ()))
        .nil)
      (fun (blk, ()) =>
        .store (.var a) (.var ptr)
          (.jump blk (.var a, ()))) := by
  t_kernel_rfl

theorem fullOptProg_wf : fullOptProg.Wf := by t_wf_reify

theorem opt_fullOptProg_wf : (Func.opt fullOptProg).Wf := Func.opt_wf fullOptProg_wf

/-! ## 4. Post-GVN `Copy` synergy (`Gvn` merges `unpair`s, second `Copy` eliminates `mkpair`) -/

def gvnCopyPairProg : Func [i64.pair i64, i64.pair i64] [i64.pair i64] := fun _ _ p =>
  let a := p.1
  let b := p.2.1
  .let_ (op2 (.add (i64.pair i64)) (.var a) (.var b)) fun p1 =>
  .let_ (op2 (.add (i64.pair i64)) (.var a) (.var b)) fun p2 =>
  .let_ (op1 (.unpair i64 i64) (.var p1.1)) fun xy1 =>
  .let_ (op1 (.unpair i64 i64) (.var p2.1)) fun xy2 =>
  .let_ (op2 (.mkpair i64 i64) (.var xy1.1) (.var xy2.2.1)) fun q =>
  .ret (.var q.1, ())

theorem opt_gvnCopyPairProg_out : Func.opt gvnCopyPairProg = fun _ _ p =>
    .let_ (op2 (.add (i64.pair i64)) (.var p.1) (.var p.2.1)) fun p1 =>
    .ret (.var p1.1, ()) := by
  t_kernel_rfl

theorem gvnCopyPairProg_wf : gvnCopyPairProg.Wf := by t_wf_reify

theorem opt_gvnCopyPairProg_wf : (Func.opt gvnCopyPairProg).Wf := Func.opt_wf gvnCopyPairProg_wf

theorem gvnCopyPairProg_opt_spec (Γ : Env) (a b : BitVec 64 × BitVec 64) (m : Mem 64) :
    Func.spec Γ (Func.opt gvnCopyPairProg) (a, b, ()) m
      (fun (r, ()) m' => r = (a.1 + b.1, a.2 + b.2) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.opt_spec gvnCopyPairProg_wf
  dsimp only [Func.spec, Func.wp, gvnCopyPairProg, wp, Op.wp, OpCode.wp, op1, op2, vals, Arg.val,
    lift1, lift2, lift3, Closed]
  exact ⟨rfl, rfl⟩

/-! ## 5. Real `tqbe` program (`UnionFind`) & 250-instruction full-pipeline scaling -/

theorem uf_find_opt_checkTFlat :
    (Func.opt LeanQbe.T.Examples.UnionFind.find).checkTFlat = true := by
  t_kernel_rfl

theorem uf_unionInline_opt_checkTFlat :
    (Func.opt LeanQbe.T.Examples.UnionFind.unionInline).checkTFlat = true := by
  t_kernel_rfl

theorem uf_find_opt_wf :
    (Func.opt LeanQbe.T.Examples.UnionFind.find).Wf :=
  Func.opt_wf LeanQbe.T.Examples.UnionFind.find_wf

def liveChainGo {V : Ty → Type} {L : List Ty → Type} : Nat → Arg V i64 → Expr V L [i64]
  | 0, acc => .ret (acc, ())
  | n + 1, acc => .let_ (op2 (.add i64) acc (.imm (BitVec.ofNat 64 (n + 1)))) fun y =>
      liveChainGo n (.var y.1)

def scaleLive250 : Func [i64] [i64] := fun _ _ p => liveChainGo 250 (.var p.1)

theorem scaleLive250_opt_out : Func.opt scaleLive250 = scaleLive250 := by
  have hfold : Func.fold scaleLive250 = scaleLive250 := by t_kernel_rfl
  have hcopy : Func.copy scaleLive250 = scaleLive250 := by t_kernel_rfl
  have hgvn  : Func.gvn  scaleLive250 = scaleLive250 := by t_kernel_rfl
  have hdce  : Func.dceP scaleLive250 = scaleLive250 := by t_kernel_rfl
  dsimp only [Func.opt]
  rw [hfold, hcopy, hgvn, hcopy, hfold, hdce]

theorem scaleLive250_opt_wf : (Func.opt scaleLive250).Wf :=
  Func.opt_wf (by t_wf_reify)

/-! ## 6. Staged mid-end pipelines (`Func.earlyOpt`, `Func.lateOpt`, `simplifyGroupFast`) -/

/-- Diamond join (`if x <s y then a + 10 else a - 10`) collapses under `earlyOpt` via
`ifOpt → simplifyGroupFast` and stays collapsed under `lateOpt`. -/
def stagedDiamond : Func [i64, i64, i64] [i64] := fun _ _ (x, y, a, ()) =>
  .let_ (op2 (.cmp .slt i64) (.var x) (.var y)) fun (c, ()) =>
  .group (sig := [[i64]])
    (fun _ => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
    (fun (J, ()) =>
      .jnz (.var c)
        (.let_ (op2 (.add i64) (.var a) (.imm 10)) fun (t, ()) => .jump J (.var t, ()))
        (.let_ (op2 (.sub i64) (.var a) (.imm 10)) fun (e, ()) => .jump J (.var e, ())))

theorem stagedDiamond_earlyOpt_out : Func.earlyOpt stagedDiamond = fun _ _ (x, y, a, ()) =>
    .let_ (op2 (.cmp .slt i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op2 (.add i64) (.var a) (.imm 10)) fun (t, ()) =>
    .let_ (op2 (.sub i64) (.var a) (.imm 10)) fun (e, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var t) (.var e)) fun (s, ()) =>
    .ret (.var s, ()) := by
  t_kernel_rfl

theorem stagedDiamond_lateOpt_out :
    Func.lateOpt (Func.earlyOpt stagedDiamond) = fun _ _ (x, y, a, ()) =>
      .let_ (op2 (.cmp .slt i64) (.var x) (.var y)) fun (c, ()) =>
      .let_ (op2 (.add i64) (.var a) (.imm 10)) fun (t, ()) =>
      .let_ (op2 (.sub i64) (.var a) (.imm 10)) fun (e, ()) =>
      .let_ (op3 (.select i64) (.var c) (.var t) (.var e)) fun (s, ()) =>
      .ret (.var s, ()) := by
  t_kernel_rfl

theorem stagedDiamond_wf : stagedDiamond.Wf := by t_wf_reify

theorem stagedDiamond_earlyOpt_wf : (Func.earlyOpt stagedDiamond).Wf :=
  Func.earlyOpt_wf stagedDiamond_wf

theorem stagedDiamond_lateOpt_wf : (Func.lateOpt (Func.earlyOpt stagedDiamond)).Wf :=
  Func.lateOpt_wf stagedDiamond_earlyOpt_wf

theorem stagedDiamond_earlyLate_spec (Γ : Env) (x y a : BitVec 64) (m : Mem 64) :
    Func.spec Γ (Func.lateOpt (Func.earlyOpt stagedDiamond)) (x, y, a, ()) m
      (fun (r, ()) m' =>
        r = (if BitVec.slt x y then a + 10#64 else a - 10#64) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.lateOpt_spec stagedDiamond_earlyOpt_wf
  apply Func.earlyOpt_spec stagedDiamond_wf
  dsimp only [Func.spec, Func.wp, stagedDiamond, wp, Op.wp, OpCode.wp, op2, vals, Arg.val, liftCmp,
    CmpOp.evalBits, i64, Closed]
  intro ⟨J, ⟨⟩⟩ hJ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hJ.1 (a + 10#64, ()) m ⟨by simp [h], rfl⟩
  · exact hJ.1 (a - 10#64, ()) m ⟨by simp [h], rfl⟩

/-- Post-`Legal` synergy across `divConst` (`x /u 2` -> `lshr 1`), `memLoad` (store-to-load
forwarding), `deadLoadElim` (unused load), and `assumeElim` (`.jnz c _ .hlt`). -/
def lateSynergyProg : Func [i64, i64, .bool] [i64] := fun _ _ (x, ptr, cond, ()) =>
  .store (.var x) (.var ptr)
    (.load i64 (.var ptr) fun v =>
      .load i64 (.var ptr) fun _unused =>
        .let_ (op2 (.udiv 64) (.var v) (.imm 2)) fun (q, ()) =>
          .jnz (.var cond) (.ret (.var q, ())) .hlt)

theorem lateSynergyProg_lateOpt_out : Func.lateOpt lateSynergyProg = fun _ _ (x, ptr, _c, ()) =>
    .store (.var x) (.var ptr)
      (.let_ (op2 (.lshr i64) (.var x) (.imm 1)) fun (q, ()) =>
        .ret (.var q, ())) := by
  t_kernel_rfl

theorem lateSynergyProg_wf : lateSynergyProg.Wf := by t_wf_reify

theorem lateSynergyProg_lateOpt_wf : (Func.lateOpt lateSynergyProg).Wf :=
  Func.lateOpt_wf lateSynergyProg_wf

theorem lateSynergyProg_lateOpt_spec (Γ : Env) (x ptr o : BitVec 64) (cond : Bool)
    (hcond : cond = true) (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 ptr o ⋆ R) m) :
    Func.spec Γ (Func.lateOpt lateSynergyProg) (x, ptr, cond, ()) m
      (fun (r, ()) m' => r = x / 2#64 ∧ (cell64 ptr x ⋆ R) m')
      (fun _ _ _ _ => False) := by
  subst hcond
  apply Func.lateOpt_spec lateSynergyProg_wf
  dsimp only [Func.spec, Func.wp, lateSynergyProg, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift1, lift2, lift3, Closed]
  obtain ⟨hst, hm1⟩ := store_cell64 x hm
  refine ⟨hst, ?_⟩
  have hl : loadVal _ i64 ptr = some x := loadVal_cell64 hm1
  refine ⟨x, hl, x, hl, by decide, ?_⟩
  exact ⟨fun _ => ⟨rfl, hm1⟩, fun h => by cases h⟩

/-- Loop computing invariant clause-literal base `ar + ((zext cref + 3) * 4)` on every iteration
while loading `i32` literals; `Func.lateOpt` folds `* 4` to `<< 2`, hoists the entire address
chain before `.group` via `Func.licm`, and rotates the header test to the bottom via
`Func.loopRotate`. -/
def lateLicmAddrLoop : Func [i64, i32, i64] [i64] := fun _ _ (ar, cref, n, ()) =>
  loop1 (ts := [i64, i64])
    (fun lp (i, acc, ()) =>
      .let_ (op2 (.cmp .eq i64) (.var i) (.imm 0)) fun (z, ()) =>
      .jnz (.var z) (.ret (.var acc, ()))
        (.let_ (op1 (.zext 32 64) (.var cref)) fun (c64, ()) =>
         .let_ (op2 (.add i64) (.var c64) (.imm 3)) fun (c3, ()) =>
         .let_ (op2 (.mul i64) (.var c3) (.imm 4)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ar) (.var off)) fun (base, ()) =>
         .let_ (op2 (.mul i64) (.var i) (.imm 4)) fun (ioff, ()) =>
         .let_ (op2 (.add i64) (.var base) (.var ioff)) fun (ptr, ()) =>
         .load i32 (.var ptr) fun w =>
         .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
         .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
         .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
         .jump lp (.var i', .var acc', ())))
    (fun lp => .jump lp (.var n, .imm 0, ()))

theorem lateLicmAddrLoop_lateOpt_out : Func.lateOpt lateLicmAddrLoop =
    fun _ _ (ar, cref, n, ()) =>
      .group (sig := [[i64]])
        (fun (_, ()) => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
        (fun (exit_lbl, ()) =>
          .let_ (op1 (.zext 32 64) (.var cref)) fun (c64, ()) =>
          .let_ (op2 (.add i64) (.var c64) (.imm 3)) fun (c3, ()) =>
          .let_ (op2 (.shl i64) (.var c3) (.imm 2)) fun (off, ()) =>
          .let_ (op2 (.add i64) (.var ar) (.var off)) fun (base, ()) =>
          .group (sig := [[i64, i64]])
            (fun (lp, ()) => .cons (fun (i, acc, ()) =>
              .let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (ioff, ()) =>
              .let_ (op2 (.add i64) (.var base) (.var ioff)) fun (ptr, ()) =>
              .load i32 (.var ptr) fun w =>
              .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
              .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
              .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
              .let_ (op2 (.cmp .eq i64) (.var i') (.imm 0)) fun (z1, ()) =>
              .jnz (.var z1) (.jump exit_lbl (.var acc', ()))
                (.jump lp (.var i', .var acc', ()))) .nil)
            (fun (lp, ()) =>
              .let_ (op2 (.cmp .eq i64) (.var n) (.imm 0)) fun (z0, ()) =>
              .jnz (.var z0) (.jump exit_lbl (.imm 0, ())) (.jump lp (.var n, .imm 0, ())))) := by
  t_kernel_rfl

theorem lateLicmAddrLoop_wf : lateLicmAddrLoop.Wf := by t_wf_reify

theorem lateLicmAddrLoop_lateOpt_wf : (Func.lateOpt lateLicmAddrLoop).Wf :=
  Func.lateOpt_wf lateLicmAddrLoop_wf

theorem lateLicmAddrLoop_lateOpt_zero_spec (Γ : Env) (ar : BitVec 64) (cref : BitVec 32)
    (m : Mem 64) (X : XPost) :
    Func.spec Γ (Func.lateOpt lateLicmAddrLoop) (ar, cref, 0#64, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ m' = m) X := by
  apply Func.lateOpt_spec lateLicmAddrLoop_wf
  dsimp only [Func.spec, Func.wp, lateLicmAddrLoop]
  refine wp_loop1 _ _
    (fun k (x : Tup Val [i64, i64]) m' => k = 0 ∧ x.1 = 0#64 ∧ x.2.1 = 0#64 ∧ m' = m) ?_ ?_
  · rintro _ _ ⟨i, acc, ⟨⟩⟩ m' _ ⟨_, rfl, rfl, rfl⟩
    dsimp only [wp, Op.wp, OpCode.wp, op2, vals, Arg.val, liftCmp, CmpOp.evalBits, CmpOp.evalBool,
      Ty.hasFloat, i64, Closed]
    constructor
    · intro _
      exact ⟨rfl, rfl⟩
    · intro h
      cases h
  · intro J hJ
    dsimp only [wp, vals, Arg.val, Closed]
    exact hJ 0 (0#64, 0#64, ()) m ⟨rfl, rfl, rfl, rfl⟩

/-! ## 7. Compare-shape canonicalization & `sext`/`zext` compare narrowing -/

/-- Exercises both compare-shape optimizations through `Func.earlyOpt`:
- `x >u 0 → x ≠ 0`, `x ≤u 5 → x <u 6`, `0 <s y → y ≥s 1`, `x <u 0 → false`,
- `cmp .sgt (sext 8 32 b) 0 → cmp .sge i8 b 1` (dropping dead `sext 8 32`),
- `cmp .slt (zext 8 32 u) 10 → cmp .ult i8 u 10` (signed `zext` narrows to unsigned, dropping
  dead `zext 8 32`),
- `cmp .eq (zext 8 32 u) (zext 8 32 v) → cmp .eq i8 u v`. -/
def cmpShapeProg : Func [i64, i32, i8, i8, i8]
    [.bool, .bool, .bool, .bool, .bool, .bool, .bool] := fun _ _ (x, y, b, u, v, ()) =>
  .let_ (op2 (.ugt i64) (.var x) (.imm 0)) fun (c1, ()) =>
  .let_ (op2 (.ule i64) (.var x) (.imm 5)) fun (c2, ()) =>
  .let_ (op2 (.slt i32) (.imm 0) (.var y)) fun (c3, ()) =>
  .let_ (op2 (.ult i64) (.var x) (.imm 0)) fun (c4, ()) =>
  .let_ (op1 (.sext 8 32) (.var b)) fun (sb, ()) =>
  .let_ (op2 (.sgt i32) (.var sb) (.imm 0)) fun (c5, ()) =>
  .let_ (op1 (.zext 8 32) (.var u)) fun (zu, ()) =>
  .let_ (op2 (.slt i32) (.var zu) (.imm 10)) fun (c6, ()) =>
  .let_ (op1 (.zext 8 32) (.var v)) fun (zv, ()) =>
  .let_ (op2 (.eq i32) (.var zu) (.var zv)) fun (c7, ()) =>
  .ret (.var c1, .var c2, .var c3, .var c4, .var c5, .var c6, .var c7, ())

theorem cmpShapeProg_earlyOpt_out : Func.earlyOpt cmpShapeProg =
    fun _ _ (x, y, b, u, v, ()) =>
      .let_ (op2 (.ne i64) (.var x) (.imm 0)) fun (c1, ()) =>
      .let_ (op2 (.ult i64) (.var x) (.imm 6)) fun (c2, ()) =>
      .let_ (op2 (.sge i32) (.var y) (.imm 1)) fun (c3, ()) =>
      .let_ (op2 (.sge i8) (.var b) (.imm 1)) fun (c5, ()) =>
      .let_ (op2 (.ult i8) (.var u) (.imm 10)) fun (c6, ()) =>
      .let_ (op2 (.eq i8) (.var u) (.var v)) fun (c7, ()) =>
      .ret (.var c1, .var c2, .var c3, .imm false, .var c5, .var c6, .var c7, ()) := by
  t_kernel_rfl

theorem cmpShapeProg_wf : cmpShapeProg.Wf := by t_wf_reify

theorem cmpShapeProg_earlyOpt_spec (Γ : Env) (x : BitVec 64) (y : BitVec 32)
    (b u v : BitVec 8) (m : Mem 64) :
    Func.spec Γ (Func.earlyOpt cmpShapeProg) (x, y, b, u, v, ()) m
      (fun (c1, c2, c3, c4, c5, c6, c7, ()) m' =>
        c1 = (0#64).ult x ∧ c2 = x.ule 5#64 ∧ c3 = (0#32).slt y ∧ c4 = false ∧
        c5 = (0#32).slt (b.signExtend 32) ∧ c6 = (u.setWidth 32).slt 10#32 ∧
        c7 = (u.setWidth 32 == v.setWidth 32) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.earlyOpt_spec cmpShapeProg_wf
  dsimp only [Func.spec, Func.wp, cmpShapeProg, wp, Op.wp, OpCode.wp, op1, op2, vals, Arg.val,
    lift1, lift2, lift3, liftCmp, CmpOp.evalBits, i8, i32, i64, Closed]
  simp [BitVec.ult]
  rfl

#assert_std3 LeanQbe.T.Func.renorm_spec
#assert_std3 LeanQbe.T.Func.simplifyGroupFast_spec
#assert_std3 LeanQbe.T.Func.earlyOpt_wf
#assert_std3 LeanQbe.T.Func.earlyOpt_spec
#assert_std3 LeanQbe.T.Func.lateCfg_wf
#assert_std3 LeanQbe.T.Func.lateCfg_spec
#assert_std3 LeanQbe.T.Func.lateOpt_wf
#assert_std3 LeanQbe.T.Func.lateOpt_spec
#assert_std3 stagedDiamond_earlyLate_spec
#assert_std3 lateSynergyProg_lateOpt_spec
#assert_std3 lateLicmAddrLoop_lateOpt_zero_spec
#assert_std3 cmpShapeProg_earlyOpt_spec

/-! ## `Module.optInline` + `MainLemmas` composition check -/

def optInlineLeafBody : Func [i64] [i64] := fun _ _ (x, ()) =>
  .let_ (op2 (.add i64) (.var x) (.imm 1)) fun (y, ()) =>
    .ret (.var y, ())

def optInlineCallerBody : Func [i64] [i64] := fun _ _ (x, ()) =>
  .call "leaf_inc" (as := [i64]) (bs := [i64]) (.var x, ()) fun (y, ()) =>
    .ret (.var y, ())

def optInlineSampleMod : Module :=
  { fns := [
      ⟨"leaf_inc", [i64], [i64], optInlineLeafBody⟩,
      ⟨"caller_inc", [i64], [i64], optInlineCallerBody⟩
    ]
    externs := []
    exits := [] }

theorem optInlineSampleMod_checkAcyclic : optInlineSampleMod.checkAcyclic = true := by
  rfl

theorem optInlineSampleMod_wf : ∀ f ∈ optInlineSampleMod.fns, f.Wf := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · t_wf_reify
  · rcases List.mem_cons.mp hf with rfl | hf
    · t_wf_reify
    · cases hf

theorem optInlineSampleMod_inlined_checkAcyclic :
    (optInlineSampleMod.optInline 40).checkAcyclic = true :=
  Module.optInline_checkAcyclic 40 optInlineSampleMod_checkAcyclic optInlineSampleMod_wf

theorem optInlineSampleMod_inlined_wf :
    ∀ f ∈ (optInlineSampleMod.optInline 40).fns, f.Wf :=
  Module.optInline_wf 40 optInlineSampleMod_checkAcyclic optInlineSampleMod_wf

#assert_std3 LeanQbe.T.Module.optInline_ok
#assert_std3 LeanQbe.T.Module.optInline_checkAcyclic
#assert_std3 LeanQbe.T.Module.optInline_wf
#assert_std3 LeanQbe.T.compile_sound_optInline
#assert_std3 LeanQbe.T.Compiled.fnSpec_optInline
#assert_std3 LeanQbe.T.Compiled.fnSpec_host_optInline
#assert_std3 LeanQbe.T.Compiled.fnSpec_noExit_id_optInline
#assert_std3 optInlineSampleMod_inlined_checkAcyclic

/-! ## 8. Unified Epilogue Merging (`Func.mergeRets`) tests -/

/-- Single-return function (`retCount = 1`): `Func.mergeRets` leaves the function unchanged. -/
def singleRetProg : Func [i64] [i64] := fun _ _ (x, ()) =>
  .let_ (op2 (.add i64) (.var x) (.imm 1)) fun (y, ()) =>
    .ret (.var y, ())

theorem singleRet_rets : tflatRets (reifyFunc singleRetProg) = 1 := by
  rfl

theorem singleRet_mergeRets_eq : Func.mergeRets singleRetProg = singleRetProg := by
  rw [Func.mergeRets_eq]
  rfl

/-- Two-return function (`retCount = 2`): `Func.mergeRets` rewrites into shared exit group. -/
def twoRetProg : Func [i64, .bool] [i64] := fun _ _ (x, c, ()) =>
  .jnz (.var c)
    (.ret (.var x, ()))
    (.let_ (op2 (.add i64) (.var x) (.imm 42)) fun (y, ()) =>
      .ret (.var y, ()))

theorem twoRet_rets : tflatRets (reifyFunc twoRetProg) = 2 := by
  rfl

theorem twoRet_merge_out : Func.mergeRets twoRetProg = fun _ _ (x, c, ()) =>
    .group (sig := [[i64]])
      (fun (_, ()) => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
      (fun (exit_lbl, ()) =>
        .jnz (.var c)
          (.jump exit_lbl (.var x, ()))
          (.let_ (op2 (.add i64) (.var x) (.imm 42)) fun (y, ()) =>
            .jump exit_lbl (.var y, ()))) := by
  t_kernel_rfl

theorem twoRet_wf : twoRetProg.Wf := by t_wf_reify

theorem twoRet_merge_wf : (Func.mergeRets twoRetProg).Wf :=
  Func.mergeRets_wf twoRet_wf

theorem twoRet_src_spec (Γ : Env) (x : BitVec 64) (c : Bool) (m : Mem 64) :
    Func.spec Γ twoRetProg (x, c, ()) m
      (fun (r, ()) m' => r = (if c then x else x + 42#64) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [Func.spec, Func.wp, twoRetProg, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift1, lift2, lift3, Closed]
  cases c <;> simp

theorem twoRet_merge_spec (Γ : Env) (x : BitVec 64) (c : Bool) (m : Mem 64) :
    Func.spec Γ (Func.mergeRets twoRetProg) (x, c, ()) m
      (fun (r, ()) m' => r = (if c then x else x + 42#64) ∧ m' = m)
      (fun _ _ _ _ => False) :=
  Func.mergeRets_spec twoRet_wf (twoRet_src_spec Γ x c m)

/-- Three-return function (`retCount = 3`): `Func.mergeRets` replaces all 3 returns. -/
def threeRetProg : Func [i64, .bool, .bool] [i64] := fun _ _ (x, c1, c2, ()) =>
  .jnz (.var c1)
    (.ret (.imm 1#64, ()))
    (.jnz (.var c2)
      (.ret (.imm 2#64, ()))
      (.ret (.var x, ())))

theorem threeRet_rets : tflatRets (reifyFunc threeRetProg) = 3 := by
  rfl

theorem threeRet_merge_out : Func.mergeRets threeRetProg = fun _ _ (x, c1, c2, ()) =>
    .group (sig := [[i64]])
      (fun (_, ()) => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
      (fun (exit_lbl, ()) =>
        .jnz (.var c1)
          (.jump exit_lbl (.imm 1#64, ()))
          (.jnz (.var c2)
            (.jump exit_lbl (.imm 2#64, ()))
            (.jump exit_lbl (.var x, ())))) := by
  t_kernel_rfl

#assert_std3 LeanQbe.T.Func.mergeRets_wf
#assert_std3 LeanQbe.T.Func.mergeRets_spec

/-! ## 9. `OptConfig` pass gating, `hasSimpGroup`, and multi-round `dceP` -/

/-- Two-join dead-parameter chain (`J1` forwards dead param to `J2` which drops it):
`dcePRounds = 0` only drops `J2`'s dead param, while `dcePRounds = 2` (`OptConfig.o3`)
cascades and drops `J1`'s dead param too. -/
def chainDeadParamProg : Func [.bool, i64, i64] [i64] := fun _ _ (c, live, dead, ()) =>
  .group (sig := [[i64, i64]])
    (fun _ =>
      .cons (fun (l2, _d2, ()) => .ret (.var l2, ())) .nil)
    (fun (j2, ()) =>
      .group (sig := [[i64, i64]])
        (fun _ =>
          .cons (fun (l1, d1, ()) => .jump j2 (.var l1, .var d1, ())) .nil)
        (fun (j1, ()) =>
          .jnz (.var c)
            (.let_ (op2 (.add i64) (.var live) (.imm 1)) fun (l', ()) =>
             .jump j1 (.var l', .var dead, ()))
            (.jump j1 (.var live, .var dead, ()))))

theorem chainDeadParamProg_wf : chainDeadParamProg.Wf := by t_wf_reify

/-- Empty `.group .nil` is detected by `hasSimpGroup` and unwrapped by `Func.simplifyGroupFast`. -/
def emptyGroupProg : Func [i64] [i64] := fun _ _ (x, ()) =>
  .group (sig := []) (fun _ => .nil) (fun _ => .ret (.var x, ()))

theorem emptyGroupProg_hasSimp : hasSimpGroup (reifyFunc emptyGroupProg) = true := rfl

theorem emptyGroupProg_simp_out : Func.simplifyGroupFast emptyGroupProg =
    fun _ _ (x, ()) => .ret (.var x, ()) := by
  t_kernel_rfl

/-- `-O0` (`OptConfig.o0`) preserves `stagedDiamond` without running `ifOpt`. -/
theorem stagedDiamond_o0_hasGroup :
    hasAnyGroup (reifyFunc (Func.earlyOptWith OptConfig.o0 stagedDiamond)) = true := by
  t_kernel_rfl

/-- Default `-O2` (`OptConfig.o2`) collapses `stagedDiamond` via `ifOpt → simplifyGroupFast`. -/
theorem stagedDiamond_o2_noGroup :
    hasAnyGroup (reifyFunc (Func.earlyOptWith OptConfig.o2 stagedDiamond)) = false := by
  t_kernel_rfl

/-- Disabling `ifOpt` keeps the `.group` join intact under `earlyOptWith`. -/
theorem stagedDiamond_noIfOpt_hasGroup :
    hasAnyGroup (reifyFunc (Func.earlyOptWith { ifOpt := false } stagedDiamond)) = true := by
  t_kernel_rfl

/-- `OptConfig.o3` (`dcePRounds := 2`) narrows both `j1` and `j2` in `chainDeadParamProg` when
`simplifyGroup` is disabled so both joins remain visible. -/
theorem chainDeadParamProg_o3_narrow :
    Func.earlyOptWith { OptConfig.o3 with simplifyGroup := false, ifOpt := false }
        chainDeadParamProg =
      fun _ _ (c, live, _dead, ()) =>
        .group (sig := [[i64]])
          (fun _ => .cons (fun (l2, ()) => .ret (.var l2, ())) .nil)
          (fun (j2, ()) =>
            .group (sig := [[i64]])
              (fun _ => .cons (fun (l1, ()) => .jump j2 (.var l1, ())) .nil)
              (fun (j1, ()) =>
                .jnz (.var c)
                  (.let_ (op2 (.add i64) (.var live) (.imm 1)) fun (l', ()) =>
                   .jump j1 (.var l', ()))
                  (.jump j1 (.var live, ())))) := by
  t_kernel_rfl

theorem chainDeadParamProg_o3_spec (Γ : Env) (c : Bool) (live dead : BitVec 64) (m : Mem 64) :
    Func.spec Γ
      (Func.earlyOptWith { OptConfig.o3 with simplifyGroup := false, ifOpt := false }
        chainDeadParamProg)
      (c, live, dead, ()) m
      (fun (r, ()) m' => r = (if c then live + 1#64 else live) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.earlyOptWith_spec _ chainDeadParamProg_wf
  dsimp only [Func.spec, Func.wp, chainDeadParamProg, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift2, i64, Closed]
  intro ⟨j2, ⟨⟩⟩ hj2 ⟨j1, ⟨⟩⟩ hj1
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact hj1.1 (live + 1#64, dead, ()) m
      (hj2.1 (live + 1#64, dead, ()) m ⟨by simp [hc], rfl⟩)
  · exact hj1.1 (live, dead, ()) m
      (hj2.1 (live, dead, ()) m ⟨by simp [hc], rfl⟩)

#assert_std3 LeanQbe.T.Func.earlyOptWith_wf
#assert_std3 LeanQbe.T.Func.earlyOptWith_spec
#assert_std3 LeanQbe.T.Func.lateOptWithCfg_wf
#assert_std3 LeanQbe.T.Func.lateOptWithCfg_spec
#assert_std3 LeanQbe.T.Func.peelFastWith_wf
#assert_std3 LeanQbe.T.Func.peelFastWith_spec
#assert_std3 chainDeadParamProg_o3_spec

/-- A `.load` whose result is only used as the condition of `.jnz (.var c2) .hlt .hlt` (a dead
arm collapsed by `assumeElim`) is dropped ONLY because `assumeElim` runs before `deadLoadElim`. -/
def hltDeadLoadProg : Func [i64, .bool] [i64] := fun _ _ (ptr, cond, ()) =>
  .load .bool (.var ptr) fun c2 =>
  .jnz (.var cond) (.ret (.imm 7#64, ())) (.jnz (.var c2) .hlt .hlt)

theorem hltDeadLoadProg_lateOpt_out : Func.lateOpt hltDeadLoadProg = fun _ _ (_ptr, _cond, ()) =>
    .ret (.imm 7#64, ()) := by
  t_kernel_rfl

theorem hltDeadLoadProg_wf : hltDeadLoadProg.Wf := by t_wf_reify

theorem hltDeadLoadProg_lateOpt_wf : (Func.lateOpt hltDeadLoadProg).Wf :=
  Func.lateOpt_wf hltDeadLoadProg_wf

/-- Prefixed `.let_` + `.load` before `.hlt` collapses in `assumeElim`, then `deadLoadElim` drops
the now-dead preceding `.load`. -/
def hltPrefixedDeadLoadProg : Func [i64, .bool] [i64] := fun _ _ (ptr, cond, ()) =>
  .load i64 (.var ptr) fun v =>
  .jnz (.var cond)
    (.ret (.imm 9#64, ()))
    (.let_ (op2 (.add i64) (.var v) (.imm 1)) fun (w, ()) =>
     .store (.var w) (.var ptr) .hlt)

theorem hltPrefixedDeadLoad_lateOpt_out :
    Func.lateOpt hltPrefixedDeadLoadProg = fun _ _ (_ptr, _cond, ()) =>
      .ret (.imm 9#64, ()) := by
  t_kernel_rfl

/-! ## Total `.urem0` / `.srem0` semantics, folding, and speculation guard -/

theorem urem0_zero_eq (a : BitVec 64) :
    (OpCode.urem0 64).wp (a, 0#64, ()) (fun (r, ()) => r = a) := by
  simp [OpCode.wp_urem0]

theorem srem0_zero_eq (a : BitVec 64) :
    (OpCode.srem0 64).wp (a, 0#64, ()) (fun (r, ()) => r = a) := by
  simp [OpCode.wp_srem0, BitVec.srem_eq]
  cases a.msb <;> simp

theorem srem0_intMin_neg1 :
    (OpCode.srem0 64).wp (BitVec.intMin 64, BitVec.allOnes 64, ())
      (fun (r, ()) => r = 0#64) :=
  rfl

def srem0GuardProg : Func [i64, i64] [i64] := fun _ _ (a, b, ()) =>
  .let_ (op2 (.cmp .ne i64) (.var b) (.imm 0#64)) fun (nz, ()) =>
  .jnz (.var nz)
    (.let_ (op2 (.srem0 64) (.var a) (.var b)) fun (r, ()) => .ret (.var r, ()))
    (.ret (.imm 0#64, ()))

theorem srem0Guard_ifOpt_unchanged : Func.ifOpt srem0GuardProg = srem0GuardProg := by
  t_kernel_rfl

end LeanQbe.T.OptTest
