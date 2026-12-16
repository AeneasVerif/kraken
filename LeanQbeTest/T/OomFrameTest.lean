/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Regression & Smoke Tests for `FrameCalcExt.OomFrame` (`OomFrameTest`)

Exercises `wp_call_oom_01`, `wp_call_oom_01_ne`, `fcall_oom`, `fmono`, `HeadMem`/`sep_head_ne`,
`range_merge_4`, `domMem_merge_4`, `domMem_merge_6`, `domMem_merge_list`, and `fdom_merge` on
realistic QBE `Expr`s with `set_option framecalc.check true` and `#assert_std3` on every theorem.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.OomFrameTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC

/-! ## 0. Lightweight Generic Mock Allocator State & Specs -/

structure MockState where
  gen : Nat
  deriving DecidableEq

def MockState.Extends (a b : MockState) : Prop :=
  a.gen ≤ b.gen

instance : MonoState MockState where
  Extends := MockState.Extends
  refl _ := Nat.le_refl _
  trans h1 h2 := Nat.le_trans h1 h2

/-- Sample monotone heap predicate backed by a 64-bit cell. -/
def MockObjAt (st : MockState) (p : BitVec 64) (v : Nat) : Mem 64 → Prop :=
  fun m => v ≤ st.gen ∧ cell64 p (BitVec.ofNat 64 v) m

instance (p : BitVec 64) (v : Nat) : MonoHeap (fun st : MockState => MockObjAt st p v) where
  mono hExt h := ⟨Nat.le_trans h.1 hExt, h.2⟩

instance (st : MockState) (p : BitVec 64) (v : Nat) : HeadMem (MockObjAt st p v) p where
  mem_head m h := HeadMem.mem_head m h.2

/-- Style B `{0, 1}` fallible spec: allocates/updates a `MockObjAt` slot and extends `MockState`. -/
def mockStepSpec : Spec [i64] [i64] := fun (p, ()) m Q _ =>
  ∃ (st : MockState) (v : Nat) (R : Mem 64 → Prop),
    (MockObjAt st p v ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : MockState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      MonoState.Extends st st' →
      ((rc = 1#64 → (MockObjAt st' p (v + 1) ⋆ R) m') ∧
       (rc = 0#64 → (MockObjAt st' p v ⋆ R) m')) →
      Q (rc, ()) m'

/-- Style A `{0, 1}` fallible spec (matching FLINT's `fmpzPolyFitLengthSpec` / `fmpzPolySetSpec`
where `Q` is invoked separately at `(1#64, ())` and `(0#64, ())`). -/
def mockStyleASpec : Spec [i64] [i64] := fun (p, ()) m Q _ =>
  ∃ (st : MockState) (v : Nat) (R : Mem 64 → Prop),
    (MockObjAt st p v ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : MockState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      MonoState.Extends st st' →
      (rc = 1#64 → (MockObjAt st' p (v + 1) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (MockObjAt st' p v ⋆ R) m' → Q (0#64, ()) m')

/-- QBE expression:
```c
rc1 = mock_step(p);
if (rc1 == 0) { return 0; }
rc2 = mock_step(q);
if (rc2 == 0) { return 0; }
return 1;
```
-/
def twoStepExpr (p q : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "mock_step" (Arg.var p, ()) fun r1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
      .jnz (Arg.var c1.1) (.ret (Arg.imm 0#64, ()))
        (.call (as := [i64]) (bs := [i64]) "mock_step" (Arg.var q, ()) fun r2 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var r2.1, Arg.imm 0#64, ()) } fun c2 =>
            .jnz (Arg.var c2.1) (.ret (Arg.imm 0#64, ()))
              (.ret (Arg.imm 1#64, ())))

/-- QBE expression with non-trivial cleanup store on OOM:
```c
rc = mock_step(p);
if (rc == 0) { *flag = 0; return 0; }
return 1;
```
-/
def cleanupStepExpr (p flag : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "mock_step" (Arg.var p, ()) fun r1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
      .jnz (Arg.var c1.1)
        (.store (t := i64) (Arg.imm 0#64) (Arg.var flag) (.ret (Arg.imm 0#64, ())))
        (.ret (Arg.imm 1#64, ()))

/-- QBE expression testing `rc != 0ULL` via `CmpOp.ne`:
```c
rc = mock_step(p);
if (rc != 0) { return 1; } else { return 0; }
```
-/
def neStepExpr (p : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "mock_step" (Arg.var p, ()) fun r1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
            args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
      .jnz (Arg.var c1.1) (.ret (Arg.imm 1#64, ())) (.ret (Arg.imm 0#64, ()))

/-! ## 1. `fcall_oom` & `wp_call_oom_01` Tests -/

/-- Two chained `{0, 1}` fallible calls with `fcall_oom ... on_fail ...` and automatic `fmono`
upgrade of the framed `MockObjAt` across both calls. -/
theorem oom_two_step_with_on_fail (Γ : Env) (X : XPost)
    (hStep : Γ.Has "mock_step" mockStepSpec)
    (st0 : MockState) (p q : BitVec 64) (vp vq : Nat) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockObjAt st0 p vp ⋆ MockObjAt st0 q vq ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', MonoState.Extends st0 st') ∨
      (r.1 = 1#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockObjAt st' p (vp + 1) ⋆ MockObjAt st' q (vq + 1) ⋆ R) m'))
      X (twoStepExpr p q) m0 := by
  unfold twoStepExpr
  fcall_oom hStep on_fail (rw [wp_ret]; exact Or.inl ⟨rfl, st0, by fmono⟩)
  fcall_oom hStep on_fail (rw [wp_ret]; exact Or.inl ⟨rfl, st0, by fmono⟩)
  rw [wp_ret]
  refine Or.inr ⟨rfl, _, ?_, by fperm⟩
  fmono

/-- `fcall_oom` without `on_fail` leaves the `rc = 0#64` cleanup goal and the `rc = 1#64`
continuation goal, both with dead `jnz` branches already discharged and `fmono` applied. -/
theorem oom_manual_cleanup_branch (Γ : Env) (X : XPost)
    (hStep : Γ.Has "mock_step" mockStepSpec)
    (st0 : MockState) (p flag oldFlag : BitVec 64) (v : Nat) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockObjAt st0 p v ⋆ cell64 flag oldFlag ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockObjAt st' p v ⋆ cell64 flag 0#64 ⋆ R) m') ∨
      (r.1 = 1#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockObjAt st' p (v + 1) ⋆ cell64 flag oldFlag ⋆ R) m'))
      X (cleanupStepExpr p flag) m0 := by
  unfold cleanupStepExpr
  fcall_oom hStep
  · -- rc = 0#64 cleanup branch: `*flag = 0; return 0;`
    rename_i st1 m1 hExt _ hm1
    obtain ⟨hok, hm2⟩ := store_cell64 0#64
      (by fperm hm1 : (cell64 flag oldFlag ⋆ (MockObjAt st1 p v ⋆ R)) m1)
    rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok, ?_⟩
    rw [wp_ret]
    exact Or.inl ⟨rfl, st1, hExt, by fperm hm2⟩
  · -- rc = 1#64 continuation branch: `return 1;`
    rw [wp_ret]
    refine Or.inr ⟨rfl, _, ?_, by fperm⟩
    fmono

/-- Direct `wp_call_oom_01` + `oom_branch_ok` / `oom_branch_fail` on a Style A spec
(matching FLINT's `fmpzPolyFitLengthSpec` / `fmpzPolySetSpec`). -/
theorem oom_wp_call_oom_01_style_a (Γ : Env) (X : XPost)
    (hStep : Γ.Has "mock_step" mockStyleASpec)
    (st0 : MockState) (p flag oldFlag : BitVec 64) (v : Nat) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockObjAt st0 p v ⋆ cell64 flag oldFlag ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockObjAt st' p v ⋆ cell64 flag 0#64 ⋆ R) m') ∨
      (r.1 = 1#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockObjAt st' p (v + 1) ⋆ cell64 flag oldFlag ⋆ R) m'))
      X (cleanupStepExpr p flag) m0 := by
  unfold cleanupStepExpr
  refine wp_call_oom_01 hStep ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, v, cell64 flag oldFlag ⋆ R, by fperm hm, ?_⟩
  intro rc st1 m1 _ hExt
  constructor
  · intro _ hm1
    refine oom_branch_ok ?_
    rw [wp_ret]
    exact Or.inr ⟨rfl, st1, hExt, by fperm hm1⟩
  · intro _ hm1
    refine oom_branch_fail ?_
    obtain ⟨hok, hm2⟩ := store_cell64 0#64
      (by fperm hm1 : (cell64 flag oldFlag ⋆ (MockObjAt st1 p v ⋆ R)) m1)
    rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok, ?_⟩
    rw [wp_ret]
    exact Or.inl ⟨rfl, st1, hExt, by fperm hm2⟩

/-- Direct `wp_call_oom_01_ne` on `if (rc != 0ULL) { return 1; } else { return 0; }`. -/
theorem oom_wp_call_oom_01_ne_smoke (Γ : Env) (X : XPost)
    (hStep : Γ.Has "mock_step" mockStyleASpec)
    (st0 : MockState) (p : BitVec 64) (v : Nat) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockObjAt st0 p v ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', (MockObjAt st' p v ⋆ R) m') ∨
      (r.1 = 1#64 ∧ ∃ st', (MockObjAt st' p (v + 1) ⋆ R) m'))
      X (neStepExpr p) m0 := by
  unfold neStepExpr
  refine wp_call_oom_01_ne hStep ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, v, R, hm, ?_⟩
  intro rc st1 m1 _ _
  exact ⟨fun _ hm1 => oom_branch_ok (by rw [wp_ret]; exact Or.inr ⟨rfl, st1, hm1⟩),
         fun _ hm1 => oom_branch_fail (by rw [wp_ret]; exact Or.inl ⟨rfl, st1, hm1⟩)⟩

/-! ## 2. `fmono` Standalone Tests -/

/-- 4-hop transitive `MonoState.Extends` closed in 1 line by `fmono`. -/
theorem fmono_transitive_extends (s0 s1 s2 s3 s4 : MockState)
    (h01 : MonoState.Extends s0 s1) (h12 : MonoState.Extends s1 s2)
    (_h23 : MonoState.Extends s2 s3) (h34 : MonoState.Extends s3 s4) :
    MonoState.Extends s0 s4 := by
  fmono

/-- Multi-atom `⋆`-chain with mixed `MonoHeap` atoms at different historical states + inert cells
upgraded in 1 line by `fmono`. -/
theorem fmono_multi_atom_sep_chain (s0 s1 s2 s3 : MockState)
    (p1 p2 p3 p4 w : BitVec 64) (v1 v3 v4 : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (h01 : MonoState.Extends s0 s1) (h12 : MonoState.Extends s1 s2)
    (_h23 : MonoState.Extends s2 s3)
    (hm : (MockObjAt s0 p1 v1 ⋆ cell64 p2 w ⋆ (MockObjAt s1 p3 v3 ⋆ MockObjAt s0 p4 v4) ⋆ R) m) :
    (MockObjAt s3 p1 v1 ⋆ cell64 p2 w ⋆ (MockObjAt s3 p3 v3 ⋆ MockObjAt s3 p4 v4) ⋆ R) m := by
  fmono
  exact hm

/-- Targeted `fmono to s2 at hm` upgrades only to `s2` on the chosen hypothesis. -/
theorem fmono_targeted_to_and_at (s0 s1 s2 s3 : MockState)
    (p : BitVec 64) (v : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (h01 : MonoState.Extends s0 s1) (h12 : MonoState.Extends s1 s2)
    (_h23 : MonoState.Extends s2 s3)
    (hm : (MockObjAt s0 p v ⋆ R) m) :
    (MockObjAt s2 p v ⋆ R) m := by
  fmono to s2 at hm
  exact hm

/-! ## 3. `HeadMem` & `sep_head_ne` Non-Aliasing Tests -/

theorem headMem_cell64_ne (p q v1 v2 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 p v1 ⋆ cell64 q v2 ⋆ R) m) : p ≠ q :=
  sep_head_ne_frame hm

theorem headMem_mixed_predicates_ne (p q r x y : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Pair64Slot p ⋆ array64 q [x, y] ⋆ region r 16 ⋆ R) m) :
    p ≠ q ∧ q ≠ r ∧ p ≠ r := by
  refine ⟨?_, ?_, ?_⟩
  · exact sep_head_ne_frame (by fperm hm : (Pair64Slot p ⋆ array64 q [x, y] ⋆ (region r 16 ⋆ R)) m)
  · exact sep_head_ne_frame (by fperm hm : (array64 q [x, y] ⋆ region r 16 ⋆ (Pair64Slot p ⋆ R)) m)
  · exact sep_head_ne_frame (by fperm hm : (Pair64Slot p ⋆ region r 16 ⋆ (array64 q [x, y] ⋆ R)) m)

theorem headMem_custom_struct_ne (st : MockState) (p q : BitVec 64) (v1 v2 : Nat) (m : Mem 64)
    (hm : (MockObjAt st p v1 ⋆ MockObjAt st q v2) m) : p ≠ q :=
  sep_head_ne hm

/-! ## 4. `MemRange`, `range_merge_4`..`6`, `domMem_merge_list`, & `fdom_merge` Tests -/

/-- Exact 4-allocation bump-arena merge (replaces 46 lines of `BitVec.add_assoc`/`ofNat_add`
boilerplate in `FmpqMatDet.lean` with 1 line!). -/
theorem range_merge_4_smoke (base p1 p2 p3 p4 : BitVec 64) (off d1 d2 d3 d4 : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hfit : d1 + d2 + d3 + d4 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆
           DomMem (MemRange p3 d3) ⋆ DomMem (MemRange p4 d4) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4)) ⋆ R) m :=
  domMem_merge_4 hp1 hp2 hp3 hp4 hfit hm

/-- 6-chunk contiguous arena merge in 1 line. -/
theorem domMem_merge_6_smoke (base p1 p2 p3 p4 p5 p6 : BitVec 64)
    (off d1 d2 d3 d4 d5 d6 : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hp5 : 0 < d5 → p5 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4))
    (hp6 : 0 < d6 → p6 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4 + d5))
    (hfit : d1 + d2 + d3 + d4 + d5 + d6 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆
           DomMem (MemRange p3 d3) ⋆ DomMem (MemRange p4 d4) ⋆
           DomMem (MemRange p5 d5) ⋆ DomMem (MemRange p6 d6) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4 + d5 + d6)) ⋆ R) m :=
  domMem_merge_6 hp1 hp2 hp3 hp4 hp5 hp6 hfit hm

/-- List-indexed contiguous merge across an arbitrary list of `(ptr, len)` chunks. -/
theorem domMem_merge_list_smoke (base : BitVec 64) (off : Nat)
    (chunks : List (BitVec 64 × Nat)) (R : Mem 64 → Prop) (m : Mem 64)
    (hcontig : RangesContig base off chunks)
    (hfit : rangeTotalLen chunks ≤ 2 ^ 64)
    (hm : (DomMemList chunks ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (rangeTotalLen chunks)) ⋆ R) m :=
  domMem_merge_list hcontig hfit hm

/-- `fdom_merge at hm` collapses 4 scattered `DomMem` atoms interleaved with `cell64` and `R`
in `O(n)` without any manual `sep_assoc` / `sep_comm` rewrites. -/
theorem fdom_merge_scattered_smoke (base p1 p2 p3 p4 c1 c2 v1 v2 : BitVec 64)
    (off d1 d2 d3 d4 : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hfit : d1 + d2 + d3 + d4 ≤ 2 ^ 64)
    (hm : (cell64 c1 v1 ⋆ DomMem (MemRange p1 d1) ⋆
           (DomMem (MemRange p2 d2) ⋆ cell64 c2 v2) ⋆
           DomMem (MemRange p3 d3) ⋆ (R ⋆ DomMem (MemRange p4 d4))) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4)) ⋆
      cell64 c1 v1 ⋆ cell64 c2 v2 ⋆ R) m := by
  fdom_merge at hm
  rw [domMem_congr (range_merge_4 hp1 hp2 hp3 hp4 hfit)] at hm
  fperm hm

/-! ## 5. Axiom Audit (`<= std3`) -/

#assert_std3 wp_call_oom_01
#assert_std3 wp_call_oom_01_dep
#assert_std3 wp_call_oom_01_ne
#assert_std3 wp_call_oom_01_ret
#assert_std3 sep_head_ne
#assert_std3 sep_head_ne_frame
#assert_std3 range_merge_list
#assert_std3 range_merge_2
#assert_std3 range_merge_3
#assert_std3 range_merge_4
#assert_std3 range_merge_5
#assert_std3 range_merge_6
#assert_std3 domMem_merge_list
#assert_std3 domMem_merge_4
#assert_std3 domMem_merge_6
#assert_std3 oom_two_step_with_on_fail
#assert_std3 oom_manual_cleanup_branch
#assert_std3 oom_wp_call_oom_01_style_a
#assert_std3 oom_wp_call_oom_01_ne_smoke
#assert_std3 fmono_transitive_extends
#assert_std3 fmono_multi_atom_sep_chain
#assert_std3 fmono_targeted_to_and_at
#assert_std3 headMem_cell64_ne
#assert_std3 headMem_mixed_predicates_ne
#assert_std3 headMem_custom_struct_ne
#assert_std3 range_merge_4_smoke
#assert_std3 domMem_merge_6_smoke
#assert_std3 domMem_merge_list_smoke
#assert_std3 fdom_merge_scattered_smoke

end LeanQbeTest.T.OomFrameTest
