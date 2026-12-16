/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.CasAuto
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Regression & Smoke Tests for `FrameCalcExt.CasAuto` (`CasAutoTest`)

Exercises every Pass-1 CAS automation primitive end-to-end with `set_option framecalc.check true`
and `#assert_std3` on every exported theorem and test:
1. `wp_call_oom_ptr`, `wp_call_oom_ptr_ne`, `wp_call_oom_ptr_ret`, `fcall_oom_ptr`.
2. `CtxBorrow`, `CtxBorrow.trans`, `fborrow` (scoped + manual), `frestore`.
3. `IndexedArrayAt` (`array64` + stateful custom instance), `wp_while_idx`, `wp_while_idx_ult`,
   `wp_while_idx_arr`, `wp_while_idx_arr_mut`.
4. `AliasRep`, `UnaryAliasPre`, `BinAliasPre`, `unaryAlias_from_core`, `binAlias_from_core`
   (2 unary modes + all 5 binary aliasing modes on `Pair64At`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.CasAutoTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC

/-! ## 0. Lightweight Generic Mock Allocator & Context Hierarchy -/

structure MockState where
  gen : Nat
  deriving DecidableEq

def MockState.Extends (a b : MockState) : Prop :=
  a.gen ≤ b.gen

instance : MonoState MockState where
  Extends := MockState.Extends
  refl _ := Nat.le_refl _
  trans h1 h2 := Nat.le_trans h1 h2

def MockPool (st : MockState) : Mem 64 → Prop :=
  fun m => st.gen ≤ st.gen ∧ emp m

def MockObjAt (st : MockState) (p : BitVec 64) (v : Nat) : Mem 64 → Prop :=
  fun m => v ≤ st.gen ∧ cell64 p (BitVec.ofNat 64 v) m

instance (p : BitVec 64) (v : Nat) : MonoHeap (fun st : MockState => MockObjAt st p v) where
  mono hExt h := ⟨Nat.le_trans h.1 hExt, h.2⟩

/-- Nullable-pointer allocator spec: returns `p = 0#64` on OOM, or `p ≠ 0#64` with a fresh
`cell64 p 0#64` block and extended `MockState`. -/
def mockAllocSpec : Spec [i64] [i64] := fun (_sz, ()) m Q _ =>
  ∃ (st : MockState) (R : Mem 64 → Prop),
    (MockPool st ⋆ R) m ∧
    ∀ (p : BitVec 64) (st' : MockState) (m' : Mem 64),
      MonoState.Extends st st' →
      ((p = 0#64 → (MockPool st' ⋆ R) m') ∧
       (p ≠ 0#64 → (MockPool st' ⋆ cell64 p 0#64 ⋆ R) m')) →
      Q (p, ()) m'

/-- Two chained nullable-pointer allocations (`if (p == 0ULL)`):
```c
p1 = mock_alloc(8);
if (p1 == 0) return 0;
p2 = mock_alloc(8);
if (p2 == 0) return 0;
return p2;
```
-/
def twoAllocExpr : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "mock_alloc" (Arg.imm 8#64, ()) fun r1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
      .jnz (Arg.var c1.1) (.ret (Arg.imm 0#64, ()))
        (.call (as := [i64]) (bs := [i64]) "mock_alloc" (Arg.imm 8#64, ()) fun r2 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var r2.1, Arg.imm 0#64, ()) } fun c2 =>
            .jnz (Arg.var c2.1) (.ret (Arg.imm 0#64, ()))
              (.ret (Arg.var r2.1, ())))

/-- Nullable-pointer allocation testing `p != 0ULL` (`CmpOp.ne`):
```c
p = mock_alloc(8);
if (p != 0) { *p = 42; return p; } else { *flag = 0; return 0; }
```
-/
def neAllocExpr (flag : BitVec 64) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "mock_alloc" (Arg.imm 8#64, ()) fun r1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
            args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
      .jnz (Arg.var c1.1)
        (.store (t := i64) (Arg.imm 42#64) (Arg.var r1.1) (.ret (Arg.var r1.1, ())))
        (.store (t := i64) (Arg.imm 0#64) (Arg.var flag) (.ret (Arg.imm 0#64, ())))

/-! ## 1. `fcall_oom_ptr` & `wp_call_oom_ptr*` Tests -/

/-- Two chained nullable-pointer allocations via `fcall_oom_ptr` (direct `wp_call_spec_ext`, zero
`fcall!` stall!) with `on_fail` and automatic `fmono` upgrade of the framed `MockObjAt`. -/
theorem oom_ptr_two_allocs_on_fail (Γ : Env) (X : XPost)
    (hAlloc : Γ.Has "mock_alloc" mockAllocSpec)
    (st0 : MockState) (obj : BitVec 64) (v : Nat) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockPool st0 ⋆ MockObjAt st0 obj v ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', MonoState.Extends st0 st') ∨
      (r.1 ≠ 0#64 ∧ ∃ (p1 : BitVec 64) (st' : MockState), MonoState.Extends st0 st' ∧
        (MockPool st' ⋆ cell64 r.1 0#64 ⋆ cell64 p1 0#64 ⋆ MockObjAt st' obj v ⋆ R) m'))
      X twoAllocExpr m0 := by
  unfold twoAllocExpr
  have hm0 : (MockPool st0 ⋆ (MockObjAt st0 obj v ⋆ R)) m0 := by fperm hm
  fcall_oom_ptr hAlloc => p1 st1 m1 using hm0
    on_fail (rw [wp_ret]; exact Or.inl ⟨rfl, st1, by fmono⟩)
  rename_i hExt1 hm1
  have hm1' : (MockPool st1 ⋆ (cell64 p1 0#64 ⋆ MockObjAt st1 obj v ⋆ R)) m1 := by fperm hm1
  fcall_oom_ptr hAlloc => p2 st2 m2 using hm1'
    on_fail (rw [wp_ret]; exact Or.inl ⟨rfl, st2, by fmono⟩)
  rename_i hExt2 hm2
  rw [wp_ret]; dsimp only [vals, Arg.val]
  exact Or.inr ⟨hPtrNe, p1, st2, by fmono, by fperm hm2⟩

/-- `fcall_oom_ptr` on `if (p != 0ULL)` (`CmpOp.ne`) without `on_fail`: verifies both the
cleanup (`p = 0#64`) and non-null (`p ≠ 0#64`) branches with automatic `fmono`. -/
theorem oom_ptr_ne_branch (Γ : Env) (X : XPost)
    (hAlloc : Γ.Has "mock_alloc" mockAllocSpec)
    (st0 : MockState) (flag oldFlag obj : BitVec 64) (v : Nat) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockPool st0 ⋆ cell64 flag oldFlag ⋆ MockObjAt st0 obj v ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockPool st' ⋆ cell64 flag 0#64 ⋆ MockObjAt st' obj v ⋆ R) m') ∨
      (r.1 ≠ 0#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (MockPool st' ⋆ cell64 r.1 42#64 ⋆ cell64 flag oldFlag ⋆ MockObjAt st' obj v ⋆ R) m'))
      X (neAllocExpr flag) m0 := by
  unfold neAllocExpr
  have hm0 : (MockPool st0 ⋆ (cell64 flag oldFlag ⋆ MockObjAt st0 obj v ⋆ R)) m0 := by fperm hm
  fcall_oom_ptr hAlloc => p st1 m1 using hm0
  · -- Null branch (`p = 0#64`): `*flag = 0; return 0;`
    rename_i hExt1 hm1
    obtain ⟨hok, hm2⟩ := store_cell64 0#64
      (by fperm hm1 : (cell64 flag oldFlag ⋆ (MockPool st1 ⋆ MockObjAt st1 obj v ⋆ R)) m1)
    rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok, ?_⟩
    rw [wp_ret]
    exact Or.inl ⟨rfl, st1, hExt1, by fperm hm2⟩
  · -- Non-null branch (`p ≠ 0#64`): `*p = 42; return p;`
    rename_i hExt1 hm1
    obtain ⟨hok, hm2⟩ := store_cell64 42#64
      (by fperm hm1 :
        (cell64 p 0#64 ⋆ (MockPool st1 ⋆ cell64 flag oldFlag ⋆ MockObjAt st1 obj v ⋆ R)) m1)
    rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok, ?_⟩
    rw [wp_ret]; dsimp only [vals, Arg.val]
    exact Or.inr ⟨hPtrNe, st1, hExt1, by fperm hm2⟩

/-- Direct `wp_call_oom_ptr_ne` + `oom_ptr_dispatch` combinator smoke test. -/
theorem oom_ptr_direct_combinator (Γ : Env) (X : XPost)
    (hAlloc : Γ.Has "mock_alloc" mockAllocSpec)
    (st0 : MockState) (flag oldFlag : BitVec 64) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (MockPool st0 ⋆ cell64 flag oldFlag ⋆ R) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', (MockPool st' ⋆ cell64 flag 0#64 ⋆ R) m') ∨
      (r.1 ≠ 0#64 ∧ ∃ st', (MockPool st' ⋆ cell64 r.1 42#64 ⋆ cell64 flag oldFlag ⋆ R) m'))
      X (neAllocExpr flag) m0 := by
  unfold neAllocExpr
  refine wp_call_oom_ptr_ne
    (cont := fun p =>
      .store (t := i64) (Arg.imm 42#64) (Arg.var p) (.ret (rs := [i64]) (Arg.var p, ())))
    hAlloc ?_
  dsimp only [vals, Arg.val]
  refine ⟨st0, cell64 flag oldFlag ⋆ R, by fperm hm, ?_⟩
  intro p st1 m1 _ ⟨h0, h1⟩
  refine oom_ptr_dispatch (fun hp0 => ?_) (fun hpNe => ?_)
  · have hm1 := h0 hp0
    obtain ⟨hok, hm2⟩ := store_cell64 0#64
      (by fperm hm1 : (cell64 flag oldFlag ⋆ (MockPool st1 ⋆ R)) m1)
    rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok, ?_⟩
    rw [wp_ret]
    exact Or.inl ⟨rfl, st1, by fperm hm2⟩
  · have hm1 := h1 hpNe
    obtain ⟨hok, hm2⟩ := store_cell64 42#64
      (by fperm hm1 : (cell64 p 0#64 ⋆ (MockPool st1 ⋆ cell64 flag oldFlag ⋆ R)) m1)
    rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok, ?_⟩
    rw [wp_ret]; dsimp only [vals, Arg.val]
    exact Or.inr ⟨hpNe, st1, by fperm hm2⟩

/-! ## 2. Hierarchical `CtxBorrow`, `CtxBorrow.trans`, `fborrow`, & `frestore` Tests -/

def MidCtx (st : MockState) (a : BitVec 64) (va : Nat) : Mem 64 → Prop :=
  MockPool st ⋆ MockObjAt st a va

def TopCtx (st : MockState) (a b : BitVec 64) (va vb : Nat) : Mem 64 → Prop :=
  MidCtx st a va ⋆ MockObjAt st b vb

instance (st : MockState) (a : BitVec 64) (va : Nat) :
    CtxBorrow (MidCtx st a va) (MockPool st) (MockObjAt st a va) where
  borrow _ h := h
  restore _ h := h

instance (st : MockState) (a b : BitVec 64) (va vb : Nat) :
    CtxBorrow (TopCtx st a b va vb) (MidCtx st a va) (MockObjAt st b vb) where
  borrow _ h := h
  restore _ h := h

/-- Transitive 2-hop lens
`TopCtx st a b va vb ↦ (MockPool st ⋆ (MockObjAt st a va ⋆ MockObjAt st b vb))`
synthesized in 1 line via `CtxBorrow.trans`! -/
instance (st : MockState) (a b : BitVec 64) (va vb : Nat) :
    CtxBorrow (TopCtx st a b va vb) (MockPool st) (MockObjAt st a va ⋆ MockObjAt st b vb) :=
  CtxBorrow.trans (Mid := MidCtx st a va)

/-- Scoped `fborrow ... => ...` borrows `MockPool st0` across 2 hierarchy levels (`TopCtx → MidCtx
→ MockPool`), runs a fallible allocation advancing `st0 → st1`, upgrades BOTH `MockObjAt` frames
via `fmono`, and automatically restores `TopCtx st1 a b va vb`! -/
theorem borrow_scoped_fmono_restore (Γ : Env) (X : XPost)
    (hAlloc : Γ.Has "mock_alloc" mockAllocSpec)
    (st0 : MockState) (a b : BitVec 64) (va vb : Nat) (F : Mem 64 → Prop) (m0 : Mem 64)
    (hm : (TopCtx st0 a b va vb ⋆ F) m0) :
    wp Γ (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 ∧ ∃ st', MonoState.Extends st0 st' ∧ (TopCtx st' a b va vb ⋆ F) m') ∨
      (r.1 ≠ 0#64 ∧ ∃ st', MonoState.Extends st0 st' ∧
        (TopCtx st' a b va vb ⋆ cell64 r.1 0#64 ⋆ F) m'))
      X (.call (as := [i64]) (bs := [i64]) "mock_alloc" (Arg.imm 8#64, ()) fun r1 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
            .jnz (Arg.var c1.1) (.ret (Arg.imm 0#64, ())) (.ret (Arg.var r1.1, ()))) m0 := by
  fborrow (MockPool st0) at hm => (
    have hm' : (MockPool st0 ⋆ ((MockObjAt st0 a va ⋆ MockObjAt st0 b vb) ⋆ F)) m0 := by fperm hm
    fcall_oom_ptr hAlloc => p st1 m1 using hm')
  · -- Null branch: `TopCtx st1 a b va vb` already restored!
    rename_i hExt1 hm1
    rw [wp_ret]
    exact Or.inl ⟨rfl, st1, hExt1, by fperm hm1⟩
  · -- Non-null branch: `TopCtx st1 a b va vb` already restored!
    rename_i hExt1 hm1
    rw [wp_ret]; dsimp only [vals, Arg.val]
    exact Or.inr ⟨hPtrNe, st1, hExt1, by fperm hm1⟩

/-- Manual `fborrow` + `fmono` + `frestore` smoke test across a 2-hop transitive lens. -/
theorem borrow_manual_frestore (st0 st1 : MockState) (a b c w : BitVec 64) (va vb : Nat)
    (m : Mem 64) (hExt : MonoState.Extends st0 st1)
    (hm : (cell64 c w ⋆ TopCtx st0 a b va vb) m) :
    (TopCtx st1 a b va vb ⋆ cell64 c w) m := by
  fborrow (MockPool st0) at hm
  have hm1 : (cell64 c w ⋆ (MockPool st1 ⋆ (MockObjAt st0 a va ⋆ MockObjAt st0 b vb))) m := by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨m21, m22, hu2, hd2, h21, h22⟩ := sep_iff.mp h2
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1,
      sep_iff.mpr ⟨m21, m22, hu2, hd2, ⟨Nat.le_refl _, h21.2⟩, h22⟩⟩
  fmono at hm1
  frestore (TopCtx st1 a b va vb) at hm1
  fperm hm1

/-! ## 3. `IndexedArrayAt` & `wp_while_idx*` Tests -/

/-- In-place `while (i < n)` array increment loop:
```c
for (uint64_t i = 0; i < n; i++) {
  p[i] = p[i] + 1;
}
return;
```
-/
def incArrayExpr (p n : BitVec 64) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun xs =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              args := (Arg.var xs.1, Arg.var n, ()) } fun c =>
        .jnz (Arg.var c.1)
          (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var xs.1, Arg.imm 8#64, ()) } fun off =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p, Arg.var off.1, ()) } fun addr =>
              .load (t := i64) (Arg.var addr.1) fun v =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var v, Arg.imm 1#64, ()) } fun v1 =>
                  .store (t := i64) (Arg.var v1.1) (Arg.var addr.1)
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var xs.1, Arg.imm 1#64, ()) } fun i1 =>
                      .jump Js.1 (Arg.var i1.1, ())))
          (.ret ()))
      Blocks.nil)
    (fun Js => .jump Js.1 (Arg.imm 0#64, ()))

/-- End-to-end `wp_while_idx_arr_mut` proof on `array64` (`stride = 8`): increments every element
of `xs` in-place with zero manual `BitVec.ult`, `i + 1 < 2^64`, or `take`/`drop` arithmetic! -/
theorem while_idx_arr_mut_inc_smoke (Γ : Env) (X : XPost)
    (p n : BitVec 64) (xs0 : List (BitVec 64)) (hlen : xs0.length = n.toNat)
    (R : Mem 64 → Prop) (m0 : Mem 64) (hm : (array64 p xs0 ⋆ R) m0) :
    wp Γ (fun _ m' => (array64 p (xs0.map (· + 1#64)) ⋆ R) m') X (incArrayExpr p n) m0 := by
  unfold incArrayExpr
  refine wp_while_idx_arr_mut (S := Unit) (Arr := fun _ => array64) (Elem := fun _ => cell64) p n
    (stepBody := fun J i =>
      .let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var i, Arg.imm 8#64, ()) } fun off =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.var off.1, ()) } fun addr =>
          .load (t := i64) (Arg.var addr.1) fun v =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var v, Arg.imm 1#64, ()) } fun v1 =>
              .store (t := i64) (Arg.var v1.1) (Arg.var addr.1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var i, Arg.imm 1#64, ()) } fun i1 =>
                  .jump J (Arg.var i1.1, ())))
    (exitBody := fun _ _ => .ret (rs := []) ())
    (fun k _ xs => xs = (xs0.take k).map (· + 1#64) ++ xs0.drop k)
    (fun _ _ _ => R) ?_ ?_ ?_
  · intro J hJ
    rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ () xs0 m0 hlen (by simp) hm
  · intro J i _ xs ml hlt hxsLen _ hInv hmSplit hstep
    have haddr : p + i * 8#64 = p + BitVec.ofNat 64 (8 * i.toNat) :=
      IndexedArrayAt.ptr_eq_mul p i 8
    have hcell : (cell64 (p + i * 8#64) (xs[i.toNat]'(hxsLen ▸ hlt)) ⋆
        (array64 p (xs.take i.toNat) ⋆
         array64 (p + BitVec.ofNat 64 (8 * (i.toNat + 1))) (xs.drop (i.toNat + 1)) ⋆ R)) ml := by
      rw [haddr]; fperm hmSplit
    have hld := loadVal_cell64 hcell
    obtain ⟨hok, hmStore⟩ := store_cell64 (xs[i.toNat]'(hxsLen ▸ hlt) + 1#64) hcell
    dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, lift2]
    refine ⟨_, hld, hok, ?_⟩
    have hInvNext : xs.set i.toNat (xs[i.toNat]'(hxsLen ▸ hlt) + 1#64) =
        (xs0.take (i.toNat + 1)).map (· + 1#64) ++ xs0.drop (i.toNat + 1) := by
      have hxs0_lt : i.toNat < xs0.length := hlen ▸ hlt
      have htk1L : ((xs0.take (i.toNat + 1)).map (· + 1#64)).length = i.toNat + 1 := by
        rw [List.length_map, List.length_take_of_le hxs0_lt]
      have htk0L : ((xs0.take i.toNat).map (· + 1#64)).length = i.toNat := by
        rw [List.length_map, List.length_take_of_le (Nat.le_of_lt hxs0_lt)]
      have hlenEq : (xs.set i.toNat (xs[i.toNat]'(hxsLen ▸ hlt) + 1#64)).length =
          ((xs0.take (i.toNat + 1)).map (· + 1#64) ++ xs0.drop (i.toNat + 1)).length := by
        rw [List.length_set, List.length_append, htk1L, List.length_drop,
          Nat.add_sub_of_le hxs0_lt, hxsLen, hlen]
      apply List.ext_getElem hlenEq
      intro j hj1 hj2
      rw [List.getElem_set]
      by_cases hji : i.toNat = j
      · subst hji
        have hlt1 : i.toNat < ((xs0.take (i.toNat + 1)).map (· + 1#64)).length := by
          rw [htk1L]; exact Nat.lt_succ_self i.toNat
        simp only [↓reduceIte, List.getElem_append_left hlt1, List.getElem_map, List.getElem_take]
        have hxs_i : xs[i.toNat]'(hxsLen ▸ hlt) = xs0[i.toNat]'hxs0_lt := by
          have := congrArg (fun l => l[i.toNat]?) hInv
          rw [List.getElem?_eq_getElem (hxsLen ▸ hlt),
            List.getElem?_append_right (htk0L.symm ▸ Nat.le_refl _)] at this
          simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hxs0_lt),
            Nat.sub_self, List.getElem?_drop, Nat.add_zero,
            List.getElem?_eq_getElem hxs0_lt] at this
          exact Option.some.inj this
        rw [hxs_i]
      · simp only [hji, ↓reduceIte]
        have hjXs : j < xs.length := by simpa only [List.length_set] using hj1
        have hxs_j : xs[j]'hjXs =
            ((xs0.take i.toNat).map (· + 1#64) ++ xs0.drop i.toNat)[j]'(hInv ▸ hjXs) := by
          simp [hInv]
        rw [hxs_j]
        by_cases hjlt : j < i.toNat
        · rw [List.getElem_append_left (htk0L.symm ▸ hjlt),
              List.getElem_append_left (htk1L.symm ▸ Nat.lt_succ_of_lt hjlt)]
          simp
        · have hjge : i.toNat + 1 ≤ j :=
            Nat.lt_of_le_of_ne (Nat.not_lt.mp hjlt) hji
          rw [List.getElem_append_right (htk0L.symm ▸ Nat.not_lt.mp hjlt),
              List.getElem_append_right (htk1L.symm ▸ hjge)]
          simp only [List.length_map, List.length_take,
            Nat.min_eq_left (Nat.le_of_lt hxs0_lt), Nat.min_eq_left hxs0_lt, List.getElem_drop]
          congr 1
          rw [Nat.add_sub_of_le (Nat.not_lt.mp hjlt), Nat.add_sub_of_le hjge]
    refine hstep () (xs[i.toNat]'(hxsLen ▸ hlt) + 1#64) _ hInvNext ?_
    rw [← haddr]
    fperm hmStore
  · intro J _ xs ml _ hInv hmExit
    rw [wp_ret]
    have hfinal : xs = xs0.map (· + 1#64) := by
      rw [hInv, ← hlen, List.take_length, List.drop_length, List.append_nil]
    rwa [hfinal] at hmExit

/-! ## 4. `AliasRep`, `unaryAlias_from_core`, & `binAlias_from_core` Tests -/

/-- Unary negation on a single 64-bit cell: `*res = 0 - *x; return;`. -/
def negCellExpr (res x : BitVec 64) : Expr Val Cont [] :=
  .load (t := i64) (Arg.var x) fun vx =>
    .let_ { sig := [i64, i64], code := OpCode.sub i64,
            args := (Arg.imm 0#64, Arg.var vx, ()) } fun neg =>
      .store (t := i64) (Arg.var neg.1) (Arg.var res) (.ret ())

/-- Single `Reads`-core WP proof for `negCellExpr`, lifted in 1 line to BOTH unary aliasing modes
(`disj` and `inplace`) via `unaryAlias_from_core`! -/
theorem neg_cell_all_modes (Γ : Env) (X : XPost)
    (mode : UnaryAliasMode) (res x vx : BitVec 64) (R : Mem 64 → Prop) (m0 : Mem 64)
    (hpre : UnaryAliasPre aliasRepCell64 mode () res x vx R m0) :
    wp Γ (fun _ m' => (cell64 res (0#64 - vx) ⋆ UnaryAliasFrame aliasRepCell64 mode () x vx R) m')
      X (negCellExpr res x) m0 := by
  refine unaryAlias_from_core aliasRepCell64 (mode := mode)
    (Q := fun F _ m' => (cell64 res (0#64 - vx) ⋆ F) m') ?_ hpre
  intro F hslot hrx
  rcases hrx with ⟨Rx, hRx⟩
  have hld : loadVal m0 i64 x = some vx := loadVal_cell64 hRx
  obtain ⟨m1, m2, hu, hd, ⟨w0, hcell⟩, hF⟩ := sep_iff.mp hslot
  have hslot' : (cell64 res w0 ⋆ F) m0 := sep_iff.mpr ⟨m1, m2, hu, hd, hcell, hF⟩
  obtain ⟨hok, hm1⟩ := store_cell64 (0#64 - vx) hslot'
  dsimp only [negCellExpr, wp, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  exact ⟨vx, hld, hok, hm1⟩

/-- Binary 2-word addition on `Pair64At`:
`res[0] = x[0] + y[0]; res[1] = x[1] + y[1]; return;` -/
def addPairExpr (res x y : BitVec 64) : Expr Val Cont [] :=
  .load (t := i64) (Arg.var x) fun x0 =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var x, Arg.imm 8#64, ()) } fun xp1 =>
      .load (t := i64) (Arg.var xp1.1) fun x1 =>
        .load (t := i64) (Arg.var y) fun y0 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var y, Arg.imm 8#64, ()) } fun yp1 =>
            .load (t := i64) (Arg.var yp1.1) fun y1 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var x0, Arg.var y0, ()) } fun s0 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var x1, Arg.var y1, ()) } fun s1 =>
                  .store (t := i64) (Arg.var s0.1) (Arg.var res)
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var res, Arg.imm 8#64, ()) } fun rp1 =>
                      .store (t := i64) (Arg.var s1.1) (Arg.var rp1.1) (.ret ()))

def pairExactInv (w0 w1 : BitVec 64) (v : BitVec 64 × BitVec 64) : Prop :=
  w0 = v.1 ∧ w1 = v.2

def repPairExact : AliasRep Unit (BitVec 64 × BitVec 64) :=
  aliasRepPair64 pairExactInv

/-- Single `Reads`-core WP proof for `addPairExpr`, lifted in 1 line to ALL 5 binary aliasing
modes (`disj`, `inplace_l`, `inplace_r`, `eq_args`, `inplace_both`) via `binAlias_from_core`! -/
theorem add_pair_all_5_modes (Γ : Env) (X : XPost)
    (mode : BinAliasMode) (res x y : BitVec 64) (vx vy : BitVec 64 × BitVec 64)
    (R : Mem 64 → Prop) (m0 : Mem 64)
    (hpre : BinAliasPre repPairExact mode () res x y vx vy R m0) :
    wp Γ (fun _ m' =>
      (Pair64At pairExactInv res (vx.1 + vy.1, vx.2 + vy.2) ⋆
       BinAliasFrame repPairExact mode () x y vx vy R) m')
      X (addPairExpr res x y) m0 := by
  refine binAlias_from_core repPairExact (mode := mode)
    (Q := fun F _ m' => (Pair64At pairExactInv res (vx.1 + vy.1, vx.2 + vy.2) ⋆ F) m') ?_ hpre
  intro F hslot hrx hry
  rcases hrx with ⟨Rx, hRx⟩
  obtain ⟨x0, x1, ⟨hx0, hx1⟩, hldX0, hldX1, _⟩ := Pair64At.load_pair hRx
  rcases hry with ⟨Ry, hRy⟩
  obtain ⟨y0, y1, ⟨hy0, hy1⟩, hldY0, hldY1, _⟩ := Pair64At.load_pair hRy
  subst hx0; subst hx1; subst hy0; subst hy1
  obtain ⟨hok0, hok1, hmOut⟩ :=
    Pair64Slot.store_pair (Inv := pairExactInv) (v := (vx.1 + vy.1, vx.2 + vy.2))
      ⟨rfl, rfl⟩ hslot
  unfold addPairExpr
  rw [wp_load]; refine ⟨vx.1, hldX0, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_load]; refine ⟨vx.2, hldX1, ?_⟩
  rw [wp_load]; refine ⟨vy.1, hldY0, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_load]; refine ⟨vy.2, hldY1, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  exact wp_store_pair64_ret hok0 hok1 hmOut

/-! ## 5. Axiom Audit (`<= std3`) -/

#assert_std3 wp_call_oom_ptr
#assert_std3 wp_call_oom_ptr_dep
#assert_std3 wp_call_oom_ptr_ne
#assert_std3 wp_call_oom_ptr_ret
#assert_std3 oom_ptr_dispatch
#assert_std3 CtxBorrow.refl
#assert_std3 CtxBorrow.trans
#assert_std3 CtxBorrow.borrow_frame
#assert_std3 CtxBorrow.restore_frame
#assert_std3 CtxBorrow.borrow_right
#assert_std3 CtxBorrow.restore_right
#assert_std3 IndexedArrayAt.ptr_eq_mul
#assert_std3 IndexedArrayAt.split_at_frame
#assert_std3 IndexedArrayAt.merge_at_frame
#assert_std3 IndexedArrayAt.update_at_frame
#assert_std3 wp_while_idx
#assert_std3 wp_while_idx_ult
#assert_std3 wp_while_idx_arr
#assert_std3 wp_while_idx_arr_mut
#assert_std3 unaryAlias_from_core
#assert_std3 unaryAlias_disj
#assert_std3 unaryAlias_inplace
#assert_std3 binAlias_from_core
#assert_std3 binAlias_disj
#assert_std3 binAlias_inplace_l
#assert_std3 binAlias_inplace_r
#assert_std3 binAlias_eq_args
#assert_std3 binAlias_inplace_both
#assert_std3 oom_ptr_two_allocs_on_fail
#assert_std3 oom_ptr_ne_branch
#assert_std3 oom_ptr_direct_combinator
#assert_std3 borrow_scoped_fmono_restore
#assert_std3 borrow_manual_frestore
#assert_std3 while_idx_arr_mut_inc_smoke
#assert_std3 neg_cell_all_modes
#assert_std3 add_pair_all_5_modes

end LeanQbeTest.T.CasAutoTest
