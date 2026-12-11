module

import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.ZeroPeel
import LeanQbe.T.OptFlatValue
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.CopyWiden

/-!
# Tests of `LeanQbe.T.ZeroPeel`

Covers:
1. Bounded 1st-iteration loop peeling (`peelSingle`) on an LEB128-style single-byte fast-path
   loop (`readByteLoop`), verifying the peeled AST, `Func.checkTFlat`, `Func.Wf`, and fast-path
   + inductive WP soundness (`Func.zeroPeel_spec`).
2. Guard behavior: `peelImmOnly` default (`true`) vs `false` on `varEntryLoop`, `peelBudget := 0`,
   `maxFnSize` cap, `unrollN := 0` / `65`, and nested/multi-block loop preservation.
3. Wide constant-fill loop widening (`widenFillSingle`):
   - Byte zero-fill (`memsetZero8`: `i8`, `0#8`, `shift = 0`, `off? = none`, `.ult`) verified over
     `array ptr xs` via `wp_store_array` and `Func.zeroPeel_spec`.
   - Shifted qword non-zero fill (`fillQwordOff`: `i64`, `off? = some`, `shift = 3`, `.ule`,
     commuted `1 + i`), checking widened AST loop count and `Func.zeroPeel_{wf,callsOk}`.
4. Direct `TFlat.wfCheck_zeroPeelWith`, `Func.zeroPeelWith_*`, `Fn.zeroPeel_*`,
   `Module.zeroPeel_ok`, and `#print axioms` verification across all 11 exported theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.ZeroPeelTest

open LeanQbe.T

/-! ## 1. Bounded 1st-iter loop peeling (`readByteLoop`) -/

/-- Single-block byte-scanning loop modeled on LEB128 varint decoding: returns immediately on a
byte `<u 128`, otherwise advances `(p + 1, n + 1)` up to `10` bytes. Entry passes `.imm 0`,
firing `peelSingle` under default `ZeroPeelConfig`. -/
def readByteLoop : Func [i64] [.bits 8] := fun _ _ (ptr, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (p, n, ()) =>
      .load (.bits 8) (.var p) fun b =>
      .let_ (op2 (.ult (.bits 8)) (.var b) (.imm 128#8)) fun (c, ()) =>
      .jnz (.var c) (.ret (.var b, ()))
        (.let_ (op2 (.add i64) (.var p) (.imm 1)) fun (p', ()) =>
         .let_ (op2 (.add i64) (.var n) (.imm 1)) fun (n', ()) =>
         .let_ (op2 (.ult i64) (.var n') (.imm 10)) fun (ok, ()) =>
         .jnz (.var ok) (.jump loop (.var p', .var n', ())) (.ret (.var b, ()))))
    (fun loop => .jump loop (.var ptr, .imm 0, ()))

theorem readByteLoop_peel_out : Func.zeroPeel readByteLoop = fun _ _ (ptr, ()) =>
    .group (sig := [[i64, i64]])
      (fun (loop, ()) => .cons (fun (p, n, ()) =>
        .load (.bits 8) (.var p) fun b2 =>
        .let_ (op2 (.ult (.bits 8)) (.var b2) (.imm 128#8)) fun (c2, ()) =>
        .jnz (.var c2) (.ret (.var b2, ()))
          (.let_ (op2 (.add i64) (.var p) (.imm 1)) fun (p2', ()) =>
           .let_ (op2 (.add i64) (.var n) (.imm 1)) fun (n2', ()) =>
           .let_ (op2 (.ult i64) (.var n2') (.imm 10)) fun (ok2, ()) =>
           .jnz (.var ok2) (.jump loop (.var p2', .var n2', ()))
             (.ret (.var b2, ())))) .nil)
      (fun (loop, ()) =>
        .let_ (op1 (.copy i64) (.var ptr)) fun (p0, ()) =>
        .let_ (op1 (.copy i64) (.imm 0)) fun (n0, ()) =>
        .load (.bits 8) (.var p0) fun b =>
        .let_ (op2 (.ult (.bits 8)) (.var b) (.imm 128#8)) fun (c, ()) =>
        .jnz (.var c) (.ret (.var b, ()))
          (.let_ (op2 (.add i64) (.var p0) (.imm 1)) fun (p', ()) =>
           .let_ (op2 (.add i64) (.var n0) (.imm 1)) fun (n', ()) =>
           .let_ (op2 (.ult i64) (.var n') (.imm 10)) fun (ok, ()) =>
           .jnz (.var ok) (.jump loop (.var p', .var n', ()))
             (.ret (.var b, ())))) := by
  t_kernel_rfl

theorem readByteLoop_wf : readByteLoop.Wf := by t_wf_reify
theorem readByteLoop_peel_wf : (Func.zeroPeel readByteLoop).Wf := Func.zeroPeel_wf readByteLoop_wf
theorem readByteLoop_peel_checkTFlat : Func.checkTFlat (Func.zeroPeel readByteLoop) = true := by
  t_kernel_rfl

theorem readByteLoop_peel_fast_spec (Γ : Env) (ptr : BitVec 64) (v : BitVec 8)
    (hv : v < 128#8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := .bits 8) ptr v ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel readByteLoop) (ptr, ()) m
      (fun (r, ()) m' => r = v ∧ m' = m) X := by
  rw [readByteLoop_peel_out]
  dsimp only [Func.spec, Func.wp]
  refine wp_loop_group (fun _ _ _ => False) ?_ ?_
  · rintro _ _ _ _ _ hFalse; exact False.elim hFalse
  · intro _ _
    wp_unfold
    refine ⟨v, loadVal_cell (by decide) hm, ?_⟩
    have hlt : BitVec.ult v 128#8 = true := BitVec.ult_iff_lt.mpr hv
    simp [hlt]

theorem readByteLoop_fast_base_spec (Γ : Env) (ptr : BitVec 64) (v : BitVec 8)
    (hv : v < 128#8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := .bits 8) ptr v ⋆ R) m) (X : XPost) :
    Func.spec Γ readByteLoop (ptr, ()) m (fun (r, ()) m' => r = v ∧ m' = m) X := by
  dsimp only [Func.spec, Func.wp, readByteLoop]
  refine wp_loop1 _ _ (fun _ (x : Tup Val [i64, i64]) m' => x.1 = ptr ∧ m' = m) ?_ ?_
  · rintro _ _ ⟨p, n, ⟨⟩⟩ m' _ ⟨rfl, rfl⟩
    refine wp_load_cell (by decide) hm ?_
    wp_unfold
    have hlt : BitVec.ult v 128#8 = true := BitVec.ult_iff_lt.mpr hv
    simp [hlt]
  · intro J hJ
    wp_unfold
    exact hJ 0 (ptr, 0#64, ()) m ⟨rfl, rfl⟩

theorem readByteLoop_zeroPeel_spec (Γ : Env) (ptr : BitVec 64) (v : BitVec 8)
    (hv : v < 128#8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := .bits 8) ptr v ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel readByteLoop) (ptr, ()) m
      (fun (r, ()) m' => r = v ∧ m' = m) X :=
  Func.zeroPeel_spec readByteLoop_wf {} (readByteLoop_fast_base_spec Γ ptr v hv R m hm X)

/-! ## 2. Configuration guards (`peelImmOnly`, `peelBudget`, `maxFnSize`, nested loops) -/

/-- Loop whose entry jump supplies only `.var` operands (`peelImmOnly := true` skips it). -/
def varEntryLoop : Func [i64, i64] [i64] := fun _ _ (n, acc0, ()) =>
  loop1 (ts := [i64, i64])
    (fun loop (i, acc, ()) =>
      .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z, ()) =>
      .jnz (.var z) (.ret (.var acc, ()))
        (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
         .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
         .jump loop (.var i', .var acc', ())))
    (fun loop => .jump loop (.var n, .var acc0, ()))

theorem varEntryLoop_wf : varEntryLoop.Wf := by t_wf_reify

theorem varEntryLoop_default_unchanged :
    Func.zeroPeel varEntryLoop = varEntryLoop := by t_kernel_rfl

theorem varEntryLoop_peelImmFalse_peels :
    Func.zeroPeelWith { peelImmOnly := false } varEntryLoop = fun _ _ (n, acc0, ()) =>
      .group (sig := [[i64, i64]])
        (fun (loop, ()) => .cons (fun (i, acc, ()) =>
          .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z2, ()) =>
          .jnz (.var z2) (.ret (.var acc, ()))
            (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc2, ()) =>
             .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i2, ()) =>
             .jump loop (.var i2, .var acc2, ()))) .nil)
        (fun (loop, ()) =>
          .let_ (op1 (.copy i64) (.var n)) fun (i0, ()) =>
          .let_ (op1 (.copy i64) (.var acc0)) fun (a0, ()) =>
          .let_ (op2 (.eq i64) (.var i0) (.imm 0)) fun (z, ()) =>
          .jnz (.var z) (.ret (.var a0, ()))
            (.let_ (op2 (.add i64) (.var a0) (.var i0)) fun (acc', ()) =>
             .let_ (op2 (.sub i64) (.var i0) (.imm 1)) fun (i', ()) =>
             .jump loop (.var i', .var acc', ()))) := by
  t_kernel_rfl

theorem readByteLoop_budget0_unchanged :
    Func.zeroPeelWith { peelBudget := 0 } readByteLoop = readByteLoop := by t_kernel_rfl

theorem readByteLoop_maxFnSize1_unchanged :
    Func.zeroPeelWith { maxFnSize := 1 } readByteLoop = readByteLoop := by t_kernel_rfl

/-- Nested loop whose outer body has `zpLoops > 0` (outer peeling blocked, inner eligible). -/
def nestedGuardLoop : Func [i64] [i64] := fun _ _ (n, ()) =>
  loop1 (ts := [i64])
    (fun outer (i, ()) =>
      .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (z, ()) =>
      .jnz (.var z) (.ret (.imm 0, ()))
        (loop1 (ts := [i64])
          (fun inner (j, ()) =>
            .let_ (op2 (.eq i64) (.var j) (.imm 0)) fun (zj, ()) =>
            .jnz (.var zj)
              (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
               .jump outer (.var i', ()))
              (.let_ (op2 (.sub i64) (.var j) (.imm 1)) fun (j', ()) =>
               .jump inner (.var j', ())))
          (fun inner => .jump inner (.imm 3, ()))))
    (fun outer => .jump outer (.var n, ()))

theorem nestedGuardLoop_wf : nestedGuardLoop.Wf := by t_wf_reify
theorem nestedGuardLoop_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel nestedGuardLoop)) = 2 := by t_kernel_rfl

/-! ## 3. Wide constant-fill loop widening (`widenFillSingle`) -/

/-- Byte-fill loop (`shift = 0`, `off? = none`, `0#8`, `.ult`): widens into an unrolled `8x i64`
zero-fill inner loop + enclosing scalar tail loop. -/
def memsetZero8 : Func [i64, i64] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.add i64) (.var ptr) (.var i)) fun (addr, ()) =>
         .store (t := .bits 8) (.imm 0#8) (.var addr)
           (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0, ()))

theorem memsetZero8_wf : memsetZero8.Wf := by t_wf_reify
theorem memsetZero8_zeroPeel_wf : (Func.zeroPeel memsetZero8).Wf := Func.zeroPeel_wf memsetZero8_wf
theorem memsetZero8_zeroPeel_checkTFlat : Func.checkTFlat (Func.zeroPeel memsetZero8) = true := by
  t_kernel_rfl

theorem memsetZero8_widens_loops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel memsetZero8)) = 2 := by t_kernel_rfl

theorem memsetZero8_disabled_unchanged :
    Func.zeroPeelWith { unrollN := 0, peelBudget := 0 } memsetZero8 = memsetZero8 := by
  t_kernel_rfl

theorem memsetZero8_unroll65_disabled :
    Func.zeroPeelWith { unrollN := 65, peelBudget := 0 } memsetZero8 = memsetZero8 := by
  t_kernel_rfl

theorem memsetZero8_array_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val (.bits 8)))
    (hxs : xs.length < 2 ^ 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ memsetZero8 (ptr, BitVec.ofNat 64 xs.length, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 8)),
          ys.length = xs.length ∧ (∀ k < xs.length, ys[k]? = some 0#8) ∧
          (array ptr ys ⋆ R) m')
      X := by
  dsimp only [Func.spec, Func.wp, memsetZero8]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i64]) m' =>
      x.1.toNat + cnt = xs.length ∧
      ∃ ys : List (Val (.bits 8)),
        ys.length = xs.length ∧ (∀ k < x.1.toNat, ys[k]? = some 0#8) ∧ (array ptr ys ⋆ R) m')
    ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hlen, hzero, hmem⟩
    dsimp only at hsum hzero
    wp_unfold
    have hn : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs]
    by_cases hlt : i < BitVec.ofNat 64 xs.length
    · have hc : BitVec.ult i (BitVec.ofNat 64 xs.length) = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < xs.length := by rw [← hn]; exact BitVec.lt_def.mp hlt
      simp only [hc, true_implies]
      have haddr : ptr + i = ptr + BitVec.ofNat 64 ((Ty.bits 8).bytes * i.toNat) := by
        rw [show (Ty.bits 8).bytes = 1 by decide, Nat.one_mul, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      obtain ⟨hok, hm''⟩ := store_array 0#8 (by decide) (by omega : i.toNat < ys.length) hmem
      refine ⟨⟨haddr ▸ hok, ?_⟩, fun h => False.elim (by cases h)⟩
      refine hJ (cnt - 1) (i + 1, ()) _ (by omega) ?_
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      have hadd : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, ys.set i.toNat 0#8, by simp [hlen], ?_,
        haddr ▸ hm''⟩
      intro k hk
      dsimp only at hk
      rw [hadd] at hk
      rw [List.getElem?_set]
      split
      · have : i.toNat < ys.length := by omega
        simp [this]
      · exact hzero k (by omega)
    · have hcf : BitVec.ult i (BitVec.ofNat 64 xs.length) = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hlt (BitVec.ult_iff_lt.mp h)
      have hige : xs.length ≤ i.toNat := by
        rw [← hn]; exact Nat.le_of_not_lt (fun h => hlt (BitVec.lt_def.mpr h))
      have hieq : i.toNat = xs.length := by omega
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hlen, fun k hk => hzero k (by omega), hmem⟩
  · intro J hJ
    wp_unfold
    refine hJ xs.length (0#64, ()) m ⟨by simp, xs, rfl, ?_, hm⟩
    intro _ hk; simp at hk

theorem memsetZero8_zeroPeel_array_spec
    (Γ : Env) (ptr : BitVec 64) (xs : List (Val (.bits 8)))
    (hxs : xs.length < 2 ^ 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel memsetZero8) (ptr, BitVec.ofNat 64 xs.length, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 8)),
          ys.length = xs.length ∧ (∀ k < xs.length, ys[k]? = some 0#8) ∧
          (array ptr ys ⋆ R) m')
      X :=
  Func.zeroPeel_spec memsetZero8_wf {} (memsetZero8_array_spec Γ ptr xs hxs R m hm X)

/-- Shifted qword non-zero fill (`shift = 3`, `off? = some`, `.ule`, commuted `1 + i`). -/
def fillQwordOff : Func [i64, i64, i64, i64] [i64] := fun _ _ (base, off, init, bnd, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ule i64) (.var i) (.var bnd)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.add i64) (.var off) (.var i)) fun (idx, ()) =>
         .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (scaled, ()) =>
         .let_ (op2 (.add i64) (.var base) (.var scaled)) fun (addr, ()) =>
         .store (t := i64) (.imm 0x0102030405060708#64) (.var addr)
           (.let_ (op2 (.add i64) (.imm 1) (.var i)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var base, ())))
    (fun loop => .jump loop (.var init, ()))

theorem fillQwordOff_wf : fillQwordOff.Wf := by t_wf_reify
theorem fillQwordOff_zeroPeel_wf : (Func.zeroPeel fillQwordOff).Wf :=
  Func.zeroPeel_wf fillQwordOff_wf
theorem fillQwordOff_zeroPeel_checkTFlat : Func.checkTFlat (Func.zeroPeel fillQwordOff) = true := by
  t_kernel_rfl
theorem fillQwordOff_widens_loops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel fillQwordOff)) = 2 := by t_kernel_rfl

theorem fillQwordOff_zeroPeel_callsOk :
    ((Func.zeroPeel fillQwordOff) (fun _ => Unit) (fun _ => Unit) (Tup.units _)).callsOk [] [] := by
  apply Func.zeroPeel_callsOk fillQwordOff_wf
  dsimp only [fillQwordOff, loop1, Expr.callsOk, Blocks.callsOk]
  trivial

/-! ## 4. Direct `TFlat`, `Func.zeroPeelWith`, `Fn.zeroPeel`, `Module.zeroPeel_ok`, and axioms -/

theorem reified_wfCheck_zeroPeelWith :
    (TFlat.zeroPeelWith {} (reifyFunc memsetZero8)).wfCheck
      (pushTypes [i64, i64] []) [] = true := by
  apply TFlat.wfCheck_zeroPeelWith
  decide

theorem readByteLoop_zeroPeelWith_wf :
    (Func.zeroPeelWith { peelBudget := 36 } readByteLoop).Wf :=
  Func.zeroPeelWith_wf { peelBudget := 36 } readByteLoop_wf

def readByteLoopFn : Fn := ⟨"readByteLoop", [i64], [.bits 8], readByteLoop⟩
def memsetZero8Fn : Fn := ⟨"memsetZero8", [i64, i64], [i64], memsetZero8⟩

theorem memsetZero8Fn_sig :
    memsetZero8Fn.zeroPeel.name = "memsetZero8" ∧
    memsetZero8Fn.zeroPeel.as = [i64, i64] ∧
    memsetZero8Fn.zeroPeel.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

theorem memsetZero8Fn_wf : (memsetZero8Fn.zeroPeel).Wf :=
  Fn.zeroPeel_wf (fn := memsetZero8Fn) memsetZero8_wf

theorem memsetZero8Fn_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val (.bits 8)))
    (hxs : xs.length < 2 ^ 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (memsetZero8Fn.zeroPeel).body (ptr, BitVec.ofNat 64 xs.length, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 8)),
          ys.length = xs.length ∧ (∀ k < xs.length, ys[k]? = some 0#8) ∧
          (array ptr ys ⋆ R) m')
      X :=
  Fn.zeroPeel_spec memsetZero8Fn memsetZero8_wf {}
    (memsetZero8_array_spec Γ ptr xs hxs R m hm X)

def sampleModule : Module := { fns := [readByteLoopFn, memsetZero8Fn] }

def emptyEnv : Env := fun _ _ _ _ _ _ _ => False

theorem sampleModule_ok :
    ModuleOk emptyEnv { sampleModule with fns := sampleModule.fns.map (Fn.zeroPeel · {}) } := by
  refine Module.zeroPeel_ok (Γ := emptyEnv) ?_ {}
  refine ⟨by
    simp [Module.namesNodup, Module.names, sampleModule, readByteLoopFn, memsetZero8Fn], ?_⟩
  intro pre fn post hsplit
  dsimp only [sampleModule] at hsplit
  rcases pre with _ | ⟨a, pre⟩
  · cases hsplit
    refine ⟨readByteLoop_wf, ?_, fun _ _ _ _ h => False.elim h⟩
    dsimp only [Fn.callsOk, readByteLoopFn, readByteLoop, loop1, Expr.callsOk, Blocks.callsOk]
    trivial
  · rcases pre with _ | ⟨_, pre⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl, rfl⟩
      refine ⟨memsetZero8_wf, ?_, fun _ _ _ _ h => False.elim h⟩
      dsimp only [Fn.callsOk, memsetZero8Fn, memsetZero8, loop1, Expr.callsOk, Blocks.callsOk]
      trivial
    · have hlen := congrArg List.length hsplit
      simp at hlen

/-! ## 5. Regression: `> 600`-node fill function widened under default `maxFnSize` (`4000`) -/

/-- Balanced `.jnz` tree of depth `d` embedding `mainE` alongside `altE` (`> 600` nodes at depth
`9`, keeping AST recursion depth `O(d)`). -/
def padBranch {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → Expr V L rs → Expr V L rs → Expr V L rs
  | 0, mainE, _ => mainE
  | n + 1, mainE, altE =>
    .jnz (.imm false) (padBranch n altE altE) (padBranch n mainE altE)

private theorem padBranch_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (n : Nat) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {m₁ a₁ : Expr V₁ L₁ rs} {m₂ a₂ : Expr V₂ L₂ rs}
    (hm : Wf G D m₁ m₂) (ha : Wf G D a₁ a₂) :
    Wf G D (padBranch n m₁ a₁) (padBranch n m₂ a₂) := by
  induction n generalizing m₁ m₂ a₁ a₂ with
  | zero => exact hm
  | succ _ ih => exact .jnz (.imm _) (ih ha ha) (ih hm ha)

/-- Byte zero-fill loop embedded in a `> 600`-node body (`zpSize > 600`, depth `< 25`). -/
def bigMemsetZero8 : Func [i64, i64] [i64] := fun V L (ptr, n, ()) =>
  padBranch 9 (memsetZero8 V L (ptr, n, ())) (.ret (.imm 0, ()))

theorem bigMemsetZero8_wf : bigMemsetZero8.Wf :=
  fun _ _ _ _ _ _ =>
    padBranch_wf 9 (memsetZero8_wf _ _ _ _ _ _) (.ret (.cons (.imm _) .nil))

theorem bigMemsetZero8_size_gt_600 :
    ZeroPeel.zpSize (reifyFunc bigMemsetZero8) > 600 := by decide

theorem bigMemsetZero8_cap600_unchanged :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeelWith { maxFnSize := 600 } bigMemsetZero8)) = 1 := by
  decide

theorem bigMemsetZero8_widens_loops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel bigMemsetZero8)) = 2 := by t_kernel_rfl

theorem bigMemsetZero8_zeroPeel_wf : (Func.zeroPeel bigMemsetZero8).Wf :=
  Func.zeroPeel_wf bigMemsetZero8_wf

#assert_std3 LeanQbe.T.TFlat.wfCheck_zeroPeelWith
#assert_std3 LeanQbe.T.Func.zeroPeelWith_wf
#assert_std3 LeanQbe.T.Func.zeroPeelWith_spec
#assert_std3 LeanQbe.T.Func.zeroPeelWith_callsOk
#assert_std3 LeanQbe.T.Func.zeroPeel_wf
#assert_std3 LeanQbe.T.Func.zeroPeel_spec
#assert_std3 LeanQbe.T.Func.zeroPeel_callsOk
#assert_std3 LeanQbe.T.Fn.zeroPeel_wf
#assert_std3 LeanQbe.T.Fn.zeroPeel_spec
#assert_std3 LeanQbe.T.Fn.zeroPeel_callsOk
#assert_std3 LeanQbe.T.Module.zeroPeel_ok
#assert_std3 LeanQbe.T.ZeroPeelTest.readByteLoop_peel_fast_spec
#assert_std3 LeanQbe.T.ZeroPeelTest.memsetZero8_zeroPeel_array_spec
#assert_std3 LeanQbe.T.ZeroPeelTest.bigMemsetZero8_zeroPeel_wf

/-! ## 6. Constant-trip full unrolling (`constUnrollSingle`, `1 ≤ trip ≤ 16`) -/

private def countStoresTF {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .call _ _ _ k _ => countStoresTF k
  | .store _ _ k => 1 + countStoresTF k
  | .jnz _ t e => countStoresTF t + countStoresTF e
  | .group bs k => countStoresBs bs + countStoresTF k
  | _ => 0
where
  countStoresBs {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
    | _, .nil => 0
    | _, .cons b bs => countStoresTF b + countStoresBs bs

private def countOpsTF {rs : List Ty} (pred : {as rs' : List Ty} → OpCode as rs' → Bool) :
    TFlat rs → Nat
  | .let_ op k => (if pred op.code then 1 else 0) + countOpsTF pred k
  | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countOpsTF pred k
  | .jnz _ t e => countOpsTF pred t + countOpsTF pred e
  | .group bs k => countOpsBs pred bs + countOpsTF pred k
  | _ => 0
where
  countOpsBs {rs : List Ty} (pred : {as rs' : List Ty} → OpCode as rs' → Bool) :
      {sig : List (List Ty)} → TBlocks rs sig → Nat
    | _, .nil => 0
    | _, .cons b bs => countOpsTF pred b + countOpsBs pred bs

def arrStoreBody32 {K : Ty → Type} {KL : List Ty → Type}
    (isLt : Bool) (bnd : BitVec 32) (v : BitVec 64) (ptr : K i64)
    (loop : KL [i32]) (st : Tup K [i32]) : Expr K KL [i64] :=
  let (i, ()) := st
  .let_ (op2 (.cmp (if isLt then .ult else .ule) i32 .bool rfl) (.var i) (.imm bnd))
    fun (cond, ()) =>
    .jnz (.var cond)
      (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
       .let_ (op2 (.shl i64) (.var i64v) (.imm 3)) fun (scaled, ()) =>
       .let_ (op2 (.add i64) (.var ptr) (.var scaled)) fun (addr, ()) =>
       .store (t := i64) (.imm v) (.var addr)
         (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
          .jump loop (.var i', ())))
      (.ret (.var ptr, ()))

def mkArrStoreLoop32 (isLt : Bool) (initOff bnd : BitVec 32) (addInit : Bool)
    (v : BitVec 64) : Func [i64] [i64] := fun _ _ (ptr, ()) =>
  if addInit then
    .let_ (op2 (.add i32) (.imm initOff) (.imm 1#32)) fun (s0, ()) =>
      loop1 (ts := [i32]) (arrStoreBody32 isLt bnd v ptr) (fun loop => .jump loop (.var s0, ()))
  else
    loop1 (ts := [i32]) (arrStoreBody32 isLt bnd v ptr) (fun loop => .jump loop (.imm initOff, ()))

private def postFoldCopy (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  OptFlatValue.foldFlat as (OptFlatValue.copyFlat as tf)

private def isZextOrShl : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .zext _ _ | _, _, .shl _ => true
  | _, _, _ => false

private def isOrOrShl : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .or _ | _, _, .shl _ => true
  | _, _, _ => false

/-- 4-trip `i32` `.ult` loop: unrolls to straight-line code (`zpLoops = 0`, 4 stores). -/
def constLoop4Ult : Func [i64] [i64] := mkArrStoreLoop32 true 0#32 4#32 false 0#64
/-- 4-trip `i32` `.ule` loop (`0..3`): unrolls to straight-line code (`zpLoops = 0`, 4 stores). -/
def constLoop4Ule : Func [i64] [i64] := mkArrStoreLoop32 false 0#32 3#32 false 7#64

theorem constLoop4Ult_wf : constLoop4Ult.Wf := by t_wf_reify
theorem constLoop4Ult_zeroPeel_wf : (Func.zeroPeel constLoop4Ult).Wf :=
  Func.zeroPeel_wf constLoop4Ult_wf
theorem constLoop4Ult_zeroPeel_callsOk :
    ((Func.zeroPeel constLoop4Ult) (fun _ => Unit) (fun _ => Unit)
      (Tup.units _)).callsOk [] [] := by
  apply Func.zeroPeel_callsOk constLoop4Ult_wf
  dsimp only [constLoop4Ult, mkArrStoreLoop32, arrStoreBody32, loop1,
    Expr.callsOk, Blocks.callsOk]
  trivial
theorem constLoop4Ult_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel constLoop4Ult)) = 0 := by t_kernel_rfl
theorem constLoop4Ult_stores :
    countStoresTF (reifyFunc (Func.zeroPeel constLoop4Ult)) = 4 := by t_kernel_rfl
theorem constLoop4Ult_checkTFlat : Func.checkTFlat (Func.zeroPeel constLoop4Ult) = true := by
  t_kernel_rfl

theorem constLoop4Ult_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val (.bits 64)))
    (hlen : xs.length = 4) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ constLoop4Ult (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 64)),
          ys.length = 4 ∧ (∀ k < 4, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m')
      X := by
  dsimp only [Func.spec, Func.wp, constLoop4Ult, mkArrStoreLoop32, arrStoreBody32]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = 4 ∧
      ∃ ys : List (Val (.bits 64)),
        ys.length = 4 ∧ (∀ k < x.1.toNat, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m')
    ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hyl, hyz, hmy⟩
    dsimp only [arrStoreBody32] at hsum hyz ⊢
    wp_unfold
    by_cases hlt : i < 4#32
    · have hc : BitVec.ult i 4#32 = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < 4 := BitVec.lt_def.mp hlt
      simp only [hc, true_implies]
      have hZext : (BitVec.zeroExtend 64 i).toNat = i.toNat := by
        change (BitVec.setWidth 64 i).toNat = i.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have haddr : ptr + (BitVec.zeroExtend 64 i <<< 3) =
          ptr + BitVec.ofNat 64 ((Ty.bits 64).bytes * i.toNat) := by
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [show (Ty.bits 64).bytes = 8 by rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [hZext, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨hok, hm''⟩ := store_array 0#64 (by decide) (by omega : i.toNat < ys.length) hmy
      refine ⟨⟨haddr ▸ hok, ?_⟩, fun h => False.elim (by cases h)⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have h1 : (1#32).toNat = 1 := rfl
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, ys.set i.toNat 0#64, by simp [hyl], ?_, haddr ▸ hm''⟩
      intro k hk
      dsimp only at hk
      rw [hadd] at hk
      rw [List.getElem?_set]
      split
      · simp [show i.toNat < ys.length by omega]
      · exact hyz k (by omega)
    · have hcf : BitVec.ult i 4#32 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hlt (BitVec.ult_iff_lt.mp h)
      have hige : 4 ≤ i.toNat := Nat.le_of_not_lt (fun h => hlt (BitVec.lt_def.mpr h))
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hyl, fun k hk => hyz k (by omega), hmy⟩
  · intro J hJ
    wp_unfold
    refine hJ 4 (0#32, ()) m ⟨by simp, xs, hlen, ?_, hm⟩
    intro _ hk; simp at hk

theorem constLoop4Ult_zeroPeel_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val (.bits 64)))
    (hlen : xs.length = 4) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel constLoop4Ult) (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 64)),
          ys.length = 4 ∧ (∀ k < 4, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m')
      X :=
  Func.zeroPeel_spec constLoop4Ult_wf {} (constLoop4Ult_spec Γ ptr xs hlen R m hm X)

theorem constLoop4Ule_wf : constLoop4Ule.Wf := by t_wf_reify
theorem constLoop4Ule_zeroPeel_wf : (Func.zeroPeel constLoop4Ule).Wf :=
  Func.zeroPeel_wf constLoop4Ule_wf
theorem constLoop4Ule_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel constLoop4Ule)) = 0 := by t_kernel_rfl
theorem constLoop4Ule_stores :
    countStoresTF (reifyFunc (Func.zeroPeel constLoop4Ule)) = 4 := by t_kernel_rfl

/-- 8-trip `i64` `.ult` loop (`0..7`). -/
def constLoop8U64 : Func [i64] [i64] := fun _ _ (ptr, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.imm 8#64)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 3)) fun (scaled, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var scaled)) fun (addr, ()) =>
         .store (t := i64) (.imm 9#64) (.var addr)
           (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

theorem constLoop8U64_wf : constLoop8U64.Wf := by t_wf_reify
theorem constLoop8U64_zeroPeel_wf : (Func.zeroPeel constLoop8U64).Wf :=
  Func.zeroPeel_wf constLoop8U64_wf
theorem constLoop8U64_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel constLoop8U64)) = 0 := by t_kernel_rfl
theorem constLoop8U64_stores :
    countStoresTF (reifyFunc (Func.zeroPeel constLoop8U64)) = 8 := by t_kernel_rfl
theorem constLoop8U64_checkTFlat : Func.checkTFlat (Func.zeroPeel constLoop8U64) = true := by
  t_kernel_rfl

/-- 16-trip `ar_dzero` shape after `peelFast`: `init = 0 + 1`, `i <u 16` (`15` iterations left). -/
def arDzeroPeeledShape : Func [i64] [i64] := mkArrStoreLoop32 true 0#32 16#32 true 0#64

theorem arDzeroPeeledShape_wf : arDzeroPeeledShape.Wf := by t_wf_reify
theorem arDzeroPeeledShape_zeroPeel_wf : (Func.zeroPeel arDzeroPeeledShape).Wf :=
  Func.zeroPeel_wf arDzeroPeeledShape_wf
theorem arDzeroPeeledShape_zeroPeel_callsOk :
    ((Func.zeroPeel arDzeroPeeledShape) (fun _ => Unit) (fun _ => Unit) (Tup.units _)).callsOk
      [] [] := by
  apply Func.zeroPeel_callsOk arDzeroPeeledShape_wf
  dsimp only [arDzeroPeeledShape, mkArrStoreLoop32, arrStoreBody32, loop1,
    Expr.callsOk, Blocks.callsOk]
  trivial
theorem arDzeroPeeledShape_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel arDzeroPeeledShape)) = 0 := by t_kernel_rfl
theorem arDzeroPeeledShape_stores :
    countStoresTF (reifyFunc (Func.zeroPeel arDzeroPeeledShape)) = 15 := by t_kernel_rfl
theorem arDzeroPeeledShape_folded_no_iv_ops :
    countOpsTF isZextOrShl (postFoldCopy [i64]
      (reifyFunc (Func.zeroPeel arDzeroPeeledShape))) = 0 := by t_kernel_rfl

/-- 16-trip `ar_daxpy` shape (`a[i] += s * b[i]` for `i = 0..15`). -/
def arDaxpyShape : Func [i64, i64, i64] [i64] := fun _ _ (a, b, s, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.imm 16#32)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var b) (.var off)) fun (pb, ()) =>
         .load i64 (.var pb) fun bv =>
         .let_ (op2 (.mul i64) (.var s) (.var bv)) fun (prod, ()) =>
         .let_ (op2 (.add i64) (.var a) (.var off)) fun (pa, ()) =>
         .load i64 (.var pa) fun av =>
         .let_ (op2 (.add i64) (.var av) (.var prod)) fun (sum, ()) =>
         .store (t := i64) (.var sum) (.var pa)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var a, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem arDaxpyShape_wf : arDaxpyShape.Wf := by t_wf_reify
theorem arDaxpyShape_zeroPeel_wf : (Func.zeroPeel arDaxpyShape).Wf :=
  Func.zeroPeel_wf arDaxpyShape_wf
theorem arDaxpyShape_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel arDaxpyShape)) = 0 := by t_kernel_rfl
theorem arDaxpyShape_stores :
    countStoresTF (reifyFunc (Func.zeroPeel arDaxpyShape)) = 16 := by t_kernel_rfl
theorem arDaxpyShape_folded_no_iv_ops :
    countOpsTF isZextOrShl (postFoldCopy [i64, i64, i64]
      (reifyFunc (Func.zeroPeel arDaxpyShape))) = 0 := by t_kernel_rfl

/-- 16-trip `ar_dmul` constant `i | j` folding shape (`c[4 | j] = b[j]`, `0 ≤ j < 16`). -/
def arDmulOrFoldShape : Func [i64, i64] [i64] := fun _ _ (c, b, ()) =>
  .let_ (op1 (.copy i32) (.imm 4#32)) fun (ivI, ()) =>
  loop1 (ts := [i32])
    (fun loop (j, ()) =>
      .let_ (op2 (.ult i32) (.var j) (.imm 16#32)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.or i32) (.var ivI) (.var j)) fun (ij, ()) =>
         .let_ (op1 (.zext 32 64) (.var ij)) fun (ij64, ()) =>
         .let_ (op2 (.shl i64) (.var ij64) (.imm 3)) fun (offC, ()) =>
         .let_ (op2 (.add i64) (.var c) (.var offC)) fun (pc, ()) =>
         .let_ (op1 (.zext 32 64) (.var j)) fun (j64, ()) =>
         .let_ (op2 (.shl i64) (.var j64) (.imm 3)) fun (offB, ()) =>
         .let_ (op2 (.add i64) (.var b) (.var offB)) fun (pb, ()) =>
         .load i64 (.var pb) fun bv =>
         .store (t := i64) (.var bv) (.var pc)
           (.let_ (op2 (.add i32) (.var j) (.imm 1#32)) fun (j', ()) =>
            .jump loop (.var j', ())))
        (.ret (.var c, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem arDmulOrFoldShape_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel arDmulOrFoldShape)) = 0 := by t_kernel_rfl
theorem arDmulOrFoldShape_folded_or_shl_zero :
    countOpsTF isOrOrShl (postFoldCopy [i64, i64]
      (reifyFunc (Func.zeroPeel arDmulOrFoldShape))) = 0 := by t_kernel_rfl

-- Negative tests: non-constant, >16 trip, 0 trip, ule wrap, >28 body, nested loop, unrollN=0, j0
def varInitLoop16 : Func [i64, i32] [i64] := fun _ _ (ptr, s0, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.imm 16#32)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 3)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .store (t := i64) (.imm 0#64) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.var s0, ()))

def constLoop17 : Func [i64] [i64] := mkArrStoreLoop32 true 0#32 17#32 false 0#64
def constLoop0Trip : Func [i64] [i64] := mkArrStoreLoop32 true 16#32 16#32 false 0#64
def constLoopUleWrap : Func [i64] [i64] :=
  mkArrStoreLoop32 false 0xFFFFFFF8#32 0xFFFFFFFF#32 false 0#64

def addChain32 {K : Ty → Type} {KL : List Ty → Type}
    (n : Nat) (x : K i32) (k : K i32 → Expr K KL [i64]) : Expr K KL [i64] :=
  match n with
  | 0 => k x
  | n + 1 => .let_ (op2 (.add i32) (.var x) (.imm 1#32)) fun (x', ()) => addChain32 n x' k

def constLoopOverBody : Func [i64, i32] [i64] := fun _ _ (ptr, x, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.imm 4#32)) fun (cond, ()) =>
      .jnz (.var cond)
        (addChain32 25 x fun v =>
          .let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
          .let_ (op2 (.shl i64) (.var i64v) (.imm 3)) fun (scaled, ()) =>
          .let_ (op2 (.add i64) (.var ptr) (.var scaled)) fun (addr, ()) =>
          .store (t := i64) (.imm 0#64) (.var addr)
            (.let_ (op2 (.add i32) (.var v) (.var i)) fun (vi, ()) =>
             .store (t := i32) (.var vi) (.var addr)
               (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
                .jump loop (.var i', ()))))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

def constLoopNested : Func [i64, i64] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loopO (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.imm 4#32)) fun (cO, ()) =>
      .jnz (.var cO)
        (loop1 (ts := [i64])
          (fun loopI (j, ()) =>
            .let_ (op2 (.ult i64) (.var j) (.var n)) fun (cI, ()) =>
            .jnz (.var cI)
              (.let_ (op2 (.add i64) (.var ptr) (.var j)) fun (a, ()) =>
               .load (.bits 8) (.var a) fun _ =>
               .let_ (op2 (.add i64) (.var j) (.imm 1#64)) fun (j', ()) =>
               .jump loopI (.var j', ()))
              (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
               .jump loopO (.var i', ())))
          (fun loopI => .jump loopI (.imm 0#64, ())))
        (.ret (.var ptr, ())))
    (fun loopO => .jump loopO (.imm 0#32, ()))

theorem neg_varInit_keeps_loop :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel varInitLoop16)) > 0 :=
  of_decide_eq_true (by t_kernel_rfl)
theorem neg_memsetZero8_keeps_loop :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel memsetZero8)) = 2 := by t_kernel_rfl
theorem neg_trip17_keeps_loop :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel constLoop17)) > 0 :=
  of_decide_eq_true (by t_kernel_rfl)
theorem neg_trip0_constUnroll_none :
    (match reifyFunc constLoop0Trip with
    | .group (sig := [ts0]) (.cons body .nil) k =>
      (ZeroPeel.constUnrollSingle {} #[] ts0 body k).isNone
    | _ => false) = true := by t_kernel_rfl
theorem neg_uleWrap_constUnroll_none :
    (match reifyFunc constLoopUleWrap with
    | .group (sig := [ts0]) (.cons body .nil) k =>
      (ZeroPeel.constUnrollSingle {} #[] ts0 body k).isNone
    | _ => false) = true := by t_kernel_rfl
theorem neg_overBudget_constUnroll_none :
    (match reifyFunc constLoopOverBody with
    | .group (sig := [ts0]) (.cons body .nil) k =>
      (ZeroPeel.constUnrollSingle {} #[] ts0 body k).isNone
    | _ => false) = true := by t_kernel_rfl
theorem neg_overBudget_keeps_loop :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel constLoopOverBody)) > 0 :=
  of_decide_eq_true (by t_kernel_rfl)
theorem neg_nested_keeps_loop :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel constLoopNested)) > 0 :=
  of_decide_eq_true (by t_kernel_rfl)
theorem neg_unroll0_keeps_loop :
    ZeroPeel.zpLoops (reifyFunc
      (Func.zeroPeelWith { unrollN := 0, peelBudget := 0 } constLoop4Ult)) = 1 := by
  t_kernel_rfl
theorem neg_falseJ0_constUnroll_none :
    let body : TFlat [i64] :=
      .let_ (op2 (.ult i32) (.var 0) (.imm 4#32))
        (.jnz (.var 0)
          (.let_ (op2 (.add i32) (.var 1) (.imm 1#32)) (.jump (ts := [i32]) 0 (.var 0, ())))
          (.jump (ts := [i32]) 0 (.var 1, ())))
    let k : TFlat [i64] := .jump (ts := [i32]) 0 (.imm 0#32, ())
    (ZeroPeel.constUnrollSingle {} #[] [i32] body k).isNone = true := by
  dsimp only
  t_kernel_rfl

#assert_std3 LeanQbe.T.ZeroPeelTest.constLoop4Ult_zeroPeel_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.constLoop4Ult_zeroPeel_callsOk
#assert_std3 LeanQbe.T.ZeroPeelTest.constLoop4Ult_zeroPeel_spec
#assert_std3 LeanQbe.T.ZeroPeelTest.arDzeroPeeledShape_zeroPeel_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.arDzeroPeeledShape_zeroPeel_callsOk
#assert_std3 LeanQbe.T.ZeroPeelTest.arDaxpyShape_zeroPeel_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.arDzeroPeeledShape_folded_no_iv_ops

/-! ## 7. PR #2 Regressions: Small-Fill Unroll, Indirect-Store Guard & `c0` Cleanup -/

private theorem padBranch_wp {Γ : Env} {rs : List Ty} {Q : Tup Val rs → Mem 64 → Prop}
    {X : XPost} (n : Nat) {mainE altE : Expr Val Cont rs} {m : Mem 64}
    (hm : wp Γ Q X mainE m) :
    wp Γ Q X (padBranch n mainE altE) m := by
  induction n generalizing mainE altE with
  | zero => exact hm
  | succ _ ih =>
    dsimp only [padBranch]
    wp_unfold
    exact ih hm

/-- Constant 16-qword `i64` zero-fill loop (`0..15`, `128B`). -/
def smallConstFill16_64 : Func [i64] [i64] := fun _ _ (ptr, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.imm 16#64)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op2 (.shl i64) (.var i) (.imm 3#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .store (t := i64) (.imm 0#64) (.var addr)
           (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

/-- `16 × i64` constant zero fill embedded in `> 600`-node function (`effConfig` disables
`constUnrollSingle`, so `widenFillSingle.trySmallConstFill` emits the 128B unroll). -/
def bigSmallConstFill16_64 : Func [i64] [i64] := fun V L (ptr, ()) =>
  padBranch 9 (smallConstFill16_64 V L (ptr, ())) (.ret (.imm 0, ()))

/-- Constant 16-qword `u32` zero-fill loop (`ar_dzero` shape, `0#32 ..< 16#32`, `128B`). -/
def smallConstFill16_32 : Func [i64] [i64] :=
  mkArrStoreLoop32 true 0#32 16#32 false 0#64

/-- `ar_dzero` shape inside `> 600`-node function (`widenFillExt.trySmallConstFill`). -/
def bigSmallConstFill16_32 : Func [i64] [i64] := fun V L (ptr, ()) =>
  padBranch 9 (smallConstFill16_32 V L (ptr, ())) (.ret (.imm 0, ()))

/-- Constant 13-byte `u32` zero-fill (`1 × i64` + `5 × i8` remainder stores in `mkSmallFill`). -/
def smallConstFill13_8 : Func [i64] [i64] := fun _ _ (ptr, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.imm 13#32)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var i64v)) fun (addr, ()) =>
         .store (t := .bits 8) (.imm 0#8) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- 13-byte zero-fill inside `> 600`-node function. -/
def bigSmallConstFill13_8 : Func [i64] [i64] := fun V L (ptr, ()) =>
  padBranch 9 (smallConstFill13_8 V L (ptr, ())) (.ret (.imm 0, ()))

/-- Boundary: 17-qword (`136B > 128B`) `u32` fill inside `> 600`-node function falls back to
wide loop + scalar do-while tail (`zpLoops == 2`). -/
def bigSmallConstFill17_32 : Func [i64] [i64] := fun V L (ptr, ()) =>
  padBranch 9 (constLoop17 V L (ptr, ())) (.ret (.imm 0, ()))

theorem smallConstFill16_64_wf : smallConstFill16_64.Wf := by t_wf_reify
theorem bigSmallConstFill16_64_wf : bigSmallConstFill16_64.Wf :=
  fun _ _ _ _ _ _ =>
    padBranch_wf 9 (smallConstFill16_64_wf _ _ _ _ _ _) (.ret (.cons (.imm _) .nil))
theorem bigSmallConstFill16_64_zp_wf : (Func.zeroPeel bigSmallConstFill16_64).Wf :=
  Func.zeroPeel_wf bigSmallConstFill16_64_wf

theorem smallConstFill16_32_wf : smallConstFill16_32.Wf := by t_wf_reify
theorem bigSmallConstFill16_32_wf : bigSmallConstFill16_32.Wf :=
  fun _ _ _ _ _ _ =>
    padBranch_wf 9 (smallConstFill16_32_wf _ _ _ _ _ _) (.ret (.cons (.imm _) .nil))
theorem bigSmallConstFill16_32_zp_wf : (Func.zeroPeel bigSmallConstFill16_32).Wf :=
  Func.zeroPeel_wf bigSmallConstFill16_32_wf

theorem smallConstFill13_8_wf : smallConstFill13_8.Wf := by t_wf_reify
theorem bigSmallConstFill13_8_wf : bigSmallConstFill13_8.Wf :=
  fun _ _ _ _ _ _ =>
    padBranch_wf 9 (smallConstFill13_8_wf _ _ _ _ _ _) (.ret (.cons (.imm _) .nil))
theorem bigSmallConstFill13_8_zp_wf : (Func.zeroPeel bigSmallConstFill13_8).Wf :=
  Func.zeroPeel_wf bigSmallConstFill13_8_wf

theorem constLoop17_wf : constLoop17.Wf := by t_wf_reify
theorem bigSmallConstFill17_32_wf : bigSmallConstFill17_32.Wf :=
  fun _ _ _ _ _ _ =>
    padBranch_wf 9 (constLoop17_wf _ _ _ _ _ _) (.ret (.cons (.imm _) .nil))
theorem bigSmallConstFill17_32_zp_wf : (Func.zeroPeel bigSmallConstFill17_32).Wf :=
  Func.zeroPeel_wf bigSmallConstFill17_32_wf

theorem bigSmallConstFill16_64_eff0 :
    (ZeroPeel.effConfig {} (reifyFunc bigSmallConstFill16_64)).constUnrollMaxTrip = 0 := by
  t_kernel_rfl
theorem bigSmallConstFill16_64_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel bigSmallConstFill16_64)) = 0 := by t_kernel_rfl
theorem bigSmallConstFill16_64_stores :
    countStoresTF (reifyFunc (Func.zeroPeel bigSmallConstFill16_64)) = 16 := by t_kernel_rfl
theorem bigSmallConstFill16_64_checkTFlat :
    Func.checkTFlat (Func.zeroPeel bigSmallConstFill16_64) = true := by t_kernel_rfl

theorem bigSmallConstFill16_32_eff0 :
    (ZeroPeel.effConfig {} (reifyFunc bigSmallConstFill16_32)).constUnrollMaxTrip = 0 := by
  t_kernel_rfl
theorem bigSmallConstFill16_32_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel bigSmallConstFill16_32)) = 0 := by t_kernel_rfl
theorem bigSmallConstFill16_32_stores :
    countStoresTF (reifyFunc (Func.zeroPeel bigSmallConstFill16_32)) = 16 := by t_kernel_rfl
theorem bigSmallConstFill16_32_checkTFlat :
    Func.checkTFlat (Func.zeroPeel bigSmallConstFill16_32) = true := by t_kernel_rfl

theorem bigSmallConstFill13_8_eff0 :
    (ZeroPeel.effConfig {} (reifyFunc bigSmallConstFill13_8)).constUnrollMaxTrip = 0 := by
  t_kernel_rfl
theorem bigSmallConstFill13_8_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel bigSmallConstFill13_8)) = 0 := by t_kernel_rfl
theorem bigSmallConstFill13_8_stores :
    countStoresTF (reifyFunc (Func.zeroPeel bigSmallConstFill13_8)) = 6 := by t_kernel_rfl
theorem bigSmallConstFill13_8_checkTFlat :
    Func.checkTFlat (Func.zeroPeel bigSmallConstFill13_8) = true := by t_kernel_rfl

theorem bigSmallConstFill17_32_widens :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel bigSmallConstFill17_32)) = 2 := by t_kernel_rfl

theorem smallConstFill16_64_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val i64))
    (hlen : xs.length = 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ smallConstFill16_64 (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val i64),
          ys.length = 16 ∧ (∀ k < 16, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, smallConstFill16_64]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i64]) m' =>
      x.1.toNat + cnt = 16 ∧
      ∃ ys : List (Val i64),
        ys.length = 16 ∧ (∀ k < x.1.toNat, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m') ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hyl, hyz, hmy⟩
    dsimp only at hsum hyz ⊢
    wp_unfold
    by_cases hlt : i < 16#64
    · have hc : BitVec.ult i 16#64 = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < 16 := BitVec.lt_def.mp hlt
      simp only [hc, true_implies]
      have haddr : ptr + (i <<< 3#64) = ptr + BitVec.ofNat 64 (i64.bytes * i.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [show (i <<< 3#64 : BitVec 64) = i <<< (3 : Nat) from rfl,
          show i64.bytes = 8 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨hok, hm''⟩ := store_array 0#64 (by decide) (by omega : i.toNat < ys.length) hmy
      refine ⟨⟨haddr ▸ hok, ?_⟩, fun h => False.elim (by cases h)⟩
      refine hJ (cnt - 1) (i + 1#64, ()) _ (by omega) ?_
      have hadd : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, ys.set i.toNat 0#64, by simp [hyl], ?_, haddr ▸ hm''⟩
      intro k hk; dsimp only at hk; rw [hadd] at hk; rw [List.getElem?_set]; split
      · simp [show i.toNat < ys.length by omega]
      · exact hyz k (by omega)
    · have hcf : BitVec.ult i 16#64 = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : 16 ≤ i.toNat := Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hyl, fun k hk => hyz k (by omega), hmy⟩
  · intro J hJ; wp_unfold
    refine hJ 16 (0#64, ()) m ⟨by simp, xs, hlen, ?_, hm⟩
    intro _ hk; simp at hk

theorem bigSmallConstFill16_64_zeroPeel_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val i64))
    (hlen : xs.length = 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel bigSmallConstFill16_64) (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val i64),
          ys.length = 16 ∧ (∀ k < 16, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m') X :=
  Func.zeroPeel_spec bigSmallConstFill16_64_wf {}
    (padBranch_wp 9 (smallConstFill16_64_spec Γ ptr xs hlen R m hm X))

theorem smallConstFill16_32_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val i64))
    (hlen : xs.length = 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ smallConstFill16_32 (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val i64),
          ys.length = 16 ∧ (∀ k < 16, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, smallConstFill16_32, mkArrStoreLoop32, arrStoreBody32]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = 16 ∧
      ∃ ys : List (Val i64),
        ys.length = 16 ∧ (∀ k < x.1.toNat, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m') ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hyl, hyz, hmy⟩
    dsimp only [arrStoreBody32] at hsum hyz ⊢
    wp_unfold
    by_cases hlt : i < 16#32
    · have hc : BitVec.ult i 16#32 = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < 16 := BitVec.lt_def.mp hlt
      simp only [hc, true_implies]
      have hZext : (BitVec.zeroExtend 64 i).toNat = i.toNat := by
        change (BitVec.setWidth 64 i).toNat = i.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have haddr : ptr + (BitVec.zeroExtend 64 i <<< 3) =
          ptr + BitVec.ofNat 64 (i64.bytes * i.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [show i64.bytes = 8 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [hZext, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨hok, hm''⟩ := store_array 0#64 (by decide) (by omega : i.toNat < ys.length) hmy
      refine ⟨⟨haddr ▸ hok, ?_⟩, fun h => False.elim (by cases h)⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, ys.set i.toNat 0#64, by simp [hyl], ?_, haddr ▸ hm''⟩
      intro k hk; dsimp only at hk; rw [hadd] at hk; rw [List.getElem?_set]; split
      · simp [show i.toNat < ys.length by omega]
      · exact hyz k (by omega)
    · have hcf : BitVec.ult i 16#32 = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : 16 ≤ i.toNat := Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hyl, fun k hk => hyz k (by omega), hmy⟩
  · intro J hJ; wp_unfold
    refine hJ 16 (0#32, ()) m ⟨by simp, xs, hlen, ?_, hm⟩
    intro _ hk; simp at hk

theorem bigSmallConstFill16_32_zeroPeel_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val i64))
    (hlen : xs.length = 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel bigSmallConstFill16_32) (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val i64),
          ys.length = 16 ∧ (∀ k < 16, ys[k]? = some 0#64) ∧ (array ptr ys ⋆ R) m') X :=
  Func.zeroPeel_spec bigSmallConstFill16_32_wf {}
    (padBranch_wp 9 (smallConstFill16_32_spec Γ ptr xs hlen R m hm X))

theorem smallConstFill13_8_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val (.bits 8)))
    (hlen : xs.length = 13) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ smallConstFill13_8 (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 8)),
          ys.length = 13 ∧ (∀ k < 13, ys[k]? = some 0#8) ∧ (array ptr ys ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, smallConstFill13_8]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = 13 ∧
      ∃ ys : List (Val (.bits 8)),
        ys.length = 13 ∧ (∀ k < x.1.toNat, ys[k]? = some 0#8) ∧ (array ptr ys ⋆ R) m') ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hyl, hyz, hmy⟩
    dsimp only at hsum hyz ⊢
    wp_unfold
    by_cases hlt : i < 13#32
    · have hc : BitVec.ult i 13#32 = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < 13 := BitVec.lt_def.mp hlt
      simp only [hc, true_implies]
      have haddr : ptr + i.setWidth 64 = ptr + BitVec.ofNat 64 ((Ty.bits 8).bytes * i.toNat) := by
        rw [show (Ty.bits 8).bytes = 1 by decide, Nat.one_mul]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 64)]
      obtain ⟨hok, hm''⟩ := store_array 0#8 (by decide) (by omega : i.toNat < ys.length) hmy
      refine ⟨⟨haddr ▸ hok, ?_⟩, fun h => False.elim (by cases h)⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, ys.set i.toNat 0#8, by simp [hyl], ?_, haddr ▸ hm''⟩
      intro k hk; dsimp only at hk; rw [hadd] at hk; rw [List.getElem?_set]; split
      · simp [show i.toNat < ys.length by omega]
      · exact hyz k (by omega)
    · have hcf : BitVec.ult i 13#32 = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : 13 ≤ i.toNat := Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hyl, fun k hk => hyz k (by omega), hmy⟩
  · intro J hJ; wp_unfold
    refine hJ 13 (0#32, ()) m ⟨by simp, xs, hlen, ?_, hm⟩
    intro _ hk; simp at hk

theorem bigSmallConstFill13_8_zeroPeel_spec (Γ : Env) (ptr : BitVec 64)
    (xs : List (Val (.bits 8)))
    (hlen : xs.length = 13) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel bigSmallConstFill13_8) (ptr, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val (.bits 8)),
          ys.length = 13 ∧ (∀ k < 13, ys[k]? = some 0#8) ∧ (array ptr ys ⋆ R) m') X :=
  Func.zeroPeel_spec bigSmallConstFill13_8_wf {}
    (padBranch_wp 9 (smallConstFill13_8_spec Γ ptr xs hlen R m hm X))

/-- Scatter-store cleanup loop (`cec_clear_local` / `kissat_deduce_first_uip_clause` shape):
`n2l[l2n[i]] = 0xffffffff#32` (`hasIndirectStore == true`, guarded from `4×` unrolling). -/
def scatterClearLoop : Func [i64, i64, i32] [i64] := fun _ _ (n2l, l2n, nv, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var nv)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (offI, ()) =>
         .let_ (op2 (.add i64) (.var l2n) (.var offI)) fun (pL2n, ()) =>
         .load i32 (.var pL2n) fun nd =>
         .let_ (op1 (.zext 32 64) (.var nd)) fun (nd64, ()) =>
         .let_ (op2 (.shl i64) (.var nd64) (.imm 2#64)) fun (offNd, ()) =>
         .let_ (op2 (.add i64) (.var n2l) (.var offNd)) fun (pN2l, ()) =>
         .store (t := i32) (.imm 0xffffffff#32) (.var pN2l)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var n2l, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- Direct-store load+xor loop (`dst[i] = src[i] ^ 0x5a5a5a5a#32`): load feeds stored value,
not store address (`hasIndirectStore == false`, still `4×` unrolls with bottom-tested tail). -/
def directXorLoop : Func [i64, i64, i32] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun sv =>
         .let_ (op2 (.xor i32) (.var sv) (.imm 0x5a5a5a5a#32)) fun (xv, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var xv) (.var pd)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var dst, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem scatterClearLoop_wf : scatterClearLoop.Wf := by t_wf_reify
theorem scatterClearLoop_zeroPeel_wf : (Func.zeroPeel scatterClearLoop).Wf :=
  Func.zeroPeel_wf scatterClearLoop_wf

theorem directXorLoop_wf : directXorLoop.Wf := by t_wf_reify
theorem directXorLoop_zeroPeel_wf : (Func.zeroPeel directXorLoop).Wf :=
  Func.zeroPeel_wf directXorLoop_wf
theorem directXorLoop_zeroPeel_callsOk :
    ((Func.zeroPeel directXorLoop) (fun _ => Unit) (fun _ => Unit)
      (Tup.units [i64, i64, i32])).callsOk [] [] :=
  Func.zeroPeel_callsOk directXorLoop_wf (by
    dsimp only [directXorLoop, loop1, Expr.callsOk, Blocks.callsOk]; trivial) {}

theorem scatterClearLoop_hasIndirect :
    (match reifyFunc scatterClearLoop with
     | .group (sig := [_]) (.cons body .nil) _ =>
       ZeroPeel.hasIndirectStore (ZeroPeel.stripJnzTrue body)
     | _ => false) = true := by t_kernel_rfl

theorem scatterClearLoop_unroll_none :
    (match reifyFunc scatterClearLoop with
     | .group (sig := [ts0]) (.cons body .nil) k =>
       (ZeroPeel.unrollCountedSingle 8 ts0 body k).isNone
     | _ => false) = true := by t_kernel_rfl

theorem scatterClearLoop_noPeel_unchanged :
    Func.zeroPeelWith { peelBudget := 0 } scatterClearLoop = scatterClearLoop := by t_kernel_rfl

theorem scatterClearLoop_zpLoops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel scatterClearLoop)) = 1 := by t_kernel_rfl

theorem scatterClearLoop_noPeel_stores :
    countStoresTF (reifyFunc (Func.zeroPeelWith { peelBudget := 0 } scatterClearLoop)) = 1 := by
  t_kernel_rfl

theorem scatterClearLoop_stores :
    countStoresTF (reifyFunc (Func.zeroPeel scatterClearLoop)) = 2 := by t_kernel_rfl

theorem falseJumpLoop_unroll_none :
    let body : TFlat [i64] :=
      .let_ (op2 (.ult i32) (.var 0) (.var 2))
        (.jnz (.var 0)
          (.let_ (op2 (.add i32) (.var 1) (.imm 1#32))
            (.jump (ts := [i32]) 0 (.var 0, ())))
          (.jump (ts := [i32]) 0 (.var 1, ())))
    let k : TFlat [i64] := .jump (ts := [i32]) 0 (.imm 0#32, ())
    (ZeroPeel.unrollCountedSingle 8 [i32] body k).isNone = true := by
  dsimp only; t_kernel_rfl

theorem directXorLoop_notIndirect :
    (match reifyFunc directXorLoop with
     | .group (sig := [_]) (.cons body .nil) _ =>
       ZeroPeel.hasIndirectStore (ZeroPeel.stripJnzTrue body)
     | _ => true) = false := by t_kernel_rfl

theorem directXorLoop_unrolls_loops :
    ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel directXorLoop)) = 2 := by t_kernel_rfl

theorem directXorLoop_unrolls_stores :
    countStoresTF (reifyFunc (Func.zeroPeel directXorLoop)) = 5 := by t_kernel_rfl

theorem directXorLoop_unrolls_jnz_no_dup_c0 :
    ZeroPeel.zpJnz (reifyFunc (Func.zeroPeel directXorLoop)) = 5 := by t_kernel_rfl

theorem directXorLoop_checkTFlat :
    Func.checkTFlat (Func.zeroPeel directXorLoop) = true := by t_kernel_rfl

theorem directXorLoop_spec (Γ : Env) (dst src : BitVec 64)
    (xs ys : List (Val i32)) (hxy : xs.length = ys.length) (h32 : xs.length < 2 ^ 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array dst xs ⋆ array src ys ⋆ R) m) (X : XPost) :
    Func.spec Γ directXorLoop (dst, src, BitVec.ofNat 32 xs.length, ()) m
      (fun (r, ()) m' =>
        r = dst ∧ ∃ zs : List (Val i32),
          zs.length = xs.length ∧
          (∀ k < xs.length, zs[k]? = ys[k]?.map (· ^^^ 0x5a5a5a5a#32)) ∧
          (array dst zs ⋆ array src ys ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, directXorLoop]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = xs.length ∧ ∃ zs : List (Val i32),
        zs.length = xs.length ∧
        (∀ k < x.1.toNat, zs[k]? = ys[k]?.map (· ^^^ 0x5a5a5a5a#32)) ∧
        (array dst zs ⋆ array src ys ⋆ R) m') ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, zs, hzl, hprev, hmem⟩
    dsimp only at hsum hprev ⊢
    wp_unfold
    have hn : (BitVec.ofNat 32 xs.length).toNat = xs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    by_cases hlt : i < BitVec.ofNat 32 xs.length
    · have hc : BitVec.ult i (BitVec.ofNat 32 xs.length) = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < xs.length := by rw [← hn]; exact BitVec.lt_def.mp hlt
      have hily : i.toNat < ys.length := hxy ▸ hilt
      simp only [hc, true_implies, Bool.true_eq_false, false_implies, and_true]
      have hZext : (BitVec.zeroExtend 64 i).toNat = i.toNat := by
        change (BitVec.setWidth 64 i).toNat = i.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by decide))]
      have hOff : (BitVec.zeroExtend 64 i <<< 2#64) =
          BitVec.ofNat 64 (i32.bytes * i.toNat) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [show ((BitVec.zeroExtend 64 i <<< 2#64) : BitVec 64) =
            BitVec.zeroExtend 64 i <<< (2 : Nat) from rfl,
          show i32.bytes = 4 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [hZext, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hmS : (array src ys ⋆ (array dst zs ⋆ R)) m' := by
        simpa only [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm (array dst zs)] using hmem
      refine ⟨ys[i.toNat]'hily, hOff ▸ loadVal_array (by decide) hily hmS, ?_⟩
      rw [Std.ExtHashMap.sep_assoc] at hmem
      obtain ⟨hok, hm''⟩ := store_array (a := dst) (xs := zs) (R := array src ys ⋆ R)
        (ys[i.toNat]'hily ^^^ 0x5a5a5a5a#32) (by decide) (by omega : i.toNat < zs.length) hmem
      rw [← Std.ExtHashMap.sep_assoc] at hm''
      refine ⟨hOff ▸ hok, ?_⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, zs.set i.toNat (ys[i.toNat]'hily ^^^ 0x5a5a5a5a#32),
        by simp [hzl], ?_, hOff ▸ hm''⟩
      intro k hk; dsimp only at hk; rw [hadd] at hk; rw [List.getElem?_set]; split
      · next hik =>
        subst hik
        simp [show i.toNat < zs.length by omega, List.getElem?_eq_getElem hily]
      · exact hprev k (by omega)
    · have hcf : BitVec.ult i (BitVec.ofNat 32 xs.length) = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : xs.length ≤ i.toNat := by
        rw [← hn]; exact Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨zs, hzl, fun k hk => hprev k (by omega), hmem⟩
  · intro J hJ; wp_unfold
    refine hJ xs.length (0#32, ()) m ⟨by simp, xs, rfl, ?_, hm⟩
    intro _ hk; simp at hk

theorem directXorLoop_zeroPeel_spec (Γ : Env) (dst src : BitVec 64)
    (xs ys : List (Val i32)) (hxy : xs.length = ys.length) (h32 : xs.length < 2 ^ 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array dst xs ⋆ array src ys ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel directXorLoop) (dst, src, BitVec.ofNat 32 xs.length, ()) m
      (fun (r, ()) m' =>
        r = dst ∧ ∃ zs : List (Val i32),
          zs.length = xs.length ∧
          (∀ k < xs.length, zs[k]? = ys[k]?.map (· ^^^ 0x5a5a5a5a#32)) ∧
          (array dst zs ⋆ array src ys ⋆ R) m') X :=
  Func.zeroPeel_spec directXorLoop_wf {}
    (directXorLoop_spec Γ dst src xs ys hxy h32 R m hm X)

#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill16_64_zp_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill16_64_zeroPeel_spec
#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill16_32_zp_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill16_32_zeroPeel_spec
#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill13_8_zp_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill13_8_zeroPeel_spec
#assert_std3 LeanQbe.T.ZeroPeelTest.bigSmallConstFill17_32_zp_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.scatterClearLoop_zeroPeel_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.directXorLoop_zeroPeel_wf
#assert_std3 LeanQbe.T.ZeroPeelTest.directXorLoop_zeroPeel_callsOk
#assert_std3 LeanQbe.T.ZeroPeelTest.directXorLoop_zeroPeel_spec

end LeanQbe.T.ZeroPeelTest
