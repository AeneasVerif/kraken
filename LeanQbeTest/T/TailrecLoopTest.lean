module

import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Tail-Recursive Loop Proof Rules (`TailrecLoop`) & `floop_tailrec` / `floop` Tests

Demonstrates `wp_loop_tailrec*` and `floop_tailrec` / `floop` in `sym =>` mode with
`set_option framecalc.check true`:

1. **`memcpy_correct`**: Full functional correctness of C0 `memcpy(dst, src, n)` echoing
   Kraken `77a5a3d3`'s `Memcpy.lean`—splitting one byte per iteration, absorbing copied cells
   into the frame, and re-consing on exit via `upd` with zero `List.take`/`List.drop`/`List.set`.
2. **`scan_break_correct` & `scan_break_ret_correct`**: Array scan loops with `break` + post-loop
   join block `@brk`, AND with BOTH `break` AND early `return`, using relational `onBreak` and
   `onRet`.
3. **`weighted_acc_correct`**: 3-variable loop (`i`, `acc`, `step`) with `Nat` measure showing
   how `upd : ∀ res mf, onExit ys res mf → onExit xs res mf` eliminates threading initial-state
   ghost variables through the invariant.
4. **`grid_count_lex_correct`**: 3-variable loop (`r`, `c`, `acc`) with `Prod.Lex` lexicographic
   measure proving `grid_count(rows, cols) = rows * cols` without a multiplication invariant.
5. **`floop` fixed-postcondition mode**, **`wp_loop_tailrec_x` abnormal exit**, and
   **`#guard_msgs` diagnostic tests** for shape/binder/measure/clause errors.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace TailrecLoopTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! tailrec_mod "
void memcpy_tr(u8 *dst, u8 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
}

u64 scan_break(u64 *a, u64 n, u64 target) {
  u64 i = 0ULL;
  u64 found = 0ULL;
  while (i < n) {
    if (a[i] == target) {
      found = 1ULL;
      break;
    }
    i = i + 1ULL;
  }
  if (found != 0ULL) {
    return i;
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

u64 scan_break_ret(u64 *a, u64 n, u64 target, u64 stop_val) {
  u64 i = 0ULL;
  u64 found = 0ULL;
  while (i < n) {
    u64 v = a[i];
    if (v == stop_val) {
      return 0xFFFFFFFFFFFFFFFEULL;
    }
    if (v == target) {
      found = 1ULL;
      break;
    }
    i = i + 1ULL;
  }
  if (found != 0ULL) {
    return i;
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

u64 weighted_acc(u64 n) {
  u64 i = 0ULL;
  u64 acc = 0ULL;
  u64 step = 1ULL;
  while (i < n) {
    acc = acc + step;
    step = step + 2ULL;
    i = i + 1ULL;
  }
  return acc;
}

u64 grid_count(u64 rows, u64 cols) {
  u64 r = 0ULL;
  u64 c = 0ULL;
  u64 acc = 0ULL;
  while (r < rows) {
    if (c < cols) {
      acc = acc + 1ULL;
      c = c + 1ULL;
    } else {
      c = 0ULL;
      r = r + 1ULL;
    }
  }
  return acc;
}
"

/-! ## 1. C0 `memcpy` Full Functional Correctness (Kraken `77a5a3d3` Frame-Absorbing Style) -/

private theorem bytes_cons_sep (a : BitVec 64) (b : UInt8) (bs : List UInt8)
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    bytes a (b :: bs) = bytes a [b] ⋆ bytes (a + 1#64) bs := by
  simpa [bytes, Nat.add_comm] using Mem.At_append_sep [b] bs a (by simp; omega)

private theorem byte_u8_roundtrip (b : UInt8) :
    Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [b])).toInt = [b] := by
  have h := UInt8.toBytes_ofBytes [b] (Nat.le_refl 1)
  simpa [UInt8.toBytes, UInt8.ofBytes] using h

/-- Full functional correctness of C0 `memcpy_tr(dst, src, n)` using `floop_tailrec`.
Notice how no `List.take`/`List.drop`/`List.set` or initial-buffer ghosts appear in the invariant:
each iteration peels the head byte `d0 :: ds`, `b0 :: bs`, absorbs the copied cell into the next
iteration's frame `F'`, and `upd` simply re-conses `b0 :: bs` on loop exit. -/
theorem memcpy_correct (Γ : Env) (X : XPost) (dst src n : BitVec 64)
    (d s : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hd : d.length = n.toNat) (hs : s.length = n.toNat)
    (hm : (bytes dst d ⋆ bytes src s ⋆ R) m) :
    Func.wp Γ memcpy_tr_body (dst, src, n, ()) m
      (fun _ m' => (bytes dst s ⋆ bytes src s ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64)
    ghost (dRem : List UInt8) (sRem : List UInt8) (F : Mem 64 → Prop)
    inv (hlen : i.toNat + dRem.length = n.toNat)
        (hslen : sRem.length = dRem.length)
    mem (bytes (dst + i) dRem ⋆ bytes (src + i) sRem ⋆ F)
    exit (fun _ mf => (bytes (dst + i) sRem ⋆ bytes (src + i) sRem ⋆ F) mf)
    decreasing dRem.length
  · -- Entry: initial ghost `(d, s, R)` at `i = 0`
    fsteps
    tactic =>
      have hd0 : dst + (0 : BitVec 64) = dst := by bv_omega
      have hs0 : src + (0 : BitVec 64) = src := by bv_omega
      refine ⟨(d, s, R), ?_, ?_⟩
      · refine ⟨by simp [hd], hs.trans hd.symm, ?_⟩
        rw [hd0, hs0]; exact hm
      · intro _ mf hmf
        rw [hd0, hs0] at hmf; exact hmf
  · -- Body: `fsteps` steps the load, store, increment, and back-edge/exit automatically!
    fsteps
    · -- Back-edge (`i < n`): peel head bytes `d0 :: ds`, `b0 :: bs` and absorb into `F'`
      tactic =>
        rename_i hc ld m' pk pk_h hpk hm'
        cases dRem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hlen; bv_omega
        | cons d0 ds =>
          cases sRem with
          | nil => simp only [List.length_nil, List.length_cons] at hslen; omega
          | cons b0 bs =>
            simp only [List.length_cons] at hlen hslen
            have hfit_d : ds.length + 1 ≤ 2 ^ 64 := by have := n.isLt; omega
            have hfit_s : bs.length + 1 ≤ 2 ^ 64 := by omega
            have hpk_eq : pk = b0 :: ds := by
              rw [pk_h]
              simp only [ld, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                List.drop_zero, byte_u8_roundtrip, List.singleton_append]
            rw [hpk_eq, bytes_cons_sep (dst + i) b0 ds hfit_d,
                bytes_cons_sep (src + i) b0 bs hfit_s] at hm'
            have hdst_add : dst + (i + 1) = dst + i + 1#64 := by bv_omega
            have hsrc_add : src + (i + 1) = src + i + 1#64 := by bv_omega
            refine ⟨(ds, bs, bytes (dst + i) [b0] ⋆ bytes (src + i) [b0] ⋆ F), ?_, ?_, ?_⟩
            · dsimp only
              refine ⟨by bv_omega, by omega, ?_⟩
              rw [hdst_add, hsrc_add]; framecalc
            · dsimp only; simp only [List.length_cons]; omega
            · intro _ mf hmf
              dsimp only at hmf ⊢
              rw [hdst_add, hsrc_add] at hmf
              rw [bytes_cons_sep (dst + i) b0 bs hfit_s,
                  bytes_cons_sep (src + i) b0 bs hfit_s]
              framecalc
    · -- Exit (`i ≥ n`): `dRem = []` and `sRem = []`
      tactic =>
        have hd0 : dRem.length = 0 := by bv_omega
        have hs0 : sRem.length = 0 := by omega
        obtain rfl := List.eq_nil_of_length_eq_zero hd0
        obtain rfl := List.eq_nil_of_length_eq_zero hs0
        exact hm

/-! ## 2. Break-Loop & Early-Return Search Demos (`scan_break`, `scan_break_ret`) -/

/-- Pure specification for linear scan returning the first index matching `target`. -/
def scanSpec (target : BitVec 64) (off : BitVec 64) : List (BitVec 64) → Option (BitVec 64)
  | [] => none
  | x :: xs => if x == target then some off else scanSpec target (off + 1#64) xs

/-- Pure specification for linear scan with BOTH an early-return sentinel `stopVal` and a
`break` target `target`. -/
def scanRetSpec (target stopVal : BitVec 64) (off : BitVec 64) : List (BitVec 64) → BitVec 64
  | [] => 0xFFFFFFFFFFFFFFFF#64
  | x :: xs =>
    if x == stopVal then 0xFFFFFFFFFFFFFFFE#64
    else if x == target then off
    else scanRetSpec target stopVal (off + 1#64) xs

private theorem array64_cons_sep (a : BitVec 64) (x : BitVec 64) (xs : List (BitVec 64)) :
    array64 a (x :: xs) = cell64 a x ⋆ array64 (a + 8#64) xs := by
  rfl

/-- Scan loop with `break` + post-loop join block `@brk`, proved with `floop_tailrec … break …
after …`. Note how `onBreak` relates the *current* remaining slice `rem` at offset `i` to the
join-block values `(ib, fb)`, and `upd` is a single step of `scanSpec`! -/
theorem scan_break_correct (Γ : Env) (X : XPost) (a n target : BitVec 64)
    (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = n.toNat) (hm : (array64 a xs ⋆ R) m) :
    Func.wp Γ scan_break_body (a, n, target, ()) m
      (fun r m' => r.1 = (scanSpec target 0#64 xs).getD 0xFFFFFFFFFFFFFFFF#64 ∧
        (array64 a xs ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64)
    ghost (rem : List (BitVec 64)) (F : Mem 64 → Prop)
    inv (hrem : i.toNat + rem.length = n.toNat)
    mem (array64 (a + i * 8#64) rem ⋆ F)
    break (fun (ib, fb, ()) mb =>
      (match scanSpec target i rem with
       | some idx => fb ≠ 0#64 ∧ ib = idx
       | none => fb = 0#64) ∧
      (array64 (a + i * 8#64) rem ⋆ F) mb)
    after (fun (ib, fb, ()) mb =>
      (match scanSpec target 0#64 xs with
       | some idx => fb ≠ 0#64 ∧ ib = idx
       | none => fb = 0#64) ∧
      (array64 a xs ⋆ R) mb)
    decreasing rem.length
  · -- Entry: initial ghost `(xs, R)` at `i = 0`
    fsteps
    tactic =>
      have ha0 : a + (0 : BitVec 64) * 8#64 = a := by bv_omega
      refine ⟨(xs, R), ?_, ?_⟩
      · refine ⟨by simp [hlen], ?_⟩
        rw [ha0]; exact hm
      · intro (ib, fb, ()) mb hmb
        rw [ha0] at hmb; exact hmb
  · -- Body: `fsteps` loads `a[i]` automatically and branches into break / recurse / exit!
    fsteps
    · -- `a[i] == target` → `break`!
      tactic =>
        cases rem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hrem; bv_omega
        | cons x rest =>
          have hx : (x == target) = true := by
            simp only [beq_iff_eq]; simpa using hc
          refine ⟨?_, hm⟩
          simp only [scanSpec, hx, ↓reduceIte]
          exact ⟨by decide, trivial⟩
    · -- `a[i] ≠ target` → back-edge with `(rest, cell64 (a + i * 8#64) x ⋆ F)`
      tactic =>
        cases rem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hrem; bv_omega
        | cons x rest =>
          simp only [List.length_cons] at hrem
          have haddr : a + (i + 1) * 8#64 = a + i * 8#64 + 8#64 := by bv_omega
          have hxne : (x == target) = false := by
            simp only [beq_eq_false_iff_ne]; simpa using hc
          rw [array64_cons_sep] at hm
          refine ⟨(rest, cell64 (a + i * 8#64) x ⋆ F), ?_, ?_, ?_⟩
          · dsimp only
            refine ⟨by bv_omega, ?_⟩
            rw [haddr]; framecalc
          · dsimp only; simp only [List.length_cons]; omega
          · intro (ib, fb, ()) mb ⟨hspec, hmem⟩
            dsimp only at hspec hmem ⊢
            refine ⟨?_, ?_⟩
            · have hi1 : i + (1 : BitVec 64) = i + 1#64 := rfl
              rw [hi1] at hspec
              simpa only [scanSpec, hxne, Bool.false_eq_true, ↓reduceIte] using hspec
            · rw [haddr] at hmem
              rw [array64_cons_sep]
              framecalc
    · -- `i ≥ n` → `rem = []`, exit to `@brk`
      tactic =>
        have hr0 : rem.length = 0 := by bv_omega
        obtain rfl := List.eq_nil_of_length_eq_zero hr0
        exact ⟨by simp [scanSpec], hm⟩
  · -- After `@brk`: dispatch on `found != 0`
    fsteps
    · -- `found != 0`
      tactic =>
        rename_i hspec hmem
        cases hs : scanSpec target 0#64 xs with
        | none =>
          rw [hs] at hspec; exfalso; exact hc hspec
        | some idx =>
          rw [hs] at hspec
          exact ⟨hspec.2, hmem⟩
    · -- `found == 0`
      tactic =>
        rename_i hspec hmem
        cases hs : scanSpec target 0#64 xs with
        | none => exact ⟨rfl, hmem⟩
        | some idx =>
          rw [hs] at hspec; exfalso; exact hspec.1 hc

/-- Loop with BOTH a `break` join block `@brk` AND an early `return` inside the loop body,
using `floop_tailrec` with BOTH `exit` (relational `onRet`) AND `break … after …` (relational
`onBreak`). -/
theorem scan_break_ret_correct (Γ : Env) (X : XPost) (a n target stopVal : BitVec 64)
    (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : xs.length = n.toNat) (hm : (array64 a xs ⋆ R) m) :
    Func.wp Γ scan_break_ret_body (a, n, target, stopVal, ()) m
      (fun r m' => r.1 = scanRetSpec target stopVal 0#64 xs ∧ (array64 a xs ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64)
    ghost (rem : List (BitVec 64)) (F : Mem 64 → Prop)
    inv (hrem : i.toNat + rem.length = n.toNat)
    mem (array64 (a + i * 8#64) rem ⋆ F)
    exit (fun r mf =>
      r.1 = scanRetSpec target stopVal i rem ∧ (array64 (a + i * 8#64) rem ⋆ F) mf)
    break (fun (ib, fb, ()) mb =>
      ((if fb != 0#64 then ib else 0xFFFFFFFFFFFFFFFF#64) =
        scanRetSpec target stopVal i rem) ∧
      (array64 (a + i * 8#64) rem ⋆ F) mb)
    after (fun (ib, fb, ()) mb =>
      ((if fb != 0#64 then ib else 0xFFFFFFFFFFFFFFFF#64) =
        scanRetSpec target stopVal 0#64 xs) ∧
      (array64 a xs ⋆ R) mb)
    decreasing rem.length
  · -- Entry
    fsteps
    tactic =>
      have ha0 : a + (0 : BitVec 64) * 8#64 = a := by bv_omega
      refine ⟨(xs, R), ?_, ?_, ?_⟩
      · refine ⟨by simp [hlen], ?_⟩
        rw [ha0]; exact hm
      · intro (ib, fb, ()) mb hmb
        rw [ha0] at hmb; exact hmb
      · intro r mf hmf
        rw [ha0] at hmf; exact hmf
  · -- Body: `fsteps` steps load and all 4 branches automatically!
    fsteps
    · -- Early `return`: `x == stopVal`
      tactic =>
        cases rem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hrem; bv_omega
        | cons x rest =>
          have hx : (x == stopVal) = true := by simp only [beq_iff_eq]; simpa using hc
          exact ⟨by simp [scanRetSpec, hx], hm⟩
    · -- `break`: `x != stopVal` and `x == target`
      tactic =>
        cases rem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hrem; bv_omega
        | cons x rest =>
          have hxs : (x == stopVal) = false := by
            simp only [beq_eq_false_iff_ne]
            have hne : ¬(x :: rest)[0 / 8] = stopVal := by assumption
            simpa using hne
          have hxt : (x == target) = true := by simp only [beq_iff_eq]; simpa using hc
          exact ⟨by simp [scanRetSpec, hxs, hxt], hm⟩
    · -- Back-edge: `x != stopVal` and `x != target`
      tactic =>
        cases rem with
        | nil => simp only [List.length_nil, Nat.add_zero] at hrem; bv_omega
        | cons x rest =>
          simp only [List.length_cons] at hrem
          have haddr : a + (i + 1) * 8#64 = a + i * 8#64 + 8#64 := by bv_omega
          have hxs : (x == stopVal) = false := by
            simp only [beq_eq_false_iff_ne]
            have hne : ¬(x :: rest)[0 / 8] = stopVal := by assumption
            simpa using hne
          have hxt : (x == target) = false := by
            simp only [beq_eq_false_iff_ne]; simpa using hc
          rw [array64_cons_sep] at hm
          refine ⟨(rest, cell64 (a + i * 8#64) x ⋆ F), ?_, ?_, ?_, ?_⟩
          · dsimp only
            refine ⟨by bv_omega, ?_⟩
            rw [haddr]; framecalc
          · dsimp only; simp only [List.length_cons]; omega
          · intro (ib, fb, ()) mb ⟨hspec, hmem⟩
            dsimp only at hspec hmem ⊢
            refine ⟨?_, ?_⟩
            · have hi1 : i + (1 : BitVec 64) = i + 1#64 := rfl
              rw [hi1] at hspec
              simpa only [scanRetSpec, hxs, hxt, Bool.false_eq_true, ↓reduceIte] using hspec
            · rw [haddr] at hmem; rw [array64_cons_sep]; framecalc
          · intro r mf ⟨hspec, hmem⟩
            dsimp only at hspec hmem ⊢
            refine ⟨?_, ?_⟩
            · have hi1 : i + (1 : BitVec 64) = i + 1#64 := rfl
              rw [hi1] at hspec
              simpa only [scanRetSpec, hxs, hxt, Bool.false_eq_true, ↓reduceIte] using hspec
            · rw [haddr] at hmem; rw [array64_cons_sep]; framecalc
    · -- `i ≥ n`: jump to `@brk`
      tactic =>
        have hr0 : rem.length = 0 := by bv_omega
        obtain rfl := List.eq_nil_of_length_eq_zero hr0
        exact ⟨by simp [scanRetSpec], hm⟩
  · -- After `@brk`
    fsteps
    · tactic =>
        rename_i hspec hmem
        have hfb : (r.2.1 != 0#64) = true := by simp only [bne_iff_ne]; exact hc
        simp only [hfb, ↓reduceIte] at hspec
        exact ⟨hspec, hmem⟩
    · tactic =>
        rename_i hspec hmem
        have hfb : (r.2.1 != 0#64) = false := by simp only [bne_eq_false_iff_eq]; exact hc
        simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hspec
        exact ⟨hspec, hmem⟩

/-! ## 3. Multi-Variable Loop (`Nat` Measure, Zero Initial-State Ghosts) -/

/-- Tail-recursive spec for `weighted_acc`: adds `k` consecutive terms starting at `step`
incrementing by `2`. -/
def sumStep2 (step : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => step + sumStep2 (step + 2#64) k

/-- 3-variable loop `(i, acc, step)` (`ts = [i64, i64, i64]`) proved via ghost-free
`floop_tailrec` (`wp_while_tailrec_nat`). Notice how the invariant ONLY asserts `i.toNat ≤ n.toNat`:
NO initial-state ghosts and NO closed-form invariant `step = 2*i + 1` or `acc = i*i` are needed
because `upd` directly applies the 1-step recurrence
`sumStep2 step (k + 1) = step + sumStep2 (step + 2) k`! -/
theorem weighted_acc_correct (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ weighted_acc_body (n, ()) m
      (fun r m' => r.1 = sumStep2 1#64 n.toNat ∧ m' = m) X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64) (acc : BitVec 64) (step : BitVec 64)
    inv (hi : i.toNat ≤ n.toNat)
    exit (fun r mf => r.1 = acc + sumStep2 step (n.toNat - i.toNat) ∧ mf = m)
    decreasing (n.toNat - i.toNat)
  · -- Entry: `(0, 0, 1)`
    fsteps
    · tactic => exact ⟨by bv_omega, rfl⟩
    · tactic =>
        intro r mf ⟨hr, hmf⟩
        have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
        have h1 : (1 : BitVec 64) = 1#64 := rfl
        rw [h0, h1, Nat.sub_zero] at hr
        exact ⟨by bv_omega, hmf⟩
  · -- Body
    fsteps
    · -- Back-edge: decreasing measure
      tactic => bv_omega
    · -- Back-edge: invariant preserved
      tactic => exact ⟨by bv_omega, rfl⟩
    · -- Back-edge: 1-step relational postcondition update `upd`
      tactic =>
        intro r mf ⟨hr, hmf⟩
        have hstep : n.toNat - i.toNat = (n.toNat - (i + 1).toNat) + 1 := by bv_omega
        have h2 : step + (2 : BitVec 64) = step + 2#64 := rfl
        rw [h2] at hr
        rw [hstep, sumStep2, hr]
        exact ⟨by bv_omega, hmf⟩
    · -- Exit (`i ≥ n`): `n - i = 0`, `sumStep2 step 0 = 0`
      tactic =>
        have h0 : n.toNat - i.toNat = 0 := by bv_omega
        rw [h0, sumStep2]
        exact ⟨by bv_omega, rfl⟩

/-! ## 4. Multi-Variable Loop with `Prod.Lex` Lexicographic Measure -/

/-- Remaining cells from grid cursor `(r, c)` to `(rows, 0)`. -/
def remCells (rows cols r c : Nat) : Nat :=
  if r < rows then (cols - c) + (rows - r - 1) * cols else 0

/-- 3-variable loop `(r, c, acc)` with `Prod.Lex (· < ·) (· < ·)` lexicographic measure
`(rows - r, cols - c)`. The inner step (`c < cols`) keeps `rows - r` equal and decrements
`cols - c` (`Prod.Lex.right`); the row-wrap step (`c ≥ cols`) resets `c := 0` while decrementing
`rows - r` (`Prod.Lex.left`). Relational `onExit` avoids tracking `acc = r * cols + c`. -/
theorem grid_count_lex_correct (Γ : Env) (X : XPost) (rows cols : BitVec 64) (m : Mem 64) :
    Func.wp Γ grid_count_body (rows, cols, ()) m
      (fun r m' => r.1 = BitVec.ofNat 64 (rows.toNat * cols.toNat) ∧ m' = m) X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (r : BitVec 64) (c : BitVec 64) (acc : BitVec 64)
    inv (hr : r.toNat ≤ rows.toNat)
        (hc : c.toNat ≤ cols.toNat)
    exit (fun res mf =>
      res.1 = acc + BitVec.ofNat 64 (remCells rows.toNat cols.toNat r.toNat c.toNat) ∧ mf = m)
    decreasing (rows.toNat - r.toNat, cols.toNat - c.toNat)
    wf (Prod.Lex (· < ·) (· < ·)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  · -- Entry: `(0, 0, 0)`
    fsteps
    · tactic => exact ⟨by bv_omega, by bv_omega, rfl⟩
    · tactic =>
        intro res mf ⟨hres, hmf⟩
        refine ⟨?_, hmf⟩
        have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
        rw [h0] at hres
        have hrem0 : remCells rows.toNat cols.toNat 0 0 = rows.toNat * cols.toNat := by
          unfold remCells
          by_cases hz : 0 < rows.toNat
          · simp only [hz, ↓reduceIte, Nat.sub_zero]
            cases hrn : rows.toNat with
            | zero => omega
            | succ k => simp [Nat.succ_mul, Nat.add_comm]
          · have : rows.toNat = 0 := by omega
            simp [this]
        rw [hrem0] at hres
        bv_omega
  · -- Body
    fsteps
    · -- Inner step (`c < cols`): `Prod.Lex.right`
      tactic => exact Prod.Lex.right _ (by bv_omega)
    · tactic => exact ⟨hr, by bv_omega, rfl⟩
    · tactic =>
        intro res mf ⟨hres, hmf⟩
        refine ⟨?_, hmf⟩
        have hrem : remCells rows.toNat cols.toNat r.toNat c.toNat =
            1 + remCells rows.toNat cols.toNat r.toNat (c + 1).toNat := by
          unfold remCells
          have hlt : r.toNat < rows.toNat := by bv_omega
          have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
          simp only [hlt, ↓reduceIte, hc1]
          have hclt : c.toNat < cols.toNat := by bv_omega
          omega
        rw [hrem, BitVec.ofNat_add, hres]
        bv_omega
    · -- Row-wrap step (`c ≥ cols`): `c` resets to `0`, `r` increments → `Prod.Lex.left`
      tactic => exact Prod.Lex.left _ _ (by bv_omega)
    · tactic => exact ⟨by bv_omega, by bv_omega, rfl⟩
    · tactic =>
        intro res mf ⟨hres, hmf⟩
        refine ⟨?_, hmf⟩
        have hrem : remCells rows.toNat cols.toNat r.toNat c.toNat =
            remCells rows.toNat cols.toNat (r + 1).toNat 0 := by
          unfold remCells
          have hlt : r.toNat < rows.toNat := by bv_omega
          have hceq : c.toNat = cols.toNat := by bv_omega
          have hr1 : (r + 1).toNat = r.toNat + 1 := by bv_omega
          simp only [hlt, ↓reduceIte, hceq, Nat.sub_self, Nat.zero_add, hr1, Nat.sub_zero]
          by_cases hlt' : r.toNat + 1 < rows.toNat
          · simp only [hlt', ↓reduceIte]
            have hsub : rows.toNat - r.toNat - 1 = (rows.toNat - (r.toNat + 1) - 1) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          · simp only [hlt', ↓reduceIte]
            have : rows.toNat - r.toNat - 1 = 0 := by omega
            simp [this]
        have h0 : BitVec.toNat (0 : BitVec 64) = 0 := rfl
        rw [hrem, ← h0]
        exact hres
    · -- Exit (`r ≥ rows`)
      tactic =>
        have hrem : remCells rows.toNat cols.toNat r.toNat c.toNat = 0 := by
          unfold remCells
          have hnot : ¬r.toNat < rows.toNat := by bv_omega
          simp [hnot]
        rw [hrem]
        exact ⟨by bv_omega, rfl⟩

/-! ## 5. `floop` Fixed-Postcondition Mode & `wp_loop_tailrec_x` Abnormal Exit -/

/-- `floop` without `exit`/`break` applies the ghost-indexed rule `wp_loop_ghost` in `sym =>`,
and `fframe` closes the back-edge existential automatically! -/
theorem memcpy_safe_floop (Γ : Env) (X : XPost) (dst src n : BitVec 64)
    (d s : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hd : d.length = n.toNat) (hs : s.length = n.toNat)
    (hm : (bytes dst d ⋆ bytes src s ⋆ R) m) :
    Func.wp Γ memcpy_tr_body (dst, src, n, ()) m
      (fun _ m' => ∃ d' : List UInt8, d'.length = d.length ∧
        (bytes dst d' ⋆ bytes src s ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  floop (i : BitVec 64)
    ghost (d' : List UInt8)
    inv (hd' : d'.length = d.length)
        (hi : i.toNat ≤ n.toNat)
    mem (bytes dst d' ⋆ bytes src s ⋆ R)
    decreasing (n.toNat - i.toNat)
  · fsteps
    tactic => exact ⟨d, rfl, by bv_omega, hm⟩
  · fsteps
    · fframe
    · tactic => exact ⟨d', hd', hm⟩

/-- Synthetic loop exercising `wp_loop_tailrec_x` with relational abnormal-exit postcondition
`onExitX : Ghost → Tup Val ts → XPost`: counts `n` steps accumulating `acc` and exits via
`.exit "abort" (acc, ())` with `acc = BitVec.ofNat 64 n`. -/
theorem abnormal_exit_tailrec_x (Γ : Env) (Q : Post []) (X : XPost) (m : Mem 64)
    (n : Nat) (hn : n < 2 ^ 64) (hX : X "abort" [i64] (BitVec.ofNat 64 n, ()) m) :
    wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => .cons (fun (k, acc, ()) =>
          .let_ (Op.mk (.cmp .eq i64) (.var k, .imm (0#64), ())) fun (z, ()) =>
            .jnz (.var z)
              (.exit "abort" (as := [i64]) (.var acc, ()))
              (.let_ (Op.mk (.sub i64) (.var k, .imm (1#64), ())) fun (k', ()) =>
                .let_ (Op.mk (.add i64) (.var acc, .imm (1#64), ())) fun (acc', ()) =>
                  .jump Js.1 (.var k', .var acc', ()))) .nil)
        (fun Js => .jump Js.1 (.imm (BitVec.ofNat 64 n), .imm (0#64), ()))) m := by
  refine wp_loop_tailrec_x (Ghost := Nat)
    (onLoop := fun g (k, _acc, ()) ml => g < 2 ^ 64 ∧ k = BitVec.ofNat 64 g ∧ ml = m)
    (onExit := fun _ _ => Q)
    (onExitX := fun g (_k, acc, ()) f cs vs mf =>
      f = "abort" ∧ mf = m ∧
      ∃ (hcs : cs = [i64]), cast (congrArg (Tup Val) hcs) vs = (acc + BitVec.ofNat 64 g, ()))
    (· < ·) Nat.lt_wfRel.wf ?_ ?_
  · intro J hJ
    t_wp_unfold
    refine hJ (BitVec.ofNat 64 n, 0#64, ()) m ⟨n, ⟨hn, rfl, rfl⟩, fun _ _ h => h, ?_⟩
    rintro f cs vs mf ⟨rfl, rfl, rfl, hvs⟩
    simp only [cast_eq] at hvs
    rw [hvs]
    simpa only [BitVec.zero_add] using hX
  · intro J g (k, acc, ()) ml ⟨hg, hk, hml⟩ hL
    subst hk; subst hml
    t_wp_unfold
    constructor
    · intro hzero
      have hg0 : g = 0 := by
        have h1 := congrArg BitVec.toNat hzero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg, Nat.zero_mod] at h1
        exact h1
      subst hg0
      exact ⟨trivial, by simp⟩
    · intro hnz
      have hgpos : 0 < g := by
        cases g with
        | zero => exact absurd rfl hnz
        | succ _ => exact Nat.zero_lt_succ _
      refine hL (BitVec.ofNat 64 g - 1#64, acc + 1#64, ()) ml
        ⟨g - 1, ?_, by omega, fun _ _ h => h, ?_⟩
      · refine ⟨by omega, ?_, rfl⟩
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg,
          Nat.mod_eq_of_lt (show g - 1 < 2 ^ 64 by omega)]
        omega
      · rintro f cs vs mf ⟨rfl, rfl, rfl, hvs⟩
        refine ⟨rfl, rfl, rfl, ?_⟩
        simp only [cast_eq] at hvs ⊢
        rw [hvs]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg,
          Nat.mod_eq_of_lt (show g - 1 < 2 ^ 64 by omega)]
        omega

/-! ## 6. Negative Diagnostic Tests (`#guard_msgs`) -/

/-- error: floop_tailrec: goal is not a `wp Γ Q X e m` goal -/
#guard_msgs (substring := true) in
example : True := by
  floop_tailrec
    exit (fun _ _ => True)
    decreasing 0

/-- error: floop_tailrec: head of `wp` goal is not an `Expr.group` loop -/
#guard_msgs (substring := true) in
example (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64) :
    wp Γ Q X (.ret (.imm (0#64), ())) m := by
  floop_tailrec
    exit (fun _ _ => True)
    decreasing 0

/-- error: floop_tailrec: binder mismatch at the loop head -/
#guard_msgs (substring := true) in
example (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ weighted_acc_body (n, ()) m (fun _ _ => True) X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64)
    exit (fun _ _ => True)
    decreasing n.toNat

/-- error: floop_tailrec: binder type mismatch for loop parameter #1 (`i`) -/
#guard_msgs (substring := true) in
example (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ weighted_acc_body (n, ()) m (fun _ _ => True) X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 32) (acc : BitVec 64) (step : BitVec 64)
    exit (fun _ _ => True)
    decreasing n.toNat

/-- error: floop_tailrec: measure has type Bool, expected `Nat` -/
#guard_msgs (substring := true) in
example (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ weighted_acc_body (n, ()) m (fun _ _ => True) X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64) (acc : BitVec 64) (step : BitVec 64)
    exit (fun _ _ => True)
    decreasing true

/-- error: floop_tailrec: requires an `exit (<Post>)` and/or `break (<Cont>) after (<BrkPost>)` -/
#guard_msgs (substring := true) in
example (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ weighted_acc_body (n, ()) m (fun _ _ => True) X := by
  sym =>
  fsteps_nogrp
  floop_tailrec (i : BitVec 64) (acc : BitVec 64) (step : BitVec 64)
    decreasing (n.toNat - i.toNat)

/-! ## 7. Axiom Hygiene Verification (`<= std3`) -/

#print axioms memcpy_correct
#print axioms scan_break_correct
#print axioms scan_break_ret_correct
#print axioms weighted_acc_correct
#print axioms grid_count_lex_correct
#print axioms memcpy_safe_floop
#print axioms abnormal_exit_tailrec_x

end TailrecLoopTest
