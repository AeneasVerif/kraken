/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbeTest.T.FrameCalc.Budget

/-!
# Unit Tests for `wnf` (`FrameCalc.WnfAttr`, `FrameCalc.WnfTactics`)

Covers:
1. All 26 special-case hom-rule index shapes (23 from `FrameCalc.Std.C0` plus 3 extra widths/forms).
2. Real Kissat branch-fact, array-index, subtraction, bitmask, signed, and N3 equation shapes.
3. Tier 2 bounded `SymM` `grind` fallback (symbolic linear bounds and congruence + arithmetic).
4. `sym =>` mode integration (`wnf`, `wnf at h`, `wnf at *`) and idempotence.
5. Preservation of genuine wraparound facts (`ar_cadd` carry test `(al + bl).toNat < al.toNat`).
6. Negative diagnostics (`#guard_msgs`) for `wnf (strict := true)` on missing interval/underflow
   bounds, plus legible wrap preservation under default `wnf`.
7. Standard-axiom verification (`<= std3`, zero `sorry`, zero `bv_decide`/`native_decide`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FrameCalcWnfTest

/-! ## 1. All 26 Special-Case Hom-Rule Index Shapes (`C0.lean` + variants) -/

-- Shape 1: BitVec 32 zero-extended to 64
public theorem shape01_zext32_64 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  wnf; rfl

-- Shapes 2–3: `* 2#64` both orders
public theorem shape02_mul2_r (x : BitVec 32) :
    (BitVec.setWidth 64 x * 2#64).toNat = 2 * x.toNat := by
  wnf; rfl

public theorem shape03_mul2_l (x : BitVec 32) :
    (2#64 * BitVec.setWidth 64 x).toNat = 2 * x.toNat := by
  wnf; rfl

-- Shapes 4–7: `* 4#64` and `* BitVec.ofNat 64 4` both orders
public theorem shape04_mul4_r (x : BitVec 32) :
    (BitVec.setWidth 64 x * 4#64).toNat = 4 * x.toNat := by
  wnf; rfl

public theorem shape05_mul4_l (x : BitVec 32) :
    (4#64 * BitVec.setWidth 64 x).toNat = 4 * x.toNat := by
  wnf; rfl

public theorem shape06_mul_ofNat4_r (x : BitVec 32) :
    (BitVec.setWidth 64 x * BitVec.ofNat 64 4).toNat = 4 * x.toNat := by
  wnf; rfl

public theorem shape07_mul_ofNat4_l (x : BitVec 32) :
    (BitVec.ofNat 64 4 * BitVec.setWidth 64 x).toNat = 4 * x.toNat := by
  wnf; rfl

-- Shapes 8–11: `* 8#64` and `* BitVec.ofNat 64 8` both orders
public theorem shape08_mul8_r (x : BitVec 32) :
    (BitVec.setWidth 64 x * 8#64).toNat = 8 * x.toNat := by
  wnf; rfl

public theorem shape09_mul8_l (x : BitVec 32) :
    (8#64 * BitVec.setWidth 64 x).toNat = 8 * x.toNat := by
  wnf; rfl

public theorem shape10_mul_ofNat8_r (x : BitVec 32) :
    (BitVec.setWidth 64 x * BitVec.ofNat 64 8).toNat = 8 * x.toNat := by
  wnf; rfl

public theorem shape11_mul_ofNat8_l (x : BitVec 32) :
    (BitVec.ofNat 64 8 * BitVec.setWidth 64 x).toNat = 8 * x.toNat := by
  wnf; rfl

-- Shapes 12–19: `<<< 1/2/3` with Nat, `#64`, and `BitVec.ofNat 64`
public theorem shape12_shl1_nat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  wnf; rfl

public theorem shape13_shl1_bv (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 1#64).toNat = 2 * x.toNat := by
  wnf; rfl

public theorem shape14_shl2_nat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (2 : Nat)).toNat = 4 * x.toNat := by
  wnf; rfl

public theorem shape15_shl2_bv (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 2#64).toNat = 4 * x.toNat := by
  wnf; rfl

public theorem shape16_shl_ofNat2 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.ofNat 64 2).toNat = 4 * x.toNat := by
  wnf; rfl

public theorem shape17_shl3_nat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< (3 : Nat)).toNat = 8 * x.toNat := by
  wnf; rfl

public theorem shape18_shl3_bv (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< 3#64).toNat = 8 * x.toNat := by
  wnf; rfl

public theorem shape19_shl_ofNat3 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.ofNat 64 3).toNat = 8 * x.toNat := by
  wnf; rfl

-- Shapes 20–23: `BitVec 64` shifts (genuine wrap preserved!)
public theorem shape20_bv64_shl2_nat (x : BitVec 64) :
    (x <<< (2 : Nat)).toNat = (4 * x.toNat) % 2 ^ 64 := by
  wnf; rfl

public theorem shape21_bv64_shl2_bv (x : BitVec 64) :
    (x <<< 2#64).toNat = (4 * x.toNat) % 2 ^ 64 := by
  wnf; rfl

public theorem shape22_bv64_shl3_nat (x : BitVec 64) :
    (x <<< (3 : Nat)).toNat = (8 * x.toNat) % 2 ^ 64 := by
  wnf; rfl

public theorem shape23_bv64_shl3_bv (x : BitVec 64) :
    (x <<< 3#64).toNat = (8 * x.toNat) % 2 ^ 64 := by
  wnf; rfl

-- Shapes 24–26: Extra `ofNat 2`, `shl_ofNat 1`, and 8/16-bit zero-extension + scaling
public theorem shape24_mul_ofNat2 (x : BitVec 32) :
    (BitVec.setWidth 64 x * BitVec.ofNat 64 2).toNat = 2 * x.toNat := by
  wnf; rfl

public theorem shape25_shl_ofNat1 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.ofNat 64 1).toNat = 2 * x.toNat := by
  wnf; rfl

public theorem shape26_bv8_bv16_zext64_scale (a : BitVec 8) (b : BitVec 16) :
    (BitVec.setWidth 64 a * 4#64).toNat + (BitVec.setWidth 64 b <<< 3#64).toNat =
      4 * a.toNat + 8 * b.toNat := by
  wnf; rfl

/-! ## 2. Compound Kissat Index, Branch-Fact, Subtraction, Mask, and Signed Shapes -/

public theorem kissat_bubble_down_child_idx (i : BitVec 32) :
    ((BitVec.setWidth 64 i <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 = 2 * i.toNat + 1 := by
  wnf; rfl

public theorem kissat_bubble_down_sibling_idx (i : BitVec 32) :
    ((BitVec.setWidth 64 i <<< (1 : Nat) + 1#64 + 1#64) * 4#64).toNat / 4 =
      2 * i.toNat + 1 + 1 := by
  wnf; rfl

public theorem kissat_arena_next_raw_idx (cref : BitVec 32) :
    (cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cref.toNat + 2 := by
  wnf; rfl

public theorem kissat_arena_next_bv_idx (cref : BitVec 32) :
    ((BitVec.setWidth 64 cref + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 := by
  wnf; rfl

public theorem kissat_branch_fact_nnf (v : BitVec 32) (cur_vars : BitVec 64)
    (hc : ¬cur_vars.toNat ≤ v.toNat % 2 ^ 64) :
    v.toNat < cur_vars.toNat := by
  wnf at hc
  exact hc

public theorem kissat_mk_reason_fact (rsn : BitVec 32) (alen : Nat)
    (h : (rsn.toNat + BitVec.toNat (3#64)) % 2 ^ 64 ≤ alen) :
    rsn.toNat + 3 ≤ alen := by
  wnf at h
  exact h

public theorem kissat_pop_heap_sub1 (hlen : BitVec 64) (hne : hlen ≠ 0#64) :
    (hlen - 1#64).toNat = hlen.toNat - 1 := by
  wnf; rfl

public theorem kissat_bubble_up_parent (i : BitVec 32) (hi : 0 < i.toNat) :
    ((i - 1#32) >>> 1#32).toNat = (i.toNat - 1) / 2 := by
  wnf; rfl

public theorem kissat_mask31_mod (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  wnf; rfl

public theorem kissat_mask31_elim (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat := by
  wnf; rfl

public theorem kissat_signed_sext_compare (a b : BitVec 32)
    (h : (a.signExtend 64).slt (b.signExtend 64) = true) :
    a.toInt < b.toInt := by
  wnf at h
  exact h

public theorem kissat_signed_add_no_wrap (a b : BitVec 32) :
    (a.signExtend 64 + b.signExtend 64).toInt = a.toInt + b.toInt := by
  wnf; rfl

public theorem kissat_sext_imm_shift (x : BitVec 32) :
    (x.setWidth 64 <<< (BitVec.signExtend 64 1#32)).toNat = 2 * x.toNat := by
  wnf; rfl

-- Rule N3: Atom/literal word equations stay at BitVec type; arithmetic equations go to Nat
public theorem n3_atom_eq_kept (oom : BitVec 64) (h : oom = 0#64) : oom = 0#64 := by
  wnf at h ⊢
  exact h

public theorem n3_arith_eq_to_nat (a b : BitVec 32)
    (h : BitVec.setWidth 64 a + 1#64 = BitVec.setWidth 64 b) :
    a.toNat + 1 = b.toNat := by
  wnf at h
  exact h

-- Context-propagated interval bound eliminates 32-bit wrap
public theorem ctx_propagated_bound (i : BitVec 32) (hlen cur : Nat)
    (h1 : i.toNat < hlen) (h2 : hlen ≤ cur) (h3 : cur < 2 ^ 32) :
    (i + 1#32).toNat = i.toNat + 1 := by
  wnf (strict := true)
  rfl

-- Tier 2 bounded `SymM` `grind` fallback for symbolic sum bound
public theorem tier2_sym_sum (a b : BitVec 64) (n : Nat)
    (ha : a.toNat < n) (hb : b.toNat < n) (hn : 2 * n ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  wnf (strict := true)
  rfl

-- Tier 2 `SymM` `grind` congruence closure + linear arithmetic combined
public theorem tier2_grind_congr_and_lia (f : Nat → Nat) (x y : Nat) (a b : BitVec 64)
    (hxy : x = y) (ha : a.toNat < f x) (hb : b.toNat < f y) (hn : 2 * f y ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  wnf (strict := true)
  rfl

/-! ## 3. `sym =>` Mode Integration & Idempotence -/

public theorem sym_mode_target_and_hyp (v : BitVec 32) (cur_vars : BitVec 64)
    (hc : ¬cur_vars.toNat ≤ v.toNat % 2 ^ 64) :
    (BitVec.setWidth 64 v * 4#64).toNat / 4 < cur_vars.toNat := by
  sym =>
    wnf at hc ⊢
    lia

public theorem sym_mode_idempotent (x : BitVec 32) (n : Nat)
    (h : (BitVec.setWidth 64 x <<< 2#64).toNat < n) :
    4 * x.toNat < n := by
  sym =>
    wnf at h
    wnf at h
    lia

/-! ## 4. Genuine Wraparound Preservation (`ar_cadd` Carry Detection) -/

/-- `ar_cadd` carry test: `(al + bl).toNat < al.toNat` keeps its `% 2 ^ 64` wrap intact and
allows `omega`/`lia` to derive `al.toNat + bl.toNat ≥ 2 ^ 64`. -/
public theorem ar_cadd_carry_preserved_tactic (al bl : BitVec 64)
    (hcarry : (al + bl).toNat < al.toNat) :
    al.toNat + bl.toNat ≥ 2 ^ 64 := by
  wnf at hcarry
  have hcheck : (al.toNat + bl.toNat) % 2 ^ 64 < al.toNat := hcarry
  have := al.isLt
  have := bl.isLt
  omega

public theorem ar_cadd_sym (al bl : BitVec 64)
    (hcarry : (al + bl).toNat < al.toNat) :
    al.toNat + bl.toNat ≥ 2 ^ 64 := by
  sym =>
    wnf at hcarry
    lia

/-- Default `wnf` on a genuine wrap succeeds and leaves the wrap legible (does not fail). -/
public theorem default_wnf_leaves_wrap_legible (x : BitVec 32) (n : Nat)
    (h : (x + 1#32).toNat < n) :
    (x.toNat + 1) % 2 ^ 32 < n := by
  wnf at h
  exact h

/-! ## 5. Negative Diagnostics (`wnf (strict := true)` on Missing Bounds) -/

/--
error: wnf: 1 wrap retained (interval discharge failed)
  expression:    (x.toNat + 1) % 2 ^ 32
  missing bound: x.toNat + 1 < 2 ^ 32
  interval:      [1, 4294967296] (need ≤ 4294967295)
  hint:          tighten context bounds: `x.toNat` is currently bounded to [0, 4294967295]
-/
#guard_msgs in
example (x : BitVec 32) (n : Nat) : (x + 1#32).toNat < n := by
  wnf (strict := true)

/--
error: wnf: 1 wrap retained (interval discharge failed)
  expression:    (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64
  missing bound: b.toNat ≤ a.toNat
  hint:          cannot prove non-underflow `b.toNat ≤ a.toNat`
-/
#guard_msgs in
example (a b : BitVec 64) (n : Nat) : (a - b).toNat < n := by
  wnf (strict := true)

/--
error: wnf: 1 wrap retained (interval discharge failed)
  expression:    (al.toNat + bl.toNat) % 2 ^ 64
  missing bound: al.toNat + bl.toNat < 2 ^ 64
  interval:      [0, 36893488147419103230] (need ≤ 18446744073709551615)
  hint:          tighten context bounds:
                 `al.toNat` is currently bounded to [0, 18446744073709551615]
                 `bl.toNat` is currently bounded to [0, 18446744073709551615]
-/
#guard_msgs in
example (al bl : BitVec 64) (hcarry : (al + bl).toNat < al.toNat) : True := by
  wnf (strict := true) at hcarry

/-! ## 5b. Regressions (Wildcard, Dependent Hyps, Context Refresh, MData N5) -/

/-- `wnf at *` in `by` mode threads `FVarSubst` across multiple hypotheses without crashing. -/
public theorem wildcard_by_multi_hyp (x : BitVec 32) (n : Nat)
    (hx : x < BitVec.ofNat 32 n) (hn : n ≤ 100) :
    (x + 1#32).toNat < 101 := by
  wnf (strict := true) at *
  omega

/-- `wnf at *` in `sym =>` mode refreshes the ambient `Grind.Goal` with zero stale `FVarId`s. -/
public theorem wildcard_sym_multi_hyp (a b : BitVec 64) (n : Nat)
    (ha : a < BitVec.ofNat 64 n) (hb : b < BitVec.ofNat 64 n) (hn : 2 * n ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  sym =>
    wnf (strict := true) at *
    finish

/-- `wnf at *` handles dependent hypotheses (`h2 : h1 = h1`) cleanly without stale `FVarId`s. -/
public theorem wildcard_dependent_hyps (x : BitVec 32) (h1 : x < 100#32) (_h2 : h1 = h1) :
    (x + 1#32).toNat < 101 := by
  wnf (strict := true) at *
  omega

/-- `wnf (strict := true) at ha hb ⊢` in `by` mode refreshes Tier 1 + Tier 2 after hyp rewrites. -/
public theorem refresh_ctx_strict_by (a b : BitVec 64) (n : Nat)
    (ha : a < BitVec.ofNat 64 n) (hb : b < BitVec.ofNat 64 n) (hn : 2 * n ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  wnf (strict := true) at ha hb ⊢
  rfl

/-- `wnf (strict := true) at ha hb ⊢` in `sym =>` mode refreshes Tier 1 + Tier 2 cleanly. -/
public theorem refresh_ctx_strict_sym (a b : BitVec 64) (n : Nat)
    (ha : a < BitVec.ofNat 64 n) (hb : b < BitVec.ofNat 64 n) (hn : 2 * n ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  sym =>
    wnf (strict := true) at ha hb ⊢
    finish

/-- Rule N5 under `mdata`: a preceding `have` never causes `wnf` to collapse `a = a ↦ True`. -/
public theorem mdata_after_have_preserves_rfl (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  have _ : True := trivial
  wnf
  rfl

/-- Rule N5 under `mdata` + `wnf at hx ⊢`: never collapses normalized equation to `True`. -/
public theorem mdata_after_have_with_hyp (x : BitVec 32) (n : Nat)
    (hx : x < BitVec.ofNat 32 n) (hn : n ≤ 100) :
    (x + 1#32).toNat = x.toNat + 1 := by
  have _hdup := hn
  wnf (strict := true) at hx ⊢
  rfl

/-- Rule N5 on closed ground equations: `wnf; rfl` never collapses `3 = 3` to `True`. -/
public theorem ground_eq_preserves_rfl :
    (1#32 + 2#32).toNat = 3 := by
  wnf
  rfl

/-! ## 6. Axiom Checks (`<= std3`, zero `sorry`, zero `bv_decide`/`native_decide`) -/

/-- info: 'FrameCalcWnfTest.shape15_shl2_bv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shape15_shl2_bv

/-- info: 'FrameCalcWnfTest.kissat_bubble_down_child_idx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms kissat_bubble_down_child_idx

/--
info: 'FrameCalcWnfTest.tier2_sym_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tier2_sym_sum

/--
info: 'FrameCalcWnfTest.ar_cadd_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ar_cadd_sym

end FrameCalcWnfTest
