module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbeTest.T.FrameCalc.Budget

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-!
# `bytesMerge` partial-metavar / syntactic append / `&h->d` repacking tests

Covers:
* Case A: `bytes a (xs ++ ?tail)` against split sources and single larger buffers
  (`big.take ... = xs` and `big = xs ++ ...`),
* Case B: `bytes a (?pre ++ ys)` and `bytes a (?x1 ++ ?x2)`,
* Case C: ground `bytes a (xs ++ ys)` and 3-way appends against split sources,
* Case D: `&h->d` struct-prefix + tail unpacking, `sym => fsteps` field store, and repacking
  back into `bytes h ?full'` or `bytes h (d'.toBytes ++ ?tail')`,
* Case E: multi-piece bare-mvar merge `bytes a ?Y` (`?Y.length = 96`),
* Case F: negative loop-free termination checks.
-/

namespace FCBytesMergeTest

c0_decl_and_record_bytes! hdr32_mod "
typedef struct {
  u64 f0;
  u64 f1;
  u64 f2;
  u64 f3;
} Hdr32;

void set_f1(u64 p_addr, u64 v) {
  Hdr32 *p = (Hdr32 *)p_addr;
  p->f1 = v;
}
"

/-! ## Case A: `bytes a (xs ++ ?tail)` -/

fc_budget 400 in
theorem caseA_1 (a : BitVec 64) (xs tail : List UInt8)
    (hx : xs.length = 32) (ht : tail.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) tail ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseA_2_with_len (a : BitVec 64) (xs tail : List UInt8)
    (hx : xs.length = 32) (ht : tail.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) tail ⋆ R) m) :
    ∃ t : List UInt8, t.length = 32 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 500 in
theorem caseA_3_symbolic_len (a : BitVec 64) (xs tail : List UInt8)
    (hfit : xs.length + tail.length ≤ 2 ^ 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) tail ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseA_4_single_big_buf (a : BitVec 64) (xs big : List UInt8)
    (hx : xs.length = 32) (hb : big.length = 64) (hpre : big.take 32 = xs)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, t.length = 32 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseA_4b_single_big_buf_no_len (a : BitVec 64) (xs big : List UInt8)
    (hx : xs.length = 32) (hb : big.length = 64) (hpre : xs = big.take 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem caseA_4c_single_big_buf_sym (a : BitVec 64) (xs big : List UInt8)
    (hle : xs.length ≤ big.length) (hfit : big.length ≤ 2 ^ 64)
    (hpre : big.take xs.length = xs)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

-- Regression (P1.4): batched E-graph root lookup across aliased buffers (`big' = big`)
-- while skipping non-matching `List Nat` slice hypotheses.
fc_budget 1000 in
theorem caseA_4d_egraph_aliased_take (a : BitVec 64) (xs big big' : List UInt8)
    (ns ms : List Nat) (_hnat : ns.take 4 = ms)
    (heq : big' = big) (hx : xs.length = 32) (hb : big.length = 64)
    (hpre : big.take 32 = xs)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big' ⋆ R) m) :
    ∃ t : List UInt8, t.length = 32 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 500 in
theorem caseA_5_single_big_append_eq (a : BitVec 64) (xs rest big : List UInt8)
    (hr : rest.length = 32) (hbig : big = xs ++ rest)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, t.length = 32 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseA_5b_single_big_append_eq_nolen (a : BitVec 64) (xs rest big : List UInt8)
    (hbig : big = xs ++ rest)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem caseA_6_single_big_append_subslice (a : BitVec 64) (xs rest big : List UInt8)
    (hx : xs.length = 32) (hr : rest.length = 64) (hbig : big = xs ++ rest)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ (t : List UInt8) (F : Mem 64 → Prop), t.length = 32 ∧ (bytes a (xs ++ t) ⋆ F) m := by
  framecalc

fc_budget 400 in
theorem caseA_7_src_append_direct (a : BitVec 64) (xs rest : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a (xs ++ rest) ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 1500 in
theorem caseA_8_nested_big_append_eq (a : BitVec 64) (xs mid rest big : List UInt8)
    (hx : xs.length = 32) (hm : mid.length = 32)
    (hb : big.length = 96) (hbig : big = (xs ++ mid) ++ rest)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, t.length = 64 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseA_8b_unpack_big_append_eq (a : BitVec 64) (xs rest big : List UInt8)
    (hx : xs.length = 32) (hr : rest.length = 32) (hbig : big = xs ++ rest)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    (bytes a xs ⋆ bytes (a + 32) rest ⋆ R) m := by
  framecalc

fc_budget 1500 in
theorem caseA_8c_nonzero_off_single_big (a : BitVec 64) (xs big : List UInt8)
    (hx : xs.length = 32) (hb : big.length = 96) (hmid : (big.drop 16).take 32 = xs)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ (t : List UInt8) (F : Mem 64 → Prop),
      t.length = 32 ∧ (bytes (a + 16) (xs ++ t) ⋆ F) m := by
  framecalc

fc_budget 1200 in
theorem caseA_9_three_piece_tail (a : BitVec 64) (xs b1 b2 : List UInt8)
    (hx : xs.length = 32) (h1 : b1.length = 32) (h2 : b2.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) b1 ⋆ bytes (a + 64) b2 ⋆ R) m) :
    ∃ t : List UInt8, t.length = 64 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

/-! ## Case B: `bytes a (?pre ++ ys)` and `bytes a (?x1 ++ ?x2)` -/

fc_budget 400 in
theorem caseB_1 (a : BitVec 64) (pre ys : List UInt8)
    (hp : pre.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a pre ⋆ bytes (a + 32) ys ⋆ R) m) :
    ∃ p : List UInt8, p.length = 32 ∧ (bytes a (p ++ ys) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseB_2_no_len_goal (a : BitVec 64) (pre ys : List UInt8)
    (hp : pre.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a pre ⋆ bytes (a + 32) ys ⋆ R) m) :
    ∃ p : List UInt8, (bytes a (p ++ ys) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseB_3_single_big_drop (a : BitVec 64) (ys big : List UInt8)
    (hy : ys.length = 32) (hb : big.length = 64) (hsuf : big.drop 32 = ys)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ p : List UInt8, p.length = 32 ∧ (bytes a (p ++ ys) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseB_4_single_big_append_eq (a : BitVec 64) (pre ys big : List UInt8)
    (hbig : big = pre ++ ys)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ p : List UInt8, (bytes a (p ++ ys) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseB_5_two_mvars_split (a : BitVec 64) (xs ys : List UInt8)
    (hx : xs.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) ys ⋆ R) m) :
    ∃ x1 x2 : List UInt8, x1.length = 32 ∧ x2.length = 32 ∧
      (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseB_6_two_mvars_no_len (a : BitVec 64) (xs ys : List UInt8)
    (hx : xs.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) ys ⋆ R) m) :
    ∃ x1 x2 : List UInt8, (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseB_7_two_mvars_single_big (a : BitVec 64) (big : List UInt8)
    (hb : big.length = 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ x1 x2 : List UInt8, x1.length = 32 ∧ x2.length = 32 ∧
      (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem caseB_8_two_mvars_three_pieces (a : BitVec 64) (p1 p2 ys : List UInt8)
    (h1 : p1.length = 16) (h2 : p2.length = 16) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a p1 ⋆ bytes (a + 16) p2 ⋆ bytes (a + 32) ys ⋆ R) m) :
    ∃ x1 x2 : List UInt8, x1.length = 32 ∧ x2.length = 32 ∧
      (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

-- Regression (P1.1): `hbig : big = xs ++ ys` with unknown piece lengths must NOT be blindly
-- expanded for `bytes a (?x1 ++ ?x2)`, which would lose `hb : big.length = 64`.
fc_budget 800 in
theorem caseB_9_two_mvars_big_append_unknown_lens (a : BitVec 64) (big xs ys : List UInt8)
    (hb : big.length = 64) (_hbig : big = xs ++ ys)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ x1 x2 : List UInt8, x1.length = 16 ∧ x2.length = 48 ∧
      (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseB_10_two_mvars_big_append_diff_lens (a : BitVec 64) (big xs ys : List UInt8)
    (hb : big.length = 64) (_hx : xs.length = 32) (_hy : ys.length = 32)
    (_hbig : big = xs ++ ys)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ x1 x2 : List UInt8, x1.length = 16 ∧ x2.length = 48 ∧
      (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

fc_budget 500 in
theorem caseB_11_two_mvars_big_append_matching_lens (a : BitVec 64) (big xs ys : List UInt8)
    (hx : xs.length = 16) (hy : ys.length = 48) (hbig : big = xs ++ ys)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ x1 x2 : List UInt8, x1.length = 16 ∧ x2.length = 48 ∧
      (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseB_12_two_mvars_big_append_no_lens (a : BitVec 64) (big xs ys : List UInt8)
    (hbig : big = xs ++ ys)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ x1 x2 : List UInt8, (bytes a (x1 ++ x2) ⋆ R) m := by
  framecalc

/-! ## Case C: ground `bytes a (xs ++ ys)` and 3-way append -/

fc_budget 400 in
theorem caseC_1_ground (a : BitVec 64) (xs ys : List UInt8)
    (hx : xs.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) ys ⋆ R) m) :
    (bytes a (xs ++ ys) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseC_2_ground_3way_left (a : BitVec 64) (xs ys zs : List UInt8)
    (hx : xs.length = 16) (hy : ys.length = 32) (hz : zs.length = 16)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 16) ys ⋆ bytes (a + 48) zs ⋆ R) m) :
    (bytes a (xs ++ ys ++ zs) ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseC_3_ground_3way_right (a : BitVec 64) (xs ys zs : List UInt8)
    (hx : xs.length = 16) (hy : ys.length = 32) (hz : zs.length = 16)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 16) ys ⋆ bytes (a + 48) zs ⋆ R) m) :
    (bytes a (xs ++ (ys ++ zs)) ⋆ R) m := by
  framecalc

fc_budget 200 in
theorem caseC_4_exact_match (a : BitVec 64) (xs ys : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a (xs ++ ys) ⋆ R) m) :
    (bytes a (xs ++ ys) ⋆ R) m := by
  framecalc

fc_budget 400 in
theorem caseC_5_ground_list_append (a : BitVec 64) (xs ys : List UInt8)
    (hx : xs.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) ys ⋆ R) m) :
    (bytes a (List.append xs ys) ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem caseC_6_ground_hfit_residual (a : BitVec 64) (xs ys : List UInt8) (n : Nat)
    (hn : n ≤ 1000) (hx : xs.length ≤ n * n) (hy : ys.length ≤ n * n)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes a (xs ++ ys) ⋆ R) m := by
  framecalc
  have h1 : n * n ≤ 1000 * 1000 := Nat.mul_le_mul hn hn
  omega

/-! ## Case D: `&h->d` pattern (unpack, store via `sym => fsteps`, repack) -/

fc_budget 1500 in
theorem caseD_1_repack_bare_mvar (Γ : Env) (X : XPost) (h_addr v : BitVec 64)
    (full : List UInt8) (hfull : full.length = 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h_addr full ⋆ R) m) :
    Func.wp Γ set_f1_body (h_addr, v, ()) m
      (fun _ m' => ∃ full' : List UInt8, full'.length = 64 ∧ (bytes h_addr full' ⋆ R) m') X := by
  have hsplit : ∃ tail : List UInt8, tail.length = 32 ∧
      (region h_addr 32 ⋆ (bytes (h_addr + 32) tail ⋆ R)) m := by
    framecalc
  obtain ⟨tail, htail, hsplit⟩ := hsplit
  obtain ⟨d, hd⟩ := Hdr32.of_region_frame hsplit
  clear hm hsplit
  sym =>
  fsteps
  framecalc

fc_budget 1200 in
theorem caseD_2_repack_struct_append_mvar (Γ : Env) (X : XPost) (h_addr v : BitVec 64)
    (d : Hdr32) (tail : List UInt8) (htail : tail.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h_addr (Hdr32.toBytes d) ⋆ bytes (h_addr + 32) tail ⋆ R) m) :
    Func.wp Γ set_f1_body (h_addr, v, ()) m
      (fun _ m' => ∃ tail' : List UInt8, tail'.length = 32 ∧
        (bytes h_addr (Hdr32.toBytes { d with f1 := v } ++ tail') ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1200 in
theorem caseD_3_repack_struct_append_no_len (Γ : Env) (X : XPost) (h_addr v : BitVec 64)
    (d : Hdr32) (tail : List UInt8) (htail : tail.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h_addr (Hdr32.toBytes d) ⋆ bytes (h_addr + 32) tail ⋆ R) m) :
    Func.wp Γ set_f1_body (h_addr, v, ()) m
      (fun _ m' => ∃ tail' : List UInt8,
        (bytes h_addr (Hdr32.toBytes { d with f1 := v } ++ tail') ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1800 in
theorem caseD_4_unpack_prefix_store_repack (Γ : Env) (X : XPost) (h_addr v : BitVec 64)
    (d : Hdr32) (full : List UInt8) (hfull : full.length = 64)
    (hpre : full.take 32 = Hdr32.toBytes d)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h_addr full ⋆ R) m) :
    Func.wp Γ set_f1_body (h_addr, v, ()) m
      (fun _ m' => ∃ tail' : List UInt8, tail'.length = 32 ∧
        (bytes h_addr (Hdr32.toBytes { d with f1 := v } ++ tail') ⋆ R) m') X := by
  have hsplit : ∃ tail : List UInt8, tail.length = 32 ∧
      (bytes h_addr (Hdr32.toBytes d) ⋆ bytes (h_addr + 32) tail ⋆ R) m := by
    framecalc
  obtain ⟨tail, htail, hsplit⟩ := hsplit
  clear hm
  sym =>
  fsteps
  framecalc

fc_budget 1500 in
theorem caseD_5_unpack_append_store_repack_exact (Γ : Env) (X : XPost) (h_addr v : BitVec 64)
    (d : Hdr32) (tail : List UInt8) (htail : tail.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h_addr (Hdr32.toBytes d ++ tail) ⋆ R) m) :
    Func.wp Γ set_f1_body (h_addr, v, ()) m
      (fun _ m' => (bytes h_addr (Hdr32.toBytes { d with f1 := v } ++ tail) ⋆ R) m') X := by
  have hsplit : (bytes h_addr (Hdr32.toBytes d) ⋆ bytes (h_addr + 32) tail ⋆ R) m := by
    framecalc
  clear hm
  sym =>
  fsteps
  framecalc

/-! ## Case E: multi-piece bare-mvar merge -/

fc_budget 1200 in
theorem caseE_1_three_pieces (a : BitVec 64) (b1 b2 b3 : List UInt8)
    (h1 : b1.length = 32) (h2 : b2.length = 32) (h3 : b3.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a b1 ⋆ bytes (a + 32) b2 ⋆ bytes (a + 64) b3 ⋆ R) m) :
    ∃ full : List UInt8, full.length = 96 ∧ (bytes a full ⋆ R) m := by
  framecalc

fc_budget 1200 in
theorem caseE_2_struct_plus_two_tails (a : BitVec 64) (d : Hdr32) (b2 b3 : List UInt8)
    (h2 : b2.length = 32) (h3 : b3.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a (Hdr32.toBytes d) ⋆ bytes (a + 32) b2 ⋆ bytes (a + 64) b3 ⋆ R) m) :
    ∃ full : List UInt8, full.length = 96 ∧ (bytes a full ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem caseE_3_struct_at_plus_tail (a : BitVec 64) (d : Hdr32) (tail : List UInt8)
    (ht : tail.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (Eq (d.At a) ⋆ bytes (a + 32) tail ⋆ R) m) :
    ∃ full : List UInt8, full.length = 64 ∧ (bytes a full ⋆ R) m := by
  framecalc

/-! ## Case F: Negative / loop-free termination checks -/

/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs ys zs : List UInt8)
    (hx : xs.length = 32) (hy : ys.length = 32) (hz : zs.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 32) ys ⋆ R) m) :
    (bytes a (xs ++ zs) ⋆ R) m := by
  framecalc

/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs ys : List UInt8)
    (hx : xs.length = 32) (hy : ys.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + 33) ys ⋆ R) m) :
    ∃ t : List UInt8, (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs big : List UInt8)
    (hx : xs.length = 32) (hb : big.length = 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (h : (bytes a big ⋆ R) m) :
    ∃ t : List UInt8, t.length = 32 ∧ (bytes a (xs ++ t) ⋆ R) m := by
  framecalc

/-! ## Axiom audit (`<= std3`, silent unless violated) -/

run_meta do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let thms : Array Lean.Name := #[
    ``LeanQbe.T.FC.bytes_append_imp_len,
    ``LeanQbe.T.FC.bytes_append_split,
    ``LeanQbe.T.FC.bytes_append_replace,
    ``caseA_1,
    ``caseA_2_with_len,
    ``caseA_3_symbolic_len,
    ``caseA_4_single_big_buf,
    ``caseA_4b_single_big_buf_no_len,
    ``caseA_4c_single_big_buf_sym,
    ``caseA_4d_egraph_aliased_take,
    ``caseA_5_single_big_append_eq,
    ``caseA_5b_single_big_append_eq_nolen,
    ``caseA_6_single_big_append_subslice,
    ``caseA_7_src_append_direct,
    ``caseA_8_nested_big_append_eq,
    ``caseA_8b_unpack_big_append_eq,
    ``caseA_8c_nonzero_off_single_big,
    ``caseA_9_three_piece_tail,
    ``caseB_1,
    ``caseB_2_no_len_goal,
    ``caseB_3_single_big_drop,
    ``caseB_4_single_big_append_eq,
    ``caseB_5_two_mvars_split,
    ``caseB_6_two_mvars_no_len,
    ``caseB_7_two_mvars_single_big,
    ``caseB_8_two_mvars_three_pieces,
    ``caseB_9_two_mvars_big_append_unknown_lens,
    ``caseB_10_two_mvars_big_append_diff_lens,
    ``caseB_11_two_mvars_big_append_matching_lens,
    ``caseB_12_two_mvars_big_append_no_lens,
    ``caseC_1_ground,
    ``caseC_2_ground_3way_left,
    ``caseC_3_ground_3way_right,
    ``caseC_4_exact_match,
    ``caseC_5_ground_list_append,
    ``caseC_6_ground_hfit_residual,
    ``caseD_1_repack_bare_mvar,
    ``caseD_2_repack_struct_append_mvar,
    ``caseD_3_repack_struct_append_no_len,
    ``caseD_4_unpack_prefix_store_repack,
    ``caseD_5_unpack_append_store_repack_exact,
    ``caseE_1_three_pieces,
    ``caseE_2_struct_plus_two_tails,
    ``caseE_3_struct_at_plus_tail
  ]
  for n in thms do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {n}"

end FCBytesMergeTest
