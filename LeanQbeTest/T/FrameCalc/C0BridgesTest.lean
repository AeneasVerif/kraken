module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Tests for `C0Bridges` and clean loaded and stored values

Covers goal-level and C0 program-level tests using `C0Bridges`:
* decoding `i8`/`i16`/`i32` cells from `region`/`bytes`;
* `i32` array element focus at symbolic index (`a + 4 * i`) with unknown and known value `xs[i]`,
  and literal list unfolding;
* `i64` cell and array aliases (`cell64`, `array64`);
* mixed-width struct (`cell (.bits 64) ⋆ cell (.bits 32) ⋆ cell (.bits 64)`) field access;
* C0 programs (`u32`/`u64` struct field store+load, `u32` array symbolic store+load) with no
  manual `have` normalisation;
* negative `#guard_msgs` tests for out-of-bounds index and unaligned offset.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCC0BridgesTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

/-! ## Goal-level tests -/

fc_budget 400 in
theorem i32_cell_from_region (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region a 4 ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop), (cell (t := i32) a v ⋆ F) m := by
  framecalc

fc_budget 700 in
theorem i32_array_sym_unknown (a : BitVec 64) (i : Nat) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (a + BitVec.ofNat 64 (4 * i)) v ⋆ F) m := by
  framecalc

fc_budget 1500 in
theorem i32_array_sym_known (a : BitVec 64) (i : Nat) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (cell (t := i32) (a + BitVec.ofNat 64 (4 * i)) xs[i] ⋆ F) m := by
  framecalc

fc_budget 200 in
theorem i16_cell_from_region (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region a 2 ⋆ R) m) :
    ∃ (v : BitVec 16) (F : Mem 64 → Prop), (cell (t := i16) a v ⋆ F) m := by
  framecalc

fc_budget 200 in
theorem i8_cell_from_region (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region a 1 ⋆ R) m) :
    ∃ (v : BitVec 8) (F : Mem 64 → Prop), (cell (t := i8) a v ⋆ F) m := by
  framecalc

fc_budget 150 in
theorem i8_cell_to_bytes (a : BitVec 64) (v : BitVec 8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i8) a v ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes a bs ⋆ F) m ∧ bs.length = 1 := by
  framecalc

fc_budget 150 in
theorem i16_cell_to_bytes (a : BitVec 64) (v : BitVec 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i16) a v ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), (bytes a bs ⋆ F) m ∧ bs.length = 2 := by
  framecalc

fc_budget 100 in
theorem i64_cell_alias (a v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i64) a v ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell64 a v ⋆ F) m := by
  framecalc

fc_budget 1500 in
theorem i64_array_alias (a : BitVec 64) (i : Nat) (xs : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64) (hi : i < xs.length)
    (hm : (array (t := i64) a xs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (cell64 (a + BitVec.ofNat 64 (8 * i)) xs[i] ⋆ F) m := by
  framecalc

fc_budget 400 in
theorem mixed_struct_field_access (a l r : BitVec 64) (k : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((cell (t := .bits 64) a l ⋆ cell (t := .bits 32) (a + 8) k ⋆
      cell (t := .bits 64) (a + 16) r) ⋆ R) m) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      (bytes (a + 8) bs ⋆ F) m ∧ bs.length = 4 := by
  framecalc

fc_budget 250 in
theorem i32_literal_array_elem (a : BitVec 64) (x0 x1 x2 : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a [x0, x1, x2] ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (a + 4) v ⋆ F) m ∧ v = x1 := by
  framecalc

/-! ## Program-level tests -/

c0_decl! bridgesmod "
typedef struct {
  u64 head;
  u32 tag;
  u64 tail;
} PairNode;

u32 set_and_read_tag(u64 p_addr, u32 v) {
  PairNode *p = (PairNode *)p_addr;
  p->tag = v;
  return p->tag + 1u;
}

u64 set_and_read_tail(u64 p_addr, u64 v) {
  PairNode *p = (PairNode *)p_addr;
  p->tail = v;
  return p->tail + 1ULL;
}

u32 array_set_and_read(u32 *a, u64 i, u32 v) {
  a[i] = v;
  return a[i];
}

void write_u32(u32 *p, u32 v) {
  *p = v;
}
"

fc_budget 1900 in
theorem set_and_read_tag_safe (Γ : Env) (X : XPost) (p h tl : BitVec 64)
    (old v : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((cell (t := .bits 64) p h ⋆ cell (t := .bits 32) (p + 8) old ⋆
      cell (t := .bits 64) (p + 16) tl) ⋆ R) m) :
    Func.wp Γ set_and_read_tag_body (p, v, ()) m
      (fun r m' => r.1 = v + 1#32 ∧
        ((cell (t := .bits 64) p h ⋆ cell (t := .bits 32) (p + 8) v ⋆
          cell (t := .bits 64) (p + 16) tl) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1500 in
theorem set_and_read_tail_safe (Γ : Env) (X : XPost) (p h old v : BitVec 64)
    (k : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((cell (t := .bits 64) p h ⋆ cell (t := .bits 32) (p + 8) k ⋆
      cell (t := .bits 64) (p + 16) old) ⋆ R) m) :
    Func.wp Γ set_and_read_tail_body (p, v, ()) m
      (fun r m' => r.1 = v + 1#64 ∧
        ((cell (t := .bits 64) p h ⋆ cell (t := .bits 32) (p + 8) k ⋆
          cell (t := .bits 64) (p + 16) v) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 3700 in
theorem array_set_and_read_safe (Γ : Env) (X : XPost) (a i : BitVec 64)
    (xs : List (BitVec 32)) (v : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i.toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    Func.wp Γ array_set_and_read_body (a, i, v, ()) m
      (fun _ m' => ∃ xs' : List (BitVec 32),
        xs'.length = xs.length ∧ (array (t := i32) a xs' ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## Negative tests -/

-- Out-of-bounds index: report names the bounds guard.
/-- blocked by 4 * i / 4 < xs.length (guard) -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (i : Nat) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (a + BitVec.ofNat 64 (4 * i)) v ⋆ F) m := by
  framecalc

-- Unaligned offset: offset not a multiple of 4 does not focus an element.
/-- blocked by 3 % 4 = 0 (guard) -/
#guard_msgs (substring := true) in
example (a : BitVec 64) (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 2 ≤ xs.length) (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop), (cell (t := i32) (a + 3) v ⋆ F) m := by
  framecalc

/-! ## Gaps (deferred by decision) -/

-- After the store the array holds an updated list named `pk`, and the load returns `pk[k]`;
-- proving `pk[k] = v` is list read-over-write reasoning, which belongs to functional specs.
fc_budget 4700 in
theorem array_set_and_read_value (Γ : Env) (X : XPost) (a i : BitVec 64)
    (xs : List (BitVec 32)) (v : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i.toNat < xs.length)
    (hm : (array (t := i32) a xs ⋆ R) m) :
    Func.wp Γ array_set_and_read_body (a, i, v, ()) m
      (fun r m' => r.1 = v ∧ ∃ xs' : List (BitVec 32),
        xs'.length = xs.length ∧ (array (t := i32) a xs' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic => refine ⟨?_, ?_⟩
  · tactic =>
      have hlen : (xs.take ((i * 4#64).toNat / 4)).length = (i * 4#64).toNat / 4 := by
        apply List.length_take_of_le
        have : (i * 4#64).toNat ≤ 4 * i.toNat := by bv_omega
        omega
      subst_vars
      simp only [List.append_assoc, List.singleton_append]
      rw [List.getElem_append_right (Nat.le_of_eq hlen)]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
  · framecalc

/-! ## Regression tests -/

def oldCell (a : BitVec 64) (v : Val i32) : Mem 64 → Prop := cell (t := i32) a v

@[local framecalc] theorem oldCell_eq_bytes (a : BitVec 64) (v : Val i32) :
    oldCell a v = bytes a (Int.toBytes 4 ((toBits i32 v).setWidth (8 * i32.bytes)).toInt) := rfl

fc_budget 550 in
theorem old_spelling_fold_no_timeout (Γ : Env) (X : XPost) (p : BitVec 64)
    (old v : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (oldCell p old ⋆ R) m) :
    Func.wp Γ write_u32_body (p, v, ()) m
      (fun _ m' => (bytes p (Int.toBytes 4 v.toInt) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

c0_decl! cons_sym_repro "
void write_after_hdr(u64 b, u64 i, u32 v) {
  u32 *p = (u32 *)(b + 4ULL + i * 4ULL);
  *p = v;
}

void write_at_idx(u64 b, u64 i, u32 v) {
  u32 *p = (u32 *)(b + i * 4ULL);
  *p = v;
}
"

fc_budget 3000 in
theorem write_after_hdr_safe (Γ : Env) (X : XPost) (b i : BitVec 64) (v c : BitVec 32)
    (data : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : (i * 4#64).toNat / 4 < data.length)
    (hm : (array (t := i32) b (c :: data) ⋆ R) m) :
    Func.wp Γ write_after_hdr_body (b, i, v, ()) m
      (fun _ m' => ∃ data' : List (BitVec 32), data'.length = data.length ∧
        (array (t := i32) b (c :: data') ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1600 in
theorem write_cons_may_hit_head (Γ : Env) (X : XPost) (b i : BitVec 64) (v c : BitVec 32)
    (data : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : (i * 4#64).toNat / 4 < (c :: data).length)
    (hm : (array (t := i32) b (c :: data) ⋆ R) m) :
    Func.wp Γ write_at_idx_body (b, i, v, ()) m
      (fun _ m' => ∃ xs' : List (BitVec 32), xs'.length = (c :: data).length ∧
        (array (t := i32) b xs' ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

-- Track 3 `bvHdrMem_to_region` shape: `array64` + `array i32` merge directly into `region`.
fc_budget 9000 in
theorem array64_and_i32_to_region (h : BitVec 64) (u64s : List (BitVec 64))
    (u32s : List (BitVec 32)) (hu64 : u64s.length = 10) (hu32 : u32s.length = 12) (m : Mem 64)
    (hm : (array64 h u64s ⋆ array (t := i32) (h + 80) u32s) m) : region h 128 m := by
  framecalc [→ array64_to_bytes, → array_i32_to_bytes]

fc_budget 400 in
theorem array_i8_to_region_sym (a : BitVec 64) (xs : List (BitVec 8)) (n : Nat)
    (hl : xs.length = n) (hfit : n ≤ 2 ^ 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i8) a xs ⋆ R) m) : (region a n ⋆ R) m := by
  framecalc [→ array_i8_to_bytes]

fc_budget 400 in
theorem array_i16_to_region_sym (a : BitVec 64) (xs : List (BitVec 16)) (n : Nat)
    (hl : xs.length = n) (hfit : 2 * n ≤ 2 ^ 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array (t := i16) a xs ⋆ R) m) : (region a (2 * n) ⋆ R) m := by
  framecalc [→ array_i16_to_bytes]

#eval Lean.collectAxioms ``i32_cell_from_region
#eval Lean.collectAxioms ``i32_array_sym_unknown
#eval Lean.collectAxioms ``i32_array_sym_known
#eval Lean.collectAxioms ``i16_cell_from_region
#eval Lean.collectAxioms ``i8_cell_from_region
#eval Lean.collectAxioms ``i8_cell_to_bytes
#eval Lean.collectAxioms ``i16_cell_to_bytes
#eval Lean.collectAxioms ``i64_cell_alias
#eval Lean.collectAxioms ``i64_array_alias
#eval Lean.collectAxioms ``mixed_struct_field_access
#eval Lean.collectAxioms ``i32_literal_array_elem
#eval Lean.collectAxioms ``set_and_read_tag_safe
#eval Lean.collectAxioms ``set_and_read_tail_safe
#eval Lean.collectAxioms ``array_set_and_read_safe
#eval Lean.collectAxioms ``array_set_and_read_value
#eval Lean.collectAxioms ``old_spelling_fold_no_timeout
#eval Lean.collectAxioms ``write_after_hdr_safe
#eval Lean.collectAxioms ``write_cons_may_hit_head
#eval Lean.collectAxioms ``array64_and_i32_to_region
#eval Lean.collectAxioms ``array_i8_to_region_sym
#eval Lean.collectAxioms ``array_i16_to_region_sym

end FCC0BridgesTest
