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

u8 read_byte_at(u8 *buf, u64 i) {
  return buf[i];
}

u8 read_byte_zero(u8 *buf) {
  return buf[0];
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
      subst_vars
      simp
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

/-! ## `@[fc_bytes]` record-to-bytes tests -/

structure MockNode where
  left : BitVec 64
  key : BitVec 32
  _pad0 : BitVec 32 := 0
  right : BitVec 64

def MockNode.toBytes (s : MockNode) : List UInt8 :=
  (Int.toBytes 8 s.left.toInt ++ Int.toBytes 4 s.key.toInt) ++
    (Int.toBytes 4 s._pad0.toInt ++ Int.toBytes 8 s.right.toInt)

@[local grind hom] theorem MockNode.toBytes_length (s : MockNode) :
    (MockNode.toBytes s).length = 24 := by
  simp only [MockNode.toBytes, List.length_append, Int.toBytes_length]

private theorem MockNode.leftHalf_length (s : MockNode) :
    (Int.toBytes 8 s.left.toInt ++ Int.toBytes 4 s.key.toInt).length = 12 := by
  simp only [List.length_append, Int.toBytes_length]

@[local fc_bytes] theorem MockNode.slice_left (s : MockNode) :
    (MockNode.toBytes s).take 8 = Int.toBytes 8 s.left.toInt := by
  dsimp only [MockNode.toBytes]
  rw [take_append_left _ _ 8 (by rw [MockNode.leftHalf_length]; decide),
    take_append_left _ _ 8 (by rw [Int.toBytes_length]; decide),
    take_self _ 8 (Int.toBytes_length 8 _)]

@[local fc_bytes] theorem MockNode.slice_key (s : MockNode) :
    ((MockNode.toBytes s).drop 8).take 4 = Int.toBytes 4 s.key.toInt := by
  dsimp only [MockNode.toBytes]
  rw [drop_take_append_left _ _ 8 4 (by rw [MockNode.leftHalf_length]; decide),
    drop_take_append_right _ _ 8 4 (by rw [Int.toBytes_length]; decide),
    Int.toBytes_length,
    drop_take_self _ 4 (Int.toBytes_length 4 _)]

@[local fc_bytes] theorem MockNode.set_left_toBytes (s : MockNode) (v : BitVec 64) :
    Int.toBytes 8 v.toInt ++ (MockNode.toBytes s).drop 8 =
      MockNode.toBytes { s with left := v } := by
  dsimp only [MockNode.toBytes]
  rw [prefix_replace_append_left _ _ _ 8 (by rw [MockNode.leftHalf_length]; decide),
    prefix_replace_append_left _ _ _ 8 (by rw [Int.toBytes_length]; decide),
    prefix_replace_self _ _ 8 (Int.toBytes_length 8 _)]

@[local fc_bytes] theorem MockNode.set_key_toBytes (s : MockNode) (v : BitVec 32) :
    (MockNode.toBytes s).take 8 ++ Int.toBytes 4 v.toInt ++ (MockNode.toBytes s).drop 12 =
      MockNode.toBytes { s with key := v } := by
  dsimp only [MockNode.toBytes]
  rw [replace_append_left _ _ _ 8 4 (by rw [MockNode.leftHalf_length]; decide),
    replace_append_right _ _ _ 8 4 (by rw [Int.toBytes_length]; decide),
    Int.toBytes_length,
    replace_self _ _ 4 (Int.toBytes_length 4 _)]

-- (a) Standalone `framecalc`: `bytes → region` and known-value `cell` slice
fc_budget 150 in
theorem mock_node_to_region (p : BitVec 64) (s : MockNode) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (MockNode.toBytes s) ⋆ R) m) : (region p 24 ⋆ R) m := by
  framecalc

fc_budget 650 in
theorem mock_node_slice_key (p : BitVec 64) (s : MockNode) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (MockNode.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i32) (p + 8) s.key ⋆ F) m := by
  framecalc

c0_decl! fc_bytes_mock "
typedef struct {
  u64 left;
  u32 key;
  u32 pad0;
  u64 right;
} MockNodeC;

u64 mock_load_left_and_key(u64 p_addr) {
  MockNodeC *p = (MockNodeC *)p_addr;
  u64 l = p->left;
  u32 k = p->key;
  return l + (u64)k;
}

void mock_store_left_and_key(u64 p_addr, u64 v1, u32 v2) {
  MockNodeC *p = (MockNodeC *)p_addr;
  p->left = v1;
  p->key = v2;
}

u8 mock_load_key_byte1(u64 p_addr) {
  u8 *q = (u8 *)(p_addr + 9ULL);
  return *q;
}
"

-- (b) `C0Stepper`: load `left` (offset 0) and `key` (offset 8) directly as `s.left` / `s.key`
fc_budget 800 in
theorem mock_load_left_and_key_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : MockNode)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (MockNode.toBytes s) ⋆ R) m) :
    Func.wp Γ mock_load_left_and_key_body (p, ()) m
      (fun r m' => r.1 = s.left + s.key.zeroExtend 64 ∧
        (bytes p (MockNode.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

-- (c) `C0Stepper`: store `left := v1`, `key := v2` directly to updated `MockNode.toBytes`
fc_budget 1000 in
theorem mock_store_left_and_key_safe (Γ : Env) (X : XPost) (p v1 : BitVec 64) (v2 : BitVec 32)
    (s : MockNode) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (MockNode.toBytes s) ⋆ R) m) :
    Func.wp Γ mock_store_left_and_key_body (p, v1, v2, ()) m
      (fun _ m' =>
        (bytes p (MockNode.toBytes { { s with left := v1 } with key := v2 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

-- (d) Sub-field byte read at `p + 9` falls back to plain `bytesSlice` cleanly
fc_budget 600 in
theorem mock_load_key_byte1_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : MockNode)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (MockNode.toBytes s) ⋆ R) m) :
    Func.wp Γ mock_load_key_byte1_body (p, ()) m
      (fun _ m' => (bytes p (MockNode.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## E-graph pointer aliasing tests -/

-- Direct pointer alias `p = q` with symbolic offset `p + 4 * i` on `array`
fc_budget 1000 in
theorem egraph_alias_array_sym (p q : BitVec 64) (i : Nat) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hi : i < xs.length)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (p + BitVec.ofNat 64 (4 * i)) v ⋆ F) m := by
  framecalc

-- Direct pointer alias `p = q` with symbolic offset `p + 4 * i` on `bytes`
fc_budget 1400 in
theorem egraph_alias_bytes_sym (p q : BitVec 64) (i : Nat) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q) (hlen : bs.length = 64) (hi : 4 * i + 4 ≤ 64)
    (hm : (bytes q bs ⋆ R) m) :
    ∃ (cs : List UInt8) (F : Mem 64 → Prop),
      cs.length = 4 ∧ (bytes (p + BitVec.ofNat 64 (4 * i)) cs ⋆ F) m := by
  framecalc

-- Shifted alias `p = q + 16` with `p + 8` on `bytes` (offset `24`)
fc_budget 700 in
theorem egraph_shifted_alias_bytes (p q : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q + 16) (hlen : bs.length = 32)
    (hm : (bytes q bs ⋆ R) m) :
    ∃ (cs : List UInt8) (F : Mem 64 → Prop),
      cs.length = 4 ∧ (bytes (p + 8) cs ⋆ F) m := by
  framecalc

-- Shifted alias `p = q + 16` with symbolic offset `p + 4 * i` on `bytes`
fc_budget 2500 in
theorem egraph_shifted_alias_bytes_sym (p q : BitVec 64) (i : Nat) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q + 16) (hlen : bs.length = 64) (hi : 4 * i + 16 + 4 ≤ 64)
    (hm : (bytes q bs ⋆ R) m) :
    ∃ (cs : List UInt8) (F : Mem 64 → Prop),
      cs.length = 4 ∧ (bytes (p + BitVec.ofNat 64 (4 * i)) cs ⋆ F) m := by
  framecalc

-- Shifted alias `p = q + 8` on record `MockNode` (`key` at `q + 8`, `right` bytes at `p + 8`)
fc_budget 700 in
theorem egraph_shifted_alias_record_key (p q : BitVec 64) (s : MockNode)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q + 8)
    (hm : (bytes q (MockNode.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i32) p s.key ⋆ F) m := by
  framecalc

fc_budget 700 in
theorem egraph_shifted_alias_record_right (p q : BitVec 64) (s : MockNode)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hpq : p = q + 8)
    (hm : (bytes q (MockNode.toBytes s) ⋆ R) m) :
    ∃ (cs : List UInt8) (F : Mem 64 → Prop),
      cs.length = 8 ∧ (bytes (p + 8) cs ⋆ F) m := by
  framecalc

-- Negative test: unrelated pointers `p` and `q` do not falsely match
/-- framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (p q : BitVec 64) (i : Nat) (xs : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i < xs.length)
    (hm : (array (t := i32) q xs ⋆ R) m) :
    ∃ (v : BitVec 32) (F : Mem 64 → Prop),
      (cell (t := i32) (p + BitVec.ofNat 64 (4 * i)) v ⋆ F) m := by
  framecalc

-- Regression test: `wpHead?` re-peels `Blocks.get` exposed after `whnfR` (e.g. behind a tuple
-- pattern-matching lambda), so `fsteps` steps directly without `dsimp only [Blocks.get_here]`.
fc_budget 500 in
theorem fsteps_blocks_get_after_whnf (Γ : Env) (X : XPost) (p v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i64) p v ⋆ R) m) :
    wp (rs := [i64]) Γ (fun r m' => r.1 = v ∧ (cell (t := i64) p v ⋆ R) m') X
      ((fun (q, ()) =>
        Blocks.get
          (Blocks.cons
            ((fun (a, ()) =>
              Expr.load i64 (Arg.var a) fun x => Expr.ret (Arg.var x, ())) :
              Tup Val [i64] → Expr Val Cont [i64])
            Blocks.nil)
          Member.here (q, ())) (p, ())) m := by
  sym =>
  fsteps
  framecalc

-- Regression test: 1-byte raw `bytes` decoding via `[scoped grind hom]` (`ofInt_ofBytes_take1_getD`
-- and `ofInt_ofBytes_take1_zero_getD`) fires inside `framecalc` (`ematch := 0`), and
-- `[scoped grind =]` (`ofInt_ofBytes_take1` / `ofInt_ofBytes_take1_zero`) fires in user `grind`.
fc_budget 800 in
theorem read_byte_at_raw_bytes_safe (Γ : Env) (X : XPost) (buf i : BitVec 64)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : i.toNat < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) :
    Func.wp Γ read_byte_at_body (buf, i, ()) m
      (fun r m' => r.1 = (bs.getD i.toNat 0).toBitVec ∧ (bytes buf bs ⋆ R) m') X := by
  sym =>
  fsteps
  fframe

fc_budget 700 in
theorem read_byte_zero_raw_bytes_safe (Γ : Env) (X : XPost) (buf : BitVec 64)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hpos : 0 < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes buf bs ⋆ R) m) :
    Func.wp Γ read_byte_zero_body (buf, ()) m
      (fun r m' => r.1 = (bs.getD 0 0).toBitVec ∧ (bytes buf bs ⋆ R) m') X := by
  sym =>
  fsteps
  fframe

theorem read_byte_at_grind_getElem (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes ((bs.drop i).take 1)) = bs[i].toBitVec := by
  grind

theorem read_byte_zero_grind_getElem (bs : List UInt8) (h : 0 < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (bs.take 1)) = bs[0].toBitVec := by
  grind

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
#eval Lean.collectAxioms ``mock_node_to_region
#eval Lean.collectAxioms ``mock_node_slice_key
#eval Lean.collectAxioms ``mock_load_left_and_key_safe
#eval Lean.collectAxioms ``mock_store_left_and_key_safe
#eval Lean.collectAxioms ``mock_load_key_byte1_safe
#eval Lean.collectAxioms ``egraph_alias_array_sym
#eval Lean.collectAxioms ``egraph_alias_bytes_sym
#eval Lean.collectAxioms ``egraph_shifted_alias_bytes
#eval Lean.collectAxioms ``egraph_shifted_alias_bytes_sym
#eval Lean.collectAxioms ``egraph_shifted_alias_record_key
#eval Lean.collectAxioms ``egraph_shifted_alias_record_right
#eval Lean.collectAxioms ``fsteps_blocks_get_after_whnf
#eval Lean.collectAxioms ``read_byte_at_raw_bytes_safe
#eval Lean.collectAxioms ``read_byte_zero_raw_bytes_safe
#eval Lean.collectAxioms ``read_byte_at_grind_getElem
#eval Lean.collectAxioms ``read_byte_zero_grind_getElem

end FCC0BridgesTest
