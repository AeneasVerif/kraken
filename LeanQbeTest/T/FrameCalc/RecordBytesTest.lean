module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Bitblast.Src.Header
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbeTest.T.FrameCalc.Budget

/-!
# `c0_record_bytes!` Smoke, Structural Nesting & Scale Tests

Exercises:
0. Public-section export (`PubPair`, 16B with `@[expose]` `sizeof` & `set_*`, `of_region_frame`)
1. 1-field unpadded struct (`OneField`, 4B) C0 load + store with ZERO `dsimp`
2. 3-field padded struct (`BstNode`, 24B with 4B internal pad) + padding name collision (`HasPad`)
3. Structural nested struct (`Outer` containing `a : Inner`, 32B) — both whole-substruct
   `Outer.slice_a` / `Outer.set_a_toBytes` and leaf-scalar `Outer.slice_a_val` / `Outer.set_a_val`
4. 3-level structural nesting (`L3 → L2 → L1`) — `L3.slice_a`, `L3.slice_a_b`, `L3.slice_a_b_x`
5. Real `c0_header_record_bytes! "bitblast_internal.h"` (22-field `BVHdr`, 128B)
6. Real `c0_header_record_bytes! [FullHdr] "kissat_internal.h"` (auto-emitting `KissatDimacs`,
   144-field `FullHdr` with structural `d : KissatDimacs`, 1152B)
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

namespace FCRecordBytesTest

/-! ## 0. Public-section export test (`PubPair`, 16B with 4B trailing pad) -/

public section

c0_record_bytes! "
typedef struct {
  u64 fst;
  u32 snd;
} PubPair;
"

example : PubPair.sizeof = 16 := rfl
example (s : PubPair) (v : BitVec 64) : PubPair.set_fst s v = { s with fst := v } := rfl

end

theorem pub_pair_of_region_frame (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region p 16 ⋆ R) m) : ∃ s : PubPair, (bytes p (PubPair.toBytes s) ⋆ R) m :=
  PubPair.of_region_frame hm

/-! ## 1. 1-field unpadded struct (`OneField`, 4B) — zero `dsimp` -/

c0_decl_and_record_bytes! one_field_mod "
typedef struct {
  u32 x;
} OneField;

u32 one_load(u64 p_addr) {
  OneField *p = (OneField *)p_addr;
  return p->x;
}

void one_store(u64 p_addr, u32 v) {
  OneField *p = (OneField *)p_addr;
  p->x = v;
}
"

example : OneField.sizeof = 4 := rfl

theorem one_field_inj {s₁ s₂ : OneField} (h : OneField.toBytes s₁ = OneField.toBytes s₂) :
    s₁ = s₂ :=
  OneField.toBytes_inj h

fc_budget 200 in
theorem one_field_to_region (p : BitVec 64) (s : OneField) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (OneField.toBytes s) ⋆ R) m) : (region p 4 ⋆ R) m := by
  framecalc

fc_budget 600 in
theorem one_field_load_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : OneField)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (OneField.toBytes s) ⋆ R) m) :
    Func.wp Γ one_load_body (p, ()) m
      (fun r m' => r.1 = s.x ∧ (bytes p (OneField.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 600 in
theorem one_field_store_safe (Γ : Env) (X : XPost) (p : BitVec 64) (v : BitVec 32)
    (s : OneField) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (OneField.toBytes s) ⋆ R) m) :
    Func.wp Γ one_store_body (p, v, ()) m
      (fun _ m' => (bytes p (OneField.toBytes { x := v }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 600 in
theorem one_field_of_region_store_to_region (Γ : Env) (X : XPost) (p : BitVec 64)
    (v : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64) (hm : (region p 4 ⋆ R) m) :
    Func.wp Γ one_store_body (p, v, ()) m
      (fun _ m' => (region p 4 ⋆ R) m') X := by
  obtain ⟨s, hs⟩ := OneField.of_region_frame hm
  clear hm
  sym =>
  fsteps
  framecalc

/-! ## 2. 3-field padded struct (`BstNode`, 24B) & padding name collision (`HasPad`) -/

c0_record_bytes! "
typedef struct {
  u8 _pad0;
  u64 x;
} HasPad;
"

example : HasPad.sizeof = 16 := rfl
example (a : BitVec 8) (x : BitVec 64) : HasPad := { _pad0 := a, x := x }

c0_decl_and_record_bytes! bst_node_mod "
typedef struct {
  u64 left;
  u32 key;
  u64 right;
} BstNode;

void bst_init(u64 p_addr, u64 l, u32 k, u64 r) {
  BstNode *p = (BstNode *)p_addr;
  p->left = l;
  p->key = k;
  p->right = r;
}

u64 bst_sum(u64 p_addr) {
  BstNode *p = (BstNode *)p_addr;
  return p->left + (u64)p->key + p->right;
}
"

example : BstNode.sizeof = 24 := rfl
example (l r : BitVec 64) (k : BitVec 32) : BstNode := { left := l, key := k, right := r }

theorem bst_node_inj {s₁ s₂ : BstNode} (h : BstNode.toBytes s₁ = BstNode.toBytes s₂) :
    s₁ = s₂ :=
  BstNode.toBytes_inj h

fc_budget 200 in
theorem bst_node_to_region (p : BitVec 64) (s : BstNode) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (BstNode.toBytes s) ⋆ R) m) : (region p 24 ⋆ R) m := by
  framecalc

fc_budget 800 in
theorem bst_init_safe (Γ : Env) (X : XPost) (p l r : BitVec 64) (k : BitVec 32)
    (m : Mem 64) (hm : region p 24 m) :
    Func.wp Γ bst_init_body (p, l, k, r, ()) m
      (fun _ m' => ∃ pad : BitVec 32,
        bytes p (BstNode.toBytes { left := l, key := k, _pad0 := pad, right := r }) m') X := by
  obtain ⟨s, hs⟩ := BstNode.of_region hm
  clear hm
  sym =>
  fsteps
  framecalc

fc_budget 800 in
theorem bst_sum_to_region (Γ : Env) (X : XPost) (p : BitVec 64) (s : BstNode)
    (m : Mem 64) (hm : bytes p (BstNode.toBytes s) m) :
    Func.wp Γ bst_sum_body (p, ()) m
      (fun res m' => res.1 = s.left + s.key.zeroExtend 64 + s.right ∧ region p 24 m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 3. Structural nested struct (`Outer` containing `a : Inner`, 32B) -/

c0_decl_and_record_bytes! nested_mod "
typedef struct {
  u8 lo;
  u32 val;
} Inner;

typedef struct {
  Inner a;
  u8 tag;
  u64 tail;
  u8 fin;
} Outer;

u64 outer_touch(u64 p_addr, u32 nv, u8 nt, u64 ntail, u8 nfin) {
  Outer *p = (Outer *)p_addr;
  p->a.val = nv;
  p->tag = nt;
  p->tail = ntail;
  p->fin = nfin;
  return (u64)p->a.val + (u64)p->tag + p->tail + (u64)p->fin;
}
"

example : Inner.sizeof = 8 := rfl
example : Outer.sizeof = 32 := rfl
example (s : Outer) : Inner := s.a
example (s : Outer) : BitVec 32 := s.a.val

theorem outer_inj {s₁ s₂ : Outer} (h : Outer.toBytes s₁ = Outer.toBytes s₂) : s₁ = s₂ :=
  Outer.toBytes_inj h

fc_budget 650 in
theorem outer_slice_whole_inner (p : BitVec 64) (s : Outer) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (Outer.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes p (Inner.toBytes s.a) ⋆ F) m := by
  framecalc

fc_budget 1600 in
theorem outer_touch_safe (Γ : Env) (X : XPost) (p ntail : BitVec 64) (nv : BitVec 32)
    (nt nfin : BitVec 8) (s : Outer) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (Outer.toBytes s) ⋆ R) m) :
    Func.wp Γ outer_touch_body (p, nv, nt, ntail, nfin, ()) m
      (fun res m' =>
        res.1 = nv.zeroExtend 64 + nt.zeroExtend 64 + ntail + nfin.zeroExtend 64 ∧
          (bytes p (Outer.toBytes
            { s with a := { s.a with val := nv }, tag := nt, tail := ntail, fin := nfin })
            ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 4. 3-level structural nesting (`L3 → L2 → L1`) -/

c0_decl_and_record_bytes! nested3_mod "
typedef struct {
  u32 x;
  u64 y;
} L1;

typedef struct {
  u64 hdr;
  L1 b;
} L2;

typedef struct {
  u64 tag;
  L2 a;
  u64 fin;
} L3;

u32 l3_set_x(u64 p_addr, u32 nv) {
  L3 *p = (L3 *)p_addr;
  p->a.b.x = nv;
  return p->a.b.x;
}
"

example : L1.sizeof = 16 := rfl
example : L2.sizeof = 24 := rfl
example : L3.sizeof = 40 := rfl
example (s : L3) : BitVec 32 := s.a.b.x

fc_budget 650 in
theorem l3_slice_a (p : BitVec 64) (s : L3) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes (p + 8) (L2.toBytes s.a) ⋆ F) m := by
  framecalc

fc_budget 650 in
theorem l3_slice_a_b (p : BitVec 64) (s : L3) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes (p + 16) (L1.toBytes s.a.b) ⋆ F) m := by
  framecalc

fc_budget 650 in
theorem l3_slice_a_b_x (p : BitVec 64) (s : L3) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i32) (p + 16) s.a.b.x ⋆ F) m := by
  framecalc

fc_budget 900 in
theorem l3_set_x_safe (Γ : Env) (X : XPost) (p : BitVec 64) (nv : BitVec 32) (s : L3)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    Func.wp Γ l3_set_x_body (p, nv, ()) m
      (fun res m' =>
        res.1 = nv ∧
          (bytes p (L3.toBytes { s with a := { s.a with b := { s.a.b with x := nv } } })
            ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 5. Real `bitblast_internal.h` (`BVHdr`, 22 fields, 128B) -/

fc_budget 2500 in
c0_header_record_bytes! "bitblast_internal.h"

example : BVHdr.sizeof = 128 := rfl

theorem bvhdr_len (s : BVHdr) : (BVHdr.toBytes s).length = 128 :=
  BVHdr.toBytes_length s

theorem bvhdr_inj {s₁ s₂ : BVHdr} (h : BVHdr.toBytes s₁ = BVHdr.toBytes s₂) : s₁ = s₂ :=
  BVHdr.toBytes_inj h

fc_budget 200 in
theorem bvhdr_to_region (h : BitVec 64) (s : BVHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (BVHdr.toBytes s) ⋆ R) m) : (region h 128 ⋆ R) m := by
  framecalc

fc_budget 650 in
theorem bvhdr_slice_lits_ptr (h : BitVec 64) (s : BVHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (BVHdr.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i64) (h + 56) s.lits_ptr ⋆ F) m := by
  framecalc

fc_budget 650 in
theorem bvhdr_slice_oom (h : BitVec 64) (s : BVHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (BVHdr.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i32) (h + 120) s.oom ⋆ F) m := by
  framecalc

/-! ## 6. Real `kissat_internal.h` (auto-emitting `KissatDimacs` + structural `FullHdr`, 1152B) -/

fc_budget 40000 in
c0_header_record_bytes! [FullHdr] "kissat_internal.h"

example : KissatDimacs.sizeof = 32 := rfl
example : FullHdr.sizeof = 1152 := rfl
example (s : FullHdr) : KissatDimacs := s.d
example (s : FullHdr) : BitVec 64 := s.d.val

theorem fullhdr_len (s : FullHdr) : (FullHdr.toBytes s).length = 1152 :=
  FullHdr.toBytes_length s

theorem fullhdr_inj {s₁ s₂ : FullHdr} (h : FullHdr.toBytes s₁ = FullHdr.toBytes s₂) : s₁ = s₂ :=
  FullHdr.toBytes_inj h

fc_budget 200 in
theorem fullhdr_to_region (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) : (region h 1152 ⋆ R) m := by
  framecalc

fc_budget 700 in
theorem fullhdr_slice_d (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes h (KissatDimacs.toBytes s.d) ⋆ F) m := by
  framecalc

fc_budget 700 in
theorem fullhdr_slice_d_val (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i64) (h + 24) s.d.val ⋆ F) m := by
  framecalc

fc_budget 700 in
theorem fullhdr_set_d_val_eq (h : BitVec 64) (s : FullHdr) (v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes (FullHdr.set_d_val s v)) ⋆ R) m) :
    (bytes h (FullHdr.toBytes { s with d := { s.d with val := v } }) ⋆ R) m := by
  framecalc

fc_budget 700 in
theorem fullhdr_slice_res_sz (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i64) (h + 1144) s.res_sz ⋆ F) m := by
  framecalc

/-! ## 6b. Canonical `Eq (s.At a)` spelling, small-vs-large setters, and `solverProve?` proj -/

fc_budget 900 in
theorem bst_init_At_safe (Γ : Env) (X : XPost) (p l r : BitVec 64) (k : BitVec 32) (s : BstNode)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (s.At p) ⋆ R) m) :
    Func.wp Γ bst_init_body (p, l, k, r, ()) m
      (fun _ m' =>
        (Eq (({ s with left := l, key := k, right := r } : BstNode).At p) ⋆ R) m') X := by
  sym =>
  fsteps
  fframe

fc_budget 700 in
theorem fullhdr_At_slice_d_At (h : BitVec 64) (s : FullHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (s.At h) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (Eq (s.d.At h) ⋆ F) m := by
  framecalc

fc_budget 400 in
theorem bst_of_region_frame_At (a : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region a BstNode.sizeof ⋆ R) m) :
    ∃ s : BstNode, (Eq (s.At a) ⋆ R) m := by
  obtain ⟨s, hs⟩ := BstNode.of_region_frame hm
  exact ⟨s, by framecalc⟩

-- Small struct (`≤ 8` slots): `KissatDimacs.set_val_toBytes` rewrites to native `{ d with ... }`.
example (d : KissatDimacs) (v : BitVec 64) :
    (KissatDimacs.toBytes d).take 24 ++ Int.toBytes 8 v.toInt ++
      (KissatDimacs.toBytes d).drop 32 =
    KissatDimacs.toBytes { d with val := v } :=
  KissatDimacs.set_val_toBytes d v

-- Large struct (`> 8` slots): `FullHdr.set_d_val_toBytes` rewrites to 2-arg `FullHdr.set_d_val`.
example (s : FullHdr) (v : BitVec 64) :
    (FullHdr.toBytes s).take 24 ++ Int.toBytes 8 v.toInt ++
      (FullHdr.toBytes s).drop 32 =
    FullHdr.toBytes (FullHdr.set_d_val s v) :=
  FullHdr.set_d_val_toBytes s v

-- `solverProve?` reduces projection chain `(FullHdr.set_d_val s (v + 1#64)).d.val` then proves
-- `v + 1#64 = 1#64 + v` via Grind's solver.
fc_budget 700 in
theorem fullhdr_proj_arith_frame (h : BitVec 64) (s : FullHdr) (v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i64) h (FullHdr.set_d_val s (v + 1#64)).d.val ⋆ R) m) :
    (cell (t := i64) h (1#64 + v) ⋆ R) m := by
  framecalc

-- Regression: `stepLoad` keeps direct `let`-bound record headers (`s1.left`, `s1.right`)
-- un-unfolded instead of emitting `s0.left`/`s0.right`.
fc_budget 900 in
theorem bst_let_hdr_load_preserves_name (Γ : Env) (X : XPost) (p l0 : BitVec 64)
    (k : BitVec 32) (s0 : BstNode) (R : Mem 64 → Prop) (m : Mem 64)
    (hl0_eq : s0.left = l0)
    (hm : (Eq ((s0.set_key k).toBytes.At p) ⋆ R) m) :
    Func.wp Γ bst_sum_body (p, ()) m
      (fun res _ => res.1 = l0 + k.zeroExtend 64 + s0.right) X := by
  let s1 := s0.set_key k
  have hm1 : (Eq (s1.toBytes.At p) ⋆ R) m := hm
  have hl1 : s1.left = l0 := hl0_eq
  clear hl0_eq hm
  sym =>
  fsteps
  ftactic =>
    rw [hl1]
    rfl

-- Regression: outer explicit setter chain `(s1.set_right r).toBytes` reduces through `let s1`
-- via `unfoldAfterStep := true`.
fc_budget 900 in
theorem bst_outer_setter_over_let_load (Γ : Env) (X : XPost) (p r : BitVec 64) (k : BitVec 32)
    (s0 : BstNode) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (((s0.set_key k).set_right r).toBytes.At p) ⋆ R) m) :
    Func.wp Γ bst_sum_body (p, ()) m
      (fun res _ => res.1 = s0.left + k.zeroExtend 64 + r) X := by
  let s1 := s0.set_key k
  have hm1 : (Eq ((s1.set_right r).toBytes.At p) ⋆ R) m := hm
  clear hm
  sym =>
  fsteps
  ftactic =>
    rfl

/-! ## 7. Axiom audit (standard axioms only, zero `sorryAx`) -/

#eval Lean.collectAxioms ``PubPair.toBytes_length
#eval Lean.collectAxioms ``PubPair.fromBytes_toBytes
#eval Lean.collectAxioms ``PubPair.toBytes_fromBytes
#eval Lean.collectAxioms ``PubPair.toBytes_inj
#eval Lean.collectAxioms ``PubPair.of_region
#eval Lean.collectAxioms ``PubPair.of_region_frame
#eval Lean.collectAxioms ``pub_pair_of_region_frame
#eval Lean.collectAxioms ``one_field_inj
#eval Lean.collectAxioms ``one_field_to_region
#eval Lean.collectAxioms ``one_field_load_safe
#eval Lean.collectAxioms ``one_field_store_safe
#eval Lean.collectAxioms ``one_field_of_region_store_to_region
#eval Lean.collectAxioms ``bst_node_inj
#eval Lean.collectAxioms ``bst_node_to_region
#eval Lean.collectAxioms ``bst_init_safe
#eval Lean.collectAxioms ``bst_sum_to_region
#eval Lean.collectAxioms ``outer_inj
#eval Lean.collectAxioms ``outer_slice_whole_inner
#eval Lean.collectAxioms ``outer_touch_safe
#eval Lean.collectAxioms ``l3_slice_a
#eval Lean.collectAxioms ``l3_slice_a_b
#eval Lean.collectAxioms ``l3_slice_a_b_x
#eval Lean.collectAxioms ``l3_set_x_safe
#eval Lean.collectAxioms ``bvhdr_len
#eval Lean.collectAxioms ``bvhdr_inj
#eval Lean.collectAxioms ``bvhdr_to_region
#eval Lean.collectAxioms ``bvhdr_slice_lits_ptr
#eval Lean.collectAxioms ``bvhdr_slice_oom
#eval Lean.collectAxioms ``fullhdr_len
#eval Lean.collectAxioms ``fullhdr_inj
#eval Lean.collectAxioms ``fullhdr_to_region
#eval Lean.collectAxioms ``fullhdr_slice_d
#eval Lean.collectAxioms ``fullhdr_slice_d_val
#eval Lean.collectAxioms ``fullhdr_set_d_val_eq
#eval Lean.collectAxioms ``fullhdr_slice_res_sz
#eval Lean.collectAxioms ``bst_init_At_safe
#eval Lean.collectAxioms ``fullhdr_At_slice_d_At
#eval Lean.collectAxioms ``bst_of_region_frame_At
#eval Lean.collectAxioms ``fullhdr_proj_arith_frame
#eval Lean.collectAxioms ``bst_let_hdr_load_preserves_name
#eval Lean.collectAxioms ``bst_outer_setter_over_let_load

end FCRecordBytesTest
