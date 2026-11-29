module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `tree_set` + `onesize_malloc` (C0 port), memory safety + frame

Port: `Bedrock2/TreeSet.lean`, using `C0Bridges` for typed `cell` predicates. Frame-level heap
shapes: `freeList` / `allocator` (contents existential), `Tree` / `tree` with `BstNode.At` nodes
(from `c0_decl_and_layout!`). Proved: `bst_init`, `Malloc`, `Free`, `bst_alloc_node` (call), and
loop-body frame obligations of `bst_add` (key footprint, node fold, child-slot descent). The
`bst_add` / `bst_remove_max` loops are not attempted.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2TreeSetTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl_and_layout! treesetmod "
#define MALLOC_BLOCK_SIZE 24ULL

typedef struct {
  u64 left;
  u32 key;
  u64 right;
} BstNode;

u64 Malloc(u64 heap, u64 n) {
  u64 l = *(u64 *)heap;
  if (l != 0ULL && n <= MALLOC_BLOCK_SIZE) {
    *(u64 *)heap = *(u64 *)l;
    return l;
  } else {
    return 0ULL;
  }
}

void Free(u64 heap, u64 p) {
  *(u64 *)p = *(u64 *)heap;
  *(u64 *)heap = p;
}

u64 bst_remove_max(u64 heap, u64 c) {
  u64 p = *(u64 *)c;
  u64 res = 0ULL;
  u64 n = 0ULL;
  do {
    n = p;
    p = ((BstNode *)n)->right;
    if (p) {
      c = n + offsetof(BstNode, right);
    } else {
      res = (u64)((BstNode *)n)->key;
    }
  } while (p);
  *(u64 *)c = ((BstNode *)n)->left;
  Free(heap, n);
  return res;
}

void bst_init(u64 p) {
  *(u64 *)p = 0ULL;
}

u64 bst_alloc_node(u64 heap) {
  u64 res = Malloc(heap, sizeof(BstNode));
  return res;
}

u64 bst_add(u64 heap, u64 p, u64 vAdd) {
  u64 a = *(u64 *)p;
  u64 found = 0ULL;
  while (a && !found) {
    u64 x = (u64)((BstNode *)a)->key;
    if (x == vAdd) {
      found = 1ULL;
    } else {
      if (vAdd < x) {
        p = a;
        a = *(u64 *)p;
      } else {
        p = a + offsetof(BstNode, right);
        a = *(u64 *)p;
      }
    }
  }
  if (found) {
    return 1ULL;
  } else {
    u64 res = bst_alloc_node(heap);
    if (res) {
      ((BstNode *)res)->left = 0ULL;
      ((BstNode *)res)->key = (u32)vAdd;
      ((BstNode *)res)->right = 0ULL;
      *(u64 *)p = res;
      return 1ULL;
    } else {
      return 0ULL;
    }
  }
}

u64 bst_contains(u64 p, u64 query) {
  u64 found = 0ULL;
  u64 a = *(u64 *)p;
  while (!found && a != 0ULL) {
    u64 here = (u64)((BstNode *)a)->key;
    if (query < here) {
      p = a;
      a = *(u64 *)p;
    } else {
      if (here < query) {
        p = a + offsetof(BstNode, right);
        a = *(u64 *)p;
      } else {
        found = 1ULL;
      }
    }
  }
  return found;
}
"

fc_budget 1000 in
theorem bst_init_safe (Γ : Env) (X : XPost) (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region p 8 ⋆ R) m) :
    Func.wp Γ bst_init_body (p, ()) m (fun _ m' => (cell64 p 0 ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

#eval Lean.collectAxioms ``bst_init_safe

/-! ## Allocator (`onesize_malloc.v`), frame level

`freeList l`: the free blocks reachable from `l`, each `cell64 b next ⋆ region (b + 8) 16`;
`allocator heap`: the list head in `cell64 heap l`. Contents are existential. -/

def freeListL : List (BitVec 64) → BitVec 64 → Mem 64 → Prop
  | [], l => fun m => l = 0 ∧ emp m
  | b :: bs, l => fun m => l = b ∧ l ≠ 0 ∧
      ∃ q, (cell64 l q ⋆ (region (l + 8) 16 ⋆ freeListL bs q)) m

def freeList (l : BitVec 64) : Mem 64 → Prop := fun m => ∃ bs, freeListL bs l m

def allocator (heap : BitVec 64) : Mem 64 → Prop := fun m => ∃ l, (cell64 heap l ⋆ freeList l) m

fc_budget 200 in
theorem sep_mono_r {P Q Q' : Mem 64 → Prop} {m : Mem 64} (hf : ∀ m', Q m' → Q' m')
    (h : (P ⋆ Q) m) : (P ⋆ Q') m := by
  rw [sep_comm] at h ⊢; exact sep_imp_l hf h

fc_budget 210 in
theorem sep_ex_r {α : Sort _} {P : Mem 64 → Prop} {Q : α → Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ fun m => ∃ x, Q x m) m) : ∃ x, (P ⋆ Q x) m := by
  rw [sep_comm] at h
  obtain ⟨x, -, h⟩ := sep_ex_l (P := fun _ => True) (Q := Q)
    (fun _ (h : ∃ x, Q x _) => let ⟨x, hx⟩ := h; ⟨x, trivial, hx⟩) h
  exact ⟨x, by rw [sep_comm]; exact h⟩

fc_budget 250 in
@[framecalc ←]
theorem freeList_close (l q : BitVec 64) (hl : l ≠ 0) (m : Mem 64)
    (h : (cell64 l q ⋆ (region (l + 8) 16 ⋆ freeList q)) m) : freeList l m := by
  rw [← sep_assoc] at h
  obtain ⟨bs, h⟩ := sep_ex_r (Q := fun bs => freeListL bs q) h
  rw [sep_assoc] at h
  exact ⟨l :: bs, rfl, hl, q, h⟩

fc_budget 320 in
@[framecalc →]
theorem freeList_open (l : BitVec 64) (hl : l ≠ 0) (m : Mem 64) (h : freeList l m) :
    ∃ q : BitVec 64, True ∧ (cell64 l q ⋆ (region (l + 8) 16 ⋆ freeList q)) m := by
  obtain ⟨bs, h⟩ := h
  match bs, h with
  | [], h => exact absurd h.1 hl
  | _ :: bs, ⟨_, _, q, h⟩ =>
    exact ⟨q, trivial,
      sep_mono_r (fun _ h' => sep_mono_r (Q' := freeList q) (fun _ h => ⟨bs, h⟩) h') h⟩

fc_budget 200 in
@[framecalc ←]
theorem allocator_close (heap l : BitVec 64) (m : Mem 64) (h : (cell64 heap l ⋆ freeList l) m) :
    allocator heap m := ⟨l, h⟩

fc_budget 200 in
@[framecalc →]
theorem allocator_open (heap : BitVec 64) (m : Mem 64) (h : allocator heap m) :
    ∃ l : BitVec 64, True ∧ (cell64 heap l ⋆ freeList l) m := by
  obtain ⟨l, h⟩ := h
  exact ⟨l, trivial, h⟩

/-! ## `Malloc`

Frame spec. On success the block comes back opened: `cell64 p q ⋆ region (p + 8) 16` (=
`region p 24`), and the allocator opened at its new head. The failure paths' `allocator` target is
built by the `←` rule `allocator_close`. -/

fc_budget 4000 in
theorem Malloc_safe (Γ : Env) (X : XPost) (heap n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (allocator heap ⋆ R) m) :
    Func.wp Γ Malloc_body (heap, n, ()) m
      (fun r m' => (r.1 = 0 ∧ (allocator heap ⋆ R) m') ∨
        (r.1 ≠ 0 ∧ ∃ l q : BitVec 64,
          (cell64 heap l ⋆ freeList l ⋆ cell64 r.1 q ⋆ region (r.1 + 8) 16 ⋆ R) m')) X := by
  sym =>
  fsteps
  ftactic => refine Or.inr ⟨?_, ?_⟩
  tactic => assumption
  framecalc
  -- failure paths: `allocator` target via the `←` rule `allocator_close`
  all_goals ftactic => refine Or.inl ⟨rfl, ?_⟩
  all_goals framecalc

#eval Lean.collectAxioms ``Malloc_safe

/-! ## `Free` -/

fc_budget 1700 in
theorem Free_safe (Γ : Env) (X : XPost) (heap p q : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hp : p ≠ 0) (hm : (allocator heap ⋆ (cell64 p q ⋆ (region (p + 8) 16 ⋆ R))) m) :
    Func.wp Γ Free_body (heap, p, ()) m (fun _ m' => (allocator heap ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

#eval Lean.collectAxioms ``Free_safe

/-! ## `bst_alloc_node` (calls `Malloc`) -/

/-- `Malloc`'s frame contract (the post of `Malloc_safe`). -/
def mallocPost (heap : BitVec 64) (R : Mem 64 → Prop) (r : Tup Val [i64]) (m' : Mem 64) : Prop :=
  (r.1 = 0 ∧ (allocator heap ⋆ R) m') ∨
    (r.1 ≠ 0 ∧ ∃ l q : BitVec 64,
      (cell64 heap l ⋆ freeList l ⋆ cell64 r.1 q ⋆ region (r.1 + 8) 16 ⋆ R) m')

def mallocSpec : Spec [i64, i64] [i64] := fun xs m Q _ =>
  ∃ R : Mem 64 → Prop, (allocator xs.1 ⋆ R) m ∧ ∀ r m', mallocPost xs.1 R r m' → Q r m'

fc_budget 200 in
theorem Malloc_spec (Γ : Env) :
    ∀ xs m Q X, mallocSpec xs m Q X → Func.wp Γ Malloc_body xs m Q X := by
  rintro ⟨heap, n, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  exact wp_mono (fun r m' h => hQ r m' h) (fun _ _ _ _ h => h) _ m
    (Malloc_safe Γ X heap n R m hm)

fc_budget 520 in
theorem bst_alloc_node_safe (Γ : Env) (X : XPost) (heap : BitVec 64)
    (hΓ : ∀ xs m Q X, mallocSpec xs m Q X → Γ "Malloc" [i64, i64] [i64] xs m Q X)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (allocator heap ⋆ R) m) :
    Func.wp Γ bst_alloc_node_body (heap, ()) m (fun r m' => mallocPost heap R r m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_call_of_spec _ _ (hΓ _ _ _ _ ?_)
    dsimp only [mallocSpec, vals, Arg.val]
    apply Exists.intro
    apply And.intro
  framecalc
  ftactic => intro r m' h
  fsteps
  tactic => exact h

#eval Lean.collectAxioms ``bst_alloc_node_safe

/-! ## `bst_add` / `bst_remove_max`: loop-body frame obligations

The full loop proofs are not attempted (see the report). These are the frame steps one iteration of
`bst_add`'s descent needs, on a frame-level tree whose nodes are `BstNode.At` (from
`c0_decl_and_layout!`) plus the 4 padding bytes: open the subtree at `a`, carve a field, and pick
the next slot with an existential subtree and frame; and fold a node back. -/

inductive Tree where
  | leaf
  | node (nd : BstNode) (l r : Tree)

def tree : Tree → BitVec 64 → Mem 64 → Prop
  | .leaf, a => fun m => a = 0 ∧ emp m
  | .node nd l r, a => fun m =>
      a ≠ 0 ∧ (BstNode.At a nd ⋆ (region (a + 12) 4 ⋆ (tree l nd.left ⋆ tree r nd.right))) m

/-- `BstNode.At` in constructor form (the generated `def` takes a record; an equation on
`BstNode.At a s` would need `?s.left` unification on the fold). -/
@[framecalc] theorem BstNode_At_eq (a l r : BitVec 64) (k : BitVec 32) :
    BstNode.At a ⟨l, k, r⟩ =
      (cell (t := .bits 64) a l ⋆
       cell (t := .bits 32) (a + 8) k ⋆
       cell (t := .bits 64) (a + 16) r) :=
  rfl

@[framecalc] theorem tree_node_eq (nd : BstNode) (l r : Tree) (a : BitVec 64)
    (h : a ≠ 0) :
    tree (.node nd l r) a =
      (BstNode.At a nd ⋆ (region (a + 12) 4 ⋆ (tree l nd.left ⋆ tree r nd.right))) := by
  funext m; simp only [tree, h, ne_eq, not_false_eq_true, true_and]

fc_budget 200 in
theorem tree_leaf_ne (a : BitVec 64) (h : a ≠ 0) (m : Mem 64) : ¬ tree .leaf a m :=
  fun ht => h ht.1

fc_budget 360 in
@[framecalc →]
theorem tree_open (t : Tree) (a : BitVec 64) (h : a ≠ 0) (m : Mem 64) (ht : tree t a m) :
    ∃ x : BstNode × Tree × Tree, t = .node x.1 x.2.1 x.2.2 ∧
      (BstNode.At a x.1 ⋆
       (region (a + 12) 4 ⋆ (tree x.2.1 x.1.left ⋆ tree x.2.2 x.1.right))) m := by
  match t, ht with
  | .leaf, ht => exact absurd ht (tree_leaf_ne a h m)
  | .node nd l r, ht =>
    refine ⟨(nd, l, r), rfl, ?_⟩
    rw [tree_node_eq nd l r a h] at ht; exact ht

fc_budget 4200 in
/-- The key load's footprint (`u32` at `a + 8`) inside the subtree. -/
theorem bst_key_footprint (p a : BitVec 64) (t : Tree) (R : Mem 64 → Prop) (m : Mem 64)
    (ha : a ≠ 0) (h : (cell64 p a ⋆ (tree t a ⋆ R)) m) :
    ∃ (bs : List UInt8) (R' : Mem 64 → Prop), bs.length = 4 ∧ (bytes (a + 8) bs ⋆ R') m := by
  framecalc

fc_budget 2700 in
/-- Folding a node back (the wand obligation's heap step). -/
theorem bst_fold_node (p a : BitVec 64) (nd : BstNode) (l r : Tree) (R : Mem 64 → Prop)
    (m : Mem 64) (ha : a ≠ 0)
    (h : (cell64 p a ⋆ (BstNode.At a nd ⋆ (region (a + 12) 4 ⋆ (tree l nd.left ⋆
      (tree r nd.right ⋆ R))))) m) :
    (cell64 p a ⋆ (tree (.node nd l r) a ⋆ R)) m := by
  framecalc

#eval Lean.collectAxioms ``bst_key_footprint
#eval Lean.collectAxioms ``bst_fold_node

/-! ## Descending to a child slot

These obligations open the subtree at `a`, unfold `BstNode.At`, normalise the 64-bit `cell`
fields to `cell64`, and frame the target child slot (`a` or `a + 16`) together with its child
subtree `tree ?t' ?x` and remaining frame `?R'`. -/

-- Old budget 200 was the `sorry` placeholder.
fc_budget 1200 in
/-- Descending left: the next slot is the node's `left` field, with an existential subtree and
frame (the loop invariant's heap part at the back-edge). -/
theorem bst_descend_left (heap p a : BitVec 64) (t : Tree) (R : Mem 64 → Prop) (m : Mem 64)
    (ha : a ≠ 0) (h : (allocator heap ⋆ (cell64 p a ⋆ (tree t a ⋆ R))) m) :
    ∃ (x : BitVec 64) (t' : Tree) (R' : Mem 64 → Prop),
      (allocator heap ⋆ (cell (t := .bits 64) a x ⋆ (tree t' x ⋆ R'))) m := by
  framecalc

-- Old budget 200 was the `sorry` placeholder.
fc_budget 2800 in
/-- Descending right: the slot is `a + 16` (`offsetof(BstNode, right)`). -/
theorem bst_descend_right (heap p a : BitVec 64) (t : Tree) (R : Mem 64 → Prop) (m : Mem 64)
    (ha : a ≠ 0) (h : (allocator heap ⋆ (cell64 p a ⋆ (tree t a ⋆ R))) m) :
    ∃ (x : BitVec 64) (t' : Tree) (R' : Mem 64 → Prop),
      (allocator heap ⋆ (cell (t := .bits 64) (a + 16) x ⋆ (tree t' x ⋆ R'))) m := by
  framecalc

fc_budget 1200 in
/-- Descending left with reversed child target atoms (`tree` before `cell`). -/
theorem bst_descend_left_rev (heap p a : BitVec 64) (t : Tree) (R : Mem 64 → Prop) (m : Mem 64)
    (ha : a ≠ 0) (h : (allocator heap ⋆ (cell64 p a ⋆ (tree t a ⋆ R))) m) :
    ∃ (x : BitVec 64) (t' : Tree) (R' : Mem 64 → Prop),
      (allocator heap ⋆ (tree t' x ⋆ (cell (t := .bits 64) a x ⋆ R'))) m := by
  framecalc

#eval Lean.collectAxioms ``bst_descend_left
#eval Lean.collectAxioms ``bst_descend_right
#eval Lean.collectAxioms ``bst_descend_left_rev

end FCB2TreeSetTest
