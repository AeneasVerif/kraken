module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Bedrock2 LiveVerif `tree_set.v`, ported to C0

Source: `LiveVerif/src/LiveVerifExamples/tree_set.v` in `mit-plv/bedrock2` (master): a binary
search tree of 32-bit keys implementing a set of `Z`, written in LiveVerif's C-like syntax.
Its allocator is `LiveVerif/src/LiveVerifExamples/onesize_malloc.v` (a single free list of
fixed-size blocks), whose `Malloc` / `Free` are ported here too because `bst_alloc_node` (and the
completed `bst_remove_max`) call them.

## Mapping

| Bedrock2 function (file)             | C0 function      | Signature                             |
|--------------------------------------|------------------|---------------------------------------|
| `Malloc` (`onesize_malloc.v`)        | `Malloc`         | `u64 Malloc(u64 heap, u64 n)`         |
| `Free` (`onesize_malloc.v`)          | `Free`           | `void Free(u64 heap, u64 p)`          |
| `bst_remove_max` (`Abort` upstream)  | `bst_remove_max` | `u64 bst_remove_max(u64 heap, u64 c)` |
| `bst_init`                           | `bst_init`       | `void bst_init(u64 p)`                |
| `bst_alloc_node`                     | `bst_alloc_node` | `u64 bst_alloc_node(u64 heap)`        |
| `bst_add`                            | `bst_add`        | `u64 bst_add(u64 heap, u64 p, u64 v)` |
| `bst_contains`                       | `bst_contains`   | `u64 bst_contains(u64 p, u64 query)`  |

`onesize_malloc.v` also has `malloc_init` (turns a raw buffer into a free list); it is not called by
`tree_set.v` and is not ported.

## Data structure

Bedrock2 node at address `a` (`bst'`):
`<{ + uintptr p + uint 32 v + uintptr q }> a`, i.e. left pointer, 32-bit key, right pointer.
Here it is the C0 struct `BstNode { u64 left; u32 key; u64 right; }` (via `c0_decl_and_layout!`,
which generates `structure BstNode` and `BstNode.At : BitVec 64 → BstNode → Mem 64 → Prop`).

Spec vocabulary used in the per-function comments below (separation-logic predicates one would
define on top of `BstNode.At`, mirroring the Bedrock2 definitions; `pure φ` is `φ ∧ emp`):

```
-- Bedrock2 `tree_skeleton` (Leaf | Node skL skR) drives the recursion / termination.
bst' : tree_skeleton → Set Nat → BitVec 64 → Mem 64 → Prop
bst' .leaf     s a := pure (a = 0 ∧ s = ∅)
bst' (.node L R) s a := ∃ p v q, pure (a ≠ 0 ∧ v.toNat ∈ s) ⋆ freeable 24 a ⋆
    BstNode.At a { left := p, key := v, right := q } ⋆
    bst' L {x ∈ s | x < v.toNat} p ⋆ bst' R {x ∈ s | v.toNat < x} q
-- One indirection: the root pointer lives in a cell, so add/remove can change it.
bst s addr := ∃ root sk, cell64 addr root ⋆ bst' sk s root

-- onesize_malloc.v, with `malloc_state_ptr` := heap and `malloc_block_size` := 24:
freelist 0 := emp ;  freelist l := pure (l ≠ 0) ⋆ ∃ q, cell64 l q ⋆ region (l + 8) 16 ⋆ freelist q
allocator heap := ∃ l, cell64 heap l ⋆ freelist l
allocator_failed_below heap n := ∃ l, cell64 heap l ⋆ freelist l ⋆ pure (l = 0 ∨ n > 24)
freeable sz a := pure (a ≠ 0) ⋆ region (a + sz) (24 - sz)   -- = pure (a ≠ 0) for sz = 24
```

## Deviations

* **Words.** Bedrock2 words / `uintptr_t` become `u64`; pointers are kept as untyped `u64` words
  and accessed with casts (`*(u64 *)p`, `((BstNode *)a)->key`), as in the source's `load` /
  `store`. `load32` (zero-extending) becomes `(u64)((BstNode *)a)->key`; `store32` (truncating)
  becomes `((BstNode *)res)->key = (u32)vAdd;`.
* **Node layout (20 → 24 bytes).** Bedrock2 nodes are packed: key at offset 8, right pointer at
  offset 12, size `sizeof uintptr * 2 + 4 = 20`. The C0 struct uses natural C alignment: key at 8,
  4 bytes of padding, `right` at 16, `sizeof(BstNode) = 24`. Field offsets are written as
  `offsetof(BstNode, right)` instead of `sizeof(uintptr_t) + 4`. Reason: typed `BstNode.At`
  footprints and generated field lemmas for the frame calculator; behaviour is unchanged.
* **Allocator state → explicit parameter.** `onesize_malloc.v` keeps its free-list head at the
  compile-time constant address `malloc_state_ptr` (a `malloc_constants` instance). C0 has no
  such link-time constant, so the address becomes an explicit `u64 heap` parameter of `Malloc`,
  `Free`, `bst_alloc_node`, `bst_add` and `bst_remove_max`; `allocator` becomes
  `allocator heap`. `malloc_block_size` is the macro `MALLOC_BLOCK_SIZE` = 24 = `sizeof(BstNode)`
  (Bedrock2 requires `2 * sizeof uintptr ≤ malloc_block_size`; the tree needs ≥ its node size).
  `bst_alloc_node` asks for `sizeof(BstNode)` bytes (Bedrock2: `sizeof(uintptr_t) + 4 +
  sizeof(uintptr_t)`).
* **`bst_remove_max` is completed.** Upstream its proof is `Abort`ed and the body stops inside the
  `do … while` loop (after `res = load32(c - 4)`), and the loop as written loses the slot that
  points to the maximum node (`c` already points at that node's empty right slot). The C0 version
  keeps the `do … while (p)` descent and `res`, adds a local `n` (the current node, `*c == n`), and
  finishes as the spec requires: unlink the maximum node (`*c = n->left`), `Free` it (the
  postcondition gives back `allocator` with no node footprint), return its key. It therefore also
  takes the `heap` parameter.
* **Early `return`.** LiveVerif `return e;` in the middle of `bst_add` is a C0 `return` (C0
  supports `return` inside branches).
* **`&&`.** LiveVerif `!found && a != 0` / `a && !found` is kept; both sides are side-effect free,
  so short-circuit vs. strict evaluation does not matter.
* **Traces / ghosts.** LiveVerif specs state `t' = t` (no I/O); `Func.wp` has no trace, so that
  conjunct is dropped. `ghost_args` become universally quantified variables of the spec.
* **Sets.** `set Z` keys become `Set Nat` of `BitVec.toNat` values (keys are unsigned 32-bit;
  Bedrock2 compares with unsigned `<`, as does C0 on `u64`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FrameCalc.Bedrock2.TreeSet

open LeanQbe.T LeanQbe.T.Frontend.C0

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

/-! ## Layout smoke tests -/

example : BstNode.sizeof = 24 := rfl
#check @BstNode.At

/-!
## `Malloc` (from `onesize_malloc.v`)

Pops the head of the free list if the list is nonempty and the request fits in a block.

**Bedrock2 spec (`spec_of_Malloc`), translated** (ghost `R`):

* *requires*: `(allocator heap ⋆ R) m`.
* *ensures*: returns `p`; if `p = 0` then `(allocator_failed_below heap n ⋆ R) m'`, else
  `(allocator heap ⋆ region p n ⋆ freeable n p ⋆ R) m'`
  (Bedrock2: `array (uint 8) \[n] ? p` is `region p n`).

```
∀ Γ X heap n R m, (allocator heap ⋆ R) m →
  Func.wp Γ Malloc_body (heap, n, ()) m
    (fun (p, ()) m' =>
      (p = 0 → (allocator_failed_below heap n ⋆ R) m') ∧
      (p ≠ 0 → (allocator heap ⋆ region p n.toNat ⋆ freeable n p ⋆ R) m')) X
```

No loop.
-/

#check @Malloc_body

/-!
## `Free` (from `onesize_malloc.v`)

Pushes block `p` back onto the free list.

**Bedrock2 spec (`spec_of_Free`), translated** (ghosts `n`, `R`):

* *requires*: `(allocator heap ⋆ region p n ⋆ freeable n p ⋆ R) m`.
* *ensures*: `(allocator heap ⋆ R) m'`.

```
∀ Γ X heap p n R m, (allocator heap ⋆ region p n ⋆ freeable n p ⋆ R) m →
  Func.wp Γ Free_body (heap, p, ()) m (fun () m' => (allocator heap ⋆ R) m') X
```

No loop.
-/

#check @Free_body

/-!
## `bst_remove_max`

Removes the maximum key from the nonempty subtree whose root pointer is stored in the cell `c`,
and returns that key.

**Bedrock2 spec (`spec_of_bst_remove_max`), translated** (ghosts `p s sk R`; proof `Abort`ed
upstream, body completed here, see Deviations):

* *requires*: `p ≠ 0 ∧ (allocator heap ⋆ cell64 c p ⋆ bst' sk s p ⋆ R) m`.
* *ensures*: returns `r` and `∃ sk' q, r.toNat ∈ s ∧ (∀ x ∈ s, x ≤ r.toNat) ∧
  (allocator heap ⋆ cell64 c q ⋆ bst' sk' {x ∈ s | x < r.toNat} q ⋆ R) m'`.

```
∀ Γ X heap c p s sk R m, p ≠ 0 → (allocator heap ⋆ cell64 c p ⋆ bst' sk s p ⋆ R) m →
  Func.wp Γ bst_remove_max_body (heap, c, ()) m
    (fun (r, ()) m' => ∃ sk' q, r.toNat ∈ s ∧ (∀ x ∈ s, x ≤ r.toNat) ∧
      (allocator heap ⋆ cell64 c q ⋆ bst' sk' {x ∈ s | x < r.toNat} q ⋆ R) m') X
```

**Loop invariant (Bedrock2 `do … while`, `initial_ghosts(s, c, skR, R); decreases skR`).** Framed:
each iteration re-instantiates the function's own pre/post at the current slot, with the right
subtree skeleton as measure. At the top of an iteration (C0 names): `p ≠ 0` and
`(allocator heap ⋆ cell64 c p ⋆ bst' sk s p ⋆ R) m`; when descending right, the current node, its
left subtree and the `cell64 c` move into `R`, `s` shrinks to `{x ∈ s | v < x}` and `c` becomes the
node's right slot. The obligation of the remaining loop is the function postcondition for the
current `(c, s, R)` (so the maximum of the right subtree is the maximum of `s`).
-/

#check @bst_remove_max_body

/-!
## `bst_init`

Initializes the root cell `p` to the empty tree.

**Bedrock2 spec (`spec_of_bst_init`), translated** (ghost `R`):

* *requires*: `(region p 8 ⋆ R) m` (Bedrock2: `array (uint 8) (sizeof uintptr) ? p`).
* *ensures*: `(bst ∅ p ⋆ R) m'`, i.e. `(cell64 p 0 ⋆ R) m'`.

```
∀ Γ X p R m, (region p 8 ⋆ R) m →
  Func.wp Γ bst_init_body (p, ()) m (fun () m' => (bst ∅ p ⋆ R) m') X
```

No loop.
-/

#check @bst_init_body

/-!
## `bst_alloc_node`

Allocates one uninitialized node.

**Bedrock2 spec (`spec_of_bst_alloc_node`), translated** (ghost `R`; node size 24 here, 20 in
Bedrock2):

* *requires*: `(allocator heap ⋆ R) m`.
* *ensures*: returns `res`; either `res = 0 ∧ (allocator_failed_below heap 24 ⋆ R) m'`, or
  `res ≠ 0 ∧ (allocator heap ⋆ freeable 24 res ⋆ region res 24 ⋆ R) m'`
  (Bedrock2: `uintptr ? res ⋆ uint 32 ? (res + 8) ⋆ uintptr ? (res + 12)`; here the three
  uninitialized fields plus padding are `region res 24`, equivalently `∃ n, BstNode.At res n`).

```
∀ Γ X heap R m, (allocator heap ⋆ R) m →
  Func.wp Γ bst_alloc_node_body (heap, ()) m
    (fun (res, ()) m' =>
      (res = 0 ∧ (allocator_failed_below heap 24 ⋆ R) m') ∨
      (res ≠ 0 ∧ (allocator heap ⋆ freeable 24 res ⋆ region res 24 ⋆ R) m')) X
```

No loop.
-/

#check @bst_alloc_node_body

/-!
## `bst_add`

Inserts `vAdd` into the set stored at root cell `p`; returns 1 on success (including "already
present") and 0 if allocation failed.

**Bedrock2 spec (`spec_of_bst_add`), translated** (ghosts `s R`):

* *requires*: `vAdd.toNat < 2 ^ 32 ∧ (allocator heap ⋆ bst s p ⋆ R) m`.
* *ensures*: returns `r`; either
  `r = 0 ∧ (allocator_failed_below heap 24 ⋆ bst s p ⋆ R) m'`, or
  `r = 1 ∧ (allocator heap ⋆ bst ({vAdd.toNat} ∪ s) p ⋆ R) m'`.

```
∀ Γ X heap p vAdd s R m, vAdd.toNat < 2 ^ 32 → (allocator heap ⋆ bst s p ⋆ R) m →
  Func.wp Γ bst_add_body (heap, p, vAdd, ()) m
    (fun (r, ()) m' =>
      (r = 0 ∧ (allocator_failed_below heap 24 ⋆ bst s p ⋆ R) m') ∨
      (r = 1 ∧ (allocator heap ⋆ bst (insert vAdd.toNat s) p ⋆ R) m')) X
```

**Loop invariant (LiveVerif `loop invariant above a`, `initial_ghosts(p, s, sk, R);
decreases(measure)`).** Framed: everything from `a` down is packaged and the ghosts `p s sk R` are
re-chosen per iteration, so the invariant is the precondition at the current slot:
`(allocator heap ⋆ cell64 p a ⋆ bst' sk s a ⋆ R) m ∧
  (found = 0 ∧ measure = sk ∨ found = 1 ∧ vAdd.toNat ∈ s)`,
with `measure : tree_skeleton` decreasing under `tree_skeleton_lt` (on `found = 1` the measure is
decreased artificially to `skL`). Descending left/right moves the node, the other subtree and the
old `cell64` into `R` and shrinks `s` to `{x ∈ s | x < key}` / `{x ∈ s | key < x}`; the obligation
of the remaining code is the function postcondition for the current `(p, s, R)`. On exit with
`found = 0`, `a = 0` and `sk = Leaf`, so `s = ∅` and the new singleton node is stored into `*p`.
(A non-framed invariant would need a "tree with a hole" / zipper predicate for the path from the
root to `p`.)
-/

#check @bst_add_body

/-!
## `bst_contains`

Returns 1 iff `query` is in the set stored at root cell `p`; memory is unchanged.

**Bedrock2 spec (`spec_of_bst_contains`), translated** (ghosts `s R`):

* *requires*: `(bst s p ⋆ R) m`.
* *ensures*: returns `b` with `(b = 1 ∧ query.toNat ∈ s) ∨ (b = 0 ∧ query.toNat ∉ s)` and
  `(bst s p ⋆ R) m'`.

```
∀ Γ X p query s R m, (bst s p ⋆ R) m →
  Func.wp Γ bst_contains_body (p, query, ()) m
    (fun (b, ()) m' => ((b = 1 ∧ query.toNat ∈ s) ∨ (b = 0 ∧ query.toNat ∉ s)) ∧
      (bst s p ⋆ R) m') X
```

**Loop invariant (LiveVerif `loop invariant above a`, `initial_ghosts(p, s, sk, R); decreases
measure`).** Framed, as for `bst_add`: `(cell64 p a ⋆ bst' sk s a ⋆ R) m ∧
  (found = 0 ∧ measure = sk ∨ found = 1 ∧ query.toNat ∈ s)`, measure `tree_skeleton` under
`tree_skeleton_lt`; descending moves the node and the other subtree into `R` and restricts `s` to
the subtree's interval. On exit, `found = 1` gives `query ∈ s`; `found = 0` forces `a = 0`, hence
`sk = Leaf` and `s = ∅`, so `query ∉ s` (for the original `s`, by the interval restriction).
-/

#check @bst_contains_body

end LeanQbeTest.T.FrameCalc.Bedrock2.TreeSet
