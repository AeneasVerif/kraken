module

public import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0

/-!
# Bedrock2 crit-bit trees, ported to C0

The source is the LiveVerif example `critbit.v` from mit-plv/bedrock2
(`LiveVerif/src/LiveVerifExamples/critbit.v`). It imports `LiveVerifExamples.onesize_malloc`.
That file defines a crit-bit tree (a PATRICIA trie) on 64-bit keys and values. It supports
insertion, deletion, exact lookup, min/max, successor queries (`next_ge`/`next_gt`), and paging.
This file contains only the programs, translated to C0. It has no proofs. Each function has a
spec comment, written in our separation-logic vocabulary, for the verification that comes later.

## Data structure

A tree node is a heap block of three 64-bit words, allocated by `Malloc(3 * sizeof(u64))`:

| word | offset | leaf               | interior node                          |
|------|--------|--------------------|----------------------------------------|
| 0    | `+0`   | `64` (leaf marker) | crit-bit index `cb ∈ [0, 63]`          |
| 1    | `+8`   | key `k`            | pointer to the left child (bit `cb` = 0)  |
| 2    | `+16`  | value `v`          | pointer to the right child (bit `cb` = 1) |

Bits are numbered from the most significant bit: bit `i` of `k` is `(k >> (63 - i)) & 1`. This is
Bedrock2's `bit_at k i`. A tree handle is a `u64` that is either `0` (the empty tree) or a
pointer to the root node.

## Separation-logic vocabulary used in the specs

* `node p w₀ w₁ w₂ := array (t := i64) p [w₀, w₁, w₂]`, i.e.
  `cell64 p w₀ ⋆ cell64 (p + 8) w₁ ⋆ cell64 (p + 16) w₂`. Bedrock2 writes this as
  `<{ + uintptr w₀ + uintptr w₁ + uintptr w₂ }> p`.
* `Allocator`, `Freeable n p`, and `AllocFailed n` are abstract heap predicates. They stand for
  Bedrock2's `allocator`, `freeable n p`, and `allocator_failed_below n` from `onesize_malloc`.
  `Allocator` is the free-list state of the allocator. `Freeable n p` is the right to `Free(p)`
  a block of `n` bytes. `AllocFailed n` replaces `Allocator` after a failed request of `n`
  bytes, so the caller must stop and report failure. `n` is always `24 = 3 * 8` here.
* `region p n` (from `LeanQbe.T.Logic.Mem`) is `n` bytes with arbitrary contents. Bedrock2
  writes this as `array (uint 8) n ? p`.
* A map `c : word_map` is a finite map `BitVec 64 → BitVec 64`. Bedrock2 writes `map.get`,
  `map.put`, `map.remove`, and `map.singleton` for the map operations.
* The tree predicate `cbt' sk c a` is indexed by a tree skeleton
  `sk ::= Leaf | Node skL skR`. It holds when `a ≠ 0` and `a` points to a node with
  `Freeable 24 a`, and one of the following holds:
  - `sk = Leaf`: the node is `node a 64 k v` and `c = {k ↦ v}`.
  - `sk = Node skL skR`: the node is `node a cb aL aR`, where `cb` is the length of the longest
    common prefix of all keys of `c` (`pfx_len (pfx_mmeet c)`). Then the left subtree satisfies
    `cbt' skL (half_subcontent c false) aL` and the right subtree satisfies
    `cbt' skR (half_subcontent c true) aR`. Here `half_subcontent c b` is the part of `c` whose
    keys have bit `cb` equal to `b`. So every interior node splits on the first bit where its
    keys disagree, and the crit-bit index strictly increases along every path.

  The predicate `cbt c a` covers trees that may be empty:
  `if a = 0 then c = ∅ (and the heap is empty) else ∃ sk, cbt' sk c a`.
* Pure helpers from the Bedrock2 file that the specs use:
  - `cbt_best_lookup sk c k`: the key in the leaf that the search for `k` reaches. The search
    follows bit `cb` of `k` at every interior node.
  - `cbt_lookup_trace sk c k`: a mask with bit `cb` set for each interior node on that path.
  - `crit(k₁, k₂)`: Bedrock2's `pfx_len (pfx_meet (pfx_emb k₁) (pfx_emb k₂))`. It is the index of
    the first bit where `k₁` and `k₂` differ (the leading-zero count of `k₁ ^ k₂`).
  - `map_take_ge c k` and `map_take_gt c k`: the restriction of `c` to keys `≥ k` and `> k`.
  - `map_min_key_value c`: the binding of `c` with the smallest key, if `c` is non-empty.
  - `map_to_sorted_list c`: the bindings of `c` sorted by key.

## How a Bedrock2 spec becomes a `Func.wp` statement

A Bedrock2 spec has the form
`fnspec! f args / ghosts ~> res, requires t m := P m; ensures t' m' res := t' = t ∧ P' res m'`.
We read it as

```
∀ ghosts args m Q X, P m → (∀ res m', P' res m' → Q (res, ()) m') →
  Func.wp Γ f_body (args, ()) m Q X
```

Here `Γ` must give contracts for the callees: `Malloc`, `Free`, and any other `cbt_*` function
called. The I/O trace equality `t' = t` has no counterpart in C0, so it is dropped. `void`
functions use `Q ()`. A frame `R : Mem 64 → Prop` is always universally quantified, and it
appears in both `P` and `P'`.

## Bedrock2 → C0 mapping

All 23 functions are ported, in Bedrock2 order, under their Bedrock2 names. They are in one
`c0_decl!` block, so the C0 code can call between them.

| Bedrock2 function            | C0 function (`*_body`)          |
|------------------------------|---------------------------------|
| `cbt_raw_node_alloc`         | `cbt_raw_node_alloc_body`       |
| `cbt_raw_node_free`          | `cbt_raw_node_free_body`        |
| `cbt_raw_node_copy_new`      | `cbt_raw_node_copy_new_body`    |
| `cbt_raw_node_copy_replace`  | `cbt_raw_node_copy_replace_body`|
| `cbt_init`                   | `cbt_init_body`                 |
| `cbt_update_or_best`         | `cbt_update_or_best_body`       |
| `cbt_lookup_impl`            | `cbt_lookup_impl_body`          |
| `cbt_lookup`                 | `cbt_lookup_body`               |
| `cbt_alloc_leaf`             | `cbt_alloc_leaf_body`           |
| `critical_bit`               | `critical_bit_body`             |
| `cbt_insert_at`              | `cbt_insert_at_body`            |
| `cbt_insert`                 | `cbt_insert_body`               |
| `cbt_delete_from_nonleaf`    | `cbt_delete_from_nonleaf_body`  |
| `cbt_delete`                 | `cbt_delete_body`               |
| `cbt_get_min_impl`           | `cbt_get_min_impl_body`         |
| `cbt_get_min`                | `cbt_get_min_body`              |
| `cbt_get_max`                | `cbt_get_max_body`              |
| `cbt_best_with_trace`        | `cbt_best_with_trace_body`      |
| `cbt_next_ge_impl_uptrace`   | `cbt_next_ge_impl_uptrace_body` |
| `cbt_next_ge_impl_at_cb`     | `cbt_next_ge_impl_at_cb_body`   |
| `cbt_next_ge`                | `cbt_next_ge_body`              |
| `cbt_next_gt`                | `cbt_next_gt_body`              |
| `page_from_cbt`              | `page_from_cbt_body`            |
| `Malloc` (onesize_malloc)    | `extern u64 Malloc(u64 n)`      |
| `Free` (onesize_malloc)      | `extern void Free(u64 p)`       |

## Deviations from the Bedrock2 source, with reasons

1. **`uintptr_t` → `u64`.** A Bedrock2 word on a 64-bit target is a `u64`. The frontend also
   accepts `uintptr_t` and lowers it to `u64`, but the task asks for `u64`.
   `sizeof(uintptr_t)` becomes `sizeof(u64)`, which lowers to the immediate `8`.
2. **`load(a)` / `store(a, v)` are C macros.** We define
   `#define load(a) (*(u64 *)(a))` and `#define store(a, v) *(u64 *)(a) = (v)`. This keeps
   every body textually close to the Bedrock2 source. A Bedrock2 `load` is a word load at a
   raw address, which is exactly a C0 `u64` dereference of a cast integer.
3. **`deref(par)` → `load(par)`.** `cbt_delete_from_nonleaf` writes `deref(par)` once for the
   same word load. We write `load` so the code uses one spelling.
4. **Integer literals get a `ULL` suffix.** Unsuffixed C literals are `int`, and C0 lowers each
   use to an `i32` constant followed by `sext 32 64`. The suffix makes every constant a direct
   `i64` immediate. The meaning is the same as Bedrock2's word literals, and it avoids
   extra `let` bindings in proofs.
5. **`-1` → `~0ULL`.** `cbt_next_ge` writes `i != -1` and `cbt_next_gt` writes `k == -1`. Both
   mean the all-ones word. We write it as `~0ULL`. This is the same value as `(u64)-1`, and the
   intent is clear without relying on signed-to-unsigned conversion.
6. **`Malloc` / `Free` are `extern` declarations.** The frontend has no allocator.
   onesize_malloc is a separate Bedrock2 library with its own spec, so we declare it as
   `extern u64 Malloc(u64 n); extern void Free(u64 p);`. Both lower to
   `Expr.call "Malloc"/"Free"`. A caller's `Γ` must supply these contracts, matching
   `onesize_malloc`:
   - `Malloc`: from `(Allocator ⋆ R) m` with `n = 24`, it returns `p` such that either
     `p = 0 ∧ (AllocFailed n ⋆ R) m'`, or `p ≠ 0 ∧ (Allocator ⋆ Freeable n p ⋆ region p n ⋆ R) m'`.
   - `Free`: from `(Allocator ⋆ Freeable n p ⋆ region p n ⋆ R) m`, it returns with
     `(Allocator ⋆ R) m'`. In Bedrock2, `n` is a ghost argument of `Free`. Here it stays
     implicit in the contract, because `Free` takes only the pointer.
   None of the programs use `stackalloc`, so we do not need a mapping for it.
7. **`&&` / `||` short-circuit in C0.** We do not know whether Bedrock2 evaluates both sides.
   The guards in `critical_bit`, `cbt_next_ge`, and `page_from_cbt` have no side effects and
   cannot fault, so the meaning is the same either way.
8. **Shift amounts.** C0 lowers `>>` / `<<` to QBE `shr` / `shl`, which take the amount mod 64.
   This matches Bedrock2's `Semantics` (see `shamt_w` in `critbit.v`). Every shift here uses
   `63 - x` with `x ∈ [0, 63]` anyway.
9. **Nodes are raw words, not a struct.** Bedrock2 has no node record; it uses three `uintptr`
   cells. A struct from `c0_decl_and_layout!` would generate `Node.At` lemmas. But the same
   word plays two roles (key or left child, value or right child) depending on whether the
   node is a leaf. So we keep raw `load` / `store` at `p + 8 * i`. The specs then talk about
   `node p w₀ w₁ w₂ = array (t := i64) p [w₀, w₁, w₂]`.
10. **Bedrock2 annotations are dropped.** These are `/* split */`, `/* decreases … */`,
    `/* initial_ghosts(…) */`, the interleaved Ltac, and the `/**# … #**/` spec blocks. The
    spec blocks are restated below as Lean comments.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.FrameCalc.Bedrock2.Critbit

open LeanQbe.T LeanQbe.T.Frontend.C0

run_cmd LeanQbe.T.Frontend.C0.elabC0Module (some `critbit) (forceExpose := true) "
#define load(a) (*(u64 *)(a))
#define store(a, v) *(u64 *)(a) = (v)

extern u64 Malloc(u64 n);
extern void Free(u64 p);

u64 cbt_raw_node_alloc(u64 w1, u64 w2, u64 w3) {
  u64 p = Malloc(3ULL * sizeof(u64));
  if (p == 0ULL) {
    return 0ULL;
  }
  else {
    store(p, w1);
    store(p + sizeof(u64), w2);
    store(p + 2ULL * sizeof(u64), w3);
    return p;
  }
}

void cbt_raw_node_free(u64 node) {
  Free(node);
}

u64 cbt_raw_node_copy_new(u64 src) {
  u64 p = cbt_raw_node_alloc(load(src),
                             load(src + sizeof(u64)),
                             load(src + 2ULL * sizeof(u64)));
  return p;
}

void cbt_raw_node_copy_replace(u64 dst, u64 src) {
  store(dst, load(src));
  store(dst + sizeof(u64), load(src + sizeof(u64)));
  store(dst + 2ULL * sizeof(u64), load(src + 2ULL * sizeof(u64)));
}

u64 cbt_init() {
  return 0ULL;
}

u64 cbt_update_or_best(u64 tp, u64 k, u64 v) {
  u64 p = tp;
  while (load(p) != 8ULL * sizeof(u64)) {
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(p))) & 1ULL) == 1ULL) {
      p = load(p + 2ULL * sizeof(u64));
    }
    else {
      p = load(p + sizeof(u64));
    }
  }
  if (load(p + sizeof(u64)) == k) {
    store(p + 2ULL * sizeof(u64), v);
    return k;
  }
  else {
    return load(p + sizeof(u64));
  }
}

u64 cbt_lookup_impl(u64 tp, u64 k, u64 val_out) {
  u64 p = tp;
  while (load(p) != 8ULL * sizeof(u64)) {
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(p))) & 1ULL) == 1ULL) {
      p = load(p + 2ULL * sizeof(u64));
    }
    else {
      p = load(p + sizeof(u64));
    }
  }
  if (load(p + sizeof(u64)) == k) {
    store(val_out, load(p + 2ULL * sizeof(u64)));
    return 1ULL;
  }
  else {
    return 0ULL;
  }
}

u64 cbt_lookup(u64 tp, u64 k, u64 val_out) {
  if (tp == 0ULL) {
    return 0ULL;
  }
  else {
    u64 found = cbt_lookup_impl(tp, k, val_out);
    return found;
  }
}

u64 cbt_alloc_leaf(u64 k, u64 v) {
  u64 p = cbt_raw_node_alloc(8ULL * sizeof(u64), k, v);
  return p;
}

u64 critical_bit(u64 k1, u64 k2) {
  u64 i = 0ULL;
  while (i < 8ULL * sizeof(u64) - 1ULL
    && ((k1 >> (8ULL * sizeof(u64) - 1ULL - i) & 1ULL)
          == (k2 >> (8ULL * sizeof(u64) - 1ULL - i) & 1ULL))) {
    i = i + 1ULL;
  }
  return i;
}

u64 cbt_insert_at(u64 tp, u64 cb, u64 k, u64 v) {
  u64 p = tp;
  while (load(p) < cb) {
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(p))) & 1ULL) == 1ULL) {
      p = load(p + 2ULL * sizeof(u64));
    }
    else {
      p = load(p + sizeof(u64));
    }
  }
  u64 new_leaf = cbt_alloc_leaf(k, v);
  if (new_leaf == 0ULL) {
    return 0ULL;
  }
  else {
    u64 new_node = cbt_raw_node_copy_new(p);
    if (new_node == 0ULL) {
      return 0ULL;
    }
    else {
      store(p, cb);
      if (((k >> (8ULL * sizeof(u64) - 1ULL - cb)) & 1ULL) == 1ULL) {
        store(p + sizeof(u64), new_node);
        store(p + 2ULL * sizeof(u64), new_leaf);
        return tp;
      }
      else {
        store(p + sizeof(u64), new_leaf);
        store(p + 2ULL * sizeof(u64), new_node);
        return tp;
      }
    }
  }
}

u64 cbt_insert(u64 tp, u64 k, u64 v) {
  if (tp == 0ULL) {
    u64 res = cbt_alloc_leaf(k, v);
    return res;
  }
  else {
    u64 best_k = cbt_update_or_best(tp, k, v);
    if (best_k == k) {
      return tp;
    }
    else {
      u64 cb = critical_bit(k, best_k);
      u64 result = cbt_insert_at(tp, cb, k, v);
      return result;
    }
  }
}

u64 cbt_delete_from_nonleaf(u64 tp, u64 k) {
  u64 cur = 0ULL;
  u64 sib = 0ULL;
  u64 par = tp;
  if (((k >> (8ULL * sizeof(u64) - 1ULL - load(par))) & 1ULL) == 1ULL) {
    sib = load(par + sizeof(u64));
    cur = load(par + 2ULL * sizeof(u64));
  } else {
    cur = load(par + sizeof(u64));
    sib = load(par + 2ULL * sizeof(u64));
  }
  while (load(cur) != 8ULL * sizeof(u64)) {
    par = cur;
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(par))) & 1ULL) == 1ULL) {
      sib = load(par + sizeof(u64));
      cur = load(par + 2ULL * sizeof(u64));
    }
    else {
      cur = load(par + sizeof(u64));
      sib = load(par + 2ULL * sizeof(u64));
    }
  }
  if (load(cur + sizeof(u64)) == k) {
    cbt_raw_node_free(cur);
    cbt_raw_node_copy_replace(par, sib);
    cbt_raw_node_free(sib);
    return 1ULL;
  }
  else {
    return 0ULL;
  }
}

u64 cbt_delete(u64 tpp, u64 k) {
  u64 tp = load(tpp);
  if (tp == 0ULL) {
    return 0ULL;
  }
  else {
    if (load(tp) == 8ULL * sizeof(u64)) {
      if (load(tp + sizeof(u64)) == k) {
        cbt_raw_node_free(tp);
        store(tpp, 0ULL);
        return 1ULL;
      }
      else {
        return 0ULL;
      }
    }
    else {
      u64 ret = cbt_delete_from_nonleaf(tp, k);
      return ret;
    }
  }
}

void cbt_get_min_impl(u64 tp, u64 key_out, u64 val_out) {
  while (load(tp) != 8ULL * sizeof(u64)) {
    tp = load(tp + sizeof(u64));
  }
  store(key_out, load(tp + sizeof(u64)));
  store(val_out, load(tp + 2ULL * sizeof(u64)));
}

u64 cbt_get_min(u64 tp, u64 key_out, u64 val_out) {
  if (tp == 0ULL) {
    return 0ULL;
  }
  else {
    cbt_get_min_impl(tp, key_out, val_out);
    return 1ULL;
  }
}

u64 cbt_get_max(u64 tp, u64 key_out, u64 val_out) {
  if (tp == 0ULL) {
    return 0ULL;
  }
  else {
    while (load(tp) != 8ULL * sizeof(u64)) {
      tp = load(tp + 2ULL * sizeof(u64));
    }
    store(key_out, load(tp + sizeof(u64)));
    store(val_out, load(tp + 2ULL * sizeof(u64)));
    return 1ULL;
  }
}

u64 cbt_best_with_trace(u64 tp, u64 k, u64 trace_out, u64 val_out) {
  u64 trace = 0ULL;
  while (load(tp) != 8ULL * sizeof(u64)) {
    trace = trace | (1ULL << (8ULL * sizeof(u64) - 1ULL - load(tp)));
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(tp))) & 1ULL) == 1ULL) {
      tp = load(tp + 2ULL * sizeof(u64));
    }
    else {
      tp = load(tp + sizeof(u64));
    }
  }
  store(trace_out, trace);
  u64 best_k = load(tp + sizeof(u64));
  if (best_k == k) {
    store(val_out, load(tp + 2ULL * sizeof(u64)));
    return best_k;
  }
  else {
    return best_k;
  }
}

void cbt_next_ge_impl_uptrace(u64 tp, u64 k, u64 i, u64 key_out, u64 val_out) {
  while (load(tp) < i) {
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(tp))) & 1ULL) == 1ULL) {
      tp = load(tp + 2ULL * sizeof(u64));
    }
    else {
      tp = load(tp + sizeof(u64));
    }
  }
  tp = load(tp + 2ULL * sizeof(u64));
  cbt_get_min_impl(tp, key_out, val_out);
}

void cbt_next_ge_impl_at_cb(u64 tp, u64 k, u64 cb, u64 key_out, u64 val_out) {
  while (load(tp) < cb) {
    if (((k >> (8ULL * sizeof(u64) - 1ULL - load(tp))) & 1ULL) == 1ULL) {
      tp = load(tp + 2ULL * sizeof(u64));
    }
    else {
      tp = load(tp + sizeof(u64));
    }
  }
  cbt_get_min_impl(tp, key_out, val_out);
}

u64 cbt_next_ge(u64 tp, u64 k, u64 key_out, u64 val_out) {
  if (tp == 0ULL) {
    return 0ULL;
  }
  else {
    u64 orig_in_key_out = load(key_out);
    u64 best_k = cbt_best_with_trace(tp, k, key_out, val_out);
    if (best_k == k) {
      store(key_out, k);
      return 1ULL;
    }
    else {
      u64 trace = load(key_out);
      u64 cb = critical_bit(best_k, k);
      if (((k >> (8ULL * sizeof(u64) - 1ULL - cb)) & 1ULL) == 1ULL) {
        u64 i = cb - 1ULL;
        while (i != ~0ULL &&
          (((trace >> (8ULL * sizeof(u64) - 1ULL - i)) & 1ULL) != 1ULL
             || ((k >> (8ULL * sizeof(u64) - 1ULL - i)) & 1ULL) == 1ULL)) {
          i = i - 1ULL;
        }
        if (i == ~0ULL) {
          store(key_out, orig_in_key_out);
          return 0ULL;
        }
        else {
          cbt_next_ge_impl_uptrace(tp, k, i, key_out, val_out);
          return 1ULL;
        }
      }
      else {
        cbt_next_ge_impl_at_cb(tp, k, cb, key_out, val_out);
        return 1ULL;
      }
    }
  }
}

u64 cbt_next_gt(u64 tp, u64 k, u64 key_out, u64 val_out) {
  if (k == ~0ULL) {
    return 0ULL;
  }
  else {
    u64 res = cbt_next_ge(tp, k + 1ULL, key_out, val_out);
    return res;
  }
}

u64 page_from_cbt(u64 tp, u64 k, u64 n, u64 keys_out, u64 vals_out) {
  if (n == 0ULL) {
    return 0ULL;
  }
  else {
    u64 next_res = cbt_next_ge(tp, k, keys_out, vals_out);
    if (next_res == 0ULL) {
      return 0ULL;
    }
    else {
      u64 k_it = load(keys_out);
      u64 finished = 0ULL;
      u64 i = 1ULL;
      while (i < n && !finished) {
        u64 next_res_loop =
          cbt_next_gt(tp, k_it,
            keys_out + sizeof(u64) * i,
            vals_out + sizeof(u64) * i);
        if (next_res_loop == 1ULL) {
          k_it = load(keys_out + sizeof(u64) * i);
          i = i + 1ULL;
        }
        else {
          finished = 1ULL;
        }
      }
      return i;
    }
  }
}
"

/-! ## Per-function specs

Each block restates the Bedrock2 `fnspec!` in the vocabulary of the module docstring. `R` is
the frame. Every spec has the shape
`∀ ghosts, PRE m → (∀ res m', POST res m' → Q (res, ()) m') → Func.wp Γ f_body args m Q X`,
where `Γ` holds the contracts of the callees named in the block. -/

/-! ### `cbt_raw_node_alloc(w1, w2, w3)`
Allocates a three-word node and initializes it to `[w1, w2, w3]`.
Callees: `Malloc`.
* **Requires**: `(Allocator ⋆ R) m`.
* **Ensures**: if `res = 0` then `(AllocFailed 24 ⋆ R) m'`, else
  `(Allocator ⋆ Freeable 24 res ⋆ node res w1 w2 w3 ⋆ R) m'`.
* `Func.wp Γ cbt_raw_node_alloc_body (w1, w2, w3, ()) m Q X`. -/
#check @cbt_raw_node_alloc_body

/-! ### `cbt_raw_node_free(node)`
Returns a node to the allocator. Callees: `Free`.
* **Requires**: `(Allocator ⋆ Freeable 24 node ⋆ (∃ w1 w2 w3, node node w1 w2 w3) ⋆ R) m`.
* **Ensures**: `(Allocator ⋆ R) m'` (`Q ()`).
* `Func.wp Γ cbt_raw_node_free_body (node, ()) m Q X`. -/
#check @cbt_raw_node_free_body

/-! ### `cbt_raw_node_copy_new(src)`
Allocates a fresh copy of the node at `src`. Callees: `cbt_raw_node_alloc`.
* **Ghosts**: `w1 w2 w3`.
* **Requires**: `(Allocator ⋆ node src w1 w2 w3 ⋆ R) m`.
* **Ensures**: `node src w1 w2 w3` is unchanged, and if `res = 0` then
  `(AllocFailed 24 ⋆ node src w1 w2 w3 ⋆ R) m'`, else
  `(Allocator ⋆ Freeable 24 res ⋆ node res w1 w2 w3 ⋆ node src w1 w2 w3 ⋆ R) m'`.
* `Func.wp Γ cbt_raw_node_copy_new_body (src, ()) m Q X`. -/
#check @cbt_raw_node_copy_new_body

/-! ### `cbt_raw_node_copy_replace(dst, src)`
Overwrites the three words at `dst` with those at `src`. It does not call the allocator.
* **Ghosts**: `w1 w2 w3`.
* **Requires**: `(node src w1 w2 w3 ⋆ (∃ w1' w2' w3', node dst w1' w2' w3') ⋆ R) m`.
* **Ensures**: `(node src w1 w2 w3 ⋆ node dst w1 w2 w3 ⋆ R) m'` (`Q ()`).
* `Func.wp Γ cbt_raw_node_copy_replace_body (dst, src, ()) m Q X`. -/
#check @cbt_raw_node_copy_replace_body

/-! ### `cbt_init()`
Returns the empty tree.
* **Requires**: `R m`.
* **Ensures**: `res = 0` and `(cbt ∅ res ⋆ R) m'`, i.e. `R m'`.
* `Func.wp Γ cbt_init_body () m Q X`. -/
#check @cbt_init_body

/-! ### `cbt_update_or_best(tp, k, v)`
Walks from the root to the leaf selected by the bits of `k`. If that leaf's key is `k`, it
overwrites the value with `v` and returns `k`. Otherwise it returns the leaf's key, which is the
"best match" `cbt_best_lookup`.
* **Ghosts**: `sk c`.
* **Requires**: `(cbt' sk c tp ⋆ R) m`.
* **Ensures**: `res = cbt_best_lookup sk c k` and
  `(cbt' sk (if res = k then c[k ↦ v] else c) tp ⋆ R) m'`.
* **Loop**: descends `p` by the decreasing skeleton. Bedrock2 seeds the loop with
  `initial_ghosts(p, c, R)`.
* `Func.wp Γ cbt_update_or_best_body (tp, k, v, ()) m Q X`. -/
#check @cbt_update_or_best_body

/-! ### `cbt_lookup_impl(tp, k, val_out)`
Exact lookup in a non-empty tree. On a hit, it writes the value to `*val_out`.
* **Ghosts**: `sk c val_out_orig`.
* **Requires**: `(cbt' sk c tp ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `res = (if k ∈ c then 1 else 0)` and
  `(cbt' sk c tp ⋆ cell64 val_out (c.get k |>.getD val_out_orig) ⋆ R) m'`.
* `Func.wp Γ cbt_lookup_impl_body (tp, k, val_out, ()) m Q X`. -/
#check @cbt_lookup_impl_body

/-! ### `cbt_lookup(tp, k, val_out)`
Exact lookup in a tree that may be empty. Callees: `cbt_lookup_impl`.
* **Ghosts**: `c val_out_orig`.
* **Requires**: `(cbt c tp ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `res = (if k ∈ c then 1 else 0)` and
  `(cbt c tp ⋆ cell64 val_out (c.get k |>.getD val_out_orig) ⋆ R) m'`.
* `Func.wp Γ cbt_lookup_body (tp, k, val_out, ()) m Q X`. -/
#check @cbt_lookup_body

/-! ### `cbt_alloc_leaf(k, v)`
Allocates the leaf `node res 64 k v`. Callees: `cbt_raw_node_alloc`.
* **Requires**: `(Allocator ⋆ R) m`.
* **Ensures**: if `res = 0` then `(AllocFailed 24 ⋆ R) m'`, else
  `(Allocator ⋆ cbt' Leaf {k ↦ v} res ⋆ R) m'`.
* `Func.wp Γ cbt_alloc_leaf_body (k, v, ()) m Q X`. -/
#check @cbt_alloc_leaf_body

/-! ### `critical_bit(k1, k2)`
Returns the index, counted from the MSB, of the first bit where `k1` and `k2` differ. This is
a pure function.
* **Requires**: `k1 ≠ k2`. The memory is arbitrary: `m` is untouched.
* **Ensures**: `m' = m`, `0 ≤ res < 64`, and `res = crit(k1, k2)` (the leading-zero count of
  `k1 ^ k2`).
* **Loop**: `i` counts up to 63. The variant is `64 - i`.
* `Func.wp Γ critical_bit_body (k1, k2, ()) m Q X`. -/
#check @critical_bit_body

/-! ### `cbt_insert_at(tp, cb, k, v)`
Inserts the new key `k` into a non-empty tree, where `cb` is its crit-bit against the best
match. It descends to the first node whose crit-bit index is `≥ cb`. It moves that node into a
fresh copy, then turns the old node into an interior node `[cb, ·, ·]`. Its children are the
copy and a new leaf, ordered by bit `cb` of `k`.
Callees: `cbt_alloc_leaf`, `cbt_raw_node_copy_new`.
* **Ghosts**: `sk c`.
* **Requires**: `0 ≤ cb < 64`, `crit(k, cbt_best_lookup sk c k) = cb`, and
  `(Allocator ⋆ cbt' sk c tp ⋆ R) m`.
* **Ensures**: if `res = 0` then `(AllocFailed 24 ⋆ cbt' sk c tp ⋆ R ⋆ True) m'`. The
  `⋆ True` leaks a possibly allocated leaf when the second allocation fails. Otherwise
  `res = tp ∧ ∃ sk', (Allocator ⋆ cbt' sk' c[k ↦ v] tp ⋆ R) m'`.
* `Func.wp Γ cbt_insert_at_body (tp, cb, k, v, ()) m Q X`. -/
#check @cbt_insert_at_body

/-! ### `cbt_insert(tp, k, v)`
Inserts or updates `k ↦ v` and returns the new root.
Callees: `cbt_alloc_leaf`, `cbt_update_or_best`, `critical_bit`, `cbt_insert_at`.
* **Ghosts**: `c`.
* **Requires**: `(Allocator ⋆ cbt c tp ⋆ R) m`.
* **Ensures**: if `res = 0` then `(AllocFailed 24 ⋆ cbt c tp ⋆ R ⋆ True) m'`, else
  `(Allocator ⋆ cbt c[k ↦ v] res ⋆ R) m'`.
* `Func.wp Γ cbt_insert_body (tp, k, v, ()) m Q X`. -/
#check @cbt_insert_body

/-! ### `cbt_delete_from_nonleaf(tp, k)`
Deletes `k` from a tree whose root is an interior node. It descends while tracking the parent
`par`, the current node `cur`, and the sibling `sib`. On a hit, it frees the leaf `cur`, copies
`sib` over `par`, and frees `sib`.
Callees: `cbt_raw_node_free`, `cbt_raw_node_copy_replace`.
* **Ghosts**: `skL skR c`.
* **Requires**: `(Allocator ⋆ cbt' (Node skL skR) c tp ⋆ R) m`.
* **Ensures**: `res = (if k ∈ c then 1 else 0)` and
  `(Allocator ⋆ (∃ sk', cbt' sk' (c.erase k) tp) ⋆ R) m'`.
* **Loop**: Bedrock2 uses `initial_ghosts(c, cur, skS, sib, par, R)` and decreases on the
  skeleton of `cur`.
* `Func.wp Γ cbt_delete_from_nonleaf_body (tp, k, ()) m Q X`. -/
#check @cbt_delete_from_nonleaf_body

/-! ### `cbt_delete(tpp, k)`
Deletes `k` from the tree whose root pointer is stored at `tpp`. It may set `*tpp := 0`.
Callees: `cbt_raw_node_free`, `cbt_delete_from_nonleaf`.
* **Ghosts**: `c tp`.
* **Requires**: `(Allocator ⋆ cell64 tpp tp ⋆ cbt c tp ⋆ R) m`.
* **Ensures**: `res = (if k ∈ c then 1 else 0)` and
  `(Allocator ⋆ (∃ tp', cell64 tpp tp' ⋆ cbt (c.erase k) tp') ⋆ R) m'`.
* `Func.wp Γ cbt_delete_body (tpp, k, ()) m Q X`. -/
#check @cbt_delete_body

/-! ### `cbt_get_min_impl(tp, key_out, val_out)`
Follows left children to the minimum leaf and writes its key and value out.
* **Ghosts**: `sk c key_out_orig val_out_orig`.
* **Requires**:
  `(cbt' sk c tp ⋆ cell64 key_out key_out_orig ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `∃ k v, c.get k = some v ∧ (∀ k' ∈ c, k ≤ k')` and
  `(cbt' sk c tp ⋆ cell64 key_out k ⋆ cell64 val_out v ⋆ R) m'` (`Q ()`).
* `Func.wp Γ cbt_get_min_impl_body (tp, key_out, val_out, ()) m Q X`. -/
#check @cbt_get_min_impl_body

/-! ### `cbt_get_min(tp, key_out, val_out)`
Callees: `cbt_get_min_impl`.
* **Ghosts**: `c key_out_orig val_out_orig`.
* **Requires**:
  `(cbt c tp ⋆ cell64 key_out key_out_orig ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `res = (if tp = 0 then 0 else 1)`, and `cbt c tp ⋆ R` is preserved. If `tp = 0`,
  both out-cells are unchanged. Otherwise
  `∃ k v, c.get k = some v ∧ (∀ k' ∈ c, k ≤ k') ∧ cell64 key_out k ⋆ cell64 val_out v`.
* `Func.wp Γ cbt_get_min_body (tp, key_out, val_out, ()) m Q X`. -/
#check @cbt_get_min_body

/-! ### `cbt_get_max(tp, key_out, val_out)`
The mirror image of `cbt_get_min`. It follows right children inline, with no helper.
* **Ghosts**: `c key_out_orig val_out_orig`.
* **Requires**:
  `(cbt c tp ⋆ cell64 key_out key_out_orig ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `res = (if tp = 0 then 0 else 1)`, and `cbt c tp ⋆ R` is preserved. If `tp = 0`,
  both out-cells are unchanged. Otherwise
  `∃ k v, c.get k = some v ∧ (∀ k' ∈ c, k' ≤ k) ∧ cell64 key_out k ⋆ cell64 val_out v`.
* `Func.wp Γ cbt_get_max_body (tp, key_out, val_out, ()) m Q X`. -/
#check @cbt_get_max_body

/-! ### `cbt_best_with_trace(tp, k, trace_out, val_out)`
Searches like `cbt_update_or_best`, but read-only. It records the crit-bit indices of the path
as a bit mask in `*trace_out`, and on an exact hit it writes the value to `*val_out`.
* **Ghosts**: `sk c val_out_orig`.
* **Requires**:
  `((∃ w, cell64 trace_out w) ⋆ cbt' sk c tp ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `res = cbt_best_lookup sk c k` and
  `(cell64 trace_out (cbt_lookup_trace sk c k) ⋆ cbt' sk c tp ⋆ VAL ⋆ R) m'`. Here `VAL` is
  `∃ v, cell64 val_out v ∧ c.get k = some v` if `k = res`, and `cell64 val_out val_out_orig`
  otherwise.
* `Func.wp Γ cbt_best_with_trace_body (tp, k, trace_out, val_out, ()) m Q X`. -/
#check @cbt_best_with_trace_body

/-! ### `cbt_next_ge_impl_uptrace(tp, k, i, key_out, val_out)`
This is the case of `next_ge` where the successor is in the right subtree of the deepest
ancestor `i` on the search path at which `k` went left. It descends to node `i`, steps right,
and takes the minimum. Callees: `cbt_get_min_impl`.
* **Ghosts**: `sk c cb`.
* **Requires** (pure), with `b = cbt_best_lookup sk c k` and `t = cbt_lookup_trace sk c k`:
  - `cb = crit(k, b)`, `0 ≤ cb < 64`, `0 ≤ i < cb`, and `k ≠ b`.
  - For all `j`, if `i < j < cb` and `bit_at t j` then `bit_at k j`.
  - `bit_at t i`, `¬ bit_at k i`, `¬ bit_at b cb`, and `bit_at k cb`.
* **Requires** (heap):
  `(cbt' sk c tp ⋆ (∃ k0, cell64 key_out k0) ⋆ (∃ v0, cell64 val_out v0) ⋆ R) m`.
* **Ensures**: `∃ kr vr, map_min_key_value (map_take_ge c k) = some (kr, vr)` and
  `(cbt' sk c tp ⋆ cell64 key_out kr ⋆ cell64 val_out vr ⋆ R) m'` (`Q ()`).
* `Func.wp Γ cbt_next_ge_impl_uptrace_body (tp, k, i, key_out, val_out, ()) m Q X`. -/
#check @cbt_next_ge_impl_uptrace_body

/-! ### `cbt_next_ge_impl_at_cb(tp, k, cb, key_out, val_out)`
This is the case of `next_ge` where every key of the subtree at crit-bit `cb` exceeds `k`. It
descends to that subtree and takes its minimum. Callees: `cbt_get_min_impl`.
* **Ghosts**: `sk c`.
* **Requires** (pure), with `b = cbt_best_lookup sk c k`: `cb = crit(k, b)`, `0 ≤ cb < 64`,
  `k ≠ b`, `bit_at b cb`, and `¬ bit_at k cb`.
* **Requires** (heap):
  `(cbt' sk c tp ⋆ (∃ k0, cell64 key_out k0) ⋆ (∃ v0, cell64 val_out v0) ⋆ R) m`.
* **Ensures**: `∃ kr vr, map_min_key_value (map_take_ge c k) = some (kr, vr)` and
  `(cbt' sk c tp ⋆ cell64 key_out kr ⋆ cell64 val_out vr ⋆ R) m'` (`Q ()`).
* `Func.wp Γ cbt_next_ge_impl_at_cb_body (tp, k, cb, key_out, val_out, ()) m Q X`. -/
#check @cbt_next_ge_impl_at_cb_body

/-! ### `cbt_next_ge(tp, k, key_out, val_out)`
Finds the smallest binding with key `≥ k`. It uses `*key_out` as scratch space for the trace
and restores it on a miss.
Callees: `cbt_best_with_trace`, `critical_bit`, `cbt_next_ge_impl_uptrace`,
`cbt_next_ge_impl_at_cb`.
* **Ghosts**: `c key_out_orig val_out_orig`.
* **Requires**:
  `(cbt c tp ⋆ cell64 key_out key_out_orig ⋆ cell64 val_out val_out_orig ⋆ R) m`.
* **Ensures**: `cbt c tp ⋆ R` is preserved.
  - If `map_take_ge c k = ∅`, then `res = 0` and both out-cells keep their original values.
  - Otherwise `res = 1` and `∃ kr vr`, with
    `map_min_key_value (map_take_ge c k) = some (kr, vr)`,
    `cell64 key_out kr ⋆ cell64 val_out vr`.
* **Loop**: `i` counts down from `cb - 1` to `~0` (that is, `-1`). The variant is `i + 1`.
* `Func.wp Γ cbt_next_ge_body (tp, k, key_out, val_out, ()) m Q X`. -/
#check @cbt_next_ge_body

/-! ### `cbt_next_gt(tp, k, key_out, val_out)`
This is the strict successor, computed as `next_ge(k + 1)`. When `k` is the maximum word
(`~0ULL`), there is none. Callees: `cbt_next_ge`.
* **Ghosts**: `c key_out_orig val_out_orig`.
* **Requires and Ensures**: as for `cbt_next_ge`, with `map_take_gt c k` in place of
  `map_take_ge c k`.
* `Func.wp Γ cbt_next_gt_body (tp, k, key_out, val_out, ()) m Q X`. -/
#check @cbt_next_gt_body

/-! ### `page_from_cbt(tp, k, n, keys_out, vals_out)`
Writes up to `n` bindings with key `≥ k`, in ascending order, into two output arrays. It
returns how many it wrote. Callees: `cbt_next_ge`, `cbt_next_gt`.
* **Ghosts**: `c keys vals` (each a list of words of length `n`).
* **Requires**:
  `(cbt c tp ⋆ array (t := i64) keys_out keys ⋆ array (t := i64) vals_out vals ⋆ R) m`, with
  `keys.length = vals.length = n.toNat`.
* **Ensures**: let `sl = map_to_sorted_list (map_take_ge c k)`. Then
  `res = min (sl.length) n`, and the heap is
  `(cbt c tp ⋆ array (t := i64) keys_out ((sl.map fst).take res ++ keys.drop res) ⋆
    array (t := i64) vals_out ((sl.map snd).take res ++ vals.drop res) ⋆ R) m'`.
* **Loop**: the variant is `n + 1 - i - finished`.
* `Func.wp Γ page_from_cbt_body (tp, k, n, keys_out, vals_out, ()) m Q X`. -/
#check @page_from_cbt_body

end LeanQbeTest.T.FrameCalc.Bedrock2.Critbit
