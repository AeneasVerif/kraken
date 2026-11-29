module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `critbit.v` node functions and wrappers (memory safety + frame)

Port: `LeanQbeTest/T/FrameCalc/Bedrock2/Critbit.lean` (the `c0_decl!` block is copied verbatim).

* **Allocator.** `Allocator`, `AllocFailed n`, `Freeable n p` are opaque heap predicates (the port's
  doc comment). `Malloc` / `Free` are `extern`: their frame-level contracts (`MallocSpec`,
  `FreeSpec`, CPS form `∃ R, (pre ⋆ R) m ∧ ∀ …, (post ⋆ R) m' → Q …`) are hypotheses on `Γ`.
  A fresh block arrives as the atom `region p n`; framecalc opens it (`region_open`) and the stores
  carve it.
* **Nodes.** `node p w₀ w₁ w₂ := cell64 p w₀ ⋆ cell64 (p+8) w₁ ⋆ cell64 (p+16) w₂`, unfolded by a
  local `@[framecalc]` equation. Contents are existential in the posts (frame specs only); each
  function also has a `_bytes` variant over `bytes p bs` with `bs.length = 24` where that differs.
* **Calls.** `fsteps` stops at calls. Callee contracts are CPS specs on `Γ`; a call is
  `ftactic => c0_hcall h; simp only [Spec]`, then `framecalc` frames the precondition and picks the
  frame `R`. `Free`'s `region p 24` precondition is framed directly from the node's cells (merge +
  `region_close`). `Malloc` uses the adapter `wp_call_malloc_node` (see below).
* **Tree wrappers.** `Cbt' a` (non-empty tree, opaque) and `Cbt a := if a = 0 then emp else Cbt' a`
  with conditional `@[framecalc]` equations `Cbt_ne` (`a ≠ 0`) and `Cbt_zero` (`a = 0`,
  `emp`-valued).

Remaining workarounds:
* `wp_call_malloc_node`: normalises the size argument (`a.val.toNat = 24` by `rfl`) and applies
  `malloc_node_post`; left as `BitVec.toNat (Arg.var (3 * 8, ()).fst).val` the steps after the
  call previously hit a `whnf` heartbeat timeout (see also `wp_call_malloc` / `childGoal`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2CritbitTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! critbit "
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

/-! ## Vocabulary -/

opaque Allocator : Mem 64 → Prop
opaque AllocFailed : Nat → Mem 64 → Prop
opaque Freeable : Nat → BitVec 64 → Mem 64 → Prop

def node (p w0 w1 w2 : BitVec 64) : Mem 64 → Prop :=
  cell64 p w0 ⋆ cell64 (p + 8) w1 ⋆ cell64 (p + 16) w2

@[framecalc] theorem node_eq (p w0 w1 w2 : BitVec 64) :
    node p w0 w1 w2 = (cell64 p w0 ⋆ cell64 (p + 8) w1 ⋆ cell64 (p + 16) w2) := rfl

/-! ## Allocator contracts -/

def MallocSpec : Spec [i64] [i64] := fun (n, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (Allocator ⋆ R) m ∧
    (∀ m', (AllocFailed n.toNat ⋆ R) m' → Q (0, ()) m') ∧
    (∀ p m', p ≠ 0 → (Allocator ⋆ Freeable n.toNat p ⋆ region p n.toNat ⋆ R) m' → Q (p, ()) m')

def FreeSpec : Spec [i64] [] := fun (p, ()) m Q _ =>
  ∃ (n : Nat) (R : Mem 64 → Prop), (Allocator ⋆ Freeable n p ⋆ region p n ⋆ R) m ∧
    (∀ m', (Allocator ⋆ R) m' → Q () m')

-- budget raised from 460: the lemma is now proved by framecalc from the region;
-- the three hand lemmas it used (1,160k together) are gone
fc_budget 1500 in
theorem malloc_node_post {R : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (Allocator ⋆ Freeable 24 p ⋆ region p 24 ⋆ R) m) :
    ∃ a b c, (Allocator ⋆ Freeable 24 p ⋆ node p a b c ⋆ R) m := by
  framecalc

fc_budget 370 in
theorem wp_call_malloc_node {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ xs m Q X, MallocSpec xs m Q X → Γ "Malloc" [i64] [i64] xs m Q X)
    (a : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) (m : Mem 64)
    (R : Mem 64 → Prop) (hn : a.val.toNat = 24)
    (h0 : ∀ m', (AllocFailed 24 ⋆ R) m' → wp Γ Q X (k (0, ())) m')
    (h1 : ∀ p m', p ≠ 0 → (∃ w0 w1 w2, (Allocator ⋆ Freeable 24 p ⋆ node p w0 w1 w2 ⋆ R) m') →
      wp Γ Q X (k (p, ())) m')
    (hR : (Allocator ⋆ R) m) :
    wp Γ Q X (.call "Malloc" (as := [i64]) (a, ()) k) m :=
  wp_call_of_spec _ _ (hΓ _ _ _ _ ⟨R, hR, hn ▸ h0, fun p m' hp h => h1 p m' hp
    (malloc_node_post (hn ▸ h))⟩)

/-! ## `cbt_raw_node_alloc` -/

/-- `cbt_raw_node_alloc`'s frame-level contract (CPS): the new node's contents are existential. -/
def NodeAllocSpec : Spec [i64, i64, i64] [i64] := fun _ m Q _ =>
  ∃ R : Mem 64 → Prop, (Allocator ⋆ R) m ∧
    (∀ m', (AllocFailed 24 ⋆ R) m' → Q (0, ()) m') ∧
    (∀ p m', p ≠ 0 → (∃ w0 w1 w2, (Allocator ⋆ Freeable 24 p ⋆ node p w0 w1 w2 ⋆ R) m') →
      Q (p, ()) m')

fc_budget 6500 in
theorem cbt_raw_node_alloc_safe (Γ : Env)
    (hM : ∀ xs m Q X, MallocSpec xs m Q X → Γ "Malloc" [i64] [i64] xs m Q X)
    (X : XPost) (w1 w2 w3 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : (Allocator ⋆ R) m)
    (h0 : ∀ m', (AllocFailed 24 ⋆ R) m' → Q (0, ()) m')
    (h1 : ∀ p m', p ≠ 0 → (∃ a b c, (Allocator ⋆ Freeable 24 p ⋆ node p a b c ⋆ R) m') →
      Q (p, ()) m') :
    Func.wp Γ cbt_raw_node_alloc_body (w1, w2, w3, ()) m Q X := by
  sym =>
  fsteps
  ftactic => apply wp_call_malloc_node hM _ _ _ _ rfl (fun m' hf => ?_) (fun p m' hp ha => ?_)
  framecalc
  all_goals fsteps
  · ftactic => apply h0
    framecalc
  · ftactic => apply h1
    all_goals framecalc

fc_budget 310 in
theorem cbt_raw_node_alloc_spec (Γ : Env)
    (hM : ∀ xs m Q X, MallocSpec xs m Q X → Γ "Malloc" [i64] [i64] xs m Q X) :
    ∀ xs m Q X, NodeAllocSpec xs m Q X → Func.wp Γ cbt_raw_node_alloc_body xs m Q X := by
  rintro ⟨w1, w2, w3, ⟨⟩⟩ m Q X ⟨R, hm, h0, h1⟩
  exact cbt_raw_node_alloc_safe Γ hM X w1 w2 w3 R m Q hm h0 h1

fc_budget 6700 in
/-- The same function against the plain `region` Malloc contract, post in bytes. -/
theorem cbt_raw_node_alloc_safe_bytes (Γ : Env)
    (hM : ∀ xs m Q X, MallocSpec xs m Q X → Γ "Malloc" [i64] [i64] xs m Q X)
    (X : XPost) (w1 w2 w3 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : (Allocator ⋆ R) m)
    (h0 : ∀ m', (AllocFailed 24 ⋆ R) m' → Q (0, ()) m')
    (h1 : ∀ p m', p ≠ 0 → (∃ bs : List UInt8, bs.length = 24 ∧
      (Allocator ⋆ Freeable 24 p ⋆ bytes p bs ⋆ R) m') → Q (p, ()) m') :
    Func.wp Γ cbt_raw_node_alloc_body (w1, w2, w3, ()) m Q X := by
  sym =>
  fsteps
  ftactic => c0_hcall hM; simp only [MallocSpec]
  framecalc
  ftactic => intro m' hf
  fsteps
  ftactic => apply h0
  framecalc
  ftactic => intro p m' hp ha
  fsteps
  ftactic => refine h1 p _ hp ?_
  framecalc

/-- `Malloc` call helper leaving `a.val.toNat` un-normalised in its hypotheses (reduced by
`childGoal`). -/
theorem wp_call_malloc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ xs m Q X, MallocSpec xs m Q X → Γ "Malloc" [i64] [i64] xs m Q X)
    (a : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) (m : Mem 64)
    (R : Mem 64 → Prop) (hR : (Allocator ⋆ R) m)
    (h0 : ∀ m', (AllocFailed a.val.toNat ⋆ R) m' → wp Γ Q X (k (0, ())) m')
    (h1 : ∀ p m', p ≠ 0 → (Allocator ⋆ Freeable a.val.toNat p ⋆ region p a.val.toNat ⋆ R) m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call "Malloc" (as := [i64]) (a, ()) k) m :=
  wp_call_of_spec _ _ (hΓ _ _ _ _ ⟨R, hR, h0, h1⟩)

fc_budget 5200 in
/-- `wp_call_malloc` leaves `(Arg.var (3 * 8, ()).fst).val` in the child goals; `childGoal`
reduces `Arg.val` and tuple projections so the rest steps without a `whnf` timeout. -/
theorem cbt_raw_node_alloc_argval (Γ : Env)
    (hM : ∀ xs m Q X, MallocSpec xs m Q X → Γ "Malloc" [i64] [i64] xs m Q X)
    (X : XPost) (w1 w2 w3 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : (Allocator ⋆ R) m)
    (h0 : ∀ m', (AllocFailed 24 ⋆ R) m' → Q (0, ()) m')
    (h1 : ∀ p m', p ≠ 0 → (∃ bs : List UInt8, bs.length = 24 ∧
      (Allocator ⋆ Freeable 24 p ⋆ bytes p bs ⋆ R) m') → Q (p, ()) m') :
    Func.wp Γ cbt_raw_node_alloc_body (w1, w2, w3, ()) m Q X := by
  sym =>
  fsteps
  ftactic => refine wp_call_malloc hM _ _ _ R hm (fun m' hf => ?_) (fun p m' hp ha => ?_)
  all_goals fsteps
  · ftactic => apply h0
    framecalc
  · ftactic => refine h1 _ _ ‹_› ?_
    framecalc

/-! ## `cbt_raw_node_free` -/

-- budget raised 700 → 8300 (2026-11-28): the Free adapter was replaced by plain framecalc, which
-- frames `region nd ?n` from three cells via merge + region_close; 347k → 4.1M heartbeats (perf
-- follow-up: merge path cost)
fc_budget 4500 in
theorem cbt_raw_node_free_safe (Γ : Env)
    (hF : ∀ xs m Q X, FreeSpec xs m Q X → Γ "Free" [i64] [] xs m Q X)
    (X : XPost) (nd w1 w2 w3 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [])
    (hm : (Allocator ⋆ Freeable 24 nd ⋆ node nd w1 w2 w3 ⋆ R) m)
    (hQ : ∀ m', (Allocator ⋆ R) m' → Q () m') :
    Func.wp Γ cbt_raw_node_free_body (nd, ()) m Q X := by
  sym =>
  fsteps
  ftactic => c0_hcall hF; simp only [FreeSpec]
  framecalc
  all_goals fsteps
  all_goals framecalc

fc_budget 720 in
theorem cbt_raw_node_free_safe_bytes (Γ : Env)
    (hF : ∀ xs m Q X, FreeSpec xs m Q X → Γ "Free" [i64] [] xs m Q X)
    (X : XPost) (nd : BitVec 64) (bs : List UInt8) (hbs : bs.length = 24)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [])
    (hm : (Allocator ⋆ Freeable 24 nd ⋆ bytes nd bs ⋆ R) m)
    (hQ : ∀ m', (Allocator ⋆ R) m' → Q () m') :
    Func.wp Γ cbt_raw_node_free_body (nd, ()) m Q X := by
  sym =>
  fsteps
  ftactic => c0_hcall hF; simp only [FreeSpec]
  framecalc
  all_goals fsteps
  all_goals framecalc

/-! ## `cbt_raw_node_copy_new` -/

fc_budget 3400 in
theorem cbt_raw_node_copy_new_safe (Γ : Env)
    (hA : ∀ xs m Q X, NodeAllocSpec xs m Q X →
      Γ "cbt_raw_node_alloc" [i64, i64, i64] [i64] xs m Q X)
    (X : XPost) (src w1 w2 w3 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : (Allocator ⋆ node src w1 w2 w3 ⋆ R) m)
    (h0 : ∀ m', (AllocFailed 24 ⋆ node src w1 w2 w3 ⋆ R) m' → Q (0, ()) m')
    (h1 : ∀ p m', p ≠ 0 → (∃ a b c,
      (Allocator ⋆ Freeable 24 p ⋆ node p a b c ⋆ node src w1 w2 w3 ⋆ R) m') → Q (p, ()) m') :
    Func.wp Γ cbt_raw_node_copy_new_body (src, ()) m Q X := by
  sym =>
  fsteps
  ftactic => c0_hcall hA; simp only [NodeAllocSpec]
  framecalc
  all_goals ftactic => intros
  all_goals fsteps
  · ftactic => apply h0
    framecalc
  · ftactic => apply h1
    all_goals framecalc

/-! ## `cbt_raw_node_copy_replace` -/

fc_budget 14000 in
theorem cbt_raw_node_copy_replace_safe (Γ : Env) (X : XPost) (dst src w1 w2 w3 d1 d2 d3 : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (node src w1 w2 w3 ⋆ node dst d1 d2 d3 ⋆ R) m) :
    Func.wp Γ cbt_raw_node_copy_replace_body (dst, src, ()) m
      (fun _ m' => ∃ a b c, (node src w1 w2 w3 ⋆ node dst a b c ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

fc_budget 7100 in
theorem cbt_raw_node_copy_replace_safe_bytes (Γ : Env) (X : XPost) (dst src : BitVec 64)
    (d s : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hd : d.length = 24) (hs : s.length = 24)
    (hm : (bytes dst d ⋆ bytes src s ⋆ R) m) :
    Func.wp Γ cbt_raw_node_copy_replace_body (dst, src, ()) m
      (fun _ m' => ∃ d' : List UInt8, d'.length = d.length ∧ (bytes dst d' ⋆ bytes src s ⋆ R) m')
      X := by
  sym =>
  fsteps
  all_goals framecalc

/-! ## `cbt_init`, `cbt_alloc_leaf` -/

fc_budget 240 in
theorem cbt_init_safe (Γ : Env) (X : XPost) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : R m) (hQ : ∀ m', R m' → Q (0, ()) m') :
    Func.wp Γ cbt_init_body () m Q X := by
  sym =>
  fsteps
  all_goals framecalc

fc_budget 860 in
theorem cbt_alloc_leaf_safe (Γ : Env)
    (hA : ∀ xs m Q X, NodeAllocSpec xs m Q X →
      Γ "cbt_raw_node_alloc" [i64, i64, i64] [i64] xs m Q X)
    (X : XPost) (k v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : (Allocator ⋆ R) m)
    (h0 : ∀ m', (AllocFailed 24 ⋆ R) m' → Q (0, ()) m')
    (h1 : ∀ p m', p ≠ 0 → (∃ a b c, (Allocator ⋆ Freeable 24 p ⋆ node p a b c ⋆ R) m') →
      Q (p, ()) m') :
    Func.wp Γ cbt_alloc_leaf_body (k, v, ()) m Q X := by
  sym =>
  fsteps
  ftactic => c0_hcall hA; simp only [NodeAllocSpec]
  framecalc

/-! ## Wrappers over an abstract tree

`Cbt' a` stands for `∃ sk c, cbt' sk c a` (a non-empty tree at `a`, contents abstract) and
`Cbt a` for `∃ c, cbt c a` (possibly empty). Frame specs only, so the tree stays opaque. -/

opaque Cbt' : BitVec 64 → Mem 64 → Prop

def Cbt (a : BitVec 64) : Mem 64 → Prop := if a = 0 then emp else Cbt' a

@[framecalc] theorem Cbt_ne (a : BitVec 64) (h : a ≠ 0) : Cbt a = Cbt' a := by
  unfold Cbt; simp only [h, ↓reduceIte]

def LookupImplSpec : Spec [i64, i64, i64] [i64] := fun (tp, _, vo, ()) m Q _ =>
  ∃ (v : BitVec 64) (R : Mem 64 → Prop), (Cbt' tp ⋆ cell64 vo v ⋆ R) m ∧
    ∀ (r v' : BitVec 64) (m' : Mem 64), (Cbt' tp ⋆ cell64 vo v' ⋆ R) m' → Q (r, ()) m'

fc_budget 1800 in
theorem cbt_lookup_safe (Γ : Env)
    (hI : ∀ xs m Q X, LookupImplSpec xs m Q X → Γ "cbt_lookup_impl" [i64, i64, i64] [i64] xs m Q X)
    (X : XPost) (tp k vo v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Cbt tp ⋆ cell64 vo v ⋆ R) m) :
    Func.wp Γ cbt_lookup_body (tp, k, vo, ()) m
      (fun _ m' => ∃ v', (Cbt tp ⋆ cell64 vo v' ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc
  ftactic => c0_hcall hI; simp only [LookupImplSpec]
  framecalc
  ftactic => intros
  fsteps
  all_goals framecalc

def GetMinImplSpec : Spec [i64, i64, i64] [] := fun (tp, ko, vo, ()) m Q _ =>
  ∃ (k0 v0 : BitVec 64) (R : Mem 64 → Prop), (Cbt' tp ⋆ cell64 ko k0 ⋆ cell64 vo v0 ⋆ R) m ∧
    ∀ (k' v' : BitVec 64) (m' : Mem 64), (Cbt' tp ⋆ cell64 ko k' ⋆ cell64 vo v' ⋆ R) m' → Q () m'

fc_budget 2100 in
theorem cbt_get_min_safe (Γ : Env)
    (hI : ∀ xs m Q X, GetMinImplSpec xs m Q X → Γ "cbt_get_min_impl" [i64, i64, i64] [] xs m Q X)
    (X : XPost) (tp ko vo k0 v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Cbt tp ⋆ cell64 ko k0 ⋆ cell64 vo v0 ⋆ R) m) :
    Func.wp Γ cbt_get_min_body (tp, ko, vo, ()) m
      (fun _ m' => ∃ k' v', (Cbt tp ⋆ cell64 ko k' ⋆ cell64 vo v' ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc
  ftactic => c0_hcall hI; simp only [GetMinImplSpec]
  framecalc
  ftactic => intros
  fsteps
  all_goals framecalc

def NextGeSpec : Spec [i64, i64, i64, i64] [i64] := fun (tp, _, ko, vo, ()) m Q _ =>
  ∃ (k0 v0 : BitVec 64) (R : Mem 64 → Prop), (Cbt tp ⋆ cell64 ko k0 ⋆ cell64 vo v0 ⋆ R) m ∧
    ∀ (r k' v' : BitVec 64) (m' : Mem 64), (Cbt tp ⋆ cell64 ko k' ⋆ cell64 vo v' ⋆ R) m' →
      Q (r, ()) m'

fc_budget 2400 in
theorem cbt_next_gt_safe (Γ : Env)
    (hI : ∀ xs m Q X, NextGeSpec xs m Q X → Γ "cbt_next_ge" [i64, i64, i64, i64] [i64] xs m Q X)
    (X : XPost) (tp k ko vo k0 v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Cbt tp ⋆ cell64 ko k0 ⋆ cell64 vo v0 ⋆ R) m) :
    Func.wp Γ cbt_next_gt_body (tp, k, ko, vo, ()) m
      (fun _ m' => ∃ k' v', (Cbt tp ⋆ cell64 ko k' ⋆ cell64 vo v' ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc
  ftactic => c0_hcall hI; simp only [NextGeSpec]
  framecalc
  ftactic => intros
  fsteps
  all_goals framecalc

@[framecalc] theorem Cbt_zero (a : BitVec 64) (h : a = 0) : Cbt a = emp := by
  unfold Cbt; simp only [h, ↓reduceIte]

def AllocLeafSpec : Spec [i64, i64] [i64] := fun _ m Q _ =>
  ∃ R : Mem 64 → Prop, (Allocator ⋆ R) m ∧
    (∀ m', (AllocFailed 24 ⋆ R) m' → Q (0, ()) m') ∧
    (∀ p m', p ≠ 0 → (Allocator ⋆ Cbt' p ⋆ R) m' → Q (p, ()) m')

def UpdateOrBestSpec : Spec [i64, i64, i64] [i64] := fun (tp, _, _, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (Cbt' tp ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64), (Cbt' tp ⋆ R) m' → Q (r, ()) m'

def CriticalBitSpec : Spec [i64, i64] [i64] := fun _ m Q _ => ∀ r : BitVec 64, Q (r, ()) m

def InsertAtSpec : Spec [i64, i64, i64, i64] [i64] := fun (tp, _, _, _, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (Allocator ⋆ Cbt' tp ⋆ R) m ∧
    (∀ (F : Mem 64 → Prop) m', (AllocFailed 24 ⋆ Cbt' tp ⋆ R ⋆ F) m' → Q (0, ()) m') ∧
    (∀ m', (Allocator ⋆ Cbt' tp ⋆ R) m' → Q (tp, ()) m')

fc_budget 6600 in
theorem cbt_insert_safe (Γ : Env)
    (hL : ∀ xs m Q X, AllocLeafSpec xs m Q X → Γ "cbt_alloc_leaf" [i64, i64] [i64] xs m Q X)
    (hU : ∀ xs m Q X, UpdateOrBestSpec xs m Q X →
      Γ "cbt_update_or_best" [i64, i64, i64] [i64] xs m Q X)
    (hC : ∀ xs m Q X, CriticalBitSpec xs m Q X → Γ "critical_bit" [i64, i64] [i64] xs m Q X)
    (hI : ∀ xs m Q X, InsertAtSpec xs m Q X → Γ "cbt_insert_at" [i64, i64, i64, i64] [i64] xs m Q X)
    (X : XPost) (tp k v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hm : (Allocator ⋆ Cbt tp ⋆ R) m)
    (h0 : ∀ (F : Mem 64 → Prop) m', (AllocFailed 24 ⋆ Cbt tp ⋆ R ⋆ F) m' → Q (0, ()) m')
    (h1 : ∀ p m', p ≠ 0 → (Allocator ⋆ Cbt p ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ cbt_insert_body (tp, k, v, ()) m Q X := by
  sym =>
  fsteps
  -- tp = 0: tail call to cbt_alloc_leaf
  ftactic => c0_hcall hL; simp only [AllocLeafSpec]
  framecalc
  ftactic => intro m' hf
  fsteps
  ftactic => refine h0 emp _ ?_
  framecalc
  ftactic => intro p m' hp ha
  fsteps
  ftactic => refine h1 p _ hp ?_
  framecalc
  -- tp ≠ 0
  ftactic => c0_hcall hU; simp only [UpdateOrBestSpec]
  framecalc
  ftactic => intro bk m₁ hm₁
  fsteps
  · ftactic => refine h1 tp _ ?_ ?_
    all_goals framecalc
  ftactic => c0_hcall hC; simp only [CriticalBitSpec]
  ftactic => intro cb
  fsteps
  ftactic => c0_hcall hI; simp only [InsertAtSpec]
  framecalc
  ftactic => intro F m₂ hm₂
  fsteps
  ftactic => refine h0 F _ ?_
  framecalc
  ftactic => intro m₂ hm₂
  fsteps
  ftactic => refine h1 tp _ ?_ ?_
  all_goals framecalc

#eval Lean.collectAxioms ``malloc_node_post
#eval Lean.collectAxioms ``wp_call_malloc_node
#eval Lean.collectAxioms ``cbt_raw_node_alloc_safe
#eval Lean.collectAxioms ``cbt_raw_node_alloc_spec
#eval Lean.collectAxioms ``cbt_raw_node_alloc_safe_bytes
#eval Lean.collectAxioms ``wp_call_malloc
#eval Lean.collectAxioms ``cbt_raw_node_alloc_argval
#eval Lean.collectAxioms ``cbt_raw_node_free_safe
#eval Lean.collectAxioms ``cbt_raw_node_free_safe_bytes
#eval Lean.collectAxioms ``cbt_raw_node_copy_new_safe
#eval Lean.collectAxioms ``cbt_raw_node_copy_replace_safe
#eval Lean.collectAxioms ``cbt_raw_node_copy_replace_safe_bytes
#eval Lean.collectAxioms ``cbt_init_safe
#eval Lean.collectAxioms ``cbt_alloc_leaf_safe
#eval Lean.collectAxioms ``cbt_lookup_safe
#eval Lean.collectAxioms ``cbt_get_min_safe
#eval Lean.collectAxioms ``cbt_next_gt_safe
#eval Lean.collectAxioms ``cbt_insert_safe

end FCB2CritbitTest
