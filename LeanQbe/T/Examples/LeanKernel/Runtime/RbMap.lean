/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Growable.Src.Header
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

/-!
# Persistent Functional Red-Black Map (`Examples/LeanKernel/Runtime/RbMap`)

Lean 4's persistent functional red-black map `rb_map` (backing `Environment` `ConstMap` and
`LocalCtx`) built directly on top of `LkCtor` objects in `LkRuntime` (`0` externs, `0` exits,
`0` stackalloc, acyclic, `<= 6` args, UBSan-clean C99):
- Empty tree is the tagged scalar `LK_RB_EMPTY = 1ULL` (`lk_box(0)`).
- Every node is a genuine `LkCtor` allocated via `lk_alloc_ctor(rt, color, 3u, 8u)` with tag
  `LK_RB_BLACK = 0u` or `LK_RB_RED = 1u`, object fields `m_objs[0..2] = (left, right, val)`,
  and `u64 key` at scalar byte offset `24u`.
- Because `left`, `right`, and `val` live in `LkCtor` object slots, `lk_dec(rt, root)`
  automatically reclaims the entire persistent DAG and all heap values via `del_stack`.
- Exact 4-case Okasaki functional balance (`LL`, `LR`, `RL`, `RR`), iterative path-copying
  persistent `lk_rb_insert`, FBIP in-place path-reusing `lk_rb_insert_owned` (`lk_is_exclusive`),
  persistent `lk_rb_erase` (full 4-case CLRS/Okasaki functional delete fixup), FBIP
  `lk_rb_make_black`, and iterative `lk_rb_check_inv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.RbMap

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

public section

c0_header! "lk_rb_map.h" "
#ifndef LK_RB_MAP_H
#define LK_RB_MAP_H

#define LK_RB_EMPTY     1ULL
#define LK_RB_BLACK     0u
#define LK_RB_RED       1u
#define LK_RB_KEY_OFF   24u
#define LK_RB_MAX_DEPTH 64ULL

#endif
"

lk_c0! lkRbCore "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_rb_map.h\"

extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_exclusive(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set_tag(u64 o, u32 new_tag);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);

u64 lk_rb_empty(void) {
  return LK_RB_EMPTY;
}

u32 lk_rb_is_empty(u64 t) {
  return (t == LK_RB_EMPTY || (t & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
}

u32 lk_rb_is_red(u64 t) {
  if ((t & LK_SCALAR_MASK) != 0ULL || t == 0ULL) {
    return 0u;
  }
  return (lk_obj_tag(t) == LK_RB_RED) ? 1u : 0u;
}

u64 lk_rb_mk_node(LkRuntime *rt, u32 color, u64 left, u64 right, u64 key, u64 val) {
  u64 n = lk_alloc_ctor(rt, color, 3u, 8u);
  if (n == 0ULL) {
    (void)lk_dec(rt, left);
    (void)lk_dec(rt, right);
    (void)lk_dec(rt, val);
    return 0ULL;
  }
  lk_ctor_set(n, 0u, left);
  lk_ctor_set(n, 1u, right);
  lk_ctor_set(n, 2u, val);
  lk_ctor_set_uint64(n, LK_RB_KEY_OFF, key);
  return n;
}

u32 lk_rb_find(u64 t, u64 key, u64 *out_val) {
  u64 cur = t;
  while (cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    if (key == ck) {
      if ((u64)out_val != 0ULL) {
        *out_val = lk_ctor_get(cur, 2u);
      }
      return 1u;
    }
    if (key < ck) {
      cur = lk_ctor_get(cur, 0u);
    } else {
      cur = lk_ctor_get(cur, 1u);
    }
  }
  return 0u;
}

u32 lk_rb_contains(u64 t, u64 key) {
  u64 cur = t;
  while (cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    if (key == ck) {
      return 1u;
    }
    if (key < ck) {
      cur = lk_ctor_get(cur, 0u);
    } else {
      cur = lk_ctor_get(cur, 1u);
    }
  }
  return 0u;
}

u64 lk_rb_find_or(u64 t, u64 key, u64 dflt) {
  u64 cur = t;
  while (cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    if (key == ck) {
      return lk_ctor_get(cur, 2u);
    }
    if (key < ck) {
      cur = lk_ctor_get(cur, 0u);
    } else {
      cur = lk_ctor_get(cur, 1u);
    }
  }
  return dflt;
}

u64 lk_rb_make_black(LkRuntime *rt, u64 t) {
  if (t == 0ULL || (t & LK_SCALAR_MASK) != 0ULL) {
    return t;
  }
  if (lk_obj_tag(t) == LK_RB_BLACK) {
    return t;
  }
  if (lk_is_exclusive(t) != 0u) {
    lk_ctor_set_tag(t, LK_RB_BLACK);
    return t;
  }
  u64 l = lk_ctor_get(t, 0u);
  u64 r = lk_ctor_get(t, 1u);
  u64 v = lk_ctor_get(t, 2u);
  u64 k = lk_ctor_get_uint64(t, LK_RB_KEY_OFF);
  lk_inc(l);
  lk_inc(r);
  lk_inc(v);
  u64 n = lk_rb_mk_node(rt, LK_RB_BLACK, l, r, k, v);
  (void)lk_dec(rt, t);
  return n;
}

u64 lk_rb_balance(LkRuntime *rt, u32 color, u64 l, u64 r, u64 k, u64 v) {
  if (color == LK_RB_BLACK) {
    if (lk_rb_is_red(l) != 0u) {
      u64 ll = lk_ctor_get(l, 0u);
      if (lk_rb_is_red(ll) != 0u) {
        u64 a = lk_ctor_get(ll, 0u);
        u64 b = lk_ctor_get(ll, 1u);
        u64 xv = lk_ctor_get(ll, 2u);
        u64 x = lk_ctor_get_uint64(ll, LK_RB_KEY_OFF);
        u64 c = lk_ctor_get(l, 1u);
        u64 yv = lk_ctor_get(l, 2u);
        u64 y = lk_ctor_get_uint64(l, LK_RB_KEY_OFF);
        lk_inc(a);
        lk_inc(b);
        lk_inc(xv);
        lk_inc(c);
        lk_inc(yv);
        (void)lk_dec(rt, l);
        u64 lb = lk_rb_mk_node(rt, LK_RB_BLACK, a, b, x, xv);
        if (lb == 0ULL) {
          (void)lk_dec(rt, c);
          (void)lk_dec(rt, yv);
          (void)lk_dec(rt, r);
          (void)lk_dec(rt, v);
          return 0ULL;
        }
        u64 rb = lk_rb_mk_node(rt, LK_RB_BLACK, c, r, k, v);
        if (rb == 0ULL) {
          (void)lk_dec(rt, lb);
          (void)lk_dec(rt, yv);
          return 0ULL;
        }
        return lk_rb_mk_node(rt, LK_RB_RED, lb, rb, y, yv);
      }
      u64 lr = lk_ctor_get(l, 1u);
      if (lk_rb_is_red(lr) != 0u) {
        u64 a = lk_ctor_get(l, 0u);
        u64 xv = lk_ctor_get(l, 2u);
        u64 x = lk_ctor_get_uint64(l, LK_RB_KEY_OFF);
        u64 b = lk_ctor_get(lr, 0u);
        u64 c = lk_ctor_get(lr, 1u);
        u64 yv = lk_ctor_get(lr, 2u);
        u64 y = lk_ctor_get_uint64(lr, LK_RB_KEY_OFF);
        lk_inc(a);
        lk_inc(xv);
        lk_inc(b);
        lk_inc(c);
        lk_inc(yv);
        (void)lk_dec(rt, l);
        u64 lb = lk_rb_mk_node(rt, LK_RB_BLACK, a, b, x, xv);
        if (lb == 0ULL) {
          (void)lk_dec(rt, c);
          (void)lk_dec(rt, yv);
          (void)lk_dec(rt, r);
          (void)lk_dec(rt, v);
          return 0ULL;
        }
        u64 rb = lk_rb_mk_node(rt, LK_RB_BLACK, c, r, k, v);
        if (rb == 0ULL) {
          (void)lk_dec(rt, lb);
          (void)lk_dec(rt, yv);
          return 0ULL;
        }
        return lk_rb_mk_node(rt, LK_RB_RED, lb, rb, y, yv);
      }
    }
    if (lk_rb_is_red(r) != 0u) {
      u64 rl = lk_ctor_get(r, 0u);
      if (lk_rb_is_red(rl) != 0u) {
        u64 b = lk_ctor_get(rl, 0u);
        u64 c = lk_ctor_get(rl, 1u);
        u64 yv = lk_ctor_get(rl, 2u);
        u64 y = lk_ctor_get_uint64(rl, LK_RB_KEY_OFF);
        u64 d = lk_ctor_get(r, 1u);
        u64 zv = lk_ctor_get(r, 2u);
        u64 z = lk_ctor_get_uint64(r, LK_RB_KEY_OFF);
        lk_inc(b);
        lk_inc(c);
        lk_inc(yv);
        lk_inc(d);
        lk_inc(zv);
        (void)lk_dec(rt, r);
        u64 lb = lk_rb_mk_node(rt, LK_RB_BLACK, l, b, k, v);
        if (lb == 0ULL) {
          (void)lk_dec(rt, c);
          (void)lk_dec(rt, d);
          (void)lk_dec(rt, yv);
          (void)lk_dec(rt, zv);
          return 0ULL;
        }
        u64 rb = lk_rb_mk_node(rt, LK_RB_BLACK, c, d, z, zv);
        if (rb == 0ULL) {
          (void)lk_dec(rt, lb);
          (void)lk_dec(rt, yv);
          return 0ULL;
        }
        return lk_rb_mk_node(rt, LK_RB_RED, lb, rb, y, yv);
      }
      u64 rr = lk_ctor_get(r, 1u);
      if (lk_rb_is_red(rr) != 0u) {
        u64 b = lk_ctor_get(r, 0u);
        u64 yv = lk_ctor_get(r, 2u);
        u64 y = lk_ctor_get_uint64(r, LK_RB_KEY_OFF);
        u64 c = lk_ctor_get(rr, 0u);
        u64 d = lk_ctor_get(rr, 1u);
        u64 zv = lk_ctor_get(rr, 2u);
        u64 z = lk_ctor_get_uint64(rr, LK_RB_KEY_OFF);
        lk_inc(b);
        lk_inc(yv);
        lk_inc(c);
        lk_inc(d);
        lk_inc(zv);
        (void)lk_dec(rt, r);
        u64 lb = lk_rb_mk_node(rt, LK_RB_BLACK, l, b, k, v);
        if (lb == 0ULL) {
          (void)lk_dec(rt, c);
          (void)lk_dec(rt, d);
          (void)lk_dec(rt, yv);
          (void)lk_dec(rt, zv);
          return 0ULL;
        }
        u64 rb = lk_rb_mk_node(rt, LK_RB_BLACK, c, d, z, zv);
        if (rb == 0ULL) {
          (void)lk_dec(rt, lb);
          (void)lk_dec(rt, yv);
          return 0ULL;
        }
        return lk_rb_mk_node(rt, LK_RB_RED, lb, rb, y, yv);
      }
    }
  }
  return lk_rb_mk_node(rt, color, l, r, k, v);
}
"

lk_c0! lkRbInsert "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_rb_map.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern u32 lk_rb_is_red(u64 t);
extern u64 lk_rb_mk_node(LkRuntime *rt, u32 color, u64 left, u64 right, u64 key, u64 val);
extern u64 lk_rb_make_black(LkRuntime *rt, u64 t);
extern u64 lk_rb_balance(LkRuntime *rt, u32 color, u64 l, u64 r, u64 k, u64 v);

u64 lk_rb_insert(LkRuntime *rt, u64 root, u64 key, u64 val) {
  if (root == LK_RB_EMPTY || (root & LK_SCALAR_MASK) != 0ULL) {
    lk_inc(val);
    return lk_rb_mk_node(rt, LK_RB_BLACK, LK_RB_EMPTY, LK_RB_EMPTY, key, val);
  }
  if (root == 0ULL) {
    return 0ULL;
  }
  u64 raw_stk = c0_mheap_malloc(&rt->mh, LK_RB_MAX_DEPTH * 16ULL);
  if (raw_stk == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw_stk;
  u64 depth = 0ULL;
  u64 cur = root;
  u32 found = 0u;
  while (found == 0u && cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    if (key == ck) {
      found = 1u;
    } else {
      if (depth >= LK_RB_MAX_DEPTH) {
        c0_mheap_free(&rt->mh, raw_stk);
        return 0ULL;
      }
      stk[depth << 1ULL] = cur;
      if (key < ck) {
        stk[(depth << 1ULL) + 1ULL] = 0ULL;
        cur = lk_ctor_get(cur, 0u);
      } else {
        stk[(depth << 1ULL) + 1ULL] = 1ULL;
        cur = lk_ctor_get(cur, 1u);
      }
      depth = depth + 1ULL;
    }
  }
  if (found != 0u) {
    u32 ccol = lk_obj_tag(cur);
    u64 cl = lk_ctor_get(cur, 0u);
    u64 cr = lk_ctor_get(cur, 1u);
    lk_inc(cl);
    lk_inc(cr);
    lk_inc(val);
    u64 acc = lk_rb_mk_node(rt, ccol, cl, cr, key, val);
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, raw_stk);
      return 0ULL;
    }
    while (depth > 0ULL) {
      depth = depth - 1ULL;
      u64 p = stk[depth << 1ULL];
      u64 dir = stk[(depth << 1ULL) + 1ULL];
      u32 pcol = lk_obj_tag(p);
      u64 pk = lk_ctor_get_uint64(p, LK_RB_KEY_OFF);
      u64 pv = lk_ctor_get(p, 2u);
      lk_inc(pv);
      if (dir == 0ULL) {
        u64 sib = lk_ctor_get(p, 1u);
        lk_inc(sib);
        acc = lk_rb_mk_node(rt, pcol, acc, sib, pk, pv);
      } else {
        u64 sib = lk_ctor_get(p, 0u);
        lk_inc(sib);
        acc = lk_rb_mk_node(rt, pcol, sib, acc, pk, pv);
      }
      if (acc == 0ULL) {
        c0_mheap_free(&rt->mh, raw_stk);
        return 0ULL;
      }
    }
    c0_mheap_free(&rt->mh, raw_stk);
    return lk_rb_make_black(rt, acc);
  }
  lk_inc(val);
  u64 acc = lk_rb_mk_node(rt, LK_RB_RED, LK_RB_EMPTY, LK_RB_EMPTY, key, val);
  if (acc == 0ULL) {
    c0_mheap_free(&rt->mh, raw_stk);
    return 0ULL;
  }
  while (depth > 0ULL) {
    depth = depth - 1ULL;
    u64 p = stk[depth << 1ULL];
    u64 dir = stk[(depth << 1ULL) + 1ULL];
    u32 pcol = lk_obj_tag(p);
    u64 pk = lk_ctor_get_uint64(p, LK_RB_KEY_OFF);
    u64 pv = lk_ctor_get(p, 2u);
    lk_inc(pv);
    if (dir == 0ULL) {
      u64 sib = lk_ctor_get(p, 1u);
      lk_inc(sib);
      acc = lk_rb_balance(rt, pcol, acc, sib, pk, pv);
    } else {
      u64 sib = lk_ctor_get(p, 0u);
      lk_inc(sib);
      acc = lk_rb_balance(rt, pcol, sib, acc, pk, pv);
    }
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, raw_stk);
      return 0ULL;
    }
  }
  c0_mheap_free(&rt->mh, raw_stk);
  return lk_rb_make_black(rt, acc);
}

u32 lk_rb_check_inv(LkRuntime *rt, u64 root) {
  if (root == LK_RB_EMPTY) {
    return 1u;
  }
  if (root == 0ULL || (root & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_obj_tag(root) != LK_RB_BLACK) {
    return 0u;
  }
  u64 cap = LK_RB_MAX_DEPTH * 2ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 40ULL);
  if (raw == 0ULL) {
    return 0u;
  }
  u64 *stk = (u64 *)raw;
  stk[0ULL] = root;
  stk[1ULL] = 0ULL;
  stk[2ULL] = 0ULL;
  stk[3ULL] = 0ULL;
  stk[4ULL] = 0ULL;
  u64 top = 1ULL;
  u32 has_bh = 0u;
  u64 expected_bh = 0ULL;
  u32 ok = 1u;
  while (ok != 0u && top > 0ULL) {
    top = top - 1ULL;
    u64 base = top * 5ULL;
    u64 cur = stk[base];
    u64 lo = stk[base + 1ULL];
    u64 hi = stk[base + 2ULL];
    u64 fl = stk[base + 3ULL];
    u64 bd = stk[base + 4ULL];
    if (cur == LK_RB_EMPTY) {
      if (has_bh == 0u) {
        has_bh = 1u;
        expected_bh = bd;
      } else if (bd != expected_bh) {
        ok = 0u;
      }
    } else if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL) {
      ok = 0u;
    } else {
      u32 tag = lk_obj_tag(cur);
      if (tag != LK_RB_BLACK && tag != LK_RB_RED) {
        ok = 0u;
      } else {
        u64 k = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
        if (((fl & 1ULL) != 0ULL && k <= lo) ||
            ((fl & 2ULL) != 0ULL && k >= hi)) {
          ok = 0u;
        } else {
          u64 lc = lk_ctor_get(cur, 0u);
          u64 rc = lk_ctor_get(cur, 1u);
          if (tag == LK_RB_RED &&
              (lk_rb_is_red(lc) != 0u || lk_rb_is_red(rc) != 0u)) {
            ok = 0u;
          } else if (top + 2ULL > cap) {
            ok = 0u;
          } else {
            u64 next_bd = (tag == LK_RB_BLACK) ? (bd + 1ULL) : bd;
            u64 rbase = top * 5ULL;
            stk[rbase] = rc;
            stk[rbase + 1ULL] = k;
            stk[rbase + 2ULL] = hi;
            stk[rbase + 3ULL] = fl | 1ULL;
            stk[rbase + 4ULL] = next_bd;
            top = top + 1ULL;
            u64 lbase = top * 5ULL;
            stk[lbase] = lc;
            stk[lbase + 1ULL] = lo;
            stk[lbase + 2ULL] = k;
            stk[lbase + 3ULL] = fl | 2ULL;
            stk[lbase + 4ULL] = next_bd;
            top = top + 1ULL;
          }
        }
      }
    }
  }
  c0_mheap_free(&rt->mh, raw);
  return ok;
}
"

lk_c0! lkRbMut "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_rb_map.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_exclusive(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern u32 lk_rb_is_red(u64 t);
extern u64 lk_rb_mk_node(LkRuntime *rt, u32 color, u64 left, u64 right, u64 key, u64 val);
extern u64 lk_rb_make_black(LkRuntime *rt, u64 t);
extern u64 lk_rb_balance(LkRuntime *rt, u32 color, u64 l, u64 r, u64 k, u64 v);

u32 lk_rb_has_red_red(u64 t) {
  if (lk_rb_is_red(t) == 0u) {
    return 0u;
  }
  if (lk_rb_is_red(lk_ctor_get(t, 0u)) != 0u) {
    return 1u;
  }
  return lk_rb_is_red(lk_ctor_get(t, 1u));
}

/* FBIP owned-root insert: mutates strictly-exclusive (`lk_is_exclusive`) spine nodes in place
   with 0 allocations on key update and 0 ancestor allocations on non-rotating inserts; falls back
   to path-copying on shared suffixes and releases `root` cleanly on OOM. Borrows `val`. */
u64 lk_rb_insert_owned(LkRuntime *rt, u64 root, u64 key, u64 val) {
  if (root == LK_RB_EMPTY || (root & LK_SCALAR_MASK) != 0ULL) {
    lk_inc(val);
    return lk_rb_mk_node(rt, LK_RB_BLACK, LK_RB_EMPTY, LK_RB_EMPTY, key, val);
  }
  if (root == 0ULL) {
    return 0ULL;
  }
  u64 raw_stk = c0_mheap_malloc(&rt->mh, LK_RB_MAX_DEPTH * 16ULL);
  if (raw_stk == 0ULL) {
    (void)lk_dec(rt, root);
    return 0ULL;
  }
  u64 *stk = (u64 *)raw_stk;
  u64 depth = 0ULL;
  u64 cur = root;
  u32 found = 0u;
  u32 all_excl = 1u;
  u64 excl_depth = 0ULL;
  while (found == 0u && cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    if (key == ck) {
      found = 1u;
    } else {
      if (depth >= LK_RB_MAX_DEPTH) {
        c0_mheap_free(&rt->mh, raw_stk);
        (void)lk_dec(rt, root);
        return 0ULL;
      }
      if (all_excl != 0u) {
        if (lk_is_exclusive(cur) != 0u) {
          excl_depth = depth + 1ULL;
        } else {
          all_excl = 0u;
        }
      }
      stk[depth << 1ULL] = cur;
      if (key < ck) {
        stk[(depth << 1ULL) + 1ULL] = 0ULL;
        cur = lk_ctor_get(cur, 0u);
      } else {
        stk[(depth << 1ULL) + 1ULL] = 1ULL;
        cur = lk_ctor_get(cur, 1u);
      }
      depth = depth + 1ULL;
    }
  }
  if (found != 0u) {
    if (all_excl != 0u && lk_is_exclusive(cur) != 0u) {
      u64 old_v = lk_ctor_get(cur, 2u);
      lk_inc(val);
      lk_ctor_set(cur, 2u, val);
      (void)lk_dec(rt, old_v);
      c0_mheap_free(&rt->mh, raw_stk);
      return lk_rb_make_black(rt, root);
    }
    u32 ccol = lk_obj_tag(cur);
    u64 cl = lk_ctor_get(cur, 0u);
    u64 cr = lk_ctor_get(cur, 1u);
    lk_inc(cl);
    lk_inc(cr);
    lk_inc(val);
    u64 acc = lk_rb_mk_node(rt, ccol, cl, cr, key, val);
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, raw_stk);
      (void)lk_dec(rt, root);
      return 0ULL;
    }
    while (depth > excl_depth) {
      depth = depth - 1ULL;
      u64 p = stk[depth << 1ULL];
      u64 dir = stk[(depth << 1ULL) + 1ULL];
      u32 pcol = lk_obj_tag(p);
      u64 pk = lk_ctor_get_uint64(p, LK_RB_KEY_OFF);
      u64 pv = lk_ctor_get(p, 2u);
      lk_inc(pv);
      if (dir == 0ULL) {
        u64 sib = lk_ctor_get(p, 1u);
        lk_inc(sib);
        acc = lk_rb_mk_node(rt, pcol, acc, sib, pk, pv);
      } else {
        u64 sib = lk_ctor_get(p, 0u);
        lk_inc(sib);
        acc = lk_rb_mk_node(rt, pcol, sib, acc, pk, pv);
      }
      if (acc == 0ULL) {
        c0_mheap_free(&rt->mh, raw_stk);
        (void)lk_dec(rt, root);
        return 0ULL;
      }
    }
    if (excl_depth > 0ULL) {
      u64 ep = stk[(excl_depth - 1ULL) << 1ULL];
      u32 edir = (u32)stk[((excl_depth - 1ULL) << 1ULL) + 1ULL];
      u64 old_c = lk_ctor_get(ep, edir);
      lk_ctor_set(ep, edir, acc);
      (void)lk_dec(rt, old_c);
      c0_mheap_free(&rt->mh, raw_stk);
      return lk_rb_make_black(rt, root);
    }
    (void)lk_dec(rt, root);
    c0_mheap_free(&rt->mh, raw_stk);
    return lk_rb_make_black(rt, acc);
  }
  lk_inc(val);
  u64 acc = lk_rb_mk_node(rt, LK_RB_RED, LK_RB_EMPTY, LK_RB_EMPTY, key, val);
  if (acc == 0ULL) {
    c0_mheap_free(&rt->mh, raw_stk);
    (void)lk_dec(rt, root);
    return 0ULL;
  }
  u32 consumed = (depth == excl_depth) ? 1u : 0u;
  while (depth > 0ULL) {
    depth = depth - 1ULL;
    u64 p = stk[depth << 1ULL];
    u64 dir = stk[(depth << 1ULL) + 1ULL];
    u32 pcol = lk_obj_tag(p);
    u64 pk = lk_ctor_get_uint64(p, LK_RB_KEY_OFF);
    if (depth >= excl_depth) {
      u64 pv = lk_ctor_get(p, 2u);
      lk_inc(pv);
      if (dir == 0ULL) {
        u64 sib = lk_ctor_get(p, 1u);
        lk_inc(sib);
        acc = lk_rb_balance(rt, pcol, acc, sib, pk, pv);
      } else {
        u64 sib = lk_ctor_get(p, 0u);
        lk_inc(sib);
        acc = lk_rb_balance(rt, pcol, sib, acc, pk, pv);
      }
      if (acc == 0ULL) {
        c0_mheap_free(&rt->mh, raw_stk);
        (void)lk_dec(rt, root);
        return 0ULL;
      }
      consumed = 0u;
    } else {
      u32 udir = (u32)dir;
      u64 old_c = lk_ctor_get(p, udir);
      u64 sib = lk_ctor_get(p, 1u - udir);
      u64 nl = (dir == 0ULL) ? acc : sib;
      u64 nr = (dir == 0ULL) ? sib : acc;
      u32 need_bal = 0u;
      if (pcol == LK_RB_BLACK) {
        if (lk_rb_has_red_red(nl) != 0u || lk_rb_has_red_red(nr) != 0u) {
          need_bal = 1u;
        }
      }
      if (need_bal == 0u) {
        lk_ctor_set(p, udir, acc);
        if (consumed == 0u) {
          (void)lk_dec(rt, old_c);
        }
        acc = p;
        consumed = 1u;
      } else {
        u64 pv = lk_ctor_get(p, 2u);
        lk_ctor_set(p, 0u, 1ULL);
        lk_ctor_set(p, 1u, 1ULL);
        lk_ctor_set(p, 2u, 1ULL);
        (void)lk_dec(rt, p);
        if (consumed == 0u) {
          (void)lk_dec(rt, old_c);
        }
        acc = lk_rb_balance(rt, pcol, nl, nr, pk, pv);
        if (acc == 0ULL) {
          if (depth > 0ULL) {
            u64 pp = stk[(depth - 1ULL) << 1ULL];
            u32 pdir = (u32)stk[((depth - 1ULL) << 1ULL) + 1ULL];
            lk_ctor_set(pp, pdir, 1ULL);
            (void)lk_dec(rt, root);
          }
          c0_mheap_free(&rt->mh, raw_stk);
          return 0ULL;
        }
        consumed = 1u;
      }
    }
  }
  if (consumed == 0u) {
    (void)lk_dec(rt, root);
  }
  c0_mheap_free(&rt->mh, raw_stk);
  return lk_rb_make_black(rt, acc);
}

/* Delete fixup helper: left child `acc` has 1-black deficit and `sib` is BLACK (consumes owned
   `acc`, `sib`, `pv`, freeing all on OOM). */
u64 lk_rb_del_bal_left_blk(LkRuntime *rt, u32 pcol, u64 acc, u64 sib, u64 pk, u64 pv) {
  u64 sl = lk_ctor_get(sib, 0u);
  u64 sr = lk_ctor_get(sib, 1u);
  u64 sv = lk_ctor_get(sib, 2u);
  u64 sk = lk_ctor_get_uint64(sib, LK_RB_KEY_OFF);
  if (lk_rb_is_red(sr) != 0u) {
    u64 srl = lk_ctor_get(sr, 0u);
    u64 srr = lk_ctor_get(sr, 1u);
    u64 srv = lk_ctor_get(sr, 2u);
    u64 srk = lk_ctor_get_uint64(sr, LK_RB_KEY_OFF);
    lk_inc(sl);
    lk_inc(sv);
    lk_inc(srl);
    lk_inc(srr);
    lk_inc(srv);
    (void)lk_dec(rt, sib);
    u64 nl = lk_rb_mk_node(rt, LK_RB_BLACK, acc, sl, pk, pv);
    if (nl == 0ULL) {
      (void)lk_dec(rt, sv);
      (void)lk_dec(rt, srl);
      (void)lk_dec(rt, srr);
      (void)lk_dec(rt, srv);
      return 0ULL;
    }
    u64 nr = lk_rb_mk_node(rt, LK_RB_BLACK, srl, srr, srk, srv);
    if (nr == 0ULL) {
      (void)lk_dec(rt, nl);
      (void)lk_dec(rt, sv);
      return 0ULL;
    }
    return lk_rb_mk_node(rt, pcol, nl, nr, sk, sv);
  }
  if (lk_rb_is_red(sl) != 0u) {
    u64 sll = lk_ctor_get(sl, 0u);
    u64 slr = lk_ctor_get(sl, 1u);
    u64 slv = lk_ctor_get(sl, 2u);
    u64 slk = lk_ctor_get_uint64(sl, LK_RB_KEY_OFF);
    lk_inc(sll);
    lk_inc(slr);
    lk_inc(slv);
    lk_inc(sr);
    lk_inc(sv);
    (void)lk_dec(rt, sib);
    u64 nl = lk_rb_mk_node(rt, LK_RB_BLACK, acc, sll, pk, pv);
    if (nl == 0ULL) {
      (void)lk_dec(rt, slr);
      (void)lk_dec(rt, slv);
      (void)lk_dec(rt, sr);
      (void)lk_dec(rt, sv);
      return 0ULL;
    }
    u64 nr = lk_rb_mk_node(rt, LK_RB_BLACK, slr, sr, sk, sv);
    if (nr == 0ULL) {
      (void)lk_dec(rt, nl);
      (void)lk_dec(rt, slv);
      return 0ULL;
    }
    return lk_rb_mk_node(rt, pcol, nl, nr, slk, slv);
  }
  lk_inc(sl);
  lk_inc(sr);
  lk_inc(sv);
  (void)lk_dec(rt, sib);
  u64 sib_r = lk_rb_mk_node(rt, LK_RB_RED, sl, sr, sk, sv);
  if (sib_r == 0ULL) {
    (void)lk_dec(rt, acc);
    (void)lk_dec(rt, pv);
    return 0ULL;
  }
  return lk_rb_mk_node(rt, LK_RB_BLACK, acc, sib_r, pk, pv);
}

u64 lk_rb_del_bal_left(LkRuntime *rt, u32 pcol, u64 acc, u64 sib, u64 pk, u64 pv) {
  if (lk_rb_is_red(sib) != 0u) {
    u64 sl = lk_ctor_get(sib, 0u);
    u64 sr = lk_ctor_get(sib, 1u);
    u64 sv = lk_ctor_get(sib, 2u);
    u64 sk = lk_ctor_get_uint64(sib, LK_RB_KEY_OFF);
    lk_inc(sl);
    lk_inc(sr);
    lk_inc(sv);
    (void)lk_dec(rt, sib);
    u64 nl = lk_rb_del_bal_left_blk(rt, LK_RB_RED, acc, sl, pk, pv);
    if (nl == 0ULL) {
      (void)lk_dec(rt, sr);
      (void)lk_dec(rt, sv);
      return 0ULL;
    }
    return lk_rb_mk_node(rt, LK_RB_BLACK, nl, sr, sk, sv);
  }
  return lk_rb_del_bal_left_blk(rt, pcol, acc, sib, pk, pv);
}

/* Mirror delete fixup helper: right child `acc` has 1-black deficit and `sib` is BLACK. */
u64 lk_rb_del_bal_right_blk(LkRuntime *rt, u32 pcol, u64 sib, u64 acc, u64 pk, u64 pv) {
  u64 sl = lk_ctor_get(sib, 0u);
  u64 sr = lk_ctor_get(sib, 1u);
  u64 sv = lk_ctor_get(sib, 2u);
  u64 sk = lk_ctor_get_uint64(sib, LK_RB_KEY_OFF);
  if (lk_rb_is_red(sl) != 0u) {
    u64 sll = lk_ctor_get(sl, 0u);
    u64 slr = lk_ctor_get(sl, 1u);
    u64 slv = lk_ctor_get(sl, 2u);
    u64 slk = lk_ctor_get_uint64(sl, LK_RB_KEY_OFF);
    lk_inc(sll);
    lk_inc(slr);
    lk_inc(slv);
    lk_inc(sr);
    lk_inc(sv);
    (void)lk_dec(rt, sib);
    u64 nl = lk_rb_mk_node(rt, LK_RB_BLACK, sll, slr, slk, slv);
    if (nl == 0ULL) {
      (void)lk_dec(rt, sr);
      (void)lk_dec(rt, sv);
      (void)lk_dec(rt, acc);
      (void)lk_dec(rt, pv);
      return 0ULL;
    }
    u64 nr = lk_rb_mk_node(rt, LK_RB_BLACK, sr, acc, pk, pv);
    if (nr == 0ULL) {
      (void)lk_dec(rt, nl);
      (void)lk_dec(rt, sv);
      return 0ULL;
    }
    return lk_rb_mk_node(rt, pcol, nl, nr, sk, sv);
  }
  if (lk_rb_is_red(sr) != 0u) {
    u64 srl = lk_ctor_get(sr, 0u);
    u64 srr = lk_ctor_get(sr, 1u);
    u64 srv = lk_ctor_get(sr, 2u);
    u64 srk = lk_ctor_get_uint64(sr, LK_RB_KEY_OFF);
    lk_inc(sl);
    lk_inc(sv);
    lk_inc(srl);
    lk_inc(srr);
    lk_inc(srv);
    (void)lk_dec(rt, sib);
    u64 nl = lk_rb_mk_node(rt, LK_RB_BLACK, sl, srl, sk, sv);
    if (nl == 0ULL) {
      (void)lk_dec(rt, srr);
      (void)lk_dec(rt, srv);
      (void)lk_dec(rt, acc);
      (void)lk_dec(rt, pv);
      return 0ULL;
    }
    u64 nr = lk_rb_mk_node(rt, LK_RB_BLACK, srr, acc, pk, pv);
    if (nr == 0ULL) {
      (void)lk_dec(rt, nl);
      (void)lk_dec(rt, srv);
      return 0ULL;
    }
    return lk_rb_mk_node(rt, pcol, nl, nr, srk, srv);
  }
  lk_inc(sl);
  lk_inc(sr);
  lk_inc(sv);
  (void)lk_dec(rt, sib);
  u64 sib_r = lk_rb_mk_node(rt, LK_RB_RED, sl, sr, sk, sv);
  if (sib_r == 0ULL) {
    (void)lk_dec(rt, acc);
    (void)lk_dec(rt, pv);
    return 0ULL;
  }
  return lk_rb_mk_node(rt, LK_RB_BLACK, sib_r, acc, pk, pv);
}

u64 lk_rb_del_bal_right(LkRuntime *rt, u32 pcol, u64 sib, u64 acc, u64 pk, u64 pv) {
  if (lk_rb_is_red(sib) != 0u) {
    u64 sl = lk_ctor_get(sib, 0u);
    u64 sr = lk_ctor_get(sib, 1u);
    u64 sv = lk_ctor_get(sib, 2u);
    u64 sk = lk_ctor_get_uint64(sib, LK_RB_KEY_OFF);
    lk_inc(sl);
    lk_inc(sr);
    lk_inc(sv);
    (void)lk_dec(rt, sib);
    u64 nr = lk_rb_del_bal_right_blk(rt, LK_RB_RED, sr, acc, pk, pv);
    if (nr == 0ULL) {
      (void)lk_dec(rt, sl);
      (void)lk_dec(rt, sv);
      return 0ULL;
    }
    return lk_rb_mk_node(rt, LK_RB_BLACK, sl, nr, sk, sv);
  }
  return lk_rb_del_bal_right_blk(rt, pcol, sib, acc, pk, pv);
}

/* Persistent functional red-black map erase (borrows `root`, returns new owned tree or `0ULL` on
   OOM; preserves all RB invariants and leaves `root` untouched). */
u64 lk_rb_erase(LkRuntime *rt, u64 root, u64 key) {
  if (root == LK_RB_EMPTY || (root & LK_SCALAR_MASK) != 0ULL) {
    return LK_RB_EMPTY;
  }
  if (root == 0ULL) {
    return 0ULL;
  }
  u64 raw_stk = c0_mheap_malloc(&rt->mh, LK_RB_MAX_DEPTH * 16ULL);
  if (raw_stk == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw_stk;
  u64 depth = 0ULL;
  u64 cur = root;
  u32 found = 0u;
  while (found == 0u && cur != 0ULL && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 ck = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    if (key == ck) {
      found = 1u;
    } else {
      if (depth >= LK_RB_MAX_DEPTH) {
        c0_mheap_free(&rt->mh, raw_stk);
        return 0ULL;
      }
      stk[depth << 1ULL] = cur;
      if (key < ck) {
        stk[(depth << 1ULL) + 1ULL] = 0ULL;
        cur = lk_ctor_get(cur, 0u);
      } else {
        stk[(depth << 1ULL) + 1ULL] = 1ULL;
        cur = lk_ctor_get(cur, 1u);
      }
      depth = depth + 1ULL;
    }
  }
  if (found == 0u) {
    c0_mheap_free(&rt->mh, raw_stk);
    lk_inc(root);
    return root;
  }
  u32 has_rep = 0u;
  u64 rep_idx = 0ULL;
  u64 rep_k = 0ULL;
  u64 rep_v = 1ULL;
  u64 dl = lk_ctor_get(cur, 0u);
  u64 dr = lk_ctor_get(cur, 1u);
  if ((dl & LK_SCALAR_MASK) == 0ULL && dl != 0ULL &&
      (dr & LK_SCALAR_MASK) == 0ULL && dr != 0ULL) {
    if (depth >= LK_RB_MAX_DEPTH) {
      c0_mheap_free(&rt->mh, raw_stk);
      return 0ULL;
    }
    has_rep = 1u;
    rep_idx = depth;
    stk[depth << 1ULL] = cur;
    stk[(depth << 1ULL) + 1ULL] = 1ULL;
    depth = depth + 1ULL;
    cur = dr;
    u64 cl = lk_ctor_get(cur, 0u);
    while ((cl & LK_SCALAR_MASK) == 0ULL && cl != 0ULL) {
      if (depth >= LK_RB_MAX_DEPTH) {
        c0_mheap_free(&rt->mh, raw_stk);
        return 0ULL;
      }
      stk[depth << 1ULL] = cur;
      stk[(depth << 1ULL) + 1ULL] = 0ULL;
      depth = depth + 1ULL;
      cur = cl;
      cl = lk_ctor_get(cur, 0u);
    }
    rep_k = lk_ctor_get_uint64(cur, LK_RB_KEY_OFF);
    rep_v = lk_ctor_get(cur, 2u);
    dl = lk_ctor_get(cur, 0u);
    dr = lk_ctor_get(cur, 1u);
  }
  u64 child = ((dl & LK_SCALAR_MASK) == 0ULL && dl != 0ULL) ? dl : dr;
  u32 dcol = lk_obj_tag(cur);
  u64 acc = LK_RB_EMPTY;
  u32 need_fix = 0u;
  if (dcol == LK_RB_RED) {
    acc = LK_RB_EMPTY;
    need_fix = 0u;
  } else if (lk_rb_is_red(child) != 0u) {
    lk_inc(child);
    acc = lk_rb_make_black(rt, child);
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, raw_stk);
      return 0ULL;
    }
    need_fix = 0u;
  } else {
    acc = LK_RB_EMPTY;
    need_fix = 1u;
  }
  while (depth > 0ULL) {
    depth = depth - 1ULL;
    u64 p = stk[depth << 1ULL];
    u64 dir = stk[(depth << 1ULL) + 1ULL];
    u32 pcol = lk_obj_tag(p);
    u64 pk = (has_rep != 0u && depth == rep_idx) ? rep_k : lk_ctor_get_uint64(p, LK_RB_KEY_OFF);
    u64 pv = (has_rep != 0u && depth == rep_idx) ? rep_v : lk_ctor_get(p, 2u);
    lk_inc(pv);
    if (dir == 0ULL) {
      u64 sib = lk_ctor_get(p, 1u);
      lk_inc(sib);
      if (need_fix == 0u) {
        acc = lk_rb_mk_node(rt, pcol, acc, sib, pk, pv);
      } else {
        u32 still_short = 0u;
        if (pcol == LK_RB_BLACK && lk_rb_is_red(sib) == 0u) {
          if (lk_rb_is_red(lk_ctor_get(sib, 0u)) == 0u &&
              lk_rb_is_red(lk_ctor_get(sib, 1u)) == 0u) {
            still_short = 1u;
          }
        }
        acc = lk_rb_del_bal_left(rt, pcol, acc, sib, pk, pv);
        need_fix = still_short;
      }
    } else {
      u64 sib = lk_ctor_get(p, 0u);
      lk_inc(sib);
      if (need_fix == 0u) {
        acc = lk_rb_mk_node(rt, pcol, sib, acc, pk, pv);
      } else {
        u32 still_short = 0u;
        if (pcol == LK_RB_BLACK && lk_rb_is_red(sib) == 0u) {
          if (lk_rb_is_red(lk_ctor_get(sib, 0u)) == 0u &&
              lk_rb_is_red(lk_ctor_get(sib, 1u)) == 0u) {
            still_short = 1u;
          }
        }
        acc = lk_rb_del_bal_right(rt, pcol, sib, acc, pk, pv);
        need_fix = still_short;
      }
    }
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, raw_stk);
      return 0ULL;
    }
  }
  c0_mheap_free(&rt->mh, raw_stk);
  return lk_rb_make_black(rt, acc);
}
"

/-- All persistent red-black map functions (`9` core + `2` insert/validator + `7` FBIP/erase = `18`
functions). -/
@[expose] def lkRbMap_fns : List Fn :=
  lkRbCore_fns ++ lkRbInsert_fns ++ lkRbMut_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkLeanObjMod` + `lkRbMap_fns`. -/
@[expose] def lkRbMapMod : LeanQbe.T.Module :=
  { fns := lkLeanObjMod.fns ++ lkRbMap_fns, externs := [], exits := [] }

end

#guard lkRbCore_fns.length == 9
#guard lkRbInsert_fns.length == 2
#guard lkRbMut_fns.length == 7
#guard lkRbMap_fns.length == 18
#guard (lkRbMapMod.fns.map Fn.name).eraseDups.length == lkRbMapMod.fns.length
#guard lkRbMapMod.checkAcyclic == true
#guard lkRbMapMod.fns.all (fun f => f.as.length <= 6)

public section

theorem lkRbMapMod_checkAcyclic : lkRbMapMod.checkAcyclic = true := by t_kernel_rfl

theorem lkRbCore_fns_wf : ∀ f ∈ lkRbCore_fns, f.Wf := by
  intro f hf
  simp only [lkRbCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_rb_empty_wf
  · exact lk_rb_is_empty_wf
  · exact lk_rb_is_red_wf
  · exact lk_rb_mk_node_wf
  · exact lk_rb_find_wf
  · exact lk_rb_contains_wf
  · exact lk_rb_find_or_wf
  · exact lk_rb_make_black_wf
  · exact lk_rb_balance_wf

theorem lkRbInsert_fns_wf : ∀ f ∈ lkRbInsert_fns, f.Wf := by
  intro f hf
  simp only [lkRbInsert_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact lk_rb_insert_wf
  · exact lk_rb_check_inv_wf

theorem lkRbMut_fns_wf : ∀ f ∈ lkRbMut_fns, f.Wf := by
  intro f hf
  simp only [lkRbMut_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_rb_has_red_red_wf
  · exact lk_rb_insert_owned_wf
  · exact lk_rb_del_bal_left_blk_wf
  · exact lk_rb_del_bal_left_wf
  · exact lk_rb_del_bal_right_blk_wf
  · exact lk_rb_del_bal_right_wf
  · exact lk_rb_erase_wf

theorem lkRbMap_fns_wf : ∀ f ∈ lkRbMap_fns, f.Wf := by
  intro f hf
  simp only [lkRbMap_fns, List.mem_append] at hf
  rcases hf with (hc | hi) | hm
  · exact lkRbCore_fns_wf f hc
  · exact lkRbInsert_fns_wf f hi
  · exact lkRbMut_fns_wf f hm

theorem lkRbMapMod_wf : ∀ f ∈ lkRbMapMod.fns, f.Wf := by
  intro f hf
  simp only [lkRbMapMod, List.mem_append] at hf
  rcases hf with ho | hr
  · exact lkLeanObjMod_wf f ho
  · exact lkRbMap_fns_wf f hr

end

end LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
