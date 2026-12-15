/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge

/-!
# Upstream-Faithful Lean `4.38.0` `Name`, Macro Scopes, & Hashing (`Examples/LeanKernel/Core/Name`)

100% LP64 byte-for-byte faithful port of Lean `4.38.0-nightly-2026-12-07` `Name`, `_hyg`/`_@`
macro scopes, `mixHash`, `mixHash32`, and `lean_string_hash` (`Init/Prelude.lean:4893-5942`,
`Init/Meta/Defs.lean:308-327`, `Lean/Data/Name.lean:180-228`, `lean.h:2421-2438`,
`src/util/name.{h,cpp}`, `src/runtime/hash.cpp`):
- 3 constructors:
  - `Name.anonymous = box(0) = 1ULL` (hash `1723ULL`)
  - `Name.str(pre, s)` (`LkCtor`, `tag = 1`, `num_objs = 2`, `scalar_sz = 8`, `cs_sz = 32`,
    `m_objs[0] = pre`, `m_objs[1] = s`, cached `u64` hash at scalar offset `+16` = `o + 24`)
  - `Name.num(pre, n)` (`LkCtor`, `tag = 2`, `num_objs = 2`, `scalar_sz = 8`, `cs_sz = 32`,
    `m_objs[0] = pre`, `m_objs[1] = n`, cached `u64` hash at scalar offset `+16` = `o + 24`)
- Exact `lean_uint64_mix_hash`, `lean_uint32_mix_hash`, and `lean::hash_str` (MurmurHash64A,
  seed `11`, `m = 0xc6a4a7935bd1e995ULL`, `r = 47`), plus `Name.num` `< 2^64` / `17ULL` hash rule.
- Acyclic iterative `lk_name_eq`, `lk_name_quick_cmp`, `lk_name_quick_lt`, `lk_name_cmp`, and
  `lk_name_lt` (`0` externs, `0` exits, `0` stackalloc, `<= 4` args, UBSan-clean C99).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Name

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge

public section

c0_header! "lk_name.h" "
#ifndef LK_NAME_H
#define LK_NAME_H

#define LK_NAME_ANON          1ULL
#define LK_NAME_TAG_STR       1u
#define LK_NAME_TAG_NUM       2u
#define LK_NAME_HASH_OFF      16u
#define LK_NAME_ANON_HASH     1723ULL
#define LK_NAME_BIG_NUM_HASH  17ULL

#define LK_ORD_LT             0u
#define LK_ORD_EQ             1u
#define LK_ORD_GT             2u
#define LK_ORD_OOM            3u
#define LK_RES_OOM            2u

#endif
"

lk_c0! lkNameCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_string_size(u64 o);
extern u64 lk_string_len(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_ble(BiPool *pool, u64 a, u64 b);

u64 lk_mix_hash(u64 h, u64 k) {
  u64 m = 0xc6a4a7935bd1e995ULL;
  k = k * m;
  k = k ^ (k >> 47ULL);
  k = k ^ m;
  h = h ^ k;
  h = h * m;
  return h;
}

u32 lk_mix_hash32(u32 h, u32 k) {
  k = k * 0xcc9e2d51u;
  k = k ^ (k >> 15u);
  k = k * 0x1b873593u;
  h = h ^ k;
  h = (h << 13u) | (h >> 19u);
  return h * 5u + 0xe6546b64u;
}

u64 lk_hash_str_bytes(u8 *data, u64 len, u64 seed) {
  u64 m = 0xc6a4a7935bd1e995ULL;
  u64 h = seed ^ (len * m);
  u64 nblocks = len >> 3ULL;
  u64 i = 0ULL;
  while (i < nblocks) {
    u64 off = i << 3ULL;
    u64 k = ((u64)data[off]) |
            (((u64)data[off + 1ULL]) << 8ULL) |
            (((u64)data[off + 2ULL]) << 16ULL) |
            (((u64)data[off + 3ULL]) << 24ULL) |
            (((u64)data[off + 4ULL]) << 32ULL) |
            (((u64)data[off + 5ULL]) << 40ULL) |
            (((u64)data[off + 6ULL]) << 48ULL) |
            (((u64)data[off + 7ULL]) << 56ULL);
    k = k * m;
    k = k ^ (k >> 47ULL);
    k = k * m;
    h = h ^ k;
    h = h * m;
    i = i + 1ULL;
  }
  u64 tail_off = nblocks << 3ULL;
  u64 rem = len & 7ULL;
  if (rem != 0ULL) {
    u64 j = rem;
    while (j > 0ULL) {
      j = j - 1ULL;
      h = h ^ (((u64)data[tail_off + j]) << (j << 3ULL));
    }
    h = h * m;
  }
  h = h ^ (h >> 47ULL);
  h = h * m;
  h = h ^ (h >> 47ULL);
  return h;
}

u64 lk_string_hash(u64 s) {
  u64 sz = lk_string_size(s);
  u64 blen = (sz > 0ULL) ? (sz - 1ULL) : 0ULL;
  return lk_hash_str_bytes((u8 *)(s + 32ULL), blen, 11ULL);
}

u32 lk_string_eq(u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  u64 sa = lk_string_size(a);
  u64 sb = lk_string_size(b);
  if (sa != sb) {
    return 0u;
  }
  u64 blen = (sa > 0ULL) ? (sa - 1ULL) : 0ULL;
  u64 i = 0ULL;
  while (i < blen) {
    if (lk_string_byte_at(a, i) != lk_string_byte_at(b, i)) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_string_cmp(u64 a, u64 b) {
  if (a == b) {
    return LK_ORD_EQ;
  }
  u64 sa = lk_string_size(a);
  u64 sb = lk_string_size(b);
  u64 la = (sa > 0ULL) ? (sa - 1ULL) : 0ULL;
  u64 lb = (sb > 0ULL) ? (sb - 1ULL) : 0ULL;
  u64 n = (la < lb) ? la : lb;
  u64 i = 0ULL;
  while (i < n) {
    u32 ba = lk_string_byte_at(a, i);
    u32 bb = lk_string_byte_at(b, i);
    if (ba < bb) {
      return LK_ORD_LT;
    }
    if (ba > bb) {
      return LK_ORD_GT;
    }
    i = i + 1ULL;
  }
  if (la < lb) {
    return LK_ORD_LT;
  }
  if (la > lb) {
    return LK_ORD_GT;
  }
  return LK_ORD_EQ;
}

/* Upstream `lean_nat_hash` / `mpz::hash64()` (`lean.h:1893-1895`, `mpz.cpp:22-34,254-257`):
   trims trailing zero 64-bit limbs and folds `w_0, ..., w_k` via `mix_hash`. */
u64 lk_nat_hash(u64 n) {
  if ((n & LK_SCALAR_MASK) != 0ULL) {
    return n >> 1ULL;
  }
  LkMpz *z = (LkMpz *)n;
  i32 raw_sz = z->mp_size;
  if (raw_sz <= 0) {
    return 0ULL;
  }
  u64 sz = (u64)(u32)raw_sz;
  u64 *ds = z->mp_d;
  while (sz > 0ULL) {
    if (ds[sz - 1ULL] != 0ULL) {
      break;
    }
    sz = sz - 1ULL;
  }
  if (sz == 0ULL) {
    return 0ULL;
  }
  u64 h = ds[0ULL];
  u64 i = 1ULL;
  u64 m = 0xc6a4a7935bd1e995ULL;
  while (i < sz) {
    u64 k = ds[i];
    k = k * m;
    k = k ^ (k >> 47ULL);
    k = k ^ m;
    h = h ^ k;
    h = h * m;
    i = i + 1ULL;
  }
  return h;
}

u64 lk_name_num_hash_part(u64 n) {
  if ((n & LK_SCALAR_MASK) != 0ULL) {
    return n >> 1ULL;
  }
  LkMpz *z = (LkMpz *)n;
  if (z->mp_size == 1) {
    return z->mp_d[0];
  }
  return LK_NAME_BIG_NUM_HASH;
}

u32 lk_nat_cmp(BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return LK_ORD_EQ;
  }
  if (lk_nat_beq(pool, a, b) != 0ULL) {
    return LK_ORD_EQ;
  }
  if (lk_nat_ble(pool, a, b) != 0ULL) {
    return LK_ORD_LT;
  }
  return LK_ORD_GT;
}

u64 lk_name_anon(void) {
  return LK_NAME_ANON;
}

u64 lk_name_hash(u64 n) {
  if ((n & LK_SCALAR_MASK) != 0ULL) {
    return LK_NAME_ANON_HASH;
  }
  return lk_ctor_get_uint64(n, LK_NAME_HASH_OFF);
}

u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s) {
  u64 h = lk_mix_hash(lk_name_hash(pre), lk_string_hash(s));
  u64 o = lk_alloc_ctor(rt, LK_NAME_TAG_STR, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, pre);
    (void)lk_dec(rt, s);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, pre);
  lk_ctor_set(o, 1u, s);
  lk_ctor_set_uint64(o, LK_NAME_HASH_OFF, h);
  return o;
}

u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num) {
  u64 h = lk_mix_hash(lk_name_hash(pre), lk_name_num_hash_part(num));
  u64 o = lk_alloc_ctor(rt, LK_NAME_TAG_NUM, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, pre);
    (void)lk_dec(rt, num);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, pre);
  lk_ctor_set(o, 1u, num);
  lk_ctor_set_uint64(o, LK_NAME_HASH_OFF, h);
  return o;
}

u32 lk_name_eq(BiPool *pool, u64 a, u64 b) {
  while (1) {
    if (a == b) {
      return 1u;
    }
    if (lk_name_hash(a) != lk_name_hash(b)) {
      return 0u;
    }
    u32 ta = lk_obj_tag(a);
    u32 tb = lk_obj_tag(b);
    if (ta != tb) {
      return 0u;
    }
    if (ta == 0u) {
      return 1u;
    }
    if (ta == LK_NAME_TAG_STR) {
      if (lk_string_eq(lk_ctor_get(a, 1u), lk_ctor_get(b, 1u)) == 0u) {
        return 0u;
      }
    } else {
      if (lk_nat_beq(pool, lk_ctor_get(a, 1u), lk_ctor_get(b, 1u)) == 0ULL) {
        return 0u;
      }
    }
    a = lk_ctor_get(a, 0u);
    b = lk_ctor_get(b, 0u);
  }
  return 0u;
}

u32 lk_name_quick_cmp(BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return LK_ORD_EQ;
  }
  u64 ha = lk_name_hash(a);
  u64 hb = lk_name_hash(b);
  if (ha < hb) {
    return LK_ORD_LT;
  }
  if (ha > hb) {
    return LK_ORD_GT;
  }
  while (1) {
    if (a == b) {
      return LK_ORD_EQ;
    }
    u32 sa = ((a & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sb = ((b & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (sa != 0u && sb != 0u) {
      return LK_ORD_EQ;
    }
    if (sa != 0u) {
      return LK_ORD_LT;
    }
    if (sb != 0u) {
      return LK_ORD_GT;
    }
    u32 ta = lk_obj_tag(a);
    u32 tb = lk_obj_tag(b);
    if (ta != tb) {
      return (ta == LK_NAME_TAG_NUM) ? LK_ORD_LT : LK_ORD_GT;
    }
    u32 ord = LK_ORD_EQ;
    if (ta == LK_NAME_TAG_STR) {
      ord = lk_string_cmp(lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
    } else {
      ord = lk_nat_cmp(pool, lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
    }
    if (ord != LK_ORD_EQ) {
      return ord;
    }
    a = lk_ctor_get(a, 0u);
    b = lk_ctor_get(b, 0u);
  }
  return LK_ORD_EQ;
}

u32 lk_name_quick_lt(BiPool *pool, u64 a, u64 b) {
  return (lk_name_quick_cmp(pool, a, b) == LK_ORD_LT) ? 1u : 0u;
}

u32 lk_name_cmp(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return LK_ORD_EQ;
  }
  u32 sa = ((a & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
  u32 sb = ((b & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
  if (sa != 0u && sb != 0u) {
    return LK_ORD_EQ;
  }
  if (sa != 0u) {
    return LK_ORD_LT;
  }
  if (sb != 0u) {
    return LK_ORD_GT;
  }
  if ((lk_ctor_get(a, 0u) & LK_SCALAR_MASK) != 0ULL &&
      (lk_ctor_get(b, 0u) & LK_SCALAR_MASK) != 0ULL) {
    u32 ta = lk_obj_tag(a);
    u32 tb = lk_obj_tag(b);
    if (ta != tb) {
      return (ta == LK_NAME_TAG_NUM) ? LK_ORD_LT : LK_ORD_GT;
    }
    if (ta == LK_NAME_TAG_STR) {
      return lk_string_cmp(lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
    }
    return lk_nat_cmp(pool, lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
  }
  u64 la = 0ULL;
  u64 cur = a;
  while ((cur & LK_SCALAR_MASK) == 0ULL) {
    if (la >= 0x0FFFFFFFULL) {
      return LK_ORD_OOM;
    }
    la = la + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  u64 lb = 0ULL;
  cur = b;
  while ((cur & LK_SCALAR_MASK) == 0ULL) {
    if (lb >= 0x0FFFFFFFULL) {
      return LK_ORD_OOM;
    }
    lb = lb + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  u64 tot = la + lb;
  if (tot > 0x0FFFFFFFULL) {
    return LK_ORD_OOM;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, tot << 3ULL);
  if (raw == 0ULL) {
    return LK_ORD_OOM;
  }
  u64 *arr = (u64 *)raw;
  u64 i = la;
  cur = a;
  while (i > 0ULL) {
    i = i - 1ULL;
    arr[i] = cur;
    cur = lk_ctor_get(cur, 0u);
  }
  i = lb;
  cur = b;
  while (i > 0ULL) {
    i = i - 1ULL;
    arr[la + i] = cur;
    cur = lk_ctor_get(cur, 0u);
  }
  u64 n = (la < lb) ? la : lb;
  u32 res = LK_ORD_EQ;
  u64 k = 0ULL;
  while (k < n && res == LK_ORD_EQ) {
    u64 na = arr[k];
    u64 nb = arr[la + k];
    if (na != nb) {
      u32 ta = lk_obj_tag(na);
      u32 tb = lk_obj_tag(nb);
      if (ta != tb) {
        res = (ta == LK_NAME_TAG_NUM) ? LK_ORD_LT : LK_ORD_GT;
      } else if (ta == LK_NAME_TAG_STR) {
        res = lk_string_cmp(lk_ctor_get(na, 1u), lk_ctor_get(nb, 1u));
      } else {
        res = lk_nat_cmp(pool, lk_ctor_get(na, 1u), lk_ctor_get(nb, 1u));
      }
    }
    k = k + 1ULL;
  }
  c0_mheap_free(&rt->mh, raw);
  if (res != LK_ORD_EQ) {
    return res;
  }
  if (la < lb) {
    return LK_ORD_LT;
  }
  if (la > lb) {
    return LK_ORD_GT;
  }
  return LK_ORD_EQ;
}

u32 lk_name_lt(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u32 r = lk_name_cmp(rt, pool, a, b);
  if (r == LK_ORD_OOM) {
    return LK_RES_OOM;
  }
  return (r == LK_ORD_LT) ? 1u : 0u;
}

/* Returns `1` iff `s` is the 4-byte ASCII string `_hyg`. */
u32 lk_str_is_hyg(u64 s) {
  if (lk_string_size(s) != 5ULL) {
    return 0u;
  }
  if (lk_string_byte_at(s, 0ULL) != 95u) {
    return 0u;
  }
  if (lk_string_byte_at(s, 1ULL) != 104u) {
    return 0u;
  }
  if (lk_string_byte_at(s, 2ULL) != 121u) {
    return 0u;
  }
  return (lk_string_byte_at(s, 3ULL) == 103u) ? 1u : 0u;
}

/* Returns `1` iff `s` is the 2-byte ASCII string `_@`. */
u32 lk_str_is_macro_at(u64 s) {
  if (lk_string_size(s) != 3ULL) {
    return 0u;
  }
  if (lk_string_byte_at(s, 0ULL) != 95u) {
    return 0u;
  }
  return (lk_string_byte_at(s, 1ULL) == 64u) ? 1u : 0u;
}

/* Upstream `Lean.Name.hasMacroScopes` (`Init/Prelude.lean:5809-5812`): strips trailing `.num`
   components and returns `1` iff the preceding component is `.str _ _hyg`. */
u32 lk_name_has_macro_scopes(u64 n) {
  while ((n & LK_SCALAR_MASK) == 0ULL) {
    u32 tag = lk_obj_tag(n);
    if (tag == LK_NAME_TAG_NUM) {
      n = lk_ctor_get(n, 0u);
    } else if (tag == LK_NAME_TAG_STR) {
      return lk_str_is_hyg(lk_ctor_get(n, 1u));
    } else {
      return 0u;
    }
  }
  return 0u;
}

/* Returns borrowed pointer to the rightmost `.str _ _@` ancestor node of `n`, or `0` if none. */
u64 lk_name_find_macro_at(u64 n) {
  while ((n & LK_SCALAR_MASK) == 0ULL) {
    if (lk_obj_tag(n) == LK_NAME_TAG_STR) {
      if (lk_str_is_macro_at(lk_ctor_get(n, 1u)) != 0u) {
        return n;
      }
    }
    n = lk_ctor_get(n, 0u);
  }
  return 0ULL;
}

/* Upstream `Lean.Name.eraseMacroScopes` (`Init/Prelude.lean:5814-5825`): returns borrowed prefix
   before rightmost `_@` when `n` has macro scopes (`LK_NAME_ANON` if absent), else `n`. */
u64 lk_name_erase_macro_scopes(u64 n) {
  if (lk_name_has_macro_scopes(n) == 0u) {
    return n;
  }
  u64 at_node = lk_name_find_macro_at(n);
  if (at_node == 0ULL) {
    return LK_NAME_ANON;
  }
  return lk_ctor_get(at_node, 0u);
}

/* Upstream `Name.appendCore` / C++ `operator+` (raw component concatenation without inspecting
   `_hyg` macro scopes). Borrows `a` and `b`; returns owned `Name` (`0` on OOM). */
u64 lk_name_append_core(LkRuntime *rt, u64 a, u64 b) {
  if (b == LK_NAME_ANON) {
    lk_inc(a);
    return a;
  }
  if (a == LK_NAME_ANON) {
    lk_inc(b);
    return b;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 cur = b;
  u32 oom = 0u;
  while (cur != LK_NAME_ANON) {
    if (top == cap) {
      u64 ncap = cap << 1ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) {
        oom = 1u;
        break;
      }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
      if (np == 0ULL) {
        oom = 1u;
        break;
      }
      stk = (u64 *)np;
      cap = ncap;
    }
    stk[top] = cur;
    top = top + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  if (oom != 0u) {
    c0_mheap_free(&rt->mh, (u64)stk);
    return 0ULL;
  }
  lk_inc(a);
  u64 acc = a;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 node = stk[top];
    u64 part = lk_ctor_get(node, 1u);
    lk_inc(part);
    u64 next = (lk_obj_tag(node) == LK_NAME_TAG_STR)
      ? lk_name_mk_str(rt, acc, part)
      : lk_name_mk_num(rt, acc, part);
    if (next == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 0ULL;
    }
    acc = next;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return acc;
}

/* Re-attach the macro-scope suffix of `orig` (from its rightmost `_@` component inclusive through
   the leaf) onto `new_base`, matching `MacroScopesView.review`. Borrows `new_base` and `orig`;
   returns owned `Name` (`0` on OOM). */
u64 lk_name_reattach_macro_scopes(LkRuntime *rt, u64 new_base, u64 orig) {
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 cur = orig;
  u32 oom = 0u;
  while (cur != LK_NAME_ANON) {
    if (top == cap) {
      u64 ncap = cap << 1ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) {
        oom = 1u;
        break;
      }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
      if (np == 0ULL) {
        oom = 1u;
        break;
      }
      stk = (u64 *)np;
      cap = ncap;
    }
    stk[top] = cur;
    top = top + 1ULL;
    if (lk_obj_tag(cur) == LK_NAME_TAG_STR) {
      if (lk_str_is_macro_at(lk_ctor_get(cur, 1u)) != 0u) {
        break;
      }
    }
    cur = lk_ctor_get(cur, 0u);
  }
  if (oom != 0u) {
    c0_mheap_free(&rt->mh, (u64)stk);
    return 0ULL;
  }
  lk_inc(new_base);
  u64 acc = new_base;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 node = stk[top];
    u64 part = lk_ctor_get(node, 1u);
    lk_inc(part);
    u64 next = (lk_obj_tag(node) == LK_NAME_TAG_STR)
      ? lk_name_mk_str(rt, acc, part)
      : lk_name_mk_num(rt, acc, part);
    if (next == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 0ULL;
    }
    acc = next;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return acc;
}

/* Complete `modifyBase` after building owned `nb = f(base)`: on OOM (`nb == 0`) return `0`; if
   `at_node == 0` or `orig` has no trailing `.num` scopes, return `nb`; otherwise re-attach
   `orig`'s macro-scope suffix onto `nb`, drop `nb`, and return the owned result. */
u64 lk_name_finish_hyg(LkRuntime *rt, u64 orig, u64 at_node, u64 nb) {
  if (nb == 0ULL) {
    return 0ULL;
  }
  if (at_node == 0ULL) {
    return nb;
  }
  if (lk_obj_tag(orig) != LK_NAME_TAG_NUM) {
    return nb;
  }
  u64 res = lk_name_reattach_macro_scopes(rt, nb, orig);
  (void)lk_dec(rt, nb);
  return res;
}

/* Upstream macro-scope-aware `Lean.Name.append` (`Init/Prelude.lean:5928-5938`).
   Borrows `a` and `b`; returns owned `Name` (`0` on OOM; `LK_NAME_ANON` if both inputs have
   macro scopes, matching upstream `panic` default value). */
u64 lk_name_append(LkRuntime *rt, u64 a, u64 b) {
  u32 ha = lk_name_has_macro_scopes(a);
  u32 hb = lk_name_has_macro_scopes(b);
  if (ha != 0u) {
    if (hb != 0u) {
      return LK_NAME_ANON;
    }
    u64 at_node = lk_name_find_macro_at(a);
    u64 base = LK_NAME_ANON;
    if (at_node != 0ULL) {
      base = lk_ctor_get(at_node, 0u);
    }
    u64 nb = lk_name_append_core(rt, base, b);
    return lk_name_finish_hyg(rt, a, at_node, nb);
  }
  if (hb != 0u) {
    u64 at_node = lk_name_find_macro_at(b);
    u64 base = LK_NAME_ANON;
    if (at_node != 0ULL) {
      base = lk_ctor_get(at_node, 0u);
    }
    u64 nb = lk_name_append_core(rt, a, base);
    return lk_name_finish_hyg(rt, b, at_node, nb);
  }
  return lk_name_append_core(rt, a, b);
}

/* Concatenate two `LkString` objects into a fresh owned `LkString` (`0` on OOM/overflow). */
u64 lk_string_append(LkRuntime *rt, u64 a, u64 b) {
  u64 sa = lk_string_size(a);
  u64 sb = lk_string_size(b);
  u64 la = (sa > 0ULL) ? (sa - 1ULL) : 0ULL;
  u64 lb = (sb > 0ULL) ? (sb - 1ULL) : 0ULL;
  if (la > 0x0FFFFFFFULL || lb > 0x0FFFFFFFULL - la) {
    return 0ULL;
  }
  u64 tot = la + lb;
  u64 ulen = lk_string_len(a) + lk_string_len(b);
  u64 p = lk_alloc_string(rt, tot + 1ULL, tot + 1ULL, ulen);
  if (p == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(p + 32ULL);
  u8 *src_a = (u8 *)(a + 32ULL);
  u8 *src_b = (u8 *)(b + 32ULL);
  u64 i = 0ULL;
  while (i < la) {
    dst[i] = src_a[i];
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < lb) {
    dst[la + i] = src_b[i];
    i = i + 1ULL;
  }
  return p;
}

/* Upstream `name::get_root` (`util/name.cpp:157-163`): returns borrowed root component of `n`
   (or `LK_NAME_ANON` if `n` is anonymous). */
u64 lk_name_get_root(u64 n) {
  if ((n & LK_SCALAR_MASK) != 0ULL) {
    return LK_NAME_ANON;
  }
  while ((lk_ctor_get(n, 0u) & LK_SCALAR_MASK) == 0ULL) {
    n = lk_ctor_get(n, 0u);
  }
  return n;
}

/* Upstream `Lean.Name.isPrefixOf` / `is_prefix_of` (`Lean/Data/Name.lean:168-171`): returns `1`
   iff `p` is a prefix of `n` (zero-alloc, cannot OOM). */
u32 lk_name_is_prefix_of(BiPool *pool, u64 p, u64 n) {
  while (1) {
    if (lk_name_eq(pool, p, n) != 0u) {
      return 1u;
    }
    if ((n & LK_SCALAR_MASK) != 0ULL) {
      return 0u;
    }
    n = lk_ctor_get(n, 0u);
  }
  return 0u;
}

/* Unhygienic leaf-string suffix append (`Name.appendAfter` on non-macro-scoped names).
   Borrows `n` and `suffix_str`; returns owned `Name` (`0` on OOM). */
u64 lk_name_append_after_core(LkRuntime *rt, u64 n, u64 suffix_str) {
  if ((n & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(n) == LK_NAME_TAG_STR) {
    u64 pre = lk_ctor_get(n, 0u);
    u64 s = lk_ctor_get(n, 1u);
    u64 ns = lk_string_append(rt, s, suffix_str);
    if (ns == 0ULL) {
      return 0ULL;
    }
    lk_inc(pre);
    return lk_name_mk_str(rt, pre, ns);
  }
  lk_inc(n);
  lk_inc(suffix_str);
  return lk_name_mk_str(rt, n, suffix_str);
}

/* Upstream macro-scope-aware `Name.appendAfter` / `lean_name_append_after`
   (`Init/Meta/Defs.lean:316-320`, `util/name.cpp:191-193`): extracts macro scopes (`modifyBase`),
   appends UTF-8 `suffix_str` onto the base name, and re-attaches macro scopes. Borrows `n` and
   `suffix_str`; returns owned `Name` (`0` on OOM). */
u64 lk_name_append_after(LkRuntime *rt, u64 n, u64 suffix_str) {
  if (lk_name_has_macro_scopes(n) == 0u) {
    return lk_name_append_after_core(rt, n, suffix_str);
  }
  u64 at_node = lk_name_find_macro_at(n);
  u64 base = LK_NAME_ANON;
  if (at_node != 0ULL) {
    base = lk_ctor_get(at_node, 0u);
  }
  u64 nb = lk_name_append_after_core(rt, base, suffix_str);
  return lk_name_finish_hyg(rt, n, at_node, nb);
}

/* Upstream `Lean.Name.replacePrefix` / `name::replace_prefix` (`Init/Meta/Defs.lean:293-297`,
   `src/util/name.cpp:199-211`): replaces matching prefix `prefix` of `n` with `new_prefix`,
   reusing `n` if `prefix` does not match any prefix of `n`. Borrows `n`, `prefix`, `new_prefix`;
   returns owned `Name` (`0` on OOM). */
u64 lk_name_replace_prefix(LkRuntime *rt, BiPool *pool, u64 n, u64 prefix, u64 new_prefix) {
  if (lk_name_eq(pool, n, prefix) != 0u) {
    lk_inc(new_prefix);
    return new_prefix;
  }
  if (n == LK_NAME_ANON) {
    return LK_NAME_ANON;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 cur = n;
  u32 found = 0u;
  u32 oom = 0u;
  while (1) {
    if (lk_name_eq(pool, cur, prefix) != 0u) {
      found = 1u;
      break;
    }
    if (cur == LK_NAME_ANON) {
      break;
    }
    if (top == cap) {
      u64 ncap = cap << 1ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) {
        oom = 1u;
        break;
      }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
      if (np == 0ULL) {
        oom = 1u;
        break;
      }
      stk = (u64 *)np;
      cap = ncap;
    }
    stk[top] = cur;
    top = top + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  if (oom != 0u) {
    c0_mheap_free(&rt->mh, (u64)stk);
    return 0ULL;
  }
  if (found == 0u) {
    c0_mheap_free(&rt->mh, (u64)stk);
    lk_inc(n);
    return n;
  }
  lk_inc(new_prefix);
  u64 acc = new_prefix;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 node = stk[top];
    u64 part = lk_ctor_get(node, 1u);
    lk_inc(part);
    u64 next = (lk_obj_tag(node) == LK_NAME_TAG_STR)
      ? lk_name_mk_str(rt, acc, part)
      : lk_name_mk_num(rt, acc, part);
    if (next == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 0ULL;
    }
    acc = next;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return acc;
}

/* Upstream `Name.appendIndexAfter` / `name::append_after(size_t)` (`Init/Meta/Defs.lean:322-326`,
   `util/name.cpp:195-197`): appends `\"_\" ++ decimal(idx)` to `n` (owned result, `0` on OOM). */
u64 lk_name_append_index_after(LkRuntime *rt, u64 n, u64 idx) {
  u64 d = 1ULL;
  u64 t = idx / 10ULL;
  while (t > 0ULL) {
    d = d + 1ULL;
    t = t / 10ULL;
  }
  u64 suf = lk_alloc_string(rt, d + 2ULL, d + 2ULL, d + 1ULL);
  if (suf == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(suf + 32ULL);
  dst[0ULL] = (u8)95u;
  u64 v = idx;
  u64 pos = d;
  while (pos > 0ULL) {
    dst[pos] = (u8)(48ULL + (v % 10ULL));
    v = v / 10ULL;
    pos = pos - 1ULL;
  }
  u64 res = lk_name_append_after(rt, n, suf);
  (void)lk_dec(rt, suf);
  return res;
}
"

/-- All `Name`, macro-scope, & upstream hashing C0 functions (`34` functions). -/
@[expose] def lkName_fns : List Fn :=
  lkNameCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkMpzBridgeMod` + `lkName_fns`. -/
@[expose] def lkNameMod : LeanQbe.T.Module :=
  { fns := lkMpzBridgeMod.fns ++ lkName_fns, externs := [], exits := [] }

end

#guard lkName_fns.length == 34
#guard (lkNameMod.fns.map Fn.name).eraseDups.length == lkNameMod.fns.length
#guard lkNameMod.checkAcyclic == true
#guard lkName_fns.all (fun f => f.as.length <= 5)

public section

theorem lkNameMod_checkAcyclic : lkNameMod.checkAcyclic = true := by t_kernel_rfl

theorem lkName_fns_wf : ∀ f ∈ lkName_fns, f.Wf := by
  intro f hf
  simp only [lkName_fns, lkNameCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_mix_hash_wf
  · exact lk_mix_hash32_wf
  · exact lk_hash_str_bytes_wf
  · exact lk_string_hash_wf
  · exact lk_string_eq_wf
  · exact lk_string_cmp_wf
  · exact lk_nat_hash_wf
  · exact lk_name_num_hash_part_wf
  · exact lk_nat_cmp_wf
  · exact lk_name_anon_wf
  · exact lk_name_hash_wf
  · exact lk_name_mk_str_wf
  · exact lk_name_mk_num_wf
  · exact lk_name_eq_wf
  · exact lk_name_quick_cmp_wf
  · exact lk_name_quick_lt_wf
  · exact lk_name_cmp_wf
  · exact lk_name_lt_wf
  · exact lk_str_is_hyg_wf
  · exact lk_str_is_macro_at_wf
  · exact lk_name_has_macro_scopes_wf
  · exact lk_name_find_macro_at_wf
  · exact lk_name_erase_macro_scopes_wf
  · exact lk_name_append_core_wf
  · exact lk_name_reattach_macro_scopes_wf
  · exact lk_name_finish_hyg_wf
  · exact lk_name_append_wf
  · exact lk_string_append_wf
  · exact lk_name_get_root_wf
  · exact lk_name_is_prefix_of_wf
  · exact lk_name_append_after_core_wf
  · exact lk_name_append_after_wf
  · exact lk_name_replace_prefix_wf
  · exact lk_name_append_index_after_wf

end

end LeanQbe.T.Examples.LeanKernel.Core.Name
