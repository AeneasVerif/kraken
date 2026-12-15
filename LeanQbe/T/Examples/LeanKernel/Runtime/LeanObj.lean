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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

/-!
# Byte-Faithful `lean.h` (v4.38.0) `LeanObj` Runtime (`Examples/LeanKernel/Runtime/LeanObj`)

Sequential (single-threaded, non-atomic) LP64 byte-for-byte faithful `lean.h`
(Lean 4.38.0-nightly-2026-12-07 @ `6cb9bf8b09`) runtime over `C0MultiHeap` (`0` externs, `0` exits,
`0` syscalls, acyclic, `0` stackalloc):
- Exact 8-byte `LkObj` header (`i32 m_rc; u16 m_cs_sz; u8 m_other; u8 m_tag;`), tagged scalars
  `(o & 1ULL) == 1ULL`, and all `12` upstream tag bands (`LK_MAX_CTOR_TAG = 243` through
  `LK_TAG_RESERVED = 255`).
- Exact LP64 layouts for `LkCtor`, `LkClosure` (24B + explicit 4B `_pad` at `+20`, `m_cs_sz = 0`),
  `LkArray` (24B + linear mark bit `0x80`, `m_cs_sz = 0`), `LkSArray` (24B +
  `elem_size = m_other & 0x7Fu`, `m_cs_sz = 0`), `LkString` (32B + `m_size` incl. NUL + UTF-8
  `m_length`, `m_cs_sz = 0`), `LkMpz` (24B matching live `libleanrt.a`), `LkThunk` (24B),
  `LkTask` (24B), `LkRef` (16B), `LkExternal` (24B), and `LkPromise` (16B).
- Exact upstream 5-band RC state machine (sequential/non-atomic; caller guarantees single-thread
  exclusive access during RC updates): persistent `m_rc == 0`, ST `[1, 0x7FFFFFFF]` (overflow
  freezes at `LK_RC_STUCK_ST = 0x80010000u`, never wrapping to `0`), sticky-frozen
  `[0x80000000, LK_RC_STICKY]` (both `inc`/`dec` no-op), sticky-drop `(LK_RC_STICKY,
  LK_RC_STICKY_DROP]` (`inc` clamps to `LK_RC_STICKY`, `dec` no-op), and active MT
  `(LK_RC_STICKY_DROP, 0xFFFFFFFF]` (`inc` decrements toward `LK_RC_STICKY`, `dec` increments
  toward `0` and frees at `0xFFFFFFFF = -1`).
- Distinct `lk_is_exclusive` vs `lk_is_exclusive_obj`, pre-reservable `lk_rt_reserve_del_stack`,
  and fail-closed iterative `del_stack` child drop in `lk_dec` (covering `LkTask::m_value` and
  `LkMpz::mp_d`, clearing dropped child slots to `1ULL` and freezing unpushable last-ref children
  to `LK_RC_STUCK_ST` on `del_stack` OOM so `lk_dec` always drains `del_stack` and returns `1u`).
- `lk_alloc_ctor` enforces `tag <= 243`, `num_objs <= 255`, `scalar_sz <= 1023`, `align8(m_cs_sz)`,
  and tail-word zeroing (`lean.h:864-869`), plus full `lk_ctor_*` accessors and `lk_ctor_release`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

public section

c0_header! "lk_lean_obj.h" "
#ifndef LK_LEAN_OBJ_H
#define LK_LEAN_OBJ_H

#define LK_MAX_CTOR_TAG           243u
#define LK_TAG_PROMISE            244u
#define LK_TAG_CLOSURE            245u
#define LK_TAG_ARRAY              246u
#define LK_TAG_STRUCT_ARRAY       247u
#define LK_TAG_SCALAR_ARRAY       248u
#define LK_TAG_STRING             249u
#define LK_TAG_MPZ                250u
#define LK_TAG_THUNK              251u
#define LK_TAG_TASK               252u
#define LK_TAG_REF                253u
#define LK_TAG_EXTERNAL           254u
#define LK_TAG_RESERVED           255u

#define LK_OBJECT_SIZE_DELTA      8ULL
#define LK_MAX_SMALL_OBJECT_SIZE  4096ULL
#define LK_MAX_CTOR_NUM_OBJS      255u
#define LK_MAX_CTOR_SCALARS_SIZE  1023u
#define LK_LINEAR_MARK_MASK       0x80u
#define LK_SCALAR_MASK            1ULL
#define LK_MAX_SMALL_NAT          0x7FFFFFFFFFFFFFFFULL

#define LK_RC_PERSISTENT          0u
#define LK_RC_EXCL                1u
#define LK_RC_ST_MAX              0x7FFFFFFFu
#define LK_RC_INC_MAX             0x10000ULL
#define LK_RC_STUCK_ST            0x80010000u
#define LK_RC_STICKY              0x90000000u
#define LK_RC_STICKY_DROP         0xA0000000u

typedef struct {
  i32 m_rc;
  u16 m_cs_sz;
  u8  m_other;
  u8  m_tag;
} LkObj;

typedef struct {
  LkObj m_header;
  u64   m_objs[];
} LkCtor;

typedef struct {
  LkObj m_header;
  u64   m_fun;
  u16   m_arity;
  u16   m_num_fixed;
  u32   _pad;
  u64   m_objs[];
} LkClosure;

typedef struct {
  LkObj m_header;
  u64   m_size;
  u64   m_capacity;
  u64   m_data[];
} LkArray;

typedef struct {
  LkObj m_header;
  u64   m_size;
  u64   m_capacity;
  u8    m_data[];
} LkSArray;

typedef struct {
  LkObj m_header;
  u64   m_size;
  u64   m_capacity;
  u64   m_length;
  u8    m_data[];
} LkString;

typedef struct {
  LkObj m_header;
  i32   mp_alloc;
  i32   mp_size;
  u64 * mp_d;
} LkMpz;

typedef struct {
  LkObj m_header;
  u64   m_value;
  u64   m_closure;
} LkThunk;

typedef struct {
  LkObj m_header;
  u64   m_value;
  u64   m_imp;
} LkTask;

typedef struct {
  LkObj m_header;
  u64   m_value;
} LkRef;

typedef struct {
  LkObj m_header;
  u64   m_class;
  u64   m_data;
} LkExternal;

typedef struct {
  LkObj m_header;
  u64   m_result;
} LkPromise;

typedef struct {
  C0MultiHeap mh;
  u64 *       del_stack;
  u64         del_len;
  u64         del_cap;
  u64         live_objs;
  u64         live_mpz_limbs;
  u64         oom_drops;
} LkRuntime;

_Static_assert(sizeof(LkObj) == 8, \"LkObj size\");
_Static_assert(offsetof(LkObj, m_rc) == 0, \"LkObj.m_rc\");
_Static_assert(offsetof(LkObj, m_cs_sz) == 4, \"LkObj.m_cs_sz\");
_Static_assert(offsetof(LkObj, m_other) == 6, \"LkObj.m_other\");
_Static_assert(offsetof(LkObj, m_tag) == 7, \"LkObj.m_tag\");

_Static_assert(sizeof(LkCtor) == 8, \"LkCtor size\");
_Static_assert(offsetof(LkCtor, m_objs) == 8, \"LkCtor.m_objs\");

_Static_assert(sizeof(LkClosure) == 24, \"LkClosure size\");
_Static_assert(offsetof(LkClosure, m_fun) == 8, \"LkClosure.m_fun\");
_Static_assert(offsetof(LkClosure, m_arity) == 16, \"LkClosure.m_arity\");
_Static_assert(offsetof(LkClosure, m_num_fixed) == 18, \"LkClosure.m_num_fixed\");
_Static_assert(offsetof(LkClosure, _pad) == 20, \"LkClosure._pad\");
_Static_assert(offsetof(LkClosure, m_objs) == 24, \"LkClosure.m_objs\");

_Static_assert(sizeof(LkArray) == 24, \"LkArray size\");
_Static_assert(offsetof(LkArray, m_size) == 8, \"LkArray.m_size\");
_Static_assert(offsetof(LkArray, m_capacity) == 16, \"LkArray.m_capacity\");
_Static_assert(offsetof(LkArray, m_data) == 24, \"LkArray.m_data\");

_Static_assert(sizeof(LkSArray) == 24, \"LkSArray size\");
_Static_assert(offsetof(LkSArray, m_size) == 8, \"LkSArray.m_size\");
_Static_assert(offsetof(LkSArray, m_capacity) == 16, \"LkSArray.m_capacity\");
_Static_assert(offsetof(LkSArray, m_data) == 24, \"LkSArray.m_data\");

_Static_assert(sizeof(LkString) == 32, \"LkString size\");
_Static_assert(offsetof(LkString, m_size) == 8, \"LkString.m_size\");
_Static_assert(offsetof(LkString, m_capacity) == 16, \"LkString.m_capacity\");
_Static_assert(offsetof(LkString, m_length) == 24, \"LkString.m_length\");
_Static_assert(offsetof(LkString, m_data) == 32, \"LkString.m_data\");

_Static_assert(sizeof(LkMpz) == 24, \"LkMpz size\");
_Static_assert(offsetof(LkMpz, mp_alloc) == 8, \"LkMpz.mp_alloc\");
_Static_assert(offsetof(LkMpz, mp_size) == 12, \"LkMpz.mp_size\");
_Static_assert(offsetof(LkMpz, mp_d) == 16, \"LkMpz.mp_d\");

_Static_assert(sizeof(LkThunk) == 24, \"LkThunk size\");
_Static_assert(offsetof(LkThunk, m_value) == 8, \"LkThunk.m_value\");
_Static_assert(offsetof(LkThunk, m_closure) == 16, \"LkThunk.m_closure\");

_Static_assert(sizeof(LkTask) == 24, \"LkTask size\");
_Static_assert(offsetof(LkTask, m_value) == 8, \"LkTask.m_value\");
_Static_assert(offsetof(LkTask, m_imp) == 16, \"LkTask.m_imp\");

_Static_assert(sizeof(LkRef) == 16, \"LkRef size\");
_Static_assert(offsetof(LkRef, m_value) == 8, \"LkRef.m_value\");

_Static_assert(sizeof(LkExternal) == 24, \"LkExternal size\");
_Static_assert(offsetof(LkExternal, m_class) == 8, \"LkExternal.m_class\");
_Static_assert(offsetof(LkExternal, m_data) == 16, \"LkExternal.m_data\");

_Static_assert(sizeof(LkPromise) == 16, \"LkPromise size\");
_Static_assert(offsetof(LkPromise, m_result) == 8, \"LkPromise.m_result\");

_Static_assert(sizeof(LkRuntime) == 1600, \"LkRuntime size\");
_Static_assert(offsetof(LkRuntime, mh) == 0, \"LkRuntime.mh\");
_Static_assert(offsetof(LkRuntime, del_stack) == 1552, \"LkRuntime.del_stack\");
_Static_assert(offsetof(LkRuntime, del_len) == 1560, \"LkRuntime.del_len\");
_Static_assert(offsetof(LkRuntime, del_cap) == 1568, \"LkRuntime.del_cap\");
_Static_assert(offsetof(LkRuntime, live_objs) == 1576, \"LkRuntime.live_objs\");
_Static_assert(offsetof(LkRuntime, live_mpz_limbs) == 1584, \"LkRuntime.live_mpz_limbs\");
_Static_assert(offsetof(LkRuntime, oom_drops) == 1592, \"LkRuntime.oom_drops\");

#endif
"

lk_c0! lkObjCore "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern void c0_mheap_init(C0MultiHeap *mh);
extern u64 c0_mheap_add_region(C0MultiHeap *mh, u64 base, u64 len);
extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);

void lk_rt_init(LkRuntime *rt) {
  c0_mheap_init(&rt->mh);
  rt->del_stack = (u64 *)0ULL;
  rt->del_len = 0ULL;
  rt->del_cap = 0ULL;
  rt->live_objs = 0ULL;
  rt->live_mpz_limbs = 0ULL;
  rt->oom_drops = 0ULL;
}

u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len) {
  return c0_mheap_add_region(&rt->mh, base, len);
}

u64 lk_rt_reserve_del_stack(LkRuntime *rt, u64 min_cap) {
  u64 cap = rt->del_cap;
  if (min_cap <= cap) {
    return 1ULL;
  }
  if (min_cap > 0x10000000ULL) {
    return 0ULL;
  }
  u64 new_cap = (min_cap < 16ULL) ? 16ULL : min_cap;
  u64 np = c0_mheap_realloc(&rt->mh, (u64)rt->del_stack, new_cap << 3ULL);
  if (np == 0ULL) {
    return 0ULL;
  }
  rt->del_stack = (u64 *)np;
  rt->del_cap = new_cap;
  return 1ULL;
}

void lk_rt_destroy(LkRuntime *rt) {
  u64 ds = (u64)rt->del_stack;
  if (ds != 0ULL) {
    c0_mheap_free(&rt->mh, ds);
    rt->del_stack = (u64 *)0ULL;
    rt->del_len = 0ULL;
    rt->del_cap = 0ULL;
  }
}

u64 lk_box(u64 n) {
  return (n << 1ULL) | 1ULL;
}

u64 lk_unbox(u64 o) {
  return o >> 1ULL;
}

u32 lk_is_scalar(u64 o) {
  return ((o & LK_SCALAR_MASK) == 1ULL) ? 1u : 0u;
}

u32 lk_obj_tag(u64 o) {
  if ((o & LK_SCALAR_MASK) == 1ULL) {
    return (u32)(o >> 1ULL);
  }
  u64 hdr = *(u64 *)o;
  return (u32)((hdr >> 56ULL) & 255ULL);
}

u32 lk_is_persistent(u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 hdr = *(u64 *)o;
  return ((hdr & 0xFFFFFFFFULL) == 0ULL) ? 1u : 0u;
}

u32 lk_is_exclusive(u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 hdr = *(u64 *)o;
  return ((hdr & 0xFFFFFFFFULL) == 1ULL) ? 1u : 0u;
}

u32 lk_is_exclusive_obj(u64 o) {
  if ((o & LK_SCALAR_MASK) != 0ULL) {
    return 1u;
  }
  if (o == 0ULL) {
    return 0u;
  }
  u64 hdr = *(u64 *)o;
  return ((hdr & 0xFFFFFFFFULL) == 1ULL) ? 1u : 0u;
}

u32 lk_is_shared(u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 rc = (*(u64 *)o) & 0xFFFFFFFFULL;
  if (rc > 1ULL && rc <= 0x7FFFFFFFULL) {
    return 1u;
  }
  return 0u;
}

u32 lk_is_mt_or_sticky(u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 rc = (*(u64 *)o) & 0xFFFFFFFFULL;
  return (rc >= 0x80000000ULL) ? 1u : 0u;
}

void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other) {
  u64 cs = (sz == 0u) ? 1ULL : ((sz < 65536u) ? (u64)sz : 65535ULL);
  u64 hdr = (cs << 32ULL) | (((u64)(other & 255u)) << 48ULL) |
            (((u64)(tag & 255u)) << 56ULL);
  *(u64 *)o = hdr;
}

void lk_inc_n(u64 o, u64 n) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL || n == 0ULL) {
    return;
  }
  u64 hdr = *(u64 *)o;
  u64 rc = hdr & 0xFFFFFFFFULL;
  if (rc == 0ULL) {
    return;
  }
  if (rc <= (u64)LK_RC_ST_MAX) {
    u64 new_rc = (u64)LK_RC_STUCK_ST;
    if (n <= (u64)LK_RC_ST_MAX - rc) {
      new_rc = rc + n;
    }
    *(u64 *)o = (hdr & 0xFFFFFFFF00000000ULL) | new_rc;
    return;
  }
  if (rc <= (u64)LK_RC_STICKY) {
    return;
  }
  u64 new_rc = (u64)LK_RC_STICKY;
  if (n < rc - (u64)LK_RC_STICKY) {
    new_rc = rc - n;
  }
  *(u64 *)o = (hdr & 0xFFFFFFFF00000000ULL) | new_rc;
}

void lk_inc(u64 o) {
  lk_inc_n(o, 1ULL);
}

void lk_dec_ref_inline(u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return;
  }
  u64 hdr = *(u64 *)o;
  u64 rc = hdr & 0xFFFFFFFFULL;
  if (rc > 1ULL && rc <= (u64)LK_RC_ST_MAX) {
    *(u64 *)o = (hdr & 0xFFFFFFFF00000000ULL) | (rc - 1ULL);
    return;
  }
  if (rc > (u64)LK_RC_STICKY_DROP && rc < 0xFFFFFFFFULL) {
    *(u64 *)o = (hdr & 0xFFFFFFFF00000000ULL) | (rc + 1ULL);
  }
}

u64 lk_del_push(LkRuntime *rt, u64 o) {
  u64 len = rt->del_len;
  u64 cap = rt->del_cap;
  if (len == cap) {
    u64 new_cap = (cap == 0ULL) ? 16ULL : (cap << 1ULL);
    if (new_cap < cap || new_cap > 0x10000000ULL) {
      rt->oom_drops = rt->oom_drops + 1ULL;
      return 0ULL;
    }
    u64 np = c0_mheap_realloc(&rt->mh, (u64)rt->del_stack, new_cap << 3ULL);
    if (np == 0ULL) {
      rt->oom_drops = rt->oom_drops + 1ULL;
      return 0ULL;
    }
    rt->del_stack = (u64 *)np;
    rt->del_cap = new_cap;
  }
  u64 *stk = rt->del_stack;
  stk[len] = o;
  rt->del_len = len + 1ULL;
  return 1ULL;
}

u64 lk_dec_child(LkRuntime *rt, u64 c) {
  if (c == 0ULL || (c & LK_SCALAR_MASK) != 0ULL) {
    return 1ULL;
  }
  u64 hdr = *(u64 *)c;
  u64 rc = hdr & 0xFFFFFFFFULL;
  if (rc == 0ULL) {
    return 1ULL;
  }
  if (rc == 1ULL || rc == 0xFFFFFFFFULL) {
    if (lk_del_push(rt, c) == 0ULL) {
      *(u64 *)c = (hdr & 0xFFFFFFFF00000000ULL) | (u64)LK_RC_STUCK_ST;
    }
    return 1ULL;
  }
  if (rc <= (u64)LK_RC_ST_MAX) {
    *(u64 *)c = (hdr & 0xFFFFFFFF00000000ULL) | (rc - 1ULL);
    return 1ULL;
  }
  if (rc <= (u64)LK_RC_STICKY_DROP) {
    return 1ULL;
  }
  *(u64 *)c = (hdr & 0xFFFFFFFF00000000ULL) | (rc + 1ULL);
  return 1ULL;
}

u64 lk_drop_children(LkRuntime *rt, u64 cur) {
  u64 hdr = *(u64 *)cur;
  u64 tag = (hdr >> 56ULL) & 255ULL;
  if (tag <= (u64)LK_MAX_CTOR_TAG) {
    u64 n = (hdr >> 48ULL) & 255ULL;
    u64 *objs = (u64 *)(cur + 8ULL);
    u64 i = 0ULL;
    while (i < n) {
      if (lk_dec_child(rt, objs[i]) == 0ULL) {
        return 0ULL;
      }
      objs[i] = 1ULL;
      i = i + 1ULL;
    }
    return 1ULL;
  }
  if (tag == (u64)LK_TAG_ARRAY) {
    u64 n = *(u64 *)(cur + 8ULL);
    u64 *data = (u64 *)(cur + 24ULL);
    u64 i = 0ULL;
    while (i < n) {
      if (lk_dec_child(rt, data[i]) == 0ULL) {
        return 0ULL;
      }
      data[i] = 1ULL;
      i = i + 1ULL;
    }
    return 1ULL;
  }
  if (tag == (u64)LK_TAG_CLOSURE) {
    u64 n = (u64)(*(u16 *)(cur + 18ULL));
    u64 *objs = (u64 *)(cur + 24ULL);
    u64 i = 0ULL;
    while (i < n) {
      if (lk_dec_child(rt, objs[i]) == 0ULL) {
        return 0ULL;
      }
      objs[i] = 1ULL;
      i = i + 1ULL;
    }
    return 1ULL;
  }
  if (tag == (u64)LK_TAG_THUNK) {
    if (lk_dec_child(rt, *(u64 *)(cur + 8ULL)) == 0ULL) {
      return 0ULL;
    }
    *(u64 *)(cur + 8ULL) = 1ULL;
    if (lk_dec_child(rt, *(u64 *)(cur + 16ULL)) == 0ULL) {
      return 0ULL;
    }
    *(u64 *)(cur + 16ULL) = 1ULL;
    return 1ULL;
  }
  if (tag == (u64)LK_TAG_TASK || tag == (u64)LK_TAG_REF ||
      tag == (u64)LK_TAG_PROMISE) {
    if (lk_dec_child(rt, *(u64 *)(cur + 8ULL)) == 0ULL) {
      return 0ULL;
    }
    *(u64 *)(cur + 8ULL) = 1ULL;
    return 1ULL;
  }
  if (tag == (u64)LK_TAG_MPZ) {
    u64 limbs = *(u64 *)(cur + 16ULL);
    if (limbs != 0ULL) {
      c0_mheap_free(&rt->mh, limbs);
      *(u64 *)(cur + 16ULL) = 0ULL;
      rt->live_mpz_limbs = rt->live_mpz_limbs - 1ULL;
    }
    return 1ULL;
  }
  /* ScalarArray, String, StructArray (inline unboxed), External (no C0 finalizer). */
  return 1ULL;
}

u32 lk_dec(LkRuntime *rt, u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 hdr = *(u64 *)o;
  u64 rc = hdr & 0xFFFFFFFFULL;
  if (rc == 0ULL) {
    return 0u;
  }
  if (rc != 1ULL && rc != 0xFFFFFFFFULL) {
    if (rc <= (u64)LK_RC_ST_MAX) {
      *(u64 *)o = (hdr & 0xFFFFFFFF00000000ULL) | (rc - 1ULL);
    } else if (rc > (u64)LK_RC_STICKY_DROP) {
      *(u64 *)o = (hdr & 0xFFFFFFFF00000000ULL) | (rc + 1ULL);
    }
    return 0u;
  }
  u64 cur = o;
  while (1) {
    (void)lk_drop_children(rt, cur);
    *(u64 *)cur = 0ULL;
    c0_mheap_free(&rt->mh, cur);
    rt->live_objs = rt->live_objs - 1ULL;
    u64 rem = rt->del_len;
    if (rem == 0ULL) {
      return 1u;
    }
    rem = rem - 1ULL;
    rt->del_len = rem;
    cur = rt->del_stack[rem];
  }
}
"

lk_c0! lkObjCtor "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern u32 lk_dec(LkRuntime *rt, u64 o);

u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz) {
  if (tag > LK_MAX_CTOR_TAG || num_objs > LK_MAX_CTOR_NUM_OBJS ||
      scalar_sz > LK_MAX_CTOR_SCALARS_SIZE) {
    return 0ULL;
  }
  u64 raw = 8ULL + (((u64)num_objs) << 3ULL) + (u64)scalar_sz;
  u64 aligned = (raw + 7ULL) & (~7ULL);
  u64 p = c0_mheap_malloc(&rt->mh, aligned);
  if (p == 0ULL) {
    return 0ULL;
  }
  if (aligned > raw) {
    *(u64 *)(p + aligned - 8ULL) = 0ULL;
  }
  u64 cs = (aligned < 65536ULL) ? aligned : 0ULL;
  u64 hdr = 1ULL | (cs << 32ULL) | (((u64)num_objs) << 48ULL) |
            (((u64)tag) << 56ULL);
  *(u64 *)p = hdr;
  u64 *objs = (u64 *)(p + 8ULL);
  u64 i = 0ULL;
  u64 n = (u64)num_objs;
  while (i < n) {
    objs[i] = 1ULL;
    i = i + 1ULL;
  }
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u32 lk_ctor_num_objs(u64 o) {
  return (u32)(((*(u64 *)o) >> 48ULL) & 255ULL);
}

void lk_ctor_set_tag(u64 o, u32 new_tag) {
  if (new_tag > LK_MAX_CTOR_TAG) {
    return;
  }
  u64 hdr = *(u64 *)o;
  *(u64 *)o = (hdr & 0x00FFFFFFFFFFFFFFULL) | (((u64)new_tag) << 56ULL);
}

u64 lk_ctor_get(u64 o, u32 i) {
  return *(u64 *)(o + 8ULL + (((u64)i) << 3ULL));
}

void lk_ctor_set(u64 o, u32 i, u64 v) {
  *(u64 *)(o + 8ULL + (((u64)i) << 3ULL)) = v;
}

void lk_ctor_release(LkRuntime *rt, u64 o, u32 i) {
  u64 slot = o + 8ULL + (((u64)i) << 3ULL);
  u64 old = *(u64 *)slot;
  *(u64 *)slot = 1ULL;
  (void)lk_dec(rt, old);
}

u32 lk_ctor_get_uint8(u64 o, u32 off) {
  return (u32)(*(u8 *)(o + 8ULL + (u64)off));
}

void lk_ctor_set_uint8(u64 o, u32 off, u32 v) {
  *(u8 *)(o + 8ULL + (u64)off) = (u8)(v & 255u);
}

u32 lk_ctor_get_uint16(u64 o, u32 off) {
  return (u32)(*(u16 *)(o + 8ULL + (u64)off));
}

void lk_ctor_set_uint16(u64 o, u32 off, u32 v) {
  *(u16 *)(o + 8ULL + (u64)off) = (u16)(v & 65535u);
}

u32 lk_ctor_get_uint32(u64 o, u32 off) {
  return *(u32 *)(o + 8ULL + (u64)off);
}

void lk_ctor_set_uint32(u64 o, u32 off, u32 v) {
  *(u32 *)(o + 8ULL + (u64)off) = v;
}

u64 lk_ctor_get_uint64(u64 o, u32 off) {
  return *(u64 *)(o + 8ULL + (u64)off);
}

void lk_ctor_set_uint64(u64 o, u32 off, u64 v) {
  *(u64 *)(o + 8ULL + (u64)off) = v;
}

u64 lk_ctor_get_usize(u64 o, u32 i) {
  return *(u64 *)(o + 8ULL + (((u64)i) << 3ULL));
}

void lk_ctor_set_usize(u64 o, u32 i, u64 v) {
  *(u64 *)(o + 8ULL + (((u64)i) << 3ULL)) = v;
}

u64 lk_expr_data(u64 o) {
  u64 num_objs = ((*(u64 *)o) >> 48ULL) & 255ULL;
  return *(u64 *)(o + 8ULL + (num_objs << 3ULL));
}
"

lk_c0! lkObjNonCtor "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);

u64 lk_alloc_closure(LkRuntime *rt, u64 fun, u32 arity, u32 num_fixed) {
  if (arity == 0u || num_fixed >= arity || arity > 65535u) {
    return 0ULL;
  }
  u64 total = 24ULL + (((u64)num_fixed) << 3ULL);
  u64 p = c0_mheap_malloc(&rt->mh, total);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (((u64)LK_TAG_CLOSURE) << 56ULL);
  LkClosure *c = (LkClosure *)p;
  c->m_fun = fun;
  c->m_arity = (u16)arity;
  c->m_num_fixed = (u16)num_fixed;
  c->_pad = 0u;
  u64 *objs = (u64 *)(p + 24ULL);
  u64 i = 0ULL;
  u64 n = (u64)num_fixed;
  while (i < n) {
    objs[i] = 1ULL;
    i = i + 1ULL;
  }
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u64 lk_closure_get(u64 o, u32 i) {
  return *(u64 *)(o + 24ULL + (((u64)i) << 3ULL));
}

void lk_closure_set(u64 o, u32 i, u64 v) {
  *(u64 *)(o + 24ULL + (((u64)i) << 3ULL)) = v;
}

u64 lk_alloc_array(LkRuntime *rt, u64 sz, u64 cap) {
  if (sz > cap || cap > 0x10000000ULL) {
    return 0ULL;
  }
  u64 total = 24ULL + (cap << 3ULL);
  u64 p = c0_mheap_malloc(&rt->mh, total);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (((u64)LK_TAG_ARRAY) << 56ULL);
  LkArray *a = (LkArray *)p;
  a->m_size = sz;
  a->m_capacity = cap;
  u64 *data = (u64 *)(p + 24ULL);
  u64 i = 0ULL;
  while (i < sz) {
    data[i] = 1ULL;
    i = i + 1ULL;
  }
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u64 lk_array_size(u64 o) {
  return *(u64 *)(o + 8ULL);
}

u64 lk_array_capacity(u64 o) {
  return *(u64 *)(o + 16ULL);
}

u64 lk_array_get(u64 o, u64 i) {
  return *(u64 *)(o + 24ULL + (i << 3ULL));
}

void lk_array_set(u64 o, u64 i, u64 v) {
  *(u64 *)(o + 24ULL + (i << 3ULL)) = v;
}

/* Caller-exclusive in-place linear mark (matches upstream `lean_array_mark_linear_core`;
   no exclusivity copy — caller must guarantee unique ownership). */
void lk_array_mark_linear(u64 o) {
  u64 hdr = *(u64 *)o;
  *(u64 *)o = hdr | (((u64)LK_LINEAR_MARK_MASK) << 48ULL);
}

u32 lk_array_is_marked_linear(u64 o) {
  u64 oth = ((*(u64 *)o) >> 48ULL) & 255ULL;
  return ((oth & (u64)LK_LINEAR_MARK_MASK) != 0ULL) ? 1u : 0u;
}

u64 lk_alloc_sarray(LkRuntime *rt, u32 elem_sz, u64 sz, u64 cap) {
  if (elem_sz >= LK_LINEAR_MARK_MASK || sz > cap || cap > 0x10000000ULL) {
    return 0ULL;
  }
  u64 bytes = ((u64)elem_sz) * cap;
  u64 total = 24ULL + bytes;
  u64 p = c0_mheap_malloc(&rt->mh, total);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (((u64)elem_sz) << 48ULL) |
              (((u64)LK_TAG_SCALAR_ARRAY) << 56ULL);
  LkSArray *sa = (LkSArray *)p;
  sa->m_size = sz;
  sa->m_capacity = cap;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u32 lk_sarray_elem_size(u64 o) {
  u64 oth = ((*(u64 *)o) >> 48ULL) & 255ULL;
  return (u32)(oth & 0x7FULL);
}

u64 lk_sarray_size(u64 o) {
  return *(u64 *)(o + 8ULL);
}

u64 lk_sarray_capacity(u64 o) {
  return *(u64 *)(o + 16ULL);
}

/* Caller-exclusive in-place linear mark (matches upstream `lean_sarray_mark_linear_core`;
   no exclusivity copy — caller must guarantee unique ownership). */
void lk_sarray_mark_linear(u64 o) {
  u64 hdr = *(u64 *)o;
  *(u64 *)o = hdr | (((u64)LK_LINEAR_MARK_MASK) << 48ULL);
}

u32 lk_sarray_is_marked_linear(u64 o) {
  u64 oth = ((*(u64 *)o) >> 48ULL) & 255ULL;
  return ((oth & (u64)LK_LINEAR_MARK_MASK) != 0ULL) ? 1u : 0u;
}

/* Valid UTF-8 scalar-value count (counts non-continuation bytes `!= 0x80..0xBF`;
   matches upstream `lean_utf8_n_strlen` on well-formed UTF-8 inputs). */
u64 lk_utf8_strlen(u8 *s, u64 byte_len) {
  u64 i = 0ULL;
  u64 count = 0ULL;
  while (i < byte_len) {
    u32 b = (u32)s[i];
    if ((b & 0xC0u) != 0x80u) {
      count = count + 1ULL;
    }
    i = i + 1ULL;
  }
  return count;
}

u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len) {
  if (sz == 0ULL || sz > cap || cap > 0x10000000ULL) {
    return 0ULL;
  }
  u64 total = 32ULL + cap;
  u64 p = c0_mheap_malloc(&rt->mh, total);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (((u64)LK_TAG_STRING) << 56ULL);
  LkString *st = (LkString *)p;
  st->m_size = sz;
  st->m_capacity = cap;
  st->m_length = utf8_len;
  *(u8 *)(p + 32ULL + sz - 1ULL) = (u8)0u;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

/* [DIV-EXN] Matches upstream `lean_mk_string_from_bytes_unchecked` (`object.cpp:2170-2172`):
   skips `validate_utf8` + lossy U+FFFD recovery (assumes well-formed UTF-8 input, as upheld by
   all kernel static ASCII literals and validated `.olean` imports). Returns `0ULL` on OOM. */
u64 lk_mk_string_from_bytes(LkRuntime *rt, u8 *src, u64 byte_len) {
  if (byte_len >= 0x10000000ULL) {
    return 0ULL;
  }
  u64 utf8_len = lk_utf8_strlen(src, byte_len);
  u64 sz = byte_len + 1ULL;
  u64 p = lk_alloc_string(rt, sz, sz, utf8_len);
  if (p == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(p + 32ULL);
  u64 i = 0ULL;
  while (i < byte_len) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  dst[byte_len] = (u8)0u;
  return p;
}

u64 lk_string_size(u64 o) {
  return *(u64 *)(o + 8ULL);
}

u64 lk_string_capacity(u64 o) {
  return *(u64 *)(o + 16ULL);
}

u64 lk_string_len(u64 o) {
  return *(u64 *)(o + 24ULL);
}

u32 lk_string_byte_at(u64 o, u64 i) {
  return (u32)(*(u8 *)(o + 32ULL + i));
}

u64 lk_alloc_thunk(LkRuntime *rt, u64 val, u64 cls) {
  u64 p = c0_mheap_malloc(&rt->mh, 24ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_THUNK) << 56ULL);
  LkThunk *t = (LkThunk *)p;
  t->m_value = val;
  t->m_closure = cls;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u64 lk_alloc_task(LkRuntime *rt, u64 val, u64 imp) {
  u64 p = c0_mheap_malloc(&rt->mh, 24ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_TASK) << 56ULL);
  LkTask *t = (LkTask *)p;
  t->m_value = val;
  t->m_imp = imp;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u64 lk_alloc_ref(LkRuntime *rt, u64 val) {
  u64 p = c0_mheap_malloc(&rt->mh, 16ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (16ULL << 32ULL) | (((u64)LK_TAG_REF) << 56ULL);
  LkRef *r = (LkRef *)p;
  r->m_value = val;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u64 lk_alloc_external(LkRuntime *rt, u64 cls, u64 data) {
  u64 p = c0_mheap_malloc(&rt->mh, 24ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_EXTERNAL) << 56ULL);
  LkExternal *e = (LkExternal *)p;
  e->m_class = cls;
  e->m_data = data;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}

u64 lk_alloc_promise(LkRuntime *rt, u64 res) {
  u64 p = c0_mheap_malloc(&rt->mh, 16ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  *(u64 *)p = 1ULL | (16ULL << 32ULL) | (((u64)LK_TAG_PROMISE) << 56ULL);
  LkPromise *pr = (LkPromise *)p;
  pr->m_result = res;
  rt->live_objs = rt->live_objs + 1ULL;
  return p;
}
"

/-- All `LkObj` runtime functions (`21` core + `17` ctor + `28` non-ctor = `66` functions). -/
@[expose] def lkObj_fns : List Fn :=
  lkObjCore_fns ++ lkObjCtor_fns ++ lkObjNonCtor_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `C0MultiHeap` (`35` fns) + `LeanObj` (`66` fns). -/
@[expose] def lkLeanObjMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkObj_fns, externs := [], exits := [] }

end

#guard lkObjCore_fns.length == 21
#guard lkObjCtor_fns.length == 17
#guard lkObjNonCtor_fns.length == 28
#guard lkObj_fns.length == 66
#guard lkLeanObjMod.fns.length == 101
#guard (lkLeanObjMod.fns.map Fn.name).eraseDups.length == 101
#guard lkLeanObjMod.checkAcyclic == true
#guard lkLeanObjMod.fns.all (fun f => f.as.length <= 4)

public section

theorem lkLeanObjMod_checkAcyclic : lkLeanObjMod.checkAcyclic = true := by t_kernel_rfl

theorem lkObjCore_fns_wf : ∀ f ∈ lkObjCore_fns, f.Wf := by
  intro f hf
  simp only [lkObjCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_rt_init_wf
  · exact lk_rt_add_region_wf
  · exact lk_rt_reserve_del_stack_wf
  · exact lk_rt_destroy_wf
  · exact lk_box_wf
  · exact lk_unbox_wf
  · exact lk_is_scalar_wf
  · exact lk_obj_tag_wf
  · exact lk_is_persistent_wf
  · exact lk_is_exclusive_wf
  · exact lk_is_exclusive_obj_wf
  · exact lk_is_shared_wf
  · exact lk_is_mt_or_sticky_wf
  · exact lk_set_non_heap_header_wf
  · exact lk_inc_n_wf
  · exact lk_inc_wf
  · exact lk_dec_ref_inline_wf
  · exact lk_del_push_wf
  · exact lk_dec_child_wf
  · exact lk_drop_children_wf
  · exact lk_dec_wf

theorem lkObjCtor_fns_wf : ∀ f ∈ lkObjCtor_fns, f.Wf := by
  intro f hf
  simp only [lkObjCtor_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_alloc_ctor_wf
  · exact lk_ctor_num_objs_wf
  · exact lk_ctor_set_tag_wf
  · exact lk_ctor_get_wf
  · exact lk_ctor_set_wf
  · exact lk_ctor_release_wf
  · exact lk_ctor_get_uint8_wf
  · exact lk_ctor_set_uint8_wf
  · exact lk_ctor_get_uint16_wf
  · exact lk_ctor_set_uint16_wf
  · exact lk_ctor_get_uint32_wf
  · exact lk_ctor_set_uint32_wf
  · exact lk_ctor_get_uint64_wf
  · exact lk_ctor_set_uint64_wf
  · exact lk_ctor_get_usize_wf
  · exact lk_ctor_set_usize_wf
  · exact lk_expr_data_wf

theorem lkObjNonCtor_fns_wf : ∀ f ∈ lkObjNonCtor_fns, f.Wf := by
  intro f hf
  simp only [lkObjNonCtor_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_alloc_closure_wf
  · exact lk_closure_get_wf
  · exact lk_closure_set_wf
  · exact lk_alloc_array_wf
  · exact lk_array_size_wf
  · exact lk_array_capacity_wf
  · exact lk_array_get_wf
  · exact lk_array_set_wf
  · exact lk_array_mark_linear_wf
  · exact lk_array_is_marked_linear_wf
  · exact lk_alloc_sarray_wf
  · exact lk_sarray_elem_size_wf
  · exact lk_sarray_size_wf
  · exact lk_sarray_capacity_wf
  · exact lk_sarray_mark_linear_wf
  · exact lk_sarray_is_marked_linear_wf
  · exact lk_utf8_strlen_wf
  · exact lk_alloc_string_wf
  · exact lk_mk_string_from_bytes_wf
  · exact lk_string_size_wf
  · exact lk_string_capacity_wf
  · exact lk_string_len_wf
  · exact lk_string_byte_at_wf
  · exact lk_alloc_thunk_wf
  · exact lk_alloc_task_wf
  · exact lk_alloc_ref_wf
  · exact lk_alloc_external_wf
  · exact lk_alloc_promise_wf

theorem lkObj_fns_wf : ∀ f ∈ lkObj_fns, f.Wf := by
  intro f hf
  simp only [lkObj_fns, List.mem_append] at hf
  rcases hf with (hc | hct) | hnc
  · exact lkObjCore_fns_wf f hc
  · exact lkObjCtor_fns_wf f hct
  · exact lkObjNonCtor_fns_wf f hnc

theorem lkLeanObjMod_wf : ∀ f ∈ lkLeanObjMod.fns, f.Wf := by
  intro f hf
  simp only [lkLeanObjMod, List.mem_append] at hf
  rcases hf with hm | ho
  · exact c0MultiHeapMod_wf f hm
  · exact lkObj_fns_wf f ho

end

end LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
