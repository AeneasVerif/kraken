/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

/-!
# Read-Only `lean_object*` ABI Header & `SizedBytes` Codec (`Accel/Hook/Codec`)

Defines `c0_header! "lk_accel_hook.h"` matching Lean `4.37.0-nightly-2026-11-08` `lean.h` LP64
layouts byte-for-byte, plus:
1. **Strictly read-only `lean_object*` primitives (`lkHookCodec`)**:
   - Zero `lk_inc`, zero `lk_dec`, zero heap writes, zero allocator calls (`m_rc == 0` persistent,
     ST `> 0`, and MT/sticky `< 0` safe).
   - Validated signed `LkMpz` inspection (`mp_size > 0 && mp_alloc >= mp_size && mp_d != 0 &&
     mp_d[mp_size - 1] != 0`), exact `Nat` equality & `u64` extraction, and exact `SizedBytes`
     (`encodeBytesNat`) length / byte-buffer / 64-bit-word decoders failing closed on malformed
     sentinels, negative/zero `mp_size`, or buffer overflow.
2. **Separate `LK-3c`-only `C0MultiHeap` marshalers (`lkHookC0Marshal`)**:
   - Constructs fresh `(rc, outBuf) : Nat × Nat` (`Prod.mk` of canonical `LkNat`s) inside a
     LeanQbe-owned `C0MultiHeap`, kept strictly separate from the upstream read-only hook
     entrypoint (which writes plain `LkHookOut` + caller `u8 *out_buf` and NEVER returns a
     `C0MultiHeap`-allocated `lean_object*` to upstream Lean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Accel.Hook

public section

c0_header! "lk_accel_hook.h" "
#ifndef LK_ACCEL_HOOK_H
#define LK_ACCEL_HOOK_H

/* Exact Lean 4.37.0 lean.h header/tag constants (matches Runtime/LeanObj lk_lean_obj.h). */
#define LK_H_MAX_CTOR_TAG         243u
#define LK_H_TAG_ARRAY            246u
#define LK_H_TAG_STRING           249u
#define LK_H_TAG_MPZ              250u
#define LK_H_TAG_THUNK            251u
#define LK_H_TAG_RESERVED         255u
#define LK_H_SCALAR_MASK          1ULL
#define LK_H_MAX_SMALL_NAT        0x7FFFFFFFFFFFFFFFULL

typedef struct {
  i32 m_rc;
  u16 m_cs_sz;
  u8  m_other;
  u8  m_tag;
} LkHookObj;

typedef struct {
  LkHookObj m_header;
  u64       m_size;
  u64       m_capacity;
  u64       m_data[];
} LkHookArray;

typedef struct {
  LkHookObj m_header;
  u64       m_size;
  u64       m_capacity;
  u64       m_length;
  u8        m_data[];
} LkHookString;

typedef struct {
  LkHookObj m_header;
  i32       mp_alloc;
  i32       mp_size;
  u64 *     mp_d;
} LkHookMpz;

typedef struct {
  LkHookObj m_header;
  u64       m_value;
  u64       m_closure;
} LkHookThunk;

/* Lean 4.37.0 Expr tags (0..11) and Expr.Data bit layout */
#define LK_H_EXPR_BVAR            0u
#define LK_H_EXPR_FVAR            1u
#define LK_H_EXPR_MVAR            2u
#define LK_H_EXPR_SORT            3u
#define LK_H_EXPR_CONST           4u
#define LK_H_EXPR_APP             5u
#define LK_H_EXPR_LAM             6u
#define LK_H_EXPR_FORALLE         7u
#define LK_H_EXPR_LETE            8u
#define LK_H_EXPR_LIT             9u
#define LK_H_EXPR_MDATA           10u
#define LK_H_EXPR_PROJ            11u

#define LK_H_LIT_NAT              0u
#define LK_H_LIT_STR              1u

/* Bits 40..63 of Expr.Data: hasFVar[40], hasExprMVar[41], hasLevelMVar[42],
 * hasLevelParam[43], looseBVarRange[44..63]. Ground iff (data & mask) == 0. */
#define LK_EXPR_NON_GROUND_MASK   0xFFFFFF0000000000ULL

/* Name / List / Option / Prod tags and offsets */
#define LK_H_NAME_ANON            1ULL
#define LK_H_NAME_STR             1u
#define LK_H_NAME_NUM             2u
#define LK_H_NAME_HASH_OFF        16u
#define LK_H_NAME_ANON_HASH       1723ULL

#define LK_H_LIST_NIL             1ULL
#define LK_H_LIST_CONS            1u
#define LK_H_OPT_NONE             1ULL
#define LK_H_OPT_SOME             1u

/* Lean 4.37.0 Level tags (0..5) */
#define LK_H_LVL_ZERO             0u
#define LK_H_LVL_SUCC             1u
#define LK_H_LVL_MAX              2u
#define LK_H_LVL_IMAX             3u
#define LK_H_LVL_PARAM            4u
#define LK_H_LVL_MVAR             5u

/* Lean 4.37.0 Kernel.Environment / ConstMap / PHashMap / ImportedTree / ConstTrie */
#define LK_H_ENV_CONSTANTS_IDX    0u
#define LK_H_CMAP_IMPORTED_IDX    0u
#define LK_H_CMAP_LOCAL_IDX       1u

#define LK_H_PHM_NODE_ENTRIES     0u
#define LK_H_PHM_NODE_COLLISION   1u
#define LK_H_PHM_ENTRY_VAL        0u
#define LK_H_PHM_ENTRY_REF        1u
#define LK_H_PHM_ENTRY_NULL       2u
#define LK_H_PHM_SHIFT            5ULL
#define LK_H_PHM_MASK             31ULL
#define LK_H_PHM_MAX_DEPTH        13u

#define LK_H_ITREE_MOD            0u
#define LK_H_ITREE_MERGED         1u
#define LK_H_ITREE_LAZY           2u
#define LK_H_CTRIE_LEAF           0u
#define LK_H_CTRIE_INNER          1u
#define LK_H_CTRIE_NODE           2u
#define LK_H_MAX_NAME_DEPTH       64u

/* Lean 4.37.0 ConstantInfo tags (0..7) and exact LP64 scalar offsets from m_objs */
#define LK_CINFO_AXIOM            0u
#define LK_CINFO_DEFN             1u
#define LK_CINFO_THM              2u
#define LK_CINFO_OPAQUE           3u
#define LK_CINFO_QUOT             4u
#define LK_CINFO_INDUCT           5u
#define LK_CINFO_CTOR             6u
#define LK_CINFO_REC              7u

#define LK_DEF_SAFETY_UNSAFE      0u
#define LK_DEF_SAFETY_SAFE        1u
#define LK_DEF_SAFETY_PARTIAL     2u
#define LK_H_RHINTS_REGULAR       2u

/* Lean ABI version selector: 0 = 4.37.0, 1 = 4.38.0+ (default).
 * 4.37.0 InductiveVal has 3 scalar bools (+48..+50): isRec, isUnsafe, isReflexive.
 * 4.38.0 InductiveVal has 7 scalar bools (+48..+54): isRec, isUnsafe, isImpredicative,
 * isK, hasProjections, hasEta, hasLargeElim. */
#ifndef LK_LEAN_ABI_4_38
#define LK_LEAN_ABI_4_38          1
#endif

#define LK_AXIOM_IS_UNSAFE_OFF    8u
#define LK_DEFN_SAFETY_OFF        32u
#define LK_INDUCT_IS_REC_OFF      48u
#define LK_INDUCT_IS_UNSAFE_OFF   49u
#if LK_LEAN_ABI_4_38
#define LK_INDUCT_IS_IMPRED_OFF   50u
#define LK_INDUCT_IS_K_OFF        51u
#define LK_INDUCT_HAS_PROJS_OFF   52u
#define LK_INDUCT_HAS_ETA_OFF     53u
#define LK_INDUCT_HAS_LARGE_OFF   54u
#else
#define LK_INDUCT_IS_REFL_OFF     50u
#endif
#define LK_CTOR_IS_UNSAFE_OFF     40u
#define LK_REC_K_OFF              56u
#define LK_REC_IS_UNSAFE_OFF      57u
#ifndef LK_QUOTVAL_KIND_OFF
#define LK_QUOTVAL_KIND_OFF       8u
#endif

/* EnvPinned entry kinds */
#define LK_PIN_KIND_THM_OR_STUB   0u
#define LK_PIN_KIND_DEFN          1u
#define LK_PIN_KIND_INDUCT        2u
#define LK_PIN_KIND_CTOR          3u
#define LK_PIN_KIND_REC           4u
#define LK_PIN_KIND_QUOT          5u

/* Trigger recognition & error codes (only Kernel_0-reducible runSafeLqb0!) */
#define LK_TRIG_NONE              0u
#define LK_TRIG_RUN_SAFE_LQB0     1u

#define LK_HOOK_ERR_OK            0u
#define LK_HOOK_ERR_NOT_TRIGGER   1u
#define LK_HOOK_ERR_NON_GROUND    2u
#define LK_HOOK_ERR_ENV_UNPINNED  3u
#define LK_HOOK_ERR_BAD_NAT       4u
#define LK_HOOK_ERR_BAD_PROG      5u
#define LK_HOOK_ERR_BUF_OVERFLOW  6u
#define LK_HOOK_ERR_RUNNER_FAIL   7u

/* LQB0 ABI limits (LQBA magic = 0x4142514C LE) */
#define LK_LQB0_MAGIC             0x4142514Cu
#define LK_LQB0_MAX_BUF_LEN       134217728ULL
#define LK_LQB0_MAX_ARENA_LEN     268435456ULL
#define LK_LQB0_MAX_DEPTH         256ULL
#define LK_LQB0_MAX_REGS          255ULL
#define LK_LQB0_ABI_NUM_ARGS      6ULL

typedef struct {
  u64 name_obj;
  u64 expected_cinfo;
  u32 pin_kind;
  u32 _pad;
  u64 _reserved;
} LkPinEntry;

typedef struct {
  u32 kind;
  u32 _pad;
  u64 prog_nat;
  u64 inbuf_nat;
  u64 scr_len;
  u64 fuel;
  u64 _reserved;
} LkHookTrigger;

typedef struct {
  u32 ok;
  u32 err_code;
  u64 rc;
  u64 out_len;
  u64 _reserved;
} LkHookOut;

typedef struct {
  u64 * pairs;
  u64   cap_pairs;
  u64   max_steps;
} LkHookWorklist;

typedef struct {
  u64          run_safe_lqb0_name;
  LkPinEntry * pins;
  u64          num_pins;
} LkHookConfig;

typedef struct {
  u8 *          prog_buf;
  u64           prog_cap;
  u64           prog_len;
  u8 *          in_buf;
  u64           in_cap;
  u64           in_len;
  u8 *          work_buf;
  u64           work_cap;
  u64           cfg_scr_len;
  u64           cfg_fuel;
  u64           cfg_work_len;
  u64           out_off;
  LkHookTrigger trig;
} LkLqb0Scratch;

_Static_assert(sizeof(LkHookObj) == 8, \"LkHookObj size\");
_Static_assert(offsetof(LkHookObj, m_rc) == 0, \"LkHookObj.m_rc\");
_Static_assert(offsetof(LkHookObj, m_cs_sz) == 4, \"LkHookObj.m_cs_sz\");
_Static_assert(offsetof(LkHookObj, m_other) == 6, \"LkHookObj.m_other\");
_Static_assert(offsetof(LkHookObj, m_tag) == 7, \"LkHookObj.m_tag\");

_Static_assert(sizeof(LkHookArray) == 24, \"LkHookArray size\");
_Static_assert(offsetof(LkHookArray, m_size) == 8, \"LkHookArray.m_size\");
_Static_assert(offsetof(LkHookArray, m_data) == 24, \"LkHookArray.m_data\");

_Static_assert(sizeof(LkHookString) == 32, \"LkHookString size\");
_Static_assert(offsetof(LkHookString, m_size) == 8, \"LkHookString.m_size\");
_Static_assert(offsetof(LkHookString, m_data) == 32, \"LkHookString.m_data\");

_Static_assert(sizeof(LkHookMpz) == 24, \"LkHookMpz size\");
_Static_assert(offsetof(LkHookMpz, mp_alloc) == 8, \"LkHookMpz.mp_alloc\");
_Static_assert(offsetof(LkHookMpz, mp_size) == 12, \"LkHookMpz.mp_size\");
_Static_assert(offsetof(LkHookMpz, mp_d) == 16, \"LkHookMpz.mp_d\");

_Static_assert(sizeof(LkHookThunk) == 24, \"LkHookThunk size\");
_Static_assert(offsetof(LkHookThunk, m_value) == 8, \"LkHookThunk.m_value\");
_Static_assert(offsetof(LkHookThunk, m_closure) == 16, \"LkHookThunk.m_closure\");

_Static_assert(sizeof(LkPinEntry) == 32, \"LkPinEntry size\");
_Static_assert(sizeof(LkHookTrigger) == 48, \"LkHookTrigger size\");
_Static_assert(sizeof(LkHookOut) == 32, \"LkHookOut size\");
_Static_assert(sizeof(LkHookWorklist) == 24, \"LkHookWorklist size\");
_Static_assert(sizeof(LkHookConfig) == 24, \"LkHookConfig size\");
_Static_assert(sizeof(LkLqb0Scratch) == 144, \"LkLqb0Scratch size\");

#endif
"

lk_hook_c0! lkHookCodec "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

u32 lk_ro_is_scalar(u64 o) {
  return ((o & LK_H_SCALAR_MASK) == 1ULL) ? 1u : 0u;
}

u32 lk_ro_is_ptr(u64 o) {
  if (o == 0ULL) {
    return 0u;
  }
  return ((o & LK_H_SCALAR_MASK) == 0ULL) ? 1u : 0u;
}

u32 lk_ro_obj_tag(u64 o) {
  if ((o & LK_H_SCALAR_MASK) == 1ULL) {
    return (u32)(o >> 1ULL);
  }
  if (o == 0ULL) {
    return LK_H_TAG_RESERVED;
  }
  u64 hdr = *(u64 *)o;
  return (u32)((hdr >> 56ULL) & 255ULL);
}

u32 lk_ro_ctor_num_objs(u64 o) {
  if (lk_ro_is_ptr(o) == 0u) {
    return 0u;
  }
  u64 hdr = *(u64 *)o;
  return (u32)((hdr >> 48ULL) & 255ULL);
}

u64 lk_ro_ctor_get(u64 o, u32 i) {
  u64 addr = o + 8ULL + (((u64)i) << 3ULL);
  return *(u64 *)addr;
}

u32 lk_ro_ctor_get_u8(u64 o, u32 off) {
  u64 addr = o + 8ULL + (u64)off;
  return (u32)(*(u8 *)addr);
}

u64 lk_ro_ctor_get_u64(u64 o, u32 off) {
  u64 addr = o + 8ULL + (u64)off;
  return *(u64 *)addr;
}

u32 lk_ro_mpz_valid(u64 o) {
  if (lk_ro_is_ptr(o) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(o) != LK_H_TAG_MPZ) {
    return 0u;
  }
  LkHookMpz *mpz = (LkHookMpz *)o;
  i32 alloc = mpz->mp_alloc;
  i32 sz = mpz->mp_size;
  if (sz <= 0) {
    return 0u;
  }
  if (alloc < sz) {
    return 0u;
  }
  u64 *limbs = mpz->mp_d;
  if ((u64)limbs == 0ULL) {
    return 0u;
  }
  u64 top = limbs[(u64)(sz - 1)];
  if (top == 0ULL) {
    return 0u;
  }
  return 1u;
}

u32 lk_ro_nat_to_u64(u64 o, u64 *out) {
  if ((o & LK_H_SCALAR_MASK) == 1ULL) {
    *out = o >> 1ULL;
    return 1u;
  }
  if (lk_ro_mpz_valid(o) == 0u) {
    return 0u;
  }
  LkHookMpz *mpz = (LkHookMpz *)o;
  if (mpz->mp_size != 1) {
    return 0u;
  }
  u64 v = mpz->mp_d[0ULL];
  if (v <= LK_H_MAX_SMALL_NAT) {
    return 0u;
  }
  *out = v;
  return 1u;
}

u32 lk_ro_nat_eq(u64 a, u64 b) {
  if (a == b) {
    if ((a & LK_H_SCALAR_MASK) == 1ULL) {
      return 1u;
    }
    return lk_ro_mpz_valid(a);
  }
  u32 sa = lk_ro_is_scalar(a);
  u32 sb = lk_ro_is_scalar(b);
  if (sa != 0u || sb != 0u) {
    return 0u;
  }
  if (lk_ro_mpz_valid(a) == 0u || lk_ro_mpz_valid(b) == 0u) {
    return 0u;
  }
  LkHookMpz *ma = (LkHookMpz *)a;
  LkHookMpz *mb = (LkHookMpz *)b;
  if (ma->mp_size != mb->mp_size) {
    return 0u;
  }
  u64 n = (u64)ma->mp_size;
  u64 i = 0ULL;
  while (i < n) {
    if (ma->mp_d[i] != mb->mp_d[i]) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_ro_string_eq(u64 a, u64 b) {
  if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(a) != LK_H_TAG_STRING || lk_ro_obj_tag(b) != LK_H_TAG_STRING) {
    return 0u;
  }
  if (a == b) {
    return 1u;
  }
  LkHookString *sa = (LkHookString *)a;
  LkHookString *sb = (LkHookString *)b;
  if (sa->m_size != sb->m_size) {
    return 0u;
  }
  u64 n = sa->m_size;
  u8 *da = (u8 *)(a + 32ULL);
  u8 *db = (u8 *)(b + 32ULL);
  u64 i = 0ULL;
  while (i < n) {
    if (da[i] != db[i]) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_ro_top_sentinel_rem(u64 top, u64 *out_rem) {
  if (top == 0ULL) {
    return 0u;
  }
  u64 rem = 7ULL;
  while (rem > 0ULL) {
    u64 sh = rem << 3ULL;
    u64 hi = top >> sh;
    if (hi != 0ULL) {
      if (hi != 1ULL) {
        return 0u;
      }
      *out_rem = rem;
      return 1u;
    }
    rem = rem - 1ULL;
  }
  if (top != 1ULL) {
    return 0u;
  }
  *out_rem = 0ULL;
  return 1u;
}

u32 lk_ro_sized_bytes_len(u64 o, u64 *out_len) {
  if ((o & LK_H_SCALAR_MASK) == 1ULL) {
    u64 v = o >> 1ULL;
    return lk_ro_top_sentinel_rem(v, out_len);
  }
  if (lk_ro_mpz_valid(o) == 0u) {
    return 0u;
  }
  LkHookMpz *mpz = (LkHookMpz *)o;
  u64 nlimbs = (u64)mpz->mp_size;
  if (nlimbs > (LK_LQB0_MAX_ARENA_LEN >> 3ULL)) {
    return 0u;
  }
  u64 top = mpz->mp_d[nlimbs - 1ULL];
  if (lk_ro_top_sentinel_rem(top, out_len) == 0u) {
    return 0u;
  }
  u64 rem = *out_len;
  u64 blen = ((nlimbs - 1ULL) << 3ULL) + rem;
  if (blen >= LK_LQB0_MAX_ARENA_LEN) {
    return 0u;
  }
  *out_len = blen;
  return 1u;
}

u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len) {
  if (lk_ro_sized_bytes_len(o, out_len) == 0u) {
    return 0u;
  }
  u64 blen = *out_len;
  if (blen > cap) {
    return 0u;
  }
  if ((o & LK_H_SCALAR_MASK) == 1ULL) {
    u64 v = o >> 1ULL;
    u64 i = 0ULL;
    while (i < blen) {
      dst[i] = (u8)((v >> (i << 3ULL)) & 255ULL);
      i = i + 1ULL;
    }
    *out_len = blen;
    return 1u;
  }
  LkHookMpz *mpz = (LkHookMpz *)o;
  u64 *limbs = mpz->mp_d;
  u64 full_words = blen >> 3ULL;
  u64 w = 0ULL;
  while (w < full_words) {
    u64 word = limbs[w];
    u64 base = w << 3ULL;
    u64 b = 0ULL;
    while (b < 8ULL) {
      dst[base + b] = (u8)((word >> (b << 3ULL)) & 255ULL);
      b = b + 1ULL;
    }
    w = w + 1ULL;
  }
  u64 rem = blen & 7ULL;
  if (rem > 0ULL) {
    u64 tail = limbs[full_words];
    u64 base = full_words << 3ULL;
    u64 b = 0ULL;
    while (b < rem) {
      dst[base + b] = (u8)((tail >> (b << 3ULL)) & 255ULL);
      b = b + 1ULL;
    }
  }
  *out_len = blen;
  return 1u;
}
"

/-! ### Separate `LK-3c`-Only `C0MultiHeap` Marshaler (`lkHookC0Marshal`) -/

lk_hook_c0! lkHookC0Marshal "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);

u64 lk_c0_marshal_u64_nat(C0MultiHeap *mh, u64 v) {
  if (v <= LK_H_MAX_SMALL_NAT) {
    return (v << 1ULL) | 1ULL;
  }
  u64 p = c0_mheap_malloc(mh, 24ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  u64 d = c0_mheap_malloc(mh, 8ULL);
  if (d == 0ULL) {
    c0_mheap_free(mh, p);
    return 0ULL;
  }
  *(u64 *)d = v;
  *(u64 *)p = 1ULL | (24ULL << 32ULL) | (((u64)LK_H_TAG_MPZ) << 56ULL);
  LkHookMpz *mpz = (LkHookMpz *)p;
  mpz->mp_alloc = 1;
  mpz->mp_size = 1;
  mpz->mp_d = (u64 *)d;
  return p;
}

u64 lk_c0_marshal_sized_bytes_nat(C0MultiHeap *mh, u8 *buf, u64 len) {
  if (len >= LK_LQB0_MAX_ARENA_LEN) {
    return 0ULL;
  }
  if (len <= 7ULL) {
    u64 v = 1ULL << (len << 3ULL);
    u64 i = 0ULL;
    while (i < len) {
      v = v | (((u64)buf[i]) << (i << 3ULL));
      i = i + 1ULL;
    }
    return (v << 1ULL) | 1ULL;
  }
  u64 nlimbs = (len >> 3ULL) + 1ULL;
  u64 p = c0_mheap_malloc(mh, 24ULL);
  if (p == 0ULL) {
    return 0ULL;
  }
  u64 d = c0_mheap_malloc(mh, nlimbs << 3ULL);
  if (d == 0ULL) {
    c0_mheap_free(mh, p);
    return 0ULL;
  }
  u64 *limbs = (u64 *)d;
  u64 full_words = len >> 3ULL;
  u64 w = 0ULL;
  while (w < full_words) {
    u64 base = w << 3ULL;
    u64 word = ((u64)buf[base]) |
               (((u64)buf[base + 1ULL]) << 8ULL) |
               (((u64)buf[base + 2ULL]) << 16ULL) |
               (((u64)buf[base + 3ULL]) << 24ULL) |
               (((u64)buf[base + 4ULL]) << 32ULL) |
               (((u64)buf[base + 5ULL]) << 40ULL) |
               (((u64)buf[base + 6ULL]) << 48ULL) |
               (((u64)buf[base + 7ULL]) << 56ULL);
    limbs[w] = word;
    w = w + 1ULL;
  }
  u64 rem = len & 7ULL;
  u64 tail = 1ULL << (rem << 3ULL);
  u64 base = full_words << 3ULL;
  u64 b = 0ULL;
  while (b < rem) {
    tail = tail | (((u64)buf[base + b]) << (b << 3ULL));
    b = b + 1ULL;
  }
  limbs[full_words] = tail;
  *(u64 *)p = 1ULL | (24ULL << 32ULL) | (((u64)LK_H_TAG_MPZ) << 56ULL);
  LkHookMpz *mpz = (LkHookMpz *)p;
  mpz->mp_alloc = (i32)nlimbs;
  mpz->mp_size = (i32)nlimbs;
  mpz->mp_d = limbs;
  return p;
}

/* Host-level Prod Nat Nat builder (NOT a kernel Expr; for kernel Expr use
 * `lk_c0_marshal_expr_nat_lit` below). */
u64 lk_c0_marshal_prod_nat_nat(C0MultiHeap *mh, u64 rc, u8 *out_buf, u64 out_len) {
  u64 rc_obj = lk_c0_marshal_u64_nat(mh, rc);
  if (rc_obj == 0ULL) {
    return 0ULL;
  }
  u64 buf_obj = lk_c0_marshal_sized_bytes_nat(mh, out_buf, out_len);
  if (buf_obj == 0ULL) {
    if ((rc_obj & LK_H_SCALAR_MASK) == 0ULL) {
      LkHookMpz *rm = (LkHookMpz *)rc_obj;
      c0_mheap_free(mh, (u64)rm->mp_d);
      c0_mheap_free(mh, rc_obj);
    }
    return 0ULL;
  }
  u64 prod = c0_mheap_malloc(mh, 24ULL);
  if (prod == 0ULL) {
    if ((rc_obj & LK_H_SCALAR_MASK) == 0ULL) {
      LkHookMpz *rm = (LkHookMpz *)rc_obj;
      c0_mheap_free(mh, (u64)rm->mp_d);
      c0_mheap_free(mh, rc_obj);
    }
    if ((buf_obj & LK_H_SCALAR_MASK) == 0ULL) {
      LkHookMpz *bm = (LkHookMpz *)buf_obj;
      c0_mheap_free(mh, (u64)bm->mp_d);
      c0_mheap_free(mh, buf_obj);
    }
    return 0ULL;
  }
  /* Exact Lean 4.37.0 Prod.mk header: m_rc=1, m_cs_sz=24, m_other=2, m_tag=0 */
  *(u64 *)prod = 1ULL | (24ULL << 32ULL) | (2ULL << 48ULL);
  *(u64 *)(prod + 8ULL) = rc_obj;
  *(u64 *)(prod + 16ULL) = buf_obj;
  return prod;
}

/* Kernel Expr.lit (Literal.natVal nat_obj) builder with exact Lean 4.37.0 Expr.Data
 * (approxDepth = 0, bits 40..63 = 0 ground, low 32 bits = mixHash(3, UInt64.ofNat n)). */
u64 lk_c0_marshal_expr_nat_lit(C0MultiHeap *mh, u64 nat_obj) {
  u64 lit = c0_mheap_malloc(mh, 16ULL);
  if (lit == 0ULL) {
    return 0ULL;
  }
  u64 ex = c0_mheap_malloc(mh, 24ULL);
  if (ex == 0ULL) {
    c0_mheap_free(mh, lit);
    return 0ULL;
  }
  u64 low64 = 0ULL;
  if ((nat_obj & LK_H_SCALAR_MASK) != 0ULL) {
    low64 = nat_obj >> 1ULL;
  } else if (nat_obj != 0ULL) {
    LkHookMpz *mp = (LkHookMpz *)nat_obj;
    if (mp->m_header.m_tag == LK_H_TAG_MPZ && mp->mp_size > 0 && (u64)mp->mp_d != 0ULL) {
      low64 = mp->mp_d[0];
    }
  }
  u64 m = 0xC6A4A7935BD1E995ULL;
  u64 k = low64 * m;
  k = k ^ (k >> 47ULL);
  k = k ^ m;
  u64 h = (3ULL ^ k) * m;
  *(u64 *)lit = 1ULL | (16ULL << 32ULL) | (1ULL << 48ULL) | (((u64)LK_H_LIT_NAT) << 56ULL);
  *(u64 *)(lit + 8ULL) = nat_obj;
  *(u64 *)ex = 1ULL | (24ULL << 32ULL) | (1ULL << 48ULL) | (((u64)LK_H_EXPR_LIT) << 56ULL);
  *(u64 *)(ex + 8ULL) = lit;
  *(u64 *)(ex + 16ULL) = h & 0xFFFFFFFFULL;
  return ex;
}
"

@[expose] def lkHookCodecMod : LeanQbe.T.Module :=
  { fns := lkHookCodec_fns, externs := [], exits := [] }

@[expose] def lkHookC0MarshalMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkHookC0Marshal_fns, externs := [], exits := [] }

end

#guard lkHookCodec_fns.length == 14
#guard lkHookC0Marshal_fns.length == 4
#guard lkHookCodecMod.checkAcyclic == true
#guard lkHookC0MarshalMod.checkAcyclic == true
#guard lkHookCodec_fns.all (fun f => f.as.length <= 6)
#guard lkHookC0Marshal_fns.all (fun f => f.as.length <= 6)

public section

theorem lkHookCodecMod_checkAcyclic : lkHookCodecMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookC0MarshalMod_checkAcyclic : lkHookC0MarshalMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookCodec_fns_wf : ∀ f ∈ lkHookCodec_fns, f.Wf := by
  intro f hf
  simp only [lkHookCodec_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact lk_ro_is_scalar_wf
  · exact lk_ro_is_ptr_wf
  · exact lk_ro_obj_tag_wf
  · exact lk_ro_ctor_num_objs_wf
  · exact lk_ro_ctor_get_wf
  · exact lk_ro_ctor_get_u8_wf
  · exact lk_ro_ctor_get_u64_wf
  · exact lk_ro_mpz_valid_wf
  · exact lk_ro_nat_to_u64_wf
  · exact lk_ro_nat_eq_wf
  · exact lk_ro_string_eq_wf
  · exact lk_ro_top_sentinel_rem_wf
  · exact lk_ro_sized_bytes_len_wf
  · exact lk_ro_sized_bytes_copy_wf

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
