/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr

/-!
# Upstream-Faithful `ConstantInfo` & `Declaration` (`Examples/LeanKernel/Env/Decl`)

100% LP64 byte-for-byte faithful port of Lean `4.37.0-nightly-2026-11-08` `ConstantInfo`
(`0..7`), `Declaration` (`0..6`), `ConstantVal`, `ReducibilityHints`, `DefinitionSafety`,
`QuotKind`, and all 8 `*Val` structures (`Lean/Declaration.lean`, `src/kernel/declaration.{h,cpp}`,
verified directly against live `libleanshared.so`):
- `ReducibilityHints`: `opaque = box(0) = 1ULL`, `abbrev = box(1) = 3ULL`,
  `regular(h : u32) = LkCtor(tag = 2, num_objs = 0, scalar_sz = 4, cs_sz = 16)` with `u32`
  height at scalar offset `0` (`o + 8`).
- `DefinitionSafety` (`u8` scalar): `unsafe = 0`, `safe = 1`, `partial = 2`.
- `QuotKind` (`u8` scalar): `type = 0`, `ctor = 1`, `lift = 2`, `ind = 3`.
- `ConstantVal`: `LkCtor(0, 3, 0, cs_sz = 32)` (`[name, levelParams, type]`).
- All 8 `*Val` payload structs with exact LP64 `num_objs`, `scalar_sz`, and byte offsets:
  - Ax (`ctor(0,1,1)`, `isUnsafe` @ `+8`), Defn (`ctor(0,4,1)`, `safety` @ `+32`),
  - Thm (`ctor(0,3,0)`), Opaque (`ctor(0,3,1)`, `isUnsafe` @ `+24`),
  - Quot (`ctor(0,1,1)`, `kind` @ `+8`), Induct (`ctor(0,6,3)`, `isRec`/`isUnsafe`/`isRefl`
    @ `+48..+50`), Ctor (`ctor(0,5,1)`, `isUnsafe` @ `+40`),
  - Rec (`ctor(0,7,2)`, `k`/`isUnsafe` @ `+56..+57`) + `RecursorRule` (`ctor(0,3,0)`).
- All 8 `ConstantInfo` constructors (`tag = 0..7`, `num_objs = 1`, `scalar_sz = 0`, `cs_sz = 16`)
  and all 7 `Declaration` constructors (`0..3, 5` as `ctor(tag, 1, 0)`, `quotDecl = box(4) = 9ULL`,
  `inductDecl = ctor(6, 3, 1)` with `isUnsafe` @ `+24`).
- C++0 transparent `.regHandle` wrappers (`cpp0_header! "lk_decl_cpp.hpp"`, `sizeof == 8`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Decl

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr

public section

c0_header! "lk_decl.h" "
#ifndef LK_DECL_H
#define LK_DECL_H

/* ConstantInfo constructor tags (0..7) matching Lean 4.37.0 libleanshared.so */
#define LK_CINFO_AXIOM             0u
#define LK_CINFO_DEFN              1u
#define LK_CINFO_THM               2u
#define LK_CINFO_OPAQUE            3u
#define LK_CINFO_QUOT              4u
#define LK_CINFO_INDUCT            5u
#define LK_CINFO_CTOR              6u
#define LK_CINFO_REC               7u

/* Declaration constructor tags (0..6) matching Lean 4.37.0 libleanshared.so */
#define LK_DECL_AXIOM              0u
#define LK_DECL_DEFN               1u
#define LK_DECL_THM                2u
#define LK_DECL_OPAQUE             3u
#define LK_DECL_QUOT_TAG           4u
#define LK_DECL_QUOT               9ULL
#define LK_DECL_MUTUAL_DEFN        5u
#define LK_DECL_INDUCT             6u

/* ReducibilityHints: opaque = box(0), abbrev = box(1), regular(u32) = ctor(2, 0, 4) */
#define LK_RH_OPAQUE               1ULL
#define LK_RH_ABBREV               3ULL
#define LK_RH_TAG_OPAQUE           0u
#define LK_RH_TAG_ABBREV           1u
#define LK_RH_TAG_REGULAR          2u

/* DefinitionSafety unboxed u8 values */
#define LK_SAFETY_UNSAFE           0u
#define LK_SAFETY_SAFE             1u
#define LK_SAFETY_PARTIAL          2u

/* QuotKind unboxed u8 values */
#define LK_QUOT_TYPE               0u
#define LK_QUOT_CTOR               1u
#define LK_QUOT_LIFT               2u
#define LK_QUOT_IND                3u

/* Exact LP64 scalar offsets from m_objs (actual byte offset = o + 8 + off) */
#define LK_AXVAL_IS_UNSAFE_OFF     8u
#define LK_DEFVAL_SAFETY_OFF       32u
#define LK_OPQVAL_IS_UNSAFE_OFF    24u
#define LK_QUOTVAL_KIND_OFF        8u
#define LK_INDVAL_IS_REC_OFF       48u
#define LK_INDVAL_IS_UNSAFE_OFF    49u
#define LK_INDVAL_IS_REFL_OFF      50u
#define LK_CTORVAL_IS_UNSAFE_OFF   40u
#define LK_RECVAL_K_OFF            56u
#define LK_RECVAL_IS_UNSAFE_OFF    57u
#define LK_INDDECL_IS_UNSAFE_OFF   24u

#endif
"

lk_c0! lkDeclHints "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_decl.h\"

extern u32 lk_obj_tag(u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u32 lk_ctor_get_uint32(u64 o, u32 off);
extern void lk_ctor_set_uint32(u64 o, u32 off, u32 v);

u64 lk_rh_opaque(void) {
  return LK_RH_OPAQUE;
}

u64 lk_rh_abbrev(void) {
  return LK_RH_ABBREV;
}

u64 lk_rh_mk_regular(LkRuntime *rt, u32 height) {
  u64 o = lk_alloc_ctor(rt, LK_RH_TAG_REGULAR, 0u, 4u);
  if (o == 0ULL) {
    return 0ULL;
  }
  lk_ctor_set_uint32(o, 0u, height);
  return o;
}

u32 lk_rh_get_height(u64 h) {
  if ((h & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_obj_tag(h) != LK_RH_TAG_REGULAR) {
    return 0u;
  }
  return lk_ctor_get_uint32(h, 0u);
}

u32 lk_rh_is_opaque(u64 h) {
  return (lk_obj_tag(h) == LK_RH_TAG_OPAQUE) ? 1u : 0u;
}

u32 lk_rh_is_abbrev(u64 h) {
  return (lk_obj_tag(h) == LK_RH_TAG_ABBREV) ? 1u : 0u;
}

u32 lk_rh_is_regular(u64 h) {
  return (lk_obj_tag(h) == LK_RH_TAG_REGULAR) ? 1u : 0u;
}

u32 lk_rh_compare(u64 h1, u64 h2) {
  u32 t1 = lk_obj_tag(h1);
  u32 t2 = lk_obj_tag(h2);
  if (t1 == LK_RH_TAG_ABBREV) {
    return (t2 == LK_RH_TAG_ABBREV) ? LK_ORD_EQ : LK_ORD_LT;
  }
  if (t1 == LK_RH_TAG_REGULAR) {
    if (t2 == LK_RH_TAG_ABBREV) {
      return LK_ORD_GT;
    }
    if (t2 == LK_RH_TAG_OPAQUE) {
      return LK_ORD_LT;
    }
    u32 d1 = lk_rh_get_height(h1);
    u32 d2 = lk_rh_get_height(h2);
    if (d1 > d2) {
      return LK_ORD_LT;
    }
    if (d1 < d2) {
      return LK_ORD_GT;
    }
    return LK_ORD_EQ;
  }
  return (t2 == LK_RH_TAG_OPAQUE) ? LK_ORD_EQ : LK_ORD_GT;
}

u32 lk_rh_lt(u64 h1, u64 h2) {
  return (lk_rh_compare(h1, h2) == LK_ORD_LT) ? 1u : 0u;
}
"

lk_c0! lkDeclVals "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"

extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);

u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty) {
  u64 o = lk_alloc_ctor(rt, 0u, 3u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, lparams);
    (void)lk_dec(rt, ty);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, lparams);
  lk_ctor_set(o, 2u, ty);
  return o;
}

u64 lk_cval_name(u64 cv) {
  return lk_ctor_get(cv, 0u);
}

u64 lk_cval_lparams(u64 cv) {
  return lk_ctor_get(cv, 1u);
}

u64 lk_cval_type(u64 cv) {
  return lk_ctor_get(cv, 2u);
}

u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe) {
  u64 o = lk_alloc_ctor(rt, 0u, 1u, 1u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set_uint8(o, LK_AXVAL_IS_UNSAFE_OFF, (is_unsafe != 0u) ? 1u : 0u);
  return o;
}

u32 lk_ax_val_is_unsafe(u64 v) {
  return lk_ctor_get_uint8(v, LK_AXVAL_IS_UNSAFE_OFF);
}

u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all) {
  u64 o = lk_alloc_ctor(rt, 0u, 4u, 1u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    (void)lk_dec(rt, val);
    (void)lk_dec(rt, hints);
    (void)lk_dec(rt, all);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set(o, 1u, val);
  lk_ctor_set(o, 2u, hints);
  lk_ctor_set(o, 3u, all);
  lk_ctor_set_uint8(o, LK_DEFVAL_SAFETY_OFF, (safety <= LK_SAFETY_PARTIAL) ? safety : 0u);
  return o;
}

u64 lk_defn_val_value(u64 v) {
  return lk_ctor_get(v, 1u);
}

u64 lk_defn_val_hints(u64 v) {
  return lk_ctor_get(v, 2u);
}

u64 lk_defn_val_all(u64 v) {
  return lk_ctor_get(v, 3u);
}

u32 lk_defn_val_safety(u64 v) {
  return lk_ctor_get_uint8(v, LK_DEFVAL_SAFETY_OFF);
}

u64 lk_thm_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all) {
  u64 o = lk_alloc_ctor(rt, 0u, 3u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    (void)lk_dec(rt, val);
    (void)lk_dec(rt, all);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set(o, 1u, val);
  lk_ctor_set(o, 2u, all);
  return o;
}

u64 lk_thm_val_value(u64 v) {
  return lk_ctor_get(v, 1u);
}

u64 lk_thm_val_all(u64 v) {
  return lk_ctor_get(v, 2u);
}

u64 lk_opaque_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 all, u32 is_unsafe) {
  u64 o = lk_alloc_ctor(rt, 0u, 3u, 1u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    (void)lk_dec(rt, val);
    (void)lk_dec(rt, all);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set(o, 1u, val);
  lk_ctor_set(o, 2u, all);
  lk_ctor_set_uint8(o, LK_OPQVAL_IS_UNSAFE_OFF, (is_unsafe != 0u) ? 1u : 0u);
  return o;
}

u64 lk_opaque_val_value(u64 v) {
  return lk_ctor_get(v, 1u);
}

u64 lk_opaque_val_all(u64 v) {
  return lk_ctor_get(v, 2u);
}

u32 lk_opaque_val_is_unsafe(u64 v) {
  return lk_ctor_get_uint8(v, LK_OPQVAL_IS_UNSAFE_OFF);
}

u64 lk_quot_val_mk(LkRuntime *rt, u64 cval, u32 kind) {
  u64 o = lk_alloc_ctor(rt, 0u, 1u, 1u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set_uint8(o, LK_QUOTVAL_KIND_OFF, (kind <= LK_QUOT_IND) ? kind : 0u);
  return o;
}

u32 lk_quot_val_kind(u64 v) {
  return lk_ctor_get_uint8(v, LK_QUOTVAL_KIND_OFF);
}

u64 lk_induct_val_mk(LkRuntime *rt, u64 cval, u64 nparams, u64 nindices, u64 all, u64 ctors) {
  u64 o = lk_alloc_ctor(rt, 0u, 6u, 3u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    (void)lk_dec(rt, nparams);
    (void)lk_dec(rt, nindices);
    (void)lk_dec(rt, all);
    (void)lk_dec(rt, ctors);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set(o, 1u, nparams);
  lk_ctor_set(o, 2u, nindices);
  lk_ctor_set(o, 3u, all);
  lk_ctor_set(o, 4u, ctors);
  lk_ctor_set(o, 5u, 1ULL);
  lk_ctor_set_uint8(o, LK_INDVAL_IS_REC_OFF, 0u);
  lk_ctor_set_uint8(o, LK_INDVAL_IS_UNSAFE_OFF, 0u);
  lk_ctor_set_uint8(o, LK_INDVAL_IS_REFL_OFF, 0u);
  return o;
}

u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags) {
  if (o == 0ULL) {
    (void)lk_dec(rt, nnested);
    return 0ULL;
  }
  lk_ctor_set(o, 5u, nnested);
  lk_ctor_set_uint8(o, LK_INDVAL_IS_REC_OFF, flags & 1u);
  lk_ctor_set_uint8(o, LK_INDVAL_IS_UNSAFE_OFF, (flags >> 1u) & 1u);
  lk_ctor_set_uint8(o, LK_INDVAL_IS_REFL_OFF, (flags >> 2u) & 1u);
  return o;
}

u64 lk_induct_val_nparams(u64 v) {
  return lk_ctor_get(v, 1u);
}

u64 lk_induct_val_nindices(u64 v) {
  return lk_ctor_get(v, 2u);
}

u64 lk_induct_val_all(u64 v) {
  return lk_ctor_get(v, 3u);
}

u64 lk_induct_val_ctors(u64 v) {
  return lk_ctor_get(v, 4u);
}

u64 lk_induct_val_nnested(u64 v) {
  return lk_ctor_get(v, 5u);
}

u32 lk_induct_val_is_rec(u64 v) {
  return lk_ctor_get_uint8(v, LK_INDVAL_IS_REC_OFF);
}

u32 lk_induct_val_is_unsafe(u64 v) {
  return lk_ctor_get_uint8(v, LK_INDVAL_IS_UNSAFE_OFF);
}

u32 lk_induct_val_is_reflexive(u64 v) {
  return lk_ctor_get_uint8(v, LK_INDVAL_IS_REFL_OFF);
}

u64 lk_ctor_val_mk(LkRuntime *rt, u64 cval, u64 induct, u64 cidx, u64 nparams, u64 nfields) {
  u64 o = lk_alloc_ctor(rt, 0u, 5u, 1u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    (void)lk_dec(rt, induct);
    (void)lk_dec(rt, cidx);
    (void)lk_dec(rt, nparams);
    (void)lk_dec(rt, nfields);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set(o, 1u, induct);
  lk_ctor_set(o, 2u, cidx);
  lk_ctor_set(o, 3u, nparams);
  lk_ctor_set(o, 4u, nfields);
  lk_ctor_set_uint8(o, LK_CTORVAL_IS_UNSAFE_OFF, 0u);
  return o;
}

u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe) {
  if (o == 0ULL) {
    return 0ULL;
  }
  lk_ctor_set_uint8(o, LK_CTORVAL_IS_UNSAFE_OFF, (is_unsafe != 0u) ? 1u : 0u);
  return o;
}

u64 lk_ctor_val_induct(u64 v) {
  return lk_ctor_get(v, 1u);
}

u64 lk_ctor_val_cidx(u64 v) {
  return lk_ctor_get(v, 2u);
}

u64 lk_ctor_val_nparams(u64 v) {
  return lk_ctor_get(v, 3u);
}

u64 lk_ctor_val_nfields(u64 v) {
  return lk_ctor_get(v, 4u);
}

u32 lk_ctor_val_is_unsafe(u64 v) {
  return lk_ctor_get_uint8(v, LK_CTORVAL_IS_UNSAFE_OFF);
}

u64 lk_rec_rule_mk(LkRuntime *rt, u64 ctor, u64 nfields, u64 rhs) {
  u64 o = lk_alloc_ctor(rt, 0u, 3u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, ctor);
    (void)lk_dec(rt, nfields);
    (void)lk_dec(rt, rhs);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, ctor);
  lk_ctor_set(o, 1u, nfields);
  lk_ctor_set(o, 2u, rhs);
  return o;
}

u64 lk_rec_rule_ctor(u64 r) {
  return lk_ctor_get(r, 0u);
}

u64 lk_rec_rule_nfields(u64 r) {
  return lk_ctor_get(r, 1u);
}

u64 lk_rec_rule_rhs(u64 r) {
  return lk_ctor_get(r, 2u);
}

u64 lk_rec_val_mk(LkRuntime *rt, u64 cval, u64 all, u64 nparams, u64 nindices, u64 nmotives) {
  u64 o = lk_alloc_ctor(rt, 0u, 7u, 2u);
  if (o == 0ULL) {
    (void)lk_dec(rt, cval);
    (void)lk_dec(rt, all);
    (void)lk_dec(rt, nparams);
    (void)lk_dec(rt, nindices);
    (void)lk_dec(rt, nmotives);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, cval);
  lk_ctor_set(o, 1u, all);
  lk_ctor_set(o, 2u, nparams);
  lk_ctor_set(o, 3u, nindices);
  lk_ctor_set(o, 4u, nmotives);
  lk_ctor_set(o, 5u, 1ULL);
  lk_ctor_set(o, 6u, 1ULL);
  lk_ctor_set_uint8(o, LK_RECVAL_K_OFF, 0u);
  lk_ctor_set_uint8(o, LK_RECVAL_IS_UNSAFE_OFF, 0u);
  return o;
}

u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nminors, u64 rules, u32 flags) {
  if (o == 0ULL) {
    (void)lk_dec(rt, nminors);
    (void)lk_dec(rt, rules);
    return 0ULL;
  }
  lk_ctor_set(o, 5u, nminors);
  lk_ctor_set(o, 6u, rules);
  lk_ctor_set_uint8(o, LK_RECVAL_K_OFF, flags & 1u);
  lk_ctor_set_uint8(o, LK_RECVAL_IS_UNSAFE_OFF, (flags >> 1u) & 1u);
  return o;
}

u64 lk_rec_val_all(u64 v) {
  return lk_ctor_get(v, 1u);
}

u64 lk_rec_val_nparams(u64 v) {
  return lk_ctor_get(v, 2u);
}

u64 lk_rec_val_nindices(u64 v) {
  return lk_ctor_get(v, 3u);
}

u64 lk_rec_val_nmotives(u64 v) {
  return lk_ctor_get(v, 4u);
}

u64 lk_rec_val_nminors(u64 v) {
  return lk_ctor_get(v, 5u);
}

u64 lk_rec_val_rules(u64 v) {
  return lk_ctor_get(v, 6u);
}

u32 lk_rec_val_k(u64 v) {
  return lk_ctor_get_uint8(v, LK_RECVAL_K_OFF);
}

u32 lk_rec_val_is_unsafe(u64 v) {
  return lk_ctor_get_uint8(v, LK_RECVAL_IS_UNSAFE_OFF);
}
"

lk_c0! lkDeclCInfo "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"

extern u32 lk_obj_tag(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern u64 lk_cval_name(u64 cv);
extern u64 lk_cval_lparams(u64 cv);
extern u64 lk_cval_type(u64 cv);
extern u32 lk_ax_val_is_unsafe(u64 v);
extern u64 lk_defn_val_value(u64 v);
extern u64 lk_defn_val_hints(u64 v);
extern u32 lk_defn_val_safety(u64 v);
extern u64 lk_thm_val_value(u64 v);
extern u64 lk_opaque_val_value(u64 v);
extern u32 lk_opaque_val_is_unsafe(u64 v);
extern u32 lk_induct_val_is_unsafe(u64 v);
extern u32 lk_ctor_val_is_unsafe(u64 v);
extern u32 lk_rec_val_is_unsafe(u64 v);

u64 lk_cinfo_mk_tag(LkRuntime *rt, u32 tag, u64 val) {
  if (tag > LK_CINFO_REC) {
    (void)lk_dec(rt, val);
    return 0ULL;
  }
  u64 o = lk_alloc_ctor(rt, tag, 1u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, val);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, val);
  return o;
}

u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_AXIOM, v);
}

u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_DEFN, v);
}

u64 lk_cinfo_mk_thm(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_THM, v);
}

u64 lk_cinfo_mk_opaque(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_OPAQUE, v);
}

u64 lk_cinfo_mk_quot(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_QUOT, v);
}

u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_INDUCT, v);
}

u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_CTOR, v);
}

u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v) {
  return lk_cinfo_mk_tag(rt, LK_CINFO_REC, v);
}

u32 lk_cinfo_kind(u64 ci) {
  return lk_obj_tag(ci);
}

u64 lk_cinfo_val(u64 ci) {
  return lk_ctor_get(ci, 0u);
}

u64 lk_cinfo_to_cval(u64 ci) {
  return lk_ctor_get(lk_ctor_get(ci, 0u), 0u);
}

u64 lk_cinfo_name(u64 ci) {
  return lk_cval_name(lk_cinfo_to_cval(ci));
}

u64 lk_cinfo_lparams(u64 ci) {
  return lk_cval_lparams(lk_cinfo_to_cval(ci));
}

u64 lk_cinfo_type(u64 ci) {
  return lk_cval_type(lk_cinfo_to_cval(ci));
}

u64 lk_list_length(u64 xs) {
  u64 n = 0ULL;
  while ((xs & LK_SCALAR_MASK) == 0ULL) {
    n = n + 1ULL;
    xs = lk_ctor_get(xs, 1u);
  }
  return n;
}

u64 lk_cinfo_num_lparams(u64 ci) {
  return lk_list_length(lk_cinfo_lparams(ci));
}

u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque) {
  u32 k = lk_obj_tag(ci);
  if (k == LK_CINFO_DEFN) {
    return 1u;
  }
  if (k == LK_CINFO_THM || k == LK_CINFO_OPAQUE) {
    return (allow_opaque != 0u) ? 1u : 0u;
  }
  return 0u;
}

u64 lk_cinfo_value_or_null(u64 ci, u32 allow_opaque) {
  u32 k = lk_obj_tag(ci);
  if (k == LK_CINFO_DEFN) {
    return lk_defn_val_value(lk_ctor_get(ci, 0u));
  }
  if (allow_opaque != 0u) {
    if (k == LK_CINFO_THM) {
      return lk_thm_val_value(lk_ctor_get(ci, 0u));
    }
    if (k == LK_CINFO_OPAQUE) {
      return lk_opaque_val_value(lk_ctor_get(ci, 0u));
    }
  }
  return 0ULL;
}

u64 lk_cinfo_hints(u64 ci) {
  if (lk_obj_tag(ci) == LK_CINFO_DEFN) {
    return lk_defn_val_hints(lk_ctor_get(ci, 0u));
  }
  return LK_RH_OPAQUE;
}

u32 lk_cinfo_is_unsafe(u64 ci) {
  u32 k = lk_obj_tag(ci);
  if (k == LK_CINFO_AXIOM) {
    return lk_ax_val_is_unsafe(lk_ctor_get(ci, 0u));
  }
  if (k == LK_CINFO_DEFN) {
    return (lk_defn_val_safety(lk_ctor_get(ci, 0u)) == LK_SAFETY_UNSAFE) ? 1u : 0u;
  }
  if (k == LK_CINFO_OPAQUE) {
    return lk_opaque_val_is_unsafe(lk_ctor_get(ci, 0u));
  }
  if (k == LK_CINFO_INDUCT) {
    return lk_induct_val_is_unsafe(lk_ctor_get(ci, 0u));
  }
  if (k == LK_CINFO_CTOR) {
    return lk_ctor_val_is_unsafe(lk_ctor_get(ci, 0u));
  }
  if (k == LK_CINFO_REC) {
    return lk_rec_val_is_unsafe(lk_ctor_get(ci, 0u));
  }
  return 0u;
}

u32 lk_cinfo_is_partial(u64 ci) {
  if (lk_obj_tag(ci) == LK_CINFO_DEFN) {
    return (lk_defn_val_safety(lk_ctor_get(ci, 0u)) == LK_SAFETY_PARTIAL) ? 1u : 0u;
  }
  return 0u;
}

u32 lk_cinfo_is_defn(u64 ci) {
  return (lk_obj_tag(ci) == LK_CINFO_DEFN) ? 1u : 0u;
}

u32 lk_cinfo_is_ctor(u64 ci) {
  return (lk_obj_tag(ci) == LK_CINFO_CTOR) ? 1u : 0u;
}

u32 lk_cinfo_is_induct(u64 ci) {
  return (lk_obj_tag(ci) == LK_CINFO_INDUCT) ? 1u : 0u;
}

u32 lk_cinfo_is_thm(u64 ci) {
  return (lk_obj_tag(ci) == LK_CINFO_THM) ? 1u : 0u;
}

u32 lk_cinfo_is_ax(u64 ci) {
  return (lk_obj_tag(ci) == LK_CINFO_AXIOM) ? 1u : 0u;
}

u32 lk_cinfo_is_rec(u64 ci) {
  return (lk_obj_tag(ci) == LK_CINFO_REC) ? 1u : 0u;
}

u64 lk_ctor_decl_mk(LkRuntime *rt, u64 name, u64 ty) {
  u64 o = lk_alloc_ctor(rt, 0u, 2u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, ty);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, ty);
  return o;
}

u64 lk_indtype_mk(LkRuntime *rt, u64 name, u64 ty, u64 ctors) {
  u64 o = lk_alloc_ctor(rt, 0u, 3u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, ty);
    (void)lk_dec(rt, ctors);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, ty);
  lk_ctor_set(o, 2u, ctors);
  return o;
}

u64 lk_decl_mk_wrap(LkRuntime *rt, u32 tag, u64 payload) {
  if (tag > LK_DECL_MUTUAL_DEFN || tag == LK_DECL_QUOT_TAG) {
    (void)lk_dec(rt, payload);
    return 0ULL;
  }
  u64 o = lk_alloc_ctor(rt, tag, 1u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, payload);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, payload);
  return o;
}

u64 lk_decl_mk_ax(LkRuntime *rt, u64 v) {
  return lk_decl_mk_wrap(rt, LK_DECL_AXIOM, v);
}

u64 lk_decl_mk_defn(LkRuntime *rt, u64 v) {
  return lk_decl_mk_wrap(rt, LK_DECL_DEFN, v);
}

u64 lk_decl_mk_thm(LkRuntime *rt, u64 v) {
  return lk_decl_mk_wrap(rt, LK_DECL_THM, v);
}

u64 lk_decl_mk_opaque(LkRuntime *rt, u64 v) {
  return lk_decl_mk_wrap(rt, LK_DECL_OPAQUE, v);
}

u64 lk_decl_quot(void) {
  return LK_DECL_QUOT;
}

u64 lk_decl_mk_mutual_defn(LkRuntime *rt, u64 defns) {
  return lk_decl_mk_wrap(rt, LK_DECL_MUTUAL_DEFN, defns);
}

u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe) {
  u64 o = lk_alloc_ctor(rt, LK_DECL_INDUCT, 3u, 1u);
  if (o == 0ULL) {
    (void)lk_dec(rt, lparams);
    (void)lk_dec(rt, nparams);
    (void)lk_dec(rt, types);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, lparams);
  lk_ctor_set(o, 1u, nparams);
  lk_ctor_set(o, 2u, types);
  lk_ctor_set_uint8(o, LK_INDDECL_IS_UNSAFE_OFF, (is_unsafe != 0u) ? 1u : 0u);
  return o;
}

u32 lk_decl_is_unsafe_induct(u64 d) {
  if (lk_obj_tag(d) == LK_DECL_INDUCT) {
    return lk_ctor_get_uint8(d, LK_INDDECL_IS_UNSAFE_OFF);
  }
  return 0u;
}

/* `Declaration` / `InductiveType` / `Constructor` field readers for `LK-3b` / `LK-3c`. */
u32 lk_decl_kind(u64 d) {
  return lk_obj_tag(d);
}

u64 lk_decl_val(u64 d) {
  return lk_ctor_get(d, 0u);
}

u64 lk_decl_induct_lparams(u64 d) {
  return lk_ctor_get(d, 0u);
}

u64 lk_decl_induct_nparams(u64 d) {
  return lk_ctor_get(d, 1u);
}

u64 lk_decl_induct_types(u64 d) {
  return lk_ctor_get(d, 2u);
}

u64 lk_indtype_name(u64 it) {
  return lk_ctor_get(it, 0u);
}

u64 lk_indtype_type(u64 it) {
  return lk_ctor_get(it, 1u);
}

u64 lk_indtype_ctors(u64 it) {
  return lk_ctor_get(it, 2u);
}

u64 lk_ctor_decl_name(u64 cd) {
  return lk_ctor_get(cd, 0u);
}

u64 lk_ctor_decl_type(u64 cd) {
  return lk_ctor_get(cd, 1u);
}
"

cpp0_header! "lk_decl_cpp.hpp" "
#ifndef LK_DECL_CPP_HPP
#define LK_DECL_CPP_HPP

#include \"lk_core_cpp.hpp\"
#include \"lk_decl.h\"

extern \"C\" {
  u32 lk_rh_get_height(u64 h);
  u32 lk_rh_lt(u64 h1, u64 h2);
  u32 lk_cinfo_kind(u64 ci);
  u64 lk_cinfo_name(u64 ci);
  u64 lk_cinfo_hints(u64 ci);
  u32 lk_cinfo_is_unsafe(u64 ci);
  u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque);
  u32 lk_decl_is_unsafe_induct(u64 d);
}

namespace lean {

class reducibility_hints : public object_ref {
public:
  using object_ref::object_ref;
  inline u32 height(void) const { return lk_rh_get_height(raw()); }
  inline bool lt(const reducibility_hints & other) const {
    return lk_rh_lt(raw(), other.raw()) != 0u;
  }
};

class constant_val : public object_ref {
public:
  using object_ref::object_ref;
};

class constant_info : public object_ref {
public:
  using object_ref::object_ref;
  inline u32 kind(void) const { return lk_cinfo_kind(raw()); }
  inline u64 name_raw(void) const { return lk_cinfo_name(raw()); }
  inline u64 hints_raw(void) const { return lk_cinfo_hints(raw()); }
  inline bool is_unsafe(void) const { return lk_cinfo_is_unsafe(raw()) != 0u; }
  inline bool has_value(bool allow_opaque) const {
    return lk_cinfo_has_value(raw(), allow_opaque ? 1u : 0u) != 0u;
  }
};

class declaration : public object_ref {
public:
  using object_ref::object_ref;
  inline bool is_unsafe_induct(void) const { return lk_decl_is_unsafe_induct(raw()) != 0u; }
};

static_assert(sizeof(reducibility_hints) == 8ULL, \"reducibility_hints must be 8B\");
static_assert(sizeof(constant_val) == 8ULL, \"constant_val must be 8B\");
static_assert(sizeof(constant_info) == 8ULL, \"constant_info must be 8B\");
static_assert(sizeof(declaration) == 8ULL, \"declaration must be 8B\");

/* 16-byte copyable + movable owning RAII wrappers for `LK-3a..3c` (`expected`/`TRY`-safe). */
class rt_reducibility_hints : public rt_ref {
public:
  using rt_ref::rt_ref;
  inline u32 height(void) const { return lk_rh_get_height(raw()); }
  inline bool lt(const rt_reducibility_hints & other) const {
    return lk_rh_lt(raw(), other.raw()) != 0u;
  }
};

class rt_constant_val : public rt_ref {
public:
  using rt_ref::rt_ref;
};

class rt_constant_info : public rt_ref {
public:
  using rt_ref::rt_ref;
  inline u32 kind(void) const { return lk_cinfo_kind(raw()); }
  inline u64 name_raw(void) const { return lk_cinfo_name(raw()); }
  inline u64 hints_raw(void) const { return lk_cinfo_hints(raw()); }
  inline bool is_unsafe(void) const { return lk_cinfo_is_unsafe(raw()) != 0u; }
  inline bool has_value(bool allow_opaque) const {
    return lk_cinfo_has_value(raw(), allow_opaque ? 1u : 0u) != 0u;
  }
};

class rt_declaration : public rt_ref {
public:
  using rt_ref::rt_ref;
  inline bool is_unsafe_induct(void) const { return lk_decl_is_unsafe_induct(raw()) != 0u; }
};

static_assert(sizeof(rt_reducibility_hints) == 16ULL, \"rt_reducibility_hints must be 16B\");
static_assert(sizeof(rt_constant_val) == 16ULL, \"rt_constant_val must be 16B\");
static_assert(sizeof(rt_constant_info) == 16ULL, \"rt_constant_info must be 16B\");
static_assert(sizeof(rt_declaration) == 16ULL, \"rt_declaration must be 16B\");

} // namespace lean

#endif
"

lk_cpp0! lkDeclCppWrap "
#include \"c0_growable_alloc.h\"
#include \"lk_decl_cpp.hpp\"

extern \"C\" u64 lk_cpp_decl_upcast_check(u64 raw_ci, u64 raw_rh, u64 raw_decl) {
  lean::constant_info ci(raw_ci, true);
  lean::constant_info ci2 = ci;
  lean::reducibility_hints rh(raw_rh, true);
  lean::declaration dc(raw_decl, true);
  if (!lean::is_eqp(ci, ci2)) {
    return 0ULL;
  }
  u64 k = static_cast<u64>(ci.kind());
  u64 h = static_cast<u64>(rh.height());
  u64 hv = ci.has_value(false) ? 1ULL : 0ULL;
  u64 iu = dc.is_unsafe_induct() ? 1ULL : 0ULL;
  return (k & 15ULL) | (hv << 4ULL) | (iu << 5ULL) | (h << 8ULL) | 0x8000000000000000ULL;
}
"

/-- All `ConstantInfo` / `Declaration` / `ReducibilityHints` C0 functions. -/
@[expose] def lkDecl_fns : List Fn :=
  lkDeclHints_fns ++ lkDeclVals_fns ++ lkDeclCInfo_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod` + `lkDecl_fns`. -/
@[expose] def lkDeclMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkDecl_fns, externs := [], exits := [] }

end

#guard lkDeclHints_fns.length == 9
#guard lkDeclVals_fns.length == 51
#guard lkDeclCInfo_fns.length == 49
#guard lkDecl_fns.length == 109
#guard (lkDeclMod.fns.map Fn.name).eraseDups.length == lkDeclMod.fns.length
#guard lkDeclMod.checkAcyclicTrie == true
#guard lkDecl_fns.all (fun f => f.as.length <= 6)

public section

theorem lkDeclMod_checkAcyclic : lkDeclMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkDeclHints_fns_wf : ∀ f ∈ lkDeclHints_fns, f.Wf := by
  intro f hf
  simp only [lkDeclHints_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_rh_opaque_wf
  · exact lk_rh_abbrev_wf
  · exact lk_rh_mk_regular_wf
  · exact lk_rh_get_height_wf
  · exact lk_rh_is_opaque_wf
  · exact lk_rh_is_abbrev_wf
  · exact lk_rh_is_regular_wf
  · exact lk_rh_compare_wf
  · exact lk_rh_lt_wf

theorem lkDeclVals_fns_wf : ∀ f ∈ lkDeclVals_fns, f.Wf := by
  intro f hf
  simp only [lkDeclVals_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_cval_mk_wf
  · exact lk_cval_name_wf
  · exact lk_cval_lparams_wf
  · exact lk_cval_type_wf
  · exact lk_ax_val_mk_wf
  · exact lk_ax_val_is_unsafe_wf
  · exact lk_defn_val_mk_wf
  · exact lk_defn_val_value_wf
  · exact lk_defn_val_hints_wf
  · exact lk_defn_val_all_wf
  · exact lk_defn_val_safety_wf
  · exact lk_thm_val_mk_wf
  · exact lk_thm_val_value_wf
  · exact lk_thm_val_all_wf
  · exact lk_opaque_val_mk_wf
  · exact lk_opaque_val_value_wf
  · exact lk_opaque_val_all_wf
  · exact lk_opaque_val_is_unsafe_wf
  · exact lk_quot_val_mk_wf
  · exact lk_quot_val_kind_wf
  · exact lk_induct_val_mk_wf
  · exact lk_induct_val_finish_wf
  · exact lk_induct_val_nparams_wf
  · exact lk_induct_val_nindices_wf
  · exact lk_induct_val_all_wf
  · exact lk_induct_val_ctors_wf
  · exact lk_induct_val_nnested_wf
  · exact lk_induct_val_is_rec_wf
  · exact lk_induct_val_is_unsafe_wf
  · exact lk_induct_val_is_reflexive_wf
  · exact lk_ctor_val_mk_wf
  · exact lk_ctor_val_set_unsafe_wf
  · exact lk_ctor_val_induct_wf
  · exact lk_ctor_val_cidx_wf
  · exact lk_ctor_val_nparams_wf
  · exact lk_ctor_val_nfields_wf
  · exact lk_ctor_val_is_unsafe_wf
  · exact lk_rec_rule_mk_wf
  · exact lk_rec_rule_ctor_wf
  · exact lk_rec_rule_nfields_wf
  · exact lk_rec_rule_rhs_wf
  · exact lk_rec_val_mk_wf
  · exact lk_rec_val_finish_wf
  · exact lk_rec_val_all_wf
  · exact lk_rec_val_nparams_wf
  · exact lk_rec_val_nindices_wf
  · exact lk_rec_val_nmotives_wf
  · exact lk_rec_val_nminors_wf
  · exact lk_rec_val_rules_wf
  · exact lk_rec_val_k_wf
  · exact lk_rec_val_is_unsafe_wf

theorem lkDeclCInfo_fns_wf : ∀ f ∈ lkDeclCInfo_fns, f.Wf := by
  intro f hf
  simp only [lkDeclCInfo_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_cinfo_mk_tag_wf
  · exact lk_cinfo_mk_ax_wf
  · exact lk_cinfo_mk_defn_wf
  · exact lk_cinfo_mk_thm_wf
  · exact lk_cinfo_mk_opaque_wf
  · exact lk_cinfo_mk_quot_wf
  · exact lk_cinfo_mk_induct_wf
  · exact lk_cinfo_mk_ctor_wf
  · exact lk_cinfo_mk_rec_wf
  · exact lk_cinfo_kind_wf
  · exact lk_cinfo_val_wf
  · exact lk_cinfo_to_cval_wf
  · exact lk_cinfo_name_wf
  · exact lk_cinfo_lparams_wf
  · exact lk_cinfo_type_wf
  · exact lk_list_length_wf
  · exact lk_cinfo_num_lparams_wf
  · exact lk_cinfo_has_value_wf
  · exact lk_cinfo_value_or_null_wf
  · exact lk_cinfo_hints_wf
  · exact lk_cinfo_is_unsafe_wf
  · exact lk_cinfo_is_partial_wf
  · exact lk_cinfo_is_defn_wf
  · exact lk_cinfo_is_ctor_wf
  · exact lk_cinfo_is_induct_wf
  · exact lk_cinfo_is_thm_wf
  · exact lk_cinfo_is_ax_wf
  · exact lk_cinfo_is_rec_wf
  · exact lk_ctor_decl_mk_wf
  · exact lk_indtype_mk_wf
  · exact lk_decl_mk_wrap_wf
  · exact lk_decl_mk_ax_wf
  · exact lk_decl_mk_defn_wf
  · exact lk_decl_mk_thm_wf
  · exact lk_decl_mk_opaque_wf
  · exact lk_decl_quot_wf
  · exact lk_decl_mk_mutual_defn_wf
  · exact lk_decl_mk_induct_wf
  · exact lk_decl_is_unsafe_induct_wf
  · exact lk_decl_kind_wf
  · exact lk_decl_val_wf
  · exact lk_decl_induct_lparams_wf
  · exact lk_decl_induct_nparams_wf
  · exact lk_decl_induct_types_wf
  · exact lk_indtype_name_wf
  · exact lk_indtype_type_wf
  · exact lk_indtype_ctors_wf
  · exact lk_ctor_decl_name_wf
  · exact lk_ctor_decl_type_wf

theorem lkDecl_fns_wf : ∀ f ∈ lkDecl_fns, f.Wf := by
  intro f hf
  simp only [lkDecl_fns, List.mem_append] at hf
  rcases hf with (hh | hv) | hc
  · exact lkDeclHints_fns_wf f hh
  · exact lkDeclVals_fns_wf f hv
  · exact lkDeclCInfo_fns_wf f hc

end

end LeanQbe.T.Examples.LeanKernel.Env.Decl
