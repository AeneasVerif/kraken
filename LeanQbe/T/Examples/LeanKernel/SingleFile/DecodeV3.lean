/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
meta import LeanQbe.T.Native.Std3Guard

/-!
# Backwards-Compatible `LKSF` v1 / v2 (`IndFlags`) Single-File Decoder (`SingleFile/DecodeV3`)

Standalone arch-free (`0` X64 / Arm64 imports, `<= std3`) V3 extension over unchanged
`SingleFile/Decode.lean`:

- Accepts **both** `LKSF` v1 (`LK_SF_MAGIC = 0x46534B4Cu`, `"LKSF"` LE, delegating every
  declaration unchanged to `lk_sf_dec_decl_one`) and **`LKSF` v2** (`LK_SF_V2_MAGIC = 0x32534B4Cu`,
  `"LKS2"` LE).
- In `LKSF` v2, each `InductiveType` record in `LK_DECL_INDUCT` carries a 1-byte Lean 4.38
  inductive flags field right after `(name_idx, type_idx)` and before `num_ctors`:
  - `bit0`: `is_impredicative`
  - `bit1`: `is_k`
  - `bit2`: `has_projections`
  - `bit3`: `has_eta`
  - `bit4`: `has_large_elim`
  - bits `5..7` MUST be zero (`(flags & 0xFFFFFFE0u) != 0u` rejected with malformed-stream error
    `13u` before constructor allocation).
- Passes validated `flags` directly into `lk_indtype_mk_flags`.
- Reuses all unchanged primitive, table, non-inductive declaration, and `LKMV` decoders from
  `SingleFile/Decode.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.DecodeV3 leaked arch imports: {arch.toList}"

public section

c0_header! "lk_sf_decode_v3.h" "
#ifndef LK_SF_DECODE_V3_H
#define LK_SF_DECODE_V3_H

#include \"lk_sf_decode.h\"

/* `LKSF` v2 magic (`\"LKS2\"` LE): adds 1-byte Lean 4.38 inductive flags per `InductiveType`. */
#define LK_SF_V2_MAGIC            0x32534B4Cu
/* Valid Lean 4.38 inductive flag bits: bit0..bit4 (impred, is_k, projs, eta, large_elim). */
#define LK_SF_V2_INDFLAGS_MASK    0x1Fu
#define LK_SF_V2_INDFLAGS_BADMASK 0xFFFFFFE0u

#endif
"

lk_c0! lkSfV3DecSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"
#include \"lk_sf_decode_v3.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_ctor_decl_mk(LkRuntime *rt, u64 name, u64 ty);
extern u64 lk_indtype_mk_flags(LkRuntime *rt, u64 name, u64 ty, u64 ctors, u32 flags);
extern u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
extern u32 lk_sf_cur_u8(LkSfCursor *c);
extern u32 lk_sf_cur_u32(LkSfCursor *c);
extern u64 lk_sf_cur_u64(LkSfCursor *c);
extern void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len);
extern u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count);
extern u64 lk_sf_dec_idx_list(LkRuntime *rt, LkSfCursor *c, u64 *table, u64 table_len);
extern u32 lk_sf_dec_names(LkRuntime *rt, LkSfCursor *c, u64 *names, u64 num_names);
extern u32 lk_sf_dec_levels(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u32 lk_sf_dec_exprs(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u64 lk_sf_dec_decl_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);

/* Reverse-order array cleanup: frees bottom-up `LKSF` tables top-down so `lk_dec` stays O(1)
   stack depth and achieves `leaked == 0` even when `rt->mh` is exhausted (OOM). */
void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len) {
  if ((u64)rt == 0ULL || (u64)arr == 0ULL) {
    return;
  }
  u64 i = len;
  while (i > 0ULL) {
    i = i - 1ULL;
    if (arr[i] != 0ULL) {
      (void)lk_dec(rt, arr[i]);
      arr[i] = 0ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)arr);
}

/* Decode one `LKSF` v2 `InductiveType` with 1-byte Lean 4.38 flags -> `lk_indtype_mk_flags`. */
u64 lk_sf_v3_dec_indtype(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  u64 ni = (u64)lk_sf_cur_u32(c);
  u64 ti = (u64)lk_sf_cur_u32(c);
  u32 flags = lk_sf_cur_u8(c);
  u64 nc = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || ni >= tbl->num_names || ti >= tbl->num_exprs ||
      (flags & LK_SF_V2_INDFLAGS_BADMASK) != 0u || nc > LK_SF_MAX_LIST_LEN) {
    c->err = 1u;
    return 0ULL;
  }
  u64 ctors = lk_list_nil();
  if (nc > 0ULL) {
    u64 *carr = lk_sf_alloc_zero_u64s(rt, nc);
    if ((u64)carr == 0ULL) {
      c->err = 2u;
      return 0ULL;
    }
    u64 i = 0ULL;
    while (i < nc) {
      u64 cni = (u64)lk_sf_cur_u32(c);
      u64 cti = (u64)lk_sf_cur_u32(c);
      if (c->err != 0u || cni >= tbl->num_names || cti >= tbl->num_exprs) {
        c->err = 1u;
        lk_sf_free_obj_array(rt, carr, nc);
        return 0ULL;
      }
      lk_inc(tbl->names[cni]);
      lk_inc(tbl->exprs[cti]);
      u64 cd = lk_ctor_decl_mk(rt, tbl->names[cni], tbl->exprs[cti]);
      if (cd == 0ULL) {
        c->err = 2u;
        lk_sf_free_obj_array(rt, carr, nc);
        return 0ULL;
      }
      carr[i] = cd;
      i = i + 1ULL;
    }
    u64 k = nc;
    while (k > 0ULL) {
      k = k - 1ULL;
      u64 cd = carr[k];
      carr[k] = 0ULL;
      ctors = lk_list_cons(rt, cd, ctors);
      if (ctors == 0ULL) {
        c->err = 2u;
        lk_sf_free_obj_array(rt, carr, nc);
        return 0ULL;
      }
    }
    c0_mheap_free(&rt->mh, (u64)carr);
  }
  lk_inc(tbl->names[ni]);
  lk_inc(tbl->exprs[ti]);
  u64 it = lk_indtype_mk_flags(rt, tbl->names[ni], tbl->exprs[ti], ctors, flags);
  if (it == 0ULL) {
    c->err = 2u;
  }
  return it;
}

/* Decode one `LKSF` v2 declaration: delegates non-induct tags to unchanged `lk_sf_dec_decl_one`. */
u64 lk_sf_v3_dec_decl_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl) {
  if (c->pos < c->len && (u32)c->buf[c->pos] != LK_DECL_INDUCT) {
    return lk_sf_dec_decl_one(rt, c, tbl);
  }
  u32 tag = lk_sf_cur_u8(c);
  if (c->err != 0u || tag != LK_DECL_INDUCT) {
    c->err = 1u;
    return 0ULL;
  }
  u64 lps = lk_sf_dec_idx_list(rt, c, tbl->names, tbl->num_names);
  if (lps == 0ULL) { return 0ULL; }
  u64 np = lk_sf_cur_u64(c);
  u32 iu = lk_sf_cur_u8(c);
  u64 nt = (u64)lk_sf_cur_u32(c);
  if (c->err != 0u || nt == 0ULL || nt > 64ULL) {
    (void)lk_dec(rt, lps);
    c->err = 1u;
    return 0ULL;
  }
  u64 *tarr = lk_sf_alloc_zero_u64s(rt, nt);
  if ((u64)tarr == 0ULL) {
    (void)lk_dec(rt, lps);
    c->err = 2u;
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < nt) {
    u64 it = lk_sf_v3_dec_indtype(rt, c, tbl);
    if (it == 0ULL) {
      (void)lk_dec(rt, lps);
      lk_sf_free_obj_array(rt, tarr, nt);
      return 0ULL;
    }
    tarr[i] = it;
    i = i + 1ULL;
  }
  u64 tys = lk_list_nil();
  u64 k = nt;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 it = tarr[k];
    tarr[k] = 0ULL;
    tys = lk_list_cons(rt, it, tys);
    if (tys == 0ULL) {
      (void)lk_dec(rt, lps);
      lk_sf_free_obj_array(rt, tarr, nt);
      c->err = 2u;
      return 0ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)tarr);
  u64 np_nat = lk_nat_from_u64(rt, np);
  if (np_nat == 0ULL) {
    (void)lk_dec(rt, lps);
    (void)lk_dec(rt, tys);
    c->err = 2u;
    return 0ULL;
  }
  u64 d = lk_decl_mk_induct(rt, lps, np_nat, tys, iu);
  if (d == 0ULL) { c->err = 2u; }
  return d;
}

/* Backwards-compatible `LKSF` v1 (`\"LKSF\"`) + v2 (`\"LKS2\"`, 1-byte IndFlags) file decoder. */
u32 lk_sf_v3_decode_file(
    LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n) {
  if ((u64)out_decls != 0ULL) { *out_decls = (u64 *)0ULL; }
  if ((u64)out_n != 0ULL) { *out_n = 0ULL; }
  if ((u64)rt == 0ULL || (u64)in_ptr == 0ULL ||
      (u64)out_decls == 0ULL || (u64)out_n == 0ULL || in_len < LK_SF_HDR_SIZE) {
    return 13u;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 80ULL);
  if (st_raw == 0ULL) {
    return 15u;
  }
  LkSfCursor *c = (LkSfCursor *)st_raw;
  LkSfDecTables *tbl = (LkSfDecTables *)(st_raw + 32ULL);
  c->buf = in_ptr;
  c->len = in_len;
  c->pos = 0ULL;
  c->err = 0u;
  c->_pad = 0u;
  tbl->names = (u64 *)0ULL;
  tbl->num_names = 0ULL;
  tbl->levels = (u64 *)0ULL;
  tbl->num_levels = 0ULL;
  tbl->exprs = (u64 *)0ULL;
  tbl->num_exprs = 0ULL;
  u32 magic = lk_sf_cur_u32(c);
  u64 n_names = (u64)lk_sf_cur_u32(c);
  u64 n_levels = (u64)lk_sf_cur_u32(c);
  u64 n_exprs = (u64)lk_sf_cur_u32(c);
  u64 n_decls = (u64)lk_sf_cur_u32(c);
  u32 is_v2 = (magic == LK_SF_V2_MAGIC) ? 1u : 0u;
  if (c->err != 0u || (magic != LK_SF_MAGIC && is_v2 == 0u) ||
      n_names > LK_SF_MAX_TABLE_ITEMS || n_levels > LK_SF_MAX_TABLE_ITEMS ||
      n_exprs > LK_SF_MAX_TABLE_ITEMS || n_decls > LK_SF_MAX_TABLE_ITEMS) {
    c0_mheap_free(&rt->mh, st_raw);
    return 13u;
  }
  tbl->num_names = n_names;
  tbl->num_levels = n_levels;
  tbl->num_exprs = n_exprs;
  if (n_names > 0ULL) {
    tbl->names = lk_sf_alloc_zero_u64s(rt, n_names);
    if ((u64)tbl->names == 0ULL) {
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_levels > 0ULL) {
    tbl->levels = lk_sf_alloc_zero_u64s(rt, n_levels);
    if ((u64)tbl->levels == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_exprs > 0ULL) {
    tbl->exprs = lk_sf_alloc_zero_u64s(rt, n_exprs);
    if ((u64)tbl->exprs == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u64 *decls = (u64 *)0ULL;
  if (n_decls > 0ULL) {
    decls = lk_sf_alloc_zero_u64s(rt, n_decls);
    if ((u64)decls == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->exprs, n_exprs);
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u32 ok = lk_sf_dec_names(rt, c, tbl->names, n_names);
  if (ok != 0u) { ok = lk_sf_dec_levels(rt, c, tbl); }
  if (ok != 0u) { ok = lk_sf_dec_exprs(rt, c, tbl); }
  u64 di = 0ULL;
  while (ok != 0u && di < n_decls) {
    u64 d = (is_v2 != 0u)
      ? lk_sf_v3_dec_decl_one(rt, c, tbl)
      : lk_sf_dec_decl_one(rt, c, tbl);
    if (d == 0ULL) { ok = 0u; break; }
    decls[di] = d;
    di = di + 1ULL;
  }
  if (ok != 0u && c->pos != c->len) {
    c->err = 1u;
    ok = 0u;
  }
  u32 err = c->err;
  lk_sf_v3_free_obj_array_rev(rt, tbl->exprs, n_exprs);
  lk_sf_v3_free_obj_array_rev(rt, tbl->levels, n_levels);
  lk_sf_v3_free_obj_array_rev(rt, tbl->names, n_names);
  c0_mheap_free(&rt->mh, st_raw);
  if (ok == 0u) {
    lk_sf_v3_free_obj_array_rev(rt, decls, n_decls);
    return (err == 2u) ? 15u : 13u;
  }
  *out_decls = decls;
  *out_n = n_decls;
  return 0u;
}
"

/-- V3 Layer-1 single-file decoder bundle: unchanged `Decode.lean` + 4 `LKSF` v1/v2 fns. -/
@[expose] def lkSfV3DecodeLayer1_fns : List Fn :=
  lkSfDecodeLayer1_fns ++ lkSfV3DecSrc_fns

end

#guard lkSfV3DecSrc_fns.length == 4
#guard lkSfV3DecodeLayer1_fns.length == 48
#guard lkSfV3DecSrc_fns.all Fn.noStackAlloc
#guard lkSfV3DecSrc_fns.all (fun f => f.as.length <= 6)

public section

theorem lkSfV3DecSrc_fns_wf : ∀ f ∈ lkSfV3DecSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3DecSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact lk_sf_v3_free_obj_array_rev_wf
  · exact lk_sf_v3_dec_indtype_wf
  · exact lk_sf_v3_dec_decl_one_wf
  · exact lk_sf_v3_decode_file_wf

theorem lkSfV3DecodeLayer1_fns_wf : ∀ f ∈ lkSfV3DecodeLayer1_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3DecodeLayer1_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfDecodeLayer1_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2

end

#assert_std3 lkSfV3DecSrc_fns_wf
#assert_std3 lkSfV3DecodeLayer1_fns_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
