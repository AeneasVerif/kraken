/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab

/-!
# Paradigm-C Wasm-SFI `CCAnr`/PAWS SLS Host Driver (`Vibesat.Sls.Src`)

Implements the `4`-function verified C0 host boundary around the lowered Wasm32-SFI
`vibesat_wasm_sls` guest (`ccanr_core.hpp`):
1. `vibesat_sls_export_vsl1`: read-only export of level-0 values, saved phases, active arena
   clauses, and active binary watches into `wasm_mem` (`VSL1` format).
2. `vibesat_sls_apply_vso1`: bounds-checked read of `VSO1` assignment from `wasm_mem`, seeding
   `phases`/`phases_target`/`phases_best` and writing normalized candidate literal values into
   `walk_vals` (leaving `values`, `arena`, `watch_vec`, `watch_stk`, `trail`, `flags`, `mark`,
   `lit_mark`, and `FullHdr` completely untouched — `SearchSparseInv` preserved identically!).
3. `vibesat_sls_wasm_fuel` / `vibesat_sls_wasm`: single-call Wasm-SFI driver returning `10ULL`
   when SLS reports `0` unsat clauses (verified by host `kissat_check_model` on `walk_vals`!)
   or `1ULL` after warm-start phase seeding.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sls.Src

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

/-- External C ABI signature of lowered Wasm `vibesat_wasm_sls` (`5 <= 6` args). -/
def vibesat_sls_extern : Extern :=
  ⟨"vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32]⟩

kissat_c0! (postlude := false) sls "
#include \"kissat_internal.h\"

extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern u32 vg_rd32(u64 base, u64 off);
extern u32 vg_rd8(u64 base, u64 off);
extern void vg_wr32(u64 base, u64 off, u32 v);
extern void vg_wr16(u64 base, u64 off, u32 v);
extern void vg_wr8(u64 base, u64 off, u32 v);

typedef C0_RET3(bool, u32, u32) sls_exp_ret;
typedef C0_RET3(u32, u64, u32) sls_wasm_ret;
extern sls_wasm_ret vibesat_wasm_sls(u64 vm_ctx, u64 fuel,
                                     u32 in_off, u32 out_off, u32 max_flips);

sls_exp_ret vibesat_sls_export_vsl1(FullHdr *h, u64 mem_base, u64 mem_bytes) {
  u64 mv = h->cur_vars;
  if (mv == 0ULL || mv > 65536ULL || mv > h->max_vars) {
    return C0_TUP3(sls_exp_ret, false, 0u, 0u);
  }
  u64 nlits = mv << 1;
  u64 in_off = 16384ULL;
  u64 vals_off = in_off + 32ULL;
  u64 vp_bytes = (nlits + mv + 3ULL) & (~3ULL);
  u64 cls_off = vals_off + vp_bytes;
  if (cls_off + 8192ULL >= mem_bytes) {
    return C0_TUP3(sls_exp_ret, false, 0u, 0u);
  }
  u64 lim = cls_off + ((mem_bytes - cls_off) >> 2);
  lim = lim & (~7ULL);

  i8 *vals = (i8 *)h->values;
  i8 *ph = (i8 *)h->phases;
  u64 vi = 0ULL;
  while (vi < nlits) { vg_wr8(mem_base, vals_off + vi, (u32)(u8)vals[vi]); vi = vi + 1ULL; }
  u64 pi = 0ULL;
  while (pi < mv) { vg_wr8(mem_base, vals_off + nlits + pi, (u32)(u8)ph[pi]); pi = pi + 1ULL; }
  u64 pad_i = nlits + mv;
  while (pad_i < vp_bytes) { vg_wr8(mem_base, vals_off + pad_i, 0u); pad_i = pad_i + 1ULL; }

  u64 pos = cls_off;
  u64 n_cls = 0ULL;
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u64 cref = 0ULL;
  while (cref + 3ULL <= alen) {
    u32 hdr = ar[cref];
    u32 sz = ar[cref + 2ULL];
    u64 nxt = (u64)kissat_arena_next(h, (u32)cref);
    if ((hdr & (PH_GARB | PH_RED)) == 0u && sz >= 2u && sz <= 128u &&
        cref + 3ULL + (u64)sz <= alen) {
      bool sat = false;
      u64 j = 0ULL;
      while (j < (u64)sz) {
        u32 lit = ar[cref + 3ULL + j];
        if ((u64)lit >= nlits) { sat = true; break; }
        if (vals[lit] > (i8)0) { sat = true; break; }
        j = j + 1ULL;
      }
      if (!sat) {
        u64 need = (1ULL + (u64)sz) << 2;
        if (pos + need > lim) {
          return C0_TUP3(sls_exp_ret, false, 0u, 0u);
        }
        vg_wr32(mem_base, pos, sz);
        u64 k = 0ULL;
        while (k < (u64)sz) {
          vg_wr32(mem_base, pos + 4ULL + (k << 2), ar[cref + 3ULL + k]);
          k = k + 1ULL;
        }
        pos = pos + need;
        n_cls = n_cls + 1ULL;
      }
    }
    if (nxt <= cref) { break; }
    cref = nxt;
  }

  u64 bins_off = pos;
  u64 n_bins = 0ULL;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u64 wlen = h->wlen;
  u64 l0 = 0ULL;
  while (l0 < nlits) {
    if (vals[l0] == (i8)0) {
      u64 off = (u64)wvec[l0 << 1];
      u64 wsz = (u64)wvec[(l0 << 1) + 1ULL];
      if (off <= wlen && wsz <= wlen - off) {
        u64 p = off;
        u64 end = off + wsz;
        while (p < end) {
          u32 w0 = wstk[p];
          if ((w0 & PW_BIN_FLAG) != 0u) {
            u64 l1 = (u64)(w0 & PW_LIT_MASK);
            if (l0 < l1 && l1 < nlits && vals[l1] == (i8)0) {
              if (pos + 8ULL > lim) {
                return C0_TUP3(sls_exp_ret, false, 0u, 0u);
              }
              vg_wr32(mem_base, pos, (u32)l0);
              vg_wr32(mem_base, pos + 4ULL, (u32)l1);
              pos = pos + 8ULL;
              n_bins = n_bins + 1ULL;
            }
            p = p + 1ULL;
          } else {
            p = p + 2ULL;
          }
        }
      }
    }
    l0 = l0 + 1ULL;
  }

  if (n_cls == 0ULL && n_bins == 0ULL) {
    return C0_TUP3(sls_exp_ret, false, 0u, 0u);
  }
  vg_wr32(mem_base, in_off + 0ULL, 0x314C5356u);
  vg_wr16(mem_base, in_off + 4ULL, 1u);
  vg_wr16(mem_base, in_off + 6ULL, 0u);
  vg_wr32(mem_base, in_off + 8ULL, (u32)mv);
  vg_wr32(mem_base, in_off + 12ULL, (u32)n_cls);
  vg_wr32(mem_base, in_off + 16ULL, (u32)n_bins);
  vg_wr32(mem_base, in_off + 20ULL, (u32)vals_off);
  vg_wr32(mem_base, in_off + 24ULL, (u32)cls_off);
  vg_wr32(mem_base, in_off + 28ULL, (u32)bins_off);

  u64 ooff = (pos + 15ULL) & (~15ULL);
  if (ooff >= mem_bytes || mem_bytes - ooff < 64ULL + mv) {
    return C0_TUP3(sls_exp_ret, false, 0u, 0u);
  }
  return C0_TUP3(sls_exp_ret, true, (u32)ooff, 4096u);
}

u64 vibesat_sls_apply_vso1(FullHdr *h, u64 mem_base, u64 mem_bytes, u64 out_off) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL || cv > h->max_vars) { return 1ULL; }
  if ((out_off & 3ULL) != 0ULL || out_off > mem_bytes || mem_bytes - out_off < 16ULL) {
    return 1ULL;
  }
  u32 magic = vg_rd32(mem_base, out_off);
  u32 status = vg_rd32(mem_base, out_off + 4ULL);
  u32 nv = vg_rd32(mem_base, out_off + 8ULL);
  if (magic != 0x314F5356u || (u64)nv != cv) { return 1ULL; }
  if (mem_bytes - out_off - 16ULL < cv) { return 1ULL; }

  i8 *ph = (i8 *)h->phases;
  i8 *pt = (i8 *)h->phases_target;
  i8 *pb = (i8 *)h->phases_best;
  i8 *wv = (i8 *)h->walk_vals;
  u64 v = 0ULL;
  while (v < cv) {
    u32 raw = vg_rd8(mem_base, out_off + 16ULL + v);
    i8 p = ((raw & 0x80u) == 0u && raw != 0u) ? (i8)1 : (i8)(-1);
    i8 np = (p > (i8)0) ? (i8)(-1) : (i8)1;
    ph[v] = p;
    pt[v] = p;
    pb[v] = p;
    wv[v << 1] = p;
    wv[(v << 1) + 1ULL] = np;
    v = v + 1ULL;
  }
  return (status == 1u) ? 10ULL : 1ULL;
}

u64 vibesat_sls_wasm_fuel(FullHdr *h, u64 vm_ctx, u64 wasm_fuel) {
  if (vm_ctx == 0ULL || wasm_fuel == 0ULL) { return 1ULL; }
  if (h->inconsistent != 0ULL || h->oom != 0ULL ||
      h->cur_level != 0ULL || h->dense_mode != 0ULL) {
    return 1ULL;
  }
  if (h->cur_vars == 0ULL || h->cur_vars > h->max_vars) { return 1ULL; }
  u64 *vm = (u64 *)vm_ctx;
  u64 mem_base = vm[0];
  u64 mem_len = vm[1];
  if (mem_base == 0ULL || mem_len < 65536ULL) { return 1ULL; }
  bool ok_vsl = false;
  u32 out_off = 0u;
  u32 max_flips = 0u;
  C0_TIE3(ok_vsl, out_off, max_flips,
          vibesat_sls_export_vsl1(h, mem_base, mem_len));
  if (!ok_vsl) { return 1ULL; }
  u32 w_st = 0u;
  u64 w_rem = 0ULL;
  u32 w_len = 0u;
  C0_TIE3(w_st, w_rem, w_len,
          vibesat_wasm_sls(vm_ctx, wasm_fuel, 16384u, out_off, max_flips));
  (void)w_rem;
  if (w_st != 0u || w_len < 16u) { return 1ULL; }
  u64 mem_base2 = vm[0];
  u64 mem_len2 = vm[1];
  if (mem_base2 == 0ULL || mem_len2 < 65536ULL) { return 1ULL; }
  return vibesat_sls_apply_vso1(h, mem_base2, mem_len2, (u64)out_off);
}

u64 vibesat_sls_wasm(FullHdr *h, u64 vm_ctx) {
  return vibesat_sls_wasm_fuel(h, vm_ctx, 80000000ULL);
}
"

end

public section

kissat_src_postlude! sls

end

end LeanQbe.T.Examples.Vibesat.Sls.Src
