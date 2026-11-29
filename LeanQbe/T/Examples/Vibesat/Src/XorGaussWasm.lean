module

public import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.PropSearch

/-!
# Vibesat Wasm XorGauss Host Driver & `VXG1` Soundness Checker (`Vibesat.Src.XorGaussWasm`)

Implements the 4-phase host boundary over `T/Wasm`-lowered `vibesat_wasm_xorgauss`:
1. **Phase 1 (`vibesat_export_vin1`)**: Serialize level-0 state (`VIN1`: `vals`, active
   arena clauses with `2..5` unassigned lits, and active binary watches) at `16384`.
2. **Phase 2 (`vibesat_wasm_xorgauss`)**: Single C0 external call into lowered Wasm.
   Note `x64Frame.argRegs` has 6 GPRs (`Target.lean:555`), so `vibesat_xorgauss_wasm`
   takes `(h, vm_ctx)` and `vibesat_xorgauss_wasm_fuel` takes `(h, vm_ctx, wasm_fuel)`.
3. **Phase 3 (`vibesat_verify_vxg1`)**: Strictly read-only `VXG1` witness checker (`1`
   single `kissat_arena_next` pass + `kissat_has_binary` + `h->mark`/`touched` sparse parity
   toggle that always restores `h->mark = 0` on both accept and reject).
4. **Phase 4 (`vibesat_commit_vxg1`)**: All-or-nothing commit of verified UNSAT / units /
   binary pairs / `3..4`-var XOR clauses via `full_add_*` followed by `kissat_search_propagate`.
-/

namespace LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

/-- External C ABI signature of lowered Wasm `vibesat_wasm_xorgauss` (`5 <= 6` args). -/
def vibesat_wasm_extern : Extern :=
  ⟨"vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]⟩

end

namespace Part1

@[expose] public section

kissat_c0! (postlude := false) vibesat_xg_part1 "
#include \"kissat_internal.h\"

extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern bool kissat_has_binary(FullHdr *h, u32 a, u32 b);

typedef C0_RET3(bool, u32, u32) vg_vin_ret;

u32 vg_rd32(u64 base, u64 off) { return *((u32 *)(base + off)); }
void vg_wr32(u64 base, u64 off, u32 v) { *((u32 *)(base + off)) = v; }
u32 vg_rd16(u64 base, u64 off) { return (u32)(*((u16 *)(base + off))); }
void vg_wr16(u64 base, u64 off, u32 v) { *((u16 *)(base + off)) = (u16)v; }
u32 vg_rd8(u64 base, u64 off) { return (u32)(*((u8 *)(base + off))); }
void vg_wr8(u64 base, u64 off, u32 v) { *((u8 *)(base + off)) = (u8)v; }

u32 vg_popcnt32(u32 x) {
  x = x - ((x >> 1) & 0x55555555u);
  x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
  x = (x + (x >> 4)) & 0x0F0F0F0Fu;
  return (x * 0x01010101u) >> 24;
}

u32 vg_expected_mask(u32 k, u32 rhs) {
  if (k == 2u) { return (rhs != 0u) ? 0x9u : 0x6u; }
  if (k == 3u) { return (rhs != 0u) ? 0x69u : 0x96u; }
  if (k == 4u) { return (rhs != 0u) ? 0x9669u : 0x6996u; }
  if (k == 5u) { return (rhs != 0u) ? 0x69969669u : 0x96696996u; }
  return 0u;
}

void vg_clear_marks(u8 *mrk, u64 touched_addr, u64 cnt) {
  u32 *tq = (u32 *)touched_addr;
  u64 i = 0ULL;
  while (i < cnt) {
    mrk[tq[i]] = (u8)0;
    i = i + 1ULL;
  }
}

vg_vin_ret vibesat_export_vin1(FullHdr *h, u64 mem_base, u64 mem_bytes) {
  u64 mv = h->cur_vars;
  if (mv == 0ULL || mv > 2000000ULL) {
    return C0_TUP3(vg_vin_ret, false, 0u, 0u);
  }
  u64 nlits = mv * 2ULL;
  u64 in_off = 16384ULL;
  u64 vals_off = in_off + 32ULL;
  u64 vals_b = (nlits + 3ULL) & (~3ULL);
  u64 cls_off = vals_off + vals_b;
  if (cls_off + 8192ULL >= mem_bytes) {
    return C0_TUP3(vg_vin_ret, false, 0u, 0u);
  }
  u64 vin_lim = cls_off + ((mem_bytes - cls_off) / 3ULL);
  vin_lim = vin_lim & (~7ULL);
  i8 *vals = (i8 *)h->values;
  i8 *dst_vals = (i8 *)(mem_base + vals_off);
  u64 vi = 0ULL;
  while (vi < nlits) { dst_vals[vi] = vals[vi]; vi = vi + 1ULL; }
  while (vi < vals_b) { dst_vals[vi] = (i8)0; vi = vi + 1ULL; }

  u64 pos = cls_off;
  u64 n_cls = 0ULL;
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u64 cref = 0ULL;
  while (cref + 3ULL <= alen) {
    u32 hdr = ar[cref];
    u32 sz = ar[cref + 2ULL];
    u64 nxt = (u64)kissat_arena_next(h, (u32)cref);
    if ((hdr & (PH_GARB | PH_RED)) == 0u && sz >= 3u && sz <= 16u &&
        cref + 3ULL + (u64)sz <= alen) {
      bool sat = false;
      u64 ucnt = 0ULL;
      u64 j = 0ULL;
      while (j < (u64)sz) {
        u32 lit = ar[cref + 3ULL + j];
        if ((u64)lit >= nlits) { sat = true; break; }
        i8 lv = vals[lit];
        if (lv > (i8)0) { sat = true; break; }
        if (lv == (i8)0) { ucnt = ucnt + 1ULL; }
        j = j + 1ULL;
      }
      if (!sat && ucnt >= 2ULL && ucnt <= 5ULL) {
        u64 need = (2ULL + (u64)sz) * 4ULL;
        if (pos + need > vin_lim) {
          return C0_TUP3(vg_vin_ret, false, 0u, 0u);
        }
        vg_wr32(mem_base, pos, (u32)cref);
        vg_wr32(mem_base, pos + 4ULL, sz);
        u64 k = 0ULL;
        while (k < (u64)sz) {
          vg_wr32(mem_base, pos + 8ULL + k * 4ULL, ar[cref + 3ULL + k]);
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
  u64 l0 = 0ULL;
  while (l0 < nlits) {
    if (vals[l0] == (i8)0) {
      u64 off = (u64)wvec[l0 * 2ULL];
      u64 wsz = (u64)wvec[l0 * 2ULL + 1ULL];
      u64 p = off;
      u64 end = off + wsz;
      while (p < end) {
        u32 w0 = wstk[p];
        if ((w0 & PW_BIN_FLAG) != 0u) {
          u64 l1 = (u64)(w0 & PW_LIT_MASK);
          if (l0 < l1 && l1 < nlits && vals[l1] == (i8)0) {
            if (pos + 8ULL > vin_lim) {
              return C0_TUP3(vg_vin_ret, false, 0u, 0u);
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
    l0 = l0 + 1ULL;
  }
  if (n_cls < 4ULL && n_bins < 4ULL) {
    return C0_TUP3(vg_vin_ret, false, 0u, 0u);
  }
  vg_wr32(mem_base, in_off + 0ULL, 0x314E4956u);
  vg_wr16(mem_base, in_off + 4ULL, 1u);
  vg_wr16(mem_base, in_off + 6ULL, 0u);
  vg_wr32(mem_base, in_off + 8ULL, (u32)mv);
  vg_wr32(mem_base, in_off + 12ULL, (u32)n_cls);
  vg_wr32(mem_base, in_off + 16ULL, (u32)n_bins);
  vg_wr32(mem_base, in_off + 20ULL, (u32)vals_off);
  vg_wr32(mem_base, in_off + 24ULL, (u32)cls_off);
  vg_wr32(mem_base, in_off + 28ULL, (u32)bins_off);

  u64 ooff = (pos + 15ULL) & (~15ULL);
  if (ooff + 4096ULL >= mem_bytes) {
    return C0_TUP3(vg_vin_ret, false, 0u, 0u);
  }
  u64 omax = (mem_bytes - ooff) >> 2;
  if (omax > 4194304ULL) { omax = 4194304ULL; }
  omax = omax & (~15ULL);
  if (omax < 64ULL || ooff + omax > mem_bytes) {
    return C0_TUP3(vg_vin_ret, false, 0u, 0u);
  }
  return C0_TUP3(vg_vin_ret, true, (u32)ooff, (u32)omax);
}

bool vg_check_base_recs(FullHdr *h, u64 mem_base, u64 base_off,
                        u64 n_base, u64 row_ok_addr) {
  u64 mv = h->cur_vars;
  i8 *vals = (i8 *)h->values;
  u8 *row_ok = (u8 *)row_ok_addr;
  u64 b = 0ULL;
  while (b < n_base) {
    u64 rec = base_off + b * 32ULL;
    u32 kind = vg_rd8(mem_base, rec);
    u32 k = vg_rd8(mem_base, rec + 1ULL);
    u32 rhs = vg_rd8(mem_base, rec + 2ULL);
    if (rhs > 1u) { return false; }
    if (kind == 1u) {
      if (k != 1u) { return false; }
      u32 v0 = vg_rd32(mem_base, rec + 12ULL);
      if ((u64)v0 >= mv) { return false; }
      u32 ulit = (v0 << 1) | (rhs ^ 1u);
      if (vals[ulit] <= (i8)0) { return false; }
      row_ok[b] = (u8)1;
    } else if (kind == 2u || kind == 3u) {
      if (kind == 2u && k != 2u) { return false; }
      if (kind == 3u && (k < 2u || k > 5u)) { return false; }
      u32 prev_v = 0u;
      u32 t = 0u;
      while (t < k) {
        u32 vt = vg_rd32(mem_base, rec + 12ULL + (u64)t * 4ULL);
        if ((u64)vt >= mv) { return false; }
        if (t > 0u && vt <= prev_v) { return false; }
        if (vals[(u64)vt << 1] != (i8)0) { return false; }
        prev_v = vt;
        t = t + 1u;
      }
      row_ok[b] = (u8)0;
    } else {
      return false;
    }
    b = b + 1ULL;
  }
  return true;
}

bool vg_check_clause_evs(FullHdr *h, u64 mem_base, u64 out_off, u64 got_mask_addr) {
  u64 n_base = (u64)vg_rd32(mem_base, out_off + 8ULL);
  u64 n_cev = (u64)vg_rd32(mem_base, out_off + 12ULL);
  if (n_cev == 0ULL) { return true; }
  u64 base_off = out_off + 32ULL;
  u64 cev_off = base_off + n_base * 32ULL;
  u64 mv = h->cur_vars;
  i8 *vals = (i8 *)h->values;
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u32 *got_mask = (u32 *)got_mask_addr;
  u64 cref = 0ULL;
  u64 ev_i = 0ULL;
  u32 prev_cref = 0u;
  while (ev_i < n_cev && cref + 3ULL <= alen) {
    u64 ev = cev_off + ev_i * 12ULL;
    u32 ev_cref = vg_rd32(mem_base, ev);
    if (ev_i > 0ULL && ev_cref <= prev_cref) { return false; }
    if (cref < (u64)ev_cref) {
      u64 nxt = (u64)kissat_arena_next(h, (u32)cref);
      if (nxt <= cref) { return false; }
      cref = nxt;
      continue;
    }
    if (cref > (u64)ev_cref) { return false; }
    u32 hdr = ar[cref];
    u32 sz = ar[cref + 2ULL];
    if ((hdr & (PH_GARB | PH_RED)) != 0u || sz < 2u ||
        cref + 3ULL + (u64)sz > alen) {
      return false;
    }
    u32 bidx = vg_rd32(mem_base, ev + 4ULL);
    u32 midx = vg_rd16(mem_base, ev + 8ULL);
    if ((u64)bidx >= n_base) { return false; }
    u64 brec = base_off + (u64)bidx * 32ULL;
    if (vg_rd8(mem_base, brec) != 3u) { return false; }
    u32 k = vg_rd8(mem_base, brec + 1ULL);
    u32 rhs = vg_rd8(mem_base, brec + 2ULL);
    if (midx >= (1u << k)) { return false; }
    if ((vg_popcnt32(midx) & 1u) != (rhs ^ 1u)) { return false; }
    u32 mbit = 1u << midx;
    if ((got_mask[bidx] & mbit) != 0u) { return false; }
    got_mask[bidx] = got_mask[bidx] | mbit;

    u32 found = 0u;
    u32 j = 0u;
    while (j < sz) {
      u32 lit = ar[cref + 3ULL + (u64)j];
      u32 v = lit >> 1;
      if ((u64)v >= mv) { return false; }
      i8 lv = vals[lit];
      if (lv > (i8)0) { return false; }
      if (lv == (i8)0) {
        bool hit = false;
        u32 t = 0u;
        while (t < k) {
          if (vg_rd32(mem_base, brec + 12ULL + (u64)t * 4ULL) == v) {
            if ((lit & 1u) != ((midx >> t) & 1u)) { return false; }
            found = found | (1u << t);
            hit = true;
            break;
          }
          t = t + 1ULL;
        }
        if (!hit) { return false; }
      }
      j = j + 1ULL;
    }
    if (found != ((1u << k) - 1u)) { return false; }
    prev_cref = ev_cref;
    ev_i = ev_i + 1ULL;
    u64 nxt2 = (u64)kissat_arena_next(h, (u32)cref);
    if (nxt2 <= cref && ev_i < n_cev) { return false; }
    cref = nxt2;
  }
  return ev_i == n_cev;
}

bool vg_check_bin_evs(FullHdr *h, u64 mem_base, u64 out_off, u64 got_mask_addr) {
  u64 n_base = (u64)vg_rd32(mem_base, out_off + 8ULL);
  u64 n_cev = (u64)vg_rd32(mem_base, out_off + 12ULL);
  u64 n_bev = (u64)vg_rd32(mem_base, out_off + 16ULL);
  u64 base_off = out_off + 32ULL;
  u64 bev_off = base_off + n_base * 32ULL + n_cev * 12ULL;
  u32 *got_mask = (u32 *)got_mask_addr;
  u64 i = 0ULL;
  while (i < n_bev) {
    u64 ev = bev_off + i * 16ULL;
    u32 bidx = vg_rd32(mem_base, ev);
    u32 midx = vg_rd16(mem_base, ev + 4ULL);
    u32 l0 = vg_rd32(mem_base, ev + 8ULL);
    u32 l1 = vg_rd32(mem_base, ev + 12ULL);
    if ((u64)bidx >= n_base || midx >= 4u) { return false; }
    u64 brec = base_off + (u64)bidx * 32ULL;
    if (vg_rd8(mem_base, brec) != 2u) { return false; }
    u32 rhs = vg_rd8(mem_base, brec + 2ULL);
    if ((vg_popcnt32(midx) & 1u) != (rhs ^ 1u)) { return false; }
    u32 mbit = 1u << midx;
    if ((got_mask[bidx] & mbit) != 0u) { return false; }
    u32 v0 = vg_rd32(mem_base, brec + 12ULL);
    u32 v1 = vg_rd32(mem_base, brec + 16ULL);
    if (l0 != ((v0 << 1) | (midx & 1u)) ||
        l1 != ((v1 << 1) | ((midx >> 1) & 1u))) {
      return false;
    }
    if (!kissat_has_binary(h, l0, l1)) { return false; }
    got_mask[bidx] = got_mask[bidx] | mbit;
    i = i + 1ULL;
  }
  return true;
}
"

end

public section

kissat_src_postlude! vibesat_xg_part1

end

end Part1

namespace Part2

@[expose] public section

kissat_c0! (postlude := false) vibesat_xg_part2 "
#include \"kissat_internal.h\"

extern u32 vg_rd32(u64 base, u64 off);
extern u32 vg_rd8(u64 base, u64 off);
extern u32 vg_popcnt32(u32 x);
extern u32 vg_expected_mask(u32 k, u32 rhs);
extern void vg_clear_marks(u8 *mrk, u64 touched_addr, u64 cnt);
extern bool vg_check_base_recs(FullHdr *h, u64 mem_base, u64 base_off,
                               u64 n_base, u64 row_ok_addr);
extern bool vg_check_clause_evs(FullHdr *h, u64 mem_base, u64 out_off,
                                u64 got_mask_addr);
extern bool vg_check_bin_evs(FullHdr *h, u64 mem_base, u64 out_off,
                             u64 got_mask_addr);
extern bool kissat_has_binary(FullHdr *h, u32 a, u32 b);
extern bool kissat_has_ternary(FullHdr *h, u32 a, u32 b, u32 c);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern u64 kissat_new_binary_clause(FullHdr *h, u32 a, u32 b);
extern u64 kissat_new_clause(FullHdr *h, u32 len, u32 glue, bool red);
extern u64 kissat_search_propagate(FullHdr *h);

typedef C0_RET3(bool, u32, u32) vg_vin_ret;
extern vg_vin_ret vibesat_export_vin1(FullHdr *h, u64 mem_base, u64 mem_bytes);

typedef C0_RET3(u32, u64, u32) vg_wasm_ret;
extern vg_wasm_ret vibesat_wasm_xorgauss(u64 vm_ctx, u64 fuel,
                                         u32 in_off, u32 out_off, u32 out_max);

u32 vg_check_deriv_steps(FullHdr *h, u64 mem_base, u64 mem_bytes, u64 out_off) {
  u64 n_base = (u64)vg_rd32(mem_base, out_off + 8ULL);
  u64 n_cev = (u64)vg_rd32(mem_base, out_off + 12ULL);
  u64 n_bev = (u64)vg_rd32(mem_base, out_off + 16ULL);
  u64 n_steps = (u64)vg_rd32(mem_base, out_off + 20ULL);
  u64 out_len = (u64)vg_rd32(mem_base, out_off + 24ULL);
  u64 out_end = out_off + out_len;
  u64 base_off = out_off + 32ULL;
  u64 steps_off = base_off + n_base * 32ULL + n_cev * 12ULL + n_bev * 16ULL;
  u64 sc_base = (out_end + 15ULL) & (~15ULL);
  u64 n_rows = n_base + n_steps;
  u64 rok_b = (n_rows + 3ULL) & (~3ULL);
  u64 soff_b = n_steps * 4ULL;
  u64 row_ok_addr = mem_base + sc_base + n_base * 4ULL;
  u64 step_off_addr = row_ok_addr + rok_b;
  u64 touched_addr = step_off_addr + soff_b;
  u64 touched_cap = (mem_base + mem_bytes - touched_addr) >> 2;
  u64 mv = h->cur_vars;
  i8 *vals = (i8 *)h->values;
  u8 *mrk = (u8 *)h->mark;
  u8 *row_ok = (u8 *)row_ok_addr;
  u32 *step_off = (u32 *)step_off_addr;
  u32 *tq = (u32 *)touched_addr;
  u32 unsat = 0u;
  u64 sc = steps_off;
  u64 s = 0ULL;
  while (s < n_steps) {
    if (sc + 12ULL > out_end) { return 0u; }
    step_off[s] = (u32)sc;
    u32 row_id = vg_rd32(mem_base, sc);
    u32 n_srcs = (u32)(*((u16 *)(mem_base + sc + 4ULL)));
    u32 out_k = vg_rd8(mem_base, sc + 6ULL);
    u32 rhs = vg_rd8(mem_base, sc + 7ULL);
    if ((u64)row_id != n_base + s || n_srcs == 0u || out_k > 8u || rhs > 1u) {
      return 0u;
    }
    u64 step_bytes = 12ULL + ((u64)n_srcs + (u64)out_k) * 4ULL;
    if (sc + step_bytes > out_end) { return 0u; }

    u32 xor_rhs = 0u;
    u64 tcnt = 0ULL;
    u32 prev_src = 0u;
    u32 i = 0u;
    while (i < n_srcs) {
      u32 src = vg_rd32(mem_base, sc + 12ULL + (u64)i * 4ULL);
      if (src >= row_id || (i > 0u && src <= prev_src) ||
          row_ok[src] != (u8)1) {
        vg_clear_marks(mrk, touched_addr, tcnt);
        return 0u;
      }
      prev_src = src;
      if ((u64)src < n_base) {
        u64 brec = base_off + (u64)src * 32ULL;
        u32 bk = vg_rd8(mem_base, brec + 1ULL);
        xor_rhs = xor_rhs ^ vg_rd8(mem_base, brec + 2ULL);
        u32 t = 0u;
        while (t < bk) {
          u32 bv = vg_rd32(mem_base, brec + 12ULL + (u64)t * 4ULL);
          if (tcnt >= touched_cap || mrk[bv] > (u8)1) {
            vg_clear_marks(mrk, touched_addr, tcnt);
            return 0u;
          }
          mrk[bv] = (u8)((u32)mrk[bv] ^ 1u);
          tq[tcnt] = bv;
          tcnt = tcnt + 1ULL;
          t = t + 1ULL;
        }
      } else {
        u64 psc = (u64)step_off[(u64)src - n_base];
        u32 p_ns = (u32)(*((u16 *)(mem_base + psc + 4ULL)));
        u32 pk = vg_rd8(mem_base, psc + 6ULL);
        xor_rhs = xor_rhs ^ vg_rd8(mem_base, psc + 7ULL);
        u64 pov = psc + 12ULL + (u64)p_ns * 4ULL;
        u32 t = 0u;
        while (t < pk) {
          u32 pv = vg_rd32(mem_base, pov + (u64)t * 4ULL);
          if (tcnt >= touched_cap || mrk[pv] > (u8)1) {
            vg_clear_marks(mrk, touched_addr, tcnt);
            return 0u;
          }
          mrk[pv] = (u8)((u32)mrk[pv] ^ 1u);
          tq[tcnt] = pv;
          tcnt = tcnt + 1ULL;
          t = t + 1u;
        }
      }
      i = i + 1u;
    }
    if (xor_rhs != rhs) {
      vg_clear_marks(mrk, touched_addr, tcnt);
      return 0u;
    }
    u64 ov_off = sc + 12ULL + (u64)n_srcs * 4ULL;
    u32 prev_ov = 0u;
    u32 j = 0u;
    while (j < out_k) {
      u32 ov = vg_rd32(mem_base, ov_off + (u64)j * 4ULL);
      if ((u64)ov >= mv || (j > 0u && ov <= prev_ov) ||
          vals[(u64)ov << 1] != (i8)0 || mrk[ov] != (u8)1) {
        vg_clear_marks(mrk, touched_addr, tcnt);
        return 0u;
      }
      mrk[ov] = (u8)0;
      prev_ov = ov;
      j = j + 1u;
    }
    u64 qi = 0ULL;
    while (qi < tcnt) {
      if (mrk[tq[qi]] != (u8)0) {
        vg_clear_marks(mrk, touched_addr, tcnt);
        return 0u;
      }
      qi = qi + 1ULL;
    }
    row_ok[row_id] = (u8)1;
    if (out_k == 0u && rhs == 1u) { unsat = 1u; }
    sc = sc + step_bytes;
    s = s + 1ULL;
  }
  if (sc != out_end) { return 0u; }
  return (unsat != 0u) ? 2u : 1u;
}

vg_wasm_ret vibesat_verify_vxg1(FullHdr *h, u64 mem_base, u64 mem_bytes,
                                u64 out_off, u32 out_len) {
  if (out_len < 32u || out_off + (u64)out_len > mem_bytes) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  if (vg_rd32(mem_base, out_off) != 0x31475856u) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  u32 ver = (u32)(*((u16 *)(mem_base + out_off + 4ULL)));
  u32 wfl = (u32)(*((u16 *)(mem_base + out_off + 6ULL)));
  if (ver != 1u) { return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u); }
  u64 n_base = (u64)vg_rd32(mem_base, out_off + 8ULL);
  u64 n_cev = (u64)vg_rd32(mem_base, out_off + 12ULL);
  u64 n_bev = (u64)vg_rd32(mem_base, out_off + 16ULL);
  u64 n_steps = (u64)vg_rd32(mem_base, out_off + 20ULL);
  u32 tot_b = vg_rd32(mem_base, out_off + 24ULL);
  if (tot_b != out_len) { return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u); }
  if (n_base == 0ULL && n_cev == 0ULL && n_bev == 0ULL && n_steps == 0ULL) {
    if ((wfl & 1u) != 0u) { return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u); }
    return C0_TUP3(vg_wasm_ret, 1u, 0ULL, 0u);
  }
  u64 out_end = out_off + (u64)out_len;
  u64 base_off = out_off + 32ULL;
  u64 cev_off = base_off + n_base * 32ULL;
  u64 bev_off = cev_off + n_cev * 12ULL;
  u64 steps_off = bev_off + n_bev * 16ULL;
  if (steps_off > out_end) { return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u); }

  u64 sc_base = (out_end + 15ULL) & (~15ULL);
  u64 n_rows = n_base + n_steps;
  u64 got_b = n_base * 4ULL;
  u64 rok_b = (n_rows + 3ULL) & (~3ULL);
  u64 soff_b = n_steps * 4ULL;
  if (sc_base + got_b + rok_b + soff_b + 64ULL > mem_bytes) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  u64 got_addr = mem_base + sc_base;
  u64 rok_addr = got_addr + got_b;
  u64 soff_addr = rok_addr + rok_b;
  u64 tq_addr = soff_addr + soff_b;
  u64 tq_cap = (mem_base + mem_bytes - tq_addr) >> 2;
  if (tq_cap < 16ULL) { return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u); }

  u32 *gm = (u32 *)got_addr;
  u64 gi = 0ULL;
  while (gi < n_base) { gm[gi] = 0u; gi = gi + 1ULL; }
  if (!vg_check_base_recs(h, mem_base, base_off, n_base, rok_addr)) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  if (!vg_check_clause_evs(h, mem_base, out_off, got_addr)) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  if (!vg_check_bin_evs(h, mem_base, out_off, got_addr)) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  u8 *rok = (u8 *)rok_addr;
  u64 bi = 0ULL;
  while (bi < n_base) {
    u64 rec = base_off + bi * 32ULL;
    u32 kind = vg_rd8(mem_base, rec);
    if (kind == 2u || kind == 3u) {
      u32 k = vg_rd8(mem_base, rec + 1ULL);
      u32 rhs = vg_rd8(mem_base, rec + 2ULL);
      if (gm[bi] != vg_expected_mask(k, rhs)) {
        return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
      }
      rok[bi] = (u8)1;
    }
    bi = bi + 1ULL;
  }
  u32 d_st = vg_check_deriv_steps(h, mem_base, mem_bytes, out_off);
  if (d_st == 0u) { return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u); }
  if ((wfl & 1u) != 0u && d_st != 2u) {
    return C0_TUP3(vg_wasm_ret, 0u, 0ULL, 0u);
  }
  return C0_TUP3(vg_wasm_ret, d_st, soff_addr, (u32)n_steps);
}

u64 vibesat_commit_vxg1(FullHdr *h, u64 mem_base, u64 step_off_addr,
                        u32 n_steps, u32 proven_unsat) {
  if (proven_unsat != 0u) {
    h->inconsistent = 1ULL;
    return 20ULL;
  }
  if (n_steps == 0u) { return 1ULL; }
  u32 *step_off = (u32 *)step_off_addr;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 s = 0u;
  while (s < n_steps) {
    u64 sc = mem_base + (u64)step_off[s];
    u32 n_srcs = (u32)(*((u16 *)(sc + 4ULL)));
    u32 out_k = *((u8 *)(sc + 6ULL));
    u32 rhs = *((u8 *)(sc + 7ULL));
    u32 emit_f = *((u8 *)(sc + 8ULL));
    if (emit_f != 0u && out_k > 0u) {
      u64 ov_off = sc + 12ULL + (u64)n_srcs * 4ULL;
      if (out_k == 1u) {
        u32 v0 = *((u32 *)ov_off);
        if (!kissat_assign_unit(h, (v0 << 1) | (rhs ^ 1u))) {
          h->inconsistent = 1ULL;
          return 20ULL;
        }
      } else if (out_k == 2u) {
        u32 v0 = *((u32 *)ov_off);
        u32 v1 = *((u32 *)(ov_off + 4ULL));
        u32 a1 = v0 << 1;
        u32 b1 = (v1 << 1) | ((rhs != 0u) ? 0u : 1u);
        u32 a2 = (v0 << 1) | 1u;
        u32 b2 = (v1 << 1) | ((rhs != 0u) ? 1u : 0u);
        if (!kissat_has_binary(h, a1, b1)) {
          u64 r1 = kissat_new_binary_clause(h, a1, b1);
          if (r1 == 20ULL) { return 20ULL; }
          if (r1 == 2ULL) { return 0ULL; }
        }
        if (!kissat_has_binary(h, a2, b2)) {
          u64 r2 = kissat_new_binary_clause(h, a2, b2);
          if (r2 == 20ULL) { return 20ULL; }
          if (r2 == 2ULL) { return 0ULL; }
        }
      } else if (out_k == 3u || out_k == 4u) {
        u32 lim = 1u << out_k;
        u32 m = 0u;
        while (m < lim) {
          if ((vg_popcnt32(m) & 1u) == (rhs ^ 1u)) {
            u32 j = 0u;
            while (j < out_k) {
              u32 vj = *((u32 *)(ov_off + (u64)j * 4ULL));
              tmp[j] = (vj << 1) | ((m >> j) & 1u);
              j = j + 1u;
            }
            bool skip = false;
            if (out_k == 3u) { skip = kissat_has_ternary(h, tmp[0], tmp[1], tmp[2]); }
            if (!skip) {
              u64 cr = kissat_new_clause(h, out_k, out_k, false);
              if (cr == 0xFFFFFFFFULL) { return 1ULL; }
            }
          }
          m = m + 1ULL;
        }
      }
    }
    s = s + 1u;
  }
  if (h->propagated < h->trail_end) {
    u64 pr = kissat_search_propagate(h);
    if (pr == 1ULL) { h->inconsistent = 1ULL; return 20ULL; }
    if (pr == 2ULL) { return 0ULL; }
  }
  if (h->unassigned == 0ULL) { return 10ULL; }
  return 1ULL;
}

u64 vibesat_xorgauss_wasm_fuel(FullHdr *h, u64 vm_ctx, u64 wasm_fuel) {
  if ((u64)h == 0ULL || vm_ctx == 0ULL || wasm_fuel == 0ULL) { return 1ULL; }
  if (h->inconsistent != 0ULL || h->cur_level != 0ULL ||
      h->dense_mode != 0ULL || h->unassigned == 0ULL) {
    return 1ULL;
  }
  u64 *vm = (u64 *)vm_ctx;
  u64 mem_base = vm[0];
  u64 mem_len = vm[1];
  u64 mem_cap = vm[2];
  if (mem_base == 0ULL || mem_len < 524288ULL || mem_len > mem_cap) {
    return 1ULL;
  }
  u64 mem_bytes = (mem_len > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : mem_len;
  mem_bytes = mem_bytes & (~65535ULL);
  if (mem_bytes < 524288ULL) { return 1ULL; }
  bool ok_vin = false;
  u32 out_off32 = 0u;
  u32 out_max32 = 0u;
  C0_TIE3(ok_vin, out_off32, out_max32,
          vibesat_export_vin1(h, mem_base, mem_bytes));
  if (!ok_vin) { return 1ULL; }
  u32 w_st = 0u;
  u64 w_rem = 0ULL;
  u32 w_len = 0u;
  C0_TIE3(w_st, w_rem, w_len,
          vibesat_wasm_xorgauss(vm_ctx, wasm_fuel, 16384u,
                                out_off32, out_max32));
  (void)w_rem;
  if (w_st != 0u || w_len < 32u || w_len > out_max32) { return 1ULL; }
  u32 ver_st = 0u;
  u64 step_off_addr = 0ULL;
  u32 n_steps = 0u;
  C0_TIE3(ver_st, step_off_addr, n_steps,
          vibesat_verify_vxg1(h, mem_base, mem_bytes, (u64)out_off32, w_len));
  if (ver_st == 0u) { return 1ULL; }
  u32 proven_unsat = (ver_st == 2u) ? 1u : 0u;
  return vibesat_commit_vxg1(h, mem_base, step_off_addr, n_steps, proven_unsat);
}

u64 vibesat_xorgauss_wasm(FullHdr *h, u64 vm_ctx) {
  return vibesat_xorgauss_wasm_fuel(h, vm_ctx, 200000000ULL);
}
"

end

public section

kissat_src_postlude! vibesat_xg_part2

end

end Part2

@[expose] public section

/-- Combined C0 functions for `Vibesat.Src.XorGaussWasm`. -/
def fns : List Fn :=
  Part1.fns ++ Part2.fns

end

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := by
  intro f hf
  cases List.mem_append.mp hf with
  | inl h => exact hx f h
  | inr h => exact hy f h

theorem fns_wf : ∀ f ∈ fns, f.Wf :=
  append_wf Part1.fns_wf Part2.fns_wf

end

end LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
