/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Elab
public import LeanQbe.T.Examples.Vibesat.Xor.Theory
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# `Vibesat.Xor.Program`: Verified C0 `VXG2` Subsumption-Tolerant $\mathbb{F}_2$ Gauss & Certifier

Implements the verified C0 `VXG2` host driver, subsumption-tolerant (`k <= 6`) XOR checker,
$\mathbb{F}_2$ Gauss-Jordan unit/conflict/clause propagator, and trail-relative watched-Gauss
parity-reason certifier (`15` acyclic C0 functions, `<= 6` args everywhere, `1` Wasm extern).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Frontend.C0

@[expose] public section

/-- Word capacity of each of the 7 fixed `u32` host slices in `[po, po + 458752)`. -/
def vxg2SliceCap : Nat := 16384

/-- External C ABI signature of lowered Wasm `vibesat_wasm_vxg2` (`5 <= 6` args). -/
def vxg2_wasm_extern : Extern :=
  ⟨"vibesat_wasm_vxg2", [i64, i64, i32, i32, i32], [i32, i64, i32]⟩

vxg_c0! vxg2 "
typedef C0_RET3(u32, u64, u32) vxg_wasm_ret;
extern vxg_wasm_ret vibesat_wasm_vxg2(u64 vm_ctx, u64 fuel,
                                      u32 in_off, u32 out_off, u32 out_max);

u32 vxg2_popcnt32(u32 x) {
  x = x - ((x >> 1) & 0x55555555u);
  x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
  x = (x + (x >> 4)) & 0x0F0F0F0Fu;
  return (x * 0x01010101u) >> 24;
}

u64 vxg2_expected_mask64(u32 k, u32 rhs) {
  if (k == 1u) { return (rhs != 0u) ? 0x1ULL : 0x2ULL; }
  if (k == 2u) { return (rhs != 0u) ? 0x9ULL : 0x6ULL; }
  if (k == 3u) { return (rhs != 0u) ? 0x69ULL : 0x96ULL; }
  if (k == 4u) { return (rhs != 0u) ? 0x9669ULL : 0x6996ULL; }
  if (k == 5u) { return (rhs != 0u) ? 0x69969669ULL : 0x96696996ULL; }
  if (k == 6u) { return (rhs != 0u) ? 0x9669699669969669ULL : 0x6996966996696996ULL; }
  return 0ULL;
}

u64 vxg2_copy_u32(u32 *dst, const u32 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  return n;
}

u64 vxg2_zero_u32(u32 *arr, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    arr[i] = 0u;
    i = i + 1ULL;
  }
  return n;
}

u64 vxg2_clear_marks(u32 *mrk, const u32 *tq, u64 tcnt) {
  u64 i = 0ULL;
  while (i < tcnt) {
    mrk[(u64)tq[i]] = 0u;
    i = i + 1ULL;
  }
  return tcnt;
}

u64 vxg2_append_clause(u32 *out_cnf, const u32 *lits, u64 clen) {
  u64 cur_nc = (u64)out_cnf[2ULL];
  u64 wpos = (u64)out_cnf[3ULL];
  if (clen > 1024ULL || cur_nc + 1ULL > 16384ULL ||
      wpos + 1ULL + clen > 16384ULL) {
    return 0ULL;
  }
  out_cnf[wpos] = (u32)clen;
  u64 j = 0ULL;
  while (j < clen) {
    out_cnf[wpos + 1ULL + j] = lits[j];
    j = j + 1ULL;
  }
  out_cnf[2ULL] = (u32)(cur_nc + 1ULL);
  out_cnf[3ULL] = (u32)(wpos + 1ULL + clen);
  return 1ULL;
}

u64 vxg2_scan_clauses(const u32 *cnf, u64 cnf_words, u32 *cl_offs, u64 cap) {
  if (cnf_words < 4ULL) { return 0ULL; }
  if (cnf[0ULL] != 0x31464E43u) { return 0ULL; }
  u64 nv = (u64)cnf[1ULL];
  u64 n_cls = (u64)cnf[2ULL];
  u64 tot_w = (u64)cnf[3ULL];
  if (nv > 8192ULL || n_cls > cap || tot_w < 4ULL ||
      tot_w > cnf_words || tot_w > cap) {
    return 0ULL;
  }
  u64 two_nv = nv * 2ULL;
  u64 pos = 4ULL;
  u64 ci = 0ULL;
  while (ci < n_cls) {
    if (pos >= tot_w) { return 0ULL; }
    u64 len = (u64)cnf[pos];
    if (len > tot_w - (pos + 1ULL)) { return 0ULL; }
    u64 j = 0ULL;
    while (j < len) {
      if ((u64)cnf[pos + 1ULL + j] >= two_nv) { return 0ULL; }
      j = j + 1ULL;
    }
    cl_offs[ci] = (u32)pos;
    pos = pos + 1ULL + len;
    ci = ci + 1ULL;
  }
  if (pos != tot_w) { return 0ULL; }
  return 1ULL;
}

u64 vxg2_check_bcp_clause(const u32 *cnf, u64 c_off, u32 ulit, const u32 *vals) {
  u64 clen = (u64)cnf[c_off];
  u64 j = 0ULL;
  while (j < clen) {
    u32 l = cnf[c_off + 1ULL + j];
    if (l != ulit && vals[(u64)(l ^ 1u)] == 0u) {
      return 0ULL;
    }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 vxg2_check_subsumed_slot(const u32 *cnf, u64 c_off, const u32 *vals,
                             const u32 *vars_ptr, u32 k, u32 m) {
  u64 clen = (u64)cnf[c_off];
  u64 j = 0ULL;
  while (j < clen) {
    u32 lit = cnf[c_off + 1ULL + j];
    if (vals[(u64)(lit ^ 1u)] == 0u) {
      bool hit = false;
      u64 t = 0ULL;
      while (t < (u64)k) {
        u32 vt = vars_ptr[t];
        if (vt == (lit >> 1) && (lit & 1u) == ((m >> (u32)t) & 1u)) {
          hit = true;
          break;
        }
        t = t + 1ULL;
      }
      if (!hit) { return 0ULL; }
    }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 vxg2_step_base_xor(const u32 *cnf, const u32 *cert, u64 cpos,
                       u32 *work, u64 n_xors) {
  u64 nv = (u64)cnf[1ULL];
  u64 n_cls = (u64)cnf[2ULL];
  u32 k = cert[cpos + 1ULL];
  u32 rhs = cert[cpos + 2ULL];
  if (k < 1u || k > 6u || rhs > 1u || n_xors >= 2048ULL) { return 0ULL; }
  const u32 *vptr = cert + cpos + 3ULL;
  u32 prev_v = 0u;
  u64 t = 0ULL;
  while (t < (u64)k) {
    u32 vt = vptr[t];
    if ((u64)vt >= nv || (t > 0ULL && vt <= prev_v)) { return 0ULL; }
    prev_v = vt;
    t = t + 1ULL;
  }
  u32 *cl_offs = work + 16384ULL;
  u32 *vals = work + 32768ULL;
  u32 *xor_pool = work + 49152ULL;
  u32 *tmp_lits = work + 98304ULL;
  u64 ev_base = cpos + 3ULL + (u64)k;
  u64 ev_idx = 0ULL;
  u64 got_mask64 = 0ULL;
  u32 lim = 1u << k;
  u32 m = 0u;
  while (m < lim) {
    if ((vxg2_popcnt32(m) & 1u) == (rhs ^ 1u)) {
      u64 ci = (u64)cert[ev_base + ev_idx];
      if (ci >= n_cls) { return 0ULL; }
      if (vxg2_check_subsumed_slot(cnf, (u64)cl_offs[ci], vals,
                                   vptr, k, m) == 0ULL) {
        return 0ULL;
      }
      got_mask64 = got_mask64 | (1ULL << (u64)m);
      ev_idx = ev_idx + 1ULL;
    }
    m = m + 1u;
  }
  if (got_mask64 != vxg2_expected_mask64(k, rhs)) { return 0ULL; }
  u64 rbase = n_xors * 8ULL;
  xor_pool[rbase + 0ULL] = k;
  xor_pool[rbase + 1ULL] = rhs;
  u64 w = 0ULL;
  while (w < 6ULL) {
    xor_pool[rbase + 2ULL + w] = (w < (u64)k) ? vptr[w] : 0u;
    w = w + 1ULL;
  }
  if (k == 1u) {
    u32 ulit = (vptr[0ULL] << 1) | (rhs ^ 1u);
    if (vals[(u64)(ulit ^ 1u)] != 0u) { return 2ULL; }
    vals[(u64)ulit] = 1u;
    tmp_lits[0ULL] = ulit;
    vxg2_append_clause(work, tmp_lits, 1ULL);
  }
  return 1ULL;
}

u64 vxg2_toggle_sources(const u32 *cert, u64 spos, u64 n_srcs,
                        u32 *work, u64 n_xors) {
  u32 *xor_pool = work + 49152ULL;
  u32 *mrk = work + 65536ULL;
  u32 *tq = work + 81920ULL;
  u32 xor_rhs = 0u;
  u64 tcnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_srcs) {
    u64 src = (u64)cert[spos + i];
    if (src >= n_xors) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0xFFFFFFFFFFFFFFFFULL;
    }
    u64 rbase = src * 8ULL;
    u64 bk = (u64)xor_pool[rbase + 0ULL];
    xor_rhs = xor_rhs ^ xor_pool[rbase + 1ULL];
    u64 t = 0ULL;
    while (t < bk) {
      u32 bv = xor_pool[rbase + 2ULL + t];
      if (tcnt >= 16384ULL || mrk[(u64)bv] > 1u) {
        vxg2_clear_marks(mrk, tq, tcnt);
        return 0xFFFFFFFFFFFFFFFFULL;
      }
      mrk[(u64)bv] = mrk[(u64)bv] ^ 1u;
      tq[tcnt] = bv;
      tcnt = tcnt + 1ULL;
      t = t + 1ULL;
    }
    i = i + 1ULL;
  }
  return (tcnt << 1) | (u64)xor_rhs;
}

u64 vxg2_step_xor_comb(const u32 *cert, u64 cpos, u32 *work,
                       u64 n_xors, u64 nv) {
  u64 n_srcs = (u64)cert[cpos + 1ULL];
  u64 out_k = (u64)cert[cpos + 2ULL];
  u32 rhs = cert[cpos + 3ULL];
  u32 emit_f = cert[cpos + 4ULL];
  if (n_srcs == 0ULL || out_k > 6ULL || rhs > 1u || n_xors >= 2048ULL) {
    return 0ULL;
  }
  u64 packed = vxg2_toggle_sources(cert, cpos + 5ULL, n_srcs, work, n_xors);
  if (packed == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 tcnt = packed >> 1;
  u32 xor_rhs = (u32)(packed & 1ULL);
  u32 *vals = work + 32768ULL;
  u32 *xor_pool = work + 49152ULL;
  u32 *mrk = work + 65536ULL;
  u32 *tq = work + 81920ULL;
  u32 *tmp_lits = work + 98304ULL;
  if (xor_rhs != rhs) {
    vxg2_clear_marks(mrk, tq, tcnt);
    return 0ULL;
  }
  u64 ov_pos = cpos + 5ULL + n_srcs;
  u32 prev_ov = 0u;
  u64 j = 0ULL;
  while (j < out_k) {
    u32 ov = cert[ov_pos + j];
    if ((u64)ov >= nv || (j > 0ULL && ov <= prev_ov) || mrk[(u64)ov] != 1u) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
    mrk[(u64)ov] = 0u;
    prev_ov = ov;
    j = j + 1ULL;
  }
  u64 q = 0ULL;
  while (q < tcnt) {
    if (mrk[(u64)tq[q]] != 0u) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
    q = q + 1ULL;
  }
  u64 rbase = n_xors * 8ULL;
  xor_pool[rbase + 0ULL] = (u32)out_k;
  xor_pool[rbase + 1ULL] = rhs;
  u64 w = 0ULL;
  while (w < 6ULL) {
    xor_pool[rbase + 2ULL + w] = (w < out_k) ? cert[ov_pos + w] : 0u;
    w = w + 1ULL;
  }
  if (out_k == 0ULL && rhs == 1u) { return 2ULL; }
  if (emit_f != 0u && out_k > 0ULL) {
    if (out_k == 1ULL) {
      u32 v0 = cert[ov_pos];
      u32 ulit = (v0 << 1) | (rhs ^ 1u);
      if (vals[(u64)(ulit ^ 1u)] != 0u) { return 2ULL; }
      vals[(u64)ulit] = 1u;
      tmp_lits[0ULL] = ulit;
      vxg2_append_clause(work, tmp_lits, 1ULL);
    } else if (out_k == 2ULL) {
      u32 v0 = cert[ov_pos];
      u32 v1 = cert[ov_pos + 1ULL];
      tmp_lits[0ULL] = (v0 << 1) | rhs;
      tmp_lits[1ULL] = (v1 << 1) | 1u;
      vxg2_append_clause(work, tmp_lits, 2ULL);
      tmp_lits[0ULL] = (v0 << 1) | (rhs ^ 1u);
      tmp_lits[1ULL] = v1 << 1;
      vxg2_append_clause(work, tmp_lits, 2ULL);
    } else if (out_k == 3ULL || out_k == 4ULL) {
      u32 lim = 1u << (u32)out_k;
      u32 m = 0u;
      while (m < lim) {
        if ((vxg2_popcnt32(m) & 1u) == (rhs ^ 1u)) {
          u64 u = 0ULL;
          while (u < out_k) {
            u32 vu = cert[ov_pos + u];
            tmp_lits[u] = (vu << 1) | ((m >> (u32)u) & 1u);
            u = u + 1ULL;
          }
          vxg2_append_clause(work, tmp_lits, out_k);
        }
        m = m + 1u;
      }
    }
  }
  return 1ULL;
}

u64 vxg2_cert_gauss_clause(const u32 *cert, u64 cpos, u32 *work,
                           u64 n_xors, u64 nv) {
  u64 n_srcs = (u64)cert[cpos + 1ULL];
  u64 n_rv = (u64)cert[cpos + 2ULL];
  u32 imp_lit = cert[cpos + 3ULL];
  if (n_srcs == 0ULL || n_rv > 64ULL) { return 0ULL; }
  u64 packed = vxg2_toggle_sources(cert, cpos + 4ULL, n_srcs, work, n_xors);
  if (packed == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 tcnt = packed >> 1;
  u32 xor_rhs = (u32)(packed & 1ULL);
  u32 *vals = work + 32768ULL;
  u32 *mrk = work + 65536ULL;
  u32 *tq = work + 81920ULL;
  u32 *tmp_lits = work + 98304ULL;
  u64 rv_pos = cpos + 4ULL + n_srcs;
  u64 cl_off = (imp_lit == 0xFFFFFFFFu) ? 0ULL : 1ULL;
  if (imp_lit != 0xFFFFFFFFu) {
    if ((u64)imp_lit >= nv * 2ULL) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
    tmp_lits[0ULL] = imp_lit;
  }
  u64 j = 0ULL;
  while (j < n_rv) {
    u32 rv = cert[rv_pos + j * 2ULL];
    u32 pol = cert[rv_pos + j * 2ULL + 1ULL];
    if ((u64)rv >= nv || pol > 1u || tcnt >= 16384ULL || mrk[(u64)rv] > 1u) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
    mrk[(u64)rv] = mrk[(u64)rv] ^ 1u;
    tq[tcnt] = rv;
    tcnt = tcnt + 1ULL;
    xor_rhs = xor_rhs ^ pol;
    tmp_lits[cl_off + j] = (rv << 1) | pol;
    j = j + 1ULL;
  }
  if (imp_lit == 0xFFFFFFFFu) {
    if (xor_rhs != 1u) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
  } else {
    u64 iv = (u64)(imp_lit >> 1);
    u32 req_rhs = (imp_lit & 1u) ^ 1u;
    if (mrk[iv] != 1u || xor_rhs != req_rhs) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
    mrk[iv] = 0u;
  }
  u64 q = 0ULL;
  while (q < tcnt) {
    if (mrk[(u64)tq[q]] != 0u) {
      vxg2_clear_marks(mrk, tq, tcnt);
      return 0ULL;
    }
    q = q + 1ULL;
  }
  u64 tot_lits = cl_off + n_rv;
  if (tot_lits == 0ULL) { return 2ULL; }
  if (tot_lits == 1ULL) {
    u32 ul = tmp_lits[0ULL];
    if (vals[(u64)(ul ^ 1u)] != 0u) { return 2ULL; }
    vals[(u64)ul] = 1u;
  }
  vxg2_append_clause(work, tmp_lits, tot_lits);
  return 1ULL;
}

u64 vxg2_verify_and_apply(const u32 *cnf, const u32 *cert, u64 cwords, u32 *work) {
  u64 nv = (u64)cnf[1ULL];
  u64 n_cls = (u64)cnf[2ULL];
  u64 tot_w = (u64)cnf[3ULL];
  vxg2_copy_u32(work, cnf, tot_w);
  if (cwords < 4ULL || cert[0ULL] != 0x32475856u) { return 1ULL; }
  u32 flags = cert[1ULL];
  u64 n_steps = (u64)cert[2ULL];
  u64 decl_cw = (u64)cert[3ULL];
  if (decl_cw != cwords) { return 1ULL; }
  u32 *cl_offs = work + 16384ULL;
  u32 *vals = work + 32768ULL;
  u32 *mrk = work + 65536ULL;
  u32 *tmp_lits = work + 98304ULL;
  vxg2_zero_u32(vals, nv * 2ULL);
  vxg2_zero_u32(mrk, nv);

  u64 n_xors = 0ULL;
  u64 cpos = 4ULL;
  u64 s = 0ULL;
  while (s < n_steps) {
    if (cpos >= cwords) { return 1ULL; }
    u32 kind = cert[cpos];
    if (kind == 1u) {
      if (cwords - cpos < 3ULL) { return 1ULL; }
      u64 ci = (u64)cert[cpos + 1ULL];
      u32 ulit = cert[cpos + 2ULL];
      if (ci >= n_cls) { return 1ULL; }
      if (ulit != 0xFFFFFFFFu && (u64)ulit >= nv * 2ULL) { return 1ULL; }
      if (vxg2_check_bcp_clause(cnf, (u64)cl_offs[ci], ulit, vals) == 0ULL) {
        return 1ULL;
      }
      if (ulit == 0xFFFFFFFFu) { return 20ULL; }
      if (vals[(u64)(ulit ^ 1u)] != 0u) { return 20ULL; }
      vals[(u64)ulit] = 1u;
      tmp_lits[0ULL] = ulit;
      vxg2_append_clause(work, tmp_lits, 1ULL);
      cpos = cpos + 3ULL;
    } else if (kind == 2u) {
      if (cwords - cpos < 4ULL) { return 1ULL; }
      u32 k = cert[cpos + 1ULL];
      if (k < 1u || k > 6u) { return 1ULL; }
      u64 need = 3ULL + (u64)k + (1ULL << (u64)(k - 1u));
      if (cwords - cpos < need) { return 1ULL; }
      u64 st = vxg2_step_base_xor(cnf, cert, cpos, work, n_xors);
      if (st == 0ULL) { return 1ULL; }
      if (st == 2ULL) { return 20ULL; }
      n_xors = n_xors + 1ULL;
      cpos = cpos + need;
    } else if (kind == 3u) {
      if (cwords - cpos < 5ULL) { return 1ULL; }
      u64 n_srcs = (u64)cert[cpos + 1ULL];
      u64 out_k = (u64)cert[cpos + 2ULL];
      if (n_srcs > cwords || out_k > 6ULL ||
          cwords - cpos < 5ULL + n_srcs + out_k) {
        return 1ULL;
      }
      u64 st = vxg2_step_xor_comb(cert, cpos, work, n_xors, nv);
      if (st == 0ULL) { return 1ULL; }
      if (st == 2ULL) { return 20ULL; }
      n_xors = n_xors + 1ULL;
      cpos = cpos + 5ULL + n_srcs + out_k;
    } else if (kind == 4u) {
      if (cwords - cpos < 4ULL) { return 1ULL; }
      u64 n_srcs = (u64)cert[cpos + 1ULL];
      u64 n_rv = (u64)cert[cpos + 2ULL];
      if (n_srcs > cwords || n_rv > 64ULL ||
          cwords - cpos < 4ULL + n_srcs + n_rv * 2ULL) {
        return 1ULL;
      }
      u64 st = vxg2_cert_gauss_clause(cert, cpos, work, n_xors, nv);
      if (st == 0ULL) { return 1ULL; }
      if (st == 2ULL) { return 20ULL; }
      cpos = cpos + 4ULL + n_srcs + n_rv * 2ULL;
    } else {
      return 1ULL;
    }
    s = s + 1ULL;
  }
  (void)flags;
  return 1ULL;
}

u64 vxg2_gauss_bytes(const u32 *in_cnf, u64 len1, const u8 *in2, u64 len2,
                     u32 *out_work, u64 n) {
  (void)in2;
  (void)len2;
  if ((len1 & 3ULL) != 0ULL || len1 < 16ULL || len1 > 65536ULL) { return 0ULL; }
  if (n < 1048576ULL) { return 0ULL; }
  u64 cnf_words = len1 >> 2ULL;
  u32 *cl_offs = out_work + 16384ULL;
  if (vxg2_scan_clauses(in_cnf, cnf_words, cl_offs, 16384ULL) == 0ULL) {
    return 0ULL;
  }
  u64 tot_w = (u64)in_cnf[3ULL];
  vxg2_copy_u32(out_work, in_cnf, tot_w);

  u64 host_bytes = 524288ULL;
  u64 wcap = (n - host_bytes) & (~65535ULL);
  if (wcap < 524288ULL || wcap > 33554432ULL) { return 1ULL; }
  u64 vm_ctx = ((u64)out_work) + 458752ULL;
  u64 mem_base = ((u64)out_work) + host_bytes;
  u64 *vm = (u64 *)vm_ctx;
  vm[0ULL] = mem_base;
  vm[1ULL] = wcap;
  vm[2ULL] = wcap;

  u32 *w_in = (u32 *)(mem_base + 16384ULL);
  vxg2_copy_u32(w_in, in_cnf, tot_w);
  u32 out_off32 = 81920u;
  u32 out_max32 = 131072u;
  u32 w_st = 0u;
  u64 w_rem = 0ULL;
  u32 w_len = 0u;
  C0_TIE3(w_st, w_rem, w_len,
          vibesat_wasm_vxg2(vm_ctx, 80000000ULL, 16384u, out_off32, out_max32));
  (void)w_rem;
  if (w_st != 0u || w_len < 16u || w_len > out_max32 || (w_len & 3u) != 0u) {
    return 1ULL;
  }
  const u32 *cert = (const u32 *)(mem_base + (u64)out_off32);
  return vxg2_verify_and_apply(in_cnf, cert, (u64)(w_len >> 2u), out_work);
}
"

/-- Open `VXG2` host `Module` declaring `vxg2_wasm_extern`. -/
def vxg2HostMod : Module :=
  { fns := vxg2_fns, externs := [vxg2_wasm_extern], exits := [] }

/-! ## Separation-Logic Function Contracts (`Spec`) -/

/-- Canonical `XFree` contract for external lowered Wasm `vibesat_wasm_vxg2`. -/
def vxg2WasmExternSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun (vmCtx, fuel, _, _, _, ()) m Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R m ∧
      ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m'

def vxg2Popcnt32Spec : Spec [i32] [i32] :=
  fun ⟨x, ⟨⟩⟩ mem Q _ => Q (vxg2Popcnt32 x, ()) mem

def vxg2ExpectedMask64Spec : Spec [i32, i32] [i64] :=
  fun ⟨k, rhs, ⟨⟩⟩ mem Q _ =>
    Q (parityMask64 k.toNat (rhs != 0#32), ()) mem

def vxg2CopySpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨dst, src, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ds ss : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) dst ds ⋆ array (t := i32) src ss ⋆ R) mem ∧
      n.toNat ≤ ds.length ∧ n.toNat ≤ ss.length ∧
      ds.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧
      ∀ (ds' : List (BitVec 32)) (mem' : Mem 64),
        ds'.length = ds.length →
        ds'.take n.toNat = ss.take n.toNat →
        ds'.drop n.toNat = ds.drop n.toNat →
        (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) mem' →
        Q (n, ()) mem'

def vxg2ZeroSpec : Spec [i64, i64] [i64] :=
  fun ⟨arr, n, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ R) mem ∧
      n.toNat ≤ as0.length ∧ as0.length < 2 ^ 60 ∧
      ∀ (as' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length →
        (∀ i < n.toNat, as'.getD i 0#32 = 0#32) →
        (array (t := i32) arr as' ⋆ R) mem' →
        Q (n, ()) mem'

def vxg2ClearMarksSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨mrk, tq, tcnt, ⟨⟩⟩ mem Q _ =>
    ∃ (ms qs : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      (array (t := i32) mrk ms ⋆ array (t := i32) tq qs ⋆ R) mem ∧
      tcnt.toNat ≤ qs.length ∧ nv ≤ ms.length ∧
      ms.length < 2 ^ 60 ∧ qs.length < 2 ^ 60 ∧
      (∀ i < tcnt.toNat, (qs.getD i 0#32).toNat < nv) ∧
      (∀ v < nv, ms.getD v 0#32 ≠ 0#32 → ∃ i < tcnt.toNat, (qs.getD i 0#32).toNat = v) ∧
      ∀ (ms' : List (BitVec 32)) (mem' : Mem 64),
        ms'.length = ms.length →
        (∀ v < nv, ms'.getD v 0#32 = 0#32) →
        (array (t := i32) mrk ms' ⋆ array (t := i32) tq qs ⋆ R) mem' →
        Q (tcnt, ()) mem'

def vxg2AppendClauseSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨outCnf, litsPtr, clen, ⟨⟩⟩ mem Q _ =>
    ∃ (outWs litWs : List (BitVec 32)) (nv : Nat) (F0 Facc : List (List Nat))
      (R : Mem 64 → Prop),
      (array (t := i32) outCnf outWs ⋆ array (t := i32) litsPtr litWs ⋆ R) mem ∧
      outWs.length = 16384 ∧ clen.toNat ≤ litWs.length ∧ litWs.length < 2 ^ 60 ∧
      Cnf1Decoded outWs nv Facc ∧
      Vxg2StreamInv nv F0 Facc ∧
      (∀ l ∈ (litWs.take clen.toNat).map BitVec.toNat, l < 2 * nv) ∧
      (∀ α : Nat → Bool, ClausesSat α F0 →
        ClauseSat α ((litWs.take clen.toNat).map BitVec.toNat)) ∧
      ∀ (r : BitVec 64) (outWs' : List (BitVec 32)) (mem' : Mem 64),
        outWs'.length = 16384 →
        (r = 0#64 ∨ r = 1#64) →
        (∃ Facc' : List (List Nat), Cnf1Decoded outWs' nv Facc' ∧
          Vxg2StreamInv nv F0 Facc') →
        (array (t := i32) outCnf outWs' ⋆ array (t := i32) litsPtr litWs ⋆ R) mem' →
        Q (r, ()) mem'

def vxg2ScanClausesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (cs os : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os ⋆ R) mem ∧
      cnfWords.toNat = cs.length ∧ cap.toNat = os.length ∧
      cs.length < 2 ^ 32 ∧ os.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
        os'.length = os.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) mem' →
        (r = 1#64 →
          4 ≤ cs.length ∧
          cs.getD 0 0#32 = cnf1Magic ∧
          (cs.getD 1 0#32).toNat ≤ 8192 ∧
          (cs.getD 2 0#32).toNat ≤ cap.toNat ∧
          4 ≤ (cs.getD 3 0#32).toNat ∧
          (cs.getD 3 0#32).toNat ≤ cs.length ∧
          (cs.getD 3 0#32).toNat ≤ cap.toNat ∧
          ∃ cls : List (List Nat),
            ScanClausesRel cs (2 * (cs.getD 1 0#32).toNat) 4 (cs.getD 3 0#32).toNat
              (os'.take (cs.getD 2 0#32).toNat) cls) →
        Q (r, ()) mem'

def vxg2CheckBcpClauseSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun ⟨cnf, cOff, ulit, vals, ⟨⟩⟩ mem Q _ =>
    ∃ (cs vs : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) vals vs ⋆ R) mem ∧
      cOff.toNat < cs.length ∧
      cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length ∧
      (∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) ∧
      2 * nv ≤ vs.length ∧ cs.length < 2 ^ 60 ∧ vs.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ l ∈ decodeClauseAt cs cOff.toNat,
          l = ulit.toNat ∨ vs.getD (l ^^^ 1) 0#32 ≠ 0#32) →
        Q (r, ()) mem

def vxg2CheckSubsumedSlotSpec : Spec [i64, i64, i64, i64, i32, i32] [i64] :=
  fun ⟨cnf, cOff, vals, varsPtr, k, m, ⟨⟩⟩ mem Q _ =>
    ∃ (cs vs vws : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) vals vs ⋆
        array (t := i32) varsPtr vws ⋆ R) mem ∧
      cOff.toNat < cs.length ∧
      cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length ∧
      (∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) ∧
      k.toNat ≤ 6 ∧ k.toNat ≤ vws.length ∧ m.toNat < 2 ^ k.toNat ∧
      (∀ t < k.toNat, (vws.getD t 0#32).toNat < nv) ∧
      2 * nv ≤ vs.length ∧
      cs.length < 2 ^ 60 ∧ vs.length < 2 ^ 60 ∧ vws.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ClauseSubsumesXorMask vs
          ((vws.take k.toNat).map BitVec.toNat) m.toNat (decodeClauseAt cs cOff.toNat)) →
        Q (r, ()) mem

/-- Spatial layout of the 7 fixed `16,384`-word `u32` host slices in `[work, work + 458752)`. -/
def Vxg2WorkSlices (work : BitVec 64)
    (outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) work outWs ⋆
  array (t := i32) (work + 65536#64) offsWs ⋆
  array (t := i32) (work + 131072#64) valsWs ⋆
  array (t := i32) (work + 196608#64) poolWs ⋆
  array (t := i32) (work + 262144#64) mrkWs ⋆
  array (t := i32) (work + 327680#64) tqWs ⋆
  array (t := i32) (work + 393216#64) tmpWs

def Vxg2SliceLens (outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32)) : Prop :=
  outWs.length = 16384 ∧ offsWs.length = 16384 ∧ valsWs.length = 16384 ∧
  poolWs.length = 16384 ∧ mrkWs.length = 16384 ∧ tqWs.length = 16384 ∧
  tmpWs.length = 16384

/-- Decode row `rid` (`rid < nXors`) from `poolWs[8 * rid ..< 8 * rid + 8]`. -/
def decodePoolRow (poolWs : List (BitVec 32)) (rid : Nat) : XorRow :=
  let rbase := 8 * rid
  let k := (poolWs.getD rbase 0#32).toNat
  let rhs := poolWs.getD (rbase + 1) 0#32 != 0#32
  let vs := (slice32 poolWs (rbase + 2) k).map BitVec.toNat
  ⟨vs, rhs⟩

/-- Soundness of the first `nXors` (`<= 2048`) rows stored in `poolWs`. -/
def PoolRowsOk (F0 : List (List Nat)) (nv nXors : Nat) (poolWs : List (BitVec 32)) : Prop :=
  nXors ≤ 2048 ∧
  ∀ rid < nXors,
    let rbase := 8 * rid
    let k := (poolWs.getD rbase 0#32).toNat
    k ≤ 6 ∧
    (poolWs.getD (rbase + 1) 0#32).toNat ≤ 1 ∧
    (∀ v ∈ (decodePoolRow poolWs rid).vars, v < nv) ∧
    XorRowEntailed F0 (decodePoolRow poolWs rid)

def vxg2StepBaseXorSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cert, cpos, work, nXors, ⟨⟩⟩ mem Q _ =>
    ∃ (cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32))
      (nv : Nat) (F0 Facc : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) mem ∧
      Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ∧
      nv = (cs.getD 1 0#32).toNat ∧ nv ≤ 8192 ∧ cs.length ≤ 16384 ∧
      Cnf1Decoded cs nv F0 ∧
      ScanClausesRel cs (2 * nv) 4 (cs.getD 3 0#32).toNat
        (offsWs.take (cs.getD 2 0#32).toNat) F0 ∧
      Cnf1Decoded outWs nv Facc ∧
      Vxg2StreamInv nv F0 Facc ∧
      ValsSound F0 (2 * nv) valsWs ∧
      PoolRowsOk F0 nv nXors.toNat poolWs ∧
      cpos.toNat + 3 ≤ certs.length ∧ certs.length < 2 ^ 60 ∧
      1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat ∧
      (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6 ∧
      cpos.toNat + 3 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
        2 ^ ((certs.getD (cpos.toNat + 1) 0#32).toNat - 1) ≤ certs.length ∧
      ∀ (r : BitVec 64) (outWs' valsWs' poolWs' tmpWs' : List (BitVec 32)) (mem' : Mem 64),
        Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs tqWs tmpWs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        ValsSound F0 (2 * nv) valsWs' →
        (∃ Facc', Cnf1Decoded outWs' nv Facc' ∧ Vxg2StreamInv nv F0 Facc') →
        (r = 1#64 → PoolRowsOk F0 nv (nXors.toNat + 1) poolWs') →
        (r = 2#64 → ¬SatExists F0) →
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs tqWs tmpWs' ⋆ R) mem' →
        Q (r, ()) mem'

def vxg2ToggleSourcesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cert, spos, nSrcs, work, nXors, ⟨⟩⟩ mem Q _ =>
    ∃ (certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32))
      (nv : Nat) (F0 : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) mem ∧
      Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ∧
      nv ≤ 8192 ∧ spos.toNat + nSrcs.toNat ≤ certs.length ∧ certs.length < 2 ^ 60 ∧
      PoolRowsOk F0 nv nXors.toNat poolWs ∧
      (∀ v < nv, mrkWs.getD v 0#32 = 0#32) ∧
      ∀ (r : BitVec 64) (mrkWs' tqWs' : List (BitVec 32)) (mem' : Mem 64),
        mrkWs'.length = 16384 → tqWs'.length = 16384 →
        (array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs' tqWs' tmpWs ⋆ R) mem' →
        (r = 0xFFFFFFFFFFFFFFFF#64 → ∀ v < nv, mrkWs'.getD v 0#32 = 0#32) →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          let tcnt := (r >>> 1).toNat
          let xorRhs := (r &&& 1#64) != 0#64
          tcnt ≤ 16384 ∧
          (∀ v < nv, mrkWs'.getD v 0#32 = 0#32 ∨ mrkWs'.getD v 0#32 = 1#32) ∧
          (∀ i < tcnt, (tqWs'.getD i 0#32).toNat < nv) ∧
          (∀ v < nv, mrkWs'.getD v 0#32 ≠ 0#32 →
            ∃ i < tcnt, (tqWs'.getD i 0#32).toNat = v) ∧
          (∀ α : Nat → Bool, ClausesSat α F0 →
            xorMrk32Sum mrkWs' α nv = xorRhs)) →
        Q (r, ()) mem'

def vxg2StepXorCombSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cpos, work, nXors, nv, ⟨⟩⟩ mem Q _ =>
    ∃ (certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32))
      (F0 Facc : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) mem ∧
      Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ∧
      nv.toNat ≤ 8192 ∧ cpos.toNat + 5 ≤ certs.length ∧ certs.length < 2 ^ 60 ∧
      cpos.toNat + 5 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
        (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length ∧
      Cnf1Decoded outWs nv.toNat Facc ∧
      Vxg2StreamInv nv.toNat F0 Facc ∧
      ValsSound F0 (2 * nv.toNat) valsWs ∧
      PoolRowsOk F0 nv.toNat nXors.toNat poolWs ∧
      (∀ v < nv.toNat, mrkWs.getD v 0#32 = 0#32) ∧
      ∀ (r : BitVec 64) (outWs' valsWs' poolWs' mrkWs' tqWs' tmpWs' : List (BitVec 32))
        (mem' : Mem 64),
        Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (∀ v < nv.toNat, mrkWs'.getD v 0#32 = 0#32) →
        ValsSound F0 (2 * nv.toNat) valsWs' →
        (∃ Facc', Cnf1Decoded outWs' nv.toNat Facc' ∧ Vxg2StreamInv nv.toNat F0 Facc') →
        (r = 1#64 → PoolRowsOk F0 nv.toNat (nXors.toNat + 1) poolWs') →
        (r = 2#64 → ¬SatExists F0) →
        (array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' ⋆ R) mem' →
        Q (r, ()) mem'

def vxg2CertGaussClauseSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cpos, work, nXors, nv, ⟨⟩⟩ mem Q _ =>
    ∃ (certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32))
      (F0 Facc : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) mem ∧
      Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ∧
      nv.toNat ≤ 8192 ∧ cpos.toNat + 4 ≤ certs.length ∧ certs.length < 2 ^ 60 ∧
      cpos.toNat + 4 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
        2 * (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length ∧
      Cnf1Decoded outWs nv.toNat Facc ∧
      Vxg2StreamInv nv.toNat F0 Facc ∧
      ValsSound F0 (2 * nv.toNat) valsWs ∧
      PoolRowsOk F0 nv.toNat nXors.toNat poolWs ∧
      (∀ v < nv.toNat, mrkWs.getD v 0#32 = 0#32) ∧
      ∀ (r : BitVec 64) (outWs' valsWs' mrkWs' tqWs' tmpWs' : List (BitVec 32))
        (mem' : Mem 64),
        Vxg2SliceLens outWs' offsWs valsWs' poolWs mrkWs' tqWs' tmpWs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (∀ v < nv.toNat, mrkWs'.getD v 0#32 = 0#32) →
        ValsSound F0 (2 * nv.toNat) valsWs' →
        (∃ Facc', Cnf1Decoded outWs' nv.toNat Facc' ∧ Vxg2StreamInv nv.toNat F0 Facc') →
        (r = 2#64 → ¬SatExists F0) →
        (array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outWs' offsWs valsWs' poolWs mrkWs' tqWs' tmpWs' ⋆ R) mem' →
        Q (r, ()) mem'

def vxg2VerifyAndApplySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cert, cwords, work, ⟨⟩⟩ mem Q _ =>
    ∃ (cs certs outWs offsWs valsWs poolWs mrkWs tqWs tmpWs : List (BitVec 32))
      (nv0 : Nat) (F0 : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) mem ∧
      Vxg2SliceLens outWs offsWs valsWs poolWs mrkWs tqWs tmpWs ∧
      cwords.toNat = certs.length ∧ certs.length < 2 ^ 32 ∧ cs.length ≤ 16384 ∧
      nv0 ≤ 8192 ∧ Cnf1Decoded cs nv0 F0 ∧
      ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
        (offsWs.take (cs.getD 2 0#32).toNat) F0 ∧
      ∀ (r : BitVec 64) (outWs' valsWs' poolWs' mrkWs' tqWs' tmpWs' : List (BitVec 32))
        (mem' : Mem 64),
        Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' →
        (r = 1#64 ∨ r = 20#64) →
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' ⋆ R) mem' →
        (r = 20#64 → ¬SatExists F0) →
        (r = 1#64 → ∃ outCls, Cnf1Decoded outWs' nv0 outCls ∧
          (SatExists outCls ↔ SatExists F0)) →
        Q (r, ()) mem'

def vxg2GaussBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨inCnf, len1, in2, len2, outWork, n, ⟨⟩⟩ mem Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) mem ∧
      len1.toNat = bs1.length ∧ len2.toNat = bs2.length ∧
      inCnf.toNat + bs1.length < 2 ^ 64 ∧
      in2.toNat + bs2.length < 2 ^ 64 ∧
      outWork.toNat + n.toNat < 2 ^ 64 ∧
      ∀ (r : BitVec 64) (mem' : Mem 64),
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        (r = 0#64 → (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) mem') →
        (r = 20#64 → 1048576 ≤ n.toNat ∧
          ∃ (inWs : List (BitVec 32)) (inNv : Nat) (inCls : List (List Nat)),
            bytesOf (t := i32) inWs = bs1 ∧
            Cnf1Decoded inWs inNv inCls ∧
            ¬SatExists inCls ∧
            (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) mem') →
        (r = 1#64 → 1048576 ≤ n.toNat ∧
          ∃ (inWs outWs : List (BitVec 32)) (inNv : Nat) (inCls outCls : List (List Nat)),
            bytesOf (t := i32) inWs = bs1 ∧
            outWs.length = 16384 ∧
            Cnf1Decoded inWs inNv inCls ∧
            Cnf1Decoded outWs inNv outCls ∧
            (SatExists outCls ↔ SatExists inCls) ∧
            (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outWs ⋆
              region (outWork + 65536#64) (n.toNat - 65536) ⋆ R) mem') →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.Vibesat.Xor
