/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Examples.Sundance.Check.Header
import LeanQbe.T.Examples.Sundance.Check.HeaderElab
meta import LeanQbe.T.Examples.Sundance.Check.Header

/-!
# Sundance `PROB`/`CERT` Structural & Type Validators (`Sundance/Check/Validate.lean`)

Extended C0 wire-reading helpers (`sc_align8`, `sc_rd32`, `sc_rd64`, `sc_is_valid_node_op`,
`sc_is_valid_step_op`, `sc_prob_section_off`, `sc_cert_section_off`, `sc_find_step_off`,
`sc_check_prob_typed`) and the two canonical validation entry points (`sc_validate_prob`,
`sc_validate_cert`).

Zero recursion, `<= 6` arguments per function, alignment-safe byte loads (UBSan clean),
strictly data-pure public interface (private `HeaderElab` import per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check.Validate

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

sundance_c0! validate "
#include \"sundance_check_internal.h\"

u64 sc_align8(u64 n) {
  return ((n + 7ULL) >> 3ULL) << 3ULL;
}

u64 sc_rd32(u64 buf_ptr, u64 off) {
  u8 *p = (u8 *)(buf_ptr + off);
  u64 b0 = (u64)p[0];
  u64 b1 = (u64)p[1];
  u64 b2 = (u64)p[2];
  u64 b3 = (u64)p[3];
  return b0 | (b1 << 8ULL) | (b2 << 16ULL) | (b3 << 24ULL);
}

u64 sc_rd64(u64 buf_ptr, u64 off) {
  u64 lo = sc_rd32(buf_ptr, off);
  u64 hi = sc_rd32(buf_ptr, off + 4ULL);
  return lo | (hi << 32ULL);
}

u64 sc_is_valid_node_op(u64 op) {
  if (op <= 0x000FULL) { return 1ULL; }
  if (op >= 0x0020ULL && op <= 0x003EULL) { return 1ULL; }
  if (op >= 0x0040ULL && op <= 0x006EULL) { return 1ULL; }
  if (op >= 0x0080ULL && op <= 0x0082ULL) { return 1ULL; }
  if (op >= 0x0090ULL && op <= 0x0095ULL) { return 1ULL; }
  if (op >= 0x00A0ULL && op <= 0x00A4ULL) { return 1ULL; }
  if (op >= 0x00B0ULL && op <= 0x00D5ULL) { return 1ULL; }
  return 0ULL;
}

u64 sc_is_valid_step_op(u64 opc) {
  if (opc >= 0x0001ULL && opc <= 0x0004ULL) { return 1ULL; }
  if (opc >= 0x0010ULL && opc <= 0x001AULL) { return 1ULL; }
  if (opc >= 0x0020ULL && opc <= 0x003CULL) { return 1ULL; }
  if (opc >= 0x0040ULL && opc <= 0x0054ULL) { return 1ULL; }
  if (opc >= 0x0060ULL && opc <= 0x0064ULL) { return 1ULL; }
  if (opc >= 0x0070ULL && opc <= 0x0073ULL) { return 1ULL; }
  if (opc >= 0x0080ULL && opc <= 0x0088ULL) { return 1ULL; }
  if (opc >= 0x0090ULL && opc <= 0x0099ULL) { return 1ULL; }
  if (opc >= 0x00A0ULL && opc <= 0x00ACULL) { return 1ULL; }
  if (opc >= 0x00B0ULL && opc <= 0x00B3ULL) { return 1ULL; }
  if (opc >= 0x00C0ULL && opc <= 0x00CEULL) { return 1ULL; }
  if (opc >= 0x00D0ULL && opc <= 0x00D9ULL) { return 1ULL; }
  if (opc >= 0x00E0ULL && opc <= 0x00E9ULL) { return 1ULL; }
  return 0ULL;
}

u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id) {
  u64 off = SC_HDR_BYTES;
  if (sec_id == 0ULL) { return off; }
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  off = sc_align8(off + n_sorts * 16ULL);
  if (sec_id == 1ULL) { return off; }
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  off = sc_align8(off + n_syms * 16ULL);
  if (sec_id == 2ULL) { return off; }
  u64 n_nodes = sc_rd32(prob_ptr, 16ULL);
  off = sc_align8(off + n_nodes * 16ULL);
  if (sec_id == 3ULL) { return off; }
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  off = sc_align8(off + n_pool * 4ULL);
  if (sec_id == 4ULL) { return off; }
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  off = sc_align8(off + n_lit * 8ULL);
  if (sec_id == 5ULL) { return off; }
  u64 n_asserts = sc_rd32(prob_ptr, 28ULL);
  off = sc_align8(off + n_asserts * 4ULL);
  if (sec_id == 6ULL) { return off; }
  u64 n_lemmas = sc_rd32(prob_ptr, 32ULL);
  off = sc_align8(off + n_lemmas * 4ULL);
  if (sec_id == 7ULL) { return off; }
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  return sc_align8(off + n_dt * 4ULL);
}

u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id) {
  u64 off = SC_HDR_BYTES;
  if (sec_id == 0ULL) { return off; }
  u64 n_sx = sc_rd32(cert_ptr, 8ULL);
  off = sc_align8(off + n_sx * 16ULL);
  if (sec_id == 1ULL) { return off; }
  u64 n_ymx = sc_rd32(cert_ptr, 12ULL);
  off = sc_align8(off + n_ymx * 16ULL);
  if (sec_id == 2ULL) { return off; }
  u64 n_nx = sc_rd32(cert_ptr, 16ULL);
  off = sc_align8(off + n_nx * 16ULL);
  if (sec_id == 3ULL) { return off; }
  u64 n_px = sc_rd32(cert_ptr, 20ULL);
  off = sc_align8(off + n_px * 4ULL);
  if (sec_id == 4ULL) { return off; }
  u64 n_lx = sc_rd32(cert_ptr, 24ULL);
  off = sc_align8(off + n_lx * 8ULL);
  if (sec_id == 5ULL) { return off; }
  u64 sw = sc_rd32(cert_ptr, 32ULL);
  off = sc_align8(off + sw * 4ULL);
  if (sec_id == 6ULL) { return off; }
  u64 ab = sc_rd32(cert_ptr, 44ULL);
  return sc_align8(off + ab);
}

u64 sc_find_step_off(u64 cert_ptr, u64 step_off, u64 step_words, u64 target_idx) {
  u64 pos = 0ULL;
  u64 s = 0ULL;
  while (s < target_idx) {
    if (pos + 4ULL > step_words) { return 0ULL; }
    u64 np = sc_rd32(cert_ptr, step_off + (pos + 2ULL) * 4ULL);
    u64 na = sc_rd32(cert_ptr, step_off + (pos + 3ULL) * 4ULL);
    if (np > step_words || na > step_words) { return 0ULL; }
    if (pos + 4ULL + np + na > step_words) { return 0ULL; }
    pos = pos + 4ULL + np + na;
    s = s + 1ULL;
  }
  if (pos + 4ULL > step_words) { return 0ULL; }
  return step_off + pos * 4ULL;
}

u64 sc_validate_sorts(u64 buf_ptr, u64 sort_off, u64 base_idx, u64 n_sorts) {
  u64 i = 0ULL;
  while (i < n_sorts) {
    u64 rec = sort_off + i * 16ULL;
    u64 sid = sc_rd32(buf_ptr, rec);
    u64 kind = sc_rd32(buf_ptr, rec + 4ULL);
    u64 a = sc_rd32(buf_ptr, rec + 8ULL);
    u64 b = sc_rd32(buf_ptr, rec + 12ULL);
    u64 gid = base_idx + i;
    if (sid != gid) { return 0ULL; }
    if (kind > SC_SORT_DT) { return 0ULL; }
    if (kind == SC_SORT_BV && a == 0ULL) { return 0ULL; }
    if (kind == SC_SORT_ARRAY && (a >= gid || b >= gid)) { return 0ULL; }
    if (kind == SC_SORT_SEQ && a >= gid) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_syms(u64 buf_ptr, u64 sym_off, u64 n_syms, u64 n_pool) {
  u64 i = 0ULL;
  while (i < n_syms) {
    u64 rec = sym_off + i * 16ULL;
    u64 w1 = sc_rd32(buf_ptr, rec + 4ULL);
    u64 kind = w1 & 0xFFULL;
    u64 arity = w1 >> 8ULL;
    u64 poff = sc_rd32(buf_ptr, rec + 12ULL);
    if (kind > SC_SYM_SEL) { return 0ULL; }
    if (poff > n_pool || arity > n_pool - poff) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_ids_lt(u64 buf_ptr, u64 off, u64 count, u64 bound) {
  u64 i = 0ULL;
  while (i < count) {
    u64 v = sc_rd32(buf_ptr, off + i * 4ULL);
    if (v >= bound) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_prob_nodes(u64 prob_ptr, u64 node_off, u64 pool_off,
                           u64 n_sorts, u64 n_nodes, u64 n_pool) {
  u64 i = 0ULL;
  while (i < n_nodes) {
    u64 rec = node_off + i * 16ULL;
    u64 a0 = sc_rd32(prob_ptr, rec);
    u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
    u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
    u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
    u64 op = w2 & 0xFFFFULL;
    u64 ar = w2 >> 16ULL;
    if (ar > SC_AR_SYMAPP) { return 0ULL; }
    if (sc_is_valid_node_op(op) == 0ULL) { return 0ULL; }
    if (sid >= n_sorts) { return 0ULL; }
    if (ar == SC_AR_INLINE1) {
      if (a0 >= i) { return 0ULL; }
    } else if (ar == SC_AR_INLINE2) {
      if (a0 >= i || a1 >= i) { return 0ULL; }
    } else if (ar == SC_AR_POOLED) {
      if (a0 > n_pool || a1 > n_pool - a0) { return 0ULL; }
      if (sc_validate_ids_lt(prob_ptr, pool_off + a0 * 4ULL, a1, i) == 0ULL) {
        return 0ULL;
      }
    } else if (ar == SC_AR_SYMAPP) {
      if (a0 > n_pool || a1 > n_pool - a0) { return 0ULL; }
      if (a1 >= 1ULL) {
        if (sc_validate_ids_lt(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL,
                               a1 - 1ULL, i) == 0ULL) {
          return 0ULL;
        }
      }
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_dt(u64 prob_ptr, u64 dt_off, u64 n_dt) {
  u64 pos = 0ULL;
  while (pos < n_dt) {
    if (pos + 2ULL > n_dt) { return 0ULL; }
    u64 n_ctors = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    pos = pos + 2ULL;
    u64 c = 0ULL;
    while (c < n_ctors) {
      if (pos + 2ULL > n_dt) { return 0ULL; }
      u64 n_sels = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
      pos = pos + 2ULL;
      if (n_sels > n_dt - pos) { return 0ULL; }
      pos = pos + n_sels;
      c = c + 1ULL;
    }
  }
  if (pos != n_dt) { return 0ULL; }
  return 1ULL;
}

u64 sc_dt_has_dtid(u64 prob_ptr, u64 sort_off, u64 dt_off, u64 n_dt, u64 want_dtid) {
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  u64 pos = 0ULL;
  u64 d = 0ULL;
  while (pos < n_dt) {
    u64 dsid = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
    u64 nc = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    if (dsid < n_sorts && sc_rd32(prob_ptr, sort_off + dsid * 16ULL + 4ULL) == SC_SORT_DT &&
        sc_rd32(prob_ptr, sort_off + dsid * 16ULL + 8ULL) == want_dtid) {
      return d + 1ULL;
    }
    pos = pos + 2ULL;
    u64 c = 0ULL;
    while (c < nc) {
      u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
      pos = pos + 2ULL + ns;
      c = c + 1ULL;
    }
    d = d + 1ULL;
  }
  return 0ULL;
}

u64 sc_dt_sym_count(u64 prob_ptr, u64 dt_off, u64 n_dt, u64 target_sym) {
  u64 pos = 0ULL;
  u64 cnt = 0ULL;
  while (pos < n_dt) {
    u64 nc = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    pos = pos + 2ULL;
    u64 c = 0ULL;
    while (c < nc) {
      u64 csym = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
      u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
      if (csym == target_sym && cnt < 2ULL) { cnt = cnt + 1ULL; }
      pos = pos + 2ULL;
      u64 j = 0ULL;
      while (j < ns) {
        if (sc_rd32(prob_ptr, dt_off + (pos + j) * 4ULL) == target_sym && cnt < 2ULL) {
          cnt = cnt + 1ULL;
        }
        j = j + 1ULL;
      }
      pos = pos + ns;
      c = c + 1ULL;
    }
  }
  return cnt;
}

u64 sc_dt_validate_ctor(u64 prob_ptr, u64 dt_off, u64 dsid, u64 cpos) {
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 dtid = sc_rd32(prob_ptr, sort_off + dsid * 16ULL + 8ULL);
  u64 csym = sc_rd32(prob_ptr, dt_off + cpos * 4ULL);
  u64 ns = sc_rd32(prob_ptr, dt_off + (cpos + 1ULL) * 4ULL);
  if (csym >= n_syms) { return 0ULL; }
  if (sc_dt_sym_count(prob_ptr, dt_off, n_dt, csym) != 1ULL) { return 0ULL; }
  u64 crec = sym_off + csym * 16ULL;
  u64 cw1 = sc_rd32(prob_ptr, crec + 4ULL);
  u64 ckind = cw1 & 0xFFULL;
  u64 car = cw1 >> 8ULL;
  u64 cret = sc_rd32(prob_ptr, crec + 8ULL);
  u64 cpoff = sc_rd32(prob_ptr, crec + 12ULL);
  if (ckind != SC_SYM_CTOR || cret != dsid || car != ns) { return 0ULL; }
  if (cpoff > n_pool || car > n_pool - cpoff) { return 0ULL; }
  u64 j = 0ULL;
  while (j < ns) {
    u64 arg_sid = sc_rd32(prob_ptr, pool_off + (cpoff + j) * 4ULL);
    if (arg_sid >= n_sorts) { return 0ULL; }
    u64 sel_id = sc_rd32(prob_ptr, dt_off + (cpos + 2ULL + j) * 4ULL);
    if (sel_id >= n_syms) { return 0ULL; }
    if (sc_dt_sym_count(prob_ptr, dt_off, n_dt, sel_id) != 1ULL) { return 0ULL; }
    u64 srec = sym_off + sel_id * 16ULL;
    u64 sw1 = sc_rd32(prob_ptr, srec + 4ULL);
    u64 sret = sc_rd32(prob_ptr, srec + 8ULL);
    u64 spoff = sc_rd32(prob_ptr, srec + 12ULL);
    if ((sw1 & 0xFFULL) != SC_SYM_SEL || (sw1 >> 8ULL) != 1ULL || spoff >= n_pool) {
      return 0ULL;
    }
    u64 dom_sid = sc_rd32(prob_ptr, pool_off + spoff * 4ULL);
    if (dom_sid >= n_sorts || sc_rd32(prob_ptr, sort_off + dom_sid * 16ULL + 4ULL) != SC_SORT_DT ||
        sc_rd32(prob_ptr, sort_off + dom_sid * 16ULL + 8ULL) != dtid) {
      return 0ULL;
    }
    if (sret != arg_sid) { return 0ULL; }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 sc_dt_sort_inhab(u64 prob_ptr, u64 sort_off, u64 dt_off, u64 n_dt,
                     u64 sid, u64 inhab_mask) {
  u64 kind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  while (kind == SC_SORT_ARRAY) {
    sid = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 12ULL);
    kind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  }
  if (kind != SC_SORT_DT) { return 1ULL; }
  u64 dtid = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
  u64 k1 = sc_dt_has_dtid(prob_ptr, sort_off, dt_off, n_dt, dtid);
  if (k1 == 0ULL || k1 > 64ULL) { return 0ULL; }
  return (inhab_mask >> (k1 - 1ULL)) & 1ULL;
}

u64 sc_dt_ctor_inhab(u64 prob_ptr, u64 sort_off, u64 dt_off, u64 n_dt,
                     u64 csym, u64 inhab_mask) {
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 sar = sc_rd32(prob_ptr, sym_off + csym * 16ULL + 4ULL) >> 8ULL;
  u64 spoff = sc_rd32(prob_ptr, sym_off + csym * 16ULL + 12ULL);
  u64 j = 0ULL;
  while (j < sar) {
    u64 arg_sid = sc_rd32(prob_ptr, pool_off + (spoff + j) * 4ULL);
    if (sc_dt_sort_inhab(prob_ptr, sort_off, dt_off, n_dt, arg_sid, inhab_mask) == 0ULL) {
      return 0ULL;
    }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_dt_decls(u64 prob_ptr) {
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 dt_off = sc_prob_section_off(prob_ptr, 7ULL);
  u64 i = 0ULL;
  while (i < n_sorts) {
    if (sc_rd32(prob_ptr, sort_off + i * 16ULL + 4ULL) == SC_SORT_DT) {
      u64 dtid = sc_rd32(prob_ptr, sort_off + i * 16ULL + 8ULL);
      if (sc_dt_has_dtid(prob_ptr, sort_off, dt_off, n_dt, dtid) == 0ULL) { return 0ULL; }
    }
    i = i + 1ULL;
  }
  if (n_dt == 0ULL) { return 1ULL; }
  u64 pos = 0ULL;
  u64 n_decls = 0ULL;
  while (pos < n_dt) {
    if (n_decls >= 64ULL) { return 0ULL; }
    u64 dsid = sc_rd32(prob_ptr, dt_off + pos * 4ULL);
    u64 nc = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
    if (dsid >= n_sorts || nc == 0ULL) { return 0ULL; }
    if (sc_rd32(prob_ptr, sort_off + dsid * 16ULL + 4ULL) != SC_SORT_DT) { return 0ULL; }
    u64 dtid = sc_rd32(prob_ptr, sort_off + dsid * 16ULL + 8ULL);
    if (sc_dt_has_dtid(prob_ptr, sort_off, dt_off, n_dt, dtid) != n_decls + 1ULL) {
      return 0ULL;
    }
    pos = pos + 2ULL;
    u64 c = 0ULL;
    while (c < nc) {
      if (sc_dt_validate_ctor(prob_ptr, dt_off, dsid, pos) == 0ULL) { return 0ULL; }
      u64 ns = sc_rd32(prob_ptr, dt_off + (pos + 1ULL) * 4ULL);
      pos = pos + 2ULL + ns;
      c = c + 1ULL;
    }
    n_decls = n_decls + 1ULL;
  }
  u64 inhab_mask = 0ULL;
  u64 round = 0ULL;
  while (round < n_decls) {
    u64 new_mask = inhab_mask;
    u64 p2 = 0ULL;
    u64 d = 0ULL;
    while (p2 < n_dt) {
      u64 nc = sc_rd32(prob_ptr, dt_off + (p2 + 1ULL) * 4ULL);
      p2 = p2 + 2ULL;
      u64 any_ok = 0ULL;
      u64 c = 0ULL;
      while (c < nc) {
        u64 csym = sc_rd32(prob_ptr, dt_off + p2 * 4ULL);
        u64 ns = sc_rd32(prob_ptr, dt_off + (p2 + 1ULL) * 4ULL);
        if (((inhab_mask >> d) & 1ULL) == 0ULL && any_ok == 0ULL) {
          if (sc_dt_ctor_inhab(prob_ptr, sort_off, dt_off, n_dt, csym, inhab_mask) == 1ULL) {
            any_ok = 1ULL;
          }
        }
        p2 = p2 + 2ULL + ns;
        c = c + 1ULL;
      }
      if (any_ok == 1ULL) { new_mask = new_mask | (1ULL << d); }
      d = d + 1ULL;
    }
    if (new_mask == inhab_mask) { round = n_decls; }
    else { inhab_mask = new_mask; round = round + 1ULL; }
  }
  u64 k = 0ULL;
  while (k < n_decls) {
    if (((inhab_mask >> k) & 1ULL) == 0ULL) { return 0ULL; }
    k = k + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_prob_ext_closed(u64 prob_ptr) {
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 n_nodes = sc_rd32(prob_ptr, 16ULL);
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 i = 0ULL;
  while (i < n_syms) {
    u64 srec = sym_off + i * 16ULL;
    u64 sar = sc_rd32(prob_ptr, srec + 4ULL) >> 8ULL;
    u64 sret = sc_rd32(prob_ptr, srec + 8ULL);
    u64 spoff = sc_rd32(prob_ptr, srec + 12ULL);
    if (sret >= n_sorts || spoff > n_pool || sar > n_pool - spoff) { return 0ULL; }
    if (sc_validate_ids_lt(prob_ptr, pool_off + spoff * 4ULL, sar, n_sorts) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < n_nodes) {
    u64 nrec = node_off + j * 16ULL;
    u64 a0 = sc_rd32(prob_ptr, nrec);
    u64 a1 = sc_rd32(prob_ptr, nrec + 4ULL);
    u64 w2 = sc_rd32(prob_ptr, nrec + 8ULL);
    u64 op = w2 & 0xFFFFULL;
    u64 ar = w2 >> 16ULL;
    if (ar == SC_AR_INLINE1 && op == SC_OP_DT_TESTER) {
      if (a1 >= n_syms) { return 0ULL; }
    } else if (ar == SC_AR_SYMREF) {
      if (a0 >= n_syms) { return 0ULL; }
    } else if (ar == SC_AR_LITERAL) {
      if (a0 > n_lit || a1 > n_lit - a0) { return 0ULL; }
    } else if (ar == SC_AR_POOLED) {
      if (a0 > n_pool || a1 > n_pool - a0) { return 0ULL; }
    } else if (ar == SC_AR_SYMAPP) {
      if (a0 > n_pool || a1 > n_pool - a0) { return 0ULL; }
      if (a1 >= 1ULL && sc_rd32(prob_ptr, pool_off + a0 * 4ULL) >= n_syms) { return 0ULL; }
    }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_cert_nodes(u64 cert_ptr, u64 n_pnodes, u64 total_sorts) {
  u64 n_nx = sc_rd32(cert_ptr, 16ULL);
  if (n_nx == 0ULL) { return 1ULL; }
  u64 n_px = sc_rd32(cert_ptr, 20ULL);
  u64 n_lx = sc_rd32(cert_ptr, 24ULL);
  u64 nx_off = sc_cert_section_off(cert_ptr, 2ULL);
  u64 px_off = sc_cert_section_off(cert_ptr, 3ULL);
  u64 j = 0ULL;
  while (j < n_nx) {
    u64 rec = nx_off + j * 16ULL;
    u64 a0 = sc_rd32(cert_ptr, rec);
    u64 a1 = sc_rd32(cert_ptr, rec + 4ULL);
    u64 w2 = sc_rd32(cert_ptr, rec + 8ULL);
    u64 sid = sc_rd32(cert_ptr, rec + 12ULL);
    u64 op = w2 & 0xFFFFULL;
    u64 ar = w2 >> 16ULL;
    u64 gid = n_pnodes + j;
    if (ar > SC_AR_SYMAPP) { return 0ULL; }
    if (sc_is_valid_node_op(op) == 0ULL) { return 0ULL; }
    if (sid >= total_sorts) { return 0ULL; }
    if (ar == SC_AR_INLINE1) {
      if (a0 >= gid) { return 0ULL; }
    } else if (ar == SC_AR_INLINE2) {
      if (a0 >= gid || a1 >= gid) { return 0ULL; }
    } else if (ar == SC_AR_POOLED) {
      if (a0 > n_px || a1 > n_px - a0) { return 0ULL; }
      if (sc_validate_ids_lt(cert_ptr, px_off + a0 * 4ULL, a1, gid) == 0ULL) {
        return 0ULL;
      }
    } else if (ar == SC_AR_LITERAL) {
      if (a0 > n_lx || a1 > n_lx - a0) { return 0ULL; }
    } else if (ar == SC_AR_SYMAPP) {
      if (a0 > n_px || a1 > n_px - a0) { return 0ULL; }
      if (a1 >= 1ULL) {
        if (sc_validate_ids_lt(cert_ptr, px_off + (a0 + 1ULL) * 4ULL,
                               a1 - 1ULL, gid) == 0ULL) {
          return 0ULL;
        }
      }
    }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_steps(u64 cert_ptr, u64 step_off, u64 step_words,
                      u64 n_steps, u64 total_nodes) {
  u64 pos = 0ULL;
  u64 s = 0ULL;
  while (s < n_steps) {
    if (pos + 4ULL > step_words) { return 0ULL; }
    u64 w0 = sc_rd32(cert_ptr, step_off + pos * 4ULL);
    u64 concl = sc_rd32(cert_ptr, step_off + (pos + 1ULL) * 4ULL);
    u64 np = sc_rd32(cert_ptr, step_off + (pos + 2ULL) * 4ULL);
    u64 na = sc_rd32(cert_ptr, step_off + (pos + 3ULL) * 4ULL);
    u64 opc = w0 & 0xFFFFULL;
    if (sc_is_valid_step_op(opc) == 0ULL) { return 0ULL; }
    if (concl != SC_NONE_ID && concl >= total_nodes) { return 0ULL; }
    if (np > step_words || na > step_words) { return 0ULL; }
    if (pos + 4ULL + np + na > step_words) { return 0ULL; }
    if (sc_validate_ids_lt(cert_ptr, step_off + (pos + 4ULL) * 4ULL, np, s) == 0ULL) {
      return 0ULL;
    }
    pos = pos + 4ULL + np + na;
    s = s + 1ULL;
  }
  if (pos != step_words) { return 0ULL; }
  return 1ULL;
}

u64 sc_check_lit_typed(u64 prob_ptr, u64 a0, u64 a1, u64 op, u64 rkind) {
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  if (a0 > n_lit || a1 > n_lit - a0) { return 0ULL; }
  u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
  if (op == SC_OP_INT_POS) {
    return (rkind == SC_SORT_INT) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_INT_NEG) {
    if (rkind != SC_SORT_INT) { return 0ULL; }
    u64 k = 0ULL;
    while (k < a1) {
      if (sc_rd64(prob_ptr, lit_off + (a0 + k) * 8ULL) != 0ULL) { return 1ULL; }
      k = k + 1ULL;
    }
    return 0ULL;
  }
  if (op == SC_OP_BV_LIT) {
    return (rkind == SC_SORT_BV) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_REAL_LIT) {
    if (rkind != SC_SORT_REAL) { return 0ULL; }
    if (a1 == 0ULL) { return 1ULL; }
    if (a1 == 3ULL) {
      u64 hdr = sc_rd64(prob_ptr, lit_off + a0 * 8ULL);
      u64 mag = sc_rd64(prob_ptr, lit_off + (a0 + 1ULL) * 8ULL);
      u64 den = sc_rd64(prob_ptr, lit_off + (a0 + 2ULL) * 8ULL);
      if ((hdr == 2ULL || hdr == 3ULL) && mag != 0ULL && den != 0ULL) {
        u64 gx = mag;
        u64 gy = den;
        while (gy != 0ULL) {
          u64 gt = gx % gy;
          gx = gy;
          gy = gt;
        }
        if (gx == 1ULL) { return 1ULL; }
      }
      return 0ULL;
    }
    if (a1 > 3ULL) {
      u64 p_len = a1 - 2ULL;
      u64 hdr = sc_rd64(prob_ptr, lit_off + a0 * 8ULL);
      u64 top = sc_rd64(prob_ptr, lit_off + (a0 + p_len) * 8ULL);
      u64 den = sc_rd64(prob_ptr, lit_off + (a0 + p_len + 1ULL) * 8ULL);
      if ((hdr == (p_len << 1ULL) || hdr == ((p_len << 1ULL) | 1ULL)) &&
          top != 0ULL && den == 1ULL) {
        return 1ULL;
      }
    }
    return 0ULL;
  }
  return 0ULL;
}

u64 sc_read_nat_lit(u64 prob_ptr, u64 sort_off, u64 node_off,
                    u64 lit_off, u64 n_lit, u64 tid) {
  u64 rec = node_off + tid * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  if ((w2 & 0xFFFFULL) != SC_OP_INT_POS || (w2 >> 16ULL) != SC_AR_LITERAL) { return 0ULL; }
  if (sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL) != SC_SORT_INT) { return 0ULL; }
  if (a0 > n_lit || a1 > n_lit - a0) { return 0ULL; }
  if (a1 == 0ULL) { return 1ULL; }
  if (a1 == 1ULL) {
    u64 v = sc_rd64(prob_ptr, lit_off + a0 * 8ULL);
    if (v == 0ULL || v >= 0x100000000ULL) { return 0ULL; }
    return 1ULL | (v << 1ULL);
  }
  return 0ULL;
}

u64 sc_check_pool_kinds_eq(u64 prob_ptr, u64 node_off, u64 pool_off,
                           u64 a0, u64 a1, u64 want_kind) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 k = 0ULL;
  while (k < a1) {
    u64 cid = sc_rd32(prob_ptr, pool_off + (a0 + k) * 4ULL);
    u64 csid = sc_rd32(prob_ptr, node_off + cid * 16ULL + 12ULL);
    u64 ckind = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 4ULL);
    if (ckind != want_kind) { return 0ULL; }
    k = k + 1ULL;
  }
  return 1ULL;
}

u64 sc_check_pool_sorts_eq(u64 prob_ptr, u64 node_off, u64 pool_off,
                           u64 a0, u64 a1, u64 want_sid) {
  u64 k = 0ULL;
  while (k < a1) {
    u64 cid = sc_rd32(prob_ptr, pool_off + (a0 + k) * 4ULL);
    u64 csid = sc_rd32(prob_ptr, node_off + cid * 16ULL + 12ULL);
    if (csid != want_sid) { return 0ULL; }
    k = k + 1ULL;
  }
  return 1ULL;
}

u64 sc_check_pool_bv_concat(u64 prob_ptr, u64 node_off, u64 pool_off,
                            u64 a0, u64 a1, u64 rw) {
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 sum_w = 0ULL;
  u64 k = 0ULL;
  while (k < a1) {
    u64 cid = sc_rd32(prob_ptr, pool_off + (a0 + k) * 4ULL);
    u64 csid = sc_rd32(prob_ptr, node_off + cid * 16ULL + 12ULL);
    u64 ckind = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 4ULL);
    if (ckind != SC_SORT_BV) { return 0ULL; }
    u64 cw = sc_rd32(prob_ptr, sort_off + csid * 16ULL + 8ULL);
    if (cw > rw - sum_w) { return 0ULL; }
    sum_w = sum_w + cw;
    k = k + 1ULL;
  }
  return (sum_w == rw) ? 1ULL : 0ULL;
}

u64 sc_check_binder_pool(u64 prob_ptr, u64 sym_off, u64 node_off, u64 pool_off,
                         u64 a0, u64 nv) {
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 k = 0ULL;
  while (k < nv) {
    u64 vtid = sc_rd32(prob_ptr, pool_off + (a0 + k) * 4ULL);
    u64 vrec = node_off + vtid * 16ULL;
    u64 vsym = sc_rd32(prob_ptr, vrec);
    u64 va1 = sc_rd32(prob_ptr, vrec + 4ULL);
    u64 vw2 = sc_rd32(prob_ptr, vrec + 8ULL);
    u64 vsid = sc_rd32(prob_ptr, vrec + 12ULL);
    if ((vw2 & 0xFFFFULL) != SC_OP_SYMREF || (vw2 >> 16ULL) != SC_AR_SYMREF ||
        va1 != 0ULL || vsym >= n_syms) {
      return 0ULL;
    }
    u64 vsw1 = sc_rd32(prob_ptr, sym_off + vsym * 16ULL + 4ULL);
    u64 vret = sc_rd32(prob_ptr, sym_off + vsym * 16ULL + 8ULL);
    if ((vsw1 & 0xFFULL) != SC_SYM_VAR || (vsw1 >> 8ULL) != 0ULL || vret != vsid) {
      return 0ULL;
    }
    k = k + 1ULL;
  }
  return 1ULL;
}

u64 sc_check_dt_tester_sym(u64 prob_ptr, u64 sym_off, u64 pool_off, u64 a1) {
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  if (a1 >= n_syms) { return 0ULL; }
  u64 srec = sym_off + a1 * 16ULL;
  u64 sar = sc_rd32(prob_ptr, srec + 4ULL) >> 8ULL;
  u64 sret = sc_rd32(prob_ptr, srec + 8ULL);
  u64 spoff = sc_rd32(prob_ptr, srec + 12ULL);
  if (sret >= n_sorts || spoff > n_pool || sar > n_pool - spoff) { return 0ULL; }
  return sc_validate_ids_lt(prob_ptr, pool_off + spoff * 4ULL, sar, n_sorts);
}

u64 sc_check_inline1_typed(u64 prob_ptr, u64 i, u64 sort_off, u64 sym_off,
                           u64 node_off, u64 pool_off) {
  u64 rec = node_off + i * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 op = sc_rd32(prob_ptr, rec + 8ULL) & 0xFFFFULL;
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 rkind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  u64 cs0 = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
  u64 ck0 = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 4ULL);
  if (op == SC_OP_NOT) { return (ck0 == SC_SORT_BOOL && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL; }
  if (op == SC_OP_PURIFY) { return (cs0 == sid) ? 1ULL : 0ULL; }
  if (op == SC_OP_INT_NEGOP || op == SC_OP_INT_ABS || op == SC_OP_INT_POW2 ||
      op == SC_OP_INT_LOG2 || op == SC_OP_INT_DIV_BY_ZERO || op == SC_OP_MOD_BY_ZERO) {
    return (ck0 == SC_SORT_INT && rkind == SC_SORT_INT) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_INT_IS_POW2) {
    return (ck0 == SC_SORT_INT && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_TO_REAL) {
    return (ck0 == SC_SORT_INT && rkind == SC_SORT_REAL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_TO_INT) {
    return (ck0 == SC_SORT_REAL && rkind == SC_SORT_INT) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_IS_INT) {
    return (ck0 == SC_SORT_REAL && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_REAL_NEGOP || op == SC_OP_REAL_ABS || op == SC_OP_REAL_DIV_BY_ZERO) {
    return (ck0 == SC_SORT_REAL && rkind == SC_SORT_REAL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_BV_NOT || op == SC_OP_BV_NEG) {
    return (ck0 == SC_SORT_BV && cs0 == sid) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_BV_NEGO) {
    return (ck0 == SC_SORT_BV && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_UBV_TO_INT || op == SC_OP_SBV_TO_INT || op == SC_OP_BV_SIZE) {
    return (ck0 == SC_SORT_BV && rkind == SC_SORT_INT) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_ARRAY_CONST) {
    if (rkind != SC_SORT_ARRAY) { return 0ULL; }
    u64 elem_sid = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 12ULL);
    return (cs0 == elem_sid) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_DT_TESTER) {
    if (ck0 != SC_SORT_DT || rkind != SC_SORT_BOOL) { return 0ULL; }
    return sc_check_dt_tester_sym(prob_ptr, sym_off, pool_off, a1);
  }
  return 0ULL;
}

u64 sc_check_inline2_typed(u64 prob_ptr, u64 i, u64 sort_off, u64 node_off) {
  u64 rec = node_off + i * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 op = sc_rd32(prob_ptr, rec + 8ULL) & 0xFFFFULL;
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 rkind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  u64 cs0 = sc_rd32(prob_ptr, node_off + a0 * 16ULL + 12ULL);
  u64 cs1 = sc_rd32(prob_ptr, node_off + a1 * 16ULL + 12ULL);
  u64 ck0 = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 4ULL);
  u64 ck1 = sc_rd32(prob_ptr, sort_off + cs1 * 16ULL + 4ULL);
  if (op >= SC_OP_AND && op <= SC_OP_IMPLIES) {
    return (ck0 == SC_SORT_BOOL && ck1 == SC_SORT_BOOL && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_EQ || op == SC_OP_DISTINCT) {
    return (cs0 == cs1 && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op >= SC_OP_INT_ADD && op <= SC_OP_INT_MOD_TOTAL) {
    return (ck0 == SC_SORT_INT && ck1 == SC_SORT_INT && rkind == SC_SORT_INT) ? 1ULL : 0ULL;
  }
  if (op >= SC_OP_INT_LE && op <= SC_OP_INT_GT) {
    return (ck0 == SC_SORT_INT && ck1 == SC_SORT_INT && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op >= SC_OP_REAL_ADD && op <= SC_OP_REAL_DIV_TOTAL) {
    return (ck0 == SC_SORT_REAL && ck1 == SC_SORT_REAL && rkind == SC_SORT_REAL) ? 1ULL : 0ULL;
  }
  if (op >= SC_OP_REAL_LE && op <= SC_OP_REAL_GT) {
    return (ck0 == SC_SORT_REAL && ck1 == SC_SORT_REAL && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if (op >= SC_OP_BV_AND && op <= SC_OP_BV_ASHR) {
    return (ck0 == SC_SORT_BV && cs0 == cs1 && cs0 == sid) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_BV_COMP) {
    if (ck0 != SC_SORT_BV || cs0 != cs1 || rkind != SC_SORT_BV) { return 0ULL; }
    u64 rw = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
    return (rw == 1ULL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_BV_CONCAT) {
    if (ck0 != SC_SORT_BV || ck1 != SC_SORT_BV || rkind != SC_SORT_BV) { return 0ULL; }
    u64 w0 = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 8ULL);
    u64 w1 = sc_rd32(prob_ptr, sort_off + cs1 * 16ULL + 8ULL);
    u64 rw = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
    return (rw == w0 + w1) ? 1ULL : 0ULL;
  }
  if (op >= SC_OP_BV_ULT && op <= SC_OP_BV_SDIVO) {
    return (ck0 == SC_SORT_BV && cs0 == cs1 && rkind == SC_SORT_BOOL) ? 1ULL : 0ULL;
  }
  if ((op >= SC_OP_BV_ZEXT && op <= SC_OP_BV_ROTR) || op == SC_OP_INT_TO_BV) {
    u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
    u64 n_lit = sc_rd32(prob_ptr, 24ULL);
    u64 kenc = sc_read_nat_lit(prob_ptr, sort_off, node_off, lit_off, n_lit, a0);
    if ((kenc & 1ULL) == 0ULL || rkind != SC_SORT_BV) { return 0ULL; }
    u64 k = kenc >> 1ULL;
    u64 rw = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
    if (op == SC_OP_INT_TO_BV) {
      return (ck1 == SC_SORT_INT && k > 0ULL && rw == k) ? 1ULL : 0ULL;
    }
    if (ck1 != SC_SORT_BV) { return 0ULL; }
    u64 w1 = sc_rd32(prob_ptr, sort_off + cs1 * 16ULL + 8ULL);
    if (op == SC_OP_BV_ZEXT || op == SC_OP_BV_SEXT) {
      return (rw == w1 + k) ? 1ULL : 0ULL;
    }
    if (op == SC_OP_BV_REPEAT) {
      return (k > 0ULL && rw == w1 * k) ? 1ULL : 0ULL;
    }
    return (rw == w1) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_ARRAY_SELECT) {
    if (ck0 != SC_SORT_ARRAY) { return 0ULL; }
    u64 idx_sid = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 8ULL);
    u64 elem_sid = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 12ULL);
    return (cs1 == idx_sid && sid == elem_sid) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_ARRAY_DEQ_DIFF) {
    if (ck0 != SC_SORT_ARRAY || cs0 != cs1) { return 0ULL; }
    u64 idx_sid = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 8ULL);
    return (sid == idx_sid) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 sc_check_pooled_typed(u64 prob_ptr, u64 i, u64 sort_off, u64 sym_off,
                          u64 node_off, u64 pool_off) {
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  u64 rec = node_off + i * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 op = sc_rd32(prob_ptr, rec + 8ULL) & 0xFFFFULL;
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 rkind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  if (a0 > n_pool || a1 > n_pool - a0) { return 0ULL; }
  if (op == SC_OP_FORALL || op == SC_OP_EXISTS) {
    if (a1 < 2ULL || rkind != SC_SORT_BOOL) { return 0ULL; }
    return sc_check_binder_pool(prob_ptr, sym_off, node_off, pool_off, a0, a1 - 1ULL);
  }
  if (op == SC_OP_ITE) {
    if (a1 != 3ULL) { return 0ULL; }
    u64 c0 = sc_rd32(prob_ptr, pool_off + a0 * 4ULL);
    u64 c1 = sc_rd32(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL);
    u64 c2 = sc_rd32(prob_ptr, pool_off + (a0 + 2ULL) * 4ULL);
    u64 cs0 = sc_rd32(prob_ptr, node_off + c0 * 16ULL + 12ULL);
    u64 cs1 = sc_rd32(prob_ptr, node_off + c1 * 16ULL + 12ULL);
    u64 cs2 = sc_rd32(prob_ptr, node_off + c2 * 16ULL + 12ULL);
    u64 ck0 = sc_rd32(prob_ptr, sort_off + cs0 * 16ULL + 4ULL);
    return (ck0 == SC_SORT_BOOL && cs1 == sid && cs2 == sid) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_ARRAY_STORE) {
    if (a1 != 3ULL || rkind != SC_SORT_ARRAY) { return 0ULL; }
    u64 c0 = sc_rd32(prob_ptr, pool_off + a0 * 4ULL);
    u64 c1 = sc_rd32(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL);
    u64 c2 = sc_rd32(prob_ptr, pool_off + (a0 + 2ULL) * 4ULL);
    u64 cs0 = sc_rd32(prob_ptr, node_off + c0 * 16ULL + 12ULL);
    u64 cs1 = sc_rd32(prob_ptr, node_off + c1 * 16ULL + 12ULL);
    u64 cs2 = sc_rd32(prob_ptr, node_off + c2 * 16ULL + 12ULL);
    u64 idx_sid = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
    u64 elem_sid = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 12ULL);
    return (cs0 == sid && cs1 == idx_sid && cs2 == elem_sid) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_BV_EXTRACT) {
    if (a1 != 3ULL || rkind != SC_SORT_BV) { return 0ULL; }
    u64 lit_off = sc_prob_section_off(prob_ptr, 4ULL);
    u64 n_lit = sc_rd32(prob_ptr, 24ULL);
    u64 c0 = sc_rd32(prob_ptr, pool_off + a0 * 4ULL);
    u64 c1 = sc_rd32(prob_ptr, pool_off + (a0 + 1ULL) * 4ULL);
    u64 c2 = sc_rd32(prob_ptr, pool_off + (a0 + 2ULL) * 4ULL);
    u64 hi_enc = sc_read_nat_lit(prob_ptr, sort_off, node_off, lit_off, n_lit, c0);
    u64 lo_enc = sc_read_nat_lit(prob_ptr, sort_off, node_off, lit_off, n_lit, c1);
    if ((hi_enc & 1ULL) == 0ULL || (lo_enc & 1ULL) == 0ULL) { return 0ULL; }
    u64 hi = hi_enc >> 1ULL;
    u64 lo = lo_enc >> 1ULL;
    u64 cs2 = sc_rd32(prob_ptr, node_off + c2 * 16ULL + 12ULL);
    if (sc_rd32(prob_ptr, sort_off + cs2 * 16ULL + 4ULL) != SC_SORT_BV) { return 0ULL; }
    u64 w2 = sc_rd32(prob_ptr, sort_off + cs2 * 16ULL + 8ULL);
    u64 rw = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
    return (lo <= hi && hi < w2 && rw == hi - lo + 1ULL) ? 1ULL : 0ULL;
  }
  if (op == SC_OP_AND || op == SC_OP_OR || op == SC_OP_XOR || op == SC_OP_IMPLIES) {
    if (op == SC_OP_IMPLIES && a1 < 2ULL) { return 0ULL; }
    if (rkind != SC_SORT_BOOL) { return 0ULL; }
    return sc_check_pool_kinds_eq(prob_ptr, node_off, pool_off, a0, a1, SC_SORT_BOOL);
  }
  if (op == SC_OP_EQ || op == SC_OP_DISTINCT) {
    if (a1 < 2ULL || rkind != SC_SORT_BOOL) { return 0ULL; }
    u64 c0 = sc_rd32(prob_ptr, pool_off + a0 * 4ULL);
    u64 cs0 = sc_rd32(prob_ptr, node_off + c0 * 16ULL + 12ULL);
    return sc_check_pool_sorts_eq(prob_ptr, node_off, pool_off, a0, a1, cs0);
  }
  if (op == SC_OP_INT_ADD || op == SC_OP_INT_MUL ||
      op == SC_OP_REAL_ADD || op == SC_OP_REAL_MUL) {
    u64 want = (op == SC_OP_INT_ADD || op == SC_OP_INT_MUL) ? SC_SORT_INT : SC_SORT_REAL;
    if (rkind != want) { return 0ULL; }
    return sc_check_pool_kinds_eq(prob_ptr, node_off, pool_off, a0, a1, want);
  }
  if (op == SC_OP_BV_AND || op == SC_OP_BV_OR || op == SC_OP_BV_XOR ||
      op == SC_OP_BV_ADD || op == SC_OP_BV_MUL) {
    if (a1 < 1ULL || rkind != SC_SORT_BV) { return 0ULL; }
    return sc_check_pool_sorts_eq(prob_ptr, node_off, pool_off, a0, a1, sid);
  }
  if (op == SC_OP_BV_CONCAT) {
    if (a1 < 2ULL || rkind != SC_SORT_BV) { return 0ULL; }
    u64 rw = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 8ULL);
    return sc_check_pool_bv_concat(prob_ptr, node_off, pool_off, a0, a1, rw);
  }
  return 0ULL;
}

u64 sc_check_node_typed_one(u64 prob_ptr, u64 i, u64 sort_off, u64 sym_off,
                            u64 node_off, u64 pool_off) {
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  u64 rec = node_off + i * 16ULL;
  u64 a0 = sc_rd32(prob_ptr, rec);
  u64 a1 = sc_rd32(prob_ptr, rec + 4ULL);
  u64 w2 = sc_rd32(prob_ptr, rec + 8ULL);
  u64 sid = sc_rd32(prob_ptr, rec + 12ULL);
  u64 op = w2 & 0xFFFFULL;
  u64 ar = w2 >> 16ULL;
  u64 rkind = sc_rd32(prob_ptr, sort_off + sid * 16ULL + 4ULL);
  if (ar == SC_AR_INLINE0) {
    if (op == SC_OP_BOOL_TRUE || op == SC_OP_BOOL_FALSE) {
      return (rkind == SC_SORT_BOOL && a0 == 0ULL && a1 == 0ULL) ? 1ULL : 0ULL;
    }
    return 0ULL;
  }
  if (ar == SC_AR_SYMREF) {
    if (op != SC_OP_SYMREF || a1 != 0ULL || a0 >= n_syms) { return 0ULL; }
    u64 sw1 = sc_rd32(prob_ptr, sym_off + a0 * 16ULL + 4ULL);
    u64 sar = sw1 >> 8ULL;
    u64 sret = sc_rd32(prob_ptr, sym_off + a0 * 16ULL + 8ULL);
    return (sar == 0ULL && sret == sid) ? 1ULL : 0ULL;
  }
  if (ar == SC_AR_LITERAL) {
    return sc_check_lit_typed(prob_ptr, a0, a1, op, rkind);
  }
  if (ar == SC_AR_INLINE1) {
    return sc_check_inline1_typed(prob_ptr, i, sort_off, sym_off, node_off, pool_off);
  }
  if (ar == SC_AR_INLINE2) {
    return sc_check_inline2_typed(prob_ptr, i, sort_off, node_off);
  }
  if (ar == SC_AR_POOLED) {
    return sc_check_pooled_typed(prob_ptr, i, sort_off, sym_off, node_off, pool_off);
  }
  if (ar == SC_AR_SYMAPP) {
    if (a1 < 1ULL || a0 > n_pool || a1 > n_pool - a0) { return 0ULL; }
    u64 sym_id = sc_rd32(prob_ptr, pool_off + a0 * 4ULL);
    if (sym_id >= n_syms) { return 0ULL; }
    u64 sw1 = sc_rd32(prob_ptr, sym_off + sym_id * 16ULL + 4ULL);
    u64 sar = sw1 >> 8ULL;
    u64 sret = sc_rd32(prob_ptr, sym_off + sym_id * 16ULL + 8ULL);
    u64 soff = sc_rd32(prob_ptr, sym_off + sym_id * 16ULL + 12ULL);
    if (sar != a1 - 1ULL || sret != sid) { return 0ULL; }
    if (soff > n_pool || sar > n_pool - soff) { return 0ULL; }
    u64 k = 0ULL;
    while (k < sar) {
      u64 cid = sc_rd32(prob_ptr, pool_off + (a0 + 1ULL + k) * 4ULL);
      u64 csid = sc_rd32(prob_ptr, node_off + cid * 16ULL + 12ULL);
      u64 exp_sid = sc_rd32(prob_ptr, pool_off + (soff + k) * 4ULL);
      if (csid != exp_sid) { return 0ULL; }
      k = k + 1ULL;
    }
    return 1ULL;
  }
  return 0ULL;
}

u64 sc_check_prob_typed(u64 prob_ptr, u64 upto) {
  u64 n_nodes = sc_rd32(prob_ptr, 16ULL);
  if (upto > n_nodes) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 i = 0ULL;
  while (i < upto) {
    if (sc_check_node_typed_one(prob_ptr, i, sort_off, sym_off, node_off, pool_off) == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 sc_validate_prob(u64 state_ptr, u64 prob_ptr, u64 prob_len) {
  if (prob_len < SC_HDR_BYTES || prob_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_rd32(prob_ptr, 0ULL) != SC_PROB_MAGIC) { return 0ULL; }
  if (sc_rd32(prob_ptr, 4ULL) != SC_WIRE_VERSION) { return 0ULL; }
  if (sc_rd32(prob_ptr, 48ULL) != 0ULL || sc_rd32(prob_ptr, 52ULL) != 0ULL ||
      sc_rd32(prob_ptr, 56ULL) != 0ULL || sc_rd32(prob_ptr, 60ULL) != 0ULL) {
    return 0ULL;
  }
  u64 n_sorts = sc_rd32(prob_ptr, 8ULL);
  u64 n_syms = sc_rd32(prob_ptr, 12ULL);
  u64 n_nodes = sc_rd32(prob_ptr, 16ULL);
  u64 n_pool = sc_rd32(prob_ptr, 20ULL);
  u64 n_lit = sc_rd32(prob_ptr, 24ULL);
  u64 n_asserts = sc_rd32(prob_ptr, 28ULL);
  u64 n_lemmas = sc_rd32(prob_ptr, 32ULL);
  u64 n_dt = sc_rd32(prob_ptr, 36ULL);
  u64 prob_bytes = sc_rd32(prob_ptr, 40ULL);
  if (n_sorts > SC_MAX_COUNT || n_syms > SC_MAX_COUNT || n_nodes > SC_MAX_COUNT ||
      n_pool > SC_MAX_COUNT || n_lit > SC_MAX_COUNT || n_asserts > SC_MAX_COUNT ||
      n_lemmas > SC_MAX_COUNT || n_dt > SC_MAX_COUNT) {
    return 0ULL;
  }
  u64 total = sc_prob_section_off(prob_ptr, 8ULL);
  if (prob_bytes != total || prob_len != total) { return 0ULL; }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 sym_off = sc_prob_section_off(prob_ptr, 1ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 pool_off = sc_prob_section_off(prob_ptr, 3ULL);
  u64 assert_off = sc_prob_section_off(prob_ptr, 5ULL);
  u64 lemma_off = sc_prob_section_off(prob_ptr, 6ULL);
  u64 dt_off = sc_prob_section_off(prob_ptr, 7ULL);
  if (sc_validate_sorts(prob_ptr, sort_off, 0ULL, n_sorts) == 0ULL) { return 0ULL; }
  if (sc_validate_syms(prob_ptr, sym_off, n_syms, n_pool) == 0ULL) { return 0ULL; }
  if (sc_validate_prob_nodes(prob_ptr, node_off, pool_off,
                             n_sorts, n_nodes, n_pool) == 0ULL) {
    return 0ULL;
  }
  if (sc_validate_ids_lt(prob_ptr, assert_off, n_asserts, n_nodes) == 0ULL) { return 0ULL; }
  if (sc_validate_ids_lt(prob_ptr, lemma_off, n_lemmas, n_nodes) == 0ULL) { return 0ULL; }
  if (sc_validate_dt(prob_ptr, dt_off, n_dt) == 0ULL) { return 0ULL; }
  if (sc_validate_dt_decls(prob_ptr) == 0ULL) { return 0ULL; }
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  st->prob_ptr = prob_ptr;
  st->prob_len = prob_len;
  st->n_prob_nodes = n_nodes;
  return 1ULL;
}

u64 sc_validate_cert(u64 state_ptr, u64 cert_ptr, u64 cert_len) {
  if (cert_len < SC_HDR_BYTES || cert_len >= 0x100000000ULL) { return 0ULL; }
  if (sc_rd32(cert_ptr, 0ULL) != SC_CERT_MAGIC) { return 0ULL; }
  if (sc_rd32(cert_ptr, 4ULL) != SC_WIRE_VERSION) { return 0ULL; }
  if (sc_rd32(cert_ptr, 48ULL) != 0ULL || sc_rd32(cert_ptr, 52ULL) != 0ULL ||
      sc_rd32(cert_ptr, 56ULL) != 0ULL || sc_rd32(cert_ptr, 60ULL) != 0ULL) {
    return 0ULL;
  }
  u64 n_sx = sc_rd32(cert_ptr, 8ULL);
  u64 n_ymx = sc_rd32(cert_ptr, 12ULL);
  u64 n_nx = sc_rd32(cert_ptr, 16ULL);
  u64 n_px = sc_rd32(cert_ptr, 20ULL);
  u64 n_lx = sc_rd32(cert_ptr, 24ULL);
  u64 n_steps = sc_rd32(cert_ptr, 28ULL);
  u64 sw = sc_rd32(cert_ptr, 32ULL);
  u64 max_depth = sc_rd32(cert_ptr, 36ULL);
  u64 ab = sc_rd32(cert_ptr, 44ULL);
  if (n_sx > SC_MAX_COUNT || n_ymx > SC_MAX_COUNT || n_nx > SC_MAX_COUNT ||
      n_px > SC_MAX_COUNT || n_lx > SC_MAX_COUNT || n_steps > SC_MAX_COUNT ||
      sw > SC_MAX_COUNT || max_depth > SC_MAX_COUNT || ab > 0x20000000ULL) {
    return 0ULL;
  }
  u64 total = sc_cert_section_off(cert_ptr, 7ULL);
  if (cert_len != total) { return 0ULL; }
  SundanceCheckState *st = (SundanceCheckState *)state_ptr;
  u64 prob_ptr = st->prob_ptr;
  u64 n_psorts = sc_rd32(prob_ptr, 8ULL);
  u64 n_pnodes = sc_rd32(prob_ptr, 16ULL);
  u64 n_ppool = sc_rd32(prob_ptr, 20ULL);
  u64 n_plit = sc_rd32(prob_ptr, 24ULL);
  if (n_psorts > SC_MAX_COUNT || n_pnodes > SC_MAX_COUNT ||
      n_ppool > SC_MAX_COUNT || n_plit > SC_MAX_COUNT) {
    return 0ULL;
  }
  u64 sx_off = sc_cert_section_off(cert_ptr, 0ULL);
  u64 ymx_off = sc_cert_section_off(cert_ptr, 1ULL);
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  if (sc_validate_sorts(cert_ptr, sx_off, n_psorts, n_sx) == 0ULL) { return 0ULL; }
  if (sc_validate_syms(cert_ptr, ymx_off, n_ymx, n_px) == 0ULL) { return 0ULL; }
  if (n_sx > 0ULL || n_ymx > 0ULL || n_nx > 0ULL || n_px > 0ULL || n_lx > 0ULL) {
    if (sc_validate_prob_ext_closed(prob_ptr) == 0ULL) { return 0ULL; }
  }
  if (sc_validate_cert_nodes(cert_ptr, n_pnodes, n_psorts + n_sx) == 0ULL) {
    return 0ULL;
  }
  if (sc_validate_steps(cert_ptr, step_off, sw, n_steps, n_pnodes + n_nx) == 0ULL) {
    return 0ULL;
  }
  st->cert_ptr = cert_ptr;
  st->cert_len = cert_len;
  st->n_cert_nodes = n_nx;
  st->n_steps = n_steps;
  st->max_depth = max_depth;
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Sundance.Check.Validate
