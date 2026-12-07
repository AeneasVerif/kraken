/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# `LIA1` Mode 0 (`i64`/`i128` Fast Path) Pure C0 Checker (`GrindCheckers.Cutsat.ProgramFast`)

Self-contained, strictly acyclic pure C0 implementation of the Mode 0 (`i64`/`i128`
overflow-checked)
`LIA1` step-replay checker:
- `lia_acc128_mul_add`, `lia_acc128_finish`, `lia_acc128_finish_mod`
- `lia_load_prob_fast`
- `lia_farkas_fast`, `lia_ceildiv_fast`, `lia_dvdcomb_fast`, `lia_dvdtight_fast`,
  `lia_branch_fast`, `lia_unsat_fast`
- `lia_check_fast`

All functions have `<= 6` arguments, `0` externs, `0` `malloc`, `0` recursion, and use unsigned
`u64` arithmetic + `c0_umul128` / `c0_addc64` / `c0_subb64` (zero signed overflow UB).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open LeanQbe.T
open LeanQbe.T.Frontend.C0

local elab "lia_fast_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

lia_fast_c0! liaFast "
u64 lia_acc128_mul_add(u64 *acc, u64 w, u64 a) {
  if (w == 0x8000000000000000ULL || a == 0x8000000000000000ULL) {
    return 0ULL;
  }
  u64 wneg = w >> 63ULL;
  u64 wmag = (wneg != 0ULL) ? (0ULL - w) : w;
  u64 aneg = a >> 63ULL;
  u64 amag = (aneg != 0ULL) ? (0ULL - a) : a;
  u64 plo = 0ULL;
  u64 phi = 0ULL;
  C0_TIE2(plo, phi, c0_umul128(wmag, amag));
  u64 slot = (wneg ^ aneg) * 2ULL;
  u64 lo = acc[slot];
  u64 hi = acc[slot + 1ULL];
  bool c1 = false;
  bool c2 = false;
  u64 slo = 0ULL;
  u64 shi = 0ULL;
  C0_TIE2(slo, c1, c0_addc64(lo, plo, false));
  C0_TIE2(shi, c2, c0_addc64(hi, phi, c1));
  if (c2) {
    return 0ULL;
  }
  acc[slot] = slo;
  acc[slot + 1ULL] = shi;
  return 1ULL;
}

u64 lia_acc128_finish(u64 *acc, u64 *out_p) {
  u64 plo = acc[0ULL];
  u64 phi = acc[1ULL];
  u64 nlo = acc[2ULL];
  u64 nhi = acc[3ULL];
  if (phi > nhi || (phi == nhi && plo >= nlo)) {
    bool b1 = false;
    bool b2 = false;
    u64 dlo = 0ULL;
    u64 dhi = 0ULL;
    C0_TIE2(dlo, b1, c0_subb64(plo, nlo, false));
    C0_TIE2(dhi, b2, c0_subb64(phi, nhi, b1));
    if (dhi != 0ULL || dlo >= 0x8000000000000000ULL) {
      return 0ULL;
    }
    *out_p = dlo;
    return 1ULL;
  }
  bool b1 = false;
  bool b2 = false;
  u64 dlo = 0ULL;
  u64 dhi = 0ULL;
  C0_TIE2(dlo, b1, c0_subb64(nlo, plo, false));
  C0_TIE2(dhi, b2, c0_subb64(nhi, phi, b1));
  if (dhi != 0ULL || dlo >= 0x8000000000000000ULL) {
    return 0ULL;
  }
  *out_p = 0ULL - dlo;
  return 1ULL;
}

u64 lia_acc128_finish_mod(u64 *acc, u64 d, u64 *out_p) {
  if (d == 0ULL || d >= 0x8000000000000000ULL) {
    return 0ULL;
  }
  u64 plo = acc[0ULL];
  u64 phi = acc[1ULL];
  u64 nlo = acc[2ULL];
  u64 nhi = acc[3ULL];
  if (phi > nhi || (phi == nhi && plo >= nlo)) {
    bool b1 = false;
    bool b2 = false;
    u64 dlo = 0ULL;
    u64 dhi = 0ULL;
    C0_TIE2(dlo, b1, c0_subb64(plo, nlo, false));
    C0_TIE2(dhi, b2, c0_subb64(phi, nhi, b1));
    if (dhi != 0ULL) {
      return 0ULL;
    }
    *out_p = dlo % d;
    return 1ULL;
  }
  bool b1 = false;
  bool b2 = false;
  u64 dlo = 0ULL;
  u64 dhi = 0ULL;
  C0_TIE2(dlo, b1, c0_subb64(nlo, plo, false));
  C0_TIE2(dhi, b2, c0_subb64(nhi, phi, b1));
  if (dhi != 0ULL) {
    return 0ULL;
  }
  u64 r = dlo % d;
  *out_p = (r == 0ULL) ? 0ULL : (d - r);
  return 1ULL;
}

u64 lia_load_prob_fast(u64 *prob, u64 pwords, u64 *meta, u64 *facts) {
  u64 n_vars = meta[0ULL];
  u64 n_hyps = meta[1ULL];
  u64 stride = meta[5ULL];
  u64 off = 2ULL;
  u64 i = 0ULL;
  while (i < n_hyps) {
    if (off + 3ULL > pwords) {
      return 0ULL;
    }
    u64 hw0 = prob[off];
    u64 kind = hw0 & 255ULL;
    u64 n_terms = hw0 >> 8ULL;
    u64 c = prob[off + 1ULL];
    u64 d = prob[off + 2ULL];
    off = off + 3ULL;
    if (kind > 2ULL || c == 0x8000000000000000ULL) {
      return 0ULL;
    }
    if (kind == 2ULL && d == 0ULL) {
      return 0ULL;
    }
    if (n_terms > 0x0fffffffULL || off + 2ULL * n_terms > pwords) {
      return 0ULL;
    }
    u64 base = i * stride;
    facts[base] = kind;
    facts[base + 1ULL] = d;
    facts[base + 2ULL] = c;
    u64 v = 0ULL;
    while (v < n_vars) {
      facts[base + 3ULL + v] = 0ULL;
      v = v + 1ULL;
    }
    u64 t = 0ULL;
    while (t < n_terms) {
      u64 vr = prob[off];
      u64 cf = prob[off + 1ULL];
      off = off + 2ULL;
      if (vr >= n_vars || cf == 0x8000000000000000ULL) {
        return 0ULL;
      }
      u64 cur = facts[base + 3ULL + vr];
      u64 sum = cur + cf;
      if ((((cur ^ sum) & (cf ^ sum)) >> 63ULL) != 0ULL || sum == 0x8000000000000000ULL) {
        return 0ULL;
      }
      facts[base + 3ULL + vr] = sum;
      t = t + 1ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 lia_farkas_fast(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *acc) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 stride = meta[5ULL];
  u64 off = meta[6ULL];
  if (n_facts >= max_facts || off + 2ULL > cwords) {
    return 0ULL;
  }
  u64 out_kind = cert[off];
  u64 k = cert[off + 1ULL];
  off = off + 2ULL;
  if (out_kind > 1ULL || k == 0ULL || k > 0x0fffffffULL || off + 2ULL * k > cwords) {
    return 0ULL;
  }
  u64 nslots = n_vars + 1ULL;
  u64 z = 0ULL;
  while (z < 4ULL * nslots) {
    acc[z] = 0ULL;
    z = z + 1ULL;
  }
  u64 j = 0ULL;
  while (j < k) {
    u64 id = cert[off];
    u64 w = cert[off + 1ULL];
    off = off + 2ULL;
    if (id >= n_facts || w == 0x8000000000000000ULL) {
      return 0ULL;
    }
    u64 fbase = id * stride;
    u64 fkind = facts[fbase];
    if (out_kind == 0ULL) {
      if (fkind > 1ULL) {
        return 0ULL;
      }
      if (fkind == 0ULL && (w >> 63ULL) != 0ULL) {
        return 0ULL;
      }
    } else {
      if (fkind != 1ULL) {
        return 0ULL;
      }
    }
    u64 s = 0ULL;
    while (s < nslots) {
      u64 ok = lia_acc128_mul_add(acc + 4ULL * s, w, facts[fbase + 2ULL + s]);
      if (ok == 0ULL) {
        return 0ULL;
      }
      s = s + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 dst = n_facts * stride;
  facts[dst] = out_kind;
  facts[dst + 1ULL] = 0ULL;
  u64 s = 0ULL;
  while (s < nslots) {
    u64 ok = lia_acc128_finish(acc + 4ULL * s, facts + dst + 2ULL + s);
    if (ok == 0ULL) {
      return 0ULL;
    }
    s = s + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  meta[6ULL] = off;
  return 1ULL;
}

u64 lia_ceildiv_fast(u64 *cert, u64 cwords, u64 *meta, u64 *facts) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 stride = meta[5ULL];
  u64 off = meta[6ULL];
  if (n_facts >= max_facts || off + 2ULL > cwords) {
    return 0ULL;
  }
  u64 src_id = cert[off];
  u64 d = cert[off + 1ULL];
  off = off + 2ULL;
  if (src_id >= n_facts || d == 0ULL) {
    return 0ULL;
  }
  u64 sbase = src_id * stride;
  u64 dbase = n_facts * stride;
  u64 skind = facts[sbase];
  u64 sdiv = facts[sbase + 1ULL];
  u64 sc = facts[sbase + 2ULL];
  if (skind > 2ULL || sc == 0x8000000000000000ULL) {
    return 0ULL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 a = facts[sbase + 3ULL + v];
    if (a == 0x8000000000000000ULL) {
      return 0ULL;
    }
    u64 aneg = a >> 63ULL;
    u64 amag = (aneg != 0ULL) ? (0ULL - a) : a;
    if ((amag % d) != 0ULL) {
      return 0ULL;
    }
    u64 q = amag / d;
    facts[dbase + 3ULL + v] = (aneg != 0ULL) ? (0ULL - q) : q;
    v = v + 1ULL;
  }
  u64 cneg = sc >> 63ULL;
  u64 cmag = (cneg != 0ULL) ? (0ULL - sc) : sc;
  u64 cq = cmag / d;
  u64 cr = cmag % d;
  if (skind == 0ULL) {
    u64 oc = 0ULL;
    if (cneg == 0ULL) {
      if (cr != 0ULL) {
        if (cq >= 0x7fffffffffffffffULL) {
          return 0ULL;
        }
        oc = cq + 1ULL;
      } else {
        oc = cq;
      }
    } else {
      oc = 0ULL - cq;
    }
    facts[dbase] = 0ULL;
    facts[dbase + 1ULL] = 0ULL;
    facts[dbase + 2ULL] = oc;
  } else if (skind == 1ULL) {
    if (cr != 0ULL) {
      return 0ULL;
    }
    facts[dbase] = 1ULL;
    facts[dbase + 1ULL] = 0ULL;
    facts[dbase + 2ULL] = (cneg != 0ULL) ? (0ULL - cq) : cq;
  } else {
    if (cr != 0ULL || (sdiv % d) != 0ULL) {
      return 0ULL;
    }
    u64 nd = sdiv / d;
    if (nd == 0ULL) {
      return 0ULL;
    }
    facts[dbase] = 2ULL;
    facts[dbase + 1ULL] = nd;
    facts[dbase + 2ULL] = (cneg != 0ULL) ? (0ULL - cq) : cq;
  }
  meta[1ULL] = n_facts + 1ULL;
  meta[6ULL] = off;
  return 1ULL;
}

u64 lia_dvdcomb_fast(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *acc) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 stride = meta[5ULL];
  u64 off = meta[6ULL];
  if (n_facts >= max_facts || off + 3ULL > cwords) {
    return 0ULL;
  }
  u64 d_new = cert[off];
  u64 rflag = cert[off + 1ULL];
  u64 k = cert[off + 2ULL];
  off = off + 3ULL;
  if (d_new == 0ULL || k == 0ULL || k > 0x0fffffffULL || off + 3ULL * k > cwords) {
    return 0ULL;
  }
  u64 nslots = n_vars + 1ULL;
  u64 z = 0ULL;
  while (z < 4ULL * nslots) {
    acc[z] = 0ULL;
    z = z + 1ULL;
  }
  u64 j = 0ULL;
  while (j < k) {
    u64 id = cert[off];
    u64 w = cert[off + 1ULL];
    u64 q = cert[off + 2ULL];
    off = off + 3ULL;
    if (id >= n_facts || w == 0x8000000000000000ULL) {
      return 0ULL;
    }
    u64 fbase = id * stride;
    u64 fkind = facts[fbase];
    if (fkind == 2ULL) {
      u64 fd = facts[fbase + 1ULL];
      u64 wneg = w >> 63ULL;
      u64 wmag = (wneg != 0ULL) ? (0ULL - w) : w;
      u64 llo = 0ULL;
      u64 lhi = 0ULL;
      u64 rlo = 0ULL;
      u64 rhi = 0ULL;
      C0_TIE2(llo, lhi, c0_umul128(wmag, fd));
      C0_TIE2(rlo, rhi, c0_umul128(q, d_new));
      if (llo != rlo || lhi != rhi) {
        return 0ULL;
      }
    } else if (fkind != 1ULL) {
      return 0ULL;
    }
    u64 s = 0ULL;
    while (s < nslots) {
      u64 ok = lia_acc128_mul_add(acc + 4ULL * s, w, facts[fbase + 2ULL + s]);
      if (ok == 0ULL) {
        return 0ULL;
      }
      s = s + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 dst = n_facts * stride;
  facts[dst] = 2ULL;
  facts[dst + 1ULL] = d_new;
  u64 s = 0ULL;
  while (s < nslots) {
    u64 ok = 0ULL;
    if (rflag != 0ULL) {
      ok = lia_acc128_finish_mod(acc + 4ULL * s, d_new, facts + dst + 2ULL + s);
    } else {
      ok = lia_acc128_finish(acc + 4ULL * s, facts + dst + 2ULL + s);
    }
    if (ok == 0ULL) {
      return 0ULL;
    }
    s = s + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  meta[6ULL] = off;
  return 1ULL;
}

u64 lia_dvdtight_fast(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *acc) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 stride = meta[5ULL];
  u64 off = meta[6ULL];
  if (n_facts >= max_facts || off + 4ULL > cwords) {
    return 0ULL;
  }
  u64 id_dvd = cert[off];
  u64 id_le = cert[off + 1ULL];
  u64 t = cert[off + 2ULL];
  u64 g = cert[off + 3ULL];
  off = off + 4ULL;
  if (id_dvd >= n_facts || id_le >= n_facts || t == 0x8000000000000000ULL) {
    return 0ULL;
  }
  if (g == 0ULL || g >= 0x8000000000000000ULL) {
    return 0ULL;
  }
  u64 b_dvd = id_dvd * stride;
  u64 b_le = id_le * stride;
  if (facts[b_dvd] != 2ULL || facts[b_le] != 0ULL) {
    return 0ULL;
  }
  if ((facts[b_dvd + 1ULL] % g) != 0ULL) {
    return 0ULL;
  }
  u64 neg_t = 0ULL - t;
  u64 v = 0ULL;
  while (v < n_vars) {
    acc[0ULL] = 0ULL;
    acc[1ULL] = 0ULL;
    acc[2ULL] = 0ULL;
    acc[3ULL] = 0ULL;
    u64 ok1 = lia_acc128_mul_add(acc, 1ULL, facts[b_le + 3ULL + v]);
    u64 ok2 = lia_acc128_mul_add(acc, neg_t, facts[b_dvd + 3ULL + v]);
    if (ok1 == 0ULL || ok2 == 0ULL) {
      return 0ULL;
    }
    u64 ok3 = lia_acc128_finish_mod(acc, g, acc + 4ULL);
    if (ok3 == 0ULL || acc[4ULL] != 0ULL) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  acc[0ULL] = 0ULL;
  acc[1ULL] = 0ULL;
  acc[2ULL] = 0ULL;
  acc[3ULL] = 0ULL;
  u64 okc1 = lia_acc128_mul_add(acc, 1ULL, facts[b_le + 2ULL]);
  u64 okc2 = lia_acc128_mul_add(acc, neg_t, facts[b_dvd + 2ULL]);
  if (okc1 == 0ULL || okc2 == 0ULL) {
    return 0ULL;
  }
  u64 okc3 = lia_acc128_finish_mod(acc, g, acc + 4ULL);
  if (okc3 == 0ULL) {
    return 0ULL;
  }
  u64 r = acc[4ULL];
  u64 delta = (r == 0ULL) ? 0ULL : (g - r);
  acc[0ULL] = 0ULL;
  acc[1ULL] = 0ULL;
  acc[2ULL] = 0ULL;
  acc[3ULL] = 0ULL;
  u64 oks1 = lia_acc128_mul_add(acc, 1ULL, facts[b_le + 2ULL]);
  u64 oks2 = lia_acc128_mul_add(acc, 1ULL, delta);
  if (oks1 == 0ULL || oks2 == 0ULL) {
    return 0ULL;
  }
  u64 dst = n_facts * stride;
  u64 oks3 = lia_acc128_finish(acc, facts + dst + 2ULL);
  if (oks3 == 0ULL) {
    return 0ULL;
  }
  facts[dst] = 0ULL;
  facts[dst + 1ULL] = 0ULL;
  u64 v2 = 0ULL;
  while (v2 < n_vars) {
    facts[dst + 3ULL + v2] = facts[b_le + 3ULL + v2];
    v2 = v2 + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  meta[6ULL] = off;
  return 1ULL;
}

u64 lia_branch_fast(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *bstack) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 sp = meta[3ULL];
  u64 max_depth = meta[4ULL];
  u64 stride = meta[5ULL];
  u64 off = meta[6ULL];
  if (n_facts >= max_facts || sp >= max_depth || off + 2ULL > cwords) {
    return 0ULL;
  }
  u64 c = cert[off];
  u64 k = cert[off + 1ULL];
  off = off + 2ULL;
  if (c == 0x8000000000000000ULL || c == 0x8000000000000001ULL) {
    return 0ULL;
  }
  if (k > 0x0fffffffULL || off + 2ULL * k > cwords) {
    return 0ULL;
  }
  u64 dst = n_facts * stride;
  facts[dst] = 0ULL;
  facts[dst + 1ULL] = 0ULL;
  facts[dst + 2ULL] = c;
  u64 v = 0ULL;
  while (v < n_vars) {
    facts[dst + 3ULL + v] = 0ULL;
    v = v + 1ULL;
  }
  u64 j = 0ULL;
  while (j < k) {
    u64 vr = cert[off];
    u64 cf = cert[off + 1ULL];
    off = off + 2ULL;
    if (vr >= n_vars || cf == 0x8000000000000000ULL) {
      return 0ULL;
    }
    u64 cur = facts[dst + 3ULL + vr];
    u64 sum = cur + cf;
    if ((((cur ^ sum) & (cf ^ sum)) >> 63ULL) != 0ULL || sum == 0x8000000000000000ULL) {
      return 0ULL;
    }
    facts[dst + 3ULL + vr] = sum;
    j = j + 1ULL;
  }
  u64 bstride = stride + 1ULL;
  u64 bbase = sp * bstride;
  bstack[bbase] = n_facts;
  bstack[bbase + 1ULL] = 0ULL;
  bstack[bbase + 2ULL] = 0ULL;
  bstack[bbase + 3ULL] = (0ULL - c) + 1ULL;
  u64 v2 = 0ULL;
  while (v2 < n_vars) {
    bstack[bbase + 4ULL + v2] = 0ULL - facts[dst + 3ULL + v2];
    v2 = v2 + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  meta[3ULL] = sp + 1ULL;
  meta[6ULL] = off;
  return 1ULL;
}

u64 lia_unsat_fast(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *bstack) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 sp = meta[3ULL];
  u64 stride = meta[5ULL];
  u64 off = meta[6ULL];
  if (off + 1ULL > cwords) {
    return 0ULL;
  }
  u64 id = cert[off];
  off = off + 1ULL;
  if (id >= n_facts) {
    return 0ULL;
  }
  u64 base = id * stride;
  u64 kind = facts[base];
  u64 div = facts[base + 1ULL];
  u64 c = facts[base + 2ULL];
  if (c == 0x8000000000000000ULL) {
    return 0ULL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    if (facts[base + 3ULL + v] != 0ULL) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  if (kind == 0ULL) {
    if (c == 0ULL || (c >> 63ULL) != 0ULL) {
      return 0ULL;
    }
  } else if (kind == 1ULL) {
    if (c == 0ULL) {
      return 0ULL;
    }
  } else if (kind == 2ULL) {
    if (div == 0ULL) {
      return 0ULL;
    }
    u64 cneg = c >> 63ULL;
    u64 cmag = (cneg != 0ULL) ? (0ULL - c) : c;
    if ((cmag % div) == 0ULL) {
      return 0ULL;
    }
  } else {
    return 0ULL;
  }
  meta[6ULL] = off;
  if (sp == 0ULL) {
    return 2ULL;
  }
  u64 nsp = sp - 1ULL;
  u64 bstride = stride + 1ULL;
  u64 bbase = nsp * bstride;
  u64 saved_n = bstack[bbase];
  u64 dst = saved_n * stride;
  u64 j = 0ULL;
  while (j < stride) {
    facts[dst + j] = bstack[bbase + 1ULL + j];
    j = j + 1ULL;
  }
  meta[1ULL] = saved_n + 1ULL;
  meta[3ULL] = nsp;
  return 1ULL;
}

u64 lia_check_fast(u64 *prob, u64 pwords, u64 *cert, u64 cwords, u64 *work, u64 wwords) {
  if (pwords < 2ULL || cwords < 4ULL) {
    return 0ULL;
  }
  u64 pw0 = prob[0ULL];
  u64 pmagic = pw0 & 0xffffffffULL;
  u64 n_vars = pw0 >> 32ULL;
  u64 n_hyps = prob[1ULL];
  if (pmagic != 0x3141494cULL) {
    return 0ULL;
  }
  u64 max_facts = cert[2ULL];
  u64 max_depth = cert[3ULL];
  if (n_vars > 65536ULL || n_hyps > 65536ULL || max_facts > 65536ULL || max_depth > 4096ULL) {
    return 0ULL;
  }
  if (max_facts < n_hyps || max_facts == 0ULL || max_depth == 0ULL) {
    return 0ULL;
  }
  u64 stride = n_vars + 3ULL;
  u64 facts_words = max_facts * stride;
  u64 bstack_words = max_depth * (stride + 1ULL);
  u64 acc_words = 4ULL * (n_vars + 1ULL) + 4ULL;
  if (8ULL + facts_words + bstack_words + acc_words > wwords) {
    return 0ULL;
  }
  u64 *meta = work;
  u64 *facts = work + 8ULL;
  u64 *bstack = facts + facts_words;
  u64 *acc = bstack + bstack_words;
  meta[0ULL] = n_vars;
  meta[1ULL] = n_hyps;
  meta[2ULL] = max_facts;
  meta[3ULL] = 0ULL;
  meta[4ULL] = max_depth;
  meta[5ULL] = stride;
  meta[6ULL] = 4ULL;
  meta[7ULL] = 0ULL;
  u64 ok_load = lia_load_prob_fast(prob, pwords, meta, facts);
  if (ok_load == 0ULL) {
    return 0ULL;
  }
  while (meta[6ULL] < cwords) {
    u64 off = meta[6ULL];
    u64 op = cert[off];
    meta[6ULL] = off + 1ULL;
    u64 st = 0ULL;
    if (op == 1ULL) {
      st = lia_farkas_fast(cert, cwords, meta, facts, acc);
    } else if (op == 2ULL) {
      st = lia_ceildiv_fast(cert, cwords, meta, facts);
    } else if (op == 3ULL) {
      st = lia_dvdcomb_fast(cert, cwords, meta, facts, acc);
    } else if (op == 4ULL) {
      st = lia_dvdtight_fast(cert, cwords, meta, facts, acc);
    } else if (op == 5ULL) {
      st = lia_branch_fast(cert, cwords, meta, facts, bstack);
    } else if (op == 6ULL) {
      st = lia_unsat_fast(cert, cwords, meta, facts, bstack);
      if (st == 2ULL) {
        return 1ULL;
      }
    } else {
      return 0ULL;
    }
    if (st == 0ULL) {
      return 0ULL;
    }
  }
  return 0ULL;
}
"

theorem liaFast_fns_wf : ∀ f ∈ liaFast_fns, f.Wf := by
  intro f hf
  simp only [liaFast_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lia_acc128_mul_add_wf
  · exact lia_acc128_finish_wf
  · exact lia_acc128_finish_mod_wf
  · exact lia_load_prob_fast_wf
  · exact lia_farkas_fast_wf
  · exact lia_ceildiv_fast_wf
  · exact lia_dvdcomb_fast_wf
  · exact lia_dvdtight_fast_wf
  · exact lia_branch_fast_wf
  · exact lia_unsat_fast_wf
  · exact lia_check_fast_wf

end LeanQbe.T.Examples.GrindCheckers.Cutsat
