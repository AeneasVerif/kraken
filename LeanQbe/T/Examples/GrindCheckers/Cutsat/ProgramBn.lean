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
# `LIA1` Mode 1 (`LcnfC0BigNum` Arbitrary-Precision Fallback) Pure C0 Checker
(`GrindCheckers.Cutsat.ProgramBn`)

Pure C0 arbitrary-precision fallback for `LIA1` calling the already-verified `LcnfC0BigNum`
limb primitives (`bn_trim`, `bn_copy`, `bn_zero`, `bn_cmp`, `bn_add`, `bn_add_one`, `bn_sub`,
`bn_sub_one`, `bn_mul`, `bn_divmod`) plus the top-level entry `lia_check_bytes`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open LeanQbe.T
open LeanQbe.T.Frontend.C0

local elab "lia_bn_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

lia_bn_c0! liaBn "
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_add_one(u64 a, u64 na, u64 out);
extern u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern void bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q, u64 r);
extern u64 lia_check_fast(u64 *prob, u64 pwords, u64 *cert, u64 cwords, u64 *work, u64 wwords);

u64 sbn_read(u64 *cert, u64 cwords, u64 *meta, u64 *out, u64 max_limbs) {
  u64 off = meta[10ULL];
  if (off >= cwords) {
    return 0ULL;
  }
  u64 hdr = cert[off];
  u64 neg = hdr & 1ULL;
  u64 len = hdr >> 1ULL;
  off = off + 1ULL;
  if (len > max_limbs || off + len > cwords) {
    return 0ULL;
  }
  u64 i = 0ULL;
  while (i < len) {
    out[2ULL + i] = cert[off + i];
    i = i + 1ULL;
  }
  u64 tn = bn_trim((u64)(out + 2ULL), len);
  out[0ULL] = (tn == 0ULL) ? 0ULL : neg;
  out[1ULL] = tn;
  meta[10ULL] = off + len;
  return 1ULL;
}

u64 sbn_from_i64(u64 *out, u64 x) {
  if (x == 0x8000000000000000ULL) {
    return 0ULL;
  }
  if (x == 0ULL) {
    out[0ULL] = 0ULL;
    out[1ULL] = 0ULL;
    return 1ULL;
  }
  u64 neg = x >> 63ULL;
  u64 mag = (neg != 0ULL) ? (0ULL - x) : x;
  out[0ULL] = neg;
  out[1ULL] = 1ULL;
  out[2ULL] = mag;
  return 1ULL;
}

u64 sbn_add_signed(u64 *a, u64 *b, u64 *out, u64 *tmp0, u64 max_limbs) {
  u64 aneg = a[0ULL];
  u64 an = a[1ULL];
  u64 bneg = b[0ULL];
  u64 bn = b[1ULL];
  if (an == 0ULL) {
    if (bn > max_limbs) {
      return 0ULL;
    }
    out[0ULL] = (bn == 0ULL) ? 0ULL : bneg;
    out[1ULL] = bn;
    bn_copy((u64)(out + 2ULL), (u64)(b + 2ULL), bn);
    return 1ULL;
  }
  if (bn == 0ULL) {
    if (an > max_limbs) {
      return 0ULL;
    }
    out[0ULL] = aneg;
    out[1ULL] = an;
    bn_copy((u64)(out + 2ULL), (u64)(a + 2ULL), an);
    return 1ULL;
  }
  if (aneg == bneg) {
    u64 rn = bn_add((u64)(a + 2ULL), an, (u64)(b + 2ULL), bn, (u64)tmp0);
    if (rn > max_limbs) {
      return 0ULL;
    }
    out[0ULL] = (rn == 0ULL) ? 0ULL : aneg;
    out[1ULL] = rn;
    bn_copy((u64)(out + 2ULL), (u64)tmp0, rn);
    return 1ULL;
  }
  i64 cmp = bn_cmp((u64)(a + 2ULL), an, (u64)(b + 2ULL), bn);
  if (cmp == 0) {
    out[0ULL] = 0ULL;
    out[1ULL] = 0ULL;
    return 1ULL;
  }
  if (cmp > 0) {
    u64 rn = bn_sub((u64)(a + 2ULL), an, (u64)(b + 2ULL), bn, (u64)tmp0);
    if (rn > max_limbs) {
      return 0ULL;
    }
    out[0ULL] = (rn == 0ULL) ? 0ULL : aneg;
    out[1ULL] = rn;
    bn_copy((u64)(out + 2ULL), (u64)tmp0, rn);
    return 1ULL;
  }
  u64 rn = bn_sub((u64)(b + 2ULL), bn, (u64)(a + 2ULL), an, (u64)tmp0);
  if (rn > max_limbs) {
    return 0ULL;
  }
  out[0ULL] = (rn == 0ULL) ? 0ULL : bneg;
  out[1ULL] = rn;
  bn_copy((u64)(out + 2ULL), (u64)tmp0, rn);
  return 1ULL;
}

u64 sbn_mul_acc(u64 *acc_slot, u64 *w_slot, u64 *a_slot, u64 *tmp0, u64 *tmp1, u64 cap) {
  u64 wn = w_slot[1ULL];
  u64 an = a_slot[1ULL];
  if (wn == 0ULL || an == 0ULL) {
    return 1ULL;
  }
  if (wn + an > cap) {
    return 0ULL;
  }
  u64 pn = bn_mul((u64)(w_slot + 2ULL), wn, (u64)(a_slot + 2ULL), an, (u64)tmp0);
  if (pn == 0ULL) {
    return 1ULL;
  }
  u64 neg_off = cap + 1ULL;
  u64 is_neg = w_slot[0ULL] ^ a_slot[0ULL];
  u64 dst_off = (is_neg == 0ULL) ? 0ULL : neg_off;
  u64 dn = acc_slot[dst_off];
  u64 rn = bn_add((u64)(acc_slot + dst_off + 1ULL), dn, (u64)tmp0, pn, (u64)tmp1);
  if (rn > cap) {
    return 0ULL;
  }
  bn_copy((u64)(acc_slot + dst_off + 1ULL), (u64)tmp1, rn);
  acc_slot[dst_off] = rn;
  return 1ULL;
}

u64 sbn_finish(u64 *acc_slot, u64 *out_slot, u64 *tmp0, u64 cap, u64 max_limbs) {
  u64 neg_off = cap + 1ULL;
  u64 pn = acc_slot[0ULL];
  u64 nn = acc_slot[neg_off];
  i64 cmp = bn_cmp((u64)(acc_slot + 1ULL), pn, (u64)(acc_slot + neg_off + 1ULL), nn);
  if (cmp == 0) {
    out_slot[0ULL] = 0ULL;
    out_slot[1ULL] = 0ULL;
    return 1ULL;
  }
  if (cmp > 0) {
    u64 rn = bn_sub((u64)(acc_slot + 1ULL), pn, (u64)(acc_slot + neg_off + 1ULL), nn, (u64)tmp0);
    if (rn > max_limbs) {
      return 0ULL;
    }
    out_slot[0ULL] = 0ULL;
    out_slot[1ULL] = rn;
    bn_copy((u64)(out_slot + 2ULL), (u64)tmp0, rn);
    return 1ULL;
  }
  u64 rn = bn_sub((u64)(acc_slot + neg_off + 1ULL), nn, (u64)(acc_slot + 1ULL), pn, (u64)tmp0);
  if (rn > max_limbs) {
    return 0ULL;
  }
  out_slot[0ULL] = 1ULL;
  out_slot[1ULL] = rn;
  bn_copy((u64)(out_slot + 2ULL), (u64)tmp0, rn);
  return 1ULL;
}

u64 sbn_finish_mod(u64 *acc_slot, u64 *d_slot, u64 *out_slot, u64 *tmp0, u64 *tmp1, u64 cap) {
  u64 dn = d_slot[1ULL];
  if (dn == 0ULL || d_slot[0ULL] != 0ULL) {
    return 0ULL;
  }
  u64 neg_off = cap + 1ULL;
  u64 pn = acc_slot[0ULL];
  u64 nn = acc_slot[neg_off];
  i64 cmp = bn_cmp((u64)(acc_slot + 1ULL), pn, (u64)(acc_slot + neg_off + 1ULL), nn);
  if (cmp == 0) {
    out_slot[0ULL] = 0ULL;
    out_slot[1ULL] = 0ULL;
    return 1ULL;
  }
  u64 is_neg = 0ULL;
  u64 rn = 0ULL;
  if (cmp > 0) {
    rn = bn_sub((u64)(acc_slot + 1ULL), pn, (u64)(acc_slot + neg_off + 1ULL), nn, (u64)tmp0);
  } else {
    is_neg = 1ULL;
    rn = bn_sub((u64)(acc_slot + neg_off + 1ULL), nn, (u64)(acc_slot + 1ULL), pn, (u64)tmp0);
  }
  if (rn == 0ULL) {
    out_slot[0ULL] = 0ULL;
    out_slot[1ULL] = 0ULL;
    return 1ULL;
  }
  bn_divmod((u64)tmp0, rn, (u64)(d_slot + 2ULL), dn, (u64)tmp1, (u64)(out_slot + 2ULL));
  u64 rlen = bn_trim((u64)(out_slot + 2ULL), dn);
  if (is_neg == 0ULL || rlen == 0ULL) {
    out_slot[0ULL] = 0ULL;
    out_slot[1ULL] = rlen;
    return 1ULL;
  }
  u64 fn = bn_sub((u64)(d_slot + 2ULL), dn, (u64)(out_slot + 2ULL), rlen, (u64)tmp0);
  bn_copy((u64)(out_slot + 2ULL), (u64)tmp0, fn);
  out_slot[0ULL] = 0ULL;
  out_slot[1ULL] = fn;
  return 1ULL;
}

u64 lia_load_prob_bn(u64 *prob, u64 pwords, u64 *meta, u64 *facts, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_hyps = meta[1ULL];
  u64 max_limbs = meta[5ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 ts = meta[8ULL] + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  u64 *tmp2 = tmp + 2ULL * ts;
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
    if (kind > 2ULL || (kind == 2ULL && d == 0ULL)) {
      return 0ULL;
    }
    if (n_terms > 0x0fffffffULL || off + 2ULL * n_terms > pwords) {
      return 0ULL;
    }
    u64 base = i * fs;
    facts[base] = kind;
    u64 *d_slot = facts + base + 1ULL;
    if (d == 0ULL) {
      d_slot[0ULL] = 0ULL;
      d_slot[1ULL] = 0ULL;
    } else {
      d_slot[0ULL] = 0ULL;
      d_slot[1ULL] = 1ULL;
      d_slot[2ULL] = d;
    }
    u64 *c_slot = facts + base + 1ULL + ss;
    if (sbn_from_i64(c_slot, c) == 0ULL) {
      return 0ULL;
    }
    u64 v = 0ULL;
    while (v < n_vars) {
      u64 *vs = facts + base + 1ULL + (2ULL + v) * ss;
      vs[0ULL] = 0ULL;
      vs[1ULL] = 0ULL;
      v = v + 1ULL;
    }
    u64 t = 0ULL;
    while (t < n_terms) {
      u64 vr = prob[off];
      u64 cf = prob[off + 1ULL];
      off = off + 2ULL;
      if (vr >= n_vars) {
        return 0ULL;
      }
      if (sbn_from_i64(tmp1, cf) == 0ULL) {
        return 0ULL;
      }
      u64 *vs = facts + base + 1ULL + (2ULL + vr) * ss;
      if (sbn_add_signed(vs, tmp1, tmp2, tmp0, max_limbs) == 0ULL) {
        return 0ULL;
      }
      vs[0ULL] = tmp2[0ULL];
      vs[1ULL] = tmp2[1ULL];
      bn_copy((u64)(vs + 2ULL), (u64)(tmp2 + 2ULL), tmp2[1ULL]);
      t = t + 1ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 lia_farkas_bn(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *acc, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 max_limbs = meta[5ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 cap = meta[8ULL];
  u64 astr = meta[9ULL];
  u64 off = meta[10ULL];
  if (n_facts >= max_facts || off + 2ULL > cwords) {
    return 0ULL;
  }
  u64 out_kind = cert[off];
  u64 k = cert[off + 1ULL];
  off = off + 2ULL;
  if (out_kind > 1ULL || k == 0ULL || k > 0x0fffffffULL) {
    return 0ULL;
  }
  meta[10ULL] = off;
  u64 nslots = n_vars + 1ULL;
  u64 s0 = 0ULL;
  while (s0 < nslots) {
    acc[s0 * astr] = 0ULL;
    acc[s0 * astr + cap + 1ULL] = 0ULL;
    s0 = s0 + 1ULL;
  }
  u64 ts = cap + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  u64 *w_slot = tmp + 2ULL * ts;
  u64 j = 0ULL;
  while (j < k) {
    u64 cur_off = meta[10ULL];
    if (cur_off >= cwords) {
      return 0ULL;
    }
    u64 id = cert[cur_off];
    meta[10ULL] = cur_off + 1ULL;
    if (id >= n_facts) {
      return 0ULL;
    }
    if (sbn_read(cert, cwords, meta, w_slot, max_limbs) == 0ULL) {
      return 0ULL;
    }
    u64 fbase = id * fs;
    u64 fkind = facts[fbase];
    if (out_kind == 0ULL) {
      if (fkind > 1ULL) {
        return 0ULL;
      }
      if (fkind == 0ULL && w_slot[0ULL] != 0ULL) {
        return 0ULL;
      }
    } else {
      if (fkind != 1ULL) {
        return 0ULL;
      }
    }
    u64 s = 0ULL;
    while (s < nslots) {
      u64 *aslot = facts + fbase + 1ULL + (1ULL + s) * ss;
      if (sbn_mul_acc(acc + s * astr, w_slot, aslot, tmp0, tmp1, cap) == 0ULL) {
        return 0ULL;
      }
      s = s + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 dst = n_facts * fs;
  facts[dst] = out_kind;
  facts[dst + 1ULL] = 0ULL;
  facts[dst + 2ULL] = 0ULL;
  u64 s = 0ULL;
  while (s < nslots) {
    u64 *oslot = facts + dst + 1ULL + (1ULL + s) * ss;
    if (sbn_finish(acc + s * astr, oslot, tmp0, cap, max_limbs) == 0ULL) {
      return 0ULL;
    }
    s = s + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  return 1ULL;
}

u64 lia_ceildiv_bn(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 max_limbs = meta[5ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 cap = meta[8ULL];
  u64 off = meta[10ULL];
  if (n_facts >= max_facts || off >= cwords) {
    return 0ULL;
  }
  u64 src_id = cert[off];
  meta[10ULL] = off + 1ULL;
  if (src_id >= n_facts) {
    return 0ULL;
  }
  u64 ts = cap + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  u64 *d_slot = tmp + 2ULL * ts;
  if (sbn_read(cert, cwords, meta, d_slot, max_limbs) == 0ULL) {
    return 0ULL;
  }
  u64 dn = d_slot[1ULL];
  if (d_slot[0ULL] != 0ULL || dn == 0ULL) {
    return 0ULL;
  }
  u64 sbase = src_id * fs;
  u64 dbase = n_facts * fs;
  u64 skind = facts[sbase];
  if (skind > 2ULL) {
    return 0ULL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 *as = facts + sbase + 1ULL + (2ULL + v) * ss;
    u64 *os = facts + dbase + 1ULL + (2ULL + v) * ss;
    u64 an = as[1ULL];
    if (an == 0ULL) {
      os[0ULL] = 0ULL;
      os[1ULL] = 0ULL;
    } else {
      bn_divmod((u64)(as + 2ULL), an, (u64)(d_slot + 2ULL), dn, (u64)tmp0, (u64)tmp1);
      if (bn_trim((u64)tmp1, dn) != 0ULL) {
        return 0ULL;
      }
      u64 qn = bn_trim((u64)tmp0, an);
      os[0ULL] = (qn == 0ULL) ? 0ULL : as[0ULL];
      os[1ULL] = qn;
      bn_copy((u64)(os + 2ULL), (u64)tmp0, qn);
    }
    v = v + 1ULL;
  }
  u64 *cs = facts + sbase + 1ULL + ss;
  u64 *oc = facts + dbase + 1ULL + ss;
  u64 cneg = cs[0ULL];
  u64 cn = cs[1ULL];
  u64 cq = 0ULL;
  u64 cr = 0ULL;
  if (cn > 0ULL) {
    bn_divmod((u64)(cs + 2ULL), cn, (u64)(d_slot + 2ULL), dn, (u64)tmp0, (u64)tmp1);
    cq = bn_trim((u64)tmp0, cn);
    cr = bn_trim((u64)tmp1, dn);
  }
  if (skind == 0ULL) {
    facts[dbase] = 0ULL;
    facts[dbase + 1ULL] = 0ULL;
    facts[dbase + 2ULL] = 0ULL;
    if (cneg == 0ULL && cr != 0ULL) {
      u64 q1 = bn_add_one((u64)tmp0, cq, (u64)tmp1);
      if (q1 > max_limbs) {
        return 0ULL;
      }
      oc[0ULL] = 0ULL;
      oc[1ULL] = q1;
      bn_copy((u64)(oc + 2ULL), (u64)tmp1, q1);
    } else {
      oc[0ULL] = (cq == 0ULL) ? 0ULL : cneg;
      oc[1ULL] = cq;
      bn_copy((u64)(oc + 2ULL), (u64)tmp0, cq);
    }
  } else if (skind == 1ULL) {
    if (cr != 0ULL) {
      return 0ULL;
    }
    facts[dbase] = 1ULL;
    facts[dbase + 1ULL] = 0ULL;
    facts[dbase + 2ULL] = 0ULL;
    oc[0ULL] = (cq == 0ULL) ? 0ULL : cneg;
    oc[1ULL] = cq;
    bn_copy((u64)(oc + 2ULL), (u64)tmp0, cq);
  } else {
    if (cr != 0ULL) {
      return 0ULL;
    }
    u64 *sdiv = facts + sbase + 1ULL;
    u64 sdn = sdiv[1ULL];
    if (sdiv[0ULL] != 0ULL || sdn == 0ULL) {
      return 0ULL;
    }
    bn_divmod((u64)(sdiv + 2ULL), sdn, (u64)(d_slot + 2ULL), dn, (u64)tmp1, (u64)(tmp + 3ULL * ts));
    if (bn_trim((u64)(tmp + 3ULL * ts), dn) != 0ULL) {
      return 0ULL;
    }
    u64 ndn = bn_trim((u64)tmp1, sdn);
    if (ndn == 0ULL) {
      return 0ULL;
    }
    facts[dbase] = 2ULL;
    u64 *odiv = facts + dbase + 1ULL;
    odiv[0ULL] = 0ULL;
    odiv[1ULL] = ndn;
    bn_copy((u64)(odiv + 2ULL), (u64)tmp1, ndn);
    oc[0ULL] = (cq == 0ULL) ? 0ULL : cneg;
    oc[1ULL] = cq;
    bn_copy((u64)(oc + 2ULL), (u64)tmp0, cq);
  }
  meta[1ULL] = n_facts + 1ULL;
  return 1ULL;
}

u64 lia_dvdcomb_bn(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *acc, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 max_limbs = meta[5ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 cap = meta[8ULL];
  u64 astr = meta[9ULL];
  if (n_facts >= max_facts) {
    return 0ULL;
  }
  u64 ts = cap + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  u64 *d_slot = tmp + 2ULL * ts;
  u64 *w_slot = tmp + 3ULL * ts;
  u64 *q_slot = tmp + 4ULL * ts;
  if (sbn_read(cert, cwords, meta, d_slot, max_limbs) == 0ULL) {
    return 0ULL;
  }
  u64 dn = d_slot[1ULL];
  u64 off = meta[10ULL];
  if (d_slot[0ULL] != 0ULL || dn == 0ULL || off + 2ULL > cwords) {
    return 0ULL;
  }
  u64 rflag = cert[off];
  u64 k = cert[off + 1ULL];
  meta[10ULL] = off + 2ULL;
  if (k == 0ULL || k > 0x0fffffffULL) {
    return 0ULL;
  }
  u64 nslots = n_vars + 1ULL;
  u64 s0 = 0ULL;
  while (s0 < nslots) {
    acc[s0 * astr] = 0ULL;
    acc[s0 * astr + cap + 1ULL] = 0ULL;
    s0 = s0 + 1ULL;
  }
  u64 j = 0ULL;
  while (j < k) {
    u64 cur_off = meta[10ULL];
    if (cur_off >= cwords) {
      return 0ULL;
    }
    u64 id = cert[cur_off];
    meta[10ULL] = cur_off + 1ULL;
    if (id >= n_facts) {
      return 0ULL;
    }
    if (sbn_read(cert, cwords, meta, w_slot, max_limbs) == 0ULL) {
      return 0ULL;
    }
    if (sbn_read(cert, cwords, meta, q_slot, max_limbs) == 0ULL) {
      return 0ULL;
    }
    u64 fbase = id * fs;
    u64 fkind = facts[fbase];
    if (fkind == 2ULL) {
      u64 *fd = facts + fbase + 1ULL;
      if (fd[0ULL] != 0ULL || fd[1ULL] == 0ULL || q_slot[0ULL] != 0ULL) {
        return 0ULL;
      }
      u64 ln = bn_mul((u64)(w_slot + 2ULL), w_slot[1ULL], (u64)(fd + 2ULL), fd[1ULL], (u64)tmp0);
      u64 rn = bn_mul((u64)(q_slot + 2ULL), q_slot[1ULL], (u64)(d_slot + 2ULL), dn, (u64)tmp1);
      if (bn_cmp((u64)tmp0, ln, (u64)tmp1, rn) != 0) {
        return 0ULL;
      }
    } else if (fkind != 1ULL) {
      return 0ULL;
    }
    u64 s = 0ULL;
    while (s < nslots) {
      u64 *aslot = facts + fbase + 1ULL + (1ULL + s) * ss;
      if (sbn_mul_acc(acc + s * astr, w_slot, aslot, tmp0, tmp1, cap) == 0ULL) {
        return 0ULL;
      }
      s = s + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 dst = n_facts * fs;
  facts[dst] = 2ULL;
  u64 *odiv = facts + dst + 1ULL;
  odiv[0ULL] = 0ULL;
  odiv[1ULL] = dn;
  bn_copy((u64)(odiv + 2ULL), (u64)(d_slot + 2ULL), dn);
  u64 s = 0ULL;
  while (s < nslots) {
    u64 *oslot = facts + dst + 1ULL + (1ULL + s) * ss;
    u64 ok = 0ULL;
    if (rflag != 0ULL) {
      ok = sbn_finish_mod(acc + s * astr, d_slot, oslot, tmp0, tmp1, cap);
    } else {
      ok = sbn_finish(acc + s * astr, oslot, tmp0, cap, max_limbs);
    }
    if (ok == 0ULL) {
      return 0ULL;
    }
    s = s + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  return 1ULL;
}

u64 lia_dvdtight_bn(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *acc, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 max_limbs = meta[5ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 cap = meta[8ULL];
  u64 off = meta[10ULL];
  if (n_facts >= max_facts || off + 2ULL > cwords) {
    return 0ULL;
  }
  u64 id_dvd = cert[off];
  u64 id_le = cert[off + 1ULL];
  meta[10ULL] = off + 2ULL;
  if (id_dvd >= n_facts || id_le >= n_facts) {
    return 0ULL;
  }
  u64 ts = cap + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  u64 *t_slot = tmp + 2ULL * ts;
  u64 *g_slot = tmp + 3ULL * ts;
  u64 *rem_slot = tmp + 4ULL * ts;
  u64 *one_slot = tmp + 5ULL * ts;
  if (sbn_read(cert, cwords, meta, t_slot, max_limbs) == 0ULL) {
    return 0ULL;
  }
  if (sbn_read(cert, cwords, meta, g_slot, max_limbs) == 0ULL) {
    return 0ULL;
  }
  u64 gn = g_slot[1ULL];
  if (g_slot[0ULL] != 0ULL || gn == 0ULL) {
    return 0ULL;
  }
  u64 b_dvd = id_dvd * fs;
  u64 b_le = id_le * fs;
  if (facts[b_dvd] != 2ULL || facts[b_le] != 0ULL) {
    return 0ULL;
  }
  u64 *d_slot = facts + b_dvd + 1ULL;
  if (d_slot[0ULL] != 0ULL || d_slot[1ULL] == 0ULL) {
    return 0ULL;
  }
  bn_divmod((u64)(d_slot + 2ULL), d_slot[1ULL], (u64)(g_slot + 2ULL), gn, (u64)tmp0, (u64)tmp1);
  if (bn_trim((u64)tmp1, gn) != 0ULL) {
    return 0ULL;
  }
  if (t_slot[1ULL] > 0ULL) {
    t_slot[0ULL] = t_slot[0ULL] ^ 1ULL;
  }
  one_slot[0ULL] = 0ULL;
  one_slot[1ULL] = 1ULL;
  one_slot[2ULL] = 1ULL;
  u64 v = 0ULL;
  while (v < n_vars) {
    acc[0ULL] = 0ULL;
    acc[cap + 1ULL] = 0ULL;
    u64 *a2 = facts + b_le + 1ULL + (2ULL + v) * ss;
    u64 *a1 = facts + b_dvd + 1ULL + (2ULL + v) * ss;
    if (sbn_mul_acc(acc, one_slot, a2, tmp0, tmp1, cap) == 0ULL) {
      return 0ULL;
    }
    if (sbn_mul_acc(acc, t_slot, a1, tmp0, tmp1, cap) == 0ULL) {
      return 0ULL;
    }
    if (sbn_finish_mod(acc, g_slot, rem_slot, tmp0, tmp1, cap) == 0ULL) {
      return 0ULL;
    }
    if (rem_slot[1ULL] != 0ULL) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  acc[0ULL] = 0ULL;
  acc[cap + 1ULL] = 0ULL;
  u64 *c2 = facts + b_le + 1ULL + ss;
  u64 *c1 = facts + b_dvd + 1ULL + ss;
  if (sbn_mul_acc(acc, one_slot, c2, tmp0, tmp1, cap) == 0ULL) {
    return 0ULL;
  }
  if (sbn_mul_acc(acc, t_slot, c1, tmp0, tmp1, cap) == 0ULL) {
    return 0ULL;
  }
  if (sbn_finish_mod(acc, g_slot, rem_slot, tmp0, tmp1, cap) == 0ULL) {
    return 0ULL;
  }
  u64 dst = n_facts * fs;
  facts[dst] = 0ULL;
  facts[dst + 1ULL] = 0ULL;
  facts[dst + 2ULL] = 0ULL;
  u64 *oc = facts + dst + 1ULL + ss;
  if (rem_slot[1ULL] == 0ULL) {
    oc[0ULL] = c2[0ULL];
    oc[1ULL] = c2[1ULL];
    bn_copy((u64)(oc + 2ULL), (u64)(c2 + 2ULL), c2[1ULL]);
  } else {
    u64 dlen = bn_sub((u64)(g_slot + 2ULL), gn, (u64)(rem_slot + 2ULL), rem_slot[1ULL], (u64)tmp1);
    rem_slot[0ULL] = 0ULL;
    rem_slot[1ULL] = dlen;
    bn_copy((u64)(rem_slot + 2ULL), (u64)tmp1, dlen);
    if (sbn_add_signed(c2, rem_slot, oc, tmp0, max_limbs) == 0ULL) {
      return 0ULL;
    }
  }
  u64 v2 = 0ULL;
  while (v2 < n_vars) {
    u64 *src_v = facts + b_le + 1ULL + (2ULL + v2) * ss;
    u64 *dst_v = facts + dst + 1ULL + (2ULL + v2) * ss;
    dst_v[0ULL] = src_v[0ULL];
    dst_v[1ULL] = src_v[1ULL];
    bn_copy((u64)(dst_v + 2ULL), (u64)(src_v + 2ULL), src_v[1ULL]);
    v2 = v2 + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  return 1ULL;
}

u64 lia_branch_bn(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *bstack, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 max_facts = meta[2ULL];
  u64 sp = meta[3ULL];
  u64 max_depth = meta[4ULL];
  u64 max_limbs = meta[5ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 cap = meta[8ULL];
  if (n_facts >= max_facts || sp >= max_depth) {
    return 0ULL;
  }
  u64 ts = cap + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  u64 *one_slot = tmp + 2ULL * ts;
  u64 *tmp3 = tmp + 3ULL * ts;
  u64 dst = n_facts * fs;
  facts[dst] = 0ULL;
  facts[dst + 1ULL] = 0ULL;
  facts[dst + 2ULL] = 0ULL;
  u64 *c_slot = facts + dst + 1ULL + ss;
  if (sbn_read(cert, cwords, meta, c_slot, max_limbs) == 0ULL) {
    return 0ULL;
  }
  u64 off = meta[10ULL];
  if (off >= cwords) {
    return 0ULL;
  }
  u64 k = cert[off];
  meta[10ULL] = off + 1ULL;
  if (k > 0x0fffffffULL) {
    return 0ULL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 *vs = facts + dst + 1ULL + (2ULL + v) * ss;
    vs[0ULL] = 0ULL;
    vs[1ULL] = 0ULL;
    v = v + 1ULL;
  }
  u64 j = 0ULL;
  while (j < k) {
    u64 cur_off = meta[10ULL];
    if (cur_off >= cwords) {
      return 0ULL;
    }
    u64 vr = cert[cur_off];
    meta[10ULL] = cur_off + 1ULL;
    if (vr >= n_vars) {
      return 0ULL;
    }
    if (sbn_read(cert, cwords, meta, tmp1, max_limbs) == 0ULL) {
      return 0ULL;
    }
    u64 *vs = facts + dst + 1ULL + (2ULL + vr) * ss;
    if (sbn_add_signed(vs, tmp1, tmp3, tmp0, max_limbs) == 0ULL) {
      return 0ULL;
    }
    vs[0ULL] = tmp3[0ULL];
    vs[1ULL] = tmp3[1ULL];
    bn_copy((u64)(vs + 2ULL), (u64)(tmp3 + 2ULL), tmp3[1ULL]);
    j = j + 1ULL;
  }
  u64 bstride = fs + 1ULL;
  u64 bbase = sp * bstride;
  bstack[bbase] = n_facts;
  bstack[bbase + 1ULL] = 0ULL;
  bstack[bbase + 2ULL] = 0ULL;
  bstack[bbase + 3ULL] = 0ULL;
  u64 *rc = bstack + bbase + 2ULL + ss;
  tmp1[0ULL] = (c_slot[1ULL] == 0ULL) ? 0ULL : (c_slot[0ULL] ^ 1ULL);
  tmp1[1ULL] = c_slot[1ULL];
  bn_copy((u64)(tmp1 + 2ULL), (u64)(c_slot + 2ULL), c_slot[1ULL]);
  one_slot[0ULL] = 0ULL;
  one_slot[1ULL] = 1ULL;
  one_slot[2ULL] = 1ULL;
  if (sbn_add_signed(tmp1, one_slot, rc, tmp0, max_limbs) == 0ULL) {
    return 0ULL;
  }
  u64 v2 = 0ULL;
  while (v2 < n_vars) {
    u64 *lv = facts + dst + 1ULL + (2ULL + v2) * ss;
    u64 *rv = bstack + bbase + 2ULL + (2ULL + v2) * ss;
    rv[0ULL] = (lv[1ULL] == 0ULL) ? 0ULL : (lv[0ULL] ^ 1ULL);
    rv[1ULL] = lv[1ULL];
    bn_copy((u64)(rv + 2ULL), (u64)(lv + 2ULL), lv[1ULL]);
    v2 = v2 + 1ULL;
  }
  meta[1ULL] = n_facts + 1ULL;
  meta[3ULL] = sp + 1ULL;
  return 1ULL;
}

u64 lia_unsat_bn(u64 *cert, u64 cwords, u64 *meta, u64 *facts, u64 *bstack, u64 *tmp) {
  u64 n_vars = meta[0ULL];
  u64 n_facts = meta[1ULL];
  u64 sp = meta[3ULL];
  u64 ss = meta[6ULL];
  u64 fs = meta[7ULL];
  u64 cap = meta[8ULL];
  u64 off = meta[10ULL];
  if (off >= cwords) {
    return 0ULL;
  }
  u64 id = cert[off];
  meta[10ULL] = off + 1ULL;
  if (id >= n_facts) {
    return 0ULL;
  }
  u64 base = id * fs;
  u64 kind = facts[base];
  u64 *d_slot = facts + base + 1ULL;
  u64 *c_slot = facts + base + 1ULL + ss;
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 *vs = facts + base + 1ULL + (2ULL + v) * ss;
    if (vs[1ULL] != 0ULL) {
      return 0ULL;
    }
    v = v + 1ULL;
  }
  u64 ts = cap + 2ULL;
  u64 *tmp0 = tmp;
  u64 *tmp1 = tmp + ts;
  if (kind == 0ULL) {
    if (c_slot[0ULL] != 0ULL || c_slot[1ULL] == 0ULL) {
      return 0ULL;
    }
  } else if (kind == 1ULL) {
    if (c_slot[1ULL] == 0ULL) {
      return 0ULL;
    }
  } else if (kind == 2ULL) {
    if (d_slot[0ULL] != 0ULL || d_slot[1ULL] == 0ULL || c_slot[1ULL] == 0ULL) {
      return 0ULL;
    }
    bn_divmod((u64)(c_slot + 2ULL), c_slot[1ULL], (u64)(d_slot + 2ULL), d_slot[1ULL],
      (u64)tmp0, (u64)tmp1);
    if (bn_trim((u64)tmp1, d_slot[1ULL]) == 0ULL) {
      return 0ULL;
    }
  } else {
    return 0ULL;
  }
  if (sp == 0ULL) {
    return 2ULL;
  }
  u64 nsp = sp - 1ULL;
  u64 bstride = fs + 1ULL;
  u64 bbase = nsp * bstride;
  u64 saved_n = bstack[bbase];
  u64 dst = saved_n * fs;
  bn_copy((u64)(facts + dst), (u64)(bstack + bbase + 1ULL), fs);
  meta[1ULL] = saved_n + 1ULL;
  meta[3ULL] = nsp;
  return 1ULL;
}

u64 lia_check_bn(u64 *prob, u64 pwords, u64 *cert, u64 cwords, u64 *work, u64 wwords) {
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
  u64 param = cert[3ULL];
  u64 max_limbs = param & 0xffffffffULL;
  u64 max_depth = param >> 32ULL;
  if (max_limbs == 0ULL || max_limbs > 64ULL) {
    return 0ULL;
  }
  if (n_vars > 4096ULL || n_hyps > 4096ULL || max_facts > 4096ULL || max_depth > 256ULL) {
    return 0ULL;
  }
  if (max_facts < n_hyps || max_facts == 0ULL || max_depth == 0ULL) {
    return 0ULL;
  }
  u64 ss = max_limbs + 2ULL;
  u64 fs = 1ULL + (n_vars + 2ULL) * ss;
  u64 cap = 2ULL * max_limbs + 2ULL;
  u64 astr = 2ULL * (cap + 1ULL);
  u64 facts_words = max_facts * fs;
  u64 bstack_words = max_depth * (fs + 1ULL);
  u64 acc_words = (n_vars + 1ULL) * astr;
  u64 tmp_words = 6ULL * (cap + 2ULL);
  if (16ULL + facts_words + bstack_words + acc_words + tmp_words > wwords) {
    return 0ULL;
  }
  u64 *meta = work;
  u64 *facts = work + 16ULL;
  u64 *bstack = facts + facts_words;
  u64 *acc = bstack + bstack_words;
  u64 *tmp = acc + acc_words;
  meta[0ULL] = n_vars;
  meta[1ULL] = n_hyps;
  meta[2ULL] = max_facts;
  meta[3ULL] = 0ULL;
  meta[4ULL] = max_depth;
  meta[5ULL] = max_limbs;
  meta[6ULL] = ss;
  meta[7ULL] = fs;
  meta[8ULL] = cap;
  meta[9ULL] = astr;
  meta[10ULL] = 4ULL;
  meta[11ULL] = 0ULL;
  if (lia_load_prob_bn(prob, pwords, meta, facts, tmp) == 0ULL) {
    return 0ULL;
  }
  while (meta[10ULL] < cwords) {
    u64 off = meta[10ULL];
    u64 op = cert[off];
    meta[10ULL] = off + 1ULL;
    u64 st = 0ULL;
    if (op == 1ULL) {
      st = lia_farkas_bn(cert, cwords, meta, facts, acc, tmp);
    } else if (op == 2ULL) {
      st = lia_ceildiv_bn(cert, cwords, meta, facts, tmp);
    } else if (op == 3ULL) {
      st = lia_dvdcomb_bn(cert, cwords, meta, facts, acc, tmp);
    } else if (op == 4ULL) {
      st = lia_dvdtight_bn(cert, cwords, meta, facts, acc, tmp);
    } else if (op == 5ULL) {
      st = lia_branch_bn(cert, cwords, meta, facts, bstack, tmp);
    } else if (op == 6ULL) {
      st = lia_unsat_bn(cert, cwords, meta, facts, bstack, tmp);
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

u64 lia_check_bytes(u64 *prob, u64 plen, u64 *cert, u64 clen, u64 *work, u64 wlen) {
  if ((plen & 7ULL) != 0ULL || (clen & 7ULL) != 0ULL) {
    return 0ULL;
  }
  u64 pwords = plen >> 3ULL;
  u64 cwords = clen >> 3ULL;
  u64 wwords = wlen >> 3ULL;
  if (cwords < 4ULL) {
    return 0ULL;
  }
  if (cert[0ULL] != 0x4341494cULL) {
    return 0ULL;
  }
  u64 mode = cert[1ULL];
  if (mode == 0ULL) {
    return lia_check_fast(prob, pwords, cert, cwords, work, wwords);
  }
  if (mode == 1ULL) {
    return lia_check_bn(prob, pwords, cert, cwords, work, wwords);
  }
  return 0ULL;
}
"

theorem liaBn_fns_wf : ∀ f ∈ liaBn_fns, f.Wf := by
  intro f hf
  simp only [liaBn_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact sbn_read_wf
  · exact sbn_from_i64_wf
  · exact sbn_add_signed_wf
  · exact sbn_mul_acc_wf
  · exact sbn_finish_wf
  · exact sbn_finish_mod_wf
  · exact lia_load_prob_bn_wf
  · exact lia_farkas_bn_wf
  · exact lia_ceildiv_bn_wf
  · exact lia_dvdcomb_bn_wf
  · exact lia_dvdtight_bn_wf
  · exact lia_branch_bn_wf
  · exact lia_unsat_bn_wf
  · exact lia_check_bn_wf
  · exact lia_check_bytes_wf

end LeanQbe.T.Examples.GrindCheckers.Cutsat
