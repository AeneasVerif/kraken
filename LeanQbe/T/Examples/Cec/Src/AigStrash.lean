/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.Src.Header
import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.Header

/-!
# CEC v2 Structural Hashing & Forward AIG Rebuilder (`Cec/Src/AigStrash.lean`)

Implements `cec_strash_fns` (`4` C0 functions, `0` `just_ref`):
- `cec_mk_and(cx, lhs, rhs)`: constant/idempotent/complementary folding, commutative `l <= r`
  canonicalization, `bv_hash_pair` hashing, bounded linear-probing table over power-of-2 `ht_cap`.
- `cec_aig_xor`, `cec_aig_or`: miter combinators.
- `cec_strash_step(cx, stop_node)`: forward non-speculative `STRASH` range execution.

Strictly data-pure (`0` proof/spec/lemma/ISA/LRAT/ARiSCA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src

@[expose] public section

cec_c0! cec_strash "
#include \"cec_internal.h\"

extern u32 cec_subst_lit(const u32 *subst, u32 l);
extern u32 bv_hash_pair(u32 lhs, u32 rhs);

u32 cec_mk_and(CecCtx *cx, u32 lhs, u32 rhs) {
  if ((lhs >> 1) >= cx->new_len || (rhs >> 1) >= cx->new_len) { return CEC_NONE; }
  if (lhs == 0u || rhs == 0u) { return 0u; }
  if (lhs == 1u) { return rhs; }
  if (rhs == 1u) { return lhs; }
  if (lhs == rhs) { return lhs; }
  if (lhs == (rhs ^ 1u)) { return 0u; }
  u32 l = lhs;
  u32 r = rhs;
  if (lhs > rhs) {
    l = rhs;
    r = lhs;
  }
  u64 key = ((u64)l) | (((u64)r) << 32);
  u32 *ht = (u32 *)cx->ht;
  u64 *aig = (u64 *)cx->new_aig;
  u32 cap = cx->ht_cap;
  u32 mask = cap - 1u;
  u32 slot = bv_hash_pair(l, r) & mask;
  u32 probe = 0u;
  while (probe < cap) {
    u32 idx = ht[slot];
    if (idx == CEC_NONE) {
      if (cx->new_len >= cx->new_cap) { return CEC_NONE; }
      u32 nid = cx->new_len;
      aig[nid] = key;
      cx->new_len = nid + 1u;
      ht[slot] = nid;
      return nid * 2u;
    }
    if (idx > cx->n_pi && idx < cx->new_len && aig[idx] == key) {
      return idx * 2u;
    }
    slot = (slot + 1u) & mask;
    probe = probe + 1u;
  }
  return CEC_NONE;
}

u32 cec_aig_xor(CecCtx *cx, u32 a, u32 b) {
  u32 nab = cec_mk_and(cx, a, b);
  if (nab == CEC_NONE) { return CEC_NONE; }
  u32 naNb = cec_mk_and(cx, a ^ 1u, b ^ 1u);
  if (naNb == CEC_NONE) { return CEC_NONE; }
  return cec_mk_and(cx, nab ^ 1u, naNb ^ 1u);
}

u32 cec_aig_or(CecCtx *cx, u32 a, u32 b) {
  u32 nand = cec_mk_and(cx, a ^ 1u, b ^ 1u);
  if (nand == CEC_NONE) { return CEC_NONE; }
  return nand ^ 1u;
}

bool cec_strash_step(CecCtx *cx, u32 stop_node) {
  if (stop_node < cx->cur || stop_node > cx->orig_len) { return false; }
  u64 *orig = (u64 *)cx->orig_aig;
  u32 *sub = (u32 *)cx->subst;
  while (cx->cur < stop_node) {
    u32 g = cx->cur;
    u64 gate = orig[g];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    u32 s0 = cec_subst_lit(sub, l0);
    u32 s1 = cec_subst_lit(sub, l1);
    u32 out = cec_mk_and(cx, s0, s1);
    if (out == CEC_NONE) { return false; }
    sub[g] = out;
    cx->cur = g + 1u;
  }
  return true;
}
"

theorem cec_mk_and_wf : Func.Wf cec_mk_and_body := by cec_wf_reify
theorem cec_aig_xor_wf : Func.Wf cec_aig_xor_body := by cec_wf_reify
theorem cec_aig_or_wf : Func.Wf cec_aig_or_body := by cec_wf_reify
theorem cec_strash_step_wf : Func.Wf cec_strash_step_body := by cec_wf_reify

end

end LeanQbe.T.Examples.Cec.Src.AigStrash
