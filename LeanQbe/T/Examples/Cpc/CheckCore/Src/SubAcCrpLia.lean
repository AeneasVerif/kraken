/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubFns
import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesHeader
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared `AC01`, `CRP1`, `LIA1` Cutsat, `subArt`, & Unified `SubDispatch` / `ReplayExt`
  (`Cpc.CheckCore.Src.SubAcCrpLia`)

Pure zero-exit, acyclic Extended C0 (`<= 6` arguments per function, `0` recursion) implementation
of the remaining sub-checker dispatchers and unified rule router over `CpcState` and combined
`PROB ‖ CERT.NODEX`:

1. `cpc_check_sub_ac` (`0x0081`, `flags = 0`) -> `ac_check_bytes` (`GrindCheckers.AC`, Mode 0).
2. `cpc_check_sub_crp` (`0x0086`, `flags = 0` `Bv64` -> `crp_bv64_check`; `flags = 1` `Int`/`Real`
   -> `crp_int_check` under `CPC_MODE_ALLOW_SUB_EXT`).
3. `cpc_check_sub_lia_cutsat` (`0x0087`, `flags = 1` -> `lia_check_bytes` under
   `CPC_MODE_ALLOW_SUB_EXT`, reusing `cpc_lin_accum_expr`).
4. `cpc_check_sub_art` (`0x0088`, `flags = 0` -> `SubArt.lean` 47-op `BVP1(32)` bitblast + LRAT,
   strictly dispatched by `StepOp.subArt` without `"BVP1"` magic-byte sniffing).
5. `cpc_check_sub_dispatch` (`0x0081..0x0088`) and `cpc_dispatch_rule` (`0x0040..0x0054`,
   `0x0081..0x0088`, `0x00C0..0x00C2`, `0x00D0..0x00D8`), plus `cpc_replay_one_step_ext` /
   `cpc_replay_loop_ext` supporting `flags == 1` sub-checker modes and closed verified modules
   `cpcCheckPhase1CoreMod` and `cpcCheckExtMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt

public section

run_cmd elabProjectC0 (postlude := true) `cpc_sub_ac_crp_lia "
#include \"cpc_rules_internal.h\"

extern u32 cpc_rd_u32(u64 base, u64 word_idx);
extern u64 cpc_rd_u64(u64 base, u64 qword_idx);
extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_node_spack(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern void cpc_clear_facts(u64 fact_base, u32 lo, u32 hi);
extern u64 cpc_valid_step_opc(u32 opc);
extern u64 cpc_is_implies_node(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 lhs, u32 rhs);
extern u64 cpc_check_step_prems(u64 step_base, u64 pos, u32 n_prem, u32 step_idx, u64 fact_base);
extern u64 cpc_validate_dag(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                            u64 work_ptr, u64 work_len);
extern u64 cpc_validate_dag_sundance(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                                     u64 work_ptr, u64 work_len);
extern u64 cpc_is_false_node(u64 in0_ptr, u64 cert_ptr, u32 tid);

extern u64 cpc_node_pool_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u32 cpc_unwrap_not(u64 in0_ptr, u64 cert_ptr, u32 tid);
extern u64 cpc_bin_children(u64 in0_ptr, u64 cert_ptr, u32 tid, u32 want_op);
extern u64 cpc_check_tseitin(u64 work_ptr, u64 step_base, u64 pos);
extern u64 cpc_check_dt_quant(u64 work_ptr, u64 step_base, u64 pos);
extern u64 cpc_check_array(u64 work_ptr, u64 step_base, u64 pos);

extern u64 cpc_aux_rd32(u64 base, u64 byte_off);
extern u64 cpc_aux_rd64(u64 base, u64 byte_off);
extern u64 cpc_cert_aux_off(u64 cert_ptr);
extern u64 cpc_node_lit_base(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u32 cpc_node_lit_bound(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_lin_read_const(u64 in0_ptr, u64 cert_ptr, u32 tid, u64 arith_sort);
extern u64 cpc_lin_accum_expr(u64 work_ptr, u32 root_tid, i64 scale,
                              u64 vmap_ptr, u64 nv_and_sort, u64 scratch_ptr);
extern u64 cpc_validate_vmap(u64 work_ptr, u64 vmap_ptr, u64 n_vars, u64 start_idx,
                             u64 arith_sort);
extern u64 cpc_check_sub_cc(u64 work_ptr, u64 step_ptr);
extern u64 cpc_check_sub_lfk(u64 work_ptr, u64 step_ptr, u64 mode_flags);
extern u64 cpc_check_sub_art(u64 work_ptr, u64 step_ptr);
extern u64 cpc_check_sub_lia_bb(u64 work_ptr, u64 step_ptr);
extern u64 cpc_check_sub_bvp(u64 work_ptr, u64 step_ptr);
extern u64 cpc_check_sub_lrat(u64 work_ptr, u64 step_ptr);

extern u64 ac_check_bytes(u64 prob, u64 plen, u64 cert, u64 clen, u64 work, u64 wlen);
extern u64 lia_check_bytes(u64 prob, u64 plen, u64 cert, u64 clen, u64 work, u64 wlen);
extern u64 crp_bv64_check(u64 *prob, u64 prob_len, u64 *cert, u64 cert_len,
                          u64 *work, u64 work_len);
extern u64 crp_int_check(u64 *prob, u64 prob_len, u64 *cert, u64 cert_len,
                         u64 *work, u64 work_len);

/* Checks whether ac_op + ac_flags (without LawfulIdentity bit 4) are valid on sort_sp. */
u64 cpc_ac_op_sort_ok(u32 ac_op, u64 ac_flags, u64 sort_sp, u64 mode_flags) {
  if ((ac_flags & ~3ULL) != 0ULL) {
    return 0ULL;
  }
  if (ac_op == CPC_OP_AND || ac_op == CPC_OP_OR) {
    return (sort_sp == CPC_SPACK_BOOL) ? 1ULL : 0ULL;
  }
  if (ac_op == CPC_OP_XOR) {
    if ((ac_flags & 2ULL) != 0ULL) { return 0ULL; }
    return (sort_sp == CPC_SPACK_BOOL) ? 1ULL : 0ULL;
  }
  if (ac_op == CPC_OP_INT_ADD || ac_op == CPC_OP_INT_MUL) {
    if ((ac_flags & 2ULL) != 0ULL) { return 0ULL; }
    return (sort_sp == CPC_SPACK_INT) ? 1ULL : 0ULL;
  }
  if (ac_op == CPC_OP_REAL_ADD || ac_op == CPC_OP_REAL_MUL) {
    if ((mode_flags & CPC_MODE_ALLOW_REAL) == 0ULL || (ac_flags & 2ULL) != 0ULL) {
      return 0ULL;
    }
    return (sort_sp == CPC_SPACK_REAL) ? 1ULL : 0ULL;
  }
  if (ac_op == CPC_OP_BV_AND || ac_op == CPC_OP_BV_OR) {
    return ((sort_sp >> 32ULL) == CPC_SPACK_BV_TAG) ? 1ULL : 0ULL;
  }
  if (ac_op == CPC_OP_BV_XOR || ac_op == CPC_OP_BV_ADD || ac_op == CPC_OP_BV_MUL) {
    if ((ac_flags & 2ULL) != 0ULL) { return 0ULL; }
    return ((sort_sp >> 32ULL) == CPC_SPACK_BV_TAG) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

/* Backwards RPN-to-DAG matcher for AC01 (rpos decreases by 1 on every iteration). */
u64 cpc_ac_match_rpn(u64 work_ptr, u64 rpn_ptr, u64 n_toks,
                     u64 vmap_ptr, u64 nv_and_op, u32 target_tid) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 n_vars = nv_and_op & 0xFFFFFFFFULL;
  u32 ac_op = (u32)(nv_and_op >> 32ULL);
  if (n_toks == 0ULL) {
    return 0ULL;
  }
  u64 rem = st->work_len - st->scratch_off;
  u64 cap = rem >> 2ULL;
  if (cap < 4ULL) {
    return 0ULL;
  }
  u32 *stk = (u32 *)(work_ptr + st->scratch_off);
  stk[0] = target_tid;
  u64 sp = 1ULL;
  u64 rpos = n_toks;
  while (sp > 0ULL && rpos > 0ULL) {
    rpos = rpos - 1ULL;
    sp = sp - 1ULL;
    u32 tid = stk[sp];
    u64 tok = cpc_aux_rd32(rpn_ptr, rpos << 2ULL);
    if (tok < 0x80000000ULL) {
      if (tok >= n_vars) {
        return 0ULL;
      }
      if (cpc_aux_rd32(vmap_ptr, (1ULL + tok) << 2ULL) != (u64)tid) {
        return 0ULL;
      }
    } else if (tok == 0x80000000ULL) {
      u64 ab = cpc_bin_children(in0_ptr, cert_ptr, tid, ac_op);
      if (ab == CPC_BAD_NAT || sp + 2ULL > cap) {
        return 0ULL;
      }
      stk[sp] = (u32)ab;
      stk[sp + 1ULL] = (u32)(ab >> 32ULL);
      sp = sp + 2ULL;
    } else {
      return 0ULL;
    }
  }
  return (sp == 0ULL && rpos == 0ULL) ? 1ULL : 0ULL;
}

u64 cpc_check_sub_ac(u64 work_ptr, u64 step_ptr, u64 mode_flags) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc != CPC_STEP_SUB_AC || flags != 0u || na != 4u) {
    return 0ULL;
  }
  const CpcNodeRec *cnr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, concl);
  if (cnr->op_ar != (CPC_OP_EQ | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  u32 lhs_tid = cnr->a0;
  u32 rhs_tid = cnr->a1;
  u64 sort_sp = cpc_node_spack(in0_ptr, cert_ptr, lhs_tid);
  u64 aidx = 4ULL + (u64)np;
  u64 ap_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 ap_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 map_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 n_vars = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  if ((ap_off & 3ULL) != 0ULL || ap_off > aux_bytes || ap_len > aux_bytes - ap_off) {
    return 0ULL;
  }
  if ((ap_len & 3ULL) != 0ULL || ap_len < 24ULL) {
    return 0ULL;
  }
  if (n_vars == 0ULL || n_vars > CPC_MAX_SUB_COUNT) {
    return 0ULL;
  }
  if (map_off > aux_bytes || ((1ULL + n_vars) << 2ULL) > aux_bytes - map_off) {
    return 0ULL;
  }
  u64 ap_ptr = aux_base + ap_off;
  u64 vmap_ptr = aux_base + map_off;
  if (cpc_aux_rd32(ap_ptr, 0ULL) != (u64)CPC_AC01_MAGIC ||
      cpc_aux_rd32(ap_ptr, 4ULL) != 0ULL ||
      cpc_aux_rd32(ap_ptr, 12ULL) != 0ULL) {
    return 0ULL;
  }
  u64 ac_flags = cpc_aux_rd32(ap_ptr, 8ULL);
  u32 ac_op = (u32)cpc_aux_rd32(vmap_ptr, 0ULL);
  if (cpc_ac_op_sort_ok(ac_op, ac_flags, sort_sp, mode_flags) == 0ULL) {
    return 0ULL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 vtid = cpc_aux_rd32(vmap_ptr, (1ULL + v) << 2ULL);
    if (vtid >= (u64)st->total_nodes) { return 0ULL; }
    if (cpc_node_spack(in0_ptr, cert_ptr, (u32)vtid) != sort_sp) { return 0ULL; }
    v = v + 1ULL;
  }
  u64 n_toks0 = cpc_aux_rd32(ap_ptr, 16ULL);
  if (n_toks0 > CPC_MAX_SUB_COUNT || ((6ULL + n_toks0) << 2ULL) > ap_len) {
    return 0ULL;
  }
  u64 off1 = (5ULL + n_toks0) << 2ULL;
  u64 n_toks1 = cpc_aux_rd32(ap_ptr, off1);
  if (n_toks1 > CPC_MAX_SUB_COUNT || ((6ULL + n_toks0 + n_toks1) << 2ULL) != ap_len) {
    return 0ULL;
  }
  u64 nv_op = n_vars | ((u64)ac_op << 32ULL);
  if (cpc_ac_match_rpn(work_ptr, ap_ptr + 20ULL, n_toks0, vmap_ptr, nv_op, lhs_tid) == 0ULL) {
    return 0ULL;
  }
  if (cpc_ac_match_rpn(work_ptr, ap_ptr + off1 + 4ULL, n_toks1, vmap_ptr, nv_op, rhs_tid) == 0ULL) {
    return 0ULL;
  }
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 4ULL) << 4ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  u64 ar = ac_check_bytes(ap_ptr, ap_len, 0ULL, 0ULL, work_ptr + st->scratch_off, sub_wlen);
  return (ar == 1ULL) ? 1ULL : 0ULL;
}

/* Matches a CRP1 PUSH_INT64 56-bit signed immediate `arg` against DAG literal `tid`. */
u64 cpc_crp_const_matches(u64 in0_ptr, u64 cert_ptr, u32 tid, u64 arg, u64 prof) {
  i64 sval = (arg < 36028797018963968ULL)
    ? (i64)arg
    : -((i64)(72057594037927936ULL - arg));
  if (prof == 0ULL) {
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
    if (nr->op_ar != (CPC_OP_BV_LIT | (CPC_AR_LITERAL << 16u)) || nr->a1 != 1u) {
      return 0ULL;
    }
    if (nr->a0 >= cpc_node_lit_bound(in0_ptr, cert_ptr, tid)) {
      return 0ULL;
    }
    u64 limb = cpc_rd_u64(cpc_node_lit_base(in0_ptr, cert_ptr, tid), (u64)nr->a0);
    return (limb == (u64)sval) ? 1ULL : 0ULL;
  }
  u64 arith_sort = (prof == 2ULL) ? 1ULL : 0ULL;
  u64 cenc = cpc_lin_read_const(in0_ptr, cert_ptr, tid, arith_sort);
  if ((cenc & 1ULL) == 0ULL) {
    return 0ULL;
  }
  i64 cv = (i64)(cenc >> 1ULL) - 0x10000000000000LL;
  return (cv == sval) ? 1ULL : 0ULL;
}

/* Backwards RPN-to-DAG matcher for CRP1 (prof: 0 = Bv64, 1 = Int, 2 = Real).
   - If `(target_pair >> 32) == CPC_NONE_ID`: matches 1 RPN expression against `(u32)target_pair`.
   - Otherwise: checks trailing `SUB` (`w == 3ULL`) and matches `sub(t1, t2)` against
     `t1 = (u32)target_pair, t2 = (u32)(target_pair >> 32)` without requiring a DAG `sub` node! */
u64 cpc_crp_match_rpn(u64 work_ptr, u64 rpn_ptr, u64 n_insts,
                      u64 vmap_ptr, u64 nv_and_prof, u64 target_pair) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 n_vars = nv_and_prof & 0xFFFFFFFFULL;
  u64 prof = nv_and_prof >> 32ULL;
  if (n_insts == 0ULL) {
    return 0ULL;
  }
  u64 rem = st->work_len - st->scratch_off;
  u64 cap = rem >> 2ULL;
  if (cap < 4ULL) {
    return 0ULL;
  }
  u32 op_add = (prof == 0ULL) ? CPC_OP_BV_ADD
             : ((prof == 1ULL) ? CPC_OP_INT_ADD : CPC_OP_REAL_ADD);
  u32 op_sub = (prof == 0ULL) ? CPC_OP_BV_SUB
             : ((prof == 1ULL) ? CPC_OP_INT_SUB : CPC_OP_REAL_SUB);
  u32 op_neg = (prof == 0ULL) ? CPC_OP_BV_NEG
             : ((prof == 1ULL) ? CPC_OP_INT_NEG_OP : CPC_OP_REAL_NEG_OP);
  u32 op_mul = (prof == 0ULL) ? CPC_OP_BV_MUL
             : ((prof == 1ULL) ? CPC_OP_INT_MUL : CPC_OP_REAL_MUL);
  u32 *stk = (u32 *)(work_ptr + st->scratch_off);
  u32 t1 = (u32)target_pair;
  u32 t2 = (u32)(target_pair >> 32ULL);
  u64 sp = 1ULL;
  u64 rpos = n_insts;
  if (t2 == CPC_NONE_ID) {
    stk[0] = t1;
  } else {
    if (n_insts < 3ULL || cpc_aux_rd64(rpn_ptr, (n_insts - 1ULL) << 3ULL) != 3ULL) {
      return 0ULL;
    }
    stk[0] = t1;
    stk[1] = t2;
    sp = 2ULL;
    rpos = n_insts - 1ULL;
  }
  while (sp > 0ULL && rpos > 0ULL) {
    rpos = rpos - 1ULL;
    sp = sp - 1ULL;
    u32 tid = stk[sp];
    u64 w = cpc_aux_rd64(rpn_ptr, rpos << 3ULL);
    u64 op = w & 0xFFULL;
    u64 arg = w >> 8ULL;
    if (op == 0ULL) {
      if (arg >= n_vars || cpc_aux_rd32(vmap_ptr, (1ULL + arg) << 2ULL) != (u64)tid) {
        return 0ULL;
      }
    } else if (op == 1ULL) {
      if (cpc_crp_const_matches(in0_ptr, cert_ptr, tid, arg, prof) == 0ULL) {
        return 0ULL;
      }
    } else if (op == 4ULL) {
      if (arg != 0ULL) { return 0ULL; }
      const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
      if (nr->op_ar != (op_neg | (CPC_AR_INLINE1 << 16u)) || sp >= cap) {
        return 0ULL;
      }
      stk[sp] = nr->a0;
      sp = sp + 1ULL;
    } else if (op == 2ULL || op == 3ULL || op == 5ULL) {
      if (arg != 0ULL) { return 0ULL; }
      u32 want = (op == 2ULL) ? op_add : ((op == 3ULL) ? op_sub : op_mul);
      u64 ab = cpc_bin_children(in0_ptr, cert_ptr, tid, want);
      if (ab == CPC_BAD_NAT || sp + 2ULL > cap) {
        return 0ULL;
      }
      stk[sp] = (u32)ab;
      stk[sp + 1ULL] = (u32)(ab >> 32ULL);
      sp = sp + 2ULL;
    } else {
      return 0ULL;
    }
  }
  return (sp == 0ULL && rpos == 0ULL) ? 1ULL : 0ULL;
}

/* Matches `lit_tid` against either a single hypothesis expression `e = 0` (`(flags & 2) == 0`)
   or a goal expression pair `(lhs, rhs)` (`(flags & 2) != 0`), with `want_diseq = flags & 1`. */
u64 cpc_crp_lit_matches(u64 work_ptr, u32 lit_tid, u32 match_flags,
                        u64 item_ptr, u64 vmap_ptr, u64 nv_and_prof) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 prof = nv_and_prof >> 32ULL;
  u32 want_diseq = match_flags & 1u;
  u32 is_pair = (match_flags >> 1u) & 1u;
  u32 eq_tid = lit_tid;
  u32 want_op = CPC_OP_EQ;
  if (want_diseq == 1u) {
    u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, lit_tid);
    if (inner != CPC_NONE_ID) {
      eq_tid = inner;
    } else {
      want_op = CPC_OP_DISTINCT;
    }
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, eq_tid);
  if (nr->op_ar != (want_op | (CPC_AR_INLINE2 << 16u))) {
    return 0ULL;
  }
  u64 want_sp = (prof == 0ULL) ? ((CPC_SPACK_BV_TAG << 32ULL) | 64ULL)
              : ((prof == 1ULL) ? CPC_SPACK_INT : CPC_SPACK_REAL);
  if (cpc_node_spack(in0_ptr, cert_ptr, nr->a0) != want_sp) {
    return 0ULL;
  }
  u64 none_hi = (u64)CPC_NONE_ID << 32ULL;
  u64 len0 = cpc_aux_rd64(item_ptr, 0ULL);
  u64 e0_ptr = item_ptr + 8ULL;
  if (is_pair == 1u) {
    u64 off1 = (1ULL + len0) << 3ULL;
    u64 len1 = cpc_aux_rd64(item_ptr, off1);
    u64 e1_ptr = item_ptr + off1 + 8ULL;
    if (cpc_crp_match_rpn(work_ptr, e0_ptr, len0, vmap_ptr, nv_and_prof,
                          (u64)nr->a0 | none_hi) == 1ULL &&
        cpc_crp_match_rpn(work_ptr, e1_ptr, len1, vmap_ptr, nv_and_prof,
                          (u64)nr->a1 | none_hi) == 1ULL) {
      return 1ULL;
    }
    if (cpc_crp_match_rpn(work_ptr, e0_ptr, len0, vmap_ptr, nv_and_prof,
                          (u64)nr->a1 | none_hi) == 1ULL &&
        cpc_crp_match_rpn(work_ptr, e1_ptr, len1, vmap_ptr, nv_and_prof,
                          (u64)nr->a0 | none_hi) == 1ULL) {
      return 1ULL;
    }
    return 0ULL;
  }
  /* Single hypothesis expression `e = 0` (`want_diseq == 0` here):
     either `e = sub(a0, a1)`, `e = sub(a1, a0)`, `a1 == 0 ∧ e == a0`, or `a0 == 0 ∧ e == a1`. */
  if (cpc_crp_match_rpn(work_ptr, e0_ptr, len0, vmap_ptr, nv_and_prof,
                        (u64)nr->a0 | ((u64)nr->a1 << 32ULL)) == 1ULL) {
    return 1ULL;
  }
  if (cpc_crp_match_rpn(work_ptr, e0_ptr, len0, vmap_ptr, nv_and_prof,
                        (u64)nr->a1 | ((u64)nr->a0 << 32ULL)) == 1ULL) {
    return 1ULL;
  }
  if (cpc_crp_const_matches(in0_ptr, cert_ptr, nr->a1, 0ULL, prof) == 1ULL &&
      cpc_crp_match_rpn(work_ptr, e0_ptr, len0, vmap_ptr, nv_and_prof,
                        (u64)nr->a0 | none_hi) == 1ULL) {
    return 1ULL;
  }
  if (cpc_crp_const_matches(in0_ptr, cert_ptr, nr->a0, 0ULL, prof) == 1ULL &&
      cpc_crp_match_rpn(work_ptr, e0_ptr, len0, vmap_ptr, nv_and_prof,
                        (u64)nr->a1 | none_hi) == 1ULL) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_crp_justify_item(u64 work_ptr, u64 step_ptr, u32 is_goal,
                         u64 item_ptr, u64 vmap_ptr, u64 nv_and_prof) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u32 pair_bit = (is_goal == 1u) ? 2u : 0u;
  u32 prem_flags = pair_bit | is_goal;
  u32 concl_flags = pair_bit | ((is_goal == 0u) ? 1u : 0u);
  u32 p = 0u;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
    u32 ftid = fact_arr[pid];
    if (ftid < st->total_nodes) {
      if (cpc_crp_lit_matches(work_ptr, ftid, prem_flags, item_ptr,
                              vmap_ptr, nv_and_prof) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1u;
  }
  u32 cur = concl;
  u64 budget = (u64)st->total_nodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_crp_lit_matches(work_ptr, cur, concl_flags, item_ptr,
                            vmap_ptr, nv_and_prof) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_crp_lit_matches(work_ptr, nr->a0, concl_flags, item_ptr,
                              vmap_ptr, nv_and_prof) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_crp_lit_matches(work_ptr, lk, concl_flags, item_ptr,
                                vmap_ptr, nv_and_prof) == 1ULL) {
          return 1ULL;
        }
        k = k + 1u;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 cpc_check_sub_crp(u64 work_ptr, u64 step_ptr, u64 mode_flags) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc != CPC_STEP_SUB_CRP || flags > 1u || na != 4u) {
    return 0ULL;
  }
  if (flags == 1u && (mode_flags & CPC_MODE_ALLOW_SUB_EXT) == 0ULL) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 cp_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 cp_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 cc_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 cc_len = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  if ((cp_off & 7ULL) != 0ULL || (cc_off & 7ULL) != 0ULL) { return 0ULL; }
  if (cp_off > aux_bytes || cp_len > aux_bytes - cp_off) { return 0ULL; }
  if (cc_off > aux_bytes || cc_len > aux_bytes - cc_off) { return 0ULL; }
  if ((cp_len & 7ULL) != 0ULL || (cc_len & 7ULL) != 0ULL || cp_len < 16ULL) { return 0ULL; }
  if (cc_len > 0ULL && !(cp_off + cp_len <= cc_off || cc_off + cc_len <= cp_off)) {
    return 0ULL;
  }
  u64 cp_ptr = aux_base + cp_off;
  u64 cc_ptr = aux_base + cc_off;
  u64 w0 = cpc_aux_rd64(cp_ptr, 0ULL);
  u64 w1 = cpc_aux_rd64(cp_ptr, 8ULL);
  if ((w0 & 0xFFFFFFFFULL) != (u64)CPC_CRP1_MAGIC || (w1 >> 32ULL) != 0ULL) {
    return 0ULL;
  }
  u64 crp_mode = w0 >> 32ULL;
  u64 n_exprs = w1 & 0xFFFFFFFFULL;
  if (crp_mode > 2ULL || n_exprs == 0ULL) {
    return 0ULL;
  }
  if (crp_mode == 0ULL && (n_exprs != 2ULL || cc_len != 0ULL)) {
    return 0ULL;
  }
  if (crp_mode == 1ULL && n_exprs < 2ULL) {
    return 0ULL;
  }
  u64 n_hyps = (crp_mode == 0ULL) ? 0ULL
             : ((crp_mode == 1ULL) ? (n_exprs - 2ULL) : n_exprs);
  if (n_hyps > 256ULL) {
    return 0ULL;
  }
  u64 end_ab = (cp_off + cp_len > cc_off + cc_len) ? (cp_off + cp_len) : (cc_off + cc_len);
  u64 vmap_off = (end_ab + 7ULL) & ~7ULL;
  if (vmap_off > aux_bytes || 4ULL > aux_bytes - vmap_off) { return 0ULL; }
  u64 vmap_ptr = aux_base + vmap_off;
  u64 prof_tag = cpc_aux_rd32(vmap_ptr, 0ULL);
  u64 n_vars = (prof_tag >> 16ULL);
  u64 arith_kind = prof_tag & 0xFFFFULL;
  /* Support both [n_vars] layout (when flags == 0) and [kind | (nv << 16)] or [kind, n_vars]. */
  u64 vmap_base = vmap_ptr;
  if (n_vars == 0ULL) {
    if (flags == 0u) {
      n_vars = arith_kind;
      arith_kind = 0ULL;
    } else {
      if (8ULL > aux_bytes - vmap_off) { return 0ULL; }
      n_vars = cpc_aux_rd32(vmap_ptr, 4ULL);
      vmap_base = vmap_ptr + 4ULL;
    }
  }
  if (n_vars > CPC_MAX_SUB_COUNT) { return 0ULL; }
  u64 hdr_words = (vmap_base == vmap_ptr) ? 1ULL : 2ULL;
  if (((hdr_words + n_vars) << 2ULL) > aux_bytes - vmap_off) { return 0ULL; }
  u64 prof = 0ULL;
  u64 want_sp = (CPC_SPACK_BV_TAG << 32ULL) | 64ULL;
  if (flags == 1u) {
    if (arith_kind > 1ULL) { return 0ULL; }
    if (arith_kind == 1ULL && (mode_flags & CPC_MODE_ALLOW_REAL) == 0ULL) { return 0ULL; }
    prof = (arith_kind == 0ULL) ? 1ULL : 2ULL;
    want_sp = (arith_kind == 0ULL) ? CPC_SPACK_INT : CPC_SPACK_REAL;
  }
  u64 v = 0ULL;
  while (v < n_vars) {
    u64 vtid = cpc_aux_rd32(vmap_base, (1ULL + v) << 2ULL);
    if (vtid >= (u64)st->total_nodes) { return 0ULL; }
    if (cpc_node_spack(in0_ptr, cert_ptr, (u32)vtid) != want_sp) { return 0ULL; }
    v = v + 1ULL;
  }
  u64 pwords = cp_len >> 3ULL;
  u64 pos_w = 2ULL;
  u64 nv_prof = n_vars | (prof << 32ULL);
  u64 hi = 0ULL;
  while (hi < n_hyps) {
    if (pos_w >= pwords) { return 0ULL; }
    u64 len_h = cpc_aux_rd64(cp_ptr, pos_w << 3ULL);
    if (len_h == 0ULL || len_h > pwords || pos_w + 1ULL + len_h > pwords) {
      return 0ULL;
    }
    if (cpc_crp_justify_item(work_ptr, step_ptr, 0u,
                             cp_ptr + (pos_w << 3ULL), vmap_base, nv_prof) == 0ULL) {
      return 0ULL;
    }
    pos_w = pos_w + 1ULL + len_h;
    hi = hi + 1ULL;
  }
  if (crp_mode != 2ULL) {
    u64 goal_start = pos_w;
    if (pos_w >= pwords) { return 0ULL; }
    u64 len0 = cpc_aux_rd64(cp_ptr, pos_w << 3ULL);
    if (len0 == 0ULL || len0 > pwords || pos_w + 1ULL + len0 >= pwords) { return 0ULL; }
    pos_w = pos_w + 1ULL + len0;
    u64 len1 = cpc_aux_rd64(cp_ptr, pos_w << 3ULL);
    if (len1 == 0ULL || len1 > pwords || pos_w + 1ULL + len1 > pwords) { return 0ULL; }
    pos_w = pos_w + 1ULL + len1;
    if (cpc_crp_justify_item(work_ptr, step_ptr, 1u,
                             cp_ptr + (goal_start << 3ULL), vmap_base, nv_prof) == 0ULL) {
      return 0ULL;
    }
  }
  if (pos_w != pwords) {
    return 0ULL;
  }
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  if (flags == 0u) {
    u64 cr = crp_bv64_check((u64 *)cp_ptr, cp_len, (u64 *)cc_ptr, cc_len,
                            (u64 *)(work_ptr + st->scratch_off), sub_wlen);
    return (cr == 1ULL) ? 1ULL : 0ULL;
  }
  u64 cr = crp_int_check((u64 *)cp_ptr, cp_len, (u64 *)cc_ptr, cc_len,
                         (u64 *)(work_ptr + st->scratch_off), sub_wlen);
  return (cr == 1ULL) ? 1ULL : 0ULL;
}

/* Matches one LIA1 (Cutsat) hypothesis [kind|(nt<<8), const, div, (var, coeff)*nt] against
   atom_tid (neg == 0: positive premise; neg == 1: negated disjunct of concl). */
u64 cpc_match_lia_cutsat_atom(u64 work_ptr, u32 atom_tid, u64 neg_and_nv,
                              u64 vmap_ptr, u64 hyp_ptr, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  u64 neg = neg_and_nv & 1ULL;
  u64 n_vars = neg_and_nv >> 32ULL;
  u32 cur_tid = atom_tid;
  u32 inner = cpc_unwrap_not(in0_ptr, cert_ptr, cur_tid);
  if (inner != CPC_NONE_ID) {
    cur_tid = inner;
    neg = 1ULL - neg;
  }
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur_tid);
  if ((nr->op_ar >> 16u) != CPC_AR_INLINE2) {
    return 0ULL;
  }
  u32 op = nr->op_ar & 0xFFFFu;
  if (op == CPC_OP_DT_TESTER) {
    return 0ULL;
  }
  u32 lhs = nr->a0;
  u32 rhs = nr->a1;
  if (cpc_node_spack(in0_ptr, cert_ptr, lhs) != CPC_SPACK_INT) {
    return 0ULL;
  }
  u64 hw0 = cpc_aux_rd64(hyp_ptr, 0ULL);
  i64 hconst = (i64)cpc_aux_rd64(hyp_ptr, 8ULL);
  u64 hdiv = cpc_aux_rd64(hyp_ptr, 16ULL);
  u64 hkind = hw0 & 0xFFULL;
  u64 nt = hw0 >> 8ULL;
  if (hkind > 1ULL || hdiv != 0ULL) {
    return 0ULL;
  }
  if (hconst <= -0x10000000000000LL || hconst >= 0x10000000000000LL) {
    return 0ULL;
  }
  u32 rel = 3u;
  u32 a = lhs;
  u32 b = rhs;
  if (op == CPC_OP_INT_LE) {
    if (neg == 0ULL) { rel = 0u; } else { rel = 1u; a = rhs; b = lhs; }
  } else if (op == CPC_OP_INT_LT) {
    if (neg == 0ULL) { rel = 1u; } else { rel = 0u; a = rhs; b = lhs; }
  } else if (op == CPC_OP_INT_GE) {
    if (neg == 0ULL) { rel = 0u; a = rhs; b = lhs; } else { rel = 1u; }
  } else if (op == CPC_OP_INT_GT) {
    if (neg == 0ULL) { rel = 1u; a = rhs; b = lhs; } else { rel = 0u; }
  } else if (op == CPC_OP_EQ && neg == 0ULL) {
    rel = 2u;
  } else {
    return 0ULL;
  }
  u32 tight_add = 0u;
  if (hkind == 0ULL) {
    if (rel == 1u) { tight_add = 1u; }
    else if (rel != 0u && rel != 2u) { return 0ULL; }
  } else {
    if (rel != 2u) { return 0ULL; }
  }
  u64 nv1 = n_vars + 1ULL;
  i64 *acc = (i64 *)scratch_ptr;
  u64 v = 0ULL;
  while (v < nv1) {
    acc[v] = 0LL;
    v = v + 1ULL;
  }
  if (tight_add == 1u) {
    acc[0] = 1LL;
  }
  /* Note: vmap layout [0, 0, var_0_tid, ..] matches ORD1 & cpc_validate_vmap. */
  if (cpc_lin_accum_expr(work_ptr, a, 1LL, vmap_ptr, nv1, scratch_ptr) == 0ULL) {
    return 0ULL;
  }
  if (cpc_lin_accum_expr(work_ptr, b, -1LL, vmap_ptr, nv1, scratch_ptr) == 0ULL) {
    return 0ULL;
  }
  i64 cdiff = acc[0] - hconst;
  if (cdiff <= -0x10000000000000LL || cdiff >= 0x10000000000000LL) {
    return 0ULL;
  }
  acc[0] = cdiff;
  u64 j = 0ULL;
  while (j < nt) {
    u64 tv = cpc_aux_rd64(hyp_ptr, (3ULL + (j << 1ULL)) << 3ULL);
    i64 tc = (i64)cpc_aux_rd64(hyp_ptr, (4ULL + (j << 1ULL)) << 3ULL);
    if (tv >= n_vars) { return 0ULL; }
    if (tc <= -0x10000000000000LL || tc >= 0x10000000000000LL) { return 0ULL; }
    i64 nv = acc[tv + 1ULL] - tc;
    if (nv <= -0x10000000000000LL || nv >= 0x10000000000000LL) { return 0ULL; }
    acc[tv + 1ULL] = nv;
    j = j + 1ULL;
  }
  v = 0ULL;
  while (v < nv1) {
    if (acc[v] != 0LL) { return 0ULL; }
    v = v + 1ULL;
  }
  return 1ULL;
}

u64 cpc_justify_lia_cutsat_hyp(u64 work_ptr, u64 step_ptr, u64 vmap_ptr,
                               u64 n_vars, u64 hyp_ptr, u64 scratch_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 in0_ptr = st->in0_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 concl = sh->concl;
  u32 np = sh->n_prem;
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u64 tag_pos = n_vars << 32ULL;
  u64 tag_neg = 1ULL | (n_vars << 32ULL);
  u32 p = 0u;
  while (p < np) {
    u32 pid = cpc_rd_u32(step_ptr, 4ULL + (u64)p);
    u32 ftid = fact_arr[pid];
    if (ftid < st->total_nodes) {
      if (cpc_match_lia_cutsat_atom(work_ptr, ftid, tag_pos, vmap_ptr,
                                    hyp_ptr, scratch_ptr) == 1ULL) {
        return 1ULL;
      }
    }
    p = p + 1u;
  }
  u32 cur = concl;
  u64 budget = (u64)st->total_nodes + 1ULL;
  while (budget > 0ULL) {
    budget = budget - 1ULL;
    if (cpc_match_lia_cutsat_atom(work_ptr, cur, tag_neg, vmap_ptr,
                                  hyp_ptr, scratch_ptr) == 1ULL) {
      return 1ULL;
    }
    const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, cur);
    u32 op = nr->op_ar & 0xFFFFu;
    u32 ar = nr->op_ar >> 16u;
    if (op != CPC_OP_OR) {
      return 0ULL;
    }
    if (ar == CPC_AR_INLINE2) {
      if (cpc_match_lia_cutsat_atom(work_ptr, nr->a0, tag_neg, vmap_ptr,
                                    hyp_ptr, scratch_ptr) == 1ULL) {
        return 1ULL;
      }
      cur = nr->a1;
    } else if (ar == CPC_AR_POOLED) {
      u64 pbase = cpc_node_pool_base(in0_ptr, cert_ptr, cur);
      u32 k = 0u;
      while (k < nr->a1) {
        u32 lk = cpc_rd_u32(pbase, (u64)nr->a0 + (u64)k);
        if (cpc_match_lia_cutsat_atom(work_ptr, lk, tag_neg, vmap_ptr,
                                      hyp_ptr, scratch_ptr) == 1ULL) {
          return 1ULL;
        }
        k = k + 1u;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 cpc_check_sub_lia_cutsat(u64 work_ptr, u64 step_ptr) {
  const CpcState *st = (const CpcState *)work_ptr;
  u64 cert_ptr = st->cert_ptr;
  const CpcCertHdr *ch = (const CpcCertHdr *)cert_ptr;
  u64 aux_base = cert_ptr + cpc_cert_aux_off(cert_ptr);
  u64 aux_bytes = (u64)ch->aux_bytes;
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  u32 np = sh->n_prem;
  u32 na = sh->n_arg;
  if (opc != CPC_STEP_SUB_LIA || flags != 1u || na != 4u) {
    return 0ULL;
  }
  u64 aidx = 4ULL + (u64)np;
  u64 lp_off = (u64)cpc_rd_u32(step_ptr, aidx);
  u64 lp_len = (u64)cpc_rd_u32(step_ptr, aidx + 1ULL);
  u64 lc_off = (u64)cpc_rd_u32(step_ptr, aidx + 2ULL);
  u64 lc_len = (u64)cpc_rd_u32(step_ptr, aidx + 3ULL);
  if ((lp_off & 7ULL) != 0ULL || (lc_off & 7ULL) != 0ULL) { return 0ULL; }
  if (lp_off > aux_bytes || lp_len > aux_bytes - lp_off) { return 0ULL; }
  if (lc_off > aux_bytes || lc_len > aux_bytes - lc_off) { return 0ULL; }
  if ((lp_len & 7ULL) != 0ULL || (lc_len & 7ULL) != 0ULL || lp_len < 16ULL || lc_len < 24ULL) {
    return 0ULL;
  }
  if (!(lp_off + lp_len <= lc_off || lc_off + lc_len <= lp_off)) { return 0ULL; }
  u64 lp_ptr = aux_base + lp_off;
  u64 lc_ptr = aux_base + lc_off;
  u64 h0 = cpc_aux_rd64(lp_ptr, 0ULL);
  u64 n_hyps = cpc_aux_rd64(lp_ptr, 8ULL);
  if ((h0 & 0xFFFFFFFFULL) != (u64)CPC_LIA1_MAGIC) {
    return 0ULL;
  }
  u64 n_vars = h0 >> 32ULL;
  if (n_vars == 0ULL || n_vars > 65536ULL || n_hyps == 0ULL || n_hyps > 65536ULL) {
    return 0ULL;
  }
  u64 end_ab = (lp_off + lp_len > lc_off + lc_len) ? (lp_off + lp_len) : (lc_off + lc_len);
  u64 vmap_off = (end_ab + 7ULL) & ~7ULL;
  if (vmap_off > aux_bytes ||
      ((2ULL + n_vars) << 2ULL) > aux_bytes - vmap_off) {
    return 0ULL;
  }
  u64 vmap_ptr = aux_base + vmap_off;
  if (cpc_aux_rd32(vmap_ptr, 0ULL) != 0ULL) {
    return 0ULL;
  }
  if (cpc_validate_vmap(work_ptr, vmap_ptr, n_vars + 1ULL, 1ULL, 0ULL) == 0ULL) {
    return 0ULL;
  }
  u64 scr_base = work_ptr + st->scratch_off;
  u64 sub_wlen = ((st->work_len - st->scratch_off) >> 3ULL) << 3ULL;
  if (sub_wlen > 0x40000000ULL) { sub_wlen = 0x40000000ULL; }
  if (sub_wlen < ((n_vars + 1ULL) << 3ULL) + 64ULL) {
    return 0ULL;
  }
  if (lia_check_bytes(lp_ptr, lp_len, lc_ptr, lc_len, scr_base, sub_wlen) != 1ULL) {
    return 0ULL;
  }
  u64 pwords = lp_len >> 3ULL;
  u64 pos_w = 2ULL;
  u64 hi = 0ULL;
  while (hi < n_hyps) {
    if (pos_w + 3ULL > pwords) { return 0ULL; }
    u64 hw0 = cpc_aux_rd64(lp_ptr, pos_w << 3ULL);
    u64 nt = hw0 >> 8ULL;
    if ((hw0 & 0xFFULL) > 1ULL || nt > pwords || pos_w + 3ULL + (nt << 1ULL) > pwords) {
      return 0ULL;
    }
    if (cpc_justify_lia_cutsat_hyp(work_ptr, step_ptr, vmap_ptr, n_vars,
                                   lp_ptr + (pos_w << 3ULL), scr_base) == 0ULL) {
      return 0ULL;
    }
    pos_w = pos_w + 3ULL + (nt << 1ULL);
    hi = hi + 1ULL;
  }
  if (pos_w != pwords) {
    return 0ULL;
  }
  return 1ULL;
}

/* Unified sub-checker router (0x0081..0x0088), strictly dispatched by (opc, flags). */
u64 cpc_check_sub_dispatch(u64 work_ptr, u64 step_base, u64 pos, u64 mode_flags) {
  u64 step_ptr = step_base + (pos << 2ULL);
  const CpcStepHdr *sh = (const CpcStepHdr *)step_ptr;
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  if (opc == CPC_STEP_SUB_AC) {
    return cpc_check_sub_ac(work_ptr, step_ptr, mode_flags);
  }
  if (opc == CPC_STEP_SUB_CC) {
    return cpc_check_sub_cc(work_ptr, step_ptr);
  }
  if (opc == CPC_STEP_SUB_LRAT) {
    return cpc_check_sub_lrat(work_ptr, step_ptr);
  }
  if (opc == CPC_STEP_SUB_LFK) {
    return cpc_check_sub_lfk(work_ptr, step_ptr, mode_flags);
  }
  if (opc == CPC_STEP_SUB_BVP) {
    return cpc_check_sub_bvp(work_ptr, step_ptr);
  }
  if (opc == CPC_STEP_SUB_CRP) {
    return cpc_check_sub_crp(work_ptr, step_ptr, mode_flags);
  }
  if (opc == CPC_STEP_SUB_LIA) {
    if (flags == 0u) {
      return cpc_check_sub_lia_bb(work_ptr, step_ptr);
    }
    if (flags == 1u && (mode_flags & CPC_MODE_ALLOW_SUB_EXT) != 0ULL) {
      return cpc_check_sub_lia_cutsat(work_ptr, step_ptr);
    }
    return 0ULL;
  }
  if (opc == CPC_STEP_SUB_ART) {
    return cpc_check_sub_art(work_ptr, step_ptr);
  }
  return 0ULL;
}

/* Pluggable CheckCore rule dispatcher implementing `extern cpc_dispatch_rule` for Replay. */
u64 cpc_dispatch_rule(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx, u64 mode_flags) {
  const CpcState *st = (const CpcState *)work_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  if (sh->concl >= st->total_nodes) {
    return 0ULL;
  }
  if (cpc_node_spack(st->in0_ptr, st->cert_ptr, sh->concl) != CPC_SPACK_BOOL) {
    return 0ULL;
  }
  if (cpc_check_step_prems(step_base, pos, sh->n_prem, step_idx,
                           work_ptr + st->fact_off) == 0ULL) {
    return 0ULL;
  }
  if (opc >= CPC_STEP_CNF_AND_POS && opc <= CPC_STEP_CNF_ITE_NEG3) {
    if (flags != 0u) { return 0ULL; }
    return cpc_check_tseitin(work_ptr, step_base, pos);
  }
  if (opc >= CPC_STEP_SUB_AC && opc <= CPC_STEP_SUB_ART) {
    return cpc_check_sub_dispatch(work_ptr, step_base, pos, mode_flags);
  }
  if ((mode_flags & CPC_MODE_ALLOW_DT_QUANT) != 0ULL) {
    if ((opc >= CPC_STEP_INSTANTIATE && opc <= CPC_STEP_SKOLEM_INTRO) ||
        (opc >= CPC_STEP_DT_SPLIT && opc <= CPC_STEP_DT_CONS_EQ &&
         opc != CPC_STEP_DT_COLLAPSE_UPD)) {
      if (flags != 0u) { return 0ULL; }
      return cpc_check_dt_quant(work_ptr, step_base, pos);
    }
  }
  if ((mode_flags & CPC_MODE_ALLOW_SUB_EXT) != 0ULL) {
    if (opc >= CPC_STEP_ARRAYS_ROW && opc <= CPC_STEP_ARRAYS_EXT) {
      if (flags != 0u) { return 0ULL; }
      return cpc_check_array(work_ptr, step_base, pos);
    }
  }
  return 0ULL;
}

/* Mode-aware Pass-2 replay step supporting PROB.DT (`n_dt >= 0`) and `flags == 1` sub-checkers. */
u64 cpc_replay_one_step_ext(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx, u64 mode_flags) {
  CpcState *st = (CpcState *)work_ptr;
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 opc = sh->opc_flags & 0xFFFFu;
  u32 flags = sh->opc_flags >> 16u;
  if (cpc_valid_step_opc(opc) == 0ULL) {
    return 0ULL;
  }
  u32 concl = sh->concl;
  u32 n_prem = sh->n_prem;
  u32 n_arg = sh->n_arg;
  if (concl >= st->total_nodes) {
    return 0ULL;
  }
  if (cpc_node_spack(st->in0_ptr, st->cert_ptr, concl) != CPC_SPACK_BOOL) {
    return 0ULL;
  }
  u64 fact_base = work_ptr + st->fact_off;
  u64 scope_base = work_ptr + st->scope_off;
  if (cpc_check_step_prems(step_base, pos, n_prem, step_idx, fact_base) == 0ULL) {
    return 0ULL;
  }
  u32 *fact_arr = (u32 *)fact_base;
  u32 *scope_arr = (u32 *)scope_base;
  if (opc >= CPC_STEP_ASSUME && opc <= CPC_STEP_POP) {
    if (flags != 0u) { return 0ULL; }
    const CpcProbHdr *ph = (const CpcProbHdr *)st->in0_ptr;
    u64 p_pool_off = CPC_PROB_HDR_BYTES +
      (((u64)ph->n_sorts + (u64)ph->n_syms + (u64)ph->n_nodes) << 4ULL);
    u64 p_lit_off = (p_pool_off + ((u64)ph->n_pool << 2ULL) + 7ULL) & ~7ULL;
    u64 assert_off = p_lit_off + ((u64)ph->n_lit << 3ULL);
    u64 lemma_off = (assert_off + ((u64)ph->n_asserts << 2ULL) + 7ULL) & ~7ULL;
    if (opc == CPC_STEP_ASSUME) {
      if (st->cur_depth != 0u || n_prem != 0u || n_arg != 1u) { return 0ULL; }
      u32 slot = cpc_rd_u32(step_base, pos + 4ULL);
      if (slot >= ph->n_asserts || cpc_rd_u32(st->in0_ptr + assert_off, (u64)slot) != concl) {
        return 0ULL;
      }
      fact_arr[step_idx] = concl;
      return pos + 5ULL;
    }
    if (opc == CPC_STEP_LEMMA) {
      if (n_prem != 0u || n_arg != 1u) { return 0ULL; }
      u32 slot = cpc_rd_u32(step_base, pos + 4ULL);
      if (slot >= ph->n_lemmas || cpc_rd_u32(st->in0_ptr + lemma_off, (u64)slot) != concl) {
        return 0ULL;
      }
      fact_arr[step_idx] = concl;
      return pos + 5ULL;
    }
    if (opc == CPC_STEP_PUSH) {
      if (n_prem != 0u || n_arg != 0u || st->cur_depth >= st->max_depth) { return 0ULL; }
      u32 d = st->cur_depth;
      scope_arr[(u64)d << 1ULL] = concl;
      scope_arr[((u64)d << 1ULL) + 1ULL] = step_idx;
      st->cur_depth = d + 1u;
      fact_arr[step_idx] = concl;
      return pos + 4ULL;
    }
    if (st->cur_depth == 0u || n_prem != 1u || n_arg != 0u) { return 0ULL; }
    u32 top_d = st->cur_depth - 1u;
    u32 asm_tid = scope_arr[(u64)top_d << 1ULL];
    u32 push_idx = scope_arr[((u64)top_d << 1ULL) + 1ULL];
    u32 prem0 = cpc_rd_u32(step_base, pos + 4ULL);
    u32 body_tid = fact_arr[prem0];
    if (cpc_is_implies_node(st->in0_ptr, st->cert_ptr, concl, asm_tid, body_tid) == 0ULL) {
      return 0ULL;
    }
    cpc_clear_facts(fact_base, push_idx, step_idx);
    fact_arr[step_idx] = concl;
    st->cur_depth = top_d;
    return pos + 5ULL;
  }
  if (flags > 1u) { return 0ULL; }
  if (flags == 1u) {
    if ((mode_flags & CPC_MODE_ALLOW_SUB_EXT) == 0ULL) { return 0ULL; }
    if (opc != CPC_STEP_SUB_LFK && opc != CPC_STEP_SUB_CRP && opc != CPC_STEP_SUB_LIA) {
      return 0ULL;
    }
  }
  if (cpc_dispatch_rule(work_ptr, step_base, pos, step_idx, mode_flags) == 0ULL) {
    return 0ULL;
  }
  fact_arr[step_idx] = concl;
  return pos + 4ULL + (u64)n_prem + (u64)n_arg;
}

u64 cpc_replay_loop_ext(u64 work_ptr, u64 mode_flags) {
  CpcState *st = (CpcState *)work_ptr;
  if (st->n_steps == 0u || st->cur_depth != 0u) {
    return 0ULL;
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)st->cert_ptr;
  u64 c_pool_off = CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
  u64 c_lit_off = (c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
  u64 step_base = st->cert_ptr + c_lit_off + ((u64)ch->n_lit_x << 3ULL);
  u64 pos = 0ULL;
  u32 step_idx = 0u;
  while (step_idx < st->n_steps) {
    pos = cpc_replay_one_step_ext(work_ptr, step_base, pos, step_idx, mode_flags);
    if (pos == 0ULL) {
      return 0ULL;
    }
    step_idx = step_idx + 1u;
  }
  if (st->cur_depth != 0u) {
    return 0ULL;
  }
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u32 last_tid = fact_arr[st->n_steps - 1u];
  if (last_tid == CPC_NONE_ID || last_tid >= st->total_nodes) {
    return 0ULL;
  }
  return cpc_is_false_node(st->in0_ptr, st->cert_ptr, last_tid);
}
"

namespace Entry

run_cmd elabProjectC0 (postlude := true) `cpc_core_entry "
#include \"cpc_internal.h\"

extern u64 cpc_validate_dag(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                            u64 work_ptr, u64 work_len);
extern u64 cpc_validate_cert_mode(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                                  u64 mode_flags);
extern u64 cpc_carve_work(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                          u64 work_ptr, u64 work_len);
extern u64 cpc_replay_loop(u64 work_ptr, u64 mode_flags);
extern u64 cpc_replay_loop_ext(u64 work_ptr, u64 mode_flags);

/* Closed Phase-1 CheckCore 6-arg entrypoint (Validate + Rules + SubDispatch + Replay). */
u64 cpc_check_phase1_core_bytes(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                                u64 work_ptr, u64 work_len) {
  if (cpc_validate_dag(in0_ptr, in0_len, cert_ptr, cert_len, work_ptr, work_len) == 0ULL) {
    return 0ULL;
  }
  return cpc_replay_loop(work_ptr, CPC_MODE_PHASE1);
}

/* Closed Sundance/Phase-3 CheckCore 6-arg entrypoint (CPC_MODE_SUNDANCE). */
u64 cpc_check_sundance_core_bytes(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                                  u64 work_ptr, u64 work_len) {
  if (cpc_validate_cert_mode(in0_ptr, in0_len, cert_ptr, cert_len, CPC_MODE_SUNDANCE) == 0ULL) {
    return 0ULL;
  }
  if (cpc_carve_work(in0_ptr, in0_len, cert_ptr, cert_len, work_ptr, work_len) == 0ULL) {
    return 0ULL;
  }
  return cpc_replay_loop_ext(work_ptr, CPC_MODE_SUNDANCE);
}
"

end Entry

/-- All new CheckCore rules + sub-dispatcher C0 functions (`Rules + SubCcLfk + RulesArray +
SubBvpLrat + SubArt + SubAcCrpLia + Entry`). -/
@[expose] def checkCoreRulesSubFns : List Fn :=
  cpc_rules_fns ++ cpc_sub_cc_lfk_fns ++ cpc_rules_array_fns ++ cpc_sub_bvp_lrat_fns ++
  cpc_sub_art_fns ++ cpc_sub_ac_crp_lia_fns ++ Entry.cpc_core_entry_fns

/-- Complete topological function list for the unified CheckCore module (`210` reused verified
sub-checker functions + `66` Pass-1 validator functions + `Rules`/`RulesArray`/`SubDispatch`/
`Replay`/`Entry`). -/
@[expose] def checkCoreExtFns : List Fn :=
  sharedSubCheckerFns ++ cpcValidateExtFns ++
  cpc_rules_fns ++ cpc_sub_cc_lfk_fns ++ cpc_rules_array_fns ++ cpc_sub_bvp_lrat_fns ++
  cpc_sub_art_fns ++ [cpc_is_false_node] ++ cpc_sub_ac_crp_lia_fns ++
  [cpc_replay_one_step, cpc_replay_loop] ++ Entry.cpc_core_entry_fns

/-- Closed, acyclic, zero-extern, zero-exit `LeanQbe.T.Module` unifying CPC
(`cpc_check_phase1_core_bytes`) and Sundance (`cpc_check_sundance_core_bytes`) over the shared
210-fn `SubLink` registry. -/
@[expose] def checkCoreExtMod : LeanQbe.T.Module :=
  { fns := checkCoreExtFns, externs := [], exits := [] }

theorem checkCoreExtMod_externs : checkCoreExtMod.externs = [] := rfl
theorem checkCoreExtMod_exits : checkCoreExtMod.exits = [] := rfl

private theorem checkFnsCallsOk_append (exits : List Sym) (extSigs : List SigEntry) :
    ∀ (xs ys : List Fn) (allowed : List SigEntry),
      Module.checkFnsCallsOk exits extSigs allowed (xs ++ ys) =
        (Module.checkFnsCallsOk exits extSigs allowed xs &&
         Module.checkFnsCallsOk exits extSigs (allowed ++ xs.map Fn.sig) ys)
  | [], _, _ => by simp [Module.checkFnsCallsOk]
  | fn :: rest, ys, allowed => by
    simp only [List.cons_append, Module.checkFnsCallsOk, List.map_cons,
      checkFnsCallsOk_append exits extSigs rest ys (allowed ++ [fn.sig]),
      Bool.and_assoc, List.append_assoc, List.nil_append]

private theorem checkFnsCallsOk_split_at (k : Nat) (L : List Fn) (allowed : List SigEntry)
    (h1 : Module.checkFnsCallsOk [] [] allowed (L.take k) = true)
    (h2 : Module.checkFnsCallsOk [] [] (allowed ++ (L.take k).map Fn.sig) (L.drop k) = true) :
    Module.checkFnsCallsOk [] [] allowed L = true := by
  rw [← List.take_append_drop k L, checkFnsCallsOk_append, h1, h2]; rfl

private abbrev extL0 : List Fn := checkCoreExtFns
private abbrev extL1 : List Fn := extL0.drop 80
private abbrev extL2 : List Fn := extL1.drop 70
private abbrev extL3 : List Fn := extL2.drop 60
private abbrev extA1 : List SigEntry := [] ++ (extL0.take 80).map Fn.sig
private abbrev extA2 : List SigEntry := extA1 ++ (extL1.take 70).map Fn.sig
private abbrev extA3 : List SigEntry := extA2 ++ (extL2.take 60).map Fn.sig
private abbrev extA4 : List SigEntry := extA3 ++ (extL3.take 90).map Fn.sig

private theorem checkCoreExtMod_namesNodup : checkCoreExtMod.checkNamesNodup = true := by
  c0_kernel_rfl

private theorem checkCoreExt_calls0 :
    Module.checkFnsCallsOk [] [] [] (extL0.take 80) = true := by c0_kernel_rfl

private theorem checkCoreExt_calls1 :
    Module.checkFnsCallsOk [] [] extA1 (extL1.take 70) = true := by c0_kernel_rfl

private theorem checkCoreExt_calls2 :
    Module.checkFnsCallsOk [] [] extA2 (extL2.take 60) = true := by c0_kernel_rfl

private theorem checkCoreExt_calls3 :
    Module.checkFnsCallsOk [] [] extA3 (extL3.take 90) = true := by c0_kernel_rfl

private theorem checkCoreExt_calls4 :
    Module.checkFnsCallsOk [] [] extA4 (extL3.drop 90) = true := by c0_kernel_rfl

theorem checkCoreExtMod_checkAcyclic : checkCoreExtMod.checkAcyclic = true := by
  unfold Module.checkAcyclic
  rw [checkCoreExtMod_namesNodup]; simp only [Bool.true_and, checkCoreExtMod, List.map_nil]
  exact checkFnsCallsOk_split_at 80 extL0 [] checkCoreExt_calls0
    (checkFnsCallsOk_split_at 70 extL1 extA1 checkCoreExt_calls1
      (checkFnsCallsOk_split_at 60 extL2 extA2 checkCoreExt_calls2
        (checkFnsCallsOk_split_at 90 extL3 extA3 checkCoreExt_calls3 checkCoreExt_calls4)))

theorem cpcSubAcCrpLiaFns_wf : ∀ f ∈ cpc_sub_ac_crp_lia_fns, f.Wf :=
  fns_wf

theorem cpcCoreEntryFns_wf : ∀ f ∈ Entry.cpc_core_entry_fns, f.Wf :=
  Entry.fns_wf

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
