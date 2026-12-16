/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Header
public import LeanQbe.T.Examples.Sundance.Src.Arena
public import LeanQbe.T.Examples.Sundance.Src.ParserBase
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.ParserBase

/-!
# Sundance Iterative SMT-LIB2 Parser & Zero-Copy `CPC1` Loader (`Sundance/Src/Parser.lean`)

Implements in pure acyclic `C0++` (zero recursion, zero stack arrays, explicit heap stacks
on `C0Alloc`):
1. `load_prob_bytes`: zero-copy `CPC1` (`0x31435043`) binary `PROB` validator & loader
   enforcing 64-byte header, 8-byte aligned sections, zero pad words, topological `child < self`
   DAG order, sort/symbol bounds, and hash-cons index rebuild.
2. `parse_smtlib2`: full iterative explicit-stack SMT-LIB 2.6 lexer, parser, and typechecker
   covering `set-logic`/`set-info`/`set-option`, `declare-sort`/`define-sort`, `declare-const`,
   `declare-fun`, `define-fun` (inlined via `arena_subst_dag`), `declare-datatype(s)` (including
   `(par (T) ...)` monomorphization and `PROB.DT` emission), `let`, `forall`/`exists` with
   `(! ... :pattern ...)`, `(as ...)`, `(_ ...)`, Bool/Int/Real/BitVec/Array/DT operators,
   `assert`, `check-sat`, `push`/`pop`.
3. `load_input_bytes`: unified auto-detect entrypoint (`CPC1` magic vs SMT-LIB2 ASCII).

Strictly data-pure (`private import` of `C0.Cpp.Elab` per M3; `0` Proof/Spec/Arch imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Parser

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.Header
open LeanQbe.T.Examples.Sundance.Src.Arena

@[expose] public section

cpp0_decl! (wf := true, prune_inline := true) sd_parser_main "
#include \"sundance_parser_base.hpp\"

namespace sundance {

static expected<u32, FeErr> build_indexed(ParserCtx &p, u32 ik, u32 ex0, u32 ex1,
                                          const u32 *args, u32 na) {
  TermArena &a = *p.arena;
  if (na != 1u) { return err_u(FeErr::TYPE_ERR); }
  u32 x = args[0];
  if (ik == IDX_IS) {
    u32 x_sid = a.nodes[x].sort_id;
    auto cb = pctx_find_sym(p, ex0, nullptr, 0u, x_sid);
    if (!cb.has_value()) { return err_u(FeErr::TYPE_ERR); }
    u32 bi = cb.value_unchecked();
    if (p.syms[bi].kind != static_cast<u32>(SymKind::CTOR)) { return err_u(FeErr::TYPE_ERR); }
    return arena_mk_dt_tester(a, x, p.syms[bi].sym_id);
  }
  if (ik == IDX_DIVISIBLE) {
    if (ex0 == 0u || a.sorts[a.nodes[x].sort_id].kind != static_cast<u32>(SortKind::INT)) {
      return err_u(FeErr::TYPE_ERR);
    }
    TRY(auto kt, arena_mk_int_u64(a, static_cast<u64>(ex0), false));
    TRY(auto zt, arena_mk_int_u64(a, 0ULL, false));
    TRY(auto mt, arena_mk_binary(a, NodeOp::INT_MOD, x, kt, a.sid_int));
    return arena_mk_eq(a, mt, zt);
  }
  if (ik == IDX_EXTRACT) {
    u32 xsid = a.nodes[x].sort_id;
    if (a.sorts[xsid].kind != static_cast<u32>(SortKind::BV) ||
        ex0 < ex1 || ex0 >= a.sorts[xsid].a) {
      return err_u(FeErr::TYPE_ERR);
    }
    TRY(auto os, arena_intern_sort(a, SortKind::BV, ex0 - ex1 + 1u, 0u));
    TRY(auto ht, arena_mk_int_u64(a, static_cast<u64>(ex0), false));
    TRY(auto lt, arena_mk_int_u64(a, static_cast<u64>(ex1), false));
    u32 *cs = p.scratch + SC_SMALL; cs[0] = ht; cs[1] = lt; cs[2] = x;
    return arena_mk_pooled(a, NodeOp::BVEXTRACT, span<const u32>(cs, 3ULL), os);
  }
  if (ik == IDX_INT2BV) {
    if (ex0 == 0u || a.sorts[a.nodes[x].sort_id].kind != static_cast<u32>(SortKind::INT)) {
      return err_u(FeErr::TYPE_ERR);
    }
    TRY(auto os, arena_intern_sort(a, SortKind::BV, ex0, 0u));
    TRY(auto wt, arena_mk_int_u64(a, static_cast<u64>(ex0), false));
    return arena_mk_binary(a, NodeOp::INT_TO_BV, wt, x, os);
  }
  u32 xsid = a.nodes[x].sort_id;
  if (a.sorts[xsid].kind != static_cast<u32>(SortKind::BV)) { return err_u(FeErr::TYPE_ERR); }
  u32 xw = a.sorts[xsid].a;
  if (ik == IDX_REPEAT && ex0 == 0u) { return err_u(FeErr::TYPE_ERR); }
  TRY(auto kt, arena_mk_int_u64(a, static_cast<u64>(ex0), false));
  if (ik == IDX_ZEXT || ik == IDX_SEXT) {
    TRY(auto os, arena_intern_sort(a, SortKind::BV, xw + ex0, 0u));
    NodeOp op = (ik == IDX_ZEXT) ? NodeOp::BV_ZERO_EXT : NodeOp::BV_SIGN_EXT;
    return arena_mk_binary(a, op, kt, x, os);
  }
  if (ik == IDX_REPEAT) {
    TRY(auto os, arena_intern_sort(a, SortKind::BV, xw * ex0, 0u));
    return arena_mk_binary(a, NodeOp::BV_REPEAT, kt, x, os);
  }
  return arena_mk_binary(a, ik == IDX_ROTL ? NodeOp::BV_ROT_L : NodeOp::BV_ROT_R, kt, x, xsid);
}

static expected<u32, FeErr> build_bv_op(ParserCtx &p, const u8 *nm, u32 nl,
                                        const u32 *args, u32 na) {
  TermArena &a = *p.arena;
  if (na == 0u) { return ok_u(CPC_NONE_ID); }
  u32 s0 = a.nodes[args[0]].sort_id;
  if (eq6(nm, nl, 'c','o','n','c','a','t') && na >= 2u) {
    u32 acc = args[0]; u32 i = 1u;
    while (i < na) {
      u32 w = a.sorts[a.nodes[acc].sort_id].a + a.sorts[a.nodes[args[i]].sort_id].a;
      TRY(auto ws, arena_intern_sort(a, SortKind::BV, w, 0u));
      TRY(auto nx, arena_mk_binary(a, NodeOp::BVCONCAT, acc, args[i], ws)); acc = nx; i = i + 1u;
    }
    return ok_u(acc);
  }
  if (na == 1u) {
    bool ub = eq_s16(nm, nl, 10u, p8(p4('u','b','v','_'), p4('t','o','_','i')),
                     p8(p4('n','t',0,0), 0u));
    bool sb = eq_s16(nm, nl, 10u, p8(p4('s','b','v','_'), p4('t','o','_','i')),
                     p8(p4('n','t',0,0), 0u));
    if (ub || sb) {
      if (a.sorts[s0].kind != static_cast<u32>(SortKind::BV)) { return err_u(FeErr::TYPE_ERR); }
      return arena_mk_unary(a, ub ? NodeOp::UBV_TO_INT : NodeOp::SBV_TO_INT, args[0], a.sid_int);
    }
  }
  if (na == 3u && eq5(nm, nl, 'b','v','i','t','e')) {
    if (a.sorts[s0].kind != static_cast<u32>(SortKind::BV) || a.sorts[s0].a != 1u ||
        a.nodes[args[1]].sort_id != a.nodes[args[2]].sort_id) {
      return err_u(FeErr::TYPE_ERR);
    }
    TRY_VOID(ensure_tmp_limbs(p, 1u));
    p.tmp_limbs[0] = 1ULL;
    TRY(auto bv1, arena_mk_bv_lit(a, 1u, span<const u64>(p.tmp_limbs, 1ULL)));
    TRY(auto cb, arena_mk_eq(a, args[0], bv1));
    return arena_mk_ite(a, cb, args[1], args[2]);
  }
  if (nl < 4u || nm[0] != 98u || nm[1] != 118u) { return ok_u(CPC_NONE_ID); }
  const u8 *s = nm + 2ULL; u32 sl = nl - 2u;
  if (na == 1u) {
    if (eq3(s, sl, 'n','o','t')) { return arena_mk_unary(a, NodeOp::BVNOT, args[0], s0); }
    if (eq3(s, sl, 'n','e','g')) { return arena_mk_unary(a, NodeOp::BVNEG, args[0], s0); }
    if (eq4(s, sl, 'n','e','g','o')) {
      return arena_mk_unary(a, NodeOp::BVNEGO, args[0], a.sid_bool);
    }
    if (eq4(s, sl, '2','n','a','t')) {
      if (a.sorts[s0].kind != static_cast<u32>(SortKind::BV)) { return err_u(FeErr::TYPE_ERR); }
      return arena_mk_unary(a, NodeOp::UBV_TO_INT, args[0], a.sid_int);
    }
    return ok_u(CPC_NONE_ID);
  }
  if (eq4(s, sl, 'c','o','m','p')) {
    TRY(auto b1, arena_intern_sort(a, SortKind::BV, 1u, 0u));
    return arena_mk_binary(a, NodeOp::BVCOMP, args[0], args[1], b1);
  }
  NodeOp op = NodeOp::SYM_REF; u32 rs = s0;
  if (eq3(s, sl, 'a','n','d')) { op = NodeOp::BVAND; }
  else if (eq2(s, sl, 'o','r')) { op = NodeOp::BVOR; }
  else if (eq3(s, sl, 'x','o','r')) { op = NodeOp::BVXOR; }
  else if (eq4(s, sl, 'n','a','n','d')) { op = NodeOp::BVNAND; }
  else if (eq3(s, sl, 'n','o','r')) { op = NodeOp::BVNOR; }
  else if (eq4(s, sl, 'x','n','o','r')) { op = NodeOp::BVXNOR; }
  else if (eq3(s, sl, 'a','d','d')) { op = NodeOp::BVADD; }
  else if (eq3(s, sl, 's','u','b')) { op = NodeOp::BVSUB; }
  else if (eq3(s, sl, 'm','u','l')) { op = NodeOp::BVMUL; }
  else if (eq4(s, sl, 'u','d','i','v')) { op = NodeOp::BVUDIV; }
  else if (eq4(s, sl, 'u','r','e','m')) { op = NodeOp::BVUREM; }
  else if (eq4(s, sl, 's','d','i','v')) { op = NodeOp::BVSDIV; }
  else if (eq4(s, sl, 's','r','e','m')) { op = NodeOp::BVSREM; }
  else if (eq4(s, sl, 's','m','o','d')) { op = NodeOp::BVSMOD; }
  else if (eq3(s, sl, 's','h','l')) { op = NodeOp::BVSHL; }
  else if (eq4(s, sl, 'l','s','h','r')) { op = NodeOp::BVLSHR; }
  else if (eq4(s, sl, 'a','s','h','r')) { op = NodeOp::BVASHR; }
  else {
    rs = a.sid_bool;
    if (eq3(s, sl, 'u','l','t')) { op = NodeOp::BVULT; }
    else if (eq3(s, sl, 'u','l','e')) { op = NodeOp::BVULE; }
    else if (eq3(s, sl, 'u','g','t')) { op = NodeOp::BVUGT; }
    else if (eq3(s, sl, 'u','g','e')) { op = NodeOp::BVUGE; }
    else if (eq3(s, sl, 's','l','t')) { op = NodeOp::BVSLT; }
    else if (eq3(s, sl, 's','l','e')) { op = NodeOp::BVSLE; }
    else if (eq3(s, sl, 's','g','t')) { op = NodeOp::BVSGT; }
    else if (eq3(s, sl, 's','g','e')) { op = NodeOp::BVSGE; }
    else if (eq5(s, sl, 'u','a','d','d','o')) { op = NodeOp::BVUADDO; }
    else if (eq5(s, sl, 's','a','d','d','o')) { op = NodeOp::BVSADDO; }
    else if (eq5(s, sl, 'u','m','u','l','o')) { op = NodeOp::BVUMULO; }
    else if (eq5(s, sl, 's','m','u','l','o')) { op = NodeOp::BVSMULO; }
    else if (eq5(s, sl, 'u','s','u','b','o')) { op = NodeOp::BVUSUBO; }
    else if (eq5(s, sl, 's','s','u','b','o')) { op = NodeOp::BVSSUBO; }
    else if (eq5(s, sl, 's','d','i','v','o')) { op = NodeOp::BVSDIVO; }
  }
  if (op == NodeOp::SYM_REF) { return ok_u(CPC_NONE_ID); }
  if (rs == a.sid_bool) { return arena_mk_binary(a, op, args[0], args[1], a.sid_bool); }
  u32 acc = args[0]; u32 i = 1u;
  while (i < na) { TRY(auto nx, arena_mk_binary(a, op, acc, args[i], rs)); acc = nx; i = i + 1u; }
  return ok_u(acc);
}

static expected<u32, FeErr> promote_args_real(ParserCtx &p, u32 *args, u32 na, bool force) {
  TermArena &a = *p.arena;
  bool is_r = force; u32 i = 0u;
  while (i < na) { if (a.nodes[args[i]].sort_id == a.sid_real) { is_r = true; } i = i + 1u; }
  if (is_r) {
    i = 0u;
    while (i < na) { TRY(auto pr, promote_real(p, args[i])); args[i] = pr; i = i + 1u; }
  }
  return ok_u(is_r ? 1u : 0u);
}

static expected<u32, FeErr> chain_rel(TermArena &a, NodeOp op, const u32 *args, u32 na) {
  if (na == 2u) { return arena_mk_binary(a, op, args[0], args[1], a.sid_bool); }
  u32 acc = a.tid_true; u32 i = 0u;
  while (i + 1u < na) {
    TRY(auto cmp, arena_mk_binary(a, op, args[i], args[i + 1u], a.sid_bool));
    if (i == 0u) { acc = cmp; }
    else { TRY(auto nx, arena_mk_binary(a, NodeOp::AND, acc, cmp, a.sid_bool)); acc = nx; }
    i = i + 1u;
  }
  return ok_u(acc);
}

struct LitVal { u64 num; u64 den; u32 ok; u32 neg; };

static LitVal mk_lit_val(u64 num, u64 den, u32 ok, u32 neg) {
  LitVal v; v.num = num; v.den = den; v.ok = ok; v.neg = neg; return v;
}

static LitVal decode_real_u64(TermArena const &a, u32 tid) {
  if (node_op(a.nodes[tid]) != NodeOp::REAL_LIT) { return mk_lit_val(0ULL, 1ULL, 0u, 0u); }
  u32 a1 = a.nodes[tid].a1;
  if (a1 == 0u) { return mk_lit_val(0ULL, 1ULL, 1u, 0u); }
  if (a1 == 3u) {
    u32 a0 = a.nodes[tid].a0; u64 hdr = a.lits[a0];
    return mk_lit_val(a.lits[a0 + 1u], a.lits[a0 + 2u], 1u, ((hdr & 1ULL) != 0ULL) ? 1u : 0u);
  }
  return mk_lit_val(0ULL, 1ULL, 0u, 0u);
}

static LitVal decode_int_u64(TermArena const &a, u32 tid) {
  NodeOp op = node_op(a.nodes[tid]);
  if (op != NodeOp::INT_POS && op != NodeOp::INT_NEG) { return mk_lit_val(0ULL, 1ULL, 0u, 0u); }
  u32 a1 = a.nodes[tid].a1;
  if (a1 == 0u) { return mk_lit_val(0ULL, 1ULL, 1u, 0u); }
  if (a1 == 1u) {
    return mk_lit_val(a.lits[a.nodes[tid].a0], 1ULL, 1u, (op == NodeOp::INT_NEG) ? 1u : 0u);
  }
  return mk_lit_val(0ULL, 1ULL, 0u, 0u);
}

static expected<u32, FeErr> fold_real_muldiv(TermArena &a, u32 t0, u32 t1, bool is_div) {
  LitVal v1 = decode_real_u64(a, t1);
  if (is_div && (v1.ok == 0u || v1.num == 0ULL)) {
    return arena_mk_binary(a, NodeOp::REAL_DIV, t0, t1, a.sid_real);
  }
  if (v1.ok != 0u) {
    u64 p1 = is_div ? v1.den : v1.num; u64 q1 = is_div ? v1.num : v1.den;
    LitVal v0 = decode_real_u64(a, t0);
    if (v0.ok != 0u) {
      if (v0.num == 0ULL || p1 == 0ULL) { return arena_mk_real_lit(a, false, 0ULL, 1ULL); }
      u64 g1 = gcd_u64(v0.num, q1); u64 g2 = gcd_u64(p1, v0.den);
      u64 ap = v0.num / g1; u64 aq = v0.den / g2; u64 bp = p1 / g2; u64 bq = q1 / g1;
      if (ap <= 0xFFFFFFFFFFFFFFFFULL / bp && aq <= 0xFFFFFFFFFFFFFFFFULL / bq) {
        return arena_mk_real_lit(a, v0.neg != v1.neg, ap * bp, aq * bq);
      }
    }
    if (is_div) {
      TRY(auto inv, arena_mk_real_lit(a, v1.neg != 0u, p1, q1));
      return arena_mk_binary(a, NodeOp::REAL_MUL, t0, inv, a.sid_real);
    }
  }
  return arena_mk_binary(a, NodeOp::REAL_MUL, t0, t1, a.sid_real);
}

static expected<u32, FeErr> fold_real_addsub(TermArena &a, u32 t0, u32 t1, bool is_sub) {
  LitVal v0 = decode_real_u64(a, t0); LitVal v1 = decode_real_u64(a, t1);
  if (v0.ok != 0u && v1.ok != 0u) {
    u32 n1 = (is_sub && v1.num != 0ULL) ? (1u - v1.neg) : v1.neg;
    if (v0.num == 0ULL) {
      return (v1.num == 0ULL) ? ok_u(t0) : arena_mk_real_lit(a, n1 != 0u, v1.num, v1.den);
    }
    if (v1.num == 0ULL) { return ok_u(t0); }
    u64 g = gcd_u64(v0.den, v1.den); u64 dq0 = v0.den / g; u64 dq1 = v1.den / g;
    if (dq0 <= 0xFFFFFFFFFFFFFFFFULL / v1.den && v0.num <= 0xFFFFFFFFFFFFFFFFULL / dq1 &&
        v1.num <= 0xFFFFFFFFFFFFFFFFULL / dq0) {
      u64 den = dq0 * v1.den; u64 m0 = v0.num * dq1; u64 m1 = v1.num * dq0;
      if (v0.neg == n1) {
        if (m0 <= 0xFFFFFFFFFFFFFFFFULL - m1) {
          return arena_mk_real_lit(a, v0.neg != 0u, m0 + m1, den);
        }
      } else if (m0 >= m1) {
        return arena_mk_real_lit(a, v0.neg != 0u, m0 - m1, den);
      } else {
        return arena_mk_real_lit(a, n1 != 0u, m1 - m0, den);
      }
    }
  }
  return arena_mk_binary(a, is_sub ? NodeOp::REAL_SUB : NodeOp::REAL_ADD, t0, t1, a.sid_real);
}

static expected<u32, FeErr> fold_arith_bin(TermArena &a, NodeOp bop, u32 t0, u32 t1, bool is_r) {
  if (is_r) {
    if (bop == NodeOp::REAL_MUL || bop == NodeOp::REAL_DIV) {
      return fold_real_muldiv(a, t0, t1, bop == NodeOp::REAL_DIV);
    }
    return fold_real_addsub(a, t0, t1, bop == NodeOp::REAL_SUB);
  }
  LitVal v0 = decode_int_u64(a, t0); LitVal v1 = decode_int_u64(a, t1);
  if (v0.ok != 0u && v1.ok != 0u) {
    if (bop == NodeOp::INT_MUL) {
      if (v0.num == 0ULL || v1.num == 0ULL) { return arena_mk_int_u64(a, 0ULL, false); }
      if (v0.num <= 0xFFFFFFFFFFFFFFFFULL / v1.num) {
        return arena_mk_int_u64(a, v0.num * v1.num, v0.neg != v1.neg);
      }
    } else {
      u32 n1 = (bop == NodeOp::INT_SUB && v1.num != 0ULL) ? (1u - v1.neg) : v1.neg;
      if (v0.neg == n1) {
        if (v0.num <= 0xFFFFFFFFFFFFFFFFULL - v1.num) {
          return arena_mk_int_u64(a, v0.num + v1.num, v0.neg != 0u);
        }
      } else if (v0.num >= v1.num) {
        return arena_mk_int_u64(a, v0.num - v1.num, v0.neg != 0u);
      } else {
        return arena_mk_int_u64(a, v1.num - v0.num, n1 != 0u);
      }
    }
  }
  return arena_mk_binary(a, bop, t0, t1, a.sid_int);
}

static expected<u32, FeErr> build_app(ParserCtx &p, u32 hstr, u32 want_ret,
                                      u32 *args, u32 na) {
  TermArena &a = *p.arena;
  const u8 *nm = a.strs->bytes + a.strs->id_off[hstr];
  u32 nl = a.strs->id_len[hstr];

  if (eq3(nm, nl, 'n','o','t') && na == 1u) { return arena_mk_not(a, args[0]); }
  if (eq3(nm, nl, 'a','n','d') || eq2(nm, nl, 'o','r')) {
    bool is_and = (nl == 3u);
    if (na == 0u) { return ok_u(is_and ? a.tid_true : a.tid_false); }
    if (na == 1u) { return ok_u(args[0]); }
    span<const u32> sp(args, static_cast<u64>(na));
    return arena_mk_node(a, is_and ? NodeOp::AND : NodeOp::OR, sp, a.sid_bool);
  }
  if (eq3(nm, nl, 'x','o','r') && na >= 2u) {
    u32 acc = args[0]; u32 i = 1u;
    while (i < na) {
      TRY(auto nx, arena_mk_binary(a, NodeOp::XOR, acc, args[i], a.sid_bool));
      acc = nx; i = i + 1u;
    }
    return ok_u(acc);
  }
  if (eq2(nm, nl, '=','>') && na >= 2u) {
    u32 acc = args[na - 1u]; u32 i = na - 1u;
    while (i > 0u) {
      i = i - 1u;
      TRY(auto nx, arena_mk_binary(a, NodeOp::IMPLIES, args[i], acc, a.sid_bool));
      acc = nx;
    }
    return ok_u(acc);
  }
  if (eq1(nm, nl, '=') && na >= 2u) {
    TRY(auto _, promote_args_real(p, args, na, false));
    return chain_rel(a, NodeOp::EQ, args, na);
  }
  if (eq8(nm, nl, 'd','i','s','t','i','n','c','t')) {
    if (na < 2u) { return ok_u(a.tid_true); }
    TRY(auto _, promote_args_real(p, args, na, false));
    span<const u32> sp(args, static_cast<u64>(na));
    return arena_mk_node(a, NodeOp::DISTINCT, sp, a.sid_bool);
  }
  if (eq3(nm, nl, 'i','t','e') && na == 3u) {
    u32 t1 = args[1]; u32 t2 = args[2];
    if (a.nodes[t1].sort_id != a.nodes[t2].sort_id &&
        (a.nodes[t1].sort_id == a.sid_real || a.nodes[t2].sort_id == a.sid_real)) {
      TRY(auto p1, promote_real(p, t1)); TRY(auto p2, promote_real(p, t2)); t1 = p1; t2 = p2;
    }
    return arena_mk_ite(a, args[0], t1, t2);
  }
  if ((eq1(nm, nl, '+') || eq1(nm, nl, '-') || eq1(nm, nl, '*') || eq1(nm, nl, '/')) && na >= 1u) {
    TRY(auto rf, promote_args_real(p, args, na, eq1(nm, nl, '/')));
    bool is_r = (rf != 0u); u32 rs = is_r ? a.sid_real : a.sid_int;
    if (na == 1u && eq1(nm, nl, '-')) {
      if (!is_r && (node_op(a.nodes[args[0]]) == NodeOp::INT_POS ||
                    node_op(a.nodes[args[0]]) == NodeOp::INT_NEG)) {
        bool was_neg = (node_op(a.nodes[args[0]]) == NodeOp::INT_NEG);
        u32 loff = a.nodes[args[0]].a0; u32 ln = a.nodes[args[0]].a1;
        TRY_VOID(ensure_tmp_limbs(p, ln));
        u32 k = 0u;
        while (k < ln) { p.tmp_limbs[k] = a.lits[loff + k]; k = k + 1u; }
        return arena_mk_int_lit(a, !was_neg, span<const u64>(p.tmp_limbs, static_cast<u64>(ln)));
      }
      if (is_r) {
        LitVal rv = decode_real_u64(a, args[0]);
        if (rv.ok != 0u) {
          return (rv.num == 0ULL) ? ok_u(args[0])
                                  : arena_mk_real_lit(a, rv.neg == 0u, rv.num, rv.den);
        }
      }
      return arena_mk_unary(a, is_r ? NodeOp::REAL_NEG_OP : NodeOp::INT_NEG_OP, args[0], rs);
    }
    if (na == 1u) { return ok_u(args[0]); }
    NodeOp bop = eq1(nm, nl, '+') ? (is_r ? NodeOp::REAL_ADD : NodeOp::INT_ADD)
               : (eq1(nm, nl, '-') ? (is_r ? NodeOp::REAL_SUB : NodeOp::INT_SUB)
               : (eq1(nm, nl, '*') ? (is_r ? NodeOp::REAL_MUL : NodeOp::INT_MUL)
                                   : NodeOp::REAL_DIV));
    u32 acc = args[0]; u32 i = 1u;
    while (i < na) {
      TRY(auto nx, fold_arith_bin(a, bop, acc, args[i], is_r)); acc = nx; i = i + 1u;
    }
    return ok_u(acc);
  }
  if (eq3(nm, nl, 'd','i','v') && na == 2u) {
    return arena_mk_binary(a, NodeOp::INT_DIV, args[0], args[1], a.sid_int);
  }
  if (eq3(nm, nl, 'm','o','d') && na == 2u) {
    return arena_mk_binary(a, NodeOp::INT_MOD, args[0], args[1], a.sid_int);
  }
  if (eq3(nm, nl, 'a','b','s') && na == 1u) {
    bool is_r = a.nodes[args[0]].sort_id == a.sid_real;
    if (is_r) {
      LitVal rv = decode_real_u64(a, args[0]);
      if (rv.ok != 0u) { return arena_mk_real_lit(a, false, rv.num, rv.den); }
    }
    return arena_mk_unary(a, is_r ? NodeOp::REAL_ABS : NodeOp::INT_ABS,
                          args[0], is_r ? a.sid_real : a.sid_int);
  }
  if ((eq2(nm, nl, '<','=') || eq1(nm, nl, '<') ||
       eq2(nm, nl, '>','=') || eq1(nm, nl, '>')) && na >= 2u) {
    TRY(auto rf, promote_args_real(p, args, na, false));
    bool is_r = (rf != 0u);
    NodeOp rop = eq2(nm, nl, '<','=') ? (is_r ? NodeOp::REAL_LE : NodeOp::INT_LE)
               : (eq1(nm, nl, '<')    ? (is_r ? NodeOp::REAL_LT : NodeOp::INT_LT)
               : (eq2(nm, nl, '>','=') ? (is_r ? NodeOp::REAL_GE : NodeOp::INT_GE)
                                       : (is_r ? NodeOp::REAL_GT : NodeOp::INT_GT)));
    return chain_rel(a, rop, args, na);
  }
  if (eq7(nm, nl, 't','o','_','r','e','a','l') && na == 1u) {
    NodeOp sop = node_op(a.nodes[args[0]]);
    if (sop == NodeOp::INT_POS || sop == NodeOp::INT_NEG) { return promote_real(p, args[0]); }
    return arena_mk_unary(a, NodeOp::TO_REAL, args[0], a.sid_real);
  }
  if (eq6(nm, nl, 't','o','_','i','n','t') && na == 1u) {
    return arena_mk_unary(a, NodeOp::TO_INT, args[0], a.sid_int);
  }
  if (eq6(nm, nl, 'i','s','_','i','n','t') && na == 1u) {
    return arena_mk_unary(a, NodeOp::IS_INT, args[0], a.sid_bool);
  }
  if (eq6(nm, nl, 's','e','l','e','c','t') && na == 2u) {
    u32 asid = a.nodes[args[0]].sort_id;
    if (a.sorts[asid].kind != static_cast<u32>(SortKind::ARRAY)) { return err_u(FeErr::TYPE_ERR); }
    return arena_mk_binary(a, NodeOp::ARRAY_SELECT, args[0], args[1], a.sorts[asid].b);
  }
  if (eq5(nm, nl, 's','t','o','r','e') && na == 3u) {
    u32 asid = a.nodes[args[0]].sort_id;
    if (a.sorts[asid].kind != static_cast<u32>(SortKind::ARRAY)) { return err_u(FeErr::TYPE_ERR); }
    return arena_mk_pooled(a, NodeOp::ARRAY_STORE, span<const u32>(args, 3ULL), asid);
  }
  TRY(auto bv_r, build_bv_op(p, nm, nl, args, na));
  if (bv_r != CPC_NONE_ID) { return ok_u(bv_r); }
  auto bidx = pctx_find_sym(p, hstr, args, na, want_ret);
  if (!bidx.has_value()) {
    if (na == 1u && nl > 3u && nm[0] == 105u && nm[1] == 115u && nm[2] == 45u) {
      auto cs = str_pool_find(*a.strs, nm + 3ULL, nl - 3u);
      if (cs.has_value()) {
        auto cb = pctx_find_sym(p, cs.value_unchecked(), nullptr, 0u, a.nodes[args[0]].sort_id);
        if (cb.has_value() && p.syms[cb.value_unchecked()].kind == 2u) {
          return arena_mk_dt_tester(a, args[0], p.syms[cb.value_unchecked()].sym_id);
        }
      }
    }
    return err_u(FeErr::UNDEF_SYM);
  }
  u32 bi = bidx.value_unchecked(); u32 di = p.syms[bi].def_idx;
  if (di != CPC_NONE_ID) {
    if (p.defs[di].n_params != na) { return err_u(FeErr::TYPE_ERR); }
    return arena_subst_dag(a, p.defs[di].body_tid, p.def_params + p.defs[di].param_off, args, na);
  }
  return arena_mk_sym_app(a, p.syms[bi].sym_id, span<const u32>(args, static_cast<u64>(na)));
}

static expected<void, FeErr> ensure_term_stacks(ParserCtx &p, u32 nf, u32 na, u32 nlv) {
  C0Heap *h = p.arena->bump->heap;
  u64 qf = grow_pages(h, reinterpret_cast<u64>(p.frames), &p.cap_frames, nf + 2u, 24ULL);
  u64 qa = grow_pages(h, reinterpret_cast<u64>(p.arg_stk), &p.cap_args, na + 8u, 4ULL);
  u64 ql = grow_pages(h, reinterpret_cast<u64>(p.let_vars), &p.cap_let_vars, nlv + 4u, 4ULL);
  if (qf == 0ULL || qa == 0ULL || ql == 0ULL) { return err_v(FeErr::OOM); }
  p.frames = reinterpret_cast<ParseFrame *>(qf); p.arg_stk = reinterpret_cast<u32 *>(qa);
  p.let_vars = reinterpret_cast<u32 *>(ql); return ok_v();
}

static inline void set_frame(ParserCtx &p, u32 idx, u32 kind, u32 hs,
                             u32 ab, u32 e0, u32 e1, u32 sm) {
  p.frames[idx].kind = kind;   p.frames[idx].head_str = hs; p.frames[idx].arg_base = ab;
  p.frames[idx].extra0 = e0;   p.frames[idx].extra1 = e1;   p.frames[idx].scope_mark = sm;
}

static expected<u32, FeErr> parse_neg_lit(ParserCtx &p, u32 off, u32 sl) {
  TermArena &a = *p.arena; const u8 *sp = p.lex.src + off;
  if (sl < 2u || sp[0] != 45u || !is_dig(sp[1])) { return err_u(FeErr::UNDEF_SYM); }
  u32 k = 1u; u32 dots = 0u; u32 dpos = 0u;
  while (k < sl) {
    if (sp[k] == 46u) { if (dots > 0u) { return err_u(FeErr::UNDEF_SYM); } dots = 1u; dpos = k; }
    else if (!is_dig(sp[k])) { return err_u(FeErr::UNDEF_SYM); }
    k = k + 1u;
  }
  if (dots != 0u && dpos + 1u >= sl) { return err_u(FeErr::UNDEF_SYM); }
  if (dots == 0u) {
    TRY(auto nl, parse_dec_limbs(p, off + 1u, sl - 1u, 0u));
    return arena_mk_int_lit(a, true, span<const u64>(p.tmp_limbs, nl));
  }
  TRY(auto dt, parse_dec_lit(p, off + 1u, sl - 1u));
  LitVal rv = decode_real_u64(a, dt);
  if (rv.ok != 0u) {
    return (rv.num == 0ULL) ? ok_u(dt) : arena_mk_real_lit(a, true, rv.num, rv.den);
  }
  return arena_mk_unary(a, NodeOp::REAL_NEG_OP, dt, a.sid_real);
}

static expected<u32, FeErr> parse_term(ParserCtx &p) {
  TermArena &a = *p.arena;
  u32 nf = 0u; u32 na = 0u; u32 nlv = 0u; u32 val = 0u;
  while (true) {
    TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
    u32 tk = lex_next(p.lex); bool hv = false;
    if (tk == TK_NUM) {
      TRY(auto t, parse_num_lit(p, p.lex.tok_off, p.lex.tok_len)); val = t; hv = true;
    } else if (tk == TK_DEC) {
      TRY(auto t, parse_dec_lit(p, p.lex.tok_off, p.lex.tok_len)); val = t; hv = true;
    } else if (tk == TK_HEX || tk == TK_BIN) {
      TRY(auto t, parse_bv_radix(p, p.lex.tok_off, p.lex.tok_len, tk == TK_HEX));
      val = t; hv = true;
    } else if (tk == TK_STR) {
      TRY(auto t, arena_mk_str_lit(a, p.lex.src + p.lex.tok_off, p.lex.tok_len));
      val = t; hv = true;
    } else if (tk == TK_SYM) {
      const u8 *sp = p.lex.src + p.lex.tok_off; u32 sl = p.lex.tok_len;
      if (eq4(sp, sl, 't','r','u','e')) { val = a.tid_true; hv = true; }
      else if (eq5(sp, sl, 'f','a','l','s','e')) { val = a.tid_false; hv = true; }
      else {
        TRY(auto sstr, str_pool_intern(*a.strs, sp, sl));
        auto loc = pctx_find_loc(p, sstr);
        if (loc.has_value()) { val = loc.value_unchecked(); hv = true; }
        else {
          auto sb = pctx_find_sym(p, sstr, nullptr, 0u, CPC_NONE_ID);
          if (!sb.has_value()) {
            TRY(auto nt, parse_neg_lit(p, p.lex.tok_off, sl)); val = nt; hv = true;
          } else {
            u32 bi = sb.value_unchecked();
            if (p.syms[bi].def_idx != CPC_NONE_ID) { val = p.defs[p.syms[bi].def_idx].body_tid; }
            else { TRY(auto sr, arena_mk_sym_ref(a, p.syms[bi].sym_id)); val = sr; }
            hv = true;
          }
        }
      }
    } else if (tk == TK_LP) {
      u32 hk = lex_next(p.lex);
      if (hk == TK_LP) {
        if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
        const u8 *subp = p.lex.src + p.lex.tok_off; u32 subl = p.lex.tok_len;
        if (eq1(subp, subl, '_')) {
          if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
          const u8 *op_p = p.lex.src + p.lex.tok_off; u32 op_l = p.lex.tok_len;
          u32 ik = 0u; u32 ex0 = 0u; u32 ex1 = 0u;
          if (eq2(op_p, op_l, 'i','s')) {
            ik = IDX_IS;
            if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
            TRY(auto cs, str_pool_intern(*a.strs, p.lex.src + p.lex.tok_off, p.lex.tok_len));
            auto cb = pctx_find_sym(p, cs, nullptr, 0u, CPC_NONE_ID);
            if (!cb.has_value()) { return err_u(FeErr::UNDEF_SYM); }
            ex0 = cs;
          } else if (eq7(op_p, op_l, 'e','x','t','r','a','c','t')) {
            ik = IDX_EXTRACT;
            lex_next(p.lex); TRY(auto hi, parse_u32_cur(p));
            lex_next(p.lex); TRY(auto lo, parse_u32_cur(p)); ex0 = hi; ex1 = lo;
          } else {
            if (eq_s16(op_p, op_l, 11u, p8(p4('z','e','r','o'), p4('_','e','x','t')),
                       p8(p4('e','n','d',0), 0u))) { ik = IDX_ZEXT; }
            else if (eq_s16(op_p, op_l, 11u, p8(p4('s','i','g','n'), p4('_','e','x','t')),
                            p8(p4('e','n','d',0), 0u))) { ik = IDX_SEXT; }
            else if (eq6(op_p, op_l, 'r','e','p','e','a','t')) { ik = IDX_REPEAT; }
            else if (eq_s16(op_p, op_l, 11u, p8(p4('r','o','t','a'), p4('t','e','_','l')),
                            p8(p4('e','f','t',0), 0u))) { ik = IDX_ROTL; }
            else if (eq_s16(op_p, op_l, 12u, p8(p4('r','o','t','a'), p4('t','e','_','r')),
                            p8(p4('i','g','h','t'), 0u))) { ik = IDX_ROTR; }
            else if (eq6(op_p, op_l, 'i','n','t','2','b','v')) { ik = IDX_INT2BV; }
            else if (eq_s16(op_p, op_l, 9u, p8(p4('d','i','v','i'), p4('s','i','b','l')),
                            p8(p4('e',0,0,0), 0u))) { ik = IDX_DIVISIBLE; }
            else { return err_u(FeErr::UNSUPPORTED); }
            lex_next(p.lex); TRY(auto k0, parse_u32_cur(p)); ex0 = k0;
          }
          if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
          set_frame(p, nf, FR_INDEXED, ik, na, ex0, ex1, p.n_locs); nf = nf + 1u;
        } else if (eq2(subp, subl, 'a','s')) {
          if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
          u32 ioff = p.lex.tok_off; u32 ilen = p.lex.tok_len;
          TRY(auto as_sid, parse_sort(p));
          if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
          if (eq5(p.lex.src + ioff, ilen, 'c','o','n','s','t')) {
            set_frame(p, nf, FR_AS_CONST, as_sid, na, 0u, 0u, p.n_locs); nf = nf + 1u;
          } else {
            TRY(auto hs, str_pool_intern(*a.strs, p.lex.src + ioff, ilen));
            set_frame(p, nf, FR_APP, hs, na, as_sid, 0u, p.n_locs); nf = nf + 1u;
          }
        } else { return err_u(FeErr::SYNTAX); }
      } else if (hk == TK_SYM) {
        const u8 *hp = p.lex.src + p.lex.tok_off; u32 hl = p.lex.tok_len;
        if (eq1(hp, hl, '!')) {
          if (lex_peek(p.lex) == TK_RP) { return err_u(FeErr::SYNTAX); }
          set_frame(p, nf, FR_ANNOT, 0u, na, 0u, 0u, p.n_locs); nf = nf + 1u;
        } else if (eq5(hp, hl, 'm','a','t','c','h') || eq6(hp, hl, 'l','a','m','b','d','a')) {
          return err_u(FeErr::UNSUPPORTED);
        } else if (eq1(hp, hl, '_')) {
          if (lex_next(p.lex) != TK_SYM || p.lex.tok_len < 3u ||
              p.lex.src[p.lex.tok_off] != 98u || p.lex.src[p.lex.tok_off + 1u] != 118u) {
            return err_u(FeErr::SYNTAX);
          }
          u32 boff = p.lex.tok_off + 2u; u32 blen = p.lex.tok_len - 2u;
          lex_next(p.lex); TRY(auto w, parse_u32_cur(p));
          if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
          u32 bw = (w + 63u) / 64u;
          TRY_VOID(ensure_tmp_limbs(p, bw));
          TRY(auto want, parse_dec_limbs(p, boff, blen, bw));
          TRY(auto bvt, arena_mk_bv_lit(a, w, span<const u64>(p.tmp_limbs, want)));
          val = bvt; hv = true;
        } else if (eq2(hp, hl, 'a','s')) {
          if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
          u32 ioff = p.lex.tok_off; u32 ilen = p.lex.tok_len;
          TRY(auto as_sid, parse_sort(p));
          if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
          TRY(auto nms, str_pool_intern(*a.strs, p.lex.src + ioff, ilen));
          auto sb = pctx_find_sym(p, nms, nullptr, 0u, as_sid);
          if (!sb.has_value()) { return err_u(FeErr::UNDEF_SYM); }
          TRY(auto sr, arena_mk_sym_ref(a, p.syms[sb.value_unchecked()].sym_id));
          val = sr; hv = true;
        } else if (eq3(hp, hl, 'l','e','t')) {
          if (lex_next(p.lex) != TK_LP) { return err_u(FeErr::SYNTAX); }
          u32 smark = p.n_locs;
          if (lex_peek(p.lex) == TK_RP) {
            lex_next(p.lex); set_frame(p, nf, FR_LET_BODY, 0u, na, nlv, 0u, smark); nf = nf + 1u;
          } else {
            if (lex_next(p.lex) != TK_LP || lex_next(p.lex) != TK_SYM) {
              return err_u(FeErr::SYNTAX);
            }
            TRY(auto vs, str_pool_intern(*a.strs, p.lex.src + p.lex.tok_off, p.lex.tok_len));
            set_frame(p, nf, FR_LET_BINDS, 0u, na, nlv, 0u, smark); nf = nf + 1u;
            p.let_vars[nlv] = vs; nlv = nlv + 1u;
          }
        } else if (eq6(hp, hl, 'f','o','r','a','l','l') || eq6(hp, hl, 'e','x','i','s','t','s')) {
          u32 is_ex = eq6(hp, hl, 'e','x','i','s','t','s') ? 1u : 0u;
          if (lex_next(p.lex) != TK_LP) { return err_u(FeErr::SYNTAX); }
          u32 smark = p.n_locs; u32 abase = na; u32 pat_mark = a.n_patterns;
          while (lex_peek(p.lex) != TK_RP) {
            if (lex_next(p.lex) != TK_LP || lex_next(p.lex) != TK_SYM) {
              return err_u(FeErr::SYNTAX);
            }
            TRY(auto vs, str_pool_intern(*a.strs, p.lex.src + p.lex.tok_off, p.lex.tok_len));
            TRY(auto vsort, parse_sort(p));
            if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
            span<const u32> emp(nullptr, 0ULL);
            TRY(auto vsym, arena_add_sym(a, SymKind::VAR, vs, vsort, emp));
            TRY(auto vref, arena_mk_sym_ref(a, vsym));
            TRY_VOID(pctx_push_loc(p, vs, vref));
            TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
            p.arg_stk[na] = vref; na = na + 1u;
          }
          lex_next(p.lex); set_frame(p, nf, FR_QUANT_BODY, is_ex, abase, pat_mark, 0u, smark);
          nf = nf + 1u;
        } else {
          TRY(auto hs, str_pool_intern(*a.strs, hp, hl));
          if (lex_peek(p.lex) == TK_RP) {
            lex_next(p.lex);
            TRY(auto r0, build_app(p, hs, CPC_NONE_ID, p.arg_stk + na, 0u)); val = r0; hv = true;
          } else { set_frame(p, nf, FR_APP, hs, na, CPC_NONE_ID, 0u, p.n_locs); nf = nf + 1u; }
        }
      } else { return err_u(FeErr::SYNTAX); }
    } else { return err_u(FeErr::SYNTAX); }
    while (hv) {
      if (nf == 0u) { return ok_u(val); }
      u32 top = nf - 1u; u32 fk = p.frames[top].kind;
      if (fk == FR_ANNOT) {
        u32 ab = p.frames[top].arg_base;
        if (p.frames[top].extra0 == 1u) {
          TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
          p.arg_stk[na] = val; na = na + 1u;
          if (lex_peek(p.lex) != TK_RP) { hv = false; break; }
          lex_next(p.lex);
          u32 body_tid = p.arg_stk[ab];
          u32 n_pats = na - (ab + 1u);
          TRY_VOID(arena_add_pattern(a, body_tid,
                                     span<const u32>(p.arg_stk + ab + 1u,
                                                     static_cast<u64>(n_pats))));
          val = body_tid; na = ab;
          p.frames[top].extra0 = 0u;
          continue;
        }
        TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
        p.arg_stk[ab] = val; na = ab + 1u;
        bool enter_pat = false;
        while (lex_peek(p.lex) != TK_RP) {
          if (lex_next(p.lex) != TK_KW) { return err_u(FeErr::SYNTAX); }
          const u8 *kp = p.lex.src + p.lex.tok_off; u32 kl = p.lex.tok_len;
          p.frames[top].extra1 = p.frames[top].extra1 + 1u;
          if (eq8(kp, kl, ':','p','a','t','t','e','r','n')) {
            if (lex_next(p.lex) != TK_LP || lex_peek(p.lex) == TK_RP) {
              return err_u(FeErr::SYNTAX);
            }
            p.frames[top].extra0 = 1u;
            enter_pat = true;
            break;
          } else if (eq6(kp, kl, ':','n','a','m','e','d')) {
            TRY(auto nstr, expect_sym_intern(p));
            TRY_VOID(arena_add_named(a, nstr, val));
            if (p.n_locs == 0u && !pctx_find_sym(p, nstr, nullptr, 0u, CPC_NONE_ID).has_value()) {
              TRY_VOID(pctx_add_def0(p, nstr, a.nodes[val].sort_id, val));
            }
          } else {
            u32 pk = lex_peek(p.lex);
            if (pk == TK_EOF || pk == TK_ERR) { return err_u(FeErr::SYNTAX); }
            if (pk != TK_RP && pk != TK_KW) { TRY_VOID(skip_balanced(p.lex, 0u)); }
          }
        }
        if (enter_pat) { hv = false; break; }
        if (p.frames[top].extra1 == 0u) { return err_u(FeErr::SYNTAX); }
        lex_next(p.lex); val = p.arg_stk[ab]; na = ab; nf = top;
      } else if (fk == FR_LET_BINDS) {
        TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
        p.arg_stk[na] = val; na = na + 1u;
        if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
        if (lex_peek(p.lex) == TK_RP) {
          lex_next(p.lex);
          u32 ab = p.frames[top].arg_base; u32 vb = p.frames[top].extra0;
          u32 cnt = na - ab; u32 j = 0u;
          while (j < cnt) {
            TRY_VOID(pctx_push_loc(p, p.let_vars[vb + j], p.arg_stk[ab + j])); j = j + 1u;
          }
          na = ab; nlv = vb; p.frames[top].kind = FR_LET_BODY; hv = false; break;
        }
        if (lex_next(p.lex) != TK_LP || lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
        TRY(auto vs, str_pool_intern(*a.strs, p.lex.src + p.lex.tok_off, p.lex.tok_len));
        TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
        p.let_vars[nlv] = vs; nlv = nlv + 1u; hv = false; break;
      } else if (fk == FR_LET_BODY) {
        if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
        pctx_shrink_locs(p, p.frames[top].scope_mark); nf = top;
      } else if (fk == FR_QUANT_BODY) {
        if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
        pctx_shrink_locs(p, p.frames[top].scope_mark); u32 ab = p.frames[top].arg_base;
        u32 pat_mark = p.frames[top].extra0;
        if (na == ab) { nf = top; } else {
          u32 body_tid = val;
          if (a.nodes[body_tid].sort_id != a.sid_bool) { return err_u(FeErr::TYPE_ERR); }
          TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
          p.arg_stk[na] = body_tid; na = na + 1u;
          NodeOp qop = (p.frames[top].head_str != 0u) ? NodeOp::EXISTS : NodeOp::FORALL;
          span<const u32> qsp(p.arg_stk + ab, static_cast<u64>(na - ab));
          TRY(auto qt, arena_mk_pooled(a, qop, qsp, a.sid_bool));
          arena_stamp_quant_patterns(a, pat_mark, body_tid, qt);
          val = qt; na = ab; nf = top;
        }
      } else if (fk == FR_AS_CONST) {
        if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
        u32 asid = p.frames[top].head_str;
        if (a.sorts[asid].kind == static_cast<u32>(SortKind::ARRAY) &&
            a.sorts[asid].b == a.sid_real && a.nodes[val].sort_id == a.sid_int) {
          TRY(auto pr, promote_real(p, val)); val = pr;
        }
        TRY(auto ct, arena_mk_unary(a, NodeOp::ARRAY_CONST, val, asid));
        val = ct; nf = top;
      } else {
        TRY_VOID(ensure_term_stacks(p, nf, na, nlv));
        p.arg_stk[na] = val; na = na + 1u;
        if (lex_peek(p.lex) != TK_RP) { hv = false; break; }
        lex_next(p.lex); u32 ab = p.frames[top].arg_base; u32 cnt = na - ab;
        if (fk == FR_INDEXED) {
          TRY(auto rt, build_indexed(p, p.frames[top].head_str, p.frames[top].extra0,
                                     p.frames[top].extra1, p.arg_stk + ab, cnt)); val = rt;
        } else {
          TRY(auto rt, build_app(p, p.frames[top].head_str, p.frames[top].extra0,
                                 p.arg_stk + ab, cnt)); val = rt;
        }
        na = ab; nf = top;
      }
    }
  }
}

/* ========================= Top-Level Commands ========================= */

static expected<void, FeErr> handle_declare_datatypes(ParserCtx &p) {
  if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
  u32 n_dts = 0u;
  while (lex_peek(p.lex) != TK_RP) {
    if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
    TRY(auto sstr, expect_sym_intern(p)); lex_next(p.lex); TRY(auto ar, parse_u32_cur(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    u64 nt = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.dt_tmp),
                        &p.cap_dt_tmp, n_dts + 1u, sizeof(DtTmp));
    if (nt == 0ULL) { return err_v(FeErr::OOM); }
    p.dt_tmp = reinterpret_cast<DtTmp *>(nt);
    p.dt_tmp[n_dts].nm = sstr; p.dt_tmp[n_dts].ar = ar;
    if (ar == 0u) {
      u32 ord = p.arena->next_dt_ord; p.arena->next_dt_ord = ord + 1u;
      TRY(auto dsid, arena_intern_sort(*p.arena, SortKind::DT, ord, 0u));
      p.dt_tmp[n_dts].sid = dsid; TRY_VOID(pctx_push_sort(p, sstr, dsid, 0u, CPC_NONE_ID));
    } else {
      p.dt_tmp[n_dts].sid = CPC_NONE_ID;
      u64 np = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.par_dts),
                          &p.cap_par_dts, p.n_par_dts + 1u, 16ULL);
      if (np == 0ULL) { return err_v(FeErr::OOM); }
      p.par_dts = reinterpret_cast<ParDt *>(np); u32 pidx = p.n_par_dts;
      p.par_dts[pidx].name_str = sstr; p.par_dts[pidx].arity = ar;
      p.par_dts[pidx].body_off = 0u;   p.par_dts[pidx].body_len = 0u;
      p.n_par_dts = pidx + 1u;
      TRY_VOID(pctx_push_sort(p, sstr, CPC_NONE_ID, ar, pidx));
    }
    n_dts = n_dts + 1u;
  }
  lex_next(p.lex);
  if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
  u32 body_off = p.lex.pos;
  if (n_dts == 0u && lex_peek(p.lex) != TK_RP) {
    while (lex_peek(p.lex) != TK_RP) {
      if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
      TRY(auto sstr, expect_sym_intern(p));
      u64 nt = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.dt_tmp),
                          &p.cap_dt_tmp, n_dts + 1u, sizeof(DtTmp));
      if (nt == 0ULL) { return err_v(FeErr::OOM); }
      p.dt_tmp = reinterpret_cast<DtTmp *>(nt);
      u32 ord = p.arena->next_dt_ord; p.arena->next_dt_ord = ord + 1u;
      TRY(auto dsid, arena_intern_sort(*p.arena, SortKind::DT, ord, 0u));
      p.dt_tmp[n_dts].sid = dsid; p.dt_tmp[n_dts].ar = 0u; p.dt_tmp[n_dts].nm = sstr;
      TRY_VOID(pctx_push_sort(p, sstr, dsid, 0u, CPC_NONE_ID));
      n_dts = n_dts + 1u;
      TRY_VOID(skip_balanced(p.lex, 1u));
    }
    p.lex.pos = body_off; p.lex.has_peek = 0u;
    u32 i = 0u;
    while (i < n_dts) {
      if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
      TRY(auto _nm, expect_sym_intern(p));
      TRY_VOID(parse_dt_ctor_list(p, p.dt_tmp[i].sid, true));
      i = i + 1u;
    }
    if (lex_next(p.lex) != TK_RP || lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return drain_mono_dts(p);
  }
  u32 i = 0u;
  while (i < n_dts) {
    if (p.dt_tmp[i].ar == 0u) { TRY_VOID(parse_dt_ctors(p, p.dt_tmp[i].sid)); } else {
      u32 soff = p.lex.pos;
      TRY_VOID(skip_balanced(p.lex, 0u)); u32 eoff = p.lex.pos;
      auto si = pctx_find_sort_idx(p, p.dt_tmp[i].nm);
      if (si.has_value()) {
        u32 pidx = p.sorts[si.value_unchecked()].par_idx;
        if (pidx < p.n_par_dts) {
          p.par_dts[pidx].body_off = soff; p.par_dts[pidx].body_len = eoff - soff;
        }
      }
    }
    i = i + 1u;
  }
  if (lex_next(p.lex) != TK_RP || lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
  return drain_mono_dts(p);
}

static inline expected<u32, FeErr> lres(bool qf, LogicId q, LogicId n) {
  return ok_u(static_cast<u32>(qf ? q : n));
}

static expected<u32, FeErr> parse_logic_id(const u8 *s, u32 n) {
  if (eq3(s, n, 'A','L','L')) { return ok_u(static_cast<u32>(LogicId::ALL)); }
  if (eq4(s, n, 'P','R','O','P') || eq4(s, n, 'B','O','O','L') ||
      eq7(s, n, 'Q','F','_','B','O','O','L')) { return ok_u(static_cast<u32>(LogicId::PROP)); }
  bool qf = (n > 3u && s[0] == 81u && s[1] == 70u && s[2] == 95u);
  const u8 *p = qf ? (s + 3ULL) : s; u32 m = qf ? (n - 3u) : n;
  if (eq2(p, m, 'U','F')) { return lres(qf, LogicId::QF_UF, LogicId::UF); }
  if (eq3(p, m, 'L','I','A')) { return lres(qf, LogicId::QF_LIA, LogicId::LIA); }
  if (eq3(p, m, 'I','D','L')) { return lres(qf, LogicId::QF_IDL, LogicId::LIA); }
  if (eq3(p, m, 'L','R','A')) { return lres(qf, LogicId::QF_LRA, LogicId::LRA); }
  if (eq3(p, m, 'R','D','L')) { return lres(qf, LogicId::QF_RDL, LogicId::LRA); }
  if (eq4(p, m, 'L','I','R','A')) { return lres(qf, LogicId::QF_LIRA, LogicId::LIRA); }
  if (eq2(p, m, 'B','V')) { return lres(qf, LogicId::QF_BV, LogicId::BV); }
  if (eq2(p, m, 'D','T')) { return lres(qf, LogicId::QF_DT, LogicId::DT); }
  if (eq4(p, m, 'U','F','D','T')) { return lres(qf, LogicId::QF_UFDT, LogicId::UFDT); }
  if (eq5(p, m, 'U','F','L','I','A')) { return lres(qf, LogicId::QF_UFLIA, LogicId::UFLIA); }
  if (eq5(p, m, 'U','F','I','D','L')) { return lres(qf, LogicId::QF_UFIDL, LogicId::UFLIA); }
  if (eq5(p, m, 'U','F','L','R','A') || eq5(p, m, 'U','F','R','D','L')) {
    return lres(qf, LogicId::QF_UFLRA, LogicId::UFLRA);
  }
  if (eq6(p, m, 'U','F','L','I','R','A')) { return lres(qf, LogicId::QF_UFLIRA, LogicId::UFLIRA); }
  if (eq4(p, m, 'U','F','B','V') || eq6(p, m, 'U','F','B','V','D','T')) {
    return lres(qf, LogicId::QF_UFBV, LogicId::UFBV);
  }
  if (eq7(p, m, 'U','F','D','T','L','I','A') || eq5(p, m, 'D','T','L','I','A')) {
    return lres(qf, LogicId::QF_UFDTLIA, LogicId::UFDTLIA);
  }
  if (eq8(p, m, 'U','F','D','T','L','I','R','A') || eq7(p, m, 'U','F','D','T','L','R','A') ||
      eq6(p, m, 'D','T','L','I','R','A') || eq5(p, m, 'D','T','L','R','A')) {
    return lres(qf, LogicId::QF_UFDTLIRA, LogicId::UFDTLIRA);
  }
  if (eq2(p, m, 'A','X')) { return lres(qf, LogicId::QF_AX, LogicId::AX); }
  if (eq3(p, m, 'A','B','V') || eq5(p, m, 'A','B','V','D','T')) {
    return lres(qf, LogicId::QF_ABV, LogicId::ABV);
  }
  if (eq5(p, m, 'A','U','F','B','V') || eq7(p, m, 'A','U','F','B','V','D','T') ||
      eq8(p, m, 'A','U','F','B','V','L','I','A')) {
    return lres(qf, LogicId::QF_AUFBV, LogicId::AUFBV);
  }
  if (eq4(p, m, 'A','L','I','A')) { return lres(qf, LogicId::QF_ALIA, LogicId::ALIA); }
  if (eq6(p, m, 'A','U','F','L','I','A')) { return lres(qf, LogicId::QF_AUFLIA, LogicId::AUFLIA); }
  if (eq5(p, m, 'A','L','I','R','A') || eq4(p, m, 'A','L','R','A')) {
    return lres(qf, LogicId::QF_ALIRA, LogicId::ALIRA);
  }
  if (eq7(p, m, 'A','U','F','L','I','R','A') || eq6(p, m, 'A','U','F','L','R','A')) {
    return lres(qf, LogicId::QF_AUFLIRA, LogicId::AUFLIRA);
  }
  if (eq_s16(p, m, 8u, p8(p4('A','U','F','D'), p4('T','L','I','A')), 0u)) {
    return lres(qf, LogicId::QF_AUFDTLIA, LogicId::AUFDTLIA);
  }
  if (eq_s16(p, m, 9u, p8(p4('A','U','F','D'), p4('T','L','I','R')), p8(p4('A',0,0,0), 0u)) ||
      eq_s16(p, m, 8u, p8(p4('A','U','F','D'), p4('T','L','R','A')), 0u)) {
    return lres(qf, LogicId::QF_AUFDTLIRA, LogicId::AUFDTLIRA);
  }
  return err_u(FeErr::UNSUPPORTED);
}

static expected<u32, FeErr> expect_bool_lit_tok(ParserCtx &p) {
  if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
  const u8 *vp = p.lex.src + p.lex.tok_off; u32 vl = p.lex.tok_len;
  if (eq4(vp, vl, 't','r','u','e')) { return ok_u(1u); }
  if (eq5(vp, vl, 'f','a','l','s','e')) { return ok_u(0u); }
  return err_u(FeErr::SYNTAX);
}

static inline bool ek(const u8 *p, u32 l, u32 wl, u64 w0, u64 w1) {
  return eq_s16(p, l, wl, w0, w1);
}

static bool is_benign_opt(const u8 *kp, u32 kl) {
  return
    ek(kp, kl, 12u, p8(p4(':','i','n','c'), p4('r','e','m','e')), p8(p4('n','t','a','l'), 0u)) ||
    ek(kp, kl, 12u, p8(p4(':','a','u','t'), p4('o','_','c','o')), p8(p4('n','f','i','g'), 0u)) ||
    ek(kp, kl, 12u, p8(p4(':','a','u','t'), p4('o','-','c','o')), p8(p4('n','f','i','g'), 0u)) ||
    ek(kp, kl, 11u, p8(p4(':','c','a','s'), p4('e','_','s','p')), p8(p4('l','i','t',0), 0u)) ||
    ek(kp, kl, 12u, p8(p4(':','d','e','l'), p4('a','y','_','u')), p8(p4('n','i','t','s'), 0u)) ||
    ek(kp, kl, 12u, p8(p4(':','r','a','n'), p4('d','o','m','_')), p8(p4('s','e','e','d'), 0u)) ||
    eq5(kp, kl, ':','m','b','q','i') || eq5(kp, kl, ':','s','e','e','d') ||
    eq6(kp, kl, ':','s','t','a','t','s') ||
    sw8(kp, kl, 5u, p8(p4(':','s','m','t'), '.')) || sw8(kp, kl, 4u, p8(p4(':','p','i','.'), 0u)) ||
    sw16(kp, kl, 10u, p8(p4(':','r','e','w'), p4('r','i','t','e')), p8(p4('r','.',0,0), 0u)) ||
    sw8(kp, kl, 5u, p8(p4(':','s','a','t'), '.')) ||
    sw8(kp, kl, 7u, p8(p4(':','n','l','s'), p4('a','t','.',0))) ||
    sw8(kp, kl, 4u, p8(p4(':','p','p','.'), 0u)) ||
    sw8(kp, kl, 7u, p8(p4(':','m','o','d'), p4('e','l','.',0))) ||
    sw8(kp, kl, 8u, p8(p4(':','t','a','c'), p4('t','i','c','.'))) ||
    sw8(kp, kl, 5u, p8(p4(':','o','p','t'), '.')) || sw8(kp, kl, 4u, p8(p4(':','f','p','.'), 0u)) ||
    sw8(kp, kl, 4u, p8(p4(':','b','v','.'), 0u)) || sw8(kp, kl, 5u, p8(p4(':','n','n','f'), '.')) ||
    sw8(kp, kl, 4u, p8(p4(':','q','i','.'), 0u)) ||
    sw8(kp, kl, 7u, p8(p4(':','a','r','i'), p4('t','h','.',0))) ||
    sw16(kp, kl, 10u, p8(p4(':','p','a','r'), p4('a','l','l','e')), p8(p4('l','.',0,0), 0u)) ||
    sw16(kp, kl, 16u, p8(p4(':','a','c','k'), p4('e','r','m','a')),
         p8(p4('n','n','i','z'), p4('a','t','i','o'))) ||
    sw8(kp, kl, 6u, p8(p4(':','e','l','i'), p4('m','_',0,0))) ||
    sw8(kp, kl, 7u, p8(p4(':','m','e','m'), p4('o','r','y',0))) ||
    sw16(kp, kl, 9u, p8(p4(':','p','r','o'), p4('d','u','c','e')), p8('-', 0u)) ||
    sw8(kp, kl, 7u, p8(p4(':','c','h','e'), p4('c','k','-',0))) ||
    sw8(kp, kl, 6u, p8(p4(':','d','u','m'), p4('p','-',0,0))) ||
    sw16(kp, kl, 9u, p8(p4(':','s','t','r'), p4('i','n','g','s')), p8('-', 0u)) ||
    sw8(kp, kl, 8u, p8(p4(':','a','r','r'), p4('a','y','s','-'))) ||
    sw8(kp, kl, 4u, p8(p4(':','d','t','-'), 0u)) || sw8(kp, kl, 4u, p8(p4(':','u','f','-'), 0u)) ||
    sw8(kp, kl, 7u, p8(p4(':','q','u','a'), p4('n','t','-',0))) ||
    sw8(kp, kl, 4u, p8(p4(':','n','l','-'), 0u)) ||
    sw8(kp, kl, 5u, p8(p4(':','f','m','f'), '-')) ||
    sw8(kp, kl, 8u, p8(p4(':','s','o','l'), p4('v','e','r','-'))) ||
    sw8(kp, kl, 8u, p8(p4(':','s','o','l'), p4('v','e','r','.')));
}

static expected<void, FeErr> handle_set_option(ParserCtx &p) {
  if (lex_next(p.lex) != TK_KW) { return err_v(FeErr::SYNTAX); }
  const u8 *kp = p.lex.src + p.lex.tok_off; u32 kl = p.lex.tok_len;
  if (eq_s24(kp, kl, 20u, p8(p4(':','g','l','o'), p4('b','a','l','-')),
             p8(p4('d','e','c','l'), p4('a','r','a','t')), p8(p4('i','o','n','s'), 0u))) {
    TRY(auto bv, expect_bool_lit_tok(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    p.global_decls = bv; return ok_v();
  }
  bool is_bool_opt =
    eq_s16(kp, kl, 14u, p8(p4(':','p','r','i'), p4('n','t','-','s')),
           p8(p4('u','c','c','e'), p4('s','s',0,0))) ||
    eq_s24(kp, kl, 19u, p8(p4(':','e','x','p'), p4('a','n','d','-')),
           p8(p4('d','e','f','i'), p4('n','i','t','i')), p8(p4('o','n','s',0), 0u)) ||
    eq_s24(kp, kl, 17u, p8(p4(':','i','n','t'), p4('e','r','a','c')),
           p8(p4('t','i','v','e'), p4('-','m','o','d')), p8(p4('e',0,0,0), 0u)) ||
    eq_s16(kp, kl, 15u, p8(p4(':','p','r','o'), p4('d','u','c','e')),
           p8(p4('-','p','r','o'), p4('o','f','s',0))) ||
    eq_s16(kp, kl, 15u, p8(p4(':','p','r','o'), p4('d','u','c','e')),
           p8(p4('-','m','o','d'), p4('e','l','s',0))) ||
    eq_s24(kp, kl, 20u, p8(p4(':','p','r','o'), p4('d','u','c','e')),
           p8(p4('-','u','n','s'), p4('a','t','-','c')), p8(p4('o','r','e','s'), 0u)) ||
    eq_s24(kp, kl, 20u, p8(p4(':','p','r','o'), p4('d','u','c','e')),
           p8(p4('-','a','s','s'), p4('i','g','n','m')), p8(p4('e','n','t','s'), 0u)) ||
    (kl == 26u &&
     eq_s24(kp, 24u, 24u, p8(p4(':','p','r','o'), p4('d','u','c','e')),
            p8(p4('-','u','n','s'), p4('a','t','-','a')),
            p8(p4('s','s','u','m'), p4('p','t','i','o'))) &&
     eq2(kp + 24ULL, 2u, 'n','s'));
  if (is_bool_opt) {
    TRY(auto _bv, expect_bool_lit_tok(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  bool is_str_opt =
    eq_s24(kp, kl, 23u, p8(p4(':','r','e','g'), p4('u','l','a','r')),
           p8(p4('-','o','u','t'), p4('p','u','t','-')),
           p8(p4('c','h','a','n'), p4('n','e','l',0))) ||
    (kl == 26u && eq_s24(kp, 24u, 24u, p8(p4(':','d','i','a'), p4('g','n','o','s')),
                         p8(p4('t','i','c','-'), p4('o','u','t','p')),
                         p8(p4('u','t','-','c'), p4('h','a','n','n'))) &&
     eq2(kp + 24ULL, 2u, 'e','l'));
  if (is_str_opt) {
    if (lex_next(p.lex) != TK_STR || lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  bool is_num_opt =
    ek(kp, kl, 12u, p8(p4(':','r','a','n'), p4('d','o','m','-')), p8(p4('s','e','e','d'), 0u)) ||
    ek(kp, kl, 10u, p8(p4(':','v','e','r'), p4('b','o','s','i')), p8(p4('t','y',0,0), 0u)) ||
    eq7(kp, kl, ':','r','l','i','m','i','t') || eq8(kp, kl, ':','t','i','m','e','o','u','t') ||
    ek(kp, kl, 11u, p8(p4(':','t','i','m'), p4('e','-','l','i')), p8(p4('m','i','t',0), 0u)) ||
    (kl == 28u && eq_s24(kp, 24u, 24u, p8(p4(':','r','e','p'), p4('r','o','d','u')),
                         p8(p4('c','i','b','l'), p4('e','-','r','e')),
                         p8(p4('s','o','u','r'), p4('c','e','-','l'))) &&
     eq4(kp + 24ULL, 4u, 'i','m','i','t'));
  if (is_num_opt) {
    if (lex_next(p.lex) != TK_NUM || lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  if (is_benign_opt(kp, kl)) {
    TRY_VOID(skip_balanced(p.lex, 0u));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  return err_v(FeErr::UNSUPPORTED);
}

static expected<void, FeErr> handle_define_fun(ParserCtx &p) {
  TermArena &a = *p.arena;
  TRY(auto fstr, expect_sym_intern(p));
  if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
  u32 smark = p.n_locs; u32 poff = p.n_def_params; u32 np = 0u;
  FeErr err = FeErr::OK; u32 rsort = 0u; u32 btid = 0u;
  while (lex_peek(p.lex) != TK_RP) {
    if (lex_next(p.lex) != TK_LP) { err = FeErr::SYNTAX; break; }
    auto pr = expect_sym_intern(p);
    if (!pr.is_ok()) { err = pr.error_unchecked(); break; }
    auto sr = parse_sort(p);
    if (!sr.is_ok()) { err = sr.error_unchecked(); break; }
    if (lex_next(p.lex) != TK_RP) { err = FeErr::SYNTAX; break; }
    auto sy = arena_add_sym(a, SymKind::VAR, pr.value_unchecked(), sr.value_unchecked(),
                            span<const u32>(nullptr, 0ULL));
    if (!sy.is_ok()) { err = sy.error_unchecked(); break; }
    auto rf = arena_mk_sym_ref(a, sy.value_unchecked());
    if (!rf.is_ok()) { err = rf.error_unchecked(); break; }
    auto pl = pctx_push_loc(p, pr.value_unchecked(), rf.value_unchecked());
    if (!pl.is_ok()) { err = pl.error_unchecked(); break; }
    u64 nd = grow_pages(a.bump->heap, reinterpret_cast<u64>(p.def_params),
                        &p.cap_def_params, p.n_def_params + 1u, 4ULL);
    if (nd == 0ULL) { err = FeErr::OOM; break; }
    p.def_params = reinterpret_cast<u32 *>(nd);
    p.def_params[p.n_def_params] = sy.value_unchecked();
    p.n_def_params = p.n_def_params + 1u; np = np + 1u;
  }
  if (err == FeErr::OK) {
    lex_next(p.lex);
    auto rr = parse_sort(p);
    if (!rr.is_ok()) { err = rr.error_unchecked(); } else {
      rsort = rr.value_unchecked();
      auto br = parse_term(p);
      if (!br.is_ok()) { err = br.error_unchecked(); } else { btid = br.value_unchecked(); }
    }
  }
  pctx_shrink_locs(p, smark);
  if (err != FeErr::OK) { return err_v(err); }
  if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
  if (a.nodes[btid].sort_id != rsort) {
    if (rsort == a.sid_real && a.nodes[btid].sort_id == a.sid_int) {
      TRY(auto pr, promote_real(p, btid)); btid = pr;
    } else { return err_v(FeErr::TYPE_ERR); }
  }
  u64 ndf = grow_pages(a.bump->heap, reinterpret_cast<u64>(p.defs),
                       &p.cap_defs, p.n_defs + 1u, 20ULL);
  if (ndf == 0ULL) { return err_v(FeErr::OOM); }
  p.defs = reinterpret_cast<DefFun *>(ndf); u32 di = p.n_defs;
  p.defs[di].name_str = fstr; p.defs[di].param_off = poff; p.defs[di].n_params = np;
  p.defs[di].ret_sort = rsort; p.defs[di].body_tid = btid; p.n_defs = di + 1u;
  return pctx_push_sym(p, fstr, CPC_NONE_ID, 0u, di);
}

static expected<void, FeErr> handle_define_sort(ParserCtx &p) {
  TermArena &a = *p.arena;
  TRY(auto sstr, expect_sym_intern(p));
  if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
  u32 poff = p.n_par_sort_params; u32 np = 0u;
  while (lex_peek(p.lex) != TK_RP) {
    TRY(auto ps, expect_sym_intern(p));
    u64 npa = grow_pages(a.bump->heap, reinterpret_cast<u64>(p.par_sort_params),
                         &p.cap_par_sort_params, poff + np + 1u, 4ULL);
    if (npa == 0ULL) { p.n_par_sort_params = poff; return err_v(FeErr::OOM); }
    p.par_sort_params = reinterpret_cast<u32 *>(npa);
    p.par_sort_params[poff + np] = ps; np = np + 1u;
  }
  lex_next(p.lex);
  if (np == 0u) {
    TRY(auto target, parse_sort(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return pctx_push_sort(p, sstr, target, 0u, CPC_NONE_ID);
  }
  p.n_par_sort_params = poff + np;
  u32 boff = p.lex.pos;
  if (lex_peek(p.lex) == TK_RP) { return err_v(FeErr::SYNTAX); }
  TRY_VOID(skip_balanced(p.lex, 0u)); u32 eoff = p.lex.pos;
  if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
  u64 nps = grow_pages(a.bump->heap, reinterpret_cast<u64>(p.par_sorts),
                       &p.cap_par_sorts, p.n_par_sorts + 1u, sizeof(ParSort));
  if (nps == 0ULL) { return err_v(FeErr::OOM); }
  p.par_sorts = reinterpret_cast<ParSort *>(nps); u32 psi = p.n_par_sorts;
  p.par_sorts[psi].name_str = sstr; p.par_sorts[psi].arity = np;
  p.par_sorts[psi].param_off = poff; p.par_sorts[psi].body_off = boff;
  p.par_sorts[psi].body_len = eoff - boff; p.n_par_sorts = psi + 1u;
  return pctx_push_sort(p, sstr, CPC_NONE_ID, np, PAR_SORT_BIT | psi);
}

static expected<void, FeErr> parse_command(ParserCtx &p) {
  TermArena &a = *p.arena;
  if (lex_next(p.lex) != TK_SYM) { return err_v(FeErr::SYNTAX); }
  const u8 *cp = p.lex.src + p.lex.tok_off; u32 cl = p.lex.tok_len;

  if (eq6(cp, cl, 'a','s','s','e','r','t')) {
    TRY(auto tid, parse_term(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    p.dirty_after_cs = 0u; return arena_add_assert(a, tid);
  }
  if (eq_s16(cp, cl, 9u, p8(p4('s','e','t','-'), p4('l','o','g','i')), p8(p4('c',0,0,0), 0u))) {
    if (lex_next(p.lex) != TK_SYM) { return err_v(FeErr::SYNTAX); }
    TRY(auto lid, parse_logic_id(p.lex.src + p.lex.tok_off, p.lex.tok_len));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    a.logic_id = lid; return ok_v();
  }
  if (eq8(cp, cl, 's','e','t','-','i','n','f','o')) {
    if (lex_next(p.lex) != TK_KW) { return err_v(FeErr::SYNTAX); }
    u32 pk = lex_peek(p.lex);
    if (pk == TK_EOF || pk == TK_ERR) { return err_v(FeErr::SYNTAX); }
    if (pk != TK_RP) { TRY_VOID(skip_balanced(p.lex, 0u)); }
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  if (eq8(cp, cl, 'g','e','t','-','i','n','f','o') ||
      eq_s16(cp, cl, 10u, p8(p4('g','e','t','-'), p4('o','p','t','i')), p8(p4('o','n',0,0), 0u))) {
    if (lex_next(p.lex) != TK_KW || lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  if (eq_s16(cp, cl, 10u, p8(p4('s','e','t','-'), p4('o','p','t','i')), p8(p4('o','n',0,0), 0u))) {
    return handle_set_option(p);
  }
  if (eq4(cp, cl, 'e','c','h','o')) {
    if (lex_next(p.lex) != TK_STR || lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  if (eq4(cp, cl, 'e','x','i','t')) {
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    p.stop_now = 1u; return ok_v();
  }
  if (eq4(cp, cl, 'p','u','s','h')) {
    u32 cnt = 1u;
    if (lex_peek(p.lex) != TK_RP) { lex_next(p.lex); TRY(auto k, parse_u32_cur(p)); cnt = k; }
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    if (cnt > 65536u || a.n_scopes + cnt > 65536u) { return err_v(FeErr::DEPTH_LIMIT); }
    u32 i = 0u; while (i < cnt) { TRY_VOID(pctx_push_scope_one(p)); i = i + 1u; }
    return ok_v();
  }
  if (eq3(cp, cl, 'p','o','p')) {
    u32 cnt = 1u;
    if (lex_peek(p.lex) != TK_RP) { lex_next(p.lex); TRY(auto k, parse_u32_cur(p)); cnt = k; }
    if (lex_next(p.lex) != TK_RP || cnt > a.n_scopes) { return err_v(FeErr::SYNTAX); }
    if (cnt > 0u) {
      TRY_VOID(pctx_pop_scope(p, cnt));
      if (p.n_check_sats > 0u) { p.dirty_after_cs = 1u; }
    }
    return ok_v();
  }
  if (eq5(cp, cl, 'r','e','s','e','t')) {
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    TRY_VOID(pctx_reset_all(p));
    if (p.n_check_sats > 0u) { p.dirty_after_cs = 1u; }
    return ok_v();
  }
  if (eq_s16(cp, cl, 16u, p8(p4('r','e','s','e'), p4('t','-','a','s')),
             p8(p4('s','e','r','t'), p4('i','o','n','s')))) {
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    TRY_VOID(pctx_reset_assertions(p));
    if (p.n_check_sats > 0u) { p.dirty_after_cs = 1u; }
    return ok_v();
  }
  if (eq_s16(cp, cl, 9u, p8(p4('c','h','e','c'), p4('k','-','s','a')), p8(p4('t',0,0,0), 0u))) {
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    u32 idx = p.n_check_sats; p.n_check_sats = idx + 1u;
    p.saw_check_sat = 1u; p.dirty_after_cs = 0u; a.n_check_sats = p.n_check_sats;
    if (a.target_check_sat == idx) { p.stop_now = 1u; }
    return ok_v();
  }
  if (eq_s24(cp, cl, 18u, p8(p4('c','h','e','c'), p4('k','-','s','a')),
             p8(p4('t','-','a','s'), p4('s','u','m','i')), p8(p4('n','g',0,0), 0u))) {
    if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
    u32 saved_na = a.n_asserts;
    while (lex_peek(p.lex) != TK_RP) {
      TRY(auto atid, parse_term(p)); TRY_VOID(arena_add_assert(a, atid));
    }
    lex_next(p.lex);
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    u32 idx = p.n_check_sats; p.n_check_sats = idx + 1u; p.saw_check_sat = 1u;
    a.n_check_sats = p.n_check_sats;
    if (a.target_check_sat == idx) { p.dirty_after_cs = 0u; p.stop_now = 1u; return ok_v(); }
    bool had_a = (a.n_asserts != saved_na); a.n_asserts = saved_na;
    p.dirty_after_cs = had_a ? 1u : 0u; return ok_v();
  }
  if (ek(cp, cl, 9u, p8(p4('g','e','t','-'), p4('m','o','d','e')), p8(p4('l',0,0,0), 0u)) ||
      ek(cp, cl, 9u, p8(p4('g','e','t','-'), p4('p','r','o','o')), p8(p4('f',0,0,0), 0u)) ||
      ek(cp, cl, 14u, p8(p4('g','e','t','-'), p4('u','n','s','a')),
         p8(p4('t','-','c','o'), p4('r','e',0,0))) ||
      ek(cp, cl, 14u, p8(p4('g','e','t','-'), p4('a','s','s','e')),
         p8(p4('r','t','i','o'), p4('n','s',0,0))) ||
      ek(cp, cl, 14u, p8(p4('g','e','t','-'), p4('a','s','s','i')),
         p8(p4('g','n','m','e'), p4('n','t',0,0))) ||
      eq_s24(cp, cl, 21u, p8(p4('g','e','t','-'), p4('u','n','s','a')),
             p8(p4('t','-','a','s'), p4('s','u','m','p')),
             p8(p4('t','i','o','n'), p4('s',0,0,0)))) {
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  if (ek(cp, cl, 9u, p8(p4('g','e','t','-'), p4('v','a','l','u')), p8(p4('e',0,0,0), 0u))) {
    if (lex_next(p.lex) != TK_LP || lex_peek(p.lex) == TK_RP) { return err_v(FeErr::SYNTAX); }
    while (lex_peek(p.lex) != TK_RP) { TRY(auto _vt, parse_term(p)); }
    lex_next(p.lex);
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return ok_v();
  }
  if (ek(cp, cl, 12u, p8(p4('d','e','c','l'), p4('a','r','e','-')), p8(p4('s','o','r','t'), 0u))) {
    TRY(auto sstr, expect_sym_intern(p)); lex_next(p.lex); TRY(auto ar, parse_u32_cur(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    u32 ord = a.next_usort_ord; a.next_usort_ord = ord + 1u;
    TRY(auto sid, arena_intern_sort(a, SortKind::USORT, ord, 0u));
    return pctx_push_sort(p, sstr, sid, ar, CPC_NONE_ID);
  }
  if (ek(cp, cl, 13u, p8(p4('d','e','c','l'), p4('a','r','e','-')),
         p8(p4('c','o','n','s'), p4('t',0,0,0)))) {
    TRY(auto cstr, expect_sym_intern(p)); TRY(auto rsort, parse_sort(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    TRY(auto sid, arena_add_sym(a, SymKind::FUN, cstr, rsort, span<const u32>(nullptr, 0ULL)));
    return pctx_push_sym(p, cstr, sid, static_cast<u32>(SymKind::FUN), CPC_NONE_ID);
  }
  if (eq_s16(cp, cl, 11u, p8(p4('d','e','c','l'), p4('a','r','e','-')),
             p8(p4('f','u','n',0), 0u))) {
    TRY(auto fstr, expect_sym_intern(p));
    if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
    u32 nar = 0u;
    while (lex_peek(p.lex) != TK_RP) {
      u64 qa = grow_pages(a.bump->heap, reinterpret_cast<u64>(p.arg_stk),
                          &p.cap_args, nar + 1u, 4ULL);
      if (qa == 0ULL) { return err_v(FeErr::OOM); }
      p.arg_stk = reinterpret_cast<u32 *>(qa);
      TRY(auto asid, parse_sort(p)); p.arg_stk[nar] = asid; nar = nar + 1u;
    }
    lex_next(p.lex); TRY(auto rsort, parse_sort(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    TRY(auto sid, arena_add_sym(a, SymKind::FUN, fstr, rsort, span<const u32>(p.arg_stk, nar)));
    return pctx_push_sym(p, fstr, sid, static_cast<u32>(SymKind::FUN), CPC_NONE_ID);
  }
  if (eq_s16(cp, cl, 12u, p8(p4('d','e','f','i'), p4('n','e','-','c')),
             p8(p4('o','n','s','t'), 0u))) {
    TRY(auto fstr, expect_sym_intern(p)); TRY(auto rsort, parse_sort(p));
    TRY(auto btid, parse_term(p));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    if (a.nodes[btid].sort_id != rsort) {
      if (rsort == a.sid_real && a.nodes[btid].sort_id == a.sid_int) {
        TRY(auto pr, promote_real(p, btid)); btid = pr;
      } else { return err_v(FeErr::TYPE_ERR); }
    }
    return pctx_add_def0(p, fstr, rsort, btid);
  }
  if (eq_s16(cp, cl, 10u, p8(p4('d','e','f','i'), p4('n','e','-','f')),
             p8(p4('u','n',0,0), 0u))) { return handle_define_fun(p); }
  if (eq_s16(cp, cl, 16u, p8(p4('d','e','c','l'), p4('a','r','e','-')),
             p8(p4('d','a','t','a'), p4('t','y','p','e')))) {
    TRY(auto sstr, expect_sym_intern(p));
    u32 ord = a.next_dt_ord; a.next_dt_ord = ord + 1u;
    TRY(auto dsid, arena_intern_sort(a, SortKind::DT, ord, 0u));
    TRY_VOID(pctx_push_sort(p, sstr, dsid, 0u, CPC_NONE_ID));
    TRY_VOID(parse_dt_ctors(p, dsid));
    if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
    return drain_mono_dts(p);
  }
  if (eq_s24(cp, cl, 17u, p8(p4('d','e','c','l'), p4('a','r','e','-')),
             p8(p4('d','a','t','a'), p4('t','y','p','e')),
             p8(p4('s',0,0,0), 0u))) { return handle_declare_datatypes(p); }
  if (eq_s16(cp, cl, 11u, p8(p4('d','e','f','i'), p4('n','e','-','s')),
             p8(p4('o','r','t',0), 0u))) { return handle_define_sort(p); }
  return err_v(FeErr::UNSUPPORTED);
}

static expected<void, FeErr> run_smtlib2_pass(TermArena &a, const u8 *src, u32 len) {
  u64 p_ctx = sd_pages_alloc(a.bump->heap, sizeof(ParserCtx));
  if (p_ctx == 0ULL) { return err_v(FeErr::OOM); }
  ParserCtx *p = reinterpret_cast<ParserCtx *>(p_ctx);
  auto ir = pctx_init(*p, a, src, len);
  if (!ir.is_ok()) {
    sd_pages_free(a.bump->heap, p_ctx, sizeof(ParserCtx));
    return ir;
  }
  FeErr err = FeErr::OK;
  while (p->stop_now == 0u) {
    u32 tk = lex_next(p->lex);
    if (tk == TK_EOF) { break; }
    if (tk != TK_LP) { err = FeErr::SYNTAX; break; }
    auto cr = parse_command(*p);
    if (!cr.is_ok()) { err = cr.error_unchecked(); break; }
  }
  a.n_check_sats = p->n_check_sats;
  a.fe_flags = p->dirty_after_cs;
  pctx_free(*p);
  sd_pages_free(a.bump->heap, p_ctx, sizeof(ParserCtx));
  if (err != FeErr::OK) { return err_v(err); }
  return ok_v();
}

expected<void, FeErr> parse_smtlib2_query(TermArena &a, const u8 *src, u64 len, u32 query_idx) {
  if (src == nullptr || len > 0x7FFFFFFFULL) { return err_v(FeErr::SYNTAX); }
  u32 prev_tgt = a.target_check_sat;
  a.target_check_sat = query_idx;
  auto r = run_smtlib2_pass(a, src, static_cast<u32>(len));
  a.target_check_sat = prev_tgt;
  if (!r.is_ok()) { return r; }
  if (a.n_check_sats <= query_idx) { return err_v(FeErr::SYNTAX); }
  arena_mark_prob_end(a);
  return ok_v();
}

expected<void, FeErr> parse_smtlib2(TermArena &a, const u8 *src, u64 len) {
  if (src == nullptr || len > 0x7FFFFFFFULL) { return err_v(FeErr::SYNTAX); }
  if (a.target_check_sat != CPC_NONE_ID) {
    return parse_smtlib2_query(a, src, len, a.target_check_sat);
  }
  TRY_VOID(run_smtlib2_pass(a, src, static_cast<u32>(len)));
  u32 total_cs = a.n_check_sats;
  u32 dirty = a.fe_flags;
  if (total_cs > 0u && dirty != 0u) {
    TRY_VOID(arena_reset(a));
    a.target_check_sat = total_cs - 1u;
    auto r2 = run_smtlib2_pass(a, src, static_cast<u32>(len));
    a.target_check_sat = CPC_NONE_ID;
    if (!r2.is_ok()) { return r2; }
    a.n_check_sats = total_cs;
  }
  arena_mark_prob_end(a);
  return ok_v();
}

expected<void, FeErr> load_input_bytes(TermArena &a, const u8 *in_ptr, u64 in_len) {
  if (in_ptr == nullptr) { return err_v(FeErr::SYNTAX); }
  if (in_len >= 64ULL && read_u32_le(in_ptr) == CPC_PROB_MAGIC) {
    return load_prob_bytes(a, in_ptr, in_len);
  }
  return parse_smtlib2(a, in_ptr, in_len);
}

} // namespace sundance
"

def sd_parser_fns : List Fn := sd_parser_base_fns ++ sd_parser_main_fns

theorem sd_parser_fns_wf : ∀ f ∈ sd_parser_fns, f.Wf := fun f hf => by
  cases List.mem_append.mp hf with
  | inl h => exact sd_parser_base_fns_wf f h
  | inr h => exact sd_parser_main_fns_wf f h

end

#guard sd_parser_fns.length > 0
#guard (sd_parser_fns.map Fn.name).eraseDups.length == sd_parser_fns.length

end LeanQbe.T.Examples.Sundance.Src.Parser
