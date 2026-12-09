/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Examples.Sundance.Src.Header
public import LeanQbe.T.Examples.Sundance.Src.Arena
public import LeanQbe.T.Examples.Sundance.Src.Parser
import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Sundance Preprocess, Tseitin CNF, Proof Logger & Entrypoint (`Sundance/Src/Cnf.lean`)

Implements in pure acyclic `C0++` (zero recursion, zero stack arrays, explicit heap stacks
on `C0Alloc`):
1. `preprocess_asserts`: iterative post-order DAG simplification (double-negation elimination,
   Boolean constant folding, reflexive `(= x x)`, `(ite c t t)`, small `distinct` expansion).
2. `classify_dag`: scans `TermArena` symbols and DAG nodes to compute `theory_mask`
   (`UF | LIA | LRA | BV | DT | ARRAY | QUANT`) and `is_linear`.
3. `tseitin_encode_all`: iterative explicit-worklist Tseitin CNF encoder maintaining bidirectional
   `LitMap` (`term_to_var[]` / `var_to_term[]`) and emitting exact `StepOp` (`0x0001` `ASSUME`,
   `0x0016` `TRUE_INTRO`, `0x0021` `AND_ELIM`, and all 22 Tseitin axioms `0x0040..0x0054`) into
   the `CERT` step stream.
4. `cnf_serialize_cert` & `cnf_serialize_dimacs`: 8-byte aligned `"CPCP"` `CERT` serializer
   (with `NODEX`/`POOLX`/`STEP`/`AUX` `LitMap`) and ASCII DIMACS CNF serializer.
5. `extern "C" sundance_frontend_bytes`: 6-arg closed entrypoint assembling `FrontendSummary`,
   `PROB`, `CERT`, and `DIMACS`, linked with `PageBuddy.c0BuddyMod` into closed acyclic
   `sundanceFrontendMod` with `sundanceFrontendMod_wf` (`<= std3`).

Strictly data-pure (`private import` of `C0.Cpp.Elab` per M3; `0` Proof/Spec/Arch imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Cnf

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Examples.Sundance.Src.Header
open LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser

@[expose] public section

cpp0_header! "sundance_cnf.hpp" "
#ifndef SUNDANCE_CNF_HPP
#define SUNDANCE_CNF_HPP

#include \"sundance_parser.hpp\"

namespace sundance {

struct CnfWork {
  u32 *kids;
  u32 *lits;
  u32 *nots;
  u32 *small;
  u32 cap_k;
  u32 todo_len;
};

expected<void, FeErr> cnf_init(CnfState &st, TermArena &a);
void cnf_free(CnfState &st);
expected<void, FeErr> preprocess_asserts(TermArena &a);
void classify_dag(TermArena const &a, CnfState &st);
expected<void, FeErr> tseitin_encode_all(CnfState &st);
expected<u64, FeErr> cnf_serialize_cert(CnfState const &st, u8 *out_buf, u64 out_cap);
expected<u64, FeErr> cnf_serialize_dimacs(CnfState const &st, u8 *out_buf, u64 out_cap);

extern \"C\" u64 sundance_frontend_bytes(
    const u8 *in_ptr, u64 in_len,
    u8 *out_ptr, u64 out_cap,
    u8 *heap_ptr, u64 heap_cap);

extern \"C\" u64 sundance_frontend_query_bytes(
    const u8 *in_ptr, u64 in_len_and_query,
    u8 *out_ptr, u64 out_cap,
    u8 *heap_ptr, u64 heap_cap);

static inline expected<void, FeErr> c_err_v(FeErr e) { return expected<void, FeErr>::err(e); }
static inline expected<void, FeErr> c_ok_v(void) { return expected<void, FeErr>::ok(); }
static inline expected<u32, FeErr> c_err_u(FeErr e) { return expected<u32, FeErr>::err(e); }
static inline expected<u32, FeErr> c_ok_u(u32 v) { return expected<u32, FeErr>::ok(v); }
static inline expected<u64, FeErr> c_err_64(FeErr e) { return expected<u64, FeErr>::err(e); }
static inline expected<u64, FeErr> c_ok_64(u64 v) { return expected<u64, FeErr>::ok(v); }

static inline bool is_bool_rewrite_op(TermArena const &a, u32 tid) {
  NodeOp op = node_op(a.nodes[tid]);
  if (op == NodeOp::ITE) { return true; }
  return op == NodeOp::NOT || op == NodeOp::AND || op == NodeOp::OR ||
         op == NodeOp::XOR || op == NodeOp::IMPLIES || op == NodeOp::EQ ||
         op == NodeOp::DISTINCT;
}

static inline bool is_tseitin_op(TermArena const &a, u32 tid) {
  NodeOp op = node_op(a.nodes[tid]);
  if (op == NodeOp::AND || op == NodeOp::OR || op == NodeOp::IMPLIES || op == NodeOp::XOR) {
    return true;
  }
  if (op == NodeOp::EQ) {
    return a.nodes[a.nodes[tid].a0].sort_id == a.sid_bool;
  }
  if (op == NodeOp::ITE) {
    return a.nodes[tid].sort_id == a.sid_bool;
  }
  return false;
}

static inline bool is_pure_bool_atom(TermArena const &a, u32 tid) {
  NodeOp op = node_op(a.nodes[tid]);
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE || op == NodeOp::NOT) {
    return false;
  }
  return !is_tseitin_op(a, tid);
}

static inline u32 node_n_children(TermArena const &a, u32 tid) {
  ArityCode ar = node_arity(a.nodes[tid]);
  if (ar == ArityCode::INLINE1) { return 1u; }
  if (ar == ArityCode::INLINE2) { return 2u; }
  if (ar == ArityCode::POOLED) { return a.nodes[tid].a1; }
  return 0u;
}

static inline u32 node_child_at(TermArena const &a, u32 tid, u32 i) {
  ArityCode ar = node_arity(a.nodes[tid]);
  if (ar == ArityCode::INLINE1) { return a.nodes[tid].a0; }
  if (ar == ArityCode::INLINE2) { return (i == 0u) ? a.nodes[tid].a0 : a.nodes[tid].a1; }
  return a.pool[a.nodes[tid].a0 + i];
}

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) sd_cnf_pre "
#include \"sundance_cnf.hpp\"

namespace sundance {

/* ========================= Iterative Preprocess ========================= */

static expected<u32, FeErr> simplify_node(TermArena &a, u32 tid, const u32 *ch, u32 nc,
                                          u32 *scratch) {
  NodeOp op = node_op(a.nodes[tid]);
  if (op == NodeOp::NOT) {
    u32 x = ch[0];
    if (x == a.tid_true) { return c_ok_u(a.tid_false); }
    if (x == a.tid_false) { return c_ok_u(a.tid_true); }
    if (node_op(a.nodes[x]) == NodeOp::NOT) { return c_ok_u(a.nodes[x].a0); }
    return arena_mk_not(a, x);
  }
  if (op == NodeOp::AND || op == NodeOp::OR) {
    bool is_and = (op == NodeOp::AND);
    u32 absorb = is_and ? a.tid_false : a.tid_true;
    u32 ident  = is_and ? a.tid_true  : a.tid_false;
    u32 out_n = 0u; u32 i = 0u;
    while (i < nc) {
      if (ch[i] == absorb) { return c_ok_u(absorb); }
      if (ch[i] != ident) { scratch[out_n] = ch[i]; out_n = out_n + 1u; }
      i = i + 1u;
    }
    if (out_n == 0u) { return c_ok_u(ident); }
    if (out_n == 1u) { return c_ok_u(scratch[0]); }
    span<const u32> sp(scratch, static_cast<u64>(out_n));
    return arena_mk_node(a, op, sp, a.sid_bool);
  }
  if (op == NodeOp::IMPLIES) {
    u32 x = ch[0]; u32 y = ch[1];
    if (x == a.tid_false || y == a.tid_true || x == y) { return c_ok_u(a.tid_true); }
    if (x == a.tid_true) { return c_ok_u(y); }
    if (y == a.tid_false) { return arena_mk_not(a, x); }
    return arena_mk_binary(a, NodeOp::IMPLIES, x, y, a.sid_bool);
  }
  if (op == NodeOp::XOR) {
    u32 x = ch[0]; u32 y = ch[1];
    if (x == y) { return c_ok_u(a.tid_false); }
    if (x == a.tid_false) { return c_ok_u(y); }
    if (y == a.tid_false) { return c_ok_u(x); }
    if (x == a.tid_true) { return arena_mk_not(a, y); }
    if (y == a.tid_true) { return arena_mk_not(a, x); }
    return arena_mk_binary(a, NodeOp::XOR, x, y, a.sid_bool);
  }
  if (op == NodeOp::EQ) {
    u32 x = ch[0]; u32 y = ch[1];
    if (x == y) { return c_ok_u(a.tid_true); }
    if (x == a.tid_true) { return c_ok_u(y); }
    if (y == a.tid_true) { return c_ok_u(x); }
    if (x == a.tid_false) { return arena_mk_not(a, y); }
    if (y == a.tid_false) { return arena_mk_not(a, x); }
    return arena_mk_eq(a, x, y);
  }
  if (op == NodeOp::ITE) {
    u32 c = ch[0]; u32 t = ch[1]; u32 e = ch[2];
    if (c == a.tid_true || t == e) { return c_ok_u(t); }
    if (c == a.tid_false) { return c_ok_u(e); }
    return arena_mk_ite(a, c, t, e);
  }
  if (op == NodeOp::DISTINCT) {
    if (nc <= 1u) { return c_ok_u(a.tid_true); }
    if (nc <= 8u) {
      u32 np = 0u; u32 i = 0u;
      while (i < nc) {
        u32 j = i + 1u;
        while (j < nc) {
          if (ch[i] == ch[j]) { return c_ok_u(a.tid_false); }
          TRY(auto eq, arena_mk_eq(a, ch[i], ch[j]));
          TRY(auto neq, arena_mk_not(a, eq));
          scratch[np] = neq; np = np + 1u;
          j = j + 1u;
        }
        i = i + 1u;
      }
      if (np == 1u) { return c_ok_u(scratch[0]); }
      span<const u32> sp(scratch, static_cast<u64>(np));
      return arena_mk_node(a, NodeOp::AND, sp, a.sid_bool);
    }
    span<const u32> sp(ch, static_cast<u64>(nc));
    return arena_mk_node(a, NodeOp::DISTINCT, sp, a.sid_bool);
  }
  return c_ok_u(tid);
}

expected<void, FeErr> preprocess_asserts(TermArena &a) {
  if (a.n_asserts == 0u || a.n_nodes == 0u) { return c_ok_v(); }
  C0Heap *h = a.bump->heap;
  u32 orig_n = a.n_nodes;
  u32 map_cap = next_pow2_cap(orig_n, 256u);
  u32 stk_cap = next_pow2_cap(orig_n, 256u);
  u32 ch_cap = 256u;
  u64 pm = sd_pages_alloc(h, static_cast<u64>(map_cap) * 4ULL);
  u64 pt = sd_pages_alloc(h, static_cast<u64>(stk_cap) * 4ULL);
  u64 ps = sd_pages_alloc(h, static_cast<u64>(stk_cap) * 4ULL);
  u64 pc = sd_pages_alloc(h, static_cast<u64>(ch_cap) * 4ULL);
  u64 px = sd_pages_alloc(h, static_cast<u64>(ch_cap) * 4ULL);
  if (pm == 0ULL || pt == 0ULL || ps == 0ULL || pc == 0ULL || px == 0ULL) {
    if (pm != 0ULL) { sd_pages_free(h, pm, static_cast<u64>(map_cap) * 4ULL); }
    if (pt != 0ULL) { sd_pages_free(h, pt, static_cast<u64>(stk_cap) * 4ULL); }
    if (ps != 0ULL) { sd_pages_free(h, ps, static_cast<u64>(stk_cap) * 4ULL); }
    if (pc != 0ULL) { sd_pages_free(h, pc, static_cast<u64>(ch_cap) * 4ULL); }
    if (px != 0ULL) { sd_pages_free(h, px, static_cast<u64>(ch_cap) * 4ULL); }
    return c_err_v(FeErr::OOM);
  }
  u32 *map = reinterpret_cast<u32 *>(pm);
  u32 *stk_t = reinterpret_cast<u32 *>(pt);
  u32 *stk_s = reinterpret_cast<u32 *>(ps);
  u32 *ch_buf = reinterpret_cast<u32 *>(pc);
  u32 *sc_buf = reinterpret_cast<u32 *>(px);
  u32 i = 0u;
  while (i < orig_n) { map[i] = CPC_NONE_ID; i = i + 1u; }

  FeErr err = FeErr::OK;
  u32 ai = 0u;
  while (ai < a.n_asserts && err == FeErr::OK) {
    u32 root = a.asserts[ai];
    if (root < orig_n && map[root] == CPC_NONE_ID) {
      u32 sp = 0u;
      stk_t[0] = root; stk_s[0] = 0u; sp = 1u;
      while (sp > 0u && err == FeErr::OK) {
        u32 top = sp - 1u; u32 u = stk_t[top]; u32 st = stk_s[top];
        if (map[u] != CPC_NONE_ID) { sp = top; continue; }
        if (!is_bool_rewrite_op(a, u)) { map[u] = u; sp = top; continue; }
        u32 nc = node_n_children(a, u);
        if (st == 0u) {
          stk_s[top] = 1u;
          u32 k = nc;
          while (k > 0u) {
            k = k - 1u;
            u32 c = node_child_at(a, u, k);
            if (c < orig_n && map[c] == CPC_NONE_ID) {
              if (sp >= stk_cap) {
                u32 ncap = stk_cap * 2u;
                u64 nt = sd_pages_realloc(h, reinterpret_cast<u64>(stk_t),
                  static_cast<u64>(stk_cap) * 4ULL, static_cast<u64>(ncap) * 4ULL);
                u64 ns = sd_pages_realloc(h, reinterpret_cast<u64>(stk_s),
                  static_cast<u64>(stk_cap) * 4ULL, static_cast<u64>(ncap) * 4ULL);
                if (nt == 0ULL || ns == 0ULL) { err = FeErr::OOM; break; }
                stk_t = reinterpret_cast<u32 *>(nt); stk_s = reinterpret_cast<u32 *>(ns);
                stk_cap = ncap;
              }
              stk_t[sp] = c; stk_s[sp] = 0u; sp = sp + 1u;
            }
          }
        } else {
          u32 need_c = (nc > 32u) ? nc : 32u;
          if (need_c > ch_cap) {
            u32 ncap = next_pow2_cap(need_c, ch_cap);
            u64 nc0 = sd_pages_realloc(h, reinterpret_cast<u64>(ch_buf),
              static_cast<u64>(ch_cap) * 4ULL, static_cast<u64>(ncap) * 4ULL);
            u64 nx0 = sd_pages_realloc(h, reinterpret_cast<u64>(sc_buf),
              static_cast<u64>(ch_cap) * 4ULL, static_cast<u64>(ncap) * 4ULL);
            if (nc0 == 0ULL || nx0 == 0ULL) { err = FeErr::OOM; break; }
            ch_buf = reinterpret_cast<u32 *>(nc0); sc_buf = reinterpret_cast<u32 *>(nx0);
            ch_cap = ncap;
          }
          u32 j = 0u;
          while (j < nc) {
            u32 c = node_child_at(a, u, j);
            ch_buf[j] = (c < orig_n && map[c] != CPC_NONE_ID) ? map[c] : c;
            j = j + 1u;
          }
          auto sr = simplify_node(a, u, ch_buf, nc, sc_buf);
          if (!sr.is_ok()) { err = sr.error_unchecked(); break; }
          map[u] = sr.value_unchecked();
          sp = top;
        }
      }
    }
    if (err == FeErr::OK && root < orig_n && map[root] != CPC_NONE_ID) {
      a.asserts[ai] = map[root];
    }
    ai = ai + 1u;
  }

  sd_pages_free(h, reinterpret_cast<u64>(map), static_cast<u64>(map_cap) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(stk_t), static_cast<u64>(stk_cap) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(stk_s), static_cast<u64>(stk_cap) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(ch_buf), static_cast<u64>(ch_cap) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(sc_buf), static_cast<u64>(ch_cap) * 4ULL);
  if (err != FeErr::OK) { return c_err_v(err); }
  return c_ok_v();
}

/* ========================= Theory & Linearity Classifier ========================= */

static inline bool is_num_const(TermArena const &a, u32 tid) {
  NodeOp op = node_op(a.nodes[tid]);
  if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) { return true; }
  if (op == NodeOp::INT_NEG_OP || op == NodeOp::REAL_NEG_OP || op == NodeOp::TO_REAL) {
    NodeOp sub = node_op(a.nodes[a.nodes[tid].a0]);
    return sub == NodeOp::INT_POS || sub == NodeOp::INT_NEG || sub == NodeOp::REAL_LIT;
  }
  return false;
}

static inline u32 sort_theory_bit(SortKind k) {
  if (k == SortKind::USORT) { return THEORY_UF; }
  if (k == SortKind::INT)   { return THEORY_LIA; }
  if (k == SortKind::REAL)  { return THEORY_LRA; }
  if (k == SortKind::BV)    { return THEORY_BV; }
  if (k == SortKind::ARRAY) { return THEORY_ARRAY; }
  if (k == SortKind::DT)    { return THEORY_DT; }
  return 0u;
}

static inline u32 sort_unsup_bit(SortKind k) {
  if (k == SortKind::ARRAY) { return UNSUP_ARRAY; }
  if (k == SortKind::SEQ || k == SortKind::CHAR || k == SortKind::REGLAN) {
    return UNSUP_SEQ_STR;
  }
  return 0u;
}

void classify_dag(TermArena const &a, CnfState &st) {
  u32 mask = 0u; u32 lin = 1u; u32 unsup = 0u;
  u32 n_sy = (a.prob_syms_mark != CPC_NONE_ID) ? a.prob_syms_mark : a.n_syms;
  u32 n_nd = (a.prob_nodes_mark != CPC_NONE_ID) ? a.prob_nodes_mark : a.n_nodes;
  u32 i = 0u;
  while (i < n_sy) {
    SymKind sk = sym_kind(a.syms[i]);
    SortKind rsk = static_cast<SortKind>(a.sorts[a.syms[i].ret_sort].kind);
    unsup = unsup | sort_unsup_bit(rsk);
    if (sk == SymKind::CTOR || sk == SymKind::SEL) {
      mask = mask | THEORY_DT;
    } else if (sk == SymKind::VAR) {
      mask = mask | sort_theory_bit(rsk);
    } else if (sk == SymKind::FUN) {
      u32 ar = sym_arity(a.syms[i]);
      if (ar > 0u) { mask = mask | THEORY_UF; }
      mask = mask | sort_theory_bit(rsk);
      u32 j = 0u;
      while (j < ar) {
        u32 asid = a.pool[a.syms[i].pool_off + j];
        SortKind ask = static_cast<SortKind>(a.sorts[asid].kind);
        mask = mask | sort_theory_bit(ask);
        unsup = unsup | sort_unsup_bit(ask);
        j = j + 1u;
      }
    }
    i = i + 1u;
  }
  i = 0u;
  while (i < n_nd) {
    u32 op = a.nodes[i].op_ar & 0xFFFFu;
    if (i >= 2u) {
      SortKind nsk = static_cast<SortKind>(a.sorts[a.nodes[i].sort_id].kind);
      mask = mask | sort_theory_bit(nsk);
      unsup = unsup | sort_unsup_bit(nsk);
    }
    if (op == static_cast<u32>(NodeOp::INT_POS) || op == static_cast<u32>(NodeOp::INT_NEG) ||
        (op >= 0x0020u && op <= 0x0032u)) {
      mask = mask | THEORY_LIA;
      if (op == static_cast<u32>(NodeOp::TO_REAL)) { mask = mask | THEORY_LRA; }
    } else if (op >= 0x0033u && op <= 0x003Eu) {
      mask = mask | THEORY_LRA;
    } else if (op == static_cast<u32>(NodeOp::BV_LIT) || (op >= 0x0040u && op <= 0x006Eu)) {
      mask = mask | THEORY_BV;
    } else if (op >= 0x0080u && op <= 0x0082u) {
      mask = mask | THEORY_ARRAY;
    } else if (op == static_cast<u32>(NodeOp::STR_LIT)) {
      unsup = unsup | UNSUP_SEQ_STR;
    } else if (op == static_cast<u32>(NodeOp::LAMBDA) ||
               op == static_cast<u32>(NodeOp::DT_UPDATER)) {
      unsup = unsup | UNSUP_LAMBDA;
    } else if (op == static_cast<u32>(NodeOp::FORALL) || op == static_cast<u32>(NodeOp::EXISTS)) {
      mask = mask | THEORY_QUANT;
    } else if (op == static_cast<u32>(NodeOp::DT_TESTER)) {
      mask = mask | THEORY_DT;
    }
    if (op == static_cast<u32>(NodeOp::INT_MUL) || op == static_cast<u32>(NodeOp::REAL_MUL)) {
      if (!is_num_const(a, a.nodes[i].a0) && !is_num_const(a, a.nodes[i].a1)) { lin = 0u; }
    } else if (op == static_cast<u32>(NodeOp::INT_DIV) ||
               op == static_cast<u32>(NodeOp::INT_MOD) ||
               op == static_cast<u32>(NodeOp::REAL_DIV)) {
      if (!is_num_const(a, a.nodes[i].a1)) { lin = 0u; }
    }
    i = i + 1u;
  }
  if ((mask & THEORY_ARRAY) != 0u) { unsup = unsup | UNSUP_ARRAY; }
  if (lin == 0u) { unsup = unsup | UNSUP_NONLINEAR; }
  st.theory_mask = mask;
  st.is_linear = lin;
  st.unsup_flags = unsup;
}

/* ========================= CnfState Lifecycle & Buffers ========================= */

expected<void, FeErr> cnf_init(CnfState &st, TermArena &a) {
  C0Heap *h = a.bump->heap;
  u32 cap_n = next_pow2_cap(a.n_nodes + 64u, 256u);
  st.arena = &a;
  st.cap_t2v = cap_n;      st.n_vars = 0u;        st.cap_v2t = 256u;
  st.n_cl_lits = 0u;       st.cap_cl_lits = 1024u;
  st.n_clauses = 0u;       st.cap_clauses = 256u;
  st.n_steps = 0u;         st.n_step_words = 0u;  st.cap_step_words = 1024u;
  st.cap_todo = 256u;      st.cap_seen = cap_n;
  st.theory_mask = 0u;     st.is_linear = 1u;
  st.unsat_trivial = 0u;   st.unsup_flags = 0u;

  u64 q0 = sd_pages_alloc(h, static_cast<u64>(cap_n) * 4ULL);
  u64 q1 = sd_pages_alloc(h, 1024ULL);
  u64 q2 = sd_pages_alloc(h, 4096ULL);
  u64 q3 = sd_pages_alloc(h, 1024ULL);
  u64 q4 = sd_pages_alloc(h, 1024ULL);
  u64 q5 = sd_pages_alloc(h, 4096ULL);
  u64 q6 = sd_pages_alloc(h, 1024ULL);
  u64 q7 = sd_pages_alloc(h, static_cast<u64>(cap_n) * 4ULL);
  if (q0 == 0ULL || q1 == 0ULL || q2 == 0ULL || q3 == 0ULL ||
      q4 == 0ULL || q5 == 0ULL || q6 == 0ULL || q7 == 0ULL) {
    if (q0 != 0ULL) { sd_pages_free(h, q0, static_cast<u64>(cap_n) * 4ULL); }
    if (q1 != 0ULL) { sd_pages_free(h, q1, 1024ULL); }
    if (q2 != 0ULL) { sd_pages_free(h, q2, 4096ULL); }
    if (q3 != 0ULL) { sd_pages_free(h, q3, 1024ULL); }
    if (q4 != 0ULL) { sd_pages_free(h, q4, 1024ULL); }
    if (q5 != 0ULL) { sd_pages_free(h, q5, 4096ULL); }
    if (q6 != 0ULL) { sd_pages_free(h, q6, 1024ULL); }
    if (q7 != 0ULL) { sd_pages_free(h, q7, static_cast<u64>(cap_n) * 4ULL); }
    return c_err_v(FeErr::OOM);
  }
  st.term_to_var = reinterpret_cast<u32 *>(q0);
  st.var_to_term = reinterpret_cast<u32 *>(q1);
  st.cl_lits     = reinterpret_cast<u32 *>(q2);
  st.cl_off      = reinterpret_cast<u32 *>(q3);
  st.cl_len      = reinterpret_cast<u32 *>(q4);
  st.step_words  = reinterpret_cast<u32 *>(q5);
  st.todo        = reinterpret_cast<u32 *>(q6);
  st.seen        = reinterpret_cast<u32 *>(q7);
  u32 i = 0u;
  while (i < cap_n) { st.term_to_var[i] = 0u; st.seen[i] = 0u; i = i + 1u; }
  st.var_to_term[0] = CPC_NONE_ID;
  return c_ok_v();
}

void cnf_free(CnfState &st) {
  if (st.arena == nullptr || st.arena->bump == nullptr) { return; }
  C0Heap *h = st.arena->bump->heap;
  sd_pages_free(h, reinterpret_cast<u64>(st.term_to_var), static_cast<u64>(st.cap_t2v) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.var_to_term), static_cast<u64>(st.cap_v2t) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.cl_lits), static_cast<u64>(st.cap_cl_lits) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.cl_off), static_cast<u64>(st.cap_clauses) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.cl_len), static_cast<u64>(st.cap_clauses) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.step_words),
                static_cast<u64>(st.cap_step_words) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.todo), static_cast<u64>(st.cap_todo) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(st.seen), static_cast<u64>(st.cap_seen) * 4ULL);
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) sd_cnf_enc "
#include \"sundance_cnf.hpp\"

namespace sundance {

static expected<void, FeErr> ensure_node_maps(CnfState &st, u32 tid) {
  C0Heap *h = st.arena->bump->heap;
  if (tid >= st.cap_t2v) {
    u32 old_c = st.cap_t2v;
    u64 np = grow_pages(h, reinterpret_cast<u64>(st.term_to_var), &st.cap_t2v, tid + 1u, 4ULL);
    if (np == 0ULL) { return c_err_v(FeErr::OOM); }
    st.term_to_var = reinterpret_cast<u32 *>(np);
    u32 i = old_c; while (i < st.cap_t2v) { st.term_to_var[i] = 0u; i = i + 1u; }
  }
  if (tid >= st.cap_seen) {
    u32 old_c = st.cap_seen;
    u64 np = grow_pages(h, reinterpret_cast<u64>(st.seen), &st.cap_seen, tid + 1u, 4ULL);
    if (np == 0ULL) { return c_err_v(FeErr::OOM); }
    st.seen = reinterpret_cast<u32 *>(np);
    u32 i = old_c; while (i < st.cap_seen) { st.seen[i] = 0u; i = i + 1u; }
  }
  return c_ok_v();
}

static expected<void, FeErr> add_clause(CnfState &st, const u32 *lits, u32 nl) {
  C0Heap *h = st.arena->bump->heap;
  u64 ql = grow_pages(h, reinterpret_cast<u64>(st.cl_lits),
                      &st.cap_cl_lits, st.n_cl_lits + nl, 4ULL);
  if (ql == 0ULL) { return c_err_v(FeErr::OOM); }
  st.cl_lits = reinterpret_cast<u32 *>(ql);
  if (st.n_clauses >= st.cap_clauses) {
    u32 old_c = st.cap_clauses;
    u32 ncap = next_pow2_cap(st.n_clauses + 1u, old_c);
    u64 qo = sd_pages_realloc(h, reinterpret_cast<u64>(st.cl_off),
      static_cast<u64>(old_c) * 4ULL, static_cast<u64>(ncap) * 4ULL);
    u64 qn = sd_pages_realloc(h, reinterpret_cast<u64>(st.cl_len),
      static_cast<u64>(old_c) * 4ULL, static_cast<u64>(ncap) * 4ULL);
    if (qo == 0ULL || qn == 0ULL) { return c_err_v(FeErr::OOM); }
    st.cl_off = reinterpret_cast<u32 *>(qo); st.cl_len = reinterpret_cast<u32 *>(qn);
    st.cap_clauses = ncap;
  }
  u32 off = st.n_cl_lits; u32 i = 0u;
  while (i < nl) { st.cl_lits[off + i] = lits[i]; i = i + 1u; }
  st.n_cl_lits = off + nl;
  st.cl_off[st.n_clauses] = off;
  st.cl_len[st.n_clauses] = nl;
  st.n_clauses = st.n_clauses + 1u;
  return c_ok_v();
}

static expected<u32, FeErr> emit_step(CnfState &st, StepOp opc, u32 concl,
                                      const u32 *words, u32 np_na) {
  u32 np = np_na & 0xFFFFu;
  u32 na = np_na >> 16;
  u32 nw = np + na;
  u32 need = st.n_step_words + 4u + nw;
  u64 qw = grow_pages(st.arena->bump->heap, reinterpret_cast<u64>(st.step_words),
                      &st.cap_step_words, need, 4ULL);
  if (qw == 0ULL) { return c_err_u(FeErr::OOM); }
  st.step_words = reinterpret_cast<u32 *>(qw);
  u32 p = st.n_step_words;
  st.step_words[p]      = pack_step_w0(opc, 0u);
  st.step_words[p + 1u] = concl;
  st.step_words[p + 2u] = np;
  st.step_words[p + 3u] = na;
  p = p + 4u;
  u32 i = 0u;
  while (i < nw) { st.step_words[p] = words[i]; p = p + 1u; i = i + 1u; }
  st.n_step_words = p;
  u32 sid = st.n_steps;
  st.n_steps = sid + 1u;
  return c_ok_u(sid);
}

static expected<u32, FeErr> ensure_var(CnfState &st, u32 tid) {
  TRY_VOID(ensure_node_maps(st, tid));
  u32 v = st.term_to_var[tid];
  if (v != 0u) { return c_ok_u(v); }
  u32 nv = st.n_vars + 1u;
  u64 qv = grow_pages(st.arena->bump->heap, reinterpret_cast<u64>(st.var_to_term),
                      &st.cap_v2t, nv + 1u, 4ULL);
  if (qv == 0ULL) { return c_err_u(FeErr::OOM); }
  st.var_to_term = reinterpret_cast<u32 *>(qv);
  st.term_to_var[tid] = nv;
  st.var_to_term[nv] = tid;
  st.n_vars = nv;
  return c_ok_u(nv);
}

static expected<u32, FeErr> tseitin_lit(CnfState &st, CnfWork &w, u32 tid) {
  TermArena &a = *st.arena;
  bool neg = false; u32 cur = tid;
  while (node_op(a.nodes[cur]) == NodeOp::NOT) {
    cur = a.nodes[cur].a0; neg = !neg;
  }
  if (cur == a.tid_true || cur == a.tid_false) {
    TRY_VOID(ensure_node_maps(st, a.tid_true));
    bool had = (st.term_to_var[a.tid_true] != 0u);
    TRY(auto vt, ensure_var(st, a.tid_true));
    if (!had) {
      w.small[0] = Lit::from_var(vt, false).raw();
      TRY_VOID(add_clause(st, w.small, 1u));
      TRY(auto _s, emit_step(st, static_cast<StepOp>(0x0016u), a.tid_true, nullptr, 0u));
    }
    bool flip = (cur == a.tid_false) ? !neg : neg;
    return c_ok_u(Lit::from_var(vt, flip).raw());
  }
  TRY(auto v, ensure_var(st, cur));
  if (st.seen[cur] == 0u && is_tseitin_op(a, cur)) {
    st.seen[cur] = 1u;
    u64 qt = grow_pages(a.bump->heap, reinterpret_cast<u64>(st.todo),
                        &st.cap_todo, w.todo_len + 1u, 4ULL);
    if (qt == 0ULL) { return c_err_u(FeErr::OOM); }
    st.todo = reinterpret_cast<u32 *>(qt);
    st.todo[w.todo_len] = cur;
    w.todo_len = w.todo_len + 1u;
  }
  return c_ok_u(Lit::from_var(v, neg).raw());
}

static inline expected<u32, FeErr> mk_or2(TermArena &a, u32 x, u32 y) {
  return arena_mk_binary(a, NodeOp::OR, x, y, a.sid_bool);
}

static inline expected<u32, FeErr> mk_or3(TermArena &a, u32 *buf, u32 x, u32 y, u32 z) {
  buf[0] = x; buf[1] = y; buf[2] = z;
  span<const u32> sp(buf, 3ULL);
  return arena_mk_pooled(a, NodeOp::OR, sp, a.sid_bool);
}

static expected<void, FeErr> emit_cl_step(CnfState &st, CnfWork &w, StepOp opc,
                                          u32 f_tid, u32 n_lits) {
  TRY_VOID(add_clause(st, w.small, n_lits));
  u32 concl = 0u;
  if (n_lits == 2u) {
    TRY(auto c2, mk_or2(*st.arena, w.small[8], w.small[9]));
    concl = c2;
  } else {
    TRY(auto c3, mk_or3(*st.arena, w.small + 8ULL, w.small[8], w.small[9], w.small[10]));
    concl = c3;
  }
  w.small[4] = f_tid;
  TRY(auto _s, emit_step(st, opc, concl, w.small + 4ULL, 1u << 16));
  return c_ok_v();
}

static inline void set_cl2(CnfWork &w, u32 l0, u32 l1, u32 c0, u32 c1) {
  w.small[0] = l0; w.small[1] = l1; w.small[8] = c0; w.small[9] = c1;
}

static inline void set_cl3(CnfWork &w, u32 l0, u32 l1, u32 l2, u32 c0, u32 c1, u32 c2) {
  w.small[0] = l0; w.small[1] = l1; w.small[2] = l2;
  w.small[8] = c0; w.small[9] = c1; w.small[10] = c2;
}

static expected<void, FeErr> ensure_work_k(TermArena &a, CnfWork &w, u32 need) {
  if (need <= w.cap_k) { return c_ok_v(); }
  C0Heap *h = a.bump->heap;
  u32 old_c = w.cap_k;
  u32 ncap = next_pow2_cap(need, old_c);
  u64 q0 = sd_pages_realloc(h, reinterpret_cast<u64>(w.kids),
    static_cast<u64>(old_c) * 4ULL, static_cast<u64>(ncap) * 4ULL);
  u64 q1 = sd_pages_realloc(h, reinterpret_cast<u64>(w.lits),
    static_cast<u64>(old_c) * 4ULL, static_cast<u64>(ncap) * 4ULL);
  u64 q2 = sd_pages_realloc(h, reinterpret_cast<u64>(w.nots),
    static_cast<u64>(old_c) * 4ULL, static_cast<u64>(ncap) * 4ULL);
  if (q0 == 0ULL || q1 == 0ULL || q2 == 0ULL) { return c_err_v(FeErr::OOM); }
  w.kids = reinterpret_cast<u32 *>(q0);
  w.lits = reinterpret_cast<u32 *>(q1);
  w.nots = reinterpret_cast<u32 *>(q2);
  w.cap_k = ncap;
  return c_ok_v();
}

static expected<void, FeErr> emit_tseitin_node(CnfState &st, CnfWork &w, u32 tid) {
  TermArena &a = *st.arena;
  NodeOp op = node_op(a.nodes[tid]);
  TRY(auto vf, ensure_var(st, tid));
  Lit lf = Lit::from_var(vf, false);
  Lit nlf = ~lf;
  TRY(auto not_f, arena_mk_not(a, tid));

  if (op == NodeOp::AND || op == NodeOp::OR) {
    u32 nc = node_n_children(a, tid);
    TRY_VOID(ensure_work_k(a, w, nc + 2u));
    u32 i = 0u;
    while (i < nc) { w.kids[i] = node_child_at(a, tid, i); i = i + 1u; }
    if (op == NodeOp::AND) {
      w.lits[0] = lf.raw(); w.nots[0] = tid;
      i = 0u;
      while (i < nc) {
        u32 ci = w.kids[i];
        TRY(auto lci_r, tseitin_lit(st, w, ci));
        Lit lci(lci_r);
        w.lits[i + 1u] = (~lci).raw();
        TRY(auto nci, arena_mk_not(a, ci));
        w.nots[i + 1u] = nci;
        w.small[0] = nlf.raw(); w.small[1] = lci.raw();
        TRY_VOID(add_clause(st, w.small, 2u));
        TRY(auto concl, mk_or2(a, not_f, ci));
        w.small[4] = tid; w.small[5] = i;
        TRY(auto _s, emit_step(st, StepOp::CNF_AND_POS, concl, w.small + 4ULL, 2u << 16));
        i = i + 1u;
      }
      TRY_VOID(add_clause(st, w.lits, nc + 1u));
      span<const u32> nsp(w.nots, static_cast<u64>(nc + 1u));
      TRY(auto nconcl, arena_mk_node(a, NodeOp::OR, nsp, a.sid_bool));
      w.small[4] = tid;
      TRY(auto _s, emit_step(st, StepOp::CNF_AND_NEG, nconcl, w.small + 4ULL, 1u << 16));
      return c_ok_v();
    } else {
      w.lits[0] = nlf.raw(); w.nots[0] = not_f;
      i = 0u;
      while (i < nc) {
        u32 ci = w.kids[i];
        TRY(auto lci_r, tseitin_lit(st, w, ci));
        Lit lci(lci_r);
        w.lits[i + 1u] = lci.raw();
        w.nots[i + 1u] = ci;
        i = i + 1u;
      }
      TRY_VOID(add_clause(st, w.lits, nc + 1u));
      span<const u32> psp(w.nots, static_cast<u64>(nc + 1u));
      TRY(auto pconcl, arena_mk_node(a, NodeOp::OR, psp, a.sid_bool));
      w.small[4] = tid;
      TRY(auto _s, emit_step(st, StepOp::CNF_OR_POS, pconcl, w.small + 4ULL, 1u << 16));
      i = 0u;
      while (i < nc) {
        u32 ci = w.kids[i];
        Lit lci(w.lits[i + 1u]);
        TRY(auto nci, arena_mk_not(a, ci));
        w.small[0] = lf.raw(); w.small[1] = (~lci).raw();
        TRY_VOID(add_clause(st, w.small, 2u));
        TRY(auto concl, mk_or2(a, tid, nci));
        w.small[4] = tid; w.small[5] = i;
        TRY(auto _s, emit_step(st, StepOp::CNF_OR_NEG, concl, w.small + 4ULL, 2u << 16));
        i = i + 1u;
      }
      return c_ok_v();
    }
  }
  if (op == NodeOp::IMPLIES) {
    u32 x = a.nodes[tid].a0; u32 y = a.nodes[tid].a1;
    TRY(auto lx_r, tseitin_lit(st, w, x)); TRY(auto ly_r, tseitin_lit(st, w, y));
    Lit lx(lx_r); Lit ly(ly_r);
    TRY(auto nx, arena_mk_not(a, x)); TRY(auto ny, arena_mk_not(a, y));
    set_cl3(w, nlf.raw(), (~lx).raw(), ly.raw(), not_f, nx, y);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_IMPLIES_POS, tid, 3u));
    set_cl2(w, lf.raw(), lx.raw(), tid, x);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_IMPLIES_NEG1, tid, 2u));
    set_cl2(w, lf.raw(), (~ly).raw(), tid, ny);
    return emit_cl_step(st, w, StepOp::CNF_IMPLIES_NEG2, tid, 2u);
  }
  if (op == NodeOp::EQ) {
    u32 x = a.nodes[tid].a0; u32 y = a.nodes[tid].a1;
    TRY(auto lx_r, tseitin_lit(st, w, x)); TRY(auto ly_r, tseitin_lit(st, w, y));
    Lit lx(lx_r); Lit ly(ly_r);
    TRY(auto nx, arena_mk_not(a, x)); TRY(auto ny, arena_mk_not(a, y));
    set_cl3(w, nlf.raw(), (~lx).raw(), ly.raw(), not_f, nx, y);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_EQUIV_POS1, tid, 3u));
    set_cl3(w, nlf.raw(), lx.raw(), (~ly).raw(), not_f, x, ny);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_EQUIV_POS2, tid, 3u));
    set_cl3(w, lf.raw(), lx.raw(), ly.raw(), tid, x, y);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_EQUIV_NEG1, tid, 3u));
    set_cl3(w, lf.raw(), (~lx).raw(), (~ly).raw(), tid, nx, ny);
    return emit_cl_step(st, w, StepOp::CNF_EQUIV_NEG2, tid, 3u);
  }
  if (op == NodeOp::XOR) {
    u32 x = a.nodes[tid].a0; u32 y = a.nodes[tid].a1;
    TRY(auto lx_r, tseitin_lit(st, w, x)); TRY(auto ly_r, tseitin_lit(st, w, y));
    Lit lx(lx_r); Lit ly(ly_r);
    TRY(auto nx, arena_mk_not(a, x)); TRY(auto ny, arena_mk_not(a, y));
    set_cl3(w, nlf.raw(), lx.raw(), ly.raw(), not_f, x, y);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_XOR_POS1, tid, 3u));
    set_cl3(w, nlf.raw(), (~lx).raw(), (~ly).raw(), not_f, nx, ny);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_XOR_POS2, tid, 3u));
    set_cl3(w, lf.raw(), (~lx).raw(), ly.raw(), tid, nx, y);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_XOR_NEG1, tid, 3u));
    set_cl3(w, lf.raw(), lx.raw(), (~ly).raw(), tid, x, ny);
    return emit_cl_step(st, w, StepOp::CNF_XOR_NEG2, tid, 3u);
  }
  if (op == NodeOp::ITE) {
    u32 po = a.nodes[tid].a0;
    u32 c = a.pool[po]; u32 t = a.pool[po + 1u]; u32 e = a.pool[po + 2u];
    TRY(auto lc_r, tseitin_lit(st, w, c));
    TRY(auto lt_r, tseitin_lit(st, w, t));
    TRY(auto le_r, tseitin_lit(st, w, e));
    Lit lc(lc_r); Lit lt(lt_r); Lit le(le_r);
    TRY(auto nc, arena_mk_not(a, c));
    TRY(auto nt, arena_mk_not(a, t));
    TRY(auto ne, arena_mk_not(a, e));
    set_cl3(w, nlf.raw(), (~lc).raw(), lt.raw(), not_f, nc, t);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_ITE_POS1, tid, 3u));
    set_cl3(w, nlf.raw(), lc.raw(), le.raw(), not_f, c, e);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_ITE_POS2, tid, 3u));
    set_cl3(w, nlf.raw(), lt.raw(), le.raw(), not_f, t, e);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_ITE_POS3, tid, 3u));
    set_cl3(w, lf.raw(), (~lc).raw(), (~lt).raw(), tid, nc, nt);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_ITE_NEG1, tid, 3u));
    set_cl3(w, lf.raw(), lc.raw(), (~le).raw(), tid, c, ne);
    TRY_VOID(emit_cl_step(st, w, StepOp::CNF_ITE_NEG2, tid, 3u));
    set_cl3(w, lf.raw(), (~lt).raw(), (~le).raw(), tid, nt, ne);
    return emit_cl_step(st, w, StepOp::CNF_ITE_NEG3, tid, 3u);
  }
  return c_ok_v();
}

static bool is_pure_clause_or(TermArena const &a, u32 tid) {
  if (node_op(a.nodes[tid]) != NodeOp::OR) { return false; }
  ArityCode ar = node_arity(a.nodes[tid]);
  if (ar != ArityCode::INLINE2 && ar != ArityCode::POOLED) { return false; }
  u32 nc = node_n_children(a, tid);
  if (nc < 2u) { return false; }
  u32 i = 0u;
  while (i < nc) {
    u32 ci = node_child_at(a, tid, i);
    if (node_op(a.nodes[ci]) == NodeOp::NOT && node_arity(a.nodes[ci]) == ArityCode::INLINE1) {
      if (!is_pure_bool_atom(a, a.nodes[ci].a0)) { return false; }
    } else if (!is_pure_bool_atom(a, ci)) {
      return false;
    }
    i = i + 1u;
  }
  return true;
}

static expected<void, FeErr> emit_pure_or_clause(CnfState &st, CnfWork &w, u32 or_tid) {
  TermArena &a = *st.arena;
  u32 nc = node_n_children(a, or_tid);
  TRY_VOID(ensure_work_k(a, w, nc + 1u));
  u32 k = 0u;
  while (k < nc) {
    u32 dk = node_child_at(a, or_tid, k);
    TRY(auto lr, tseitin_lit(st, w, dk));
    w.lits[k] = lr;
    k = k + 1u;
  }
  return add_clause(st, w.lits, nc);
}

expected<void, FeErr> tseitin_encode_all(CnfState &st) {
  TermArena &a = *st.arena;
  C0Heap *h = a.bump->heap;
  u64 pw = sd_bump_alloc(a.bump, sizeof(CnfWork), 8ULL);
  if (pw == 0ULL) { return c_err_v(FeErr::OOM); }
  CnfWork *w = reinterpret_cast<CnfWork *>(pw);
  w->cap_k = 256u; w->todo_len = 0u;
  u64 q0 = sd_pages_alloc(h, 1024ULL); u64 q1 = sd_pages_alloc(h, 1024ULL);
  u64 q2 = sd_pages_alloc(h, 1024ULL); u64 q3 = sd_pages_alloc(h, 256ULL);
  if (q0 == 0ULL || q1 == 0ULL || q2 == 0ULL || q3 == 0ULL) {
    if (q0 != 0ULL) { sd_pages_free(h, q0, 1024ULL); }
    if (q1 != 0ULL) { sd_pages_free(h, q1, 1024ULL); }
    if (q2 != 0ULL) { sd_pages_free(h, q2, 1024ULL); }
    if (q3 != 0ULL) { sd_pages_free(h, q3, 256ULL); }
    return c_err_v(FeErr::OOM);
  }
  w->kids  = reinterpret_cast<u32 *>(q0);
  w->lits  = reinterpret_cast<u32 *>(q1);
  w->nots  = reinterpret_cast<u32 *>(q2);
  w->small = reinterpret_cast<u32 *>(q3);

  FeErr err = FeErr::OK;
  u32 ai = 0u;
  while (ai < a.n_asserts && err == FeErr::OK) {
    u32 atid = a.asserts[ai];
    w->small[4] = ai;
    auto af = emit_step(st, StepOp::ASSUME, atid, w->small + 4ULL, 1u << 16);
    if (!af.is_ok()) { err = af.error_unchecked(); break; }
    u32 afact = af.value_unchecked();
    if (atid == a.tid_true) { ai = ai + 1u; continue; }
    if (atid == a.tid_false) {
      st.unsat_trivial = 1u;
      auto ec = add_clause(st, nullptr, 0u);
      if (!ec.is_ok()) { err = ec.error_unchecked(); break; }
      ai = ai + 1u; continue;
    }
    if (node_op(a.nodes[atid]) == NodeOp::AND) {
      u32 nc = node_n_children(a, atid);
      auto ek = ensure_work_k(a, *w, nc + 1u);
      if (!ek.is_ok()) { err = ek.error_unchecked(); break; }
      u32 j = 0u;
      while (j < nc) { w->kids[j] = node_child_at(a, atid, j); j = j + 1u; }
      j = 0u;
      while (j < nc && err == FeErr::OK) {
        u32 cj = w->kids[j];
        w->small[4] = afact; w->small[5] = j;
        auto es = emit_step(st, StepOp::AND_ELIM, cj, w->small + 4ULL, 1u | (1u << 16));
        if (!es.is_ok()) { err = es.error_unchecked(); break; }
        if (cj == a.tid_false) {
          st.unsat_trivial = 1u;
          auto ec = add_clause(st, nullptr, 0u);
          if (!ec.is_ok()) { err = ec.error_unchecked(); break; }
        } else if (cj != a.tid_true) {
          if (is_pure_clause_or(a, cj)) {
            auto pc = emit_pure_or_clause(st, *w, cj);
            if (!pc.is_ok()) { err = pc.error_unchecked(); break; }
          } else {
            auto lr = tseitin_lit(st, *w, cj);
            if (!lr.is_ok()) { err = lr.error_unchecked(); break; }
            w->small[0] = lr.value_unchecked();
            auto ac = add_clause(st, w->small, 1u);
            if (!ac.is_ok()) { err = ac.error_unchecked(); break; }
          }
        }
        j = j + 1u;
      }
    } else if (is_pure_clause_or(a, atid)) {
      auto pc = emit_pure_or_clause(st, *w, atid);
      if (!pc.is_ok()) { err = pc.error_unchecked(); break; }
    } else {
      auto lr = tseitin_lit(st, *w, atid);
      if (!lr.is_ok()) { err = lr.error_unchecked(); break; }
      w->small[0] = lr.value_unchecked();
      auto ac = add_clause(st, w->small, 1u);
      if (!ac.is_ok()) { err = ac.error_unchecked(); break; }
    }
    ai = ai + 1u;
  }

  u32 head = 0u;
  while (head < w->todo_len && err == FeErr::OK) {
    u32 cur = st.todo[head]; head = head + 1u;
    auto er = emit_tseitin_node(st, *w, cur);
    if (!er.is_ok()) { err = er.error_unchecked(); break; }
  }

  sd_pages_free(h, reinterpret_cast<u64>(w->kids), static_cast<u64>(w->cap_k) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(w->lits), static_cast<u64>(w->cap_k) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(w->nots), static_cast<u64>(w->cap_k) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(w->small), 256ULL);
  if (err != FeErr::OK) { return c_err_v(err); }
  return c_ok_v();
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) sd_cnf_ser "
#include \"sundance_cnf.hpp\"

namespace sundance {

/* ========================= CERT & DIMACS Serializers ========================= */

static inline u64 write_u32_slice_aligned(u8 *dst, u64 off, const u32 *src, u32 cnt) {
  u32 i = 0u;
  while (i < cnt) {
    write_u32_le(dst + off, src[i]); off = off + 4ULL; i = i + 1u;
  }
  if ((cnt & 1u) != 0u) { write_u32_le(dst + off, 0u); off = off + 4ULL; }
  return off;
}

expected<u64, FeErr> cnf_serialize_cert(CnfState const &st, u8 *out_buf, u64 out_cap) {
  TermArena const &a = *st.arena;
  u32 ms  = (a.prob_sorts_mark != CPC_NONE_ID) ? a.prob_sorts_mark : a.n_sorts;
  u32 msy = (a.prob_syms_mark  != CPC_NONE_ID) ? a.prob_syms_mark  : a.n_syms;
  u32 mn  = (a.prob_nodes_mark != CPC_NONE_ID) ? a.prob_nodes_mark : a.n_nodes;
  u32 mp  = (a.prob_pool_mark  != CPC_NONE_ID) ? a.prob_pool_mark  : a.n_pool;
  u32 ml  = (a.prob_lits_mark  != CPC_NONE_ID) ? a.prob_lits_mark  : a.n_lits;
  u32 ns_x  = a.n_sorts - ms;
  u32 nsy_x = a.n_syms  - msy;
  u32 nn_x  = a.n_nodes - mn;
  u32 np_x  = a.n_pool  - mp;
  u32 nl_x  = a.n_lits  - ml;
  u32 aux_bytes = st.n_vars * 8u;

  u64 total = 64ULL
    + static_cast<u64>(ns_x) * 16ULL
    + static_cast<u64>(nsy_x) * 16ULL
    + static_cast<u64>(nn_x) * 16ULL
    + align8_u64(static_cast<u64>(np_x) * 4ULL)
    + static_cast<u64>(nl_x) * 8ULL
    + align8_u64(static_cast<u64>(st.n_step_words) * 4ULL)
    + align8_u64(static_cast<u64>(aux_bytes));
  if (out_buf == nullptr || total > out_cap || total > 0xFFFFFFFFULL) {
    return c_err_64(FeErr::BUF_TOO_SMALL);
  }

  write_u32_le(out_buf + 0ULL,  CPC_CERT_MAGIC);
  write_u32_le(out_buf + 4ULL,  CPC_WIRE_VERSION);
  write_u32_le(out_buf + 8ULL,  ns_x);
  write_u32_le(out_buf + 12ULL, nsy_x);
  write_u32_le(out_buf + 16ULL, nn_x);
  write_u32_le(out_buf + 20ULL, np_x);
  write_u32_le(out_buf + 24ULL, nl_x);
  write_u32_le(out_buf + 28ULL, st.n_steps);
  write_u32_le(out_buf + 32ULL, st.n_step_words);
  write_u32_le(out_buf + 36ULL, 0u);
  write_u32_le(out_buf + 40ULL, 0u);
  write_u32_le(out_buf + 44ULL, aux_bytes);
  write_u32_le(out_buf + 48ULL, 0u);
  write_u32_le(out_buf + 52ULL, 0u);
  write_u32_le(out_buf + 56ULL, 0u);
  write_u32_le(out_buf + 60ULL, 0u);

  u64 off = 64ULL;
  u32 i = 0u;
  while (i < ns_x) {
    u32 idx = ms + i;
    write_u32_le(out_buf + off + 0ULL,  a.sorts[idx].self);
    write_u32_le(out_buf + off + 4ULL,  a.sorts[idx].kind);
    write_u32_le(out_buf + off + 8ULL,  a.sorts[idx].a);
    write_u32_le(out_buf + off + 12ULL, a.sorts[idx].b);
    off = off + 16ULL; i = i + 1u;
  }
  i = 0u;
  while (i < nsy_x) {
    u32 idx = msy + i;
    u32 ar = sym_arity(a.syms[idx]);
    u32 poff = (ar > 0u) ? (a.syms[idx].pool_off - mp) : 0u;
    write_u32_le(out_buf + off + 0ULL,  a.syms[idx].self);
    write_u32_le(out_buf + off + 4ULL,  a.syms[idx].kind_arity);
    write_u32_le(out_buf + off + 8ULL,  a.syms[idx].ret_sort);
    write_u32_le(out_buf + off + 12ULL, poff);
    off = off + 16ULL; i = i + 1u;
  }
  i = 0u;
  while (i < nn_x) {
    u32 idx = mn + i;
    u32 a0 = a.nodes[idx].a0;
    ArityCode ar = node_arity(a.nodes[idx]);
    if (ar == ArityCode::POOLED || ar == ArityCode::SYM_APP) { a0 = a0 - mp; }
    else if (ar == ArityCode::LITERAL) { a0 = a0 - ml; }
    write_u32_le(out_buf + off + 0ULL,  a0);
    write_u32_le(out_buf + off + 4ULL,  a.nodes[idx].a1);
    write_u32_le(out_buf + off + 8ULL,  a.nodes[idx].op_ar);
    write_u32_le(out_buf + off + 12ULL, a.nodes[idx].sort_id);
    off = off + 16ULL; i = i + 1u;
  }
  off = write_u32_slice_aligned(out_buf, off, a.pool + mp, np_x);
  i = 0u;
  while (i < nl_x) {
    write_u64_le(out_buf + off, a.lits[ml + i]); off = off + 8ULL; i = i + 1u;
  }
  off = write_u32_slice_aligned(out_buf, off, st.step_words, st.n_step_words);
  i = 1u;
  while (i <= st.n_vars) {
    write_u32_le(out_buf + off, i);
    write_u32_le(out_buf + off + 4ULL, st.var_to_term[i]);
    off = off + 8ULL;
    i = i + 1u;
  }
  return c_ok_64(off);
}

static inline u64 put_byte(u8 *out, u64 cap, u64 pos, u8 b) {
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  out[pos] = b;
  return pos + 1ULL;
}

static u64 put_dec_u32(u8 *out, u64 cap, u64 pos, u32 val) {
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u32 div = 1u;
  while (val / 10u >= div) { div = div * 10u; }
  while (div > 0u) {
    u32 d = val / div;
    pos = put_byte(out, cap, pos, static_cast<u8>(48u + d));
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return pos; }
    val = val - d * div;
    div = div / 10u;
  }
  return pos;
}

expected<u64, FeErr> cnf_serialize_dimacs(CnfState const &st, u8 *out_buf, u64 out_cap) {
  if (out_buf == nullptr) { return c_err_64(FeErr::BUF_TOO_SMALL); }
  u64 pos = 0ULL;
  pos = put_byte(out_buf, out_cap, pos, 112u);
  pos = put_byte(out_buf, out_cap, pos, 32u);
  pos = put_byte(out_buf, out_cap, pos, 99u);
  pos = put_byte(out_buf, out_cap, pos, 110u);
  pos = put_byte(out_buf, out_cap, pos, 102u);
  pos = put_byte(out_buf, out_cap, pos, 32u);
  pos = put_dec_u32(out_buf, out_cap, pos, st.n_vars);
  pos = put_byte(out_buf, out_cap, pos, 32u);
  pos = put_dec_u32(out_buf, out_cap, pos, st.n_clauses);
  pos = put_byte(out_buf, out_cap, pos, 10u);
  if (pos == 0xFFFFFFFFFFFFFFFFULL) { return c_err_64(FeErr::BUF_TOO_SMALL); }
  u32 ci = 0u;
  while (ci < st.n_clauses) {
    u32 off = st.cl_off[ci]; u32 len = st.cl_len[ci]; u32 j = 0u;
    while (j < len) {
      Lit l(st.cl_lits[off + j]);
      if (l.is_neg()) { pos = put_byte(out_buf, out_cap, pos, 45u); }
      pos = put_dec_u32(out_buf, out_cap, pos, l.var());
      pos = put_byte(out_buf, out_cap, pos, 32u);
      if (pos == 0xFFFFFFFFFFFFFFFFULL) { return c_err_64(FeErr::BUF_TOO_SMALL); }
      j = j + 1u;
    }
    pos = put_byte(out_buf, out_cap, pos, 48u);
    pos = put_byte(out_buf, out_cap, pos, 10u);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return c_err_64(FeErr::BUF_TOO_SMALL); }
    ci = ci + 1u;
  }
  return c_ok_64(pos);
}

/* ========================= Top-Level 6-Arg C Entrypoint ========================= */

static inline void write_summary_err(u8 *out_ptr, FeErr err) {
  u32 i = 0u;
  while (i < 26u) {
    write_u32_le(out_ptr + static_cast<u64>(i) * 4ULL, 0u);
    i = i + 1u;
  }
  write_u32_le(out_ptr + 4ULL, static_cast<u32>(err));
}

static u64 run_frontend_core(
    const u8 *in_ptr, u64 in_len_and_target,
    u8 *out_ptr, u64 out_cap,
    u8 *heap_ptr, u64 heap_cap) {
  if (out_ptr == nullptr || out_cap < sizeof(FrontendSummary)) { return 0ULL; }
  write_summary_err(out_ptr, FeErr::OK);
  u64 in_len = in_len_and_target & 0xFFFFFFFFULL;
  u32 target_cs = static_cast<u32>(in_len_and_target >> 32);
  if (in_ptr == nullptr || in_len > 0x7FFFFFFFULL) {
    write_summary_err(out_ptr, FeErr::SYNTAX); return 0ULL;
  }
  if (heap_ptr == nullptr || heap_cap < 65536ULL) {
    write_summary_err(out_ptr, FeErr::OOM); return 0ULL;
  }

  PageBump *bump = reinterpret_cast<PageBump *>(heap_ptr);
  StrPool *strs = reinterpret_cast<StrPool *>(heap_ptr + 64ULL);
  TermArena *arena = reinterpret_cast<TermArena *>(heap_ptr + 128ULL);
  CnfState *cnf = reinterpret_cast<CnfState *>(heap_ptr + 512ULL);

  u64 pool_base = reinterpret_cast<u64>(heap_ptr) + 4096ULL;
  u64 pool_cap = heap_cap - 4096ULL;
  if (sd_bump_init(bump, pool_base, pool_cap) == 0u) {
    write_summary_err(out_ptr, FeErr::OOM); return 0ULL;
  }
  auto r_sp = str_pool_init(*strs, bump);
  if (!r_sp.is_ok()) { write_summary_err(out_ptr, r_sp.error_unchecked()); return 0ULL; }
  auto r_ar = arena_init(*arena, bump, strs);
  if (!r_ar.is_ok()) { write_summary_err(out_ptr, r_ar.error_unchecked()); return 0ULL; }
  arena->target_check_sat = target_cs;

  bool is_cpc1 = (in_len >= 64ULL && read_u32_le(in_ptr) == CPC_PROB_MAGIC);
  if (is_cpc1 && target_cs != CPC_NONE_ID) {
    write_summary_err(out_ptr, FeErr::SYNTAX); return 0ULL;
  }
  auto r_in = load_input_bytes(*arena, in_ptr, in_len);
  if (!r_in.is_ok()) { write_summary_err(out_ptr, r_in.error_unchecked()); return 0ULL; }
  if (!is_cpc1) {
    auto r_pp = preprocess_asserts(*arena);
    if (!r_pp.is_ok()) { write_summary_err(out_ptr, r_pp.error_unchecked()); return 0ULL; }
    arena_mark_prob_end(*arena);
  }

  auto r_ci = cnf_init(*cnf, *arena);
  if (!r_ci.is_ok()) { write_summary_err(out_ptr, r_ci.error_unchecked()); return 0ULL; }
  classify_dag(*arena, *cnf);
  auto r_ts = tseitin_encode_all(*cnf);
  if (!r_ts.is_ok()) {
    cnf_free(*cnf); write_summary_err(out_ptr, r_ts.error_unchecked()); return 0ULL;
  }

  u64 prob_off = sizeof(FrontendSummary);
  auto r_pb = arena_serialize_prob(*arena, out_ptr + prob_off, out_cap - prob_off);
  if (!r_pb.is_ok()) {
    cnf_free(*cnf); write_summary_err(out_ptr, r_pb.error_unchecked()); return 0ULL;
  }
  u64 prob_len = r_pb.value_unchecked();
  u64 cert_off = align8_u64(prob_off + prob_len);
  if (cert_off > out_cap) {
    cnf_free(*cnf); write_summary_err(out_ptr, FeErr::BUF_TOO_SMALL); return 0ULL;
  }
  auto r_ct = cnf_serialize_cert(*cnf, out_ptr + cert_off, out_cap - cert_off);
  if (!r_ct.is_ok()) {
    cnf_free(*cnf); write_summary_err(out_ptr, r_ct.error_unchecked()); return 0ULL;
  }
  u64 cert_len = r_ct.value_unchecked();
  u64 dimacs_off = align8_u64(cert_off + cert_len);
  if (dimacs_off > out_cap) {
    cnf_free(*cnf); write_summary_err(out_ptr, FeErr::BUF_TOO_SMALL); return 0ULL;
  }
  auto r_dm = cnf_serialize_dimacs(*cnf, out_ptr + dimacs_off, out_cap - dimacs_off);
  if (!r_dm.is_ok()) {
    cnf_free(*cnf); write_summary_err(out_ptr, r_dm.error_unchecked()); return 0ULL;
  }
  u64 dimacs_len = r_dm.value_unchecked();
  u64 annot_off = 0ULL;
  if (arena->n_patterns > 0u || arena->n_named > 0u) {
    annot_off = align8_u64(dimacs_off + dimacs_len);
    if (annot_off > out_cap) {
      cnf_free(*cnf); write_summary_err(out_ptr, FeErr::BUF_TOO_SMALL); return 0ULL;
    }
    auto r_an = arena_serialize_annots(*arena, out_ptr + annot_off, out_cap - annot_off);
    if (!r_an.is_ok()) {
      cnf_free(*cnf); write_summary_err(out_ptr, r_an.error_unchecked()); return 0ULL;
    }
  }

  u32 n_sorts_p = (arena->prob_sorts_mark != CPC_NONE_ID) ? arena->prob_sorts_mark : arena->n_sorts;
  u32 n_syms_p  = (arena->prob_syms_mark  != CPC_NONE_ID) ? arena->prob_syms_mark  : arena->n_syms;
  u32 n_nodes_p = (arena->prob_nodes_mark != CPC_NONE_ID) ? arena->prob_nodes_mark : arena->n_nodes;
  write_u32_le(out_ptr + 0ULL,   1u);
  write_u32_le(out_ptr + 4ULL,   0u);
  write_u32_le(out_ptr + 8ULL,   n_sorts_p);
  write_u32_le(out_ptr + 12ULL,  n_syms_p);
  write_u32_le(out_ptr + 16ULL,  n_nodes_p);
  write_u32_le(out_ptr + 20ULL,  arena->n_asserts);
  write_u32_le(out_ptr + 24ULL,  arena->n_dt);
  write_u32_le(out_ptr + 28ULL,  cnf->n_vars);
  write_u32_le(out_ptr + 32ULL,  cnf->n_clauses);
  write_u32_le(out_ptr + 36ULL,  cnf->n_steps);
  write_u32_le(out_ptr + 40ULL,  cnf->theory_mask);
  write_u32_le(out_ptr + 44ULL,  cnf->is_linear);
  write_u32_le(out_ptr + 48ULL,  static_cast<u32>(prob_off));
  write_u32_le(out_ptr + 52ULL,  static_cast<u32>(prob_len));
  write_u32_le(out_ptr + 56ULL,  static_cast<u32>(cert_off));
  write_u32_le(out_ptr + 60ULL,  static_cast<u32>(cert_len));
  write_u32_le(out_ptr + 64ULL,  static_cast<u32>(dimacs_off));
  write_u32_le(out_ptr + 68ULL,  static_cast<u32>(dimacs_len));
  write_u32_le(out_ptr + 72ULL,  arena->n_nodes - n_nodes_p);
  write_u32_le(out_ptr + 76ULL,  cnf->unsat_trivial);
  write_u32_le(out_ptr + 80ULL,  arena->logic_id);
  write_u32_le(out_ptr + 84ULL,  cnf->unsup_flags);
  write_u32_le(out_ptr + 88ULL,  arena->n_patterns);
  write_u32_le(out_ptr + 92ULL,  arena->n_named);
  write_u32_le(out_ptr + 96ULL,  arena->n_check_sats);
  write_u32_le(out_ptr + 100ULL, static_cast<u32>(annot_off));

  cnf_free(*cnf);
  return 1ULL;
}

extern \"C\" u64 sundance_frontend_bytes(
    const u8 *in_ptr, u64 in_len,
    u8 *out_ptr, u64 out_cap,
    u8 *heap_ptr, u64 heap_cap) {
  if (out_ptr == nullptr || out_cap < sizeof(FrontendSummary)) { return 0ULL; }
  if (in_len > 0x7FFFFFFFULL) {
    write_summary_err(out_ptr, FeErr::SYNTAX); return 0ULL;
  }
  u64 packed = in_len | (static_cast<u64>(CPC_NONE_ID) << 32);
  return run_frontend_core(in_ptr, packed, out_ptr, out_cap, heap_ptr, heap_cap);
}

extern \"C\" u64 sundance_frontend_query_bytes(
    const u8 *in_ptr, u64 in_len_and_query,
    u8 *out_ptr, u64 out_cap,
    u8 *heap_ptr, u64 heap_cap) {
  return run_frontend_core(in_ptr, in_len_and_query, out_ptr, out_cap, heap_ptr, heap_cap);
}

} // namespace sundance
"

/-- Callees-first function list for `Cnf.lean` (`sd_cnf_pre` + `sd_cnf_enc` + `sd_cnf_ser`). -/
def sd_cnf_fns : List Fn :=
  sd_cnf_pre_fns ++ sd_cnf_enc_fns ++ sd_cnf_ser_fns

/-- Closed callees-first function list for the entire Sundance Phase-1 `P1-1` frontend
(dyadic `C0Alloc` page buddy + `Header` + `Arena` + `Parser` + `Cnf`). -/
def sundanceFrontendFns : List Fn :=
  PageBuddy.c0BuddyMod.fns ++ Header.sd_header_fns ++ Arena.sd_arena_fns ++
  Parser.sd_parser_fns ++ sd_cnf_fns

/-- Closed acyclic `LeanQbe.T.Module` for `sundance_frontend_bytes` (`0` externs, `0` exits). -/
def sundanceFrontendMod : LeanQbe.T.Module :=
  { fns := sundanceFrontendFns, externs := [], exits := [] }

end

public section

theorem sd_cnf_fns_wf : ∀ f ∈ sd_cnf_fns, f.Wf := by
  intro f hf
  simp only [sd_cnf_fns, List.mem_append] at hf
  rcases hf with (h | h) | h
  · exact sd_cnf_pre_fns_wf f h
  · exact sd_cnf_enc_fns_wf f h
  · exact sd_cnf_ser_fns_wf f h

theorem sundanceFrontendMod_wf : ∀ f ∈ sundanceFrontendMod.fns, f.Wf := by
  intro f hf
  simp only [sundanceFrontendMod, sundanceFrontendFns, List.mem_append] at hf
  rcases hf with ((((h | h) | h) | h) | h)
  · exact PageBuddy.c0BuddyMod_wf f h
  · exact Header.sd_header_fns_wf f h
  · exact Arena.sd_arena_fns_wf f h
  · exact Parser.sd_parser_fns_wf f h
  · exact sd_cnf_fns_wf f h

end

#guard sd_cnf_fns.length > 0
#guard (sd_cnf_fns.map Fn.name).eraseDups.length == sd_cnf_fns.length

end LeanQbe.T.Examples.Sundance.Src.Cnf
