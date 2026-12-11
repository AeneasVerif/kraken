/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.Egraph`: Flat Undo-Trail E-Graph Congruence Closure (`P1-3`)

Data-pure `C0++` backtrackable E-graph and local frozen 16-byte `CPC1`/`CPCP`/`CC01` wire ABI:
- Frozen 16B `SortRec`, `SymRec`, `NodeRec`, `StepHdr` and 64B `ProbHdr`, `CertHdr` matching
  `LeanQbe.T.Examples.Cpc.Wire.Format` & `Opcodes` with `_Static_assert` layout verification.
- Zero-allocation `ArenaBump` (base-0 `FastInterp` safe) and hash-consed topological `DagView`.
- Zero per-node `HashMap`/`HashSet`: flat parallel `u32` arrays (`parent`, `class_size`,
  `class_next`, `const_rep`, `use_head`, `use_edge`, `diseq_head`, `diseq_edge`), open-addressed
  `FxHash` `sig_slots` signature table, and LIFO `UndoEntry { tag, idx, old_val }` trail with
  $O(\Delta)$ `eg_push_level` / `eg_backtrack` and deterministic RAII `EgraphScopeGuard`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_3_types.hpp" "
#ifndef SUNDANCE_P1_3_TYPES_HPP
#define SUNDANCE_P1_3_TYPES_HPP

namespace sundance {

static constexpr u32 CPC_PROB_MAGIC   = 0x31435043u;
static constexpr u32 CPC_CERT_MAGIC   = 0x50435043u;
static constexpr u32 CPC_WIRE_VERSION = 1u;
static constexpr u32 CPC_NONE_ID      = 0xFFFFFFFFu;
static constexpr u32 CC01_MAGIC       = 0x31304343u;
static constexpr u32 CC01_CURRY_SYM   = 0xFFFFFFFEu;

static constexpr u32 SORT_BOOL  = 0u;
static constexpr u32 SORT_INT   = 1u;
static constexpr u32 SORT_REAL  = 2u;
static constexpr u32 SORT_BV    = 3u;
static constexpr u32 SORT_ARRAY = 4u;
static constexpr u32 SORT_USORT = 5u;
static constexpr u32 SORT_DT    = 9u;

static constexpr u32 SYM_FUN  = 0u;
static constexpr u32 SYM_VAR  = 1u;
static constexpr u32 SYM_CTOR = 2u;
static constexpr u32 SYM_SEL  = 3u;

static constexpr u32 AR_INLINE0 = 0u;
static constexpr u32 AR_INLINE1 = 1u;
static constexpr u32 AR_INLINE2 = 2u;
static constexpr u32 AR_POOLED  = 3u;
static constexpr u32 AR_LITERAL = 4u;
static constexpr u32 AR_SYM_REF = 5u;
static constexpr u32 AR_SYM_APP = 6u;

static constexpr u32 OP_SYM_REF    = 0x0000u;
static constexpr u32 OP_SYM_APP    = 0x0001u;
static constexpr u32 OP_BOOL_TRUE  = 0x0002u;
static constexpr u32 OP_BOOL_FALSE = 0x0003u;
static constexpr u32 OP_INT_POS    = 0x0004u;
static constexpr u32 OP_NOT        = 0x0008u;
static constexpr u32 OP_AND        = 0x0009u;
static constexpr u32 OP_OR         = 0x000Au;
static constexpr u32 OP_IMPLIES    = 0x000Cu;
static constexpr u32 OP_EQ         = 0x000Du;
static constexpr u32 OP_DISTINCT   = 0x000Eu;
static constexpr u32 OP_ITE        = 0x000Fu;
static constexpr u32 OP_FORALL     = 0x00A0u;
static constexpr u32 OP_EXISTS     = 0x00A1u;
static constexpr u32 OP_DT_TESTER  = 0x00A3u;

static constexpr u32 STEP_ASSUME           = 0x0001u;
static constexpr u32 STEP_LEMMA            = 0x0002u;
static constexpr u32 STEP_PUSH             = 0x0003u;
static constexpr u32 STEP_POP              = 0x0004u;
static constexpr u32 STEP_SUB_CC           = 0x0082u;
static constexpr u32 STEP_SUB_LRAT         = 0x0083u;
static constexpr u32 STEP_INSTANTIATE      = 0x00C0u;
static constexpr u32 STEP_SKOLEMIZE        = 0x00C1u;
static constexpr u32 STEP_SKOLEM_INTRO     = 0x00C2u;
static constexpr u32 STEP_DT_SPLIT         = 0x00D0u;
static constexpr u32 STEP_DT_INJECTIVE     = 0x00D1u;
static constexpr u32 STEP_DT_CLASH         = 0x00D2u;
static constexpr u32 STEP_DT_COLLAPSE_SEL  = 0x00D3u;
static constexpr u32 STEP_DT_COLLAPSE_TEST = 0x00D4u;
static constexpr u32 STEP_DT_CYCLE         = 0x00D6u;
static constexpr u32 STEP_DT_TESTER_SPLIT  = 0x00D7u;
static constexpr u32 STEP_DT_CONS_EQ       = 0x00D8u;

static constexpr u64 SOLVE_UNKNOWN = 0ULL;
static constexpr u64 SOLVE_SAT     = 10ULL;
static constexpr u64 SOLVE_UNSAT   = 20ULL;

struct SortRec { u32 self; u32 kind; u32 a; u32 b; };
struct SymRec  { u32 self; u32 kind_arity; u32 ret_sort; u32 pool_off; };
struct NodeRec { u32 a0; u32 a1; u32 op_ar; u32 sort_id; };
struct StepHdr { u32 opc_flags; u32 concl; u32 n_prem; u32 n_arg; };
struct ProbHdr { u32 w[16]; };
struct CertHdr { u32 w[16]; };

_Static_assert(sizeof(SortRec) == 16, \"SortRec must be 16B\");
_Static_assert(sizeof(SymRec) == 16, \"SymRec must be 16B\");
_Static_assert(sizeof(NodeRec) == 16, \"NodeRec must be 16B\");
_Static_assert(sizeof(StepHdr) == 16, \"StepHdr must be 16B\");
_Static_assert(sizeof(ProbHdr) == 64, \"ProbHdr must be 64B\");
_Static_assert(sizeof(CertHdr) == 64, \"CertHdr must be 64B\");
_Static_assert(offsetof(NodeRec, a0) == 0, \"NodeRec.a0\");
_Static_assert(offsetof(NodeRec, a1) == 4, \"NodeRec.a1\");
_Static_assert(offsetof(NodeRec, op_ar) == 8, \"NodeRec.op_ar\");
_Static_assert(offsetof(NodeRec, sort_id) == 12, \"NodeRec.sort_id\");

static inline u64 fx_mix64(u64 x) {
  x = (x ^ (x >> 30ULL)) * 0xBF58476D1CE4E5B9ULL;
  x = (x ^ (x >> 27ULL)) * 0x94D049BB133111EBULL;
  return x ^ (x >> 31ULL);
}

static inline u32 next_pow2_u32(u32 v) {
  u32 p = 4u;
  while (p < v && p < 0x40000000u) {
    p = p << 1u;
  }
  return p;
}

static inline u32 node_op(NodeRec const & r) { return r.op_ar & 0xFFFFu; }
static inline u32 node_ar(NodeRec const & r) { return r.op_ar >> 16u; }
static inline u32 sym_kind(SymRec const & s) { return s.kind_arity & 0xFFu; }
static inline u32 sym_arity(SymRec const & s) { return s.kind_arity >> 8u; }

struct ArenaBump {
  u64 base;
  u64 cap;
  u64 used;

  inline void init(u8 * buf, u64 bytes) {
    base = reinterpret_cast<u64>(buf);
    cap = bytes;
    used = (base == 0ULL && bytes >= 16ULL) ? 16ULL : 0ULL;
  }

  inline u8 * alloc_bytes(u64 sz, u64 align) {
    if (align == 0ULL) { align = 8ULL; }
    u64 rem = (base + used) & (align - 1ULL);
    u64 pad = (rem == 0ULL) ? 0ULL : (align - rem);
    if (used > cap || pad > cap - used) { return nullptr; }
    u64 off = used + pad;
    if (sz > cap - off) { return nullptr; }
    used = off + sz;
    u8 * p = reinterpret_cast<u8 *>(base + off);
    for (u64 i = 0ULL; i < sz; i = i + 1ULL) {
      p[i] = static_cast<u8>(0u);
    }
    return p;
  }
};

struct DagView {
  SortRec * sorts;
  SymRec * syms;
  NodeRec * nodes;
  u32 * pool;
  u32 * hc_slots;
  u32 n_sorts;
  u32 cap_sorts;
  u32 n_syms;
  u32 cap_syms;
  u32 n_nodes;
  u32 cap_nodes;
  u32 n_pool;
  u32 cap_pool;
  u32 hc_mask;
  u32 bool_sort;
  u32 true_term;
  u32 false_term;
};

} // namespace sundance

#endif
"

cpp0_header! "sundance_p1_3_egraph.hpp" "
#ifndef SUNDANCE_P1_3_EGRAPH_HPP
#define SUNDANCE_P1_3_EGRAPH_HPP

#include \"sundance_p1_3_types.hpp\"

namespace sundance {

static constexpr u32 UNDO_PARENT     = 1u;
static constexpr u32 UNDO_SIZE       = 2u;
static constexpr u32 UNDO_CLASS_NEXT = 3u;
static constexpr u32 UNDO_CONST_REP  = 4u;
static constexpr u32 UNDO_USE_HEAD   = 5u;
static constexpr u32 UNDO_USE_NEXT   = 6u;
static constexpr u32 UNDO_USE_CNT    = 7u;
static constexpr u32 UNDO_DISEQ_HEAD = 8u;
static constexpr u32 UNDO_DISEQ_NEXT = 9u;
static constexpr u32 UNDO_DISEQ_CNT  = 10u;
static constexpr u32 UNDO_SIG_SLOT   = 11u;
static constexpr u32 UNDO_MERGE_CNT  = 12u;
static constexpr u32 UNDO_TERM_MAP   = 13u;
static constexpr u32 UNDO_N_TERMS    = 14u;
static constexpr u32 UNDO_ARG_POOL   = 15u;

static constexpr u32 PF_REASON_ROOT = 0u;
static constexpr u32 PF_REASON_EQ   = 1u;
static constexpr u32 PF_REASON_CONG = 2u;

struct UndoEntry {
  u32 tag;
  u32 idx;
  u32 old_val;
};

struct UseEdge {
  u32 parent_eid;
  u32 next_edge;
};

struct DiseqEdge {
  u32 self_eid;
  u32 other_eid;
  i32 lit;
  u32 next_edge;
};

struct MergeLogEntry {
  u32 lhs;
  u32 rhs;
  i32 lit;
  u32 reason_kind;
};

_Static_assert(sizeof(UndoEntry) == 12, \"UndoEntry must be 12B\");
_Static_assert(sizeof(UseEdge) == 8, \"UseEdge must be 8B\");
_Static_assert(sizeof(DiseqEdge) == 16, \"DiseqEdge must be 16B\");
_Static_assert(sizeof(MergeLogEntry) == 16, \"MergeLogEntry must be 16B\");

struct Egraph {
  u32 * parent;
  u32 * class_size;
  u32 * class_next;
  u32 * const_rep;
  u32 * node_term;
  u32 * node_sym;
  u32 * node_arity;
  u32 * node_args_off;
  u32 * arg_pool;
  u32 * term_to_eid;
  u32 * use_head;
  UseEdge * use_edge;
  u32 * diseq_head;
  DiseqEdge * diseq_edge;
  u32 * sig_slots;
  MergeLogEntry * merge_q;
  MergeLogEntry * merge_log;
  UndoEntry * undo;
  u32 * level_marks;
  u32 * import_stack;

  u32 n_terms;
  u32 cap_terms;
  u32 n_arg_pool;
  u32 cap_arg_pool;
  u32 cap_dag_terms;
  u32 n_use_edges;
  u32 cap_use_edges;
  u32 n_diseq_edges;
  u32 cap_diseq_edges;
  u32 sig_cap;
  u32 sig_mask;
  u32 mq_head;
  u32 mq_tail;
  u32 cap_mq;
  u32 n_merge_log;
  u32 cap_merge_log;
  u32 undo_len;
  u32 cap_undo;
  u32 decision_level;
  u32 max_levels;

  u32 has_conflict;
  u32 conflict_lhs;
  u32 conflict_rhs;
  i32 conflict_diseq_lit;
  u64 stat_merges;
  u64 stat_congruences;
  u64 stat_backtracks;
};

bool dag_init(DagView * d, ArenaBump * ab, u32 cap_sorts, u32 cap_syms,
              u32 cap_nodes, u32 cap_pool);
u32 dag_add_sort(DagView * d, u32 kind, u32 a, u32 b);
u32 dag_add_sym(DagView * d, u32 kind, u32 arity, u32 ret_sort, const u32 * arg_sorts);
u32 dag_mk_node(DagView * d, u32 op, u32 ar, u32 a0, u32 a1, u32 sort_id);
u32 dag_mk_sym_app(DagView * d, u32 sym_id, const u32 * args, u32 n_args, u32 sort_id);
u32 dag_mk_or(DagView * d, const u32 * lits, u32 n_lits);
bool dag_term_is_closed(const DagView * d, u32 root_tid, u32 * stk, u32 cap);

bool eg_init(Egraph * eg, ArenaBump * ab, u32 cap_terms, u32 cap_dag_terms, u32 max_levels);
u32 eg_find(const Egraph * eg, u32 x);
bool eg_are_equal(const Egraph * eg, u32 a, u32 b);
bool eg_push_level(Egraph * eg);
void eg_backtrack(Egraph * eg, u32 target_lvl);
void eg_clear_conflict(Egraph * eg);
u32 eg_register_atom(Egraph * eg, u32 term_id, bool is_const);
u32 eg_register_app(Egraph * eg, u32 term_id, u32 sym_id, const u32 * args, u32 arity);
u32 eg_import_dag_term(Egraph * eg, const DagView * d, u32 root_tid);
bool eg_assert_equal(Egraph * eg, u32 u, u32 v, i32 eq_lit);
bool eg_assert_disequal(Egraph * eg, u32 u, u32 v, i32 diseq_lit);

class EgraphScopeGuard {
private:
  Egraph * m_eg;
  u32 m_saved_lvl;
  u32 m_active;
public:
  inline EgraphScopeGuard(Egraph * eg)
      : m_eg(eg), m_saved_lvl(eg->decision_level), m_active(0u) {
    if (eg_push_level(m_eg)) {
      m_active = 1u;
    }
  }
  inline void dismiss(void) {
    m_active = 0u;
  }
  inline ~EgraphScopeGuard() {
    if (m_active != 0u) {
      eg_backtrack(m_eg, m_saved_lvl);
    }
  }
};

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) egraph_dag "
#include \"sundance_p1_3_egraph.hpp\"

namespace sundance {

static inline u64 dag_hash_fields(const DagView * d, u32 a0, u32 a1, u32 op_ar, u32 sort_id) {
  u32 ar = op_ar >> 16u;
  u64 h = fx_mix64((static_cast<u64>(op_ar) << 32ULL) | static_cast<u64>(sort_id));
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    h = h ^ fx_mix64(static_cast<u64>(a1));
    for (u32 i = 0u; i < a1; i = i + 1u) {
      h = fx_mix64(h ^ static_cast<u64>(d->pool[a0 + i]));
    }
  } else {
    h = fx_mix64(h ^ ((static_cast<u64>(a0) << 32ULL) | static_cast<u64>(a1)));
  }
  return h;
}

static inline bool dag_node_matches(const DagView * d, u32 nid,
                                    u32 a0, u32 a1, u32 op_ar, u32 sort_id) {
  NodeRec const & ex = d->nodes[nid];
  if (ex.op_ar != op_ar || ex.sort_id != sort_id) { return false; }
  u32 ar = op_ar >> 16u;
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    if (ex.a1 != a1) { return false; }
    for (u32 i = 0u; i < a1; i = i + 1u) {
      if (d->pool[ex.a0 + i] != d->pool[a0 + i]) { return false; }
    }
    return true;
  }
  return ex.a0 == a0 && ex.a1 == a1;
}

u32 dag_add_sort(DagView * d, u32 kind, u32 a, u32 b) {
  for (u32 i = 0u; i < d->n_sorts; i = i + 1u) {
    if (d->sorts[i].kind == kind && d->sorts[i].a == a && d->sorts[i].b == b) {
      return i;
    }
  }
  if (d->n_sorts >= d->cap_sorts) { return CPC_NONE_ID; }
  u32 id = d->n_sorts;
  d->sorts[id].self = id;
  d->sorts[id].kind = kind;
  d->sorts[id].a = a;
  d->sorts[id].b = b;
  d->n_sorts = id + 1u;
  return id;
}

u32 dag_add_sym(DagView * d, u32 kind, u32 arity, u32 ret_sort, const u32 * arg_sorts) {
  if (d->n_syms >= d->cap_syms || arity > 0x00FFFFFFu) { return CPC_NONE_ID; }
  u32 poff = d->n_pool;
  if (arity > 0u) {
    if (arity > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
    for (u32 i = 0u; i < arity; i = i + 1u) {
      d->pool[poff + i] = (arg_sorts != nullptr) ? arg_sorts[i] : 0u;
    }
    d->n_pool = poff + arity;
  }
  u32 id = d->n_syms;
  d->syms[id].self = id;
  d->syms[id].kind_arity = (kind & 0xFFu) | (arity << 8u);
  d->syms[id].ret_sort = ret_sort;
  d->syms[id].pool_off = poff;
  d->n_syms = id + 1u;
  return id;
}

u32 dag_mk_node(DagView * d, u32 op, u32 ar, u32 a0, u32 a1, u32 sort_id) {
  u32 op_ar = (op & 0xFFFFu) | ((ar & 0xFFFFu) << 16u);
  u32 cap = d->hc_mask + 1u;
  u32 slot = static_cast<u32>(dag_hash_fields(d, a0, a1, op_ar, sort_id)) & d->hc_mask;
  for (u32 step = 0u; step < cap; step = step + 1u) {
    u32 cur = d->hc_slots[slot];
    if (cur == CPC_NONE_ID) {
      if (d->n_nodes >= d->cap_nodes) { return CPC_NONE_ID; }
      u32 nid = d->n_nodes;
      if (ar == AR_INLINE1 && a0 >= nid) { return CPC_NONE_ID; }
      if (ar == AR_INLINE2 &&
          ((op == OP_DT_TESTER) ? (a0 >= d->n_syms || a1 >= nid) : (a0 >= nid || a1 >= nid))) {
        return CPC_NONE_ID;
      }
      d->nodes[nid].a0 = a0;
      d->nodes[nid].a1 = a1;
      d->nodes[nid].op_ar = op_ar;
      d->nodes[nid].sort_id = sort_id;
      d->n_nodes = nid + 1u;
      d->hc_slots[slot] = nid;
      return nid;
    }
    if (dag_node_matches(d, cur, a0, a1, op_ar, sort_id)) {
      return cur;
    }
    slot = (slot + 1u) & d->hc_mask;
  }
  return CPC_NONE_ID;
}

bool dag_init(DagView * d, ArenaBump * ab, u32 cap_sorts, u32 cap_syms,
              u32 cap_nodes, u32 cap_pool) {
  if (cap_sorts < 2u) { cap_sorts = 2u; }
  if (cap_syms < 4u) { cap_syms = 4u; }
  if (cap_nodes < 8u) { cap_nodes = 8u; }
  if (cap_pool < 16u) { cap_pool = 16u; }
  u32 hc_cap = next_pow2_u32(cap_nodes * 4u);
  d->sorts = reinterpret_cast<SortRec *>(
      ab->alloc_bytes(static_cast<u64>(cap_sorts) * sizeof(SortRec), 8ULL));
  d->syms = reinterpret_cast<SymRec *>(
      ab->alloc_bytes(static_cast<u64>(cap_syms) * sizeof(SymRec), 8ULL));
  d->nodes = reinterpret_cast<NodeRec *>(
      ab->alloc_bytes(static_cast<u64>(cap_nodes) * sizeof(NodeRec), 8ULL));
  d->pool = reinterpret_cast<u32 *>(
      ab->alloc_bytes(static_cast<u64>(cap_pool) * sizeof(u32), 4ULL));
  d->hc_slots = reinterpret_cast<u32 *>(
      ab->alloc_bytes(static_cast<u64>(hc_cap) * sizeof(u32), 4ULL));
  if (d->sorts == nullptr || d->syms == nullptr || d->nodes == nullptr ||
      d->pool == nullptr || d->hc_slots == nullptr) {
    return false;
  }
  for (u32 i = 0u; i < hc_cap; i = i + 1u) {
    d->hc_slots[i] = CPC_NONE_ID;
  }
  d->n_sorts = 0u;
  d->cap_sorts = cap_sorts;
  d->n_syms = 0u;
  d->cap_syms = cap_syms;
  d->n_nodes = 0u;
  d->cap_nodes = cap_nodes;
  d->n_pool = 0u;
  d->cap_pool = cap_pool;
  d->hc_mask = hc_cap - 1u;
  d->bool_sort = dag_add_sort(d, SORT_BOOL, 0u, 0u);
  d->true_term = dag_mk_node(d, OP_BOOL_TRUE, AR_INLINE0, 0u, 0u, d->bool_sort);
  d->false_term = dag_mk_node(d, OP_BOOL_FALSE, AR_INLINE0, 0u, 0u, d->bool_sort);
  return d->bool_sort != CPC_NONE_ID &&
         d->true_term != CPC_NONE_ID &&
         d->false_term != CPC_NONE_ID;
}

u32 dag_mk_sym_app(DagView * d, u32 sym_id, const u32 * args, u32 n_args, u32 sort_id) {
  if (n_args == 0u) {
    return dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sym_id, 0u, sort_id);
  }
  u32 need = n_args + 1u;
  if (need > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
  u32 saved_pool = d->n_pool;
  d->pool[saved_pool] = sym_id;
  for (u32 i = 0u; i < n_args; i = i + 1u) {
    if (args[i] >= d->n_nodes) { return CPC_NONE_ID; }
    d->pool[saved_pool + 1u + i] = args[i];
  }
  d->n_pool = saved_pool + need;
  u32 nid = dag_mk_node(d, OP_SYM_APP, AR_SYM_APP, saved_pool, need, sort_id);
  if (nid == CPC_NONE_ID || nid + 1u != d->n_nodes) {
    d->n_pool = saved_pool;
  }
  return nid;
}

u32 dag_mk_or(DagView * d, const u32 * lits, u32 n_lits) {
  if (n_lits == 0u) { return d->false_term; }
  if (n_lits == 1u) { return lits[0u]; }
  if (n_lits == 2u) {
    return dag_mk_node(d, OP_OR, AR_INLINE2, lits[0u], lits[1u], d->bool_sort);
  }
  if (n_lits > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
  u32 saved_pool = d->n_pool;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    if (lits[i] >= d->n_nodes) { return CPC_NONE_ID; }
    d->pool[saved_pool + i] = lits[i];
  }
  d->n_pool = saved_pool + n_lits;
  u32 nid = dag_mk_node(d, OP_OR, AR_POOLED, saved_pool, n_lits, d->bool_sort);
  if (nid == CPC_NONE_ID || nid + 1u != d->n_nodes) {
    d->n_pool = saved_pool;
  }
  return nid;
}

bool dag_term_is_closed(const DagView * d, u32 root_tid, u32 * stk, u32 cap) {
  if (d == nullptr || root_tid >= d->n_nodes || stk == nullptr) { return false; }
  u32 vis_words = (d->n_nodes + 31u) >> 5u;
  if (cap <= vis_words) { return false; }
  for (u32 i = 0u; i < vis_words; i = i + 1u) { stk[i] = 0u; }
  u32 * dfs = stk + vis_words;
  u32 dfs_cap = cap - vis_words;
  stk[root_tid >> 5u] |= (1u << (root_tid & 31u));
  dfs[0u] = root_tid;
  u32 sp = 1u;
  u32 guard = d->n_nodes + 16u;
  while (sp > 0u && guard > 0u) {
    guard = guard - 1u;
    sp = sp - 1u;
    u32 tid = dfs[sp];
    if (tid >= d->n_nodes) { return false; }
    NodeRec const & nd = d->nodes[tid];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      if (nd.a0 >= d->n_syms || sym_kind(d->syms[nd.a0]) == SYM_VAR) { return false; }
    } else if (op == OP_FORALL || op == OP_EXISTS || op == 0x00A2u) {
      return false;
    } else if (ar == AR_INLINE1) {
      u32 c = nd.a0;
      if (c >= d->n_nodes) { return false; }
      if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
        if (sp >= dfs_cap) { return false; }
        stk[c >> 5u] |= (1u << (c & 31u));
        dfs[sp] = c; sp = sp + 1u;
      }
    } else if (ar == AR_INLINE2) {
      if (op == OP_DT_TESTER) {
        u32 c = nd.a1;
        if (c >= d->n_nodes) { return false; }
        if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
          if (sp >= dfs_cap) { return false; }
          stk[c >> 5u] |= (1u << (c & 31u));
          dfs[sp] = c; sp = sp + 1u;
        }
      } else {
        u32 c0 = nd.a0; u32 c1 = nd.a1;
        if (c0 >= d->n_nodes || c1 >= d->n_nodes) { return false; }
        if ((stk[c0 >> 5u] & (1u << (c0 & 31u))) == 0u) {
          if (sp >= dfs_cap) { return false; }
          stk[c0 >> 5u] |= (1u << (c0 & 31u));
          dfs[sp] = c0; sp = sp + 1u;
        }
        if ((stk[c1 >> 5u] & (1u << (c1 & 31u))) == 0u) {
          if (sp >= dfs_cap) { return false; }
          stk[c1 >> 5u] |= (1u << (c1 & 31u));
          dfs[sp] = c1; sp = sp + 1u;
        }
      }
    } else if (ar == AR_SYM_APP) {
      if (nd.a1 <= 1u || nd.a0 > d->n_pool || nd.a1 > d->n_pool - nd.a0) { return false; }
      for (u32 j = 1u; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (c >= d->n_nodes) { return false; }
        if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
          if (sp >= dfs_cap) { return false; }
          stk[c >> 5u] |= (1u << (c & 31u));
          dfs[sp] = c; sp = sp + 1u;
        }
      }
    } else if (ar == AR_POOLED) {
      if (nd.a0 > d->n_pool || nd.a1 > d->n_pool - nd.a0) { return false; }
      u32 lo = (op == 0x00A4u) ? 1u : 0u;
      for (u32 j = lo; j < nd.a1; j = j + 1u) {
        u32 c = d->pool[nd.a0 + j];
        if (c >= d->n_nodes) { return false; }
        if ((stk[c >> 5u] & (1u << (c & 31u))) == 0u) {
          if (sp >= dfs_cap) { return false; }
          stk[c >> 5u] |= (1u << (c & 31u));
          dfs[sp] = c; sp = sp + 1u;
        }
      }
    }
  }
  return sp == 0u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) egraph_core "
#include \"sundance_p1_3_egraph.hpp\"

namespace sundance {

static inline void eg_push_undo(Egraph * eg, u32 tag, u32 idx, u32 old_val) {
  if (eg->decision_level > 0u && eg->undo_len < eg->cap_undo) {
    u32 pos = eg->undo_len;
    eg->undo[pos].tag = tag;
    eg->undo[pos].idx = idx;
    eg->undo[pos].old_val = old_val;
    eg->undo_len = pos + 1u;
  }
}

bool eg_init(Egraph * eg, ArenaBump * ab, u32 cap_terms, u32 cap_dag_terms, u32 max_levels) {
  if (cap_terms < 8u) { cap_terms = 8u; }
  if (cap_dag_terms < cap_terms) { cap_dag_terms = cap_terms; }
  if (max_levels < 8u) { max_levels = 8u; }
  u32 cap_args = cap_terms * 4u;
  u32 cap_uses = cap_terms * 4u;
  u32 cap_diseqs = cap_terms * 4u;
  u32 sig_cap = next_pow2_u32(cap_terms * 16u);
  u32 cap_mq = cap_terms * 2u;
  u32 cap_undo = cap_terms * 32u;

  eg->parent = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->class_size = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->class_next = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->const_rep = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->node_term = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->node_sym = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->node_arity = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->node_args_off = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->arg_pool = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_args * 4ULL, 4ULL));
  eg->term_to_eid = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_terms * 4ULL, 4ULL));
  eg->use_head = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->use_edge = reinterpret_cast<UseEdge *>(
      ab->alloc_bytes(static_cast<u64>(cap_uses) * sizeof(UseEdge), 8ULL));
  eg->diseq_head = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  eg->diseq_edge = reinterpret_cast<DiseqEdge *>(
      ab->alloc_bytes(static_cast<u64>(cap_diseqs) * sizeof(DiseqEdge), 8ULL));
  eg->sig_slots = reinterpret_cast<u32 *>(ab->alloc_bytes(sig_cap * 4ULL, 4ULL));
  eg->merge_q = reinterpret_cast<MergeLogEntry *>(
      ab->alloc_bytes(static_cast<u64>(cap_mq) * sizeof(MergeLogEntry), 8ULL));
  eg->merge_log = reinterpret_cast<MergeLogEntry *>(
      ab->alloc_bytes(static_cast<u64>(cap_mq) * sizeof(MergeLogEntry), 8ULL));
  eg->undo = reinterpret_cast<UndoEntry *>(
      ab->alloc_bytes(static_cast<u64>(cap_undo) * sizeof(UndoEntry), 8ULL));
  eg->level_marks = reinterpret_cast<u32 *>(ab->alloc_bytes((max_levels + 1u) * 4ULL, 4ULL));
  eg->import_stack = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_terms * 8ULL, 4ULL));

  if (eg->parent == nullptr || eg->class_size == nullptr || eg->class_next == nullptr ||
      eg->const_rep == nullptr || eg->node_term == nullptr || eg->node_sym == nullptr ||
      eg->node_arity == nullptr || eg->node_args_off == nullptr || eg->arg_pool == nullptr ||
      eg->term_to_eid == nullptr || eg->use_head == nullptr || eg->use_edge == nullptr ||
      eg->diseq_head == nullptr || eg->diseq_edge == nullptr || eg->sig_slots == nullptr ||
      eg->merge_q == nullptr || eg->merge_log == nullptr || eg->undo == nullptr ||
      eg->level_marks == nullptr || eg->import_stack == nullptr) {
    return false;
  }

  for (u32 i = 0u; i < cap_dag_terms; i = i + 1u) { eg->term_to_eid[i] = CPC_NONE_ID; }
  for (u32 i = 0u; i < sig_cap; i = i + 1u) { eg->sig_slots[i] = CPC_NONE_ID; }
  for (u32 i = 0u; i < cap_terms; i = i + 1u) {
    eg->use_head[i] = CPC_NONE_ID;
    eg->diseq_head[i] = CPC_NONE_ID;
    eg->const_rep[i] = CPC_NONE_ID;
  }

  eg->n_terms = 0u;
  eg->cap_terms = cap_terms;
  eg->n_arg_pool = 0u;
  eg->cap_arg_pool = cap_args;
  eg->cap_dag_terms = cap_dag_terms;
  eg->n_use_edges = 0u;
  eg->cap_use_edges = cap_uses;
  eg->n_diseq_edges = 0u;
  eg->cap_diseq_edges = cap_diseqs;
  eg->sig_cap = sig_cap;
  eg->sig_mask = sig_cap - 1u;
  eg->mq_head = 0u;
  eg->mq_tail = 0u;
  eg->cap_mq = cap_mq;
  eg->n_merge_log = 0u;
  eg->cap_merge_log = cap_mq;
  eg->undo_len = 0u;
  eg->cap_undo = cap_undo;
  eg->decision_level = 0u;
  eg->max_levels = max_levels;
  eg->has_conflict = 0u;
  eg->conflict_lhs = CPC_NONE_ID;
  eg->conflict_rhs = CPC_NONE_ID;
  eg->conflict_diseq_lit = 0;
  eg->stat_merges = 0ULL;
  eg->stat_congruences = 0ULL;
  eg->stat_backtracks = 0ULL;
  return true;
}

u32 eg_find(const Egraph * eg, u32 x) {
  if (x >= eg->n_terms) { return x; }
  u32 cur = x;
  u32 steps = 0u;
  while (steps <= eg->n_terms) {
    u32 p = eg->parent[cur];
    if (p == cur || p >= eg->n_terms) { return cur; }
    cur = p;
    steps = steps + 1u;
  }
  return cur;
}

bool eg_are_equal(const Egraph * eg, u32 a, u32 b) {
  if (a >= eg->n_terms || b >= eg->n_terms) { return false; }
  return eg_find(eg, a) == eg_find(eg, b);
}

void eg_clear_conflict(Egraph * eg) {
  eg->has_conflict = 0u;
  eg->conflict_lhs = CPC_NONE_ID;
  eg->conflict_rhs = CPC_NONE_ID;
  eg->conflict_diseq_lit = 0;
  eg->mq_head = 0u;
  eg->mq_tail = 0u;
}

bool eg_push_level(Egraph * eg) {
  if (eg->decision_level >= eg->max_levels) { return false; }
  eg->level_marks[eg->decision_level] = eg->undo_len;
  eg->decision_level = eg->decision_level + 1u;
  return true;
}

void eg_backtrack(Egraph * eg, u32 target_lvl) {
  if (target_lvl >= eg->decision_level) { return; }
  u32 mark = eg->level_marks[target_lvl];
  while (eg->undo_len > mark) {
    eg->undo_len = eg->undo_len - 1u;
    UndoEntry e = eg->undo[eg->undo_len];
    switch (e.tag) {
      case UNDO_PARENT:     eg->parent[e.idx] = e.old_val; break;
      case UNDO_SIZE:       eg->class_size[e.idx] = e.old_val; break;
      case UNDO_CLASS_NEXT: eg->class_next[e.idx] = e.old_val; break;
      case UNDO_CONST_REP:  eg->const_rep[e.idx] = e.old_val; break;
      case UNDO_USE_HEAD:   eg->use_head[e.idx] = e.old_val; break;
      case UNDO_USE_NEXT:   eg->use_edge[e.idx].next_edge = e.old_val; break;
      case UNDO_USE_CNT:    eg->n_use_edges = e.old_val; break;
      case UNDO_DISEQ_HEAD: eg->diseq_head[e.idx] = e.old_val; break;
      case UNDO_DISEQ_NEXT: eg->diseq_edge[e.idx].next_edge = e.old_val; break;
      case UNDO_DISEQ_CNT:  eg->n_diseq_edges = e.old_val; break;
      case UNDO_SIG_SLOT:   eg->sig_slots[e.idx] = e.old_val; break;
      case UNDO_MERGE_CNT:  eg->n_merge_log = e.old_val; break;
      case UNDO_TERM_MAP:   eg->term_to_eid[e.idx] = e.old_val; break;
      case UNDO_N_TERMS:    eg->n_terms = e.old_val; break;
      case UNDO_ARG_POOL:   eg->n_arg_pool = e.old_val; break;
      default: break;
    }
  }
  eg->decision_level = target_lvl;
  eg_clear_conflict(eg);
  eg->stat_backtracks = eg->stat_backtracks + 1ULL;
}

static inline u64 eg_sig_hash(const Egraph * eg, u32 u) {
  u32 ar = eg->node_arity[u];
  u64 h = fx_mix64((static_cast<u64>(eg->node_sym[u]) << 32ULL) | static_cast<u64>(ar));
  u32 off = eg->node_args_off[u];
  for (u32 j = 0u; j < ar; j = j + 1u) {
    u32 r = eg_find(eg, eg->arg_pool[off + j]);
    h = fx_mix64(h ^ (static_cast<u64>(r) + 0x9E3779B97F4A7C15ULL));
  }
  return h;
}

static inline bool eg_sig_eq(const Egraph * eg, u32 u, u32 v) {
  u32 ar = eg->node_arity[u];
  if (v >= eg->n_terms || ar == 0u || eg->node_arity[v] != ar) { return false; }
  if (eg->node_sym[u] != eg->node_sym[v]) { return false; }
  u32 uoff = eg->node_args_off[u];
  u32 voff = eg->node_args_off[v];
  for (u32 j = 0u; j < ar; j = j + 1u) {
    if (eg_find(eg, eg->arg_pool[uoff + j]) != eg_find(eg, eg->arg_pool[voff + j])) {
      return false;
    }
  }
  return true;
}

static inline u32 eg_sig_probe(Egraph * eg, u32 u) {
  if (u >= eg->n_terms || eg->node_arity[u] == 0u) { return CPC_NONE_ID; }
  u32 slot = static_cast<u32>(eg_sig_hash(eg, u)) & eg->sig_mask;
  for (u32 step = 0u; step < eg->sig_cap; step = step + 1u) {
    u32 cur = eg->sig_slots[slot];
    if (cur == CPC_NONE_ID) {
      eg_push_undo(eg, UNDO_SIG_SLOT, slot, CPC_NONE_ID);
      eg->sig_slots[slot] = u;
      return CPC_NONE_ID;
    }
    if (cur == u) {
      return CPC_NONE_ID;
    }
    if (eg_sig_eq(eg, u, cur)) {
      return cur;
    }
    slot = (slot + 1u) & eg->sig_mask;
  }
  return CPC_NONE_ID;
}

static inline void eg_enqueue_merge(Egraph * eg, u32 lhs, u32 rhs, i32 lit, u32 kind) {
  if (eg->mq_tail < eg->cap_mq) {
    u32 pos = eg->mq_tail;
    eg->merge_q[pos].lhs = lhs;
    eg->merge_q[pos].rhs = rhs;
    eg->merge_q[pos].lit = lit;
    eg->merge_q[pos].reason_kind = kind;
    eg->mq_tail = pos + 1u;
  }
}

static inline bool eg_drain_merges(Egraph * eg) {
  while (eg->mq_head < eg->mq_tail && eg->has_conflict == 0u) {
    MergeLogEntry item = eg->merge_q[eg->mq_head];
    eg->mq_head = eg->mq_head + 1u;
    u32 u = item.lhs;
    u32 v = item.rhs;
    u32 ru = eg_find(eg, u);
    u32 rv = eg_find(eg, v);
    if (ru == rv) { continue; }
    if (eg->class_size[ru] > eg->class_size[rv]) {
      u32 tmp_r = ru; ru = rv; rv = tmp_r;
      u32 tmp_n = u;  u = v;   v = tmp_n;
    }

    u32 cu = eg->const_rep[ru];
    u32 cv = eg->const_rep[rv];
    u32 su = eg->class_size[ru];
    u32 sv = eg->class_size[rv];

    eg_push_undo(eg, UNDO_PARENT, ru, ru);
    eg->parent[ru] = rv;
    eg_push_undo(eg, UNDO_SIZE, rv, sv);
    eg->class_size[rv] = su + sv;

    u32 n_ru = eg->class_next[ru];
    u32 n_rv = eg->class_next[rv];
    eg_push_undo(eg, UNDO_CLASS_NEXT, ru, n_ru);
    eg_push_undo(eg, UNDO_CLASS_NEXT, rv, n_rv);
    eg->class_next[ru] = n_rv;
    eg->class_next[rv] = n_ru;

    if (eg->n_merge_log < eg->cap_merge_log) {
      eg_push_undo(eg, UNDO_MERGE_CNT, 0u, eg->n_merge_log);
      u32 ml = eg->n_merge_log;
      eg->merge_log[ml].lhs = u;
      eg->merge_log[ml].rhs = v;
      eg->merge_log[ml].lit = item.lit;
      eg->merge_log[ml].reason_kind = item.reason_kind;
      eg->n_merge_log = ml + 1u;
    }

    eg->stat_merges = eg->stat_merges + 1ULL;
    if (item.reason_kind == PF_REASON_CONG) {
      eg->stat_congruences = eg->stat_congruences + 1ULL;
    }

    if (cu != CPC_NONE_ID && cv != CPC_NONE_ID && cu != cv) {
      eg->has_conflict = 1u;
      eg->conflict_lhs = cu;
      eg->conflict_rhs = cv;
      eg->conflict_diseq_lit = 0;
      return false;
    }
    if (cv == CPC_NONE_ID && cu != CPC_NONE_ID) {
      eg_push_undo(eg, UNDO_CONST_REP, rv, CPC_NONE_ID);
      eg->const_rep[rv] = cu;
    }

    u32 de = eg->diseq_head[ru];
    u32 de_tail = CPC_NONE_ID;
    u32 dsteps = 0u;
    while (de != CPC_NONE_ID && dsteps <= eg->n_diseq_edges) {
      if (eg_find(eg, eg->diseq_edge[de].other_eid) == rv) {
        eg->has_conflict = 1u;
        eg->conflict_lhs = eg->diseq_edge[de].self_eid;
        eg->conflict_rhs = eg->diseq_edge[de].other_eid;
        eg->conflict_diseq_lit = eg->diseq_edge[de].lit;
        return false;
      }
      de_tail = de;
      de = eg->diseq_edge[de].next_edge;
      dsteps = dsteps + 1u;
    }
    if (de_tail != CPC_NONE_ID) {
      eg_push_undo(eg, UNDO_DISEQ_NEXT, de_tail, CPC_NONE_ID);
      eg_push_undo(eg, UNDO_DISEQ_HEAD, rv, eg->diseq_head[rv]);
      eg_push_undo(eg, UNDO_DISEQ_HEAD, ru, eg->diseq_head[ru]);
      eg->diseq_edge[de_tail].next_edge = eg->diseq_head[rv];
      eg->diseq_head[rv] = eg->diseq_head[ru];
      eg->diseq_head[ru] = CPC_NONE_ID;
    }

    u32 ue = eg->use_head[ru];
    u32 ue_tail = CPC_NONE_ID;
    u32 usteps = 0u;
    while (ue != CPC_NONE_ID && usteps <= eg->n_use_edges) {
      u32 pnode = eg->use_edge[ue].parent_eid;
      u32 hit = eg_sig_probe(eg, pnode);
      if (hit != CPC_NONE_ID && eg_find(eg, hit) != eg_find(eg, pnode)) {
        eg_enqueue_merge(eg, hit, pnode, 0, PF_REASON_CONG);
      }
      ue_tail = ue;
      ue = eg->use_edge[ue].next_edge;
      usteps = usteps + 1u;
    }
    if (ue_tail != CPC_NONE_ID) {
      eg_push_undo(eg, UNDO_USE_NEXT, ue_tail, CPC_NONE_ID);
      eg_push_undo(eg, UNDO_USE_HEAD, rv, eg->use_head[rv]);
      eg_push_undo(eg, UNDO_USE_HEAD, ru, eg->use_head[ru]);
      eg->use_edge[ue_tail].next_edge = eg->use_head[rv];
      eg->use_head[rv] = eg->use_head[ru];
      eg->use_head[ru] = CPC_NONE_ID;
    }
  }
  eg->mq_head = 0u;
  eg->mq_tail = 0u;
  return eg->has_conflict == 0u;
}

u32 eg_register_atom(Egraph * eg, u32 term_id, bool is_const) {
  if (term_id != CPC_NONE_ID && term_id < eg->cap_dag_terms) {
    u32 ex = eg->term_to_eid[term_id];
    if (ex != CPC_NONE_ID) { return ex; }
  }
  if (eg->n_terms >= eg->cap_terms) { return CPC_NONE_ID; }
  u32 eid = eg->n_terms;
  eg_push_undo(eg, UNDO_N_TERMS, 0u, eid);
  eg->n_terms = eid + 1u;
  eg->parent[eid] = eid;
  eg->class_size[eid] = 1u;
  eg->class_next[eid] = eid;
  eg->const_rep[eid] = is_const ? eid : CPC_NONE_ID;
  eg->node_term[eid] = term_id;
  eg->node_sym[eid] = CPC_NONE_ID;
  eg->node_arity[eid] = 0u;
  eg->node_args_off[eid] = 0u;
  eg->use_head[eid] = CPC_NONE_ID;
  eg->diseq_head[eid] = CPC_NONE_ID;
  if (term_id != CPC_NONE_ID && term_id < eg->cap_dag_terms) {
    eg_push_undo(eg, UNDO_TERM_MAP, term_id, CPC_NONE_ID);
    eg->term_to_eid[term_id] = eid;
  }
  return eid;
}

u32 eg_register_app(Egraph * eg, u32 term_id, u32 sym_id, const u32 * args, u32 arity) {
  if (arity == 0u) {
    return eg_register_atom(eg, term_id, false);
  }
  if (term_id != CPC_NONE_ID && term_id < eg->cap_dag_terms) {
    u32 ex = eg->term_to_eid[term_id];
    if (ex != CPC_NONE_ID) { return ex; }
  }
  if (eg->n_terms >= eg->cap_terms || arity > eg->cap_arg_pool - eg->n_arg_pool ||
      arity > eg->cap_use_edges - eg->n_use_edges) {
    return CPC_NONE_ID;
  }
  u32 eid = eg->n_terms;
  u32 aoff = eg->n_arg_pool;
  eg_push_undo(eg, UNDO_N_TERMS, 0u, eid);
  eg_push_undo(eg, UNDO_ARG_POOL, 0u, aoff);
  eg->n_terms = eid + 1u;
  eg->n_arg_pool = aoff + arity;

  eg->parent[eid] = eid;
  eg->class_size[eid] = 1u;
  eg->class_next[eid] = eid;
  eg->const_rep[eid] = CPC_NONE_ID;
  eg->node_term[eid] = term_id;
  eg->node_sym[eid] = sym_id;
  eg->node_arity[eid] = arity;
  eg->node_args_off[eid] = aoff;
  eg->use_head[eid] = CPC_NONE_ID;
  eg->diseq_head[eid] = CPC_NONE_ID;

  for (u32 j = 0u; j < arity; j = j + 1u) {
    eg->arg_pool[aoff + j] = args[j];
  }
  if (term_id != CPC_NONE_ID && term_id < eg->cap_dag_terms) {
    eg_push_undo(eg, UNDO_TERM_MAP, term_id, CPC_NONE_ID);
    eg->term_to_eid[term_id] = eid;
  }

  eg_push_undo(eg, UNDO_USE_CNT, 0u, eg->n_use_edges);
  for (u32 j = 0u; j < arity; j = j + 1u) {
    u32 r = eg_find(eg, args[j]);
    bool dup = false;
    for (u32 prev = 0u; prev < j; prev = prev + 1u) {
      if (eg_find(eg, args[prev]) == r) { dup = true; break; }
    }
    if (!dup) {
      u32 ue = eg->n_use_edges;
      eg->n_use_edges = ue + 1u;
      eg_push_undo(eg, UNDO_USE_HEAD, r, eg->use_head[r]);
      eg->use_edge[ue].parent_eid = eid;
      eg->use_edge[ue].next_edge = eg->use_head[r];
      eg->use_head[r] = ue;
    }
  }

  u32 hit = eg_sig_probe(eg, eid);
  if (hit != CPC_NONE_ID && eg_find(eg, hit) != eg_find(eg, eid)) {
    eg->mq_head = 0u;
    eg->mq_tail = 0u;
    eg_enqueue_merge(eg, hit, eid, 0, PF_REASON_CONG);
    eg_drain_merges(eg);
  }
  return eid;
}

u32 eg_import_dag_term(Egraph * eg, const DagView * d, u32 root_tid) {
  if (root_tid >= d->n_nodes || root_tid >= eg->cap_dag_terms) { return CPC_NONE_ID; }
  if (eg->term_to_eid[root_tid] != CPC_NONE_ID) { return eg->term_to_eid[root_tid]; }
  u32 sp = 0u;
  eg->import_stack[0u] = root_tid;
  eg->import_stack[1u] = 0u;
  sp = 1u;
  while (sp > 0u) {
    u32 tid = eg->import_stack[(sp - 1u) * 2u];
    u32 vis = eg->import_stack[(sp - 1u) * 2u + 1u];
    if (eg->term_to_eid[tid] != CPC_NONE_ID) {
      sp = sp - 1u;
      continue;
    }
    NodeRec const & nd = d->nodes[tid];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_SYM_APP && ar == AR_SYM_APP && nd.a1 > 1u) {
      u32 n_args = nd.a1 - 1u;
      if (vis == 0u) {
        eg->import_stack[(sp - 1u) * 2u + 1u] = 1u;
        for (u32 j = 0u; j < n_args; j = j + 1u) {
          u32 ctid = d->pool[nd.a0 + 1u + j];
          if (eg->term_to_eid[ctid] == CPC_NONE_ID && sp < eg->cap_dag_terms) {
            eg->import_stack[sp * 2u] = ctid;
            eg->import_stack[sp * 2u + 1u] = 0u;
            sp = sp + 1u;
          }
        }
      } else {
        sp = sp - 1u;
        u32 sym_id = d->pool[nd.a0];
        if (n_args > eg->cap_dag_terms - sp) { return CPC_NONE_ID; }
        u32 * tmp_args = eg->import_stack + (sp * 2u);
        for (u32 j = 0u; j < n_args; j = j + 1u) {
          u32 ceid = eg->term_to_eid[d->pool[nd.a0 + 1u + j]];
          if (ceid == CPC_NONE_ID) { return CPC_NONE_ID; }
          tmp_args[j] = ceid;
        }
        if (eg_register_app(eg, tid, sym_id, tmp_args, n_args) == CPC_NONE_ID) {
          return CPC_NONE_ID;
        }
      }
    } else {
      sp = sp - 1u;
      bool is_const = (op == OP_BOOL_TRUE || op == OP_BOOL_FALSE || op == OP_INT_POS);
      if (eg_register_atom(eg, tid, is_const) == CPC_NONE_ID) {
        return CPC_NONE_ID;
      }
    }
  }
  return eg->term_to_eid[root_tid];
}

bool eg_assert_equal(Egraph * eg, u32 u, u32 v, i32 eq_lit) {
  if (u >= eg->n_terms || v >= eg->n_terms) { return false; }
  if (eg->has_conflict != 0u) { return false; }
  if (eg_find(eg, u) == eg_find(eg, v)) { return true; }
  eg->mq_head = 0u;
  eg->mq_tail = 0u;
  eg_enqueue_merge(eg, u, v, eq_lit, PF_REASON_EQ);
  return eg_drain_merges(eg);
}

bool eg_assert_disequal(Egraph * eg, u32 u, u32 v, i32 diseq_lit) {
  if (u >= eg->n_terms || v >= eg->n_terms) { return false; }
  if (eg->has_conflict != 0u) { return false; }
  u32 ru = eg_find(eg, u);
  u32 rv = eg_find(eg, v);
  if (ru == rv) {
    eg->has_conflict = 1u;
    eg->conflict_lhs = u;
    eg->conflict_rhs = v;
    eg->conflict_diseq_lit = diseq_lit;
    return false;
  }
  if (eg->n_diseq_edges + 2u > eg->cap_diseq_edges) { return false; }
  eg_push_undo(eg, UNDO_DISEQ_CNT, 0u, eg->n_diseq_edges);
  u32 e1 = eg->n_diseq_edges;
  u32 e2 = e1 + 1u;
  eg->n_diseq_edges = e1 + 2u;

  eg_push_undo(eg, UNDO_DISEQ_HEAD, ru, eg->diseq_head[ru]);
  eg->diseq_edge[e1].self_eid = u;
  eg->diseq_edge[e1].other_eid = v;
  eg->diseq_edge[e1].lit = diseq_lit;
  eg->diseq_edge[e1].next_edge = eg->diseq_head[ru];
  eg->diseq_head[ru] = e1;

  eg_push_undo(eg, UNDO_DISEQ_HEAD, rv, eg->diseq_head[rv]);
  eg->diseq_edge[e2].self_eid = v;
  eg->diseq_edge[e2].other_eid = u;
  eg->diseq_edge[e2].lit = diseq_lit;
  eg->diseq_edge[e2].next_edge = eg->diseq_head[rv];
  eg->diseq_head[rv] = e2;
  return true;
}

} // namespace sundance
"

/-- Combined function list for `Sundance.Src.Egraph`. -/
def egraph_fns : List Fn :=
  egraph_dag_fns ++ egraph_core_fns

/-- Combined closed `LeanQbe.T.Module` for `Sundance.Src.Egraph`. -/
def egraph_module : LeanQbe.T.Module :=
  { fns := egraph_fns, externs := [], exits := [] }

theorem egraph_fns_wf : ∀ f ∈ egraph_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact egraph_dag_fns_wf f h
  · exact egraph_core_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
