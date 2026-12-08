/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Sundance Phase-1 Frozen ABI Header & Page-Buddy Arena Adapter (`Sundance/Src/Header.lean`)

Registers `cpp0_header! "sundance_types.hpp"` defining:
- Exact frozen 16-byte wire records (`SortRec`, `SymRec`, `NodeRec`, `StepHdr`) and 64-byte
  `ProbHdr`/`CertHdr` matching `Cpc.Wire.Format` bit-for-bit, with `static_assert` checks on
  every size and field offset.
- Exact `Cpc.Wire.Opcodes` `NodeOp` (`0x0000..0x00A4`) and `StepOp` (`0x0001..0x00D8`) tables.
- Small 4-byte `.regHandle` value classes (`TermId`, `Lit`), `ScopeMark` (80 B),
  `PatternEntry` (16 B), `NamedEntry` (8 B), `PageBump` (32 B), `StrPool` (64 B),
  `TermArena` (312 B), `CnfState` (136 B), and `FrontendSummary` (104 B).
- `sd_bump_*` / `sd_pages_*` bump-and-realloc page-arena adapter backed directly by verified
  `c0_heap_init`, `c0_buddy_alloc`, and `c0_buddy_free` (`Std.Alloc.Src.PageBuddy`).

Strictly data-pure (`private import` of `C0.Cpp.Elab` per M3; `0` Proof/Spec/Arch imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Header

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_types.hpp" "
#ifndef SUNDANCE_TYPES_HPP
#define SUNDANCE_TYPES_HPP

#include \"c0_alloc_internal.h\"

extern \"C\" {
u64 c0_heap_init(u64 pool_base, u64 pool_cap);
u32 c0_buddy_alloc(C0Heap *h, u32 ord);
void c0_buddy_free(C0Heap *h, u32 pidx, u32 ord);
}

namespace sundance {

static constexpr u32 CPC_PROB_MAGIC   = 0x31435043u;
static constexpr u32 CPC_CERT_MAGIC   = 0x50435043u;
static constexpr u32 CPC_WIRE_VERSION = 1u;
static constexpr u32 CPC_NONE_ID      = 0xFFFFFFFFu;
static constexpr u32 CPC_MAX_BV_WIDTH = 0x10000000u;

static constexpr u32 THEORY_UF    = 1u << 0;
static constexpr u32 THEORY_LIA   = 1u << 1;
static constexpr u32 THEORY_LRA   = 1u << 2;
static constexpr u32 THEORY_BV    = 1u << 3;
static constexpr u32 THEORY_DT    = 1u << 4;
static constexpr u32 THEORY_ARRAY = 1u << 5;
static constexpr u32 THEORY_QUANT = 1u << 6;

static constexpr u32 UNSUP_NONE      = 0u;
static constexpr u32 UNSUP_ARRAY     = 1u << 0;
static constexpr u32 UNSUP_NONLINEAR = 1u << 1;
static constexpr u32 UNSUP_SEQ_STR   = 1u << 2;
static constexpr u32 UNSUP_LAMBDA    = 1u << 3;

enum class FeErr : u32 {
  OK            = 0,
  OOM           = 1,
  SYNTAX        = 2,
  UNDEF_SYM     = 3,
  TYPE_ERR      = 4,
  DEPTH_LIMIT   = 5,
  BAD_CPC1      = 6,
  OVERFLOW      = 7,
  BUF_TOO_SMALL = 8,
  UNSUPPORTED   = 9
};

enum class LogicId : u32 {
  UNSET        = 0,
  ALL          = 1,
  PROP         = 2,
  QF_UF        = 3,
  QF_LIA       = 4,
  QF_IDL       = 5,
  QF_LRA       = 6,
  QF_RDL       = 7,
  QF_LIRA      = 8,
  QF_BV        = 9,
  QF_DT        = 10,
  QF_UFDT      = 11,
  QF_UFLIA     = 12,
  QF_UFIDL     = 13,
  QF_UFLRA     = 14,
  QF_UFLIRA    = 15,
  QF_UFBV      = 16,
  QF_UFDTLIA   = 17,
  QF_UFDTLIRA  = 18,
  QF_AX        = 19,
  QF_ABV       = 20,
  QF_AUFBV     = 21,
  QF_ALIA      = 22,
  QF_AUFLIA    = 23,
  QF_ALIRA     = 24,
  QF_AUFLIRA   = 25,
  QF_AUFDTLIA  = 26,
  QF_AUFDTLIRA = 27,
  UF           = 28,
  LIA          = 29,
  LRA          = 30,
  LIRA         = 31,
  BV           = 32,
  DT           = 33,
  UFLIA        = 34,
  UFLRA        = 35,
  UFLIRA       = 36,
  UFBV         = 37,
  UFDT         = 38,
  UFDTLIA      = 39,
  UFDTLIRA     = 40,
  AX           = 41,
  ALIA         = 42,
  AUFLIA       = 43,
  ALIRA        = 44,
  AUFLIRA      = 45,
  ABV          = 46,
  AUFBV        = 47,
  AUFDTLIA     = 48,
  AUFDTLIRA    = 49
};

enum class SortKind : u32 {
  BOOL   = 0,
  INT    = 1,
  REAL   = 2,
  BV     = 3,
  ARRAY  = 4,
  USORT  = 5,
  SEQ    = 6,
  CHAR   = 7,
  REGLAN = 8,
  DT     = 9
};

enum class SymKind : u32 {
  FUN  = 0,
  VAR  = 1,
  CTOR = 2,
  SEL  = 3
};

enum class ArityCode : u32 {
  INLINE0 = 0,
  INLINE1 = 1,
  INLINE2 = 2,
  POOLED  = 3,
  LITERAL = 4,
  SYM_REF = 5,
  SYM_APP = 6
};

enum class NodeOp : u16 {
  SYM_REF        = 0x0000,
  SYM_APP        = 0x0001,
  BOOL_TRUE      = 0x0002,
  BOOL_FALSE     = 0x0003,
  INT_POS        = 0x0004,
  INT_NEG        = 0x0005,
  BV_LIT         = 0x0006,
  STR_LIT        = 0x0007,
  NOT            = 0x0008,
  AND            = 0x0009,
  OR             = 0x000A,
  XOR            = 0x000B,
  IMPLIES        = 0x000C,
  EQ             = 0x000D,
  DISTINCT       = 0x000E,
  ITE            = 0x000F,
  INT_NEG_OP     = 0x0020,
  INT_ABS        = 0x0021,
  INT_ADD        = 0x0022,
  INT_SUB        = 0x0023,
  INT_MUL        = 0x0024,
  INT_DIV        = 0x0025,
  INT_MOD        = 0x0026,
  INT_DIV_TOTAL  = 0x0027,
  INT_MOD_TOTAL  = 0x0028,
  INT_LE         = 0x0029,
  INT_LT         = 0x002A,
  INT_GE         = 0x002B,
  INT_GT         = 0x002C,
  INT_POW2       = 0x002D,
  INT_LOG2       = 0x002E,
  INT_IS_POW2    = 0x002F,
  TO_REAL        = 0x0030,
  TO_INT         = 0x0031,
  IS_INT         = 0x0032,
  REAL_NEG_OP    = 0x0033,
  REAL_ABS       = 0x0034,
  REAL_ADD       = 0x0035,
  REAL_SUB       = 0x0036,
  REAL_MUL       = 0x0037,
  REAL_DIV       = 0x0038,
  REAL_DIV_TOTAL = 0x0039,
  REAL_LE        = 0x003A,
  REAL_LT        = 0x003B,
  REAL_GE        = 0x003C,
  REAL_GT        = 0x003D,
  REAL_LIT       = 0x003E,
  BVNOT          = 0x0040,
  BVNEG          = 0x0041,
  BVNEGO         = 0x0042,
  BVAND          = 0x0043,
  BVOR           = 0x0044,
  BVXOR          = 0x0045,
  BVNAND         = 0x0046,
  BVNOR          = 0x0047,
  BVXNOR         = 0x0048,
  BVADD          = 0x0049,
  BVSUB          = 0x004A,
  BVMUL          = 0x004B,
  BVUDIV         = 0x004C,
  BVUREM         = 0x004D,
  BVSDIV         = 0x004E,
  BVSREM         = 0x004F,
  BVSMOD         = 0x0050,
  BVSHL          = 0x0051,
  BVLSHR         = 0x0052,
  BVASHR         = 0x0053,
  BVCOMP         = 0x0054,
  BVCONCAT       = 0x0055,
  BVEXTRACT      = 0x0056,
  BV_ZERO_EXT    = 0x0057,
  BV_SIGN_EXT    = 0x0058,
  BV_REPEAT      = 0x0059,
  BV_ROT_L       = 0x005A,
  BV_ROT_R       = 0x005B,
  BVULT          = 0x005C,
  BVULE          = 0x005D,
  BVUGT          = 0x005E,
  BVUGE          = 0x005F,
  BVSLT          = 0x0060,
  BVSLE          = 0x0061,
  BVSGT          = 0x0062,
  BVSGE          = 0x0063,
  BVUADDO        = 0x0064,
  BVSADDO        = 0x0065,
  BVUMULO        = 0x0066,
  BVSMULO        = 0x0067,
  BVUSUBO        = 0x0068,
  BVSSUBO        = 0x0069,
  BVSDIVO        = 0x006A,
  INT_TO_BV      = 0x006B,
  UBV_TO_INT     = 0x006C,
  SBV_TO_INT     = 0x006D,
  BV_SIZE        = 0x006E,
  ARRAY_SELECT   = 0x0080,
  ARRAY_STORE    = 0x0081,
  ARRAY_CONST    = 0x0082,
  PURIFY         = 0x0090,
  INT_DIV_ZERO   = 0x0091,
  MOD_ZERO       = 0x0092,
  REAL_DIV_ZERO  = 0x0093,
  ARRAY_DEQ_DIFF = 0x0094,
  QUANT_SKOLEM   = 0x0095,
  FORALL         = 0x00A0,
  EXISTS         = 0x00A1,
  LAMBDA         = 0x00A2,
  DT_TESTER      = 0x00A3,
  DT_UPDATER     = 0x00A4
};

enum class StepOp : u16 {
  ASSUME           = 0x0001,
  LEMMA            = 0x0002,
  PUSH             = 0x0003,
  POP              = 0x0004,
  AND_ELIM         = 0x0021,
  CNF_AND_POS      = 0x0040,
  CNF_AND_NEG      = 0x0041,
  CNF_OR_POS       = 0x0042,
  CNF_OR_NEG       = 0x0043,
  CNF_IMPLIES_POS  = 0x0044,
  CNF_IMPLIES_NEG1 = 0x0045,
  CNF_IMPLIES_NEG2 = 0x0046,
  CNF_EQUIV_POS1   = 0x0047,
  CNF_EQUIV_POS2   = 0x0048,
  CNF_EQUIV_NEG1   = 0x0049,
  CNF_EQUIV_NEG2   = 0x004A,
  CNF_XOR_POS1     = 0x004B,
  CNF_XOR_POS2     = 0x004C,
  CNF_XOR_NEG1     = 0x004D,
  CNF_XOR_NEG2     = 0x004E,
  CNF_ITE_POS1     = 0x004F,
  CNF_ITE_POS2     = 0x0050,
  CNF_ITE_POS3     = 0x0051,
  CNF_ITE_NEG1     = 0x0052,
  CNF_ITE_NEG2     = 0x0053,
  CNF_ITE_NEG3     = 0x0054,
  SUB_CC           = 0x0082,
  SUB_LRAT         = 0x0083,
  SUB_LFK          = 0x0084,
  SUB_BVP          = 0x0085,
  SUB_LIA          = 0x0087,
  SUB_ART          = 0x0088,
  INT_TIGHT_UB     = 0x0093,
  INT_TIGHT_LB     = 0x0094,
  ARITH_TRICHOTOMY = 0x0095,
  INSTANTIATE      = 0x00C0,
  SKOLEMIZE        = 0x00C1,
  SKOLEM_INTRO     = 0x00C2,
  DT_SPLIT         = 0x00D0,
  DT_INJECTIVE     = 0x00D1,
  DT_CLASH         = 0x00D2,
  DT_COLLAPSE_SEL  = 0x00D3,
  DT_COLLAPSE_TEST = 0x00D4,
  DT_CYCLE         = 0x00D6,
  DT_TESTER_SPLIT  = 0x00D7,
  DT_CONS_EQ       = 0x00D8
};

class TermId {
private:
  u32 m_raw;
public:
  inline TermId(u32 v) : m_raw(v) {}
  static inline TermId none(void) { return TermId(CPC_NONE_ID); }
  inline u32 raw(void) const { return m_raw; }
  inline bool is_none(void) const { return m_raw == CPC_NONE_ID; }
  inline bool operator==(TermId const & o) const { return m_raw == o.m_raw; }
  inline bool operator!=(TermId const & o) const { return m_raw != o.m_raw; }
};

class Lit {
private:
  u32 m_raw;
public:
  inline Lit(u32 raw_v) : m_raw(raw_v) {}
  static inline Lit from_var(u32 var, bool neg) {
    return Lit((var << 1) | (neg ? 1u : 0u));
  }
  inline u32 raw(void) const { return m_raw; }
  inline u32 var(void) const { return m_raw >> 1; }
  inline bool is_neg(void) const { return (m_raw & 1u) != 0u; }
  inline Lit neg(void) const { return Lit(m_raw ^ 1u); }
  inline Lit operator~(void) const { return Lit(m_raw ^ 1u); }
  inline bool operator==(Lit const & o) const { return m_raw == o.m_raw; }
  inline bool operator!=(Lit const & o) const { return m_raw != o.m_raw; }
};

struct SortRec {
  u32 self;
  u32 kind;
  u32 a;
  u32 b;
};

struct SymRec {
  u32 self;
  u32 kind_arity;
  u32 ret_sort;
  u32 pool_off;
};

struct NodeRec {
  u32 a0;
  u32 a1;
  u32 op_ar;
  u32 sort_id;
};

struct StepHdr {
  u32 opc_flags;
  u32 concl;
  u32 n_prem;
  u32 n_arg;
};

struct ProbHdr {
  u32 magic;
  u32 version;
  u32 n_sorts;
  u32 n_syms;
  u32 n_nodes;
  u32 n_pool;
  u32 n_lit;
  u32 n_asserts;
  u32 n_lemmas;
  u32 n_dt;
  u32 prob_bytes;
  u32 rom_bytes;
  u32 r0;
  u32 r1;
  u32 r2;
  u32 r3;
};

struct CertHdr {
  u32 magic;
  u32 version;
  u32 n_sorts_x;
  u32 n_syms_x;
  u32 n_nodes_x;
  u32 n_pool_x;
  u32 n_lit_x;
  u32 n_steps;
  u32 step_words;
  u32 max_depth;
  u32 scratch_bytes;
  u32 aux_bytes;
  u32 r0;
  u32 r1;
  u32 r2;
  u32 r3;
};

struct PageBump {
  C0Heap *heap;
  u64 cur_ptr;
  u64 cur_end;
  u64 total_bytes;
};

struct StrPool {
  PageBump *bump;
  u8 *bytes;
  u32 *id_off;
  u32 *id_len;
  u32 *ht_slots;
  u32 len_bytes;
  u32 cap_bytes;
  u32 n_strs;
  u32 cap_strs;
  u32 ht_cap;
  u32 ht_mask;
};

struct ScopeMark {
  u32 n_sorts;
  u32 n_syms;
  u32 n_nodes;
  u32 n_pool;
  u32 n_lits;
  u32 n_asserts;
  u32 n_lemmas;
  u32 n_dt;
  u32 next_usort_ord;
  u32 next_dt_ord;
  u32 n_patterns;
  u32 n_pat_pool;
  u32 n_named;
  u32 p_sorts;
  u32 p_syms;
  u32 p_defs;
  u32 p_def_params;
  u32 p_par_dts;
  u32 p_mono_dts;
  u32 p_mono_args;
};

struct PatternEntry {
  u32 quant_tid;
  u32 quant_body_tid;
  u32 n_pats;
  u32 pat_pool_off;
};

struct NamedEntry {
  u32 name_str;
  u32 tid;
};

struct TermArena {
  PageBump *bump;
  StrPool *strs;
  SortRec *sorts;
  SymRec *syms;
  u32 *sym_names;
  NodeRec *nodes;
  u32 *pool;
  u64 *lits;
  u32 *asserts;
  u32 *lemmas;
  u32 *dt_words;
  u32 *hc_slots;
  u32 *sort_slots;
  ScopeMark *scopes;
  PatternEntry *patterns;
  u32 *pat_pool;
  NamedEntry *named;
  u32 n_sorts;
  u32 cap_sorts;
  u32 n_syms;
  u32 cap_syms;
  u32 n_nodes;
  u32 cap_nodes;
  u32 n_pool;
  u32 cap_pool;
  u32 n_lits;
  u32 cap_lits;
  u32 n_asserts;
  u32 cap_asserts;
  u32 n_lemmas;
  u32 cap_lemmas;
  u32 n_dt;
  u32 cap_dt;
  u32 hc_cap;
  u32 hc_mask;
  u32 sort_ht_cap;
  u32 sort_ht_mask;
  u32 sid_bool;
  u32 sid_int;
  u32 sid_real;
  u32 tid_true;
  u32 tid_false;
  u32 next_usort_ord;
  u32 next_dt_ord;
  u32 prob_sorts_mark;
  u32 prob_syms_mark;
  u32 prob_nodes_mark;
  u32 prob_pool_mark;
  u32 prob_lits_mark;
  u32 n_scopes;
  u32 cap_scopes;
  u32 n_patterns;
  u32 cap_patterns;
  u32 n_pat_pool;
  u32 cap_pat_pool;
  u32 n_named;
  u32 cap_named;
  u32 logic_id;
  u32 target_check_sat;
  u32 n_check_sats;
  u32 fe_flags;
};

struct CnfState {
  TermArena *arena;
  u32 *term_to_var;
  u32 *var_to_term;
  u32 *cl_lits;
  u32 *cl_off;
  u32 *cl_len;
  u32 *step_words;
  u32 *todo;
  u32 *seen;
  u32 cap_t2v;
  u32 n_vars;
  u32 cap_v2t;
  u32 n_cl_lits;
  u32 cap_cl_lits;
  u32 n_clauses;
  u32 cap_clauses;
  u32 n_steps;
  u32 n_step_words;
  u32 cap_step_words;
  u32 cap_todo;
  u32 cap_seen;
  u32 theory_mask;
  u32 is_linear;
  u32 unsat_trivial;
  u32 unsup_flags;
};

struct FrontendSummary {
  u32 status;
  u32 err_code;
  u32 n_sorts;
  u32 n_syms;
  u32 n_nodes;
  u32 n_asserts;
  u32 n_dt_words;
  u32 n_vars;
  u32 n_clauses;
  u32 n_cnf_steps;
  u32 theory_mask;
  u32 is_linear;
  u32 prob_off;
  u32 prob_len;
  u32 cert_off;
  u32 cert_len;
  u32 dimacs_off;
  u32 dimacs_len;
  u32 n_nodes_x;
  u32 unsat_trivial;
  u32 logic_id;
  u32 unsup_flags;
  u32 n_patterns;
  u32 n_named;
  u32 n_check_sats;
  u32 annot_off;
};

static_assert(sizeof(SortRec) == 16, \"SortRec must be 16 bytes\");
static_assert(offsetof(SortRec, self) == 0, \"SortRec.self\");
static_assert(offsetof(SortRec, kind) == 4, \"SortRec.kind\");
static_assert(offsetof(SortRec, a) == 8, \"SortRec.a\");
static_assert(offsetof(SortRec, b) == 12, \"SortRec.b\");

static_assert(sizeof(SymRec) == 16, \"SymRec must be 16 bytes\");
static_assert(offsetof(SymRec, self) == 0, \"SymRec.self\");
static_assert(offsetof(SymRec, kind_arity) == 4, \"SymRec.kind_arity\");
static_assert(offsetof(SymRec, ret_sort) == 8, \"SymRec.ret_sort\");
static_assert(offsetof(SymRec, pool_off) == 12, \"SymRec.pool_off\");

static_assert(sizeof(NodeRec) == 16, \"NodeRec must be 16 bytes\");
static_assert(offsetof(NodeRec, a0) == 0, \"NodeRec.a0\");
static_assert(offsetof(NodeRec, a1) == 4, \"NodeRec.a1\");
static_assert(offsetof(NodeRec, op_ar) == 8, \"NodeRec.op_ar\");
static_assert(offsetof(NodeRec, sort_id) == 12, \"NodeRec.sort_id\");

static_assert(sizeof(StepHdr) == 16, \"StepHdr must be 16 bytes\");
static_assert(offsetof(StepHdr, opc_flags) == 0, \"StepHdr.opc_flags\");
static_assert(offsetof(StepHdr, concl) == 4, \"StepHdr.concl\");
static_assert(offsetof(StepHdr, n_prem) == 8, \"StepHdr.n_prem\");
static_assert(offsetof(StepHdr, n_arg) == 12, \"StepHdr.n_arg\");

static_assert(sizeof(ScopeMark) == 80, \"ScopeMark must be 80 bytes\");
static_assert(sizeof(PatternEntry) == 16, \"PatternEntry must be 16 bytes\");
static_assert(sizeof(NamedEntry) == 8, \"NamedEntry must be 8 bytes\");
static_assert(sizeof(ProbHdr) == 64, \"ProbHdr must be 64 bytes\");
static_assert(sizeof(CertHdr) == 64, \"CertHdr must be 64 bytes\");
static_assert(sizeof(PageBump) == 32, \"PageBump must be 32 bytes\");
static_assert(sizeof(StrPool) == 64, \"StrPool must be 64 bytes\");
static_assert(sizeof(TermArena) == 312, \"TermArena must be 312 bytes\");
static_assert(sizeof(CnfState) == 136, \"CnfState must be 136 bytes\");
static_assert(sizeof(FrontendSummary) == 104, \"FrontendSummary must be 104 bytes\");

static inline u64 align8_u64(u64 n) { return (n + 7ULL) & ~7ULL; }
static inline u32 pack_sym_w1(SymKind k, u32 arity) {
  return (static_cast<u32>(k) & 0xFFu) | (arity << 8);
}
static inline u32 pack_node_w2(NodeOp op, ArityCode ar) {
  return (static_cast<u32>(op) & 0xFFFFu) | (static_cast<u32>(ar) << 16);
}
static inline u32 pack_step_w0(StepOp opc, u32 flags) {
  return (static_cast<u32>(opc) & 0xFFFFu) | (flags << 16);
}
static inline NodeOp node_op(NodeRec const & r) {
  return static_cast<NodeOp>(r.op_ar & 0xFFFFu);
}
static inline ArityCode node_arity(NodeRec const & r) {
  return static_cast<ArityCode>(r.op_ar >> 16);
}
static inline SymKind sym_kind(SymRec const & r) {
  return static_cast<SymKind>(r.kind_arity & 0xFFu);
}
static inline u32 sym_arity(SymRec const & r) {
  return r.kind_arity >> 8;
}

extern \"C\" {
u32 sd_bump_init(PageBump *b, u64 pool_base, u64 pool_cap);
u64 sd_pages_alloc(C0Heap *h, u64 nbytes);
void sd_pages_free(C0Heap *h, u64 ptr, u64 nbytes);
u64 sd_pages_realloc(C0Heap *h, u64 old_ptr, u64 old_bytes, u64 new_bytes);
u64 sd_bump_alloc(PageBump *b, u64 nbytes, u64 align);
u64 sd_bump_zalloc(PageBump *b, u64 nbytes, u64 align);
}

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) sd_header "
#include \"sundance_types.hpp\"

namespace sundance {

static inline u32 pages_to_order(u64 nbytes) {
  u64 need = (nbytes == 0ULL) ? 1ULL : nbytes;
  u64 pages = (need + 4095ULL) >> 12;
  u32 ord = 0u;
  while (ord + 1u < C0_NUM_ORDERS && (1ULL << static_cast<u64>(ord)) < pages) {
    ord = ord + 1u;
  }
  return ord;
}

extern \"C\" u32 sd_bump_init(PageBump *b, u64 pool_base, u64 pool_cap) {
  u64 h_addr = c0_heap_init(pool_base, pool_cap);
  if (h_addr == 0ULL) {
    b->heap = nullptr;
    b->cur_ptr = 0ULL;
    b->cur_end = 0ULL;
    b->total_bytes = 0ULL;
    return 0u;
  }
  b->heap = reinterpret_cast<C0Heap *>(h_addr);
  b->cur_ptr = 0ULL;
  b->cur_end = 0ULL;
  b->total_bytes = 0ULL;
  return 1u;
}

extern \"C\" u64 sd_pages_alloc(C0Heap *h, u64 nbytes) {
  if (h == nullptr) {
    return 0ULL;
  }
  u32 ord = pages_to_order(nbytes);
  u32 pidx = c0_buddy_alloc(h, ord);
  if (pidx == C0_NIL_PAGE) {
    return 0ULL;
  }
  return h->data_base + (static_cast<u64>(pidx) << C0_PAGE_SHIFT);
}

extern \"C\" void sd_pages_free(C0Heap *h, u64 ptr, u64 nbytes) {
  if (h == nullptr || ptr < h->data_base || ptr >= h->data_end) {
    return;
  }
  u64 off = ptr - h->data_base;
  if ((off & C0_PAGE_MASK) != 0ULL) {
    return;
  }
  u32 pidx = static_cast<u32>(off >> C0_PAGE_SHIFT);
  u32 ord = pages_to_order(nbytes);
  c0_buddy_free(h, pidx, ord);
}

extern \"C\" u64 sd_pages_realloc(C0Heap *h, u64 old_ptr, u64 old_bytes, u64 new_bytes) {
  u64 np = sd_pages_alloc(h, new_bytes);
  if (np == 0ULL) {
    return 0ULL;
  }
  if (old_ptr != 0ULL && old_bytes > 0ULL) {
    u64 copy_n = (old_bytes < new_bytes) ? old_bytes : new_bytes;
    const u8 *src = reinterpret_cast<const u8 *>(old_ptr);
    u8 *dst = reinterpret_cast<u8 *>(np);
    u64 i = 0ULL;
    while (i + 8ULL <= copy_n) {
      *reinterpret_cast<u64 *>(dst + i) = *reinterpret_cast<const u64 *>(src + i);
      i = i + 8ULL;
    }
    while (i < copy_n) {
      dst[i] = src[i];
      i = i + 1ULL;
    }
    sd_pages_free(h, old_ptr, old_bytes);
  }
  return np;
}

extern \"C\" u64 sd_bump_alloc(PageBump *b, u64 nbytes, u64 align) {
  if (b == nullptr || b->heap == nullptr) {
    return 0ULL;
  }
  u64 a = (align < 8ULL) ? 8ULL : align;
  u64 mask = a - 1ULL;
  u64 need = (nbytes == 0ULL) ? 8ULL : nbytes;
  u64 cur = (b->cur_ptr + mask) & ~mask;
  if (b->cur_ptr != 0ULL && cur >= b->cur_ptr && cur <= b->cur_end &&
      need <= b->cur_end - cur) {
    b->cur_ptr = cur + need;
    b->total_bytes = b->total_bytes + need;
    return cur;
  }
  u64 chunk = (need < 16384ULL) ? 16384ULL : need;
  u32 ord = pages_to_order(chunk);
  u32 pidx = c0_buddy_alloc(b->heap, ord);
  if (pidx == C0_NIL_PAGE) {
    if (need < chunk) {
      ord = pages_to_order(need);
      pidx = c0_buddy_alloc(b->heap, ord);
    }
    if (pidx == C0_NIL_PAGE) {
      return 0ULL;
    }
  }
  u64 base = b->heap->data_base + (static_cast<u64>(pidx) << C0_PAGE_SHIFT);
  u64 span_bytes = 1ULL << (static_cast<u64>(ord) + C0_PAGE_SHIFT);
  b->cur_ptr = base + need;
  b->cur_end = base + span_bytes;
  b->total_bytes = b->total_bytes + need;
  return base;
}

extern \"C\" u64 sd_bump_zalloc(PageBump *b, u64 nbytes, u64 align) {
  u64 p = sd_bump_alloc(b, nbytes, align);
  if (p == 0ULL) {
    return 0ULL;
  }
  u8 *dst = reinterpret_cast<u8 *>(p);
  u64 i = 0ULL;
  while (i + 8ULL <= nbytes) {
    *reinterpret_cast<u64 *>(dst + i) = 0ULL;
    i = i + 8ULL;
  }
  while (i < nbytes) {
    dst[i] = static_cast<u8>(0u);
    i = i + 1ULL;
  }
  return p;
}

} // namespace sundance
"

end

#guard sd_header_fns.length == 6
#guard (sd_header_fns.map Fn.name).eraseDups.length == 6

end LeanQbe.T.Examples.Sundance.Src.Header
