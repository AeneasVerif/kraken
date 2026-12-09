/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Header
public import LeanQbe.T.Examples.Sundance.Src.Arena
import LeanQbe.T.Frontend.C0.Cpp.Elab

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

cpp0_header! "sundance_parser.hpp" "
#ifndef SUNDANCE_PARSER_HPP
#define SUNDANCE_PARSER_HPP

#include \"sundance_arena.hpp\"

namespace sundance {

struct SmtLex {
  const u8 *src;
  u32 len;      u32 pos;
  u32 tok_kind; u32 tok_off; u32 tok_len;
  u32 has_peek; u32 pk_kind; u32 pk_off; u32 pk_len; u32 pad0;
};

struct SortBind   { u32 name_str; u32 sort_id; u32 arity; u32 par_idx; u32 prev; };
struct SymBind    { u32 name_str; u32 sym_id;  u32 kind;  u32 def_idx; u32 prev; };
struct DefFun     { u32 name_str; u32 param_off; u32 n_params; u32 ret_sort; u32 body_tid; };
struct ParDt      { u32 name_str; u32 arity; u32 body_off; u32 body_len; };
struct MonoDt     { u32 par_idx;  u32 dt_sid; u32 arg_off; u32 n_args; };
struct ParSort    { u32 name_str; u32 arity; u32 param_off; u32 body_off; u32 body_len; };
struct SortSav    {
  u32 pos; u32 len; u32 has_peek; u32 pk_kind; u32 pk_off; u32 pk_len; u32 n_sorts;
};
struct DtTmp      { u32 sid; u32 ar; u32 nm; };
struct LocalBind  { u32 name_str; u32 tid; u32 prev; };
struct ParseFrame {
  u32 kind; u32 head_str; u32 arg_base; u32 extra0; u32 extra1; u32 scope_mark;
};

struct ParserCtx {
  TermArena *arena;
  SmtLex lex;
  SortBind *sorts;     SymBind *syms;
  u32 *sort_ht;        u32 *sym_ht;        u32 *loc_ht;
  DefFun *defs;        u32 *def_params;
  ParDt *par_dts;      MonoDt *mono_dts;    u32 *mono_args;
  ParSort *par_sorts;  u32 *par_sort_params; SortSav *sort_sav;
  DtTmp *dt_tmp;       u32 *sel_s;          u32 *sel_y;
  LocalBind *locs;     ParseFrame *frames;
  u32 *arg_stk;        u32 *let_vars;
  u64 *tmp_limbs;      u32 *scratch;
  u32 n_sorts;         u32 cap_sorts;       u32 cap_sort_ht;
  u32 n_syms;          u32 cap_syms;        u32 cap_sym_ht;
  u32 n_defs;          u32 cap_defs;
  u32 n_def_params;    u32 cap_def_params;
  u32 n_par_dts;       u32 cap_par_dts;
  u32 n_mono_dts;      u32 cap_mono_dts;
  u32 n_mono_args;     u32 cap_mono_args;   u32 mono_q_head;
  u32 n_par_sorts;     u32 cap_par_sorts;
  u32 n_par_sort_params; u32 cap_par_sort_params; u32 cap_sort_sav;
  u32 cap_dt_tmp;      u32 cap_sel_s;       u32 cap_sel_y;
  u32 n_locs;          u32 cap_locs;        u32 cap_loc_ht;
  u32 cap_frames;      u32 cap_args;        u32 cap_let_vars;
  u32 cap_tmp_limbs;   u32 saw_check_sat;
  u32 global_decls;    u32 n_check_sats;
  u32 dirty_after_cs;  u32 stop_now;
};

expected<void, FeErr> load_prob_bytes(TermArena &a, const u8 *buf, u64 len);
expected<void, FeErr> parse_smtlib2(TermArena &a, const u8 *src, u64 len);
expected<void, FeErr> parse_smtlib2_query(TermArena &a, const u8 *src, u64 len, u32 query_idx);
expected<void, FeErr> load_input_bytes(TermArena &a, const u8 *in_ptr, u64 in_len);

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) sd_parser "
#include \"sundance_parser.hpp\"

namespace sundance {

static constexpr u32 TK_EOF = 0u;  static constexpr u32 TK_LP  = 1u;
static constexpr u32 TK_RP  = 2u;  static constexpr u32 TK_SYM = 3u;
static constexpr u32 TK_NUM = 4u;  static constexpr u32 TK_DEC = 5u;
static constexpr u32 TK_HEX = 6u;  static constexpr u32 TK_BIN = 7u;
static constexpr u32 TK_STR = 8u;  static constexpr u32 TK_KW  = 9u;
static constexpr u32 TK_ERR = 10u;

static constexpr u32 FR_APP        = 1u;  static constexpr u32 FR_LET_BINDS  = 2u;
static constexpr u32 FR_LET_BODY   = 3u;  static constexpr u32 FR_QUANT_BODY = 4u;
static constexpr u32 FR_ANNOT      = 5u;  static constexpr u32 FR_INDEXED    = 6u;
static constexpr u32 FR_AS_CONST   = 7u;

static constexpr u32 IDX_IS        = 1u;  static constexpr u32 IDX_EXTRACT   = 2u;
static constexpr u32 IDX_ZEXT      = 3u;  static constexpr u32 IDX_SEXT      = 4u;
static constexpr u32 IDX_REPEAT    = 5u;  static constexpr u32 IDX_ROTL      = 6u;
static constexpr u32 IDX_ROTR      = 7u;  static constexpr u32 IDX_INT2BV    = 8u;
static constexpr u32 IDX_DIVISIBLE = 9u;

static constexpr u32 SC_SF_KIND  = 0u;    static constexpr u32 SC_SF_EXTRA = 128u;
static constexpr u32 SC_SF_BASE  = 256u;  static constexpr u32 SC_SARGS    = 384u;
static constexpr u32 SC_SMALL    = 960u;

static constexpr u32 SK_ARRAY        = 1u;  static constexpr u32 SK_SEQ          = 2u;
static constexpr u32 SK_PAR_DT       = 3u;  static constexpr u32 SK_PAR_SORT     = 4u;
static constexpr u32 SK_PAR_SORT_END = 5u;  static constexpr u32 SK_USORT        = 6u;
static constexpr u32 PAR_SORT_BIT    = 0x80000000u;

static inline bool is_ws(u8 c) { return c == 32u || c == 9u || c == 10u || c == 13u; }
static inline bool is_dig(u8 c) { return c >= 48u && c <= 57u; }

static inline bool is_sym_ch(u8 c) {
  if ((c >= 97u && c <= 122u) || (c >= 65u && c <= 90u) || is_dig(c)) { return true; }
  return c == 126u || c == 33u || c == 64u || c == 36u || c == 37u || c == 94u ||
         c == 38u || c == 42u || c == 95u || c == 45u || c == 43u || c == 61u ||
         c == 60u || c == 62u || c == 46u || c == 63u || c == 47u;
}

static inline bool eq1(const u8 *p, u32 l, u32 a) { return l == 1u && p[0] == a; }
static inline bool eq2(const u8 *p, u32 l, u32 a, u32 b) {
  return l == 2u && p[0] == a && p[1] == b;
}
static inline bool eq3(const u8 *p, u32 l, u32 a, u32 b, u32 c) {
  return l == 3u && p[0] == a && p[1] == b && p[2] == c;
}
static inline bool eq4(const u8 *p, u32 l, u32 a, u32 b, u32 c, u32 d) {
  return l == 4u && p[0] == a && p[1] == b && p[2] == c && p[3] == d;
}
static inline bool eq5(const u8 *p, u32 l, u32 a, u32 b, u32 c, u32 d, u32 e) {
  return l == 5u && p[0] == a && p[1] == b && p[2] == c && p[3] == d && p[4] == e;
}
static inline bool eq6(const u8 *p, u32 l, u32 a, u32 b, u32 c, u32 d, u32 e, u32 f) {
  return l == 6u && p[0] == a && p[1] == b && p[2] == c && p[3] == d && p[4] == e && p[5] == f;
}
static inline bool eq7(const u8 *p, u32 l, u32 a, u32 b, u32 c, u32 d, u32 e, u32 f, u32 g) {
  return l == 7u && p[0] == a && p[1] == b && p[2] == c && p[3] == d &&
         p[4] == e && p[5] == f && p[6] == g;
}
static inline bool eq8(const u8 *p, u32 l, u32 a, u32 b, u32 c, u32 d,
                       u32 e, u32 f, u32 g, u32 h) {
  return l == 8u && p[0] == a && p[1] == b && p[2] == c && p[3] == d &&
         p[4] == e && p[5] == f && p[6] == g && p[7] == h;
}

static inline u32 p4(u32 c0, u32 c1, u32 c2, u32 c3) {
  return c0 | (c1 << 8) | (c2 << 16) | (c3 << 24);
}

static inline u64 p8(u32 lo4, u32 hi4) {
  return static_cast<u64>(lo4) | (static_cast<u64>(hi4) << 32);
}

static inline u64 load_pack8_at(const u8 *p, u32 len, u32 off) {
  u64 v = 0ULL; u32 i = 0u;
  while (i < 8u && off + i < len) {
    v = v | (static_cast<u64>(p[off + i]) << static_cast<u64>(i * 8u));
    i = i + 1u;
  }
  return v;
}

static inline bool eq_s16(const u8 *p, u32 len, u32 want_len, u64 w0, u64 w1) {
  return len == want_len &&
         load_pack8_at(p, len, 0u) == w0 &&
         load_pack8_at(p, len, 8u) == w1;
}

static inline bool eq_s24(const u8 *p, u32 len, u32 want_len, u64 w0, u64 w1, u64 w2) {
  return len == want_len &&
         load_pack8_at(p, len, 0u) == w0 &&
         load_pack8_at(p, len, 8u) == w1 &&
         load_pack8_at(p, len, 16u) == w2;
}

static inline bool sw8(const u8 *p, u32 l, u32 pl, u64 w0) {
  return l >= pl && load_pack8_at(p, pl, 0u) == w0;
}

static inline bool sw16(const u8 *p, u32 l, u32 pl, u64 w0, u64 w1) {
  return l >= pl && load_pack8_at(p, pl, 0u) == w0 && load_pack8_at(p, pl, 8u) == w1;
}

static inline expected<void, FeErr> err_v(FeErr e) { return expected<void, FeErr>::err(e); }
static inline expected<void, FeErr> ok_v(void) { return expected<void, FeErr>::ok(); }
static inline expected<u32, FeErr> err_u(FeErr e) { return expected<u32, FeErr>::err(e); }
static inline expected<u32, FeErr> ok_u(u32 v) { return expected<u32, FeErr>::ok(v); }

/* ========================= Zero-Copy CPC1 PROB Loader ========================= */

static expected<void, FeErr> load_u32_sec(const u8 *buf, u64 off, u32 cnt, u32 *dst) {
  u32 i = 0u;
  while (i < cnt) { dst[i] = read_u32_le(buf + off + static_cast<u64>(i) * 4ULL); i = i + 1u; }
  if ((cnt & 1u) != 0u && read_u32_le(buf + off + static_cast<u64>(cnt) * 4ULL) != 0u) {
    return err_v(FeErr::BAD_CPC1);
  }
  return ok_v();
}

static expected<void, FeErr> ensure_prims(TermArena &a) {
  if (a.sid_bool == CPC_NONE_ID) {
    TRY(auto s, arena_intern_sort(a, SortKind::BOOL, 0u, 0u)); a.sid_bool = s;
  }
  if (a.sid_int == CPC_NONE_ID) {
    TRY(auto s, arena_intern_sort(a, SortKind::INT, 0u, 0u)); a.sid_int = s;
  }
  if (a.sid_real == CPC_NONE_ID) {
    TRY(auto s, arena_intern_sort(a, SortKind::REAL, 0u, 0u)); a.sid_real = s;
  }
  if (a.tid_true == CPC_NONE_ID) {
    TRY(auto t, arena_mk_const0(a, NodeOp::BOOL_TRUE, a.sid_bool)); a.tid_true = t;
  }
  if (a.tid_false == CPC_NONE_ID) {
    TRY(auto t, arena_mk_const0(a, NodeOp::BOOL_FALSE, a.sid_bool)); a.tid_false = t;
  }
  return ok_v();
}

expected<void, FeErr> load_prob_bytes(TermArena &a, const u8 *buf, u64 len) {
  if (buf == nullptr || len < 64ULL || read_u32_le(buf) != CPC_PROB_MAGIC ||
      read_u32_le(buf + 4ULL) != CPC_WIRE_VERSION) { return err_v(FeErr::BAD_CPC1); }
  u32 ns  = read_u32_le(buf + 8ULL);  u32 nsy = read_u32_le(buf + 12ULL);
  u32 nn  = read_u32_le(buf + 16ULL); u32 np  = read_u32_le(buf + 20ULL);
  u32 nl  = read_u32_le(buf + 24ULL); u32 na  = read_u32_le(buf + 28ULL);
  u32 nlm = read_u32_le(buf + 32ULL); u32 ndt = read_u32_le(buf + 36ULL);
  u32 pbytes = read_u32_le(buf + 40ULL);
  if (read_u32_le(buf + 48ULL) != 0u || read_u32_le(buf + 52ULL) != 0u ||
      read_u32_le(buf + 56ULL) != 0u || read_u32_le(buf + 60ULL) != 0u) {
    return err_v(FeErr::BAD_CPC1);
  }
  u64 sort_off   = 64ULL;
  u64 sym_off    = sort_off + static_cast<u64>(ns) * 16ULL;
  u64 node_off   = sym_off + static_cast<u64>(nsy) * 16ULL;
  u64 pool_off   = node_off + static_cast<u64>(nn) * 16ULL;
  u64 lit_off    = pool_off + align8_u64(static_cast<u64>(np) * 4ULL);
  u64 assert_off = lit_off + static_cast<u64>(nl) * 8ULL;
  u64 lemma_off  = assert_off + align8_u64(static_cast<u64>(na) * 4ULL);
  u64 dt_off     = lemma_off + align8_u64(static_cast<u64>(nlm) * 4ULL);
  u64 end_off    = dt_off + align8_u64(static_cast<u64>(ndt) * 4ULL);
  if ((pbytes & 7u) != 0u || end_off != static_cast<u64>(pbytes) || end_off > len) {
    return err_v(FeErr::BAD_CPC1);
  }
  C0Heap *h = a.bump->heap;
  u32 old_sy = a.cap_syms;
  u64 ps0 = grow_pages(h, reinterpret_cast<u64>(a.sorts), &a.cap_sorts, ns, 16ULL);
  u64 ps1 = grow_pages(h, reinterpret_cast<u64>(a.syms), &a.cap_syms, nsy, 16ULL);
  u64 ps2 = (nsy <= old_sy) ? reinterpret_cast<u64>(a.sym_names)
    : sd_pages_realloc(h, reinterpret_cast<u64>(a.sym_names),
                       static_cast<u64>(old_sy) * 4ULL, static_cast<u64>(a.cap_syms) * 4ULL);
  u64 ps3 = grow_pages(h, reinterpret_cast<u64>(a.nodes), &a.cap_nodes, nn, 16ULL);
  u64 ps4 = grow_pages(h, reinterpret_cast<u64>(a.pool), &a.cap_pool, np, 4ULL);
  u64 ps5 = grow_pages(h, reinterpret_cast<u64>(a.lits), &a.cap_lits, nl, 8ULL);
  u64 ps6 = grow_pages(h, reinterpret_cast<u64>(a.asserts), &a.cap_asserts, na, 4ULL);
  u64 ps7 = grow_pages(h, reinterpret_cast<u64>(a.lemmas), &a.cap_lemmas, nlm, 4ULL);
  u64 ps8 = grow_pages(h, reinterpret_cast<u64>(a.dt_words), &a.cap_dt, ndt, 4ULL);
  if (ps0 == 0ULL || ps1 == 0ULL || ps2 == 0ULL || ps3 == 0ULL || ps4 == 0ULL ||
      ps5 == 0ULL || ps6 == 0ULL || ps7 == 0ULL || ps8 == 0ULL) { return err_v(FeErr::OOM); }
  a.sorts = reinterpret_cast<SortRec *>(ps0); a.syms = reinterpret_cast<SymRec *>(ps1);
  a.sym_names = reinterpret_cast<u32 *>(ps2); a.nodes = reinterpret_cast<NodeRec *>(ps3);
  a.pool = reinterpret_cast<u32 *>(ps4);      a.lits = reinterpret_cast<u64 *>(ps5);
  a.asserts = reinterpret_cast<u32 *>(ps6);   a.lemmas = reinterpret_cast<u32 *>(ps7);
  a.dt_words = reinterpret_cast<u32 *>(ps8);

  TRY_VOID(load_u32_sec(buf, pool_off, np, a.pool));
  u32 i = 0u;
  while (i < nl) {
    a.lits[i] = read_u64_le(buf + lit_off + static_cast<u64>(i) * 8ULL); i = i + 1u;
  }
  TRY_VOID(load_u32_sec(buf, assert_off, na, a.asserts));
  TRY_VOID(load_u32_sec(buf, lemma_off, nlm, a.lemmas));
  TRY_VOID(load_u32_sec(buf, dt_off, ndt, a.dt_words));

  a.sid_bool = CPC_NONE_ID; a.sid_int = CPC_NONE_ID; a.sid_real = CPC_NONE_ID;
  a.tid_true = CPC_NONE_ID; a.tid_false = CPC_NONE_ID;
  a.next_usort_ord = 0u;    a.next_dt_ord = 0u;

  i = 0u;
  while (i < ns) {
    u64 ro = sort_off + static_cast<u64>(i) * 16ULL;
    u32 self = read_u32_le(buf + ro);        u32 kind = read_u32_le(buf + ro + 4ULL);
    u32 p0   = read_u32_le(buf + ro + 8ULL); u32 p1   = read_u32_le(buf + ro + 12ULL);
    if (self != i || kind > 9u ||
        (kind == 3u && (p0 == 0u || p0 >= CPC_MAX_BV_WIDTH || p1 != 0u)) ||
        (kind == 4u && (p0 >= i || p1 >= i)) || (kind == 6u && (p0 >= i || p1 != 0u))) {
      return err_v(FeErr::BAD_CPC1);
    }
    if (kind == 0u) { a.sid_bool = i; } else if (kind == 1u) { a.sid_int = i; }
    else if (kind == 2u) { a.sid_real = i; }
    else if (kind == 5u && p0 + 1u > a.next_usort_ord) { a.next_usort_ord = p0 + 1u; }
    else if (kind == 9u && p0 + 1u > a.next_dt_ord) { a.next_dt_ord = p0 + 1u; }
    a.sorts[i].self = self; a.sorts[i].kind = kind; a.sorts[i].a = p0; a.sorts[i].b = p1;
    i = i + 1u;
  }
  i = 0u;
  while (i < nsy) {
    u64 ro = sym_off + static_cast<u64>(i) * 16ULL;
    u32 self = read_u32_le(buf + ro);        u32 w1   = read_u32_le(buf + ro + 4ULL);
    u32 rsid = read_u32_le(buf + ro + 8ULL); u32 poff = read_u32_le(buf + ro + 12ULL);
    u32 ar = w1 >> 8;
    if (self != i || (w1 & 0xFFu) > 3u || rsid >= ns) { return err_v(FeErr::BAD_CPC1); }
    if (ar > 0u) {
      if (static_cast<u64>(poff) + static_cast<u64>(ar) > static_cast<u64>(np)) {
        return err_v(FeErr::BAD_CPC1);
      }
      u32 j = 0u;
      while (j < ar) { if (a.pool[poff + j] >= ns) { return err_v(FeErr::BAD_CPC1); } j = j + 1u; }
    }
    a.syms[i].self = self; a.syms[i].kind_arity = w1;
    a.syms[i].ret_sort = rsid; a.syms[i].pool_off = poff; a.sym_names[i] = CPC_NONE_ID;
    i = i + 1u;
  }
  i = 0u;
  while (i < nn) {
    u64 ro = node_off + static_cast<u64>(i) * 16ULL;
    u32 a0 = read_u32_le(buf + ro);        u32 a1  = read_u32_le(buf + ro + 4ULL);
    u32 w2 = read_u32_le(buf + ro + 8ULL); u32 sid = read_u32_le(buf + ro + 12ULL);
    u32 op = w2 & 0xFFFFu; u32 ar = w2 >> 16;
    if (sid >= ns || ar > 6u) { return err_v(FeErr::BAD_CPC1); }
    if (ar == 0u) {
      if (a0 != 0u || a1 != 0u) { return err_v(FeErr::BAD_CPC1); }
      if (op == static_cast<u32>(NodeOp::BOOL_TRUE)) { a.tid_true = i; }
      else if (op == static_cast<u32>(NodeOp::BOOL_FALSE)) { a.tid_false = i; }
    } else if (ar == 1u) {
      if (a0 >= i) { return err_v(FeErr::BAD_CPC1); }
      if (op == static_cast<u32>(NodeOp::DT_TESTER)) {
        if (a1 >= nsy || (a.syms[a1].kind_arity & 0xFFu) != static_cast<u32>(SymKind::CTOR) ||
            a.syms[a1].ret_sort != a.nodes[a0].sort_id) {
          return err_v(FeErr::BAD_CPC1);
        }
      } else if (a1 != 0u) {
        return err_v(FeErr::BAD_CPC1);
      }
    } else if (ar == 2u) { if (a0 >= i || a1 >= i) { return err_v(FeErr::BAD_CPC1); }
    } else if (ar == 3u) {
      if (static_cast<u64>(a0) + static_cast<u64>(a1) > static_cast<u64>(np)) {
        return err_v(FeErr::BAD_CPC1);
      }
      u32 j = 0u;
      while (j < a1) { if (a.pool[a0 + j] >= i) { return err_v(FeErr::BAD_CPC1); } j = j + 1u; }
    } else if (ar == 4u) {
      if (static_cast<u64>(a0) + static_cast<u64>(a1) > static_cast<u64>(nl)) {
        return err_v(FeErr::BAD_CPC1);
      }
    } else if (ar == 5u) { if (a0 >= nsy || a1 != 0u) { return err_v(FeErr::BAD_CPC1); }
    } else {
      if (a1 < 2u || static_cast<u64>(a0) + static_cast<u64>(a1) > static_cast<u64>(np) ||
          a.pool[a0] >= nsy) { return err_v(FeErr::BAD_CPC1); }
      u32 j = 1u;
      while (j < a1) { if (a.pool[a0 + j] >= i) { return err_v(FeErr::BAD_CPC1); } j = j + 1u; }
    }
    a.nodes[i].a0 = a0; a.nodes[i].a1 = a1; a.nodes[i].op_ar = w2; a.nodes[i].sort_id = sid;
    i = i + 1u;
  }
  i = 0u;
  while (i < na) {
    if (a.asserts[i] >= nn || a.sorts[a.nodes[a.asserts[i]].sort_id].kind != 0u) {
      return err_v(FeErr::BAD_CPC1);
    }
    i = i + 1u;
  }
  a.n_sorts = ns; a.n_syms = nsy; a.n_nodes = nn; a.n_pool = np;
  a.n_lits = nl;  a.n_asserts = na; a.n_lemmas = nlm; a.n_dt = ndt;
  a.n_scopes = 0u; a.n_patterns = 0u; a.n_pat_pool = 0u; a.n_named = 0u;
  a.logic_id = static_cast<u32>(LogicId::UNSET);
  a.n_check_sats = 0u; a.fe_flags = 0u;
  arena_mark_prob_end(a);
  TRY_VOID(arena_rebuild_indexes(a));
  return ensure_prims(a);
}

/* ========================= SMT-LIB2 Lexer ========================= */

static u32 lex_scan(SmtLex &lx, bool to_peek) {
  while (lx.pos < lx.len) {
    u8 c = lx.src[lx.pos];
    if (is_ws(c)) { lx.pos = lx.pos + 1u; continue; }
    if (c == 59u) {
      while (lx.pos < lx.len && lx.src[lx.pos] != 10u) { lx.pos = lx.pos + 1u; }
      continue;
    }
    break;
  }
  u32 kind = TK_EOF; u32 off = lx.pos; u32 len = 0u;
  if (lx.pos < lx.len) {
    u32 st = lx.pos; u8 c = lx.src[st];
    if (c == 40u) { lx.pos = st + 1u; kind = TK_LP; len = 1u; }
    else if (c == 41u) { lx.pos = st + 1u; kind = TK_RP; len = 1u; }
    else if (c == 124u) {
      lx.pos = st + 1u;
      while (lx.pos < lx.len && lx.src[lx.pos] != 124u) { lx.pos = lx.pos + 1u; }
      if (lx.pos >= lx.len) { kind = TK_ERR; }
      else { kind = TK_SYM; off = st + 1u; len = lx.pos - off; lx.pos = lx.pos + 1u; }
    } else if (c == 34u) {
      lx.pos = st + 1u; kind = TK_ERR;
      while (lx.pos < lx.len) {
        if (lx.src[lx.pos] == 34u) {
          if (lx.pos + 1u < lx.len && lx.src[lx.pos + 1u] == 34u) {
            lx.pos = lx.pos + 2u; continue;
          }
          kind = TK_STR; off = st + 1u; len = lx.pos - off; lx.pos = lx.pos + 1u; break;
        }
        lx.pos = lx.pos + 1u;
      }
    } else if (c == 58u) {
      lx.pos = st + 1u;
      while (lx.pos < lx.len && is_sym_ch(lx.src[lx.pos])) { lx.pos = lx.pos + 1u; }
      kind = TK_KW; len = lx.pos - st;
    } else if (c == 35u && st + 1u < lx.len &&
               (lx.src[st + 1u] == 120u || lx.src[st + 1u] == 98u)) {
      kind = (lx.src[st + 1u] == 120u) ? TK_HEX : TK_BIN;
      lx.pos = st + 2u;
      while (lx.pos < lx.len && is_sym_ch(lx.src[lx.pos])) { lx.pos = lx.pos + 1u; }
      off = st + 2u; len = lx.pos - off;
    } else if (is_dig(c)) {
      lx.pos = st + 1u;
      while (lx.pos < lx.len && is_dig(lx.src[lx.pos])) { lx.pos = lx.pos + 1u; }
      if (lx.pos + 1u < lx.len && lx.src[lx.pos] == 46u && is_dig(lx.src[lx.pos + 1u])) {
        lx.pos = lx.pos + 1u;
        while (lx.pos < lx.len && is_dig(lx.src[lx.pos])) { lx.pos = lx.pos + 1u; }
        kind = TK_DEC;
      } else { kind = TK_NUM; }
      len = lx.pos - st;
    } else if (is_sym_ch(c)) {
      lx.pos = st + 1u;
      while (lx.pos < lx.len && is_sym_ch(lx.src[lx.pos])) { lx.pos = lx.pos + 1u; }
      kind = TK_SYM; len = lx.pos - st;
    } else { lx.pos = st + 1u; kind = TK_ERR; len = 1u; }
  }
  if (to_peek) { lx.pk_kind = kind; lx.pk_off = off; lx.pk_len = len; lx.has_peek = 1u; }
  else { lx.tok_kind = kind; lx.tok_off = off; lx.tok_len = len; }
  return kind;
}

static inline u32 lex_peek(SmtLex &lx) {
  if (lx.has_peek == 0u) { return lex_scan(lx, true); }
  return lx.pk_kind;
}

static inline u32 lex_next(SmtLex &lx) {
  if (lx.has_peek != 0u) {
    lx.has_peek = 0u;
    lx.tok_kind = lx.pk_kind; lx.tok_off = lx.pk_off; lx.tok_len = lx.pk_len;
    return lx.tok_kind;
  }
  return lex_scan(lx, false);
}

static expected<void, FeErr> skip_balanced(SmtLex &lx, u32 depth) {
  if (depth == 0u) {
    u32 k = lex_next(lx);
    if (k == TK_EOF || k == TK_ERR) { return err_v(FeErr::SYNTAX); }
    if (k != TK_LP) { return ok_v(); }
    depth = 1u;
  }
  while (depth > 0u) {
    u32 u = lex_next(lx);
    if (u == TK_EOF || u == TK_ERR) { return err_v(FeErr::SYNTAX); }
    if (u == TK_LP) { depth = depth + 1u; } else if (u == TK_RP) { depth = depth - 1u; }
  }
  return ok_v();
}

/* ========================= ParserCtx Lifecycle & Tables ========================= */

static inline u32 pctx_nm_slot(u32 nm, u32 cap) {
  return static_cast<u32>(fx_mix64(FX_SEED, static_cast<u64>(nm))) & (cap - 1u);
}
static inline void zero_u32s(u32 *buf, u32 cnt) {
  u32 i = 0u; while (i < cnt) { buf[i] = 0u; i = i + 1u; }
}
static u32 *alloc_zero_ht(C0Heap *h, u32 *old_ht, u32 old_cap, u32 new_cap) {
  u64 np = sd_pages_alloc(h, static_cast<u64>(new_cap) * 4ULL);
  if (np == 0ULL) { return nullptr; }
  u32 *ht = reinterpret_cast<u32 *>(np);
  zero_u32s(ht, new_cap);
  if (old_ht != nullptr) {
    sd_pages_free(h, reinterpret_cast<u64>(old_ht), static_cast<u64>(old_cap) * 4ULL);
  }
  return ht;
}

static void pctx_free(ParserCtx &p) {
  C0Heap *h = p.arena->bump->heap;
  sd_pages_free(h, reinterpret_cast<u64>(p.sorts), static_cast<u64>(p.cap_sorts) * 20ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.syms), static_cast<u64>(p.cap_syms) * sizeof(SymBind));
  sd_pages_free(h, reinterpret_cast<u64>(p.sort_ht), static_cast<u64>(p.cap_sort_ht) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.sym_ht), static_cast<u64>(p.cap_sym_ht) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.loc_ht), static_cast<u64>(p.cap_loc_ht) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.defs), static_cast<u64>(p.cap_defs) * sizeof(DefFun));
  sd_pages_free(h, reinterpret_cast<u64>(p.def_params), static_cast<u64>(p.cap_def_params) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.par_dts), static_cast<u64>(p.cap_par_dts) * 16ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.mono_dts), static_cast<u64>(p.cap_mono_dts) * 16ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.mono_args), static_cast<u64>(p.cap_mono_args) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.par_sorts),
                static_cast<u64>(p.cap_par_sorts) * sizeof(ParSort));
  sd_pages_free(h, reinterpret_cast<u64>(p.par_sort_params),
                static_cast<u64>(p.cap_par_sort_params) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.sort_sav),
                static_cast<u64>(p.cap_sort_sav) * sizeof(SortSav));
  sd_pages_free(h, reinterpret_cast<u64>(p.dt_tmp), static_cast<u64>(p.cap_dt_tmp) * sizeof(DtTmp));
  sd_pages_free(h, reinterpret_cast<u64>(p.sel_s), static_cast<u64>(p.cap_sel_s) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.sel_y), static_cast<u64>(p.cap_sel_y) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.locs), static_cast<u64>(p.cap_locs) * sizeof(LocalBind));
  sd_pages_free(h, reinterpret_cast<u64>(p.frames), static_cast<u64>(p.cap_frames) * 24ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.arg_stk), static_cast<u64>(p.cap_args) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.let_vars), static_cast<u64>(p.cap_let_vars) * 4ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.tmp_limbs), static_cast<u64>(p.cap_tmp_limbs) * 8ULL);
  sd_pages_free(h, reinterpret_cast<u64>(p.scratch), 4096ULL);
}

static expected<void, FeErr> pctx_init(ParserCtx &p, TermArena &a, const u8 *src, u32 len) {
  C0Heap *h = a.bump->heap; p.arena = &a;
  p.lex.src = src; p.lex.len = len; p.lex.pos = 0u; p.lex.has_peek = 0u;
  p.lex.tok_kind = 0u; p.lex.tok_off = 0u; p.lex.tok_len = 0u;
  p.lex.pk_kind = 0u;  p.lex.pk_off = 0u;  p.lex.pk_len = 0u; p.lex.pad0 = 0u;
  p.loc_ht = nullptr;    p.par_sorts = nullptr; p.par_sort_params = nullptr; p.sort_sav = nullptr;
  p.dt_tmp = nullptr;    p.sel_s = nullptr;     p.sel_y = nullptr;
  p.n_sorts = 0u; p.n_syms = 0u; p.n_defs = 0u; p.n_def_params = 0u;
  p.n_par_dts = 0u; p.n_mono_dts = 0u; p.n_mono_args = 0u; p.mono_q_head = 0u;
  p.n_par_sorts = 0u; p.cap_par_sorts = 0u; p.n_par_sort_params = 0u; p.cap_par_sort_params = 0u;
  p.cap_sort_sav = 0u; p.cap_dt_tmp = 0u; p.cap_sel_s = 0u; p.cap_sel_y = 0u;
  p.n_locs = 0u; p.cap_loc_ht = 0u; p.saw_check_sat = 0u;
  p.global_decls = 0u; p.n_check_sats = 0u; p.dirty_after_cs = 0u; p.stop_now = 0u;
  u64 q0  = sd_pages_alloc(h, 4096ULL);  u64 q1  = sd_pages_alloc(h, 8192ULL);
  u64 q2  = sd_pages_alloc(h, 2560ULL);  u64 q3  = sd_pages_alloc(h, 2048ULL);
  u64 q4  = sd_pages_alloc(h, 1024ULL);  u64 q5  = sd_pages_alloc(h, 2048ULL);
  u64 q6  = sd_pages_alloc(h, 1024ULL);  u64 q7  = sd_pages_alloc(h, 4096ULL);
  u64 q8  = sd_pages_alloc(h, 12288ULL); u64 q9  = sd_pages_alloc(h, 4096ULL);
  u64 q10 = sd_pages_alloc(h, 2048ULL);  u64 q11 = sd_pages_alloc(h, 2048ULL);
  u64 q12 = sd_pages_alloc(h, 4096ULL);
  u32 *sht = alloc_zero_ht(h, nullptr, 0u, 512u); u32 *yht = alloc_zero_ht(h, nullptr, 0u, 1024u);
  if (q0 == 0ULL || q1 == 0ULL || q2 == 0ULL || q3 == 0ULL || q4 == 0ULL || q5 == 0ULL ||
      q6 == 0ULL || q7 == 0ULL || q8 == 0ULL || q9 == 0ULL || q10 == 0ULL ||
      q11 == 0ULL || q12 == 0ULL || sht == nullptr || yht == nullptr) {
    return err_v(FeErr::OOM);
  }
  p.sorts = reinterpret_cast<SortBind *>(q0);    p.cap_sorts = 200u;
  p.syms = reinterpret_cast<SymBind *>(q1);      p.cap_syms = 400u;
  p.sort_ht = sht; p.cap_sort_ht = 512u;         p.sym_ht = yht; p.cap_sym_ht = 1024u;
  p.defs = reinterpret_cast<DefFun *>(q2);       p.cap_defs = 128u;
  p.def_params = reinterpret_cast<u32 *>(q3);    p.cap_def_params = 512u;
  p.par_dts = reinterpret_cast<ParDt *>(q4);     p.cap_par_dts = 64u;
  p.mono_dts = reinterpret_cast<MonoDt *>(q5);   p.cap_mono_dts = 128u;
  p.mono_args = reinterpret_cast<u32 *>(q6);     p.cap_mono_args = 256u;
  p.locs = reinterpret_cast<LocalBind *>(q7);    p.cap_locs = 340u;
  p.frames = reinterpret_cast<ParseFrame *>(q8); p.cap_frames = 512u;
  p.arg_stk = reinterpret_cast<u32 *>(q9);       p.cap_args = 1024u;
  p.let_vars = reinterpret_cast<u32 *>(q10);     p.cap_let_vars = 512u;
  p.tmp_limbs = reinterpret_cast<u64 *>(q11);    p.cap_tmp_limbs = 256u;
  p.scratch = reinterpret_cast<u32 *>(q12);
  return ok_v();
}

static expected<void, FeErr> pctx_push_sort(ParserCtx &p, u32 nm, u32 sid, u32 ar, u32 pi) {
  if ((p.n_sorts + 1u) * 2u > p.cap_sort_ht) {
    u32 nc = next_pow2_cap(p.cap_sort_ht, (p.n_sorts + 1u) * 2u);
    u32 *nh = alloc_zero_ht(p.arena->bump->heap, p.sort_ht, p.cap_sort_ht, nc);
    if (nh == nullptr) { return err_v(FeErr::OOM); }
    p.sort_ht = nh; p.cap_sort_ht = nc; u32 i = 0u;
    while (i < p.n_sorts) {
      u32 sl = pctx_nm_slot(p.sorts[i].name_str, nc);
      p.sorts[i].prev = nh[sl]; nh[sl] = i + 1u; i = i + 1u;
    }
  }
  u64 np = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.sorts),
                      &p.cap_sorts, p.n_sorts + 1u, sizeof(SortBind));
  if (np == 0ULL) { return err_v(FeErr::OOM); }
  p.sorts = reinterpret_cast<SortBind *>(np);
  u32 idx = p.n_sorts; u32 sl = pctx_nm_slot(nm, p.cap_sort_ht);
  p.sorts[idx].name_str = nm; p.sorts[idx].sort_id = sid; p.sorts[idx].arity = ar;
  p.sorts[idx].par_idx = pi; p.sorts[idx].prev = p.sort_ht[sl]; p.sort_ht[sl] = idx + 1u;
  p.n_sorts = idx + 1u; return ok_v();
}
static expected<void, FeErr> pctx_push_sym(ParserCtx &p, u32 nm, u32 sid, u32 k, u32 di) {
  if ((p.n_syms + 1u) * 2u > p.cap_sym_ht) {
    u32 nc = next_pow2_cap(p.cap_sym_ht, (p.n_syms + 1u) * 2u);
    u32 *nh = alloc_zero_ht(p.arena->bump->heap, p.sym_ht, p.cap_sym_ht, nc);
    if (nh == nullptr) { return err_v(FeErr::OOM); }
    p.sym_ht = nh; p.cap_sym_ht = nc; u32 i = 0u;
    while (i < p.n_syms) {
      u32 sl = pctx_nm_slot(p.syms[i].name_str, nc);
      p.syms[i].prev = nh[sl]; nh[sl] = i + 1u; i = i + 1u;
    }
  }
  u64 np = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.syms),
                      &p.cap_syms, p.n_syms + 1u, sizeof(SymBind));
  if (np == 0ULL) { return err_v(FeErr::OOM); }
  p.syms = reinterpret_cast<SymBind *>(np);
  u32 idx = p.n_syms; u32 sl = pctx_nm_slot(nm, p.cap_sym_ht);
  p.syms[idx].name_str = nm; p.syms[idx].sym_id = sid; p.syms[idx].kind = k;
  p.syms[idx].def_idx = di; p.syms[idx].prev = p.sym_ht[sl]; p.sym_ht[sl] = idx + 1u;
  p.n_syms = idx + 1u; return ok_v();
}
static expected<void, FeErr> pctx_push_loc(ParserCtx &p, u32 nm, u32 tid) {
  if (p.cap_loc_ht == 0u || (p.n_locs + 1u) * 2u > p.cap_loc_ht) {
    u32 nc = (p.cap_loc_ht == 0u) ? 512u : next_pow2_cap(p.cap_loc_ht, (p.n_locs + 1u) * 2u);
    u32 *nh = alloc_zero_ht(p.arena->bump->heap, p.loc_ht, p.cap_loc_ht, nc);
    if (nh == nullptr) { return err_v(FeErr::OOM); }
    p.loc_ht = nh; p.cap_loc_ht = nc; u32 i = 0u;
    while (i < p.n_locs) {
      u32 sl = pctx_nm_slot(p.locs[i].name_str, nc);
      p.locs[i].prev = nh[sl]; nh[sl] = i + 1u; i = i + 1u;
    }
  }
  u64 np = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.locs),
                      &p.cap_locs, p.n_locs + 1u, sizeof(LocalBind));
  if (np == 0ULL) { return err_v(FeErr::OOM); }
  p.locs = reinterpret_cast<LocalBind *>(np);
  u32 idx = p.n_locs; u32 sl = pctx_nm_slot(nm, p.cap_loc_ht);
  p.locs[idx].name_str = nm; p.locs[idx].tid = tid;
  p.locs[idx].prev = p.loc_ht[sl]; p.loc_ht[sl] = idx + 1u;
  p.n_locs = idx + 1u; return ok_v();
}
static void pctx_shrink_sorts(ParserCtx &p, u32 tgt) {
  while (p.n_sorts > tgt) {
    p.n_sorts = p.n_sorts - 1u;
    p.sort_ht[pctx_nm_slot(p.sorts[p.n_sorts].name_str, p.cap_sort_ht)] = p.sorts[p.n_sorts].prev;
  }
}
static void pctx_shrink_syms(ParserCtx &p, u32 tgt) {
  while (p.n_syms > tgt) {
    p.n_syms = p.n_syms - 1u;
    p.sym_ht[pctx_nm_slot(p.syms[p.n_syms].name_str, p.cap_sym_ht)] = p.syms[p.n_syms].prev;
  }
}
static void pctx_shrink_locs(ParserCtx &p, u32 tgt) {
  while (p.n_locs > tgt) {
    p.n_locs = p.n_locs - 1u;
    p.loc_ht[pctx_nm_slot(p.locs[p.n_locs].name_str, p.cap_loc_ht)] = p.locs[p.n_locs].prev;
  }
}
static expected<void, FeErr> pctx_add_def0(ParserCtx &p, u32 fstr, u32 rsort, u32 body_tid) {
  u64 ndf = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.defs),
                       &p.cap_defs, p.n_defs + 1u, 20ULL);
  if (ndf == 0ULL) { return err_v(FeErr::OOM); }
  p.defs = reinterpret_cast<DefFun *>(ndf);
  u32 di = p.n_defs;
  p.defs[di].name_str  = fstr;
  p.defs[di].param_off = p.n_def_params;
  p.defs[di].n_params  = 0u;
  p.defs[di].ret_sort  = rsort;
  p.defs[di].body_tid  = body_tid;
  p.n_defs = di + 1u;
  return pctx_push_sym(p, fstr, CPC_NONE_ID, 0u, di);
}
static expected<void, FeErr> pctx_push_scope_one(ParserCtx &p) {
  TermArena &a = *p.arena; TRY_VOID(arena_push_scope(a));
  ScopeMark *m = a.scopes + (a.n_scopes - 1u);
  m->p_sorts = p.n_sorts;     m->p_syms = p.n_syms;       m->p_defs = p.n_defs;
  m->p_def_params = p.n_def_params; m->p_par_dts = p.n_par_dts;
  m->p_mono_dts = p.n_mono_dts;     m->p_mono_args = p.n_mono_args;
  return ok_v();
}
static void pctx_restore_mark(ParserCtx &p, const ScopeMark *m) {
  pctx_shrink_sorts(p, m->p_sorts); pctx_shrink_syms(p, m->p_syms);
  p.n_defs = m->p_defs;             p.n_def_params = m->p_def_params;
  p.n_par_dts = m->p_par_dts;       p.n_mono_dts = m->p_mono_dts;
  p.mono_q_head = m->p_mono_dts;    p.n_mono_args = m->p_mono_args;
}
static expected<void, FeErr> pctx_pop_scope(ParserCtx &p, u32 cnt) {
  TermArena &a = *p.arena;
  if (cnt == 0u) { return ok_v(); }
  if (cnt > a.n_scopes) { return err_v(FeErr::SYNTAX); }
  bool keep = (p.global_decls != 0u);
  TRY_VOID(arena_pop_scope(a, cnt, keep));
  if (!keep) { pctx_restore_mark(p, a.scopes + a.n_scopes); }
  return ok_v();
}
static expected<void, FeErr> pctx_reset_assertions(ParserCtx &p) {
  TermArena &a = *p.arena; bool keep = (p.global_decls != 0u);
  if (a.n_scopes > 0u && !keep) { pctx_restore_mark(p, a.scopes); }
  return arena_reset_assertions(a, keep);
}
static expected<void, FeErr> pctx_reset_all(ParserCtx &p) {
  TRY_VOID(arena_reset(*p.arena));
  p.n_sorts = 0u;      p.n_syms = 0u;
  p.n_defs = 0u;       p.n_def_params = 0u;
  p.n_par_dts = 0u;    p.n_mono_dts = 0u;
  p.n_mono_args = 0u;  p.mono_q_head = 0u;
  p.n_par_sorts = 0u;  p.n_par_sort_params = 0u;
  p.n_locs = 0u;       p.global_decls = 0u;
  zero_u32s(p.sort_ht, p.cap_sort_ht);
  zero_u32s(p.sym_ht, p.cap_sym_ht);
  if (p.loc_ht != nullptr) { zero_u32s(p.loc_ht, p.cap_loc_ht); }
  return ok_v();
}
static expected<u32, FeErr> expect_sym_intern(ParserCtx &p) {
  if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
  return str_pool_intern(*p.arena->strs, p.lex.src + p.lex.tok_off, p.lex.tok_len);
}

static optional<u32> pctx_find_sort_idx(ParserCtx const &p, u32 nm) {
  u32 cur = p.sort_ht[pctx_nm_slot(nm, p.cap_sort_ht)];
  while (cur != 0u) {
    u32 i = cur - 1u;
    if (p.sorts[i].name_str == nm) { return optional<u32>::some(i); }
    cur = p.sorts[i].prev;
  }
  return std::nullopt;
}

static optional<u32> pctx_find_loc(ParserCtx const &p, u32 nm) {
  if (p.n_locs == 0u || p.loc_ht == nullptr) { return std::nullopt; }
  u32 cur = p.loc_ht[pctx_nm_slot(nm, p.cap_loc_ht)];
  while (cur != 0u) {
    u32 i = cur - 1u;
    if (p.locs[i].name_str == nm) { return optional<u32>::some(p.locs[i].tid); }
    cur = p.locs[i].prev;
  }
  return std::nullopt;
}

static optional<u32> pctx_find_sym(ParserCtx const &p, u32 nm,
                                   const u32 *args, u32 na, u32 want_ret) {
  u32 fb = CPC_NONE_ID;
  u32 cur = p.sym_ht[pctx_nm_slot(nm, p.cap_sym_ht)];
  while (cur != 0u) {
    u32 i = cur - 1u;
    cur = p.syms[i].prev;
    if (p.syms[i].name_str != nm) { continue; }
    u32 di = p.syms[i].def_idx;
    if (di != CPC_NONE_ID) {
      if (p.defs[di].n_params == na &&
          (want_ret == CPC_NONE_ID || p.defs[di].ret_sort == want_ret)) {
        return optional<u32>::some(i);
      }
      if (fb == CPC_NONE_ID) { fb = i; }
      continue;
    }
    u32 sid = p.syms[i].sym_id;
    u32 ar = sym_arity(p.arena->syms[sid]);
    if (want_ret != CPC_NONE_ID && p.arena->syms[sid].ret_sort != want_ret) { continue; }
    if (ar == na) {
      bool ok = true; u32 j = 0u; u32 po = p.arena->syms[sid].pool_off;
      while (j < na) {
        if (p.arena->nodes[args[j]].sort_id != p.arena->pool[po + j]) { ok = false; break; }
        j = j + 1u;
      }
      if (ok) { return optional<u32>::some(i); }
      if (fb == CPC_NONE_ID) { fb = i; }
    } else if (fb == CPC_NONE_ID) { fb = i; }
  }
  if (fb != CPC_NONE_ID) { return optional<u32>::some(fb); }
  return std::nullopt;
}

static expected<u32, FeErr> parse_u32_cur(ParserCtx const &p) {
  if (p.lex.tok_kind != TK_NUM || p.lex.tok_len == 0u) { return err_u(FeErr::SYNTAX); }
  u64 v = 0ULL; u32 i = 0u;
  while (i < p.lex.tok_len) {
    v = v * 10ULL + static_cast<u64>(p.lex.src[p.lex.tok_off + i] - 48u);
    if (v > 0xFFFFFFFFULL) { return err_u(FeErr::OVERFLOW); }
    i = i + 1u;
  }
  return ok_u(static_cast<u32>(v));
}

/* ========================= Iterative Sort & DT Parser ========================= */

static expected<u32, FeErr> ensure_mono_dt(ParserCtx &p, u32 pi, const u32 *args, u32 na) {
  u32 i = 0u;
  while (i < p.n_mono_dts) {
    if (p.mono_dts[i].par_idx == pi && p.mono_dts[i].n_args == na) {
      bool eq = true; u32 j = 0u;
      while (j < na) {
        if (p.mono_args[p.mono_dts[i].arg_off + j] != args[j]) { eq = false; break; }
        j = j + 1u;
      }
      if (eq) { return ok_u(p.mono_dts[i].dt_sid); }
    }
    i = i + 1u;
  }
  u32 ord = p.arena->next_dt_ord; p.arena->next_dt_ord = ord + 1u;
  TRY(auto dsid, arena_intern_sort(*p.arena, SortKind::DT, ord, 0u));
  u64 nm = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.mono_dts),
                      &p.cap_mono_dts, p.n_mono_dts + 1u, 16ULL);
  u64 ng = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.mono_args),
                      &p.cap_mono_args, p.n_mono_args + na, 4ULL);
  if (nm == 0ULL || ng == 0ULL) { return err_u(FeErr::OOM); }
  p.mono_dts = reinterpret_cast<MonoDt *>(nm); p.mono_args = reinterpret_cast<u32 *>(ng);
  u32 aoff = p.n_mono_args; u32 j = 0u;
  while (j < na) { p.mono_args[aoff + j] = args[j]; j = j + 1u; }
  p.n_mono_args = aoff + na;
  p.mono_dts[p.n_mono_dts].par_idx = pi;    p.mono_dts[p.n_mono_dts].dt_sid = dsid;
  p.mono_dts[p.n_mono_dts].arg_off = aoff;  p.mono_dts[p.n_mono_dts].n_args = na;
  p.n_mono_dts = p.n_mono_dts + 1u;
  return ok_u(dsid);
}

static expected<u32, FeErr> parse_sort_basic(ParserCtx &p) {
  u32 *sf_k = p.scratch + SC_SF_KIND; u32 *sf_e = p.scratch + SC_SF_EXTRA;
  u32 *sf_b = p.scratch + SC_SF_BASE; u32 *sargs = p.scratch + SC_SARGS;
  u32 nf = 0u; u32 na = 0u; u32 val = 0u; u32 n_psav = 0u;
  while (true) {
    u32 tk = lex_next(p.lex); bool hv = false;
    if (tk == TK_SYM) {
      const u8 *sp = p.lex.src + p.lex.tok_off; u32 sl = p.lex.tok_len;
      if (eq4(sp, sl, 'B','o','o','l')) { val = p.arena->sid_bool; hv = true; }
      else if (eq3(sp, sl, 'I','n','t')) { val = p.arena->sid_int; hv = true; }
      else if (eq4(sp, sl, 'R','e','a','l')) { val = p.arena->sid_real; hv = true; }
      else if (eq6(sp, sl, 'S','t','r','i','n','g')) {
        TRY(auto cs, arena_intern_sort(*p.arena, SortKind::CHAR, 0u, 0u));
        TRY(auto ss, arena_intern_sort(*p.arena, SortKind::SEQ, cs, 0u)); val = ss; hv = true;
      } else if (eq6(sp, sl, 'R','e','g','L','a','n')) {
        TRY(auto rs, arena_intern_sort(*p.arena, SortKind::REGLAN, 0u, 0u)); val = rs; hv = true;
      } else {
        TRY(auto nm, str_pool_intern(*p.arena->strs, sp, sl));
        auto idx = pctx_find_sort_idx(p, nm);
        if (!idx.has_value()) { return err_u(FeErr::UNDEF_SYM); }
        u32 sid = p.sorts[idx.value_unchecked()].sort_id;
        if (sid == CPC_NONE_ID) { return err_u(FeErr::TYPE_ERR); }
        val = sid; hv = true;
      }
    } else if (tk == TK_LP) {
      if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
      const u8 *hp = p.lex.src + p.lex.tok_off; u32 hl = p.lex.tok_len;
      if (eq1(hp, hl, '_')) {
        if (lex_next(p.lex) != TK_SYM ||
            !eq6(p.lex.src + p.lex.tok_off, p.lex.tok_len, 'B','i','t','V','e','c')) {
          return err_u(FeErr::SYNTAX);
        }
        lex_next(p.lex); TRY(auto w, parse_u32_cur(p));
        if (lex_next(p.lex) != TK_RP) { return err_u(FeErr::SYNTAX); }
        TRY(auto bs, arena_intern_sort(*p.arena, SortKind::BV, w, 0u)); val = bs; hv = true;
      } else if (eq5(hp, hl, 'A','r','r','a','y') || eq3(hp, hl, 'S','e','q')) {
        if (nf >= 128u) { return err_u(FeErr::DEPTH_LIMIT); }
        sf_k[nf] = eq5(hp, hl, 'A','r','r','a','y') ? SK_ARRAY : SK_SEQ;
        sf_e[nf] = 0u; sf_b[nf] = na; nf = nf + 1u;
      } else {
        TRY(auto nm, str_pool_intern(*p.arena->strs, hp, hl));
        auto sidx = pctx_find_sort_idx(p, nm);
        if (!sidx.has_value() || nf >= 128u) { return err_u(FeErr::UNDEF_SYM); }
        u32 pi = p.sorts[sidx.value_unchecked()].par_idx;
        if (pi == CPC_NONE_ID) { sf_k[nf] = SK_USORT; sf_e[nf] = 0u; }
        else if ((pi & PAR_SORT_BIT) != 0u) {
          sf_k[nf] = SK_PAR_SORT; sf_e[nf] = pi & 0x7FFFFFFFu;
        } else { sf_k[nf] = SK_PAR_DT; sf_e[nf] = pi; }
        sf_b[nf] = na; nf = nf + 1u;
      }
    } else { return err_u(FeErr::SYNTAX); }
    while (hv) {
      if (nf == 0u) { return ok_u(val); }
      if (sf_k[nf - 1u] == SK_PAR_SORT_END) {
        nf = nf - 1u; n_psav = n_psav - 1u;
        SortSav const &sv = p.sort_sav[n_psav];
        pctx_shrink_sorts(p, sv.n_sorts);
        p.lex.pos = sv.pos; p.lex.len = sv.len; p.lex.has_peek = sv.has_peek;
        p.lex.pk_kind = sv.pk_kind; p.lex.pk_off = sv.pk_off; p.lex.pk_len = sv.pk_len;
        continue;
      }
      if (na >= 576u) { return err_u(FeErr::DEPTH_LIMIT); }
      sargs[na] = val; na = na + 1u;
      if (lex_peek(p.lex) != TK_RP) { hv = false; break; }
      lex_next(p.lex); nf = nf - 1u;
      u32 fk = sf_k[nf]; u32 fb = sf_b[nf]; u32 cnt = na - fb;
      if (fk == SK_ARRAY) {
        if (cnt != 2u) { return err_u(FeErr::TYPE_ERR); }
        TRY(auto as, arena_intern_sort(*p.arena, SortKind::ARRAY, sargs[fb], sargs[fb + 1u]));
        val = as;
      } else if (fk == SK_SEQ) {
        if (cnt != 1u) { return err_u(FeErr::TYPE_ERR); }
        TRY(auto qs, arena_intern_sort(*p.arena, SortKind::SEQ, sargs[fb], 0u)); val = qs;
      } else if (fk == SK_PAR_DT) {
        TRY(auto ms, ensure_mono_dt(p, sf_e[nf], sargs + fb, cnt)); val = ms;
      } else if (fk == SK_PAR_SORT) {
        u32 psi = sf_e[nf]; ParSort const &ps = p.par_sorts[psi];
        if (cnt != ps.arity) { return err_u(FeErr::TYPE_ERR); }
        u64 nsv = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.sort_sav),
                             &p.cap_sort_sav, n_psav + 1u, sizeof(SortSav));
        if (nsv == 0ULL) { return err_u(FeErr::OOM); }
        p.sort_sav = reinterpret_cast<SortSav *>(nsv);
        p.sort_sav[n_psav].pos = p.lex.pos; p.sort_sav[n_psav].len = p.lex.len;
        p.sort_sav[n_psav].has_peek = p.lex.has_peek;
        p.sort_sav[n_psav].pk_kind = p.lex.pk_kind;
        p.sort_sav[n_psav].pk_off = p.lex.pk_off; p.sort_sav[n_psav].pk_len = p.lex.pk_len;
        p.sort_sav[n_psav].n_sorts = p.n_sorts; n_psav = n_psav + 1u;
        u32 k = 0u;
        while (k < cnt) {
          TRY_VOID(pctx_push_sort(p, p.par_sort_params[ps.param_off + k],
                                  sargs[fb + k], 0u, CPC_NONE_ID));
          k = k + 1u;
        }
        sf_k[nf] = SK_PAR_SORT_END; sf_b[nf] = fb; nf = nf + 1u;
        p.lex.pos = ps.body_off; p.lex.len = ps.body_off + ps.body_len; p.lex.has_peek = 0u;
        na = fb; hv = false; break;
      } else {
        u32 ord = p.arena->next_usort_ord; p.arena->next_usort_ord = ord + 1u;
        TRY(auto us, arena_intern_sort(*p.arena, SortKind::USORT, ord, 0u)); val = us;
      }
      na = fb;
    }
  }
}

static expected<void, FeErr> parse_dt_ctor_list(ParserCtx &p, u32 dt_sid, bool allow_bare) {
  TRY_VOID(arena_add_dt_word(*p.arena, dt_sid));
  u32 nc_pos = p.arena->n_dt; TRY_VOID(arena_add_dt_word(*p.arena, 0u));
  u32 n_ctors = 0u;
  u32 *dt_arg = p.scratch + SC_SMALL;
  while (lex_peek(p.lex) != TK_RP) {
    u32 n_sel = 0u; u32 cstr = 0u;
    if (allow_bare && lex_peek(p.lex) == TK_SYM) {
      TRY(auto cs, expect_sym_intern(p)); cstr = cs;
    } else {
      if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
      TRY(auto cs, expect_sym_intern(p)); cstr = cs;
      while (lex_peek(p.lex) != TK_RP) {
        if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
        TRY(auto sstr, expect_sym_intern(p)); TRY(auto ssort, parse_sort_basic(p));
        if (lex_next(p.lex) != TK_RP) { return err_v(FeErr::SYNTAX); }
        u64 ns0 = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.sel_s),
                             &p.cap_sel_s, n_sel + 1u, 4ULL);
        u64 ny0 = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.sel_y),
                             &p.cap_sel_y, n_sel + 1u, 4ULL);
        if (ns0 == 0ULL || ny0 == 0ULL) { return err_v(FeErr::OOM); }
        p.sel_s = reinterpret_cast<u32 *>(ns0); p.sel_y = reinterpret_cast<u32 *>(ny0);
        p.sel_s[n_sel] = ssort; dt_arg[0] = dt_sid;
        span<const u32> sa(dt_arg, 1ULL);
        TRY(auto ssym, arena_add_sym(*p.arena, SymKind::SEL, sstr, ssort, sa));
        TRY_VOID(pctx_push_sym(p, sstr, ssym, static_cast<u32>(SymKind::SEL), CPC_NONE_ID));
        p.sel_y[n_sel] = ssym; n_sel = n_sel + 1u;
      }
      lex_next(p.lex);
    }
    span<const u32> ca(p.sel_s, static_cast<u64>(n_sel));
    TRY(auto csym, arena_add_sym(*p.arena, SymKind::CTOR, cstr, dt_sid, ca));
    TRY_VOID(pctx_push_sym(p, cstr, csym, static_cast<u32>(SymKind::CTOR), CPC_NONE_ID));
    TRY_VOID(arena_add_dt_word(*p.arena, csym)); TRY_VOID(arena_add_dt_word(*p.arena, n_sel));
    u32 j = 0u;
    while (j < n_sel) { TRY_VOID(arena_add_dt_word(*p.arena, p.sel_y[j])); j = j + 1u; }
    n_ctors = n_ctors + 1u;
  }
  lex_next(p.lex); p.arena->dt_words[nc_pos] = n_ctors; return ok_v();
}

static expected<void, FeErr> parse_dt_ctors(ParserCtx &p, u32 dt_sid) {
  if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
  return parse_dt_ctor_list(p, dt_sid, false);
}

static expected<void, FeErr> drain_mono_dts(ParserCtx &p) {
  while (p.mono_q_head < p.n_mono_dts) {
    u32 qi = p.mono_q_head; p.mono_q_head = qi + 1u;
    u32 pi = p.mono_dts[qi].par_idx; u32 dsid = p.mono_dts[qi].dt_sid;
    u32 aoff = p.mono_dts[qi].arg_off; u32 na = p.mono_dts[qi].n_args;
    u32 sv_pos = p.lex.pos; u32 sv_len = p.lex.len; u32 sv_hp = p.lex.has_peek;
    u32 sv_pkk = p.lex.pk_kind; u32 sv_pko = p.lex.pk_off; u32 sv_pkl = p.lex.pk_len;
    u32 smark = p.n_sorts;
    p.lex.pos = p.par_dts[pi].body_off;
    p.lex.len = p.par_dts[pi].body_off + p.par_dts[pi].body_len;
    p.lex.has_peek = 0u;
    FeErr err = FeErr::OK;
    if (lex_next(p.lex) != TK_LP || lex_next(p.lex) != TK_SYM || lex_next(p.lex) != TK_LP) {
      err = FeErr::SYNTAX;
    } else {
      u32 idx = 0u;
      while (lex_peek(p.lex) != TK_RP) {
        if (lex_next(p.lex) != TK_SYM || idx >= na) { err = FeErr::SYNTAX; break; }
        auto ts = str_pool_intern(*p.arena->strs, p.lex.src + p.lex.tok_off, p.lex.tok_len);
        if (!ts.is_ok()) { err = ts.error_unchecked(); break; }
        auto ps = pctx_push_sort(p, ts.value_unchecked(), p.mono_args[aoff + idx], 0u, CPC_NONE_ID);
        if (!ps.is_ok()) { err = ps.error_unchecked(); break; }
        idx = idx + 1u;
      }
      if (err == FeErr::OK) {
        lex_next(p.lex);
        auto cr = parse_dt_ctors(p, dsid);
        if (!cr.is_ok()) { err = cr.error_unchecked(); }
      }
    }
    p.lex.pos = sv_pos; p.lex.len = sv_len; p.lex.has_peek = sv_hp;
    p.lex.pk_kind = sv_pkk; p.lex.pk_off = sv_pko; p.lex.pk_len = sv_pkl;
    pctx_shrink_sorts(p, smark);
    if (err != FeErr::OK) { return err_v(err); }
  }
  return ok_v();
}

static expected<u32, FeErr> parse_sort(ParserCtx &p) {
  TRY(auto sid, parse_sort_basic(p));
  TRY_VOID(drain_mono_dts(p));
  return ok_u(sid);
}

/* ========================= Literals & Builtins ========================= */

static expected<void, FeErr> ensure_tmp_limbs(ParserCtx &p, u32 want) {
  if (want <= p.cap_tmp_limbs) { return ok_v(); }
  u32 max_limbs = (CPC_MAX_BV_WIDTH + 63u) / 64u;
  if (want > max_limbs) { return err_v(FeErr::OVERFLOW); }
  u64 np = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.tmp_limbs),
                      &p.cap_tmp_limbs, want, 8ULL);
  if (np == 0ULL) { return err_v(FeErr::OOM); }
  p.tmp_limbs = reinterpret_cast<u64 *>(np);
  return ok_v();
}

static expected<u32, FeErr> parse_dec_limbs(ParserCtx &p, u32 off, u32 len, u32 min_w) {
  if (min_w > p.cap_tmp_limbs) { return err_u(FeErr::OVERFLOW); }
  u32 nl = min_w; u32 i = 0u;
  while (i < nl) { p.tmp_limbs[i] = 0ULL; i = i + 1u; }
  i = 0u;
  while (i < len) {
    u64 carry = static_cast<u64>(p.lex.src[off + i] - 48u); u32 j = 0u;
    while (j < nl) {
      u64 p0 = (p.tmp_limbs[j] & 0xFFFFFFFFULL) * 10ULL + carry;
      u64 p1 = (p.tmp_limbs[j] >> 32) * 10ULL + (p0 >> 32);
      p.tmp_limbs[j] = (p0 & 0xFFFFFFFFULL) | (p1 << 32);
      carry = p1 >> 32; j = j + 1u;
    }
    if (carry != 0ULL && min_w == 0u) {
      if (nl >= p.cap_tmp_limbs) { return err_u(FeErr::OVERFLOW); }
      p.tmp_limbs[nl] = carry; nl = nl + 1u;
    }
    i = i + 1u;
  }
  return ok_u(nl);
}

static expected<u32, FeErr> parse_num_lit(ParserCtx &p, u32 off, u32 len) {
  TRY(auto nl, parse_dec_limbs(p, off, len, 0u));
  span<const u64> ls(p.tmp_limbs, static_cast<u64>(nl));
  return arena_mk_int_lit(*p.arena, false, ls);
}

static expected<u32, FeErr> mul10_add_limb(u64 *limbs, u32 nl, u32 cap, u64 dig) {
  u64 carry = dig; u32 j = 0u;
  while (j < nl) {
    u64 p0 = (limbs[j] & 0xFFFFFFFFULL) * 10ULL + carry;
    u64 p1 = (limbs[j] >> 32) * 10ULL + (p0 >> 32);
    limbs[j] = (p0 & 0xFFFFFFFFULL) | (p1 << 32);
    carry = p1 >> 32; j = j + 1u;
  }
  if (carry != 0ULL) {
    if (nl >= cap) { return err_u(FeErr::OVERFLOW); }
    limbs[nl] = carry; nl = nl + 1u;
  }
  return ok_u(nl);
}

static expected<u32, FeErr> parse_dec_lit(ParserCtx &p, u32 off, u32 len) {
  u32 half = (p.cap_tmp_limbs < 256u ? p.cap_tmp_limbs : 256u) / 2u;
  u64 *num_l = p.tmp_limbs;
  u64 *den_l = p.tmp_limbs + half;
  u32 n_num = 0u; u32 frac = 0u; bool dot = false; u32 i = 0u;
  while (i < len) {
    u8 c = p.lex.src[off + i];
    if (c == 46u) {
      if (dot) { return err_u(FeErr::SYNTAX); }
      dot = true;
    } else if (is_dig(c)) {
      TRY(auto nn, mul10_add_limb(num_l, n_num, half, static_cast<u64>(c - 48u)));
      n_num = nn;
      if (dot) { frac = frac + 1u; }
    } else {
      return err_u(FeErr::SYNTAX);
    }
    i = i + 1u;
  }
  if (n_num == 0u) {
    return arena_mk_real_lit(*p.arena, false, 0ULL, 1ULL);
  }
  den_l[0] = 1ULL; u32 n_den = 1u; u32 k = 0u;
  while (k < frac) {
    TRY(auto nd, mul10_add_limb(den_l, n_den, half, 0ULL));
    n_den = nd; k = k + 1u;
  }
  return arena_mk_real_lit_limbs(*p.arena, false,
                                 span<const u64>(num_l, static_cast<u64>(n_num)),
                                 span<const u64>(den_l, static_cast<u64>(n_den)));
}

static expected<u32, FeErr> parse_bv_radix(ParserCtx &p, u32 off, u32 len, bool is_hex) {
  if (len == 0u) { return err_u(FeErr::SYNTAX); }
  u32 w = is_hex ? (len * 4u) : len;
  u32 want = (w + 63u) / 64u;
  TRY_VOID(ensure_tmp_limbs(p, want));
  u32 i = 0u;
  while (i < want) { p.tmp_limbs[i] = 0ULL; i = i + 1u; }
  i = 0u;
  while (i < len) {
    u8 c = p.lex.src[off + (len - 1u - i)];
    if (is_hex) {
      u64 nib = 0ULL;
      if (c >= 48u && c <= 57u) { nib = static_cast<u64>(c - 48u); }
      else if (c >= 97u && c <= 102u) { nib = static_cast<u64>(c - 87u); }
      else if (c >= 65u && c <= 70u) { nib = static_cast<u64>(c - 55u); }
      else { return err_u(FeErr::SYNTAX); }
      u32 b = i * 4u;
      p.tmp_limbs[b >> 6] = p.tmp_limbs[b >> 6] | (nib << static_cast<u64>(b & 63u));
    } else if (c == 49u) {
      p.tmp_limbs[i >> 6] = p.tmp_limbs[i >> 6] | (1ULL << static_cast<u64>(i & 63u));
    } else if (c != 48u) { return err_u(FeErr::SYNTAX); }
    i = i + 1u;
  }
  span<const u64> ls(p.tmp_limbs, static_cast<u64>(want));
  return arena_mk_bv_lit(*p.arena, w, ls);
}

static expected<u32, FeErr> promote_real(ParserCtx &p, u32 tid) {
  TermArena &a = *p.arena;
  if (a.nodes[tid].sort_id == a.sid_real) { return ok_u(tid); }
  if (a.nodes[tid].sort_id == a.sid_int) {
    NodeOp op = node_op(a.nodes[tid]);
    if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG) {
      u32 nl = a.nodes[tid].a1;
      if (nl <= 1u) {
        u64 mag = (nl == 0u) ? 0ULL : a.lits[a.nodes[tid].a0];
        return arena_mk_real_lit(a, op == NodeOp::INT_NEG, mag, 1ULL);
      }
      if (nl + 1u <= p.cap_tmp_limbs) {
        p.tmp_limbs[0] = 1ULL;
        u32 loff = a.nodes[tid].a0; u32 k = 0u;
        while (k < nl) { p.tmp_limbs[1u + k] = a.lits[loff + k]; k = k + 1u; }
        return arena_mk_real_lit_limbs(a, op == NodeOp::INT_NEG,
                                       span<const u64>(p.tmp_limbs + 1ULL, static_cast<u64>(nl)),
                                       span<const u64>(p.tmp_limbs, 1ULL));
      }
    }
    return arena_mk_unary(a, NodeOp::TO_REAL, tid, a.sid_real);
  }
  return err_u(FeErr::TYPE_ERR);
}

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

end

#guard sd_parser_fns.length > 0
#guard (sd_parser_fns.map Fn.name).eraseDups.length == sd_parser_fns.length

end LeanQbe.T.Examples.Sundance.Src.Parser
