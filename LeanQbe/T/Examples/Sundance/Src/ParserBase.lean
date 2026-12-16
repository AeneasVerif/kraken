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
# Sundance Parser Base: Headers, `CPC1` Loader, Lexer & Sort/Literal Core

Base helpers for `LeanQbe.T.Examples.Sundance.Src.Parser`: exports `sundance_parser.hpp`,
internal `sundance_parser_base.hpp`, `load_prob_bytes`, SMT-LIB2 lexer, `ParserCtx`
lifecycle/tables, sort/datatype parsing, and numeric/bit-vector literal helpers.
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

cpp0_header! "sundance_parser_base.hpp" "
#ifndef SUNDANCE_PARSER_BASE_HPP
#define SUNDANCE_PARSER_BASE_HPP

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

u32 lex_scan(SmtLex &lx, bool to_peek);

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

expected<void, FeErr> skip_balanced(SmtLex &lx, u32 depth);
void pctx_free(ParserCtx &p);
expected<void, FeErr> pctx_init(ParserCtx &p, TermArena &a, const u8 *src, u32 len);
expected<void, FeErr> pctx_push_sort(ParserCtx &p, u32 nm, u32 sid, u32 ar, u32 pi);
expected<void, FeErr> pctx_push_sym(ParserCtx &p, u32 nm, u32 sid, u32 k, u32 di);
expected<void, FeErr> pctx_push_loc(ParserCtx &p, u32 nm, u32 tid);
void pctx_shrink_locs(ParserCtx &p, u32 tgt);
expected<void, FeErr> pctx_add_def0(ParserCtx &p, u32 fstr, u32 rsort, u32 body_tid);
expected<void, FeErr> pctx_push_scope_one(ParserCtx &p);
expected<void, FeErr> pctx_pop_scope(ParserCtx &p, u32 cnt);
expected<void, FeErr> pctx_reset_assertions(ParserCtx &p);
expected<void, FeErr> pctx_reset_all(ParserCtx &p);
expected<u32, FeErr> expect_sym_intern(ParserCtx &p);
optional<u32> pctx_find_sort_idx(ParserCtx const &p, u32 nm);
optional<u32> pctx_find_loc(ParserCtx const &p, u32 nm);
optional<u32> pctx_find_sym(ParserCtx const &p, u32 nm, const u32 *args,
                            u32 na, u32 want_ret);
expected<u32, FeErr> parse_u32_cur(ParserCtx const &p);
expected<void, FeErr> parse_dt_ctor_list(ParserCtx &p, u32 dt_sid, bool allow_bare);
expected<void, FeErr> parse_dt_ctors(ParserCtx &p, u32 dt_sid);
expected<void, FeErr> drain_mono_dts(ParserCtx &p);
expected<u32, FeErr> parse_sort(ParserCtx &p);
expected<void, FeErr> ensure_tmp_limbs(ParserCtx &p, u32 want);
expected<u32, FeErr> parse_dec_limbs(ParserCtx &p, u32 off, u32 len, u32 min_w);
expected<u32, FeErr> parse_num_lit(ParserCtx &p, u32 off, u32 len);
expected<u32, FeErr> parse_dec_lit(ParserCtx &p, u32 off, u32 len);
expected<u32, FeErr> parse_bv_radix(ParserCtx &p, u32 off, u32 len, bool is_hex);
expected<u32, FeErr> promote_real(ParserCtx &p, u32 tid);

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) sd_parser_base "
#include \"sundance_parser_base.hpp\"

namespace sundance {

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
      if (a0 >= i || a1 != 0u) { return err_v(FeErr::BAD_CPC1); }
    } else if (ar == 2u) {
      if (op == static_cast<u32>(NodeOp::DT_TESTER)) {
        if (a0 >= nsy || a1 >= i ||
            (a.syms[a0].kind_arity & 0xFFu) != static_cast<u32>(SymKind::CTOR) ||
            a.syms[a0].ret_sort != a.nodes[a1].sort_id) {
          return err_v(FeErr::BAD_CPC1);
        }
      } else if (a0 >= i || a1 >= i) { return err_v(FeErr::BAD_CPC1); }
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

u32 lex_scan(SmtLex &lx, bool to_peek) {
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

expected<void, FeErr> skip_balanced(SmtLex &lx, u32 depth) {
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

void pctx_free(ParserCtx &p) {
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

expected<void, FeErr> pctx_init(ParserCtx &p, TermArena &a, const u8 *src, u32 len) {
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

expected<void, FeErr> pctx_push_sort(ParserCtx &p, u32 nm, u32 sid, u32 ar, u32 pi) {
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
expected<void, FeErr> pctx_push_sym(ParserCtx &p, u32 nm, u32 sid, u32 k, u32 di) {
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
expected<void, FeErr> pctx_push_loc(ParserCtx &p, u32 nm, u32 tid) {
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
void pctx_shrink_locs(ParserCtx &p, u32 tgt) {
  while (p.n_locs > tgt) {
    p.n_locs = p.n_locs - 1u;
    p.loc_ht[pctx_nm_slot(p.locs[p.n_locs].name_str, p.cap_loc_ht)] = p.locs[p.n_locs].prev;
  }
}
expected<void, FeErr> pctx_add_def0(ParserCtx &p, u32 fstr, u32 rsort, u32 body_tid) {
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
expected<void, FeErr> pctx_push_scope_one(ParserCtx &p) {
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
expected<void, FeErr> pctx_pop_scope(ParserCtx &p, u32 cnt) {
  TermArena &a = *p.arena;
  if (cnt == 0u) { return ok_v(); }
  if (cnt > a.n_scopes) { return err_v(FeErr::SYNTAX); }
  bool keep = (p.global_decls != 0u);
  TRY_VOID(arena_pop_scope(a, cnt, keep));
  if (!keep) { pctx_restore_mark(p, a.scopes + a.n_scopes); }
  return ok_v();
}
expected<void, FeErr> pctx_reset_assertions(ParserCtx &p) {
  TermArena &a = *p.arena; bool keep = (p.global_decls != 0u);
  if (a.n_scopes > 0u && !keep) { pctx_restore_mark(p, a.scopes); }
  return arena_reset_assertions(a, keep);
}
expected<void, FeErr> pctx_reset_all(ParserCtx &p) {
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
expected<u32, FeErr> expect_sym_intern(ParserCtx &p) {
  if (lex_next(p.lex) != TK_SYM) { return err_u(FeErr::SYNTAX); }
  return str_pool_intern(*p.arena->strs, p.lex.src + p.lex.tok_off, p.lex.tok_len);
}

optional<u32> pctx_find_sort_idx(ParserCtx const &p, u32 nm) {
  u32 cur = p.sort_ht[pctx_nm_slot(nm, p.cap_sort_ht)];
  while (cur != 0u) {
    u32 i = cur - 1u;
    if (p.sorts[i].name_str == nm) { return optional<u32>::some(i); }
    cur = p.sorts[i].prev;
  }
  return std::nullopt;
}

optional<u32> pctx_find_loc(ParserCtx const &p, u32 nm) {
  if (p.n_locs == 0u || p.loc_ht == nullptr) { return std::nullopt; }
  u32 cur = p.loc_ht[pctx_nm_slot(nm, p.cap_loc_ht)];
  while (cur != 0u) {
    u32 i = cur - 1u;
    if (p.locs[i].name_str == nm) { return optional<u32>::some(p.locs[i].tid); }
    cur = p.locs[i].prev;
  }
  return std::nullopt;
}

optional<u32> pctx_find_sym(ParserCtx const &p, u32 nm,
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

expected<u32, FeErr> parse_u32_cur(ParserCtx const &p) {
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

expected<void, FeErr> parse_dt_ctor_list(ParserCtx &p, u32 dt_sid, bool allow_bare) {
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

expected<void, FeErr> parse_dt_ctors(ParserCtx &p, u32 dt_sid) {
  if (lex_next(p.lex) != TK_LP) { return err_v(FeErr::SYNTAX); }
  return parse_dt_ctor_list(p, dt_sid, false);
}

expected<void, FeErr> drain_mono_dts(ParserCtx &p) {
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

expected<u32, FeErr> parse_sort(ParserCtx &p) {
  TRY(auto sid, parse_sort_basic(p));
  TRY_VOID(drain_mono_dts(p));
  return ok_u(sid);
}

/* ========================= Literals & Builtins ========================= */

expected<void, FeErr> ensure_tmp_limbs(ParserCtx &p, u32 want) {
  if (want <= p.cap_tmp_limbs) { return ok_v(); }
  u32 max_limbs = (CPC_MAX_BV_WIDTH + 63u) / 64u;
  if (want > max_limbs) { return err_v(FeErr::OVERFLOW); }
  u64 np = grow_pages(p.arena->bump->heap, reinterpret_cast<u64>(p.tmp_limbs),
                      &p.cap_tmp_limbs, want, 8ULL);
  if (np == 0ULL) { return err_v(FeErr::OOM); }
  p.tmp_limbs = reinterpret_cast<u64 *>(np);
  return ok_v();
}

expected<u32, FeErr> parse_dec_limbs(ParserCtx &p, u32 off, u32 len, u32 min_w) {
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

expected<u32, FeErr> parse_num_lit(ParserCtx &p, u32 off, u32 len) {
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

expected<u32, FeErr> parse_dec_lit(ParserCtx &p, u32 off, u32 len) {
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

expected<u32, FeErr> parse_bv_radix(ParserCtx &p, u32 off, u32 len, bool is_hex) {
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

expected<u32, FeErr> promote_real(ParserCtx &p, u32 tid) {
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


} // namespace sundance
"

end

end LeanQbe.T.Examples.Sundance.Src.Parser
