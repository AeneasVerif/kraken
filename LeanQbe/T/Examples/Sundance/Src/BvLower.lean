/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.BvLower`: `C0++` SMT-LIB2 `CPC1` BitVec -> `Bitblast` `BVP1(32)` Desugarer

Iterative, non-recursive (`checkAcyclic == true`), zero-allocation `C0++` translator lowering all
47 `Cpc.Wire.Opcodes.NodeOp` BitVec operators (`0x0040..0x006E`) plus Core Boolean/equality/ITE
connectives (`0x0000..0x000F`, `0x0029..0x002C`, `0x0090`) from binary `CPC1` `PROB` DAGs into the
32 verified `Bitblast` `BVP1(32)` AIG/BV operators (`0..31`), preserving exact SMT-LIB 2.6 total
division semantics (`bvudiv x 0 = allOnes`, `bvurem x 0 = x`, `bvsdiv`, `bvsrem`, `bvsmod`).

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports; private
`import LeanQbe.T.Frontend.C0.Cpp.Elab` per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.BvLower

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 1. Shared `CPC1` / `CPCP` / `BVP1` Wire Header (`sundance_bv_types.hpp`) -/

cpp0_header! "sundance_bv_types.hpp" "
#ifndef SUNDANCE_BV_TYPES_HPP
#define SUNDANCE_BV_TYPES_HPP

namespace sundance::bv {

// CRITICAL DISAMBIGUATION RULE: BOTH 32-bit Bitblast and 64-bit GrindCheckers.BvPoly use
// 0x31505642 (\"BVP1\")! NEVER sniff payload magic bytes; ALWAYS dispatch strictly by
// StepHdr::opc (STEP_OP_SUB_BVP = 0x0085 vs STEP_OP_SUB_ART = 0x0088).
static constexpr u32 CPC_PROB_MAGIC   = 0x31435043u; // \"CPC1\" LE
static constexpr u32 CPC_CERT_MAGIC   = 0x50435043u; // \"CPCP\" LE
static constexpr u32 CPC_WIRE_VERSION = 1u;
static constexpr u32 CPC_NONE_ID      = 0xFFFFFFFFu;
static constexpr u32 BVP_WIRE_MAGIC   = 0x31505642u; // \"BVP1\" LE
static constexpr u32 BVP_WIRE_VERSION = 1u;
static constexpr u32 BVMD_MODEL_MAGIC = 0x444D5642u; // \"BVMD\" LE
static constexpr u32 SATM_MODEL_MAGIC = 0x4D544153u; // \"SATM\" LE
static constexpr u32 MAX_BV_WIDTH     = 0x0FFFFFFFu; // < 2^28

static constexpr u32 STEP_OP_ASSUME   = 0x0001u;
static constexpr u32 STEP_OP_SUB_LRAT = 0x0083u;
static constexpr u32 STEP_OP_SUB_BVP  = 0x0085u;
static constexpr u32 STEP_OP_SUB_ART  = 0x0088u;

static constexpr u32 SORT_BOOL = 0u;
static constexpr u32 SORT_INT  = 1u;
static constexpr u32 SORT_REAL = 2u;
static constexpr u32 SORT_BV   = 3u;

static constexpr u32 AR_INLINE0 = 0u;
static constexpr u32 AR_INLINE1 = 1u;
static constexpr u32 AR_INLINE2 = 2u;
static constexpr u32 AR_POOLED  = 3u;
static constexpr u32 AR_LITERAL = 4u;
static constexpr u32 AR_SYMREF  = 5u;
static constexpr u32 AR_SYMAPP  = 6u;

static constexpr u32 NOP_SYM_REF    = 0x0000u;
static constexpr u32 NOP_SYM_APP    = 0x0001u;
static constexpr u32 NOP_BOOL_TRUE  = 0x0002u;
static constexpr u32 NOP_BOOL_FALSE = 0x0003u;
static constexpr u32 NOP_INT_POS    = 0x0004u;
static constexpr u32 NOP_INT_NEG    = 0x0005u;
static constexpr u32 NOP_BV_LIT     = 0x0006u;
static constexpr u32 NOP_NOT        = 0x0008u;
static constexpr u32 NOP_AND        = 0x0009u;
static constexpr u32 NOP_OR         = 0x000Au;
static constexpr u32 NOP_XOR        = 0x000Bu;
static constexpr u32 NOP_IMPLIES    = 0x000Cu;
static constexpr u32 NOP_EQ         = 0x000Du;
static constexpr u32 NOP_DISTINCT   = 0x000Eu;
static constexpr u32 NOP_ITE        = 0x000Fu;
static constexpr u32 NOP_INT_LE     = 0x0029u;
static constexpr u32 NOP_INT_LT     = 0x002Au;
static constexpr u32 NOP_INT_GE     = 0x002Bu;
static constexpr u32 NOP_INT_GT     = 0x002Cu;
static constexpr u32 NOP_PURIFY     = 0x0090u;

// All 47 Cpc.Wire.Opcodes.NodeOp BitVec operators (0x0040..0x006E)
static constexpr u32 NOP_BVNOT      = 0x0040u;
static constexpr u32 NOP_BVNEG      = 0x0041u;
static constexpr u32 NOP_BVNEGO     = 0x0042u;
static constexpr u32 NOP_BVAND      = 0x0043u;
static constexpr u32 NOP_BVOR       = 0x0044u;
static constexpr u32 NOP_BVXOR      = 0x0045u;
static constexpr u32 NOP_BVNAND     = 0x0046u;
static constexpr u32 NOP_BVNOR      = 0x0047u;
static constexpr u32 NOP_BVXNOR     = 0x0048u;
static constexpr u32 NOP_BVADD      = 0x0049u;
static constexpr u32 NOP_BVSUB      = 0x004Au;
static constexpr u32 NOP_BVMUL      = 0x004Bu;
static constexpr u32 NOP_BVUDIV     = 0x004Cu;
static constexpr u32 NOP_BVUREM     = 0x004Du;
static constexpr u32 NOP_BVSDIV     = 0x004Eu;
static constexpr u32 NOP_BVSREM     = 0x004Fu;
static constexpr u32 NOP_BVSMOD     = 0x0050u;
static constexpr u32 NOP_BVSHL      = 0x0051u;
static constexpr u32 NOP_BVLSHR     = 0x0052u;
static constexpr u32 NOP_BVASHR     = 0x0053u;
static constexpr u32 NOP_BVCOMP     = 0x0054u;
static constexpr u32 NOP_BVCONCAT   = 0x0055u;
static constexpr u32 NOP_BVEXTRACT  = 0x0056u;
static constexpr u32 NOP_BVZEROEXT  = 0x0057u;
static constexpr u32 NOP_BVSIGNEXT  = 0x0058u;
static constexpr u32 NOP_BVREPEAT   = 0x0059u;
static constexpr u32 NOP_BVROTL     = 0x005Au;
static constexpr u32 NOP_BVROTR     = 0x005Bu;
static constexpr u32 NOP_BVULT      = 0x005Cu;
static constexpr u32 NOP_BVULE      = 0x005Du;
static constexpr u32 NOP_BVUGT      = 0x005Eu;
static constexpr u32 NOP_BVUGE      = 0x005Fu;
static constexpr u32 NOP_BVSLT      = 0x0060u;
static constexpr u32 NOP_BVSLE      = 0x0061u;
static constexpr u32 NOP_BVSGT      = 0x0062u;
static constexpr u32 NOP_BVSGE      = 0x0063u;
static constexpr u32 NOP_BVUADDO    = 0x0064u;
static constexpr u32 NOP_BVSADDO    = 0x0065u;
static constexpr u32 NOP_BVUMULO    = 0x0066u;
static constexpr u32 NOP_BVSMULO    = 0x0067u;
static constexpr u32 NOP_BVUSUBO    = 0x0068u;
static constexpr u32 NOP_BVSSUBO    = 0x0069u;
static constexpr u32 NOP_BVSDIVO    = 0x006Au;
static constexpr u32 NOP_INT_TO_BV  = 0x006Bu;
static constexpr u32 NOP_UBV_TO_INT = 0x006Cu;
static constexpr u32 NOP_SBV_TO_INT = 0x006Du;
static constexpr u32 NOP_BVSIZE     = 0x006Eu;

// All 32 verified Bitblast BVP1_32 opcodes (0..31)
static constexpr u32 BB_OP_VAR       = 0u;
static constexpr u32 BB_OP_CONST     = 1u;
static constexpr u32 BB_OP_EXTRACT   = 2u;
static constexpr u32 BB_OP_AND       = 3u;
static constexpr u32 BB_OP_OR        = 4u;
static constexpr u32 BB_OP_XOR       = 5u;
static constexpr u32 BB_OP_ADD       = 6u;
static constexpr u32 BB_OP_MUL       = 7u;
static constexpr u32 BB_OP_UDIV      = 8u;
static constexpr u32 BB_OP_UMOD      = 9u;
static constexpr u32 BB_OP_NOT       = 10u;
static constexpr u32 BB_OP_ROTL      = 11u;
static constexpr u32 BB_OP_ROTR      = 12u;
static constexpr u32 BB_OP_ASHRC     = 13u;
static constexpr u32 BB_OP_REVERSE   = 14u;
static constexpr u32 BB_OP_CLZ       = 15u;
static constexpr u32 BB_OP_CPOP      = 16u;
static constexpr u32 BB_OP_APPEND    = 17u;
static constexpr u32 BB_OP_REPLICATE = 18u;
static constexpr u32 BB_OP_SHL       = 19u;
static constexpr u32 BB_OP_USHR      = 20u;
static constexpr u32 BB_OP_ASHR      = 21u;
static constexpr u32 BB_OP_EQ        = 22u;
static constexpr u32 BB_OP_ULT       = 23u;
static constexpr u32 BB_OP_GETLSBD   = 24u;
static constexpr u32 BB_OP_BCONST    = 25u;
static constexpr u32 BB_OP_BNOT      = 26u;
static constexpr u32 BB_OP_GATE_AND  = 27u;
static constexpr u32 BB_OP_GATE_XOR  = 28u;
static constexpr u32 BB_OP_GATE_BEQ  = 29u;
static constexpr u32 BB_OP_GATE_OR   = 30u;
static constexpr u32 BB_OP_ITE       = 31u;

struct SortRec { u32 self; u32 kind; u32 a; u32 b; };
struct SymRec  { u32 self; u32 kind_arity; u32 ret_sort; u32 pool_off; };
struct NodeRec { u32 a0; u32 a1; u32 op_ar; u32 sort_id; };
struct StepHdr { u32 opc_flags; u32 concl; u32 n_prem; u32 n_arg; };

static_assert(sizeof(SortRec) == 16, \"SortRec must be 16 bytes\");
static_assert(sizeof(SymRec) == 16, \"SymRec must be 16 bytes\");
static_assert(sizeof(NodeRec) == 16, \"NodeRec must be 16 bytes\");
static_assert(sizeof(StepHdr) == 16, \"StepHdr must be 16 bytes\");

static inline u64 align8_u64(u64 x) { return (x + 7ULL) & ~7ULL; }

static inline u32 read_u32_le(const u8 *base, u64 byte_off) {
  const u8 *p = base + byte_off;
  return static_cast<u32>(p[0]) | (static_cast<u32>(p[1]) << 8) |
         (static_cast<u32>(p[2]) << 16) | (static_cast<u32>(p[3]) << 24);
}

static inline u64 read_u64_le(const u8 *base, u64 byte_off) {
  return static_cast<u64>(read_u32_le(base, byte_off)) |
         (static_cast<u64>(read_u32_le(base, byte_off + 4ULL)) << 32);
}

static inline void write_u32_le(u8 *base, u64 byte_off, u32 val) {
  u8 *p = base + byte_off;
  p[0] = static_cast<u8>(val & 0xFFu);
  p[1] = static_cast<u8>((val >> 8) & 0xFFu);
  p[2] = static_cast<u8>((val >> 16) & 0xFFu);
  p[3] = static_cast<u8>((val >> 24) & 0xFFu);
}

static inline void write_u64_le(u8 *base, u64 byte_off, u64 val) {
  write_u32_le(base, byte_off, static_cast<u32>(val & 0xFFFFFFFFULL));
  write_u32_le(base, byte_off + 4ULL, static_cast<u32>(val >> 32));
}

struct ProbView {
  const u8 *base;
  u64 len;
  u32 n_sorts;
  u32 n_syms;
  u32 n_nodes;
  u32 n_pool;
  u32 n_lit;
  u32 n_asserts;
  u32 n_lemmas;
  u32 n_dt;
  u64 sort_off;
  u64 sym_off;
  u64 node_off;
  u64 pool_off;
  u64 lit_off;
  u64 assert_off;
  u64 total_bytes;

  inline u32 sort_self(u32 idx) const {
    return read_u32_le(base, sort_off + static_cast<u64>(idx) * 16ULL);
  }
  inline u32 sort_kind(u32 idx) const {
    return read_u32_le(base, sort_off + static_cast<u64>(idx) * 16ULL + 4ULL);
  }
  inline u32 sort_a(u32 idx) const {
    return read_u32_le(base, sort_off + static_cast<u64>(idx) * 16ULL + 8ULL);
  }
  inline u32 sort_b(u32 idx) const {
    return read_u32_le(base, sort_off + static_cast<u64>(idx) * 16ULL + 12ULL);
  }
  inline u32 node_a0(u32 idx) const {
    return read_u32_le(base, node_off + static_cast<u64>(idx) * 16ULL);
  }
  inline u32 node_a1(u32 idx) const {
    return read_u32_le(base, node_off + static_cast<u64>(idx) * 16ULL + 4ULL);
  }
  inline u32 node_op_ar(u32 idx) const {
    return read_u32_le(base, node_off + static_cast<u64>(idx) * 16ULL + 8ULL);
  }
  inline u32 node_op(u32 idx) const { return node_op_ar(idx) & 0xFFFFu; }
  inline u32 node_ar(u32 idx) const { return node_op_ar(idx) >> 16; }
  inline u32 node_sort(u32 idx) const {
    return read_u32_le(base, node_off + static_cast<u64>(idx) * 16ULL + 12ULL);
  }
  inline u32 node_sort_kind(u32 idx) const { return sort_kind(node_sort(idx)); }
  inline u32 node_bv_width(u32 idx) const { return sort_a(node_sort(idx)); }
  inline u32 get_pool(u32 idx) const {
    return read_u32_le(base, pool_off + static_cast<u64>(idx) * 4ULL);
  }
  inline u64 get_lit(u32 idx) const {
    return read_u64_le(base, lit_off + static_cast<u64>(idx) * 8ULL);
  }
  inline u32 get_assert(u32 idx) const {
    return read_u32_le(base, assert_off + static_cast<u64>(idx) * 4ULL);
  }
  inline u32 child_count(u32 idx) const {
    u32 ar = node_ar(idx);
    if (ar == AR_INLINE1) { return 1u; }
    if (ar == AR_INLINE2) { return 2u; }
    if (ar == AR_POOLED)  { return node_a1(idx); }
    if (ar == AR_SYMAPP)  { return (node_a1(idx) >= 1u) ? (node_a1(idx) - 1u) : 0u; }
    return 0u;
  }
  inline u32 child_at(u32 idx, u32 k) const {
    u32 ar = node_ar(idx);
    if (ar == AR_INLINE1) { return node_a0(idx); }
    if (ar == AR_INLINE2) { return (k == 0u) ? node_a0(idx) : node_a1(idx); }
    if (ar == AR_POOLED)  { return get_pool(node_a0(idx) + k); }
    if (ar == AR_SYMAPP)  { return get_pool(node_a0(idx) + 1u + k); }
    return CPC_NONE_ID;
  }
};

static inline bool parse_and_validate_prob(const u8 *prob_ptr, u64 prob_len, ProbView &pv) {
  if (prob_ptr == nullptr || prob_len < 64ULL) { return false; }
  if (read_u32_le(prob_ptr, 0ULL) != CPC_PROB_MAGIC) { return false; }
  if (read_u32_le(prob_ptr, 4ULL) != CPC_WIRE_VERSION) { return false; }
  if (read_u32_le(prob_ptr, 48ULL) != 0u || read_u32_le(prob_ptr, 52ULL) != 0u ||
      read_u32_le(prob_ptr, 56ULL) != 0u || read_u32_le(prob_ptr, 60ULL) != 0u) {
    return false;
  }
  u32 n_sorts   = read_u32_le(prob_ptr, 8ULL);
  u32 n_syms    = read_u32_le(prob_ptr, 12ULL);
  u32 n_nodes   = read_u32_le(prob_ptr, 16ULL);
  u32 n_pool    = read_u32_le(prob_ptr, 20ULL);
  u32 n_lit     = read_u32_le(prob_ptr, 24ULL);
  u32 n_asserts = read_u32_le(prob_ptr, 28ULL);
  u32 n_lemmas  = read_u32_le(prob_ptr, 32ULL);
  u32 n_dt      = read_u32_le(prob_ptr, 36ULL);
  u32 hdr_bytes = read_u32_le(prob_ptr, 40ULL);
  if (n_sorts > 0x1000000u || n_syms > 0x1000000u || n_nodes > 0x1000000u ||
      n_pool > 0x4000000u || n_lit > 0x4000000u || n_asserts > 0x1000000u ||
      n_lemmas > 0x1000000u || n_dt > 0x1000000u) {
    return false;
  }
  u64 sort_off   = 64ULL;
  u64 sym_off    = align8_u64(sort_off + static_cast<u64>(n_sorts) * 16ULL);
  u64 node_off   = align8_u64(sym_off + static_cast<u64>(n_syms) * 16ULL);
  u64 pool_off   = align8_u64(node_off + static_cast<u64>(n_nodes) * 16ULL);
  u64 lit_off    = align8_u64(pool_off + static_cast<u64>(n_pool) * 4ULL);
  u64 assert_off = align8_u64(lit_off + static_cast<u64>(n_lit) * 8ULL);
  u64 lemma_off  = align8_u64(assert_off + static_cast<u64>(n_asserts) * 4ULL);
  u64 dt_off     = align8_u64(lemma_off + static_cast<u64>(n_lemmas) * 4ULL);
  u64 total      = align8_u64(dt_off + static_cast<u64>(n_dt) * 4ULL);
  if (total > prob_len) { return false; }
  if (static_cast<u64>(hdr_bytes) != total) { return false; }
  pv.base = prob_ptr;
  pv.len = prob_len;
  pv.n_sorts = n_sorts;
  pv.n_syms = n_syms;
  pv.n_nodes = n_nodes;
  pv.n_pool = n_pool;
  pv.n_lit = n_lit;
  pv.n_asserts = n_asserts;
  pv.n_lemmas = n_lemmas;
  pv.n_dt = n_dt;
  pv.sort_off = sort_off;
  pv.sym_off = sym_off;
  pv.node_off = node_off;
  pv.pool_off = pool_off;
  pv.lit_off = lit_off;
  pv.assert_off = assert_off;
  pv.total_bytes = total;
  for (u32 s = 0u; s < n_sorts; s = s + 1u) {
    u32 sk = pv.sort_kind(s);
    u32 sa = pv.sort_a(s);
    if (pv.sort_self(s) != s || sk > 9u) { return false; }
    if (sk == SORT_BV && (sa == 0u || sa > MAX_BV_WIDTH || pv.sort_b(s) != 0u)) { return false; }
    if (sk == 4u && (sa >= s || pv.sort_b(s) >= s)) { return false; }
    if (sk == 6u && (sa >= s || pv.sort_b(s) != 0u)) { return false; }
  }
  for (u32 y = 0u; y < n_syms; y = y + 1u) {
    u64 yoff = sym_off + static_cast<u64>(y) * 16ULL;
    if (read_u32_le(prob_ptr, yoff) != y || read_u32_le(prob_ptr, yoff + 8ULL) >= n_sorts) {
      return false;
    }
  }
  for (u32 i = 0u; i < n_nodes; i = i + 1u) {
    u32 op = pv.node_op(i);
    u32 ar = pv.node_ar(i);
    u32 a0 = pv.node_a0(i);
    u32 a1 = pv.node_a1(i);
    if (pv.node_sort(i) >= n_sorts || ar > AR_SYMAPP) { return false; }
    if (ar == AR_POOLED && static_cast<u64>(a0) + static_cast<u64>(a1) > n_pool) { return false; }
    if (ar == AR_SYMAPP &&
        (a1 < 1u || static_cast<u64>(a0) + static_cast<u64>(a1) > n_pool ||
         pv.get_pool(a0) >= n_syms)) {
      return false;
    }
    if (ar == AR_LITERAL && static_cast<u64>(a0) + static_cast<u64>(a1) > n_lit) { return false; }
    if (ar == AR_SYMREF && a0 >= n_syms) { return false; }
    if (op == NOP_BV_LIT) {
      if (ar != AR_LITERAL || pv.node_sort_kind(i) != SORT_BV) { return false; }
      u32 bw = pv.node_bv_width(i);
      u32 want = static_cast<u32>((static_cast<u64>(bw) + 63ULL) >> 6);
      if (a1 != want) { return false; }
      u32 rem = bw & 63u;
      if (rem != 0u) {
        u64 top = pv.get_lit(a0 + a1 - 1u);
        if ((top >> rem) != 0ULL) { return false; }
      }
    }
    u32 nc = pv.child_count(i);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      if (pv.child_at(i, k) >= i) { return false; }
    }
  }
  for (u32 a = 0u; a < n_asserts; a = a + 1u) {
    u32 tid = pv.get_assert(a);
    if (tid >= n_nodes || pv.node_sort_kind(tid) != SORT_BOOL) { return false; }
  }
  return true;
}

} // namespace sundance::bv

#endif
"

/-! ## 2. `BvLowerCtx` Gadget Library Header (`sundance_bv_lower_gadgets.hpp`) -/

cpp0_header! "sundance_bv_lower_gadgets.hpp" "
#ifndef SUNDANCE_BV_LOWER_GADGETS_HPP
#define SUNDANCE_BV_LOWER_GADGETS_HPP

#include \"sundance_bv_types.hpp\"

namespace sundance::bv {

static constexpr u32 NEED_VAL = 1u;

enum class BvLowerErr : u32 { OK = 0, BAD_PROB = 1, UNSUPPORTED_OP = 2, OOM = 3 };

struct BvLowerCtx {
  ProbView pv;
  u32 *sym_to_var;
  u32 *var_tids;
  u32 *var_widths;
  u32 *def_conjs;
  u32 *cwords;
  u32 *bb_nodes;
  u32 *val_map;
  u8  *need_flags;
  u32 n_vars;
  u32 max_vars;
  u32 n_def_conjs;
  u32 max_def_conjs;
  u32 n_cwords;
  u32 max_cwords;
  u32 n_bb_nodes;
  u32 max_bb_nodes;
  u64 atom_sum;
  u32 cached_bfalse;
  u32 cached_btrue;
  u32 cached_bv1_0;
  u32 cached_bv1_1;
  u32 allow_th_vars;
  u32 n_extra_conjs;
  const u32 *extra_conjs;

  inline expected<u32, BvLowerErr> add_sym_var(u32 sym_id, u32 tid, u32 width) {
    if (width == 0u || width > MAX_BV_WIDTH) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    if (sym_to_var[sym_id] != CPC_NONE_ID) {
      u32 prev = sym_to_var[sym_id];
      if (var_tids[prev] != tid || var_widths[prev] != width) {
        return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
      }
      return expected<u32, BvLowerErr>::ok(prev);
    }
    if (n_vars >= max_vars || atom_sum + static_cast<u64>(width) >= 268435455ULL) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::OOM);
    }
    u32 slot = n_vars;
    n_vars = n_vars + 1u;
    atom_sum = atom_sum + static_cast<u64>(width);
    sym_to_var[sym_id] = slot;
    var_tids[slot] = tid;
    var_widths[slot] = width;
    return expected<u32, BvLowerErr>::ok(slot);
  }

  inline expected<u32, BvLowerErr> add_def_var(u32 tid, u32 width) {
    if (width == 0u || width > MAX_BV_WIDTH) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    if (n_vars >= max_vars || atom_sum + static_cast<u64>(width) >= 268435455ULL) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::OOM);
    }
    u32 slot = n_vars;
    n_vars = n_vars + 1u;
    atom_sum = atom_sum + static_cast<u64>(width);
    var_tids[slot] = tid;
    var_widths[slot] = width;
    return emit_node(BB_OP_VAR, width, slot, 0u, 0u);
  }

  inline expected<u32, BvLowerErr> push_def_conj(u32 cj) {
    if (n_def_conjs >= max_def_conjs) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::OOM);
    }
    def_conjs[n_def_conjs] = cj;
    n_def_conjs = n_def_conjs + 1u;
    return expected<u32, BvLowerErr>::ok(0u);
  }

  inline expected<u32, BvLowerErr> emit_node(u32 op, u32 w, u32 a, u32 b, u32 c) {
    if (n_bb_nodes >= max_bb_nodes) { return expected<u32, BvLowerErr>::err(BvLowerErr::OOM); }
    u32 idx = n_bb_nodes;
    n_bb_nodes = n_bb_nodes + 1u;
    u64 base = static_cast<u64>(idx) * 5ULL;
    bb_nodes[base + 0ULL] = op;
    bb_nodes[base + 1ULL] = w;
    bb_nodes[base + 2ULL] = a;
    bb_nodes[base + 3ULL] = b;
    bb_nodes[base + 4ULL] = c;
    return expected<u32, BvLowerErr>::ok(idx);
  }

  inline expected<u32, BvLowerErr> alloc_cwords(u32 nw) {
    if (static_cast<u64>(n_cwords) + static_cast<u64>(nw) > static_cast<u64>(max_cwords)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::OOM);
    }
    u32 off = n_cwords;
    n_cwords = n_cwords + nw;
    for (u32 i = 0u; i < nw; i = i + 1u) { cwords[off + i] = 0u; }
    return expected<u32, BvLowerErr>::ok(off);
  }

  inline expected<u32, BvLowerErr> mk_bconst(u32 bit) {
    if ((bit & 1u) == 0u) {
      if (cached_bfalse == CPC_NONE_ID) {
        TRY(auto idx, emit_node(BB_OP_BCONST, 1u, 0u, 0u, 0u));
        cached_bfalse = idx;
      }
      return expected<u32, BvLowerErr>::ok(cached_bfalse);
    }
    if (cached_btrue == CPC_NONE_ID) {
      TRY(auto idx, emit_node(BB_OP_BCONST, 1u, 1u, 0u, 0u));
      cached_btrue = idx;
    }
    return expected<u32, BvLowerErr>::ok(cached_btrue);
  }

  inline expected<u32, BvLowerErr> mk_zero(u32 w) {
    if (w == 1u && cached_bv1_0 != CPC_NONE_ID) {
      return expected<u32, BvLowerErr>::ok(cached_bv1_0);
    }
    u32 nw = static_cast<u32>((static_cast<u64>(w) + 31ULL) >> 5);
    TRY(auto off, alloc_cwords(nw));
    TRY(auto idx, emit_node(BB_OP_CONST, w, off, 0u, 0u));
    if (w == 1u) { cached_bv1_0 = idx; }
    return expected<u32, BvLowerErr>::ok(idx);
  }

  inline expected<u32, BvLowerErr> mk_one(u32 w) {
    if (w == 1u && cached_bv1_1 != CPC_NONE_ID) {
      return expected<u32, BvLowerErr>::ok(cached_bv1_1);
    }
    u32 nw = static_cast<u32>((static_cast<u64>(w) + 31ULL) >> 5);
    TRY(auto off, alloc_cwords(nw));
    if (nw > 0u) { cwords[off] = 1u; }
    TRY(auto idx, emit_node(BB_OP_CONST, w, off, 0u, 0u));
    if (w == 1u) { cached_bv1_1 = idx; }
    return expected<u32, BvLowerErr>::ok(idx);
  }

  inline expected<u32, BvLowerErr> mk_allones(u32 w) {
    TRY(auto z, mk_zero(w));
    return emit_node(BB_OP_NOT, w, z, 0u, 0u);
  }

  inline expected<u32, BvLowerErr> mk_intmin(u32 w) {
    if (w == 1u) { return mk_one(1u); }
    TRY(auto hi, mk_one(1u));
    TRY(auto lo, mk_zero(w - 1u));
    return emit_node(BB_OP_APPEND, w, hi, lo, 0u);
  }

  inline expected<u32, BvLowerErr> mk_bvneg(u32 w, u32 x) {
    TRY(auto nx, emit_node(BB_OP_NOT, w, x, 0u, 0u));
    TRY(auto one, mk_one(w));
    return emit_node(BB_OP_ADD, w, nx, one, 0u);
  }

  inline expected<u32, BvLowerErr> mk_bvsub(u32 w, u32 x, u32 y) {
    TRY(auto ny, mk_bvneg(w, y));
    return emit_node(BB_OP_ADD, w, x, ny, 0u);
  }

  inline expected<u32, BvLowerErr> mk_msb_bv1(u32 w, u32 x) {
    if (w == 1u) { return expected<u32, BvLowerErr>::ok(x); }
    return emit_node(BB_OP_EXTRACT, 1u, w - 1u, x, 0u);
  }

  inline expected<u32, BvLowerErr> mk_is_zero_bv1(u32 w, u32 x) {
    TRY(auto nx, mk_bvneg(w, x));
    TRY(auto ox, emit_node(BB_OP_OR, w, x, nx, 0u));
    TRY(auto nz, mk_msb_bv1(w, ox));
    return emit_node(BB_OP_NOT, 1u, nz, 0u, 0u);
  }

  inline expected<u32, BvLowerErr> mk_eq_bv1(u32 w, u32 x, u32 y) {
    TRY(auto d, emit_node(BB_OP_XOR, w, x, y, 0u));
    return mk_is_zero_bv1(w, d);
  }

  inline expected<u32, BvLowerErr> mk_zero_ext(u32 w, u32 k, u32 x) {
    if (k == 0u) { return expected<u32, BvLowerErr>::ok(x); }
    if (static_cast<u64>(w) + static_cast<u64>(k) > static_cast<u64>(MAX_BV_WIDTH)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    TRY(auto zk, mk_zero(k));
    return emit_node(BB_OP_APPEND, w + k, zk, x, 0u);
  }

  inline expected<u32, BvLowerErr> mk_sign_ext(u32 w, u32 k, u32 x) {
    if (k == 0u) { return expected<u32, BvLowerErr>::ok(x); }
    if (static_cast<u64>(w) + static_cast<u64>(k) > static_cast<u64>(MAX_BV_WIDTH)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    TRY(auto sb, mk_msb_bv1(w, x));
    u32 hi = sb;
    if (k > 1u) {
      TRY(auto rep, emit_node(BB_OP_REPLICATE, k, sb, k, 0u));
      hi = rep;
    }
    return emit_node(BB_OP_APPEND, w + k, hi, x, 0u);
  }
};

static inline optional<u64> read_nonneg_int_u64(ProbView const & pv, u32 tid) {
  u32 op = pv.node_op(tid);
  u32 ar = pv.node_ar(tid);
  if (op == NOP_INT_POS && ar == AR_LITERAL) {
    u32 nl = pv.node_a1(tid);
    if (nl == 0u) { return optional<u64>::some(0ULL); }
    if (nl == 1u) { return optional<u64>::some(pv.get_lit(pv.node_a0(tid))); }
    return std::nullopt;
  }
  if (op == NOP_BVSIZE && ar == AR_INLINE1) {
    u32 ch = pv.node_a0(tid);
    if (pv.node_sort_kind(ch) == SORT_BV) {
      return optional<u64>::some(static_cast<u64>(pv.node_bv_width(ch)));
    }
  }
  return std::nullopt;
}

static inline u32 mod_int_lit_by_u32(ProbView const & pv, u32 tid, u32 mod_w) {
  u64 rem = 0ULL;
  u64 mw = static_cast<u64>(mod_w);
  u64 two32_mod = 0x100000000ULL % mw;
  u32 a0 = pv.node_a0(tid);
  u32 k = pv.node_a1(tid);
  while (k > 0u) {
    k = k - 1u;
    u64 limb = pv.get_lit(a0 + k);
    rem = ((rem * two32_mod) + ((limb >> 32) % mw)) % mw;
    rem = ((rem * two32_mod) + ((limb & 0xFFFFFFFFULL) % mw)) % mw;
  }
  return static_cast<u32>(rem);
}

} // namespace sundance::bv

#endif
"

/-! ## 3. Iterative 47-Op `CPC1` BitVec -> `BVP1(32)` Term Lowering (`bv_lower`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_lower "
#include \"sundance_bv_lower_gadgets.hpp\"

namespace sundance::bv {

expected<u32, BvLowerErr> lower_smt_udiv(BvLowerCtx & ctx, u32 w, u32 x, u32 y) {
  TRY(auto q_lean, ctx.emit_node(BB_OP_UDIV, w, x, y, 0u));
  TRY(auto yz_bv1, ctx.mk_is_zero_bv1(w, y));
  u32 mask = yz_bv1;
  if (w > 1u) {
    TRY(auto rep, ctx.emit_node(BB_OP_REPLICATE, w, yz_bv1, w, 0u));
    mask = rep;
  }
  return ctx.emit_node(BB_OP_OR, w, q_lean, mask, 0u);
}

expected<u32, BvLowerErr> mk_sdiv_branch(BvLowerCtx & ctx, u32 w,
                                         u32 a, u32 b, u32 z, bool neg) {
  TRY(auto z0, ctx.mk_zero(w));
  TRY(auto cond, ctx.emit_node(BB_OP_EQ, 1u, b, z0, 0u));
  u32 zval = CPC_NONE_ID;
  u32 qval = CPC_NONE_ID;
  if (!neg) {
    TRY(auto ao, ctx.mk_allones(w));
    TRY(auto qr, ctx.emit_node(BB_OP_UDIV, w, a, b, 0u));
    zval = ao;
    qval = qr;
  } else {
    TRY(auto one, ctx.mk_one(w));
    TRY(auto qr, ctx.emit_node(BB_OP_UDIV, w, a, b, 0u));
    TRY(auto nq, ctx.mk_bvneg(w, qr));
    zval = one;
    qval = nq;
  }
  TRY(auto bt, ctx.emit_node(BB_OP_EQ, 1u, z, zval, 0u));
  TRY(auto bf, ctx.emit_node(BB_OP_EQ, 1u, z, qval, 0u));
  return ctx.emit_node(BB_OP_ITE, 1u, cond, bt, bf);
}

expected<u32, BvLowerErr> mk_smod_branch(BvLowerCtx & ctx, u32 w,
                                         u32 u, u32 y, u32 z, bool is_sub) {
  TRY(auto z0, ctx.mk_zero(w));
  TRY(auto cond, ctx.emit_node(BB_OP_EQ, 1u, u, z0, 0u));
  TRY(auto bt, ctx.emit_node(BB_OP_EQ, 1u, z, u, 0u));
  TRY(auto rhs, is_sub ? ctx.mk_bvsub(w, y, u) : ctx.emit_node(BB_OP_ADD, w, u, y, 0u));
  TRY(auto bf, ctx.emit_node(BB_OP_EQ, 1u, z, rhs, 0u));
  return ctx.emit_node(BB_OP_ITE, 1u, cond, bt, bf);
}

expected<u32, BvLowerErr> lower_smt_sdiv_srem_smod(BvLowerCtx & ctx, u32 nop,
                                                   u32 tid, u32 w, u32 x, u32 y) {
  TRY(auto z, ctx.add_def_var(tid, w));
  TRY(auto sx, ctx.emit_node(BB_OP_GETLSBD, 1u, x, w - 1u, 0u));
  TRY(auto sy, ctx.emit_node(BB_OP_GETLSBD, 1u, y, w - 1u, 0u));
  TRY(auto nx, ctx.mk_bvneg(w, x));
  TRY(auto ny, ctx.mk_bvneg(w, y));
  u32 b_tt = CPC_NONE_ID;
  u32 b_tf = CPC_NONE_ID;
  u32 b_ft = CPC_NONE_ID;
  u32 b_ff = CPC_NONE_ID;
  if (nop == NOP_BVSDIV) {
    TRY(auto r_ff, mk_sdiv_branch(ctx, w, x, y, z, false));
    TRY(auto r_ft, mk_sdiv_branch(ctx, w, x, ny, z, true));
    TRY(auto r_tf, mk_sdiv_branch(ctx, w, nx, y, z, true));
    TRY(auto r_tt, mk_sdiv_branch(ctx, w, nx, ny, z, false));
    b_ff = r_ff;
    b_ft = r_ft;
    b_tf = r_tf;
    b_tt = r_tt;
  } else {
    TRY(auto u_tt, ctx.emit_node(BB_OP_UMOD, w, nx, ny, 0u));
    TRY(auto n_utt, ctx.mk_bvneg(w, u_tt));
    TRY(auto r_tt, ctx.emit_node(BB_OP_EQ, 1u, z, n_utt, 0u));
    TRY(auto u_ff, ctx.emit_node(BB_OP_UMOD, w, x, y, 0u));
    TRY(auto r_ff, ctx.emit_node(BB_OP_EQ, 1u, z, u_ff, 0u));
    b_tt = r_tt;
    b_ff = r_ff;
    if (nop == NOP_BVSREM) {
      TRY(auto u_ft, ctx.emit_node(BB_OP_UMOD, w, x, ny, 0u));
      TRY(auto r_ft, ctx.emit_node(BB_OP_EQ, 1u, z, u_ft, 0u));
      TRY(auto u_tf, ctx.emit_node(BB_OP_UMOD, w, nx, y, 0u));
      TRY(auto n_utf, ctx.mk_bvneg(w, u_tf));
      TRY(auto r_tf, ctx.emit_node(BB_OP_EQ, 1u, z, n_utf, 0u));
      b_ft = r_ft;
      b_tf = r_tf;
    } else {
      TRY(auto u_ft, ctx.emit_node(BB_OP_UMOD, w, x, ny, 0u));
      TRY(auto r_ft, mk_smod_branch(ctx, w, u_ft, y, z, false));
      TRY(auto u_tf, ctx.emit_node(BB_OP_UMOD, w, nx, y, 0u));
      TRY(auto r_tf, mk_smod_branch(ctx, w, u_tf, y, z, true));
      b_ft = r_ft;
      b_tf = r_tf;
    }
  }
  TRY(auto bt, ctx.emit_node(BB_OP_ITE, 1u, sy, b_tt, b_tf));
  TRY(auto bf, ctx.emit_node(BB_OP_ITE, 1u, sy, b_ft, b_ff));
  TRY(auto cj, ctx.emit_node(BB_OP_ITE, 1u, sx, bt, bf));
  TRY(auto _ok, ctx.push_def_conj(cj));
  return expected<u32, BvLowerErr>::ok(z);
}

expected<u32, BvLowerErr> lower_bv_const_limbs(BvLowerCtx & ctx, u32 w,
                                               u32 lit_off, u32 n_limbs, bool negate) {
  u32 nw = static_cast<u32>((static_cast<u64>(w) + 31ULL) >> 5);
  TRY(auto cw_off, ctx.alloc_cwords(nw));
  for (u32 j = 0u; j < nw; j = j + 1u) {
    u32 limb_idx = j >> 1;
    u32 word = 0u;
    if (limb_idx < n_limbs) {
      u64 limb = ctx.pv.get_lit(lit_off + limb_idx);
      word = ((j & 1u) == 0u) ? static_cast<u32>(limb & 0xFFFFFFFFULL)
                              : static_cast<u32>(limb >> 32);
    }
    if (j + 1u == nw && (w & 31u) != 0u) { word = word & ((1u << (w & 31u)) - 1u); }
    ctx.cwords[cw_off + j] = word;
  }
  TRY(auto cnode, ctx.emit_node(BB_OP_CONST, w, cw_off, 0u, 0u));
  if (!negate) { return expected<u32, BvLowerErr>::ok(cnode); }
  return ctx.mk_bvneg(w, cnode);
}

expected<u32, BvLowerErr> lower_int_proj_as_bv(BvLowerCtx & ctx, u32 int_tid,
                                               u32 target_w, bool want_signed) {
  u32 op = ctx.pv.node_op(int_tid);
  u32 ar = ctx.pv.node_ar(int_tid);
  u32 a0 = ctx.pv.node_a0(int_tid);
  u32 a1 = ctx.pv.node_a1(int_tid);
  if (op == NOP_INT_POS && ar == AR_LITERAL) {
    return lower_bv_const_limbs(ctx, target_w, a0, a1, false);
  }
  if (op == NOP_INT_NEG && ar == AR_LITERAL) {
    return lower_bv_const_limbs(ctx, target_w, a0, a1, true);
  }
  if (op == NOP_BVSIZE && ar == AR_INLINE1) {
    if (ctx.pv.node_sort_kind(a0) != SORT_BV) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 nw = static_cast<u32>((static_cast<u64>(target_w) + 31ULL) >> 5);
    TRY(auto cw_off, ctx.alloc_cwords(nw));
    u32 wval = ctx.pv.node_bv_width(a0);
    if (target_w < 32u) { wval = wval & ((1u << target_w) - 1u); }
    ctx.cwords[cw_off] = wval;
    return ctx.emit_node(BB_OP_CONST, target_w, cw_off, 0u, 0u);
  }
  if ((op == NOP_UBV_TO_INT || op == NOP_SBV_TO_INT) && ar == AR_INLINE1) {
    u32 src_node = ctx.val_map[a0];
    u32 src_w = ctx.pv.node_bv_width(a0);
    if (src_node == CPC_NONE_ID) { return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB); }
    if (target_w == src_w) { return expected<u32, BvLowerErr>::ok(src_node); }
    if (target_w < src_w) { return ctx.emit_node(BB_OP_EXTRACT, target_w, 0u, src_node, 0u); }
    bool is_sgn = (op == NOP_SBV_TO_INT) || (want_signed && op != NOP_UBV_TO_INT);
    if (is_sgn) { return ctx.mk_sign_ext(src_w, target_w - src_w, src_node); }
    return ctx.mk_zero_ext(src_w, target_w - src_w, src_node);
  }
  return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
}

static inline expected<u64, BvLowerErr> int_proj_safe_width(ProbView const & pv, u32 tid) {
  u32 op = pv.node_op(tid);
  u32 ar = pv.node_ar(tid);
  u32 a0 = pv.node_a0(tid);
  u32 a1 = pv.node_a1(tid);
  if (op == NOP_UBV_TO_INT && ar == AR_INLINE1) {
    return expected<u64, BvLowerErr>::ok(static_cast<u64>(pv.node_bv_width(a0) + 1u));
  }
  if (op == NOP_SBV_TO_INT && ar == AR_INLINE1) {
    u64 w = static_cast<u64>(pv.node_bv_width(a0) + 1u) | (1ULL << 32);
    return expected<u64, BvLowerErr>::ok(w);
  }
  if (op == NOP_BVSIZE && ar == AR_INLINE1) { return expected<u64, BvLowerErr>::ok(33ULL); }
  if ((op == NOP_INT_POS || op == NOP_INT_NEG) && ar == AR_LITERAL) {
    u64 sgn = (op == NOP_INT_NEG) ? (1ULL << 32) : 0ULL;
    u64 bits = (a1 == 0u) ? 2ULL : (static_cast<u64>(a1) * 64ULL + 2ULL);
    if (bits > static_cast<u64>(MAX_BV_WIDTH)) {
      return expected<u64, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
    }
    return expected<u64, BvLowerErr>::ok(bits | sgn);
  }
  return expected<u64, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
}

expected<u32, BvLowerErr> lower_int_cmp_node(BvLowerCtx & ctx, u32 tid) {
  u32 op = ctx.pv.node_op(tid);
  if (ctx.pv.child_count(tid) != 2u) {
    return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
  }
  u32 c0 = ctx.pv.child_at(tid, 0u);
  u32 c1 = ctx.pv.child_at(tid, 1u);
  TRY(auto pk0, int_proj_safe_width(ctx.pv, c0));
  TRY(auto pk1, int_proj_safe_width(ctx.pv, c1));
  u32 w0 = static_cast<u32>(pk0 & 0xFFFFFFFFULL);
  u32 w1 = static_cast<u32>(pk1 & 0xFFFFFFFFULL);
  bool sgn = ((pk0 | pk1) >> 32) != 0ULL;
  u32 w = (w0 > w1) ? w0 : w1;
  if (w > MAX_BV_WIDTH) { return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP); }
  TRY(auto b0, lower_int_proj_as_bv(ctx, c0, w, sgn));
  TRY(auto b1, lower_int_proj_as_bv(ctx, c1, w, sgn));
  if (op == NOP_EQ) {
    return ctx.emit_node(BB_OP_EQ, 1u, b0, b1, 0u);
  }
  TRY(auto im, ctx.mk_intmin(w));
  TRY(auto lhs, ctx.emit_node(BB_OP_XOR, w, b0, im, 0u));
  TRY(auto rhs, ctx.emit_node(BB_OP_XOR, w, b1, im, 0u));
  bool swap_args = (op == NOP_INT_GT || op == NOP_INT_LE);
  bool invert    = (op == NOP_INT_LE || op == NOP_INT_GE);
  u32 a = swap_args ? rhs : lhs;
  u32 b = swap_args ? lhs : rhs;
  TRY(auto cmp, ctx.emit_node(BB_OP_ULT, 1u, a, b, 0u));
  if (!invert) { return expected<u32, BvLowerErr>::ok(cmp); }
  return ctx.emit_node(BB_OP_BNOT, 1u, cmp, 0u, 0u);
}

expected<u32, BvLowerErr> lower_bv_term_node(BvLowerCtx & ctx, u32 tid, u32 w) {
  u32 op = ctx.pv.node_op(tid);
  u32 ar = ctx.pv.node_ar(tid);
  u32 nc = ctx.pv.child_count(tid);
  if (op == NOP_SYM_REF && ar == AR_SYMREF) {
    TRY(auto slot, ctx.add_sym_var(ctx.pv.node_a0(tid), tid, w));
    return ctx.emit_node(BB_OP_VAR, w, slot, 0u, 0u);
  }
  if (op == NOP_BV_LIT && ar == AR_LITERAL) {
    return lower_bv_const_limbs(ctx, w, ctx.pv.node_a0(tid), ctx.pv.node_a1(tid), false);
  }
  if (op == NOP_PURIFY && nc == 1u) {
    return expected<u32, BvLowerErr>::ok(ctx.val_map[ctx.pv.child_at(tid, 0u)]);
  }
  if (op == NOP_ITE && nc == 3u) {
    u32 bc = ctx.val_map[ctx.pv.child_at(tid, 0u)];
    u32 bt = ctx.val_map[ctx.pv.child_at(tid, 1u)];
    u32 be = ctx.val_map[ctx.pv.child_at(tid, 2u)];
    TRY(auto z, ctx.add_def_var(tid, w));
    TRY(auto et, ctx.emit_node(BB_OP_EQ, 1u, z, bt, 0u));
    TRY(auto ee, ctx.emit_node(BB_OP_EQ, 1u, z, be, 0u));
    TRY(auto cj, ctx.emit_node(BB_OP_ITE, 1u, bc, et, ee));
    TRY(auto _ok, ctx.push_def_conj(cj));
    return expected<u32, BvLowerErr>::ok(z);
  }
  if (op == NOP_BVNOT && nc == 1u) {
    return ctx.emit_node(BB_OP_NOT, w, ctx.val_map[ctx.pv.child_at(tid, 0u)], 0u, 0u);
  }
  if (op == NOP_BVNEG && nc == 1u) {
    return ctx.mk_bvneg(w, ctx.val_map[ctx.pv.child_at(tid, 0u)]);
  }
  if ((op == NOP_BVAND || op == NOP_BVOR || op == NOP_BVXOR ||
       op == NOP_BVADD || op == NOP_BVMUL) && nc >= 1u) {
    u32 bb_op = BB_OP_AND;
    if (op == NOP_BVOR)  { bb_op = BB_OP_OR; }
    if (op == NOP_BVXOR) { bb_op = BB_OP_XOR; }
    if (op == NOP_BVADD) { bb_op = BB_OP_ADD; }
    if (op == NOP_BVMUL) { bb_op = BB_OP_MUL; }
    u32 acc = ctx.val_map[ctx.pv.child_at(tid, 0u)];
    for (u32 k = 1u; k < nc; k = k + 1u) {
      TRY(auto nxt, ctx.emit_node(bb_op, w, acc, ctx.val_map[ctx.pv.child_at(tid, k)], 0u));
      acc = nxt;
    }
    return expected<u32, BvLowerErr>::ok(acc);
  }
  if ((op == NOP_BVNAND || op == NOP_BVNOR || op == NOP_BVXNOR) && nc == 2u) {
    u32 bb_op = (op == NOP_BVNAND) ? BB_OP_AND : ((op == NOP_BVNOR) ? BB_OP_OR : BB_OP_XOR);
    TRY(auto g, ctx.emit_node(bb_op, w, ctx.val_map[ctx.pv.child_at(tid, 0u)],
                              ctx.val_map[ctx.pv.child_at(tid, 1u)], 0u));
    return ctx.emit_node(BB_OP_NOT, w, g, 0u, 0u);
  }
  if (op == NOP_BVSUB && nc == 2u) {
    return ctx.mk_bvsub(w, ctx.val_map[ctx.pv.child_at(tid, 0u)],
                        ctx.val_map[ctx.pv.child_at(tid, 1u)]);
  }
  if (op == NOP_BVUDIV && nc == 2u) {
    return lower_smt_udiv(ctx, w, ctx.val_map[ctx.pv.child_at(tid, 0u)],
                          ctx.val_map[ctx.pv.child_at(tid, 1u)]);
  }
  if (op == NOP_BVUREM && nc == 2u) {
    return ctx.emit_node(BB_OP_UMOD, w, ctx.val_map[ctx.pv.child_at(tid, 0u)],
                         ctx.val_map[ctx.pv.child_at(tid, 1u)], 0u);
  }
  if ((op == NOP_BVSDIV || op == NOP_BVSREM || op == NOP_BVSMOD) && nc == 2u) {
    return lower_smt_sdiv_srem_smod(ctx, op, tid, w, ctx.val_map[ctx.pv.child_at(tid, 0u)],
                                    ctx.val_map[ctx.pv.child_at(tid, 1u)]);
  }
  if ((op == NOP_BVSHL || op == NOP_BVLSHR || op == NOP_BVASHR) && nc == 2u) {
    u32 bb_op = (op == NOP_BVSHL) ? BB_OP_SHL : ((op == NOP_BVLSHR) ? BB_OP_USHR : BB_OP_ASHR);
    return ctx.emit_node(bb_op, w, ctx.val_map[ctx.pv.child_at(tid, 0u)],
                         ctx.val_map[ctx.pv.child_at(tid, 1u)], 0u);
  }
  if (op == NOP_BVCOMP && nc == 2u && w == 1u) {
    u32 c0 = ctx.pv.child_at(tid, 0u);
    return ctx.mk_eq_bv1(ctx.pv.node_bv_width(c0), ctx.val_map[c0],
                         ctx.val_map[ctx.pv.child_at(tid, 1u)]);
  }
  if (op == NOP_BVCONCAT && nc >= 2u) {
    u32 c0 = ctx.pv.child_at(tid, 0u);
    u32 acc = ctx.val_map[c0];
    u32 acc_w = ctx.pv.node_bv_width(c0);
    for (u32 k = 1u; k < nc; k = k + 1u) {
      u32 ck = ctx.pv.child_at(tid, k);
      u32 kw = ctx.pv.node_bv_width(ck);
      TRY(auto nxt, ctx.emit_node(BB_OP_APPEND, acc_w + kw, acc, ctx.val_map[ck], 0u));
      acc = nxt;
      acc_w = acc_w + kw;
    }
    return expected<u32, BvLowerErr>::ok(acc);
  }
  if (op == NOP_BVEXTRACT && nc == 3u) {
    auto hi_opt = read_nonneg_int_u64(ctx.pv, ctx.pv.child_at(tid, 0u));
    auto lo_opt = read_nonneg_int_u64(ctx.pv, ctx.pv.child_at(tid, 1u));
    u32 x_tid = ctx.pv.child_at(tid, 2u);
    if (ctx.pv.node_sort_kind(x_tid) != SORT_BV) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 xw = ctx.pv.node_bv_width(x_tid);
    if (!hi_opt.has_value() || !lo_opt.has_value()) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u64 hi = hi_opt.value_unchecked();
    u64 lo = lo_opt.value_unchecked();
    if (lo > hi || hi >= static_cast<u64>(xw) || (hi - lo + 1ULL) != static_cast<u64>(w)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    return ctx.emit_node(BB_OP_EXTRACT, w, static_cast<u32>(lo), ctx.val_map[x_tid], 0u);
  }
  if ((op == NOP_BVZEROEXT || op == NOP_BVSIGNEXT) && nc == 2u) {
    auto k_opt = read_nonneg_int_u64(ctx.pv, ctx.pv.child_at(tid, 0u));
    u32 x_tid = ctx.pv.child_at(tid, 1u);
    if (ctx.pv.node_sort_kind(x_tid) != SORT_BV) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 xw = ctx.pv.node_bv_width(x_tid);
    if (!k_opt.has_value()) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u64 k64 = k_opt.value_unchecked();
    if (k64 > static_cast<u64>(w) ||
        static_cast<u64>(xw) + k64 != static_cast<u64>(w)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 k = static_cast<u32>(k64);
    if (op == NOP_BVZEROEXT) { return ctx.mk_zero_ext(xw, k, ctx.val_map[x_tid]); }
    return ctx.mk_sign_ext(xw, k, ctx.val_map[x_tid]);
  }
  if (op == NOP_BVREPEAT && nc == 2u) {
    auto k_opt = read_nonneg_int_u64(ctx.pv, ctx.pv.child_at(tid, 0u));
    u32 x_tid = ctx.pv.child_at(tid, 1u);
    if (ctx.pv.node_sort_kind(x_tid) != SORT_BV) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 xw = ctx.pv.node_bv_width(x_tid);
    if (!k_opt.has_value() || xw == 0u) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u64 k64 = k_opt.value_unchecked();
    if (k64 == 0ULL || k64 > static_cast<u64>(w) ||
        static_cast<u64>(xw) * k64 != static_cast<u64>(w)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 k = static_cast<u32>(k64);
    if (k == 1u) { return expected<u32, BvLowerErr>::ok(ctx.val_map[x_tid]); }
    return ctx.emit_node(BB_OP_REPLICATE, w, ctx.val_map[x_tid], k, 0u);
  }
  if ((op == NOP_BVROTL || op == NOP_BVROTR) && nc == 2u) {
    u32 k_tid = ctx.pv.child_at(tid, 0u);
    u32 x_tid = ctx.pv.child_at(tid, 1u);
    if (ctx.pv.node_op(k_tid) != NOP_INT_POS || ctx.pv.node_ar(k_tid) != AR_LITERAL ||
        ctx.pv.node_sort_kind(x_tid) != SORT_BV || ctx.pv.node_bv_width(x_tid) != w) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    u32 rem = mod_int_lit_by_u32(ctx.pv, k_tid, w);
    u32 x_node = ctx.val_map[x_tid];
    if (rem == 0u) { return expected<u32, BvLowerErr>::ok(x_node); }
    u32 bb_op = (op == NOP_BVROTL) ? BB_OP_ROTL : BB_OP_ROTR;
    return ctx.emit_node(bb_op, w, x_node, rem, 0u);
  }
  if (op == NOP_INT_TO_BV && nc == 2u) {
    auto w_opt = read_nonneg_int_u64(ctx.pv, ctx.pv.child_at(tid, 0u));
    if (!w_opt.has_value() || w_opt.value_unchecked() != static_cast<u64>(w)) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::BAD_PROB);
    }
    return lower_int_proj_as_bv(ctx, ctx.pv.child_at(tid, 1u), w, true);
  }
  return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
}

} // namespace sundance::bv
"

/-! ## 4. Predicate Desugaring, Pass Pipeline & `extern "C"` Entry (`bv_lower_entry`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_lower_entry "
#include \"sundance_bv_lower_gadgets.hpp\"

namespace sundance::bv {

expected<u32, BvLowerErr> lower_int_cmp_node(BvLowerCtx & ctx, u32 tid);
expected<u32, BvLowerErr> lower_bv_term_node(BvLowerCtx & ctx, u32 tid, u32 w);

expected<u32, BvLowerErr> lower_bv_pred_node(BvLowerCtx & ctx, u32 tid) {
  u32 op = ctx.pv.node_op(tid);
  u32 nc = ctx.pv.child_count(tid);
  if (op == NOP_BVNEGO && nc == 1u) {
    u32 c0 = ctx.pv.child_at(tid, 0u);
    u32 w = ctx.pv.node_bv_width(c0);
    u32 x = ctx.val_map[c0];
    TRY(auto im, ctx.mk_intmin(w));
    return ctx.emit_node(BB_OP_EQ, 1u, x, im, 0u);
  }
  if (nc != 2u) { return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP); }
  u32 c0 = ctx.pv.child_at(tid, 0u);
  u32 c1 = ctx.pv.child_at(tid, 1u);
  u32 w = ctx.pv.node_bv_width(c0);
  u32 x = ctx.val_map[c0];
  u32 y = ctx.val_map[c1];
  if (op >= NOP_BVULT && op <= NOP_BVSGE) {
    u32 lx = x;
    u32 ry = y;
    if (op >= NOP_BVSLT) {
      TRY(auto im, ctx.mk_intmin(w));
      TRY(auto fx, ctx.emit_node(BB_OP_XOR, w, x, im, 0u));
      TRY(auto fy, ctx.emit_node(BB_OP_XOR, w, y, im, 0u));
      lx = fx;
      ry = fy;
    }
    bool swap_args = (op == NOP_BVUGT || op == NOP_BVULE || op == NOP_BVSGT || op == NOP_BVSLE);
    bool invert    = (op == NOP_BVULE || op == NOP_BVUGE || op == NOP_BVSLE || op == NOP_BVSGE);
    u32 a = swap_args ? ry : lx;
    u32 b = swap_args ? lx : ry;
    TRY(auto cmp, ctx.emit_node(BB_OP_ULT, 1u, a, b, 0u));
    if (!invert) { return expected<u32, BvLowerErr>::ok(cmp); }
    return ctx.emit_node(BB_OP_BNOT, 1u, cmp, 0u, 0u);
  }
  if (op == NOP_BVUADDO) {
    TRY(auto s, ctx.emit_node(BB_OP_ADD, w, x, y, 0u));
    return ctx.emit_node(BB_OP_ULT, 1u, s, x, 0u);
  }
  if (op == NOP_BVUSUBO) {
    return ctx.emit_node(BB_OP_ULT, 1u, x, y, 0u);
  }
  if (op == NOP_BVSADDO || op == NOP_BVSSUBO) {
    TRY(auto res, (op == NOP_BVSADDO) ? ctx.emit_node(BB_OP_ADD, w, x, y, 0u)
                                      : ctx.mk_bvsub(w, x, y));
    TRY(auto sx, ctx.emit_node(BB_OP_GETLSBD, 1u, x, w - 1u, 0u));
    TRY(auto sy, ctx.emit_node(BB_OP_GETLSBD, 1u, y, w - 1u, 0u));
    TRY(auto sr, ctx.emit_node(BB_OP_GETLSBD, 1u, res, w - 1u, 0u));
    u32 g0_op = (op == NOP_BVSADDO) ? BB_OP_GATE_BEQ : BB_OP_GATE_XOR;
    TRY(auto g0, ctx.emit_node(g0_op, 1u, sx, sy, 0u));
    TRY(auto g1, ctx.emit_node(BB_OP_GATE_XOR, 1u, sx, sr, 0u));
    return ctx.emit_node(BB_OP_GATE_AND, 1u, g0, g1, 0u);
  }
  if (op == NOP_BVUMULO) {
    TRY(auto zx, ctx.mk_zero_ext(w, w, x));
    TRY(auto zy, ctx.mk_zero_ext(w, w, y));
    TRY(auto prod, ctx.emit_node(BB_OP_MUL, w + w, zx, zy, 0u));
    TRY(auto hi, ctx.emit_node(BB_OP_EXTRACT, w, w, prod, 0u));
    TRY(auto z, ctx.mk_zero(w));
    TRY(auto eqz, ctx.emit_node(BB_OP_EQ, 1u, hi, z, 0u));
    return ctx.emit_node(BB_OP_BNOT, 1u, eqz, 0u, 0u);
  }
  if (op == NOP_BVSMULO) {
    TRY(auto sx, ctx.mk_sign_ext(w, w, x));
    TRY(auto sy, ctx.mk_sign_ext(w, w, y));
    TRY(auto prod, ctx.emit_node(BB_OP_MUL, w + w, sx, sy, 0u));
    TRY(auto hi, ctx.emit_node(BB_OP_EXTRACT, w, w, prod, 0u));
    TRY(auto lo_msb, ctx.emit_node(BB_OP_EXTRACT, 1u, w - 1u, prod, 0u));
    u32 sign_fill = lo_msb;
    if (w > 1u) {
      TRY(auto rep, ctx.emit_node(BB_OP_REPLICATE, w, lo_msb, w, 0u));
      sign_fill = rep;
    }
    TRY(auto eqs, ctx.emit_node(BB_OP_EQ, 1u, hi, sign_fill, 0u));
    return ctx.emit_node(BB_OP_BNOT, 1u, eqs, 0u, 0u);
  }
  if (op == NOP_BVSDIVO) {
    TRY(auto im, ctx.mk_intmin(w));
    TRY(auto ao, ctx.mk_allones(w));
    TRY(auto e1, ctx.emit_node(BB_OP_EQ, 1u, x, im, 0u));
    TRY(auto e2, ctx.emit_node(BB_OP_EQ, 1u, y, ao, 0u));
    return ctx.emit_node(BB_OP_GATE_AND, 1u, e1, e2, 0u);
  }
  return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
}

static inline expected<u32, BvLowerErr> lower_eq_or_neq_pair(
    BvLowerCtx & ctx, u32 c_kind, u32 a_tid, u32 b_tid, bool is_neq) {
  u32 va = ctx.val_map[a_tid];
  u32 vb = ctx.val_map[b_tid];
  if (c_kind == SORT_BOOL) {
    u32 gop = is_neq ? BB_OP_GATE_XOR : BB_OP_GATE_BEQ;
    return ctx.emit_node(gop, 1u, va, vb, 0u);
  }
  TRY(auto eg, ctx.emit_node(BB_OP_EQ, 1u, va, vb, 0u));
  if (!is_neq) { return expected<u32, BvLowerErr>::ok(eg); }
  return ctx.emit_node(BB_OP_BNOT, 1u, eg, 0u, 0u);
}

expected<u32, BvLowerErr> lower_bool_node(BvLowerCtx & ctx, u32 tid) {
  u32 op = ctx.pv.node_op(tid);
  u32 ar = ctx.pv.node_ar(tid);
  u32 nc = ctx.pv.child_count(tid);
  if (op == NOP_BOOL_TRUE && ar == AR_INLINE0) {
    return ctx.mk_bconst(1u);
  }
  if (op == NOP_BOOL_FALSE && ar == AR_INLINE0) {
    return ctx.mk_bconst(0u);
  }
  if (op == NOP_SYM_REF && ar == AR_SYMREF) {
    TRY(auto slot, ctx.add_sym_var(ctx.pv.node_a0(tid), tid, 1u));
    TRY(auto vnode, ctx.emit_node(BB_OP_VAR, 1u, slot, 0u, 0u));
    return ctx.emit_node(BB_OP_GETLSBD, 1u, vnode, 0u, 0u);
  }
  if (op == NOP_PURIFY && nc == 1u) {
    return expected<u32, BvLowerErr>::ok(ctx.val_map[ctx.pv.child_at(tid, 0u)]);
  }
  if (op == NOP_NOT && nc == 1u) {
    return ctx.emit_node(BB_OP_BNOT, 1u, ctx.val_map[ctx.pv.child_at(tid, 0u)], 0u, 0u);
  }
  if (op == NOP_AND || op == NOP_OR || op == NOP_XOR) {
    if (nc == 0u) {
      return (op == NOP_AND) ? ctx.mk_bconst(1u) : ctx.mk_bconst(0u);
    }
    u32 gop = (op == NOP_AND) ? BB_OP_GATE_AND : ((op == NOP_OR) ? BB_OP_GATE_OR : BB_OP_GATE_XOR);
    u32 acc = ctx.val_map[ctx.pv.child_at(tid, 0u)];
    for (u32 k = 1u; k < nc; k = k + 1u) {
      TRY(auto nxt, ctx.emit_node(gop, 1u, acc, ctx.val_map[ctx.pv.child_at(tid, k)], 0u));
      acc = nxt;
    }
    return expected<u32, BvLowerErr>::ok(acc);
  }
  if (op == NOP_IMPLIES && nc == 2u) {
    u32 c0 = ctx.pv.child_at(tid, 0u);
    u32 c1 = ctx.pv.child_at(tid, 1u);
    TRY(auto n0, ctx.emit_node(BB_OP_BNOT, 1u, ctx.val_map[c0], 0u, 0u));
    return ctx.emit_node(BB_OP_GATE_OR, 1u, n0, ctx.val_map[c1], 0u);
  }
  if (op == NOP_ITE && nc == 3u) {
    u32 c0 = ctx.pv.child_at(tid, 0u);
    u32 c1 = ctx.pv.child_at(tid, 1u);
    u32 c2 = ctx.pv.child_at(tid, 2u);
    return ctx.emit_node(BB_OP_ITE, 1u, ctx.val_map[c0], ctx.val_map[c1], ctx.val_map[c2]);
  }
  if ((op == NOP_EQ || op == NOP_DISTINCT) && nc >= 2u) {
    u32 c0 = ctx.pv.child_at(tid, 0u);
    u32 c_kind = ctx.pv.node_sort_kind(c0);
    if (c_kind == SORT_INT && op == NOP_EQ && nc == 2u) {
      return lower_int_cmp_node(ctx, tid);
    }
    if (c_kind != SORT_BV && c_kind != SORT_BOOL) {
      return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
    }
    u32 acc = CPC_NONE_ID;
    bool is_neq = (op == NOP_DISTINCT);
    u32 i_end = is_neq ? nc : (nc - 1u);
    for (u32 i = 0u; i < i_end; i = i + 1u) {
      u32 j_end = is_neq ? nc : (i + 2u);
      for (u32 j = i + 1u; j < j_end; j = j + 1u) {
        TRY(auto cur_g, lower_eq_or_neq_pair(ctx, c_kind, ctx.pv.child_at(tid, i),
                                             ctx.pv.child_at(tid, j), is_neq));
        if (acc == CPC_NONE_ID) {
          acc = cur_g;
        } else {
          TRY(auto na, ctx.emit_node(BB_OP_GATE_AND, 1u, acc, cur_g, 0u));
          acc = na;
        }
      }
    }
    return expected<u32, BvLowerErr>::ok(acc);
  }
  if (op >= NOP_INT_LE && op <= NOP_INT_GT) { return lower_int_cmp_node(ctx, tid); }
  if (op == NOP_BVNEGO || (op >= NOP_BVULT && op <= NOP_BVSDIVO)) {
    return lower_bv_pred_node(ctx, tid);
  }
  return expected<u32, BvLowerErr>::err(BvLowerErr::UNSUPPORTED_OP);
}

static inline bool is_bv_th_leaf(ProbView const & pv, u32 idx) {
  u32 op = pv.node_op(idx);
  u32 ar = pv.node_ar(idx);
  if (op == 0x0080u || op == 0x0094u || ar == AR_SYMAPP) { return true; }
  if ((op == NOP_EQ || op == NOP_DISTINCT) && pv.child_count(idx) == 2u &&
      pv.node_sort_kind(pv.child_at(idx, 0u)) == 4u) {
    return true;
  }
  return false;
}

u64 run_lower_pipeline(BvLowerCtx & ctx, u8 *out_ptr, u64 out_cap, bool emit_tail) {
  u32 n_nodes = ctx.pv.n_nodes;
  for (u32 i = 0u; i < n_nodes; i = i + 1u) {
    ctx.need_flags[i] = 0u;
    ctx.val_map[i] = CPC_NONE_ID;
  }
  for (u32 y = 0u; y < ctx.pv.n_syms; y = y + 1u) { ctx.sym_to_var[y] = CPC_NONE_ID; }
  for (u32 a = 0u; a < ctx.pv.n_asserts; a = a + 1u) {
    ctx.need_flags[ctx.pv.get_assert(a)] = NEED_VAL;
  }
  for (u32 e = 0u; e < ctx.n_extra_conjs; e = e + 1u) {
    u32 etid = ctx.extra_conjs[e];
    if (etid >= n_nodes || ctx.pv.node_sort_kind(etid) != SORT_BOOL) { return 0ULL; }
    ctx.need_flags[etid] = NEED_VAL;
  }
  u32 idx = n_nodes;
  while (idx > 0u) {
    idx = idx - 1u;
    if (ctx.need_flags[idx] == 0u) { continue; }
    if (ctx.allow_th_vars != 0u && is_bv_th_leaf(ctx.pv, idx)) { continue; }
    u32 nc = ctx.pv.child_count(idx);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      ctx.need_flags[ctx.pv.child_at(idx, k)] = NEED_VAL;
    }
  }
  for (u32 i = 0u; i < n_nodes; i = i + 1u) {
    if (ctx.need_flags[i] == 0u) { continue; }
    u32 sk = ctx.pv.node_sort_kind(i);
    if (sk == SORT_INT || (ctx.allow_th_vars != 0u && sk == 4u)) { continue; }
    if (sk == SORT_BV) {
      u32 bw = ctx.pv.node_bv_width(i);
      auto res = (ctx.allow_th_vars != 0u && is_bv_th_leaf(ctx.pv, i))
                   ? ctx.add_def_var(i, bw)
                   : lower_bv_term_node(ctx, i, bw);
      if (!res.is_ok()) { return 0ULL; }
      ctx.val_map[i] = res.value_unchecked();
    } else if (sk == SORT_BOOL) {
      u32 bn = CPC_NONE_ID;
      if (ctx.allow_th_vars != 0u && is_bv_th_leaf(ctx.pv, i)) {
        auto vn = ctx.add_def_var(i, 1u);
        if (!vn.is_ok()) { return 0ULL; }
        auto gn = ctx.emit_node(BB_OP_GETLSBD, 1u, vn.value_unchecked(), 0u, 0u);
        if (!gn.is_ok()) { return 0ULL; }
        bn = gn.value_unchecked();
      } else {
        auto res = lower_bool_node(ctx, i);
        if (!res.is_ok()) { return 0ULL; }
        bn = res.value_unchecked();
      }
      ctx.val_map[i] = bn;
    } else {
      return 0ULL;
    }
  }
  auto t_true = ctx.mk_bconst(1u);
  if (!t_true.is_ok()) { return 0ULL; }
  u32 root_bb = t_true.value_unchecked();
  for (u32 a = 0u; a < ctx.pv.n_asserts; a = a + 1u) {
    auto g = ctx.emit_node(BB_OP_GATE_AND, 1u, root_bb,
                           ctx.val_map[ctx.pv.get_assert(a)], 0u);
    if (!g.is_ok()) { return 0ULL; }
    root_bb = g.value_unchecked();
  }
  for (u32 e = 0u; e < ctx.n_extra_conjs; e = e + 1u) {
    auto g = ctx.emit_node(BB_OP_GATE_AND, 1u, root_bb,
                           ctx.val_map[ctx.extra_conjs[e]], 0u);
    if (!g.is_ok()) { return 0ULL; }
    root_bb = g.value_unchecked();
  }
  for (u32 d = 0u; d < ctx.n_def_conjs; d = d + 1u) {
    auto g = ctx.emit_node(BB_OP_GATE_AND, 1u, root_bb, ctx.def_conjs[d], 0u);
    if (!g.is_ok()) { return 0ULL; }
    root_bb = g.value_unchecked();
  }
  u64 total_words = 8ULL + (static_cast<u64>(ctx.n_vars) << 1) +
                    static_cast<u64>(ctx.n_cwords) + static_cast<u64>(ctx.n_bb_nodes) * 5ULL;
  u64 total_bytes = total_words << 2;
  if (out_ptr == nullptr || total_bytes > out_cap) { return 0ULL; }
  u64 tail_off = align8_u64(total_bytes);
  u64 lrat_off = align8_u64(tail_off + 16ULL +
                            (static_cast<u64>(ctx.n_vars) + static_cast<u64>(n_nodes)) * 4ULL);
  if (emit_tail && (lrat_off > out_cap || lrat_off > 0x7FFFFFFFULL)) { return 0ULL; }
  write_u32_le(out_ptr, 0ULL, BVP_WIRE_MAGIC);
  write_u32_le(out_ptr, 4ULL, BVP_WIRE_VERSION);
  write_u32_le(out_ptr, 8ULL, ctx.n_vars);
  write_u32_le(out_ptr, 12ULL, ctx.n_bb_nodes);
  write_u32_le(out_ptr, 16ULL, ctx.n_cwords);
  write_u32_le(out_ptr, 20ULL, root_bb);
  write_u32_le(out_ptr, 24ULL, 0u);
  write_u32_le(out_ptr, 28ULL, 0u);
  u64 pos = 32ULL;
  for (u32 v = 0u; v < ctx.n_vars; v = v + 1u) {
    write_u32_le(out_ptr, pos, v);
    write_u32_le(out_ptr, pos + 4ULL, ctx.var_widths[v]);
    pos = pos + 8ULL;
  }
  for (u32 cw = 0u; cw < ctx.n_cwords; cw = cw + 1u) {
    write_u32_le(out_ptr, pos, ctx.cwords[cw]);
    pos = pos + 4ULL;
  }
  u64 nwords = static_cast<u64>(ctx.n_bb_nodes) * 5ULL;
  for (u64 nw = 0ULL; nw < nwords; nw = nw + 1ULL) {
    write_u32_le(out_ptr, pos, ctx.bb_nodes[nw]);
    pos = pos + 4ULL;
  }
  if (emit_tail) {
    for (u64 z = total_bytes; z < lrat_off; z = z + 1ULL) { out_ptr[z] = 0u; }
    write_u32_le(out_ptr, tail_off + 0ULL, ctx.n_vars);
    write_u32_le(out_ptr, tail_off + 4ULL, n_nodes);
    write_u32_le(out_ptr, tail_off + 8ULL, static_cast<u32>(lrat_off));
    write_u32_le(out_ptr, tail_off + 12ULL, 0u);
    u64 mpos = tail_off + 16ULL;
    for (u32 v = 0u; v < ctx.n_vars; v = v + 1u) {
      write_u32_le(out_ptr, mpos, ctx.var_tids[v]);
      mpos = mpos + 4ULL;
    }
    for (u32 i = 0u; i < n_nodes; i = i + 1u) {
      write_u32_le(out_ptr, mpos, ctx.val_map[i]);
      mpos = mpos + 4ULL;
    }
  }
  return total_bytes;
}

static BvLowerCtx *init_bv_lower_ctx(const u8 *prob_ptr, u64 prob_len,
                                     u8 *work_ptr, u64 work_cap) {
  if (work_ptr == nullptr) { return nullptr; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap < pad + static_cast<u64>(sizeof(BvLowerCtx)) + 256ULL) { return nullptr; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  BvLowerCtx *ctx = reinterpret_cast<BvLowerCtx *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, ctx->pv)) { return nullptr; }
  u64 off = align8_u64(static_cast<u64>(sizeof(BvLowerCtx)));
  u32 n_syms = ctx->pv.n_syms;
  u32 n_nodes = ctx->pv.n_nodes;
  u32 max_v = n_syms + n_nodes + 1u;
  u64 sym_map_b = align8_u64(static_cast<u64>(n_syms + 1u) * 4ULL);
  u64 var_tid_b = align8_u64(static_cast<u64>(max_v) * 4ULL);
  u64 var_wid_b = align8_u64(static_cast<u64>(max_v) * 4ULL);
  u64 def_cj_b  = align8_u64(static_cast<u64>(n_nodes + 1u) * 4ULL);
  u64 val_map_b = align8_u64(static_cast<u64>(n_nodes + 1u) * 4ULL);
  u64 need_fl_b = align8_u64(static_cast<u64>(n_nodes + 1u));
  u64 fixed = off + sym_map_b + var_tid_b + var_wid_b + def_cj_b + val_map_b + need_fl_b;
  if (avail <= fixed || avail - fixed < 256ULL) { return nullptr; }
  ctx->sym_to_var = reinterpret_cast<u32 *>(wbase + off); off = off + sym_map_b;
  ctx->var_tids   = reinterpret_cast<u32 *>(wbase + off); off = off + var_tid_b;
  ctx->var_widths = reinterpret_cast<u32 *>(wbase + off); off = off + var_wid_b;
  ctx->def_conjs  = reinterpret_cast<u32 *>(wbase + off); off = off + def_cj_b;
  ctx->val_map    = reinterpret_cast<u32 *>(wbase + off); off = off + val_map_b;
  ctx->need_flags = wbase + off;                          off = off + need_fl_b;
  u64 rem = avail - off;
  u64 cw_bytes = align8_u64(rem >> 3);
  if (cw_bytes < 64ULL || rem <= cw_bytes + 64ULL) { return nullptr; }
  u64 nd_bytes = rem - cw_bytes;
  ctx->cwords = reinterpret_cast<u32 *>(wbase + off);
  ctx->bb_nodes = reinterpret_cast<u32 *>(wbase + off + cw_bytes);
  ctx->n_vars = 0u;
  ctx->max_vars = max_v;
  ctx->n_def_conjs = 0u;
  ctx->max_def_conjs = n_nodes + 1u;
  ctx->n_cwords = 0u;
  u64 mcw = cw_bytes >> 2;
  ctx->max_cwords = (mcw > 0x3FFFFFFFu) ? 0x3FFFFFFFu : static_cast<u32>(mcw);
  ctx->n_bb_nodes = 0u;
  u64 mnd = (nd_bytes >> 2) / 5ULL;
  ctx->max_bb_nodes = (mnd > 0x0FFFFFFFu) ? 0x0FFFFFFFu : static_cast<u32>(mnd);
  ctx->atom_sum = 0ULL;
  ctx->cached_bfalse = CPC_NONE_ID;
  ctx->cached_btrue  = CPC_NONE_ID;
  ctx->cached_bv1_0  = CPC_NONE_ID;
  ctx->cached_bv1_1  = CPC_NONE_ID;
  ctx->allow_th_vars = 0u;
  ctx->n_extra_conjs = 0u;
  ctx->extra_conjs   = nullptr;
  return ctx;
}

u64 bv_lower_prob_core(const u8 *prob_ptr, u64 prob_len_and_mode,
                       u8 *out_ptr, u64 out_cap,
                       u8 *work_ptr, u64 work_cap) {
  bool emit_tail = (prob_len_and_mode >> 62) != 0ULL;
  u64 prob_len = prob_len_and_mode & 0x3FFFFFFFFFFFFFFFULL;
  if (out_ptr == nullptr) { return 0ULL; }
  BvLowerCtx *ctx = init_bv_lower_ctx(prob_ptr, prob_len, work_ptr, work_cap);
  if (ctx == nullptr) { return 0ULL; }
  return run_lower_pipeline(*ctx, out_ptr, out_cap, emit_tail);
}

extern \"C\" u64 sundance_bv_lower_prob(const u8 *prob_ptr, u64 prob_len,
                                        u8 *out_ptr, u64 out_cap,
                                        u8 *work_ptr, u64 work_cap) {
  if (prob_len > 0xFFFFFFFFULL) { return 0ULL; }
  return bv_lower_prob_core(prob_ptr, prob_len, out_ptr, out_cap, work_ptr, work_cap);
}

extern \"C\" u64 sundance_bv_lower_sub_art(const u8 *prob_ptr, u64 prob_len,
                                           u8 *out_ptr, u64 out_cap,
                                           u8 *work_ptr, u64 work_cap) {
  if (prob_len > 0xFFFFFFFFULL) { return 0ULL; }
  return bv_lower_prob_core(prob_ptr, prob_len | (1ULL << 62), out_ptr, out_cap,
                            work_ptr, work_cap);
}

extern \"C\" u64 sundance_bv_lower_sub_art_ext(const u8 *prob_ptr, u64 prob_len_and_n_extra,
                                               const u32 *extra_conjs, u8 *out_ptr,
                                               u64 out_cap, const u64 *work_pair2) {
  if (out_ptr == nullptr || work_pair2 == nullptr) { return 0ULL; }
  u64 prob_len = prob_len_and_n_extra & 0xFFFFFFFFULL;
  u32 n_extra  = static_cast<u32>(prob_len_and_n_extra >> 32);
  if (n_extra > 0u && extra_conjs == nullptr) { return 0ULL; }
  u8 *work_ptr = reinterpret_cast<u8 *>(work_pair2[0]);
  u64 work_cap = work_pair2[1];
  BvLowerCtx *ctx = init_bv_lower_ctx(prob_ptr, prob_len, work_ptr, work_cap);
  if (ctx == nullptr) { return 0ULL; }
  ctx->allow_th_vars = 1u;
  ctx->n_extra_conjs = n_extra;
  ctx->extra_conjs   = extra_conjs;
  return run_lower_pipeline(*ctx, out_ptr, out_cap, true);
}

} // namespace sundance::bv
"

/-- Combined acyclic function list of `BvLower` (`<= 6` SysV args per fn). -/
def bvLowerFns : List Fn :=
  bv_lower_fns ++ bv_lower_entry_fns

/-- Standalone `LeanQbe.T.Module` for `BvLower` (`0` externs, `0` exits). -/
def bvLowerModule : LeanQbe.T.Module :=
  { fns := bvLowerFns, externs := [], exits := [] }

end

#guard bvLowerModule.checkAcyclic == true
#guard bvLowerModule.externs.isEmpty
#guard bvLowerModule.exits.isEmpty
#guard bvLowerModule.fns.all (fun f => f.as.length <= 6)

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function in `bvLowerModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem bvLowerModule_wf : ∀ f ∈ bvLowerModule.fns, f.Wf :=
  append_wf bv_lower_fns_wf bv_lower_entry_fns_wf

end

end LeanQbe.T.Examples.Sundance.Src.BvLower
