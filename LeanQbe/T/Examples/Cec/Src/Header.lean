/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab
import LeanQbe.T.Frontend.C0.Elab

/-!
# CEC v2 Shared C0 Header & Core Reader/Context Helpers (`Cec/Src/Header.lean`)

Single source of truth for `CEC2`/`CEH2` wire format constants, the `240`-byte scalar
`CecCtx` state layout with `_Static_assert`s, little-endian stream readers (`cec_rd32`,
`cec_rd32_at`, `cec_next_u32`, `cec_hint_u32`), literal substitution (`cec_subst_lit`), and
cone parsing (`cec_read_cone`).

Strictly data-pure (`0` proof/spec/lemma/ISA/LRAT/ARiSCA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

/-! ## 1. `CEC2` / `CEH2` Constants -/

def cec2Magic : Nat := 0x32434543
def cec2Version : Nat := 2
def ceh2Magic : Nat := 0x32484543
def cecOpStrash : Nat := 1
def cecOpEquivSat : Nat := 2
def cecOpEquivArtCut : Nat := 3
def cecOpOutputSat : Nat := 4
def cecOpCexPi : Nat := 5
def cecOpEquivSim : Nat := 6
def cecOpReStrash : Nat := 7
def cecOpEquivArtCutAux : Nat := 8
def cecNone : Nat := 0xFFFFFFFF
def cecMaxNodes : Nat := 0x04000000
def cecMaxOut : Nat := 1048576
def cecDimacsBound : Nat := 268435456
def cecKittenMinAvail : Nat := 524288
def cecK6MaxV : Nat := 8192
def cecK6TickLim : Nat := 16384
def cecK6TickMax : Nat := 1048576
def cecKittenQueryFuel : Nat := 1000000
def cecKissatFuelOff : Nat := 168
def cecKissatGlueUsedOff : Nat := 432
def cecKissatScrCapOff : Nat := 928
def cecSimMaxCut : Nat := 12
def cecSatFuel : Nat := 100000000
def cecAccept : BitVec 64 := 20#64
def cecSat : BitVec 64 := 10#64
def cecReject : BitVec 64 := 0#64
def cecCtxBytes : Nat := 240

/-! ## 2. Shared C0 Internal Header (`c0_header! "cec_internal.h"`) -/

c0_header! "cec_internal.h" "
#define CEC2_MAGIC            0x32434543u
#define CEC2_VERSION          2u
#define CEH2_MAGIC            0x32484543u
#define CEC_OP_STRASH         1u
#define CEC_OP_EQUIV_SAT      2u
#define CEC_OP_EQUIV_ART_CUT  3u
#define CEC_OP_OUTPUT_SAT     4u
#define CEC_OP_CEX_PI         5u
#define CEC_OP_EQUIV_SIM      6u
#define CEC_OP_RE_STRASH      7u
#define CEC_OP_EQUIV_ART_CUT_AUX 8u
#define CEC_NONE              0xFFFFFFFFu
#define CEC_MAX_NODES         0x04000000u
#define CEC_MAX_OUT           1048576u
#define CEC_DIMACS_BOUND      268435456ULL
#define CEC_KITTEN_MIN_AVAIL  524288ULL
#define CEC_K6_MAX_V          8192u
#define CEC_K6_TICK_LIM       16384ULL
#define CEC_K6_TICK_MAX       1048576ULL
#define CEC_KITTEN_QUERY_FUEL 1000000ULL
#define CEC_KISSAT_FUEL_OFF   168ULL
#define CEC_KISSAT_GLUE_USED_OFF 432ULL
#define CEC_KISSAT_SCRCAP_OFF    928ULL
#define CEC_SIM_MAX_CUT       12u
#define CEC_SAT_FUEL          100000000ULL
#define CEC_ACCEPT            20ULL
#define CEC_SAT               10ULL
#define CEC_REJECT            0ULL
#define CEC_CTX_BYTES         240ULL

typedef C0_RET2(bool, u32) cec_bool_u32;
typedef C0_RET2(u32, u32)  cec_u32_u32;

typedef struct {
  u64 work_base;
  u64 work_end;
  u64 prob_ptr;
  u64 pos_ptr;
  u64 prob_end;
  u64 hints_ptr;
  u64 hints_pos;
  u64 hints_end;
  u64 orig_aig;
  u64 new_aig;
  u64 subst;
  u64 ht;
  u64 out_pairs;
  u64 node_to_local;
  u64 local_to_node;
  u64 cone_buf;
  u64 lits_buf;
  u64 dimacs_buf;
  u64 sub_work;
  u64 kissat_hdr;
  u64 vm_ctx;
  u64 wasm_fuel;
  u64 sat_fuel;
  u32 n_pi;
  u32 n_gates;
  u32 orig_len;
  u32 n_out;
  u32 n_ops;
  u32 cur;
  u32 new_len;
  u32 new_cap;
  u32 ht_cap;
  u32 dimacs_cap;
  u32 kitten_ok;
  u32 kitten_max_v;
  u32 out_ok;
  u32 cex_found;
} CecCtx;

_Static_assert(sizeof(CecCtx) == 240, \"CecCtx must be 240 bytes\");
_Static_assert(offsetof(CecCtx, work_base) == 0, \"CecCtx.work_base offset\");
_Static_assert(offsetof(CecCtx, work_end) == 8, \"CecCtx.work_end offset\");
_Static_assert(offsetof(CecCtx, prob_ptr) == 16, \"CecCtx.prob_ptr offset\");
_Static_assert(offsetof(CecCtx, pos_ptr) == 24, \"CecCtx.pos_ptr offset\");
_Static_assert(offsetof(CecCtx, prob_end) == 32, \"CecCtx.prob_end offset\");
_Static_assert(offsetof(CecCtx, hints_ptr) == 40, \"CecCtx.hints_ptr offset\");
_Static_assert(offsetof(CecCtx, hints_pos) == 48, \"CecCtx.hints_pos offset\");
_Static_assert(offsetof(CecCtx, hints_end) == 56, \"CecCtx.hints_end offset\");
_Static_assert(offsetof(CecCtx, orig_aig) == 64, \"CecCtx.orig_aig offset\");
_Static_assert(offsetof(CecCtx, new_aig) == 72, \"CecCtx.new_aig offset\");
_Static_assert(offsetof(CecCtx, subst) == 80, \"CecCtx.subst offset\");
_Static_assert(offsetof(CecCtx, ht) == 88, \"CecCtx.ht offset\");
_Static_assert(offsetof(CecCtx, out_pairs) == 96, \"CecCtx.out_pairs offset\");
_Static_assert(offsetof(CecCtx, node_to_local) == 104, \"CecCtx.node_to_local offset\");
_Static_assert(offsetof(CecCtx, local_to_node) == 112, \"CecCtx.local_to_node offset\");
_Static_assert(offsetof(CecCtx, cone_buf) == 120, \"CecCtx.cone_buf offset\");
_Static_assert(offsetof(CecCtx, lits_buf) == 128, \"CecCtx.lits_buf offset\");
_Static_assert(offsetof(CecCtx, dimacs_buf) == 136, \"CecCtx.dimacs_buf offset\");
_Static_assert(offsetof(CecCtx, sub_work) == 144, \"CecCtx.sub_work offset\");
_Static_assert(offsetof(CecCtx, kissat_hdr) == 152, \"CecCtx.kissat_hdr offset\");
_Static_assert(offsetof(CecCtx, vm_ctx) == 160, \"CecCtx.vm_ctx offset\");
_Static_assert(offsetof(CecCtx, wasm_fuel) == 168, \"CecCtx.wasm_fuel offset\");
_Static_assert(offsetof(CecCtx, sat_fuel) == 176, \"CecCtx.sat_fuel offset\");
_Static_assert(offsetof(CecCtx, n_pi) == 184, \"CecCtx.n_pi offset\");
_Static_assert(offsetof(CecCtx, n_gates) == 188, \"CecCtx.n_gates offset\");
_Static_assert(offsetof(CecCtx, orig_len) == 192, \"CecCtx.orig_len offset\");
_Static_assert(offsetof(CecCtx, n_out) == 196, \"CecCtx.n_out offset\");
_Static_assert(offsetof(CecCtx, n_ops) == 200, \"CecCtx.n_ops offset\");
_Static_assert(offsetof(CecCtx, cur) == 204, \"CecCtx.cur offset\");
_Static_assert(offsetof(CecCtx, new_len) == 208, \"CecCtx.new_len offset\");
_Static_assert(offsetof(CecCtx, new_cap) == 212, \"CecCtx.new_cap offset\");
_Static_assert(offsetof(CecCtx, ht_cap) == 216, \"CecCtx.ht_cap offset\");
_Static_assert(offsetof(CecCtx, dimacs_cap) == 220, \"CecCtx.dimacs_cap offset\");
_Static_assert(offsetof(CecCtx, kitten_ok) == 224, \"CecCtx.kitten_ok offset\");
_Static_assert(offsetof(CecCtx, kitten_max_v) == 228, \"CecCtx.kitten_max_v offset\");
_Static_assert(offsetof(CecCtx, out_ok) == 232, \"CecCtx.out_ok offset\");
_Static_assert(offsetof(CecCtx, cex_found) == 236, \"CecCtx.cex_found offset\");
"

end

/-! ## 3. Core C0 Helpers (`cec_hdr_fns`) -/

namespace Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src

@[expose] public section

cec_c0! cec_hdr "
#include \"cec_internal.h\"

u32 cec_rd32(const u8 *p) {
  u32 b0 = (u32)p[0];
  u32 b1 = (u32)p[1];
  u32 b2 = (u32)p[2];
  u32 b3 = (u32)p[3];
  return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

cec_bool_u32 cec_rd32_at(u64 pos, u64 end) {
  if (pos > end || end - pos < 4ULL) {
    return C0_TUP2(cec_bool_u32, false, 0u);
  }
  return C0_TUP2(cec_bool_u32, true, cec_rd32((const u8 *)pos));
}

cec_bool_u32 cec_next_u32(CecCtx *cx) {
  bool ok = false;
  u32 v = 0u;
  C0_TIE2(ok, v, cec_rd32_at(cx->pos_ptr, cx->prob_end));
  if (!ok) { return C0_TUP2(cec_bool_u32, false, 0u); }
  cx->pos_ptr = cx->pos_ptr + 4ULL;
  return C0_TUP2(cec_bool_u32, true, v);
}

cec_bool_u32 cec_hint_u32(CecCtx *cx) {
  bool ok = false;
  u32 v = 0u;
  C0_TIE2(ok, v, cec_rd32_at(cx->hints_pos, cx->hints_end));
  if (!ok) { return C0_TUP2(cec_bool_u32, false, 0u); }
  cx->hints_pos = cx->hints_pos + 4ULL;
  return C0_TUP2(cec_bool_u32, true, v);
}

u32 cec_subst_lit(const u32 *subst, u32 l) {
  return subst[l >> 1] ^ (l & 1u);
}

bool cec_read_cone(CecCtx *cx, u32 n_cone) {
  if (n_cone > cx->new_len) { return false; }
  u32 *cone = (u32 *)cx->cone_buf;
  u32 prev = cx->n_pi;
  u32 i = 0u;
  bool ok = false;
  u32 nd = 0u;
  while (i < n_cone) {
    C0_TIE2(ok, nd, cec_hint_u32(cx));
    if (!ok) { return false; }
    if (nd <= prev || nd >= cx->new_len) { return false; }
    cone[i] = nd;
    prev = nd;
    i = i + 1u;
  }
  return true;
}
"

theorem cec_rd32_wf : Func.Wf cec_rd32_body := by cec_wf_reify
theorem cec_rd32_at_wf : Func.Wf cec_rd32_at_body := by cec_wf_reify
theorem cec_next_u32_wf : Func.Wf cec_next_u32_body := by cec_wf_reify
theorem cec_hint_u32_wf : Func.Wf cec_hint_u32_body := by cec_wf_reify
theorem cec_subst_lit_wf : Func.Wf cec_subst_lit_body := by cec_wf_reify
theorem cec_read_cone_wf : Func.Wf cec_read_cone_body := by cec_wf_reify

end

end Header

end LeanQbe.T.Examples.Cec.Src
