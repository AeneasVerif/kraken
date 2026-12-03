/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
import LeanQbe.T.Frontend.C0.Elab

/-!
# CEC Front-Door Shared C0 Header & Primitives (`Cec/FrontDoor/Src/Header.lean`)

Defines `CecPairDesc` (`64` bytes), `FdCtx` (`200` bytes) via
`c0_header! "cec_frontdoor_internal.h"` with `_Static_assert` checks, plus low-level byte/varint/
decimal readers and LE word writer (`fd_rd32`, `fd_wr32`, `fd_rd32_at`, `fd_pch`, `fd_pnum`,
`fd_pvarint`).

Strictly data-pure (`0` proof/spec/lemma/ISA/Kissat/Kitten dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

/-! ## 1. Protocol & Layout Constants -/

def fdCec2Magic : Nat := 0x32434543
def fdCec2Version : Nat := 2
def fdRmapMagic : Nat := 0x31504D52
def fdRmapVersion : Nat := 1
def fdRmapFree : Nat := 0xFFFFFFFF
def fdRmapConst0 : Nat := 0xFFFFFFFE
def fdRmapConst1 : Nat := 0xFFFFFFFD
def fdNone : Nat := 0xFFFFFFFF
def fdAigerMaxM : Nat := 0x03FFFFFE
def fdCecMaxNodes : Nat := 0x04000000
def fdCecMaxOut : Nat := 65536
def fdAccept : BitVec 64 := 20#64
def fdSat : BitVec 64 := 10#64
def fdReject : BitVec 64 := 0#64
def fdPairDescBytes : Nat := 64
def fdCtxBytes : Nat := 200

/-! ## 2. Shared C0 Internal Header (`c0_header! "cec_frontdoor_internal.h"`) -/

c0_header! "cec_frontdoor_internal.h" "
#define FD_CEC2_MAGIC      0x32434543u
#define FD_CEC2_VERSION    2u
#define FD_RMAP_MAGIC      0x31504D52u
#define FD_RMAP_VERSION    1u
#define FD_RMAP_FREE       0xFFFFFFFFu
#define FD_RMAP_CONST0     0xFFFFFFFEu
#define FD_RMAP_CONST1     0xFFFFFFFDu
#define FD_NONE            0xFFFFFFFFu
#define FD_AIGER_MAX_M     0x03FFFFFEu
#define FD_CEC_MAX_NODES   0x04000000u
#define FD_CEC_MAX_OUT     65536u
#define FD_ACCEPT          20ULL
#define FD_SAT             10ULL
#define FD_REJECT          0ULL
#define FD_PAIR_DESC_BYTES 64ULL
#define FD_CTX_BYTES       200ULL

typedef C0_RET2(bool, u32)      fd_bool_u32;
typedef C0_RET2(bool, u64)      fd_bool_u64;
typedef C0_RET3(bool, u64, u32) fd_bool_u64_u32;

typedef struct {
  u64 aig0_ptr;
  u64 aig0_len;
  u64 aig1_ptr;
  u64 aig1_len;
  u64 rmap_ptr;
  u64 rmap_len;
  u64 work_ptr;
  u64 work_cap;
} CecPairDesc;

_Static_assert(sizeof(CecPairDesc) == 64, \"CecPairDesc must be 64 bytes\");
_Static_assert(offsetof(CecPairDesc, aig0_ptr) == 0, \"CecPairDesc.aig0_ptr offset\");
_Static_assert(offsetof(CecPairDesc, aig0_len) == 8, \"CecPairDesc.aig0_len offset\");
_Static_assert(offsetof(CecPairDesc, aig1_ptr) == 16, \"CecPairDesc.aig1_ptr offset\");
_Static_assert(offsetof(CecPairDesc, aig1_len) == 24, \"CecPairDesc.aig1_len offset\");
_Static_assert(offsetof(CecPairDesc, rmap_ptr) == 32, \"CecPairDesc.rmap_ptr offset\");
_Static_assert(offsetof(CecPairDesc, rmap_len) == 40, \"CecPairDesc.rmap_len offset\");
_Static_assert(offsetof(CecPairDesc, work_ptr) == 48, \"CecPairDesc.work_ptr offset\");
_Static_assert(offsetof(CecPairDesc, work_cap) == 56, \"CecPairDesc.work_cap offset\");

typedef struct {
  u64 aig0_ptr;
  u64 aig0_len;
  u64 pos0;
  u64 aig1_ptr;
  u64 aig1_len;
  u64 pos1;
  u64 rmap_ptr;
  u64 rmap_len;
  u64 work_ptr;
  u64 work_cap;
  u64 cec2_len;
  u64 pi_val;
  u64 remap1_latch;
  u64 lnxt0;
  u64 out0;
  u64 lnxt1;
  u64 out1;
  u32 M0;
  u32 I0;
  u32 L0;
  u32 O0;
  u32 A0;
  u32 M1;
  u32 I1;
  u32 L1;
  u32 O1;
  u32 A1;
  u32 n_free;
  u32 n_mapped;
  u32 n_pi_const;
  u32 n_pi_m;
  u32 n_gates_m;
  u32 n_out_m;
} FdCtx;

_Static_assert(sizeof(FdCtx) == 200, \"FdCtx must be 200 bytes\");
_Static_assert(offsetof(FdCtx, aig0_ptr) == 0, \"FdCtx.aig0_ptr offset\");
_Static_assert(offsetof(FdCtx, aig0_len) == 8, \"FdCtx.aig0_len offset\");
_Static_assert(offsetof(FdCtx, pos0) == 16, \"FdCtx.pos0 offset\");
_Static_assert(offsetof(FdCtx, aig1_ptr) == 24, \"FdCtx.aig1_ptr offset\");
_Static_assert(offsetof(FdCtx, aig1_len) == 32, \"FdCtx.aig1_len offset\");
_Static_assert(offsetof(FdCtx, pos1) == 40, \"FdCtx.pos1 offset\");
_Static_assert(offsetof(FdCtx, rmap_ptr) == 48, \"FdCtx.rmap_ptr offset\");
_Static_assert(offsetof(FdCtx, rmap_len) == 56, \"FdCtx.rmap_len offset\");
_Static_assert(offsetof(FdCtx, work_ptr) == 64, \"FdCtx.work_ptr offset\");
_Static_assert(offsetof(FdCtx, work_cap) == 72, \"FdCtx.work_cap offset\");
_Static_assert(offsetof(FdCtx, cec2_len) == 80, \"FdCtx.cec2_len offset\");
_Static_assert(offsetof(FdCtx, pi_val) == 88, \"FdCtx.pi_val offset\");
_Static_assert(offsetof(FdCtx, remap1_latch) == 96, \"FdCtx.remap1_latch offset\");
_Static_assert(offsetof(FdCtx, lnxt0) == 104, \"FdCtx.lnxt0 offset\");
_Static_assert(offsetof(FdCtx, out0) == 112, \"FdCtx.out0 offset\");
_Static_assert(offsetof(FdCtx, lnxt1) == 120, \"FdCtx.lnxt1 offset\");
_Static_assert(offsetof(FdCtx, out1) == 128, \"FdCtx.out1 offset\");
_Static_assert(offsetof(FdCtx, M0) == 136, \"FdCtx.M0 offset\");
_Static_assert(offsetof(FdCtx, I0) == 140, \"FdCtx.I0 offset\");
_Static_assert(offsetof(FdCtx, L0) == 144, \"FdCtx.L0 offset\");
_Static_assert(offsetof(FdCtx, O0) == 148, \"FdCtx.O0 offset\");
_Static_assert(offsetof(FdCtx, A0) == 152, \"FdCtx.A0 offset\");
_Static_assert(offsetof(FdCtx, M1) == 156, \"FdCtx.M1 offset\");
_Static_assert(offsetof(FdCtx, I1) == 160, \"FdCtx.I1 offset\");
_Static_assert(offsetof(FdCtx, L1) == 164, \"FdCtx.L1 offset\");
_Static_assert(offsetof(FdCtx, O1) == 168, \"FdCtx.O1 offset\");
_Static_assert(offsetof(FdCtx, A1) == 172, \"FdCtx.A1 offset\");
_Static_assert(offsetof(FdCtx, n_free) == 176, \"FdCtx.n_free offset\");
_Static_assert(offsetof(FdCtx, n_mapped) == 180, \"FdCtx.n_mapped offset\");
_Static_assert(offsetof(FdCtx, n_pi_const) == 184, \"FdCtx.n_pi_const offset\");
_Static_assert(offsetof(FdCtx, n_pi_m) == 188, \"FdCtx.n_pi_m offset\");
_Static_assert(offsetof(FdCtx, n_gates_m) == 192, \"FdCtx.n_gates_m offset\");
_Static_assert(offsetof(FdCtx, n_out_m) == 196, \"FdCtx.n_out_m offset\");
"

end

namespace Header

@[expose] public section

fd_c0! fd_hdr "
#include \"cec_frontdoor_internal.h\"

u32 fd_rd32(const u8 *p) {
  u32 b0 = (u32)p[0];
  u32 b1 = (u32)p[1];
  u32 b2 = (u32)p[2];
  u32 b3 = (u32)p[3];
  return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

void fd_wr32(u8 *p, u32 v) {
  p[0] = (u8)(v & 0xFFu);
  p[1] = (u8)((v >> 8) & 0xFFu);
  p[2] = (u8)((v >> 16) & 0xFFu);
  p[3] = (u8)((v >> 24) & 0xFFu);
}

fd_bool_u32 fd_rd32_at(const u8 *b, u64 n, u64 pos) {
  if (pos > n || n - pos < 4ULL) {
    return C0_TUP2(fd_bool_u32, false, 0u);
  }
  return C0_TUP2(fd_bool_u32, true, fd_rd32(b + pos));
}

fd_bool_u64 fd_pch(const u8 *b, u64 n, u64 pos, u8 c) {
  if (pos >= n || b[pos] != c) {
    return C0_TUP2(fd_bool_u64, false, pos);
  }
  return C0_TUP2(fd_bool_u64, true, pos + 1ULL);
}

fd_bool_u64_u32 fd_pnum(const u8 *b, u64 n, u64 pos) {
  u64 p = pos;
  u64 v = 0ULL;
  u32 nd = 0u;
  while (p < n && b[p] >= (u8)48 && b[p] <= (u8)57) {
    v = v * 10ULL + (u64)(b[p] - (u8)48);
    nd = nd + 1u;
    p = p + 1ULL;
    if (nd > 10u || v > 0xFFFFFFFFULL) {
      return C0_TUP3(fd_bool_u64_u32, false, p, 0u);
    }
  }
  if (nd == 0u) {
    return C0_TUP3(fd_bool_u64_u32, false, p, 0u);
  }
  return C0_TUP3(fd_bool_u64_u32, true, p, (u32)v);
}

fd_bool_u64_u32 fd_pvarint(const u8 *b, u64 n, u64 pos) {
  u64 p = pos;
  u64 x = 0ULL;
  u32 i = 0u;
  while (i < 5u) {
    if (p >= n) {
      return C0_TUP3(fd_bool_u64_u32, false, p, 0u);
    }
    u8 c = b[p];
    p = p + 1ULL;
    x = x | ((u64)(c & (u8)0x7F) << (7u * i));
    if ((c & (u8)0x80) == (u8)0) {
      if (x > 0xFFFFFFFFULL) {
        return C0_TUP3(fd_bool_u64_u32, false, p, 0u);
      }
      return C0_TUP3(fd_bool_u64_u32, true, p, (u32)x);
    }
    i = i + 1u;
  }
  return C0_TUP3(fd_bool_u64_u32, false, p, 0u);
}
"

theorem fd_rd32_wf : Func.Wf fd_rd32_body := by fd_wf_reify
theorem fd_wr32_wf : Func.Wf fd_wr32_body := by fd_wf_reify
theorem fd_rd32_at_wf : Func.Wf fd_rd32_at_body := by fd_wf_reify
theorem fd_pch_wf : Func.Wf fd_pch_body := by fd_wf_reify
theorem fd_pnum_wf : Func.Wf fd_pnum_body := by fd_wf_reify
theorem fd_pvarint_wf : Func.Wf fd_pvarint_body := by fd_wf_reify

end

end Header

end LeanQbe.T.Examples.Cec.FrontDoor.Src
