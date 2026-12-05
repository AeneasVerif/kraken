/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header

/-!
# Binary AIGER 1.9 Header & Property-Section Parser (`Cec/FrontDoor19/Src/Parse19.lean`)

Implements `fd19_parse_fns` (`6` C0 functions, `<= 45` LOC each, `<= 6` args each):
- `fd19_hdr_tail`: parses up to 4 optional space-separated fields ending with `'\n'`, returning
  field `target` (`0` for `B`, `1` for `C`, `2` for `J`, `3` for `F`; `0` if omitted).
- `fd19_hdr_field`: stateless re-scan from byte 0 returning field `target` (`0`..`3`).
- `fd19_parse_hdr`: parses `"aig M I L O A[ B[ C[ J[ F]]]]\n"`, rejects `C != 0` or invalid `M`.
- `fd19_skip_lits`: skips `cnt` (`u64`) literal lines (`lit\n`, `lit <= maxlit`).
- `fd19_sum_sizes`: sums `cnt` justice size lines (`sz\n`) into `u64` (cannot overflow).
- `fd19_skip_props`: skips B, J sizes + J lits, F sections between outputs and AND gates.

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! fd19_parse "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"

extern fd_bool_u64 fd_pch(const u8 *b, u64 n, u64 pos, u8 c);
extern fd_bool_u64_u32 fd_pnum(const u8 *b, u64 n, u64 pos);

fd_bool_u64_u32 fd19_hdr_tail(const u8 *b, u64 n, u64 pos, u32 target) {
  u64 p = pos, p_nl = pos;
  u32 rem = 4u, idx = 0u, ans = 0u, v = 0u;
  bool ok = false;
  while (rem > 0u) {
    C0_TIE2(ok, p_nl, fd_pch(b, n, p, (u8)10));
    if (ok) { return C0_TUP3(fd_bool_u64_u32, true, p_nl, ans); }
    C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));
    if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
    C0_TIE3(ok, p, v, fd_pnum(b, n, p));
    if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
    if (idx == target) { ans = v; }
    idx = idx + 1u;
    rem = rem - 1u;
  }
  C0_TIE2(ok, p_nl, fd_pch(b, n, p, (u8)10));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p_nl, 0u); }
  return C0_TUP3(fd_bool_u64_u32, true, p_nl, ans);
}

fd_bool_u64_u32 fd19_hdr_field(const u8 *b, u64 n, u32 target) {
  u64 p = 0ULL;
  bool ok = false;
  u32 d = 0u;
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)97));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)105));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)103));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, d, fd_pnum(b, n, p));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, d, fd_pnum(b, n, p));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, d, fd_pnum(b, n, p));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, d, fd_pnum(b, n, p));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, d, fd_pnum(b, n, p));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, d, fd19_hdr_tail(b, n, p, target));
  return C0_TUP3(fd_bool_u64_u32, ok, p, d);
}

bool fd19_parse_hdr(FdCtx *cx, u32 is_impl) {
  const u8 *b = (const u8 *)(is_impl == 0u ? cx->aig0_ptr : cx->aig1_ptr);
  u64 n = (is_impl == 0u ? cx->aig0_len : cx->aig1_len);
  u64 p = 0ULL;
  bool ok = false;
  u32 M = 0u, I = 0u, L = 0u, O = 0u, A = 0u, c_val = 0u;
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)97));  if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)105)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)103)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, M, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, I, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, L, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, O, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, A, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE3(ok, p, c_val, fd19_hdr_tail(b, n, p, 1u));
  if (!ok || c_val != 0u) { return false; }
  if (M > FD_AIGER_MAX_M) { return false; }
  if ((u64)M != (u64)I + (u64)L + (u64)A) { return false; }
  if (is_impl == 0u) {
    cx->M0 = M; cx->I0 = I; cx->L0 = L; cx->O0 = O; cx->A0 = A; cx->pos0 = p;
  } else {
    cx->M1 = M; cx->I1 = I; cx->L1 = L; cx->O1 = O; cx->A1 = A; cx->pos1 = p;
  }
  return true;
}

fd_bool_u64 fd19_skip_lits(const u8 *b, u64 n, u64 p, u64 cnt, u32 maxlit) {
  u64 k = 0ULL;
  bool ok = false;
  u32 lit = 0u;
  while (k < cnt) {
    C0_TIE3(ok, p, lit, fd_pnum(b, n, p));
    if (!ok || lit > maxlit) { return C0_TUP2(fd_bool_u64, false, p); }
    C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
    if (!ok) { return C0_TUP2(fd_bool_u64, false, p); }
    k = k + 1ULL;
  }
  return C0_TUP2(fd_bool_u64, true, p);
}

fd19_bool_u64_u64 fd19_sum_sizes(const u8 *b, u64 n, u64 p, u32 cnt) {
  u32 k = 0u, sz = 0u;
  u64 sum = 0ULL;
  bool ok = false;
  while (k < cnt) {
    C0_TIE3(ok, p, sz, fd_pnum(b, n, p));
    if (!ok) { return C0_TUP3(fd19_bool_u64_u64, false, p, 0ULL); }
    C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
    if (!ok) { return C0_TUP3(fd19_bool_u64_u64, false, p, 0ULL); }
    sum = sum + (u64)sz;
    k = k + 1u;
  }
  return C0_TUP3(fd19_bool_u64_u64, true, p, sum);
}

bool fd19_skip_props(FdCtx *cx, u32 is_impl) {
  const u8 *b = (const u8 *)(is_impl == 0u ? cx->aig0_ptr : cx->aig1_ptr);
  u64 n = (is_impl == 0u ? cx->aig0_len : cx->aig1_len);
  u64 p = (is_impl == 0u ? cx->pos0 : cx->pos1);
  u32 maxlit = 2u * (is_impl == 0u ? cx->M0 : cx->M1) + 1u;
  bool ok = false;
  u32 B = 0u, J = 0u, F = 0u;
  u64 hp = 0ULL, jtot = 0ULL;
  C0_TIE3(ok, hp, B, fd19_hdr_field(b, n, 0u)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd19_skip_lits(b, n, p, (u64)B, maxlit)); if (!ok) { return false; }
  C0_TIE3(ok, hp, J, fd19_hdr_field(b, n, 2u)); if (!ok) { return false; }
  C0_TIE3(ok, p, jtot, fd19_sum_sizes(b, n, p, J)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd19_skip_lits(b, n, p, jtot, maxlit)); if (!ok) { return false; }
  C0_TIE3(ok, hp, F, fd19_hdr_field(b, n, 3u)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd19_skip_lits(b, n, p, (u64)F, maxlit)); if (!ok) { return false; }
  if (is_impl == 0u) { cx->pos0 = p; } else { cx->pos1 = p; }
  return true;
}
"

end

end LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
