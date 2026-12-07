/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Spec
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# `GrindCheckers.BvPoly.Program`: Verified C0 Modular `BitVec w` Sparse Polynomial Checker

Implements `bvpoly_check_bytes(prob, prob_len, cert, cert_len, work, work_len)` in pure acyclic
Extended C0 (`9` functions, `<= 6` arguments everywhere, `0` externs, `0` division, pure `u64`):

* **SoA Term Arena**: `work` holds 6 contiguous `u64` arrays of length `cap = wlen >> 6`:
  primary `(c, m0, m1)` at offsets `[0, cap, 2*cap)` and merge-sort scratch `(bc, bm0, bm1)` at
  `[3*cap, 4*cap, 5*cap)`.
* **SWAR Multiply-Accumulate (`bvpoly_mul_acc`)**: multiplies two length-prefixed sparse
  polynomials `(p1, p2)` scaled by `sign ∈ {+1, -1}`, validates carry-free 7-bit exponent lanes
  with a single `((m0 | m1) & 0x8080808080808080ULL) == 0` check, and accumulates exact wrapping
  `u64` coefficients (which are exact `mod 2^w` for every `w ∈ {8, 16, 32, 64}`).
* **Canonical `O(n log n)` Bottom-Up Merge Sort (`bvpoly_sort`)**: sorts accumulated terms by
  lexicographical 128-bit monomial key `(m0, m1)`.
* **Single-Pass Read-Only Cancellation Check (`bvpoly_check_zero`)**: sums adjacent equal-monomial
  coefficients and verifies `(sum & widthMask w) == 0` for every monomial run.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0

@[expose] public section

local elab "bvpoly_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

bvpoly_c0! bvpoly "
u64 bvpoly_copy_range(const u64 *src, u64 *dst, u64 cap,
                      u64 src_i, u64 src_end, u64 dst_i) {
  u64 cap2 = cap + cap;
  u64 s = src_i;
  u64 d = dst_i;
  u64 rem = src_end - src_i;
  while (rem > 0ULL) {
    dst[d] = src[s];
    dst[cap + d] = src[cap + s];
    dst[cap2 + d] = src[cap2 + s];
    s = s + 1ULL;
    d = d + 1ULL;
    rem = rem - 1ULL;
  }
  return d;
}

u64 bvpoly_monom_le(u64 am0, u64 am1, u64 bm0, u64 bm1) {
  if (am0 < bm0) { return 1ULL; }
  if (am0 > bm0) { return 0ULL; }
  if (am1 <= bm1) { return 1ULL; }
  return 0ULL;
}

u64 bvpoly_merge_run(const u64 *src, u64 *dst, u64 cap, u64 lo, u64 mid, u64 hi) {
  u64 p = lo;
  u64 q = mid;
  u64 o = lo;
  u64 cap2 = cap + cap;
  while (p < mid && q < hi) {
    u64 pm0 = src[cap + p];
    u64 pm1 = src[cap2 + p];
    u64 qm0 = src[cap + q];
    u64 qm1 = src[cap2 + q];
    if (bvpoly_monom_le(pm0, pm1, qm0, qm1) != 0ULL) {
      dst[o] = src[p];
      dst[cap + o] = pm0;
      dst[cap2 + o] = pm1;
      p = p + 1ULL;
    } else {
      dst[o] = src[q];
      dst[cap + o] = qm0;
      dst[cap2 + o] = qm1;
      q = q + 1ULL;
    }
    o = o + 1ULL;
  }
  o = bvpoly_copy_range(src, dst, cap, p, mid, o);
  bvpoly_copy_range(src, dst, cap, q, hi, o);
  return hi;
}

u64 bvpoly_merge_pass(const u64 *src, u64 *dst, u64 cap, u64 n, u64 width) {
  u64 lo = 0ULL;
  while (lo < n) {
    u64 rem = n - lo;
    u64 mid = (rem < width) ? n : (lo + width);
    u64 w2 = width + width;
    u64 hi = (rem < w2) ? n : (lo + w2);
    bvpoly_merge_run(src, dst, cap, lo, mid, hi);
    lo = hi;
  }
  return n;
}

u64 bvpoly_sort(u64 *work, u64 cap, u64 n) {
  u64 *tmp = work + 3ULL * cap;
  u64 width = 1ULL;
  while (width < n) {
    bvpoly_merge_pass(work, tmp, cap, n, width);
    u64 w2 = width + width;
    if (w2 < n) {
      bvpoly_merge_pass(tmp, work, cap, n, w2);
      width = w2 + w2;
    } else {
      bvpoly_copy_range(tmp, work, cap, 0ULL, n, 0ULL);
      return n;
    }
  }
  return n;
}

u64 bvpoly_check_zero(const u64 *work, u64 cap, u64 n, u64 mask) {
  if (n == 0ULL) { return 1ULL; }
  u64 cap2 = 2ULL * cap;
  u64 km0 = work[cap];
  u64 km1 = work[cap2];
  u64 sum = work[0ULL];
  u64 i = 1ULL;
  while (i < n) {
    u64 cm0 = work[cap + i];
    u64 cm1 = work[cap2 + i];
    if (cm0 == km0 && cm1 == km1) {
      sum = sum + work[i];
    } else {
      if ((sum & mask) != 0ULL) { return 0ULL; }
      km0 = cm0;
      km1 = cm1;
      sum = work[i];
    }
    i = i + 1ULL;
  }
  if ((sum & mask) != 0ULL) { return 0ULL; }
  return 1ULL;
}

u64 bvpoly_poly_end(const u64 *buf, u64 buflen, u64 pos) {
  if (pos >= buflen) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 nt = buf[pos];
  u64 rem = buflen - pos - 1ULL;
  if (nt > 0x10000000ULL || 3ULL * nt > rem) { return 0xFFFFFFFFFFFFFFFFULL; }
  return pos + 1ULL + 3ULL * nt;
}

u64 bvpoly_mul_row(const u64 *t1, const u64 *p2, u64 *work,
                   u64 cap, u64 out, u64 sign) {
  u64 c1 = t1[0ULL] * sign;
  u64 m0a = t1[1ULL];
  u64 m1a = t1[2ULL];
  if (((m0a | m1a) & 0x8080808080808080ULL) != 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 n2 = p2[0ULL];
  u64 cap2 = cap + cap;
  u64 j = 0ULL;
  while (j < n2) {
    u64 c2 = p2[1ULL + 3ULL * j];
    u64 m0b = p2[2ULL + 3ULL * j];
    u64 m1b = p2[3ULL + 3ULL * j];
    if (((m0b | m1b) & 0x8080808080808080ULL) != 0ULL) {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
    work[out] = c1 * c2;
    work[cap + out] = m0a + m0b;
    work[cap2 + out] = m1a + m1b;
    out = out + 1ULL;
    j = j + 1ULL;
  }
  return out;
}

u64 bvpoly_mul_acc(const u64 *p1, const u64 *p2, u64 *work,
                   u64 cap, u64 acc_len, u64 sign) {
  u64 n1 = p1[0ULL];
  u64 n2 = p2[0ULL];
  if (n1 == 0ULL || n2 == 0ULL) { return acc_len; }
  if (n1 > cap || n2 > cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 prod = n1 * n2;
  if (prod > cap - acc_len) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 out = acc_len;
  u64 i = 0ULL;
  while (i < n1) {
    out = bvpoly_mul_row(p1 + 1ULL + 3ULL * i, p2, work, cap, out, sign);
    if (out == 0xFFFFFFFFFFFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    i = i + 1ULL;
  }
  return out;
}

u64 bvpoly_width_mask(u64 width) {
  if (width == 8ULL) { return 0xFFULL; }
  if (width == 16ULL) { return 0xFFFFULL; }
  if (width == 32ULL) { return 0xFFFFFFFFULL; }
  if (width == 64ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  return 0ULL;
}

u64 bvpoly_mode_ok(u64 mode, u64 n_lhs, u64 n_rhs) {
  if (mode == 0ULL) { return 1ULL; }
  if (mode == 1ULL && n_lhs == 0ULL && n_rhs == 0ULL) { return 1ULL; }
  return 0ULL;
}

u64 bvpoly_init_acc(u64 *work, u64 cap, u64 mode) {
  if (mode == 1ULL) {
    work[0ULL] = 1ULL;
    work[cap] = 0ULL;
    work[cap + cap] = 0ULL;
    return 1ULL;
  }
  return 0ULL;
}

u64 bvpoly_acc_pairs(const u64 *prob, u64 pwords, u64 *work,
                     u64 cap, u64 count, u64 sign) {
  u64 *st = work + 6ULL * cap;
  u64 acc_len = st[0ULL];
  u64 ppos = st[1ULL];
  u64 j = 0ULL;
  while (j < count) {
    u64 p1_end = bvpoly_poly_end(prob, pwords, ppos);
    if (p1_end == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    u64 p2_end = bvpoly_poly_end(prob, pwords, p1_end);
    if (p2_end == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    acc_len = bvpoly_mul_acc(prob + ppos, prob + p1_end, work, cap, acc_len, sign);
    if (acc_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    ppos = p2_end;
    j = j + 1ULL;
  }
  st[0ULL] = acc_len;
  st[1ULL] = ppos;
  return 1ULL;
}

u64 bvpoly_acc_hyps(const u64 *prob, u64 pwords, const u64 *cert,
                    u64 cwords, u64 *work, u64 cap) {
  u64 *st = work + 6ULL * cap;
  u64 acc_len = st[0ULL];
  u64 ppos = st[1ULL];
  u64 n_hyps = prob[5ULL];
  u64 cpos = 0ULL;
  u64 j = 0ULL;
  while (j < n_hyps) {
    u64 p_end = bvpoly_poly_end(prob, pwords, ppos);
    if (p_end == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    u64 c_end = bvpoly_poly_end(cert, cwords, cpos);
    if (c_end == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    acc_len = bvpoly_mul_acc(cert + cpos, prob + ppos, work, cap,
                             acc_len, 0xFFFFFFFFFFFFFFFFULL);
    if (acc_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    ppos = p_end;
    cpos = c_end;
    j = j + 1ULL;
  }
  st[0ULL] = acc_len;
  st[1ULL] = ppos;
  return 1ULL;
}

u64 bvpoly_check_words(const u64 *prob, u64 pwords, const u64 *cert,
                       u64 cwords, u64 *work, u64 cap) {
  if (pwords < 6ULL || cap == 0ULL || cap >= 0x40000000ULL) { return 0ULL; }
  if (prob[0ULL] != 0x31505642ULL) { return 0ULL; }
  u64 mask = bvpoly_width_mask(prob[1ULL]);
  if (mask == 0ULL) { return 0ULL; }
  u64 mode = prob[2ULL];
  u64 n_lhs = prob[3ULL];
  u64 n_rhs = prob[4ULL];
  if (bvpoly_mode_ok(mode, n_lhs, n_rhs) == 0ULL) { return 0ULL; }
  u64 acc_len = bvpoly_init_acc(work, cap, mode);
  u64 *st = work + 6ULL * cap;
  st[0ULL] = acc_len;
  st[1ULL] = 6ULL;
  if (bvpoly_acc_pairs(prob, pwords, work, cap, n_lhs, 1ULL) == 0ULL) { return 0ULL; }
  if (bvpoly_acc_pairs(prob, pwords, work, cap, n_rhs, 0xFFFFFFFFFFFFFFFFULL) == 0ULL) {
    return 0ULL;
  }
  if (bvpoly_acc_hyps(prob, pwords, cert, cwords, work, cap) == 0ULL) { return 0ULL; }
  if (st[1ULL] != pwords) { return 0ULL; }
  acc_len = st[0ULL];
  bvpoly_sort(work, cap, acc_len);
  return bvpoly_check_zero(work, cap, acc_len, mask);
}

u64 bvpoly_check_bytes(const u8 *prob, u64 plen, const u8 *cert, u64 clen,
                       u8 *work, u64 wlen) {
  if ((plen & 7ULL) != 0ULL || (clen & 7ULL) != 0ULL) { return 0ULL; }
  if (plen >= 0x100000000ULL || clen >= 0x100000000ULL ||
      wlen >= 0x100000000ULL) {
    return 0ULL;
  }
  u64 pwords = plen >> 3ULL;
  u64 cwords = clen >> 3ULL;
  u64 cap = wlen >> 6ULL;
  if (cap == 0ULL) { return 0ULL; }
  return bvpoly_check_words((const u64 *)prob, pwords, (const u64 *)cert,
                            cwords, (u64 *)work, cap);
}
"

/-! ## SoA Term View & Modular WP Specifications -/

/-- Read term `i` from a 3-plane SoA `u64` buffer `ws` with stride `cap`. -/
def termAt (ws : List (BitVec 64)) (cap i : Nat) : BvTerm :=
  ⟨ws.getD i 0#64, ws.getD (cap + i) 0#64, ws.getD (2 * cap + i) 0#64⟩

/-- Slice `[lo, lo + len)` of SoA terms from `ws` with stride `cap`. -/
def termsSlice (ws : List (BitVec 64)) (cap lo len : Nat) : List BvTerm :=
  (List.range len).map fun k => termAt ws cap (lo + k)

/-- Pure WP specification for `bvpoly_monom_le(am0, am1, bm0, bm1)`. -/
def monomLeSpec : Spec [.bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (_, _, _, _, ()) m Q _ => ∀ r : BitVec 64, Q (r, ()) m

/-- WP specification for `bvpoly_copy_range(src, dst, cap, src_i, src_end, dst_i)`:
copies `src[src_i..src_end)` into `dst[dst_i..)` leaving `dst[0..dst_i)` intact. -/
def copyRangeSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (src, dst, cap, srcI, srcEnd, dstI, ()) m Q _ =>
    ∃ (ss ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m ∧
      ss.length = 3 * cap.toNat ∧ ds.length = 3 * cap.toNat ∧
      srcI.toNat ≤ srcEnd.toNat ∧ srcEnd.toNat ≤ cap.toNat ∧
      dstI.toNat + (srcEnd.toNat - srcI.toNat) ≤ cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ∀ ds' m', ds'.length = ds.length →
        termsSlice ds' cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat →
        termsSlice ds' cap.toNat dstI.toNat (srcEnd.toNat - srcI.toNat) =
          termsSlice ss cap.toNat srcI.toNat (srcEnd.toNat - srcI.toNat) →
        (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
        Q (dstI + (srcEnd - srcI), ()) m'

/-- WP specification for `bvpoly_merge_run(src, dst, cap, lo, mid, hi)`:
writes a permutation of `src[lo..hi)` into `dst[lo..hi)` leaving `dst[0..lo)` intact. -/
def mergeRunSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (src, dst, cap, lo, mid, hi, ()) m Q _ =>
    ∃ (ss ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m ∧
      ss.length = 3 * cap.toNat ∧ ds.length = 3 * cap.toNat ∧
      lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ hi.toNat ∧
      hi.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ∀ ds' m', ds'.length = ds.length →
        termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat →
        List.Perm (termsSlice ds' cap.toNat lo.toNat (hi.toNat - lo.toNat))
          (termsSlice ss cap.toNat lo.toNat (hi.toNat - lo.toNat)) →
        (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
        Q (hi, ()) m'

/-- WP specification for `bvpoly_merge_pass(src, dst, cap, n, width)`:
writes a permutation of `src[0..n)` into `dst[0..n)`. -/
def mergePassSpec : Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (src, dst, cap, n, width, ()) m Q _ =>
    ∃ (ss ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m ∧
      ss.length = 3 * cap.toNat ∧ ds.length = 3 * cap.toNat ∧
      n.toNat ≤ cap.toNat ∧ 0 < width.toNat ∧ width.toNat < 2 ^ 30 ∧ cap.toNat < 2 ^ 30 ∧
      ∀ ds' m', ds'.length = ds.length →
        List.Perm (termsSlice ds' cap.toNat 0 n.toNat) (termsSlice ss cap.toNat 0 n.toNat) →
        (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
        Q (n, ()) m'

/-- WP specification for `bvpoly_sort(work, cap, n)`:
reorders primary `work[0..3*cap)` into a permutation of its original `n` terms. -/
def sortSpec : Spec [.bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (work, cap, n, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) work ws ⋆ R) m ∧
      ws.length = 6 * cap.toNat ∧ n.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ∀ ws' m', ws'.length = ws.length →
        List.Perm (termsSlice ws' cap.toNat 0 n.toNat) (termsSlice ws cap.toNat 0 n.toNat) →
        (array (t := i64) work ws' ⋆ R) m' →
        Q (n, ()) m'

/-- WP specification for `bvpoly_check_zero(work, cap, n, mask)`:
returns `0` or `1`, and `1` guarantees `evalPoly env (termsSlice ws cap 0 n) = 0#w` whenever
`mask = widthMask w` and `ValidWidth w`. -/
def checkZeroSpec : Spec [.bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (work, cap, n, mask, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (w : Nat) (R : Mem 64 → Prop),
      (array (t := i64) work ws ⋆ R) m ∧
      3 * cap.toNat ≤ ws.length ∧ n.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ValidWidth w ∧ mask = widthMask w ∧
      ∀ r, (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          ∀ env : Nat → BitVec w, evalPoly env (termsSlice ws cap.toNat 0 n.toNat) = 0#w) →
        Q (r, ()) m

/-- WP specification for `bvpoly_poly_end(buf, buflen, pos)`:
when returning `r ≠ 0xFFFFFFFFFFFFFFFF`, `parsePolyAt bs pos = some (poly, r.toNat)`. -/
def polyEndSpec : Spec [.bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (buf, buflen, pos, ()) m Q _ =>
    ∃ (bs : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) buf bs ⋆ R) m ∧
      buflen.toNat = bs.length ∧ bs.length < 2 ^ 30 ∧
      ∀ r,
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          pos.toNat < bs.length ∧ r.toNat ≤ bs.length ∧ pos.toNat < r.toNat ∧
          ∃ poly : List BvTerm, parsePolyAt bs pos.toNat = some (poly, r.toNat)) →
        Q (r, ()) m

/-- WP specification for `bvpoly_mul_row(t1, p2, work, cap, out, sign)`:
multiplies one 3-word term at `t1` with length-prefixed `p2` scaled by `sign`, appending
`pt2.length` terms to `work` starting at `out`. -/
def mulRowSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (t1, p2, work, cap, out, sign, ()) m Q _ =>
    ∃ (ts1 ws2 ws : List (BitVec 64)) (pt2 : List BvTerm) (R : Mem 64 → Prop),
      (array (t := i64) t1 ts1 ⋆ array (t := i64) p2 ws2 ⋆ array (t := i64) work ws ⋆ R) m ∧
      ts1.length = 3 ∧
      parsePolyAt ws2 0 = some (pt2, ws2.length) ∧
      ws2.length < 2 ^ 30 ∧
      3 * cap.toNat ≤ ws.length ∧
      out.toNat + pt2.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ∀ r ws' m', ws'.length = ws.length →
        (array (t := i64) t1 ts1 ⋆ array (t := i64) p2 ws2 ⋆
          array (t := i64) work ws' ⋆ R) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          r.toNat = out.toNat + pt2.length ∧
          ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            evalPoly env (termsSlice ws' cap.toNat 0 r.toNat) =
              evalPoly env (termsSlice ws cap.toNat 0 out.toNat) +
              sign.truncate w *
                (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
                  evalPoly env pt2)) →
        Q (r, ()) m'

/-- WP specification for `bvpoly_mul_acc(p1, p2, work, cap, acc_len, sign)`:
accumulates `sign * (p1 * p2)` onto `work[0..acc_len)` with exact modular semantics for all
widths `w ≤ 64`. -/
def mulAccSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (p1, p2, work, cap, accLen, sign, ()) m Q _ =>
    ∃ (ws1 ws2 ws : List (BitVec 64)) (pt1 pt2 : List BvTerm) (R : Mem 64 → Prop),
      (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆ array (t := i64) work ws ⋆ R) m ∧
      parsePolyAt ws1 0 = some (pt1, ws1.length) ∧
      parsePolyAt ws2 0 = some (pt2, ws2.length) ∧
      ws1.length < 2 ^ 30 ∧ ws2.length < 2 ^ 30 ∧
      3 * cap.toNat ≤ ws.length ∧ accLen.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ∀ r ws' m', ws'.length = ws.length →
        (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
          array (t := i64) work ws' ⋆ R) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
          ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            evalPoly env (termsSlice ws' cap.toNat 0 r.toNat) =
              evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
              sign.truncate w * (evalPoly env pt1 * evalPoly env pt2)) →
        Q (r, ()) m'

/-- Pure WP specification for `bvpoly_width_mask(width)`. -/
def widthMaskSpec : Spec [.bits 64] [.bits 64] :=
  fun (width, ()) m Q _ =>
    ∀ r : BitVec 64, (r ≠ 0#64 → ValidWidth width.toNat ∧ r = widthMask width.toNat) → Q (r, ()) m

/-- Pure WP specification for `bvpoly_mode_ok(mode, n_lhs, n_rhs)`. -/
def modeOkSpec : Spec [.bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (mode, nLhs, nRhs, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r ≠ 0#64 → mode.toNat ≤ 1 ∧ (mode.toNat = 1 → nLhs.toNat = 0 ∧ nRhs.toNat = 0)) →
      Q (r, ()) m

/-- WP specification for `bvpoly_init_acc(work, cap, mode)`. -/
def initAccSpec : Spec [.bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (work, cap, mode, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) work ws ⋆ R) m ∧
      3 * cap.toNat ≤ ws.length ∧ 0 < cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      ∀ r ws' m', ws'.length = ws.length → r.toNat ≤ cap.toNat →
        (∀ (w : Nat) (_hw : ValidWidth w) (env : Nat → BitVec w),
          evalPoly env (termsSlice ws' cap.toNat 0 r.toNat) =
            if mode.toNat = 1 then 1#w else 0#w) →
        (array (t := i64) work ws' ⋆ R) m' →
        Q (r, ()) m'

/-- WP specification for `bvpoly_acc_pairs(prob, pwords, work, cap, count, sign)`:
reads `(acc_len, ppos)` from `work[6*cap .. 6*cap+2)`, accumulates `count` product pairs scaled
by `sign`, and writes updated `(acc_len', ppos')` back into `work[6*cap .. 6*cap+2)`. -/
def accPairsSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (prob, pwords, work, cap, count, sign, ()) m Q _ =>
    ∃ (ps ws : List (BitVec 64)) (stAcc stPos : BitVec 64) (R : Mem 64 → Prop),
      (array (t := i64) prob ps ⋆ array (t := i64) work ws ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) m ∧
      pwords.toNat = ps.length ∧ ps.length < 2 ^ 30 ∧
      ws.length = 6 * cap.toNat ∧ 0 < cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      stAcc.toNat ≤ cap.toNat ∧ stPos.toNat ≤ ps.length ∧
      ∀ r ws' stAcc' stPos' m', ws'.length = ws.length → (r = 0#64 ∨ r = 1#64) →
        (array (t := i64) prob ps ⋆ array (t := i64) work ws' ⋆
          array (t := i64) (work + 6#64 * cap * 8#64) [stAcc', stPos'] ⋆ R) m' →
        (r = 1#64 →
          stAcc'.toNat ≤ cap.toNat ∧ stPos'.toNat ≤ ps.length ∧
          ∃ pairs : List (List BvTerm × List BvTerm),
            parsePairsAt ps count.toNat stPos.toNat = some (pairs, stPos'.toNat) ∧
            ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 stAcc'.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 stAcc.toNat) +
                sign.truncate w * evalSop env pairs) →
        Q (r, ()) m'

/-- WP specification for `bvpoly_acc_hyps(prob, pwords, cert, cwords, work, cap)`:
reads `(acc_len, ppos)` from `work[6*cap .. 6*cap+2)`, accumulates `prob[5]` cofactor-hypothesis
products `-q_j * p_j`, and writes updated `(acc_len', ppos')` back. -/
def accHypsSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (prob, pwords, cert, cwords, work, cap, ()) m Q _ =>
    ∃ (ps cs ws : List (BitVec 64)) (stAcc stPos : BitVec 64) (R : Mem 64 → Prop),
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work ws ⋆
        array (t := i64) (work + 6#64 * cap * 8#64) [stAcc, stPos] ⋆ R) m ∧
      pwords.toNat = ps.length ∧ cwords.toNat = cs.length ∧
      6 ≤ ps.length ∧ ps.length < 2 ^ 30 ∧ cs.length < 2 ^ 30 ∧
      ws.length = 6 * cap.toNat ∧ 0 < cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      stAcc.toNat ≤ cap.toNat ∧ stPos.toNat ≤ ps.length ∧
      ∀ r ws' stAcc' stPos' m', ws'.length = ws.length → (r = 0#64 ∨ r = 1#64) →
        (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆ array (t := i64) work ws' ⋆
          array (t := i64) (work + 6#64 * cap * 8#64) [stAcc', stPos'] ⋆ R) m' →
        (r = 1#64 →
          stAcc'.toNat ≤ cap.toNat ∧ stPos'.toNat ≤ ps.length ∧
          ∃ hyps : List (List BvTerm),
            parsePolysAt ps (ps.getD 5 0#64).toNat stPos.toNat = some (hyps, stPos'.toNat) ∧
            ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              HypsZero env hyps →
              evalPoly env (termsSlice ws' cap.toNat 0 stAcc'.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 stAcc.toNat)) →
        Q (r, ()) m'

/-- WP specification for `bvpoly_check_words(prob, pwords, cert, cwords, work, cap)`. -/
def checkWordsSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (prob, pwords, cert, cwords, work, cap, ()) m Q _ =>
    ∃ (ps cs ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
        array (t := i64) work ws ⋆ R) m ∧
      pwords.toNat = ps.length ∧ cwords.toNat = cs.length ∧
      ws.length = 6 * cap.toNat + 2 ∧
      ps.length < 2 ^ 30 ∧ cs.length < 2 ^ 30 ∧ cap.toNat < 2 ^ 30 ∧
      ∀ r ws' m', ws'.length = ws.length → (r = 0#64 ∨ r = 1#64) →
        (array (t := i64) prob ps ⋆ array (t := i64) cert cs ⋆
          array (t := i64) work ws' ⋆ R) m' →
        (r = 1#64 → ∃ p : BvPolyProb, parseProbWords ps = some p ∧ BvPolyValid p) →
        Q (r, ()) m'

/-- Top-level byte-buffer WP specification for
`bvpoly_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
def checkBytesSpec :
    Spec [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64] [.bits 64] :=
  fun (prob, plen, cert, clen, work, wlen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) m ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ r wb' m', wb'.length = wb.length → (r = 0#64 ∨ r = 1#64) →
        (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) m' →
        (r = 1#64 →
          ∃ (ps : List (BitVec 64)) (p : BvPolyProb),
            bytesOf (t := i64) ps = pb ∧ parseProbWords ps = some p ∧ BvPolyValid p) →
        Q (r, ()) m'

end

end LeanQbe.T.Examples.GrindCheckers.BvPoly
