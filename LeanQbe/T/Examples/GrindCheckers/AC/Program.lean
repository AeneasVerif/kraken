/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Wire
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.GrindCheckers.Common.Elab

/-!
# `GrindCheckers.AC.Program`: Verified C0 Direct AC Normalizer & Rewrite-Chain Checker

Implements `ac_check_bytes(prob, prob_len, cert, cert_len, work, work_len)` in pure acyclic C0
(`14` functions, `<= 6` arguments everywhere, `0` externs, `0` BigNum, pure `u32`/`u64`):
* **Mode 0 (`AC_NORM_EQ`)**: flattens `(lhs, rhs)` RPN expressions to flat `u32` arrays, applies
  optional `O(n)` identity erasure (`ac_erase0`), `O(n log n)` bottom-up merge sort
  (`ac_sort_u32`), and `O(n)` duplicate erasure (`ac_erase_dup`), then checks equality
  (`ac_seq_eq`) with empty `cert`.
* **Mode 1 (`AC_CHAIN_CERT`)**: indexes `n_hyps` input equations (`ac_scan_hyps`) and replays an
  opaque `cert` chain of framed AC rewrites/superpositions (`ac_build_framed` + `ac_norm_seq` +
  `ac_seq_eq`) from `norm(goal_lhs)` to `norm(goal_rhs)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

export Common (exists_words32 array32_eq_bytes littleEndian_bytesOf32_eq_stream32
  sizedBytes_eq_stream32_add bytes_split_at array32_split4 array32_join4_to_bytes)

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers

@[expose] public section

grind_c0! ac "
u64 ac_copy_u32(u32 *dst, const u32 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  return n;
}

u64 ac_flatten_rpn(const u32 *prob, u64 tok_off, u64 n_toks,
                   u32 *out, u64 out_off, u64 out_cap) {
  u64 i = 0ULL;
  u64 depth = 0ULL;
  u64 w = out_off;
  while (i < n_toks) {
    u32 tok = prob[tok_off + i];
    if (tok < 0x80000000u) {
      if (w >= out_cap) { return 0xFFFFFFFFFFFFFFFFULL; }
      out[w] = tok;
      w = w + 1ULL;
      depth = depth + 1ULL;
    } else {
      if (tok != 0x80000000u) { return 0xFFFFFFFFFFFFFFFFULL; }
      if (depth < 2ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      depth = depth - 1ULL;
    }
    i = i + 1ULL;
  }
  if (depth != 1ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  return w;
}

u64 ac_erase0(u32 *arr, u64 n) {
  u64 w = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u32 v = arr[i];
    if (v != 0u) {
      arr[w] = v;
      w = w + 1ULL;
    }
    i = i + 1ULL;
  }
  if (w == 0ULL) {
    arr[0ULL] = 0u;
    return 1ULL;
  }
  return w;
}

u64 ac_merge_run(const u32 *src, u32 *dst, u64 lo, u64 mid, u64 hi) {
  u64 p = lo;
  u64 q = mid;
  u64 o = lo;
  while (p < mid && q < hi) {
    u32 vp = src[p];
    u32 vq = src[q];
    if (vp <= vq) {
      dst[o] = vp;
      p = p + 1ULL;
    } else {
      dst[o] = vq;
      q = q + 1ULL;
    }
    o = o + 1ULL;
  }
  while (p < mid) {
    dst[o] = src[p];
    p = p + 1ULL;
    o = o + 1ULL;
  }
  while (q < hi) {
    dst[o] = src[q];
    q = q + 1ULL;
    o = o + 1ULL;
  }
  return hi;
}

u64 ac_merge_pass(const u32 *src, u32 *dst, u64 n, u64 width) {
  u64 lo = 0ULL;
  while (lo < n) {
    u64 rem = n - lo;
    u64 mid = (rem < width) ? n : (lo + width);
    u64 w2 = width + width;
    u64 hi = (rem < w2) ? n : (lo + w2);
    ac_merge_run(src, dst, lo, mid, hi);
    lo = hi;
  }
  return n;
}

u64 ac_sort_u32(u32 *arr, u32 *tmp, u64 n) {
  u64 width = 1ULL;
  while (width < n) {
    ac_merge_pass(arr, tmp, n, width);
    u64 w2 = width + width;
    if (w2 < n) {
      ac_merge_pass(tmp, arr, n, w2);
      width = w2 + w2;
    } else {
      ac_copy_u32(arr, tmp, n);
      return n;
    }
  }
  return n;
}

u64 ac_erase_dup(u32 *arr, u64 n) {
  if (n <= 1ULL) { return n; }
  u64 w = 1ULL;
  u64 i = 1ULL;
  u32 prev = arr[0ULL];
  while (i < n) {
    u32 cur = arr[i];
    if (cur != prev) {
      arr[w] = cur;
      w = w + 1ULL;
      prev = cur;
    }
    i = i + 1ULL;
  }
  return w;
}

u64 ac_norm_seq(u32 *arr, u32 *tmp, u64 n, u32 flags) {
  if ((flags & 4u) != 0u) {
    n = ac_erase0(arr, n);
  }
  if ((flags & 1u) != 0u) {
    n = ac_sort_u32(arr, tmp, n);
  }
  if ((flags & 2u) != 0u) {
    n = ac_erase_dup(arr, n);
  }
  return n;
}

u64 ac_seq_eq(const u32 *a, u64 na, const u32 *b, u64 nb) {
  if (na != nb) { return 0ULL; }
  u64 i = 0ULL;
  while (i < na) {
    if (a[i] != b[i]) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 ac_scan_hyps(const u32 *prob, u64 pwords, u64 pos, u64 n_hyps, u32 *offs, u64 cap) {
  if (n_hyps > cap) { return 0ULL; }
  u64 k = 0ULL;
  while (k < n_hyps) {
    if (pos >= pwords) { return 0ULL; }
    u64 len_l = (u64)prob[pos];
    if (len_l == 0ULL || pos + 1ULL + len_l >= pwords) { return 0ULL; }
    u64 pos_r = pos + 1ULL + len_l;
    u64 len_r = (u64)prob[pos_r];
    if (len_r == 0ULL || pos_r + 1ULL + len_r > pwords) { return 0ULL; }
    offs[k] = (u32)pos;
    pos = pos_r + 1ULL + len_r;
    k = k + 1ULL;
  }
  return 1ULL;
}

u64 ac_build_framed(const u32 *prob, u64 pat_pos, const u32 *cert, u64 cpos,
                    u32 *out, u64 cap) {
  u64 pre_len = (u64)cert[cpos + 2ULL];
  u64 suf_len = (u64)cert[cpos + 3ULL];
  if (pre_len > cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 i = 0ULL;
  while (i < pre_len) {
    out[i] = cert[cpos + 4ULL + i];
    i = i + 1ULL;
  }
  u64 n_toks = (u64)prob[pat_pos];
  u64 w = ac_flatten_rpn(prob, pat_pos + 1ULL, n_toks, out, pre_len, cap);
  if (w == 0xFFFFFFFFFFFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  if (suf_len > cap - w) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 j = 0ULL;
  while (j < suf_len) {
    out[w + j] = cert[cpos + 4ULL + pre_len + j];
    j = j + 1ULL;
  }
  return w + suf_len;
}

u64 ac_check_mode0(const u32 *prob, u64 pwords, u32 flags, u32 *work, u64 cap) {
  u32 *a = work;
  u32 *b = work + cap;
  u32 *tmp = work + 2ULL * cap;
  u64 lhs_ntoks = (u64)prob[4ULL];
  if (lhs_ntoks > pwords || 5ULL + lhs_ntoks >= pwords) { return 0ULL; }
  u64 rhs_pos = 5ULL + lhs_ntoks;
  u64 rhs_ntoks = (u64)prob[rhs_pos];
  if (rhs_ntoks > pwords || rhs_pos + 1ULL + rhs_ntoks > pwords) { return 0ULL; }
  u64 na = ac_flatten_rpn(prob, 5ULL, lhs_ntoks, a, 0ULL, cap);
  if (na == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 nb = ac_flatten_rpn(prob, rhs_pos + 1ULL, rhs_ntoks, b, 0ULL, cap);
  if (nb == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  na = ac_norm_seq(a, tmp, na, flags);
  nb = ac_norm_seq(b, tmp, nb, flags);
  return ac_seq_eq(a, na, b, nb);
}

u64 ac_step_mode1(const u32 *prob, const u32 *cert, u64 cpos,
                  u32 *work, u64 cap, u64 cur_len) {
  u32 *cur = work;
  u32 *cand = work + cap;
  u32 *tmp = work + 2ULL * cap;
  u32 *offs = work + 3ULL * cap;
  u32 flags = prob[2ULL];
  u64 n_hyps = (u64)prob[3ULL];
  u64 hyp_idx = (u64)cert[cpos];
  u64 dir = (u64)cert[cpos + 1ULL];
  if (hyp_idx >= n_hyps || dir > 1ULL) { return 0ULL; }
  u64 l_pos = (u64)offs[hyp_idx];
  u64 r_pos = l_pos + 1ULL + (u64)prob[l_pos];
  u64 pat_pos = (dir == 0ULL) ? l_pos : r_pos;
  u64 rep_pos = (dir == 0ULL) ? r_pos : l_pos;
  u64 clen = ac_build_framed(prob, pat_pos, cert, cpos, cand, cap);
  if (clen == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  clen = ac_norm_seq(cand, tmp, clen, flags);
  if (ac_seq_eq(cur, cur_len, cand, clen) == 0ULL) { return 0ULL; }
  cur_len = ac_build_framed(prob, rep_pos, cert, cpos, cur, cap);
  if (cur_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  return ac_norm_seq(cur, tmp, cur_len, flags);
}

u64 ac_check_mode1(const u32 *prob, u64 pwords, const u32 *cert, u64 cwords,
                   u32 *work, u64 cap) {
  if (cwords < 1ULL) { return 0ULL; }
  u32 *cur = work;
  u32 *cand = work + cap;
  u32 *tmp = work + 2ULL * cap;
  u32 *offs = work + 3ULL * cap;
  u32 flags = prob[2ULL];
  u64 n_hyps = (u64)prob[3ULL];
  u64 lhs_ntoks = (u64)prob[4ULL];
  if (lhs_ntoks > pwords || 5ULL + lhs_ntoks >= pwords) { return 0ULL; }
  u64 rhs_pos = 5ULL + lhs_ntoks;
  u64 rhs_ntoks = (u64)prob[rhs_pos];
  if (rhs_ntoks > pwords || rhs_pos + 1ULL + rhs_ntoks > pwords) { return 0ULL; }
  u64 hyps_pos = rhs_pos + 1ULL + rhs_ntoks;
  if (ac_scan_hyps(prob, pwords, hyps_pos, n_hyps, offs, cap) == 0ULL) { return 0ULL; }
  u64 cur_len = ac_flatten_rpn(prob, 5ULL, lhs_ntoks, cur, 0ULL, cap);
  if (cur_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  cur_len = ac_norm_seq(cur, tmp, cur_len, flags);
  u64 n_steps = (u64)cert[0ULL];
  u64 cpos = 1ULL;
  u64 s = 0ULL;
  while (s < n_steps) {
    if (cpos > cwords || cwords - cpos < 4ULL) { return 0ULL; }
    u64 pre_len = (u64)cert[cpos + 2ULL];
    u64 suf_len = (u64)cert[cpos + 3ULL];
    if (pre_len > cwords || suf_len > cwords) { return 0ULL; }
    if (cpos + 4ULL + pre_len + suf_len > cwords) { return 0ULL; }
    cur_len = ac_step_mode1(prob, cert, cpos, work, cap, cur_len);
    if (cur_len == 0ULL) { return 0ULL; }
    cpos = cpos + 4ULL + pre_len + suf_len;
    s = s + 1ULL;
  }
  u64 rlen = ac_flatten_rpn(prob, rhs_pos + 1ULL, rhs_ntoks, cand, 0ULL, cap);
  if (rlen == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  rlen = ac_norm_seq(cand, tmp, rlen, flags);
  return ac_seq_eq(cur, cur_len, cand, rlen);
}

u64 ac_check_bytes(const u32 *prob, u64 prob_len, const u32 *cert, u64 cert_len,
                   u32 *work, u64 work_len) {
  if ((prob_len & 3ULL) != 0ULL) { return 0ULL; }
  if ((cert_len & 3ULL) != 0ULL) { return 0ULL; }
  if ((work_len & 15ULL) != 0ULL) { return 0ULL; }
  u64 pwords = prob_len >> 2ULL;
  u64 cwords = cert_len >> 2ULL;
  u64 cap = work_len >> 4ULL;
  if (pwords < 5ULL || pwords > 0x3FFFFFFFULL || cap < 1ULL) { return 0ULL; }
  if (prob[0ULL] != 0x31304341u) { return 0ULL; }
  u32 mode = prob[1ULL];
  u32 flags = prob[2ULL];
  if ((flags & 0xFFFFFFF8u) != 0u) { return 0ULL; }
  if (mode == 0u) {
    if (cwords != 0ULL || prob[3ULL] != 0u) { return 0ULL; }
    return ac_check_mode0(prob, pwords, flags, work, cap);
  }
  if (mode == 1u) {
    return ac_check_mode1(prob, pwords, cert, cwords, work, cap);
  }
  return 0ULL;
}
"

/-! ## Function Contracts (`Spec`) -/

def copySpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨dst, src, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ds ss : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) dst ds ⋆ array (t := i32) src ss ⋆ R) mem ∧
      n.toNat ≤ ds.length ∧ n.toNat ≤ ss.length ∧
      ds.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧
      ∀ (ds' : List (BitVec 32)) (mem' : Mem 64),
        ds'.length = ds.length →
        ds'.take n.toNat = ss.take n.toNat →
        (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) mem' →
        Q (n, ()) mem'

def flattenRpnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, tokOff, nToks, out, outOff, outCap, ⟨⟩⟩ mem Q _ =>
    ∃ (ps os : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) out os ⋆ R) mem ∧
      tokOff.toNat + nToks.toNat ≤ ps.length ∧
      outOff.toNat ≤ outCap.toNat ∧ outCap.toNat ≤ os.length ∧
      ps.length < 2 ^ 60 ∧ os.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
        os'.length = os.length →
        (array (t := i32) prob ps ⋆ array (t := i32) out os' ⋆ R) mem' →
        (r ≠ 18446744073709551615#64 →
          ∃ vars : List (BitVec 32),
            outOff.toNat < r.toNat ∧ r.toNat ≤ outCap.toNat ∧
            rpnFlatRun (slice32 ps tokOff.toNat nToks.toNat) = some (1, vars) ∧
            os'.take r.toNat = os.take outOff.toNat ++ vars) →
        Q (r, ()) mem'

def erase0Spec : Spec [i64, i64] [i64] :=
  fun ⟨arr, n, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ R) mem ∧
      1 ≤ n.toNat ∧ n.toNat ≤ as0.length ∧ as0.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (as' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length →
        1 ≤ r.toNat → r.toNat ≤ n.toNat →
        as'.take r.toNat = erase0Bv32 (as0.take n.toNat) →
        (array (t := i32) arr as' ⋆ R) mem' →
        Q (r, ()) mem'

def mergeRunSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨src, dst, lo, mid, hi, ⟨⟩⟩ mem Q _ =>
    ∃ (ss ds : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) src ss ⋆ array (t := i32) dst ds ⋆ R) mem ∧
      lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ hi.toNat ∧
      hi.toNat ≤ ss.length ∧ hi.toNat ≤ ds.length ∧
      ss.length < 2 ^ 60 ∧ ds.length < 2 ^ 60 ∧
      ∀ (ds' : List (BitVec 32)) (mem' : Mem 64),
        ds'.length = ds.length →
        ds'.take lo.toNat = ds.take lo.toNat →
        List.Perm (slice32 ds' lo.toNat (hi.toNat - lo.toNat))
          (slice32 ss lo.toNat (hi.toNat - lo.toNat)) →
        (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) mem' →
        Q (hi, ()) mem'

def mergePassSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨src, dst, n, width, ⟨⟩⟩ mem Q _ =>
    ∃ (ss ds : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) src ss ⋆ array (t := i32) dst ds ⋆ R) mem ∧
      1 ≤ width.toNat ∧ width.toNat < n.toNat ∧
      n.toNat ≤ ss.length ∧ n.toNat ≤ ds.length ∧
      ss.length < 2 ^ 60 ∧ ds.length < 2 ^ 60 ∧
      ∀ (ds' : List (BitVec 32)) (mem' : Mem 64),
        ds'.length = ds.length →
        List.Perm (ds'.take n.toNat) (ss.take n.toNat) →
        (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) mem' →
        Q (n, ()) mem'

def sortSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨arr, tmp, n, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 ts0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ array (t := i32) tmp ts0 ⋆ R) mem ∧
      n.toNat ≤ as0.length ∧ n.toNat ≤ ts0.length ∧
      as0.length < 2 ^ 60 ∧ ts0.length < 2 ^ 60 ∧
      ∀ (as' ts' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length → ts'.length = ts0.length →
        List.Perm (as'.take n.toNat) (as0.take n.toNat) →
        (array (t := i32) arr as' ⋆ array (t := i32) tmp ts' ⋆ R) mem' →
        Q (n, ()) mem'

def eraseDupSpec : Spec [i64, i64] [i64] :=
  fun ⟨arr, n, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ R) mem ∧
      1 ≤ n.toNat ∧ n.toNat ≤ as0.length ∧ as0.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (as' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length →
        1 ≤ r.toNat → r.toNat ≤ n.toNat →
        as'.take r.toNat = dedupBv32 (as0.take n.toNat) →
        (array (t := i32) arr as' ⋆ R) mem' →
        Q (r, ()) mem'

def normSeqSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun ⟨arr, tmp, n, flags, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 ts0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ array (t := i32) tmp ts0 ⋆ R) mem ∧
      1 ≤ n.toNat ∧ n.toNat ≤ as0.length ∧ n.toNat ≤ ts0.length ∧
      as0.length < 2 ^ 60 ∧ ts0.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (as' ts' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length → ts'.length = ts0.length →
        1 ≤ r.toNat → r.toNat ≤ n.toNat →
        NormRel flags (as'.take r.toNat) (as0.take n.toNat) →
        (array (t := i32) arr as' ⋆ array (t := i32) tmp ts' ⋆ R) mem' →
        Q (r, ()) mem'

def seqEqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨a, na, b, nb, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 bs0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) a as0 ⋆ array (t := i32) b bs0 ⋆ R) mem ∧
      na.toNat ≤ as0.length ∧ nb.toNat ≤ bs0.length ∧
      as0.length < 2 ^ 60 ∧ bs0.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → as0.take na.toNat = bs0.take nb.toNat) →
        Q (r, ()) mem

def scanHypsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, pos, nHyps, offs, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (ps os : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) offs os ⋆ R) mem ∧
      pwords.toNat = ps.length ∧ cap.toNat = os.length ∧
      ps.length < 2 ^ 32 ∧ os.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
        os'.length = os.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) prob ps ⋆ array (t := i32) offs os' ⋆ R) mem' →
        (r = 1#64 →
          nHyps.toNat ≤ os.length ∧
          ∃ posEnd, ScanHypsRel ps pos.toNat posEnd (os'.take nHyps.toNat)) →
        Q (r, ()) mem'

def buildFramedSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, patPos, cert, cpos, out, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (ps cs os : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) out os ⋆ R) mem ∧
      patPos.toNat < ps.length ∧
      patPos.toNat + 1 + (ps.getD patPos.toNat 0#32).toNat ≤ ps.length ∧
      cpos.toNat + 3 < cs.length ∧
      cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
        (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length ∧
      cap.toNat = os.length ∧
      ps.length < 2 ^ 60 ∧ cs.length < 2 ^ 60 ∧ os.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
        os'.length = os.length →
        (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) out os' ⋆ R) mem' →
        (r ≠ 18446744073709551615#64 →
          ∃ patVars : List (BitVec 32),
            1 ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
            ExprFlattensAt ps patPos.toNat patVars ∧
            os'.take r.toNat =
              slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat ++
              patVars ++
              slice32 cs (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
                (cs.getD (cpos.toNat + 3) 0#32).toNat) →
        Q (r, ()) mem'

def mode0Spec : Spec [i64, i64, i32, i64, i64] [i64] :=
  fun ⟨prob, pwords, flags, work, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (ps s0 s1 s2 s3 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆
        array (t := i32) work s0 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3 ⋆ R) mem ∧
      pwords.toNat = ps.length ∧ 5 ≤ ps.length ∧ ps.length < 2 ^ 32 ∧
      s0.length = cap.toNat ∧ s1.length = cap.toNat ∧
      s2.length = cap.toNat ∧ s3.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
      ps[0]? = some (BitVec.ofNat 32 acMagic) ∧
      ps[1]? = some 0#32 ∧
      ps[2]? = some flags ∧
      ps[3]? = some 0#32 ∧
      ∀ (r : BitVec 64) (s0' s1' s2' s3' : List (BitVec 32)) (mem' : Mem 64),
        s0'.length = cap.toNat → s1'.length = cap.toNat →
        s2'.length = cap.toNat → s3'.length = cap.toNat →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) prob ps ⋆
          array (t := i32) work s0' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3' ⋆ R) mem' →
        (r = 1#64 → AcMode0Valid ps) →
        Q (r, ()) mem'

def stepMode1Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, cert, cpos, work, cap, curLen, ⟨⟩⟩ mem Q _ =>
    ∃ (ps cs curL candL tmpL offsL : List (BitVec 32)) (startPos endPos : Nat)
      (R : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work curL ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) candL ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmpL ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offsL ⋆ R) mem ∧
      5 ≤ ps.length ∧ ps.length < 2 ^ 32 ∧ cs.length < 2 ^ 58 ∧
      curL.length = cap.toNat ∧ candL.length = cap.toNat ∧
      tmpL.length = cap.toNat ∧ offsL.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
      1 ≤ curLen.toNat ∧ curLen.toNat ≤ cap.toNat ∧
      (ps.getD 3 0#32).toNat ≤ offsL.length ∧
      ScanHypsRel ps startPos endPos (offsL.take (ps.getD 3 0#32).toNat) ∧
      cpos.toNat + 3 < cs.length ∧
      cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
        (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length ∧
      ∀ (r : BitVec 64) (curL' candL' tmpL' : List (BitVec 32)) (mem' : Mem 64),
        curL'.length = cap.toNat → candL'.length = cap.toNat → tmpL'.length = cap.toNat →
        (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) work curL' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) candL' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmpL' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offsL ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
          ∀ cur0 : List (BitVec 32),
            ChainStepsRel ps (ps.getD 2 0#32) (offsL.take (ps.getD 3 0#32).toNat)
              cur0 (curL.take curLen.toNat) →
            ChainStepsRel ps (ps.getD 2 0#32) (offsL.take (ps.getD 3 0#32).toNat)
              cur0 (curL'.take r.toNat)) →
        Q (r, ()) mem'

def mode1Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, cert, cwords, work, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (ps cs s0 s1 s2 s3 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work s0 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2 ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3 ⋆ R) mem ∧
      pwords.toNat = ps.length ∧ cwords.toNat = cs.length ∧
      5 ≤ ps.length ∧ ps.length < 2 ^ 32 ∧ cs.length < 2 ^ 58 ∧
      s0.length = cap.toNat ∧ s1.length = cap.toNat ∧
      s2.length = cap.toNat ∧ s3.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
      ps[0]? = some (BitVec.ofNat 32 acMagic) ∧
      ps[1]? = some 1#32 ∧
      ∀ (r : BitVec 64) (s0' s1' s2' s3' : List (BitVec 32)) (mem' : Mem 64),
        s0'.length = cap.toNat → s1'.length = cap.toNat →
        s2'.length = cap.toNat → s3'.length = cap.toNat →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) work s0' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2' ⋆
          array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3' ⋆ R) mem' →
        (r = 1#64 → AcMode1Valid ps) →
        Q (r, ()) mem'

def checkBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
        wb'.length = wb.length →
        (r = 0#64 ∨ r = 1#64) →
        (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) mem' →
        (r = 1#64 →
          ∃ ps : List (BitVec 32), bytesOf (t := i32) ps = pb ∧ AcCheckValid ps) →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.GrindCheckers.AC
