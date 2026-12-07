/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Elab
public import LeanQbe.T.Examples.Vibesat.Sym.Theory
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# `Vibesat.Sym.Program`: Verified C0 `VSB1` Symmetry Checker, BreakID Clause Emitter & Wasm Host

Implements the verified C0 `VSB1` host driver and checker/emitter (`13` acyclic C0 functions,
`<= 6` arguments everywhere, `1` lowered Wasm extern `vibesat_wasm_symbreak`) together with
their separation-logic `Spec` contracts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Vibesat.Xor

@[expose] public section

/-- Word capacity of each of the 7 fixed `u32` host slices in `[po, po + 458752)`. -/
def vsb1SliceCap : Nat := 16384

/-- External C ABI signature of lowered Wasm `vibesat_wasm_symbreak` (`5 <= 6` args). -/
def vsb1_wasm_extern : Extern :=
  ⟨"vibesat_wasm_symbreak", [i64, i64, i32, i32, i32], [i32, i64, i32]⟩

vsb_c0! vsb1 "
typedef C0_RET3(u32, u64, u32) vsb_wasm_ret;
extern vsb_wasm_ret vibesat_wasm_symbreak(u64 vm_ctx, u64 fuel,
                                          u32 in_off, u32 out_off, u32 out_max);

u64 vsb1_copy_u32(u32 *dst, const u32 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  return n;
}

u64 vsb1_zero_u32(u32 *arr, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    arr[i] = 0u;
    i = i + 1ULL;
  }
  return n;
}

u64 vsb1_reset_perm(u32 *supp, u32 *perm_var, u64 nv) {
  u64 v = 0ULL;
  while (v < nv) {
    supp[v] = 0u;
    perm_var[v] = (u32)(v * 2ULL);
    v = v + 1ULL;
  }
  return nv;
}

u64 vsb1_scan_clauses(const u32 *cnf, u64 cnf_words, u32 *cl_offs, u64 cap) {
  if (cnf_words < 4ULL) { return 0ULL; }
  if (cnf[0ULL] != 0x31464E43u) { return 0ULL; }
  u64 nv = (u64)cnf[1ULL];
  u64 n_cls = (u64)cnf[2ULL];
  u64 tot_w = (u64)cnf[3ULL];
  if (nv > 8192ULL || n_cls > cap || tot_w < 4ULL ||
      tot_w > cnf_words || tot_w > cap) {
    return 0ULL;
  }
  u64 two_nv = nv * 2ULL;
  u64 pos = 4ULL;
  u64 ci = 0ULL;
  while (ci < n_cls) {
    if (pos >= tot_w) { return 0ULL; }
    u64 len = (u64)cnf[pos];
    if (len > tot_w - (pos + 1ULL)) { return 0ULL; }
    u64 j = 0ULL;
    while (j < len) {
      if ((u64)cnf[pos + 1ULL + j] >= two_nv) { return 0ULL; }
      j = j + 1ULL;
    }
    cl_offs[ci] = (u32)pos;
    pos = pos + 1ULL + len;
    ci = ci + 1ULL;
  }
  if (pos != tot_w) { return 0ULL; }
  return 1ULL;
}

u64 vsb1_check_ord(const u32 *cert, u64 n_ord, u64 nv, u32 *ord_arr, u32 *seen) {
  vsb1_zero_u32(seen, nv);
  u64 i = 0ULL;
  while (i < n_ord) {
    u32 v = cert[4ULL + i];
    if ((u64)v >= nv || seen[(u64)v] != 0u) {
      vsb1_zero_u32(seen, nv);
      return 0ULL;
    }
    seen[(u64)v] = 1u;
    ord_arr[i] = v;
    i = i + 1ULL;
  }
  vsb1_zero_u32(seen, nv);
  return 1ULL;
}

u64 vsb1_load_gen_perm(const u32 *cert, u64 spos, u64 n_supp, u64 nv,
                       u32 *supp, u32 *perm_var) {
  u64 two_nv = nv * 2ULL;
  u32 prev_v = 0u;
  u64 i = 0ULL;
  while (i < n_supp) {
    u32 v = cert[spos + i * 2ULL];
    u32 img = cert[spos + i * 2ULL + 1ULL];
    if ((u64)v >= nv || (i > 0ULL && v <= prev_v) ||
        (u64)img >= two_nv || img == (v << 1)) {
      return 0ULL;
    }
    supp[(u64)v] = 1u;
    perm_var[(u64)v] = img;
    prev_v = v;
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 vsb1_check_bijective(const u32 *cert, u64 spos, u64 n_supp,
                         const u32 *supp, u32 *seen, u64 nv) {
  vsb1_zero_u32(seen, nv);
  u64 ok = 1ULL;
  u64 i = 0ULL;
  while (i < n_supp) {
    u32 img = cert[spos + i * 2ULL + 1ULL];
    u64 w = (u64)(img >> 1);
    if (w >= nv || supp[w] == 0u || seen[w] != 0u) {
      ok = 0ULL;
    } else {
      seen[w] = 1u;
    }
    i = i + 1ULL;
  }
  vsb1_zero_u32(seen, nv);
  return ok;
}

u64 vsb1_check_untouched(const u32 *cnf, u64 c_off, const u32 *supp) {
  u64 clen = (u64)cnf[c_off];
  u64 j = 0ULL;
  while (j < clen) {
    u32 lit = cnf[c_off + 1ULL + j];
    if (supp[(u64)(lit >> 1)] != 0u) { return 0ULL; }
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 vsb1_check_subsumed(const u32 *cnf, u64 c_off, u64 w_off,
                        const u32 *perm_var, u32 *lit_mark) {
  u64 clen = (u64)cnf[c_off];
  u64 wlen = (u64)cnf[w_off];
  u64 j = 0ULL;
  while (j < clen) {
    u32 l = cnf[c_off + 1ULL + j];
    u32 img = perm_var[(u64)(l >> 1)] ^ (l & 1u);
    lit_mark[(u64)img] = 1u;
    j = j + 1ULL;
  }
  u64 ok = 1ULL;
  u64 k = 0ULL;
  while (k < wlen) {
    u32 q = cnf[w_off + 1ULL + k];
    if (lit_mark[(u64)q] == 0u) { ok = 0ULL; }
    k = k + 1ULL;
  }
  u64 m = 0ULL;
  while (m < clen) {
    u32 l = cnf[c_off + 1ULL + m];
    u32 img = perm_var[(u64)(l >> 1)] ^ (l & 1u);
    lit_mark[(u64)img] = 0u;
    m = m + 1ULL;
  }
  return ok;
}

u64 vsb1_check_gen_clauses(const u32 *cnf, u64 n_cls, const u32 *cert,
                           u64 tpos, u64 n_touch, u32 *work) {
  u32 *cl_offs = work + 16384ULL;
  u32 *supp = work + 49152ULL;
  u32 *perm_var = work + 65536ULL;
  u32 *lit_mark = work + 81920ULL;
  u64 tp = 0ULL;
  u64 ci = 0ULL;
  while (ci < n_cls) {
    if (tp < n_touch && (u64)cert[tpos + tp * 2ULL] == ci) {
      u64 wi = (u64)cert[tpos + tp * 2ULL + 1ULL];
      if (wi >= n_cls) { return 0ULL; }
      if (vsb1_check_subsumed(cnf, (u64)cl_offs[ci], (u64)cl_offs[wi],
                              perm_var, lit_mark) == 0ULL) {
        return 0ULL;
      }
      tp = tp + 1ULL;
    } else {
      if (vsb1_check_untouched(cnf, (u64)cl_offs[ci], supp) == 0ULL) {
        return 0ULL;
      }
    }
    ci = ci + 1ULL;
  }
  if (tp != n_touch) { return 0ULL; }
  return 1ULL;
}

u64 vsb1_check_ord_prefix(const u32 *ord_arr, u64 n_ord, const u32 *cert,
                          u64 ipos, u64 sbp_len, const u32 *supp) {
  if (sbp_len == 0ULL || sbp_len > n_ord) { return 0ULL; }
  u64 q = 0ULL;
  u64 t = 0ULL;
  while (t < sbp_len) {
    u64 idx = (u64)cert[ipos + t];
    if (idx < q || idx >= n_ord) { return 0ULL; }
    while (q < idx) {
      if (supp[(u64)ord_arr[q]] != 0u) { return 0ULL; }
      q = q + 1ULL;
    }
    if (supp[(u64)ord_arr[idx]] == 0u) { return 0ULL; }
    q = idx + 1ULL;
    t = t + 1ULL;
  }
  return 1ULL;
}

u64 vsb1_emit_sbp(u32 *out_cnf, const u32 *ord_arr, const u32 *cert,
                  u64 ipos, u64 sbp_len, const u32 *perm_var) {
  u64 cur_mv = (u64)out_cnf[1ULL];
  u64 cur_nc = (u64)out_cnf[2ULL];
  u64 wpos = (u64)out_cnf[3ULL];
  u64 tail_len = sbp_len - 1ULL;
  u64 add_words = 3ULL + tail_len * 12ULL;
  if (sbp_len > 64ULL || cur_mv + tail_len > 65536ULL ||
      cur_nc + 1ULL + tail_len * 3ULL > 16384ULL ||
      wpos + add_words > 16384ULL) {
    return 0ULL;
  }
  u32 u0 = ord_arr[(u64)cert[ipos]];
  u32 l0 = perm_var[(u64)u0];
  out_cnf[wpos + 0ULL] = 2u;
  out_cnf[wpos + 1ULL] = (u0 << 1) | 1u;
  out_cnf[wpos + 2ULL] = l0;
  wpos = wpos + 3ULL;

  u32 prev_u = u0;
  u32 prev_l = l0;
  u64 t = 1ULL;
  while (t < sbp_len) {
    u32 u = ord_arr[(u64)cert[ipos + t]];
    u32 l = perm_var[(u64)u];
    u32 aux_v = (u32)(cur_mv + (t - 1ULL));
    u32 pos_y = aux_v << 1;
    u32 neg_y = pos_y | 1u;
    if (t == 1ULL) {
      out_cnf[wpos + 0ULL] = 2u;
      out_cnf[wpos + 1ULL] = prev_l;
      out_cnf[wpos + 2ULL] = pos_y;
      out_cnf[wpos + 3ULL] = 2u;
      out_cnf[wpos + 4ULL] = (prev_u << 1) | 1u;
      out_cnf[wpos + 5ULL] = pos_y;
      wpos = wpos + 6ULL;
    } else {
      u32 prev_neg_y = ((aux_v - 1u) << 1) | 1u;
      out_cnf[wpos + 0ULL] = 3u;
      out_cnf[wpos + 1ULL] = prev_neg_y;
      out_cnf[wpos + 2ULL] = prev_l;
      out_cnf[wpos + 3ULL] = pos_y;
      out_cnf[wpos + 4ULL] = 3u;
      out_cnf[wpos + 5ULL] = prev_neg_y;
      out_cnf[wpos + 6ULL] = (prev_u << 1) | 1u;
      out_cnf[wpos + 7ULL] = pos_y;
      wpos = wpos + 8ULL;
    }
    out_cnf[wpos + 0ULL] = 3u;
    out_cnf[wpos + 1ULL] = neg_y;
    out_cnf[wpos + 2ULL] = (u << 1) | 1u;
    out_cnf[wpos + 3ULL] = l;
    wpos = wpos + 4ULL;
    prev_u = u;
    prev_l = l;
    t = t + 1ULL;
  }
  out_cnf[1ULL] = (u32)(cur_mv + tail_len);
  out_cnf[2ULL] = (u32)(cur_nc + 1ULL + tail_len * 3ULL);
  out_cnf[3ULL] = (u32)wpos;
  return 1ULL;
}

u64 vsb1_verify_and_emit(const u32 *cnf, const u32 *cert, u64 cwords, u32 *work) {
  u64 nv = (u64)cnf[1ULL];
  u64 n_cls = (u64)cnf[2ULL];
  u64 tot_w = (u64)cnf[3ULL];
  vsb1_copy_u32(work, cnf, tot_w);
  if (cwords < 4ULL || cert[0ULL] != 0x31425356u) { return 0ULL; }
  u64 n_ord = (u64)cert[1ULL];
  u64 n_gens = (u64)cert[2ULL];
  u64 decl_cw = (u64)cert[3ULL];
  if (decl_cw != cwords || n_ord > nv || 4ULL + n_ord > cwords) { return 0ULL; }
  u32 *ord_arr = work + 32768ULL;
  u32 *supp = work + 49152ULL;
  u32 *perm_var = work + 65536ULL;
  u32 *lit_mark = work + 81920ULL;
  u32 *seen = work + 98304ULL;
  if (vsb1_check_ord(cert, n_ord, nv, ord_arr, seen) == 0ULL) { return 0ULL; }
  vsb1_reset_perm(supp, perm_var, nv);
  vsb1_zero_u32(lit_mark, nv * 2ULL);

  u64 cpos = 4ULL + n_ord;
  u64 g = 0ULL;
  while (g < n_gens) {
    if (cpos > cwords || cwords - cpos < 3ULL) {
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    u64 n_supp = (u64)cert[cpos + 0ULL];
    u64 n_touch = (u64)cert[cpos + 1ULL];
    u64 sbp_len = (u64)cert[cpos + 2ULL];
    if (n_supp == 0ULL || n_supp > nv || n_touch > n_cls ||
        sbp_len == 0ULL || sbp_len > 64ULL) {
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    u64 need = 3ULL + n_supp * 2ULL + n_touch * 2ULL + sbp_len;
    if (cpos + need > cwords) {
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    u64 spos = cpos + 3ULL;
    u64 tpos = spos + n_supp * 2ULL;
    u64 ipos = tpos + n_touch * 2ULL;
    if (vsb1_load_gen_perm(cert, spos, n_supp, nv, supp, perm_var) == 0ULL) {
      vsb1_reset_perm(supp, perm_var, nv);
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    if (vsb1_check_bijective(cert, spos, n_supp, supp, seen, nv) == 0ULL) {
      vsb1_reset_perm(supp, perm_var, nv);
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    if (vsb1_check_gen_clauses(cnf, n_cls, cert, tpos, n_touch, work) == 0ULL) {
      vsb1_reset_perm(supp, perm_var, nv);
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    if (vsb1_check_ord_prefix(ord_arr, n_ord, cert, ipos, sbp_len, supp) == 0ULL) {
      vsb1_reset_perm(supp, perm_var, nv);
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    if (vsb1_emit_sbp(work, ord_arr, cert, ipos, sbp_len, perm_var) == 0ULL) {
      vsb1_reset_perm(supp, perm_var, nv);
      vsb1_copy_u32(work, cnf, tot_w);
      return 0ULL;
    }
    vsb1_reset_perm(supp, perm_var, nv);
    cpos = cpos + need;
    g = g + 1ULL;
  }
  if (cpos != cwords) {
    vsb1_copy_u32(work, cnf, tot_w);
    return 0ULL;
  }
  return 1ULL;
}

u64 vsb1_symbreak_bytes(const u32 *in_cnf, u64 len1, const u8 *in2, u64 len2,
                        u32 *out_work, u64 n) {
  (void)in2;
  (void)len2;
  if ((len1 & 3ULL) != 0ULL || len1 < 16ULL || len1 > 65536ULL) { return 0ULL; }
  if (n < 1048576ULL) { return 0ULL; }
  u64 cnf_words = len1 >> 2ULL;
  u32 *cl_offs = out_work + 16384ULL;
  if (vsb1_scan_clauses(in_cnf, cnf_words, cl_offs, 16384ULL) == 0ULL) {
    return 0ULL;
  }
  u64 tot_w = (u64)in_cnf[3ULL];
  vsb1_copy_u32(out_work, in_cnf, tot_w);

  u64 host_bytes = 524288ULL;
  u64 wcap = (n - host_bytes) & (~65535ULL);
  if (wcap < 524288ULL || wcap > 33554432ULL) { return 1ULL; }
  u64 vm_ctx = ((u64)out_work) + 458752ULL;
  u64 mem_base = ((u64)out_work) + host_bytes;
  u64 *vm = (u64 *)vm_ctx;
  vm[0ULL] = mem_base;
  vm[1ULL] = wcap;
  vm[2ULL] = wcap;

  u32 *w_in = (u32 *)(mem_base + 16384ULL);
  vsb1_copy_u32(w_in, in_cnf, tot_w);
  u32 out_off32 = 81920u;
  u32 out_max32 = 131072u;
  u32 w_st = 0u;
  u64 w_rem = 0ULL;
  u32 w_len = 0u;
  C0_TIE3(w_st, w_rem, w_len,
          vibesat_wasm_symbreak(vm_ctx, 80000000ULL, 16384u, out_off32, out_max32));
  (void)w_rem;
  if (w_st != 0u || w_len < 16u || w_len > out_max32 || (w_len & 3u) != 0u) {
    return 1ULL;
  }
  const u32 *cert = (const u32 *)(mem_base + (u64)out_off32);
  vsb1_verify_and_emit(in_cnf, cert, (u64)(w_len >> 2u), out_work);
  return 1ULL;
}
"

/-- Open `VSB1` host `Module` declaring `vsb1_wasm_extern`. -/
def vsb1HostMod : Module :=
  { fns := vsb1_fns, externs := [vsb1_wasm_extern], exits := [] }

/-! ## Separation-Logic Function Contracts (`Spec`) -/

/-- Canonical `XFree` contract for external lowered Wasm `vibesat_wasm_symbreak`. -/
def vsb1WasmExternSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun (vmCtx, fuel, _, _, _, ()) m Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R m ∧
      ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m'

def vsb1CopySpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨dst, src, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ds ss : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) dst ds ⋆ array (t := i32) src ss ⋆ R) mem ∧
      n.toNat ≤ ds.length ∧ n.toNat ≤ ss.length ∧
      ds.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧
      ∀ (ds' : List (BitVec 32)) (mem' : Mem 64),
        ds'.length = ds.length →
        ds'.take n.toNat = ss.take n.toNat →
        ds'.drop n.toNat = ds.drop n.toNat →
        (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) mem' →
        Q (n, ()) mem'

def vsb1ZeroSpec : Spec [i64, i64] [i64] :=
  fun ⟨arr, n, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ R) mem ∧
      n.toNat ≤ as0.length ∧ as0.length < 2 ^ 60 ∧
      ∀ (as' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length →
        (∀ i < n.toNat, as'.getD i 0#32 = 0#32) →
        (array (t := i32) arr as' ⋆ R) mem' →
        Q (n, ()) mem'

def vsb1ResetPermSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨supp, permVar, nv, ⟨⟩⟩ mem Q _ =>
    ∃ (ss ps : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) supp ss ⋆ array (t := i32) permVar ps ⋆ R) mem ∧
      nv.toNat ≤ 8192 ∧ nv.toNat ≤ ss.length ∧ nv.toNat ≤ ps.length ∧
      ss.length < 2 ^ 60 ∧ ps.length < 2 ^ 60 ∧
      ∀ (ss' ps' : List (BitVec 32)) (mem' : Mem 64),
        ss'.length = ss.length → ps'.length = ps.length →
        (∀ v < nv.toNat, ss'.getD v 0#32 = 0#32 ∧ (ps'.getD v 0#32).toNat = 2 * v) →
        (array (t := i32) supp ss' ⋆ array (t := i32) permVar ps' ⋆ R) mem' →
        Q (nv, ()) mem'

def vsb1ScanClausesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (cs os : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os ⋆ R) mem ∧
      cnfWords.toNat = cs.length ∧ cap.toNat = os.length ∧
      cs.length < 2 ^ 32 ∧ os.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
        os'.length = os.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) mem' →
        (r = 1#64 →
          4 ≤ cs.length ∧
          cs.getD 0 0#32 = cnf1Magic ∧
          (cs.getD 1 0#32).toNat ≤ 8192 ∧
          (cs.getD 2 0#32).toNat ≤ cap.toNat ∧
          4 ≤ (cs.getD 3 0#32).toNat ∧
          (cs.getD 3 0#32).toNat ≤ cs.length ∧
          (cs.getD 3 0#32).toNat ≤ cap.toNat ∧
          ∃ cls : List (List Nat),
            ScanClausesRel cs (2 * (cs.getD 1 0#32).toNat) 4 (cs.getD 3 0#32).toNat
              (os'.take (cs.getD 2 0#32).toNat) cls) →
        Q (r, ()) mem'

def vsb1CheckOrdSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cert, nOrd, nv, ordArr, seen, ⟨⟩⟩ mem Q _ =>
    ∃ (certs oa sn : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) cert certs ⋆ array (t := i32) ordArr oa ⋆
        array (t := i32) seen sn ⋆ R) mem ∧
      4 + nOrd.toNat ≤ certs.length ∧ nOrd.toNat ≤ oa.length ∧ nv.toNat ≤ sn.length ∧
      certs.length < 2 ^ 60 ∧ oa.length < 2 ^ 60 ∧ sn.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (oa' sn' : List (BitVec 32)) (mem' : Mem 64),
        oa'.length = oa.length → sn'.length = sn.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cert certs ⋆ array (t := i32) ordArr oa' ⋆
          array (t := i32) seen sn' ⋆ R) mem' →
        (r = 1#64 → ∀ q < nOrd.toNat, (oa'.getD q 0#32).toNat < nv.toNat) →
        Q (r, ()) mem'

def vsb1LoadGenPermSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cert, spos, nSupp, nv, supp, permVar, ⟨⟩⟩ mem Q _ =>
    ∃ (certs ss ps : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
        array (t := i32) permVar ps ⋆ R) mem ∧
      spos.toNat + 2 * nSupp.toNat ≤ certs.length ∧
      nv.toNat ≤ 8192 ∧ nv.toNat ≤ ss.length ∧ nv.toNat ≤ ps.length ∧
      certs.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧ ps.length < 2 ^ 60 ∧
      (∀ v < nv.toNat, ss.getD v 0#32 = 0#32 ∧ (ps.getD v 0#32).toNat = 2 * v) ∧
      ∀ (r : BitVec 64) (ss' ps' : List (BitVec 32)) (mem' : Mem 64),
        ss'.length = ss.length → ps'.length = ps.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cert certs ⋆ array (t := i32) supp ss' ⋆
          array (t := i32) permVar ps' ⋆ R) mem' →
        (r = 1#64 →
          (∀ v < nv.toNat, (ps'.getD v 0#32).toNat < 2 * nv.toNat) ∧
          (∀ v < nv.toNat, ss'.getD v 0#32 = 0#32 → (ps'.getD v 0#32).toNat = 2 * v)) →
        Q (r, ()) mem'

def vsb1CheckBijectiveSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cert, spos, nSupp, supp, seen, nv, ⟨⟩⟩ mem Q _ =>
    ∃ (certs ss sn : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
        array (t := i32) seen sn ⋆ R) mem ∧
      spos.toNat + 2 * nSupp.toNat ≤ certs.length ∧
      nv.toNat ≤ 8192 ∧ nv.toNat ≤ ss.length ∧ nv.toNat ≤ sn.length ∧
      certs.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧ sn.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (sn' : List (BitVec 32)) (mem' : Mem 64),
        sn'.length = sn.length →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
          array (t := i32) seen sn' ⋆ R) mem' →
        Q (r, ()) mem'

def vsb1CheckUntouchedSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨cnf, cOff, supp, ⟨⟩⟩ mem Q _ =>
    ∃ (cs ss : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) supp ss ⋆ R) mem ∧
      cOff.toNat < cs.length ∧
      cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length ∧
      (∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) ∧
      nv ≤ ss.length ∧ cs.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∀ l ∈ decodeClauseAt cs cOff.toNat, ss.getD (l / 2) 0#32 = 0#32) →
        Q (r, ()) mem

def vsb1CheckSubsumedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cOff, wOff, permVar, litMark, ⟨⟩⟩ mem Q _ =>
    ∃ (cs ps lm : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
        array (t := i32) litMark lm ⋆ R) mem ∧
      cOff.toNat < cs.length ∧
      cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length ∧
      wOff.toNat < cs.length ∧
      wOff.toNat + 1 + (cs.getD wOff.toNat 0#32).toNat ≤ cs.length ∧
      (∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) ∧
      (∀ q ∈ decodeClauseAt cs wOff.toNat, q < 2 * nv) ∧
      nv ≤ ps.length ∧ 2 * nv ≤ lm.length ∧
      cs.length < 2 ^ 60 ∧ ps.length < 2 ^ 60 ∧ lm.length < 2 ^ 60 ∧
      (∀ v < nv, (ps.getD v 0#32).toNat < 2 * nv) ∧
      (∀ x < 2 * nv, lm.getD x 0#32 = 0#32) ∧
      ∀ (r : BitVec 64) (lm' : List (BitVec 32)) (mem' : Mem 64),
        lm'.length = lm.length →
        (r = 0#64 ∨ r = 1#64) →
        (∀ x < 2 * nv, lm'.getD x 0#32 = 0#32) →
        (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
          array (t := i32) litMark lm' ⋆ R) mem' →
        (r = 1#64 → ∀ q ∈ decodeClauseAt cs wOff.toNat,
          q ∈ (decodeClauseAt cs cOff.toNat).map
            (evalPerm (fun v => (ps.getD v 0#32).toNat))) →
        Q (r, ()) mem'

/-- Spatial layout of the 7 fixed `16,384`-word `u32` host slices in `[work, work + 458752)`. -/
def Vsb1WorkSlices (work : BitVec 64)
    (outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) work outWs ⋆
  array (t := i32) (work + 65536#64) offsWs ⋆
  array (t := i32) (work + 131072#64) ordWs ⋆
  array (t := i32) (work + 196608#64) suppWs ⋆
  array (t := i32) (work + 262144#64) permWs ⋆
  array (t := i32) (work + 327680#64) markWs ⋆
  array (t := i32) (work + 393216#64) seenWs

def Vsb1SliceLens (outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32)) : Prop :=
  outWs.length = 16384 ∧ offsWs.length = 16384 ∧ ordWs.length = 16384 ∧
  suppWs.length = 16384 ∧ permWs.length = 16384 ∧ markWs.length = 16384 ∧
  seenWs.length = 16384

def vsb1CheckGenClausesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, nCls, cert, tpos, nTouch, work, ⟨⟩⟩ mem Q _ =>
    ∃ (cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32))
      (nv totW : Nat) (F0 : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) mem ∧
      Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs ∧
      nv ≤ 8192 ∧ nCls.toNat ≤ 16384 ∧ 4 ≤ totW ∧ totW ≤ cs.length ∧ cs.length < 2 ^ 32 ∧
      tpos.toNat + 2 * nTouch.toNat ≤ certs.length ∧ certs.length < 2 ^ 60 ∧
      ScanClausesRel cs (2 * nv) 4 totW (offsWs.take nCls.toNat) F0 ∧
      (∀ v < nv, (permWs.getD v 0#32).toNat < 2 * nv) ∧
      (∀ v < nv, suppWs.getD v 0#32 = 0#32 → (permWs.getD v 0#32).toNat = 2 * v) ∧
      (∀ x < 2 * nv, markWs.getD x 0#32 = 0#32) ∧
      ∀ (r : BitVec 64) (markWs' : List (BitVec 32)) (mem' : Mem 64),
        markWs'.length = 16384 →
        (r = 0#64 ∨ r = 1#64) →
        (∀ x < 2 * nv, markWs'.getD x 0#32 = 0#32) →
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs' seenWs ⋆ R) mem' →
        (r = 1#64 → PermPreservesClauses (fun v => (permWs.getD v 0#32).toNat) F0) →
        Q (r, ()) mem'

/-- Decoded `(u_t, permVar u_t)` pairs extracted from `ordWs` at indices
`cert[ipos ..< ipos + len)`. -/
def decodeSbpPairs (ordWs certs permWs : List (BitVec 32)) (ipos sbpLen : Nat) :
    List (Nat × Nat) :=
  (slice32 certs ipos sbpLen).map fun idx =>
    let u := (ordWs.getD idx.toNat 0#32).toNat
    (u, (permWs.getD u 0#32).toNat)

def vsb1CheckOrdPrefixSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨ordArr, nOrd, cert, ipos, sbpLen, supp, ⟨⟩⟩ mem Q _ =>
    ∃ (ordWs certs suppWs permWs : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop),
      (array (t := i32) ordArr ordWs ⋆ array (t := i32) cert certs ⋆
        array (t := i32) supp suppWs ⋆ R) mem ∧
      nOrd.toNat ≤ ordWs.length ∧ ipos.toNat + sbpLen.toNat ≤ certs.length ∧
      nv ≤ suppWs.length ∧ nv ≤ permWs.length ∧
      ordWs.length < 2 ^ 60 ∧ certs.length < 2 ^ 60 ∧ suppWs.length < 2 ^ 60 ∧
      (∀ q < nOrd.toNat, (ordWs.getD q 0#32).toNat < nv) ∧
      (∀ v < nv, suppWs.getD v 0#32 = 0#32 → (permWs.getD v 0#32).toNat = 2 * v) ∧
      ∀ (r : BitVec 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          1 ≤ sbpLen.toNat ∧ sbpLen.toNat ≤ nOrd.toNat ∧
          (∀ idx ∈ slice32 certs ipos.toNat sbpLen.toNat, idx.toNat < nOrd.toNat) ∧
          OrdPrefixPairs (fun v => (permWs.getD v 0#32).toNat)
            ((ordWs.take nOrd.toNat).map BitVec.toNat)
            (decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat)) →
        Q (r, ()) mem

def vsb1EmitSbpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨outCnf, ordArr, cert, ipos, sbpLen, permVar, ⟨⟩⟩ mem Q _ =>
    ∃ (outWs ordWs certs permWs : List (BitVec 32))
      (mv0 curMv nOrd : Nat) (Facc : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) outCnf outWs ⋆ array (t := i32) ordArr ordWs ⋆
        array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) mem ∧
      outWs.length = 16384 ∧ ordWs.length = 16384 ∧ permWs.length = 16384 ∧
      nOrd ≤ 16384 ∧ ipos.toNat + sbpLen.toNat ≤ certs.length ∧ certs.length < 2 ^ 60 ∧
      1 ≤ sbpLen.toNat ∧ mv0 ≤ curMv ∧ mv0 ≤ 8192 ∧
      Cnf1Decoded outWs curMv Facc ∧
      (∀ q < nOrd, (ordWs.getD q 0#32).toNat < mv0) ∧
      (∀ v < mv0, (permWs.getD v 0#32).toNat < 2 * mv0) ∧
      (∀ idx ∈ slice32 certs ipos.toNat sbpLen.toNat, idx.toNat < nOrd) ∧
      ∀ (r : BitVec 64) (outWs' : List (BitVec 32)) (mem' : Mem 64),
        outWs'.length = 16384 →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) outCnf outWs' ⋆ array (t := i32) ordArr ordWs ⋆
          array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) mem' →
        (r = 1#64 →
          let pairs := decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat
          Cnf1Decoded outWs' (curMv + sbpAuxCount pairs)
            (Facc ++ sbpGenClauses curMv pairs)) →
        Q (r, ()) mem'

def vsb1VerifyAndEmitSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cert, cwords, work, ⟨⟩⟩ mem Q _ =>
    ∃ (cs certs outWs offsWs ordWs suppWs permWs markWs seenWs : List (BitVec 32))
      (nv0 : Nat) (F0 : List (List Nat)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs seenWs ⋆ R) mem ∧
      Vsb1SliceLens outWs offsWs ordWs suppWs permWs markWs seenWs ∧
      cwords.toNat = certs.length ∧ certs.length < 2 ^ 32 ∧ cs.length ≤ 16384 ∧
      nv0 ≤ 8192 ∧ Cnf1Decoded cs nv0 F0 ∧
      ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
        (offsWs.take (cs.getD 2 0#32).toNat) F0 ∧
      ∀ (r : BitVec 64) (outWs' ordWs' suppWs' permWs' markWs' seenWs' : List (BitVec 32))
        (mem' : Mem 64),
        Vsb1SliceLens outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' →
        (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vsb1WorkSlices work outWs' offsWs ordWs' suppWs' permWs' markWs' seenWs' ⋆ R) mem' →
        (∃ outNv outCls, Cnf1Decoded outWs' outNv outCls ∧
          (SatExists outCls ↔ SatExists F0)) →
        Q (r, ()) mem'

def vsb1SymbreakBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨inCnf, len1, in2, len2, outWork, n, ⟨⟩⟩ mem Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) mem ∧
      len1.toNat = bs1.length ∧ len2.toNat = bs2.length ∧
      inCnf.toNat + bs1.length < 2 ^ 64 ∧
      in2.toNat + bs2.length < 2 ^ 64 ∧
      outWork.toNat + n.toNat < 2 ^ 64 ∧
      ∀ (r : BitVec 64) (mem' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 → (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n.toNat ⋆ R) mem') →
        (r = 1#64 → 1048576 ≤ n.toNat ∧
          ∃ (inWs outWs : List (BitVec 32)) (inNv outNv : Nat) (inCls outCls : List (List Nat)),
            bytesOf (t := i32) inWs = bs1 ∧
            outWs.length = 16384 ∧
            Cnf1Decoded inWs inNv inCls ∧
            Cnf1Decoded outWs outNv outCls ∧
            (SatExists outCls ↔ SatExists inCls) ∧
            (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outWs ⋆
              region (outWork + 65536#64) (n.toNat - 65536) ⋆ R) mem') →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.Vibesat.Sym
