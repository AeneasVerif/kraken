/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Vibesat.Xor.Elab
public import LeanQbe.T.Examples.Vibesat.Xor.Cnf1Proofs
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve

/-!
# `Vibesat.Common.WasmCnfKit`: Shared `CNF1`, 7-Slice Workspace & Wasm-Host Proof Kit

Consolidates the shared C0 specifications, pure `BitVec` / `slice32` / `CNF1` lemmas, leaf C0 WP
proofs (`copy_u32`, `zero_u32`, `scan_clauses`), 7-slice `[work, work + 458752)` workspace carving,
and Wasm-host bytes driver WP proof shared by `Vibesat.Sym` (`VSB1`) and `Vibesat.Xor` (`VXG2`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Common

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC LeanQbe.T.FC.SliceCarve
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Xor

/-! ## 1. Shared Specifications & 7-Slice Workspace Layout -/

@[expose] public section

/-- Word capacity of each of the 7 fixed `u32` host slices in `[work, work + 458752)`. -/
def wasmCnfSliceCap : Nat := 16384

/-- Canonical `XFree` contract for a 5-arg lowered Wasm guest `(vmCtx, fuel, in, out, max)`. -/
def wasmCnfExternSpec : Spec [i64, i64, i32, i32, i32] [i32, i64, i32] :=
  fun (vmCtx, fuel, _, _, _, ()) m Q _ =>
    ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      WasmMemInv true vmCtx memBase memLen memCap R m ∧
      ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m'

/-- Shared `u32` word-array copy contract (`*_copy_u32`). -/
def wasmCnfCopySpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨dst, src, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ds ss : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) dst ds ⋆ array (t := i32) src ss ⋆ R) mem ∧
      n.toNat ≤ ds.length ∧ n.toNat ≤ ss.length ∧ ds.length < 2 ^ 60 ∧ ss.length < 2 ^ 60 ∧
      ∀ (ds' : List (BitVec 32)) (mem' : Mem 64),
        ds'.length = ds.length → ds'.take n.toNat = ss.take n.toNat →
        ds'.drop n.toNat = ds.drop n.toNat →
        (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) mem' → Q (n, ()) mem'

/-- Shared `u32` word-array zeroing contract (`*_zero_u32`). -/
def wasmCnfZeroSpec : Spec [i64, i64] [i64] :=
  fun ⟨arr, n, ⟨⟩⟩ mem Q _ =>
    ∃ (as0 : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) arr as0 ⋆ R) mem ∧ n.toNat ≤ as0.length ∧ as0.length < 2 ^ 60 ∧
      ∀ (as' : List (BitVec 32)) (mem' : Mem 64),
        as'.length = as0.length → (∀ i < n.toNat, as'.getD i 0#32 = 0#32) →
        (array (t := i32) arr as' ⋆ R) mem' → Q (n, ()) mem'

/-- Shared `CNF1` header & clause-stream scanner contract (`*_scan_clauses`). -/
def wasmCnfScanClausesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q _ =>
    ∃ (cs os : List (BitVec 32)) (R : Mem 64 → Prop),
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os ⋆ R) mem ∧
      cnfWords.toNat = cs.length ∧ cap.toNat = os.length ∧ cs.length < 2 ^ 32 ∧ os.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
        os'.length = os.length → (r = 0#64 ∨ r = 1#64) →
        (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) mem' →
        (r = 1#64 →
          4 ≤ cs.length ∧ cs.getD 0 0#32 = cnf1Magic ∧ (cs.getD 1 0#32).toNat ≤ 8192 ∧
          (cs.getD 2 0#32).toNat ≤ cap.toNat ∧ 4 ≤ (cs.getD 3 0#32).toNat ∧
          (cs.getD 3 0#32).toNat ≤ cs.length ∧ (cs.getD 3 0#32).toNat ≤ cap.toNat ∧
          ∃ cls : List (List Nat),
            ScanClausesRel cs (2 * (cs.getD 1 0#32).toNat) 4 (cs.getD 3 0#32).toNat
              (os'.take (cs.getD 2 0#32).toNat) cls) →
        Q (r, ()) mem'

/-- Spatial layout of 7 fixed `16,384`-word `u32` host slices in `[work, work + 458752)`. -/
def WasmCnfWorkSlices (work : BitVec 64) (s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)) :
    Mem 64 → Prop :=
  array (t := i32) work s0 ⋆ array (t := i32) (work + 65536#64) s1 ⋆
  array (t := i32) (work + 131072#64) s2 ⋆ array (t := i32) (work + 196608#64) s3 ⋆
  array (t := i32) (work + 262144#64) s4 ⋆ array (t := i32) (work + 327680#64) s5 ⋆
  array (t := i32) (work + 393216#64) s6

/-- Length invariant (`16,384` words per slice) for `WasmCnfWorkSlices`. -/
abbrev WasmCnfSliceLens (s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)) : Prop :=
  s0.length = 16384 ∧ s1.length = 16384 ∧ s2.length = 16384 ∧ s3.length = 16384 ∧
  s4.length = 16384 ∧ s5.length = 16384 ∧ s6.length = 16384

vxg_c0! wasm_cnf "
typedef C0_RET3(u32, u64, u32) wasm_cnf_ret;
extern wasm_cnf_ret wasm_cnf_guest(u64 vm_ctx, u64 fuel, u32 in_off, u32 out_off, u32 out_max);
extern u64 wasm_cnf_tail(const u32 *in_cnf, const u32 *cert, u64 cwords, u32 *out_work);

u64 wasm_cnf_copy_u32(u32 *dst, const u32 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) { dst[i] = src[i]; i = i + 1ULL; }
  return n;
}

u64 wasm_cnf_zero_u32(u32 *arr, u64 n) {
  u64 i = 0ULL;
  while (i < n) { arr[i] = 0u; i = i + 1ULL; }
  return n;
}

u64 wasm_cnf_scan_clauses(const u32 *cnf, u64 cnf_words, u32 *cl_offs, u64 cap) {
  if (cnf_words < 4ULL) { return 0ULL; }
  if (cnf[0ULL] != 0x31464E43u) { return 0ULL; }
  u64 nv = (u64)cnf[1ULL];
  u64 n_cls = (u64)cnf[2ULL];
  u64 tot_w = (u64)cnf[3ULL];
  if (nv > 8192ULL || n_cls > cap || tot_w < 4ULL || tot_w > cnf_words || tot_w > cap) {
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

u64 wasm_cnf_bytes_driver(const u32 *in_cnf, u64 len1, const u8 *in2, u64 len2,
                          u32 *out_work, u64 n) {
  (void)in2; (void)len2;
  if ((len1 & 3ULL) != 0ULL || len1 < 16ULL || len1 > 65536ULL) { return 0ULL; }
  if (n < 1048576ULL) { return 0ULL; }
  u64 cnf_words = len1 >> 2ULL;
  u32 *cl_offs = out_work + 16384ULL;
  if (wasm_cnf_scan_clauses(in_cnf, cnf_words, cl_offs, 16384ULL) == 0ULL) { return 0ULL; }
  u64 tot_w = (u64)in_cnf[3ULL];
  wasm_cnf_copy_u32(out_work, in_cnf, tot_w);
  u64 host_bytes = 524288ULL;
  u64 wcap = (n - host_bytes) & (~65535ULL);
  if (wcap < 524288ULL || wcap > 33554432ULL) { return 1ULL; }
  u64 vm_ctx = ((u64)out_work) + 458752ULL;
  u64 mem_base = ((u64)out_work) + host_bytes;
  u64 *vm = (u64 *)vm_ctx;
  vm[0ULL] = mem_base; vm[1ULL] = wcap; vm[2ULL] = wcap;
  u32 *w_in = (u32 *)(mem_base + 16384ULL);
  wasm_cnf_copy_u32(w_in, in_cnf, tot_w);
  u32 out_off32 = 81920u; u32 out_max32 = 131072u;
  u32 w_st = 0u; u64 w_rem = 0ULL; u32 w_len = 0u;
  C0_TIE3(w_st, w_rem, w_len, wasm_cnf_guest(vm_ctx, 80000000ULL, 16384u, out_off32, out_max32));
  (void)w_rem;
  if (w_st != 0u || w_len < 16u || w_len > out_max32 || (w_len & 3u) != 0u) { return 1ULL; }
  const u32 *cert = (const u32 *)(mem_base + (u64)out_off32);
  return wasm_cnf_tail(in_cnf, cert, (u64)(w_len >> 2u), out_work);
}
"

end

@[framecalc] public theorem wasmCnfWorkSlices_fc_eq (work : BitVec 64)
    (s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)) :
    WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 =
      (array (t := i32) work s0 ⋆ array (t := i32) (work + 65536#64) s1 ⋆
       array (t := i32) (work + 131072#64) s2 ⋆ array (t := i32) (work + 196608#64) s3 ⋆
       array (t := i32) (work + 262144#64) s4 ⋆ array (t := i32) (work + 327680#64) s5 ⋆
       array (t := i32) (work + 393216#64) s6) := rfl

/-! ## 2. Pure Indexing, BitVec, `slice32` & `CNF1` Helpers -/

public theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) : i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by omega
public theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by bv_omega
public theorem idx32_add_bv (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by bv_omega
public theorem idx32_add3_bv (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by bv_omega

public theorem getElem_eq_idx {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by subst h; rfl

public theorem bv_setWidth64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_toNat_mod64 (x : BitVec 32) : x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

@[simp] public theorem bv32_toNat_mod_2pow64 (x : BitVec 32) :
    x.toNat % 18446744073709551616 = x.toNat := bv32_toNat_mod64 x

public theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_sub_toNat (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le h

public theorem bv64_mul2_toNat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a * 2#64).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem take_set_self_snoc {α : Type} (xs : List α) (w : Nat) (v : α) (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self hw, Option.toList_some,
    List.take_set_of_le (Nat.le_refl _)]

public theorem drop_set_of_lt {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
    (xs.set w v).drop i = xs.drop i := by
  induction xs generalizing w i with
  | nil => simp
  | cons _ rest ih =>
    cases i with
    | zero => omega
    | succ i => cases w with | zero => simp | succ w => simp [ih w i (by omega)]

public theorem getD_set_self {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

public theorem getD_set_ne {α : Type} (xs : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem getElem_eq_getD_u32 (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    xs[i] = xs.getD i 0#32 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public theorem getElem_idx_eq_getD (xs : List (BitVec 32)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs.getD b 0#32 := by
  rw [getElem_eq_idx xs ha hb h, getElem_eq_getD_u32 xs b hb]

public theorem slice32_snoc (xs : List (BitVec 32)) (off i : Nat) (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := by
  simp only [slice32]; rw [List.take_add_one]
  have hlt : i < (xs.drop off).length := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]

public theorem slice32_snoc_mem_iff (xs : List (BitVec 32)) (off j : Nat)
    (hj : off + j < xs.length) (l : Nat) :
    l ∈ (slice32 xs off (j + 1)).map BitVec.toNat ↔
      l ∈ (slice32 xs off j).map BitVec.toNat ∨ l = (xs[off + j]'hj).toNat := by
  rw [slice32_snoc xs off j hj, List.map_append, List.mem_append, List.map_cons, List.map_nil,
    List.mem_singleton]

public theorem slice32_set_snoc (xs : List (BitVec 32)) (lo o : Nat) (v : BitVec 32)
    (hlo : lo ≤ o) (ho : o < xs.length) :
    slice32 (xs.set o v) lo (o + 1 - lo) = slice32 xs lo (o - lo) ++ [v] := by
  have h1 : (xs.set o v).take (o + 1) =
      (xs.set o v).take lo ++ slice32 (xs.set o v) lo (o + 1 - lo) := by
    conv => lhs; rw [show o + 1 = lo + (o + 1 - lo) by omega, List.take_add]
    rfl
  have h2 : xs.take o = xs.take lo ++ slice32 xs lo (o - lo) := by
    conv => lhs; rw [show o = lo + (o - lo) by omega, List.take_add]
    rfl
  rw [take_set_self_snoc xs o v ho, List.take_set_of_le hlo, h2, List.append_assoc] at h1
  exact ((List.append_right_inj _).mp h1).symm

public theorem slice32_getElem (xs : List (BitVec 32)) (off len j : Nat)
    (hj : j < (slice32 xs off len).length) :
    (slice32 xs off len)[j]'hj = xs[off + j]'(by simp [slice32] at hj; omega) := by
  apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  have hjLen : j < len := by simp [slice32] at hj; omega
  have hjOff : j < xs.length - off := by simp [slice32] at hj; omega
  simp [slice32, List.getElem?_take_of_lt hjLen, List.getElem?_drop]

public theorem bv32_ushr1_toNat (x : BitVec 32) : (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := by
  change (x >>> (1 : BitVec 32).toNat).toNat = x.toNat / 2; rw [BitVec.toNat_ushiftRight]; rfl

public theorem bv32_ushr1_ofNat_toNat (x : BitVec 32) :
    (x >>> (OfNat.ofNat 1 : BitVec 32)).toNat = x.toNat / 2 := bv32_ushr1_toNat x

public theorem bv32_xor1_toNat (p : BitVec 32) : (p ^^^ 1#32).toNat = p.toNat ^^^ 1 :=
  BitVec.toNat_xor p 1#32

public theorem clause_elem_lt_of_decodeClauseAt {cs : List (BitVec 32)} {off bound : Nat}
    (hbnd : off + 1 + (cs.getD off 0#32).toNat ≤ cs.length)
    (hlits : ∀ l ∈ decodeClauseAt cs off, l < bound) {j : Nat}
    (hj : j < (cs.getD off 0#32).toNat) : (cs[off + 1 + j]'(by omega)).toNat < bound := by
  apply hlits; unfold decodeClauseAt
  have hlt_sl : j < (slice32 cs (off + 1) (cs.getD off 0#32).toNat).length := by
    simp only [slice32, List.length_take, List.length_drop]; omega
  rw [← slice32_getElem cs (off + 1) (cs.getD off 0#32).toNat j hlt_sl]
  exact List.mem_map_of_mem (List.getElem_mem hlt_sl)

public theorem clause_lit_step_bounds {cs : List (BitVec 32)} {cOff : BitVec 64} {nv : Nat}
    (hcLt : cOff.toNat < cs.length)
    (hcBnd : cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length)
    (hfCs : cs.length < 2 ^ 60)
    (hlits : ∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) :
    cOff.toNat + 1 +
      (cs[(cOff * 4#64).toNat / 4]'(by rw [idx32_bv cOff (by omega)]; exact hcLt)).toNat ≤
      cs.length ∧
    (∀ j : Nat,
      (j < (cs[cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
        (by rw [idx32_nat cOff.toNat (by omega)]; exact hcLt)).toNat % 2 ^ 64) ↔
        j < (cs.getD cOff.toNat 0#32).toNat) ∧
    (∀ (j : BitVec 64) (hj : j.toNat < (cs.getD cOff.toNat 0#32).toNat),
      cOff.toNat + 1 + j.toNat < cs.length ∧
      ((cOff + 1#64 + j) * 4#64).toNat / 4 = cOff.toNat + 1 + j.toNat ∧
      (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
        cOff.toNat + 1 + j.toNat ∧
      (j + 1).toNat = j.toNat + 1 ∧
      (cs[cOff.toNat + 1 + j.toNat]'(by omega)).toNat < 2 * nv) := by
  have hc0 := idx32_bv cOff (by omega)
  have hc0N := idx32_nat cOff.toNat (by omega)
  refine ⟨by rw [getElem_idx_eq_getD cs (by omega) hcLt hc0]; exact hcBnd, fun j => ?_,
    fun j hj => ⟨by omega,
      idx32_add3_bv cOff 1#64 j (by change cOff.toNat + 1 + j.toNat < 2 ^ 60; omega),
      by omega, by bv_omega, clause_elem_lt_of_decodeClauseAt hcBnd hlits hj⟩⟩
  rw [getElem_idx_eq_getD cs (by omega) hcLt hc0N, bv32_toNat_mod64]

public theorem decodeClauseAt_congr_ge {ws1 ws2 : List (BitVec 32)} {pos posEnd : Nat}
    (hp : pos < posEnd) (hb : pos + 1 + (ws1.getD pos 0#32).toNat ≤ posEnd)
    (hle1 : posEnd ≤ ws1.length) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    decodeClauseAt ws1 pos = decodeClauseAt ws2 pos := by
  have hlen : ws1.getD pos 0#32 = ws2.getD pos 0#32 := heq pos (Nat.le_refl _) hp
  unfold decodeClauseAt; rw [← hlen]; congr 1
  apply List.ext_getElem
  · simp only [slice32, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  · intro j hj1 hj2
    have hjLt : j < (ws1.getD pos 0#32).toNat := by
      simp only [slice32, List.length_take, List.length_drop] at hj1; omega
    rw [slice32_getElem ws1 (pos + 1) _ j hj1, slice32_getElem ws2 (pos + 1) _ j hj2,
      getElem_eq_getD_u32 ws1 (pos + 1 + j) (by omega),
      getElem_eq_getD_u32 ws2 (pos + 1 + j) (by omega)]
    exact heq (pos + 1 + j) (by omega) (by omega)

public theorem scanClausesRel_congr_ge {ws1 ws2 : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws1 twoNv pos posEnd offs cls) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    ScanClausesRel ws2 twoNv pos posEnd offs cls := by
  induction h with
  | nil p => exact .nil p
  | @cons p pEnd os cs hp hlen hp32 hlits hrest ih =>
    have hb_rest := scanClausesRel_bounds hlen hrest
    have hgetEq : ws2.getD p 0#32 = ws1.getD p 0#32 := (heq p (Nat.le_refl _) (by omega)).symm
    have hdecEq := (decodeClauseAt_congr_ge (by omega) (by omega) hb_rest.2.1 hle2 heq).symm
    rw [← hdecEq]
    exact .cons (by omega) (by rw [hgetEq]; omega) hp32 (by rw [hdecEq]; exact hlits)
      (by rw [hgetEq]; exact ih hle2 fun k hk1 hk2 => heq k (by omega) hk2)

public theorem cnf1Decoded_of_copy {cs outWs : List (BitVec 32)} {nv0 : Nat}
    {F0 : List (List Nat)} (hdec : Cnf1Decoded cs nv0 F0)
    (houtL : outWs.length = 16384) (hcsL : cs.length ≤ 16384)
    (htk : outWs.take (cs.getD 3 0#32).toNat = cs.take (cs.getD 3 0#32).toNat) :
    Cnf1Decoded outWs nv0 F0 := by
  rcases hdec with ⟨hcs4, hmagic, hnv, hnv28, htot4, htotLe, offs, hoffsL, hscan⟩
  have hget : ∀ i < 4, outWs.getD i 0#32 = cs.getD i 0#32 := fun i hi => by
    have h1 := congrArg (·[i]?) htk
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at h1
    simp only [List.getD_eq_getElem?_getD, h1]
  exact ⟨by omega, by rw [hget 0 (by decide)]; exact hmagic, by rw [hget 1 (by decide)]; exact hnv,
    hnv28, by rw [hget 3 (by decide)]; exact htot4, by rw [hget 3 (by decide)]; omega,
    offs, by rw [hget 2 (by decide)]; exact hoffsL, by rw [hget 3 (by decide), htk]; exact hscan⟩

public theorem cnf1_hdr_bvs {cs offsWs : List (BitVec 32)} {nv0 : Nat} {F0 : List (List Nat)}
    (hoffsL : offsWs.length = 16384) (hdec : Cnf1Decoded cs nv0 F0)
    (hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
      (offsWs.take (cs.getD 2 0#32).toNat) F0) :
    4 ≤ cs.length ∧ (cs.getD 1 0#32).toNat = nv0 ∧
    4 ≤ (cs.getD 3 0#32).toNat ∧ (cs.getD 3 0#32).toNat ≤ cs.length ∧
    (cs.getD 2 0#32).toNat ≤ 16384 ∧
    (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat ∧
    (BitVec.setWidth 64 (cs[4 / 4]'(by have := hdec.1; omega))).toNat = nv0 ∧
    (BitVec.setWidth 64 (cs[8 / 4]'(by have := hdec.1; omega))).toNat =
      (cs.getD 2 0#32).toNat ∧
    (BitVec.setWidth 64 (cs[12 / 4]'(by have := hdec.1; omega))).toNat =
      (cs.getD 3 0#32).toNat := by
  have hcs4 := hdec.1
  have hb1 := (scanClausesRel_bounds hcs4 hscan).2.2.1
  obtain ⟨offsD, hoffsDL, hscanD⟩ := hdec.2.2.2.2.2.2
  have hb2 := (scanClausesRel_bounds
    (by rw [List.length_take]; have := hdec.2.2.2.2.1; omega) hscanD).2.2.1
  have htkL : (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat := by omega
  have hnCls16 : (cs.getD 2 0#32).toNat ≤ 16384 := by
    have h1 := htkL; rw [List.length_take, hoffsL] at h1; omega
  refine ⟨hcs4, hdec.2.2.1.symm, hdec.2.2.2.2.1, hdec.2.2.2.2.2.1, hnCls16, htkL, ?_, ?_, ?_⟩
  · rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs _ (by omega)]; exact hdec.2.2.1.symm
  · rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs _ (by omega)]
  · rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs _ (by omega)]

/-! ## 3. Shared Leaf C0 WP Proofs (`copy_u32`, `zero_u32`, `scan_clauses`) -/

public theorem wasm_cnf_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, wasmCnfCopySpec xs m Q X → Func.wp Γ wasm_cnf_copy_u32_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnd, hns, hfd, hfs, hQ⟩
  unfold Func.wp wasm_cnf_copy_u32_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ds' : List (BitVec 32),
          ds'.length = ds.length ∧ i.toNat ≤ n.toNat ∧
          ds'.take i.toNat = ss.take i.toNat ∧ ds'.drop n.toNat = ds.drop n.toNat ∧
          (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨ds, rfl, Nat.zero_le _, rfl, rfl, hm⟩
      · rcases hi with ⟨ds', hdl, hle, htk, hdr, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hlt mm pk hpkeq hpk hmem
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              simp only [idx32_bv _ (by omega : i.toNat < 2 ^ 60)] at hpkeq
              refine ⟨pk, by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hi1, hpkeq, take_set_self_snoc _ _ _ (by omega), htk,
                  List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
              · rw [hpkeq, drop_set_of_lt _ _ _ _ (by omega), hdr]
          · tactic => exact hQ ds' ml hdl ((show i.toNat = n.toNat by omega) ▸ htk) hdr hml

public theorem wasm_cnf_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, wasmCnfZeroSpec xs m Q X → Func.wp Γ wasm_cnf_zero_u32_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn, hf, hQ⟩
  unfold Func.wp wasm_cnf_zero_u32_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ as' : List (BitVec 32),
          as'.length = as0.length ∧ i.toNat ≤ n.toNat ∧
          (∀ k < i.toNat, as'.getD k 0#32 = 0#32) ∧ (array (t := i32) arr as' ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨as0, rfl, Nat.zero_le _, fun _ hk => by simp at hk, hm⟩
      · rcases hi with ⟨as', hal, hle, hzero, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hlt pk hpkeq hpk hmem
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              simp only [idx32_bv _ (by omega : i.toNat < 2 ^ 60)] at hpkeq
              refine ⟨pk, by omega, by omega, fun k hk => ?_, by framecalc⟩
              rw [hi1] at hk; rw [hpkeq]
              by_cases hki : k = i.toNat
              · subst hki; exact getD_set_self _ _ _ _ (by omega)
              · rw [getD_set_ne _ _ _ (Ne.symm hki)]; exact hzero k (by omega)
          · tactic => exact hQ as' ml hal ((show i.toNat = n.toNat by omega) ▸ hzero) hml

public theorem wasm_cnf_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, wasmCnfScanClausesSpec xs m Q X →
      Func.wp Γ wasm_cnf_scan_clauses_body xs m Q X := by
  rintro ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q X ⟨cs, os, R, hm, hcwords, hcap, hcsLt, hosLt, hQ⟩
  let fail0 : ∀ os' m', os'.length = os.length →
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) m' → Q (0#64, ()) m' :=
    fun os' m' hol hm' => hQ 0#64 os' m' hol (Or.inl rfl) hm' (fun h => absurd h (by decide))
  unfold Func.wp wasm_cnf_scan_clauses_body
  sym =>
    fsteps_nogrp
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · ftactic =>
        rename_i hb0 hb1 hb2 hb3 hb4 hb5
        have hb6 := hc
        change ¬ cnfWords.toNat < 4 at hb0
        have hcs4 : 4 ≤ cs.length := by omega
        have hget0 := getElem_eq_getD_u32 cs 0 (by omega)
        have hget1 := getElem_eq_getD_u32 cs 1 (by omega)
        have hget2 := getElem_eq_getD_u32 cs 2 (by omega)
        have hget3 := getElem_eq_getD_u32 cs 3 (by omega)
        change ¬ 8192 < cs[1].toNat % 2 ^ 64 at hb2; rw [bv32_toNat_mod64, hget1] at hb2
        change ¬ cap.toNat < cs[2].toNat % 2 ^ 64 at hb3; rw [bv32_toNat_mod64, hget2] at hb3
        change ¬ cs[3].toNat % 2 ^ 64 < 4 at hb4; rw [bv32_toNat_mod64, hget3] at hb4
        change ¬ cnfWords.toNat < cs[3].toNat % 2 ^ 64 at hb5; rw [bv32_toNat_mod64, hget3] at hb5
        change ¬ cap.toNat < cs[3].toNat % 2 ^ 64 at hb6; rw [bv32_toNat_mod64, hget3] at hb6
        let nvNat := (cs.getD 1 0#32).toNat
        let nclsNat := (cs.getD 2 0#32).toNat
        let totNat := (cs.getD 3 0#32).toNat
        refine wp_loop_inv (ts := [i64, i64])
          (fun (pos, ci, ()) ml => ∃ (os' : List (BitVec 32)) (cls : List (List Nat)),
            os'.length = os.length ∧ ci.toNat ≤ nclsNat ∧ 4 ≤ pos.toNat ∧ pos.toNat ≤ totNat ∧
            ScanClausesRel cs (2 * nvNat) 4 pos.toNat (os'.take ci.toNat) cls ∧
            (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) ml)
          (fun (_, ci, ()) _ => nclsNat - ci.toNat)
          (fun J hJ => ?_) (fun J (pos, ci, ()) ml hi _ => ?_)
        · sym => fsteps; tactic =>
            exact ⟨os, [], rfl, Nat.zero_le _, by decide, by dsimp [totNat]; omega, .nil 4, hm⟩
        · rcases hi with ⟨os', cls, hol, hciLe, hpos4, hposTot, hscan, hml⟩
          sym =>
            fsteps_nogrp
            · tactic => exact fail0 os' ml hol hml
            · tactic => exact fail0 os' ml hol hml
            · ftactic =>
                rename_i hciCond hposCond
                have hfitCond := hc
                change ci.toNat < cs[2].toNat % 2 ^ 64 at hciCond
                rw [bv32_toNat_mod64, hget2] at hciCond
                change ¬ cs[3].toNat % 2 ^ 64 ≤ pos.toNat at hposCond
                rw [bv32_toNat_mod64, hget3] at hposCond
                have hposIdx := idx32_bv pos (by omega)
                have hposIdxN := idx32_nat pos.toNat (by omega)
                rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                  bv32_toNat_mod64] at hfitCond
                change ¬ (2 ^ 64 - (pos.toNat + 1) % 2 ^ 64 + cs[3].toNat) % 2 ^ 64 <
                  (cs.getD pos.toNat 0#32).toNat at hfitCond
                rw [hget3, Nat.mod_eq_of_lt (by omega : pos.toNat + 1 < 2 ^ 64)] at hfitCond
                have hfitTot : pos.toNat + 1 + (cs.getD pos.toNat 0#32).toNat ≤ totNat := by
                  dsimp only [totNat] at *; omega
                let clLen := (cs.getD pos.toNat 0#32).toNat
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) mlJ => mlJ = ml ∧ j.toNat ≤ clLen ∧
                    ∀ l ∈ (slice32 cs (pos.toNat + 1) j.toNat).map BitVec.toNat, l < 2 * nvNat)
                  (fun (j, ()) _ => clLen - j.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 (j, ()) mlJ hj _ => ?_)
                · sym => fsteps; tactic =>
                    exact ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩
                · rcases hj with ⟨rfl, hjLe, hjBnd⟩
                  have hposBnd' : pos.toNat + 1 + cs[(pos * 4#64).toNat / 4].toNat ≤ cs.length := by
                    rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdx]; omega
                  sym =>
                    fsteps
                    · tactic => exact fail0 os' mlJ hol hml
                    · tactic =>
                        have hjCond : j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64] at hjCond
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        dsimp only [clLen]; omega
                    · tactic =>
                        have hjCond : j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        have hlitCond := hc
                        rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64] at hjCond
                        change ¬ cs[1].toNat % 2 ^ 64 * 2 % 2 ^ 64 ≤ _ at hlitCond
                        rw [bv32_toNat_mod64, hget1,
                          getElem_eq_idx cs (by omega) (by omega)
                            (by omega : (pos.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                              2 ^ 64 / 4 = pos.toNat + 1 + j.toNat),
                          bv32_toNat_mod64, Nat.mod_eq_of_lt (by omega)] at hlitCond
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        refine ⟨rfl, by omega, fun l hl => ?_⟩
                        rw [hj1, slice32_snoc_mem_iff cs (pos.toNat + 1) j.toNat (by omega)] at hl
                        rcases hl with hl | rfl
                        · exact hjBnd l hl
                        · dsimp only [nvNat]; omega
                    · tactic => have : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
                                omega
                    · tactic =>
                        rename_i mStore pkO hpkeqO hlenO hmemO
                        have hjNot : ¬ j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64] at hjNot
                        have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe ⊢; omega
                        simp only [idx32_bv ci (by omega)] at hpkeqO
                        have hci1 : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
                        have hposNext :
                            (pos + 1 + BitVec.setWidth 64 cs[(pos * 4#64).toNat / 4]).toNat =
                              pos.toNat + 1 + clLen := by
                          have hp1 : (pos + 1).toNat = pos.toNat + 1 := by bv_omega
                          rw [BitVec.toNat_add, hp1, bv_setWidth64_toNat,
                            getElem_idx_eq_getD cs (by omega) (by omega) hposIdx,
                            Nat.mod_eq_of_lt (by omega)]
                        have htrunc : BitVec.setWidth 32 pos = BitVec.ofNat 32 pos.toNat :=
                          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
                        refine ⟨pkO, cls ++ [decodeClauseAt cs pos.toNat], by omega, by omega,
                          by omega, by omega, ?_, by framecalc⟩
                        rw [hci1, hposNext, hpkeqO, take_set_self_snoc _ _ _ (by omega), htrunc]
                        exact scanClausesRel_append hscan (.cons (by omega) (by omega) (by omega)
                          (by unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq])
                          (.nil _))
            · tactic => exact fail0 os' ml hol hml
            · tactic =>
                rename_i hciNot
                have hposEnd := congrArg BitVec.toNat hc
                change ¬ ci.toNat < cs[2].toNat % 2 ^ 64 at hciNot
                rw [bv32_toNat_mod64, hget2] at hciNot
                rw [bv_setWidth64_toNat, hget3] at hposEnd
                have hciEq : ci.toNat = (cs.getD 2 0#32).toNat := by dsimp [nclsNat] at hciLe; omega
                exact hQ 1#64 os' ml hol (Or.inr rfl) hml fun _ =>
                  ⟨hcs4, hget0 ▸ hb1, by omega, by omega, by omega, by omega, by omega, cls, by
                    rwa [← hciEq, ← hposEnd]⟩

/-! ## 4. Byte/Word Alignment, 7-Slice Workspace & Wasm Arena Spatial Carving -/

public theorem array32_eq_bytes (p : BitVec 64) (ws : List (BitVec 32))
    (h : 4 * ws.length ≤ 2 ^ 64) : array (t := i32) p ws = bytes p (bytesOf (t := i32) ws) := by
  funext m; apply propext
  exact ⟨fun hm => (array_eq_bytesOf (t := i32) p ws h hm).symm,
    fun hm => by rw [← hm]; exact array_bytes (t := i32) p ws h⟩

public theorem toNat_mod4_of_and3 (n : BitVec 64) (h : n &&& 3#64 = 0#64) : n.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1

public theorem toNat_shr2 (n : BitVec 64) : (n >>> (2 : BitVec 64)).toNat = n.toNat / 4 := by
  change (n >>> (2 : BitVec 64).toNat).toNat = n.toNat / 4
  rw [BitVec.toNat_ushiftRight, show (2 : BitVec 64).toNat = 2 from rfl, Nat.shiftRight_eq_div_pow]

public theorem toNat_mod4_of_and3_u32 (w : BitVec 32) (h : w &&& 3#32 = 0#32) :
    w.toNat % 4 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1

public theorem toNat_shr2_u32 (w : BitVec 32) : (w >>> (2 : BitVec 32)).toNat = w.toNat / 4 := by
  change (w >>> (2 : BitVec 32).toNat).toNat = w.toNat / 4
  rw [BitVec.toNat_ushiftRight, show (2 : BitVec 32).toNat = 2 from rfl, Nat.shiftRight_eq_div_pow]

private theorem region_split_at {a b : BitVec 64} {n m1 m2 : Nat}
    (hn : n = m1 + m2) (hb : a + BitVec.ofNat 64 m1 = b) (hfit : m1 + m2 ≤ 2 ^ 64) :
    region a n = (region a m1 ⋆ region b m2) := by subst hn hb; exact region_split hfit

private theorem region_merge_eq_at {a : BitVec 64} {n m1 m2 : Nat}
    (hn : n = m1 + m2) (hfit : m1 + m2 ≤ 2 ^ 64) :
    (region a m1 ⋆ region (a + BitVec.ofNat 64 m1) m2) = region a n := by
  subst hn; exact (region_split hfit).symm

private theorem array16384_to_region {a : BitVec 64} {ws : List (BitVec 32)}
    (hl : ws.length = 16384) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) a ws ⋆ R) m) : (region a 65536 ⋆ R) m :=
  sep_mono (fun _ ha => by
    simpa [Ty.bytes, Ty.size, i32, hl] using array_to_region (t := i32) (by rw [hl]; decide) ha) hm

public theorem carve_wasm_cnf_work {work : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region work n ⋆ R) m) :
    ∃ s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32),
      WasmCnfSliceLens s0 s1 s2 s3 s4 s5 s6 ∧
      (WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 ⋆
        region (work + 458752#64) (n - 458752) ⋆ R) m := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hmem⟩ :=
    region_carve_array32_7 (cnt := 16384) (by omega) hfit hm
  exact ⟨s0, s1, s2, s3, s4, s5, s6, ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6⟩,
    by unfold WasmCnfWorkSlices; framecalc using hmem⟩

public theorem collapse_wasm_cnf_work_tail {work : BitVec 64} {n : Nat}
    {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : WasmCnfSliceLens s0 s1 s2 s3 s4 s5 s6) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (array (t := i32) work s0 ⋆ region (work + 65536#64) (n - 65536) ⋆ R) m := by
  rcases hlens with ⟨_, hl1, hl2, hl3, hl4, hl5, hl6⟩
  have hm' : (array (t := i32) (work + BitVec.ofNat 64 (4 * 16384)) s1 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (2 * (4 * 16384))) s2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (3 * (4 * 16384))) s3 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (4 * (4 * 16384))) s4 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (5 * (4 * 16384))) s5 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (6 * (4 * 16384))) s6 ⋆
      region (work + BitVec.ofNat 64 (7 * (4 * 16384))) (n - 458752) ⋆
      (array (t := i32) work s0 ⋆ R)) m := by
    change (array (t := i32) (work + 65536#64) s1 ⋆ array (t := i32) (work + 131072#64) s2 ⋆
      array (t := i32) (work + 196608#64) s3 ⋆ array (t := i32) (work + 262144#64) s4 ⋆
      array (t := i32) (work + 327680#64) s5 ⋆ array (t := i32) (work + 393216#64) s6 ⋆
      region (work + 458752#64) (n - 458752) ⋆ (array (t := i32) work s0 ⋆ R)) m
    framecalc using hm
  have hcol := region_collapse_array32_6_tail (p := work) (cnt := 16384) (tailRem := n - 458752)
    hl1 hl2 hl3 hl4 hl5 hl6 (by omega) hm'
  rw [show 6 * (4 * 16384) + (n - 458752) = n - 65536 by omega,
    show BitVec.ofNat 64 (4 * 16384) = 65536#64 from rfl] at hcol
  framecalc using hcol

public theorem collapse_wasm_cnf_work_all {work : BitVec 64} {n : Nat}
    {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : WasmCnfSliceLens s0 s1 s2 s3 s4 s5 s6) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) : (region work n ⋆ R) m := by
  rcases hlens with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6⟩
  unfold WasmCnfWorkSlices at hm
  have hfull := region_collapse_array32_7 (p := work) (cnt := 16384) (tailRem := n - 458752)
    hl0 hl1 hl2 hl3 hl4 hl5 hl6 (by omega) hm
  rwa [show 7 * (4 * 16384) + (n - 458752) = n by omega] at hfull

public theorem collapse_wasm_cnf_out_and_tail {outWork inCnf in2 : BitVec 64} {n : Nat}
    {outF : List (BitVec 32)} {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64) (houtL : outF.length = 16384)
    (hm : (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m) :
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n ⋆ R) m := by
  have h1 := array16384_to_region (m := m) houtL
    (R := region (outWork + 65536#64) (n - 65536) ⋆ bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R)
    (by framecalc using hm)
  have h2 : ((region outWork 65536 ⋆ region (outWork + BitVec.ofNat 64 65536) (n - 65536)) ⋆
      (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R)) m := by
    change ((region outWork 65536 ⋆ region (outWork + 65536#64) (n - 65536)) ⋆ _) m
    framecalc using h1
  rw [region_merge_eq_at (n := n) (by omega) (by omega)] at h2
  framecalc using h2

private def WasmVmCells (vm v0 v1 v2 : BitVec 64) : Mem 64 → Prop :=
  cell64 vm v0 ⋆ cell64 (vm + 8#64) v1 ⋆ cell64 (vm + 16#64) v2

private def WasmArenaPad (work wcap : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  region (work + 458776#64) 65512 ⋆ region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat)

fc_unfold WasmVmCells
fc_unfold WasmArenaPad

private theorem carve_wasm_arena {work wcap : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) (hwcapLo : 524288 ≤ wcap.toNat)
    (hwcapHi : wcap.toNat ≤ n - 524288) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (work + 458752#64) (n - 458752) ⋆ R) m) :
    ∃ v0 v1 v2 : BitVec 64,
      (WasmVmCells (work + 458752#64) v0 v1 v2 ⋆ region (work + 524288#64) wcap.toNat ⋆
        WasmArenaPad work wcap n ⋆ R) m := by
  rw [region_split_at (a := work + 458752#64) (m1 := 24) (m2 := n - 458776)
      (b := work + 458776#64) (by omega) (by rw [BitVec.add_assoc]; congr 1) (by omega),
    region_split_at (a := work + 458776#64) (m1 := 65512) (m2 := n - 524288)
      (b := work + 524288#64) (by omega) (by rw [BitVec.add_assoc]; congr 1) (by omega),
    region_split_at (a := work + 524288#64) (m1 := wcap.toNat) (m2 := n - 524288 - wcap.toNat)
      (b := (work + 524288#64) + wcap) (by omega)
      (by congr 1; exact BitVec.eq_of_toNat_eq
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt])) (by omega)] at hm
  have hm24 : (region (work + 458752#64) (8 * 3) ⋆
      (region (work + 524288#64) wcap.toNat ⋆ WasmArenaPad work wcap n ⋆ R)) m := by
    change (region (work + 458752#64) 24 ⋆ _) m; dsimp only [WasmArenaPad]; framecalc using hm
  have hmArr := sep_mono (fun _ hr => region_to_array64 3 (by decide) hr) hm24
  rw [sep_ex_l] at hmArr; obtain ⟨vs, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr; obtain ⟨hvlen, hmArr⟩ := hmArr
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hvlen
  simp only [array64_cons, array64_nil, sep_emp] at hmArr
  rw [show (work + 458752#64) + (8 : BitVec 64) + (8 : BitVec 64) = (work + 458752#64) + 16#64 by
    rw [BitVec.add_assoc]; rfl, show ((8 : BitVec 64) : BitVec 64) = 8#64 from rfl] at hmArr
  exact ⟨v0, v1, v2, by dsimp only [WasmVmCells]; framecalc using hmArr⟩

private theorem uncarve_wasm_arena {work wcap v0 v1 v2 : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) (_hwcapLo : 524288 ≤ wcap.toNat)
    (hwcapHi : wcap.toNat ≤ n - 524288) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WasmVmCells (work + 458752#64) v0 v1 v2 ⋆ region (work + 524288#64) wcap.toNat ⋆
      WasmArenaPad work wcap n ⋆ R) m) : (region (work + 458752#64) (n - 458752) ⋆ R) m := by
  have h24 : (array64 (work + 458752#64) [v0, v1, v2] ⋆
      (region (work + 524288#64) wcap.toNat ⋆ WasmArenaPad work wcap n ⋆ R)) m := by
    simp only [array64_cons, array64_nil, sep_emp]
    rw [show (work + 458752#64) + (8 : BitVec 64) + (8 : BitVec 64) = (work + 458752#64) + 16#64 by
      rw [BitVec.add_assoc]; rfl, show ((8 : BitVec 64) : BitVec 64) = 8#64 from rfl]
    dsimp only [WasmVmCells] at hm; framecalc using hm
  have hr24 := sep_mono (fun _ ha => array64_to_region (by simp) ha) h24
  change (region (work + 458752#64) 24 ⋆ _) m at hr24
  dsimp only [WasmArenaPad] at hr24
  have hwcapBv : wcap = BitVec.ofNat 64 wcap.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt])
  have hm3 : ((region (work + 524288#64) wcap.toNat ⋆
      region ((work + 524288#64) + BitVec.ofNat 64 wcap.toNat) (n - 524288 - wcap.toNat)) ⋆
      (region (work + 458752#64) 24 ⋆ region (work + 458776#64) 65512 ⋆ R)) m := by
    rw [← hwcapBv]; framecalc using hr24
  rw [region_merge_eq_at (n := n - 524288) (by omega) (by omega)] at hm3
  have hm2 : ((region (work + 458776#64) 65512 ⋆
      region ((work + 458776#64) + BitVec.ofNat 64 65512) (n - 524288)) ⋆
      (region (work + 458752#64) 24 ⋆ R)) m := by
    rw [show (work + 458776#64) + BitVec.ofNat 64 65512 = work + 524288#64 by
      rw [BitVec.add_assoc]; congr 1]
    framecalc using hm3
  rw [region_merge_eq_at (n := n - 458776) (by omega) (by omega)] at hm2
  have hm1 : ((region (work + 458752#64) 24 ⋆
      region ((work + 458752#64) + BitVec.ofNat 64 24) (n - 458776)) ⋆ R) m := by
    rw [show (work + 458752#64) + BitVec.ofNat 64 24 = work + 458776#64 by
      rw [BitVec.add_assoc]; rfl]
    framecalc using hm2
  rwa [region_merge_eq_at (n := n - 458752) (by omega) (by omega)] at hm1

private theorem carve_wasm_win {mb : BitVec 64} {wcapNat : Nat}
    (hwLo : 524288 ≤ wcapNat) (hwHi : wcapNat ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region mb wcapNat ⋆ R) m) :
    ∃ wIn0 : List (BitVec 32), wIn0.length = 16384 ∧
      (array (t := i32) (mb + 16384#64) wIn0 ⋆ region mb 16384 ⋆
        region (mb + 81920#64) (wcapNat - 81920) ⋆ R) m := by
  rw [region_split_at (a := mb) (m1 := 16384) (m2 := 65536 + (wcapNat - 81920))
      (b := mb + 16384#64) (by omega) rfl (by omega),
    region_split_at (a := mb + 16384#64) (m1 := 65536) (m2 := wcapNat - 81920)
      (b := mb + 81920#64) (by omega) (by rw [BitVec.add_assoc]; congr 1) (by omega)] at hm
  have hm64 : (region (mb + 16384#64) (4 * 16384) ⋆
      (region mb 16384 ⋆ region (mb + 81920#64) (wcapNat - 81920) ⋆ R)) m := by
    change (region (mb + 16384#64) 65536 ⋆ _) m; framecalc using hm
  have hmArr := sep_mono
    (fun _ hr => region_to_array_bits (b := 4) (mb + 16384#64) 16384 (by decide) hr) hm64
  rw [sep_ex_l] at hmArr; obtain ⟨wIn0, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr; obtain ⟨hwL, hmArr⟩ := hmArr
  exact ⟨wIn0, hwL, by framecalc using hmArr⟩

private theorem uncarve_wasm_win {mb : BitVec 64} {wcapNat : Nat} {wIn1 : List (BitVec 32)}
    (hwLo : 524288 ≤ wcapNat) (hwHi : wcapNat ≤ 2 ^ 64) (hwL : wIn1.length = 16384)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) (mb + 16384#64) wIn1 ⋆ region mb 16384 ⋆
      region (mb + 81920#64) (wcapNat - 81920) ⋆ R) m) : (region mb wcapNat ⋆ R) m := by
  have h1 := array16384_to_region (m := m) hwL
    (R := region mb 16384 ⋆ region (mb + 81920#64) (wcapNat - 81920) ⋆ R) (by framecalc using hm)
  have h2 : ((region (mb + 16384#64) 65536 ⋆
      region ((mb + 16384#64) + BitVec.ofNat 64 65536) (wcapNat - 81920)) ⋆
      (region mb 16384 ⋆ R)) m := by
    rw [show (mb + 16384#64) + BitVec.ofNat 64 65536 = mb + 81920#64 by
      rw [BitVec.add_assoc]; congr 1]
    framecalc using h1
  rw [region_merge_eq_at (n := wcapNat - 16384) (by omega) (by omega)] at h2
  have h3 : ((region mb 16384 ⋆ region (mb + BitVec.ofNat 64 16384) (wcapNat - 16384)) ⋆ R) m := by
    framecalc using h2
  rwa [region_merge_eq_at (n := wcapNat) (by omega) (by omega)] at h3

private theorem carve_wasm_cert {mb : BitVec 64} {wcapNat cwordsNat : Nat}
    (hcwFit : 81920 + 4 * cwordsNat ≤ wcapNat) (hwHi : wcapNat ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region mb wcapNat ⋆ R) m) :
    ∃ certWs : List (BitVec 32), certWs.length = cwordsNat ∧
      (array (t := i32) (mb + 81920#64) certWs ⋆ region mb 81920 ⋆
        region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcapNat - 81920 - 4 * cwordsNat) ⋆ R) m := by
  rw [region_split_at (a := mb) (m1 := 81920)
        (m2 := 4 * cwordsNat + (wcapNat - 81920 - 4 * cwordsNat))
        (b := mb + 81920#64) (by omega) rfl (by omega),
    region_split_at (a := mb + 81920#64) (m1 := 4 * cwordsNat)
      (m2 := wcapNat - 81920 - 4 * cwordsNat)
      (b := (mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat)) (by omega) rfl (by omega)] at hm
  have hmPre : (region (mb + 81920#64) (4 * cwordsNat) ⋆
      (region mb 81920 ⋆ region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
        (wcapNat - 81920 - 4 * cwordsNat) ⋆ R)) m := by framecalc using hm
  have hmArr := sep_mono
    (fun _ hr => region_to_array_bits (b := 4) (mb + 81920#64) cwordsNat (by omega) hr) hmPre
  rw [sep_ex_l] at hmArr; obtain ⟨certWs, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr; obtain ⟨hcL, hmArr⟩ := hmArr
  exact ⟨certWs, hcL, by framecalc using hmArr⟩

private theorem uncarve_cert_and_work_tail
    {outWork inCnf in2 wcap memLen' : BitVec 64} {n cwordsNat : Nat}
    {inWs certWs outF offs1 s2 s3 s4 s5 s6 : List (BitVec 32)}
    {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64)
    (hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    (hcwFit : 81920 + 4 * cwordsNat ≤ wcap.toNat) (hcertWsL : certWs.length = cwordsNat)
    (hinWsFit : 4 * inWs.length ≤ 2 ^ 64) (hinBytes : bytesOf (t := i32) inWs = bs1)
    (hlensF : WasmCnfSliceLens outF offs1 s2 s3 s4 s5 s6)
    (hm5 : (array (t := i32) inCnf inWs ⋆
      array (t := i32) ((outWork + 524288#64) + 81920#64) certWs ⋆
      WasmCnfWorkSlices outWork outF offs1 s2 s3 s4 s5 s6 ⋆
      (region (outWork + 524288#64) 81920 ⋆
        region (((outWork + 524288#64) + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
        WasmVmCells (outWork + 458752#64) (outWork + 524288#64) memLen' wcap ⋆
        WasmArenaPad outWork wcap n ⋆ bytes in2 bs2 ⋆ R)) m5) :
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m5 := by
  let mb := outWork + 524288#64
  let R_c : Mem 64 → Prop :=
    WasmVmCells (outWork + 458752#64) mb memLen' wcap ⋆ WasmArenaPad outWork wcap n ⋆
      WasmCnfWorkSlices outWork outF offs1 s2 s3 s4 s5 s6 ⋆
      array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R
  let R_tl := region ((mb + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
    (wcap.toNat - 81920 - 4 * cwordsNat)
  have hm5' : (array (t := i32) (mb + 81920#64) certWs ⋆ (region mb 81920 ⋆ R_tl ⋆ R_c)) m5 := by
    dsimp only [R_c, R_tl, mb]; framecalc using hm5
  have hmCertReg :
      (region (mb + 81920#64) (4 * cwordsNat) ⋆ (region mb 81920 ⋆ R_tl ⋆ R_c)) m5 :=
    sep_mono (fun _ ha => by
      have := wcap.isLt
      simpa [Ty.bytes, Ty.size, i32, hcertWsL] using
        array_to_region (t := i32) (by change 4 * certWs.length ≤ 2 ^ 64; omega) ha) hm5'
  have hcMerge1 :
      ((region (mb + 81920#64) (4 * cwordsNat) ⋆ R_tl) ⋆ (region mb 81920 ⋆ R_c)) m5 := by
    dsimp only [R_tl] at hmCertReg ⊢; framecalc using hmCertReg
  dsimp only [R_tl] at hcMerge1
  rw [region_merge_eq_at (n := wcap.toNat - 81920) (by omega) (by omega)] at hcMerge1
  have hcMerge2 :
      ((region mb 81920 ⋆ region (mb + BitVec.ofNat 64 81920) (wcap.toNat - 81920)) ⋆ R_c) m5 := by
    framecalc using hcMerge1
  rw [region_merge_eq_at (n := wcap.toNat) (by omega) (by omega)] at hcMerge2
  dsimp only [R_c, mb] at hcMerge2
  have hmUncarve5 := uncarve_wasm_arena (work := outWork) (wcap := wcap)
    (v0 := outWork + 524288#64) (v1 := memLen') (v2 := wcap) (n := n) (m := m5) hn hfitW
    hwcapLo hwcapHi (by framecalc using hcMerge2)
  have hmTail5 := collapse_wasm_cnf_work_tail (work := outWork) (n := n) (m := m5) hn hfitW hlensF
    (by framecalc using hmUncarve5)
  rw [array32_eq_bytes inCnf inWs hinWsFit, hinBytes] at hmTail5
  framecalc using hmTail5

/-! ## 5. Shared Wasm-Host Bytes Driver WP & Tail-Call Transport -/

/-- Relational match from loop-free `wasm_cnf_bytes_driver` onto a concrete host driver `e₂`. -/
public inductive WasmCnfDriverRel (scanSym copySym wasmSym : Sym)
    (TailAt : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64] → Prop) :
    ∀ {rs : List Ty}, Expr Val Cont rs → Expr Val Cont rs → Prop
  | ret {rs : List Ty} (a : Tup (Arg Val) rs) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt (.ret a) (.ret a)
  | let_ {bs rs : List Ty} (op : Op Val bs) {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hk : ∀ v, WasmCnfDriverRel scanSym copySym wasmSym TailAt (k₁ v) (k₂ v)) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt (.let_ op k₁) (.let_ op k₂)
  | load {t : Ty} {rs : List Ty} (a : Arg Val i64) {k₁ k₂ : Val t → Expr Val Cont rs}
      (hk : ∀ v, WasmCnfDriverRel scanSym copySym wasmSym TailAt (k₁ v) (k₂ v)) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt (.load t a k₁) (.load t a k₂)
  | store {t : Ty} {rs : List Ty} (v : Arg Val t) (a : Arg Val i64)
      {k₁ k₂ : Expr Val Cont rs} (hk : WasmCnfDriverRel scanSym copySym wasmSym TailAt k₁ k₂) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt (.store v a k₁) (.store v a k₂)
  | jnz {rs : List Ty} (c : Arg Val .bool) {t₁ t₂ e₁ e₂ : Expr Val Cont rs}
      (ht : WasmCnfDriverRel scanSym copySym wasmSym TailAt t₁ t₂)
      (he : WasmCnfDriverRel scanSym copySym wasmSym TailAt e₁ e₂) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt (.jnz c t₁ e₁) (.jnz c t₂ e₂)
  | call_map {as bs rs : List Ty} (f g : Sym) (args : Tup (Arg Val) as)
      {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hfg : (f = "wasm_cnf_scan_clauses" ∧ g = scanSym) ∨
             (f = "wasm_cnf_copy_u32" ∧ g = copySym) ∨ (f = "wasm_cnf_guest" ∧ g = wasmSym))
      (hk : ∀ v, WasmCnfDriverRel scanSym copySym wasmSym TailAt (k₁ v) (k₂ v)) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt (.call f args k₁) (.call g args k₂)
  | call_tail (args : Tup (Arg Val) [i64, i64, i64, i64]) (e₂ : Expr Val Cont [i64])
      (htail : TailAt (vals args) e₂) :
      WasmCnfDriverRel scanSym copySym wasmSym TailAt
        (.call (bs := [i64]) "wasm_cnf_tail" args (fun r => .ret (Arg.var r.fst, ()))) e₂

private def mkDriverEnv (Γ : Env) (scanSym copySym wasmSym : Sym)
    (TailAt : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64] → Prop) : Env :=
  fun f as rs xs m Q X =>
    if f == "wasm_cnf_scan_clauses" then Γ scanSym as rs xs m Q X
    else if f == "wasm_cnf_copy_u32" then Γ copySym as rs xs m Q X
    else if f == "wasm_cnf_guest" then Γ wasmSym as rs xs m Q X
    else if h : f = "wasm_cnf_tail" ∧ as = [i64, i64, i64, i64] ∧ rs = [i64] then
      ∀ e₂, TailAt (h.2.1 ▸ xs) e₂ → wp Γ (h.2.2 ▸ Q) X e₂ m
    else False

private theorem wp_wasmCnfDriverRel {Γ : Env} {scanSym copySym wasmSym : Sym}
    {TailAt : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64] → Prop} {X : XPost}
    {rs : List Ty} {e₁ e₂ : Expr Val Cont rs}
    (hrel : WasmCnfDriverRel scanSym copySym wasmSym TailAt e₁ e₂) :
    ∀ {Q : Post rs} {m : Mem 64},
      wp (mkDriverEnv Γ scanSym copySym wasmSym TailAt) Q X e₁ m → wp Γ Q X e₂ m := by
  induction hrel with
  | ret _ => intro _ _ h; exact h
  | let_ _ _ ih => intro _ _ h; exact Op.wp_mono (fun r hr => ih r hr) h
  | load _ _ ih => rintro _ _ ⟨v, hv, cont⟩; exact ⟨v, hv, ih v cont⟩
  | store _ _ _ ih => rintro _ _ ⟨hs, cont⟩; exact ⟨hs, ih cont⟩
  | jnz _ _ _ iht ihe => rintro _ _ ⟨h1, h2⟩; exact ⟨fun hc => iht (h1 hc), fun hc => ihe (h2 hc)⟩
  | call_map _ _ _ hfg _ ih =>
    rintro _ _ ⟨P, E, hcall, hP, hE⟩
    rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨P, E, hcall, fun r m' hp => ih r (hP r m' hp), hE⟩
  | call_tail args e₂ htail =>
    rintro Q m ⟨P, E, hcall, hP, hE⟩
    change (if "wasm_cnf_tail" == "wasm_cnf_scan_clauses" then _
      else if "wasm_cnf_tail" == "wasm_cnf_copy_u32" then _
      else if "wasm_cnf_tail" == "wasm_cnf_guest" then _
      else if h : _ then _ else False) at hcall
    simp only [show ("wasm_cnf_tail" == "wasm_cnf_scan_clauses") = false from rfl,
      show ("wasm_cnf_tail" == "wasm_cnf_copy_u32") = false from rfl,
      show ("wasm_cnf_tail" == "wasm_cnf_guest") = false from rfl,
      Bool.false_eq_true, ↓reduceIte, true_and, ↓reduceDIte] at hcall
    exact wp_mono (fun ⟨r0, ⟨⟩⟩ m' hp => hP (r0, ()) m' hp) hE e₂ m (hcall e₂ htail)

/-- Continuation state handed to the verifier tail at the end of `wasm_cnf_bytes_driver`. -/
public structure WasmCnfTailCtx (inCnf in2 outWork : BitVec 64) (n : Nat)
    (bs1 bs2 : List UInt8) (R : Mem 64 → Prop) (cert cwords : BitVec 64) (m4 : Mem 64) : Type where
  hn1M : 1048576 ≤ n
  inWs : List (BitVec 32)
  certWs : List (BitVec 32)
  out1 : List (BitVec 32)
  offs1 : List (BitVec 32)
  s2 : List (BitVec 32)
  s3 : List (BitVec 32)
  s4 : List (BitVec 32)
  s5 : List (BitVec 32)
  s6 : List (BitVec 32)
  inNv : Nat
  inCls : List (List Nat)
  R_tail : Mem 64 → Prop
  hinBytes : bytesOf (t := i32) inWs = bs1
  hinWsLe : inWs.length ≤ 16384
  hnv8192 : inNv ≤ 8192
  hcwords : cwords.toNat = certWs.length
  hcert32 : certWs.length < 2 ^ 32
  hlens2 : WasmCnfSliceLens out1 offs1 s2 s3 s4 s5 s6
  hinDec : Cnf1Decoded inWs inNv inCls
  hscanRel : ScanClausesRel inWs (2 * inNv) 4 (inWs.getD 3 0#32).toNat
    (offs1.take (inWs.getD 2 0#32).toNat) inCls
  hm4 : (array (t := i32) inCnf inWs ⋆ array (t := i32) cert certWs ⋆
    WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆ R_tail) m4
  finishOut : ∀ {outF s2' s3' s4' s5' s6' : List (BitVec 32)} {m5 : Mem 64},
    WasmCnfSliceLens outF offs1 s2' s3' s4' s5' s6' →
    (array (t := i32) inCnf inWs ⋆ array (t := i32) cert certWs ⋆
      WasmCnfWorkSlices outWork outF offs1 s2' s3' s4' s5' s6' ⋆ R_tail) m5 →
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m5
  finishFull : ∀ {outF s2' s3' s4' s5' s6' : List (BitVec 32)} {m5 : Mem 64},
    WasmCnfSliceLens outF offs1 s2' s3' s4' s5' s6' →
    (array (t := i32) inCnf inWs ⋆ array (t := i32) cert certWs ⋆
      WasmCnfWorkSlices outWork outF offs1 s2' s3' s4' s5' s6' ⋆ R_tail) m5 →
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n ⋆ R) m5

/-- Generic FrameCalc WP theorem for the shared Wasm-host `CNF1` bytes driver (`VSB1` & `VXG2`). -/
public theorem wasm_cnf_bytes_driver_wp {Γ : Env} {scanSym copySym wasmSym : Sym}
    {TailAt : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64] → Prop}
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {eDriver : Expr Val Cont [i64]}
    (hRel : ∀ {inCnf len1 in2 len2 outWork n : BitVec 64},
      (inCnf, len1, in2, len2, outWork, n, ()) = xs →
      WasmCnfDriverRel scanSym copySym wasmSym TailAt
        (wasm_cnf_bytes_driver_body Val Cont (inCnf, len1, in2, len2, outWork, n, ())) eDriver)
    (hScan : Γ.Has scanSym wasmCnfScanClausesSpec) (hCopy : Γ.Has copySym wasmCnfCopySpec)
    (hWasm : Γ.Has wasmSym wasmCnfExternSpec)
    {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (bytes xs.1 bs1 ⋆ bytes xs.2.2.1 bs2 ⋆ region xs.2.2.2.2.1 xs.2.2.2.2.2.1.toNat ⋆ R) mem)
    (hlen1 : xs.2.1.toNat = bs1.length) (hfit1 : xs.1.toNat + bs1.length < 2 ^ 64)
    (hfitW : xs.2.2.2.2.1.toNat + xs.2.2.2.2.2.1.toNat < 2 ^ 64)
    (onRet0 : ∀ m',
      (bytes xs.1 bs1 ⋆ bytes xs.2.2.1 bs2 ⋆ region xs.2.2.2.2.1 xs.2.2.2.2.2.1.toNat ⋆ R) m' →
      Q (0#64, ()) m')
    (onFallback1 : ∀ (mF : Mem 64) (inWs out1 : List (BitVec 32)) (inNv : Nat)
        (inCls : List (List Nat)),
      1048576 ≤ xs.2.2.2.2.2.1.toNat → bytesOf (t := i32) inWs = bs1 → out1.length = 16384 →
      Cnf1Decoded inWs inNv inCls → Cnf1Decoded out1 inNv inCls →
      (bytes xs.1 bs1 ⋆ bytes xs.2.2.1 bs2 ⋆ array (t := i32) xs.2.2.2.2.1 out1 ⋆
        region (xs.2.2.2.2.1 + 65536#64) (xs.2.2.2.2.2.1.toNat - 65536) ⋆ R) mF → Q (1#64, ()) mF)
    (onTail : ∀ {cert cwords : BitVec 64} {m4 : Mem 64} {e₂ : Expr Val Cont [i64]},
      TailAt (xs.1, cert, cwords, xs.2.2.2.2.1, ()) e₂ →
      WasmCnfTailCtx xs.1 xs.2.2.1 xs.2.2.2.2.1 xs.2.2.2.2.2.1.toNat bs1 bs2 R cert cwords m4 →
      wp Γ Q X e₂ m4) : wp Γ Q X eDriver mem := by
  rcases xs with ⟨inCnf, len1, in2, len2, outWork, n, ⟨⟩⟩
  dsimp only at hm hlen1 hfit1 hfitW onRet0 onFallback1 onTail
  refine wp_wasmCnfDriverRel (hRel rfl) ?_
  have hScanD : (mkDriverEnv Γ scanSym copySym wasmSym TailAt).Has
      "wasm_cnf_scan_clauses" wasmCnfScanClausesSpec := fun a m P E hs => hScan a m P E hs
  have hCopyD : (mkDriverEnv Γ scanSym copySym wasmSym TailAt).Has
      "wasm_cnf_copy_u32" wasmCnfCopySpec := fun a m P E hs => hCopy a m P E hs
  have hWasmD : (mkDriverEnv Γ scanSym copySym wasmSym TailAt).Has
      "wasm_cnf_guest" wasmCnfExternSpec := fun a m P E hs => hWasm a m P E hs
  generalize hΓd : mkDriverEnv Γ scanSym copySym wasmSym TailAt = Γd at hScanD hCopyD hWasmD ⊢
  change Func.wp Γd wasm_cnf_bytes_driver_body (inCnf, len1, in2, len2, outWork, n, ()) mem Q X
  unfold Func.wp wasm_cnf_bytes_driver_body
  by_cases halign : len1 &&& 3#64 ≠ 0#64
  · sym => fsteps_nogrp; tactic => exact onRet0 mem hm
  have hmod4 := toNat_mod4_of_and3 len1 (Classical.not_not.mp halign)
  have hshr2 := toNat_shr2 len1
  obtain ⟨inWs, hinWsLen, hinBytes⟩ :=
    exists_words32 (len1 >>> (2 : BitVec 64)).toNat bs1 (by omega)
  sym =>
    fsteps_nogrp
    · tactic => exact onRet0 mem hm
    · tactic => exact onRet0 mem hm
    · tactic => exact onRet0 mem hm
    · ftactic =>
        have hlen1Ge16 : ¬ len1.toNat < 16 := ‹¬ len1.toNat < (16 : BitVec 64).toNat›
        have hlen1Le64k : ¬ 65536 < len1.toNat := ‹¬ (65536 : BitVec 64).toNat < len1.toNat›
        have hnGe1M : ¬ n.toNat < 1048576 := hc
        have hinWsBnd : 4 ≤ inWs.length ∧ inWs.length ≤ 16384 := by omega
        obtain ⟨out0, offs0, s2, s3, s4, s5, s6, hlens0, hmCarved⟩ :=
          carve_wasm_cnf_work (work := outWork) (n := n.toNat) (m := mem) (by omega) (by omega)
            (R := bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R) (by framecalc using hm)
        rw [← hinBytes, ← array32_eq_bytes inCnf inWs (by omega)] at hmCarved
        let R_s26 := array (t := i32) (outWork + 131072#64) s2 ⋆
          array (t := i32) (outWork + 196608#64) s3 ⋆ array (t := i32) (outWork + 262144#64) s4 ⋆
          array (t := i32) (outWork + 327680#64) s5 ⋆ array (t := i32) (outWork + 393216#64) s6 ⋆
          region (outWork + 458752#64) (n.toNat - 458752) ⋆ bytes in2 bs2 ⋆ R
        refine wp_call_of_spec _ _ (hScanD
          (inCnf, len1 >>> (2 : BitVec 64), outWork + 65536#64, 16384#64, ()) mem _ X
          ⟨inWs, offs0, array (t := i32) outWork out0 ⋆ R_s26,
            by dsimp only [R_s26]; unfold WasmCnfWorkSlices at hmCarved; framecalc using hmCarved,
            hinWsLen.symm, hlens0.2.1.symm, by omega, by rw [hlens0.2.1]; decide, ?_⟩)
        intro rScan offs1 m1 hoffs1L hrScan01 hm1 hscanOk
        sym =>
          fsteps_nogrp
          · tactic =>
              have hlens1 : WasmCnfSliceLens out0 offs1 s2 s3 s4 s5 s6 :=
                ⟨hlens0.1, hoffs1L.trans hlens0.2.1, hlens0.2.2⟩
              have hmReg := collapse_wasm_cnf_work_all (n := n.toNat) (m := m1)
                (by omega) (by omega) hlens1 (R := array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                (by dsimp only [R_s26] at hm1; unfold WasmCnfWorkSlices; framecalc using hm1)
              rw [array32_eq_bytes inCnf inWs (by omega), hinBytes] at hmReg
              exact onRet0 m1 (by framecalc using hmReg)
          · ftactic =>
              have hrScan1 : rScan = 1#64 := by
                rcases hrScan01 with rfl | rfl; exact absurd rfl hc; rfl
              obtain ⟨_, hmagic, hnv8192, hnclsCap, htot4, htotCs, _, inCls, hscanRel⟩ :=
                hscanOk hrScan1
              let inNv := (inWs.getD 1 0#32).toNat
              have hinDec : Cnf1Decoded inWs inNv inCls :=
                ⟨by omega, hmagic, rfl, by dsimp [inNv]; omega, htot4, by omega,
                  offs1.take (inWs.getD 2 0#32).toNat,
                  List.length_take_of_le (by rw [hoffs1L, hlens0.2.1]; exact hnclsCap),
                  scanClausesRel_take_self htotCs hscanRel⟩
              let totWBv := BitVec.setWidth 64 (inWs[3]'(by omega))
              have htotWBvNat : totWBv.toNat = (inWs.getD 3 0#32).toNat := by
                dsimp only [totWBv]; rw [bv_setWidth64_toNat, getElem_eq_getD_u32 inWs 3 (by omega)]
              have htotIn : totWBv.toNat ≤ inWs.length := by rw [htotWBvNat]; exact htotCs
              sym =>
                fsteps_nogrp; ftactic =>
                  refine wp_call_of_spec _ _ (hCopyD (outWork, inCnf, totWBv, ()) m1 _ X
                    ⟨out0, inWs, array (t := i32) (outWork + 65536#64) offs1 ⋆ R_s26,
                      by framecalc using hm1, by rw [htotWBvNat, hlens0.1]; omega, htotIn,
                      by rw [hlens0.1]; decide, by omega, ?_⟩)
                  intro out1 m2 hout1L htk1 _ hm2
                  dsimp only [R_s26] at hm2
                  have hout1L16 : out1.length = 16384 := hout1L.trans hlens0.1
                  rw [htotWBvNat] at htk1
                  have hout1Dec := cnf1Decoded_of_copy hinDec hout1L16 (by omega) htk1
                  have hlens2 : WasmCnfSliceLens out1 offs1 s2 s3 s4 s5 s6 :=
                    ⟨hout1L16, hoffs1L.trans hlens0.2.1, hlens0.2.2⟩
                  have retFallback1 : ∀ mF,
                      (WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
                        region (outWork + 458752#64) (n.toNat - 458752) ⋆
                        (array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)) mF →
                      Q (1#64, ()) mF := fun mF hmF => by
                    have htail := collapse_wasm_cnf_work_tail (by omega) (by omega) hlens2 hmF
                    rw [array32_eq_bytes inCnf inWs (by omega), hinBytes] at htail
                    exact onFallback1 mF inWs out1 inNv inCls (by omega) hinBytes hout1L16
                      hinDec hout1Dec (by framecalc using htail)
                  let wcap := (n - 524288#64) &&& (~~~65535#64)
                  by_cases hwcapBad : wcap.toNat < 524288 ∨ 33554432 < wcap.toNat
                  · rcases hwcapBad with hwLt | hwGt
                    · sym => fsteps_nogrp; tactic =>
                        exact retFallback1 m2 (by unfold WasmCnfWorkSlices; framecalc using hm2)
                    · by_cases hwLt : wcap.toNat < 524288
                      · exact False.elim (by omega)
                      · sym => fsteps_nogrp; tactic =>
                          exact retFallback1 m2 (by unfold WasmCnfWorkSlices; framecalc using hm2)
                  · have hwcapLoB : ¬ wcap.toNat < (524288 : BitVec 64).toNat :=
                      fun h => hwcapBad (Or.inl h)
                    have hwcapHiB : ¬ (33554432 : BitVec 64).toNat < wcap.toNat :=
                      fun h => hwcapBad (Or.inr h)
                    have hwcapLe : wcap.toNat ≤ n.toNat - 524288 := by
                      dsimp only [wcap]
                      rw [BitVec.toNat_and,
                        bv64_sub_toNat n 524288#64 (by show 524288 ≤ n.toNat; omega)]
                      exact Nat.and_le_left
                    let R_work := WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
                      array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R
                    obtain ⟨v0, v1, v2, hmArena⟩ :=
                      carve_wasm_arena (work := outWork) (wcap := wcap) (n := n.toNat) (m := m2)
                        (by omega) (by omega) (by omega) hwcapLe (R := R_work)
                        (by dsimp only [R_work]; unfold WasmCnfWorkSlices; framecalc using hm2)
                    let vmCtx := outWork + 458752#64
                    let memBase := outWork + 524288#64
                    obtain ⟨wIn0, hwIn0L, hmWinArr⟩ :=
                      carve_wasm_win (mb := memBase) (wcapNat := wcap.toNat) (m := m2)
                        (by omega) (by omega)
                        (R := WasmVmCells vmCtx v0 v1 v2 ⋆ WasmArenaPad outWork wcap n.toNat ⋆
                          R_work) (by framecalc using hmArena)
                    dsimp only [WasmVmCells, R_work] at hmWinArr
                    sym =>
                      fsteps_nogrp; ftactic =>
                        rename_i hm2c
                        let R_host : Mem 64 → Prop := WasmArenaPad outWork wcap n.toNat ⋆
                          WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
                          array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R
                        refine wp_call_of_spec _ _ (hCopyD
                          (memBase + 16384#64, inCnf, totWBv, ()) _ _ X
                          ⟨wIn0, inWs, region memBase 16384 ⋆
                            region (memBase + 81920#64) (wcap.toNat - 81920) ⋆
                            WasmVmCells vmCtx memBase wcap wcap ⋆
                            WasmArenaPad outWork wcap n.toNat ⋆
                            WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
                            bytes in2 bs2 ⋆ R,
                            by framecalc using hm2c,
                            by rw [hwIn0L]; omega, htotIn, by rw [hwIn0L]; decide, by omega, ?_⟩)
                        intro wIn1 m3 hwIn1L _ _ hm3
                        have hwMerged := uncarve_wasm_win (mb := memBase) (wcapNat := wcap.toNat)
                          (m := m3) (by omega) (by omega) (hwIn1L.trans hwIn0L)
                          (R := WasmVmCells vmCtx memBase wcap wcap ⋆ R_host)
                          (by dsimp only [R_host]; framecalc using hm3)
                        have hWmem3 : WasmMemInv true vmCtx memBase wcap wcap R_host m3 := by
                          unfold WasmMemInv; simp only [↓reduceIte]; refine ⟨Nat.le_refl _, ?_⟩
                          framecalc using hwMerged
                        refine wp_call_of_spec _ _ (hWasmD
                          (vmCtx, 80000000#64, 16384#32, 81920#32, 131072#32, ()) m3 _ X
                          ⟨memBase, wcap, wcap, R_host, hWmem3, ?_⟩)
                        rintro ⟨wSt, wRem, wLen, ⟨⟩⟩ m4 ⟨_, _, memLen', _, hWmem4⟩
                        clear hm hmCarved hm1 hm2 hmArena hmWinArr hm2c hm3 hwMerged hWmem3
                          hScan hCopy hWasm hScanD hCopyD hWasmD
                        unfold WasmMemInv at hWmem4; simp only [↓reduceIte] at hWmem4
                        rcases hWmem4 with ⟨_, hFrame4⟩
                        have retWasmFallback : Q (1#64, ()) m4 := by
                          have hF4 := hFrame4; dsimp only [R_host] at hF4
                          have hmUncarve := uncarve_wasm_arena (work := outWork) (wcap := wcap)
                            (v0 := memBase) (v1 := memLen') (v2 := wcap) (n := n.toNat) (m := m4)
                            (by omega) (by omega) (by omega) hwcapLe (by framecalc using hF4)
                          exact retFallback1 m4 (by framecalc using hmUncarve)
                        by_cases hwAlign : wLen &&& 3#32 ≠ 0#32
                        · sym =>
                            fsteps <;> · tactic => exact retWasmFallback
                        have hwMod4 := toNat_mod4_of_and3_u32 wLen (Classical.not_not.mp hwAlign)
                        have hwShr2 := toNat_shr2_u32 wLen
                        sym =>
                          fsteps
                          · tactic => exact retWasmFallback
                          · tactic => exact retWasmFallback
                          · tactic => exact retWasmFallback
                          · ftactic =>
                              have hwGe16 : ¬ wLen.toNat < 16 :=
                                ‹¬ wLen.toNat < (16 : BitVec 32).toNat›
                              have hwLe128k : ¬ 131072 < wLen.toNat :=
                                ‹¬ (131072 : BitVec 32).toNat < wLen.toNat›
                              let cwordsNat := (wLen >>> (2 : BitVec 32)).toNat
                              have hcw4 : 4 * cwordsNat = wLen.toNat := by
                                dsimp only [cwordsNat]; omega
                              dsimp only [R_host] at hFrame4
                              obtain ⟨certWs, hcertWsL, hmCertArr⟩ :=
                                carve_wasm_cert (mb := memBase) (wcapNat := wcap.toNat)
                                  (cwordsNat := cwordsNat) (m := m4) (by omega) (by omega)
                                  (R := WasmVmCells vmCtx memBase memLen' wcap ⋆
                                    WasmArenaPad outWork wcap n.toNat ⋆
                                    WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
                                    array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R)
                                  (by framecalc using hFrame4)
                              let R_tail : Mem 64 → Prop :=
                                region memBase 81920 ⋆
                                  region ((memBase + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
                                    (wcap.toNat - 81920 - 4 * cwordsNat) ⋆
                                  WasmVmCells vmCtx memBase memLen' wcap ⋆
                                  WasmArenaPad outWork wcap n.toNat ⋆ bytes in2 bs2 ⋆ R
                              have hTailD : Env.Has Γd "wasm_cnf_tail"
                                  (fun xs m P E => ∀ e₂, TailAt xs e₂ → wp Γ P E e₂ m) := by
                                subst hΓd; intro xs m P E h; dsimp only [mkDriverEnv]
                                simp only [
                                  show ("wasm_cnf_tail" == "wasm_cnf_scan_clauses") = false
                                    from rfl,
                                  show ("wasm_cnf_tail" == "wasm_cnf_copy_u32") = false from rfl,
                                  show ("wasm_cnf_tail" == "wasm_cnf_guest") = false from rfl,
                                  Bool.false_eq_true, ↓reduceIte, true_and, ↓reduceDIte]
                                exact h
                              refine wp_call_of_spec _ _ (hTailD
                                (inCnf, memBase + 81920#64,
                                  BitVec.setWidth 64 (wLen >>> (2 : BitVec 32)), outWork, ())
                                m4 _ X fun e₂ htail => ?_)
                              refine wp_mono (fun ⟨r0, ⟨⟩⟩ _ hr => hr) (fun _ _ _ _ hx => hx) e₂ m4
                                (onTail htail ?_)
                              exact
                                { hn1M := by omega, inWs := inWs, certWs := certWs, out1 := out1
                                  offs1 := offs1, s2 := s2, s3 := s3, s4 := s4, s5 := s5, s6 := s6
                                  inNv := inNv, inCls := inCls, R_tail := R_tail
                                  hinBytes := hinBytes, hinWsLe := hinWsBnd.2, hnv8192 := hnv8192
                                  hcwords := by rw [bv_setWidth64_toNat, hcertWsL]
                                  hcert32 := by omega, hlens2 := hlens2, hinDec := hinDec
                                  hscanRel := hscanRel
                                  hm4 := by dsimp only [R_tail]; framecalc using hmCertArr
                                  finishOut := fun hlF hm5 =>
                                    uncarve_cert_and_work_tail (by omega) (by omega) (by omega)
                                      hwcapLe (by omega) hcertWsL (by omega) hinBytes hlF hm5
                                  finishFull := fun hlF hm5 =>
                                    collapse_wasm_cnf_out_and_tail (by omega) (by omega) hlF.1
                                      (uncarve_cert_and_work_tail (by omega) (by omega) (by omega)
                                        hwcapLe (by omega) hcertWsL (by omega) hinBytes hlF hm5) }

public section

/-- Tactic discharging `WasmCnfDriverRel` across `wasm_cnf_bytes_driver_body` and a host driver. -/
macro "prove_wasm_cnf_driver_rel" : tactic => `(tactic|
  repeat (first
    | exact WasmCnfDriverRel.ret _
    | refine WasmCnfDriverRel.let_ _ (fun _ => ?_)
    | refine WasmCnfDriverRel.load _ (fun _ => ?_)
    | refine WasmCnfDriverRel.store _ _ ?_
    | refine WasmCnfDriverRel.jnz _ ?_ ?_
    | refine WasmCnfDriverRel.call_map _ _ _ (Or.inl ⟨rfl, rfl⟩) (fun _ => ?_)
    | refine WasmCnfDriverRel.call_map _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ => ?_)
    | refine WasmCnfDriverRel.call_map _ _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
    | refine WasmCnfDriverRel.call_tail _ _ ?_))

end

end LeanQbe.T.Examples.Vibesat.Common
