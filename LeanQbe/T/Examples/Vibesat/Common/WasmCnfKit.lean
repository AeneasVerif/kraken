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
import LeanQbe.T.Logic.FrameCalc.Registry
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.ControlComb

/-!
# `Vibesat.Common.WasmCnfKit`: Shared `CNF1`, 7-Slice Workspace & Wasm-Host Proof Kit

Consolidates the shared C0 specifications, pure `BitVec` / `slice32` / `CNF1` lemmas, leaf C0 WP
proofs (`copy_u32`, `zero_u32`, `scan_clauses`), 7-slice `[work, work + 458752)` workspace carving,
and Wasm-host bytes driver WP proof shared by `Vibesat.Sym` (`VSB1`) and `Vibesat.Xor` (`VXG2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Common

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC FC.Head LeanQbe.T.FC.SliceCarve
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

public theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) : i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
  rw [Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide)), Nat.mul_div_cancel _ (by decide)]
public theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide)), Nat.mul_div_cancel _ (by decide)]
public theorem idx32_add_bv (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  rw [idx32_bv _ (hab.symm ▸ h), hab]
public theorem idx32_add3_bv (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h) (by decide))]
  have habc : (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
    rw [BitVec.toNat_add, hab, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  rw [idx32_bv _ (habc.symm ▸ h), habc]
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
  | cons _ rest ih => cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hw)
    | succ i => cases w with | zero => simp | succ w => simp [ih w i (Nat.lt_of_succ_lt_succ hw)]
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
  simp only [slice32]; rw [List.take_add_one, List.getElem?_eq_getElem (by
    rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm i off ▸ hi)),
    Option.toList_some, List.getElem_drop]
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
    conv => lhs; rw [(Nat.add_sub_of_le (Nat.le_trans hlo (Nat.le_add_right o 1))).symm]
    rw [List.take_add]; rfl
  have h2 : xs.take o = xs.take lo ++ slice32 xs lo (o - lo) := by
    conv => lhs; rw [(Nat.add_sub_of_le hlo).symm, List.take_add]
    rfl
  rw [take_set_self_snoc xs o v ho, List.take_set_of_le hlo, h2, List.append_assoc] at h1
  exact ((List.append_right_inj _).mp h1).symm
public theorem slice32_getElem (xs : List (BitVec 32)) (off len j : Nat)
    (hj : j < (slice32 xs off len).length) :
    (slice32 xs off len)[j]'hj = xs[off + j]'(by
      simp only [slice32, List.length_take, List.length_drop] at hj
      exact Nat.add_comm j off ▸ Nat.add_lt_of_lt_sub (Nat.lt_min.mp hj).2) := by
  apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  simp only [slice32, List.length_take, List.length_drop] at hj
  simp [slice32, List.getElem?_take_of_lt (Nat.lt_min.mp hj).1, List.getElem?_drop]
public theorem bv32_ushr1_toNat (x : BitVec 32) : (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := by
  change (x >>> (1 : BitVec 32).toNat).toNat = x.toNat / 2; rw [BitVec.toNat_ushiftRight]; rfl
public theorem bv32_ushr1_ofNat_toNat (x : BitVec 32) :
    (x >>> (OfNat.ofNat 1 : BitVec 32)).toNat = x.toNat / 2 := bv32_ushr1_toNat x
public theorem bv32_xor1_toNat (p : BitVec 32) : (p ^^^ 1#32).toNat = p.toNat ^^^ 1 :=
  BitVec.toNat_xor p 1#32
public theorem clause_elem_lt_of_decodeClauseAt {cs : List (BitVec 32)} {off bound : Nat}
    (hbnd : off + 1 + (cs.getD off 0#32).toNat ≤ cs.length)
    (hlits : ∀ l ∈ decodeClauseAt cs off, l < bound) {j : Nat}
    (hj : j < (cs.getD off 0#32).toNat) :
    (cs[off + 1 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbnd)).toNat < bound := by
  apply hlits; unfold decodeClauseAt
  have hlt_sl : j < (slice32 cs (off + 1) (cs.getD off 0#32).toNat).length := by
    simp only [slice32, List.length_take, List.length_drop]
    exact Nat.lt_min.mpr ⟨hj, Nat.lt_sub_of_add_lt
      (Nat.add_comm j (off + 1) ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbnd)⟩
  rw [← slice32_getElem cs (off + 1) (cs.getD off 0#32).toNat j hlt_sl]
  exact List.mem_map_of_mem (List.getElem_mem hlt_sl)
public theorem clause_lit_step_bounds {cs : List (BitVec 32)} {cOff : BitVec 64} {nv : Nat}
    (hcLt : cOff.toNat < cs.length)
    (hcBnd : cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length)
    (hfCs : cs.length < 2 ^ 60) (hlits : ∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) :
    cOff.toNat + 1 + (cs[(cOff * 4#64).toNat / 4]'(by
        rw [idx32_bv cOff (Nat.lt_trans hcLt hfCs)]; exact hcLt)).toNat ≤ cs.length ∧
    (∀ j : Nat, (j < (cs[cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
        (by rw [idx32_nat cOff.toNat (Nat.lt_trans hcLt hfCs)]; exact hcLt)).toNat % 2 ^ 64) ↔
        j < (cs.getD cOff.toNat 0#32).toNat) ∧
    (∀ (j : BitVec 64) (hj : j.toNat < (cs.getD cOff.toNat 0#32).toNat),
      cOff.toNat + 1 + j.toNat < cs.length ∧
      ((cOff + 1#64 + j) * 4#64).toNat / 4 = cOff.toNat + 1 + j.toNat ∧
      (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
        cOff.toNat + 1 + j.toNat ∧ (j + 1).toNat = j.toNat + 1 ∧
      (cs[cOff.toNat + 1 + j.toNat]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hcBnd)).toNat <
        2 * nv) := by
  have hc0 := idx32_bv cOff (Nat.lt_trans hcLt hfCs)
  have hc0N := idx32_nat cOff.toNat (Nat.lt_trans hcLt hfCs)
  refine ⟨by rw [getElem_idx_eq_getD cs (hc0.symm ▸ hcLt) hcLt hc0]; exact hcBnd, fun j => by
    rw [getElem_idx_eq_getD cs (hc0N.symm ▸ hcLt) hcLt hc0N, bv32_toNat_mod64], fun j hj => ?_⟩
  have hlt : cOff.toNat + 1 + j.toNat < cs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hcBnd
  have h60 : cOff.toNat + 1 + j.toNat < 2 ^ 60 := Nat.lt_trans hlt hfCs
  exact ⟨hlt, idx32_add3_bv cOff 1#64 j h60,
    by rw [Nat.mod_eq_of_lt (Nat.lt_trans h60 (by decide))]; exact idx32_nat _ h60,
    bv64_add_toNat j 1#64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_add_left j.toNat (cOff.toNat + 1)) h60)) (by decide : 2 ^ 60 < 2 ^ 64)),
    clause_elem_lt_of_decodeClauseAt hcBnd hlits hj⟩
public theorem decodeClauseAt_congr_ge {ws1 ws2 : List (BitVec 32)} {pos posEnd : Nat}
    (hp : pos < posEnd) (hb : pos + 1 + (ws1.getD pos 0#32).toNat ≤ posEnd)
    (hle1 : posEnd ≤ ws1.length) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    decodeClauseAt ws1 pos = decodeClauseAt ws2 pos := by
  have hlen : ws1.getD pos 0#32 = ws2.getD pos 0#32 := heq pos (Nat.le_refl _) hp
  unfold decodeClauseAt; rw [← hlen]; congr 1; apply List.ext_getElem
  · simp only [slice32, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ Nat.le_trans hb hle1)),
      Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ Nat.le_trans hb hle2))]
  · intro j hj1 hj2
    have hjLt : j < (ws1.getD pos 0#32).toNat := by
      simp only [slice32, List.length_take, List.length_drop] at hj1; exact (Nat.lt_min.mp hj1).1
    have hltE : pos + 1 + j < posEnd := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hb
    rw [slice32_getElem ws1 (pos + 1) _ j hj1, slice32_getElem ws2 (pos + 1) _ j hj2,
      getElem_eq_getD_u32 ws1 _ (Nat.lt_of_lt_of_le hltE hle1),
      getElem_eq_getD_u32 ws2 _ (Nat.lt_of_lt_of_le hltE hle2)]
    exact heq _ (Nat.le_trans (Nat.le_succ pos) (Nat.le_add_right _ _)) hltE
public theorem scanClausesRel_congr_ge {ws1 ws2 : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws1 twoNv pos posEnd offs cls) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    ScanClausesRel ws2 twoNv pos posEnd offs cls := by
  induction h with
  | nil p => exact .nil p
  | @cons p pEnd os cs hp hlen hp32 hlits hrest ih =>
    have hb_rest := scanClausesRel_bounds hlen hrest
    have hpEnd : p < pEnd := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      (Nat.le_trans (Nat.le_add_right _ _) hb_rest.1)
    have hgetEq : ws2.getD p 0#32 = ws1.getD p 0#32 := (heq p (Nat.le_refl _) hpEnd).symm
    have hdecEq := (decodeClauseAt_congr_ge hpEnd hb_rest.1 hb_rest.2.1 hle2 heq).symm
    rw [← hdecEq]; exact .cons (Nat.lt_of_lt_of_le hpEnd hle2)
      (hgetEq.symm ▸ Nat.le_trans hb_rest.1 hle2) hp32 (hdecEq ▸ hlits)
      (hgetEq.symm ▸ ih hle2 fun k hk1 hk2 => heq k
        (Nat.le_trans (Nat.le_trans (Nat.le_succ p) (Nat.le_add_right _ _)) hk1) hk2)
public theorem cnf1Decoded_of_copy {cs outWs : List (BitVec 32)} {nv0 : Nat}
    {F0 : List (List Nat)} (hdec : Cnf1Decoded cs nv0 F0)
    (houtL : outWs.length = 16384) (hcsL : cs.length ≤ 16384)
    (htk : outWs.take (cs.getD 3 0#32).toNat = cs.take (cs.getD 3 0#32).toNat) :
    Cnf1Decoded outWs nv0 F0 := by
  rcases hdec with ⟨hcs4, hmagic, hnv, hnv28, htot4, htotLe, offs, hoffsL, hscan⟩
  have hget : ∀ i < 4, outWs.getD i 0#32 = cs.getD i 0#32 := fun i hi => by
    have h1 := congrArg (·[i]?) htk; have hiT := Nat.lt_of_lt_of_le hi htot4
    rw [List.getElem?_take_of_lt hiT, List.getElem?_take_of_lt hiT] at h1
    simp only [List.getD_eq_getElem?_getD, h1]
  exact ⟨houtL.symm ▸ (by decide), hget 0 (by decide) ▸ hmagic, hget 1 (by decide) ▸ hnv, hnv28,
    hget 3 (by decide) ▸ htot4, by rw [hget 3 (by decide), houtL]; exact Nat.le_trans htotLe hcsL,
    offs, hget 2 (by decide) ▸ hoffsL, by rw [hget 3 (by decide), htk]; exact hscan⟩
public theorem cnf1_hdr_bvs {cs offsWs : List (BitVec 32)} {nv0 : Nat} {F0 : List (List Nat)}
    (hoffsL : offsWs.length = 16384) (hdec : Cnf1Decoded cs nv0 F0)
    (hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
      (offsWs.take (cs.getD 2 0#32).toNat) F0) :
    4 ≤ cs.length ∧ (cs.getD 1 0#32).toNat = nv0 ∧
    4 ≤ (cs.getD 3 0#32).toNat ∧ (cs.getD 3 0#32).toNat ≤ cs.length ∧
    (cs.getD 2 0#32).toNat ≤ 16384 ∧
    (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat ∧
    (BitVec.setWidth 64 (cs[4 / 4]'(Nat.lt_of_lt_of_le (by decide) hdec.1))).toNat = nv0 ∧
    (BitVec.setWidth 64 (cs[8 / 4]'(Nat.lt_of_lt_of_le (by decide) hdec.1))).toNat =
      (cs.getD 2 0#32).toNat ∧
    (BitVec.setWidth 64 (cs[12 / 4]'(Nat.lt_of_lt_of_le (by decide) hdec.1))).toNat =
      (cs.getD 3 0#32).toNat := by
  have hcs4 := hdec.1; obtain ⟨offsD, hoffsDL, hscanD⟩ := hdec.2.2.2.2.2.2
  have htkL : (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat :=
    (scanClausesRel_bounds hcs4 hscan).2.2.1.trans ((scanClausesRel_bounds (by
      rw [List.length_take, Nat.min_eq_left hdec.2.2.2.2.2.1]; exact hdec.2.2.2.2.1)
      hscanD).2.2.1.symm.trans hoffsDL)
  have hzw : ∀ k (hk : k < 4), (BitVec.setWidth 64 (cs[k]'(Nat.lt_of_lt_of_le hk hcs4))).toNat =
      (cs.getD k 0#32).toNat := fun k hk => by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs k (Nat.lt_of_lt_of_le hk hcs4)]
  refine ⟨hcs4, hdec.2.2.1.symm, hdec.2.2.2.2.1, hdec.2.2.2.2.2.1,
    (by rw [← htkL, List.length_take, hoffsL]; exact Nat.min_le_right _ _), htkL,
    (hzw 1 (by decide)).trans hdec.2.2.1.symm, hzw 2 (by decide), hzw 3 (by decide)⟩

/-! ## 3. O(1) `FC.Head` / Separation Micro-Kit & Leaf C0 WP Proofs -/

private theorem wk_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) := congrArg (b + ·) <|
  BitVec.eq_of_toNat_eq <| by
    rw [show i32.bytes = 4 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem wk_eq_of_ne_false {n : Nat} {a b : BitVec n}
    (h : CmpOp.ne.evalBits a b = false) : a = b := by
  simp only [CmpOp.evalBits] at h; exact Classical.not_not.mp (of_decide_eq_false h)
private theorem wk_bub (A B C : Mem 64 → Prop) : A ⋆ (B ⋆ C) = B ⋆ (A ⋆ C) :=
  (sep_assoc A B C).symm.trans ((congrArg (· ⋆ C) (sep_comm A B)).trans (sep_assoc B A C))
private theorem wk_sub_split {n a b c : Nat} (hbc : b + a = c) (hcn : c ≤ n) :
    n - a = b + (n - c) := by
  have ha : b + (n - c) + a = n := by
    rw [Nat.add_comm b _, Nat.add_assoc, hbc, Nat.sub_add_cancel hcn]
  exact (congrArg (· - a) ha).symm.trans (Nat.add_sub_cancel _ a)
private theorem wk_ld32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {idx : Arg Val i64} {xs : List (BitVec 32)} {n : Nat} {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs} (hm : (array (t := i32) a xs ⋆ R) m) (hn : idx.val.toNat = n)
    (hi : n < xs.length) (hk : wp Γ Q X (k (xs[n]'hi)) m) : wp Γ Q X (.let_ (Op.mk (.mul i64)
      (idx, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64) (.var a, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m := head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
  head_wp_load rfl (wk_addr4 hn ▸ loadVal_array (by decide) hi hm) hk
private theorem wk_st32_l {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a idx : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {n : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array (t := i32) a xs ⋆ R) m) (hn : idx.toNat = n)
    (hi : n < xs.length) (hk : ∀ m', (array (t := i32) a (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
      (.var a, .var o.1, ())) fun p => .store v (.var p.1) k) m := head_wp_mul rfl rfl <|
  head_wp_add rfl rfl <| head_wp_store rfl rfl
    (wk_addr4 hn ▸ store_array v.val (by decide) hi hm) hk
private theorem wk_cmp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {o : CmpOp} {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : o.evalBits a.val b.val = true → wp Γ Q X e₁ m)
    (h₂ : o.evalBits a.val b.val = false → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk (.cmp o
      (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl h₁ h₂

public theorem wasm_cnf_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, wasmCnfCopySpec xs m Q X → Func.wp Γ wasm_cnf_copy_u32_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnd, hns, hfd, _hfs, hQ⟩
  show wp Γ Q X (@wasm_cnf_copy_u32_body Val Cont (dst, src, n, ())) mem
  dsimp only [wasm_cnf_copy_u32_body]
  refine wp_loop_inv (ts := [i64]) (fun x ml => ∃ ds' : List (BitVec 32), ds'.length = ds.length ∧
      x.1.toNat ≤ n.toNat ∧ ds'.take x.1.toNat = ss.take x.1.toNat ∧
      ds'.drop n.toNat = ds.drop n.toNat ∧ (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R)
      ml) (fun x _ => n.toNat - x.1.toNat) (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, ()) mem
      ⟨ds, rfl, Nat.zero_le _, rfl, rfl, hm⟩))
    (fun _ ⟨i, ⟨⟩⟩ ml ⟨ds', hdl, hle, htk, hdr, hml⟩ hJ => ?_)
  rw [Blocks.get_here]; dsimp only
  refine wk_cmp (fun hlt => ?_) fun hge => head_wp_ret rfl (hQ ds' ml hdl
    ((Nat.le_antisymm hle (Nat.le_of_not_lt (of_decide_eq_false hge))) ▸ htk) hdr hml)
  have hilt : i.toNat < n.toNat := of_decide_eq_true hlt
  have hi_ds : i.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hilt hnd
  have hi_ss : i.toNat < ss.length := Nat.lt_of_lt_of_le hilt hns
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_toNat i 1#64
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hilt hnd)) hfd)
      (by decide))
  have hml_d : (array (t := i32) dst ds' ⋆ (array (t := i32) src ss ⋆ R)) ml := by
    rwa [sep_assoc] at hml
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wk_ld32 (by rwa [wk_bub] at hml_d) rfl hi_ss <| head_wp_store rfl rfl
      (wk_addr4 rfl ▸ store_array ss[i.toNat] (by decide) hi_ds hml_d) fun ml' hml' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJ (i + 1#64, ()) ml'
        (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _)) ⟨ds'.set i.toNat ss[i.toNat],
          (List.length_set ..).trans hdl, hi1 ▸ hilt, by
            rw [hi1, take_set_self_snoc _ _ _ hi_ds, htk, List.take_add_one,
              List.getElem?_eq_getElem hi_ss, Option.toList_some],
          by rw [drop_set_of_lt _ _ _ _ hilt, hdr], by rwa [← sep_assoc] at hml'⟩)

public theorem wasm_cnf_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, wasmCnfZeroSpec xs m Q X → Func.wp Γ wasm_cnf_zero_u32_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn, hf, hQ⟩
  show wp Γ Q X (@wasm_cnf_zero_u32_body Val Cont (arr, n, ())) mem
  dsimp only [wasm_cnf_zero_u32_body]
  refine wp_loop_inv (ts := [i64]) (fun x ml => ∃ as' : List (BitVec 32), as'.length = as0.length ∧
      x.1.toNat ≤ n.toNat ∧ (∀ k < x.1.toNat, as'.getD k 0#32 = 0#32) ∧
      (array (t := i32) arr as' ⋆ R) ml) (fun x _ => n.toNat - x.1.toNat) (fun _ hJ =>
      head_wp_jump rfl rfl (hJ (0#64, ()) mem ⟨as0, rfl, Nat.zero_le _,
        fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩))
    (fun _ ⟨i, ⟨⟩⟩ ml ⟨as', hal, hle, hzero, hml⟩ hJ => ?_)
  rw [Blocks.get_here]; dsimp only
  refine wk_cmp (fun hlt => ?_) fun hge => head_wp_ret rfl (hQ as' ml hal
    ((Nat.le_antisymm hle (Nat.le_of_not_lt (of_decide_eq_false hge))) ▸ hzero) hml)
  have hilt : i.toNat < n.toNat := of_decide_eq_true hlt
  have hi_as : i.toNat < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hilt hn
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_toNat i 1#64
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hilt hn)) hf)
      (by decide))
  refine wk_st32_l hml rfl hi_as fun ml' hml' => head_wp_add rfl rfl <| head_wp_jump rfl rfl
    (hJ (i + 1#64, ()) ml' (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
      ⟨as'.set i.toNat 0#32, (List.length_set ..).trans hal, hi1 ▸ hilt, fun k hk => ?_, hml'⟩)
  rw [hi1] at hk
  by_cases hki : k = i.toNat
  · subst hki; exact getD_set_self _ _ _ _ hi_as
  · rw [getD_set_ne _ _ _ (Ne.symm hki)]
    exact hzero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)

public theorem wasm_cnf_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, wasmCnfScanClausesSpec xs m Q X →
      Func.wp Γ wasm_cnf_scan_clauses_body xs m Q X := by
  rintro ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q X ⟨cs, os, R, hm, hcwords, hcap, hcsLt, hosLt, hQ⟩
  have fail0 : ∀ os' m', os'.length = os.length → (array (t := i32) cnf cs ⋆ array (t := i32)
      clOffs os' ⋆ R) m' → wp Γ Q X (.ret (.imm 0#64, ())) m' := fun os' m' hol hm' =>
    head_wp_ret rfl (hQ 0#64 os' m' hol (Or.inl rfl) hm' (fun h => absurd h (by decide)))
  show wp Γ Q X (@wasm_cnf_scan_clauses_body Val Cont (cnf, cnfWords, clOffs, cap, ())) mem
  dsimp only [wasm_cnf_scan_clauses_body]
  refine wk_cmp (fun _ => fail0 os mem rfl hm) fun hb0 => ?_
  have hcs4 : 4 ≤ cs.length := hcwords ▸ Nat.le_of_not_lt (of_decide_eq_false hb0)
  have hm_c : (array (t := i32) cnf cs ⋆ (array (t := i32) clOffs os ⋆ R)) mem := by
    rwa [sep_assoc] at hm
  have f0 := fail0 os mem rfl hm
  refine wk_ld32 hm_c (show (0#64).toNat = 0 from rfl) (Nat.lt_of_lt_of_le (by decide) hcs4) <|
    wk_cmp (fun _ => f0) fun hb1 => wk_ld32 hm_c (show (1#64).toNat = 1 from rfl)
    (Nat.lt_of_lt_of_le (by decide) hcs4) <| head_wp_zext rfl (by decide) <| wk_ld32 hm_c (show
    (2#64).toNat = 2 from rfl) (Nat.lt_of_lt_of_le (by decide) hcs4) <| head_wp_zext rfl (by decide)
    <| wk_ld32 hm_c (show (3#64).toNat = 3 from rfl) (Nat.lt_of_lt_of_le (by decide) hcs4) <|
    head_wp_zext rfl (by decide) <| wk_cmp (fun _ => f0) fun hb2 => wk_cmp (fun _ => f0) fun hb3 =>
    wk_cmp (fun _ => f0) fun hb4 => wk_cmp (fun _ => f0) fun hb5 => wk_cmp (fun _ => f0) fun hb6 =>
    head_wp_mul rfl rfl ?_
  have hzw : ∀ k (hk : k < cs.length), (BitVec.setWidth 64 (cs[k]'hk)).toNat =
      (cs.getD k 0#32).toNat := fun k hk => by rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs k hk]
  have hmagic : cs.getD 0 0#32 = cnf1Magic := show cs.getD 0 0#32 = 826691139#32 from
    getElem_eq_getD_u32 cs 0 (Nat.lt_of_lt_of_le (by decide) hcs4) ▸ wk_eq_of_ne_false hb1
  have hnv8k : (cs.getD 1 0#32).toNat ≤ 8192 :=
    hzw 1 _ ▸ Nat.le_of_not_lt (of_decide_eq_false hb2)
  have hnclsCap : (cs.getD 2 0#32).toNat ≤ cap.toNat :=
    hzw 2 _ ▸ Nat.le_of_not_lt (of_decide_eq_false hb3)
  have htot4 : 4 ≤ (cs.getD 3 0#32).toNat :=
    hzw 3 _ ▸ Nat.le_of_not_lt (of_decide_eq_false hb4)
  have htotCs : (cs.getD 3 0#32).toNat ≤ cs.length :=
    hcwords ▸ hzw 3 _ ▸ Nat.le_of_not_lt (of_decide_eq_false hb5)
  have htotCap : (cs.getD 3 0#32).toNat ≤ cap.toNat :=
    hzw 3 _ ▸ Nat.le_of_not_lt (of_decide_eq_false hb6)
  have htwoNv : (BitVec.setWidth 64 cs[1] * (2 : BitVec 64)).toNat =
      2 * (cs.getD 1 0#32).toNat := by
    have hlt2 : 2 * (BitVec.setWidth 64 cs[1]).toNat < 2 ^ 64 :=
      hzw 1 _ ▸ Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv8k) (by decide)
    exact (bv64_mul2_toNat _ hlt2).trans (congrArg (2 * ·) (hzw 1 _))
  let nvNat := (cs.getD 1 0#32).toNat; let nclsNat := (cs.getD 2 0#32).toNat
  let totNat := (cs.getD 3 0#32).toNat
  refine wp_loop_inv (ts := [i64, i64]) (fun x ml => ∃ (os' : List (BitVec 32)) (cls : List (List
      Nat)), os'.length = os.length ∧ x.2.1.toNat ≤ nclsNat ∧ 4 ≤ x.1.toNat ∧ x.1.toNat ≤ totNat ∧
      ScanClausesRel cs (2 * nvNat) 4 x.1.toNat (os'.take x.2.1.toNat) cls ∧
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) ml) (fun x _ => nclsNat -
      x.2.1.toNat) (fun _ hJ => head_wp_jump rfl rfl (hJ (4#64, 0#64, ()) mem
      ⟨os, [], rfl, Nat.zero_le _, by decide, htot4, .nil 4, hm⟩))
    (fun _ ⟨pos, ci, ⟨⟩⟩ ml ⟨os', cls, hol, hciLe, hpos4, hposTot, hscan, hml⟩ hOuter => ?_)
  rw [Blocks.get_here]; dsimp only
  refine wk_cmp (fun hciCond => ?_) fun hciNot => wk_cmp (fun _ => fail0 os' ml hol hml)
    fun hposEq => head_wp_ret rfl (hQ 1#64 os' ml hol (Or.inr rfl) hml fun _ =>
      ⟨hcs4, hmagic, hnv8k, hnclsCap, htot4, htotCs, htotCap, cls, by
        have hciEq : ci.toNat = (cs.getD 2 0#32).toNat :=
          Nat.le_antisymm hciLe (hzw 2 _ ▸ Nat.le_of_not_lt (of_decide_eq_false hciNot))
        have hposEnd : pos.toNat = (cs.getD 3 0#32).toNat :=
          (congrArg BitVec.toNat (wk_eq_of_ne_false hposEq)).trans (hzw 3 _)
        rwa [← hciEq, ← hposEnd]⟩)
  have hciLt : ci.toNat < (cs.getD 2 0#32).toNat := hzw 2 _ ▸ of_decide_eq_true hciCond
  refine wk_cmp (fun _ => fail0 os' ml hol hml) fun hposCond => ?_
  have hposLt : pos.toNat < (cs.getD 3 0#32).toNat :=
    hzw 3 _ ▸ Nat.lt_of_not_ge (of_decide_eq_false hposCond)
  have hposCs : pos.toNat < cs.length := Nat.lt_of_lt_of_le hposLt htotCs
  have hml_c : (array (t := i32) cnf cs ⋆ (array (t := i32) clOffs os' ⋆ R)) ml := by
    rwa [sep_assoc] at hml
  have hpos1 : (pos + 1#64).toNat = pos.toNat + 1 := bv64_add_toNat pos 1#64
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hposCs) hcsLt) (by decide))
  refine wk_ld32 hml_c rfl hposCs <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_sub rfl rfl <| wk_cmp (fun _ => fail0 os' ml hol hml) fun hfitCond => ?_
  let clLen := (cs.getD pos.toNat 0#32).toNat
  have hfitTot : pos.toNat + 1 + clLen ≤ totNat := by
    have h := Nat.le_of_not_lt (of_decide_eq_false hfitCond); dsimp only [Arg.val] at h
    have hp1 : (pos + 1).toNat = pos.toNat + 1 := hpos1
    rw [hzw pos.toNat hposCs, bv64_sub_toNat _ _ (by rw [hzw 3 _, hp1]; exact hposLt),
      hzw 3 _, hp1] at h
    exact Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq (Nat.add_sub_of_le hposLt))
  refine wp_loop_inv (ts := [i64]) (fun x mlJ => ml = mlJ ∧ x.1.toNat ≤ clLen ∧ ∀ l ∈ (slice32 cs
      (pos.toNat + 1) x.1.toNat).map BitVec.toNat, l < 2 * nvNat) (fun x _ => clLen - x.1.toNat)
    (fun _ hJ2 => head_wp_jump rfl rfl (hJ2 (0#64, ()) ml
      ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩))
    (fun _ ⟨j, ⟨⟩⟩ _ ⟨hmlEq, hjLe, hjBnd⟩ hInner => ?_)
  cases hmlEq; rw [Blocks.get_here]; dsimp only
  refine wk_cmp (fun hjCond => ?_) fun hjNot => ?_
  · have hjLt : j.toNat < (cs.getD pos.toNat 0#32).toNat :=
      hzw pos.toNat hposCs ▸ of_decide_eq_true hjCond
    have hjCs : pos.toNat + 1 + j.toNat < cs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) (Nat.le_trans hfitTot htotCs)
    have hp1j : (pos + 1#64 + j).toNat = pos.toNat + 1 + j.toNat := by
      rw [bv64_add_toNat _ _ (hpos1.symm ▸ Nat.lt_trans (Nat.lt_trans hjCs hcsLt) (by decide))]
      rw [hpos1]
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add_toNat j 1#64 (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_add_left j.toNat (pos.toNat + 1)) hjCs)) hcsLt) (by decide))
    refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| wk_ld32 hml_c hp1j hjCs <|
      head_wp_zext rfl (by decide) <| wk_cmp (fun _ => fail0 os' ml hol hml) fun hlitCond =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hInner (j + 1#64, ()) ml
        (hj1 ▸ Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)) ⟨rfl, hj1 ▸ hjLt, fun l hl => ?_⟩)
    rw [hj1, slice32_snoc_mem_iff cs (pos.toNat + 1) j.toNat hjCs] at hl
    rcases hl with hl | rfl
    · exact hjBnd l hl
    · have h := Nat.lt_of_not_ge (of_decide_eq_false hlitCond); dsimp only [Arg.val] at h
      rwa [bv_setWidth64_toNat, htwoNv] at h
  · have hjEq : j.toNat = (cs.getD pos.toNat 0#32).toNat :=
      Nat.le_antisymm hjLe (hzw pos.toNat hposCs ▸ Nat.le_of_not_lt (of_decide_eq_false hjNot))
    have hciOs : ci.toNat < os'.length := hol.symm ▸ hcap.symm ▸ Nat.lt_of_lt_of_le hciLt hnclsCap
    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := bv64_add_toNat ci 1#64
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hol ▸ hciOs)) hosLt) (by decide))
    have hposNext : (pos + 1#64 + BitVec.setWidth 64 cs[pos.toNat]).toNat =
        pos.toNat + 1 + clLen := by
      have hlt64 : (pos + 1#64).toNat + (BitVec.setWidth 64 cs[pos.toNat]).toNat < 2 ^ 64 := by
        rw [hpos1, hzw pos.toNat hposCs]
        exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hfitTot htotCs) hcsLt) (by decide)
      rw [bv64_add_toNat _ _ hlt64, hpos1, hzw pos.toNat hposCs]
    have hml_o : (array (t := i32) clOffs os' ⋆ (array (t := i32) cnf cs ⋆ R)) ml := by
      rwa [sep_assoc, wk_bub] at hml
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
      head_wp_store rfl rfl (wk_addr4 rfl ▸ store_array _ (by decide) hciOs hml_o) fun ml' hml' =>
      head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hOuter (pos + 1#64 + BitVec.setWidth 64 cs[pos.toNat], ci + 1#64, ()) ml'
          (by dsimp only; rw [hci1]; exact Nat.sub_lt_sub_left hciLt (Nat.lt_succ_self _))
          ⟨os'.set ci.toNat (pos.setWidth 32), cls ++ [decodeClauseAt cs pos.toNat],
            (List.length_set ..).trans hol, by dsimp only; rw [hci1]; exact hciLt,
            by dsimp only; rw [hposNext]
               exact Nat.le_trans hpos4 (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),
            by dsimp only; rw [hposNext]; exact hfitTot, ?_, by rwa [wk_bub, ← sep_assoc] at hml'⟩)
    rw [hci1, hposNext, take_set_self_snoc _ _ _ hciOs, BitVec.eq_of_toNat_eq (x := pos.setWidth 32)
      (y := BitVec.ofNat 32 pos.toNat) (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])]
    exact scanClausesRel_append hscan (.cons hposCs (Nat.le_trans hfitTot htotCs)
      (Nat.lt_trans hposCs hcsLt) (by unfold decodeClauseAt; rwa [← hjEq]) (.nil _))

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
private theorem region_split_at {a b : BitVec 64} {n m1 m2 : Nat} (hn : n = m1 + m2)
    (hb : a + BitVec.ofNat 64 m1 = b) (hfit : m1 + m2 ≤ 2 ^ 64) :
    region a n = (region a m1 ⋆ region b m2) := by subst hn hb; exact region_split hfit
private theorem wk_rmerge {a b : BitVec 64} {n m1 m2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n = m1 + m2) (hb : a + BitVec.ofNat 64 m1 = b) (hfit : m1 + m2 ≤ 2 ^ 64)
    (hm : (region a m1 ⋆ (region b m2 ⋆ R)) m) : (region a n ⋆ R) m := by
  subst hn hb; rw [← sep_assoc, ← region_split hfit] at hm; exact hm
private theorem array16384_to_region {a : BitVec 64} {ws : List (BitVec 32)}
    (hl : ws.length = 16384) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) a ws ⋆ R) m) :
    (region a 65536 ⋆ R) m := sep_mono (fun _ ha => by
  simpa [Ty.bytes, Ty.size, i32, hl] using array_to_region (t := i32) (by rw [hl]; decide) ha) hm

public theorem carve_wasm_cnf_work {work : BitVec 64} {n : Nat}
    (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region work n ⋆ R) m) :
    ∃ s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32), WasmCnfSliceLens s0 s1 s2 s3 s4 s5 s6 ∧
      (WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 ⋆
        region (work + 458752#64) (n - 458752) ⋆ R) m := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hmem⟩ :=
    region_carve_array32_7 (cnt := 16384)
      (Nat.le_trans (by decide : 7 * (4 * 16384) ≤ 1048576) hn) hfit hm
  exact ⟨s0, s1, s2, s3, s4, s5, s6, ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6⟩, hmem⟩

public theorem collapse_wasm_cnf_work_tail {work : BitVec 64} {n : Nat}
    {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : WasmCnfSliceLens s0 s1 s2 s3 s4 s5 s6) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) :
    (array (t := i32) work s0 ⋆ region (work + 65536#64) (n - 65536) ⋆ R) m := by
  rcases hlens with ⟨_, hl1, hl2, hl3, hl4, hl5, hl6⟩
  have hsum : 6 * (4 * 16384) + (n - 458752) = n - 65536 :=
    (wk_sub_split (by decide : 393216 + 65536 = 458752)
      (Nat.le_trans (by decide : 458752 ≤ 1048576) hn)).symm
  have hcol := region_collapse_array32_6_tail (p := work) (cnt := 16384) (tailRem := n - 458752)
    hl1 hl2 hl3 hl4 hl5 hl6 (hsum.symm ▸ Nat.le_trans (Nat.sub_le n 65536) hfit)
    (R := array (t := i32) work s0 ⋆ R) (by
      dsimp only [WasmCnfWorkSlices] at hm; simp only [sep_assoc] at hm ⊢
      iterate 7 rw [wk_bub (array (t := i32) work s0)] at hm
      exact hm)
  rwa [hsum, show BitVec.ofNat 64 (4 * 16384) = 65536#64 from rfl, wk_bub, ← sep_assoc] at hcol

public theorem collapse_wasm_cnf_work_all {work : BitVec 64} {n : Nat}
    {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} (hn : 1048576 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hlens : WasmCnfSliceLens s0 s1 s2 s3 s4 s5 s6) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WasmCnfWorkSlices work s0 s1 s2 s3 s4 s5 s6 ⋆
      region (work + 458752#64) (n - 458752) ⋆ R) m) : (region work n ⋆ R) m := by
  rcases hlens with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6⟩; unfold WasmCnfWorkSlices at hm
  have hsum : 7 * (4 * 16384) + (n - 458752) = n :=
    Nat.add_sub_of_le (Nat.le_trans (by decide : 458752 ≤ 1048576) hn)
  exact hsum ▸ region_collapse_array32_7 (p := work) (cnt := 16384) (tailRem := n - 458752)
    hl0 hl1 hl2 hl3 hl4 hl5 hl6 (hsum.symm ▸ hfit) hm

public theorem collapse_wasm_cnf_out_and_tail {outWork inCnf in2 : BitVec 64} {n : Nat}
    {outF : List (BitVec 32)} {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64) (houtL : outF.length = 16384)
    (hm : (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
      region (outWork + 65536#64) (n - 65536) ⋆ R) m) :
    (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ region outWork n ⋆ R) m := by
  have h65 : 65536 ≤ n := Nat.le_trans (by decide : 65536 ≤ 1048576) hn
  have h1 := wk_rmerge (Nat.add_sub_of_le h65).symm rfl ((Nat.add_sub_of_le h65).symm ▸ hfitW) <|
    array16384_to_region (m := m) houtL (by
      simp only [sep_assoc] at hm ⊢
      iterate 2 rw [wk_bub (bytes in2 bs2), wk_bub (bytes inCnf bs1)] at hm
      exact hm)
  simp only [sep_assoc] at h1 ⊢; iterate 2 rw [wk_bub (region outWork n)] at h1
  exact h1

private def WasmVmCells (vm v0 v1 v2 : BitVec 64) : Mem 64 → Prop :=
  cell64 vm v0 ⋆ cell64 (vm + 8#64) v1 ⋆ cell64 (vm + 16#64) v2
private def WasmArenaPad (work wcap : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  region (work + 458776#64) 65512 ⋆ region ((work + 524288#64) + wcap) (n - 524288 - wcap.toNat)
private theorem wk_vm_arr64 (vm v0 v1 v2 : BitVec 64) :
    array64 vm [v0, v1, v2] = WasmVmCells vm v0 v1 v2 := by
  simp only [array64_cons, array64_nil, sep_emp, WasmVmCells, sep_assoc]
  rw [show vm + (8 : BitVec 64) + (8 : BitVec 64) = vm + 16#64 by rw [BitVec.add_assoc]; rfl]
  rfl
private theorem wk_rot2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (C ⋆ D ⋆ A ⋆ B ⋆ R) m := by
  simp only [sep_assoc] at hm ⊢; rwa [wk_bub B C, wk_bub A C, wk_bub B D, wk_bub A D] at hm

private theorem carve_wasm_arena {work wcap : BitVec 64} {n : Nat} (hn : 1048576 ≤ n)
    (hfit : n ≤ 2 ^ 64) (_hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region (work + 458752#64) (n - 458752) ⋆ R) m) :
    ∃ v0 v1 v2 : BitVec 64, (WasmVmCells (work + 458752#64) v0 v1 v2 ⋆
      region (work + 524288#64) wcap.toNat ⋆ WasmArenaPad work wcap n ⋆ R) m := by
  have h1 := wk_sub_split (n := n) (by decide : 24 + 458752 = 458776)
    (Nat.le_trans (by decide : 458776 ≤ 1048576) hn)
  have h2 := wk_sub_split (n := n) (by decide : 65512 + 458776 = 524288)
    (Nat.le_trans (by decide : 524288 ≤ 1048576) hn)
  have h3 : n - 524288 = wcap.toNat + (n - 524288 - wcap.toNat) := (Nat.add_sub_of_le hwcapHi).symm
  rw [region_split_at (a := work + 458752#64) (m1 := 24) (b := work + 458776#64) h1
      (by rw [BitVec.add_assoc]; congr 1) (h1 ▸ Nat.le_trans (Nat.sub_le n _) hfit),
    region_split_at (a := work + 458776#64) (m1 := 65512) (b := work + 524288#64) h2
      (by rw [BitVec.add_assoc]; congr 1) (h2 ▸ Nat.le_trans (Nat.sub_le n _) hfit),
    region_split_at (a := work + 524288#64) (m1 := wcap.toNat) (b := (work + 524288#64) + wcap) h3
      (congrArg ((work + 524288#64) + ·) (BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt])))
      (h3 ▸ Nat.le_trans (Nat.sub_le n _) hfit)] at hm
  have hmArr := sep_mono (fun _ hr => region_to_array64 3 (by decide) hr) (show (region (work +
      458752#64) (8 * 3) ⋆ (region (work + 524288#64) wcap.toNat ⋆ WasmArenaPad work wcap n ⋆ R)) m
    by change (region (work + 458752#64) 24 ⋆ _) m; dsimp only [WasmArenaPad]
       simp only [sep_assoc] at hm ⊢; rwa [wk_bub (region (work + 458776#64) 65512)] at hm)
  rw [sep_ex_l] at hmArr; obtain ⟨vs, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr; obtain ⟨hvlen, hmArr⟩ := hmArr
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hvlen
  rw [wk_vm_arr64] at hmArr; exact ⟨v0, v1, v2, by simp only [sep_assoc] at hmArr ⊢; exact hmArr⟩

private theorem uncarve_wasm_arena {work wcap v0 v1 v2 : BitVec 64} {n : Nat} (hn : 1048576 ≤ n)
    (hfit : n ≤ 2 ^ 64) (_hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WasmVmCells (work + 458752#64) v0 v1 v2 ⋆
      region (work + 524288#64) wcap.toNat ⋆ WasmArenaPad work wcap n ⋆ R) m) :
    (region (work + 458752#64) (n - 458752) ⋆ R) m := by
  have h1 := wk_sub_split (n := n) (by decide : 24 + 458752 = 458776)
    (Nat.le_trans (by decide : 458776 ≤ 1048576) hn)
  have h2 := wk_sub_split (n := n) (by decide : 65512 + 458776 = 524288)
    (Nat.le_trans (by decide : 524288 ≤ 1048576) hn)
  have h3 : n - 524288 = wcap.toNat + (n - 524288 - wcap.toNat) := (Nat.add_sub_of_le hwcapHi).symm
  have hr24 := sep_mono (fun _ ha => array64_to_region (by simp) ha) (show (array64 (work +
      458752#64) [v0, v1, v2] ⋆ (region (work + 524288#64) wcap.toNat ⋆ WasmArenaPad work wcap n ⋆
      R)) m by rw [wk_vm_arr64]; simp only [sep_assoc] at hm ⊢; exact hm)
  change (region (work + 458752#64) 24 ⋆ _) m at hr24; dsimp only [WasmArenaPad] at hr24
  have hm3 := wk_rmerge (a := work + 524288#64) (b := (work + 524288#64) + wcap) h3
    (congrArg ((work + 524288#64) + ·) (BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wcap.isLt])))
    (h3 ▸ Nat.le_trans (Nat.sub_le n _) hfit) (by
      simp only [sep_assoc] at hr24 ⊢
      rw [wk_bub (region (work + 458752#64) 24), wk_bub (region (work + 458776#64) 65512),
        wk_bub (region (work + 458752#64) 24)] at hr24; exact hr24)
  have hm2 := wk_rmerge (a := work + 458776#64) (b := work + 524288#64) h2
    (by rw [BitVec.add_assoc]; congr 1) (h2 ▸ Nat.le_trans (Nat.sub_le n _) hfit) (by
      iterate 2 rw [wk_bub (region (work + 524288#64) _)] at hm3
      iterate 2 rw [wk_bub (region (work + 458752#64) 24)] at hm3
      exact hm3)
  exact wk_rmerge (a := work + 458752#64) (b := work + 458776#64) h1
    (by rw [BitVec.add_assoc]; rfl) (h1 ▸ Nat.le_trans (Nat.sub_le n _) hfit)
    (by rw [wk_bub (region (work + 458776#64) _)] at hm2; exact hm2)

private theorem carve_wasm_arr32 {mb : BitVec 64} {wcapNat p1 k : Nat}
    (hfit : p1 + 4 * k ≤ wcapNat) (hwHi : wcapNat ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region mb wcapNat ⋆ R) m) : ∃ ws : List (BitVec 32), ws.length = k ∧
      (array (t := i32) (mb + BitVec.ofNat 64 p1) ws ⋆ region mb p1 ⋆
        region ((mb + BitVec.ofNat 64 p1) + BitVec.ofNat 64 (4 * k))
          (wcapNat - p1 - 4 * k) ⋆ R) m := by
  have h1 : wcapNat = p1 + (4 * k + (wcapNat - p1 - 4 * k)) := by
    rw [← Nat.add_assoc, Nat.sub_sub]; exact (Nat.add_sub_of_le hfit).symm
  have h2 : 4 * k + (wcapNat - p1 - 4 * k) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ p1) (h1 ▸ hwHi)
  rw [region_split_at (a := mb) (m1 := p1) (b := mb + BitVec.ofNat 64 p1) h1 rfl (h1 ▸ hwHi),
    region_split_at (a := mb + BitVec.ofNat 64 p1) (m1 := 4 * k)
      (b := (mb + BitVec.ofNat 64 p1) + BitVec.ofNat 64 (4 * k)) rfl rfl h2] at hm
  have hmArr := sep_mono (fun _ hr => region_to_array_bits (b := 4) (mb + BitVec.ofNat 64 p1) k
    (Nat.le_trans (Nat.le_add_right _ _) h2) hr) (show (region (mb + BitVec.ofNat 64 p1) (4 * k) ⋆
      (region mb p1 ⋆ region ((mb + BitVec.ofNat 64 p1) + BitVec.ofNat 64 (4 * k))
        (wcapNat - p1 - 4 * k) ⋆ R)) m by
    simp only [sep_assoc] at hm ⊢; rwa [wk_bub (region mb p1)] at hm)
  rw [sep_ex_l] at hmArr; obtain ⟨ws, hmArr⟩ := hmArr
  rw [sep_pure_l] at hmArr; obtain ⟨hL, hmArr⟩ := hmArr
  exact ⟨ws, hL, by simp only [sep_assoc] at hmArr ⊢; exact hmArr⟩

private theorem uncarve_wasm_arr32 {mb : BitVec 64} {wcapNat p1 k : Nat} {ws : List (BitVec 32)}
    (hfit : p1 + 4 * k ≤ wcapNat) (hwHi : wcapNat ≤ 2 ^ 64) (hL : ws.length = k)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) (mb + BitVec.ofNat 64 p1) ws ⋆
      region mb p1 ⋆ region ((mb + BitVec.ofNat 64 p1) + BitVec.ofNat 64 (4 * k))
        (wcapNat - p1 - 4 * k) ⋆ R) m) : (region mb wcapNat ⋆ R) m := by
  have hp1 : p1 ≤ wcapNat := Nat.le_trans (Nat.le_add_right p1 _) hfit
  have hsub : 4 * k ≤ wcapNat - p1 := Nat.le_sub_of_add_le (Nat.add_comm p1 _ ▸ hfit)
  have h1 := sep_mono (fun _ (ha : array (t := i32) (mb + BitVec.ofNat 64 p1) ws _) => by
    have hf : 4 * ws.length ≤ 2 ^ 64 := hL.symm ▸ Nat.le_trans (Nat.le_add_left _ p1)
      (Nat.le_trans hfit hwHi)
    simpa [Ty.bytes, Ty.size, i32, hL] using array_to_region (t := i32) hf ha)
    (by simp only [sep_assoc] at hm ⊢; exact hm)
  have h2 := wk_rmerge (a := mb + BitVec.ofNat 64 p1) (Nat.add_sub_of_le hsub).symm rfl
    ((Nat.add_sub_of_le hsub).symm ▸ Nat.le_trans (Nat.sub_le _ _) hwHi)
    (by rw [wk_bub (region mb p1)] at h1; exact h1)
  exact wk_rmerge (a := mb) (b := mb + BitVec.ofNat 64 p1) (Nat.add_sub_of_le hp1).symm rfl
    ((Nat.add_sub_of_le hp1).symm ▸ hwHi)
    (by rw [wk_bub (region (mb + BitVec.ofNat 64 p1) _)] at h2; exact h2)

private theorem uncarve_cert_and_work_tail {outWork inCnf in2 wcap memLen' : BitVec 64}
    {n cwordsNat : Nat} {inWs certWs outF offs1 s2 s3 s4 s5 s6 : List (BitVec 32)}
    {bs1 bs2 : List UInt8} {R : Mem 64 → Prop} {m5 : Mem 64} (hn : 1048576 ≤ n) (hfitW : n ≤ 2 ^ 64)
    (hwcapLo : 524288 ≤ wcap.toNat) (hwcapHi : wcap.toNat ≤ n - 524288)
    (hcwFit : 81920 + 4 * cwordsNat ≤ wcap.toNat) (hcertWsL : certWs.length = cwordsNat)
    (hinWsFit : 4 * inWs.length ≤ 2 ^ 64) (hinBytes : bytesOf (t := i32) inWs = bs1)
    (hlensF : WasmCnfSliceLens outF offs1 s2 s3 s4 s5 s6)
    (hm5 : (array (t := i32) inCnf inWs ⋆ array (t := i32) ((outWork + 524288#64) + 81920#64)
      certWs ⋆ WasmCnfWorkSlices outWork outF offs1 s2 s3 s4 s5 s6 ⋆
      (region (outWork + 524288#64) 81920 ⋆
        region (((outWork + 524288#64) + 81920#64) + BitVec.ofNat 64 (4 * cwordsNat))
          (wcap.toNat - 81920 - 4 * cwordsNat) ⋆ WasmVmCells (outWork + 458752#64)
          (outWork + 524288#64) memLen' wcap ⋆ WasmArenaPad outWork wcap n ⋆ bytes in2 bs2 ⋆ R))
      m5) : (bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ array (t := i32) outWork outF ⋆
        region (outWork + 65536#64) (n - 65536) ⋆ R) m5 := by
  let mb := outWork + 524288#64
  have hc2 := uncarve_wasm_arr32 (mb := mb) (wcapNat := wcap.toNat) (p1 := 81920) (k := cwordsNat)
    hcwFit (Nat.le_of_lt wcap.isLt) hcertWsL (R := WasmVmCells (outWork + 458752#64) mb memLen' wcap
      ⋆ WasmArenaPad outWork wcap n ⋆ WasmCnfWorkSlices outWork outF offs1 s2 s3 s4 s5 s6 ⋆
      array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) (by
      dsimp only [mb]; simp only [sep_assoc] at hm5 ⊢
      iterate 6 rw [wk_bub (array (t := i32) inCnf inWs)] at hm5
      iterate 4 rw [wk_bub (WasmCnfWorkSlices outWork outF offs1 s2 s3 s4 s5 s6)] at hm5
      exact hm5)
  have hmUncarve5 := uncarve_wasm_arena (work := outWork) (wcap := wcap) (v0 := mb) (v1 := memLen')
    (v2 := wcap) (n := n) (m := m5) hn hfitW hwcapLo hwcapHi (by
      simp only [sep_assoc] at hc2 ⊢; rwa [wk_bub (region mb wcap.toNat)] at hc2)
  have hmTail5 := collapse_wasm_cnf_work_tail (work := outWork) (n := n) (m := m5) hn hfitW hlensF
    (by simp only [sep_assoc] at hmUncarve5 ⊢
        rwa [wk_bub (region (outWork + 458752#64) (n - 458752))] at hmUncarve5)
  rw [array32_eq_bytes inCnf inWs hinWsFit, hinBytes] at hmTail5
  exact wk_rot2 (by simp only [sep_assoc] at hmTail5 ⊢; exact hmTail5)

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

private theorem mkDriverEnv_tail (Γ : Env) (scanSym copySym wasmSym : Sym)
    (TailAt : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64] → Prop)
    (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    mkDriverEnv Γ scanSym copySym wasmSym TailAt "wasm_cnf_tail" [i64, i64, i64, i64] [i64]
      xs m Q X = ∀ e₂, TailAt xs e₂ → wp Γ Q X e₂ m := by
  dsimp only [mkDriverEnv]
  simp only [show ("wasm_cnf_tail" == "wasm_cnf_scan_clauses") = false from rfl,
    show ("wasm_cnf_tail" == "wasm_cnf_copy_u32") = false from rfl,
    show ("wasm_cnf_tail" == "wasm_cnf_guest") = false from rfl,
    Bool.false_eq_true, ↓reduceIte, true_and, ↓reduceDIte]

private theorem wp_wasmCnfDriverRel {Γ : Env} {scanSym copySym wasmSym : Sym}
    {TailAt : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64] → Prop} {X : XPost}
    {rs : List Ty} {e₁ e₂ : Expr Val Cont rs}
    (hrel : WasmCnfDriverRel scanSym copySym wasmSym TailAt e₁ e₂) :
    ∀ {Q : Post rs} {m : Mem 64},
      wp (mkDriverEnv Γ scanSym copySym wasmSym TailAt) Q X e₁ m → wp Γ Q X e₂ m := by
  induction hrel with
  | ret _ => exact fun h => h
  | let_ _ _ ih => exact fun h => Op.wp_mono (fun r hr => ih r hr) h
  | load _ _ ih => rintro _ _ ⟨v, hv, cont⟩; exact ⟨v, hv, ih v cont⟩
  | store _ _ _ ih => rintro _ _ ⟨hs, cont⟩; exact ⟨hs, ih cont⟩
  | jnz _ _ _ iht ihe => rintro _ _ ⟨h1, h2⟩; exact ⟨fun hc => iht (h1 hc), fun hc => ihe (h2 hc)⟩
  | call_map _ _ _ hfg _ ih =>
    rintro _ _ ⟨P, E, hcall, hP, hE⟩
    rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨P, E, hcall, fun r m' hp => ih r (hP r m' hp), hE⟩
  | call_tail args e₂ htail =>
    rintro Q m ⟨P, E, hcall, hP, hE⟩
    rw [mkDriverEnv_tail] at hcall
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

private theorem wk_store_vm3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {vm v0 v1 v2 b w : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (WasmVmCells vm v0 v1 v2 ⋆ R) m)
    (hk : ∀ m', (WasmVmCells vm b w w ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm 0#64, .imm 8#64, ())) fun o0 => .let_ (Op.mk (.add i64)
      (.var vm, .var o0.1, ())) fun p0 => .store (t := i64) (.var b) (.var p0.1) (.let_ (Op.mk
      (.mul i64) (.imm 1#64, .imm 8#64, ())) fun o1 => .let_ (Op.mk (.add i64) (.var vm, .var o1.1,
      ())) fun p1 => .store (t := i64) (.var w) (.var p1.1) (.let_ (Op.mk (.mul i64) (.imm 2#64,
      .imm 8#64, ())) fun o2 => .let_ (Op.mk (.add i64) (.var vm, .var o2.1, ())) fun p2 =>
      .store (t := i64) (.var w) (.var p2.1) k))) m := by
  dsimp only [WasmVmCells] at hm
  have h0 : vm + 0#64 * 8#64 = vm := by simp
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_store rfl rfl (store_cell64 b
    (by dsimp only [Arg.val]; rw [h0]; simp only [sep_assoc] at hm ⊢; exact hm)) fun m1 hm1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_store rfl rfl (store_cell64 w (by
      dsimp only [Arg.val] at hm1 ⊢; rw [h0] at hm1
      rw [show vm + 1#64 * 8#64 = vm + 8#64 from rfl]; rw [wk_bub] at hm1; exact hm1)) fun m2 hm2 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_store rfl rfl (store_cell64 w (by
      dsimp only [Arg.val] at hm2 ⊢; rw [show vm + 1#64 * 8#64 = vm + 8#64 from rfl] at hm2
      rw [show vm + 2#64 * 8#64 = vm + 16#64 from rfl]
      rw [wk_bub (cell64 (vm + 8#64) w), wk_bub (cell64 (vm + 8#64) w),
        wk_bub (cell64 vm b)] at hm2; exact hm2)) fun m3 hm3 =>
    hk m3 (by
      dsimp only [Arg.val] at hm3; rw [show vm + 2#64 * 8#64 = vm + 16#64 from rfl] at hm3
      dsimp only [WasmVmCells]; simp only [sep_assoc] at hm3 ⊢
      iterate 2 rw [wk_bub (cell64 (vm + 16#64) w)] at hm3
      exact hm3)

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
  have hScanD : (mkDriverEnv Γ scanSym copySym wasmSym TailAt).Has "wasm_cnf_scan_clauses"
      wasmCnfScanClausesSpec := hScan
  have hCopyD : (mkDriverEnv Γ scanSym copySym wasmSym TailAt).Has "wasm_cnf_copy_u32"
      wasmCnfCopySpec := hCopy
  have hWasmD : (mkDriverEnv Γ scanSym copySym wasmSym TailAt).Has "wasm_cnf_guest"
      wasmCnfExternSpec := hWasm
  generalize hΓd : mkDriverEnv Γ scanSym copySym wasmSym TailAt = Γd at hScanD hCopyD hWasmD ⊢
  show wp Γd Q X (@wasm_cnf_bytes_driver_body Val Cont (inCnf, len1, in2, len2, outWork, n, ())) mem
  dsimp only [wasm_cnf_bytes_driver_body]
  have r0 : wp Γd Q X (.ret (.imm 0#64, ())) mem := head_wp_ret rfl (onRet0 mem hm)
  refine head_wp_and rfl rfl <| wk_cmp (fun _ => r0) fun halign => wk_cmp (fun _ => r0) fun hge16 =>
    wk_cmp (fun _ => r0) fun hle64k => wk_cmp (fun _ => r0) fun hn1M => ?_
  have hmod4 := toNat_mod4_of_and3 len1 (wk_eq_of_ne_false halign)
  have hlen1Ge16 : 16 ≤ len1.toNat := Nat.le_of_not_lt (of_decide_eq_false hge16)
  have hlen1Le64k : len1.toNat ≤ 65536 := Nat.le_of_not_lt (of_decide_eq_false hle64k)
  have hnGe1M : 1048576 ≤ n.toNat := Nat.le_of_not_lt (of_decide_eq_false hn1M)
  have hnFit : n.toNat ≤ 2 ^ 64 := Nat.le_of_lt n.isLt; have hshr2 := toNat_shr2 len1
  obtain ⟨inWs, hinWsLen, hinBytes⟩ := exists_words32_flatMap (len1 >>> (2 : BitVec 64)).toNat bs1
    (by rw [← hlen1, hshr2]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod4)).symm)
  change bytesOf (t := i32) inWs = bs1 at hinBytes
  have hinWs4 : 4 ≤ inWs.length := hinWsLen ▸ hshr2 ▸ Nat.div_le_div_right (c := 4) hlen1Ge16
  have hinWs16k : inWs.length ≤ 16384 := hinWsLen ▸ hshr2 ▸ Nat.div_le_div_right (c := 4) hlen1Le64k
  have hinWsFit : 4 * inWs.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 4 hinWs16k) (by decide)
  obtain ⟨out0, offs0, s2, s3, s4, s5, s6, hlens0, hmCarved⟩ := carve_wasm_cnf_work
    (work := outWork) (n := n.toNat) (m := mem) hnGe1M hnFit
    (R := bytes inCnf bs1 ⋆ bytes in2 bs2 ⋆ R) (by
      simp only [sep_assoc] at hm ⊢; rwa [wk_bub (bytes in2 bs2), wk_bub (bytes inCnf bs1)] at hm)
  rw [← hinBytes, ← array32_eq_bytes inCnf inWs hinWsFit] at hmCarved
  let R_s26 := array (t := i32) (outWork + 131072#64) s2 ⋆ array (t := i32) (outWork + 196608#64) s3
    ⋆ array (t := i32) (outWork + 262144#64) s4 ⋆ array (t := i32) (outWork + 327680#64) s5 ⋆
    array (t := i32) (outWork + 393216#64) s6 ⋆ region (outWork + 458752#64) (n.toNat - 458752) ⋆
    bytes in2 bs2 ⋆ R
  refine head_wp_lshr rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_call rfl
    (hScanD (inCnf, len1 >>> (2 : BitVec 64), outWork + 65536#64, 16384#64, ()) mem _ X
      ⟨inWs, offs0, array (t := i32) outWork out0 ⋆ R_s26, by
          dsimp only [R_s26]; dsimp only [WasmCnfWorkSlices] at hmCarved
          simp only [sep_assoc] at hmCarved ⊢
          rw [wk_bub (array (t := i32) outWork out0) (array (t := i32) (outWork + 65536#64) offs0)]
            at hmCarved
          iterate 8 rw [wk_bub (array (t := i32) inCnf inWs)]
          exact hmCarved,
        hinWsLen.symm, hlens0.2.1.symm, Nat.lt_of_le_of_lt hinWs16k (by decide),
        by rw [hlens0.2.1]; decide, ?_⟩)
  intro rScan offs1 m1 hoffs1L hrScan01 hm1 hscanOk; dsimp only
  refine wk_cmp (fun _ => head_wp_ret rfl ?_) fun hrNe0 => ?_
  · have hlens1 : WasmCnfSliceLens out0 offs1 s2 s3 s4 s5 s6 :=
      ⟨hlens0.1, hoffs1L.trans hlens0.2.1, hlens0.2.2⟩
    have hmReg := collapse_wasm_cnf_work_all (n := n.toNat) (m := m1) hnGe1M hnFit hlens1
      (R := array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) (by
        dsimp only [R_s26] at hm1; dsimp only [WasmCnfWorkSlices]; simp only [sep_assoc] at hm1 ⊢
        iterate 8 rw [wk_bub (array (t := i32) inCnf inWs)] at hm1
        rwa [wk_bub (array (t := i32) (outWork + 65536#64) offs1)] at hm1)
    rw [array32_eq_bytes inCnf inWs hinWsFit, hinBytes] at hmReg
    exact onRet0 m1 (by simp only [sep_assoc] at hmReg ⊢
                        iterate 2 rw [wk_bub (region outWork n.toNat)] at hmReg
                        exact hmReg)
  have hrScan1 : rScan = 1#64 := by
    rcases hrScan01 with rfl | rfl; simp [CmpOp.evalBits] at hrNe0; rfl
  obtain ⟨_, hmagic, hnv8192, hnclsCap, htot4, htotCs, htotCap, inCls, hscanRel⟩ := hscanOk hrScan1
  let inNv := (inWs.getD 1 0#32).toNat
  have hinDec : Cnf1Decoded inWs inNv inCls := ⟨hinWs4, hmagic, rfl,
    Nat.lt_of_le_of_lt hnv8192 (by decide), htot4, htotCs, offs1.take (inWs.getD 2 0#32).toNat,
    List.length_take_of_le (by rw [hoffs1L, hlens0.2.1]; exact hnclsCap),
    scanClausesRel_take_self htotCs hscanRel⟩
  refine wk_ld32 (by rwa [sep_assoc] at hm1) (show (3#64).toNat = 3 from rfl)
    (Nat.lt_of_lt_of_le (by decide) hinWs4) <| head_wp_zext rfl (by decide) ?_
  let totWBv := BitVec.setWidth 64 (inWs[3]'(Nat.lt_of_lt_of_le (by decide) hinWs4))
  have htotWBvNat : totWBv.toNat = (inWs.getD 3 0#32).toNat := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 inWs 3 (Nat.lt_of_lt_of_le (by decide) hinWs4)]
  have htotIn : totWBv.toNat ≤ inWs.length := htotWBvNat.symm ▸ htotCs
  refine head_wp_call rfl (hCopyD (outWork, inCnf, totWBv, ()) m1 _ X
    ⟨out0, inWs, array (t := i32) (outWork + 65536#64) offs1 ⋆ R_s26, by
        simp only [sep_assoc] at hm1 ⊢
        rwa [wk_bub (array (t := i32) (outWork + 65536#64) offs1),
          wk_bub (array (t := i32) inCnf inWs)] at hm1,
      by rw [htotWBvNat, hlens0.1]; exact htotCap, htotIn, by rw [hlens0.1]; decide,
      Nat.lt_of_le_of_lt hinWs16k (by decide), ?_⟩)
  intro out1 m2 hout1L htk1 _ hm2; dsimp only [R_s26] at hm2
  have hout1L16 : out1.length = 16384 := hout1L.trans hlens0.1; rw [htotWBvNat] at htk1
  have hout1Dec := cnf1Decoded_of_copy hinDec hout1L16 hinWs16k htk1
  have hlens2 : WasmCnfSliceLens out1 offs1 s2 s3 s4 s5 s6 :=
    ⟨hout1L16, hoffs1L.trans hlens0.2.1, hlens0.2.2⟩
  have retFallback1 : ∀ mF, (WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
      region (outWork + 458752#64) (n.toNat - 458752) ⋆ (array (t := i32) inCnf inWs ⋆
      bytes in2 bs2 ⋆ R)) mF → Q (1#64, ()) mF := fun mF hmF => by
    have htail := collapse_wasm_cnf_work_tail hnGe1M hnFit hlens2 hmF
    rw [array32_eq_bytes inCnf inWs hinWsFit, hinBytes] at htail
    exact onFallback1 mF inWs out1 inNv inCls hnGe1M hinBytes hout1L16 hinDec hout1Dec
      (wk_rot2 (by simp only [sep_assoc] at htail ⊢; exact htail))
  have hm2_ws : (WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
      region (outWork + 458752#64) (n.toNat - 458752) ⋆ (array (t := i32) inCnf inWs ⋆
      bytes in2 bs2 ⋆ R)) m2 := by
    dsimp only [WasmCnfWorkSlices]; simp only [sep_assoc] at hm2 ⊢
    iterate 7 rw [wk_bub (array (t := i32) inCnf inWs)] at hm2
    exact hm2
  let wcap := (n - 524288#64) &&& (~~~65535#64)
  refine head_wp_sub rfl rfl <| head_wp_not_bits rfl <| head_wp_and rfl rfl <|
    wk_cmp (fun _ => head_wp_ret rfl (retFallback1 m2 hm2_ws)) fun hwLo =>
    wk_cmp (fun _ => head_wp_ret rfl (retFallback1 m2 hm2_ws)) fun hwHi => ?_
  have hwcapLo : 524288 ≤ wcap.toNat := Nat.le_of_not_lt (of_decide_eq_false hwLo)
  have hwcapLe : wcap.toNat ≤ n.toNat - 524288 := by
    dsimp only [wcap]; rw [BitVec.toNat_and, bv64_sub_toNat n 524288#64
      (Nat.le_trans (by decide : 524288 ≤ 1048576) hnGe1M)]; exact Nat.and_le_left
  let R_work := WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
    array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R
  obtain ⟨v0, v1, v2, hmArena⟩ := carve_wasm_arena (work := outWork) (wcap := wcap) (n := n.toNat)
    (m := m2) hnGe1M hnFit hwcapLo hwcapLe (R := R_work) (by
      dsimp only [R_work]; simp only [sep_assoc] at hm2_ws ⊢
      rwa [wk_bub (WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6)] at hm2_ws)
  let vmCtx := outWork + 458752#64; let memBase := outWork + 524288#64
  obtain ⟨wIn0, hwIn0L, hmWinArr⟩ := carve_wasm_arr32 (mb := memBase) (wcapNat := wcap.toNat)
    (p1 := 16384) (k := 16384) (m := m2) (Nat.le_trans (by decide : 81920 ≤ 524288) hwcapLo)
    (Nat.le_of_lt wcap.isLt) (R := WasmVmCells vmCtx v0 v1 v2 ⋆
      WasmArenaPad outWork wcap n.toNat ⋆ R_work) (by
        simp only [sep_assoc] at hmArena ⊢; rwa [wk_bub (WasmVmCells vmCtx v0 v1 v2)] at hmArena)
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| wk_store_vm3 (show (WasmVmCells vmCtx v0 v1
      v2 ⋆ (array (t := i32) (memBase + 16384#64) wIn0 ⋆ region memBase 16384 ⋆
        region ((memBase + 16384#64) + 65536#64) (wcap.toNat - 16384 - 65536) ⋆
        WasmArenaPad outWork wcap n.toNat ⋆ R_work)) m2 by
    simp only [sep_assoc] at hmWinArr ⊢
    rwa [wk_bub (region ((memBase + 16384#64) + 65536#64) _), wk_bub (region memBase 16384),
      wk_bub (array (t := i32) (memBase + 16384#64) wIn0)] at hmWinArr) fun m2c hm2c =>
    head_wp_add rfl rfl ?_
  let R_host : Mem 64 → Prop := WasmArenaPad outWork wcap n.toNat ⋆
    WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆ array (t := i32) inCnf inWs ⋆
    bytes in2 bs2 ⋆ R
  refine head_wp_call rfl (hCopyD (memBase + 16384#64, inCnf, totWBv, ()) m2c _ X
    ⟨wIn0, inWs, region memBase 16384 ⋆ region ((memBase + 16384#64) + 65536#64)
      (wcap.toNat - 16384 - 65536) ⋆ WasmVmCells vmCtx memBase wcap wcap ⋆
      WasmArenaPad outWork wcap n.toNat ⋆ WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
      bytes in2 bs2 ⋆ R, by
        dsimp only [Arg.val, R_work, vmCtx, memBase, wcap] at hm2c ⊢
        simp only [sep_assoc] at hm2c ⊢
        iterate 3 rw [wk_bub (WasmVmCells _ _ _ _)] at hm2c
        iterate 5 rw [wk_bub (array (t := i32) inCnf inWs)]
        exact hm2c,
      by rw [hwIn0L, htotWBvNat]; exact htotCap, htotIn, by rw [hwIn0L]; decide,
      Nat.lt_of_le_of_lt hinWs16k (by decide), ?_⟩)
  intro wIn1 m3 hwIn1L _ _ hm3
  have hwMerged := uncarve_wasm_arr32 (mb := memBase) (wcapNat := wcap.toNat) (p1 := 16384)
    (k := 16384) (m := m3) (Nat.le_trans (by decide : 81920 ≤ 524288) hwcapLo)
    (Nat.le_of_lt wcap.isLt) (hwIn1L.trans hwIn0L) (R := WasmVmCells vmCtx memBase wcap wcap ⋆
      R_host) (by dsimp only [R_host]; simp only [sep_assoc] at hm3 ⊢
                  iterate 5 rw [wk_bub (array (t := i32) inCnf inWs)] at hm3
                  exact hm3)
  have hWmem3 : WasmMemInv true vmCtx memBase wcap wcap R_host m3 := by
    unfold WasmMemInv; simp only [↓reduceIte]; refine ⟨Nat.le_refl _, ?_⟩
    dsimp only [WasmVmCells] at hwMerged; simp only [sep_assoc] at hwMerged ⊢
    iterate 3 rw [wk_bub (region memBase wcap.toNat)] at hwMerged
    exact hwMerged
  refine head_wp_call rfl (hWasmD (vmCtx, 80000000#64, 16384#32, 81920#32, 131072#32, ()) m3 _ X
    ⟨memBase, wcap, wcap, R_host, hWmem3, ?_⟩)
  rintro ⟨wSt, wRem, wLen, ⟨⟩⟩ m4 ⟨_, _, memLen', _, hWmem4⟩
  clear hm hmCarved hm1 hm2 hmArena hmWinArr hm2c hm3 hwMerged hWmem3 hScan hCopy hWasm hScanD
    hCopyD hWasmD
  unfold WasmMemInv at hWmem4; simp only [↓reduceIte] at hWmem4; rcases hWmem4 with ⟨_, hFrame4⟩
  have hFrame4_vm : (WasmVmCells vmCtx memBase memLen' wcap ⋆ region memBase wcap.toNat ⋆
      WasmArenaPad outWork wcap n.toNat ⋆ WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆
      array (t := i32) inCnf inWs ⋆ bytes in2 bs2 ⋆ R) m4 := by
    dsimp only [R_host] at hFrame4; dsimp only [WasmVmCells]; simp only [sep_assoc] at hFrame4 ⊢
    exact hFrame4
  have retWasmFallback : wp Γd Q X (.ret (.imm 1#64, ())) m4 := head_wp_ret rfl <| retFallback1 m4
    (by have hmU := uncarve_wasm_arena (work := outWork) (wcap := wcap) (v0 := memBase)
          (v1 := memLen') (v2 := wcap) (n := n.toNat) (m := m4) hnGe1M hnFit hwcapLo hwcapLe
          (by simp only [sep_assoc] at hFrame4_vm ⊢; exact hFrame4_vm)
        simp only [sep_assoc] at hmU ⊢
        rwa [wk_bub (region (outWork + 458752#64) (n.toNat - 458752))] at hmU)
  dsimp only
  refine wk_cmp (fun _ => retWasmFallback) fun _ => wk_cmp (fun _ => retWasmFallback) fun _ =>
    wk_cmp (fun _ => retWasmFallback) fun hwLe128k => head_wp_and rfl rfl <|
    wk_cmp (fun _ => retWasmFallback) fun hwAl => ?_
  have hwMod4 := toNat_mod4_of_and3_u32 wLen (wk_eq_of_ne_false hwAl)
  have hwLe128 : wLen.toNat ≤ 131072 := Nat.le_of_not_lt (of_decide_eq_false hwLe128k)
  let cwordsNat := (wLen >>> (2 : BitVec 32)).toNat
  have hcw4 : 4 * cwordsNat = wLen.toNat := (congrArg (4 * ·) (toNat_shr2_u32 wLen)).trans
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hwMod4))
  have hcwFit : 81920 + 4 * cwordsNat ≤ wcap.toNat := Nat.le_trans (Nat.add_le_add_left
    (hcw4.symm ▸ hwLe128) 81920) (Nat.le_trans (by decide : 81920 + 131072 ≤ 524288) hwcapLo)
  obtain ⟨certWs, hcertWsL, hmCertArr⟩ := carve_wasm_arr32 (mb := memBase) (wcapNat := wcap.toNat)
    (p1 := 81920) (k := cwordsNat) (m := m4) hcwFit (Nat.le_of_lt wcap.isLt)
    (R := WasmVmCells vmCtx memBase memLen' wcap ⋆ WasmArenaPad outWork wcap n.toNat ⋆
      WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6 ⋆ array (t := i32) inCnf inWs ⋆
      bytes in2 bs2 ⋆ R) (by
        simp only [sep_assoc] at hFrame4_vm ⊢
        rwa [wk_bub (WasmVmCells vmCtx memBase memLen' wcap)] at hFrame4_vm)
  let R_tail : Mem 64 → Prop := region memBase 81920 ⋆ region ((memBase + 81920#64) +
    BitVec.ofNat 64 (4 * cwordsNat)) (wcap.toNat - 81920 - 4 * cwordsNat) ⋆ WasmVmCells vmCtx
    memBase memLen' wcap ⋆ WasmArenaPad outWork wcap n.toNat ⋆ bytes in2 bs2 ⋆ R
  have hTailD : Env.Has Γd "wasm_cnf_tail" (fun (xs : Tup Val [i64, i64, i64, i64]) m P E =>
      ∀ e₂, TailAt xs e₂ → wp Γ P E e₂ m) := fun xs m P E h =>
    hΓd ▸ (mkDriverEnv_tail Γ scanSym copySym wasmSym TailAt xs m P E).mpr h
  have hcert32 : certWs.length < 2 ^ 32 := hcertWsL.symm ▸ Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (hcw4.symm ▸ hwLe128)) (by decide)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_lshr rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_call_ret rfl rfl (hTailD (inCnf, memBase + 81920#64,
      BitVec.setWidth 64 (wLen >>> (2 : BitVec 32)), outWork, ()) m4 _ X fun e₂ htail =>
      wp_mono (fun ⟨r0, ⟨⟩⟩ _ hr => hr) (fun _ _ _ _ hx => hx) e₂ m4 (onTail htail
        { hn1M := hnGe1M, inWs, certWs, out1, offs1, s2, s3, s4, s5, s6, inNv, inCls, R_tail
          hinBytes, hinWsLe := hinWs16k, hnv8192, hcwords := by rw [bv_setWidth64_toNat, hcertWsL]
          hcert32, hlens2, hinDec, hscanRel
          hm4 := by dsimp only [R_tail]; simp only [sep_assoc] at hmCertArr ⊢
                    iterate 6 rw [wk_bub (array (t := i32) inCnf inWs)]
                    iterate 4 rw [wk_bub (WasmCnfWorkSlices outWork out1 offs1 s2 s3 s4 s5 s6)]
                    exact hmCertArr
          finishOut := fun hlF hm5 => uncarve_cert_and_work_tail hnGe1M hnFit hwcapLo hwcapLe
            hcwFit hcertWsL hinWsFit hinBytes hlF hm5
          finishFull := fun hlF hm5 => collapse_wasm_cnf_out_and_tail hnGe1M hnFit hlF.1
            (uncarve_cert_and_work_tail hnGe1M hnFit hwcapLo hwcapLe hcwFit hcertWsL hinWsFit
              hinBytes hlF hm5) }))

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
