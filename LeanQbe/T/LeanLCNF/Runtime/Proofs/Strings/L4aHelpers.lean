/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.Bytes

/-!
# Shared `Strings` L4a Helpers (`Runtime.Proofs.Strings.L4aHelpers`)

Provides:
1. `@[c0_load]` / `@[c0_store]` offset/byte-slice bridges over `Runtime.Proofs.Lib.Containers`
   and `bytes_to_region` (used by `L4a` leaves and re-exported by `LcnfC0StringsProof1` shell).
2. Shared bit-mask, UTF-8 counting, string-payload/layout (`strRest`, `str_load_sz`,
   `strObj_expose_bytes`), and `List` update helpers used across `L4a` leaf proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. `@[c0_load]` / `@[c0_store]` Bridges & Region Helpers -/

@[c0_load] public theorem r2b_c0_load_cell64_add24 {a v : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 (a + 24#64) v ⋆ R) m) : loadVal m i64 (a + 24#64) = some v :=
  loadVal_cell64 h

@[c0_store] public theorem r2b_c0_store_cell64_add24 {a v0 : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 (a + 24#64) v0 ⋆ R) m) :
    storeOk m i64 (a + 24#64) ∧ (cell64 (a + 24#64) v ⋆ R) (storeMem m i64 (a + 24#64) v) :=
  store_cell64 v h

@[c0_load] public theorem r2b_c0_load_array64_add8_mul8 {a i : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 8#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 8#64 + 8#64 * i) = some xs[i.toNat] := by
  rw [bv64_8mul_eq_ofNat]
  exact loadVal_array64 hi h

@[c0_store] public theorem r2b_c0_store_array64_add8_mul8 {a i : BitVec 64}
    {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 8#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 8#64 + 8#64 * i) ∧
      (array64 (a + 8#64) (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 8#64 + 8#64 * i) v) := by
  rw [bv64_8mul_eq_ofNat]
  exact store_array64 v hi h

@[c0_load] public theorem r2b_c0_load_array64_add16_mul8 {a i : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 16#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 16#64 + 8#64 * i) = some xs[i.toNat] := by
  rw [bv64_8mul_eq_ofNat]
  exact loadVal_array64 hi h

@[c0_store] public theorem r2b_c0_store_array64_add16_mul8 {a i : BitVec 64}
    {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array64 (a + 16#64) xs ⋆ R) m) (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 16#64 + 8#64 * i) ∧
      (array64 (a + 16#64) (xs.set i.toNat v) ⋆ R)
        (storeMem m i64 (a + 16#64 + 8#64 * i) v) := by
  rw [bv64_8mul_eq_ofNat]
  exact store_array64 v hi h

@[c0_load] public theorem r2b_c0_load_bytes_add32 {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes (a + 32#64) bs ⋆ R) m)
    (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + 32#64 + i) = some (BitVec.ofNat 8 bs[i.toNat].toNat) :=
  r2_load_bytes_bv h hi hlen

@[c0_store] public theorem r2b_c0_store_bytes_add32 {a i : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes (a + 32#64) bs ⋆ R) m) (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    storeOk m i8 (a + 32#64 + i) ∧
      (bytes (a + 32#64) (bs.set i.toNat (UInt8.ofNat v.toNat)) ⋆ R)
        (storeMem m i8 (a + 32#64 + i) v) :=
  store_bytes_at_bv v hi hlen h

@[c0_load] public theorem r2b_c0_load_bytes_bv_addk {a i k : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m)
    (hi : (i + k).toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i + k) = some (BitVec.ofNat 8 bs[(i + k).toNat].toNat) := by
  have ha : a + i + k = a + (i + k) := BitVec.add_assoc a i k
  rw [ha]
  exact r2_load_bytes_bv h hi hlen

@[c0_load] public theorem r2b_c0_load_bytes_head {a : BitVec 64} {b : UInt8} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a (b :: bs) ⋆ R) m)
    (hlen : (b :: bs).length ≤ 2 ^ 64) :
    loadVal m i8 a = some (BitVec.ofNat 8 b.toNat) := by
  have ha : a = a + 0#64 := (BitVec.add_zero a).symm
  rw [ha]
  exact r2_load_bytes_bv (a := a) (i := 0#64) h (by simp) hlen

@[c0_store] public theorem r2b_c0_store_bytes_single {a : BitVec 64} {b : UInt8} (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a [b] ⋆ R) m) :
    storeOk m i8 a ∧ (bytes a [UInt8.ofNat v.toNat] ⋆ R) (storeMem m i8 a v) := by
  have ha : a = a + 0#64 := (BitVec.add_zero a).symm
  rw [ha]
  simpa using store_bytes_at_bv (a := a) (i := 0#64) (bs := [b]) v (by simp) (by simp) h

public theorem bytes_to_region {a : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h : bytes a bs m) : region a bs.length m :=
  LeanQbe.T.bytes_to_region h

/-! ## 2. Shared BitVec, UTF-8, String-Layout, and List Helpers -/

public theorem bv8_zext_mask_eq (b : UInt8) (mask : Nat) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) &&& BitVec.ofNat 64 mask).toNat =
      b.toNat &&& mask := by
  have hblt : b.toNat < 256 := b.toBitVec.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.testBit_and]
  by_cases hi : i < 8
  · have h64 : i < 64 := by omega
    rw [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt (by omega), Nat.testBit_mod_two_pow]
    simp [h64]
  · have hpow : 256 ≤ 2 ^ i :=
      Nat.le_trans (by decide : 256 ≤ 2 ^ 8)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hbf : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (i := i) (by omega)
    rw [Nat.mod_eq_of_lt hblt]
    simp [hbf]

public theorem bv64_ushiftRight_sext1 (v : BitVec 64) :
    (v >>> BitVec.signExtend 64 1#32) = v >>> 1 := by
  have h1 : (BitVec.signExtend 64 1#32).toNat = 1 := rfl
  rw [BitVec.ushiftRight_eq', h1]

public theorem str_payload_lt_max (o : LcnfObj) (hc : StrCanon o) :
    (strPayload o).length < strMaxCap := by
  have hplen := strPayload_length hc
  rcases hc with ⟨_, _, _, _, _, _, _, _, hcap, _, _, _⟩
  unfold strMaxCap at *; omega

public theorem str_sz_sub1_eq (o : LcnfObj) (hc : StrCanon o) :
    BitVec.ofNat 64 ((strPayload o).length + 1) - (1 : BitVec 64) =
      BitVec.ofNat 64 (strPayload o).length := by
  have hmax : (strPayload o).length + 1 < 2 ^ 64 := by
    have := str_payload_lt_max o hc; unfold strMaxCap at this; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax,
      Nat.mod_eq_of_lt (by omega : (strPayload o).length < 2 ^ 64),
      show ((1 : BitVec 64)).toNat = 1 from rfl]
    omega
  · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax,
      show ((1 : BitVec 64)).toNat = 1 from rfl]
    omega

@[expose] public def strRest (o : LcnfObj) : Mem 64 → Prop :=
  cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 ((strPayload o).length + 1)) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
    bytes (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length) [(0 : UInt8)] ⋆
    region (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length + 1#64)
      (strAllocBytes o.cap - (32 + (strPayload o).length + 1))

public theorem strObj_eq_bytes_rest {o : LcnfObj} (hc : StrCanon o) :
    lcnfObjMem o = (bytes (o.addr + 32#64) (strPayload o) ⋆ strRest o) := by
  have hplen : (strPayload o).length = o.arrSize - 1 := strPayload_length hc
  have hdata : o.scalarData = strPayload o ++ [(0 : UInt8)] := str_scalarData_eq_payload_nul hc
  rcases hc with ⟨_, _, _, _, _, htag, ha1, hac, hcap, hsl, _, _⟩
  have htb : o.totalBytes = strAllocBytes o.cap := by
    unfold LcnfObj.totalBytes strAllocBytes; simp [htag, stringTag, arrayTag, sarrayTag]
  have hApp := bytes_append (o.addr + 32#64) (strPayload o) [(0 : UInt8)]
    (by simp only [List.length_singleton]; unfold strMaxCap at hcap; omega)
  have hPos : o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length + 1#64 =
      o.addr + BitVec.ofNat 64 (32 + o.scalarData.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hplen, hsl]
    omega
  rw [lcnfObjMem_string_eq htag, htb, ← hPos, hdata, hApp]
  rw [show o.arrSize = (strPayload o).length + 1 by omega,
    show 32 + (strPayload o ++ [(0 : UInt8)]).length =
      32 + (strPayload o).length + 1 by simp; omega]
  dsimp only [strRest]
  ac_rfl

public theorem str_load_sz {o : LcnfObj} (hc : StrCanon o) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8#64) = some (BitVec.ofNat 64 ((strPayload o).length + 1)) := by
  have hmE := lcnfObjMem_string_elim hc hm
  exact loadVal_cell64 (sep_cast hmE (by ac_rfl) :
    (cell64 (o.addr + 8#64) (BitVec.ofNat 64 ((strPayload o).length + 1)) ⋆
      (cell64 o.addr o.header ⋆ cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
        cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
        bytes (o.addr + 32#64) (strPayload o) ⋆
        bytes (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length) [(0 : UInt8)] ⋆
        region (o.addr + 32#64 + BitVec.ofNat 64 (strPayload o).length + 1#64)
          (strAllocBytes o.cap - (32 + (strPayload o).length + 1)) ⋆ R)) m)

public theorem strObj_expose_bytes {o : LcnfObj} (hc : StrCanon o)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    ∃ Rest : Mem 64 → Prop,
      (bytes (o.addr + 32#64) (strPayload o) ⋆ Rest) m ∧
      (∀ m', (bytes (o.addr + 32#64) (strPayload o) ⋆ Rest) m' → (lcnfObjMem o ⋆ R) m') := by
  rw [strObj_eq_bytes_rest hc] at hm ⊢
  refine ⟨strRest o ⋆ R, sep_cast hm (by ac_rfl), fun m' hm' => sep_cast hm' (by ac_rfl)⟩

public theorem bv_ofNat_add1_mod64 (len : Nat) (h : len < 2 ^ 64) :
    BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 ((len + 1) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h, Nat.mod_mod]

public theorem str_sub_mod_lt (a b : Nat) (ha : a < 2 ^ 64) (hb : b ≤ a) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b := by
  rw [BitVec.toNat_sub_of_le]
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    exact hb

public theorem utf8CountFrom_step {bs : List UInt8} {idx : Nat} (h : idx < bs.length) :
    utf8CountFrom bs idx = 1 + utf8CountFrom bs (idx + utf8DecodeStepAt bs idx) := by
  unfold utf8CountFrom
  conv => lhs; unfold utf8DecodeFrom
  rw [dite_eq_left h, List.length_cons, Nat.add_comm]

public theorem utf8CountFrom_end {bs : List UInt8} {idx : Nat} (h : ¬ idx < bs.length) :
    utf8CountFrom bs idx = 0 := by
  unfold utf8CountFrom
  conv => lhs; unfold utf8DecodeFrom
  rw [dite_eq_right h]; rfl

public theorem nodup_map_getElem_eq {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      f xs[i] = f xs[j] → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, j + 1, _, hj, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hj' : j < xs.length := by simp at hj; omega
    exact absurd ⟨xs[j], List.getElem_mem hj', h.symm⟩ hnd.1
  | _ :: xs, hnd, i + 1, 0, hi, _, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hi' : i < xs.length := by simp at hi; omega
    exact absurd ⟨xs[i], List.getElem_mem hi', h⟩ hnd.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact congrArg Nat.succ
      (nodup_map_getElem_eq f hnd.2 (by simp at hi; omega) (by simp at hj; omega) h)

public theorem list_set_eq_map_of_nodup {objs : List LcnfObj} {k : Nat} (hk : k < objs.length)
    (rObj : LcnfObj) (hnd : (objs.map LcnfObj.addr).Nodup) :
    objs.set k rObj = objs.map (fun o => if o.addr = objs[k].addr then rObj else o) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_set, List.getElem_map]
    split
    · next heq => subst heq; simp
    · next hne =>
      have hiLen : i < objs.length := by simp at hi2; exact hi2
      have hneAddr : objs[i].addr ≠ objs[k].addr := by
        intro ha; exact hne (nodup_map_getElem_eq LcnfObj.addr hnd hk hiLen ha.symm)
      simp [hneAddr]

public theorem eraseIdx_set_eq_self (xs : List LcnfObj) (k : Nat) (v : LcnfObj) :
    (xs.set k v).eraseIdx k = xs.eraseIdx k := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ,
    List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
