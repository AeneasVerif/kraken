/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Base Arithmetic, Wire-Bridge, & Low-Level Helper WP Proofs (`CoreVM.ProofsBase`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Pure byte/word/wire-format lemmas bridging `List UInt8` memory slices to `Lqb0.readWord64`,
   `InterpSpec.loadLE`, `InterpSpec.storeLE`, `InterpSpec.evalBinOp`, and
   `encodeU64LE`/`decodeU64LE`.
2. FrameCalc WP proofs for the 8 leaf C0 helpers:
   `lqb0_load_le`, `lqb0_store_le`, `lqb0_copy_bytes`, `lqb0_zero_bytes`,
   `lqb0_copy_u64s`, `lqb0_zero_u64s`, `lqb0_eval_binop`, and `lqb0_mem_width`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

/-! ## 1. Pure List, Byte, `loadLE` / `storeLE`, & `readWord64` Bridge Lemmas -/

public section

theorem bytesToNats_length (bs : List UInt8) : (bytesToNats bs).length = bs.length := by
  simp [bytesToNats]

theorem bytesToNats_lt256 (bs : List UInt8) : ∀ b ∈ bytesToNats bs, b < 256 := by
  intro b hb
  simp only [bytesToNats, List.mem_map] at hb
  rcases hb with ⟨u, _, rfl⟩
  exact u.toNat_lt

theorem nthNat_eq_getElem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    nthNat xs i = xs[i]'hi := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem nthNat_bytesToNats {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    nthNat (bytesToNats bs) i = bs[i].toNat := by
  rw [nthNat_eq_getElem (by rw [bytesToNats_length]; exact hi)]
  simp [bytesToNats]

theorem setNat_eq_set {xs : List Nat} {i v : Nat} :
    setNat xs i v = xs.set i v := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setNat, List.set, ih]

theorem setNat_length' (xs : List Nat) (i v : Nat) : (setNat xs i v).length = xs.length := by
  rw [setNat_eq_set, List.length_set]

theorem nthNat_setNat_self {xs : List Nat} {i v : Nat} (hi : i < xs.length) :
    nthNat (setNat xs i v) i = v := by
  rw [setNat_eq_set, nthNat_eq_getElem (by simp [hi]), List.getElem_set_self]

theorem nthNat_setNat_ne {xs : List Nat} {i j v : Nat} (hne : i ≠ j) :
    nthNat (setNat xs i v) j = nthNat xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k => exact ih (fun h => hne (congrArg Nat.succ h))

theorem setNat_bytesToNats (bs : List UInt8) (i : Nat) (b : UInt8) :
    bytesToNats (bs.set i b) = setNat (bytesToNats bs) i b.toNat := by
  rw [setNat_eq_set]
  simp [bytesToNats, List.map_set]

theorem loadLE_lt (mem : List Nat) (addr k : Nat) : loadLE mem addr k < 2 ^ (8 * k) := by
  induction k generalizing addr with
  | zero => simp [loadLE]
  | succ k ih =>
    simp only [loadLE]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hb : nthNat mem addr % 256 < 256 := Nat.mod_lt _ (by decide)
    have hrest := ih (addr + 1)
    omega

theorem loadLE_succ_right (mem : List Nat) (addr k : Nat) :
    loadLE mem addr (k + 1) =
      loadLE mem addr k + 2 ^ (8 * k) * (nthNat mem (addr + k) % 256) := by
  induction k generalizing addr with
  | zero => simp [loadLE]
  | succ k ih =>
    conv => lhs; unfold loadLE
    conv => rhs; lhs; unfold loadLE
    rw [ih (addr + 1)]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hidx : addr + 1 + k = addr + (k + 1) := by omega
    rw [hidx, hpow, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

theorem storeLE_length (mem : List Nat) (addr val k : Nat) :
    (storeLE mem addr val k).length = mem.length := by
  induction k generalizing mem addr val with
  | zero => rfl
  | succ k ih => simp [storeLE, ih, setNat_length']

theorem storeLE_succ_right (mem : List Nat) (addr val k : Nat) :
    storeLE mem addr val (k + 1) =
      setNat (storeLE mem addr val k) (addr + k) ((val / 2 ^ (8 * k)) % 256) := by
  induction k generalizing mem addr val with
  | zero => simp [storeLE]
  | succ k ih =>
    conv => lhs; unfold storeLE
    conv => rhs; arg 1; unfold storeLE
    rw [ih (setNat mem addr (val % 256)) (addr + 1) (val / 256)]
    have hidx : addr + 1 + k = addr + (k + 1) := by omega
    have hpow : 256 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hidx, Nat.div_div_eq_div_mul, hpow]

theorem loadLE_eq_littleEndian_take (mem : List Nat) (addr k : Nat) (h : addr + k ≤ mem.length) :
    loadLE mem addr k = littleEndianNat ((mem.drop addr).take k) := by
  induction k generalizing addr with
  | zero => simp [loadLE, littleEndianNat]
  | succ k ih =>
    have hlt : addr < mem.length := by omega
    have hdrop :
        (mem.drop addr).take (k + 1) = (mem[addr]'hlt) :: (mem.drop (addr + 1)).take k := by
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    rw [hdrop, littleEndianNat, loadLE, nthNat_eq_getElem hlt, ih (addr + 1) (by omega)]

private theorem littleEndianNat_append (xs ys : List Nat) :
    littleEndianNat (xs ++ ys) = littleEndianNat xs + 2 ^ (8 * xs.length) * littleEndianNat ys := by
  induction xs with
  | nil => simp [littleEndianNat]
  | cons x rest ih =>
    simp only [List.cons_append, littleEndianNat, List.length_cons, ih]
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem littleEndianNat_lt' (bs : List Nat) : littleEndianNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [littleEndianNat]
  | cons b rest ih =>
    simp only [littleEndianNat, List.length_cons]
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hb : b % 256 < 256 := Nat.mod_lt b (by decide)
    omega

/-- Reading 64-bit word `idx` from `encodeBytesU8 bs` equals `loadLE (bytesToNats bs) (8 * idx) 8`.
-/
theorem readWord64_encodeBytesU8 (bs : List UInt8) (idx : Nat) (h : 8 * idx + 8 ≤ bs.length) :
    readWord64 (encodeBytesU8 bs) idx = loadLE (bytesToNats bs) (8 * idx) 8 := by
  let ns := bytesToNats bs
  have hnsLen : ns.length = bs.length := bytesToNats_length bs
  have hsplit :
      ns = ns.take (8 * idx) ++ ((ns.drop (8 * idx)).take 8 ++ ns.drop (8 * idx + 8)) := by
    rw [← List.append_assoc]
    have h1 : (ns.drop (8 * idx)).take 8 ++ ns.drop (8 * idx + 8) = ns.drop (8 * idx) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [List.append_assoc, h1, List.take_append_drop]
  have hpreLen : (ns.take (8 * idx)).length = 8 * idx := List.length_take_of_le (by omega)
  have hmidLen : ((ns.drop (8 * idx)).take 8).length = 8 := by
    rw [List.length_take_of_le (by simp [hnsLen]; omega)]
  have hpreLt : littleEndianNat (ns.take (8 * idx)) < 2 ^ (64 * idx) := by
    have h1 := littleEndianNat_lt' (ns.take (8 * idx))
    rwa [hpreLen, show 8 * (8 * idx) = 64 * idx by omega] at h1
  have hmidLt : littleEndianNat ((ns.drop (8 * idx)).take 8) < u64Mod := by
    have h1 := littleEndianNat_lt' ((ns.drop (8 * idx)).take 8)
    rwa [hmidLen] at h1
  have hle : littleEndianNat ns =
      littleEndianNat (ns.take (8 * idx)) +
      2 ^ (64 * idx) * (littleEndianNat ((ns.drop (8 * idx)).take 8) +
        u64Mod * littleEndianNat (ns.drop (8 * idx + 8))) := by
    conv => lhs; rw [hsplit]
    rw [littleEndianNat_append, littleEndianNat_append, hpreLen, hmidLen,
      show 8 * (8 * idx) = 64 * idx by omega]
  have hpowEq : 2 ^ (8 * ns.length) =
      2 ^ (64 * idx) * (u64Mod * 2 ^ (8 * (ns.length - (8 * idx + 8)))) := by
    have hexp : 8 * ns.length = 64 * idx + (64 + 8 * (ns.length - (8 * idx + 8))) := by omega
    rw [hexp, Nat.pow_add, Nat.pow_add]
  unfold readWord64 encodeBytesU8 encodeBytesNat
  change (Nat.shiftRight (littleEndianNat ns + Nat.shiftLeft 1 (8 * ns.length)) (64 * idx)) %
      u64Mod = loadLE ns (8 * idx) 8
  rw [show Nat.shiftLeft 1 (8 * ns.length) = 1 <<< (8 * ns.length) from rfl,
    Nat.shiftLeft_eq, Nat.one_mul,
    show ∀ x y, Nat.shiftRight x y = x >>> y from fun _ _ => rfl,
    Nat.shiftRight_eq_div_pow, hle, hpowEq]
  have hcomb :
      littleEndianNat (ns.take (8 * idx)) +
        2 ^ (64 * idx) * (littleEndianNat ((ns.drop (8 * idx)).take 8) +
          u64Mod * littleEndianNat (ns.drop (8 * idx + 8))) +
        2 ^ (64 * idx) * (u64Mod * 2 ^ (8 * (ns.length - (8 * idx + 8)))) =
      littleEndianNat (ns.take (8 * idx)) +
        2 ^ (64 * idx) * (littleEndianNat ((ns.drop (8 * idx)).take 8) +
          u64Mod * (littleEndianNat (ns.drop (8 * idx + 8)) +
            2 ^ (8 * (ns.length - (8 * idx + 8))))) := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_assoc, ← Nat.mul_add]
  rw [hcomb, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hpreLt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmidLt,
    loadLE_eq_littleEndian_take ns (8 * idx) 8 (by omega)]

theorem loadLE_slice_eq {bs : List UInt8} {off len : Nat} (h : off + len ≤ bs.length) :
    loadLE (bytesToNats ((bs.drop off).take len)) 0 len = loadLE (bytesToNats bs) off len := by
  rw [loadLE_eq_littleEndian_take _ 0 len (by simp [bytesToNats_length]; omega),
    loadLE_eq_littleEndian_take _ off len (by rw [bytesToNats_length]; exact h)]
  simp only [bytesToNats, List.drop_zero, List.map_take, List.map_drop, List.take_take,
    Nat.min_self]

theorem encodeU64LE_length (v : Nat) : (encodeU64LE v).length = 8 := by
  simp [encodeU64LE]

theorem encodeCoreVmCfg_length (scrLen fuel workLen : Nat) :
    (encodeCoreVmCfg scrLen fuel workLen).length = 24 := by
  simp [encodeCoreVmCfg, encodeU64LE_length]

theorem decodeU64LE_encodeU64LE (v : Nat) : decodeU64LE (encodeU64LE v) = v % u64Mod := by
  unfold decodeU64LE encodeU64LE bytesToNats
  simp only [List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, loadLE, nthNat, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, show (0xFF : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, u64Mod]
  omega

theorem decodeU64LE_lt (bs : List UInt8) : decodeU64LE bs < u64Mod :=
  loadLE_lt (bytesToNats bs) 0 8

theorem decodeU64LE_of_storeLE {bs bs' : List UInt8} {val : Nat}
    (hlen : bs.length = 8)
    (hst : bytesToNats bs' = storeLE (bytesToNats bs) 0 val 8) :
    decodeU64LE bs' = val % u64Mod := by
  unfold decodeU64LE
  rw [hst]
  have hns : (bytesToNats bs).length = 8 := by rw [bytesToNats_length, hlen]
  have hb : ∀ k, k < 8 →
      nthNat (storeLE (bytesToNats bs) 0 val 8) k = (val / 2 ^ (8 * k)) % 256 := by
    intro k hk
    have hstep : ∀ m, k < m → m ≤ 8 →
        nthNat (storeLE (bytesToNats bs) 0 val m) k = (val / 2 ^ (8 * k)) % 256 := by
      intro m hkm hm8
      induction m with
      | zero => omega
      | succ m ih =>
        rw [storeLE_succ_right, Nat.zero_add]
        by_cases hkeq : k = m
        · subst hkeq
          exact nthNat_setNat_self (by rw [storeLE_length, hns]; omega)
        · rw [nthNat_setNat_ne (by omega)]
          exact ih (by omega) (by omega)
    exact hstep 8 hk (Nat.le_refl 8)
  have hlt : ∀ k, k < 8 → (val / 2 ^ (8 * k)) % 256 < 256 := fun _ _ => Nat.mod_lt _ (by decide)
  simp only [loadLE, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide),
    Nat.mod_eq_of_lt (hlt 0 (by decide)), Nat.mod_eq_of_lt (hlt 1 (by decide)),
    Nat.mod_eq_of_lt (hlt 2 (by decide)), Nat.mod_eq_of_lt (hlt 3 (by decide)),
    Nat.mod_eq_of_lt (hlt 4 (by decide)), Nat.mod_eq_of_lt (hlt 5 (by decide)),
    Nat.mod_eq_of_lt (hlt 6 (by decide)), Nat.mod_eq_of_lt (hlt 7 (by decide)), u64Mod]
  omega

theorem sizedBytesLen?_encodeBytesU8_none {bs : List UInt8} (hge : maxArenaLen ≤ bs.length) :
    sizedBytesLen? (encodeBytesU8 bs) = none := by
  cases h : sizedBytesLen? (encodeBytesU8 bs) with
  | none => rfl
  | some L =>
    exfalso
    obtain ⟨hLlt, hsh⟩ := sizedBytesLen?_eq_some_iff.mp h
    unfold encodeBytesU8 encodeBytesNat at hsh
    rw [show Nat.shiftLeft 1 (8 * (bytesToNats bs).length) = 1 <<< (8 * (bytesToNats bs).length)
      from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      show ∀ x y, Nat.shiftRight x y = x >>> y from fun _ _ => rfl,
      Nat.shiftRight_eq_div_pow, bytesToNats_length] at hsh
    have hge8 : 8 * L + 8 ≤ 8 * bs.length := by dsimp only [maxArenaLen] at hge; omega
    have hpowLe : 2 ^ (8 * L) * 256 ≤ 2 ^ (8 * bs.length) := by
      have h1 : 2 ^ (8 * L + 8) ≤ 2 ^ (8 * bs.length) := Nat.pow_le_pow_right (by decide) hge8
      rwa [Nat.pow_add] at h1
    have hdiv : 256 ≤ (littleEndianNat (bytesToNats bs) + 2 ^ (8 * bs.length)) / 2 ^ (8 * L) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    omega

theorem nat_shl_or_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem toBytes_1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv : (UInt8.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  have h := FC.toBytes_ofInt_ofBytes_eq 1 [UInt8.ofNat v.toNat] rfl
  rwa [show (8 * 1 : Nat) = 8 from rfl, FC.ofInt_ofBytes_singleton, hv] at h

theorem drop_take_1_getElem {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

theorem sep_eq_target_l {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

theorem sep_eq_target_l2 {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {B R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ B ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ B ⋆ R) m := heq ▸ hm

theorem list_take_set_drop {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    xs.take i ++ [v] ++ xs.drop (i + 1) = xs.set i v := by
  simp [List.set_eq_take_append_cons_drop, hi]

theorem list_write_prefix_step {α : Type} (dst src : List α) (i : Nat)
    (hi : i < src.length) :
    let cur := src.take i ++ dst.drop i
    cur.take i ++ [src[i]] ++ cur.drop (i + 1) = src.take (i + 1) ++ dst.drop (i + 1) := by
  intro cur
  have hlen : (src.take i).length = i := List.length_take_of_le (by omega)
  have htk : cur.take i = src.take i := List.take_left' hlen
  have hdp : cur.drop (i + 1) = dst.drop (i + 1) := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' hlen, List.drop_drop]
  rw [htk, hdp, List.take_succ_eq_append_getElem hi, List.append_assoc]

theorem list_zero_prefix_step {α : Type} (dst : List α) (z : α) (i : Nat) :
    let cur := List.replicate i z ++ dst.drop i
    cur.take i ++ [z] ++ cur.drop (i + 1) = List.replicate (i + 1) z ++ dst.drop (i + 1) := by
  intro cur
  have hlen : (List.replicate i z).length = i := List.length_replicate
  have htk : cur.take i = List.replicate i z := List.take_left' hlen
  have hdp : cur.drop (i + 1) = dst.drop (i + 1) := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' hlen, List.drop_drop]
  rw [htk, hdp, List.replicate_succ', List.append_assoc]

/-! ## 2. FrameCalc WP Proofs for Leaf Helpers (`lqb0_load_le` .. `lqb0_mem_width`) -/

theorem lqb0_load_le_wp (Γ : Env) :
    ∀ xs m Q X, lqb0LoadLeSpec xs m Q X → Func.wp Γ lqb0_load_le_body xs m Q X := by
  rintro ⟨bufPtr, addr, w, ⟨⟩⟩ m Q X ⟨bs, R, hfit, hw8, hbounds, hm, hQ⟩
  unfold Func.wp lqb0_load_le_body
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (acc, i, ()) m' =>
    i.toNat ≤ w.toNat ∧
    acc = BitVec.ofNat 64 (loadLE (bytesToNats bs) addr.toNat i.toNat) ∧
    m' = m
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (_, i, ()) _ => w.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (acc, i, ()) m' hInv ih => ?_)
    · fsteps
      tactic => exact ⟨Nat.zero_le _, rfl, rfl⟩
    · ftactic => rename_i hi hacc hmEq; subst hmEq; subst hacc
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt : i.toNat < w.toNat := by bv_omega
          have hidxLt : addr.toNat + i.toNat < bs.length := by omega
          have hadd : (addr + i).toNat = addr.toNat + i.toNat := by bv_omega
          refine ⟨by bv_omega, ?_, rfl⟩
          have hd1 : (bs.drop (addr + i).toNat).take 1 = [bs[addr.toNat + i.toNat]'hidxLt] := by
            rw [hadd]; exact drop_take_1_getElem bs _ hidxLt
          have h0 := FC.ofInt_ofBytes_singleton (bs[addr.toNat + i.toNat]'hidxLt)
          have hsh : (i * 8).toNat = 8 * i.toNat := by bv_omega
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          rw [hnext, loadLE_succ_right, nthNat_bytesToNats hidxLt]
          apply BitVec.eq_of_toNat_eq
          simp (config := { zetaDelta := true }) only [hd1, h0, BitVec.toNat_or,
            BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            UInt8.toNat_toBitVec, hsh]
          have hloadLt : loadLE (bytesToNats bs) addr.toNat i.toNat < 2 ^ (8 * i.toNat) :=
            loadLE_lt _ _ _
          have hpow64 : 2 ^ (8 * i.toNat) * 256 ≤ 2 ^ 64 := by
            have h1 : 8 * i.toNat + 8 ≤ 64 := by omega
            have h2 : 2 ^ (8 * i.toNat + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h1
            rwa [Nat.pow_add] at h2
          have hbLt : (bs[addr.toNat + i.toNat]'hidxLt).toNat < 256 :=
            (bs[addr.toNat + i.toNat]'hidxLt).toNat_lt
          have hload64 : loadLE (bytesToNats bs) addr.toNat i.toNat < 2 ^ 64 := by omega
          have hb64 : (bs[addr.toNat + i.toNat]'hidxLt).toNat < 2 ^ 64 := by omega
          have hshMod : (8 * i.toNat) % 64 = 8 * i.toNat := Nat.mod_eq_of_lt (by omega)
          have htermLt : (bs[addr.toNat + i.toNat]'hidxLt).toNat * 2 ^ (8 * i.toNat) < 2 ^ 64 := by
            have : (bs[addr.toNat + i.toNat]'hidxLt).toNat * 2 ^ (8 * i.toNat) <
                256 * 2 ^ (8 * i.toNat) :=
              Nat.mul_lt_mul_of_pos_right hbLt (Nat.two_pow_pos _)
            omega
          have hsumLt : loadLE (bytesToNats bs) addr.toNat i.toNat +
              2 ^ (8 * i.toNat) * (bs[addr.toNat + i.toNat]'hidxLt).toNat < 2 ^ 64 := by
            have : 2 ^ (8 * i.toNat) * (bs[addr.toNat + i.toNat]'hidxLt).toNat +
                2 ^ (8 * i.toNat) ≤ 2 ^ (8 * i.toNat) * 256 := by
              rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hbLt
            omega
          rw [hshMod, Nat.mod_eq_of_lt hload64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hbLt,
            Nat.shiftLeft_eq, Nat.mod_eq_of_lt htermLt, Nat.mod_eq_of_lt hsumLt,
            Nat.or_comm, nat_shl_or_lt hloadLt, Nat.mul_comm, Nat.add_comm]
      · tactic =>
          have hiEq : i.toNat = w.toNat := by bv_omega
          rw [hiEq]; exact hQ

theorem lqb0_store_le_wp (Γ : Env) :
    ∀ xs m Q X, lqb0StoreLeSpec xs m Q X → Func.wp Γ lqb0_store_le_body xs m Q X := by
  rintro ⟨bufPtr, addr, val, w, ⟨⟩⟩ m Q X ⟨bs, R, hfit, hw8, hbounds, hm, hQ⟩
  unfold Func.wp lqb0_store_le_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    ∃ bs' : List UInt8,
      i.toNat ≤ w.toNat ∧
      bs'.length = bs.length ∧
      bytesToNats bs' = storeLE (bytesToNats bs) addr.toNat val.toNat i.toNat ∧
      (Eq (bs'.At bufPtr) ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (i, ()) _ => w.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps
      tactic => exact ⟨bs, Nat.zero_le _, rfl, rfl, hm⟩
    · ftactic => rename_i bs' hi hlen' hst' hm'
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt : i.toNat < w.toNat := by bv_omega
          have hadd : (addr + i).toNat = addr.toNat + i.toNat := by bv_omega
          have hidxLt : addr.toNat + i.toNat < bs'.length := by omega
          have hsh : (i * 8#64).toNat = 8 * i.toNat := by bv_omega
          have hshMod : (i * 8#64).toNat % 64 = 8 * i.toNat := by
            rw [hsh]; exact Nat.mod_eq_of_lt (by omega)
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          let bBv : BitVec 8 := ((val >>> ((i * 8#64).toNat % 64)) &&& 255#64).setWidth 8
          let bU8 : UInt8 := UInt8.ofNat bBv.toNat
          have hbNat : bU8.toNat = (val.toNat / 2 ^ (8 * i.toNat)) % 256 := by
            dsimp only [bU8, bBv]
            rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _),
              BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
              hshMod, Nat.shiftRight_eq_div_pow,
              show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
          refine ⟨bs'.set (addr.toNat + i.toNat) bU8, by bv_omega, by simp [hlen'], ?_, ?_⟩
          · rw [setNat_bytesToNats, hst', hnext, storeLE_succ_right, hbNat]
          · refine sep_eq_target_l (by framecalc) ?_
            fold_pk
            rw [hadd, toBytes_1_bv8]
            exact list_take_set_drop bs' (addr.toNat + i.toNat) bU8 hidxLt
      · tactic =>
          have hiEq : i.toNat = w.toNat := by bv_omega
          rw [hiEq] at hst'
          exact hQ bs' m' hlen' hst' hm'

theorem lqb0_copy_bytes_wp (Γ : Env) :
    ∀ xs m Q X, lqb0CopyBytesSpec xs m Q X → Func.wp Γ lqb0_copy_bytes_body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, len, ⟨⟩⟩ m Q X ⟨dstBs, srcBs, R, hdstL, hsrcL, hm, hQ⟩
  unfold Func.wp lqb0_copy_bytes_body
  have hfitDst : dstBs.length ≤ 2 ^ 64 := hdstL ▸ Nat.le_of_lt len.isLt
  have hfitSrc : srcBs.length ≤ 2 ^ 64 := hsrcL ▸ Nat.le_of_lt len.isLt
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ len.toNat ∧
    (srcBs.take i.toNat ++ dstBs.drop i.toNat).length = len.toNat ∧
    (Eq ((srcBs.take i.toNat ++ dstBs.drop i.toNat).At dstPtr) ⋆
      Eq (srcBs.At srcPtr) ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        refine ⟨Nat.zero_le _, by simp [hdstL], ?_⟩
        simpa using hm
    · ftactic => rename_i hi hcurL hm'
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt : i.toNat < srcBs.length := by bv_omega
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          refine ⟨by bv_omega, ?_, ?_⟩
          · rw [hnext, List.length_append, List.length_take_of_le (by omega),
              List.length_drop, hdstL]; omega
          · refine sep_eq_target_l2 (by framecalc) ?_
            fold_pk
            have hd1 : (srcBs.drop i.toNat).take 1 = [srcBs[i.toNat]'hiLt] :=
              drop_take_1_getElem srcBs i.toNat hiLt
            have h0 := FC.ofInt_ofBytes_singleton (srcBs[i.toNat]'hiLt)
            simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8,
              UInt8.ofNat_toNat, UInt8.toNat_toBitVec]
            rw [hnext]
            exact list_write_prefix_step dstBs srcBs i.toNat hiLt
      · tactic =>
          have hiEq : i.toNat = len.toNat := by bv_omega
          have hfin : srcBs.take i.toNat ++ dstBs.drop i.toNat = srcBs := by
            rw [hiEq, ← hsrcL, List.take_length, show dstBs.drop srcBs.length = [] from
              List.drop_eq_nil_of_le (by omega), List.append_nil]
          rw [hfin] at hm'
          exact hm'

theorem lqb0_zero_bytes_wp (Γ : Env) :
    ∀ xs m Q X, lqb0ZeroBytesSpec xs m Q X → Func.wp Γ lqb0_zero_bytes_body xs m Q X := by
  rintro ⟨dstPtr, len, ⟨⟩⟩ m Q X ⟨dstBs, R, hdstL, hm, hQ⟩
  unfold Func.wp lqb0_zero_bytes_body
  have hfitDst : dstBs.length ≤ 2 ^ 64 := hdstL ▸ Nat.le_of_lt len.isLt
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ len.toNat ∧
    (List.replicate i.toNat (0 : UInt8) ++ dstBs.drop i.toNat).length = len.toNat ∧
    (Eq ((List.replicate i.toNat (0 : UInt8) ++ dstBs.drop i.toNat).At dstPtr) ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (i, ()) _ => len.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        refine ⟨Nat.zero_le _, by simp [hdstL], ?_⟩
        simpa using hm
    · ftactic => rename_i hi hcurL hm'
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt : i.toNat < dstBs.length := by bv_omega
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          refine ⟨by bv_omega, ?_, ?_⟩
          · rw [hnext, List.length_append, List.length_replicate, List.length_drop, hdstL]; omega
          · refine sep_eq_target_l (by framecalc) ?_
            fold_pk
            rw [hnext, show Int.toBytes 1 (0#8 : BitVec 8).toInt = [(0 : UInt8)] from rfl]
            exact list_zero_prefix_step dstBs (0 : UInt8) i.toNat
      · tactic =>
          have hiEq : i.toNat = len.toNat := by bv_omega
          have hfin : List.replicate i.toNat (0 : UInt8) ++ dstBs.drop i.toNat =
              List.replicate len.toNat (0 : UInt8) := by
            rw [hiEq, show dstBs.drop len.toNat = [] from List.drop_eq_nil_of_le (by omega),
              List.append_nil]
          rw [hfin] at hm'
          exact hm'

theorem lqb0_copy_u64s_wp (Γ : Env) :
    ∀ xs m Q X, lqb0CopyU64sSpec xs m Q X → Func.wp Γ lqb0_copy_u64s_body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, count, ⟨⟩⟩ m Q X ⟨dstWs, srcWs, R, hdstL, hsrcL, hfit, hm, hQ⟩
  unfold Func.wp lqb0_copy_u64s_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ count.toNat ∧
    (array64 dstPtr (srcWs.take i.toNat ++ dstWs.drop i.toNat) ⋆
      array64 srcPtr srcWs ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (i, ()) _ => count.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps
      tactic => exact ⟨Nat.zero_le _, by simpa using hm⟩
    · ftactic =>
        rename_i hi hm'
        have hiL : (srcWs.take i.toNat ++ dstWs.drop i.toNat).length = count.toNat := by
          rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hdstL]; omega
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt : i.toNat < srcWs.length := by bv_omega
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          refine ⟨by bv_omega, ?_⟩
          have hset : (srcWs.take i.toNat ++ dstWs.drop i.toNat).set i.toNat
              (srcWs[i.toNat]'hiLt) =
              srcWs.take (i.toNat + 1) ++ dstWs.drop (i.toNat + 1) := by
            rw [← list_take_set_drop _ _ _ (by omega)]
            exact list_write_prefix_step dstWs srcWs i.toNat hiLt
          rw [hnext, ← hset]
          framecalc
      · tactic =>
          have hiEq : i.toNat = count.toNat := by bv_omega
          have hfin : srcWs.take i.toNat ++ dstWs.drop i.toNat = srcWs := by
            rw [hiEq, ← hsrcL, List.take_length,
              show dstWs.drop srcWs.length = [] from List.drop_eq_nil_of_le (by omega),
              List.append_nil]
          rw [hfin] at hm'
          exact hm'

theorem lqb0_zero_u64s_wp (Γ : Env) :
    ∀ xs m Q X, lqb0ZeroU64sSpec xs m Q X → Func.wp Γ lqb0_zero_u64s_body xs m Q X := by
  rintro ⟨dstPtr, count, ⟨⟩⟩ m Q X ⟨dstWs, R, hdstL, hfit, hm, hQ⟩
  unfold Func.wp lqb0_zero_u64s_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ count.toNat ∧
    (array64 dstPtr (List.replicate i.toNat 0#64 ++ dstWs.drop i.toNat) ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (i, ()) _ => count.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps
      tactic => exact ⟨Nat.zero_le _, by simpa using hm⟩
    · ftactic =>
        rename_i hi hm'
        have hiL : (List.replicate i.toNat 0#64 ++ dstWs.drop i.toNat).length = count.toNat := by
          rw [List.length_append, List.length_replicate, List.length_drop, hdstL]; omega
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hiLt : i.toNat < dstWs.length := by bv_omega
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          refine ⟨by bv_omega, ?_⟩
          have hset : (List.replicate i.toNat 0#64 ++ dstWs.drop i.toNat).set i.toNat 0#64 =
              List.replicate (i.toNat + 1) 0#64 ++ dstWs.drop (i.toNat + 1) := by
            rw [← list_take_set_drop _ _ _ (by omega)]
            exact list_zero_prefix_step dstWs 0#64 i.toNat
          rw [hnext, ← hset]
          framecalc
      · tactic =>
          have hiEq : i.toNat = count.toNat := by bv_omega
          have hfin : List.replicate i.toNat 0#64 ++ dstWs.drop i.toNat =
              List.replicate count.toNat 0#64 := by
            rw [hiEq, show dstWs.drop count.toNat = [] from List.drop_eq_nil_of_le (by omega),
              List.append_nil]
          rw [hfin] at hm'
          exact hm'

/-! ## 3. Pure BitVec ↔ `evalBinOp` / `memOpWidth` WP Proofs -/

private theorem bv64_mod_u64 (x : BitVec 64) : x.toNat % u64Mod = x.toNat :=
  Nat.mod_eq_of_lt x.isLt

private theorem bv64_sub_eq_sub64 (a b : BitVec 64) :
    a - b = BitVec.ofNat 64 (sub64 a.toNat b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, sub64, u64Mod, bv64_mod_u64]
  have ha := a.isLt; have hb := b.isLt
  omega

private theorem bv64_ashr_eq_ashr64 (a b : BitVec 64) :
    (if (b &&& 63) = 0 ∨ a < 0x8000000000000000 then
      a >>> ((b &&& 63).toNat % 64)
     else
      (a >>> ((b &&& 63).toNat % 64)) |||
        ((0 : BitVec 64) - ((1 : BitVec 64) <<< ((64 - (b &&& 63)).toNat % 64)))) =
      BitVec.ofNat 64 (ashr64 a.toNat b.toNat) := by
  have hsh : (b &&& 63).toNat = b.toNat % 64 := by
    rw [BitVec.toNat_and, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hshMod : (b &&& 63).toNat % 64 = b.toNat % 64 := by
    rw [hsh, Nat.mod_mod]
  have hlo : (a >>> ((b &&& 63).toNat % 64)).toNat = Nat.shiftRight a.toNat (b.toNat % 64) := by
    rw [BitVec.toNat_ushiftRight, hshMod]; rfl
  unfold ashr64
  dsimp only
  rw [bv64_mod_u64]
  by_cases hcond : (b &&& 63) = 0 ∨ a < 0x8000000000000000
  · rw [ite_eq_left hcond]
    have hbool : (Nat.beq (b.toNat % 64) 0 || Nat.ble (a.toNat + 1) u64SignBit) = true := by
      simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, u64SignBit]
      rcases hcond with h0 | hlt
      · left; rw [← hsh, h0]; rfl
      · right; rw [BitVec.lt_def] at hlt
        change a.toNat < 9223372036854775808 at hlt; omega
    simp only [hbool, ↓reduceIte]
    have hloLt : Nat.shiftRight a.toNat (b.toNat % 64) < 2 ^ 64 := by
      rw [show Nat.shiftRight a.toNat (b.toNat % 64) = a.toNat >>> (b.toNat % 64) from rfl,
        Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    apply BitVec.eq_of_toNat_eq
    rw [hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloLt]
  · rw [ite_eq_right hcond]
    have hshNe : b.toNat % 64 ≠ 0 := by
      intro h0; apply hcond; left; apply BitVec.eq_of_toNat_eq; rw [hsh, h0]; rfl
    have haGe : u64SignBit ≤ a.toNat := by
      cases Nat.lt_or_ge a.toNat u64SignBit with
      | inr hge => exact hge
      | inl hlt =>
        exfalso; apply hcond; right; rw [BitVec.lt_def]
        exact hlt
    have hbool : (Nat.beq (b.toNat % 64) 0 || Nat.ble (a.toNat + 1) u64SignBit) = false := by
      cases hc : (Nat.beq (b.toNat % 64) 0 || Nat.ble (a.toNat + 1) u64SignBit) with
      | false => rfl
      | true =>
        simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
        omega
    simp only [hbool, Bool.false_eq_true, ↓reduceIte]
    have hshLt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    have h64sub : (64 - (b &&& 63)).toNat = 64 - b.toNat % 64 := by
      rw [BitVec.toNat_sub, hsh, show (64 : BitVec 64).toNat = 64 from rfl]; omega
    have h64subMod : (64 - (b &&& 63)).toNat % 64 = 64 - b.toNat % 64 := by
      rw [h64sub, Nat.mod_eq_of_lt (by omega)]
    have hpowPos : 0 < 2 ^ (64 - b.toNat % 64) := Nat.two_pow_pos _
    have hpowLt : 2 ^ (64 - b.toNat % 64) < 2 ^ 64 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hmask : ((0 : BitVec 64) - ((1 : BitVec 64) <<< ((64 - (b &&& 63)).toNat % 64))).toNat =
        u64Mod - Nat.shiftLeft 1 (64 - b.toNat % 64) := by
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, h64subMod,
        show (0 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
        show Nat.shiftLeft 1 (64 - b.toNat % 64) = 1 <<< (64 - b.toNat % 64) from rfl,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpowLt]
      dsimp only [u64Mod]
      omega
    have hloLt : Nat.shiftRight a.toNat (b.toNat % 64) < 2 ^ 64 := by
      rw [show Nat.shiftRight a.toNat (b.toNat % 64) = a.toNat >>> (b.toNat % 64) from rfl,
        Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    have hlorLt : Nat.lor (Nat.shiftRight a.toNat (b.toNat % 64))
        (u64Mod - Nat.shiftLeft 1 (64 - b.toNat % 64)) < 2 ^ 64 := by
      have hmaskLt : u64Mod - Nat.shiftLeft 1 (64 - b.toNat % 64) < 2 ^ 64 := by
        rw [show Nat.shiftLeft 1 (64 - b.toNat % 64) = 1 <<< (64 - b.toNat % 64) from rfl,
          Nat.shiftLeft_eq, Nat.one_mul]; dsimp only [u64Mod]; omega
      exact Nat.or_lt_two_pow hloLt hmaskLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, hlo, hmask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlorLt]
    rfl

private theorem evalBinOp_eq_zero_of_ne (op a b : BitVec 64)
    (h3 : op ≠ 3) (h4 : op ≠ 4) (h5 : op ≠ 5) (h6 : op ≠ 6) (h7 : op ≠ 7)
    (h8 : op ≠ 8) (h9 : op ≠ 9) (h10 : op ≠ 10) (h11 : op ≠ 11) (h12 : op ≠ 12)
    (h13 : op ≠ 13) (h14 : op ≠ 14) (h15 : op ≠ 15) (h16 : op ≠ 16) :
    evalBinOp op.toNat a.toNat b.toNat = 0 := by
  have hne : ∀ (k : Nat), (BitVec.ofNat 64 k).toNat = k → op ≠ BitVec.ofNat 64 k →
      op.toNat ≠ k := fun k hk hneq heq => hneq (BitVec.eq_of_toNat_eq (by omega))
  unfold evalBinOp
  split
  · exfalso; exact hne 3 rfl h3 (by assumption)
  · exfalso; exact hne 4 rfl h4 (by assumption)
  · exfalso; exact hne 5 rfl h5 (by assumption)
  · exfalso; exact hne 6 rfl h6 (by assumption)
  · exfalso; exact hne 7 rfl h7 (by assumption)
  · exfalso; exact hne 8 rfl h8 (by assumption)
  · exfalso; exact hne 9 rfl h9 (by assumption)
  · exfalso; exact hne 10 rfl h10 (by assumption)
  · exfalso; exact hne 11 rfl h11 (by assumption)
  · exfalso; exact hne 12 rfl h12 (by assumption)
  · exfalso; exact hne 13 rfl h13 (by assumption)
  · exfalso; exact hne 14 rfl h14 (by assumption)
  · exfalso; exact hne 15 rfl h15 (by assumption)
  · exfalso; exact hne 16 rfl h16 (by assumption)
  · rfl

theorem lqb0_eval_binop_wp (Γ : Env) :
    ∀ xs m Q X, lqb0EvalBinopSpec xs m Q X → Func.wp Γ lqb0_eval_binop_body xs m Q X := by
  rintro ⟨op, a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [lqb0EvalBinopSpec] at hQ
  unfold Func.wp lqb0_eval_binop_body
  sym =>
    fsteps
    · tactic =>
        subst ‹op = 3›
        have heq : a + b = BitVec.ofNat 64 (evalBinOp 3 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [evalBinOp, u64Mod]
        rwa [heq]
    · tactic => subst ‹op = 4›; rwa [bv64_sub_eq_sub64]
    · tactic =>
        subst ‹op = 5›
        have heq : a * b = BitVec.ofNat 64 (evalBinOp 5 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [evalBinOp, u64Mod]
        rwa [heq]
    · tactic => subst ‹op = 6›; subst ‹b = 0›; exact hQ
    · tactic =>
        subst ‹op = 6›
        have hb0 : b ≠ 0 := ‹¬ b = 0›
        have hbNat : b.toNat ≠ 0 := fun h => hb0 (BitVec.eq_of_toNat_eq h)
        have hbeq : Nat.beq b.toNat 0 = false := by
          cases hc : Nat.beq b.toNat 0 with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp hc) hbNat
        have heq : a / b = BitVec.ofNat 64 (evalBinOp 6 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          unfold evalBinOp
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_udiv, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]
        rwa [show (6 : BitVec 64).toNat = 6 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 7›; subst ‹b = 0›
        have heq : a = BitVec.ofNat 64 (evalBinOp 7 a.toNat 0) := by
          apply BitVec.eq_of_toNat_eq; simp [evalBinOp, bv64_mod_u64]
        rwa [show (7 : BitVec 64).toNat = 7 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
          ← heq] at hQ
    · tactic =>
        subst ‹op = 7›
        have hb0 : b ≠ 0 := ‹¬ b = 0›
        have hbNat : b.toNat ≠ 0 := fun h => hb0 (BitVec.eq_of_toNat_eq h)
        have hbeq : Nat.beq b.toNat 0 = false := by
          cases hc : Nat.beq b.toNat 0 with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp hc) hbNat
        have heq : a % b = BitVec.ofNat 64 (evalBinOp 7 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          unfold evalBinOp
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]
        rwa [show (7 : BitVec 64).toNat = 7 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 8›
        have heq : a &&& b = BitVec.ofNat 64 (evalBinOp 8 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          change (a &&& b).toNat =
            (BitVec.ofNat 64 (Nat.land a.toNat b.toNat % u64Mod)).toNat
          rw [BitVec.toNat_and, BitVec.toNat_ofNat,
            show Nat.land a.toNat b.toNat = a.toNat &&& b.toNat from rfl,
            Nat.mod_eq_of_lt (Nat.and_lt_two_pow a.toNat b.isLt),
            Nat.mod_eq_of_lt (Nat.and_lt_two_pow a.toNat b.isLt)]
        rwa [show (8 : BitVec 64).toNat = 8 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 9›
        have heq : a ||| b = BitVec.ofNat 64 (evalBinOp 9 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          change (a ||| b).toNat =
            (BitVec.ofNat 64 (Nat.lor a.toNat b.toNat % u64Mod)).toNat
          rw [BitVec.toNat_or, BitVec.toNat_ofNat,
            show Nat.lor a.toNat b.toNat = a.toNat ||| b.toNat from rfl,
            Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt),
            Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)]
        rwa [show (9 : BitVec 64).toNat = 9 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 10›
        have heq : a ^^^ b = BitVec.ofNat 64 (evalBinOp 10 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          change (a ^^^ b).toNat =
            (BitVec.ofNat 64 (Nat.xor a.toNat b.toNat % u64Mod)).toNat
          rw [BitVec.toNat_xor, BitVec.toNat_ofNat,
            show Nat.xor a.toNat b.toNat = a.toNat ^^^ b.toNat from rfl,
            Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt),
            Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)]
        rwa [show (10 : BitVec 64).toNat = 10 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 11›
        have heq : a <<< ((b &&& 63).toNat % 64) =
            BitVec.ofNat 64 (evalBinOp 11 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hsh : (b &&& 63).toNat % 64 = b.toNat % 64 := by
            rw [BitVec.toNat_and, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
          change (a <<< ((b &&& 63).toNat % 64)).toNat =
            (BitVec.ofNat 64 (Nat.shiftLeft a.toNat (b.toNat % 64) % u64Mod)).toNat
          rw [BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat, Nat.mod_mod]
          rfl
        rwa [show (11 : BitVec 64).toNat = 11 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 12›
        have heq : a >>> ((b &&& 63).toNat % 64) =
            BitVec.ofNat 64 (evalBinOp 12 a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hsh : (b &&& 63).toNat % 64 = b.toNat % 64 := by
            rw [BitVec.toNat_and, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
          have hloLt : a.toNat >>> (b.toNat % 64) < 2 ^ 64 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
          change (a >>> ((b &&& 63).toNat % 64)).toNat =
            (BitVec.ofNat 64 (Nat.shiftRight (a.toNat % u64Mod) (b.toNat % 64))).toNat
          rw [BitVec.toNat_ushiftRight, hsh, BitVec.toNat_ofNat, bv64_mod_u64,
            show Nat.shiftRight a.toNat (b.toNat % 64) = a.toNat >>> (b.toNat % 64) from rfl,
            Nat.mod_eq_of_lt hloLt]
        rwa [show (12 : BitVec 64).toNat = 12 from rfl, ← heq] at hQ
    · tactic =>
        subst ‹op = 13›
        have h := bv64_ashr_eq_ashr64 a b
        rw [ite_eq_left (Or.inl ‹(b &&& 63) = 0›)] at h
        rwa [h]
    · tactic =>
        subst ‹op = 13›
        have h := bv64_ashr_eq_ashr64 a b
        rw [ite_eq_left (Or.inr ‹a < 0x8000000000000000›)] at h
        rwa [h]
    · tactic =>
        subst ‹op = 13›
        have h := bv64_ashr_eq_ashr64 a b
        have hneg : ¬ ((b &&& 63) = 0 ∨ a < 0x8000000000000000) := by
          intro hc; rcases hc with h1 | h2
          · exact ‹¬ (b &&& 63) = 0› h1
          · exact ‹¬ a < 0x8000000000000000› h2
        rw [ite_eq_right hneg] at h
        rwa [h]
    · tactic =>
        subst ‹op = 14›; subst ‹a = b›
        have hev : evalBinOp 14 a.toNat a.toNat = 1 := by
          change (if Nat.beq (a.toNat % u64Mod) (a.toNat % u64Mod) then 1 else 0) = 1
          simp
        rw [show (14 : BitVec 64).toNat = 14 from rfl, hev] at hQ; exact hQ
    · tactic =>
        subst ‹op = 14›
        have hab : a ≠ b := ‹¬ a = b›
        have hne : Nat.beq a.toNat b.toNat = false := by
          cases hc : Nat.beq a.toNat b.toNat with
          | false => rfl
          | true => exact absurd (BitVec.eq_of_toNat_eq (Nat.beq_eq.mp hc)) hab
        have hev : evalBinOp 14 a.toNat b.toNat = 0 := by
          change (if Nat.beq (a.toNat % u64Mod) (b.toNat % u64Mod) then 1 else 0) = 0
          rw [bv64_mod_u64, bv64_mod_u64, hne]; rfl
        rw [show (14 : BitVec 64).toNat = 14 from rfl, hev] at hQ; exact hQ
    · tactic =>
        subst ‹op = 15›
        have hab : a < b := ‹a < b›
        have hle : Nat.ble (a.toNat + 1) b.toNat = true := by
          rw [Nat.ble_eq]; rw [BitVec.lt_def] at hab; omega
        have hev : evalBinOp 15 a.toNat b.toNat = 1 := by
          change (if Nat.ble (a.toNat % u64Mod + 1) (b.toNat % u64Mod) then 1 else 0) = 1
          rw [bv64_mod_u64, bv64_mod_u64, hle]; rfl
        rw [show (15 : BitVec 64).toNat = 15 from rfl, hev] at hQ; exact hQ
    · tactic =>
        subst ‹op = 15›
        have hab : ¬ a < b := ‹¬ a < b›
        have hle : Nat.ble (a.toNat + 1) b.toNat = false := by
          cases hc : Nat.ble (a.toNat + 1) b.toNat with
          | false => rfl
          | true => exfalso; apply hab; rw [BitVec.lt_def]; have := Nat.ble_eq.mp hc; omega
        have hev : evalBinOp 15 a.toNat b.toNat = 0 := by
          change (if Nat.ble (a.toNat % u64Mod + 1) (b.toNat % u64Mod) then 1 else 0) = 0
          rw [bv64_mod_u64, bv64_mod_u64, hle]; rfl
        rw [show (15 : BitVec 64).toNat = 15 from rfl, hev] at hQ; exact hQ
    · tactic =>
        subst ‹op = 16›
        have hs : (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000) := ‹_›
        have hsa : (a ^^^ 0x8000000000000000).toNat = Nat.xor a.toNat u64SignBit := by
          rw [BitVec.toNat_xor]; rfl
        have hsb : (b ^^^ 0x8000000000000000).toNat = Nat.xor b.toNat u64SignBit := by
          rw [BitVec.toNat_xor]; rfl
        have hle :
            Nat.ble (Nat.xor a.toNat u64SignBit + 1) (Nat.xor b.toNat u64SignBit) = true := by
          rw [Nat.ble_eq, ← hsa, ← hsb]; rw [BitVec.lt_def] at hs; omega
        have hev : evalBinOp 16 a.toNat b.toNat = 1 := by
          unfold evalBinOp cslt64; dsimp only; rw [bv64_mod_u64, bv64_mod_u64, hle]; rfl
        rw [show (16 : BitVec 64).toNat = 16 from rfl, hev] at hQ; exact hQ
    · tactic =>
        subst ‹op = 16›
        have hs : ¬ (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000) := ‹_›
        have hsa : (a ^^^ 0x8000000000000000).toNat = Nat.xor a.toNat u64SignBit := by
          rw [BitVec.toNat_xor]; rfl
        have hsb : (b ^^^ 0x8000000000000000).toNat = Nat.xor b.toNat u64SignBit := by
          rw [BitVec.toNat_xor]; rfl
        have hle :
            Nat.ble (Nat.xor a.toNat u64SignBit + 1) (Nat.xor b.toNat u64SignBit) = false := by
          cases hc : Nat.ble (Nat.xor a.toNat u64SignBit + 1) (Nat.xor b.toNat u64SignBit) with
          | false => rfl
          | true =>
            exfalso; apply hs; rw [BitVec.lt_def, hsa, hsb]; have := Nat.ble_eq.mp hc; omega
        have hev : evalBinOp 16 a.toNat b.toNat = 0 := by
          unfold evalBinOp cslt64; dsimp only; rw [bv64_mod_u64, bv64_mod_u64, hle]; rfl
        rw [show (16 : BitVec 64).toNat = 16 from rfl, hev] at hQ; exact hQ
    · tactic =>
        rw [evalBinOp_eq_zero_of_ne op a b ‹¬ op = 3› ‹¬ op = 4› ‹¬ op = 5› ‹¬ op = 6› ‹¬ op = 7›
          ‹¬ op = 8› ‹¬ op = 9› ‹¬ op = 10› ‹¬ op = 11› ‹¬ op = 12› ‹¬ op = 13› ‹¬ op = 14›
          ‹¬ op = 15› ‹¬ op = 16›] at hQ
        exact hQ

private theorem memOpWidth_eq_zero_of_ne (op : BitVec 64)
    (h17 : op ≠ 17) (h20 : op ≠ 20) (h18 : op ≠ 18)
    (h21 : op ≠ 21) (h19 : op ≠ 19) (h22 : op ≠ 22) :
    memOpWidth op.toNat = 0 := by
  have hne : ∀ (k : Nat), (BitVec.ofNat 64 k).toNat = k → op ≠ BitVec.ofNat 64 k →
      op.toNat ≠ k := fun k hk hneq heq => hneq (BitVec.eq_of_toNat_eq (by omega))
  unfold memOpWidth
  split
  · exfalso; exact hne 17 rfl h17 (by assumption)
  · exfalso; exact hne 20 rfl h20 (by assumption)
  · exfalso; exact hne 18 rfl h18 (by assumption)
  · exfalso; exact hne 21 rfl h21 (by assumption)
  · exfalso; exact hne 19 rfl h19 (by assumption)
  · exfalso; exact hne 22 rfl h22 (by assumption)
  · rfl

theorem lqb0_mem_width_wp (Γ : Env) :
    ∀ xs m Q X, lqb0MemWidthSpec xs m Q X → Func.wp Γ lqb0_mem_width_body xs m Q X := by
  rintro ⟨op, ⟨⟩⟩ m Q X hQ
  dsimp only [lqb0MemWidthSpec] at hQ
  unfold Func.wp lqb0_mem_width_body
  sym =>
    fsteps
    · tactic => subst ‹op = 17›; exact hQ
    · tactic => subst ‹op = 20›; exact hQ
    · tactic => subst ‹op = 18›; exact hQ
    · tactic => subst ‹op = 21›; exact hQ
    · tactic => subst ‹op = 19›; exact hQ
    · tactic => subst ‹op = 22›; exact hQ
    · tactic =>
        rw [memOpWidth_eq_zero_of_ne op ‹¬ op = 17› ‹¬ op = 20› ‹¬ op = 18›
          ‹¬ op = 21› ‹¬ op = 19› ‹¬ op = 22›] at hQ
        exact hQ

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
