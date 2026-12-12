/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
import LeanQbe.T.OpsLemmas

/-!
# Bitwise, Memory, Stepping & Structural Lemmas for `Accel/FromRB64`

Internal helper lemmas supporting `FromRB64OptSim`, `FromRB64CoreSim`, and `FromRB64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

public section

/-! ## 6. Bitwise & Memory Semantic Equivalence Lemmas -/

theorem nthNat_setNat_eq (xs : List Nat) (i v : Nat) (h : i < xs.length) :
    nthNat (setNat xs i v) i = v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa using h)

theorem nthNat_setNat_ne (xs : List Nat) (i j v : Nat) (hne : i ≠ j) :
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
      | succ k => exact ih m k (by omega)

theorem setNat_length (xs : List Nat) (i v : Nat) : (setNat xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => simp [setNat, ih]

theorem nthNat_append_left (xs ys : List Nat) (i : Nat) (h : i < xs.length) :
    nthNat (xs ++ ys) i = nthNat xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa using h)

theorem nthNat_append_right (xs ys : List Nat) (i : Nat) (h : xs.length ≤ i) :
    nthNat (xs ++ ys) i = nthNat ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero => simp at h
    | succ j =>
      simp only [List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub, nthNat]
      exact ih j (by simpa using h)

theorem nthNat_replicate_zero (n i : Nat) : nthNat (List.replicate n 0) i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem nthNat_eq_getD_map_toNat (xs : List UInt64) (i : Nat) :
    nthNat (xs.map UInt64.toNat) i = (xs.getD i 0).toNat := by
  induction xs generalizing i with
  | nil => simp [nthNat]
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => simpa [nthNat] using ih j

theorem sliceRegs_eq_readSlice {ns : Nat} {rf : List UInt64} {lr : List Nat}
    (hrel : RegsRel ns rf lr) (base count : Nat) (hb : base + count ≤ ns) :
    sliceRegs lr base count = (AVM.readSlice rf base count).map UInt64.toNat := by
  induction count generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [sliceRegs, AVM.readSlice, List.map_cons]
    rw [hrel.2.2 base (by omega), ih (base + 1) (by omega)]

theorem regsRel_set_scratch {ns : Nat} {rf : List UInt64} {lr : List Nat}
    (hrel : RegsRel ns rf lr) {t v : Nat} (ht : ns ≤ t) :
    RegsRel ns rf (setNat lr t v) := by
  refine ⟨hrel.1, by rw [setNat_length]; exact hrel.2.1, fun i hi => ?_⟩
  rw [nthNat_setNat_ne _ _ _ _ (by omega)]
  exact hrel.2.2 i hi

theorem regsRel_set_slot {ns : Nat} {rf : List UInt64} {lr : List Nat}
    (hrel : RegsRel ns rf lr) {d : Slot} (hd : d.toNat < ns) (v : UInt64) :
    RegsRel ns (AVM.frameSet rf d v) (setNat lr d.toNat v.toNat) := by
  refine ⟨by simp [AVM.frameSet, hrel.1], by rw [setNat_length]; exact hrel.2.1, fun i hi => ?_⟩
  by_cases heq : i = d.toNat
  · subst heq
    have hl : lr.length = ns + 3 := hrel.2.1
    rw [nthNat_setNat_eq _ _ _ (by omega)]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, hrel.1, hi]
  · rw [nthNat_setNat_ne _ _ _ _ (Ne.symm heq)]
    rw [hrel.2.2 i hi]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq)]

theorem u64_toNat_mod (v : UInt64) : v.toNat % u64Mod = v.toNat :=
  Nat.mod_eq_of_lt v.toNat_lt

theorem sub64_eq_u64 (a b : UInt64) : sub64 a.toNat b.toNat = (a - b).toNat := by
  unfold sub64 u64Mod
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [UInt64.toNat_sub]
  rw [Nat.mod_eq_of_lt hb]
  by_cases h : b.toNat ≤ a.toNat <;> omega

theorem shl_eq_u64 (a b : UInt64) :
    (Nat.shiftLeft a.toNat (b.toNat % 64)) % u64Mod = (a <<< (b &&& 63)).toNat := by
  have hb : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and]
    change b.toNat &&& (63 : Nat) = b.toNat % 64
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  rw [UInt64.toNat_shiftLeft, hb, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rfl

theorem lshr_eq_u64 (a b : UInt64) :
    Nat.shiftRight (a.toNat % u64Mod) (b.toNat % 64) = (a >>> (b &&& 63)).toNat := by
  have hb : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and]
    change b.toNat &&& (63 : Nat) = b.toNat % 64
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  rw [u64_toNat_mod, UInt64.toNat_shiftRight, hb, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rfl

theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem nat_lor_lt_two_pow {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    Nat.lor x y < 2 ^ n := by
  change x ||| y < 2 ^ n
  exact Nat.or_lt_two_pow hx hy

theorem ashr64_eq_evalSra64 (a b : UInt64) :
    ashr64 a.toNat b.toNat = (evalSra64 a b).toNat := by
  unfold ashr64 evalSra64 u64Mod u64SignBit
  rw [u64_toNat_mod]
  have hb : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and]
    change b.toNat &&& (63 : Nat) = b.toNat % 64
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  have hsh_lt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have htoBV : ((a.toInt64 >>> (b &&& 63).toInt64).toUInt64).toNat =
      (a.toBitVec.sshiftRight (b.toNat % 64)).toNat := by
    have hlt64' : (b.toBitVec &&& 63#64).toNat = b.toNat % 64 := by
      rw [BitVec.toNat_and]
      change b.toNat &&& 63 = b.toNat % 64
      exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
    have hms : (b.toBitVec &&& 63#64).msb = false := by
      rw [BitVec.msb_eq_decide, hlt64']; simp; omega
    have hsmod : ((b.toBitVec &&& 63#64).smod 64#64).toNat = b.toNat % 64 := by
      unfold BitVec.smod
      rw [hms, show (64#64 : BitVec 64).msb = false by decide]
      change ((b.toBitVec &&& 63#64) % 64#64).toNat = b.toNat % 64
      rw [BitVec.toNat_umod, hlt64', show (64#64 : BitVec 64).toNat = 64 from rfl,
        Nat.mod_eq_of_lt hsh_lt]
    have hbv : (a.toInt64 >>> (b &&& 63).toInt64).toBitVec =
        a.toBitVec.sshiftRight (b.toNat % 64) := by
      rw [Int64.toBitVec_shiftRight]
      change a.toBitVec.sshiftRight (((b.toBitVec &&& 63#64).smod 64#64).toNat) = _
      rw [hsmod]
    exact congrArg BitVec.toNat hbv
  rw [htoBV]
  apply Nat.eq_of_testBit_eq
  intro k
  dsimp only
  by_cases h64 : k < 64
  · rw [← BitVec.getElem_eq_testBit_toNat (h := h64), BitVec.getElem_sshiftRight]
    have hmsb : a.toBitVec.msb = decide (9223372036854775808 ≤ a.toNat) := by
      rw [BitVec.msb_eq_decide]
      change decide (2 ^ (64 - 1) ≤ a.toNat) = _
      rfl
    by_cases hz : b.toNat % 64 = 0
    · simp only [hz]
      change (a.toNat >>> 0).testBit k = _
      rw [Nat.shiftRight_zero]
      have : k < 64 - 0 := by omega
      simp [this, BitVec.getElem_eq_testBit_toNat]
    · by_cases hpos : a.toNat < 9223372036854775808
      · have hble : Nat.ble (a.toNat + 1) 9223372036854775808 = true :=
          Nat.ble_eq.mpr (by omega)
        simp only [hble, Bool.or_true, ↓reduceIte]
        change (a.toNat >>> (b.toNat % 64)).testBit k = _
        rw [Nat.testBit_shiftRight]
        split
        · simp [BitVec.getElem_eq_testBit_toNat, Nat.add_comm]
        · rename_i hge
          have hbig : a.toNat < 2 ^ (b.toNat % 64 + k) := by
            have : 63 ≤ b.toNat % 64 + k := by omega
            calc a.toNat < 2 ^ 63 := hpos
              _ ≤ 2 ^ (b.toNat % 64 + k) := Nat.pow_le_pow_right (by decide) this
          rw [Nat.testBit_lt_two_pow hbig, hmsb]
          simp [show ¬ (9223372036854775808 ≤ a.toNat) by omega]
      · have hbeq : Nat.beq (b.toNat % 64) 0 = false := by
          cases h : Nat.beq (b.toNat % 64) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hz
        have hble : Nat.ble (a.toNat + 1) 9223372036854775808 = false := by
          cases h : Nat.ble (a.toNat + 1) 9223372036854775808
          · rfl
          · have := Nat.ble_eq.mp h; omega
        simp only [hbeq, hble, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        change ((a.toNat >>> (b.toNat % 64)) |||
          (18446744073709551616 - (1 <<< (64 - b.toNat % 64)))).testBit k = _
        rw [Nat.testBit_or, Nat.testBit_shiftRight]
        have hmask_tb :
            ((18446744073709551616 - (1 <<< (64 - b.toNat % 64))).testBit k) =
              decide (64 - b.toNat % 64 ≤ k) := by
          have hsh : (1 <<< (64 - b.toNat % 64)) = 2 ^ (64 - b.toNat % 64) := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
          rw [hsh]
          have hsub : 18446744073709551616 - 2 ^ (64 - b.toNat % 64) =
              ((2 ^ (b.toNat % 64) - 1) <<< (64 - b.toNat % 64)) := by
            rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
            have : b.toNat % 64 + (64 - b.toNat % 64) = 64 := by omega
            rw [this]
          rw [hsub, Nat.testBit_shiftLeft]
          by_cases hk : 64 - b.toNat % 64 ≤ k
          · simp only [hk, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by omega)
          · simp [hk]
        rw [hmask_tb]
        split
        · rename_i hlt
          have hfls : decide (64 - b.toNat % 64 ≤ k) = false := decide_eq_false (by omega)
          rw [hfls, Bool.or_false, BitVec.getElem_eq_testBit_toNat, Nat.add_comm]; rfl
        · rename_i hge
          have htru : decide (64 - b.toNat % 64 ≤ k) = true := decide_eq_true (by omega)
          rw [htru, Bool.or_true, hmsb]
          exact (decide_eq_true (by omega)).symm
  · have hlt_rhs : (a.toBitVec.sshiftRight (b.toNat % 64)).toNat < 2 ^ k := by
      calc (a.toBitVec.sshiftRight (b.toNat % 64)).toNat < 2 ^ 64 := BitVec.isLt _
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow hlt_rhs]
    have hlt_lhs :
        (if (Nat.beq (b.toNat % 64) 0 || Nat.ble (a.toNat + 1) 9223372036854775808) = true
         then Nat.shiftRight a.toNat (b.toNat % 64)
         else Nat.lor (Nat.shiftRight a.toNat (b.toNat % 64))
                (18446744073709551616 - Nat.shiftLeft 1 (64 - b.toNat % 64))) < 2 ^ k := by
      have hlo : Nat.shiftRight a.toNat (b.toNat % 64) < 2 ^ 64 := by
        change a.toNat >>> (b.toNat % 64) < 2 ^ 64
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt
      split
      · exact Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))
      · have hmk : 18446744073709551616 - Nat.shiftLeft 1 (64 - b.toNat % 64) < 2 ^ 64 := by
          have : 0 < Nat.shiftLeft 1 (64 - b.toNat % 64) := by
            change 0 < 1 <<< (64 - b.toNat % 64)
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
          omega
        exact Nat.lt_of_lt_of_le (nat_lor_lt_two_pow hlo hmk)
          (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.testBit_lt_two_pow hlt_lhs

theorem xor_signBit_eq (a : UInt64) :
    Nat.xor a.toNat u64SignBit =
      if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit := by
  have ha := a.toNat_lt
  have hsb : u64SignBit = 2 ^ 63 := rfl
  apply Nat.eq_of_testBit_eq
  intro k
  change (a.toNat ^^^ u64SignBit).testBit k = _
  rw [Nat.testBit_xor, hsb, Nat.testBit_two_pow]
  by_cases hlt : a.toNat < 2 ^ 63
  · simp only [hlt, ↓reduceIte]
    have hadd : (a.toNat + 2 ^ 63) = (a.toNat ||| 2 ^ 63) := by
      rw [Nat.add_comm, Nat.or_comm]
      simpa using Nat.two_pow_add_eq_or_of_lt hlt 1
    rw [hadd, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 63 = k
    · subst hk; rw [Nat.testBit_lt_two_pow hlt]; simp
    · simp [hk]
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ 63 ≤ a.toNat := by omega
    have hsub_lt : a.toNat - 2 ^ 63 < 2 ^ 63 := by omega
    have ha_eq : a.toNat = (a.toNat - 2 ^ 63) ||| 2 ^ 63 := by
      rw [Nat.or_comm]
      have h := Nat.two_pow_add_eq_or_of_lt hsub_lt 1
      simp only [Nat.mul_one] at h
      rw [← h]; omega
    conv => lhs; rw [ha_eq, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 63 = k
    · subst hk; rw [Nat.testBit_lt_two_pow hsub_lt]; simp
    · simp [hk]

theorem cslt64_eq_slt (a b : UInt64) :
    cslt64 a.toNat b.toNat = if a.toInt64 < b.toInt64 then 1 else 0 := by
  unfold cslt64
  rw [u64_toNat_mod, u64_toNat_mod, xor_signBit_eq a, xor_signBit_eq b]
  have hlt_iff : a.toInt64 < b.toInt64 ↔
      (if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit) <
      (if b.toNat < u64SignBit then b.toNat + u64SignBit else b.toNat - u64SignBit) := by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have haBV : a.toBitVec.toNat = a.toNat := rfl
    have hbBV : b.toBitVec.toNat = b.toNat := rfl
    change a.toBitVec.slt b.toBitVec = true ↔ _
    rw [BitVec.slt_iff_toInt_lt]
    have hia : a.toBitVec.toInt =
        if a.toNat < 2 ^ 63 then (a.toNat : Int) else (a.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond, haBV]; split <;> split <;> omega
    have hib : b.toBitVec.toInt =
        if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond, hbBV]; split <;> split <;> omega
    rw [hia, hib]
    have hsb : u64SignBit = 2 ^ 63 := rfl
    rw [hsb]
    split <;> split <;> omega
  by_cases h : a.toInt64 < b.toInt64
  · simp only [h, ↓reduceIte]
    have h2 := hlt_iff.mp h
    have htru : Nat.ble
        ((if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit) + 1)
        (if b.toNat < u64SignBit then b.toNat + u64SignBit else b.toNat - u64SignBit) = true :=
      Nat.ble_eq.mpr h2
    simp only [htru, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have h2 : ¬ ((if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit) <
        (if b.toNat < u64SignBit then b.toNat + u64SignBit else b.toNat - u64SignBit)) :=
      fun hc => h (hlt_iff.mpr hc)
    have hfls : Nat.ble
        ((if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit) + 1)
        (if b.toNat < u64SignBit then b.toNat + u64SignBit else b.toNat - u64SignBit) = false :=
      Bool.eq_false_iff.mpr (fun hb => h2 (Nat.lt_of_succ_le (Nat.ble_eq.mp hb)))
    simp only [hfls, Bool.false_eq_true, ↓reduceIte]

theorem loadBytes_some_elem {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) :
    ∃ hlen : bs.length = n,
      ∀ k (hk : k < n), m.get? (a + BitVec.ofNat 64 k) = some (bs[k]'(by omega)) := by
  rw [mem_loadBytes_def] at h
  have hgen : ∀ (xs : List Nat) (ys : List UInt8),
      (xs.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id = some ys →
      ∃ hlen : ys.length = xs.length,
        ∀ k (hk : k < xs.length),
          m.get? (a + BitVec.ofNat 64 (xs[k]'hk)) = some (ys[k]'(by omega)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hy
      simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hy
      subst hy; exact ⟨rfl, fun _ hk => by simp at hk⟩
    | cons x rest ih =>
      intro ys hy
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hy
      cases hx : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hx] at hy; cases hy
      | some b =>
        rw [hx] at hy
        cases hr : (rest.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id with
        | none => rw [hr] at hy; cases hy
        | some bs' =>
          rw [hr] at hy
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hy
          subst hy
          obtain ⟨hlen, hrest⟩ := ih bs' hr
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => simpa using hx
          | succ j => simpa using hrest j (by simpa using hk)
  obtain ⟨hlen, hall⟩ := hgen (List.range n) bs h
  refine ⟨by simpa using hlen, fun k hk => ?_⟩
  have h1 := hall k (by simpa using hk)
  simpa [List.getElem_range] using h1

theorem int_ofBytes_eq_loadLE {mem : List Nat} {addr : Nat} :
    ∀ {n : Nat} {bs : List UInt8} (hlen : bs.length = n),
      (∀ k (hk : k < n), nthNat mem (addr + k) % 256 = (bs[k]'(by omega)).toNat) →
      (Int.ofBytes bs).toNat = loadLE mem addr n ∧ (Int.ofBytes bs).toNat < 256 ^ n := by
  intro n
  induction n generalizing addr with
  | zero =>
    intro bs hlen _
    cases bs with
    | nil => simp [Int.ofBytes, loadLE]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro bs hlen hall
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      have hlen' : rest.length = m := by simpa using hlen
      have h0 : nthNat mem addr % 256 = b.toNat := by simpa using hall 0 (by omega)
      have hrest : ∀ k (hk : k < m), nthNat mem (addr + 1 + k) % 256 = (rest[k]'(by omega)).toNat :=
        fun k hk => by
          have := hall (k + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      obtain ⟨heq, hlt⟩ := ih hlen' hrest
      have hnn : 0 ≤ Int.ofBytes rest := by
        clear ih hlen hlen' hrest heq hlt h0 hall
        induction rest with
        | nil => simp [Int.ofBytes]
        | cons x xs ihx =>
          have h0x : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
          have h1x : 0 ≤ Int.ofBytes xs := ihx
          rw [Int.ofBytes_cons]; omega
      have hval : (Int.ofBytes (b :: rest)).toNat = b.toNat + 256 * (Int.ofBytes rest).toNat := by
        rw [Int.ofBytes_cons]; omega
      rw [hval, loadLE, h0, heq]
      refine ⟨rfl, ?_⟩
      have hb : b.toNat < 256 := b.toNat_lt
      rw [Nat.pow_succ, Nat.mul_comm]
      have : 256 * (Int.ofBytes rest).toNat + 256 ≤ 256 * 256 ^ m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 hlt
      omega

theorem memLoad_implies_loadLE {mem : List Nat} {m : Mem 64} (hm : MemRel mem m)
    {w : Nat} (hw : 1 ≤ w) (hw8 : w ≤ 8) {addr mask v : UInt64}
    (hmask : mask.toNat = 256 ^ w - 1)
    (hld : AVM.memLoad m w false addr mask = some v) :
    inBounds mem.length addr.toNat w = true ∧ loadLE mem addr.toNat w = v.toNat := by
  unfold AVM.memLoad at hld
  cases hli : m.loadInt addr.toBitVec w with
  | none => rw [hli] at hld; cases hld
  | some iv =>
    rw [hli] at hld
    simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hld
    rw [mem_loadInt_def] at hli
    cases hlb : m.loadBytes addr.toBitVec w with
    | none => rw [hlb] at hli; cases hli
    | some bs =>
      rw [hlb] at hli
      simp only [Option.map_some, Option.some.injEq] at hli
      subst hli
      obtain ⟨hlen, hall⟩ := loadBytes_some_elem hlb
      have h0 := hm.2 (addr.toBitVec + BitVec.ofNat 64 0) (bs[0]'(by omega)) (hall 0 (by omega))
      have haddr_lt : addr.toNat < mem.length := by simpa using h0.1
      have haddr_bound : addr.toNat + w ≤ mem.length := by
        have hlast := hm.2 (addr.toBitVec + BitVec.ofNat 64 (w - 1))
          (bs[w - 1]'(by omega)) (hall (w - 1) (by omega))
        have hno_wrap : (addr.toBitVec + BitVec.ofNat 64 (w - 1)).toNat =
            addr.toNat + (w - 1) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hma : mem.length ≤ maxArenaLen := hm.1
          change (addr.toNat + (w - 1) % 2 ^ 64) % 2 ^ 64 = addr.toNat + (w - 1)
          rw [Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by unfold maxArenaLen at hma; omega)
        rw [hno_wrap] at hlast
        omega
      have hinb : inBounds mem.length addr.toNat w = true := by
        unfold inBounds
        simp only [Bool.and_eq_true, Nat.ble_eq]
        omega
      have hbytes : ∀ k (hk : k < w),
          nthNat mem (addr.toNat + k) % 256 = (bs[k]'(by omega)).toNat := by
        intro k hk
        have hkm := hm.2 (addr.toBitVec + BitVec.ofNat 64 k) (bs[k]'(by omega)) (hall k hk)
        have hno_wrap : (addr.toBitVec + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hma : mem.length ≤ maxArenaLen := hm.1
          change (addr.toNat + k % 2 ^ 64) % 2 ^ 64 = addr.toNat + k
          rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by unfold maxArenaLen at hma; omega)
        rw [hno_wrap] at hkm
        exact hkm.2
      obtain ⟨heq, hlt⟩ := int_ofBytes_eq_loadLE hlen hbytes
      refine ⟨hinb, ?_⟩
      rw [← hld, UInt64.toNat_and, hmask]
      have h256 : 256 ^ w ≤ 2 ^ 64 := by
        have : 256 ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]
        rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have huv : (UInt64.ofNat (Int.ofBytes bs).toNat).toNat = (Int.ofBytes bs).toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt h256)]
      rw [huv, show (256 ^ w - 1 : Nat) = 2 ^ (8 * w) - 1 by rw [Nat.pow_mul],
        Nat.and_two_pow_sub_one_eq_mod]
      have hlt2 : (Int.ofBytes bs).toNat < 2 ^ (8 * w) := by
        simpa [show 2 ^ (8 * w) = 256 ^ w by rw [Nat.pow_mul]] using hlt
      rw [Nat.mod_eq_of_lt hlt2, heq]

theorem storeLE_length (mem : List Nat) (addr val : Nat) :
    ∀ k, (storeLE mem addr val k).length = mem.length
  | 0 => rfl
  | k + 1 => by simp [storeLE, storeLE_length, setNat_length]

theorem nthNat_storeLE (mem : List Nat) (addr val k j : Nat)
    (hfit : addr + k ≤ mem.length) :
    nthNat (storeLE mem addr val k) j =
      if addr ≤ j ∧ j < addr + k then (val / 256 ^ (j - addr)) % 256 else nthNat mem j := by
  induction k generalizing mem addr val with
  | zero => simp [storeLE]; omega
  | succ m ih =>
    simp only [storeLE]
    rw [ih _ _ _ (by rw [setNat_length]; omega)]
    by_cases h1 : addr + 1 ≤ j ∧ j < addr + 1 + m
    · have h2 : addr ≤ j ∧ j < addr + (m + 1) := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      congr 3; omega
    · simp only [h1, ↓reduceIte]
      by_cases hj : j = addr
      · subst hj
        have h2 : j ≤ j ∧ j < j + (m + 1) := by omega
        simp only [h2, and_self, ↓reduceIte, nthNat_setNat_eq mem j (val % 256) (by omega),
          Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · have h2 : ¬ (addr ≤ j ∧ j < addr + (m + 1)) := by omega
        simp only [h2, ↓reduceIte, nthNat_setNat_ne _ _ _ _ (Ne.symm hj)]

theorem memStore_implies_storeLE {mem : List Nat} {m m' : Mem 64} (hm : MemRel mem m)
    {w : Nat} (hw : 1 ≤ w) (hw8 : w ≤ 8) {addr val : UInt64}
    (hst : AVM.memStore m w addr val = some m') :
    inBounds mem.length addr.toNat w = true ∧ MemRel (storeLE mem addr.toNat val.toNat w) m' := by
  unfold AVM.memStore at hst
  cases hli : m.loadInt addr.toBitVec w with
  | none => rw [hli] at hst; cases hst
  | some _ =>
    rw [hli] at hst
    simp only [Option.some.injEq] at hst
    subst hst
    have hld_ok : AVM.memLoad m w false addr (UInt64.ofNat (256 ^ w - 1)) =
        some (UInt64.ofNat (Int.toNat (Option.getD (m.loadInt addr.toBitVec w) 0)) &&&
          UInt64.ofNat (256 ^ w - 1)) := by
      simp [AVM.memLoad, hli]
    have h256_lt : 256 ^ w - 1 < 2 ^ 64 := by
      have h1 : 256 ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]
      have h2 : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 0 < 2 ^ (8 * w) := Nat.two_pow_pos _
      omega
    have hinb := (memLoad_implies_loadLE hm hw hw8
      (by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h256_lt]) hld_ok).1
    have hbounds : addr.toNat + w ≤ mem.length := by
      unfold inBounds at hinb
      simp only [Bool.and_eq_true, Nat.ble_eq] at hinb
      omega
    refine ⟨hinb, by rw [storeLE_length]; exact hm.1, ?_⟩
    intro p b hp
    rw [mem_storeInt_def, mem_storeBytes_def] at hp
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union] at hp
    have hlen_tb : (Int.toBytes w (val.toNat : Int)).length = w := Int.toBytes_length w _
    have htb_at := get?_At (Int.toBytes w (val.toNat : Int)) addr.toBitVec p (by omega)
    rw [htb_at] at hp
    have hmem_len : (storeLE mem addr.toNat val.toNat w).length = mem.length :=
      storeLE_length mem addr.toNat val.toNat w
    by_cases hhit : (p - addr.toBitVec).toNat < w
    · have hget_some : (Int.toBytes w (val.toNat : Int))[(p - addr.toBitVec).toNat]? =
          some ((Int.toBytes w (val.toNat : Int))[(p - addr.toBitVec).toNat]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hget_some, Option.some_or] at hp
      cases hp
      have hp_eq : p.toNat = addr.toNat + (p - addr.toBitVec).toNat := by
        have hma := hm.1
        have hsum : addr.toNat + (p - addr.toBitVec).toNat < 2 ^ 64 := by
          unfold maxArenaLen at hma; omega
        have h1 : addr.toBitVec + (p - addr.toBitVec) = p := by
          rw [BitVec.add_comm, BitVec.sub_add_cancel]
        have haddr_bv : addr.toBitVec.toNat = addr.toNat := rfl
        have h2 := congrArg BitVec.toNat h1
        rw [BitVec.toNat_add, haddr_bv, Nat.mod_eq_of_lt hsum] at h2
        exact h2.symm
      refine ⟨by omega, ?_⟩
      rw [nthNat_storeLE mem addr.toNat val.toNat w p.toNat hbounds]
      have hpin : addr.toNat ≤ p.toNat ∧ p.toNat < addr.toNat + w := by omega
      simp only [hpin, and_self, ↓reduceIte]
      have hidx_eq : p.toNat - addr.toNat = (p - addr.toBitVec).toNat := by omega
      rw [hidx_eq]
      -- Show `(Int.toBytes w val)[k].toNat = (val / 256^k) % 256`
      have htb_elem : ∀ (n : Nat) (v : Nat) (k : Nat) (hk : k < n),
          ((Int.toBytes n (v : Int))[k]'(by rw [Int.toBytes_length]; exact hk)).toNat =
            (v / 256 ^ k) % 256 := by
        intro n
        induction n with
        | zero => intro _ _ hk; omega
        | succ m ihm =>
          intro v k hk
          cases k with
          | zero =>
            simp only [Int.toBytes, List.getElem_cons_zero, Int.take, Nat.pow_zero, Nat.div_one]
            have h1 : ((v : Int) % (2 : Int) ^ 8).toNat = v % 256 := by omega
            rw [h1]
            change (UInt8.ofNat (v % 256)).toNat = v % 256
            rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))]
          | succ j =>
            simp only [Int.toBytes, List.getElem_cons_succ]
            have hdiv : ((v : Int) / 256) = ((v / 256 : Nat) : Int) := by omega
            have hrec := ihm (v / 256) j (by omega)
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at hrec
            simpa only [hdiv] using hrec
      rw [htb_elem w val.toNat _ hhit, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    · have hnone : (Int.toBytes w (val.toNat : Int))[(p - addr.toBitVec).toNat]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnone, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hp
      obtain ⟨hplt, hpb⟩ := hm.2 p b hp
      refine ⟨by omega, ?_⟩
      rw [nthNat_storeLE mem addr.toNat val.toNat w p.toNat hbounds]
      have hnot : ¬ (addr.toNat ≤ p.toNat ∧ p.toNat < addr.toNat + w) := by
        intro ⟨hge, hlt⟩
        have haddr_bv : addr.toBitVec.toNat = addr.toNat := rfl
        have hsub : (p - addr.toBitVec).toNat = p.toNat - addr.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [haddr_bv]; exact hge)), haddr_bv]
        omega
      simp only [hnot, ↓reduceIte]
      exact hpb

/-! ## 7. Code-Slice & Single-Instruction Stepping Helpers -/

@[expose] def LqbSliceAt (code : List Instr0) (pc : Nat) (chunk : List Instr0) : Prop :=
  ∀ k, k < chunk.length → getInstr? code (pc + k) = chunk[k]?

theorem getInstr?_eq_getElem? (code : List Instr0) (i : Nat) :
    getInstr? code i = code[i]? := by
  induction code generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem lqbSliceAt_drop {code chunk1 chunk2 : List Instr0} {pc : Nat}
    (h : LqbSliceAt code pc (chunk1 ++ chunk2)) :
    LqbSliceAt code pc chunk1 ∧ LqbSliceAt code (pc + chunk1.length) chunk2 := by
  constructor
  · intro k hk
    have := h k (by simp; omega)
    simpa [List.getElem?_append_left hk] using this
  · intro k hk
    have := h (chunk1.length + k) (by simp; omega)
    rw [← Nat.add_assoc] at this
    simpa [List.getElem?_append_right (Nat.le_add_right _ _)] using this

theorem step_single_instr {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {ins : Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hins : getInstr? fn.code st.pc = some ins) :
    stepMod0 m st = stepInstr m fn st ins := by
  simp [stepMod0, hfn, hins]

theorem reach_emitConst64 {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {dst : Nat} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hslice : LqbSliceAt fn.code st.pc (emitConst64 dst v))
    (hdst : dst < fn.numRegs) (hrlen : st.regs.length = fn.numRegs) :
    LqbReachIn m (emitConst64 dst v).length st
      { st with pc := st.pc + (emitConst64 dst v).length,
                regs := setNat st.regs dst v.toNat } := by
  unfold emitConst64 at hslice ⊢
  dsimp only at hslice ⊢
  by_cases hhi : (v.toNat / u32Mod == 0) = true
  · simp only [hhi, ↓reduceIte] at hslice ⊢
    have hhi0 : v.toNat / u32Mod = 0 := beq_iff_eq.mp hhi
    have hlo : v.toNat % u32Mod = v.toNat := Nat.mod_eq_of_lt (by unfold u32Mod at *; omega)
    have hi0 : getInstr? fn.code st.pc = some (mkConstLo dst (v.toNat % u32Mod)) := by
      simpa using hslice 0 (by simp)
    apply LqbReachIn.single
    rw [step_single_instr hfn hi0]
    simp [stepInstr, mkConstLo, mkInstr0, opKind, Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs),
      hlo]
  · have hhiF : (v.toNat / u32Mod == 0) = false := Bool.eq_false_iff.mpr hhi
    simp only [hhiF, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    have hi0 : getInstr? fn.code st.pc = some (mkConstLo dst (v.toNat % u32Mod)) := by
      simpa using hslice 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkConstHi dst (v.toNat / u32Mod)) := by
      simpa using hslice 1 (by simp)
    have h1 : stepMod0 m st =
        .cont { st with pc := st.pc + 1, regs := setNat st.regs dst (v.toNat % u32Mod) } := by
      rw [step_single_instr hfn hi0]
      simp [stepInstr, mkConstLo, mkInstr0, opKind,
        Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs)]
    have hhi_lt : v.toNat / u32Mod < u32Mod := by
      have hv := v.toNat_lt; unfold u32Mod; omega
    have h2 : stepMod0 m
        { st with pc := st.pc + 1, regs := setNat st.regs dst (v.toNat % u32Mod) } =
        .cont { st with pc := st.pc + 2, regs := setNat st.regs dst v.toNat } := by
      rw [step_single_instr
        (st := { st with pc := st.pc + 1, regs := setNat st.regs dst (v.toNat % u32Mod) }) hfn hi1]
      simp only [stepInstr, mkConstHi, mkInstr0, show opKind opConstHi = .constHi from rfl,
        Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs), ↓reduceIte]
      rw [nthNat_setNat_eq _ _ _ (by omega), Nat.mod_mod, Nat.mod_eq_of_lt hhi_lt]
      have hrecomb : v.toNat % u32Mod + (v.toNat / u32Mod) * u32Mod = v.toNat := by
        rw [Nat.mul_comm]; exact Nat.mod_add_div v.toNat u32Mod
      rw [hrecomb]
      have hset2 : ∀ (xs : List Nat) (i a b : Nat),
          setNat (setNat xs i a) i b = setNat xs i b := by
        intro xs; induction xs with
        | nil => intro _ _ _; rfl
        | cons x rest ih =>
          intro i a b; cases i with
          | zero => rfl
          | succ j => simp [setNat, ih]
      rw [hset2]
    exact ⟨_, h1, LqbReachIn.single h2⟩

theorem setNat_twice (xs : List Nat) (i a b : Nat) :
    setNat (setNat xs i a) i b = setNat xs i b := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ j => simp [setNat, ih]

theorem reach_constLo {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {dst imm : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some (mkConstLo dst imm))
    (hd : dst < fn.numRegs) :
    LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs dst (imm % u32Mod) } := by
  apply LqbReachIn.single
  rw [step_single_instr hfn hi]
  simp [stepInstr, mkConstLo, mkInstr0, opKind, Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs)]

theorem reach_mov {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {dst src : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some (mkMov dst src))
    (hd : dst < fn.numRegs) (hs : src < fn.numRegs) :
    LqbReachIn m 1 st
      { st with pc := st.pc + 1, regs := setNat st.regs dst (nthNat st.regs src % u64Mod) } := by
  apply LqbReachIn.single
  rw [step_single_instr hfn hi]
  simp [stepInstr, mkMov, mkInstr0, opKind,
    Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs),
    Nat.ble_eq.mpr (by omega : src + 1 ≤ fn.numRegs)]

theorem reach_bin {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {op dst s1 s2 : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some (mkBin op dst s1 s2))
    (hop : opKind op = .binOp)
    (hd : dst < fn.numRegs) (hs1 : s1 < fn.numRegs) (hs2 : s2 < fn.numRegs) :
    LqbReachIn m 1 st
      { st with pc := st.pc + 1,
                regs := setNat st.regs dst
                  (evalBinOp op (nthNat st.regs s1 % u64Mod) (nthNat st.regs s2 % u64Mod)) } := by
  apply LqbReachIn.single
  rw [step_single_instr hfn hi]
  simp [stepInstr, mkBin, mkInstr0, hop,
    Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs),
    Nat.ble_eq.mpr (by omega : s1 + 1 ≤ fn.numRegs),
    Nat.ble_eq.mpr (by omega : s2 + 1 ≤ fn.numRegs)]

theorem reach_emitMask32 {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {dst t0 : Nat} (hfn : getFn? m.fns st.fnIdx = some fn)
    (hslice : LqbSliceAt fn.code st.pc (emitMask32 dst t0))
    (hd : dst < fn.numRegs) (ht0 : t0 < fn.numRegs) (hne : dst ≠ t0)
    (hrlen : st.regs.length = fn.numRegs) :
    LqbReachIn m 2 st
      { st with pc := st.pc + 2,
                regs := setNat (setNat st.regs t0 0xFFFFFFFF) dst
                  (Nat.land (nthNat st.regs dst % u64Mod) 0xFFFFFFFF % u64Mod) } := by
  have hi0 : getInstr? fn.code st.pc = some (mkConstLo t0 0xFFFFFFFF) := by
    simpa [emitMask32] using hslice 0 (by simp [emitMask32])
  have hi1 : getInstr? fn.code (st.pc + 1) = some (mkBin opBand dst dst t0) := by
    simpa [emitMask32] using hslice 1 (by simp [emitMask32])
  have h1 := reach_constLo hfn hi0 ht0
  have h2 := reach_bin (st := { st with pc := st.pc + 1, regs := setNat st.regs t0 0xFFFFFFFF })
    hfn hi1 rfl hd hd ht0
  have h1' : LqbReachIn m 1 st
      { st with pc := st.pc + 1, regs := setNat st.regs t0 0xFFFFFFFF } := by
    simpa [u32Mod] using h1
  have hcomb := h1'.trans h2
  simpa [evalBinOp, nthNat_setNat_ne _ _ _ _ (Ne.symm hne),
    nthNat_setNat_eq _ _ _ (by omega : t0 < st.regs.length), u64Mod, Nat.add_assoc] using hcomb

theorem reach_emitSext {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {dst src t0 sh : Nat} (hfn : getFn? m.fns st.fnIdx = some fn)
    (hslice : LqbSliceAt fn.code st.pc (emitSext dst src t0 sh))
    (hd : dst < fn.numRegs) (hs : src < fn.numRegs) (ht0 : t0 < fn.numRegs)
    (hdt : dst ≠ t0) (hst : src ≠ t0) (hsh : sh < 64)
    (hrlen : st.regs.length = fn.numRegs) (v : UInt64) (hv : nthNat st.regs src = v.toNat) :
    ∃ lr',
      LqbReachIn m (emitSext dst src t0 sh).length st
        { st with pc := st.pc + (emitSext dst src t0 sh).length, regs := lr' } ∧
      lr'.length = fn.numRegs ∧
      nthNat lr' dst = (sext64 (UInt8.ofNat sh) v).toUInt64.toNat ∧
      (∀ i, i ≠ dst → i ≠ t0 → nthNat lr' i = nthNat st.regs i) := by
  unfold emitSext at hslice ⊢
  by_cases hsh0 : (sh == 0) = true
  · simp only [hsh0, ↓reduceIte] at hslice ⊢
    have h0 : sh = 0 := beq_iff_eq.mp hsh0
    subst h0
    have hi0 : getInstr? fn.code st.pc = some (mkMov dst src) := by simpa using hslice 0 (by simp)
    refine ⟨setNat st.regs dst (nthNat st.regs src % u64Mod), reach_mov hfn hi0 hd hs,
      by rw [setNat_length]; exact hrlen, ?_, fun i h1 _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hv, u64_toNat_mod]
    simp [sext64]
  · have hsh0F : (sh == 0) = false := Bool.eq_false_iff.mpr hsh0
    simp only [hsh0F, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    have hi0 : getInstr? fn.code st.pc = some (mkConstLo t0 sh) := by
      simpa using hslice 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkBin opShl dst src t0) := by
      simpa using hslice 1 (by simp)
    have hi2 : getInstr? fn.code (st.pc + 2) = some (mkBin opAshr dst dst t0) := by
      simpa using hslice 2 (by simp)
    have hsh32 : sh % u32Mod = sh := Nat.mod_eq_of_lt (by unfold u32Mod; omega)
    have h1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs t0 sh } := by
      simpa [hsh32] using reach_constLo hfn hi0 ht0
    let r1 := setNat st.regs t0 sh
    let vShl := v <<< UInt64.ofNat sh
    have h2 : LqbReachIn m 1 { st with pc := st.pc + 1, regs := r1 }
        { st with pc := st.pc + 2, regs := setNat r1 dst vShl.toNat } := by
      have hraw := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
        hfn hi1 rfl hd hs ht0
      have hs1 : nthNat r1 src % u64Mod = v.toNat := by
        rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hst), hv, u64_toNat_mod]
      have hs2 : nthNat r1 t0 % u64Mod = sh := by
        rw [nthNat_setNat_eq _ _ _ (by omega), Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
      have hev : evalBinOp opShl (nthNat r1 src % u64Mod) (nthNat r1 t0 % u64Mod) = vShl.toNat := by
        rw [hs1, hs2]
        have hsh_u64 : (UInt64.ofNat sh).toNat = sh := by
          simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
        simp only [evalBinOp, vShl, UInt64.toNat_shiftLeft, hsh_u64, Nat.mod_eq_of_lt hsh]
        rfl
      simpa [hev, Nat.add_assoc] using hraw
    let r2 := setNat r1 dst vShl.toNat
    have h3 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
        { st with pc := st.pc + 3,
                  regs := setNat r2 dst (sext64 (UInt8.ofNat sh) v).toUInt64.toNat } := by
      have hraw := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
        hfn hi2 rfl hd hd ht0
      have hd2 : nthNat r2 dst % u64Mod = vShl.toNat := by
        rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
      have ht2 : nthNat r2 t0 % u64Mod = sh := by
        rw [nthNat_setNat_ne _ _ _ _ hdt, nthNat_setNat_eq _ _ _ (by omega),
          Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
      have hev : evalBinOp opAshr (nthNat r2 dst % u64Mod) (nthNat r2 t0 % u64Mod) =
          (sext64 (UInt8.ofNat sh) v).toUInt64.toNat := by
        rw [hd2, ht2]
        have hsh_u64 : (UInt64.ofNat sh).toNat = sh := by
          simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
        have hsh_and : (UInt64.ofNat sh &&& 63) = UInt64.ofNat sh := by
          apply u64_eq_of_toNat_eq
          rw [UInt64.toNat_and, hsh_u64]
          change sh &&& 63 = sh
          rw [Nat.and_two_pow_sub_one_eq_mod sh 6, Nat.mod_eq_of_lt hsh]
        have hu8 : (UInt8.ofNat sh).toUInt64 = UInt64.ofNat sh := by
          apply u64_eq_of_toNat_eq
          rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hsh_u64]
        calc evalBinOp opAshr vShl.toNat sh
            = ashr64 vShl.toNat (UInt64.ofNat sh).toNat := by rw [hsh_u64]; rfl
          _ = (evalSra64 vShl (UInt64.ofNat sh)).toNat := ashr64_eq_evalSra64 _ _
          _ = (sext64 (UInt8.ofNat sh) v).toUInt64.toNat := by
            simp [evalSra64, sext64, hsh_and, hu8, vShl]
      simpa [hev, Nat.add_assoc] using hraw
    refine ⟨setNat r2 dst (sext64 (UInt8.ofNat sh) v).toUInt64.toNat,
      (h1.trans h2).trans h3, by simp [r2, r1, setNat_length, hrlen],
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega), fun i h1i h2i => ?_⟩
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm h1i), nthNat_setNat_ne _ _ _ _ (Ne.symm h1i),
      nthNat_setNat_ne _ _ _ _ (Ne.symm h2i)]

/-! ## 8. Structural Extraction of `lowerRB64` and `StateRel` -/

theorem swapPerm_invol (e i : Nat) : swapPerm e (swapPerm e i) = i := by
  unfold swapPerm
  by_cases h1 : i = 0
  · subst h1; by_cases he : e = 0 <;> simp [he]
  · by_cases h2 : i = e
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapPerm_lt {e n i : Nat} (he : e < n) (hi : i < n) : swapPerm e i < n := by
  unfold swapPerm
  split
  · exact he
  · split
    · omega
    · exact hi

theorem buildPcOffAux_len_and_get {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {ns rc : Nat} {code : Array RB64.Instr} {entry : Nat} :
    ∀ {idx rem acc : Nat} {offs : List Nat},
      buildPcOffAux fns fnPerm ns rc code entry idx rem acc = some offs →
      offs.length = rem + 1 ∧
      nthNat offs 0 = acc ∧
      ∀ k, k < rem →
        ∃ ins chunk,
          code[entry + idx + k]? = some ins ∧
          lowerInstr fns fnPerm (fun _ => 0) ns rc ins = some chunk ∧
          nthNat offs (k + 1) = nthNat offs k + chunk.length := by
  intro idx rem
  induction rem generalizing idx with
  | zero =>
    intro acc offs h
    simp only [buildPcOffAux, Option.some.injEq] at h
    subst h; exact ⟨rfl, rfl, fun _ hk => by omega⟩
  | succ m ih =>
    intro acc offs h
    unfold buildPcOffAux at h
    cases hc : code[entry + idx]? with
    | none => rw [hc] at h; cases h
    | some ins =>
      simp only [hc] at h
      cases hl : lowerInstr fns fnPerm (fun _ => 0) ns rc ins with
      | none => simp only [hl] at h; cases h
      | some chunk =>
        simp only [hl] at h
        cases hr : buildPcOffAux fns fnPerm ns rc code entry (idx + 1) m (acc + chunk.length) with
        | none => simp only [hr] at h; cases h
        | some rest =>
          simp only [hr, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, h0, hstep⟩ := ih hr
          refine ⟨by simp [hlen], rfl, fun k hk => ?_⟩
          cases k with
          | zero =>
            refine ⟨ins, chunk, by simpa using hc, hl, ?_⟩
            simpa [nthNat] using h0
          | succ j =>
            obtain ⟨ins', ch', hc', hl', hst'⟩ := hstep j (by omega)
            refine ⟨ins', ch', ?_, hl', by simpa [nthNat] using hst'⟩
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hc'

theorem lowerInstr_len_indep (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat)
    (m1 m2 : UInt32 → Nat) (ns rc : Nat) (ins : RB64.Instr) {c1 : List Instr0}
    (h1 : lowerInstr fns fnPerm m1 ns rc ins = some c1) :
    ∃ c2, lowerInstr fns fnPerm m2 ns rc ins = some c2 ∧ c2.length = c1.length := by
  cases ins with
  | core ci =>
    cases ci <;> simp only [lowerInstr, lowerCoreOp] at h1 ⊢
    all_goals first
      | exact ⟨c1, h1, rfl⟩
      | (cases h1; exact ⟨_, rfl, rfl⟩)
      | (cases h1)
  | opt oi => exact ⟨c1, h1, rfl⟩
  | amode _ => cases h1
  | fbr _ => cases h1

theorem lowerFnCodeAux_slice {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {ns rc : Nat} {code : Array RB64.Instr} {entry : Nat} {pcOff : List Nat} :
    ∀ {idx rem acc : Nat} {offs : List Nat} {out : List Instr0},
      buildPcOffAux fns fnPerm ns rc code entry idx rem acc = some offs →
      lowerFnCodeAux fns fnPerm ns rc code entry pcOff idx rem = some out →
      out.length = nthNat offs rem - acc ∧
      (∀ k, k < rem →
        ∃ ins chunk,
          code[entry + idx + k]? = some ins ∧
          lowerInstr fns fnPerm (fun t => nthNat pcOff (t.toNat - entry)) ns rc ins = some chunk ∧
          nthNat offs k ≥ acc ∧
          LqbSliceAt out (nthNat offs k - acc) chunk ∧
          nthNat offs (k + 1) = nthNat offs k + chunk.length) := by
  intro idx rem
  induction rem generalizing idx with
  | zero =>
    intro acc offs out hoff hl
    simp only [buildPcOffAux, Option.some.injEq] at hoff
    simp only [lowerFnCodeAux, Option.some.injEq] at hl
    subst hoff; subst hl
    exact ⟨by simp [nthNat], fun _ hk => by omega⟩
  | succ m ih =>
    intro acc offs out hoff hl
    unfold buildPcOffAux at hoff
    unfold lowerFnCodeAux at hl
    cases hc : code[entry + idx]? with
    | none => rw [hc] at hoff; cases hoff
    | some ins =>
      simp only [hc] at hoff hl
      cases hl0 : lowerInstr fns fnPerm (fun _ => 0) ns rc ins with
      | none => simp only [hl0] at hoff; cases hoff
      | some ch0 =>
        simp only [hl0] at hoff
        cases hl1 : lowerInstr fns fnPerm (fun t => nthNat pcOff (t.toNat - entry)) ns rc ins with
        | none => simp only [hl1] at hl; cases hl
        | some ch1 =>
          simp only [hl1] at hl
          obtain ⟨ch2, hch2, hlen_eq⟩ :=
            lowerInstr_len_indep fns fnPerm (fun _ => 0)
              (fun t => nthNat pcOff (t.toNat - entry)) ns rc ins hl0
          rw [hl1] at hch2; cases hch2
          cases hro : buildPcOffAux fns fnPerm ns rc code entry (idx + 1) m (acc + ch0.length) with
          | none => simp only [hro] at hoff; cases hoff
          | some restOff =>
            simp only [hro, Option.some.injEq] at hoff; cases hoff
            cases hrl : lowerFnCodeAux fns fnPerm ns rc code entry pcOff (idx + 1) m with
            | none => simp only [hrl] at hl; cases hl
            | some restOut =>
              simp only [hrl, Option.some.injEq] at hl; cases hl
              obtain ⟨hrestLen, hrestSlice⟩ := ih hro hrl
              have hacc_le : acc + ch0.length ≤ nthNat restOff m := by
                have hmono : ∀ (i r a : Nat) (os : List Nat),
                    buildPcOffAux fns fnPerm ns rc code entry i r a = some os →
                    ∀ j, j ≤ r → a ≤ nthNat os j := by
                  intro i r; induction r generalizing i with
                  | zero =>
                    intro a os ho j hj
                    simp only [buildPcOffAux, Option.some.injEq] at ho; subst ho
                    have : j = 0 := by omega
                    subst this; simp [nthNat]
                  | succ r' ihr =>
                    intro a os ho j hj
                    obtain ⟨_, h0, hst⟩ := buildPcOffAux_len_and_get ho
                    cases j with
                    | zero => rw [h0]; exact Nat.le_refl _
                    | succ j' =>
                      unfold buildPcOffAux at ho
                      cases hc' : code[entry + i]? with
                      | none => simp only [hc'] at ho; cases ho
                      | some ins' =>
                        simp only [hc'] at ho
                        cases hli' : lowerInstr fns fnPerm (fun _ => 0) ns rc ins' with
                        | none => simp only [hli'] at ho; cases ho
                        | some ch' =>
                          simp only [hli'] at ho
                          cases hrr : buildPcOffAux fns fnPerm ns rc code entry (i + 1) r'
                              (a + ch'.length) with
                          | none => simp only [hrr] at ho; cases ho
                          | some ros =>
                            simp only [hrr, Option.some.injEq] at ho; cases ho
                            have hle := ihr (i + 1) (a + ch'.length) ros hrr j' (by omega)
                            simpa [nthNat] using Nat.le_trans (Nat.le_add_right a ch'.length) hle
                exact hmono (idx + 1) m (acc + ch0.length) restOff hro m (Nat.le_refl _)
              refine ⟨by simp [List.length_append, hrestLen, nthNat, hlen_eq]; omega,
                fun k hk => ?_⟩
              cases k with
              | zero =>
                refine ⟨ins, ch1, by simpa using hc, hl1, Nat.le_refl _, ?_, ?_⟩
                · intro j hj
                  simp only [nthNat, Nat.sub_self, Nat.zero_add, getInstr?_eq_getElem?]
                  rw [List.getElem?_append_left hj]
                · obtain ⟨_, h0, _⟩ := buildPcOffAux_len_and_get hro
                  simpa [nthNat, hlen_eq] using h0
              | succ j =>
                obtain ⟨ins', ch', hc', hl', hge', hsl', hnext'⟩ := hrestSlice j (by omega)
                refine ⟨ins', ch', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hc', hl',
                  by simpa [nthNat] using Nat.le_trans (Nat.le_add_right acc ch0.length) hge',
                  ?_, by simpa [nthNat] using hnext'⟩
                intro t ht
                simp only [nthNat, getInstr?_eq_getElem?]
                have hpos : ch1.length ≤ nthNat restOff j - acc := by omega
                have hsub : nthNat restOff j - acc + t - ch1.length =
                    nthNat restOff j - (acc + ch0.length) + t := by omega
                rw [List.getElem?_append_right (by omega), hsub]
                have h2 := hsl' t ht
                simpa [getInstr?_eq_getElem?] using h2

private theorem emitCmp64_pos {o : CmpCode} {d ra rb t0 t1 : Nat} {ch : List Instr0}
    (h : emitCmp64 o d ra rb t0 t1 = some ch) : 0 < ch.length := by
  unfold emitCmp64 at h; split at h <;> cases h <;> simp

theorem lowerFn_spec {P : RB64.Prog} {fnPerm : Nat → Nat} {fn : RB64.FnInfo}
    {fn0 : FlatFn0} (h : lowerFn P fnPerm fn = some fn0) :
    fn.numSlots.toNat + 3 ≤ maxRegs ∧
    fn.retCount.toNat ≤ 1 ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    fn0.numArgs = fn.arity.toNat ∧
    fn0.numRegs = fn.numSlots.toNat + 3 ∧
    ∃ pcOff,
      pcOff.length = fn.codeLen.toNat + 1 ∧
      nthNat pcOff 0 = 0 ∧
      nthNat pcOff fn.codeLen.toNat = fn0.code.length ∧
      ∀ k, k < fn.codeLen.toNat →
        ∃ ins chunk,
          P.code[fn.entry.toNat + k]? = some ins ∧
          lowerInstr P.fns fnPerm (fun t => nthNat pcOff (t.toNat - fn.entry.toNat))
            fn.numSlots.toNat fn.retCount.toNat ins = some chunk ∧
          LqbSliceAt fn0.code (nthNat pcOff k) chunk ∧
          nthNat pcOff (k + 1) = nthNat pcOff k + chunk.length ∧
          nthNat pcOff k < fn0.code.length := by
  unfold lowerFn at h
  dsimp only at h
  split at h; · cases h
  rename_i hok
  have hok' : (decide (fn.numSlots.toNat + 3 ≤ maxRegs) &&
      decide (fn.retCount.toNat ≤ 1) && decide (fn.arity.toNat ≤ fn.numSlots.toNat)) = true := by
    cases hcond : (decide (fn.numSlots.toNat + 3 ≤ maxRegs) &&
        decide (fn.retCount.toNat ≤ 1) && decide (fn.arity.toNat ≤ fn.numSlots.toNat))
    · simp [hcond] at hok
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok'
  cases hpo : buildPcOffAux P.fns fnPerm fn.numSlots.toNat fn.retCount.toNat
      P.code fn.entry.toNat 0 fn.codeLen.toNat 0 with
  | none => simp only [hpo] at h; cases h
  | some pcOff =>
    simp only [hpo] at h
    cases hlc : lowerFnCodeAux P.fns fnPerm fn.numSlots.toNat fn.retCount.toNat
        P.code fn.entry.toNat pcOff 0 fn.codeLen.toNat with
    | none => simp only [hlc] at h; cases h
    | some code =>
      simp only [hlc] at h
      by_cases hclen : code.length < u32Mod
      · simp only [hclen, ↓reduceIte, Option.some.injEq] at h
        cases h
        obtain ⟨hpolen, hpo0, _⟩ := buildPcOffAux_len_and_get hpo
        obtain ⟨hcodelen, hslice⟩ := lowerFnCodeAux_slice hpo hlc
        rw [Nat.sub_zero] at hcodelen
        refine ⟨h1, h2, h3, rfl, rfl, pcOff, hpolen, hpo0, hcodelen.symm, fun k hk => ?_⟩
        obtain ⟨ins, chunk, hc, hl, _, hsl, hnext⟩ := hslice k hk
        have hne_chunk : 0 < chunk.length := by
          have hc64 : ∀ d v, 0 < (emitConst64 d v).length := fun d v => by
            unfold emitConst64; dsimp only; split <;> simp
          have hld : ∀ op d b t disp, 0 < (emitLoadDisp op d b t disp).length :=
            fun _ _ _ _ _ => by unfold emitLoadDisp; split <;> simp
          have hst : ∀ op v b t disp, 0 < (emitStoreDisp op v b t disp).length :=
            fun _ _ _ _ _ => by unfold emitStoreDisp; split <;> simp
          cases ins with
          | core ci =>
            cases ci <;> simp only [lowerInstr, lowerCoreOp] at hl
            all_goals first
              | (cases hl; first
                  | exact hc64 _ _
                  | exact hld _ _ _ _ _
                  | exact hst _ _ _ _ _
                  | (simp [emitMask32]; done))
              | (cases hl; done)
              | (split at hl <;>
                   first
                     | (cases hl; simp; done)
                     | (cases hl; done)
                     | (split at hl <;>
                          first
                            | (cases hl; simp; done)
                            | (cases hl; done)
                            | (split at hl <;>
                                 first | (cases hl; simp; done) | (cases hl; done))))
          | opt oi =>
            cases oi <;> simp only [lowerInstr, lowerOptOp] at hl
            · split at hl
              · exact emitCmp64_pos hl
              · split at hl
                · split at hl
                  · exact emitCmp64_pos hl
                  · cases hc' : emitCmp64 _ _ _ _ _ _ with
                    | none => rw [hc'] at hl; cases hl
                    | some bd =>
                      rw [hc'] at hl
                      have hbd := emitCmp64_pos hc'
                      dsimp only at hl
                      split at hl <;> (cases hl; simp; try omega)
                · cases hl
            · split at hl
              · split at hl <;> first | (cases hl; simp; try omega; done) | (cases hl; done)
              · split at hl
                · split at hl <;> first | (cases hl; simp; try omega; done) | (cases hl; done)
                · cases hl
            all_goals first
              | (cases hl; simp [emitMask32]; done)
              | (cases hl; done)
          | amode _ => cases hl
          | fbr _ => cases hl
        have hle_end : nthNat pcOff (k + 1) ≤ nthNat pcOff fn.codeLen.toNat := by
          have hinc : ∀ j, j < fn.codeLen.toNat → nthNat pcOff j ≤ nthNat pcOff (j + 1) := by
            intro j hj
            obtain ⟨_, chj, _, _, _, _, hnj⟩ := hslice j hj
            omega
          have htr : ∀ d, k + 1 + d ≤ fn.codeLen.toNat →
              nthNat pcOff (k + 1) ≤ nthNat pcOff (k + 1 + d) := by
            intro d; induction d with
            | zero => intro _; exact Nat.le_refl _
            | succ d' ihd =>
              intro hle
              exact Nat.le_trans (ihd (by omega))
                (by simpa [Nat.add_assoc] using hinc (k + 1 + d') (by omega))
          have := htr (fn.codeLen.toNat - (k + 1)) (by omega)
          simpa [Nat.add_sub_of_le (show k + 1 ≤ fn.codeLen.toNat by omega)] using this
        refine ⟨ins, chunk, by simpa using hc, hl, by simpa using hsl, hnext, by dsimp only; omega⟩
      · simp only [hclen, ↓reduceIte] at h; cases h

theorem lowerFnsAux_get {P : RB64.Prog} {ei : Nat} :
    ∀ {idx rem : Nat} {fns : List FlatFn0},
      lowerFnsAux P ei idx rem = some fns →
      fns.length = rem ∧
      ∀ k, k < rem →
        ∃ fn fn0,
          P.fns[swapPerm ei (idx + k)]? = some fn ∧
          getFn? fns k = some fn0 ∧
          lowerFn P (swapPerm ei) fn = some fn0 := by
  intro idx rem
  induction rem generalizing idx with
  | zero =>
    intro fns h
    simp only [lowerFnsAux, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    intro fns h
    unfold lowerFnsAux at h
    dsimp only at h
    cases hf : P.fns[swapPerm ei idx]? with
    | none => simp only [hf] at h; cases h
    | some fn =>
      simp only [hf] at h
      cases hlf : lowerFn P (swapPerm ei) fn with
      | none => simp only [hlf] at h; cases h
      | some fn0 =>
        simp only [hlf] at h
        cases hr : lowerFnsAux P ei (idx + 1) m with
        | none => simp only [hr] at h; cases h
        | some rest =>
          simp only [hr, Option.some.injEq] at h; cases h
          obtain ⟨hlen, hrest⟩ := ih hr
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => exact ⟨fn, fn0, by simpa using hf, rfl, hlf⟩
          | succ j =>
            obtain ⟨fn', fn0', hf', hg', hlf'⟩ := hrest j (by omega)
            exact ⟨fn', fn0', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hf', hg', hlf'⟩

theorem wfRange_get {code : Array RB64.Instr} {fns : Array RB64.FnInfo} {fn : RB64.FnInfo} :
    ∀ {start count : Nat},
      RB64.wfRange code fns fn start count = true →
      ∀ k, k < count → ∃ ins, code[start + k]? = some ins ∧ ins.wf fns fn = true := by
  intro start count
  induction count generalizing start with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro h k hk
    unfold RB64.wfRange at h
    cases hc : code[start]? with
    | none => simp only [hc] at h; cases h
    | some ins =>
      simp only [hc] at h
      obtain ⟨hw1, hwr⟩ := (Bool.and_eq_true _ _).mp h
      cases k with
      | zero => exact ⟨ins, by simpa using hc, hw1⟩
      | succ j =>
        obtain ⟨ins', hc', hw'⟩ := ih hwr j (by omega)
        exact ⟨ins', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hc', hw'⟩

theorem progWf_fn {P : RB64.Prog} (hwf : P.wf = true) {i : Nat} {fn : RB64.FnInfo}
    (hfn : P.fns[i]? = some fn) :
    0 < fn.codeLen.toNat ∧
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    RB64.wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold RB64.Prog.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  have hall := Array.all_eq_true.mp hwf.2
  have hi : i < P.fns.size :=
    if hlt : i < P.fns.size then hlt
    else by rw [Array.getElem?_eq_none (by omega)] at hfn; cases hfn
  have h1 := hall i hi
  have hget : P.fns[i] = fn := by
    have := Array.getElem?_eq_getElem hi
    rw [hfn] at this; exact Option.some.inj this.symm
  rw [hget] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- Relation between a lowered `RB64` frame and an `LQB0` saved call frame. -/

theorem progClosed_fallthrough {P : RB64.Prog} (hclosed : P.closed = true)
    {i : Nat} {fn : RB64.FnInfo} (hfn : P.fns[i]? = some fn)
    {pc : Nat} (_hlo : fn.entry.toNat ≤ pc) (hhi : pc < fn.entry.toNat + fn.codeLen.toNat)
    {ins : RB64.Instr} (hins : P.code[pc]? = some ins)
    (hnt : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat := by
  if hlt : pc + 1 < fn.entry.toNat + fn.codeLen.toNat then
    exact hlt
  else
    exfalso
    have heq : pc = fn.entry.toNat + fn.codeLen.toNat - 1 := by omega
    unfold RB64.Prog.closed at hclosed
    have hall := Array.all_eq_true.mp hclosed
    have hi : i < P.fns.size :=
      if hlti : i < P.fns.size then hlti
      else by rw [Array.getElem?_eq_none (by omega)] at hfn; cases hfn
    have h1 := hall i hi
    have hget : P.fns[i] = fn := by
      have := Array.getElem?_eq_getElem hi; rw [hfn] at this; exact Option.some.inj this.symm
    rw [hget] at h1
    unfold RB64.FnInfo.closed at h1
    rw [← heq, hins] at h1
    simp only [hnt] at h1
    cases h1

theorem reach_load_disp {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {opLd w d b t0 : Nat} {disp : UInt64} {mMem : Mem 64} {mask v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hop : opKind opLd = .load) (hw : memOpWidth opLd = w)
    (hw1 : 1 ≤ w) (hw8 : w ≤ 8) (hmask : mask.toNat = 256 ^ w - 1)
    (hslice : LqbSliceAt fn0.code st.pc (emitLoadDisp opLd d b t0 disp))
    (hd : d < fn0.numRegs) (hb : b < fn0.numRegs) (ht0 : t0 < fn0.numRegs) (hbt : b ≠ t0)
    (hrlen : st.regs.length = fn0.numRegs) (hmem : MemRel st.mem mMem)
    {vb : UInt64} (hvb : nthNat st.regs b = vb.toNat)
    (hld : AVM.memLoad mMem w false (vb + disp) mask = some v) :
    ∃ lr',
      LqbReachIn m (emitLoadDisp opLd d b t0 disp).length st
        { st with pc := st.pc + (emitLoadDisp opLd d b t0 disp).length, regs := lr' } ∧
      lr'.length = fn0.numRegs ∧
      nthNat lr' d = v.toNat ∧
      (∀ i, i ≠ d → i ≠ t0 → nthNat lr' i = nthNat st.regs i) := by
  obtain ⟨hinb, hval⟩ := memLoad_implies_loadLE hmem hw1 hw8 hmask hld
  unfold emitLoadDisp at hslice ⊢
  by_cases hd0 : (disp == 0) = true
  · simp only [hd0, ↓reduceIte] at hslice ⊢
    have hdisp0 : disp = 0 := beq_iff_eq.mp hd0
    subst hdisp0
    have hadd0 : vb + 0 = vb := by simp
    rw [hadd0] at hinb hval
    have hi0 : getInstr? fn0.code st.pc = some (mkLoad opLd d b) := by
      simpa using hslice 0 (by simp)
    have hstep : stepMod0 m st =
        .cont { st with pc := st.pc + 1, regs := setNat st.regs d v.toNat } := by
      rw [step_single_instr hfn hi0]
      simp [stepInstr, mkLoad, mkInstr0, hop, hw,
        Nat.ble_eq.mpr (by omega : d + 1 ≤ fn0.numRegs),
        Nat.ble_eq.mpr (by omega : b + 1 ≤ fn0.numRegs), hvb, hinb, hval]
    refine ⟨_, LqbReachIn.single hstep, by rw [setNat_length]; exact hrlen,
      nthNat_setNat_eq _ _ _ (by omega), fun i h1 _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
  · have hd0F : (disp == 0) = false := Bool.eq_false_iff.mpr hd0
    simp only [hd0F, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    have hr1 := reach_emitConst64 (dst := t0) (v := disp) hfn hsl1 ht0 hrlen
    let r1 := setNat st.regs t0 disp.toNat
    have hi1 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length) =
        some (mkBin opAdd t0 b t0) := by simpa using hsl2 0 (by simp)
    have hi2 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length + 1) =
        some (mkLoad opLd d t0) := by simpa [Nat.add_assoc] using hsl2 1 (by simp)
    have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 t0 disp).length, regs := r1 })
      hfn hi1 rfl ht0 hb ht0
    have hadd_ev : evalBinOp opAdd (nthNat r1 b % u64Mod) (nthNat r1 t0 % u64Mod) =
        (vb + disp).toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hbt), hvb, u64_toNat_mod,
        nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
      simp [evalBinOp, UInt64.toNat_add, u64Mod]
    rw [hadd_ev] at hr2
    let r2 := setNat r1 t0 (vb + disp).toNat
    have hst3 : stepMod0 m { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 } =
        .cont { st with pc := st.pc + (emitConst64 t0 disp).length + 2,
                        regs := setNat r2 d v.toNat } := by
      rw [step_single_instr
        (st := { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 }) hfn hi2]
      have hrt0 : nthNat r2 t0 % u64Mod = (vb + disp).toNat := by
        rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
      simp only [stepInstr, mkLoad, mkInstr0, hop, hw,
        Nat.ble_eq.mpr (by omega : d + 1 ≤ fn0.numRegs),
        Nat.ble_eq.mpr (by omega : t0 + 1 ≤ fn0.numRegs), Bool.and_self, ↓reduceIte]
      rw [hrt0, hinb, hval]
      simp [Nat.add_assoc]
    have htot := (hr1.trans hr2).trans (LqbReachIn.single hst3)
    refine ⟨setNat r2 d v.toNat, by simpa [List.length_append, Nat.add_assoc] using htot,
      by simp [r2, r1, setNat_length, hrlen],
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega), fun i h1i h2i => ?_⟩
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm h1i), nthNat_setNat_ne _ _ _ _ (Ne.symm h2i),
      nthNat_setNat_ne _ _ _ _ (Ne.symm h2i)]

theorem reach_store_disp {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {opSt w v b t0 : Nat} {disp : UInt64} {mMem mMem' : Mem 64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hop : opKind opSt = .store) (hw : memOpWidth opSt = w)
    (hw1 : 1 ≤ w) (hw8 : w ≤ 8)
    (hslice : LqbSliceAt fn0.code st.pc (emitStoreDisp opSt v b t0 disp))
    (hv : v < fn0.numRegs) (hb : b < fn0.numRegs) (ht0 : t0 < fn0.numRegs)
    (hvt : v ≠ t0) (hbt : b ≠ t0)
    (hrlen : st.regs.length = fn0.numRegs) (hmem : MemRel st.mem mMem)
    {vv vb : UInt64} (hvv : nthNat st.regs v = vv.toNat) (hvb : nthNat st.regs b = vb.toNat)
    (hst : AVM.memStore mMem w (vb + disp) vv = some mMem') :
    ∃ lr',
      LqbReachIn m (emitStoreDisp opSt v b t0 disp).length st
        { st with pc := st.pc + (emitStoreDisp opSt v b t0 disp).length,
                  regs := lr', mem := storeLE st.mem (vb + disp).toNat vv.toNat w } ∧
      lr'.length = fn0.numRegs ∧
      MemRel (storeLE st.mem (vb + disp).toNat vv.toNat w) mMem' ∧
      (∀ i, i ≠ t0 → nthNat lr' i = nthNat st.regs i) := by
  obtain ⟨hinb, hmem'⟩ := memStore_implies_storeLE hmem hw1 hw8 hst
  unfold emitStoreDisp at hslice ⊢
  by_cases hd0 : (disp == 0) = true
  · simp only [hd0, ↓reduceIte] at hslice ⊢
    have hdisp0 : disp = 0 := beq_iff_eq.mp hd0
    subst hdisp0
    have hadd0 : vb + 0 = vb := by simp
    rw [hadd0] at hinb hmem' ⊢
    have hi0 : getInstr? fn0.code st.pc = some (mkStore opSt b v) := by
      simpa using hslice 0 (by simp)
    have hstep : stepMod0 m st =
        .cont { st with pc := st.pc + 1, mem := storeLE st.mem vb.toNat vv.toNat w } := by
      rw [step_single_instr hfn hi0]
      simp [stepInstr, mkStore, mkInstr0, hop, hw,
        Nat.ble_eq.mpr (by omega : b + 1 ≤ fn0.numRegs),
        Nat.ble_eq.mpr (by omega : v + 1 ≤ fn0.numRegs), hvb, hvv, hinb]
    exact ⟨st.regs, LqbReachIn.single hstep, hrlen, hmem', fun _ _ => rfl⟩
  · have hd0F : (disp == 0) = false := Bool.eq_false_iff.mpr hd0
    simp only [hd0F, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    have hr1 := reach_emitConst64 (dst := t0) (v := disp) hfn hsl1 ht0 hrlen
    let r1 := setNat st.regs t0 disp.toNat
    have hi1 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length) =
        some (mkBin opAdd t0 b t0) := by simpa using hsl2 0 (by simp)
    have hi2 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length + 1) =
        some (mkStore opSt t0 v) := by simpa [Nat.add_assoc] using hsl2 1 (by simp)
    have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 t0 disp).length, regs := r1 })
      hfn hi1 rfl ht0 hb ht0
    have hadd_ev : evalBinOp opAdd (nthNat r1 b % u64Mod) (nthNat r1 t0 % u64Mod) =
        (vb + disp).toNat := by
      rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hbt), hvb, u64_toNat_mod,
        nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
      simp [evalBinOp, UInt64.toNat_add, u64Mod]
    rw [hadd_ev] at hr2
    let r2 := setNat r1 t0 (vb + disp).toNat
    have hst3 : stepMod0 m { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 } =
        .cont { st with pc := st.pc + (emitConst64 t0 disp).length + 2, regs := r2,
                        mem := storeLE st.mem (vb + disp).toNat vv.toNat w } := by
      rw [step_single_instr
        (st := { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 }) hfn hi2]
      have hrt0 : nthNat r2 t0 % u64Mod = (vb + disp).toNat := by
        rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
      have hrv : nthNat r2 v % u64Mod = vv.toNat := by
        rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hvt), nthNat_setNat_ne _ _ _ _ (Ne.symm hvt),
          hvv, u64_toNat_mod]
      simp only [stepInstr, mkStore, mkInstr0, hop, hw,
        Nat.ble_eq.mpr (by omega : t0 + 1 ≤ fn0.numRegs),
        Nat.ble_eq.mpr (by omega : v + 1 ≤ fn0.numRegs), Bool.and_self, ↓reduceIte]
      rw [hrt0, hinb, hrv]
      simp [Nat.add_assoc]
    refine ⟨r2, by simpa [List.length_append, Nat.add_assoc] using
      (hr1.trans hr2).trans (LqbReachIn.single hst3),
      by simp [r2, r1, setNat_length, hrlen], hmem', fun i hi => ?_⟩
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hi), nthNat_setNat_ne _ _ _ _ (Ne.symm hi)]

theorem reach_jnz_branch {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {c tgt : Nat} (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hi : getInstr? fn0.code st.pc = some (mkJnz c tgt))
    (hc : c < fn0.numRegs) (htgt : tgt < fn0.code.length) :
    LqbReachIn m 1 st
      { st with pc := if Nat.beq (nthNat st.regs c % u64Mod) 0 then st.pc + 1 else tgt } := by
  apply LqbReachIn.single
  rw [step_single_instr hfn hi]
  simp only [stepInstr, mkJnz, mkInstr0, show opKind opJnz = .jnz from rfl,
    Nat.ble_eq.mpr (by omega : c + 1 ≤ fn0.numRegs),
    Nat.ble_eq.mpr (by omega : tgt + 1 ≤ fn0.code.length), Bool.and_self, ↓reduceIte]
  by_cases h0 : Nat.beq (nthNat st.regs c % u64Mod) 0 = true <;> simp [h0]


end

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
