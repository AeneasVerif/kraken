/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
import LeanQbe.T.OpsLemmas

/-!
# Bitwise, Memory, Multi-Step Combinators & Structural Lemmas for `Accel/FromRB64`

Internal helper lemmas and reusable multi-step `LQB0` execution combinators (`reach_const64_binop`,
`reach_constLo_bin_rhs`, `reach_constLo_bin_lhs`, `reach_append_mask32`, `reach_sext3`,
`reach_cmp64_family`, `reach_load_disp`, `reach_store_disp`) supporting `FromRB64CoreSim` and
`FromRB64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. List, Register-File & Arithmetic Equivalence Lemmas -/

public theorem nthNat_eq_getD (xs : List Nat) (i : Nat) : nthNat xs i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih => cases i with | zero => rfl | succ i' => simpa [nthNat] using ih i'

public theorem nthNat_setNat_eq (xs : List Nat) (i v : Nat) (h : i < xs.length) :
    nthNat (setNat xs i v) i = v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j (by simpa using h)

public theorem nthNat_setNat_ne (xs : List Nat) (i j v : Nat) (hne : i ≠ j) :
    nthNat (setNat xs i v) j = nthNat xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => cases j with | zero => exact absurd rfl hne | succ _ => rfl
    | succ m => cases j with | zero => rfl | succ k => exact ih m k (by omega)

public theorem setNat_length (xs : List Nat) (i v : Nat) : (setNat xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ _ => simp [setNat, ih]

public theorem setNat_twice (xs : List Nat) (i a b : Nat) :
    setNat (setNat xs i a) i b = setNat xs i b := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ _ => simp [setNat, ih]

public theorem nthNat_append_left (xs ys : List Nat) (i : Nat) (h : i < xs.length) :
    nthNat (xs ++ ys) i = nthNat xs i := by
  rw [nthNat_eq_getD, nthNat_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left h]

public theorem nthNat_append_right (xs ys : List Nat) (i : Nat) (h : xs.length ≤ i) :
    nthNat (xs ++ ys) i = nthNat ys (i - xs.length) := by
  rw [nthNat_eq_getD, nthNat_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right h]

public theorem nthNat_replicate_zero (n i : Nat) : nthNat (List.replicate n 0) i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ _ ih => cases i with | zero => rfl | succ j => exact ih j

public theorem nthNat_eq_getD_map_toNat (xs : List UInt64) (i : Nat) :
    nthNat (xs.map UInt64.toNat) i = (xs.getD i 0).toNat := by
  induction xs generalizing i with
  | nil => simp [nthNat]
  | cons _ _ ih => cases i with | zero => rfl | succ j => simpa [nthNat] using ih j

public theorem sliceRegs_eq_readSlice {ns : Nat} {rf : List UInt64} {lr : List Nat}
    (hrel : RegsRel ns rf lr) (base count : Nat) (hb : base + count ≤ ns) :
    sliceRegs lr base count = (AVM.readSlice rf base count).map UInt64.toNat := by
  induction count generalizing base with
  | zero => rfl
  | succ _ ih =>
    simp only [sliceRegs, AVM.readSlice, List.map_cons]
    rw [hrel.2.2 base (by omega), ih (base + 1) (by omega)]

public theorem regsRel_set_scratch {ns : Nat} {rf : List UInt64} {lr : List Nat}
    (hrel : RegsRel ns rf lr) {t v : Nat} (ht : ns ≤ t) :
    RegsRel ns rf (setNat lr t v) := by
  refine ⟨hrel.1, by rw [setNat_length]; exact hrel.2.1, fun i hi => ?_⟩
  rw [nthNat_setNat_ne _ _ _ _ (by omega)]
  exact hrel.2.2 i hi

public theorem regsRel_of_slot_eq {ns : Nat} {frame : List UInt64} {regs lr' : List Nat}
    {d : Slot} {v : UInt64}
    (hregs : RegsRel ns frame regs) (hlen : lr'.length = ns + 3)
    (hdst : nthNat lr' d.toNat = v.toNat)
    (hoth : ∀ i, i < ns → i ≠ d.toNat → nthNat lr' i = nthNat regs i) :
    RegsRel ns (AVM.frameSet frame d v) lr' := by
  refine ⟨by simp [AVM.frameSet, hregs.1], hlen, fun i hi => ?_⟩
  by_cases hid : i = d.toNat
  · subst hid; rw [hdst]; simp [AVM.frameSet, List.getD_eq_getElem?_getD, hregs.1, hi]
  · rw [hoth i hi hid, hregs.2.2 i hi]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hid)]

public theorem regsRel_set_slot {ns : Nat} {rf : List UInt64} {lr : List Nat}
    (hrel : RegsRel ns rf lr) {d : Slot} (hd : d.toNat < ns) (v : UInt64) :
    RegsRel ns (AVM.frameSet rf d v) (setNat lr d.toNat v.toNat) :=
  regsRel_of_slot_eq hrel (by rw [setNat_length]; exact hrel.2.1)
    (nthNat_setNat_eq _ _ _ (by have := hrel.2.1; omega))
    (fun _ _ hne => nthNat_setNat_ne _ _ _ _ (Ne.symm hne))

public theorem regsRel_initFrame {ns nr : Nat} (args : List UInt64)
    (hnr : nr = ns + 3) (hfit : args.length ≤ ns) :
    RegsRel ns (AVM.initFrame ns args)
      (args.map UInt64.toNat ++ List.replicate (nr - args.length) 0) := by
  have htake : args.take ns = args := List.take_of_length_le hfit
  refine ⟨by simp [AVM.initFrame]; omega, by simp [hnr]; omega, fun i hi => ?_⟩
  by_cases hia : i < args.length
  · rw [nthNat_append_left _ _ _ (by simp; omega), nthNat_eq_getD_map_toNat]
    simp only [AVM.initFrame, htake, List.getD_eq_getElem?_getD, List.getElem?_append_left hia]
  · rw [nthNat_append_right _ _ _ (by simp; omega), nthNat_replicate_zero]
    simp only [AVM.initFrame, htake, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    simp [show i - args.length < ns - args.length by omega]

public theorem u64_toNat_mod (v : UInt64) : v.toNat % u64Mod = v.toNat :=
  Nat.mod_eq_of_lt v.toNat_lt

public theorem mask32_land_u64 (v : UInt64) :
    Nat.land v.toNat 0xFFFFFFFF % u64Mod = (v &&& mask32).toNat := by
  rw [UInt64.toNat_and]
  have hlt : Nat.land v.toNat 0xFFFFFFFF < u64Mod := by
    change (v.toNat &&& (2 ^ 32 - 1)) < 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt hlt]; rfl

public theorem sub64_eq_u64 (a b : UInt64) : sub64 a.toNat b.toNat = (a - b).toNat := by
  unfold sub64 u64Mod
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt64.toNat_sub, Nat.mod_eq_of_lt hb]
  by_cases h : b.toNat ≤ a.toNat <;> omega

public theorem shl_eq_u64 (a b : UInt64) :
    (Nat.shiftLeft a.toNat (b.toNat % 64)) % u64Mod = (a <<< (b &&& 63)).toNat := by
  have hb : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  rw [UInt64.toNat_shiftLeft, hb, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; rfl

public theorem lshr_eq_u64 (a b : UInt64) :
    Nat.shiftRight (a.toNat % u64Mod) (b.toNat % 64) = (a >>> (b &&& 63)).toNat := by
  have hb : (b &&& 63).toNat = b.toNat % 64 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  rw [u64_toNat_mod, UInt64.toNat_shiftRight, hb, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; rfl

public theorem band_eq_u64 (a b : UInt64) :
    evalBinOp opBand a.toNat b.toNat = (a &&& b).toNat := by
  unfold evalBinOp; change (a.toNat &&& b.toNat) % u64Mod = _
  rw [← UInt64.toNat_and, u64_toNat_mod]

public theorem bor_eq_u64 (a b : UInt64) :
    evalBinOp opBor a.toNat b.toNat = (a ||| b).toNat := by
  unfold evalBinOp; change (a.toNat ||| b.toNat) % u64Mod = _
  rw [← UInt64.toNat_or, u64_toNat_mod]

public theorem bxor_eq_u64 (a b : UInt64) :
    evalBinOp opBxor a.toNat b.toNat = (a ^^^ b).toNat := by
  unfold evalBinOp; change (a.toNat ^^^ b.toNat) % u64Mod = _
  rw [← UInt64.toNat_xor, u64_toNat_mod]

public theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem nat_lor_lt_two_pow {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    Nat.lor x y < 2 ^ n :=
  Nat.or_lt_two_pow hx hy

public theorem ashr64_eq_evalSra64 (a b : UInt64) :
    ashr64 a.toNat b.toNat = (evalSra64 a b).toNat := by
  unfold ashr64 evalSra64 u64Mod u64SignBit
  rw [u64_toNat_mod]
  have hsh_lt : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hlt64' : (b.toBitVec &&& 63#64).toNat = b.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  have htoBV : ((a.toInt64 >>> (b &&& 63).toInt64).toUInt64).toNat =
      (a.toBitVec.sshiftRight (b.toNat % 64)).toNat := by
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
  apply Nat.eq_of_testBit_eq; intro k; dsimp only
  by_cases h64 : k < 64
  · rw [← BitVec.getElem_eq_testBit_toNat (h := h64), BitVec.getElem_sshiftRight]
    have hmsb : a.toBitVec.msb = decide (9223372036854775808 ≤ a.toNat) := by
      rw [BitVec.msb_eq_decide]; rfl
    by_cases hz : b.toNat % 64 = 0
    · simp only [hz]; change (a.toNat >>> 0).testBit k = _
      rw [Nat.shiftRight_zero]
      simp [show k < 64 - 0 by omega, BitVec.getElem_eq_testBit_toNat]
    · by_cases hpos : a.toNat < 9223372036854775808
      · simp only [Nat.ble_eq.mpr (by omega : a.toNat + 1 ≤ 9223372036854775808),
          Bool.or_true, ↓reduceIte]
        change (a.toNat >>> (b.toNat % 64)).testBit k = _
        rw [Nat.testBit_shiftRight]
        split
        · simp [BitVec.getElem_eq_testBit_toNat, Nat.add_comm]
        · have h63 : 63 ≤ b.toNat % 64 + k := by omega
          have hbig : a.toNat < 2 ^ (b.toNat % 64 + k) :=
            calc a.toNat < 2 ^ 63 := hpos
              _ ≤ 2 ^ (b.toNat % 64 + k) := Nat.pow_le_pow_right (by decide) h63
          rw [Nat.testBit_lt_two_pow hbig, hmsb]
          simp [show ¬ (9223372036854775808 ≤ a.toNat) by omega]
      · have hbeq : Nat.beq (b.toNat % 64) 0 = false :=
          Bool.eq_false_iff.mpr fun h => hz (Nat.eq_of_beq_eq_true h)
        have hble : Nat.ble (a.toNat + 1) 9223372036854775808 = false :=
          Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
        simp only [hbeq, hble, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        change ((a.toNat >>> (b.toNat % 64)) |||
          (18446744073709551616 - (1 <<< (64 - b.toNat % 64)))).testBit k = _
        rw [Nat.testBit_or, Nat.testBit_shiftRight]
        have hmask_tb : ((18446744073709551616 - (1 <<< (64 - b.toNat % 64))).testBit k) =
            decide (64 - b.toNat % 64 ≤ k) := by
          have hsub : 18446744073709551616 - (1 <<< (64 - b.toNat % 64)) =
              ((2 ^ (b.toNat % 64) - 1) <<< (64 - b.toNat % 64)) := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul,
              ← Nat.pow_add, show b.toNat % 64 + (64 - b.toNat % 64) = 64 by omega]
          rw [hsub, Nat.testBit_shiftLeft]
          by_cases hk : 64 - b.toNat % 64 ≤ k
          · simp only [hk, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true (by omega)
          · simp [hk]
        rw [hmask_tb]
        split
        · rw [decide_eq_false (by omega), Bool.or_false, BitVec.getElem_eq_testBit_toNat,
            Nat.add_comm]; rfl
        · rw [decide_eq_true (by omega), Bool.or_true, hmsb]
          exact (decide_eq_true (by omega)).symm
  · have hlt_rhs : (a.toBitVec.sshiftRight (b.toNat % 64)).toNat < 2 ^ k :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_rhs]
    have hlo : Nat.shiftRight a.toNat (b.toNat % 64) < 2 ^ 64 := by
      change a.toNat >>> (b.toNat % 64) < 2 ^ 64
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt
    apply Nat.testBit_lt_two_pow
    split
    · exact Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))
    · have hmk : 18446744073709551616 - Nat.shiftLeft 1 (64 - b.toNat % 64) < 2 ^ 64 := by
        have : 0 < Nat.shiftLeft 1 (64 - b.toNat % 64) := by
          change 0 < 1 <<< (64 - b.toNat % 64)
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
        omega
      exact Nat.lt_of_lt_of_le (nat_lor_lt_two_pow hlo hmk)
        (Nat.pow_le_pow_right (by decide) (by omega))

private theorem xor_signBit_eq (a : UInt64) :
    Nat.xor a.toNat u64SignBit =
      if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit := by
  have ha := a.toNat_lt
  apply Nat.eq_of_testBit_eq; intro k
  change (a.toNat ^^^ (2 ^ 63)).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hlt : a.toNat < 2 ^ 63
  · simp only [u64SignBit] at *; simp only [hlt, ↓reduceIte]
    have hadd : a.toNat + 2 ^ 63 = a.toNat ||| 2 ^ 63 := by
      rw [Nat.add_comm, Nat.or_comm]; simpa using Nat.two_pow_add_eq_or_of_lt hlt 1
    rw [hadd, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 63 = k
    · subst hk; rw [Nat.testBit_lt_two_pow hlt]; simp
    · simp [hk]
  · simp only [u64SignBit] at *; simp only [hlt, ↓reduceIte]
    have hsub_lt : a.toNat - 2 ^ 63 < 2 ^ 63 := by omega
    have ha_eq : a.toNat = (a.toNat - 2 ^ 63) ||| 2 ^ 63 := by
      rw [Nat.or_comm]
      have h := Nat.two_pow_add_eq_or_of_lt hsub_lt 1
      simp only [Nat.mul_one] at h; rw [← h]; omega
    conv => lhs; rw [ha_eq, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 63 = k
    · subst hk; rw [Nat.testBit_lt_two_pow hsub_lt]; simp
    · simp [hk]

public theorem cslt64_eq_slt (a b : UInt64) :
    cslt64 a.toNat b.toNat = if a.toInt64 < b.toInt64 then 1 else 0 := by
  unfold cslt64
  rw [u64_toNat_mod, u64_toNat_mod, xor_signBit_eq a, xor_signBit_eq b]
  have hlt_iff : a.toInt64 < b.toInt64 ↔
      (if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit) <
      (if b.toNat < u64SignBit then b.toNat + u64SignBit else b.toNat - u64SignBit) := by
    have ha := a.toNat_lt; have hb := b.toNat_lt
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
    rw [hia, hib, show u64SignBit = 2 ^ 63 from rfl]
    split <;> split <;> omega
  by_cases h : a.toInt64 < b.toInt64
  · simp [h, Nat.ble_eq.mpr (hlt_iff.mp h)]
  · have hfls : Nat.ble
        ((if a.toNat < u64SignBit then a.toNat + u64SignBit else a.toNat - u64SignBit) + 1)
        (if b.toNat < u64SignBit then b.toNat + u64SignBit else b.toNat - u64SignBit) = false :=
      Bool.eq_false_iff.mpr fun hb => h (hlt_iff.mpr (Nat.lt_of_succ_le (Nat.ble_eq.mp hb)))
    simp [h, hfls]

/-! ## 2. Memory Load / Store Semantic Equivalence Lemmas -/

private theorem loadBytes_some_elem {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) :
    ∃ hlen : bs.length = n,
      ∀ k (hk : k < n), m.get? (a + BitVec.ofNat 64 k) = some (bs[k]'(by omega)) := by
  rw [mem_loadBytes_def] at h
  have hgen : ∀ (xs : List Nat) (ys : List UInt8),
      (xs.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id = some ys →
      ∃ hlen : ys.length = xs.length,
        ∀ k (hk : k < xs.length),
          m.get? (a + BitVec.ofNat 64 (xs[k]'hk)) = some (ys[k]'(by omega)) := by
    intro xs; induction xs with
    | nil =>
      intro ys hy; simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hy
      subst hy; exact ⟨rfl, fun _ hk => by simp at hk⟩
    | cons x rest ih =>
      intro ys hy; simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hy
      cases hx : m.get? (a + BitVec.ofNat 64 x) with
      | none => rw [hx] at hy; cases hy
      | some b =>
        rw [hx] at hy
        cases hr : (rest.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id with
        | none => rw [hr] at hy; cases hy
        | some bs' =>
          rw [hr] at hy
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hy; subst hy
          obtain ⟨hlen, hrest⟩ := ih bs' hr
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with | zero => simpa using hx | succ j => simpa using hrest j (by simpa using hk)
  obtain ⟨hlen, hall⟩ := hgen (List.range n) bs h
  refine ⟨by simpa using hlen, fun k hk => ?_⟩
  have h1 := hall k (by simpa using hk)
  simpa [List.getElem_range] using h1

private theorem int_ofBytes_eq_loadLE {mem : List Nat} {addr : Nat} :
    ∀ {n : Nat} {bs : List UInt8} (_ : bs.length = n),
      (∀ k (hk : k < n), nthNat mem (addr + k) % 256 = (bs[k]'(by omega)).toNat) →
      (Int.ofBytes bs).toNat = loadLE mem addr n ∧ (Int.ofBytes bs).toNat < 256 ^ n := by
  intro n; induction n generalizing addr with
  | zero =>
    intro bs hlen _
    cases bs with | nil => simp [Int.ofBytes, loadLE] | cons _ _ => cases hlen
  | succ m ih =>
    intro bs hlen hall
    cases bs with
    | nil => cases hlen
    | cons b rest =>
      have h0 : nthNat mem addr % 256 = b.toNat := by simpa using hall 0 (by omega)
      obtain ⟨heq, hlt⟩ := ih (addr := addr + 1) (by simpa using hlen) (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hall (k + 1) (by omega))
      have hnn : 0 ≤ Int.ofBytes rest := by
        clear ih hlen heq hlt h0 hall
        induction rest with
        | nil => simp [Int.ofBytes]
        | cons x xs ihx =>
          have : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
          rw [Int.ofBytes_cons]; omega
      have hval : (Int.ofBytes (b :: rest)).toNat = b.toNat + 256 * (Int.ofBytes rest).toNat := by
        rw [Int.ofBytes_cons]; omega
      rw [hval, loadLE, h0, heq]
      refine ⟨rfl, ?_⟩
      have := b.toNat_lt
      rw [Nat.pow_succ, Nat.mul_comm]
      have : 256 * (Int.ofBytes rest).toNat + 256 ≤ 256 * 256 ^ m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 hlt
      omega

public theorem memLoad_implies_loadLE {mem : List Nat} {m : Mem 64} (hm : MemRel mem m)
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
      rw [hlb] at hli; simp only [Option.map_some, Option.some.injEq] at hli; subst hli
      obtain ⟨hlen, hall⟩ := loadBytes_some_elem hlb
      have h0 := hm.2 (addr.toBitVec + BitVec.ofNat 64 0) (bs[0]'(by omega)) (hall 0 (by omega))
      have haddr_lt : addr.toNat < mem.length := by simpa using h0.1
      have hno_wrap : ∀ k, k < w → (addr.toBitVec + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
        intro k hk
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hma := hm.1
        change (addr.toNat + k % 2 ^ 64) % 2 ^ 64 = addr.toNat + k
        rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by unfold maxArenaLen at hma; omega)
      have hlast := hm.2 _ (bs[w - 1]'(by omega)) (hall (w - 1) (by omega))
      rw [hno_wrap (w - 1) (by omega)] at hlast
      have hinb : inBounds mem.length addr.toNat w = true := by
        unfold inBounds; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
      obtain ⟨heq, hlt⟩ := int_ofBytes_eq_loadLE hlen fun k hk => by
        have hkm := hm.2 _ (bs[k]'(by omega)) (hall k hk)
        rw [hno_wrap k hk] at hkm; exact hkm.2
      refine ⟨hinb, ?_⟩
      rw [← hld, UInt64.toNat_and, hmask]
      have h256 : 256 ^ w ≤ 2 ^ 64 := by
        rw [show 256 ^ w = 2 ^ (8 * w) by rw [Nat.pow_mul]]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt h256),
        show (256 ^ w - 1 : Nat) = 2 ^ (8 * w) - 1 by rw [Nat.pow_mul],
        Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (by simpa [show 2 ^ (8 * w) = 256 ^ w by rw [Nat.pow_mul]] using hlt), heq]

public theorem storeLE_length (mem : List Nat) (addr val : Nat) :
    ∀ k, (storeLE mem addr val k).length = mem.length
  | 0 => rfl
  | k + 1 => by simp [storeLE, storeLE_length, setNat_length]

private theorem nthNat_storeLE (mem : List Nat) (addr val k j : Nat)
    (hfit : addr + k ≤ mem.length) :
    nthNat (storeLE mem addr val k) j =
      if addr ≤ j ∧ j < addr + k then (val / 256 ^ (j - addr)) % 256 else nthNat mem j := by
  induction k generalizing mem addr val with
  | zero => simp [storeLE]; omega
  | succ m ih =>
    simp only [storeLE]; rw [ih _ _ _ (by rw [setNat_length]; omega)]
    by_cases h1 : addr + 1 ≤ j ∧ j < addr + 1 + m
    · simp only [h1, show addr ≤ j ∧ j < addr + (m + 1) by omega, and_self, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']; congr 3; omega
    · simp only [h1, ↓reduceIte]
      by_cases hj : j = addr
      · subst hj
        simp [show j ≤ j ∧ j < j + (m + 1) by omega, nthNat_setNat_eq mem j (val % 256) (by omega)]
      · simp [show ¬ (addr ≤ j ∧ j < addr + (m + 1)) by omega,
          nthNat_setNat_ne _ _ _ _ (Ne.symm hj)]

public theorem memStore_implies_storeLE {mem : List Nat} {m m' : Mem 64} (hm : MemRel mem m)
    {w : Nat} (hw : 1 ≤ w) (hw8 : w ≤ 8) {addr val : UInt64}
    (hst : AVM.memStore m w addr val = some m') :
    inBounds mem.length addr.toNat w = true ∧ MemRel (storeLE mem addr.toNat val.toNat w) m' := by
  unfold AVM.memStore at hst
  cases hli : m.loadInt addr.toBitVec w with
  | none => rw [hli] at hst; cases hst
  | some _ =>
    rw [hli] at hst; simp only [Option.some.injEq] at hst; subst hst
    have hld_ok : AVM.memLoad m w false addr (UInt64.ofNat (256 ^ w - 1)) =
        some (UInt64.ofNat (Int.toNat (Option.getD (m.loadInt addr.toBitVec w) 0)) &&&
          UInt64.ofNat (256 ^ w - 1)) := by simp [AVM.memLoad, hli]
    have h256_lt : 256 ^ w - 1 < 2 ^ 64 := by
      have h1 : 256 ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]
      have h2 : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 0 < 2 ^ (8 * w) := Nat.two_pow_pos _
      omega
    have hinb := (memLoad_implies_loadLE hm hw hw8
      (by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h256_lt]) hld_ok).1
    have hbounds : addr.toNat + w ≤ mem.length := by
      unfold inBounds at hinb; simp only [Bool.and_eq_true, Nat.ble_eq] at hinb; omega
    refine ⟨hinb, by rw [storeLE_length]; exact hm.1, fun p b hp => ?_⟩
    rw [mem_storeInt_def, mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hp
    have hlen_tb : (Int.toBytes w (val.toNat : Int)).length = w := Int.toBytes_length w _
    rw [get?_At (Int.toBytes w (val.toNat : Int)) addr.toBitVec p (by omega)] at hp
    have hmem_len := storeLE_length mem addr.toNat val.toNat w
    by_cases hhit : (p - addr.toBitVec).toNat < w
    · rw [List.getElem?_eq_getElem (by omega), Option.some_or] at hp; cases hp
      have hp_eq : p.toNat = addr.toNat + (p - addr.toBitVec).toNat := by
        have hma := hm.1
        have h1 : addr.toBitVec + (p - addr.toBitVec) = p := by
          rw [BitVec.add_comm, BitVec.sub_add_cancel]
        have h2 := congrArg BitVec.toNat h1
        rw [BitVec.toNat_add, show addr.toBitVec.toNat = addr.toNat from rfl,
          Nat.mod_eq_of_lt (by unfold maxArenaLen at hma; omega)] at h2
        exact h2.symm
      refine ⟨by omega, ?_⟩
      rw [nthNat_storeLE mem addr.toNat val.toNat w p.toNat hbounds]
      simp only [show addr.toNat ≤ p.toNat ∧ p.toNat < addr.toNat + w by omega, and_self,
        ↓reduceIte, show p.toNat - addr.toNat = (p - addr.toBitVec).toNat by omega]
      have htb_elem : ∀ (n v k : Nat) (hk : k < n),
          ((Int.toBytes n (v : Int))[k]'(by rw [Int.toBytes_length]; exact hk)).toNat =
            (v / 256 ^ k) % 256 := by
        intro n; induction n with
        | zero => intro _ _ hk; omega
        | succ m ihm =>
          intro v k hk; cases k with
          | zero =>
            simp only [Int.toBytes, List.getElem_cons_zero, Int.take, Nat.pow_zero, Nat.div_one]
            rw [show ((v : Int) % (2 : Int) ^ 8).toNat = v % 256 by omega]
            change (UInt8.ofNat (v % 256)).toNat = v % 256
            rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))]
          | succ j =>
            simp only [Int.toBytes, List.getElem_cons_succ]
            have hrec := ihm (v / 256) j (by omega)
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at hrec
            simpa only [show ((v : Int) / 256) = ((v / 256 : Nat) : Int) by omega] using hrec
      rw [htb_elem w val.toNat _ hhit, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    · rw [List.getElem?_eq_none (by omega), Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hp
      obtain ⟨hplt, hpb⟩ := hm.2 p b hp
      refine ⟨by omega, ?_⟩
      rw [nthNat_storeLE mem addr.toNat val.toNat w p.toNat hbounds]
      have hnot : ¬ (addr.toNat ≤ p.toNat ∧ p.toNat < addr.toNat + w) := by
        rintro ⟨hge, _⟩
        have hsub : (p - addr.toBitVec).toNat = p.toNat - addr.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)]; rfl
        omega
      simp only [hnot, ↓reduceIte]; exact hpb

/-! ## 3. Single-Step & Multi-Step `LQB0` Simulation Combinators -/

@[expose] public def LqbSliceAt (code : List Instr0) (pc : Nat) (chunk : List Instr0) : Prop :=
  ∀ k, k < chunk.length → getInstr? code (pc + k) = chunk[k]?

private theorem getInstr?_eq_getElem? (code : List Instr0) (i : Nat) :
    getInstr? code i = code[i]? := by
  induction code generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

public theorem lqbSliceAt_drop {code chunk1 chunk2 : List Instr0} {pc : Nat}
    (h : LqbSliceAt code pc (chunk1 ++ chunk2)) :
    LqbSliceAt code pc chunk1 ∧ LqbSliceAt code (pc + chunk1.length) chunk2 :=
  ⟨fun k hk => by simpa [List.getElem?_append_left hk] using h k (by simp; omega),
   fun k hk => by
     have := h (chunk1.length + k) (by simp; omega)
     rw [← Nat.add_assoc] at this
     simpa [List.getElem?_append_right (Nat.le_add_right _ _)] using this⟩

public theorem step_single_instr {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {ins : Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn) (hins : getInstr? fn.code st.pc = some ins) :
    stepMod0 m st = stepInstr m fn st ins := by
  simp [stepMod0, hfn, hins]

public theorem reach_constLo {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {dst imm : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some (mkConstLo dst imm)) (hd : dst < fn.numRegs) :
    LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs dst (imm % u32Mod) } := by
  apply LqbReachIn.single; rw [step_single_instr hfn hi]
  simp [stepInstr, mkConstLo, mkInstr0, opKind, Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs)]

public theorem reach_mov {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {dst src : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some (mkMov dst src))
    (hd : dst < fn.numRegs) (hs : src < fn.numRegs) :
    LqbReachIn m 1 st
      { st with pc := st.pc + 1, regs := setNat st.regs dst (nthNat st.regs src % u64Mod) } := by
  apply LqbReachIn.single; rw [step_single_instr hfn hi]
  simp [stepInstr, mkMov, mkInstr0, opKind,
    Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs),
    Nat.ble_eq.mpr (by omega : src + 1 ≤ fn.numRegs)]

public theorem reach_bin {m : FlatMod0} {fn : FlatFn0} {st : ExecState} {op dst s1 s2 : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some (mkBin op dst s1 s2)) (hop : opKind op = .binOp)
    (hd : dst < fn.numRegs) (hs1 : s1 < fn.numRegs) (hs2 : s2 < fn.numRegs) :
    LqbReachIn m 1 st
      { st with pc := st.pc + 1,
                regs := setNat st.regs dst
                  (evalBinOp op (nthNat st.regs s1 % u64Mod) (nthNat st.regs s2 % u64Mod)) } := by
  apply LqbReachIn.single; rw [step_single_instr hfn hi]
  simp [stepInstr, mkBin, mkInstr0, hop,
    Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs),
    Nat.ble_eq.mpr (by omega : s1 + 1 ≤ fn.numRegs),
    Nat.ble_eq.mpr (by omega : s2 + 1 ≤ fn.numRegs)]

public theorem reach_jnz_branch {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState} {c tgt : Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hi : getInstr? fn0.code st.pc = some (mkJnz c tgt))
    (hc : c < fn0.numRegs) (htgt : tgt < fn0.code.length) :
    LqbReachIn m 1 st
      { st with pc := if Nat.beq (nthNat st.regs c % u64Mod) 0 then st.pc + 1 else tgt } := by
  apply LqbReachIn.single; rw [step_single_instr hfn hi]
  simp only [stepInstr, mkJnz, mkInstr0, show opKind opJnz = .jnz from rfl,
    Nat.ble_eq.mpr (by omega : c + 1 ≤ fn0.numRegs),
    Nat.ble_eq.mpr (by omega : tgt + 1 ≤ fn0.code.length), Bool.and_self, ↓reduceIte]
  by_cases h0 : Nat.beq (nthNat st.regs c % u64Mod) 0 = true <;> simp [h0]

public theorem reach_emitConst64 {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {dst : Nat} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn)
    (hslice : LqbSliceAt fn.code st.pc (emitConst64 dst v))
    (hdst : dst < fn.numRegs) (hrlen : st.regs.length = fn.numRegs) :
    LqbReachIn m (emitConst64 dst v).length st
      { st with pc := st.pc + (emitConst64 dst v).length,
                regs := setNat st.regs dst v.toNat } := by
  unfold emitConst64 at hslice ⊢; dsimp only at hslice ⊢
  by_cases hhi : (v.toNat / u32Mod == 0) = true
  · simp only [hhi, ↓reduceIte] at hslice ⊢
    have hhi0 : v.toNat / u32Mod = 0 := beq_iff_eq.mp hhi
    have hlo : v.toNat % u32Mod = v.toNat := Nat.mod_eq_of_lt (by unfold u32Mod at *; omega)
    have hi0 : getInstr? fn.code st.pc = some (mkConstLo dst (v.toNat % u32Mod)) := by
      simpa using hslice 0 (by simp)
    simpa [hlo] using reach_constLo hfn hi0 hdst
  · have hhiF : (v.toNat / u32Mod == 0) = false := Bool.eq_false_iff.mpr hhi
    simp only [hhiF, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    have hi0 : getInstr? fn.code st.pc = some (mkConstLo dst (v.toNat % u32Mod)) := by
      simpa using hslice 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkConstHi dst (v.toNat / u32Mod)) := by
      simpa using hslice 1 (by simp)
    have h1 : LqbReachIn m 1 st
        { st with pc := st.pc + 1, regs := setNat st.regs dst (v.toNat % u32Mod) } := by
      simpa [Nat.mod_mod] using reach_constLo hfn hi0 hdst
    have hhi_lt : v.toNat / u32Mod < u32Mod := by have := v.toNat_lt; unfold u32Mod; omega
    have h2 : stepMod0 m
        { st with pc := st.pc + 1, regs := setNat st.regs dst (v.toNat % u32Mod) } =
        .cont { st with pc := st.pc + 2, regs := setNat st.regs dst v.toNat } := by
      rw [step_single_instr
        (st := { st with pc := st.pc + 1, regs := setNat st.regs dst (v.toNat % u32Mod) }) hfn hi1]
      simp only [stepInstr, mkConstHi, mkInstr0, show opKind opConstHi = .constHi from rfl,
        Nat.ble_eq.mpr (by omega : dst + 1 ≤ fn.numRegs), ↓reduceIte]
      rw [nthNat_setNat_eq _ _ _ (by omega), Nat.mod_mod, Nat.mod_eq_of_lt hhi_lt,
        show v.toNat % u32Mod + (v.toNat / u32Mod) * u32Mod = v.toNat by
          rw [Nat.mul_comm]; exact Nat.mod_add_div v.toNat u32Mod,
        setNat_twice]
    exact h1.trans (LqbReachIn.single h2)

/-- **Combinator 1 (`reach_const64_binop`)**: materialize 64-bit immediate `imm` into scratch `ns`
and execute `mkBin op d a ns`, updating slot `d` to `v`. -/
public theorem reach_const64_binop {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns op : Nat} {d a : Slot} {imm v : UInt64} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hop : opKind op = .binOp)
    (hd : d.toNat < ns) (ha : a.toNat < ns)
    (hslice : LqbSliceAt fn0.code st.pc (emitConst64 ns imm ++ [mkBin op d.toNat a.toNat ns]))
    (hev : evalBinOp op (AVM.frameGet frame a).toNat imm.toNat = v.toNat) :
    ∃ lr',
      LqbReachIn m (emitConst64 ns imm ++ [mkBin op d.toNat a.toNat ns]).length st
        { st with pc := st.pc + (emitConst64 ns imm ++ [mkBin op d.toNat a.toNat ns]).length,
                  regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d v) lr' := by
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 (by omega)
    (by rw [hregs.2.1, hr])
  let r1 := setNat st.regs ns imm.toNat
  have hrr1 := regsRel_set_scratch hregs (Nat.le_refl ns) (v := imm.toNat)
  have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
      some (mkBin op d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
  have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
    hfn hi1 hop (by omega) (by omega) (by omega)
  simp only [AVM.frameGet] at hev
  rw [hrr1.2.2 a.toNat ha, u64_toNat_mod,
    nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega), u64_toNat_mod, hev] at hr2
  exact ⟨_, by simpa [List.length_append, Nat.add_assoc] using hr1.trans hr2,
    regsRel_set_slot hrr1 hd v⟩

private theorem reach_constLo_bin_gen {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns op imm s1 s2 : Nat} {d : Slot} {v : UInt64} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hop : opKind op = .binOp)
    (hd : d.toNat < ns) (hs1 : s1 < fn0.numRegs) (hs2 : s2 < fn0.numRegs) (himm : imm < u32Mod)
    (hslice : LqbSliceAt fn0.code st.pc [mkConstLo ns imm, mkBin op d.toNat s1 s2])
    (hev : evalBinOp op (nthNat (setNat st.regs ns imm) s1 % u64Mod)
      (nthNat (setNat st.regs ns imm) s2 % u64Mod) = v.toNat) :
    ∃ lr', LqbReachIn m 2 st { st with pc := st.pc + 2, regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d v) lr' := by
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns imm) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin op d.toNat s1 s2) := by
    simpa using hslice 1 (by simp)
  have r0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns imm } := by
    simpa [Nat.mod_eq_of_lt himm] using reach_constLo hfn hi0 (by omega)
  have r1 := reach_bin (st := { st with pc := st.pc + 1, regs := setNat st.regs ns imm })
    hfn hi1 hop (by omega) hs1 hs2
  rw [hev] at r1
  exact ⟨_, by simpa [Nat.add_assoc] using r0.trans r1,
    regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl ns)) hd v⟩

/-- **Combinator 2a (`reach_constLo_bin_rhs`)**: load 32-bit immediate `imm < u32Mod` into scratch
`ns` and execute `mkBin op d a ns`, updating slot `d` to `v`. -/
public theorem reach_constLo_bin_rhs {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns op imm : Nat} {d a : Slot} {v : UInt64} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hop : opKind op = .binOp)
    (hd : d.toNat < ns) (ha : a.toNat < ns) (himm : imm < u32Mod)
    (hslice : LqbSliceAt fn0.code st.pc [mkConstLo ns imm, mkBin op d.toNat a.toNat ns])
    (hev : evalBinOp op (AVM.frameGet frame a).toNat imm = v.toNat) :
    ∃ lr', LqbReachIn m 2 st { st with pc := st.pc + 2, regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d v) lr' :=
  reach_constLo_bin_gen hfn hr hregs hop hd (by omega) (by omega) himm hslice (by
    rw [(regsRel_set_scratch hregs (Nat.le_refl ns)).2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega),
      Nat.mod_eq_of_lt (by unfold u32Mod u64Mod at *; omega)]; exact hev)

/-- **Combinator 2b (`reach_constLo_bin_lhs`)**: load 32-bit immediate `imm < u32Mod` into scratch
`ns` and execute `mkBin op d ns a`, updating slot `d` to `v`. -/
public theorem reach_constLo_bin_lhs {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns op imm : Nat} {d a : Slot} {v : UInt64} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hop : opKind op = .binOp)
    (hd : d.toNat < ns) (ha : a.toNat < ns) (himm : imm < u32Mod)
    (hslice : LqbSliceAt fn0.code st.pc [mkConstLo ns imm, mkBin op d.toNat ns a.toNat])
    (hev : evalBinOp op imm (AVM.frameGet frame a).toNat = v.toNat) :
    ∃ lr', LqbReachIn m 2 st { st with pc := st.pc + 2, regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d v) lr' :=
  reach_constLo_bin_gen hfn hr hregs hop hd (by omega) (by omega) himm hslice (by
    rw [nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega),
      Nat.mod_eq_of_lt (by unfold u32Mod u64Mod at *; omega),
      (regsRel_set_scratch hregs (Nat.le_refl ns)).2.2 a.toNat ha, u64_toNat_mod]; exact hev)

public theorem reach_emitMask32 {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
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
  have h1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs t0 0xFFFFFFFF } :=
    by simpa [u32Mod] using reach_constLo hfn hi0 ht0
  have h2 := reach_bin (st := { st with pc := st.pc + 1, regs := setNat st.regs t0 0xFFFFFFFF })
    hfn hi1 rfl hd hd ht0
  simpa [evalBinOp, nthNat_setNat_ne _ _ _ _ (Ne.symm hne),
    nthNat_setNat_eq _ _ _ (by omega : t0 < st.regs.length), u64Mod, Nat.add_assoc] using
    h1.trans h2

/-- **Combinator 3 (`reach_append_mask32`)**: post-compose any straight-line `pre` writing `v` to
slot `d` with `++ emitMask32 d.toNat ns`, producing `(v &&& mask32)` in slot `d`. -/
public theorem reach_append_mask32 {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns : Nat} {pre : List Instr0} {d : Slot} {v : UInt64} {frame : List UInt64} {lr1 : List Nat}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hd : d.toNat < ns)
    (hslice : LqbSliceAt fn0.code (st.pc + pre.length) (emitMask32 d.toNat ns))
    (hpre : LqbReachIn m pre.length st { st with pc := st.pc + pre.length, regs := lr1 })
    (hrr1 : RegsRel ns (AVM.frameSet frame d v) lr1) :
    ∃ lr2,
      LqbReachIn m (pre ++ emitMask32 d.toNat ns).length st
        { st with pc := st.pc + (pre ++ emitMask32 d.toNat ns).length, regs := lr2 } ∧
      RegsRel ns (AVM.frameSet frame d (v &&& mask32)) lr2 := by
  have h2 := reach_emitMask32 (st := { st with pc := st.pc + pre.length, regs := lr1 })
    hfn hslice (by omega) (by omega) (by omega) (by rw [hrr1.2.1, hr])
  have hgetD : nthNat lr1 d.toNat = v.toNat := by
    rw [hrr1.2.2 d.toNat hd]
    have hfl : frame.length = ns := by simpa [AVM.frameSet] using hrr1.1
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, hfl, hd]
  rw [hgetD, u64_toNat_mod, mask32_land_u64] at h2
  have hrr2 := regsRel_set_slot (regsRel_set_scratch hrr1 (Nat.le_refl ns) (v := 0xFFFFFFFF))
    hd (v &&& mask32)
  simp only [AVM.frameSet, List.set_set] at hrr2
  exact ⟨_, by simpa [List.length_append, emitMask32, Nat.add_assoc] using hpre.trans h2, hrr2⟩

/-- **Combinator 4 (`reach_emitSext`)**: sign-extend `src` (`v`) by `sh < 64` bits into `dst`. -/
public theorem reach_emitSext {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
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
    have h0 : sh = 0 := beq_iff_eq.mp hsh0; subst h0
    have hi0 : getInstr? fn.code st.pc = some (mkMov dst src) := by simpa using hslice 0 (by simp)
    refine ⟨setNat st.regs dst (nthNat st.regs src % u64Mod), reach_mov hfn hi0 hd hs,
      by rw [setNat_length]; exact hrlen, ?_, fun i h1 _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
    rw [nthNat_setNat_eq _ _ _ (by omega), hv, u64_toNat_mod]; simp [sext64]
  · have hsh0F : (sh == 0) = false := Bool.eq_false_iff.mpr hsh0
    simp only [hsh0F, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    have hi0 : getInstr? fn.code st.pc = some (mkConstLo t0 sh) := by simpa using hslice 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkBin opShl dst src t0) := by
      simpa using hslice 1 (by simp)
    have hi2 : getInstr? fn.code (st.pc + 2) = some (mkBin opAshr dst dst t0) := by
      simpa using hslice 2 (by simp)
    have h1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs t0 sh } := by
      simpa [Nat.mod_eq_of_lt (by unfold u32Mod; omega : sh < u32Mod)] using
        reach_constLo hfn hi0 ht0
    let r1 := setNat st.regs t0 sh
    let vShl := v <<< UInt64.ofNat sh
    have hsh_u64 : (UInt64.ofNat sh).toNat = sh := by
      simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
    have h2 : LqbReachIn m 1 { st with pc := st.pc + 1, regs := r1 }
        { st with pc := st.pc + 2, regs := setNat r1 dst vShl.toNat } := by
      have hraw := reach_bin (st := { st with pc := st.pc + 1, regs := r1 }) hfn hi1 rfl hd hs ht0
      have hev : evalBinOp opShl (nthNat r1 src % u64Mod) (nthNat r1 t0 % u64Mod) = vShl.toNat := by
        rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hst), hv, u64_toNat_mod,
          nthNat_setNat_eq _ _ _ (by omega), Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
        simp only [evalBinOp, vShl, UInt64.toNat_shiftLeft, hsh_u64, Nat.mod_eq_of_lt hsh]; rfl
      simpa [hev, Nat.add_assoc] using hraw
    let r2 := setNat r1 dst vShl.toNat
    have h3 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
        { st with pc := st.pc + 3,
                  regs := setNat r2 dst (sext64 (UInt8.ofNat sh) v).toUInt64.toNat } := by
      have hraw := reach_bin (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 rfl hd hd ht0
      have hev : evalBinOp opAshr (nthNat r2 dst % u64Mod) (nthNat r2 t0 % u64Mod) =
          (sext64 (UInt8.ofNat sh) v).toUInt64.toNat := by
        rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod,
          nthNat_setNat_ne _ _ _ _ hdt, nthNat_setNat_eq _ _ _ (by omega),
          Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
        have hsh_and : (UInt64.ofNat sh &&& 63) = UInt64.ofNat sh := by
          apply u64_eq_of_toNat_eq; rw [UInt64.toNat_and, hsh_u64]
          change sh &&& 63 = sh; rw [Nat.and_two_pow_sub_one_eq_mod sh 6, Nat.mod_eq_of_lt hsh]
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

/-- **Combinator 5 (`reach_cmp64_family`)**: execute `emitCmpBin opC neg d ra rb t0 t1` for any
boolean predicate `cond` matching `evalBinOp opC`, writing `if (if neg then !cond else cond) then 1
else 0` into `d`. -/
public theorem reach_cmp64_family {m : FlatMod0} {fn : FlatFn0} {st : ExecState}
    {opC : Nat} {neg : Bool} {d ra rb t0 t1 : Nat} {cond : Bool}
    (hfn : getFn? m.fns st.fnIdx = some fn) (hopC : opKind opC = .binOp)
    (hd : d < fn.numRegs) (ha : ra < fn.numRegs) (hb : rb < fn.numRegs)
    (ht0 : t0 < fn.numRegs) (ht1 : t1 < fn.numRegs) (htne : t0 ≠ t1)
    (hrlen : st.regs.length = fn.numRegs)
    (hev : evalBinOp opC (nthNat st.regs ra % u64Mod) (nthNat st.regs rb % u64Mod) =
      if cond then 1 else 0)
    (hslice : LqbSliceAt fn.code st.pc (emitCmpBin opC neg d ra rb t0 t1)) :
    ∃ lr',
      LqbReachIn m (emitCmpBin opC neg d ra rb t0 t1).length st
        { st with pc := st.pc + (emitCmpBin opC neg d ra rb t0 t1).length, regs := lr' } ∧
      lr'.length = fn.numRegs ∧
      nthNat lr' d = (if (if neg then !cond else cond) then 1 else 0) ∧
      (∀ i, i ≠ d → i ≠ t0 → i ≠ t1 → nthNat lr' i = nthNat st.regs i) := by
  unfold emitCmpBin at hslice ⊢
  cases neg with
  | false =>
    have hi0 : getInstr? fn.code st.pc = some (mkBin opC d ra rb) := by
      simpa using hslice 0 (by simp)
    have s1 := reach_bin hfn hi0 hopC hd ha hb
    rw [hev] at s1
    exact ⟨_, s1, by rw [setNat_length]; exact hrlen, nthNat_setNat_eq _ _ _ (by omega),
      fun _ h1 _ _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
  | true =>
    have hi0 : getInstr? fn.code st.pc = some (mkBin opC t0 ra rb) := by
      simpa using hslice 0 (by simp)
    have hi1 : getInstr? fn.code (st.pc + 1) = some (mkConstLo t1 1) := by
      simpa using hslice 1 (by simp)
    have hi2 : getInstr? fn.code (st.pc + 2) = some (mkBin opBxor d t0 t1) := by
      simpa using hslice 2 (by simp)
    have s1 := reach_bin hfn hi0 hopC ht0 ha hb
    rw [hev] at s1
    let r1 := setNat st.regs t0 (if cond then 1 else 0)
    have s2 : LqbReachIn m 1 { st with pc := st.pc + 1, regs := r1 }
        { st with pc := st.pc + 2, regs := setNat r1 t1 1 } := by
      simpa [u32Mod, Nat.add_assoc] using
        reach_constLo (st := { st with pc := st.pc + 1, regs := r1 }) hfn hi1 ht1
    let r2 := setNat r1 t1 1
    have s3 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 rfl hd ht0 ht1
    have hevx : evalBinOp opBxor (nthNat r2 t0 % u64Mod) (nthNat r2 t1 % u64Mod) =
        if !cond then 1 else 0 := by
      rw [nthNat_setNat_ne _ _ _ _ (Ne.symm htne), nthNat_setNat_eq _ _ _ (by omega),
        nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega)]
      cases cond <;> decide
    rw [hevx] at s3
    refine ⟨setNat r2 d (if !cond then 1 else 0),
      by simpa [Nat.add_assoc] using (s1.trans s2).trans s3,
      by simp [r2, r1, setNat_length, hrlen],
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega),
      fun i h1i h2i h3i => ?_⟩
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm h1i), nthNat_setNat_ne _ _ _ _ (Ne.symm h3i),
      nthNat_setNat_ne _ _ _ _ (Ne.symm h2i)]

public theorem cmpOpNeg_eval {o : CmpCode} {opC : Nat} {neg : Bool}
    (hspec : cmpOpNeg? o = some (opC, neg)) (va vb : UInt64) :
    opKind opC = .binOp ∧
    ∃ cond : Bool,
      evalBinOp opC va.toNat vb.toNat = (if cond then 1 else 0) ∧
      (if (if neg then !cond else cond) then 1 else 0) = (evalCmp o 0 va vb).toNat := by
  have hcmpeq : evalBinOp opCeq va.toNat vb.toNat = if va == vb then 1 else 0 := by
    simp only [evalBinOp, u64_toNat_mod]
    by_cases h : va = vb
    · subst h; simp
    · simp [h, show va.toNat ≠ vb.toNat from fun he => h (UInt64.toNat_inj.mp he)]
  have hcmplt : evalBinOp opCult va.toNat vb.toNat = if decide (va < vb) then 1 else 0 := by
    simp only [evalBinOp, u64_toNat_mod]
    have hiff : va < vb ↔ va.toNat < vb.toNat := Iff.rfl
    by_cases h : va.toNat < vb.toNat
    · simp [hiff.mpr h, Nat.ble_eq.mpr (by omega : va.toNat + 1 ≤ vb.toNat)]
    · simp [show ¬ (va < vb) from fun hc => h (hiff.mp hc),
        Bool.eq_false_iff.mpr fun hb => h (Nat.lt_of_succ_le (Nat.ble_eq.mp hb))]
  have hcmpslt : evalBinOp opCslt va.toNat vb.toNat =
      if decide (va.toInt64 < vb.toInt64) then 1 else 0 := by
    simpa [evalBinOp] using cslt64_eq_slt va vb
  have ho6 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 5 ∨ o = 6 ∨ o = 9 := by
    unfold cmpOpNeg? at hspec
    split at hspec <;> first | (cases hspec; done) | decide
  rcases ho6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [cmpOpNeg?, Option.some.injEq, Prod.mk.injEq] at hspec; obtain ⟨rfl, rfl⟩ := hspec)
  · exact ⟨rfl, va == vb, hcmpeq, by simp [evalCmp, evalCmpBool]; split <;> rfl⟩
  · exact ⟨rfl, va == vb, hcmpeq,
      by by_cases h : va = vb <;> simp [evalCmp, evalCmpBool, bne, h]⟩
  · exact ⟨rfl, decide (va < vb), hcmplt,
      by simp [evalCmp, evalCmpBool]; by_cases h : va < vb <;> simp [h]⟩
  · have hu_le : (!decide (va < vb)) = decide (vb ≤ va) := by
      have : (vb ≤ va) ↔ ¬ (va < vb) := by
        change vb.toNat ≤ va.toNat ↔ ¬ (va.toNat < vb.toNat); omega
      by_cases h : va < vb <;> simp [h, this]
    exact ⟨rfl, decide (va < vb), hcmplt,
      by simp [evalCmp, evalCmpBool, hu_le]; by_cases h : vb ≤ va <;> simp [h]⟩
  · exact ⟨rfl, decide (va.toInt64 < vb.toInt64), hcmpslt,
      by simp [evalCmp, evalCmpBool, sext64]; by_cases h : va.toInt64 < vb.toInt64 <;> simp [h]⟩
  · have hs_le : (!decide (va.toInt64 < vb.toInt64)) = decide (vb.toInt64 ≤ va.toInt64) := by
      have : (vb.toInt64 ≤ va.toInt64) ↔ ¬ (va.toInt64 < vb.toInt64) := by
        rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]; omega
      by_cases h : va.toInt64 < vb.toInt64 <;> simp [h, this]
    exact ⟨rfl, decide (va.toInt64 < vb.toInt64), hcmpslt,
      by simp [evalCmp, evalCmpBool, sext64, hs_le]
         by_cases h : vb.toInt64 ≤ va.toInt64 <;> simp [h]⟩

private theorem reach_addr_disp {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {b t0 : Nat} {disp vb : UInt64} {tail : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hb : b < fn0.numRegs) (ht0 : t0 < fn0.numRegs) (hbt : b ≠ t0)
    (hrlen : st.regs.length = fn0.numRegs) (hvb : nthNat st.regs b = vb.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      (emitConst64 t0 disp ++ (mkBin opAdd t0 b t0 :: tail))) :
    let r2 := setNat (setNat st.regs t0 disp.toNat) t0 (vb + disp).toNat
    LqbReachIn m ((emitConst64 t0 disp).length + 1) st
      { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 } ∧
    r2.length = fn0.numRegs ∧
    nthNat r2 t0 % u64Mod = (vb + disp).toNat ∧
    (∀ i, i ≠ t0 → nthNat r2 i = nthNat st.regs i) ∧
    LqbSliceAt fn0.code (st.pc + (emitConst64 t0 disp).length + 1) tail := by
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hr1 := reach_emitConst64 (dst := t0) (v := disp) hfn hsl1 ht0 hrlen
  let r1 := setNat st.regs t0 disp.toNat
  have hi1 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length) =
      some (mkBin opAdd t0 b t0) := by simpa using hsl2 0 (by simp)
  have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 t0 disp).length, regs := r1 })
    hfn hi1 rfl ht0 hb ht0
  have hadd_ev : evalBinOp opAdd (nthNat r1 b % u64Mod) (nthNat r1 t0 % u64Mod) =
      (vb + disp).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hbt), hvb, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
    simp [evalBinOp, UInt64.toNat_add, u64Mod]
  rw [hadd_ev] at hr2
  refine ⟨hr1.trans hr2, by simp [setNat_length, hrlen],
    by rw [nthNat_setNat_eq _ _ _ (by simp [setNat_length]; omega), u64_toNat_mod],
    fun i hi => by
      rw [nthNat_setNat_ne _ _ _ _ (Ne.symm hi), nthNat_setNat_ne _ _ _ _ (Ne.symm hi)],
    fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsl2 (1 + k) (by simp; omega)⟩

/-- **Combinator 6 (`reach_load_disp`)**: SFI-checked displacement load into slot `d`. -/
public theorem reach_load_disp {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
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
    have hdisp0 : disp = 0 := beq_iff_eq.mp hd0; subst hdisp0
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
    exact ⟨_, LqbReachIn.single hstep, by rw [setNat_length]; exact hrlen,
      nthNat_setNat_eq _ _ _ (by omega), fun _ h1 _ => nthNat_setNat_ne _ _ _ _ (Ne.symm h1)⟩
  · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    obtain ⟨hr12, hr2len, hrt0, hr2oth, hslTail⟩ :=
      reach_addr_disp hfn hb ht0 hbt hrlen hvb hslice
    let r2 := setNat (setNat st.regs t0 disp.toNat) t0 (vb + disp).toNat
    have hi2 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length + 1) =
        some (mkLoad opLd d t0) := by simpa using hslTail 0 (by simp)
    have hst3 : stepMod0 m { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 } =
        .cont { st with pc := st.pc + (emitConst64 t0 disp).length + 2,
                        regs := setNat r2 d v.toNat } := by
      rw [step_single_instr
        (st := { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 }) hfn hi2]
      simp only [stepInstr, mkLoad, mkInstr0, hop, hw,
        Nat.ble_eq.mpr (by omega : d + 1 ≤ fn0.numRegs),
        Nat.ble_eq.mpr (by omega : t0 + 1 ≤ fn0.numRegs), Bool.and_self, ↓reduceIte]
      rw [hrt0, hinb, hval]; simp [Nat.add_assoc]
    exact ⟨setNat r2 d v.toNat,
      by simpa [List.length_append, Nat.add_assoc] using hr12.trans (LqbReachIn.single hst3),
      by rw [setNat_length]; exact hr2len,
      nthNat_setNat_eq _ _ _ (by rw [hr2len]; exact hd),
      fun i h1i h2i => by rw [nthNat_setNat_ne _ _ _ _ (Ne.symm h1i), hr2oth i h2i]⟩

/-- **Combinator 7 (`reach_store_disp`)**: SFI-checked displacement store of slot `v`. -/
public theorem reach_store_disp {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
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
    have hdisp0 : disp = 0 := beq_iff_eq.mp hd0; subst hdisp0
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
  · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    obtain ⟨hr12, hr2len, hrt0, hr2oth, hslTail⟩ :=
      reach_addr_disp hfn hb ht0 hbt hrlen hvb hslice
    let r2 := setNat (setNat st.regs t0 disp.toNat) t0 (vb + disp).toNat
    have hi2 : getInstr? fn0.code (st.pc + (emitConst64 t0 disp).length + 1) =
        some (mkStore opSt t0 v) := by simpa using hslTail 0 (by simp)
    have hst3 : stepMod0 m { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 } =
        .cont { st with pc := st.pc + (emitConst64 t0 disp).length + 2, regs := r2,
                        mem := storeLE st.mem (vb + disp).toNat vv.toNat w } := by
      rw [step_single_instr
        (st := { st with pc := st.pc + (emitConst64 t0 disp).length + 1, regs := r2 }) hfn hi2]
      have hrv : nthNat r2 v % u64Mod = vv.toNat := by rw [hr2oth v hvt, hvv, u64_toNat_mod]
      simp only [stepInstr, mkStore, mkInstr0, hop, hw,
        Nat.ble_eq.mpr (by omega : t0 + 1 ≤ fn0.numRegs),
        Nat.ble_eq.mpr (by omega : v + 1 ≤ fn0.numRegs), Bool.and_self, ↓reduceIte]
      rw [hrt0, hinb, hrv]; simp [Nat.add_assoc]
    exact ⟨r2, by simpa [List.length_append, Nat.add_assoc] using
        hr12.trans (LqbReachIn.single hst3), hr2len, hmem', hr2oth⟩

/-! ## 4. Structural Extraction of `lowerRB64` (`0` Split Bombs) -/

public theorem swapPerm_invol (e i : Nat) : swapPerm e (swapPerm e i) = i := by
  unfold swapPerm
  by_cases h1 : i = 0
  · subst h1; by_cases he : e = 0 <;> simp [he]
  · by_cases h2 : i = e <;> simp [h1, h2]

public theorem swapPerm_lt {e n i : Nat} (he : e < n) (hi : i < n) : swapPerm e i < n := by
  unfold swapPerm; split; · exact he
  split; · omega
  · exact hi

private theorem lowerInstr_len_indep (fns : Array RB64.FnInfo) (fnPerm : Nat → Nat)
    (m1 m2 : UInt32 → Nat) (ns rc : Nat) (ins : RB64.Instr) {c1 : List Instr0}
    (h1 : lowerInstr fns fnPerm m1 ns rc ins = some c1) :
    ∃ c2, lowerInstr fns fnPerm m2 ns rc ins = some c2 ∧ c2.length = c1.length := by
  cases ins with
  | core ci =>
    cases ci with
    | jmp _ | bnez _ _ | beqz _ _ | beq _ _ _ | bne _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      injection h1 with h1; subst h1; exact ⟨_, rfl, by simp [List.length_append]⟩
    | _ => exact ⟨c1, h1, rfl⟩
  | opt _ => exact ⟨c1, h1, rfl⟩
  | amode _ | fbr _ => cases h1

private theorem lowerFnCodeAux_slice {fns : Array RB64.FnInfo} {fnPerm : Nat → Nat}
    {ns rc : Nat} {code : Array RB64.Instr} {entry : Nat} {pcOff : List Nat} :
    ∀ {idx rem acc : Nat} {offs : List Nat} {out : List Instr0},
      buildPcOffAux fns fnPerm ns rc code entry idx rem acc = some offs →
      lowerFnCodeAux fns fnPerm ns rc code entry pcOff idx rem = some out →
      offs.length = rem + 1 ∧ nthNat offs 0 = acc ∧ acc ≤ nthNat offs rem ∧
      out.length = nthNat offs rem - acc ∧
      (∀ k, k < rem →
        ∃ ins chunk,
          code[entry + idx + k]? = some ins ∧
          lowerInstr fns fnPerm (fun t => nthNat pcOff (t.toNat - entry)) ns rc ins = some chunk ∧
          nthNat offs k ≥ acc ∧
          LqbSliceAt out (nthNat offs k - acc) chunk ∧
          nthNat offs (k + 1) = nthNat offs k + chunk.length) := by
  intro idx rem; induction rem generalizing idx with
  | zero =>
    intro acc offs out hoff hl
    simp only [buildPcOffAux, Option.some.injEq] at hoff
    simp only [lowerFnCodeAux, Option.some.injEq] at hl
    subst hoff; subst hl
    exact ⟨rfl, rfl, Nat.le_refl _, by simp [nthNat], fun _ hk => by omega⟩
  | succ m ih =>
    intro acc offs out hoff hl
    unfold buildPcOffAux at hoff; unfold lowerFnCodeAux at hl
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
          obtain ⟨_, hch2, hlen_eq⟩ := lowerInstr_len_indep fns fnPerm (fun _ => 0)
            (fun t => nthNat pcOff (t.toNat - entry)) ns rc ins hl0
          rw [hl1] at hch2; cases hch2
          cases hro : buildPcOffAux fns fnPerm ns rc code entry (idx + 1) m (acc + ch0.length) with
          | none => simp only [hro, Option.map_none] at hoff; cases hoff
          | some restOff =>
            simp only [hro, Option.map_some, Option.some.injEq] at hoff; cases hoff
            cases hrl : lowerFnCodeAux fns fnPerm ns rc code entry pcOff (idx + 1) m with
            | none => simp only [hrl, Option.map_none] at hl; cases hl
            | some restOut =>
              simp only [hrl, Option.map_some, Option.some.injEq] at hl; cases hl
              obtain ⟨hroLen, h0, hacc_le, hrestLen, hrestSlice⟩ := ih hro hrl
              refine ⟨by simp [hroLen], rfl, by simp only [nthNat]; omega,
                by simp [List.length_append, hrestLen, nthNat, hlen_eq]; omega, fun k hk => ?_⟩
              cases k with
              | zero =>
                refine ⟨ins, ch1, by simpa using hc, hl1, Nat.le_refl _,
                  fun j hj => ?_, by simpa [nthNat, hlen_eq] using h0⟩
                simp only [nthNat, Nat.sub_self, Nat.zero_add, getInstr?_eq_getElem?]
                exact List.getElem?_append_left hj
              | succ j =>
                obtain ⟨ins', ch', hc', hl', hge', hsl', hnext'⟩ := hrestSlice j (by omega)
                refine ⟨ins', ch', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hc', hl',
                  by simpa [nthNat] using Nat.le_trans (Nat.le_add_right acc ch0.length) hge',
                  fun t ht => ?_, by simpa [nthNat] using hnext'⟩
                simp only [nthNat, getInstr?_eq_getElem?]
                rw [List.getElem?_append_right (by omega),
                  show nthNat restOff j - acc + t - ch1.length =
                    nthNat restOff j - (acc + ch0.length) + t by omega]
                simpa [getInstr?_eq_getElem?] using hsl' t ht

public theorem lowerFn_spec {P : RB64.Prog} {fnPerm : Nat → Nat} {fn : RB64.FnInfo}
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
  unfold lowerFn at h; dsimp only at h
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
      · simp only [hclen, ↓reduceIte, Option.some.injEq] at h; cases h
        obtain ⟨hpolen, hpo0, _, hcodelen, hslice⟩ := lowerFnCodeAux_slice hpo hlc
        rw [Nat.sub_zero] at hcodelen
        refine ⟨h1, h2, h3, rfl, rfl, pcOff, hpolen, hpo0, hcodelen.symm, fun k hk => ?_⟩
        obtain ⟨ins, chunk, hc, hl, _, hsl, hnext⟩ := hslice k hk
        have hne_chunk := (lowerInstr_length_bounds hl).1
        have hle_end : nthNat pcOff (k + 1) ≤ nthNat pcOff fn.codeLen.toNat := by
          have htr : ∀ d, k + 1 + d ≤ fn.codeLen.toNat →
              nthNat pcOff (k + 1) ≤ nthNat pcOff (k + 1 + d) := by
            intro d; induction d with
            | zero => intro _; exact Nat.le_refl _
            | succ d' ihd =>
              intro hle
              obtain ⟨_, _, _, _, _, _, hnj⟩ := hslice (k + 1 + d') (by omega)
              exact Nat.le_trans (ihd (by omega))
                (by simpa [Nat.add_assoc] using
                  (show nthNat pcOff (k + 1 + d') ≤ nthNat pcOff (k + 1 + d' + 1) by omega))
          simpa [Nat.add_sub_of_le (show k + 1 ≤ fn.codeLen.toNat by omega)] using
            htr (fn.codeLen.toNat - (k + 1)) (by omega)
        exact ⟨ins, chunk, by simpa using hc, hl, by simpa using hsl, hnext, by dsimp only; omega⟩
      · simp only [hclen, ↓reduceIte] at h; cases h

public theorem lowerFnsAux_spec {P : RB64.Prog} {ei : Nat} :
    ∀ {idx rem : Nat} {fns : List FlatFn0},
      lowerFnsAux P ei idx rem = some fns →
      fns.length = rem ∧
      ∀ k, k < rem →
        ∃ fn fn0,
          P.fns[swapPerm ei (idx + k)]? = some fn ∧
          getFn? fns k = some fn0 ∧
          lowerFn P (swapPerm ei) fn = some fn0 := by
  intro idx rem; induction rem generalizing idx with
  | zero =>
    intro fns h; simp only [lowerFnsAux, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hk => by omega⟩
  | succ m ih =>
    intro fns h; unfold lowerFnsAux at h
    cases hf : P.fns[swapPerm ei idx]? with
    | none => simp only [hf] at h; cases h
    | some fn =>
      simp only [hf] at h
      cases hlf : lowerFn P (swapPerm ei) fn with
      | none => simp only [hlf] at h; cases h
      | some fn0 =>
        simp only [hlf] at h
        cases hr : lowerFnsAux P ei (idx + 1) m with
        | none => simp only [hr, Option.map_none] at h; cases h
        | some rest =>
          simp only [hr, Option.map_some, Option.some.injEq] at h; cases h
          obtain ⟨hlen, hrest⟩ := ih hr
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero => exact ⟨fn, fn0, by simpa using hf, rfl, hlf⟩
          | succ j =>
            obtain ⟨fn', fn0', hf', hg', hlf'⟩ := hrest j (by omega)
            exact ⟨fn', fn0', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hf', hg', hlf'⟩

public theorem wfRange_get {code : Array RB64.Instr} {fns : Array RB64.FnInfo} {fn : RB64.FnInfo} :
    ∀ {start count : Nat},
      RB64.wfRange code fns fn start count = true →
      ∀ k, k < count → ∃ ins, code[start + k]? = some ins ∧ ins.wf fns fn = true := by
  intro start count; induction count generalizing start with
  | zero => intro _ _ hk; omega
  | succ _ ih =>
    intro h k hk; unfold RB64.wfRange at h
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

private theorem array_all_of_getElem? {α : Type} {p : α → Bool} {xs : Array α} {i : Nat} {x : α}
    (hall : xs.all p = true) (hx : xs[i]? = some x) : p x = true := by
  have hi : i < xs.size :=
    Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hx; cases hx
  exact Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hx) ▸
    Array.all_eq_true.mp hall i hi

public theorem progWf_fn {P : RB64.Prog} (hwf : P.wf = true) {i : Nat} {fn : RB64.FnInfo}
    (hfn : P.fns[i]? = some fn) :
    0 < fn.codeLen.toNat ∧ fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    RB64.wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold RB64.Prog.wf at hwf
  have h1 := array_all_of_getElem? ((Bool.and_eq_true _ _).mp hwf).2 hfn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

public theorem progClosed_fallthrough {P : RB64.Prog} (hclosed : P.closed = true)
    {i : Nat} {fn : RB64.FnInfo} (hfn : P.fns[i]? = some fn)
    {pc : Nat} (_hlo : fn.entry.toNat ≤ pc) (hhi : pc < fn.entry.toNat + fn.codeLen.toNat)
    {ins : RB64.Instr} (hins : P.code[pc]? = some ins) (hnt : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat := by
  if hlt : pc + 1 < fn.entry.toNat + fn.codeLen.toNat then exact hlt
  else
    have h1 := array_all_of_getElem? hclosed hfn; unfold RB64.FnInfo.closed at h1
    rw [show fn.entry.toNat + fn.codeLen.toNat - 1 = pc by omega, hins] at h1
    simp only [hnt] at h1; cases h1

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
