/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.MemKernelLin

/-!
# Base Symbolic Trace & Validator Lemmas for `MemKernel` (`MemKernelLemmas`)
Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `MemKernel`
(`memzero1/4/8`, `memset1/4/8`, `memcpy1/4/8` via `ByteArray.copySlice`) against `PackedStepRel`
and `VM.stepSafe`, plus `LimbKernelLemmas`-compatible side-table and `FrameLiveRel` wire theorems.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-! ## 0. Pure-Nat, Bool, Option & Descriptor Proof Helpers -/
private theorem mk_ite_some {P : Prop} [Decidable P] {α : Type} {x : α} {t : Option α}
    (h : (if P then t else none) = some x) : P ∧ t = some x := by
  by_cases hp : P; · exact ⟨hp, by rwa [ite_eq_left hp] at h⟩
  · rw [ite_eq_right hp] at h; cases h
private theorem mk_ba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R := let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb
private theorem mk_ba3 {a b c : Bool} {R : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → R) : R :=
  mk_ba2 h fun h1 hc => mk_ba2 h1 fun ha hb => k ha hb hc
private theorem mk_ba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  mk_ba2 h fun h1 he => mk_ba2 h1 fun h2 hd => mk_ba3 h2 fun ha hb hc => k ha hb hc hd he
private theorem mk_not_true {b : Bool} (h : (!b) = true) : b = false := by cases b; rfl; cases h
private theorem mk_usize_sub1 {rem : USize} {k : Nat} (hn : rem.toNat = k + 1) :
    (rem - 1).toNat = k := by
  have hle : (1 : USize) ≤ rem :=
    USize.le_iff_toNat_le.mpr (by rw [usize_one_toNat, hn]; exact Nat.succ_le_succ (Nat.zero_le k))
  rw [USize.toNat_sub_of_le _ _ hle, usize_one_toNat, hn]; exact Nat.add_sub_cancel k 1
private theorem mk_usize_add_w {off : USize} {w : MemWidth} {k sz : Nat}
    (hsz : sz < USize.size) (hfit : off.toNat + ((k + 1) * w.bytes) ≤ sz) :
    (off + w.bytesUSize).toNat = off.toNat + w.bytes := by
  have h1 : off.toNat + w.bytes ≤ sz :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_mul k w.bytes ▸ Nat.le_add_left _ _) _) hfit
  rw [USize.toNat_add, memWidth_bytesUSize_toNat, ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hsz)]
private theorem mk_u64_toUSize_toNat {x : UInt64} (h : x.toNat < USize.size) :
    x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]
private theorem mk_u64_toNat_lt_usize {w : MemWidth} {a n : UInt64} {sz : Nat}
    (hsz : sz < USize.size) (hfit : a.toNat + n.toNat * w.bytes ≤ sz) :
    a.toNat < USize.size ∧ n.toNat < USize.size ∧ n.toNat * w.bytes < USize.size := by
  have hwb : 0 < w.bytes := by cases w <;> decide
  have hmul : n.toNat * w.bytes ≤ sz := Nat.le_trans (Nat.le_add_left _ _) hfit
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfit) hsz,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right n.toNat hwb) hmul) hsz,
    Nat.lt_of_le_of_lt hmul hsz⟩
private theorem mk_nat_ofNat_u64 {w : MemWidth} {a n sz : Nat}
    (hsz : sz < USize.size) (hfit : a + n * w.bytes ≤ sz) : (UInt64.ofNat n).toNat = n := by
  have hwb : 0 < w.bytes := by cases w <;> decide
  have hn := Nat.le_trans (Nat.le_mul_of_pos_right n hwb) (Nat.le_trans (Nat.le_add_left _ _) hfit)
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le hsz USize.size_le))
private theorem byte_of_masked_zero (w : MemWidth) (val : UInt64)
    (hz : (val &&& w.loadMask) == 0) (k : Nat) (hk : k < w.bytes) :
    (val >>> UInt64.ofNat (k * 8)).toUInt8 = 0 := by
  have hmod : val.toNat % 2 ^ (w.bytes * 8) = 0 := by
    have hval := congrArg UInt64.toNat (beq_iff_eq.mp hz); rw [UInt64.toNat_and] at hval
    cases w with
    | w1 => change val.toNat &&& (2 ^ 8 - 1) = 0 at hval
            rwa [Nat.and_two_pow_sub_one_eq_mod] at hval
    | w4 => change val.toNat &&& (2 ^ 32 - 1) = 0 at hval
            rwa [Nat.and_two_pow_sub_one_eq_mod] at hval
    | w8 => change val.toNat &&& (2 ^ 64 - 1) = 0 at hval
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt val.toNat_lt] at hval
            exact (Nat.mod_eq_of_lt val.toNat_lt).trans hval
  apply UInt8.toNat.inj
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  have hk8 : k * 8 < 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hk hw) (by decide))
      (by decide)
  have hsh : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk8 (by decide)), Nat.mod_eq_of_lt hk8]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow]
  have hdvd : 2 ^ (k * 8) * 256 ∣ 2 ^ (w.bytes * 8) := by
    rw [show 2 ^ (k * 8) * 256 = 2 ^ (k * 8 + 8) from by simp [Nat.pow_add]]
    have hle : k * 8 + 8 ≤ w.bytes * 8 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 8 hk
    exact Nat.pow_dvd_pow 2 hle
  rcases Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hmod) with ⟨q, hq⟩
  rw [hq, Nat.mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos _)]; simp

/-- Sequential `n`-element `memset` specification directly matching `n` `VM.stepSafe` stores. -/
@[expose] public def seqMemSetBA (w : MemWidth) (val : UInt64) (start : Nat) :
    (n : Nat) → (mem : ByteArray) → (hsz : mem.size < USize.size) →
    (hfit : start + n * w.bytes ≤ mem.size) → ByteArray
  | 0, mem, _, _ => mem
  | k + 1, mem, hsz, hfit =>
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hfit' : start + w.bytes + k * w.bytes ≤ mem.size := by
      rw [Nat.add_assoc, Nat.add_comm w.bytes, ← hmul]; exact hfit
    have hoff : (USize.ofNat start).toNat = start :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfit)
        (USize.size_eq_two_pow ▸ hsz))
    let mem1 := storeWidthBA w mem (USize.ofNat start) val
      (hoff.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hfit') hsz
    have hmem1 : mem1.size = mem.size := storeWidthBA_size w mem _ val _ hsz
    seqMemSetBA w val (start + w.bytes) k mem1 (hmem1 ▸ hsz) (hmem1.symm ▸ hfit')
private theorem seqMemSetBA_size (w : MemWidth) (val : UInt64) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : start + n * w.bytes ≤ mem.size) :
    (seqMemSetBA w val start n mem hsz hfit).size = mem.size := by
  induction n generalizing start mem with
  | zero => rfl
  | succ k ih => dsimp only [seqMemSetBA]; exact (ih _ _ _ _).trans (storeWidthBA_size ..)
private theorem seqMemSetBA_zero_getElem (w : MemWidth) (val : UInt64)
    (hz : (val &&& w.loadMask) == 0) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : start + n * w.bytes ≤ mem.size) (j : Nat)
    (hj : j < (seqMemSetBA w val start n mem hsz hfit).size) :
    (seqMemSetBA w val start n mem hsz hfit)[j]'hj =
      if start ≤ j ∧ j < start + n * w.bytes then 0
      else mem[j]'(by rw [← seqMemSetBA_size w val start n mem hsz hfit]; exact hj) := by
  induction n generalizing start mem with
  | zero =>
    dsimp only [seqMemSetBA]
    have hnot : ¬ (start ≤ j ∧ j < start + 0 * w.bytes) := fun ⟨h1, h2⟩ => by
      rw [Nat.zero_mul, Nat.add_zero] at h2; exact Nat.not_lt_of_ge h1 h2
    rw [ite_eq_right hnot]; rfl
  | succ k ih =>
    dsimp only [seqMemSetBA] at hj ⊢
    have hadd : start + w.bytes + k * w.bytes = start + (k + 1) * w.bytes := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm w.bytes]
    have hoff : (USize.ofNat start).toNat = start := by
      rw [USize.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hfit)
        (USize.size_eq_two_pow ▸ hsz))
    rw [ih (start + w.bytes) _ _ _ hj]
    by_cases htail : start + w.bytes ≤ j ∧ j < start + w.bytes + k * w.bytes
    · have hfull : start ≤ j ∧ j < start + (k + 1) * w.bytes :=
        ⟨Nat.le_trans (Nat.le_add_right _ _) htail.1, hadd ▸ htail.2⟩
      rw [ite_eq_left htail, ite_eq_left hfull]
    · rw [ite_eq_right htail, storeWidthBA_getElem]; simp only [hoff]
      by_cases hhead : start ≤ j ∧ j < start + w.bytes
      · have hfull : start ≤ j ∧ j < start + (k + 1) * w.bytes :=
          ⟨hhead.1, hadd ▸ Nat.lt_of_lt_of_le hhead.2 (Nat.le_add_right _ _)⟩
        rw [ite_eq_left hhead, ite_eq_left hfull]
        exact byte_of_masked_zero w val hz (j - start) (Nat.sub_lt_left_of_lt_add hhead.1 hhead.2)
      · have hnot : ¬ (start ≤ j ∧ j < start + (k + 1) * w.bytes) := fun ⟨h1, h2⟩ => by
          by_cases hlt : j < start + w.bytes
          · exact hhead ⟨h1, hlt⟩
          · exact htail ⟨Nat.le_of_not_lt hlt, hadd.symm ▸ h2⟩
        rw [ite_eq_right hhead, ite_eq_right hnot]
public theorem seqMemSetBA_congr {w : MemWidth} {val : UInt64} {s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hf1 : s1 + n1 * w.bytes ≤ m1.size} {hf2 : s2 + n2 * w.bytes ≤ m2.size}
    (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemSetBA w val s1 n1 m1 hsz1 hf1 = seqMemSetBA w val s2 n2 m2 hsz2 hf2 := by
  subst hs; subst hn; subst hm; rfl
private theorem seqMemSetBA_zero_eq (w : MemWidth) (val : UInt64) (start k : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hk : start + k * w.bytes ≤ mem.size)
    (h0 : k = 0) : mem = seqMemSetBA w val start k mem hsz hk := by
  subst h0; rfl
private theorem memsetLoopCore_eq_seq_aux (n : Nat) (w : MemWidth) (val : UInt64)
    (off rem : USize) (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : off.toNat + rem.toNat * w.bytes ≤ mem.size) :
    memsetLoopCore w val off rem mem hsz hfit =
      seqMemSetBA w val off.toNat rem.toNat mem hsz hfit := by
  induction n generalizing off rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memsetLoopCore]; simp only [heq, ↓reduceDIte]
    exact seqMemSetBA_zero_eq w val off.toNat rem.toNat mem hsz hfit hn
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hof : USize.ofNat off.toNat = off := @USize.ofNat_toNat off
    have hfit' : off.toNat + (k + 1) * w.bytes ≤ mem.size := hn ▸ hfit
    have hadd := mk_usize_add_w hsz hfit'
    have hsub := mk_usize_sub1 hn
    have hsNext : seqMemSetBA w val off.toNat rem.toNat mem hsz hfit =
        seqMemSetBA w val off.toNat (k + 1) mem hsz hfit' := seqMemSetBA_congr rfl hn rfl
    have hst : ∀ (a b : USize) {ha : a.toNat + w.bytes ≤ mem.size}
        {hb : b.toNat + w.bytes ≤ mem.size}, a = b →
        storeWidthBA w mem a val ha hsz = storeWidthBA w mem b val hb hsz := by
      rintro a _ ha hb rfl; rfl
    have hwFit : off.toNat + w.bytes ≤ mem.size :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_mul k w.bytes ▸ Nat.le_add_left _ _) _) hfit'
    cases w
    all_goals
      unfold memsetLoopCore; dsimp only; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
      rw [ih (off + _) (rem - 1) hsub, hsNext]; dsimp only [seqMemSetBA]
      exact seqMemSetBA_congr hadd hsub (hst off _ (ha := hwFit) hof.symm)
private theorem runMemSetU_eq_seq (w : MemWidth) (val startAddr n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : startAddr.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemSetU w val startAddr n mem hsz hfit =
      seqMemSetBA w val startAddr.toNat n.toNat mem hsz hfit := by
  unfold runMemSetU
  by_cases hn0 : n == 0
  · simp only [hn0, ↓reduceIte]
    exact seqMemSetBA_zero_eq w val startAddr.toNat n.toNat mem hsz hfit
      (by rw [beq_iff_eq.mp hn0]; rfl)
  simp only [hn0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨haLt, hnLt, hmulLt⟩ := mk_u64_toNat_lt_usize hsz hfit
  have hUsz := mk_u64_toUSize_toNat haLt; have hnU := mk_u64_toUSize_toNat hnLt
  by_cases hz : (val &&& w.loadMask) == 0
  · simp only [hz, ↓reduceIte]
    have hlenU : (n.toUSize * w.bytesUSize).toNat = n.toNat * w.bytes := by
      rw [USize.toNat_mul, hnU, memWidth_bytesUSize_toNat, ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt hmulLt]
    have hmz := memZeroSlice_spec mem startAddr.toUSize (n.toUSize * w.bytesUSize) hsz
      (by rw [hUsz, hlenU]; exact hfit)
    refine ByteArray.ext_getElem
      (hmz.1.trans (seqMemSetBA_size w val startAddr.toNat n.toNat mem hsz hfit).symm)
      fun j hj1 hj2 => by
        rw [hmz.2 j hj1, seqMemSetBA_zero_getElem w val hz startAddr.toNat n.toNat mem hsz hfit j
          hj2]
        simp only [hUsz, hlenU]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [memsetLoopCore_eq_seq_aux n.toNat w val startAddr.toUSize n.toUSize hnU]
    exact seqMemSetBA_congr hUsz hnU rfl
public theorem runMemSet_eq_seq (w : MemWidth) (val startAddr : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : startAddr.toNat + n * w.bytes ≤ mem.size) :
    runMemSet w val startAddr n mem hsz hfit =
      seqMemSetBA w val startAddr.toNat n mem hsz hfit := by
  have hn64 := mk_nat_ofNat_u64 hsz hfit
  unfold runMemSet; dsimp only; rw [runMemSetU_eq_seq]; exact seqMemSetBA_congr rfl hn64 rfl
public theorem seqMemCopyFillBA_congr {w : MemWidth} {f1 f2 : UInt64} {d1 d2 s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hfd1 : d1 + n1 * w.bytes ≤ m1.size} {hfd2 : d2 + n2 * w.bytes ≤ m2.size}
    {hfs1 : s1 + n1 * w.bytes ≤ m1.size} {hfs2 : s2 + n2 * w.bytes ≤ m2.size}
    (hf : f1 = f2) (hd : d1 = d2) (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemCopyFillBA w f1 d1 s1 n1 m1 hsz1 hfd1 hfs1 =
      seqMemCopyFillBA w f2 d2 s2 n2 m2 hsz2 hfd2 hfs2 := by
  subst hf; subst hd; subst hs; subst hn; subst hm; rfl
private theorem stepMemCopyFill_congr (w : MemWidth) (fillVal : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2)
    (h1d h1s h1s' h1z h2d h2s h2s' h2z) :
    storeWidthBA w (storeWidthBA w mem d1 (loadWidthBA w mem s1 h1s hsz) h1d hsz)
        s1 fillVal h1s' h1z =
      storeWidthBA w (storeWidthBA w mem d2 (loadWidthBA w mem s2 h2s hsz) h2d hsz)
        s2 fillVal h2s' h2z := by
  subst hd; subst hs; rfl
private theorem seqMemCopyFillBA_zero_eq (w : MemWidth) (fillVal : UInt64) (d s k : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : d + k * w.bytes ≤ mem.size) (hs : s + k * w.bytes ≤ mem.size) (h0 : k = 0) :
    mem = seqMemCopyFillBA w fillVal d s k mem hsz hd hs := by subst h0; rfl
private theorem copyFillLoopCore_eq_seq_aux (n : Nat) (w : MemWidth) (fillVal : UInt64)
    (dstOff srcOff rem : USize) (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hs : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    copyFillLoopCore w fillVal dstOff srcOff rem mem hsz hd hs =
      seqMemCopyFillBA w fillVal dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs := by
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [copyFillLoopCore]; simp only [heq, ↓reduceDIte]
    exact seqMemCopyFillBA_zero_eq w fillVal dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs hn
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have haddD := mk_usize_add_w hsz (hn ▸ hd)
    have haddS := mk_usize_add_w hsz (hn ▸ hs)
    have hsub := mk_usize_sub1 hn
    have hsNext : seqMemCopyFillBA w fillVal dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs =
        seqMemCopyFillBA w fillVal dstOff.toNat srcOff.toNat (k + 1) mem hsz (hn ▸ hd) (hn ▸ hs) :=
      seqMemCopyFillBA_congr rfl rfl rfl hn rfl
    unfold copyFillLoopCore; dsimp only; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    rw [ih (dstOff + _) (srcOff + _) (rem - 1) hsub, hsNext]
    conv => rhs; dsimp only [seqMemCopyFillBA]
    exact seqMemCopyFillBA_congr rfl haddD haddS hsub
      (stepMemCopyFill_congr w fillVal mem hsz USize.ofNat_toNat.symm USize.ofNat_toNat.symm
        _ _ _ _ _ _ _ _)
public theorem runMemCopyFillU_eq_seq (w : MemWidth) (fillVal dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCopyFillU w fillVal dstStart srcStart n mem hsz hfitD hfitS =
      seqMemCopyFillBA w fillVal dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS := by
  unfold runMemCopyFillU; dsimp only
  by_cases hn0 : n == 0
  · simp only [hn0, ↓reduceIte]
    exact seqMemCopyFillBA_zero_eq w fillVal dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD
      hfitS (by rw [beq_iff_eq.mp hn0]; rfl)
  simp only [hn0, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hdLt, hnLt, _⟩ := mk_u64_toNat_lt_usize hsz hfitD
  obtain ⟨hsLt, _, _⟩ := mk_u64_toNat_lt_usize hsz hfitS
  have hnU := mk_u64_toUSize_toNat hnLt
  have hdU := mk_u64_toUSize_toNat hdLt; have hsU := mk_u64_toUSize_toNat hsLt
  rw [copyFillLoopCore_eq_seq_aux n.toNat w fillVal dstStart.toUSize srcStart.toUSize n.toUSize hnU]
  exact seqMemCopyFillBA_congr rfl hdU hsU hnU rfl
private theorem runMemCopyFillU_eq (w : MemWidth) (fillVal dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCopyFillU w fillVal dstStart srcStart n mem hsz hfitD hfitS =
      runMemCopyFill w fillVal dstStart srcStart n.toNat mem := by
  unfold runMemCopyFill; dsimp only
  have hwb : w.bytes ≠ 0 := by cases w <;> decide
  have hbeq : (n.toNat * w.bytes == 0) = (n == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; apply UInt64.toNat.inj; change n.toNat = 0
      rcases Nat.mul_eq_zero.mp h with h1 | h2; exact h1; exact absurd h2 hwb
    · intro h; subst h; simp
  rw [hbeq]
  by_cases hskip : (n == 0) = true
  · simp only [hskip, ↓reduceIte, runMemCopyFillU]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hcond : mem.size < USize.size ∧ dstStart.toNat + n.toNat * w.bytes ≤ mem.size ∧
        srcStart.toNat + n.toNat * w.bytes ≤ mem.size := ⟨hsz, hfitD, hfitS⟩
    rw [dite_eq_left hcond]; simp only [UInt64.ofNat_toNat]
public theorem runMemCopyFill_eq_seq_any (w : MemWidth) (fillVal dstStart srcStart : UInt64)
    (n : Nat) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size) :
    runMemCopyFill w fillVal dstStart srcStart n mem =
      seqMemCopyFillBA w fillVal dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS := by
  have hn64 := mk_nat_ofNat_u64 hsz hfitD
  have htmp := runMemCopyFillU_eq w fillVal dstStart srcStart (UInt64.ofNat n) mem hsz
    (by rw [hn64]; exact hfitD) (by rw [hn64]; exact hfitS)
  conv at htmp => rhs; rw [hn64]
  rw [← htmp, runMemCopyFillU_eq_seq]; exact seqMemCopyFillBA_congr rfl rfl rfl hn64 rfl
public theorem runMemCpy_eq_seq (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size)
    (_hno : checkNoOverlapU64 dstStart srcStart (UInt64.ofNat (n * w.bytes)) = true) :
    runMemCpy w dstStart srcStart n mem =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS :=
  runMemCpy_eq_seq_any w dstStart srcStart n mem hsz hfitD hfitS
public theorem u64_shl_width_eq (w : MemWidth) (n : UInt64) (h : n.toNat * w.bytes < 2 ^ 64) :
    n <<< w.shift.toUInt64 = UInt64.ofNat (n.toNat * w.bytes) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, u64_shl_width_toNat n w h]
public def NoLoaded (st : MemSymState) : Prop :=
  ∀ v w src, st.slots.getD v .unk ≠ .loaded w src
public def AllLoadedEq (st : MemSymState) (wL : MemWidth) (srcL : MemAddrSpec) : Prop :=
  ∀ v w src, st.slots.getD v .unk = .loaded w src → w = wL ∧ src = srcL
public abbrev memSub1 (b : Bool) (x : UInt64) : UInt64 := if b then x - 1 else x
public theorem memSub1_add_ofNat {sub1 : Bool} {x : UInt64} {k : Nat}
    (hnz : sub1 = true → x ≠ 0) (hadd : (x + UInt64.ofNat k).toNat = x.toNat + k) :
    memSub1 sub1 (x + UInt64.ofNat k) = memSub1 sub1 x + UInt64.ofNat k ∧
    (memSub1 sub1 x + UInt64.ofNat k).toNat = (memSub1 sub1 x).toNat + k := by
  cases sub1 with
  | false => exact ⟨rfl, hadd⟩
  | true =>
    have hxPos : 1 ≤ x.toNat := Nat.pos_of_ne_zero fun hz => hnz rfl (UInt64.toNat.inj hz)
    have hle1 : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr hxPos
    have hsubX : (x - 1).toNat = x.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ hle1]; rfl
    have hltK : x.toNat + k < 2 ^ 64 := hadd ▸ (x + UInt64.ofNat k).toNat_lt
    have hkLt : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k x.toNat) hltK
    have hleK : (1 : UInt64) ≤ x + UInt64.ofNat k :=
      UInt64.le_iff_toNat_le.mpr (hadd.symm ▸ Nat.le_trans hxPos (Nat.le_add_right _ _))
    have hsubAdd : (x + UInt64.ofNat k - 1).toNat = x.toNat + k - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ hleK, hadd]; rfl
    have hsubLe : x.toNat - 1 + k < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ _) _) hltK
    have haddSub : (x - 1 + UInt64.ofNat k).toNat = (x - 1).toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hkLt, hsubX,
        Nat.mod_eq_of_lt hsubLe]
    exact ⟨UInt64.toNat.inj (by
        simp only [memSub1, ↓reduceIte]; rw [hsubAdd, haddSub, hsubX, Nat.sub_add_comm hxPos]),
      by simpa only [memSub1, ↓reduceIte] using haddSub⟩
public theorem setSlot_props {st st' : MemSymState} {d : Slot} {v : MemSymVal} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : st.setSlot d v = some st') :
    d.toNat < ns ∧
    st'.slots.size = ns ∧ st'.written.size = ns ∧
    st'.hasLoad = st.hasLoad ∧ st'.stored = st.stored ∧
    st'.storeWidth? = st.storeWidth? ∧ st'.dstIdx? = st.dstIdx? ∧
    st'.dstAddr? = st.dstAddr? ∧ st'.dstIdxSub1 = st.dstIdxSub1 ∧ st'.op? = st.op? ∧
    (∀ j, st'.slots.getD j .unk = if j = d.toNat then v else st.slots.getD j .unk) ∧
    (∀ j, st'.written.getD j false = if j = d.toNat then true else st.written.getD j false) := by
  unfold MemSymState.setSlot at hs
  obtain ⟨hc, hEq⟩ := mk_ite_some hs; cases Option.some.inj hEq
  exact mk_ba2 hc fun hlt hweq => by
    have hltS : d.toNat < st.slots.size := of_decide_eq_true hlt
    have hd : d.toNat < ns := hsz.1 ▸ hltS
    have hltW : d.toNat < st.written.size := hsz.2.symm ▸ hd
    have hsetS : st.slots.set! d.toNat v = st.slots.set d.toNat v hltS := by
      simp [Array.set!, Array.setIfInBounds, hltS]
    have hsetW : st.written.set! d.toNat true = st.written.set d.toNat true hltW := by
      simp [Array.set!, Array.setIfInBounds, hltW]
    exact ⟨hd, by rw [hsetS, Array.size_set]; exact hsz.1,
      by rw [hsetW, Array.size_set]; exact hsz.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun j => array_getD_setBang st.slots d.toNat j v .unk hltS,
      fun j => array_getD_setBang st.written d.toNat j true false hltW⟩
public theorem memAddrSpec_eq_of_beq {a b : MemAddrSpec} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && (a4 == b4)))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
private theorem memKernelOp_eq_of_beq {a b : MemKernelOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rename_i va vb; cases va <;> cases vb <;> try cases h
    · exact congrArg (MemKernelOp.memset ∘ MemValSrc.const) (beq_iff_eq.mp h)
    · exact congrArg (MemKernelOp.memset ∘ MemValSrc.slot) (beq_iff_eq.mp h)
  · exact congrArg MemKernelOp.memcpy (memAddrSpec_eq_of_beq h)
  · rename_i sa va sb vb
    change (sa == sb && va == vb) = true at h
    exact mk_ba2 h fun h1 h2 => by
      rw [memAddrSpec_eq_of_beq h1]
      cases va <;> cases vb <;> try cases h2
      · rename_i x y; have hv : (x == y) = true := h2; rw [beq_iff_eq.mp hv]
      · rename_i x y; have hv : (x == y) = true := h2; rw [beq_iff_eq.mp hv]
@[expose] public def MemOpHasSrc : MemKernelOp → MemAddrSpec → Prop
  | .memset _, _ => False
  | .memcpy s, src => s = src
  | .copyFill s _, src => s = src
public def MemOpStepRel (op1? op2? : Option MemKernelOp) : Prop :=
  op2? = op1? ∨ ∃ src fill, op1? = some (.memcpy src) ∧ op2? = some (.copyFill src fill)
private theorem memOpStepRel_trans {a b c : Option MemKernelOp}
    (h1 : MemOpStepRel a b) (h2 : MemOpStepRel b c) : MemOpStepRel a c := by
  rcases h1 with rfl | ⟨s1, f1, ha, hb⟩; exact h2
  rcases h2 with rfl | ⟨_, _, hb', _⟩; exact Or.inr ⟨s1, f1, ha, hb⟩; rw [hb] at hb'; cases hb'
private theorem memOpHasSrc_of_stepRel {src : MemAddrSpec} {opEnd : MemKernelOp}
    (h : MemOpStepRel (some (.memcpy src)) (some opEnd)) : MemOpHasSrc opEnd src := by
  rcases h with hEq | ⟨_, _, h1, h2⟩
  · cases Option.some.inj hEq; rfl
  · cases MemKernelOp.memcpy.inj (Option.some.inj h1); cases Option.some.inj h2; rfl
private theorem stepMemStore_props {st st' : MemSymState} {w : MemWidth} {dstIdx : Slot}
    {dstAddr : MemAddrSpec} {vSlot : Slot} {sub1 : Bool} {sIdx? : Option Slot}
    (hs : stepMemStore st w dstIdx dstAddr vSlot sub1 sIdx? = some st') :
    st'.stored = true ∧ st'.slots = st.slots ∧ st'.written = st.written ∧
    st'.hasLoad = st.hasLoad ∧
    ((st.stored = false ∧ st'.storeWidth? = some w ∧ st'.dstIdx? = some dstIdx ∧
      st'.dstAddr? = some dstAddr ∧ st'.dstIdxSub1 = sub1 ∧
      ∃ op, st'.op? = some op ∧
        match st.slots.getD vSlot.toNat .unk with
        | .const c => st.hasLoad = false ∧ op = .memset (.const c)
        | .init sV => st.hasLoad = false ∧ op = .memset (.slot sV)
        | .loaded w' src => st.hasLoad = true ∧ w' = w ∧ op = .memcpy src
        | _ => False) ∨
     (st.stored = true ∧ ∃ sIdx src fill,
        sIdx? = some sIdx ∧ dstIdx = sIdx ∧ dstAddr = src ∧ sub1 = false ∧
        st.storeWidth? = some w ∧ st.dstIdxSub1 = false ∧ st.op? = some (.memcpy src) ∧
        st'.storeWidth? = st.storeWidth? ∧ st'.dstIdx? = st.dstIdx? ∧
        st'.dstAddr? = st.dstAddr? ∧ st'.dstIdxSub1 = false ∧
        st'.op? = some (.copyFill src fill) ∧
        match st.slots.getD vSlot.toNat .unk with
        | .const c => fill = .const c | .init sV => fill = .slot sV | _ => False)) := by
  unfold stepMemStore at hs
  cases hst : st.stored with
  | false =>
    simp only [hst, Bool.not_false, ↓reduceIte] at hs
    cases hv : st.slots.getD vSlot.toNat .unk <;> simp only [hv] at hs
    case init sV =>
      cases hl : st.hasLoad with | true => simp [hl] at hs | false =>
        simp only [hl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩⟩
    case const c =>
      cases hl : st.hasLoad with | true => simp [hl] at hs | false =>
        simp only [hl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩⟩
    case loaded w' src =>
      by_cases hc : (st.hasLoad && w' == w) = true; rotate_left; simp [hc] at hs
      simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact mk_ba2 hc fun hhl hw =>
        ⟨rfl, rfl, rfl, rfl,
          Or.inl ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, hhl, memWidth_eq_of_beq hw, rfl⟩⟩
    all_goals cases hs
  | true =>
    simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    cases hsIdx? : sIdx? with | none => simp [hsIdx?] at hs | some sIdx =>
    cases hsw0 : st.storeWidth? with | none => simp [hsIdx?, hsw0] at hs | some w0 =>
    cases hop0 : st.op? with | none => simp [hsIdx?, hsw0, hop0] at hs | some op0 =>
    cases op0 with | memset _ | copyFill _ _ => simp [hsIdx?, hsw0, hop0] at hs | memcpy src =>
    simp only [hsIdx?, hsw0, hop0] at hs; obtain ⟨hc, hs1⟩ := mk_ite_some hs
    exact mk_ba5 hc fun hw0 hsub0 hsub1 hdiEq hdaEq => by
      cases memWidth_eq_of_beq hw0; cases beq_iff_eq.mp hdiEq; cases memAddrSpec_eq_of_beq hdaEq
      have hsub0F := mk_not_true hsub0; have hsub1F := mk_not_true hsub1; subst hsub1F
      cases hv : st.slots.getD vSlot.toNat .unk <;> simp only [hv] at hs1
      case const c =>
        simp only [Option.some.injEq] at hs1; subst hs1
        exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, dstIdx, dstAddr, .const c, rfl, rfl, rfl, rfl,
          rfl, hsub0F, rfl, rfl, rfl, rfl, hsub0F, rfl, rfl⟩⟩
      case init sV =>
        simp only [Option.some.injEq] at hs1; subst hs1
        exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, dstIdx, dstAddr, .slot sV, rfl, rfl, rfl, rfl,
          rfl, hsub0F, rfl, rfl, rfl, rfl, hsub0F, rfl, rfl⟩⟩
      all_goals cases hs1
private theorem mk_dite_size_eq {P : Prop} [Decidable P] {f : P → ByteArray} {g : ¬ P → ByteArray}
    {n : Nat} (hf : ∀ h, (f h).size = n) (hg : ∀ h, (g h).size = n) :
    (if h : P then f h else g h).size = n := by
  by_cases h : P; rw [dite_eq_left h]; exact hf h; rw [dite_eq_right h]; exact hg h
private theorem mk_ite_size_eq {P : Prop} [Decidable P] {a b : ByteArray} {n : Nat}
    (ha : a.size = n) (hb : b.size = n) : (if P then a else b).size = n := by
  by_cases h : P; rw [ite_eq_left h]; exact ha; rw [ite_eq_right h]; exact hb
private theorem memIndScatter4Exec_size_aux (n : Nat) (sz dstBase val : UInt64)
    (srcOff rem : USize) (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hszEq : sz = mem.size.toUInt64) (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) :
    (memIndScatter4Exec sz dstBase val srcOff rem mem hsz hszEq hfitS).size = mem.size := by
  induction n generalizing srcOff rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memIndScatter4Exec]; rw [dite_eq_left heq]
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hsub := mk_usize_sub1 hn
    rw [memIndScatter4Exec]; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    exact mk_dite_size_eq
      (fun _ => (ih (srcOff + 4) (rem - 1) hsub _ _ _ _).trans
        (by unfold st4; exact ByteArray.size_usetUInt32LE ..))
      (fun _ => rfl)
public theorem runMemIndScatter4U_size (sz dstBase val srcStart nU64 : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hfitS : srcStart.toNat + nU64.toNat * 4 ≤ mem.size) :
    (runMemIndScatter4U sz dstBase val srcStart nU64 mem hsz hszEq hfitS).size = mem.size :=
  memIndScatter4Exec_size_aux nU64.toUSize.toNat sz dstBase val _ _ rfl mem hsz hszEq _
public theorem runMemIndScatter4U_congr_sz {sz1 sz2 dstBase val srcStart nU64 : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size}
    (heq1 : sz1 = mem.size.toUInt64) (heq2 : sz2 = mem.size.toUInt64)
    {hf1 : srcStart.toNat + nU64.toNat * 4 ≤ mem.size}
    {hf2 : srcStart.toNat + nU64.toNat * 4 ≤ mem.size} :
    runMemIndScatter4U sz1 dstBase val srcStart nU64 mem hsz heq1 hf1 =
      runMemIndScatter4U sz2 dstBase val srcStart nU64 mem hsz heq2 hf2 := by
  subst heq1; subst heq2; rfl
private theorem memCondCopy1S2Exec_size (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem.toNat ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 2 ≤ mem.size) :
    (memCondCopy1S2Exec dstOff srcOff rem mem hsz hfitD hfitS).size = mem.size := by
  generalize hn : rem.toNat = n
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memCondCopy1S2Exec, dite_eq_left heq]
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hsub := mk_usize_sub1 hn
    rw [memCondCopy1S2Exec]; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    exact (ih (dstOff + 1) (srcOff + 2) (rem - 1) _ _ _ _ hsub).trans
      (mk_ite_size_eq rfl (Array.size_uset _))
public theorem runMemCondCopy1S2U_size (dstStart srcStart nU64 : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + nU64.toNat ≤ mem.size)
    (hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size) :
    (runMemCondCopy1S2U dstStart srcStart nU64 mem hsz hfitD hfitS).size = mem.size :=
  memCondCopy1S2Exec_size ..
public theorem memIndScatter4Check_congr (sz dstBase : UInt64) (srcOff srcEndU rem : USize)
    (m1 m2 : ByteArray) (hsz1 : m1.size < USize.size) (hsz2 : m2.size < USize.size)
    (hfit1 : srcOff.toNat + rem.toNat * 4 ≤ m1.size)
    (hfit2 : srcOff.toNat + rem.toNat * 4 ≤ m2.size)
    (hag : ∀ j (hj : j < rem.toNat * 4),
      m1[srcOff.toNat + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit1) =
      m2[srcOff.toNat + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit2)) :
    memIndScatter4Check sz dstBase srcOff srcEndU rem m1 hsz1 hfit1 =
      memIndScatter4Check sz dstBase srcOff srcEndU rem m2 hsz2 hfit2 := by
  generalize hn : rem.toNat = n
  induction n generalizing srcOff rem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memIndScatter4Check, memIndScatter4Check, dite_eq_left heq, dite_eq_left heq]
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hsub := mk_usize_sub1 hn
    have hmul : 4 ≤ rem.toNat * 4 := by
      rw [hn, Nat.succ_mul]; exact Nat.le_add_left 4 (k * 4)
    have hfit1' : srcOff.toNat + 3 < m1.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.le_trans (Nat.add_le_add_left hmul _) hfit1)
    have hfit2' : srcOff.toNat + 3 < m2.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.le_trans (Nat.add_le_add_left hmul _) hfit2)
    have hld : ld4 m1 srcOff hfit1' hsz1 = ld4 m2 srcOff hfit2' hsz2 := by
      unfold ld4; congr 1; rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
      have h0 := hag 0 (Nat.lt_of_lt_of_le (by decide : 0 < 4) hmul); simp only [Nat.add_zero] at h0
      rw [h0, hag 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hmul),
        hag 2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) hmul),
        hag 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hmul)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 :=
      mk_usize_add_w (w := .w4) hsz1 (hn ▸ hfit1)
    conv => lhs; rw [memIndScatter4Check]
    conv => rhs; rw [memIndScatter4Check]
    simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte, hld]
    by_cases h1 : memScatterDstOk sz dstBase (ld4 m2 srcOff hfit2' hsz2) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ((memScatterDstAddr dstBase (ld4 m2 srcOff hfit2' hsz2)).toUSize + 4 ≤
          srcOff + 4 || srcEndU ≤ (memScatterDstAddr dstBase (ld4 m2 srcOff hfit2' hsz2)).toUSize) =
          true
      · simp only [h2, ↓reduceIte]
        exact ih (srcOff + 4) (rem - 1) _ _ (fun j hj => by
          have hj' : 4 + j < rem.toNat * 4 := by
            rw [hsub] at hj; rw [hn, Nat.succ_mul, Nat.add_comm 4 j]
            exact Nat.add_lt_add_right hj 4
          simpa [haddS, Nat.add_assoc] using hag (4 + j) hj') hsub
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
private def StepTracePost (ns : Nat) (st st' : MemSymState) : Prop :=
  st'.slots.size = ns ∧ st'.written.size = ns ∧
  (∀ v, st.written.getD v false = true → st'.written.getD v false = true) ∧
  (st.hasLoad = true → st'.hasLoad = true) ∧
  (st.hasLoad = false → st'.hasLoad = true → st'.stored = false) ∧
  (st.stored = true → st'.stored = true ∧ st'.storeWidth? = st.storeWidth? ∧
    st'.dstIdx? = st.dstIdx? ∧ st'.dstAddr? = st.dstAddr? ∧
    st'.dstIdxSub1 = st.dstIdxSub1 ∧ MemOpStepRel st.op? st'.op?) ∧
  (st.hasLoad = false → NoLoaded st → st'.hasLoad = false → NoLoaded st') ∧
  (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL →
    AllLoadedEq st' wL srcL ∧
    (st.stored = false → st'.stored = true →
      st'.storeWidth? = some wL ∧ st'.op? = some (.memcpy srcL)))
private theorem trace_setSlot {ns : Nat} {st st' : MemSymState} {d : Slot} {v : MemSymVal}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hnlV : st.hasLoad = false → NoLoaded st → ∀ w src, v ≠ .loaded w src)
    (hallV : ∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL →
      ∀ w src, v = .loaded w src → w = wL ∧ src = srcL)
    (hset : st.setSlot d v = some st') : StepTracePost ns st st' := by
  obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ := setSlot_props hsz hset
  refine ⟨h1, h2, fun u hu => by
      rw [hgW]; by_cases h : u = d.toNat; rw [ite_eq_left h]; rw [ite_eq_right h]; exact hu,
    fun h => hhl.trans h, fun hf ht => Bool.noConfusion (hf.symm.trans (hhl.symm.trans ht)),
    fun h => ⟨hst.trans h, hsw, hdi, hda, hds, Or.inl hop⟩,
    fun hf hnl _ u w src => by
      rw [hgS]; by_cases h : u = d.toNat
      · rw [ite_eq_left h]; exact hnlV hf hnl w src
      · rw [ite_eq_right h]; exact hnl u w src,
    fun wL srcL ht hall => ⟨fun u w src hget => by
      rw [hgS] at hget; by_cases h : u = d.toNat
      · rw [ite_eq_left h] at hget; exact hallV wL srcL ht hall w src hget
      · rw [ite_eq_right h] at hget; exact hall u w src hget,
      fun hf ht' => Bool.noConfusion (hf.symm.trans (hst.symm.trans ht'))⟩⟩
private theorem trace_nonLdSet {ns : Nat} {st st' : MemSymState} {d : Slot} {v : MemSymVal}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hnv : ∀ w src, v ≠ .loaded w src) (hset : st.setSlot d v = some st') :
    StepTracePost ns st st' :=
  trace_setSlot hsz (fun _ _ => hnv) (fun _ _ _ _ w src h => absurd h (hnv w src)) hset
private theorem trace_copySet {ns : Nat} {st st' : MemSymState} {d : Slot} {a : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hset : st.setSlot d (st.slots.getD a .unk) = some st') : StepTracePost ns st st' :=
  trace_setSlot hsz (fun _ hnl => hnl a) (fun _ _ _ hall => hall a) hset
private theorem trace_ldSet {ns : Nat} {st st' : MemSymState} {d : Slot} {w : MemWidth}
    {addr : MemAddrSpec} (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hst0 : st.stored = false) (hhl0 : st.hasLoad = false)
    (hset : MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr) = some st') :
    StepTracePost ns st st' := by
  obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, _, hgW⟩ :=
    setSlot_props (st := { st with hasLoad := true }) hsz hset
  refine ⟨h1, h2, fun u hu => by
      rw [hgW]; by_cases h : u = d.toNat; rw [ite_eq_left h]; rw [ite_eq_right h]; exact hu,
    fun _ => hhl, fun _ _ => hst.trans hst0,
    fun h => ⟨hst.trans h, hsw, hdi, hda, hds, Or.inl hop⟩,
    fun _ _ hhlF => Bool.noConfusion (hhl.symm.trans hhlF),
    fun _ _ hhlT => Bool.noConfusion (hhl0.symm.trans hhlT)⟩
private theorem trace_store {ns : Nat} {st st' : MemSymState} {sIdx : Slot} {w : MemWidth}
    {dstIdx : Slot} {dstAddr : MemAddrSpec} {vSlot : Slot} {sub1 : Bool}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hst : stepMemStore st w dstIdx dstAddr vSlot sub1 (some sIdx) = some st') :
    StepTracePost ns st st' := by
  obtain ⟨hst1, hsl, hwr, hhl, hcases⟩ := stepMemStore_props hst
  rcases hcases with ⟨hst0, hsw, _, _, _, op, hop, hmatch⟩ |
    ⟨hstT, _, src, fill, _, _, _, _, _, hsub0, hop0, hsw', hdi', hda', hds', hop', _⟩
  · refine ⟨hsl ▸ hsz.1, hwr ▸ hsz.2, fun u hu => hwr ▸ hu, fun h => hhl.trans h,
      fun hf ht => Bool.noConfusion (hf.symm.trans (hhl.symm.trans ht)),
      fun h => Bool.noConfusion (hst0.symm.trans h),
      fun _ hnl _ u w' src' => hsl ▸ hnl u w' src',
      fun wL srcL hhlT hall => ⟨fun u w' src' hget => hall u w' src' (hsl ▸ hget),
        fun _ _ => by
          cases hv : st.slots.getD vSlot.toNat .unk with
          | init _ => rw [hv] at hmatch; exact Bool.noConfusion (hmatch.1.symm.trans hhlT)
          | const _ => rw [hv] at hmatch; exact Bool.noConfusion (hmatch.1.symm.trans hhlT)
          | loaded w' src' =>
            rw [hv] at hmatch; obtain ⟨rfl, rfl⟩ := hall vSlot.toNat w' src' hv
            rw [hsw, hop, hmatch.2.2, hmatch.2.1]; exact ⟨rfl, rfl⟩
          | _ => rw [hv] at hmatch; exact False.elim hmatch⟩⟩
  · refine ⟨hsl ▸ hsz.1, hwr ▸ hsz.2, fun u hu => hwr ▸ hu, fun h => hhl.trans h,
      fun hf ht => Bool.noConfusion (hf.symm.trans (hhl.symm.trans ht)),
      fun _ => ⟨hst1, hsw', hdi', hda', hds'.trans hsub0.symm, Or.inr ⟨src, fill, hop0, hop'⟩⟩,
      fun _ hnl _ u w' src' => hsl ▸ hnl u w' src',
      fun wL srcL _ hall => ⟨fun u w' src' hget => hall u w' src' (hsl ▸ hget),
        fun hf _ => Bool.noConfusion (hf.symm.trans hstT)⟩⟩
private theorem trace_scale {ns : Nat} {st st' : MemSymState} {d a : Slot} {w? : Option MemWidth}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : (match w? with
      | none => none
      | some w => match st.slots.getD a.toNat .unk with
        | .init idx => st.setSlot d (.byteOff w idx none false false)
        | .sub1Idx idx => st.setSlot d (.byteOff w idx none false true)
        | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32 false)
        | _ => none) = some st') : StepTracePost ns st st' := by
  cases w? with | none => cases h | some _ =>
  cases hv : st.slots.getD a.toNat .unk <;> rw [hv] at h <;>
    first | exact trace_nonLdSet hsz (fun _ _ e => by cases e) h | cases h
private theorem trace_ld_ptr {ns : Nat} {st st' : MemSymState} {sIdx d : Slot} {w : MemWidth}
    {mask : UInt64} {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr, false) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w (f addr))
          else none
        | _ => none else none) = some st') : StepTracePost ns st st' := by
  obtain ⟨hc, h⟩ := mk_ite_some h; exact mk_ba3 hc fun hns hnl _ => by
    cases res? with | none => cases h | some p =>
    rcases p with ⟨_, _, sub1⟩; cases sub1 with | true => cases h | false =>
    exact trace_ldSet hsz (mk_not_true hns) (mk_not_true hnl) (mk_ite_some h).2
private theorem trace_addM {ns : Nat} {st st' : MemSymState} {sIdx d a b : Slot} {mask : UInt64}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSym sIdx st (.addM d a b mask) = some st') : StepTracePost ns st st' := by
  dsimp only [stepMemSym] at hstep
  have hNL : ∀ {v : MemSymVal}, (∀ w src, v ≠ .loaded w src) → st.setSlot d v = some st' →
      StepTracePost ns st st' := fun hnv h => trace_nonLdSet hsz hnv h
  have hII : ∀ {sA sB : Slot} {off32 : Bool},
      (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) off32)
       else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) off32)
       else none) = some st' → StepTracePost ns st st' := fun {sA sB off32} h => by
    by_cases h1 : (sB == sIdx && sA != sIdx) = true
    · rw [ite_eq_left h1] at h; exact hNL (fun _ _ e => by cases e) h
    · rw [ite_eq_right h1] at h; exact hNL (fun _ _ e => by cases e) (mk_ite_some h).2
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [ite_eq_left hm64] at hstep
    cases hva : st.slots.getD a.toNat .unk with
    | init _ =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk <;> rw [hvb] at hstep <;>
        first | exact hNL (fun _ _ e => by cases e) hstep | exact hII hstep | cases hstep
    | byteOff _ _ _ _ _ =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk <;> rw [hvb] at hstep <;>
        first | exact hNL (fun _ _ e => by cases e) hstep | cases hstep
    | _ => rw [hva] at hstep; cases hstep
  · rw [ite_eq_right hm64] at hstep; obtain ⟨_, hstep1⟩ := mk_ite_some hstep
    cases hva : st.slots.getD a.toNat .unk with
    | init _ =>
      rw [hva] at hstep1; cases hvb : st.slots.getD b.toNat .unk <;> rw [hvb] at hstep1 <;>
        first | exact hII hstep1 | cases hstep1
    | _ => rw [hva] at hstep1; cases hstep1
private theorem stepMemSym_trace {sIdx : Slot} {st st' : MemSymState} {ins : Instr} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSym sIdx st ins = some st') : StepTracePost ns st st' := by
  exact stepMemSym._sparseCasesOn_25
    (motive := fun ins => stepMemSym sIdx st ins = some st' → StepTracePost ns st st') ins
    (fun _ _ h => trace_copySet hsz (mk_ite_some h).2)
    (fun _ _ h => trace_copySet hsz (mk_ite_some h).2)
    (fun _ _ h => trace_nonLdSet hsz (fun _ _ e => by cases e) h)
    (fun _ a _ h => by
      dsimp only [stepMemSym] at h; cases hv : st.slots.getD a.toNat .unk with
      | const _ => rw [hv] at h; exact trace_nonLdSet hsz (fun _ _ e => by cases e) h
      | loaded _ _ => rw [hv] at h; exact trace_copySet hsz (hv.symm ▸ (mk_ite_some h).2)
      | _ => rw [hv] at h; cases h)
    (fun _ _ _ _ h => trace_scale hsz (mk_ite_some h).2)
    (fun _ _ _ _ h => trace_scale hsz (mk_ite_some h).2)
    (fun _ _ _ _ h => trace_addM hsz h)
    (fun _ a imm mask h => by
      dsimp only [stepMemSym] at h
      by_cases h1 : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
      · rw [ite_eq_left h1] at h; cases hv : st.slots.getD a.toNat .unk with
        | init _ => rw [hv] at h; exact trace_nonLdSet hsz (fun _ _ e => by cases e) h
        | _ => rw [hv] at h; cases h
      · rw [ite_eq_right h1] at h; obtain ⟨_, h⟩ := mk_ite_some h
        cases hv : st.slots.getD a.toNat .unk with
        | ptrAddr _ _ _ _ => rw [hv] at h; exact trace_nonLdSet hsz (fun _ _ e => by cases e) h
        | _ => rw [hv] at h; cases h)
    (fun _ a _ _ h => by
      dsimp only [stepMemSym] at h; obtain ⟨_, h⟩ := mk_ite_some h
      cases hv : st.slots.getD a.toNat .unk with
      | init _ => rw [hv] at h; exact trace_nonLdSet hsz (fun _ _ e => by cases e) h
      | _ => rw [hv] at h; cases h)
    (fun _ _ _ h => trace_ld_ptr (w := .w1) (f := id) hsz h)
    (fun _ _ _ h => trace_ld_ptr (w := .w4) (f := id) hsz h)
    (fun _ _ _ h => trace_ld_ptr (w := .w8) (f := id) hsz h)
    (fun _ b i disp _ h =>
      trace_ld_ptr (w := .w1) (f := id) (res? := (resolveIndexedAddr? st b i disp).map
        fun p => (p.1, p.2, false)) hsz (by
        dsimp only [stepMemSym] at h; cases hr : resolveIndexedAddr? st b i disp <;>
          simp only [hr] at h ⊢; exact h; exact h))
    (fun _ b i disp _ h =>
      trace_ld_ptr (w := .w4) (f := id) (res? := (resolveIndexedAddr? st b i disp).map
        fun p => (p.1, p.2, false)) hsz (by
        dsimp only [stepMemSym] at h; cases hr : resolveIndexedAddr? st b i disp <;>
          simp only [hr] at h ⊢; exact h; exact h))
    (fun _ _ disp _ h => trace_ld_ptr (w := .w8) (f := fun a => { a with disp := a.disp + disp })
      hsz h)
    (fun _ a h => by
      dsimp only [stepMemSym] at h; cases hr : resolveMemPtr? .w1 (st.slots.getD a.toNat .unk) with
      | none => rw [hr] at h; cases h | some _ => rw [hr] at h; exact trace_store hsz h)
    (fun _ a h => by
      dsimp only [stepMemSym] at h; cases hr : resolveMemPtr? .w4 (st.slots.getD a.toNat .unk) with
      | none => rw [hr] at h; cases h | some _ => rw [hr] at h; exact trace_store hsz h)
    (fun _ a h => by
      dsimp only [stepMemSym] at h; cases hr : resolveMemPtr? .w8 (st.slots.getD a.toNat .unk) with
      | none => rw [hr] at h; cases h | some _ => rw [hr] at h; exact trace_store hsz h)
    (fun _ b i disp h => by
      dsimp only [stepMemSym] at h; cases hr : resolveIndexedAddr? st b i disp with
      | none => rw [hr] at h; cases h | some _ => rw [hr] at h; exact trace_store hsz h)
    (fun _ b i disp h => by
      dsimp only [stepMemSym] at h; cases hr : resolveIndexedAddr? st b i disp with
      | none => rw [hr] at h; cases h | some _ => rw [hr] at h; exact trace_store hsz h)
    (fun _ b disp h => by
      dsimp only [stepMemSym] at h; cases hr : resolveMemPtr? .w8 (st.slots.getD b.toNat .unk) with
      | none => rw [hr] at h; cases h | some _ => rw [hr] at h; exact trace_store hsz h)
    (fun hnb h => by
      unfold stepMemSym stepMemSym.match_25 at h
      rw [stepMemSym._sparseCasesOn_25.else_eq (h := hnb)] at h; cases h)
    hstep
private theorem evalMemBody_succ_elim {fnEntry stopOff f cur : Nat} {slice : Array Instr}
    {sIdx : Slot} {stopAtExact : Bool} {st stEnd : MemSymState} {R : Prop}
    (heval : evalMemBody fnEntry slice sIdx stopOff stopAtExact (f + 1) cur st = some stEnd)
    (kExact : stopAtExact = true → cur = stopOff → st = stEnd → R)
    (kJmp : ∀ tgtPc, slice[cur]? = some (.jmp tgtPc) →
      stopAtExact = false → fnEntry ≤ tgtPc.toNat → tgtPc.toNat - fnEntry = stopOff →
      st = stEnd → R)
    (kStep : ∀ ins st1, slice[cur]? = some ins → stepMemSym sIdx st ins = some st1 →
      evalMemBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st1 = some stEnd → R) : R := by
  unfold evalMemBody at heval
  by_cases hstop : (stopAtExact && cur == stopOff) = true
  · rw [ite_eq_left hstop] at heval
    exact mk_ba2 hstop fun hs hc => kExact hs (beq_iff_eq.mp hc) (Option.some.inj heval)
  rw [ite_eq_right hstop] at heval
  by_cases hgt : (stopAtExact && decide (stopOff < cur)) = true
  · rw [ite_eq_left hgt] at heval; cases heval
  rw [ite_eq_right hgt] at heval
  cases hget : slice[cur]? with | none => rw [hget] at heval; cases heval | some ins =>
  rw [hget] at heval; unfold evalMemBody.match_3 at heval; dsimp only at heval
  exact evalMemBody._sparseCasesOn_3
    (motive := fun ins => slice[cur]? = some ins →
      evalMemBody._sparseCasesOn_3 (motive := fun _ => Option MemSymState) ins
        (fun tgtPc => if (!stopAtExact && decide (fnEntry ≤ tgtPc.toNat) &&
            tgtPc.toNat - fnEntry == stopOff) = true then some st else none)
        (fun _ => match stepMemSym sIdx st ins with
          | none => none
          | some st1 => evalMemBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st1) =
        some stEnd → R) ins
    (fun tgtPc hget' h => let ⟨hj, hEq⟩ := mk_ite_some h
      mk_ba3 hj fun hns hle hsub =>
        kJmp tgtPc hget' (mk_not_true hns) (of_decide_eq_true hle) (beq_iff_eq.mp hsub)
          (Option.some.inj hEq))
    (fun hnb hget' h => by
      rw [evalMemBody._sparseCasesOn_3.else_eq (h := hnb)] at h
      cases hst : stepMemSym sIdx st ins with
      | none => rw [hst] at h; cases h | some st1 => rw [hst] at h; exact kStep ins st1 hget' hst h)
    hget heval
private def EvalTracePost (ns : Nat) (st stEnd : MemSymState) : Prop :=
  stEnd.slots.size = ns ∧ stEnd.written.size = ns ∧
  (∀ v, st.written.getD v false = true → stEnd.written.getD v false = true) ∧
  (st.hasLoad = true → stEnd.hasLoad = true) ∧
  (st.stored = true → stEnd.stored = true ∧ stEnd.storeWidth? = st.storeWidth? ∧
    stEnd.dstIdx? = st.dstIdx? ∧ stEnd.dstAddr? = st.dstAddr? ∧
    stEnd.dstIdxSub1 = st.dstIdxSub1 ∧ MemOpStepRel st.op? stEnd.op?) ∧
  (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL → st.stored = false →
    stEnd.stored = true →
    stEnd.storeWidth? = some wL ∧ MemOpStepRel (some (.memcpy srcL)) stEnd.op?)
public theorem evalMemBody_trace {fnEntry : Nat} {slice : Array Instr} {sIdx : Slot}
    {stopOff : Nat} {stopAtExact : Bool} {fuel cur ns : Nat} {st stEnd : MemSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (heval : evalMemBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    stEnd.slots.size = ns ∧ stEnd.written.size = ns ∧
    (∀ v, st.written.getD v false = true → stEnd.written.getD v false = true) ∧
    (st.hasLoad = true → stEnd.hasLoad = true) ∧
    (st.stored = true → stEnd.stored = true ∧ stEnd.storeWidth? = st.storeWidth? ∧
      stEnd.dstIdx? = st.dstIdx? ∧ stEnd.dstAddr? = st.dstAddr? ∧
      stEnd.dstIdxSub1 = st.dstIdxSub1 ∧ MemOpStepRel st.op? stEnd.op?) ∧
    (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL → st.stored = false →
      stEnd.stored = true →
      stEnd.storeWidth? = some wL ∧ MemOpStepRel (some (.memcpy srcL)) stEnd.op?) := by
  change EvalTracePost ns st stEnd
  induction fuel generalizing cur st with
  | zero => cases heval
  | succ f ih =>
    have hRefl : st = stEnd → EvalTracePost ns st stEnd := fun h => by
      subst h; exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl, Or.inl rfl⟩,
        fun _ _ _ _ hf ht => Bool.noConfusion (hf.symm.trans ht)⟩
    exact evalMemBody_succ_elim heval (fun _ _ => hRefl) (fun _ _ _ _ _ => hRefl)
      fun _ st1 _ hst hnext => by
        obtain ⟨hsz1, hsz2, hwr, hhl, _, hstM, _, hallM⟩ := stepMemSym_trace hsz hst
        obtain ⟨he1, he2, heWr, heHl, heSt, heAll⟩ := ih ⟨hsz1, hsz2⟩ hnext
        refine ⟨he1, he2, fun v hv => heWr v (hwr v hv), fun h => heHl (hhl h), fun h => by
            obtain ⟨hs1, hsw1, hdi1, hda1, hds1, hop1⟩ := hstM h
            obtain ⟨hs2, hsw2, hdi2, hda2, hds2, hop2⟩ := heSt hs1
            exact ⟨hs2, hsw2.trans hsw1, hdi2.trans hdi1, hda2.trans hda1,
              hds2.trans hds1, memOpStepRel_trans hop1 hop2⟩,
          fun wL srcL hhl0 hall0 hst0 hstE => by
            obtain ⟨hall1, hst1⟩ := hallM wL srcL hhl0 hall0
            cases hst1b : st1.stored with
            | false => exact heAll wL srcL (hhl hhl0) hall1 hst1b hstE
            | true =>
              obtain ⟨hsw1, hop1⟩ := hst1 hst0 hst1b; obtain ⟨_, hsw2, _, _, _, hop2⟩ := heSt hst1b
              exact ⟨hsw2.trans hsw1, hop1 ▸ hop2⟩⟩
public theorem usize_ofNat_eq_u64_toUSize {x : UInt64} (h : x.toUSize.toNat = x.toNat) :
    x.toUSize = USize.ofNat x.toNat := by
  apply USize.toNat.inj
  have hlt : x.toNat < 2 ^ System.Platform.numBits := h ▸ x.toUSize.toFin.isLt
  rw [h]; change x.toNat = x.toNat % 2 ^ System.Platform.numBits
  exact (Nat.mod_eq_of_lt hlt).symm
private theorem ofFn_init_getD (ns v : Nat) :
    (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk =
      if v < ns then .init (UInt16.ofNat v) else .unk := by
  by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]
public theorem memOpInvariant_src {op : MemKernelOp} {src : MemAddrSpec}
    {wr : Array Bool} {ns : Nat}
    (h : memOpInvariant op wr ns = true) (hsrc : MemOpHasSrc op src) :
    memAddrInvariant src wr ns = true := by
  cases op with
  | memset _ => cases hsrc
  | memcpy _ => cases hsrc; exact h
  | copyFill _ fill =>
    cases hsrc; cases fill with
    | const _ => exact h
    | slot _ => unfold memOpInvariant at h; exact mk_ba3 h fun h1 _ _ => h1
public theorem memOpInvariant_fillSlot {src : MemAddrSpec} {sV : Slot}
    {wr : Array Bool} {ns : Nat}
    (h : memOpInvariant (.copyFill src (.slot sV)) wr ns = true) :
    sV.toNat < ns ∧ wr.getD sV.toNat false = false := by
  unfold memOpInvariant at h
  exact mk_ba3 h fun _ hlt hnw => ⟨of_decide_eq_true hlt, mk_not_true hnw⟩
public theorem memKernelDesc_eq_of_beq {a b : MemKernelDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) && ((a5 == b5) &&
    ((a6 == b6) && ((a7 == b7) && ((a8 == b8) && ((a9 == b9) && ((a10 == b10) &&
    ((a11 == b11) && ((a12 == b12) && ((a13 == b13) && (a14 == b14)))))))))))))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [memWidth_eq_of_beq h1, memKernelOp_eq_of_beq h2, memAddrSpec_eq_of_beq h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, memLim_eq_of_beq h6, beq_iff_eq.mp h7, beq_iff_eq.mp h8, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12, beq_iff_eq.mp h13, beq_iff_eq.mp h14]
public structure ValidMemDesc (ns : Nat) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSymState) (desc : MemKernelDesc) : Prop where
  nsPos : 0 < ns
  nsLe : ns ≤ 65536
  stored : st.stored = true
  swEq : st.storeWidth? = some desc.width
  diEq : st.dstIdx? = some (desc.sDstIdx?.getD sIdx)
  daEq : st.dstAddr? = some desc.dst
  sub1Eq : st.dstIdxSub1 = desc.dstIdxSub1
  opEq : st.op? = some desc.op
  sIdxEq : desc.sIdx = sIdx
  limEq : desc.lim = lim
  inclEq : desc.inclusive = inclusive
  rotEq : desc.isRotated = isRotated
  hdrEq : desc.headerOff = hdr
  bodyEq : desc.bodyOff = bodyOff
  exitEq : desc.exitOff = exitOff
  sIdxLt : sIdx.toNat < ns
  sIdxNext : st.slots.getD sIdx.toNat .unk = .nextIdx sIdx desc.idx32
  dstIdxProp : desc.sDstIdx? = none ∨ ∃ sO, desc.sDstIdx? = some sO ∧ sO ≠ sIdx ∧
    sO.toNat < ns ∧ st.slots.getD sO.toNat .unk = .nextIdx sO desc.idx32
  hCmpOk : ∀ hc, hCmp? = some hc → hc.toNat < ns ∧ hc ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → hc ≠ sO) ∧ (∀ sL, lim = .slot sL → hc ≠ sL)
  fixUnrot : isRotated = false → desc.constFixup? = none
  fixOk : ∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC.toNat < ns ∧ sC ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO) ∧ st.written.getD sC.toNat false = true ∧
    st.slots.getD sC.toNat .unk = .const cVal ∧ (liveIn.getD hdr #[]).getD sC.toNat false = false
  hdrLiveSz : (liveIn.getD hdr #[]).size = ns
  exitLiveSz : (liveIn.getD exitOff #[]).size = ns
  wrSz : st.written.size = ns
  slSz : st.slots.size = ns
  limInv : memLimInvariant lim st.written ns = true
  dstInv : memAddrInvariant desc.dst st.written ns = true
  opInv : memOpInvariant desc.op st.written ns = true
  wrLiveOk : ∀ v, v < ns → st.written.getD v false = false ∨ v = sIdx.toNat ∨
    (∃ sO, desc.sDstIdx? = some sO ∧ v = sO.toNat) ∨
    (∃ sC cVal, desc.constFixup? = some (sC, cVal) ∧ v = sC.toNat) ∨
    ((liveIn.getD hdr #[]).getD v false = false ∧ (liveIn.getD exitOff #[]).getD v false = false)
public theorem ValidMemDesc.lim_lt {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sL, lim = .slot sL → sL.toNat < ns := fun sL hL => by
  have h := hv.limInv; rw [hL] at h
  unfold memLimInvariant at h; exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
public theorem ValidMemDesc.dstIdx_ne {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx := fun sO hO => by
  rcases hv.dstIdxProp with hN | ⟨_, hS, hne, _, _⟩
  · rw [hN] at hO; cases hO
  · rw [hS] at hO; cases Option.some.inj hO; exact hv.sIdxEq.symm ▸ hne
private theorem memOp_src_off32_false {op : MemKernelOp} {src : MemAddrSpec} {wr : Array Bool}
    {ns : Nat} (hop : op = .memcpy src) (hinv : memOpInvariant op wr ns = true)
    (ho : src.sOff? = none) : src.off32 = false := by
  rw [hop] at hinv; unfold memOpInvariant memAddrInvariant at hinv; dsimp only at hinv
  rw [ho] at hinv; exact mk_not_true ((Bool.and_eq_true _ _).mp hinv).2
public theorem ValidMemDesc.not_isIndScatter4 {ns hdr bo eo} {liveIn}
    {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    desc.isIndScatter4 = false := by
  unfold MemKernelDesc.isIndScatter4; cases hw : desc.width <;> cases hop : desc.op <;> try rfl
  rename_i src; dsimp only; cases ho : src.sOff? with
  | some _ => rfl | none => rw [memOp_src_off32_false hop hv.opInv ho]; rfl
public theorem ValidMemDesc.not_isCondCopy1Stride2 {ns hdr bo eo} {liveIn}
    {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    desc.isCondCopy1Stride2 = false := by
  unfold MemKernelDesc.isCondCopy1Stride2; cases hw : desc.width <;> cases hop : desc.op <;> try rfl
  rename_i src; dsimp only; cases ho : src.sOff? with
  | some _ => rfl | none => rw [memOp_src_off32_false hop hv.opInv ho]; rfl
private theorem beq_nextIdx_eq {v : MemSymVal} {s : Slot} {b : Bool}
    (h : (v == .nextIdx s b) = true) : v = .nextIdx s b := by
  cases v with
  | nextIdx s' b' =>
    change (s' == s && b' == b) = true at h
    exact mk_ba2 h fun h1 h2 => by rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
  | _ => cases h
private theorem beq_const_eq {v : MemSymVal} {c : UInt64} (h : (v == .const c) = true) :
    v = .const c := by
  cases v with | const c' => change (c' == c) = true at h; rw [beq_iff_eq.mp h] | _ => cases h
private theorem memAllBelow_mp {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; cases hi
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi; by_cases he : i = k
    · subst he; exact h.2
    · exact ih h.1 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) he)
private theorem mk_val5_some {x : Option (Option Slot)} {f : Option Slot → Option MemKernelDesc}
    {d : MemKernelDesc}
    (h : validateMemState.match_5 (fun _ => Option MemKernelDesc) x (fun _ => none) f = some d) :
    ∃ a, x = some a ∧ f a = some d := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩
private theorem validateMemState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : MemSymState} {desc : MemKernelDesc}
    (hv : validateMemState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? st =
      some desc) :
    ValidMemDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st desc := by
  unfold validateMemState at hv; dsimp only at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat || !st.stored) = true
  · rw [ite_eq_left hpre] at hv; cases hv
  rw [ite_eq_right hpre] at hv
  have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat || !st.stored) = false :=
    Bool.eq_false_iff.mpr hpre
  obtain ⟨hpre12, hstNotF⟩ := Bool.or_eq_false_iff.mp hpreF
  obtain ⟨hns0F, hnsLeF⟩ := Bool.or_eq_false_iff.mp hpre12
  have hstT : st.stored = true := by cases h : st.stored; rw [h] at hstNotF; cases hstNotF; rfl
  cases hsw : st.storeWidth? with | none => simp [hsw] at hv | some w =>
  cases hdi : st.dstIdx? with | none => simp [hsw, hdi] at hv | some dstIdx =>
  cases hda : st.dstAddr? with | none => simp [hsw, hdi, hda] at hv | some dstAddr =>
  cases hop : st.op? with | none => simp [hsw, hdi, hda, hop] at hv | some op =>
  simp only [hsw, hdi, hda, hop] at hv
  cases hnx : st.slots.getD sIdx.toNat .unk with
  | nextIdx si b32 =>
    simp only [hnx] at hv
    by_cases hsi : (si == sIdx) = true; rotate_left; simp [hsi] at hv
    simp only [hsi, ↓reduceIte] at hv; cases beq_iff_eq.mp hsi
    obtain ⟨sDstIdx?, hsd, hv1⟩ := mk_val5_some hv
    have hdstProp : sDstIdx?.getD sIdx = dstIdx ∧ (sDstIdx? = none ∨ ∃ sO, sDstIdx? = some sO ∧
        sO ≠ sIdx ∧ sO.toNat < fn.numSlots.toNat ∧ st.slots.getD sO.toNat .unk = .nextIdx sO b32)
        := by
      by_cases heqI : (dstIdx == sIdx) = true
      · rw [ite_eq_left heqI] at hsd; cases Option.some.inj hsd
        exact ⟨(beq_iff_eq.mp heqI).symm, Or.inl rfl⟩
      rw [ite_eq_right heqI] at hsd
      cases op with | memset _ => cases hsd | memcpy _ | copyFill _ _ =>
      obtain ⟨hcO, hsd1⟩ := mk_ite_some hsd; cases Option.some.inj hsd1
      exact mk_ba2 hcO fun hnxO hltO =>
        ⟨rfl, Or.inr ⟨dstIdx, rfl, fun h => heqI (beq_iff_eq.mpr h), of_decide_eq_true hltO,
          beq_nextIdx_eq hnxO⟩⟩
    obtain ⟨hcond, hEq⟩ := mk_ite_some hv1; cases Option.some.inj hEq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILt, hCmpB⟩, hFixB⟩, hHL⟩, hEL⟩, hWr⟩, hSl⟩,
      hLimI⟩, hDstI⟩, hOpI⟩, hAll⟩
    refine ⟨Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp hns0F),
      Nat.le_of_not_lt (of_decide_eq_false hnsLeF), hstT, hsw,
      by dsimp only; rw [hdstProp.1]; exact hdi, hda, rfl, hop, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hILt, hnx, hdstProp.2, ?_, fun hf => by simp [hf], ?_, hHL, hEL, hWr, hSl,
      hLimI, hDstI, hOpI, ?_⟩
    · intro hc hEq; subst hEq
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hCmpB
      exact ⟨hCmpB.1.1.2, hCmpB.1.1.1,
        fun sO hO => by dsimp only at hO; rw [hO] at hCmpB; exact bne_iff_ne.mp hCmpB.1.2,
        fun sL hL => by rw [hL] at hCmpB; exact bne_iff_ne.mp hCmpB.2⟩
    · intro sC cVal hEq; dsimp only at hEq; rw [hEq] at hFixB
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hFixB
      exact ⟨hFixB.1.1.1.1.1, hFixB.1.1.1.1.2,
        fun sO hO => by dsimp only at hO; rw [hO] at hFixB; exact bne_iff_ne.mp hFixB.1.1.1.2,
        hFixB.1.1.2, beq_const_eq hFixB.1.2, hFixB.2⟩
    · intro v hvL; have hP := memAllBelow_mp hAll v hvL
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
      rcases hP with (((h1 | h2) | h3) | h4) | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left; cases hsd2 : sDstIdx? with
        | none => simp [hsd2] at h3
        | some sO => rw [hsd2] at h3; exact ⟨sO, rfl, beq_iff_eq.mp h3⟩
      · right; right; right; left
        cases hcf : (if isRotated = true then findConstFixup fn.numSlots.toNat st
            (liveIn.getD hdr #[]) (liveIn.getD exitOff #[]) sIdx sDstIdx? else none) with
        | none => rw [hcf] at h4; cases h4
        | some p => rw [hcf] at h4; exact ⟨p.1, p.2, rfl, beq_iff_eq.mp h4⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | _ => simp [hnx] at hv

/-! ## 1. Straight-Line Symbolic Body Soundness -/
@[expose] public def evalAddrSlotD (w : MemWidth) (addr : MemAddrSpec) (hi0 : ByteArray)
    (idxVal : UInt64) : UInt64 :=
  evalMemAddr w addr (getSlotD hi0 addr.sBase)
    (match addr.sOff? with | none => 0 | some sO => getSlotD hi0 sO) idxVal
@[expose] public def evalValSrcD (v : MemValSrc) (hi : ByteArray) : UInt64 :=
  match v with | .const c => c | .slot sV => getSlotD hi sV
@[expose] public def MemStoredEffect (w : MemWidth) (op : MemKernelOp) (sIdx : Slot)
    (dstA : USize) (hi0 mem0 mem : ByteArray) (hmem0 : mem0.size < USize.size)
    (hfitD : dstA.toNat + w.bytes ≤ mem0.size) : Prop :=
  match op with
  | .memset valSrc =>
    mem = storeWidthBA w mem0 dstA (evalValSrcD valSrc hi0) hfitD hmem0
  | .memcpy src =>
    let srcA := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ hfitS : srcA.toNat + w.bytes ≤ mem0.size,
      mem = storeWidthBA w mem0 dstA (loadWidthBA w mem0 srcA hfitS hmem0) hfitD hmem0
  | .copyFill src valSrc =>
    let srcA := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ hfitS : srcA.toNat + w.bytes ≤ mem0.size,
      let mem1 := storeWidthBA w mem0 dstA (loadWidthBA w mem0 srcA hfitS hmem0) hfitD hmem0
      mem = storeWidthBA w mem1 srcA (evalValSrcD valSrc hi0)
        (by dsimp only [mem1]; rw [storeWidthBA_size]; exact hfitS)
        (by dsimp only [mem1]; rw [storeWidthBA_size]; exact hmem0)
@[expose] public def MemSymValSem (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) : MemSymVal → UInt64 → Prop
  | .unk, _ => True
  | .init s, v => s.toNat < ns ∧ v = getSlotD hi0 s
  | .const c, v => v = c
  | .sub1Idx idx, v => idx.toNat < ns ∧ v = getSlotD hi0 idx - 1
  | .offIdx idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx
      | some sO => sO.toNat < ns ∧
        v = if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
            else getSlotD hi0 sO + getSlotD hi0 idx
  | .byteOff w idx sOff? off32 sub1, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = (memSub1 sub1 (getSlotD hi0 idx)) <<< w.shift.toUInt64
      | some sO => sO.toNat < ns ∧
        v = (if off32 then (getSlotD hi0 sO + memSub1 sub1 (getSlotD hi0 idx)) &&& 0xffffffff
             else getSlotD hi0 sO + memSub1 sub1 (getSlotD hi0 idx)) <<< w.shift.toUInt64
  | .ptrAddr w idx addr sub1, v =>
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx))
  | .loaded w src, v =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ h : a.toNat + w.bytes ≤ mem0.size, v = loadWidthBA w mem0 a h hmem0
  | .nextIdx idx idx32, v => idx.toNat < ns ∧ v = stepMemIdx idx32 (getSlotD hi0 idx)
public structure MemSymInv (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) (st : MemSymState) (hi mem : ByteArray) : Prop where
  slotsSz : st.slots.size = ns
  wrSz : st.written.size = ns
  hiSz : hi.size = hi0.size
  memSz : mem.size = mem0.size
  noLd : st.hasLoad = false → NoLoaded st
  unwr : ∀ s : Slot, s.toNat < ns → st.written.getD s.toNat false = false →
    getSlotD hi s = getSlotD hi0 s
  sem : ∀ s : Slot, s.toNat < ns →
    MemSymValSem ns sIdx hi0 mem0 hmem0 (st.slots.getD s.toNat .unk) (getSlotD hi s)
  memInv :
    (st.stored = false → mem = mem0) ∧
    (st.stored = true → ∃ w dstIdx dstAddr op,
      st.storeWidth? = some w ∧ st.dstIdx? = some dstIdx ∧
      st.dstAddr? = some dstAddr ∧ st.op? = some op ∧
      let a := (evalAddrSlotD w dstAddr hi0 (memSub1 st.dstIdxSub1 (getSlotD hi0 dstIdx))).toUSize
      ∃ hfit : a.toNat + w.bytes ≤ mem0.size,
        MemStoredEffect w op sIdx a hi0 mem0 mem hmem0 hfit)
public theorem initMemSymState_inv {ns : Nat} {sIdx : Slot} {hCmp? : Option Slot}
    {hi0 hi mem0 : ByteArray} (hnsLe : ns ≤ 65536) (hhiSz : hi.size = hi0.size)
    (hmem0 : mem0.size < USize.size)
    (hagree : ∀ s : Slot, s.toNat < ns → hCmp? ≠ some s → getSlotD hi s = getSlotD hi0 s) :
    MemSymInv ns sIdx hi0 mem0 hmem0 (initMemSymState ns hCmp?) hi mem0 := by
  have hbase : ∀ (s : Slot), s.toNat < ns → UInt16.ofNat s.toNat = s := fun s hs =>
    UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs hnsLe)])
  have hofSz : (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).size = ns :=
    Array.size_ofFn
  have hrepSz : (Array.replicate ns false).size = ns := Array.size_replicate
  have hnoLd0 : ∀ v w src,
      (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk ≠
        .loaded w src := fun v _ _ hg => by
    rw [ofFn_init_getD] at hg
    by_cases hv : v < ns; rw [ite_eq_left hv] at hg; cases hg; rw [ite_eq_right hv] at hg; cases hg
  have hplain : (∀ s : Slot, s.toNat < ns → getSlotD hi s = getSlotD hi0 s) →
      MemSymInv ns sIdx hi0 mem0 hmem0 (initMemSymState ns none) hi mem0 := fun hag =>
    ⟨hofSz, hrepSz, hhiSz, rfl, fun _ => hnoLd0, fun s hs _ => hag s hs, fun s hs => by
      unfold initMemSymState; dsimp only; rw [ofFn_init_getD]
      simp only [hs, ↓reduceIte, hbase s hs]; exact ⟨hs, hag s hs⟩,
      ⟨fun _ => rfl, fun h => by cases h⟩⟩
  cases hCmp? with
  | none => exact hplain fun s hs => hagree s hs (by simp)
  | some hcp =>
    unfold initMemSymState; by_cases hlt : hcp.toNat < ns
    · simp only [hlt, ↓reduceIte]
      have hltOf : hcp.toNat < (Array.ofFn (n := ns) fun s =>
          MemSymVal.init (UInt16.ofNat s.val)).size := hofSz.symm ▸ hlt
      have hltRep : hcp.toNat < (Array.replicate ns false).size := hrepSz.symm ▸ hlt
      refine ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_set, hofSz, hlt],
        by simp [Array.set!, Array.setIfInBounds, Array.size_set, hrepSz, hlt], hhiSz, rfl,
        fun _ v w src hg => ?_, fun s hs hunwr => ?_, fun s hs => ?_,
        ⟨fun _ => rfl, fun h => by cases h⟩⟩
      · rw [array_getD_setBang _ _ _ _ _ hltOf] at hg
        by_cases he : v = hcp.toNat; rw [ite_eq_left he] at hg; cases hg
        rw [ite_eq_right he] at hg; exact hnoLd0 v w src hg
      · rw [array_getD_setBang _ _ _ _ _ hltRep] at hunwr
        have hne : s ≠ hcp := fun h => by subst h; simp at hunwr
        exact hagree s hs (fun h => hne (Option.some.inj h).symm)
      · rw [array_getD_setBang _ _ _ _ _ hltOf]
        by_cases heq : s.toNat = hcp.toNat; rw [ite_eq_left heq]; trivial
        rw [ite_eq_right heq, ofFn_init_getD, ite_eq_left hs, hbase s hs]
        exact ⟨hs, hagree s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)⟩
    · simp only [hlt, ↓reduceIte]
      exact hplain fun s hs => hagree s hs (fun h => hlt (by cases h; exact hs))
private theorem resolveMemPtr?_sem {ns : Nat} {sIdx : Slot} {hi0 mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {w : MemWidth} {sv : MemSymVal} {v : UInt64}
    {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool}
    (hres : resolveMemPtr? w sv = some (idx, addr, sub1))
    (hsem : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
    v = evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx)) := by
  unfold resolveMemPtr? at hres
  cases sv with
  | ptrAddr w' _ _ _ =>
    dsimp only at hres; obtain ⟨hw, hEq⟩ := mk_ite_some hres
    cases Option.some.inj hEq; cases memWidth_eq_of_beq hw; exact hsem
  | offIdx _ sOff? off32 =>
    cases sOff? with | none => cases hres | some _ =>
    cases off32 with | true => cases hres | false =>
    cases w with | w4 | w8 => cases hres | w1 =>
    cases Option.some.inj hres; rcases hsem with ⟨hidx, hb, hv⟩
    refine ⟨hidx, hb, (fun _ h => by cases h), ?_⟩
    unfold evalAddrSlotD evalMemAddr; dsimp only [memSub1]
    rw [hv, show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0]
    exact UInt64.toNat.inj (by simp [UInt64.toNat_add])
  | _ => cases hres
private theorem resolveIndexedAddr?_sem {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray}
    {hmem0 : mem0.size < USize.size} {st : MemSymState} {b i : Slot} {disp : UInt64}
    {idx : Slot} {addr : MemAddrSpec}
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : resolveIndexedAddr? st b i disp = some (idx, addr)) :
    b.toNat < ns ∧ i.toNat < ns ∧ idx.toNat < ns ∧ addr.sBase.toNat < ns ∧
    (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
    getSlotD hi b + getSlotD hi i + disp = evalAddrSlotD .w1 addr hi0 (getSlotD hi0 idx) ∧
    getSlotD hi b + (getSlotD hi i <<< 2) + disp =
      evalAddrSlotD .w4 addr hi0 (getSlotD hi0 idx) := by
  unfold resolveIndexedAddr? at hres
  cases hb : st.slots.getD b.toNat .unk <;> simp only [hb] at hres
  case init base =>
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hb]; intro h; cases h)
    have hsemB := hinv.sem b hbLt; rw [hb] at hsemB
    cases hi' : st.slots.getD i.toNat .unk <;> simp only [hi'] at hres
    case init idx' =>
      cases Option.some.inj hres
      have hiLt : i.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h), ?_, ?_⟩ <;>
        (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2]
         first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
    case offIdx idx' sOff? off32 =>
      cases Option.some.inj hres
      have hiLt : i.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      cases sOff? with
      | none =>
        refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h), ?_, ?_⟩ <;>
          (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2]
           first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
      | some sO =>
        refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h; exact hsemI.2.1), ?_, ?_⟩ <;>
          (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2.2]
           first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
    all_goals cases hres
  all_goals cases hres
section SymExec
variable {P : Prog} {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray}
  {st st' : MemSymState} {pc : USize}
private def MemStepOut (P : Prog) (ns : Nat) (sIdx : Slot) (hi0 hi mem0 mem : ByteArray)
    (hmem0 : mem0.size < USize.size) (st' : MemSymState) (pc : USize) : Prop :=
  ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'
private theorem memSymInv_setSlot {hmem0 : mem0.size < USize.size} {d : Slot} {sv : MemSymVal}
    {v : UInt64} (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem) (hset : st.setSlot d sv = some st')
    (hnl : st'.hasLoad = false → ∀ w src, sv ≠ .loaded w src)
    (hsemV : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    let hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns)
      (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
    MemSymInv ns sIdx hi0 mem0 hmem0 st' (Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0)) mem := by
  obtain ⟨hdLt, hs1, hs2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ :=
    setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
  refine ⟨hs1, hs2, (Frame.set_size ..).trans hinv.hiSz, hinv.memSz,
    fun hhlF u w src hget => ?_, fun s hs hunwr => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
      fun ht => by rw [hsw, hdi, hda, hds, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩⟩
  · rw [hgS] at hget
    by_cases he : u = d.toNat
    · rw [ite_eq_left he] at hget; exact hnl hhlF w src hget
    · rw [ite_eq_right he] at hget; exact hinv.noLd (hhl.symm.trans hhlF) u w src hget
  · rw [hgW] at hunwr; have hne : s ≠ d := fun heq => by subst heq; simp at hunwr
    rw [ite_eq_right (fun h => hne (UInt16.toNat.inj h))] at hunwr
    rw [getSlotD_set hd hhi, ite_eq_right hne]; exact hinv.unwr s hs hunwr
  · rw [hgS, getSlotD_set hd hhi]; by_cases heq : s = d
    · subst heq; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hsemV
    · rw [ite_eq_right (fun h => heq (UInt16.toNat.inj h)), ite_eq_right heq]; exact hinv.sem s hs
private theorem memSymInv_reg_step {d : Slot} {sv : MemSymVal} {v : UInt64} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hset : st.setSlot d sv = some st')
    (hnl : st'.hasLoad = false → ∀ w src, sv ≠ .loaded w src)
    (hsemV : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (haux : ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      vmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1) (Frame.set hi d v hd hhi) mem ⟨[], [], 0, 0⟩) :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hd := slotOk_of_lt (hinv.hiSz.symm ▸ hns) (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
  exact ⟨Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0), mem,
    .one hpc (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcode hcr hins
      (haux hd (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)),
    memSymInv_setSlot hns hhi0 hinv hset hnl hsemV⟩
private theorem exec_scale_step {d a : Slot} {w : MemWidth} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hmk : ∀ (hd : Frame.SlotOk hi d) (_ : Frame.SlotOk hi a) (hmem : mem.size < USize.size)
        (hhi : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a <<< w.shift.toUInt64) hd hhi)
            mem ⟨[], [], 0, 0⟩)
    (hinner : (match st.slots.getD a.toNat .unk with
      | .init idx => st.setSlot d (.byteOff w idx none false false)
      | .sub1Idx idx => st.setSlot d (.byteOff w idx none false true)
      | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32 false)
      | _ => none) = some st') :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have go : ∀ {sv}, st.slots.getD a.toNat .unk ≠ .unk → st.setSlot d sv = some st' →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv (getSlotD hi a <<< w.shift.toUInt64) →
      (st'.hasLoad = false → ∀ w' src', sv ≠ .loaded w' src') →
      MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun hne hset hsem hnl => by
    obtain ⟨hins, haux⟩ := hmk (slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1)
      (slotOk_of_lt hnsHi (hinv.slotsSz ▸ getD_ne_unk_lt hne))
      (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode hcr hinv hset hnl hsem hins
      (fun _ _ _ => haux)
  have hA_of : ∀ (sv : MemSymVal), sv ≠ .unk → st.slots.getD a.toNat .unk = sv →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv (getSlotD hi a) := fun _ hne hv => by
    have h := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (hv.symm ▸ hne)); rwa [hv] at h
  cases hv : st.slots.getD a.toNat .unk with
  | init _ =>
    rw [hv] at hinner; have hA := hA_of _ (by intro h; cases h) hv
    exact go (hv.symm ▸ by intro h; cases h) hinner ⟨hA.1, by rw [hA.2]; rfl⟩
      (fun _ _ _ h => by cases h)
  | sub1Idx _ =>
    rw [hv] at hinner; have hA := hA_of _ (by intro h; cases h) hv
    exact go (hv.symm ▸ by intro h; cases h) hinner ⟨hA.1, by rw [hA.2]; rfl⟩
      (fun _ _ _ h => by cases h)
  | offIdx _ sOff? _ =>
    rw [hv] at hinner; have hA := hA_of _ (by intro h; cases h) hv
    exact go (hv.symm ▸ by intro h; cases h) hinner
      (by
        cases sOff? with
        | none => exact ⟨hA.1, by rw [hA.2]; rfl⟩
        | some _ => exact ⟨hA.1, hA.2.1, by rw [hA.2.2]; rfl⟩) (fun _ _ _ h => by cases h)
  | _ => rw [hv] at hinner; cases hinner
private theorem exec_addM_step {d a b : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.addM d a b mask) = some st') :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have goAdd : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      (st'.hasLoad = false → ∀ w' src', sv ≠ .loaded w' src') →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + getSlotD hi b) &&& mask) →
      MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun haLt hbLt hset hnl hsem =>
      memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hset hnl hsem
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1,
         slotOk_of_lt hnsHi haLt, slotOk_of_lt hnsHi hbLt⟩
        (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi',
            ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi'])
  have haddBO : ∀ (s1 s2 base : Slot) (w : MemWidth) (idx : Slot) (sOff? : Option Slot)
      (off32 sub1 : Bool), mask = 0xffffffffffffffff → st.slots.getD s1.toNat .unk = .init base →
      st.slots.getD s2.toNat .unk = .byteOff w idx sOff? off32 sub1 →
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) →
      st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 }
          sub1) = some st' → MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun s1 s2 base w idx sOff? off32 sub1 hmEq h1 h2 hor hset => by
      have h1L : s1.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [h1]; intro h; cases h)
      have h2L : s2.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [h2]; intro h; cases h)
      have hS1 := hinv.sem s1 h1L; rw [h1] at hS1; have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
      have hab : a.toNat < ns ∧ b.toNat < ns ∧
          getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi s2 := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1L, h2L, rfl⟩
        · exact ⟨h2L, h1L, UInt64.add_comm ..⟩
      refine goAdd hab.1 hab.2.1 hset (fun _ _ _ h => by cases h) ?_
      rw [hmEq, u64_and_all1]; cases sOff? with
      | none => exact ⟨hS2.1, hS1.1, (fun _ h => by cases h), by
          unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2]; simp⟩
      | some _ => exact ⟨hS2.1, hS1.1, (fun _ h => by cases h; exact hS2.2.1), by
          unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2.2]; simp⟩
  have haddII : ∀ (sA sB : Slot) (off32 : Bool),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) →
      st.slots.getD a.toNat .unk = .init sA → st.slots.getD b.toNat .unk = .init sB →
      (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) off32)
       else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) off32)
       else none) = some st' → MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun sA sB off32 hmEq hva hvb hst => by
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hbLt : b.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hvb]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
      by_cases hc1 : (sB == sIdx && sA != sIdx) = true
      · rw [ite_eq_left hc1] at hst; cases beq_iff_eq.mp ((Bool.and_eq_true ..).mp hc1).1
        exact goAdd haLt hbLt hst (fun _ _ _ h => by cases h)
          ⟨hB.1, hA.1, by rw [hA.2, hB.2, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
      · rw [ite_eq_right hc1] at hst; obtain ⟨hc2, hst1⟩ := mk_ite_some hst
        cases beq_iff_eq.mp ((Bool.and_eq_true ..).mp hc2).1
        exact goAdd haLt hbLt hst1 (fun _ _ _ h => by cases h)
          ⟨hA.1, hB.1, by
            rw [hA.2, hB.2, UInt64.add_comm, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [ite_eq_left hm64] at hstep; have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk with
    | init sA =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk with
      | byteOff w idx sOff? off32 sub1 =>
        rw [hvb] at hstep
        exact haddBO a b sA w idx sOff? off32 sub1 hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
      | init sB => rw [hvb] at hstep; exact haddII sA sB false hmEq hva hvb hstep
      | _ => rw [hvb] at hstep; cases hstep
    | byteOff w idx sOff? off32 sub1 =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk with
      | init base =>
        rw [hvb] at hstep
        exact haddBO b a base w idx sOff? off32 sub1 hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
      | _ => rw [hvb] at hstep; cases hstep
    | _ => rw [hva] at hstep; cases hstep
  · rw [ite_eq_right hm64] at hstep; obtain ⟨hm32, hstep⟩ := mk_ite_some hstep
    cases hva : st.slots.getD a.toNat .unk with
    | init sA =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk with
      | init sB => rw [hvb] at hstep; exact haddII sA sB true (beq_iff_eq.mp hm32) hva hvb hstep
      | _ => rw [hvb] at hstep; cases hstep
    | _ => rw [hva] at hstep; cases hstep
private theorem exec_addI_step {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.addI d a imm mask) = some st') :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · rw [ite_eq_left hinc] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinc; obtain ⟨rfl, hm⟩ := hinc
    cases hva : st.slots.getD a.toNat .unk with
    | init idx =>
      rw [hva] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      have hstepEq : (getSlotD hi0 idx + 1) &&& mask =
          stepMemIdx (mask == 0xffffffff) (getSlotD hi0 idx) := by
        rcases hm with rfl | rfl; · unfold stepMemIdx; rw [u64_and_all1]; rfl
        rfl
      refine memSymInv_reg_step (v := (getSlotD hi0 idx + 1) &&& mask) hns hhi0 hmem0 hpc hcode rfl
        hinv hstep (fun _ _ _ h => by cases h) ⟨hA.1, hstepEq⟩
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
         slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2])
    | _ => rw [hva] at hstep; cases hstep
  · rw [ite_eq_right hinc] at hstep; obtain ⟨hm64, hstep⟩ := mk_ite_some hstep
    have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk with
    | ptrAddr w idx addr sub1 =>
      rw [hva] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      refine memSymInv_reg_step (v := getSlotD hi a + imm) hns hhi0 hmem0 hpc hcode rfl hinv hstep
        (fun _ _ _ h => by cases h)
        ⟨hA.1, hA.2.1, hA.2.2.1, by
          rw [hA.2.2.2]; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
         slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
    | _ => rw [hva] at hstep; cases hstep
private theorem exec_subI_step {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .subI d a imm mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.subI d a imm mask) = some st') :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold stepMemSym at hstep; dsimp only at hstep
  obtain ⟨hc, hstep1⟩ := mk_ite_some hstep; exact mk_ba2 hc fun hi1 hm64 => by
    cases beq_iff_eq.mp hi1; cases beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk with
    | init idx =>
      rw [hva] at hstep1; dsimp only at hstep1
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      exact memSymInv_reg_step (v := getSlotD hi0 idx - 1) hns hhi0 hmem0 hpc hcode rfl hinv hstep1
        (fun _ _ _ h => by cases h) ⟨hA.1, rfl⟩
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep1).1,
         slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, u64_and_all1])
    | _ => rw [hva] at hstep1; cases hstep1
private theorem exec_ld_step {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr, false) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w (f addr))
          else none
        | _ => none else none) = some st')
    (hldFit : ∀ wL srcL, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' wL srcL →
      (evalAddrSlotD wL srcL hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wL.bytes ≤ mem0.size)
    (hvm : ∀ addr, st.stored = false → res? = some (sIdx, addr, false) →
      ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  obtain ⟨hc, hres⟩ := mk_ite_some hres; exact mk_ba3 hc fun hstB hhlB hmaskB => by
    have hst0 := mk_not_true hstB; have hhl0 := mk_not_true hhlB; have hmask := beq_iff_eq.mp hmaskB
    cases hr : res? with | none => rw [hr] at hres; cases hres | some p =>
    rcases p with ⟨idx, addr, sub1⟩; rw [hr] at hres
    cases sub1 with | true => cases hres | false =>
    dsimp only at hres; obtain ⟨hiq, hres1⟩ := mk_ite_some hres; cases beq_iff_eq.mp hiq
    obtain ⟨hdLt, _, _, hhl1, _, _, _, _, _, _, hgS, _⟩ :=
      setSlot_props (st := { st with hasLoad := true }) ⟨hinv.slotsSz, hinv.wrSz⟩ hres1
    have hfit0 := hldFit w (f addr) hhl0 hhl1 (fun u w' src' hg => by
      rw [hgS] at hg; by_cases he : u = d.toNat
      · rw [ite_eq_left he] at hg; cases hg; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right he] at hg; exact absurd hg (hinv.noLd hhl0 u w' src'))
    have hmEq := hinv.memInv.1 hst0; have hhi := hinv.hiSz.symm ▸ hhi0
    have hmem := hinv.memSz.symm ▸ hmem0; have hd := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
    obtain ⟨hins, hstep⟩ := hvm addr hst0 hr hd hmem hhi (hmEq ▸ hfit0)
    have hinv1 : MemSymInv ns sIdx hi0 mem0 hmem0 { st with hasLoad := true } hi mem :=
      ⟨hinv.slotsSz, hinv.wrSz, hinv.hiSz, hinv.memSz, (fun hf => by cases hf),
       hinv.unwr, hinv.sem, hinv.memInv⟩
    have hval : loadWidthBA w mem _ (hmEq ▸ hfit0) hmem &&& mask =
        loadWidthBA w mem0 _ hfit0 hmem0 := by rw [hmask, loadWidthBA_mask]; subst hmEq; rfl
    exact ⟨Frame.set hi d _ hd hhi, mem, .one hpc hmem hhi hcode hcr hins hstep,
      memSymInv_setSlot hns hhi0 hinv1 hres1 (fun hf => Bool.noConfusion (hhl1.symm.trans hf))
        ⟨hfit0, hval⟩⟩
private theorem exec_ld_idx_step {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec)} (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hmem0 : mem0.size < USize.size) (hpc : pc.toNat < P.code.size)
    (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr)
          else none
        | none => none else none) = some st')
    (hldFit : ∀ wL srcL, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' wL srcL →
      (evalAddrSlotD wL srcL hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wL.bytes ≤ mem0.size)
    (hvm : ∀ addr, st.stored = false → res? = some (sIdx, addr) →
      ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w addr hi0 (getSlotD hi0 sIdx)).toUSize.toNat + w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w addr hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩) : MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
  exec_ld_step (res? := res?.map fun p => (p.1, p.2, false)) (f := id)
    hns hhi0 hmem0 hpc hcode hcr hinv (by cases res? <;> exact hres) hldFit
    fun _ hst0 hr => by
      cases h : res? with | none => simp [h] at hr | some p =>
      simp [h] at hr; rcases p with ⟨_, a⟩; obtain ⟨rfl, rfl⟩ := hr; exact hvm a hst0 h
private theorem exec_st_step {v : Slot} {w : MemWidth} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (match res? with
      | some (idx, addr, sub1) => stepMemStore st w idx (f addr) v sub1 (some sIdx)
      | none => none) = some st')
    (hstFit : ∀ wS dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some wS → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD wS dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        wS.bytes ≤ mem0.size)
    (hvm : ∀ idx addr sub1, res? = some (idx, addr, sub1) → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  cases hr : res? with
  | none => rw [hr] at hres; cases hres
  | some p =>
    rcases p with ⟨idx, addr, sub1⟩; rw [hr] at hres
    have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
    have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
    obtain ⟨hst1, hsl, hwr, hhl, hcases⟩ := stepMemStore_props hres
    have hMkOut : ∀ {a : USize} (hfit : a.toNat + w.bytes ≤ mem.size)
        (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins),
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) hi (storeWidthBA w mem a (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩ →
        (∃ w' dI dA op', st'.storeWidth? = some w' ∧ st'.dstIdx? = some dI ∧
          st'.dstAddr? = some dA ∧ st'.op? = some op' ∧
          let a' := (evalAddrSlotD w' dA hi0 (memSub1 st'.dstIdxSub1 (getSlotD hi0 dI))).toUSize
          ∃ hf' : a'.toNat + w'.bytes ≤ mem0.size,
            MemStoredEffect w' op' sIdx a' hi0 mem0
              (storeWidthBA w mem a (getSlotD hi v) hfit hmem) hmem0 hf') →
        MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun hfit hins hstep hmi =>
      ⟨hi, _, .one hpc hmem hhi hcode hcr hins hstep,
        hsl ▸ hinv.slotsSz, hwr ▸ hinv.wrSz, hinv.hiSz, (storeWidthBA_size ..).trans hinv.memSz,
        fun hf u w' src' => hsl ▸ hinv.noLd (hhl.symm.trans hf) u w' src',
        fun s hs hunwr => hinv.unwr s hs (hwr ▸ hunwr), fun s hs => hsl ▸ hinv.sem s hs,
        ⟨fun hf => Bool.noConfusion (hst1.symm.trans hf), fun _ => hmi⟩⟩
    rcases hcases with ⟨hst0, hsw, hdi, hda, hds, op, hop, hmatch⟩ |
      ⟨hstT, sIdx', src, fill, hsIdxEq, hidxEq, hfAddrEq, hsub1F, hsw0, hsub0F, hop0,
       hsw', hdi', hda', hds', hop', hmatch⟩
    · have hmEq : mem = mem0 := hinv.memInv.1 hst0
      have hvLt : v.toNat < ns :=
        hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hmatch; exact hmatch)
      have hfit0 := hstFit w idx (f addr) sub1 op hst0 hst1 hsw hdi hda hds hop
      obtain ⟨hins, hstep⟩ := hvm idx addr sub1 hr hvLt hmem hhi (hmEq ▸ hfit0)
      refine hMkOut (hmEq ▸ hfit0) hins hstep
        ⟨w, idx, f addr, op, hsw, hdi, hda, hop, hds ▸ hfit0, ?_⟩
      cases hds; have hsemV := hinv.sem v hvLt
      cases hv : st.slots.getD v.toNat .unk with
      | init _ => rw [hv] at hmatch hsemV; rw [hmatch.2]; subst hmEq; rw [hsemV.2]; rfl
      | const _ => rw [hv] at hmatch hsemV; rw [hmatch.2]; subst hmEq; rw [hsemV]; rfl
      | loaded _ _ =>
        rw [hv] at hmatch hsemV; obtain ⟨_, rfl, rfl⟩ := hmatch; obtain ⟨hfitS, hvS⟩ := hsemV
        exact ⟨hfitS, by subst hmEq; rw [hvS]⟩
      | _ => rw [hv] at hmatch; exact False.elim hmatch
    · cases (Option.some.inj hsIdxEq).symm; subst idx; subst sub1
      have hvLt : v.toNat < ns :=
        hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hmatch; exact hmatch)
      obtain ⟨w0, dstIdx0, dstAddr0, op0, hswI, hdiI, hdaI, hopI, hfitD, heff0⟩ :=
        hinv.memInv.2 hstT
      cases Option.some.inj (hsw0.symm.trans hswI); cases Option.some.inj (hop0.symm.trans hopI)
      obtain ⟨hfitS, hmemEq0⟩ := heff0
      have hfitS' : (evalAddrSlotD w (f addr) hi0 (memSub1 false (getSlotD hi0 sIdx))).toUSize.toNat
          + w.bytes ≤ mem.size := by rw [hfAddrEq, hinv.memSz]; exact hfitS
      obtain ⟨hins, hstep⟩ := hvm sIdx addr false hr hvLt hmem hhi hfitS'
      have hvVal : getSlotD hi v = evalValSrcD fill hi0 := by
        have hsemV := hinv.sem v hvLt
        cases hv : st.slots.getD v.toNat .unk with
        | const _ => rw [hv] at hmatch hsemV; subst hmatch; exact hsemV
        | init _ => rw [hv] at hmatch hsemV; subst hmatch; exact hsemV.2
        | _ => rw [hv] at hmatch; exact False.elim hmatch
      have hst2Congr : ∀ {a1 a2 : USize} (_ : a1 = a2) {v1 v2 : UInt64} (_ : v1 = v2)
          {m1 m2 : ByteArray} (_ : m1 = m2) hf1 hf2 hz1 hz2,
          storeWidthBA w m1 a1 v1 hf1 hz1 = storeWidthBA w m2 a2 v2 hf2 hz2 := by
        rintro _ _ rfl _ _ rfl _ _ rfl _ _ _ _; rfl
      have heff' : ∀ (hfitD' : (evalAddrSlotD w dstAddr0 hi0
            (memSub1 st'.dstIdxSub1 (getSlotD hi0 dstIdx0))).toUSize.toNat + w.bytes ≤ mem0.size),
          MemStoredEffect w (.copyFill src fill) sIdx
            (evalAddrSlotD w dstAddr0 hi0 (memSub1 st'.dstIdxSub1 (getSlotD hi0 dstIdx0))).toUSize
            hi0 mem0 (storeWidthBA w mem _ (getSlotD hi v) hfitS' hmem) hmem0 hfitD' := by
        revert hfitD hmemEq0; rw [hds', hsub0F]; intro hfitD hmemEq0 hfitD'
        exact ⟨hfitS, hst2Congr (by rw [hfAddrEq]; rfl) hvVal hmemEq0 _ _ _ _⟩
      exact hMkOut hfitS' hins hstep
        ⟨w, dstIdx0, dstAddr0, .copyFill src fill, hsw'.trans hsw0, hdi'.trans hdiI,
         hda'.trans hdaI, hop', by rw [hds', ← hsub0F]; exact hfitD, heff' _⟩
private theorem exec_st_idx_step {v : Slot} {w : MemWidth} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec)} (hhi0 : hi0.size < USize.size)
    (hmem0 : mem0.size < USize.size) (hpc : pc.toNat < P.code.size)
    (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (match res? with
      | some (idx, addr) => stepMemStore st w idx addr v false (some sIdx)
      | none => none) = some st')
    (hstFit : ∀ wS dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some wS → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD wS dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        wS.bytes ≤ mem0.size)
    (hvm : ∀ idx addr, res? = some (idx, addr) → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize.toNat + w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
  exec_st_step (res? := res?.map fun p => (p.1, p.2, false)) (f := id)
    hhi0 hmem0 hpc hcode hcr hinv (by cases res? <;> exact hres) hstFit
    fun _ _ _ hr => by
      cases h : res? with | none => simp [h] at hr | some p =>
      simp [h] at hr; rcases p with ⟨i, a⟩; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hvm i a h
private theorem exec_copy_step {d a : Slot} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hvm : ∀ (hd : Frame.SlotOk hi d) (_ : Frame.SlotOk hi a),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins, ∀ hmem' hhi',
        vmStep0 P pc hi mem hmem' hhi' ins hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩)
    (hst : (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none) =
      some st') : MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  obtain ⟨_ha, hst⟩ := mk_ite_some hst
  have haLt : a.toNat < ns := hinv.slotsSz ▸ _ha
  have ⟨hdLt, _, _, hhlEq, _⟩ := setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hst
  have ⟨hok, hvmEq⟩ := hvm (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt)
  exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode hcr hinv hst
    (fun hf w src => by simpa [Array.getD, _ha] using hinv.noLd (hhlEq.symm.trans hf) a.toNat w src)
    (by simpa [Array.getD, _ha] using hinv.sem a haLt) hok (fun _ hmem' hhi' => hvmEq hmem' hhi')
private theorem stepMemSym_exec {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st ins = some st')
    (hldFit : ∀ w src, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' w src →
      (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + w.bytes ≤ mem0.size)
    (hstFit : ∀ w dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some w → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD w dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        w.bytes ≤ mem0.size) :
    MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have ptrEq : ∀ {w : MemWidth} {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool} (a : Slot)
      (hhi : hi.size < USize.size),
      resolveMemPtr? w (st.slots.getD a.toNat .unk) = some (idx, addr, sub1) →
      ∃ ha : Frame.SlotOk hi a, (Frame.get hi a ha hhi).toUSize =
        (evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize := fun a hhi hr => by
    have haLt : a.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨slotOk_of_lt hnsHi haLt, by
      rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi,
        (resolveMemPtr?_sem hr (hinv.sem a haLt)).2.2.2]⟩
  have dispEq : ∀ {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool} (b : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      resolveMemPtr? .w8 (st.slots.getD b.toNat .unk) = some (idx, addr, sub1) →
      ∃ hb : Frame.SlotOk hi b, (Frame.get hi b hb hhi + disp).toUSize =
        (evalAddrSlotD .w8 { addr with disp := addr.disp + disp } hi0
          (memSub1 sub1 (getSlotD hi0 idx))).toUSize := fun b disp hhi hr => by
    have ⟨hb, _⟩ := ptrEq b hhi hr
    have hbLt : b.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨hb, by
      rw [← getSlotD_eq hb hhi, (resolveMemPtr?_sem hr (hinv.sem b hbLt)).2.2.2]
      congr 1; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
  have idxEq : ∀ {idx : Slot} {addr : MemAddrSpec} (b i : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      resolveIndexedAddr? st b i disp = some (idx, addr) →
      ∃ (hb : Frame.SlotOk hi b) (hi_ : Frame.SlotOk hi i),
        (Frame.get hi b hb hhi + Frame.get hi i hi_ hhi + disp).toUSize =
          (evalAddrSlotD .w1 addr hi0 (getSlotD hi0 idx)).toUSize ∧
        (Frame.get hi b hb hhi + (Frame.get hi i hi_ hhi <<< 2) + disp).toUSize =
          (evalAddrSlotD .w4 addr hi0 (getSlotD hi0 idx)).toUSize := fun b i disp hhi hr => by
    have hix := resolveIndexedAddr?_sem hinv hr
    exact ⟨slotOk_of_lt hnsHi hix.1, slotOk_of_lt hnsHi hix.2.1,
      by rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2.2.2.2.1],
      by rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2.2.2.2.2]⟩
  exact stepMemSym._sparseCasesOn_25
    (motive := fun ins => P.code[pc.toNat]'hpc = ins → stepMemSym sIdx st ins = some st' →
      MemStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc) ins
    (fun d a hcode hstep =>
      exec_copy_step hns hhi0 hmem0 hpc hcode rfl hinv (fun hd ha =>
        ⟨⟨hd, ha⟩, fun _ hhi' => by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩)
        hstep)
    (fun d a hcode hstep =>
      exec_copy_step hns hhi0 hmem0 hpc hcode rfl hinv (fun hd ha =>
        ⟨⟨hd, ha⟩, fun _ hhi' => by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩)
        hstep)
    (fun d imm hcode hstep =>
      memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep (fun _ _ _ h => by cases h)
        rfl (slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1)
        (fun _ _ _ => rfl))
    (fun d a mask hcode hstep => by
      dsimp only [stepMemSym] at hstep
      cases hv : st.slots.getD a.toNat .unk with
      | const _ =>
        rw [hv] at hstep
        have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h)
        have hA := hinv.sem a haLt; rw [hv] at hA
        exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep (fun _ _ _ h => by cases h)
          rfl ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
            slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
            dsimp only [vmStep0, VM.stepSafeAux]
            rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA])
      | loaded w src =>
        rw [hv] at hstep; obtain ⟨hm, hstep⟩ := mk_ite_some hstep
        have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h)
        have hA := hinv.sem a haLt; rw [hv] at hA
        have ⟨hdLt, _, _, hhlEq, _⟩ := setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep
        exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep
          (fun hf _ _ h => by cases h; exact hinv.noLd (hhlEq.symm.trans hf) a.toNat w src hv) hA
          ⟨slotOk_of_lt hnsHi hdLt, slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
            dsimp only [vmStep0, VM.stepSafeAux]
            rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, beq_iff_eq.mp hm,
              loadWidthBA_mask])
      | _ => rw [hv] at hstep; cases hstep)
    (fun d a amt mask hcode hstep => by
      dsimp only [stepMemSym] at hstep; obtain ⟨hm, hstep⟩ := mk_ite_some hstep
      have hmEq := beq_iff_eq.mp hm
      by_cases h2 : (amt == 2) = true
      · rw [ite_eq_left h2] at hstep
        exact exec_scale_step (w := .w4) hns hhi0 hmem0 hpc hcode rfl hinv (fun hd ha _ hh =>
          ⟨⟨hd, ha⟩, by dsimp only [vmStep0, VM.stepSafeAux]
                        rw [← getSlotD_eq ha hh, hmEq, u64_and_all1, beq_iff_eq.mp h2]; rfl⟩) hstep
      · rw [ite_eq_right h2] at hstep; by_cases h3 : (amt == 3) = true
        · rw [ite_eq_left h3] at hstep
          exact exec_scale_step (w := .w8) hns hhi0 hmem0 hpc hcode rfl hinv (fun hd ha _ hh =>
            ⟨⟨hd, ha⟩, by
              dsimp only [vmStep0, VM.stepSafeAux]
              rw [← getSlotD_eq ha hh, hmEq, u64_and_all1, beq_iff_eq.mp h3]; rfl⟩) hstep
        · rw [ite_eq_right h3] at hstep; cases hstep)
    (fun d a imm mask hcode hstep => by
      dsimp only [stepMemSym] at hstep; obtain ⟨hm, hstep⟩ := mk_ite_some hstep
      have hmEq := beq_iff_eq.mp hm
      by_cases h4 : (imm == 4) = true
      · rw [ite_eq_left h4] at hstep
        exact exec_scale_step (w := .w4) hns hhi0 hmem0 hpc hcode rfl hinv (fun hd ha _ hh =>
          ⟨⟨hd, ha⟩, by dsimp only [vmStep0, VM.stepSafeAux]
                        rw [← getSlotD_eq ha hh, hmEq, u64_and_all1, beq_iff_eq.mp h4,
                          u64_mul4_eq_shl2]; rfl⟩) hstep
      · rw [ite_eq_right h4] at hstep; by_cases h8 : (imm == 8) = true
        · rw [ite_eq_left h8] at hstep
          exact exec_scale_step (w := .w8) hns hhi0 hmem0 hpc hcode rfl hinv (fun hd ha _ hh =>
            ⟨⟨hd, ha⟩, by dsimp only [vmStep0, VM.stepSafeAux]
                          rw [← getSlotD_eq ha hh, hmEq, u64_and_all1, beq_iff_eq.mp h8,
                            u64_mul8_eq_shl3]; rfl⟩) hstep
        · rw [ite_eq_right h8] at hstep; cases hstep)
    (fun d a b mask hcode hstep => exec_addM_step hns hhi0 hmem0 hpc hcode hinv hstep)
    (fun d a imm mask hcode hstep => exec_addI_step hns hhi0 hmem0 hpc hcode hinv hstep)
    (fun d a imm mask hcode hstep => exec_subI_step hns hhi0 hmem0 hpc hcode hinv hstep)
    (fun _ a _ hc hs => exec_ld_step (w := .w1) (f := id) hns hhi0 hmem0 hpc hc rfl hinv hs hldFit
      fun _ _ hr hd hm hh hf => let ⟨ha, he⟩ := ptrEq a hh hr; ldPtr_vm hd ha hm hh he hf)
    (fun _ a _ hc hs => exec_ld_step (w := .w4) (f := id) hns hhi0 hmem0 hpc hc rfl hinv hs hldFit
      fun _ _ hr hd hm hh hf => let ⟨ha, he⟩ := ptrEq a hh hr; ldPtr_vm hd ha hm hh he hf)
    (fun _ a _ hc hs => exec_ld_step (w := .w8) (f := id) hns hhi0 hmem0 hpc hc rfl hinv hs hldFit
      fun _ _ hr hd hm hh hf => let ⟨ha, he⟩ := ptrEq a hh hr; ldPtr_vm hd ha hm hh he hf)
    (fun d b i disp mask hcode hstep =>
      exec_ld_idx_step (w := .w1) hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit
        (fun _ _ hr hd _ hh hf => by
          obtain ⟨hb, hi_, haEq, _⟩ := idxEq b i disp hh hr
          exact ⟨⟨hd, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; exact hf⟩, by
            dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld1_congr haEq _ hf]⟩))
    (fun d b i disp mask hcode hstep =>
      exec_ld_idx_step (w := .w4) hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit
        (fun _ _ hr hd hm hh hf => by
          obtain ⟨hb, hi_, _, haEq⟩ := idxEq b i disp hh hr
          exact ⟨⟨hd, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; exact hf⟩, by
            dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld4_congr haEq _ hf hm]⟩))
    (fun d b disp mask hcode hstep =>
      exec_ld_step (w := .w8) (f := fun a => { a with disp := a.disp + disp })
        hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit (fun _ _ hr hd hm hh hf => by
          obtain ⟨hb, haEq⟩ := dispEq b disp hh hr
          simp only [memSub1, Bool.false_eq_true, ↓reduceIte] at haEq
          exact ⟨⟨hd, hb, fun _ _ => by dsimp only; rw [haEq]; exact hf⟩, by
            dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld8_congr haEq _ hf hm]⟩))
    (fun _ a hc hs => exec_st_step (w := .w1) (f := id) hhi0 hmem0 hpc hc rfl hinv hs hstFit
      fun _ _ _ hr hvL hm hh hf =>
        let ⟨ha, he⟩ := ptrEq a hh hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hm hh he hf)
    (fun _ a hc hs => exec_st_step (w := .w4) (f := id) hhi0 hmem0 hpc hc rfl hinv hs hstFit
      fun _ _ _ hr hvL hm hh hf =>
        let ⟨ha, he⟩ := ptrEq a hh hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hm hh he hf)
    (fun _ a hc hs => exec_st_step (w := .w8) (f := id) hhi0 hmem0 hpc hc rfl hinv hs hstFit
      fun _ _ _ hr hvL hm hh hf =>
        let ⟨ha, he⟩ := ptrEq a hh hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hm hh he hf)
    (fun v b i disp hcode hstep =>
      exec_st_idx_step (w := .w1) hhi0 hmem0 hpc hcode rfl hinv hstep hstFit
        (fun _ _ hr hvL _ hh hf => by
          obtain ⟨hb, hi_, haEq, _⟩ := idxEq b i disp hh hr
          exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, hi_,
            fun _ _ _ => by dsimp only; rw [haEq]; exact hf⟩, by
            dsimp [vmStep0, VM.stepSafeAux, storeWidthBA]
            rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hh]; congr 1; exact st1_congr _ haEq _ hf⟩))
    (fun v b i disp hcode hstep =>
      exec_st_idx_step (w := .w4) hhi0 hmem0 hpc hcode rfl hinv hstep hstFit
        (fun _ _ hr hvL hm hh hf => by
          obtain ⟨hb, hi_, _, haEq⟩ := idxEq b i disp hh hr
          exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, hi_,
            fun _ _ _ => by dsimp only; rw [haEq]; exact hf⟩, by
            dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
            simp only [Bool.false_eq_true, ↓reduceDIte]
            rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hh]; congr 1; exact st4_congr _ haEq _ hf hm⟩))
    (fun v b disp hcode hstep =>
      exec_st_step (w := .w8) (f := fun a => { a with disp := a.disp + disp })
        hhi0 hmem0 hpc hcode rfl hinv hstep hstFit (fun _ _ _ hr hvL hm hh hf => by
          obtain ⟨hb, haEq⟩ := dispEq b disp hh hr
          exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, fun _ _ => by dsimp only; rw [haEq]; exact hf⟩, by
            dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
            simp only [Bool.false_eq_true, ↓reduceDIte]
            rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hh]; congr 1; exact st8_congr _ haEq _ hf hm⟩))
    (fun hnb _ hstep => by
      unfold stepMemSym stepMemSym.match_25 at hstep
      rw [stepMemSym._sparseCasesOn_25.else_eq (h := hnb)] at hstep; cases hstep)
    hcode hstep

end SymExec
private theorem evalMemBody_cur_lt_code {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {sIdx : Slot} {stopOff fuel cur : Nat} {stopAtExact : Bool} {st stEnd : MemSymState}
    (hstopLt : stopOff < slice.size)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (heval : evalMemBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    fn.entry.toNat + cur < P.code.size := by
  cases fuel with | zero => cases heval | succ _ =>
  have hcur : ∀ {x}, slice[cur]? = some x → fn.entry.toNat + cur < P.code.size := fun hget =>
    (hcode cur (Nat.lt_of_not_ge fun hge => by
      rw [Array.getElem?_eq_none hge] at hget; cases hget)).1
  exact evalMemBody_succ_elim heval (fun _ h _ => h ▸ (hcode stopOff hstopLt).1)
    (fun _ hget _ _ _ _ => hcur hget) (fun _ _ hget _ _ => hcur hget)
public theorem evalMemBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns stopOff fuel cur : Nat} {sIdx : Slot} {stopAtExact : Bool}
    {wEnd : MemWidth} {dstIdxEnd : Slot} {dstAddrEnd : MemAddrSpec} {sub1End : Bool}
    {opEnd : MemKernelOp} {hi0 hi mem0 mem : ByteArray} {st stEnd : MemSymState}
    (hwf : Prog.wf P = true) (hstopLt : stopOff < slice.size)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (heval : evalMemBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd)
    (hstoredE : stEnd.stored = true) (hswE : stEnd.storeWidth? = some wEnd)
    (hdiE : stEnd.dstIdx? = some dstIdxEnd) (hdaE : stEnd.dstAddr? = some dstAddrEnd)
    (hdsE : stEnd.dstIdxSub1 = sub1End) (hopE : stEnd.op? = some opEnd)
    (hdstFit : (evalAddrSlotD wEnd dstAddrEnd hi0
        (memSub1 sub1End (getSlotD hi0 dstIdxEnd))).toUSize.toNat + wEnd.bytes ≤ mem0.size)
    (hsrcFit : ∀ src, MemOpHasSrc opEnd src →
      (evalAddrSlotD wEnd src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wEnd.bytes ≤ mem0.size) :
    ∀ (pc : USize), pc.toNat = fn.entry.toNat + cur →
      ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray), pcEnd.toNat = fn.entry.toNat + stopOff ∧
        ((pcEnd = pc ∧ hiEnd = hi ∧ memEnd = mem ∧ stEnd = st) ∨
          LocalSteps P pc hi mem pcEnd hiEnd memEnd) ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 stEnd hiEnd memEnd := by
  induction fuel generalizing cur st hi mem with
  | zero => cases heval
  | succ f ih =>
    intro pc hpcEq; exact evalMemBody_succ_elim heval
      (fun _ hcur hEq => hEq ▸
        ⟨pc, hi, mem, hpcEq.trans (congrArg (fn.entry.toNat + ·) hcur),
          Or.inl ⟨rfl, rfl, rfl, rfl⟩, hinv⟩)
      (fun tgtPc hget _ hle hsub hEq => by
        obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget; subst hEq
        exact ⟨tgtPc.toUSize, hi, mem,
          by rw [UInt32.toNat_toUSize, ← hsub, Nat.add_sub_of_le hle],
          Or.inr (.one hpcLt (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcodeAt rfl trivial
            rfl), hinv⟩)
      (fun ins st1 hget hst hnext => by
        obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
        obtain ⟨hsz1, hsz2, _, _, hldNoSt, _, _, _⟩ :=
          stepMemSym_trace ⟨hinv.slotsSz, hinv.wrSz⟩ hst
        obtain ⟨_, _, _, _, heSt, heAll⟩ := evalMemBody_trace ⟨hsz1, hsz2⟩ hnext
        obtain ⟨hi1, mem1, hstep1, hinv1⟩ := stepMemSym_exec hns hhi0 hmem0 hpcLt hcodeAt hinv hst
          (fun wL srcL hhl0 hhl1 hall1 => by
            obtain ⟨hsw1, hop1⟩ := heAll wL srcL hhl1 hall1 (hldNoSt hhl0 hhl1) hstoredE
            rw [hswE] at hsw1; rw [hopE] at hop1
            cases Option.some.inj hsw1; exact hsrcFit srcL (memOpHasSrc_of_stepRel hop1))
          (fun _ _ _ _ _ _ hst1T hsw1 hdi1 hda1 hds1 _ => by
            obtain ⟨_, hsw2, hdi2, hda2, hds2, _⟩ := heSt hst1T
            rw [hswE, hsw1] at hsw2; rw [hdiE, hdi1] at hdi2; rw [hdaE, hda1] at hda2
            rw [hdsE, hds1] at hds2
            cases Option.some.inj hsw2; cases Option.some.inj hdi2; cases Option.some.inj hda2
            cases hds2; exact hdstFit)
        have hlt1 : pc.toNat + 1 < P.code.size := by
          rw [hpcEq, Nat.add_assoc]; exact evalMemBody_cur_lt_code hstopLt hcode hnext
        obtain ⟨pcE, hiE, memE, hpcEEq, hsteps2, hinvE⟩ :=
          ih hinv1 hnext (pc + 1) (by rw [pc_add1_toNat hwf hlt1, hpcEq, Nat.add_assoc])
        refine ⟨pcE, hiE, memE, hpcEEq, Or.inr ?_, hinvE⟩
        rcases hsteps2 with ⟨rfl, rfl, rfl, _⟩ | hloc2; · exact hstep1
        exact .trans hstep1 hloc2)

/-! ## 2. Rotated-Latch `MemSymInv` Adapter -/
section HeaderLatch
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {ns : Nat} {hi mem : ByteArray} {pc : USize}
private theorem memSymInv_setSlot_unk {sIdx hCmp : Slot} {hi0 hi' mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {st st' : MemSymState}
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem) (hset : st.setSlot hCmp .unk = some st')
    (hhiSz : hi'.size = hi.size)
    (hag : ∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi' s = getSlotD hi s) :
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem := by
  obtain ⟨_, hs1, hs2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ :=
    setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  refine ⟨hs1, hs2, hhiSz.trans hinv.hiSz, hinv.memSz, fun hf u w src hg => ?_,
    fun s hs hunwr => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
      fun ht => by rw [hsw, hdi, hda, hds, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩⟩
  · rw [hgS] at hg
    by_cases he : u = hCmp.toNat
    · rw [ite_eq_left he] at hg; cases hg
    · rw [ite_eq_right he] at hg; exact hinv.noLd (hhl.symm.trans hf) u w src hg
  · rw [hgW] at hunwr; have hne : s ≠ hCmp := fun h => by subst h; simp at hunwr
    rw [ite_eq_right (fun h => hne (UInt16.toNat.inj h))] at hunwr
    rw [hag s hs (fun h => hne (Option.some.inj h).symm)]; exact hinv.unwr s hs hunwr
  · rw [hgS]; by_cases heq : s.toNat = hCmp.toNat
    · rw [ite_eq_left heq]; trivial
    · rw [ite_eq_right heq]
      rw [hag s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)]
      exact hinv.sem s hs
public theorem matchMemRotLatch?_exec {hdr latch : Nat} {linfo : MemRotLatchInfo}
    {hi0 mem0 : ByteArray} {stBody stEnd : MemSymState} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsym : stepMemRotLatchSym linfo stBody = some stEnd)
    (hinv : MemSymInv ns linfo.sIdx hi0 mem0 hmem0 stBody hi mem)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ MemSymInv ns linfo.sIdx hi0 mem0 hmem0 stEnd hi' mem
      := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  obtain ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, hhi'Sz, hinc, hnone, hcmp⟩ :=
    matchMemRotLatch?_exec_raw hwf hcode hnsHi hhi hmem hm hsIdx hlimLt hcmpLt hpc
  refine ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, ?_⟩
  cases hincF : linfo.isIncJlt
  · cases hhc : linfo.hCmp?
    · rw [hnone hincF hhc]; unfold stepMemRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsym
      exact hsym ▸ hinv
    · unfold stepMemRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte] at hsym
      exact memSymInv_setSlot_unk hinv hsym hhi'Sz (hcmp hincF _ hhc)
  · obtain ⟨_, hhi'Eq⟩ := hinc hincF; rw [hhi'Eq]
    unfold stepMemRotLatchSym at hsym; simp only [hincF, ↓reduceIte] at hsym
    obtain ⟨hinit, hsym⟩ := mk_ite_some hsym
    have hinitEq : stBody.slots.getD linfo.sIdx.toNat .unk = .init linfo.sIdx := by
      cases hv : stBody.slots.getD linfo.sIdx.toNat .unk with
      | init _ => rw [hv] at hinit; exact congrArg MemSymVal.init (beq_iff_eq.mp hinit)
      | _ => rw [hv] at hinit; cases hinit
    have hA := hinv.sem linfo.sIdx hsIdx; rw [hinitEq] at hA
    exact memSymInv_setSlot hns hhi0 hinv hsym (fun _ _ _ h => by cases h)
      (v := getSlotD hi linfo.sIdx + 1) ⟨hsIdx, by unfold stepMemIdx; simp [hA.2]⟩

end HeaderLatch
public theorem withMemSlotHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit}
    (h : withMemSlotHi hi hhi s (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    ∃ hs : Frame.SlotOk hi s, k (getSlotD hi s) hs = .ok () hi' mem' := by
  unfold withMemSlotHi withMemSlotHi.match_1 at h
  exact Bool.casesOn (motive := fun b => ∀ hb : memSlotByteOkU hi.usize s.toUSize = b,
    (Bool.casesOn (motive := fun b => memSlotByteOkU hi.usize s.toUSize = b → KernelLinOut Unit) b
      (fun _ => KernelLinOut.fallback hi mem)
      (fun hm => let hs := (memSlotByteOkU_iff hhi).mp hm; k (Frame.get hi s hs hhi) hs) hb) =
      .ok () hi' mem' →
    ∃ hs : Frame.SlotOk hi s, k (getSlotD hi s) hs = .ok () hi' mem')
    (memSlotByteOkU hi.usize s.toUSize)
    (fun _ h1 => by cases h1)
    (fun hb h1 => let hs := (memSlotByteOkU_iff hhi).mp hb; ⟨hs, by rwa [getSlotD_eq hs hhi]⟩) rfl h
@[expose] public def evalOptSlotD (s? : Option Slot) (hi : ByteArray) : UInt64 :=
  match s? with | none => 0 | some s => getSlotD hi s
public theorem withMemOptSlotHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s? : Option Slot} {k : UInt64 → KernelLinOut Unit}
    (h : withMemOptSlotHi hi hhi s? (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    k (evalOptSlotD s? hi) = .ok () hi' mem' := by
  cases s? with
  | none => exact h
  | some s =>
    unfold withMemOptSlotHi at h; dsimp only at h
    obtain ⟨_, h'⟩ := withMemSlotHi_ok h; exact h'
public theorem withLimHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (lim : MemLim) (k : UInt64 → KernelLinOut Unit)
    (h : (match lim with
      | .imm v => k v
      | .slot sL => withMemSlotHi hi hhi sL (fun _ => KernelLinOut.fallback hi mem)
          fun v _ => k v) = .ok () hi' mem') :
    k (evalLimSlotD lim hi) = .ok () hi' mem' := by
  cases lim with
  | imm v => exact h
  | slot sL => obtain ⟨_, h'⟩ := withMemSlotHi_ok h; exact h'
@[expose] public def applyKernelSlots (desc : MemKernelDesc) (iEnd dstIdx0 nU64 : UInt64)
    (get : Slot → UInt64) (s : Slot) : UInt64 :=
  if s = desc.sIdx then iEnd
  else if desc.sDstIdx? = some s then dstIdx0 + nU64
  else match desc.constFixup? with
    | some (sC, cVal) => if s = sC then cVal else get s
    | none => get s
public theorem applyKernelSlots_eq {desc : MemKernelDesc} {iEnd dstIdx0 nU64 : UInt64}
    {g0 g1 g2 g3 : Slot → UInt64}
    (h1 : ∀ s, g1 s = if s = desc.sIdx then iEnd else g0 s)
    (h2 : ∀ s, g2 s = match desc.sDstIdx? with
      | none => g1 s | some sO => if s = sO then dstIdx0 + nU64 else g1 s)
    (h3 : ∀ s, g3 s = match desc.constFixup? with
      | none => g2 s | some (sC, cVal) => if s = sC then cVal else g2 s)
    (hno : ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx)
    (hcf : ∀ sC cVal, desc.constFixup? = some (sC, cVal) →
      sC ≠ desc.sIdx ∧ ∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)
    (s : Slot) : g3 s = applyKernelSlots desc iEnd dstIdx0 nU64 g0 s := by
  have h2' : g2 s = if s = desc.sIdx then iEnd
      else if desc.sDstIdx? = some s then dstIdx0 + nU64 else g0 s := by
    rw [h2]; cases hsd : desc.sDstIdx? with
    | none => rw [h1]; by_cases ha : s = desc.sIdx <;> simp [ha]
    | some sO =>
      rw [h1]; by_cases ha : s = desc.sIdx
      · subst ha; simp [Ne.symm (hno sO hsd)]
      · by_cases hb : s = sO
        · subst hb; simp [ha]
        · simp [ha, hb, Ne.symm hb]
  rw [h3]; unfold applyKernelSlots
  cases hfx : desc.constFixup? with
  | none => exact h2'
  | some p =>
    rcases p with ⟨sC, cVal⟩; obtain ⟨hneCI, hneCO⟩ := hcf sC cVal hfx; rw [h2']
    by_cases ha : s = desc.sIdx
    · subst ha; simp [Ne.symm hneCI]
    · by_cases hb : desc.sDstIdx? = some s
      · simp [ha, hb, show s ≠ sC from fun h => hneCO s hb h.symm]
      · simp only [ha, hb, ↓reduceIte]
public theorem memFinishHi_unpack {desc : MemKernelDesc} {hi mOut hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {dstIdx0 nU64 iEnd oEnd : UInt64} {hasDstUpd : Bool} {sO : Slot}
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (hdstNone : desc.sDstIdx? = none → hasDstUpd = false)
    (hdstSome : ∀ sO', desc.sDstIdx? = some sO' →
      hasDstUpd = true ∧ sO = sO' ∧ oEnd = dstIdx0 + nU64)
    (hm : memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .ok () hi' mem') :
    mOut = mem' ∧ hi'.size = hi.size ∧
    ∀ s, (∀ sO', desc.sDstIdx? = some sO' → sO' ≠ desc.sIdx) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
        ∀ sO', desc.sDstIdx? = some sO' → sC ≠ sO') →
      getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s := by
  unfold memFinishHi at hm; dsimp only at hm
  let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
  have hhi1Sz : hi1.size = hi.size := Frame.set_size ..
  let hi2 := if hd : hasDstUpd = true then
    Frame.set hi1 sO oEnd (by unfold Frame.SlotOk; rw [hhi1Sz]; exact hsO hd)
      (by rw [hhi1Sz]; exact hhi)
    else hi1
  have hhi2P : hi2.size = hi.size ∧ ∀ s, getSlotD hi2 s = match desc.sDstIdx? with
      | none => getSlotD hi1 s
      | some sO' => if s = sO' then dstIdx0 + nU64 else getSlotD hi1 s := by
    cases hsd : desc.sDstIdx? with
    | none =>
      have hhd : hasDstUpd = false := hdstNone hsd
      have hhi2Eq : hi2 = hi1 := by dsimp only [hi2]; simp [hhd]
      rw [hhi2Eq]; exact ⟨hhi1Sz, fun _ => rfl⟩
    | some sO' =>
      obtain ⟨hhd, hsEq, hoEq⟩ := hdstSome sO' hsd
      have hhi2Eq : hi2 = Frame.set hi1 sO' (dstIdx0 + nU64)
          (by unfold Frame.SlotOk; rw [hhi1Sz]; exact hsEq ▸ hsO hhd)
          (by rw [hhi1Sz]; exact hhi) := by
        dsimp only [hi2]; subst hsEq; subst hoEq; simp [hhd]
      rw [hhi2Eq]; exact ⟨(Frame.set_size ..).trans hhi1Sz,
        fun s => getSlotD_set _ (by rw [hhi1Sz]; exact hhi)⟩
  have hF : mOut = mem' ∧ hi'.size = hi.size ∧ ∀ s, getSlotD hi' s = match desc.constFixup? with
      | none => getSlotD hi2 s | some (sC, cVal) => if s = sC then cVal else getSlotD hi2 s := by
    let expectCF (cf : Option (Slot × UInt64)) (s : Slot) : UInt64 :=
      match cf with
      | none => getSlotD hi2 s
      | some (sC, cVal) => if s = sC then cVal else getSlotD hi2 s
    have hhi2 : hi2.size < USize.size := hhi2P.1.symm ▸ hhi
    have mkHsC : ∀ (sC : Slot) (cVal : UInt64), desc.constFixup? = some (sC, cVal) →
        Frame.SlotOk hi2 sC := fun sC cVal hcf => by
      unfold Frame.SlotOk; rw [hhi2P.1]
      exact (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
    unfold memFinishHi.match_1 at hm; exact Option.casesOn
      (motive := fun cf => ∀ hcf : desc.constFixup? = cf,
        (Option.casesOn (motive := fun cf => desc.constFixup? = cf → KernelLinOut Unit) cf
          (fun _ => KernelLinOut.ok () hi2 mOut)
          (fun p hcf' => KernelLinOut.ok () (Frame.set hi2 p.1 p.2 (mkHsC p.1 p.2 hcf') hhi2)
            mOut) hcf) = .ok () hi' mem' →
        mOut = mem' ∧ hi'.size = hi.size ∧ ∀ s, getSlotD hi' s = expectCF cf s)
      desc.constFixup?
      (fun _ h1 => by
        simp only [KernelLinOut.ok.injEq, true_and] at h1
        exact ⟨h1.2, h1.1 ▸ hhi2P.1, fun _ => h1.1 ▸ rfl⟩)
      (fun p hcf h1 => by
        rcases p with ⟨sC, cVal⟩; simp only [KernelLinOut.ok.injEq, true_and] at h1
        exact ⟨h1.2, h1.1 ▸ (Frame.set_size ..).trans hhi2P.1,
          fun s => h1.1 ▸ getSlotD_set (mkHsC sC cVal hcf) hhi2⟩) rfl hm
  exact ⟨hF.1, hF.2.1, fun s hno hcf =>
    applyKernelSlots_eq (fun _ => getSlotD_set hsIdx hhi) hhi2P.2 hF.2.2 hno hcf s⟩
private theorem tryMemHeaders_sound {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {cands : List MemHeaderInfo}
    {desc : MemKernelDesc} (ht : tryMemHeaders fn slice liveIn hdr cands = some desc) :
    ∃ hinfo stEnd, hinfo ∈ cands ∧
      evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc := by
  induction cands with
  | nil => cases ht
  | cons hinfo rest ih =>
    unfold tryMemHeaders at ht; dsimp only at ht
    cases he : evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSymState fn.numSlots.toNat hinfo.hCmp?) with
    | none => simp only [he] at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
              exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
    | some st =>
      simp only [he] at ht
      cases hv : validateMemState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some _ => simp only [hv, Option.some.injEq] at ht; subst ht
                  exact ⟨hinfo, st, List.mem_cons_self, he, validateMemState_props hv⟩
      | none => simp only [hv] at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
                exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
public theorem checkMemKernelAt_cases {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : MemKernelDesc}
    (hchk : checkMemKernelAt fns fn slice liveIn hdr = some desc) :
    (∃ hinfo stEnd, hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr ∧
      evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc) ∨
    (∃ latch linfo stBody stEnd, matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo ∧
      evalMemBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initMemSymState fn.numSlots.toNat none) = some stBody ∧
      stepMemRotLatchSym linfo stBody = some stEnd ∧
      ValidMemDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
        linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc) ∨
    checkMemIndScatter4At fn slice liveIn hdr = some desc ∨
    checkMemCondCopy1S2At fn slice liveIn hdr = some desc := by
  have hfb : (match checkMemIndScatter4At fn slice liveIn hdr with
      | some d => some d | none => checkMemCondCopy1S2At fn slice liveIn hdr) = some desc →
      checkMemIndScatter4At fn slice liveIn hdr = some desc ∨
      checkMemCondCopy1S2At fn slice liveIn hdr = some desc := fun hm => by
    cases h1 : checkMemIndScatter4At fn slice liveIn hdr with
    | some _ => rw [h1] at hm; exact Or.inl hm | none => rw [h1] at hm; exact Or.inr hm
  unfold checkMemKernelAt at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · rw [ite_eq_left hpre] at hchk; cases hchk
  rw [ite_eq_right hpre] at hchk; dsimp only at hchk
  cases ht : tryMemHeaders fn slice liveIn hdr (matchMemHeaders? fn.entry.toNat slice hdr) with
  | some _ =>
    simp only [ht, Option.some.injEq] at hchk; subst hchk; exact Or.inl (tryMemHeaders_sound ht)
  | none =>
    simp only [ht] at hchk
    cases hf : findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
    | none => simp only [hf] at hchk; exact Or.inr (Or.inr (hfb hchk))
    | some linfo =>
      simp only [hf] at hchk
      cases he : evalMemBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
          (initMemSymState fn.numSlots.toNat none) with
      | none => simp only [he] at hchk; exact Or.inr (Or.inr (hfb hchk))
      | some stBody =>
        simp only [he] at hchk
        cases hs : stepMemRotLatchSym linfo stBody with
        | none => simp only [hs] at hchk; exact Or.inr (Or.inr (hfb hchk))
        | some stEnd =>
          simp only [hs] at hchk
          cases hv : validateMemState fn liveIn hdr hdr linfo.exitOff linfo.sIdx
              linfo.lim linfo.inclusive true linfo.hCmp? stEnd with
          | none => simp only [hv] at hchk; exact Or.inr (Or.inr (hfb hchk))
          | some _ =>
            simp only [hv, Option.some.injEq] at hchk; subst hchk
            obtain ⟨latch, hm⟩ := findMemRotLatchAux_sound hf
            exact Or.inr (Or.inl ⟨latch, linfo, stBody, stEnd, hm, he, hs,
              validateMemState_props hv⟩)
private def MemUnpackOps (desc : MemKernelDesc) (hi mem mem' : ByteArray)
    (hmem : mem.size < USize.size) (nU64 dstStart srcStart : UInt64) : Prop :=
  (∀ valSrc, desc.op = .memset valSrc →
    ∃ hfitD, mem' = runMemSet desc.width (evalValSrcD valSrc hi)
      dstStart nU64.toNat mem hmem hfitD) ∧
  (∀ src, desc.op = .memcpy src →
    checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
      (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp src.sOff?.isSome
      src.off32 = some srcStart ∧
    mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem) ∧
  (∀ src valSrc, desc.op = .copyFill src valSrc →
    checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
      (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp src.sOff?.isSome
      src.off32 = some srcStart ∧
    checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true ∧
    mem' = runMemCopyFill desc.width (evalValSrcD valSrc hi)
      dstStart srcStart nU64.toNat mem)
private def MemExecUnpackPost (desc : MemKernelDesc) (hi mem hi' mem' : ByteArray) : Prop :=
  ∃ (hmem : mem.size < USize.size) (nU64 iEnd : UInt64), hi'.size = hi.size ∧ mem'.size = mem.size ∧
    computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
      desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
    ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨ (nU64 ≠ 0 ∧ ∃ dstIdx0 dstStart srcStart,
       dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
       (desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx) ∧
       (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) ∧
       (desc.dstIdxSub1 = true → dstIdx0 ≠ 0) ∧
       checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
         (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) desc.dst.disp
         desc.dst.sOff?.isSome desc.dst.off32 = some dstStart ∧
       (∀ valSrc, desc.op = .memset valSrc →
         ∃ hfitD, mem' = runMemSet desc.width (evalValSrcD valSrc hi)
           dstStart nU64.toNat mem hmem hfitD) ∧
       (∀ src, desc.op = .memcpy src →
         checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
           (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp src.sOff?.isSome
           src.off32 = some srcStart ∧
         mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem) ∧
       (∀ src valSrc, desc.op = .copyFill src valSrc →
         checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
           (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp src.sOff?.isSome
           src.off32 = some srcStart ∧
         checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true ∧
         mem' = runMemCopyFill desc.width (evalValSrcD valSrc hi)
           dstStart srcStart nU64.toNat mem) ∧
       (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
         (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
           (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
         getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s)))
private theorem execMemKernelCore_unpack {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} (hmem : mem.size < USize.size)
    (hnotSc : desc.isIndScatter4 = false) (hnotCc : desc.isCondCopy1Stride2 = false)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (nU64 iEnd : UInt64) (hn0 : nU64 ≠ 0)
    (htc : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
      desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd))
    (dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true) (oEnd : UInt64)
    (hdst0 : dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx))
    (hdstNone : desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx ∧ hasDstUpd = false)
    (hdstSome : ∀ sO', desc.sDstIdx? = some sO' → hasDstUpd = true ∧ sO = sO' ∧
      oEnd = dstIdx0 + nU64 ∧ checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true)
    (hrun : execMemKernelCore desc hi mem hhi hmem (getSlotD hi desc.sIdx)
        (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) dstIdx0
        hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd = .ok () hi' mem') :
    MemExecUnpackPost desc hi mem hi' mem' := by
  unfold execMemKernelCore at hrun; dsimp only at hrun
  simp only [hnotSc, hnotCc, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases hsub : (desc.dstIdxSub1 && dstIdx0 == 0) = true
  · rw [ite_eq_left hsub] at hrun; cases hrun
  have hsubNz : desc.dstIdxSub1 = true → dstIdx0 ≠ 0 := fun h1 h2 => hsub (by simp [h1, h2])
  rw [ite_eq_right hsub] at hrun
  obtain ⟨dstStart, hdarRaw, hrun⟩ := withAddrRangeU64_ok hrun
  have hdar' : checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
      (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi)
      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 = some dstStart := by
    rw [← mem_usize_toUInt64 hmem]; exact hdarRaw
  have hfitD := checkAddrRangeU64_fit hmem hdar'
  have hF := fun mOut (hm : memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd =
      .ok () hi' mem') =>
    memFinishHi_unpack hsIdx hsO hfix (fun h => (hdstNone h).2)
      (fun sO' h => let p := hdstSome sO' h; ⟨p.1, p.2.1, p.2.2.1⟩) hm
  have hMk : ∀ (srcStart : UInt64), hi'.size = hi.size → mem'.size = mem.size →
      MemUnpackOps desc hi mem mem' hmem nU64 dstStart srcStart →
      (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
        (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
          (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
        getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s) →
      MemExecUnpackPost desc hi mem hi' mem' := fun srcStart hhi'Sz hmSz hops hSlots =>
    ⟨hmem, nU64, iEnd, hhi'Sz, hmSz, htc, Or.inr ⟨hn0, dstIdx0, dstStart, srcStart, hdst0,
      fun h => (hdstNone h).1, fun sO' h => (hdstSome sO' h).2.2.2, hsubNz, hdar',
      hops.1, hops.2.1, hops.2.2, hSlots⟩⟩
  cases hop : desc.op with
  | memset valSrc =>
    rw [hop] at hrun; dsimp only at hrun
    have hmS : ∃ mOut, mOut = runMemSet desc.width (evalValSrcD valSrc hi)
          dstStart nU64.toNat mem hmem hfitD ∧
        memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .ok () hi' mem' := by
      cases valSrc with
      | const _ => exact ⟨_, by rw [runMemSetU_eq_seq, ← runMemSet_eq_seq]; rfl, hrun⟩
      | slot _ =>
        exact ⟨_, by rw [runMemSetU_eq_seq, ← runMemSet_eq_seq]; rfl, (withMemSlotHi_ok hrun).2⟩
    obtain ⟨mOut, hmEqU, hfRun⟩ := hmS; obtain ⟨hmEq, hhi'Sz, hSlots⟩ := hF mOut hfRun; subst hmEq
    exact hMk 0 hhi'Sz (by rw [hmEqU, runMemSet_eq_seq, seqMemSetBA_size])
      ⟨(fun _ h => by rw [hop] at h; cases h; exact ⟨hfitD, hmEqU⟩),
       (fun _ h => by rw [hop] at h; cases h),
       (fun _ _ h => by rw [hop] at h; cases h)⟩ hSlots
  | memcpy src =>
    rw [hop] at hrun; dsimp only at hrun
    obtain ⟨_, hrun⟩ := withMemSlotHi_ok hrun; have hrun := withMemOptSlotHi_ok hrun
    obtain ⟨srcStart, hsarRaw, hrun⟩ := withAddrRangeU64_ok hrun
    have hsar' : checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp src.sOff?.isSome
        src.off32 = some srcStart := by rw [← mem_usize_toUInt64 hmem]; exact hsarRaw
    obtain ⟨hmEq, hhi'Sz, hSlots⟩ := hF _ hrun
    have hfitS := checkAddrRangeU64_fit hmem hsar'
    have hmEqU : mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem :=
      hmEq.symm ▸ runMemCpyU_eq desc.width dstStart srcStart nU64 mem hmem hfitD hfitS
    exact hMk srcStart hhi'Sz (by rw [hmEqU, runMemCpy_eq_seq_any desc.width dstStart srcStart
      nU64.toNat mem hmem hfitD hfitS, seqMemCpyBA_size])
      ⟨(fun _ h => by rw [hop] at h; cases h),
       (fun _ h => by rw [hop] at h; cases h; exact ⟨hsar', hmEqU⟩),
       (fun _ _ h => by rw [hop] at h; cases h)⟩ hSlots
  | copyFill src valSrc =>
    rw [hop] at hrun; dsimp only at hrun
    obtain ⟨_, hrun⟩ := withMemSlotHi_ok hrun; have hrun := withMemOptSlotHi_ok hrun
    obtain ⟨srcStart, hsarRaw, hrun⟩ := withAddrRangeU64_ok hrun
    have hsar' : checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp src.sOff?.isSome
        src.off32 = some srcStart := by rw [← mem_usize_toUInt64 hmem]; exact hsarRaw
    have hfitS := checkAddrRangeU64_fit hmem hsar'
    by_cases hdisj : checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true
    · rw [ite_eq_left hdisj] at hrun
      have hmCF : ∃ mOut, mOut = runMemCopyFill desc.width (evalValSrcD valSrc hi)
            dstStart srcStart nU64.toNat mem ∧
          memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .ok () hi' mem' := by
        cases valSrc with
        | const c =>
          exact ⟨_, runMemCopyFillU_eq desc.width c dstStart srcStart nU64 mem hmem hfitD hfitS,
            hrun⟩
        | slot _ =>
          exact ⟨_, runMemCopyFillU_eq desc.width _ dstStart srcStart nU64 mem hmem hfitD hfitS,
            (withMemSlotHi_ok hrun).2⟩
      obtain ⟨mOut, hmEqU, hfRun⟩ := hmCF
      obtain ⟨hmEq, hhi'Sz, hSlots⟩ := hF mOut hfRun; subst hmEq
      exact hMk srcStart hhi'Sz (by rw [hmEqU, runMemCopyFill_eq_seq_any desc.width _ dstStart
        srcStart nU64.toNat mem hmem hfitD hfitS, seqMemCopyFillBA_size])
        ⟨(fun _ h => by rw [hop] at h; cases h),
         (fun _ h => by rw [hop] at h; cases h),
         (fun _ _ h => by rw [hop] at h; cases h; exact ⟨hsar', hdisj, hmEqU⟩)⟩ hSlots
    · rw [ite_eq_right hdisj] at hrun; cases hrun
public theorem execMemKernelHi_unpack {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hnotSc : desc.isIndScatter4 = false) (hnotCc : desc.isCondCopy1Stride2 = false)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
       (nU64 ≠ 0 ∧ ∃ dstIdx0 dstStart srcStart,
         dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
         (desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx) ∧
         (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) ∧
         (desc.dstIdxSub1 = true → dstIdx0 ≠ 0) ∧
         checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
           (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) desc.dst.disp
           desc.dst.sOff?.isSome desc.dst.off32 = some dstStart ∧
         (∀ valSrc, desc.op = .memset valSrc →
           ∃ hfitD, mem' = runMemSet desc.width (evalValSrcD valSrc hi)
             dstStart nU64.toNat mem hmem hfitD) ∧
         (∀ src, desc.op = .memcpy src →
           checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
             (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
             src.disp src.sOff?.isSome src.off32 = some srcStart ∧
           mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem) ∧
         (∀ src valSrc, desc.op = .copyFill src valSrc →
           checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
             (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
             src.disp src.sOff?.isSome src.off32 = some srcStart ∧
           checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true ∧
           mem' = runMemCopyFill desc.width (evalValSrcD valSrc hi)
             dstStart srcStart nU64.toNat mem) ∧
         (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
           (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
             (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
           getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s))) := by
  unfold execMemKernelHi at hrun
  by_cases hmem : mem.size < USize.size; rotate_left; · rw [dite_eq_right hmem] at hrun; cases hrun
  rw [dite_eq_left hmem] at hrun; obtain ⟨hsIdx, hrun⟩ := withMemSlotHi_ok hrun
  by_cases hfix : memConstFixupOkU desc.constFixup? hi.usize = true
  rotate_left; · rw [dite_eq_right hfix] at hrun; cases hrun
  rw [dite_eq_left hfix] at hrun; have hrun := withLimHi_ok desc.lim _ hrun
  obtain ⟨_, hrun⟩ := withMemSlotHi_ok hrun
  have hrun := withMemOptSlotHi_ok hrun; rw [withTripCount_eq] at hrun
  obtain ⟨nU64, iEnd, htc⟩ : ∃ nU64 iEnd, computeTripCount? (getSlotD hi desc.sIdx)
      (evalLimSlotD desc.lim hi) desc.inclusive desc.idx32 desc.isRotated =
      some (nU64, iEnd) := by
    cases h : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated with
    | none => rw [h] at hrun; cases hrun
    | some p => exact ⟨p.1, p.2, rfl⟩
  rw [htc] at hrun; dsimp only at hrun
  by_cases hn0 : (nU64 == 0) = true
  · rw [ite_eq_left hn0] at hrun; simp only [KernelLinOut.ok.injEq, true_and] at hrun
    exact ⟨hmem, nU64, iEnd, hrun.1 ▸ rfl, hrun.2 ▸ rfl, htc,
      Or.inl ⟨beq_iff_eq.mp hn0, hrun.1.symm, hrun.2.symm⟩⟩
  rw [ite_eq_right hn0] at hrun; have hn0' : nU64 ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
  have hDstUnpack : desc.sDstIdx? = none ∨ ∃ sO', desc.sDstIdx? = some sO' := by
    cases desc.sDstIdx? with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
  rcases hDstUnpack with hsd | ⟨sO', hsd⟩
  · rw [hsd] at hrun; dsimp only at hrun
    exact execMemKernelCore_unpack hmem hnotSc hnotCc hsIdx nU64 iEnd hn0' htc
      (getSlotD hi desc.sIdx) false 0 (fun h => Bool.noConfusion h) hfix 0 (by simp [hsd])
      (fun _ => ⟨rfl, rfl⟩) (fun _ h => by cases (hsd.symm.trans h)) hrun
  · rw [hsd] at hrun; dsimp only at hrun; obtain ⟨hso, hrun⟩ := withMemSlotHi_ok hrun
    by_cases hw : checkDstIdxWrap (getSlotD hi sO') nU64 desc.idx32 = true
    · rw [ite_eq_left hw] at hrun
      exact execMemKernelCore_unpack hmem hnotSc hnotCc hsIdx nU64 iEnd hn0' htc
        (getSlotD hi sO') true sO' (fun _ => hso) hfix (getSlotD hi sO' + nU64) (by simp [hsd])
        (fun h => by cases (hsd.symm.trans h))
        (fun _ h => by cases Option.some.inj (hsd.symm.trans h); exact ⟨rfl, rfl, rfl, hw⟩) hrun
    · rw [ite_eq_right hw] at hrun; cases hrun

end LeanQbe.T.FastInterp
