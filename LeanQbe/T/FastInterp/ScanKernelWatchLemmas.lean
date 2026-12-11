/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.IndirectScanKernel

/-!
# Watch-Compactor Store Disjointness & Slot Distinctness Lemmas (`ScanKernelWatchLemmas`)

Standalone `ByteArray` store-disjointness, bounds, and slot-distinctness lemmas for
`indWatchCopyLoop`, `indWatchStoreKl`, and `indWatchSkipScanFast` (`<= std3`, `0` sorry,
`0` warnings), split from `ScanKernelRefLemmas` so every module stays well below 2,200 LOC.
-/

namespace LeanQbe.T.FastInterp

set_option autoImplicit false

private theorem sk_usize_four : (4 : USize).toNat = 4 := by
  have := USize.le_size; change (USize.ofNat 4).toNat = 4
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

private theorem sk_usize_rem_sub1 {rem : USize} (h0 : ¬ (rem == 0) = true) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 := by
  have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (by
    rw [beq_iff_eq, ← @USize.ofNat_toNat rem, hz]; rfl)
  have h1 : (1 : USize).toNat = 1 := by
    have := USize.le_size; change (USize.ofNat 1).toNat = 1
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hpos, by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; exact hpos), h1]⟩

public theorem indWatchCopyLoop_getElem_outside (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem.toNat * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) (k : Nat)
    (hk1 : k < (indWatchCopyLoop dstOff srcOff rem mem hsz hfitD hfitS).size)
    (hk2 : k < mem.size) (hout : k < dstOff.toNat ∨ dstOff.toNat + rem.toNat * 4 ≤ k) :
    (indWatchCopyLoop dstOff srcOff rem mem hsz hfitD hfitS)[k]'hk1 = mem[k]'hk2 := by
  unfold indWatchCopyLoop at hk1 ⊢
  by_cases h0 : (rem == 0) = true
  · simp only [dite_eq_left h0]
  · simp only [dite_eq_right h0] at hk1 ⊢
    have ⟨hpos, hsub⟩ := sk_usize_rem_sub1 h0
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have haddD : (dstOff + 4).toNat = dstOff.toNat + 4 := by
      rw [USize.toNat_add, sk_usize_four, Nat.mod_eq_of_lt (by omega)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 := by
      rw [USize.toNat_add, sk_usize_four, Nat.mod_eq_of_lt (by omega)]
    let mem1 := st4 mem dstOff (ld4 mem srcOff (by omega) hsz) (by omega) hsz
    have hms : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    have hrec := indWatchCopyLoop_getElem_outside (dstOff + 4) (srcOff + 4) (rem - 1) mem1
      (hms ▸ hsz) (by rw [haddD, hsub, hms]; omega) (by rw [haddS, hsub, hms]; omega)
      k hk1 (hms ▸ hk2) (by rw [haddD, hsub]; omega)
    have hst : mem1[k]'(hms ▸ hk2) = mem[k]'hk2 := by
      unfold mem1 st4; rw [ByteArray.getElem_usetUInt32LE]
      split
      · omega
      · rfl
    exact hrec.trans hst
termination_by rem.toNat
decreasing_by have := sk_usize_rem_sub1 h0; omega

public theorem indWatchDisj_outside {memSize : Nat} {wstk q0 endV a : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hqe : q0 ≤ endV) (ha1 : indAddr1Ok memSize.toUInt64 a = true)
    (hdisj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0) :
    a.toUSize.toNat < (indU32Addr wstk q0).toUSize.toNat ∨
    (indU32Addr wstk q0).toUSize.toNat + (endV - q0).toNat * 4 ≤ a.toUSize.toNat := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz; have hqeN : q0.toNat ≤ endV.toNat := hqe
  have haLt : a.toNat < memSize := by
    have hszN : memSize.toUInt64.toNat = memSize := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have haU : a < memSize.toUInt64 := by simpa [indAddr1Ok] using ha1
    have : a.toNat < memSize.toUInt64.toNat := haU; omega
  have haU : a.toUSize.toNat = a.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  have hqShl : (q0 <<< 2).toNat = q0.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hwLoN : (indU32Addr wstk q0).toNat = wstk.toNat + q0.toNat * 4 := by
    unfold indU32Addr; rw [UInt64.toNat_add, hqShl]; exact Nat.mod_eq_of_lt (by omega)
  have hwLoU : (indU32Addr wstk q0).toUSize.toNat = wstk.toNat + q0.toNat * 4 := by
    rw [UInt64.toNat_toUSize, hwLoN]; exact Nat.mod_eq_of_lt (by omega)
  have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat := UInt64.toNat_sub_of_le _ _ hqe
  have hwLenN : ((endV - q0) <<< 2).toNat = (endV.toNat - q0.toNat) * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq, hsubE]
    exact Nat.mod_eq_of_lt (by omega)
  rw [haU, hwLoU, hsubE]
  by_cases hlt : a.toNat < wstk.toNat + q0.toNat * 4
  · exact Or.inl hlt
  · right
    have hle : indU32Addr wstk q0 ≤ a := UInt64.le_iff_toNat_le.mpr (by rw [hwLoN]; omega)
    have hdiff : (a - indU32Addr wstk q0).toNat = a.toNat - (wstk.toNat + q0.toNat * 4) := by
      rw [UInt64.toNat_sub_of_le _ _ hle, hwLoN]
    have hdN : ((endV - q0) <<< 2).toNat ≤ (a - indU32Addr wstk q0).toNat := hdisj
    rw [hwLenN, hdiff] at hdN; omega

public theorem indWatchU32Off {memSize : Nat} {wstk endV x : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize) (hx : x ≤ endV) :
    (indU32Addr wstk x).toUSize.toNat = wstk.toNat + x.toNat * 4 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz; have hxN : x.toNat ≤ endV.toNat := hx
  have hsh : (x <<< 2).toNat = x.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (indU32Addr wstk x).toNat = wstk.toNat + x.toNat * 4 := by
    unfold indU32Addr; rw [UInt64.toNat_add, hsh]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_toUSize, hadd]; exact Nat.mod_eq_of_lt (by omega)

public theorem indWatchStoreKl_getElem_outside {wstk q0 endV w0In crefIn : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < endV) (hq1 : q0 + 1 < endV)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size)
    (k : Nat) (hk : k < mem.size)
    (hout : k < wstk.toNat + q0.toNat * 4 ∨ wstk.toNat + (q0.toNat + 2) * 4 ≤ k) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
    m2.1[k]'(m2.2.symm ▸ hk) = mem[k]'hk := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hq0N : q0.toNat < endV.toNat := hq0
  have hq1N : (q0 + 1).toNat = q0.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hu0 := indWatchU32Off hsz hfit (UInt64.le_of_lt hq0)
  have hu1 := indWatchU32Off hsz hfit (UInt64.le_of_lt hq1)
  dsimp only [indWatchStoreKl, st4]
  rw [ByteArray.getElem_usetUInt32LE]
  split
  · exfalso; rw [hu1, hq1N] at *; omega
  · rw [ByteArray.getElem_usetUInt32LE]
    split
    · exfalso; rw [hu0] at *; omega
    · rfl

public theorem indWatchStoreKl_ld4_ge {wstk q0 endV w0In crefIn idx : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < endV) (hq1 : q0 + 1 < endV) (hge : q0.toNat + 2 ≤ idx.toNat) (hlt : idx < endV)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
    ld4 m2.1 (indU32Addr wstk idx).toUSize
      (m2.2.symm ▸ indWatchAddr4_ok hfit hsz hlt) (m2.2.symm ▸ hsz) =
      ld4 mem (indU32Addr wstk idx).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz := by
  have hiU := indWatchU32Off hsz hfit (UInt64.le_of_lt hlt)
  have hltN : idx.toNat < endV.toNat := hlt
  dsimp only; unfold ld4; congr 1
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have hb : ∀ (j : Nat) (_ : j < 4),
      (indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1).1[
          (indU32Addr wstk idx).toUSize.toNat + j]'(by
        rw [(indWatchStoreKl ..).2, hiU]; omega) =
      mem[(indU32Addr wstk idx).toUSize.toNat + j]'(by rw [hiU]; omega) := fun j hj =>
    indWatchStoreKl_getElem_outside hsz hfit hq0 hq1 h0 h1 _ (by rw [hiU]; omega)
      (Or.inr (by rw [hiU]; omega))
  have hb0 := hb 0 (by decide); simp only [Nat.add_zero] at hb0
  rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

public theorem indWatchStoreKl_ld1_disj {wstk q0 endV w0In crefIn a : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < endV) (hq1 : q0 + 1 < endV) (hq2 : q0.toNat + 2 ≤ endV.toNat)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size)
    (ha1 : indAddr1Ok mem.size.toUInt64 a = true)
    (hdj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
    ld1 m2.1 a.toUSize (m2.2.symm ▸ indAddr1Ok_lt hsz ha1) =
      ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) ∧
    ((endV - (q0 + 2)) <<< 2) ≤ a - indU32Addr wstk (q0 + 2) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
  have hout := indWatchDisj_outside hsz hfit (UInt64.le_of_lt hq0) ha1 hdj
  have hu0 := indWatchU32Off hsz hfit (UInt64.le_of_lt hq0)
  have hq2N : (q0 + 2).toNat = q0.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hq2E : q0 + 2 ≤ endV := UInt64.le_iff_toNat_le.mpr (by omega)
  have haLt : a.toNat < mem.size := by
    have h1' : a < mem.size.toUInt64 := by unfold indAddr1Ok at ha1; exact decide_eq_true_eq.mp ha1
    have hms : mem.size.toUInt64.toNat = mem.size := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have : a.toNat < mem.size.toUInt64.toNat := h1'; omega
  have haU : a.toUSize.toNat = a.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · unfold ld1; congr 1
    exact indWatchStoreKl_getElem_outside hsz hfit hq0 hq1 h0 h1 _ (indAddr1Ok_lt hsz ha1)
      (by have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat :=
            UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hq0)
          rw [hu0, hsubE] at hout; rcases hout with h | h; exact Or.inl h; exact Or.inr (by omega))
  · have hwLo2 : (indU32Addr wstk (q0 + 2)).toNat = wstk.toNat + (q0.toNat + 2) * 4 := by
      unfold indU32Addr
      have hsh : ((q0 + 2) <<< 2).toNat = (q0.toNat + 2) * 4 := by
        rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, hq2N,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_add, hsh]; exact Nat.mod_eq_of_lt (by omega)
    have hlen2 : ((endV - (q0 + 2)) <<< 2).toNat = (endV.toNat - (q0.toNat + 2)) * 4 := by
      have hsub : (endV - (q0 + 2)).toNat = endV.toNat - (q0.toNat + 2) := by
        rw [UInt64.toNat_sub_of_le _ _ hq2E, hq2N]
      rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, hsub,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.le_iff_toNat_le, hlen2]
    have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hq0)
    rw [hu0, haU, hsubE] at hout
    rcases hout with hltA | hgeA
    · have hsubA : (a - indU32Addr wstk (q0 + 2)).toNat =
          2 ^ 64 - (wstk.toNat + (q0.toNat + 2) * 4) + a.toNat := by
        rw [UInt64.toNat_sub, hwLo2]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsubA]; omega
    · have hsubA : (a - indU32Addr wstk (q0 + 2)).toNat =
          a.toNat - (wstk.toNat + (q0.toNat + 2) * 4) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hwLo2]; omega)), hwLo2]
      rw [hsubA]; omega

public theorem indWatchSkipScanFast_mem2_eq
    {wstk vals q0 p0 endV binMask litMask w0In crefIn : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hszEq : mem.usize.toUInt64 = mem.size.toUInt64)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < p0) (hq1 : q0 + 1 < p0) (hpE : p0 ≤ endV)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size) :
    ∀ (k : Nat) (p : UInt64) (_ : p0 ≤ p) (_ : endV.toNat - p.toNat ≤ k),
      let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
      let pF := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p
      pF ≠ 0xffffffffffffffff →
      pF = indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2) endV
        binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
        (ind_usize_toUInt64 (m2.2.symm ▸ hsz)) (m2.2.symm ▸ hfit) p ∧
      (∀ (hltF : pF < endV),
        let wF := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
        ((wF &&& binMask) != 0) = true →
        ((endV - q0) <<< 2) ≤ (vals + (wF &&& litMask)) - indU32Addr wstk q0) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hklB := indWatchKl_bounds hsz hfit hq0 hq1 hpE
  have hq0N : q0.toNat < p0.toNat := hq0
  have hq1N : (q0 + 1).toNat < p0.toNat := hq1
  have hpEN : p0.toNat ≤ endV.toNat := hpE
  have hq2LeP0 : q0.toNat + 2 ≤ p0.toNat := by
    have : (q0 + 1).toNat = q0.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    omega
  let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
  have hm2SzU : m2.1.usize.toUInt64 = mem.usize.toUInt64 := by
    simp [ByteArray.usize, m2.2]
  intro k
  induction k with
  | zero =>
    intro p hp0 hk; dsimp only; intro hne
    have hnotLt : ¬ p < endV := fun h => by have : p.toNat < endV.toNat := h; omega
    have hl : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p = p := by
      conv => lhs; unfold indWatchSkipScanFast; simp only [hnotLt, ↓reduceDIte]
    have hr : indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
        endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
        (ind_usize_toUInt64 (m2.2.symm ▸ hsz)) (m2.2.symm ▸ hfit) p = p := by
      conv => lhs; unfold indWatchSkipScanFast; simp only [hnotLt, ↓reduceDIte]
    exact ⟨hl.trans hr.symm, fun hltF => absurd (hl ▸ hltF) hnotLt⟩
  | succ k ih =>
    intro p hp0 hk; dsimp only; intro hne
    by_cases hlt : p < endV
    · have hltN : p.toNat < endV.toNat := hlt
      have hp0N : p0.toNat ≤ p.toNat := hp0
      have hwEq : ld4 m2.1 (indU32Addr wstk p).toUSize (m2.2.symm ▸ indWatchAddr4_ok hfit hsz hlt)
          (m2.2.symm ▸ hsz) =
          ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz :=
        indWatchStoreKl_ld4_ge hsz hfit hklB.1 hklB.2.1 (by omega) hlt h0 h1
      have hUnfL : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
          binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p =
          (if (ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz &&&
              binMask) != 0 then
            if h1' : indAddr1Ok mem.usize.toUInt64 (vals + (ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz &&& litMask)) &&
                (!true || ((endV - q0) <<< 2) ≤ (vals + (ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz &&& litMask)) - indU32Addr wstk q0) then
              if ld1 mem (vals + (ld4 mem (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok hfit hsz hlt) hsz &&& litMask)).toUSize
                  (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
                  binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit (p + 1)
              else p
            else 0xffffffffffffffff
          else if hlt1 : p + 1 < endV then
            if h1' : indAddr1Ok mem.usize.toUInt64 (vals + ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz) &&
                (!true || ((endV - q0) <<< 2) ≤ (vals + ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz) - indU32Addr wstk q0) then
              if ld1 mem (vals + ld4 mem (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok hfit hsz hlt) hsz).toUSize
                  (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
                  binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit (p + 2)
              else p
            else 0xffffffffffffffff
          else 0xffffffffffffffff) := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      have hszEq2 : m2.1.usize.toUInt64 = m2.1.size.toUInt64 := ind_usize_toUInt64 (m2.2.symm ▸ hsz)
      have hUnfR : indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2))
          ((endV - (q0 + 2)) <<< 2)
          endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
          hszEq2 (m2.2.symm ▸ hfit) p =
          (if (ld4 m2.1 (indU32Addr wstk p).toUSize
              (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
              binMask) != 0 then
            if h1' : indAddr1Ok m2.1.usize.toUInt64 (vals + (ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
                litMask)) &&
                (!(q0 + 2 < p0) || ((endV - (q0 + 2)) <<< 2) ≤ (vals +
                  (ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
                litMask)) - indU32Addr wstk (q0 + 2)) then
              if ld1 m2.1 (vals + (ld4 m2.1 (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
                  litMask)).toUSize
                  (indAddr1Ok_lt (m2.2.symm ▸ hsz)
                    (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
                  endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
                  hszEq2 (m2.2.symm ▸ hfit) (p + 1)
              else p
            else 0xffffffffffffffff
          else if hlt1 : p + 1 < endV then
            if h1' : indAddr1Ok m2.1.usize.toUInt64 (vals + ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz)) &&
                (!(q0 + 2 < p0) || ((endV - (q0 + 2)) <<< 2) ≤ (vals +
                  ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz)) -
                indU32Addr wstk (q0 + 2)) then
              if ld1 m2.1 (vals + ld4 m2.1 (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt)
                  (m2.2.symm ▸ hsz)).toUSize
                  (indAddr1Ok_lt (m2.2.symm ▸ hsz)
                    (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
                  endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
                  hszEq2 (m2.2.symm ▸ hfit) (p + 2)
              else p
            else 0xffffffffffffffff
          else 0xffffffffffffffff) := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      rw [hwEq] at hUnfR
      let w0 := ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
      by_cases hbin : ((w0 &&& binMask) != 0) = true
      · rw [ite_eq_left hbin] at hUnfL hUnfR
        let a := vals + (w0 &&& litMask)
        by_cases h1L : (indAddr1Ok mem.usize.toUInt64 a &&
            (!true || ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0)) = true
        · rw [dite_eq_left h1L] at hUnfL
          have h1P := Bool.and_eq_true .. |>.mp h1L
          have ha1 : indAddr1Ok mem.size.toUInt64 a = true := hszEq ▸ h1P.1
          have hdj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0 := by simpa using h1P.2
          have ⟨hld1Eq, hdj2⟩ := indWatchStoreKl_ld1_disj (w0In := w0In) (crefIn := crefIn)
            hsz hfit hklB.1 hklB.2.1 (by omega) h0 h1 ha1 hdj
          have h1R : (indAddr1Ok m2.1.usize.toUInt64 a &&
              (!(q0 + 2 < p0) ||
                ((endV - (q0 + 2)) <<< 2) ≤ a - indU32Addr wstk (q0 + 2))) = true := by
            rw [hm2SzU]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨h1P.1, Or.inr hdj2⟩
          rw [dite_eq_left h1R] at hUnfR
          have hbvEq : ld1 m2.1 a.toUSize
              (indAddr1Ok_lt (m2.2.symm ▸ hsz) (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1R).1)) =
              ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) := hld1Eq
          rw [hbvEq] at hUnfR
          by_cases hsat : ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) - 1 < 0x7f
          · rw [ite_eq_left hsat] at hUnfL hUnfR
            have hp1N : (p + 1).toNat = p.toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
              exact Nat.mod_eq_of_lt (by omega)
            have hrec := ih (p + 1) (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) (hUnfL ▸ hne)
            rw [hUnfL, hUnfR]; exact hrec
          · rw [ite_eq_right hsat] at hUnfL hUnfR
            rw [hUnfL, hUnfR]; exact ⟨rfl, fun _ _ => hdj⟩
        · rw [dite_eq_right h1L] at hUnfL; exact absurd hUnfL hne
      · rw [ite_eq_right hbin] at hUnfL hUnfR
        by_cases hlt1 : p + 1 < endV
        · rw [dite_eq_left hlt1] at hUnfL hUnfR
          let a := vals + w0
          by_cases h1L : (indAddr1Ok mem.usize.toUInt64 a &&
              (!true || ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0)) = true
          · rw [dite_eq_left h1L] at hUnfL
            have h1P := Bool.and_eq_true .. |>.mp h1L
            have ha1 : indAddr1Ok mem.size.toUInt64 a = true := hszEq ▸ h1P.1
            have hdj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0 := by simpa using h1P.2
            have ⟨hld1Eq, hdj2⟩ := indWatchStoreKl_ld1_disj (w0In := w0In) (crefIn := crefIn)
              hsz hfit hklB.1 hklB.2.1 (by omega) h0 h1 ha1 hdj
            have h1R : (indAddr1Ok m2.1.usize.toUInt64 a &&
                (!(q0 + 2 < p0) ||
                  ((endV - (q0 + 2)) <<< 2) ≤ a - indU32Addr wstk (q0 + 2))) = true := by
              rw [hm2SzU]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨h1P.1, Or.inr hdj2⟩
            rw [dite_eq_left h1R] at hUnfR
            have hlvEq : ld1 m2.1 a.toUSize
                (indAddr1Ok_lt (m2.2.symm ▸ hsz) (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1R).1)) =
                ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) := hld1Eq
            rw [hlvEq] at hUnfR
            by_cases hsat : ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) - 1 < 0x7f
            · rw [ite_eq_left hsat] at hUnfL hUnfR
              have hp2N : (p + 2).toNat = p.toNat + 2 := by
                rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hrec := ih (p + 2) (UInt64.le_iff_toNat_le.mpr (by omega))
                (by omega) (hUnfL ▸ hne)
              rw [hUnfL, hUnfR]; exact hrec
            · rw [ite_eq_right hsat] at hUnfL hUnfR
              rw [hUnfL, hUnfR]; exact ⟨rfl, fun _ h => absurd h hbin⟩
          · rw [dite_eq_right h1L] at hUnfL; exact absurd hUnfL hne
        · rw [dite_eq_right hlt1] at hUnfL; exact absurd hUnfL hne
    · have hl : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
          binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p = p := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      have hr : indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
          endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
          (ind_usize_toUInt64 (m2.2.symm ▸ hsz)) (m2.2.symm ▸ hfit) p = p := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      exact ⟨hl.trans hr.symm, fun hltF => absurd (hl ▸ hltF) hlt⟩

public theorem indSlotNotIn_getElem {s : Slot} {xs : List Slot}
    (h : indSlotNotIn s xs = true) {j : Nat} (hj : j < xs.length) : s ≠ xs[j] := by
  induction xs generalizing j with
  | nil => cases hj
  | cons y ys ih =>
    simp only [indSlotNotIn, List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    cases j with
    | zero => exact h.1.symm
    | succ j' => exact ih (by simpa [indSlotNotIn] using h.2) (Nat.lt_of_succ_lt_succ hj)

public theorem indSlotsAllDistinct_ne {xs : List Slot} (h : indSlotsAllDistinct xs = true)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) : xs[i] ≠ xs[j] := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons y ys ih =>
    unfold indSlotsAllDistinct at h; have hP := Bool.and_eq_true .. |>.mp h
    cases i with
    | zero => cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact indSlotNotIn_getElem hP.1 (Nat.lt_of_succ_lt_succ hj)
    | succ i' => cases j with
      | zero => exact (indSlotNotIn_getElem hP.1 (Nat.lt_of_succ_lt_succ hi)).symm
      | succ j' => exact ih hP.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

public theorem indWatchPQ_step {memSize : Nat} {wstk q0 p0 p q endV : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hqp0 : q0 ≤ p0) (hp0 : p0 ≤ p) (hlt : p < endV) (hqEq : q = q0 + (p - p0)) :
    (p + 1).toNat = p.toNat + 1 ∧ q < endV ∧ p0 ≤ p + 1 ∧ p + 1 ≤ endV ∧
      q + 1 = q0 + (p + 1 - p0) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have : q0.toNat ≤ p0.toNat := hqp0
  have : p0.toNat ≤ p.toNat := hp0; have : p.toNat < endV.toNat := hlt
  have hp1 : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hsub0 : (p - p0).toNat = p.toNat - p0.toNat := UInt64.toNat_sub_of_le _ _ hp0
  have hqN : q.toNat = q0.toNat + (p.toNat - p0.toNat) := by
    rw [hqEq, UInt64.toNat_add, hsub0]; exact Nat.mod_eq_of_lt (by omega)
  have hp01 : p0 ≤ p + 1 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub1 : (p + 1 - p0).toNat = p.toNat + 1 - p0.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hp01, hp1]
  refine ⟨hp1, UInt64.lt_iff_toNat_lt.mpr (by omega), hp01, UInt64.le_iff_toNat_le.mpr (by omega),
    UInt64.toNat.inj ?_⟩
  rw [UInt64.toNat_add, hqN, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_add, hsub1, Nat.mod_eq_of_lt (by omega)]; omega

end LeanQbe.T.FastInterp
