/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocEnvLemmas

/-!
# Pointer Arithmetic, Masking, and Comparison Soundness (`RelocCmpLemmas`)

Proves soundness of `checkAddPtrScal`, `checkAndPtrMask` (Ext-4 `2^k ∣ δ` low-bit extract and
high-bit alignment masking), and `checkCmpBits` (scalar bounds, canonical wrap guards, Ext-1
nullable checks, and bounded pointer orderings with `strictInReg` / `ptrGeLo` branch refinements).
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-! ## 1. `checkAddPtrScal_sound` -/

theorem checkAddPtrScal_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {ka kb kres : RKind}
    (hchk : checkAddPtrScal cfg ka kb = some kres)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂) :
    ValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₂) := by
  have hof : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  unfold checkAddPtrScal at hchk
  split at hchk
  · next r lo hi step a b st =>
    rcases ha with ⟨_, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
    rcases hb with ⟨rfl, ha_le, hb_le, hbdvd⟩
    by_cases hr : r < cfg.numRegions
    · simp only [hr, ↓reduceIte] at hchk
      by_cases hmax : hi + b ≤ maxHdrOff cfg r
      · simp only [hmax, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        have hmax_le : maxHdrOff cfg r ≤ ρ₁.size r + relocSlack := by
          unfold maxHdrOff
          cases hst : cfg.struct? r with
          | none => dsimp only; omega
          | some sd =>
            dsimp only
            have := hg.valid₁.structSize r hr sd hst
            omega
        have hdvd_g : Nat.gcd step st ∣ (off + b₁.toNat - (lo + a)) := by
          have heq : off + b₁.toNat - (lo + a) = (off - lo) + (b₁.toNat - a) := by omega
          rw [heq]
          exact Nat.dvd_add
            (Nat.dvd_trans (Nat.gcd_dvd_left step st) hdvd)
            (Nat.dvd_trans (Nat.gcd_dvd_right step st) hbdvd)
        refine ⟨hr, off + b₁.toNat, by omega, by omega, hdvd_g, by omega, ?_, ?_⟩
        · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
        · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
      · simp only [hmax, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        refine ⟨hr, ?_⟩
        rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
    · simp only [hr, ↓reduceIte] at hchk; cases hchk
  · next r r' lo_c =>
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨hr, rfl⟩; cases hchk
      rcases ha with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
      rcases hb with ⟨rfl, _, hlo_c, hhi_c⟩
      have hoff0' : off = 0 := by omega
      subst hoff0'
      refine ⟨hr, Nat.zero_le _, b₁.toNat, hlo_c, by omega, ?_, ?_⟩
      · simp only [BitVec.add_zero, hof]
      · simp only [BitVec.add_zero, hof]
    · cases hchk
  · split at hchk
    · next hr =>
      cases hchk
      rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
      rcases hb with ⟨rfl, _⟩
      refine ⟨hr, ?_⟩
      rw [← bv64_shift_add (ρ₁.base _) (ρ₂.base _) (BitVec.ofNat 64 off)]; ac_rfl
    · cases hchk
  · next r lo hi _ =>
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hoff, rfl, rfl⟩
      rcases hb with ⟨rfl, hlo, hhi, _⟩
      split at hchk
      · next hle1 =>
        cases hchk
        refine ⟨hr, Nat.zero_le _, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
        · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
        · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
      · split at hchk
        · next hsl =>
          cases hchk
          refine ⟨hr, hsl, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
          · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
          · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
        · cases hchk
          refine ⟨hr, ?_⟩
          rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
    · cases hchk
  · next r lo sl a b _ =>
    split at hchk
    · next hr =>
      rcases ha with ⟨_, hsl, off, hlo, hhi, rfl, rfl⟩
      rcases hb with ⟨rfl, ha_le, hb_le, _⟩
      split at hchk
      · next hsl' =>
        cases hchk
        refine ⟨hr, hsl', off + b₁.toNat, by omega, by omega, ?_, ?_⟩
        · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
        · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
      · cases hchk
        refine ⟨hr, ?_⟩
        rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
    · cases hchk
  · next r bnd _ =>
    split at hchk
    · next hr =>
      cases hchk
      have ha_u := PtrBndRel.le_sound (pb₂ := .unbnd) rfl ha
      rcases hb with ⟨rfl, _⟩
      rw [ha_u.2]; exact ⟨hr, by ac_rfl⟩
    · cases hchk
  · next r _ _ =>
    split at hchk
    · next hr =>
      cases hchk
      rcases hb with ⟨rfl, _⟩
      rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl rfl⟩
      · refine ⟨hr, Or.inr ?_⟩
        rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
    · cases hchk
  · next r _ =>
    split at hchk
    · next hr =>
      cases hchk
      rcases hb with ⟨rfl, _⟩
      rcases ha with ⟨_, rfl | rfl⟩
      · exact ⟨hr, Or.inl rfl⟩
      · exact ⟨hr, Or.inr (by ac_rfl)⟩
    · cases hchk
  · cases hchk

/-! ## 2. `checkAndPtrMask_sound` (Ext-4 Low-Bit Extract & Alignment Masking) -/

theorem checkAndPtrMask_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {kp kres : RKind} {m : Nat}
    (hchk : checkAndPtrMask cfg kp m = some kres)
    {p₁ p₂ mv : BitVec 64}
    (hp : ValRel cfg ρ₁ ρ₂ kp i64 p₁ p₂) (hmv : mv.toNat = m) :
    ValRel cfg ρ₁ ρ₂ kres i64 (p₁ &&& mv) (p₂ &&& mv) := by
  have hmv_eq : mv = BitVec.ofNat 64 m := by
    rw [← hmv]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mv.isLt])
  have hbase_and : ∀ {r : RegionId} (hr : r < cfg.numRegions) {k : Nat}
      (hk : k ≤ cfg.alignLog2 r) {off : Nat} (hoff : off ≤ ρ₁.size r + relocSlack),
      ((ρ₁.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = off % 2 ^ k ∧
      (ρ₁.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1)) =
        ρ₁.base r + BitVec.ofNat 64 (off - off % 2 ^ k) ∧
      (ρ₂.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1)) =
        ρ₂.base r + BitVec.ofNat 64 (off - off % 2 ^ k) := by
    intro r hr k hk off hoff
    have hab := hg.valid₁.alignBound r hr
    have hk64 : k ≤ 64 := by omega
    have hfits1 := hg.valid₁.fits r hr
    have hfits2 := hg.valid₂.fits r hr
    have hsz := hg.sameSize r hr
    have hoff_lt64 : off < 2 ^ 64 := by omega
    have hpow_le : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk64
    have hmod_le : off % 2 ^ k ≤ off := Nat.mod_le _ _
    have hdvd1 : 2 ^ k ∣ (ρ₁.base r).toNat :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (hg.valid₁.aligned r hr)
    have hdvd2 : 2 ^ k ∣ (ρ₂.base r).toNat :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (hg.valid₂.aligned r hr)
    have hlow1 : ((ρ₁.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat =
        off % 2 ^ k := by
      have hsum1 : (ρ₁.base r).toNat + off < 2 ^ 64 := by omega
      rw [bv64_toNat_and_lowMask _ hk64, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hoff_lt64, Nat.mod_eq_of_lt hsum1]
      rcases hdvd1 with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod]
    have hlow2 : ((ρ₂.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat =
        off % 2 ^ k := by
      have hsum2 : (ρ₂.base r).toNat + off < 2 ^ 64 := by omega
      rw [bv64_toNat_and_lowMask _ hk64, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hoff_lt64, Nat.mod_eq_of_lt hsum2]
      rcases hdvd2 with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod]
    have hmk : ∀ (b : BitVec 64),
        ((b + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = off % 2 ^ k →
        (b + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1)) =
          b + BitVec.ofNat 64 (off - off % 2 ^ k) := by
      intro b hlb
      rw [bv64_and_highAlign_eq_sub_lowMask _ hk64]
      have hmod_lt : off % 2 ^ k < 2 ^ 64 := by omega
      have hlv : (b + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 (off % 2 ^ k) := by
        apply BitVec.eq_of_toNat_eq
        rw [hlb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
      rw [hlv]
      have hsplit : BitVec.ofNat 64 off =
          BitVec.ofNat 64 (off - off % 2 ^ k) + BitVec.ofNat 64 (off % 2 ^ k) := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hmod_le]
      rw [hsplit, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    exact ⟨hlow1, hmk (ρ₁.base r) hlow1, hmk (ρ₂.base r) hlow2⟩
  cases kp with
  | hdr r lo hi step =>
    dsimp only [checkAndPtrMask] at hchk
    split at hchk
    · next hr =>
      have hab := hg.valid₁.alignBound r hr
      rcases hp with ⟨_, off, hlo, hhi, _, hoff_sl, rfl, rfl⟩
      cases hfl : findLowMaskLog2 m (cfg.alignLog2 r) with
      | some k =>
        rw [hfl] at hchk; dsimp only at hchk
        obtain ⟨hk, hm_eq⟩ := findLowMaskLog2_sound hfl
        have hdvd_d := hg.align_dvd_delta hr hk
        have heq_and : (ρ₂.base r + BitVec.ofNat 64 off) &&& mv =
            (ρ₁.base r + BitVec.ofNat 64 off) &&& mv := by
          rw [hmv_eq, hm_eq, ← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
          exact bv64_and_lowMask_add_dvd _ _ (by omega) hdvd_d
        have hnat := (hbase_and hr hk hoff_sl).1
        rw [← hm_eq, ← hmv_eq] at hnat
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          cases hchk
          have hoff_eq : off = lo := by omega
          have h0 : ((ρ₁.base r + BitVec.ofNat 64 off) &&& mv).toNat = 0 := by
            rw [hnat, hoff_eq, hcond.2]
          exact ⟨heq_and.symm, by omega, by omega, by rw [h0]; exact Nat.dvd_refl 0⟩
        · cases hchk
          have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
          have hlt : off % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
          exact ⟨heq_and.symm, Nat.zero_le _, by omega, Nat.one_dvd _⟩
      | none =>
        rw [hfl] at hchk; dsimp only at hchk
        cases hfh : findHighAlignLog2 m (cfg.alignLog2 r) with
        | none => rw [hfh] at hchk; cases hchk
        | some k =>
          rw [hfh] at hchk; dsimp only at hchk
          obtain ⟨hk, hm_eq⟩ := findHighAlignLog2_sound hfh
          obtain ⟨_, hh1, hh2⟩ := hbase_and hr hk hoff_sl
          rw [← hm_eq, ← hmv_eq] at hh1 hh2
          have hmono := sub_mod_mono (p := 2 ^ k) hlo
          split at hchk
          · next heq =>
            simp only [beq_iff_eq] at heq; cases hchk
            have hoff_eq : off = lo := by omega
            subst hoff_eq
            exact ⟨hr, off - off % 2 ^ k, Nat.le_refl _, Nat.le_refl _, by simp,
              by omega, hh1, hh2⟩
          · cases hchk
            exact ⟨hr, off - off % 2 ^ k, hmono, by omega, Nat.one_dvd _, by omega, hh1, hh2⟩
    · cases hchk
  | ptr r bnd =>
    dsimp only [checkAndPtrMask] at hchk
    split at hchk
    · next hr =>
      have hab := hg.valid₁.alignBound r hr
      cases hfl : findLowMaskLog2 m (cfg.alignLog2 r) with
      | some k =>
        rw [hfl] at hchk; cases hchk
        obtain ⟨hk, hm_eq⟩ := findLowMaskLog2_sound hfl
        have hdvd_d := hg.align_dvd_delta hr hk
        have hp2_eq : p₂ = p₁ + ρ₁.delta ρ₂ r :=
          (PtrBndRel.le_sound (pb₂ := .unbnd) rfl hp).2
        have heq_and : p₂ &&& mv = p₁ &&& mv := by
          rw [hp2_eq, hmv_eq, hm_eq]
          exact bv64_and_lowMask_add_dvd p₁ (ρ₁.delta ρ₂ r) (by omega) hdvd_d
        have htoNat : (p₁ &&& mv).toNat = p₁.toNat % 2 ^ k := by
          rw [hmv_eq, hm_eq]; exact bv64_toNat_and_lowMask p₁ (by omega)
        have hlt : p₁.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        exact ⟨heq_and.symm, Nat.zero_le _, by omega, Nat.one_dvd _⟩
      | none =>
        rw [hfl] at hchk; dsimp only at hchk
        cases hfh : findHighAlignLog2 m (cfg.alignLog2 r) with
        | none => rw [hfh] at hchk; cases hchk
        | some k =>
          rw [hfh] at hchk; dsimp only at hchk
          obtain ⟨hk, hm_eq⟩ := findHighAlignLog2_sound hfh
          have hdvd_d := hg.align_dvd_delta hr hk
          cases bnd with
          | unbnd =>
            cases hchk
            rcases hp with ⟨_, rfl⟩
            refine ⟨hr, ?_⟩
            rw [hmv_eq, hm_eq]
            exact bv64_and_highAlign_add_dvd p₁ (ρ₁.delta ρ₂ r) (by omega) hdvd_d
          | strictInReg =>
            cases hchk
            rcases hp with ⟨_, off, hoff, rfl, rfl⟩
            obtain ⟨_, hh1, hh2⟩ := hbase_and hr hk (off := off) (by omega)
            rw [← hm_eq, ← hmv_eq] at hh1 hh2
            exact ⟨hr, off - off % 2 ^ k, by omega, hh1, hh2⟩
          | bnd lo sl =>
            dsimp only at hchk
            rcases hp with ⟨_, hsl, off, hlo, hhi, rfl, rfl⟩
            split at hchk
            · next hsl' =>
              cases hchk
              obtain ⟨_, hh1, hh2⟩ := hbase_and hr hk (off := off) (by omega)
              rw [← hm_eq, ← hmv_eq] at hh1 hh2
              exact ⟨hr, hsl', off - off % 2 ^ k, sub_mod_mono hlo, by omega, hh1, hh2⟩
            · next hnot => exact absurd hsl hnot
    · cases hchk
  | scal _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

/-! ## 3. Pointer-Region Extractors and Comparison Helpers -/

theorem boundedPtrRegion?_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k : RKind}
    {r : RegionId} (h : boundedPtrRegion? k = some r) {v₁ v₂ : BitVec 64}
    (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    r < cfg.numRegions ∧ ∃ off ≤ ρ₁.size r + relocSlack,
      v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' b =>
    cases b with
    | unbnd => cases h
    | strictInReg =>
      cases h; rcases hv with ⟨hr, off, hoff, rfl, rfl⟩
      exact ⟨hr, off, by omega, rfl, rfl⟩
    | bnd lo sl =>
      dsimp only [boundedPtrRegion?] at h
      split at h
      · cases h; rcases hv with ⟨hr, hsl, off, _, hoff, rfl, rfl⟩
        exact ⟨hr, off, by omega, rfl, rfl⟩
      · cases h
  | hdr r' lo hi st =>
    cases h; rcases hv with ⟨hr, off, _, _, _, hsl, rfl, rfl⟩
    exact ⟨hr, off, hsl, rfl, rfl⟩
  | scal _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases h

theorem isInRegKind_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId} {k : RKind}
    (h : isInRegKind r k = true) {v₁ v₂ : BitVec 64} (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    ∃ off ≤ ρ₁.size r,
      v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' b =>
    cases b with
    | unbnd => cases h
    | strictInReg =>
      simp only [isInRegKind, beq_iff_eq] at h; subst h
      rcases hv with ⟨_, off, hoff, rfl, rfl⟩; exact ⟨off, by omega, rfl, rfl⟩
    | bnd lo sl =>
      cases sl with
      | zero =>
        simp only [isInRegKind, beq_iff_eq] at h; subst h
        rcases hv with ⟨_, _, off, _, hoff, rfl, rfl⟩; exact ⟨off, by omega, rfl, rfl⟩
      | succ _ => cases h
  | hdr r' lo hi st =>
    cases hi with
    | zero =>
      simp only [isInRegKind, beq_iff_eq] at h; subst h
      rcases hv with ⟨_, off, _, hoff, _, _, rfl, rfl⟩; exact ⟨off, by omega, rfl, rfl⟩
    | succ _ => cases h
  | scal _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases h

theorem ptrLoOff?_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId} {k : RKind}
    {lo : Nat} (h : ptrLoOff? r k = some lo) {v₁ v₂ : BitVec 64}
    (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    ∃ off ≤ ρ₁.size r + relocSlack, lo ≤ off ∧
      v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' b =>
    cases b with
    | bnd lo' sl =>
      dsimp only [ptrLoOff?] at h
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq; cases h
        rcases hv with ⟨_, hsl, off, hlo, hoff, rfl, rfl⟩
        exact ⟨off, by omega, hlo, rfl, rfl⟩
      · cases h
    | unbnd | strictInReg => cases h
  | hdr r' lo' hi st =>
    dsimp only [ptrLoOff?] at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq; subst heq; cases h
      rcases hv with ⟨_, off, hlo, _, _, hsl, rfl, rfl⟩
      exact ⟨off, hsl, hlo, rfl, rfl⟩
    · cases h
  | scal _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases h

theorem ptrRegion?_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k : RKind} {r : RegionId}
    (h : ptrRegion? k = some r) {v₁ v₂ : BitVec 64} (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    r < cfg.numRegions ∧ v₂ = v₁ + ρ₁.delta ρ₂ r := by
  cases k with
  | ptr r' b =>
    cases h; exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl hv
  | hdr r' _ _ _ =>
    cases h
    rcases hv with ⟨hr, off, _, _, _, _, rfl, rfl⟩
    exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
  | scal _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases h

private theorem bv_ult_eq_decide {n : Nat} (a b : BitVec n) :
    a.ult b = decide (a.toNat < b.toNat) := by
  cases h : a.ult b
  · symm; rw [decide_eq_false_iff_not]
    intro hlt; have := (BitVec.ult_iff_toNat_lt).mpr hlt; rw [h] at this; cases this
  · symm; rw [decide_eq_true_iff]; exact (BitVec.ult_iff_toNat_lt).mp h

private theorem bv_ule_eq_decide {n : Nat} (a b : BitVec n) :
    a.ule b = decide (a.toNat ≤ b.toNat) := by
  cases h : a.ule b
  · symm; rw [decide_eq_false_iff_not]
    intro hle; have := (BitVec.ule_iff_toNat_le).mpr hle; rw [h] at this; cases this
  · symm; rw [decide_eq_true_iff]; exact (BitVec.ule_iff_toNat_le).mp h

private theorem scalCmpRefs_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {n : Nat} {o : CmpOp} {lvl c : Nat}
    {a b : BitVec n} (hlvl : lvl < nv)
    (hl1 : lookupLvl vs₁ nv (.bits n) lvl = some a)
    (hb : b.toNat = c) :
    (o.evalBits a b = true → ∀ ref ∈ (scalCmpRefs o lvl c).1,
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits a b = false → ∀ ref ∈ (scalCmpRefs o lvl c).2,
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  have huniq : ∀ m (v₁ v₂ : BitVec m), lookupLvl vs₁ nv (.bits m) lvl = some v₁ →
      lookupLvl vs₂ nv (.bits m) lvl = some v₂ → v₁.toNat = a.toNat := by
    intro m v₁ v₂ hv1 _
    unfold lookupLvl lookupV at hl1 hv1
    cases hg : listGet? vs₁ (nv - 1 - lvl) with
    | none => rw [hg] at hl1; cases hl1
    | some s =>
      rcases s with ⟨ts, vs⟩
      rw [hg] at hl1 hv1
      obtain ⟨h1, hx1⟩ := castTy_eq_some_iff.mp hl1
      obtain ⟨h2, hx2⟩ := castTy_eq_some_iff.mp hv1
      subst h1; cases h2; subst hx1; subst hx2; rfl
  cases o with
  | ult =>
    simp only [scalCmpRefs, CmpOp.evalBits, bv_ult_eq_decide, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · intro hlt ref href
      split at href
      · simp only [List.mem_singleton] at href; subst href
        exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
      · cases href
    · intro hge ref href
      simp only [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | ule =>
    simp only [scalCmpRefs, CmpOp.evalBits, bv_ule_eq_decide, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · intro hle ref href
      simp only [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · intro hgt ref href
      simp only [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | ugt =>
    simp only [scalCmpRefs, CmpOp.evalBits, bv_ult_eq_decide, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · intro hgt ref href
      simp only [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · intro hle ref href
      simp only [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | uge =>
    simp only [scalCmpRefs, CmpOp.evalBits, bv_ule_eq_decide, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · intro hge ref href
      simp only [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · intro hlt ref href
      split at href
      · simp only [List.mem_singleton] at href; subst href
        exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
      · cases href
  | eq =>
    simp only [scalCmpRefs, CmpOp.evalBits, decide_eq_true_eq]
    constructor
    · intro heq ref href
      subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at href
      rcases href with rfl | rfl
      · exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
      · exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · intro _ _ h; cases h
  | ne | slt | sle | sgt | sge =>
    simp only [scalCmpRefs]
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem swapCmpOp_evalBits {n : Nat} (o : CmpOp) (a b : BitVec n) :
    (swapCmpOp o).evalBits b a = o.evalBits a b := by
  cases o <;> simp [swapCmpOp, CmpOp.evalBits, eq_comm]

private def isUnsignedOrEq : CmpOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

private theorem wrapLimit_cmp_const {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {o : CmpOp}
    (hu : isUnsignedOrEq o = true)
    {r : RegionId} (hr : r < cfg.numRegions) {x : BitVec 64}
    (hx : x.toNat < ρ₁.size r + relocSlack) :
    o.evalBits (BitVec.allOnes 64 - ρ₁.base r) x =
      o.evalBits (BitVec.allOnes 64 - ρ₂.base r) x := by
  have hlt1 : x.toNat < (BitVec.allOnes 64 - ρ₁.base r).toNat := by
    have hfits := hg.valid₁.fits r hr
    have hsub : (BitVec.allOnes 64 - ρ₁.base r).toNat = 2 ^ 64 - 1 - (ρ₁.base r).toNat := by
      have h1 : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
      have h2 := (ρ₁.base r).isLt
      rw [BitVec.toNat_sub, h1]; omega
    omega
  have hlt2 : x.toNat < (BitVec.allOnes 64 - ρ₂.base r).toNat := by
    have hfits := hg.valid₂.fits r hr
    have hsz := hg.sameSize r hr
    have hsub : (BitVec.allOnes 64 - ρ₂.base r).toNat = 2 ^ 64 - 1 - (ρ₂.base r).toNat := by
      have h1 : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
      have h2 := (ρ₂.base r).isLt
      rw [BitVec.toNat_sub, h1]; omega
    omega
  cases o with
  | eq =>
    have h1 : BitVec.allOnes 64 - ρ₁.base r ≠ x := fun h => by rw [h] at hlt1; omega
    have h2 : BitVec.allOnes 64 - ρ₂.base r ≠ x := fun h => by rw [h] at hlt2; omega
    simp only [CmpOp.evalBits, decide_eq_false h1, decide_eq_false h2]
  | ne =>
    have h1 : BitVec.allOnes 64 - ρ₁.base r ≠ x := fun h => by rw [h] at hlt1; omega
    have h2 : BitVec.allOnes 64 - ρ₂.base r ≠ x := fun h => by rw [h] at hlt2; omega
    simp only [CmpOp.evalBits, decide_eq_true h1, decide_eq_true h2]
  | ult =>
    simp only [CmpOp.evalBits, bv_ult_eq_decide]
    have h1 : ¬ ((BitVec.allOnes 64 - ρ₁.base r).toNat < x.toNat) := by omega
    have h2 : ¬ ((BitVec.allOnes 64 - ρ₂.base r).toNat < x.toNat) := by omega
    simp only [decide_eq_false h1, decide_eq_false h2]
  | ule =>
    simp only [CmpOp.evalBits, bv_ule_eq_decide]
    have h1 : ¬ ((BitVec.allOnes 64 - ρ₁.base r).toNat ≤ x.toNat) := by omega
    have h2 : ¬ ((BitVec.allOnes 64 - ρ₂.base r).toNat ≤ x.toNat) := by omega
    simp only [decide_eq_false h1, decide_eq_false h2]
  | ugt =>
    simp only [CmpOp.evalBits, bv_ult_eq_decide, decide_eq_true hlt1, decide_eq_true hlt2]
  | uge =>
    simp only [CmpOp.evalBits, bv_ule_eq_decide]
    have h1 : x.toNat ≤ (BitVec.allOnes 64 - ρ₁.base r).toNat := by omega
    have h2 : x.toNat ≤ (BitVec.allOnes 64 - ρ₂.base r).toNat := by omega
    simp only [decide_eq_true h1, decide_eq_true h2]
  | slt | sle | sgt | sge => cases hu

/-! ## 4. Factored `checkCmpBits_sound` -/

private theorem checkCmpBits_scal_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {n : Nat} {o : CmpOp} {la lb : Option Nat}
    {sa sb : ScalInfo} {vi : VarInfo}
    (hchk : checkCmpBits cfg n o la lb (.scal sa) (.scal sb) = some vi)
    {a₁ a₂ b₁ b₂ : BitVec n}
    (ha : ValRel cfg ρ₁ ρ₂ (.scal sa) (.bits n) a₁ a₂)
    (hb : ValRel cfg ρ₁ ρ₂ (.scal sb) (.bits n) b₁ b₂)
    (hla : ∀ l, la = some l →
      l < nv ∧ lookupLvl vs₁ nv (.bits n) l = some a₁ ∧ lookupLvl vs₂ nv (.bits n) l = some a₂)
    (hlb : ∀ l, lb = some l →
      l < nv ∧ lookupLvl vs₁ nv (.bits n) l = some b₁ ∧ lookupLvl vs₂ nv (.bits n) l = some b₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true → ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  dsimp only [checkCmpBits] at hchk; cases hchk
  rcases ha with ⟨rfl, hsa⟩; rcases hb with ⟨rfl, hsb⟩
  have hl_ok : ∀ (bval : Bool), o.evalBits a₁ b₁ = bval →
      ∀ ref ∈ (match la, sb with
        | some lvl, .range lo hi _ =>
            if lo == hi then if bval then (scalCmpRefs o lvl lo).1 else (scalCmpRefs o lvl lo).2
            else []
        | _, _ => []),
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro bval hres ref href
    cases hla_eq : la with
    | none => rw [hla_eq] at href; cases href
    | some lvl =>
      rw [hla_eq] at href
      cases sb with
      | range lo hi _ =>
        dsimp only at href; split at href
        · next heq =>
          simp only [beq_iff_eq] at heq
          obtain ⟨hl_lt, hl1, _⟩ := hla lvl hla_eq
          rcases hsb with ⟨hlo_b, hhi_b, _⟩
          cases bval
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).2 hres ref href
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).1 hres ref href
        · cases href
      | any | regCap _ _ => cases href
  have hr_ok : ∀ (bval : Bool), o.evalBits a₁ b₁ = bval →
      ∀ ref ∈ (match lb, sa with
        | some lvl, .range lo hi _ =>
            if lo == hi then
              if bval then (scalCmpRefs (swapCmpOp o) lvl lo).1
              else (scalCmpRefs (swapCmpOp o) lvl lo).2
            else []
        | _, _ => []),
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro bval hres ref href
    cases hlb_eq : lb with
    | none => rw [hlb_eq] at href; cases href
    | some lvl =>
      rw [hlb_eq] at href
      cases sa with
      | range lo hi _ =>
        dsimp only at href; split at href
        · next heq =>
          simp only [beq_iff_eq] at heq
          obtain ⟨hl_lt, hl1, _⟩ := hlb lvl hlb_eq
          rcases hsa with ⟨hlo_a, hhi_a, _⟩
          have hsw : (swapCmpOp o).evalBits b₁ a₁ = bval := by
            rw [swapCmpOp_evalBits]; exact hres
          cases bval
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).2 hsw ref href
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).1 hsw ref href
        · cases href
      | any | regCap _ _ => cases href
  refine ⟨⟨rfl, trivial⟩, fun ht ref href => ?_, fun hf ref href => ?_⟩
  · simp only [List.mem_append] at href
    rcases href with h1 | h2
    · apply hl_ok true ht ref
      cases la <;> cases sb <;> try cases h1
      dsimp only at h1 ⊢; split at h1 <;> simp_all
    · apply hr_ok true ht ref
      cases lb <;> cases sa <;> try cases h2
      dsimp only at h2 ⊢; split at h2 <;> simp_all
  · simp only [List.mem_append] at href
    rcases href with h1 | h2
    · apply hl_ok false hf ref
      cases la <;> cases sb <;> try cases h1
      dsimp only at h1 ⊢; split at h1 <;> simp_all
    · apply hr_ok false hf ref
      cases lb <;> cases sa <;> try cases h2
      dsimp only at h2 ⊢; split at h2 <;> simp_all

private theorem optPtr_zero_cmp_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {r : RegionId} (hr : r < cfg.numRegions) {bnd : Bool}
    (lp : Option Nat) {p₁ p₂ : BitVec 64}
    (hp : ValRel cfg ρ₁ ρ₂ (.optPtr r bnd) i64 p₁ p₂) :
    (∀ l, lp = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some p₁ ∧ lookupLvl vs₂ nv i64 l = some p₂) →
    o.evalBits p₁ 0#64 = o.evalBits p₂ 0#64 ∧
      (o.evalBits p₁ 0#64 = true →
        ∀ ref ∈ (if o == .eq then ([] : List BranchRef)
          else match lp with | some l => [.ptrNonNull l r bnd] | none => []),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits p₁ 0#64 = false →
        ∀ ref ∈ (if o == .eq then
          match lp with | some l => [.ptrNonNull l r bnd] | none => []
          else ([] : List BranchRef)),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  intro hlp
  have huniq64 : ∀ {l : Nat} {x₁ x₂ : BitVec 64},
      lookupLvl vs₁ nv i64 l = some x₁ → lookupLvl vs₂ nv i64 l = some x₂ →
      ∀ y₁ y₂ : BitVec 64,
        lookupLvl vs₁ nv i64 l = some y₁ → lookupLvl vs₂ nv i64 l = some y₂ →
        y₁ = x₁ ∧ y₂ = x₂ := by
    intro l x₁ x₂ h1 h2 y₁ y₂ hy1 hy2
    rw [h1, Option.some.injEq] at hy1; rw [h2, Option.some.injEq] at hy2
    exact ⟨hy1.symm, hy2.symm⟩
  rcases hp with ⟨_, ⟨rfl, rfl⟩ | ⟨off, hoff, rfl, rfl⟩⟩
  · rcases ho with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, CmpOp.evalBits]
      exact ⟨trivial, (fun _ _ h => by cases h), (fun h _ _ => by simp at h)⟩
    · simp only [CmpOp.evalBits]
      exact ⟨trivial, (fun h _ _ => by simp at h), (fun _ _ h => by cases h)⟩
  · have h0sl : 0 ≤ relocSlack := Nat.zero_le _
    have hoff_sl : off ≤ ρ₁.size r + relocSlack := by
      cases bnd <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hoff <;> omega
    have hne1 := hg.valid₁.add_ofNat_ne_zero hr hoff_sl
    have hne2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize r hr]; exact hoff_sl)
    have hptr_ok : ValRel cfg ρ₁ ρ₂ (.ptr r (.bnd 0 (if bnd then 0 else relocSlack))) i64
        (ρ₁.base r + BitVec.ofNat 64 off) (ρ₂.base r + BitVec.ofNat 64 off) :=
      ⟨hr, by cases bnd <;> simp, off, Nat.zero_le _, hoff, rfl, rfl⟩
    have href_ok : ∀ ref ∈ (match lp with | some l => [BranchRef.ptrNonNull l r bnd] | none => []),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
      intro ref href
      cases lp with
      | none => cases href
      | some l =>
        simp only [List.mem_singleton] at href; subst href
        obtain ⟨hl_lt, hl1, hl2⟩ := hlp l rfl
        exact ⟨hl_lt, fun y₁ y₂ hy1 hy2 _ => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          exact hptr_ok⟩
    rcases ho with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, CmpOp.evalBits]
      exact ⟨by simp [decide_eq_false hne1, decide_eq_false hne2],
        (fun _ _ h => by cases h), fun _ => href_ok⟩
    · simp only [CmpOp.evalBits]
      exact ⟨by simp [decide_eq_true hne1, decide_eq_true hne2],
        fun _ => href_ok, (fun _ _ h => by cases h)⟩

private def ordCmpRefs (o : CmpOp) (r₁ : RegionId) (la lb : Option Nat) (ka kb : RKind) :
    List BranchRef × List BranchRef :=
  match o with
  | .ult =>
      (if isInRegKind r₁ kb then match la with | some l => [.ptrStrictInReg l r₁] | none => []
       else [],
       match la, ptrLoOff? r₁ kb with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [])
  | .uge =>
      (match la, ptrLoOff? r₁ kb with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [],
       if isInRegKind r₁ kb then match la with | some l => [.ptrStrictInReg l r₁] | none => []
       else [])
  | .ugt =>
      (if isInRegKind r₁ ka then match lb with | some l => [.ptrStrictInReg l r₁] | none => []
       else [],
       match lb, ptrLoOff? r₁ ka with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [])
  | .ule =>
      (match lb, ptrLoOff? r₁ ka with | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => [],
       if isInRegKind r₁ ka then match lb with | some l => [.ptrStrictInReg l r₁] | none => []
       else [])
  | _ => ([], [])

private theorem checkCmpBits_ord_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .ult ∨ o = .ule ∨ o = .ugt ∨ o = .uge)
    (la lb : Option Nat) {ka kb : RKind} {r₁ : RegionId}
    (hr : r₁ < cfg.numRegions)
    (hb1 : boundedPtrRegion? ka = some r₁) (hb2 : boundedPtrRegion? kb = some r₁)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂)
    (hla : ∀ l, la = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some a₁ ∧ lookupLvl vs₂ nv i64 l = some a₂)
    (hlb : ∀ l, lb = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some b₁ ∧ lookupLvl vs₂ nv i64 l = some b₂) :
    o.evalBits a₁ b₁ = o.evalBits a₂ b₂ ∧
      (o.evalBits a₁ b₁ = true →
        ∀ ref ∈ (ordCmpRefs o r₁ la lb ka kb).1, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ (ordCmpRefs o r₁ la lb ka kb).2, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  have huniq64 : ∀ {l : Nat} {x₁ x₂ : BitVec 64},
      lookupLvl vs₁ nv i64 l = some x₁ → lookupLvl vs₂ nv i64 l = some x₂ →
      ∀ y₁ y₂ : BitVec 64,
        lookupLvl vs₁ nv i64 l = some y₁ → lookupLvl vs₂ nv i64 l = some y₂ →
        y₁ = x₁ ∧ y₂ = x₂ := by
    intro l x₁ x₂ h1 h2 y₁ y₂ hy1 hy2
    rw [h1, Option.some.injEq] at hy1; rw [h2, Option.some.injEq] at hy2
    exact ⟨hy1.symm, hy2.symm⟩
  obtain ⟨_, oa, hoa, rfl, rfl⟩ := boundedPtrRegion?_sound hb1 ha
  obtain ⟨_, ob, hob, rfl, rfl⟩ := boundedPtrRegion?_sound hb2 hb
  have hf1 := hg.valid₁.fits r₁ hr
  have hf2 := hg.valid₂.fits r₁ hr
  have hsz := hg.sameSize r₁ hr
  have hna1 : (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat = (ρ₁.base r₁).toNat + oa := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hnb1 : (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat = (ρ₁.base r₁).toNat + ob := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hna2 : (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat = (ρ₂.base r₁).toNat + oa := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hnb2 : (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat = (ρ₂.base r₁).toNat + ob := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hmk_strict : ∀ (lx : Option Nat) {ox oy : Nat} {ky : RKind}
      (_ : ValRel cfg ρ₁ ρ₂ ky i64 (ρ₁.base r₁ + BitVec.ofNat 64 oy)
        (ρ₂.base r₁ + BitVec.ofNat 64 oy))
      (_ : oy ≤ ρ₁.size r₁ + relocSlack) (_ : ox < oy),
      (∀ l, lx = some l →
        l < nv ∧ lookupLvl vs₁ nv i64 l = some (ρ₁.base r₁ + BitVec.ofNat 64 ox) ∧
        lookupLvl vs₂ nv i64 l = some (ρ₂.base r₁ + BitVec.ofNat 64 ox)) →
      ∀ ref ∈ (if isInRegKind r₁ ky then
        match lx with | some l => [BranchRef.ptrStrictInReg l r₁] | none => []
        else []), BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro lx ox oy ky hy hoy hlt hlx ref href
    split at href
    · next hir =>
      obtain ⟨oy', hoy', heq1, _⟩ := isInRegKind_sound hir hy
      have hoy_eq := hg.valid₁.add_ofNat_inj hr hoy (by omega) heq1
      cases lx with
      | none => cases href
      | some l =>
        simp only [List.mem_singleton] at href; subst href
        obtain ⟨hl_lt, hl1, hl2⟩ := hlx l rfl
        exact ⟨hl_lt, fun y₁ y₂ hy1 hy2 _ => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          exact ⟨hr, ox, by omega, rfl, rfl⟩⟩
    · cases href
  have hmk_gelo : ∀ (lx : Option Nat) {ox oy : Nat} {ky : RKind}
      (_ : ValRel cfg ρ₁ ρ₂ ky i64 (ρ₁.base r₁ + BitVec.ofNat 64 oy)
        (ρ₂.base r₁ + BitVec.ofNat 64 oy))
      (_ : ox ≤ ρ₁.size r₁ + relocSlack) (_ : oy ≤ ρ₁.size r₁ + relocSlack) (_ : oy ≤ ox),
      (∀ l, lx = some l →
        l < nv ∧ lookupLvl vs₁ nv i64 l = some (ρ₁.base r₁ + BitVec.ofNat 64 ox) ∧
        lookupLvl vs₂ nv i64 l = some (ρ₂.base r₁ + BitVec.ofNat 64 ox)) →
      ∀ ref ∈ (match lx, ptrLoOff? r₁ ky with
        | some l, some lo => [BranchRef.ptrGeLo l r₁ lo] | _, _ => []),
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro lx ox oy ky hy hox hoy hge hlx ref href
    cases lx with
    | none => cases href
    | some l =>
      cases hplo : ptrLoOff? r₁ ky with
      | none => rw [hplo] at href; cases href
      | some lo =>
        rw [hplo] at href; simp only [List.mem_singleton] at href; subst href
        obtain ⟨oy', hoy', hlo_y, heq1, _⟩ := ptrLoOff?_sound hplo hy
        have hoy_eq := hg.valid₁.add_ofNat_inj hr hoy hoy' heq1
        obtain ⟨hl_lt, hl1, hl2⟩ := hlx l rfl
        exact ⟨hl_lt, fun y₁ y₂ hy1 hy2 lo' sl hpr => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          rcases hpr with ⟨_, hsl, ox', hlo', hhi', heqx, _⟩
          have hox_eq := hg.valid₁.add_ofNat_inj hr hox (by omega) heqx
          exact ⟨hr, hsl, ox, by omega, by omega, rfl, rfl⟩⟩
  rcases ho with rfl | rfl | rfl | rfl
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat <
        (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat <
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, bv_ult_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_strict la hb hob (by
        simp only [CmpOp.evalBits, bv_ult_eq_decide, decide_eq_true_eq] at ht; omega) hla,
      fun hf => hmk_gelo la hb hoa hob (by
        simp only [CmpOp.evalBits, bv_ult_eq_decide, decide_eq_false_iff_not] at hf; omega) hla⟩
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat ≤
        (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat ≤
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, bv_ule_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_gelo lb ha hob hoa (by
        simp only [CmpOp.evalBits, bv_ule_eq_decide, decide_eq_true_eq] at ht; omega) hlb,
      fun hf => hmk_strict lb ha hoa (by
        simp only [CmpOp.evalBits, bv_ule_eq_decide, decide_eq_false_iff_not] at hf; omega) hlb⟩
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat <
        (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat <
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, bv_ult_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_strict lb ha hoa (by
        simp only [CmpOp.evalBits, bv_ult_eq_decide, decide_eq_true_eq] at ht; omega) hlb,
      fun hf => hmk_gelo lb ha hob hoa (by
        simp only [CmpOp.evalBits, bv_ult_eq_decide, decide_eq_false_iff_not] at hf; omega) hlb⟩
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat ≤
        (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat ≤
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, bv_ule_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_gelo la hb hoa hob (by
        simp only [CmpOp.evalBits, bv_ule_eq_decide, decide_eq_true_eq] at ht; omega) hla,
      fun hf => hmk_strict la hb hob (by
        simp only [CmpOp.evalBits, bv_ule_eq_decide, decide_eq_false_iff_not] at hf; omega) hla⟩

private theorem checkCmpBits_eqNe_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (hchk : (match ka, kb with
      | .optPtr r bnd, .scal (.range 0 0 _) =>
          if r < cfg.numRegions then
            let refs := match la with | some l => [.ptrNonNull l r bnd] | none => []
            some (if o == .eq then ⟨.scal .any, [], refs⟩ else ⟨.scal .any, refs, []⟩)
          else none
      | .scal (.range 0 0 _), .optPtr r bnd =>
          if r < cfg.numRegions then
            let refs := match lb with | some l => [.ptrNonNull l r bnd] | none => []
            some (if o == .eq then ⟨.scal .any, [], refs⟩ else ⟨.scal .any, refs, []⟩)
          else none
      | .optPtr r _, .optPtr r' _ =>
          if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | .optPtr r _, _ =>
          match boundedPtrRegion? kb with
          | some r' => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
          | none => none
      | _, .optPtr r' _ =>
          match boundedPtrRegion? ka with
          | some r => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
          | none => none
      | _, .scal (.range 0 0 _) =>
          match boundedPtrRegion? ka with
          | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
          | none => none
      | .scal (.range 0 0 _), _ =>
          match boundedPtrRegion? kb with
          | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
          | none => none
      | _, _ =>
          match ptrRegion? ka, ptrRegion? kb with
          | some r₁, some r₂ =>
              if r₁ < cfg.numRegions && r₁ == r₂ then some (.ofKind (.scal .any)) else none
          | _, _ => none) = some vi)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂)
    (hla : ∀ l, la = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some a₁ ∧ lookupLvl vs₂ nv i64 l = some a₂)
    (hlb : ∀ l, lb = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some b₁ ∧ lookupLvl vs₂ nv i64 l = some b₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true → ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  have h0sl : 0 ≤ relocSlack := Nat.zero_le _
  have hbase_iff (r : RegionId) (hr : r < cfg.numRegions) (oa ob : Nat)
      (hoa : oa ≤ ρ₁.size r + relocSlack) (hob : ob ≤ ρ₁.size r + relocSlack) :
      (ρ₁.base r + BitVec.ofNat 64 oa = ρ₁.base r + BitVec.ofNat 64 ob) ↔
        (ρ₂.base r + BitVec.ofNat 64 oa = ρ₂.base r + BitVec.ofNat 64 ob) := by
    have hsz := hg.sameSize r hr
    constructor
    · intro h; rw [hg.valid₁.add_ofNat_inj hr hoa hob h]
    · intro h; rw [hg.valid₂.add_ofNat_inj hr (by omega) (by omega) h]
  have heqNe_of_iff : ∀ {x₁ x₂ y₁ y₂ : BitVec 64}, (x₁ = y₁ ↔ x₂ = y₂) →
      o.evalBits x₁ y₁ = o.evalBits x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hiff
    rcases ho with rfl | rfl
    · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr hiff
    · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr (not_congr hiff)
  split at hchk
  · split at hchk
    · next hr =>
      cases hchk
      rcases hb with ⟨rfl, _, hhi0, _⟩
      have hb0 : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      subst hb0
      obtain ⟨heq, htr, hfl⟩ := optPtr_zero_cmp_sound hg ho hr la ha hla
      rcases ho with rfl | rfl
      · exact ⟨⟨heq, trivial⟩, htr, hfl⟩
      · exact ⟨⟨heq, trivial⟩, htr, hfl⟩
    · cases hchk
  · split at hchk
    · next hr =>
      cases hchk
      rcases ha with ⟨rfl, _, hhi0, _⟩
      have ha0 : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      subst ha0
      have hcomm : ∀ x : BitVec 64, o.evalBits 0#64 x = o.evalBits x 0#64 := fun x => by
        rcases ho with rfl | rfl
        · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr eq_comm
        · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr ne_comm
      rw [hcomm b₁, hcomm b₂]
      obtain ⟨heq, htr, hfl⟩ := optPtr_zero_cmp_sound hg ho hr lb hb hlb
      rcases ho with rfl | rfl
      · exact ⟨⟨heq, trivial⟩, htr, hfl⟩
      · exact ⟨⟨heq, trivial⟩, htr, hfl⟩
    · cases hchk
  · next r bnd r' bnd' =>
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨hr, rfl⟩; cases hchk
      refine ⟨⟨?_, trivial⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨oa, hoa, rfl, rfl⟩⟩ <;>
        rcases hb with ⟨_, ⟨rfl, rfl⟩ | ⟨ob, hob, rfl, rfl⟩⟩
      · rfl
      · have hob' : ob ≤ ρ₁.size r + relocSlack := by
          cases bnd' <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hob <;> omega
        have h1 := hg.valid₁.add_ofNat_ne_zero hr hob'
        have h2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize r hr]; exact hob')
        exact heqNe_of_iff (by simp [Ne.symm h1, Ne.symm h2])
      · have hoa' : oa ≤ ρ₁.size r + relocSlack := by
          cases bnd <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hoa <;> omega
        have h1 := hg.valid₁.add_ofNat_ne_zero hr hoa'
        have h2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize r hr]; exact hoa')
        exact heqNe_of_iff (by simp [h1, h2])
      · have ha' : oa ≤ ρ₁.size r + relocSlack := by
          cases bnd <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hoa <;> omega
        have hb' : ob ≤ ρ₁.size r + relocSlack := by
          cases bnd' <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hob <;> omega
        exact heqNe_of_iff (hbase_iff r hr oa ob ha' hb')
    · cases hchk
  · cases hbd : boundedPtrRegion? kb with
    | none => rw [hbd] at hchk; cases hchk
    | some r' =>
      rw [hbd] at hchk; dsimp only at hchk
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hr, hreq⟩; subst hreq; cases hchk
        obtain ⟨_, ob, hob, rfl, rfl⟩ := boundedPtrRegion?_sound hbd hb
        refine ⟨⟨?_, trivial⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨oa, hoa, rfl, rfl⟩⟩
        · have h1 := hg.valid₁.add_ofNat_ne_zero hr hob
          have h2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize _ hr]; exact hob)
          exact heqNe_of_iff (by simp [Ne.symm h1, Ne.symm h2])
        · exact heqNe_of_iff (hbase_iff _ hr oa ob
            (by
              cases ‹Bool› <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hoa <;> omega)
            hob)
      · cases hchk
  · cases hbd : boundedPtrRegion? ka with
    | none => rw [hbd] at hchk; cases hchk
    | some r =>
      rw [hbd] at hchk; dsimp only at hchk
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hr, hreq⟩; subst hreq; cases hchk
        obtain ⟨_, oa, hoa, rfl, rfl⟩ := boundedPtrRegion?_sound hbd ha
        refine ⟨⟨?_, trivial⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        rcases hb with ⟨_, ⟨rfl, rfl⟩ | ⟨ob, hob, rfl, rfl⟩⟩
        · have h1 := hg.valid₁.add_ofNat_ne_zero hr hoa
          have h2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize _ hr]; exact hoa)
          exact heqNe_of_iff (by simp [h1, h2])
        · exact heqNe_of_iff (hbase_iff _ hr oa ob hoa
            (by
              cases ‹Bool› <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hob <;> omega))
      · cases hchk
  · cases hbd : boundedPtrRegion? ka with
    | none => rw [hbd] at hchk; cases hchk
    | some r =>
      rw [hbd] at hchk; dsimp only at hchk
      split at hchk
      · next hr =>
        cases hchk
        rcases hb with ⟨rfl, _, hhi0, _⟩
        have hb0 : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
        subst hb0
        obtain ⟨_, oa, hoa, rfl, rfl⟩ := boundedPtrRegion?_sound hbd ha
        have h1 := hg.valid₁.add_ofNat_ne_zero hr hoa
        have h2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize r hr]; exact hoa)
        exact ⟨⟨heqNe_of_iff (by simp [h1, h2]), trivial⟩,
          (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · cases hchk
  · cases hbd : boundedPtrRegion? kb with
    | none => rw [hbd] at hchk; cases hchk
    | some r =>
      rw [hbd] at hchk; dsimp only at hchk
      split at hchk
      · next hr =>
        cases hchk
        rcases ha with ⟨rfl, _, hhi0, _⟩
        have ha0 : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
        subst ha0
        obtain ⟨_, ob, hob, rfl, rfl⟩ := boundedPtrRegion?_sound hbd hb
        have h1 := hg.valid₁.add_ofNat_ne_zero hr hob
        have h2 := hg.valid₂.add_ofNat_ne_zero hr (by rw [← hg.sameSize r hr]; exact hob)
        exact ⟨⟨heqNe_of_iff (by simp [Ne.symm h1, Ne.symm h2]), trivial⟩,
          (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · cases hchk
  · cases hp1 : ptrRegion? ka with
    | none => rw [hp1] at hchk; cases hchk
    | some r₁ =>
      cases hp2 : ptrRegion? kb with
      | none => rw [hp1, hp2] at hchk; cases hchk
      | some r₂ =>
        rw [hp1, hp2] at hchk; dsimp only at hchk
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨hr, rfl⟩; cases hchk
          obtain ⟨_, ha2⟩ := ptrRegion?_sound hp1 ha
          obtain ⟨_, hb2⟩ := ptrRegion?_sound hp2 hb
          rw [ha2, hb2]
          have hiff : a₁ = b₁ ↔ a₁ + ρ₁.delta ρ₂ r₁ = b₁ + ρ₁.delta ρ₂ r₁ :=
            ⟨fun h => congrArg (· + _) h, fun h => by
              have := congrArg (· - ρ₁.delta ρ₂ r₁) h
              simpa [BitVec.add_sub_cancel] using this⟩
          exact ⟨⟨heqNe_of_iff hiff, trivial⟩,
            (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · cases hchk

private def checkCmpBitsEqNeBody (cfg : RelocCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) : Option VarInfo :=
  match ka, kb with
  | .optPtr r bnd, .scal (.range 0 0 _) =>
      if r < cfg.numRegions then
        let refs := match la with | some l => [.ptrNonNull l r bnd] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs⟩ else ⟨.scal .any, refs, []⟩)
      else none
  | .scal (.range 0 0 _), .optPtr r bnd =>
      if r < cfg.numRegions then
        let refs := match lb with | some l => [.ptrNonNull l r bnd] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs⟩ else ⟨.scal .any, refs, []⟩)
      else none
  | .optPtr r _, .optPtr r' _ =>
      if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
  | .optPtr r _, _ =>
      match boundedPtrRegion? kb with
      | some r' => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | _, .optPtr r' _ =>
      match boundedPtrRegion? ka with
      | some r => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | _, .scal (.range 0 0 _) =>
      match boundedPtrRegion? ka with
      | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
      | none => none
  | .scal (.range 0 0 _), _ =>
      match boundedPtrRegion? kb with
      | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
      | none => none
  | _, _ =>
      match ptrRegion? ka, ptrRegion? kb with
      | some r₁, some r₂ =>
          if r₁ < cfg.numRegions && r₁ == r₂ then some (.ofKind (.scal .any)) else none
      | _, _ => none

private def isWrapPair (cfg : RelocCfg) (kl ks : RKind) : Bool :=
  match kl, ks with
  | .wrapLimit r, .scal (.regCap r' _) => r < cfg.numRegions && r == r'
  | .wrapLimit r, .scal (.range _ hi _) => r < cfg.numRegions && hi < relocSlack
  | _, _ => false

private def checkCmpBitsNonScal (cfg : RelocCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) : Option VarInfo :=
  if isUnsignedOrEq o && (isWrapPair cfg ka kb || isWrapPair cfg kb ka) then
    some (.ofKind (.scal .any))
  else
    match o with
    | .eq | .ne => checkCmpBitsEqNeBody cfg o la lb ka kb
    | .ult | .ule | .ugt | .uge =>
        match boundedPtrRegion? ka, boundedPtrRegion? kb with
        | some r₁, some r₂ =>
            if r₁ < cfg.numRegions && r₁ == r₂ then
              let (tStrict, fStrict) := ordCmpRefs o r₁ la lb ka kb
              some ⟨.scal .any, tStrict, fStrict⟩
            else none
        | _, _ => none
    | _ => none

private theorem checkCmpBits_eq_nonScal (cfg : RelocCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) (hns : ka.isScal = false ∨ kb.isScal = false) :
    checkCmpBits cfg 64 o la lb ka kb = checkCmpBitsNonScal cfg o la lb ka kb := by
  cases ka with
  | scal _ =>
    cases kb with
    | scal _ => simp [RKind.isScal] at hns
    | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => rfl
  | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => rfl

theorem checkCmpBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {n : Nat} {o : CmpOp} {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (hchk : checkCmpBits cfg n o la lb ka kb = some vi)
    {a₁ a₂ b₁ b₂ : BitVec n}
    (ha : ValRel cfg ρ₁ ρ₂ ka (.bits n) a₁ a₂)
    (hb : ValRel cfg ρ₁ ρ₂ kb (.bits n) b₁ b₂)
    (hla : ∀ l, la = some l →
      l < nv ∧ lookupLvl vs₁ nv (.bits n) l = some a₁ ∧ lookupLvl vs₂ nv (.bits n) l = some a₂)
    (hlb : ∀ l, lb = some l →
      l < nv ∧ lookupLvl vs₁ nv (.bits n) l = some b₁ ∧ lookupLvl vs₂ nv (.bits n) l = some b₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true → ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  have hwrap_side : ∀ {kl ks : RKind} {x₁ x₂ y₁ y₂ : BitVec 64} {op : CmpOp},
      isUnsignedOrEq op = true → isWrapPair cfg kl ks = true →
      ValRel cfg ρ₁ ρ₂ kl i64 x₁ x₂ → ValRel cfg ρ₁ ρ₂ ks i64 y₁ y₂ →
      op.evalBits x₁ y₁ = op.evalBits x₂ y₂ := by
    intro kl ks x₁ x₂ y₁ y₂ op hu hw hxl hys
    cases kl with
    | wrapLimit r =>
      rcases hxl with ⟨hr, rfl, rfl⟩
      cases ks with
      | scal s =>
        rcases hys with ⟨rfl, hs⟩
        cases s with
        | regCap r' _ =>
          unfold isWrapPair at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
          rcases hw with ⟨_, rfl⟩
          have := hs.2.2; have hpos : 0 < relocSlack := by decide
          exact wrapLimit_cmp_const hg hu hr (by omega)
        | range _ hi _ =>
          unfold isWrapPair at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have := hs.2.1; exact wrapLimit_cmp_const hg hu hr (by omega)
        | any => cases hw
      | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ | wrapLimit _ => cases hw
    | scal _ | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optPtrOff _ => cases hw
  have hnonscal : ∀ (hn : n = 64),
      (ka.isScal = false ∨ kb.isScal = false) →
      ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
        (o.evalBits a₁ b₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (o.evalBits a₁ b₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
    intro hn hns
    subst hn
    rw [checkCmpBits_eq_nonScal cfg o la lb ka kb hns] at hchk
    unfold checkCmpBitsNonScal at hchk
    by_cases hwrap : (isUnsignedOrEq o && (isWrapPair cfg ka kb || isWrapPair cfg kb ka)) = true
    · simp only [hwrap, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hwrap
      refine ⟨⟨?_, trivial⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      rcases hwrap.2 with hw1 | hw2
      · exact hwrap_side hwrap.1 hw1 ha hb
      · rw [← swapCmpOp_evalBits o a₁ b₁, ← swapCmpOp_evalBits o a₂ b₂]
        have hsw_u : isUnsignedOrEq (swapCmpOp o) = true := by
          cases o <;> simp_all [isUnsignedOrEq, swapCmpOp]
        exact hwrap_side hsw_u hw2 hb ha
    · have hwrap_f : (isUnsignedOrEq o && (isWrapPair cfg ka kb || isWrapPair cfg kb ka)) = false :=
        Bool.eq_false_iff.mpr hwrap
      simp only [hwrap_f, Bool.false_eq_true, ↓reduceIte] at hchk
      have hord : (o = .ult ∨ o = .ule ∨ o = .ugt ∨ o = .uge) →
          (match boundedPtrRegion? ka, boundedPtrRegion? kb with
          | some r₁, some r₂ =>
              if r₁ < cfg.numRegions && r₁ == r₂ then
                let (tStrict, fStrict) := ordCmpRefs o r₁ la lb ka kb
                some ⟨.scal .any, tStrict, fStrict⟩
              else none
          | _, _ => none) = some vi →
          ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
            (o.evalBits a₁ b₁ = true →
              ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
            (o.evalBits a₁ b₁ = false →
              ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
        intro ho hord_chk
        cases hb1 : boundedPtrRegion? ka with
        | none => rw [hb1] at hord_chk; cases hord_chk
        | some r₁ =>
          cases hb2 : boundedPtrRegion? kb with
          | none => rw [hb1, hb2] at hord_chk; cases hord_chk
          | some r₂ =>
            rw [hb1, hb2] at hord_chk; dsimp only at hord_chk
            by_cases hcond : (r₁ < cfg.numRegions && r₁ == r₂) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at hord_chk
              subst hord_chk
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
              rcases hcond with ⟨hr, rfl⟩
              obtain ⟨heq, htr, hfl⟩ := checkCmpBits_ord_sound hg ho la lb hr hb1 hb2 ha hb hla hlb
              exact ⟨⟨heq, trivial⟩, htr, hfl⟩
            · have hf : (r₁ < cfg.numRegions && r₁ == r₂) = false := Bool.eq_false_iff.mpr hcond
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hord_chk; cases hord_chk
      cases o with
      | eq => exact checkCmpBits_eqNe_sound hg (Or.inl rfl) hchk ha hb hla hlb
      | ne => exact checkCmpBits_eqNe_sound hg (Or.inr rfl) hchk ha hb hla hlb
      | ult => exact hord (Or.inl rfl) hchk
      | ule => exact hord (Or.inr (Or.inl rfl)) hchk
      | ugt => exact hord (Or.inr (Or.inr (Or.inl rfl))) hchk
      | uge => exact hord (Or.inr (Or.inr (Or.inr rfl))) hchk
      | slt | sle | sgt | sge => cases hchk
  cases hka : ka.isScal with
  | false =>
    have ht : Ty.bits n = i64 := valRel_bits64_of_nonScal hka ha
    cases ht
    exact hnonscal rfl (Or.inl hka)
  | true =>
    cases hkb : kb.isScal with
    | false =>
      have ht : Ty.bits n = i64 := valRel_bits64_of_nonScal hkb hb
      cases ht
      exact hnonscal rfl (Or.inr hkb)
    | true =>
      cases ka <;> simp [RKind.isScal] at hka
      cases kb <;> simp [RKind.isScal] at hkb
      exact checkCmpBits_scal_sound hchk ha hb hla hlb

end

end LeanQbe.T
