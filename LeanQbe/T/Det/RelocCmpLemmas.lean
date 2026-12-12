/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocEnvLemmas
import LeanQbe.T.Det.DetTactics

/-!
# Pointer Arithmetic, Masking, and Comparison Soundness (`RelocCmpLemmas`)

Proves `ValidPair` soundness of `checkAddPtrScal`, `checkAndPtrMask` (Ext-4 `2^k ∣ δ` low-bit
extract and high-bit alignment masking), and `checkCmpBits` (scalar bounds, `knownBool`,
canonical wrap guards including `totalCap`/`invTotalCap`, Ext-1 nullable checks for
`optPtr`/`optHdr`, and bounded pointer orderings with `strictInReg`/`ptrGeLo` refinements).
-/

set_option autoImplicit false

namespace LeanQbe.T

private theorem ite_pos_p {P : Prop} [inst : Decidable P] (hp : P) {α : Type} (t e : α) :
    @ite α P inst t e = t := by
  cases inst with
  | isFalse hnp => exact absurd hp hnp
  | isTrue _ => rfl

private theorem ite_neg_p {P : Prop} [inst : Decidable P] (hnp : ¬P) {α : Type} (t e : α) :
    @ite α P inst t e = e := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp hnp

/-! ## 1. `checkAddPtrScal_sound` -/

public theorem checkAddPtrScal_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {ka kb kres : RKind}
    (hchk : checkAddPtrScal cfg ka kb = some kres)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂) :
    ValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₂) := by
  have hof : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  cases kb with
  | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
    cases ka with
    | ptr _ b => cases b <;> cases hchk
    | _ => cases hchk
  | scal si =>
    cases ka with
    | scal _ | wrapLimit _ | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases si <;> cases hchk
    | optPtr r bnd =>
      have h1 : checkAddPtrScal cfg (.optPtr r bnd) (.scal si) =
          if r < cfg.numRegions then some (.optPtrOff r) else none := by
        cases si <;> rfl
      rw [h1] at hchk
      by_cases hr : r < cfg.numRegions
      · rw [ite_pos_p hr] at hchk; cases hchk
        rcases hb with ⟨rfl, _⟩
        rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · refine ⟨hr, Or.inr ?_⟩
          rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
      · rw [ite_neg_p hr] at hchk; cases hchk
    | optHdr r off =>
      have h1 : checkAddPtrScal cfg (.optHdr r off) (.scal si) =
          if r < cfg.numRegions then some (.optPtrOff r) else none := by
        cases si <;> rfl
      rw [h1] at hchk
      by_cases hr : r < cfg.numRegions
      · rw [ite_pos_p hr] at hchk; cases hchk
        rcases hb with ⟨rfl, _⟩
        rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · refine ⟨hr, Or.inr ?_⟩
          rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
      · rw [ite_neg_p hr] at hchk; cases hchk
    | optPtrOff r =>
      have h1 : checkAddPtrScal cfg (.optPtrOff r) (.scal si) =
          if r < cfg.numRegions then some (.optPtrOff r) else none := by
        cases si <;> rfl
      rw [h1] at hchk
      by_cases hr : r < cfg.numRegions
      · rw [ite_pos_p hr] at hchk; cases hchk
        rcases hb with ⟨rfl, _⟩
        rcases ha with ⟨_, rfl | rfl⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (by ac_rfl)⟩
      · rw [ite_neg_p hr] at hchk; cases hchk
    | ptr r bnd =>
      have hfb : checkAddPtrScal cfg (.ptr r bnd) (.scal si) =
          (if r < cfg.numRegions then some (.ptr r .unbnd) else none) →
          ValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₂) := by
        intro heq; rw [heq] at hchk
        by_cases hr : r < cfg.numRegions
        · rw [ite_pos_p hr] at hchk; cases hchk
          have ha_u := PtrBndRel.le_sound (pb₂ := .unbnd) rfl ha
          rcases hb with ⟨rfl, _⟩
          rw [ha_u.2]; exact ⟨hr, by ac_rfl⟩
        · rw [ite_neg_p hr] at hchk; cases hchk
      cases bnd with
      | unbnd => exact hfb (by cases si <;> rfl)
      | strictInReg =>
        cases si with
        | range lo hi st =>
          dsimp only [checkAddPtrScal] at hchk
          by_cases hr : r < cfg.numRegions
          · rw [ite_pos_p hr] at hchk
            rcases ha with ⟨_, off, hoff, rfl, rfl⟩
            rcases hb with ⟨rfl, hlo, hhi, _⟩
            by_cases hle1 : hi ≤ 1
            · rw [ite_pos_p hle1] at hchk; cases hchk
              refine ⟨hr, Nat.zero_le _, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
            · rw [ite_neg_p hle1] at hchk
              by_cases hsl : hi - 1 ≤ relocSlack
              · rw [ite_pos_p hsl] at hchk; cases hchk
                refine ⟨hr, hsl, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
                · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
                · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
              · rw [ite_neg_p hsl] at hchk; cases hchk
                refine ⟨hr, ?_⟩
                rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
          · rw [ite_neg_p hr] at hchk; cases hchk
        | _ => exact hfb rfl
      | bnd lo sl =>
        cases si with
        | range a b st =>
          dsimp only [checkAddPtrScal] at hchk
          by_cases hr : r < cfg.numRegions
          · rw [ite_pos_p hr] at hchk
            rcases ha with ⟨_, hsl, off, hlo, hhi, rfl, rfl⟩
            rcases hb with ⟨rfl, ha_le, hb_le, _⟩
            by_cases hsl' : sl + b ≤ relocSlack
            · rw [ite_pos_p hsl'] at hchk; cases hchk
              refine ⟨hr, hsl', off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, hof, BitVec.add_assoc]
            · rw [ite_neg_p hsl'] at hchk; cases hchk
              refine ⟨hr, ?_⟩
              rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
          · rw [ite_neg_p hr] at hchk; cases hchk
        | _ => exact hfb rfl
    | hdr r lo hi step =>
      have hfb : checkAddPtrScal cfg (.hdr r lo hi step) (.scal si) =
          (if r < cfg.numRegions then some (.ptr r .unbnd) else none) →
          ValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₂) := by
        intro heq; rw [heq] at hchk
        by_cases hr : r < cfg.numRegions
        · rw [ite_pos_p hr] at hchk; cases hchk
          rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
          rcases hb with ⟨rfl, _⟩
          refine ⟨hr, ?_⟩
          rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
        · rw [ite_neg_p hr] at hchk; cases hchk
      cases si with
      | range a b st =>
        dsimp only [checkAddPtrScal] at hchk
        rcases ha with ⟨_, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
        rcases hb with ⟨rfl, ha_le, hb_le, hbdvd⟩
        by_cases hr : r < cfg.numRegions
        · rw [ite_pos_p hr] at hchk
          by_cases hmax : hi + b ≤ maxHdrOff cfg r
          · rw [ite_pos_p hmax] at hchk; cases hchk
            have hmax_le : maxHdrOff cfg r ≤ ρ₁.size r + relocSlack := by
              unfold maxHdrOff
              cases hst : cfg.struct? r with
              | none => dsimp only; omega
              | some sd =>
                dsimp only
                have := hvp.valid₁.structSize r hr sd hst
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
          · rw [ite_neg_p hmax] at hchk; cases hchk
            refine ⟨hr, ?_⟩
            rw [← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]; ac_rfl
        · rw [ite_neg_p hr] at hchk; cases hchk
      | regCap r' lo_c =>
        cases lo with
        | succ _ => exact hfb rfl
        | zero =>
          cases hi with
          | succ _ => exact hfb rfl
          | zero =>
            cases step with
            | succ _ => exact hfb rfl
            | zero =>
              change (if r < cfg.numRegions && r == r' then some (.ptr r (.bnd lo_c 0))
                else none) = some kres at hchk
              by_cases hcond : (r < cfg.numRegions && r == r') = true
              · rw [ite_pos_p hcond] at hchk; cases hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                rcases hcond with ⟨hr, rfl⟩
                rcases ha with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
                rcases hb with ⟨rfl, _, hlo_c, hhi_c⟩
                have hoff0' : off = 0 := by omega
                subst hoff0'
                refine ⟨hr, Nat.zero_le _, b₁.toNat, hlo_c, by omega, ?_, ?_⟩
                · simp only [BitVec.add_zero, hof]
                · simp only [BitVec.add_zero, hof]
              · rw [ite_neg_p hcond] at hchk; cases hchk
      | any | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
        exact hfb (by cases lo <;> cases hi <;> cases step <;> rfl)

/-! ## 2. `checkAndPtrMask_sound` (Ext-4 Low-Bit Extract & Alignment Masking) -/

public theorem checkAndPtrMask_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {kp kres : RKind} {m : Nat}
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
    have hab := hvp.valid₁.alignBound r hr
    have hk64 : k ≤ 64 := by omega
    have hfits1 := hvp.valid₁.fits r hr
    have hfits2 := hvp.valid₂.fits r hr
    have hsz := hvp.sameSize r hr
    have hoff_lt64 : off < 2 ^ 64 := by omega
    have hpow_le : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk64
    have hmod_le : off % 2 ^ k ≤ off := Nat.mod_le _ _
    have hdvd1 : 2 ^ k ∣ (ρ₁.base r).toNat :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (hvp.valid₁.aligned r hr)
    have hdvd2 : 2 ^ k ∣ (ρ₂.base r).toNat :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (hvp.valid₂.aligned r hr)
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
    by_cases hr : r < cfg.numRegions
    · rw [ite_pos_p hr] at hchk
      have hab := hvp.valid₁.alignBound r hr
      rcases hp with ⟨_, off, hlo, hhi, _, hoff_sl, rfl, rfl⟩
      cases hfl : findLowMaskLog2 m (cfg.alignLog2 r) with
      | some k =>
        rw [hfl] at hchk; dsimp only at hchk
        obtain ⟨hk, hm_eq⟩ := findLowMaskLog2_sound hfl
        have hdvd_d := hvp.align_dvd_delta hr hk
        have heq_and : (ρ₂.base r + BitVec.ofNat 64 off) &&& mv =
            (ρ₁.base r + BitVec.ofNat 64 off) &&& mv := by
          rw [hmv_eq, hm_eq, ← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
          exact bv64_and_lowMask_add_dvd _ _ (by omega) hdvd_d
        have hnat := (hbase_and hr hk hoff_sl).1
        rw [← hm_eq, ← hmv_eq] at hnat
        by_cases hcond : (lo == hi && lo % 2 ^ k == 0) = true
        · rw [ite_pos_p hcond] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          cases hchk
          have hoff_eq : off = lo := by omega
          have h0 : ((ρ₁.base r + BitVec.ofNat 64 off) &&& mv).toNat = 0 := by
            rw [hnat, hoff_eq, hcond.2]
          exact ⟨heq_and.symm, by omega, by omega, by rw [h0]; exact Nat.dvd_refl 0⟩
        · rw [ite_neg_p hcond] at hchk; cases hchk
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
          by_cases heq : (lo == hi) = true
          · rw [ite_pos_p heq] at hchk
            simp only [beq_iff_eq] at heq; cases hchk
            have hoff_eq : off = lo := by omega
            subst hoff_eq
            exact ⟨hr, off - off % 2 ^ k, Nat.le_refl _, Nat.le_refl _,
              by rw [Nat.sub_self]; exact Nat.dvd_refl 0, by omega, hh1, hh2⟩
          · rw [ite_neg_p heq] at hchk; cases hchk
            exact ⟨hr, off - off % 2 ^ k, hmono, by omega, Nat.one_dvd _, by omega, hh1, hh2⟩
    · rw [ite_neg_p hr] at hchk; cases hchk
  | ptr r bnd =>
    dsimp only [checkAndPtrMask] at hchk
    by_cases hr : r < cfg.numRegions
    · rw [ite_pos_p hr] at hchk
      have hab := hvp.valid₁.alignBound r hr
      cases hfl : findLowMaskLog2 m (cfg.alignLog2 r) with
      | some k =>
        rw [hfl] at hchk; cases hchk
        obtain ⟨hk, hm_eq⟩ := findLowMaskLog2_sound hfl
        have hdvd_d := hvp.align_dvd_delta hr hk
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
          have hdvd_d := hvp.align_dvd_delta hr hk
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
            rw [ite_pos_p hsl] at hchk
            cases hchk
            obtain ⟨_, hh1, hh2⟩ := hbase_and hr hk (off := off) (by omega)
            rw [← hm_eq, ← hmv_eq] at hh1 hh2
            exact ⟨hr, hsl, off - off % 2 ^ k, sub_mod_mono hlo, by omega, hh1, hh2⟩
    · rw [ite_neg_p hr] at hchk; cases hchk
  | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases hchk

/-! ## 3. Pointer-Region Extractors and Comparison Helpers -/

public theorem boundedPtrRegion?_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k : RKind}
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
      by_cases hsl : sl ≤ relocSlack
      · rw [ite_pos_p hsl] at h; cases h
        rcases hv with ⟨hr, _, off, _, hoff, rfl, rfl⟩
        exact ⟨hr, off, by omega, rfl, rfl⟩
      · rw [ite_neg_p hsl] at h; cases h
  | hdr r' lo hi st =>
    cases h; rcases hv with ⟨hr, off, _, _, _, hsl, rfl, rfl⟩
    exact ⟨hr, off, hsl, rfl, rfl⟩
  | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases h

public theorem isInRegKind_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId} {k : RKind}
    (h : isInRegKind r k = true) {v₁ v₂ : BitVec 64} (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    ∃ off ≤ ρ₁.size r,
      v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' b =>
    cases b with
    | unbnd => cases h
    | strictInReg =>
      dsimp only [isInRegKind] at h; rw [beq_iff_eq] at h; subst h
      rcases hv with ⟨_, off, hoff, rfl, rfl⟩; exact ⟨off, by omega, rfl, rfl⟩
    | bnd lo sl =>
      cases sl with
      | zero =>
        change (r == r') = true at h
        rw [beq_iff_eq] at h; subst h
        rcases hv with ⟨_, _, off, _, hoff, rfl, rfl⟩; exact ⟨off, by omega, rfl, rfl⟩
      | succ _ => cases h
  | hdr r' lo hi st =>
    cases hi with
    | zero =>
      change (r == r') = true at h
      rw [beq_iff_eq] at h; subst h
      rcases hv with ⟨_, off, _, hoff, _, _, rfl, rfl⟩; exact ⟨off, by omega, rfl, rfl⟩
    | succ _ => cases h
  | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases h

public theorem ptrLoOff?_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId} {k : RKind}
    {lo : Nat} (h : ptrLoOff? r k = some lo) {v₁ v₂ : BitVec 64}
    (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    ∃ off ≤ ρ₁.size r + relocSlack, lo ≤ off ∧
      v₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ v₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' b =>
    cases b with
    | bnd lo' sl =>
      dsimp only [ptrLoOff?] at h
      by_cases heq : (r == r') = true
      · rw [ite_pos_p heq] at h; rw [beq_iff_eq] at heq; subst heq; cases h
        rcases hv with ⟨_, hsl, off, hlo, hoff, rfl, rfl⟩
        exact ⟨off, by omega, hlo, rfl, rfl⟩
      · rw [ite_neg_p heq] at h; cases h
    | unbnd | strictInReg => cases h
  | hdr r' lo' hi st =>
    dsimp only [ptrLoOff?] at h
    by_cases heq : (r == r') = true
    · rw [ite_pos_p heq] at h; rw [beq_iff_eq] at heq; subst heq; cases h
      rcases hv with ⟨_, off, hlo, _, _, hsl, rfl, rfl⟩
      exact ⟨off, hsl, hlo, rfl, rfl⟩
    · rw [ite_neg_p heq] at h; cases h
  | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases h

public theorem ptrRegion?_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k : RKind} {r : RegionId}
    (h : ptrRegion? k = some r) {v₁ v₂ : BitVec 64} (hv : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    r < cfg.numRegions ∧ v₂ = v₁ + ρ₁.delta ρ₂ r := by
  cases k with
  | ptr r' b =>
    cases h; exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl hv
  | hdr r' _ _ _ =>
    cases h
    rcases hv with ⟨hr, off, _, _, _, _, rfl, rfl⟩
    exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
  | scal _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases h

public section
namespace DetGrind
attribute [scoped grind →] boundedPtrRegion?_sound isInRegKind_sound ptrRegion?_sound
end DetGrind
end

open scoped LeanQbe.T.DetGrind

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
    peel1 hl1 => s hg; rcases s with ⟨ts, vs⟩
    rw [hg] at hv1
    obtain ⟨h1, hx1⟩ := castTy_eq_some_iff.mp hl1
    obtain ⟨h2, hx2⟩ := castTy_eq_some_iff.mp hv1
    cases h1; cases h2; cases hx1; cases hx2; rfl
  cases o with
  | ult =>
    dsimp only [scalCmpRefs, CmpOp.evalBits]
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun _ ref href => ?_, fun _ ref href => ?_⟩
    · by_cases hc : c > 0
      · rw [ite_pos_p hc, List.mem_singleton] at href; subst href
        exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
      · rw [ite_neg_p hc] at href; cases href
    · rw [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | ule =>
    dsimp only [scalCmpRefs, CmpOp.evalBits]
    simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun _ ref href => ?_, fun _ ref href => ?_⟩
    · rw [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · rw [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | ugt =>
    dsimp only [scalCmpRefs, CmpOp.evalBits]
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun _ ref href => ?_, fun _ ref href => ?_⟩
    · rw [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · rw [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | uge =>
    dsimp only [scalCmpRefs, CmpOp.evalBits]
    simp only [BitVec.ule_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun _ ref href => ?_, fun _ ref href => ?_⟩
    · rw [List.mem_singleton] at href; subst href
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
    · by_cases hc : c > 0
      · rw [ite_pos_p hc, List.mem_singleton] at href; subst href
        exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
      · rw [ite_neg_p hc] at href; cases href
  | eq =>
    dsimp only [scalCmpRefs, CmpOp.evalBits]
    simp only [decide_eq_true_eq]
    refine ⟨fun heq ref href => ?_, fun _ _ h => by cases h⟩
    subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at href
    rcases href with rfl | rfl <;>
      exact ⟨hlvl, fun m v₁ v₂ h1 h2 => by have := huniq m v₁ v₂ h1 h2; omega⟩
  | ne | slt | sle | sgt | sge =>
    dsimp only [scalCmpRefs]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem swapCmpOp_evalBits {n : Nat} (o : CmpOp) (a b : BitVec n) :
    (swapCmpOp o).evalBits b a = o.evalBits a b := by
  cases o <;> dsimp only [swapCmpOp, CmpOp.evalBits]
  · exact decide_eq_decide.mpr eq_comm
  · exact decide_eq_decide.mpr ne_comm
  all_goals rfl

private theorem ite2_some_elim {P Q : Prop} [Decidable P] [Decidable Q] {b1 b2 kb : Bool}
    (h : (if P then some b1 else if Q then some b2 else none) = some kb) :
    (P ∧ kb = b1) ∨ (¬P ∧ Q ∧ kb = b2) := by
  by_cases hp : P
  · rw [ite_pos_p hp] at h; cases h; exact Or.inl ⟨hp, rfl⟩
  · rw [ite_neg_p hp] at h
    by_cases hq : Q
    · rw [ite_pos_p hq] at h; cases h; exact Or.inr ⟨hp, hq, rfl⟩
    · rw [ite_neg_p hq] at h; cases h

private theorem scalCmpKnownBool_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {n : Nat}
    {o : CmpOp} {sa sb : ScalInfo} {a b : BitVec n}
    (ha : ScalRel cfg ρ₁ ρ₂ sa (.bits n) a) (hb : ScalRel cfg ρ₁ ρ₂ sb (.bits n) b)
    {kb : Bool} (hkb : scalCmpKnownBool o sa sb = some kb) :
    o.evalBits a b = kb := by
  cases sa with
  | range lo1 hi1 _ =>
    cases sb with
    | range lo2 hi2 _ =>
      dsimp only [scalCmpKnownBool] at hkb
      rcases ha with ⟨hlo1, hhi1, _⟩; rcases hb with ⟨hlo2, hhi2, _⟩
      cases o with
      | eq =>
        rcases ite2_some_elim hkb with ⟨hc, rfl⟩ | ⟨_, hc, rfl⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          have hne : a ≠ b := fun h => by rw [h] at hlo1 hhi1; omega
          exact decide_eq_false hne
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact decide_eq_true (BitVec.eq_of_toNat_eq (by omega))
      | ne =>
        rcases ite2_some_elim hkb with ⟨hc, rfl⟩ | ⟨_, hc, rfl⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          have hne : a ≠ b := fun h => by rw [h] at hlo1 hhi1; omega
          exact decide_eq_true hne
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact decide_eq_false (fun h => h (BitVec.eq_of_toNat_eq (by omega)))
      | ult =>
        dsimp only [CmpOp.evalBits]; rw [BitVec.ult_eq_decide]
        rcases ite2_some_elim hkb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      | ule =>
        dsimp only [CmpOp.evalBits]; rw [BitVec.ule_eq_decide]
        rcases ite2_some_elim hkb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      | ugt =>
        dsimp only [CmpOp.evalBits]; rw [BitVec.ult_eq_decide]
        rcases ite2_some_elim hkb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      | uge =>
        dsimp only [CmpOp.evalBits]; rw [BitVec.ule_eq_decide]
        rcases ite2_some_elim hkb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      | slt | sle | sgt | sge => cases hkb
    | _ => cases hkb
  | _ => cases hkb

private theorem unsigned_lt_cmp_const {o : CmpOp} (hu : isUnsignedOrEqCmp o = true)
    {x₁ x₂ y₁ y₂ : BitVec 64} (h1 : x₁.toNat < y₁.toNat) (h2 : x₂.toNat < y₂.toNat) :
    o.evalBits y₁ x₁ = o.evalBits y₂ x₂ := by
  have hne1 : y₁ ≠ x₁ := fun h => by rw [h] at h1; omega
  have hne2 : y₂ ≠ x₂ := fun h => by rw [h] at h2; omega
  cases o <;> try cases hu
  all_goals
    simp only [CmpOp.evalBits, BitVec.ult_eq_decide, BitVec.ule_eq_decide]
    first
    | rw [decide_eq_false hne1, decide_eq_false hne2]
    | rw [decide_eq_true hne1, decide_eq_true hne2]
    | rw [decide_eq_true (by omega), decide_eq_true (by omega)]
    | rw [decide_eq_false (by omega), decide_eq_false (by omega)]

private theorem bv64_allOnes_sub_toNat (b : BitVec 64) :
    (BitVec.allOnes 64 - b).toNat = 2 ^ 64 - 1 - b.toNat := by
  have h1 : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
  have h2 := b.isLt
  rw [BitVec.toNat_sub, h1]; omega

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
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb, vi.knownBool = some kb → o.evalBits a₁ b₁ = kb) := by
  dsimp only [checkCmpBits] at hchk; cases hchk
  rcases ha with ⟨rfl, hsa⟩; rcases hb with ⟨rfl, hsb⟩
  have hl_ok : ∀ (bval : Bool), o.evalBits a₁ b₁ = bval →
      ∀ ref ∈ (let p := match la, sb with
        | some lvl, .range lo hi _ => if lo == hi then scalCmpRefs o lvl lo else ([], [])
        | _, _ => ([], [])
        if bval then p.1 else p.2),
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro bval hres ref href
    cases hla_eq : la with
    | none => rw [hla_eq] at href; cases bval <;> cases href
    | some lvl =>
      rw [hla_eq] at href
      cases sb with
      | range lo hi _ =>
        dsimp only at href
        by_cases heq : (lo == hi) = true
        · rw [ite_pos_p heq] at href; rw [beq_iff_eq] at heq
          obtain ⟨hl_lt, hl1, _⟩ := hla lvl hla_eq
          rcases hsb with ⟨hlo_b, hhi_b, _⟩
          cases bval
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).2 hres ref href
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).1 hres ref href
        · rw [ite_neg_p heq] at href; cases bval <;> cases href
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
        cases bval <;> cases href
  have hr_ok : ∀ (bval : Bool), o.evalBits a₁ b₁ = bval →
      ∀ ref ∈ (let p := match lb, sa with
        | some lvl, .range lo hi _ =>
            if lo == hi then scalCmpRefs (swapCmpOp o) lvl lo else ([], [])
        | _, _ => ([], [])
        if bval then p.1 else p.2),
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro bval hres ref href
    cases hlb_eq : lb with
    | none => rw [hlb_eq] at href; cases bval <;> cases href
    | some lvl =>
      rw [hlb_eq] at href
      cases sa with
      | range lo hi _ =>
        dsimp only at href
        by_cases heq : (lo == hi) = true
        · rw [ite_pos_p heq] at href; rw [beq_iff_eq] at heq
          obtain ⟨hl_lt, hl1, _⟩ := hlb lvl hlb_eq
          rcases hsa with ⟨hlo_a, hhi_a, _⟩
          have hsw : (swapCmpOp o).evalBits b₁ a₁ = bval := by
            rw [swapCmpOp_evalBits]; exact hres
          cases bval
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).2 hsw ref href
          · exact (scalCmpRefs_sound hl_lt hl1 (by omega)).1 hsw ref href
        · rw [ite_neg_p heq] at href; cases bval <;> cases href
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
        cases bval <;> cases href
  refine ⟨⟨rfl, trivial⟩, fun ht ref href => ?_, fun hf ref href => ?_,
    fun kb hkb => scalCmpKnownBool_sound hsa hsb hkb⟩
  · rcases List.mem_append.mp href with h1 | h2
    · exact hl_ok true ht ref h1
    · exact hr_ok true ht ref h2
  · rcases List.mem_append.mp href with h1 | h2
    · exact hl_ok false hf ref h1
    · exact hr_ok false hf ref h2

private theorem optPtr_zero_cmp_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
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
    have hne1 := hvp.valid₁.add_ofNat_ne_zero hr hoff_sl
    have hne2 := hvp.valid₂.add_ofNat_ne_zero hr (by rw [← hvp.sameSize r hr]; exact hoff_sl)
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
        exact ⟨hl_lt, hr, fun y₁ y₂ hy1 hy2 _ => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          exact hptr_ok⟩
    rcases ho with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, CmpOp.evalBits]
      exact ⟨by simp [decide_eq_false hne1, decide_eq_false hne2],
        (fun _ _ h => by cases h), fun _ => href_ok⟩
    · simp only [CmpOp.evalBits]
      exact ⟨by simp [decide_eq_true hne1, decide_eq_true hne2],
        fun _ => href_ok, (fun _ _ h => by cases h)⟩

private theorem optHdr_zero_cmp_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {r : RegionId} (hr : r < cfg.numRegions) {off : Nat}
    (lp : Option Nat) {p₁ p₂ : BitVec 64}
    (hp : ValRel cfg ρ₁ ρ₂ (.optHdr r off) i64 p₁ p₂) :
    (∀ l, lp = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some p₁ ∧ lookupLvl vs₂ nv i64 l = some p₂) →
    o.evalBits p₁ 0#64 = o.evalBits p₂ 0#64 ∧
      (o.evalBits p₁ 0#64 = true →
        ∀ ref ∈ (if o == .eq then ([] : List BranchRef)
          else match lp with | some l => [.hdrNonNull l r off] | none => []),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits p₁ 0#64 = false →
        ∀ ref ∈ (if o == .eq then
          match lp with | some l => [.hdrNonNull l r off] | none => []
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
  rcases hp with ⟨_, ⟨rfl, rfl⟩ | ⟨hoff_sl, rfl, rfl⟩⟩
  · rcases ho with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, CmpOp.evalBits]
      exact ⟨trivial, (fun _ _ h => by cases h), (fun h _ _ => by simp at h)⟩
    · simp only [CmpOp.evalBits]
      exact ⟨trivial, (fun h _ _ => by simp at h), (fun _ _ h => by cases h)⟩
  · have hne1 := hvp.valid₁.add_ofNat_ne_zero hr hoff_sl
    have hne2 := hvp.valid₂.add_ofNat_ne_zero hr (by rw [← hvp.sameSize r hr]; exact hoff_sl)
    have hhdr_ok : ValRel cfg ρ₁ ρ₂ (.hdr r off off 0) i64
        (ρ₁.base r + BitVec.ofNat 64 off) (ρ₂.base r + BitVec.ofNat 64 off) :=
      ⟨hr, off, Nat.le_refl _, Nat.le_refl _, by simp, hoff_sl, rfl, rfl⟩
    have href_ok : ∀ ref ∈ (match lp with | some l => [BranchRef.hdrNonNull l r off] | none => []),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
      intro ref href
      cases lp with
      | none => cases href
      | some l =>
        simp only [List.mem_singleton] at href; subst href
        obtain ⟨hl_lt, hl1, hl2⟩ := hlp l rfl
        exact ⟨hl_lt, hr, fun y₁ y₂ hy1 hy2 _ => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          exact hhdr_ok⟩
    rcases ho with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, CmpOp.evalBits]
      exact ⟨by simp [decide_eq_false hne1, decide_eq_false hne2],
        (fun _ _ h => by cases h), fun _ => href_ok⟩
    · simp only [CmpOp.evalBits]
      exact ⟨by simp [decide_eq_true hne1, decide_eq_true hne2],
        fun _ => href_ok, (fun _ _ h => by cases h)⟩

private theorem checkCmpBits_ord_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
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
  have hf1 := hvp.valid₁.fits r₁ hr
  have hf2 := hvp.valid₂.fits r₁ hr
  have hsz := hvp.sameSize r₁ hr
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
    cases hir : isInRegKind r₁ ky with
    | false => rw [hir] at href; cases href
    | true =>
      rw [hir] at href; simp only [↓reduceIte] at href
      obtain ⟨oy', hoy', heq1, _⟩ := isInRegKind_sound hir hy
      have hoy_eq := hvp.valid₁.add_ofNat_inj hr hoy (by omega) heq1
      cases lx with
      | none => cases href
      | some l =>
        simp only [List.mem_singleton] at href; subst href
        obtain ⟨hl_lt, hl1, hl2⟩ := hlx l rfl
        exact ⟨hl_lt, hr, fun y₁ y₂ hy1 hy2 _ => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          exact ⟨hr, ox, by omega, rfl, rfl⟩⟩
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
        have hoy_eq := hvp.valid₁.add_ofNat_inj hr hoy hoy' heq1
        obtain ⟨hl_lt, hl1, hl2⟩ := hlx l rfl
        exact ⟨hl_lt, hr, fun y₁ y₂ hy1 hy2 lo' sl hpr => by
          obtain ⟨rfl, rfl⟩ := huniq64 hl1 hl2 y₁ y₂ hy1 hy2
          rcases hpr with ⟨_, hsl, ox', hlo', hhi', heqx, _⟩
          have hox_eq := hvp.valid₁.add_ofNat_inj hr hox (by omega) heqx
          exact ⟨hr, hsl, ox, by omega, by omega, rfl, rfl⟩⟩
  rcases ho with rfl | rfl | rfl | rfl
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat <
        (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat <
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, BitVec.ult_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_strict la hb hob (by
        simp only [CmpOp.evalBits, BitVec.ult_eq_decide, decide_eq_true_eq] at ht; omega) hla,
      fun hf => hmk_gelo la hb hoa hob (by
        simp only [CmpOp.evalBits, BitVec.ult_eq_decide, decide_eq_false_iff_not] at hf; omega) hla⟩
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat ≤
        (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat ≤
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, BitVec.ule_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_gelo lb ha hob hoa (by
        simp only [CmpOp.evalBits, BitVec.ule_eq_decide, decide_eq_true_eq] at ht; omega) hlb,
      fun hf => hmk_strict lb ha hoa (by
        simp only [CmpOp.evalBits, BitVec.ule_eq_decide, decide_eq_false_iff_not] at hf; omega) hlb⟩
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat <
        (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat <
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, BitVec.ult_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_strict lb ha hoa (by
        simp only [CmpOp.evalBits, BitVec.ult_eq_decide, decide_eq_true_eq] at ht; omega) hlb,
      fun hf => hmk_gelo lb ha hob hoa (by
        simp only [CmpOp.evalBits, BitVec.ult_eq_decide, decide_eq_false_iff_not] at hf; omega) hlb⟩
  · have hiff : (ρ₁.base r₁ + BitVec.ofNat 64 ob).toNat ≤
        (ρ₁.base r₁ + BitVec.ofNat 64 oa).toNat ↔
        (ρ₂.base r₁ + BitVec.ofNat 64 ob).toNat ≤
        (ρ₂.base r₁ + BitVec.ofNat 64 oa).toNat := by omega
    refine ⟨by simp only [CmpOp.evalBits, BitVec.ule_eq_decide]; exact decide_eq_decide.mpr hiff,
      fun ht => hmk_gelo la hb hoa hob (by
        simp only [CmpOp.evalBits, BitVec.ule_eq_decide, decide_eq_true_eq] at ht; omega) hla,
      fun hf => hmk_strict la hb hob (by
        simp only [CmpOp.evalBits, BitVec.ule_eq_decide, decide_eq_false_iff_not] at hf; omega) hla⟩

private theorem eqNe_eval_of_iff {o : CmpOp} (ho : o = .eq ∨ o = .ne)
    {x₁ x₂ y₁ y₂ : BitVec 64} (hiff : x₁ = y₁ ↔ x₂ = y₂) :
    o.evalBits x₁ y₁ = o.evalBits x₂ y₂ := by
  rcases ho with rfl | rfl
  · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr hiff
  · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr (not_congr hiff)

private theorem code_pair_eqNe {ρ₁ ρ₂ : Placement} {o : CmpOp} (ho : o = .eq ∨ o = .ne)
    {x₁ x₂ y₁ y₂ : BitVec 64}
    (hx : (x₁ = 0 ∧ x₂ = 0) ∨ ∃ f, ρ₁.fnAddr f = some x₁ ∧ ρ₂.fnAddr f = some x₂)
    (hy : (y₁ = 0 ∧ y₂ = 0) ∨ ∃ g, ρ₁.fnAddr g = some y₁ ∧ ρ₂.fnAddr g = some y₂) :
    o.evalBits x₁ y₁ = o.evalBits x₂ y₂ := by
  have hiff : x₁ = y₁ ↔ x₂ = y₂ := by
    rcases hx with ⟨rfl, rfl⟩ | ⟨f, hf1, hf2⟩
    · rcases hy with ⟨rfl, rfl⟩ | ⟨g, hg1, hg2⟩
      · exact Iff.rfl
      · exact ⟨fun h => absurd h.symm (ρ₁.code.fnNonNull g y₁ hg1),
               fun h => absurd h.symm (ρ₂.code.fnNonNull g y₂ hg2)⟩
    · rcases hy with ⟨rfl, rfl⟩ | ⟨g, hg1, hg2⟩
      · exact ⟨fun h => absurd h (ρ₁.code.fnNonNull f x₁ hf1),
               fun h => absurd h (ρ₂.code.fnNonNull f x₂ hf2)⟩
      · constructor
        · intro h; subst h
          have hfg := ρ₁.code.fnInj f g x₁ hf1 hg1; subst hfg
          rw [hf2] at hg2; cases hg2; rfl
        · intro h; subst h
          have hfg := ρ₂.code.fnInj f g x₂ hf2 hg2; subst hfg
          rw [hf1] at hg1; cases hg1; rfl
  exact eqNe_eval_of_iff ho hiff

private theorem optCode_zero_eqNe_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne)
    {as bs : List Ty} {aks rks : List RKind} (lx : Option Nat) {x₁ x₂ : BitVec 64}
    (hx : ValRel cfg ρ₁ ρ₂ (.optCodePtr as bs aks rks) i64 x₁ x₂)
    (hlx : ∀ l, lx = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some x₁ ∧ lookupLvl vs₂ nv i64 l = some x₂) :
    o.evalBits x₁ 0#64 = o.evalBits x₂ 0#64 ∧
    (o.evalBits x₁ 0#64 = true →
      ∀ ref ∈ (if o == .eq then [] else
        match lx with | some l => [BranchRef.codePtrNonNull l as bs aks rks] | none => []),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits x₁ 0#64 = false →
      ∀ ref ∈ (if o == .eq then
        match lx with | some l => [BranchRef.codePtrNonNull l as bs aks rks] | none => []
        else []),
        BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  have hx_raw : (x₁ = 0 ∧ x₂ = 0) ∨ ∃ f, ρ₁.fnAddr f = some x₁ ∧ ρ₂.fnAddr f = some x₂ :=
    hx.imp id fun ⟨f, h1, h2, _, _⟩ => ⟨f, h1, h2⟩
  have heq := code_pair_eqNe ho hx_raw (Or.inl ⟨rfl, rfl⟩)
  have hmk : x₁ ≠ 0#64 → ∀ ref ∈ (match lx with
      | some l => [BranchRef.codePtrNonNull l as bs aks rks] | none => []),
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro hne ref href
    cases lx with
    | none => cases href
    | some l =>
      simp only [List.mem_singleton] at href; subst href
      obtain ⟨hl_lt, hl1, _⟩ := hlx l rfl
      refine ⟨hl_lt, fun v₁ v₂ hv1 _ hvr => ?_⟩
      rw [hl1] at hv1; cases hv1
      rcases hvr with ⟨h0, _⟩ | hok
      · exact absurd h0 hne
      · exact hok
  cases lx with
  | none =>
    rcases ho with rfl | rfl
    · refine ⟨heq, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
    · refine ⟨heq, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | some l =>
    rcases ho with rfl | rfl
    · refine ⟨heq, fun _ _ h => by simp at h, fun hf ref href => ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte] at href
      have hne : x₁ ≠ 0#64 := fun h0 => by simp [CmpOp.evalBits, h0] at hf
      exact hmk hne ref href
    · refine ⟨heq, fun ht ref href => ?_, fun _ _ h => by simp at h⟩
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at href
      have hne : x₁ ≠ 0#64 := fun h0 => by simp [CmpOp.evalBits, h0] at ht
      exact hmk hne ref href

private theorem opt_pair_eqNe {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {o : CmpOp} (ho : o = .eq ∨ o = .ne)
    {r : RegionId} (hr : r < cfg.numRegions) {x₁ x₂ y₁ y₂ : BitVec 64}
    (hx : (x₁ = 0 ∧ x₂ = 0) ∨ ∃ oa ≤ ρ₁.size r + relocSlack,
      x₁ = ρ₁.base r + BitVec.ofNat 64 oa ∧ x₂ = ρ₂.base r + BitVec.ofNat 64 oa)
    (hy : (y₁ = 0 ∧ y₂ = 0) ∨ ∃ ob ≤ ρ₁.size r + relocSlack,
      y₁ = ρ₁.base r + BitVec.ofNat 64 ob ∧ y₂ = ρ₂.base r + BitVec.ofNat 64 ob) :
    o.evalBits x₁ y₁ = o.evalBits x₂ y₂ := by
  have hsz := hvp.sameSize r hr
  rcases hx with ⟨rfl, rfl⟩ | ⟨oa, hoa, rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨ob, hob, rfl, rfl⟩
  · rfl
  · have h1 := hvp.valid₁.add_ofNat_ne_zero hr hob
    have h2 := hvp.valid₂.add_ofNat_ne_zero hr (by rw [← hsz]; exact hob)
    exact eqNe_eval_of_iff ho (by simp [Ne.symm h1, Ne.symm h2])
  · have h1 := hvp.valid₁.add_ofNat_ne_zero hr hoa
    have h2 := hvp.valid₂.add_ofNat_ne_zero hr (by rw [← hsz]; exact hoa)
    exact eqNe_eval_of_iff ho (by simp [h1, h2])
  · exact eqNe_eval_of_iff ho ⟨fun h => by rw [hvp.valid₁.add_ofNat_inj hr hoa hob h],
      fun h => by rw [hvp.valid₂.add_ofNat_inj hr (by omega) (by omega) h]⟩

private theorem opt_of_valRel {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {k : RKind} {r : RegionId} {x₁ x₂ : BitVec 64}
    (hv : ValRel cfg ρ₁ ρ₂ k i64 x₁ x₂)
    (hkind : (∃ bnd, k = .optPtr r bnd) ∨ (∃ off, k = .optHdr r off) ∨
      boundedPtrRegion? k = some r ∨ (∃ st, k = .scal (.range 0 0 st))) :
    (x₁ = 0 ∧ x₂ = 0) ∨ ∃ o ≤ ρ₁.size r + relocSlack,
      x₁ = ρ₁.base r + BitVec.ofNat 64 o ∧ x₂ = ρ₂.base r + BitVec.ofNat 64 o := by
  rcases hkind with ⟨bnd, rfl⟩ | ⟨off, rfl⟩ | hbd | ⟨_, rfl⟩
  · rcases hv.2 with h0 | ⟨ox, hox, h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨ox, by cases bnd <;> simp at hox <;> omega, h1, h2⟩
  · rcases hv.2 with h0 | ⟨hox, h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨off, hox, h1, h2⟩
  · obtain ⟨_, ox, hox, h1, h2⟩ := boundedPtrRegion?_sound hbd hv
    exact Or.inr ⟨ox, hox, h1, h2⟩
  · rcases hv with ⟨rfl, _, hhi0, _⟩
    have h0 : x₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    exact Or.inl ⟨h0, h0⟩

private theorem checkCmpBits_eqNe_noRef {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)} {o : CmpOp}
    {a₁ a₂ b₁ b₂ : BitVec 64} (heq : o.evalBits a₁ b₁ = o.evalBits a₂ b₂) :
    ValRel cfg ρ₁ ρ₂ (VarInfo.ofKind (.scal .any)).kind .bool
      (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
    (o.evalBits a₁ b₁ = true → ∀ ref ∈ (VarInfo.ofKind (.scal .any)).trueRefs,
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits a₁ b₁ = false → ∀ ref ∈ (VarInfo.ofKind (.scal .any)).falseRefs,
      BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (∀ kb', (VarInfo.ofKind (.scal .any)).knownBool = some kb' → o.evalBits a₁ b₁ = kb') :=
  ⟨⟨heq, trivial⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ h => by cases h)⟩

private theorem checkCmpBits_eqNe_ptrCatch {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {ka kb : RKind} {vi : VarInfo}
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂)
    (h0 : (match ptrRegion? ka, ptrRegion? kb with
     | some r₁, some r₂ =>
         if r₁ < cfg.numRegions && r₁ == r₂ then some (.ofKind (.scal .any)) else none
     | _, _ => none) = some vi) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true →
        ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
  cases hp1 : ptrRegion? ka with
  | none => rw [hp1] at h0; cases h0
  | some r₁ =>
    cases hp2 : ptrRegion? kb with
    | none => rw [hp1, hp2] at h0; cases h0
    | some r₂ =>
      rw [hp1, hp2] at h0; dsimp only at h0
      by_cases hcond : (r₁ < cfg.numRegions && r₁ == r₂) = true
      · rw [ite_pos_p hcond] at h0; cases h0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨_, rfl⟩
        have ha2 := (ptrRegion?_sound hp1 ha).2
        have hb2 := (ptrRegion?_sound hp2 hb).2
        exact checkCmpBits_eqNe_noRef (eqNe_eval_of_iff ho ⟨fun h => by rw [ha2, hb2, h],
          fun h => by
            rw [ha2, hb2] at h
            simpa [BitVec.add_sub_cancel] using congrArg (· - ρ₁.delta ρ₂ r₁) h⟩)
      · rw [ite_neg_p hcond] at h0; cases h0

private theorem checkCmpBits_eqNe_codePtr_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {la lb : Option Nat}
    {as bs : List Ty} {aks rks : List RKind} {kb : RKind} {vi : VarInfo}
    (hchk : checkCmpBitsEqNe cfg o la lb (.codePtr as bs aks rks) kb = some vi)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ (.codePtr as bs aks rks) i64 a₁ a₂)
    (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true → ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
  have ha_raw : ∃ f, ρ₁.fnAddr f = some a₁ ∧ ρ₂.fnAddr f = some a₂ :=
    let ⟨f, h1, h2, _, _⟩ := ha; ⟨f, h1, h2⟩
  cases kb with
  | codePtr _ _ _ _ =>
    have hb_raw : ∃ f, ρ₁.fnAddr f = some b₁ ∧ ρ₂.fnAddr f = some b₂ :=
      let ⟨f, h1, h2, _, _⟩ := hb; ⟨f, h1, h2⟩
    cases hchk; exact checkCmpBits_eqNe_noRef (code_pair_eqNe ho (Or.inr ha_raw) (Or.inr hb_raw))
  | optCodePtr _ _ _ _ =>
    have hb_raw : (b₁ = 0 ∧ b₂ = 0) ∨ ∃ f, ρ₁.fnAddr f = some b₁ ∧ ρ₂.fnAddr f = some b₂ :=
      hb.imp id fun ⟨f, h1, h2, _, _⟩ => ⟨f, h1, h2⟩
    cases hchk; exact checkCmpBits_eqNe_noRef (code_pair_eqNe ho (Or.inr ha_raw) hb_raw)
  | scal si =>
    cases si with
    | range lo hi _ =>
      cases lo with
      | succ _ => cases hchk
      | zero =>
        cases hi with
        | succ _ => cases hchk
        | zero =>
          cases hchk
          rcases hb with ⟨rfl, _, hhi0, _⟩
          obtain rfl : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
          exact checkCmpBits_eqNe_noRef (code_pair_eqNe ho (Or.inr ha_raw) (Or.inl ⟨rfl, rfl⟩))
    | _ => cases hchk
  | _ => cases hchk

private theorem checkCmpBits_eqNe_optCodePtr_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {la lb : Option Nat}
    {as bs : List Ty} {aks rks : List RKind} {kb : RKind} {vi : VarInfo}
    (hchk : checkCmpBitsEqNe cfg o la lb (.optCodePtr as bs aks rks) kb = some vi)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ (.optCodePtr as bs aks rks) i64 a₁ a₂)
    (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂)
    (hla : ∀ l, la = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some a₁ ∧ lookupLvl vs₂ nv i64 l = some a₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true → ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
  have ha_raw : (a₁ = 0 ∧ a₂ = 0) ∨ ∃ f, ρ₁.fnAddr f = some a₁ ∧ ρ₂.fnAddr f = some a₂ :=
    ha.imp id fun ⟨f, h1, h2, _, _⟩ => ⟨f, h1, h2⟩
  cases kb with
  | codePtr _ _ _ _ =>
    have hb_raw : ∃ f, ρ₁.fnAddr f = some b₁ ∧ ρ₂.fnAddr f = some b₂ :=
      let ⟨f, h1, h2, _, _⟩ := hb; ⟨f, h1, h2⟩
    cases hchk; exact checkCmpBits_eqNe_noRef (code_pair_eqNe ho ha_raw (Or.inr hb_raw))
  | optCodePtr _ _ _ _ =>
    have hb_raw : (b₁ = 0 ∧ b₂ = 0) ∨ ∃ f, ρ₁.fnAddr f = some b₁ ∧ ρ₂.fnAddr f = some b₂ :=
      hb.imp id fun ⟨f, h1, h2, _, _⟩ => ⟨f, h1, h2⟩
    cases hchk; exact checkCmpBits_eqNe_noRef (code_pair_eqNe ho ha_raw hb_raw)
  | scal si =>
    cases si with
    | range lo hi st =>
      cases lo with
      | succ _ => cases hchk
      | zero =>
        cases hi with
        | succ _ => cases hchk
        | zero =>
          have h0 : checkCmpBitsEqNe cfg o la lb (.optCodePtr as bs aks rks)
              (.scal (.range 0 0 st)) =
              let refs := Option.rec [] (fun l => [BranchRef.codePtrNonNull l as bs aks rks]) la
              some (if o == .eq then ⟨.scal .any, [], refs, none⟩
                else ⟨.scal .any, refs, [], none⟩) := by cases la <;> rfl
          rw [h0] at hchk; cases hchk
          rcases hb with ⟨rfl, _, hhi0, _⟩
          obtain rfl : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
          obtain ⟨heq, htr, hfl⟩ := optCode_zero_eqNe_sound ho la ha hla
          cases la <;> (
            by_cases ho_eq : o == .eq <;>
              simp only [ho_eq, Bool.false_eq_true, ↓reduceIte] at htr hfl ⊢ <;>
              exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩)
    | _ => cases hchk
  | _ => cases hchk

private theorem checkCmpBits_eqNe_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {la lb : Option Nat} {ka kb : RKind} {vi : VarInfo}
    (hchk : checkCmpBitsEqNe cfg o la lb ka kb = some vi)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂)
    (hla : ∀ l, la = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some a₁ ∧ lookupLvl vs₂ nv i64 l = some a₂)
    (hlb : ∀ l, lb = some l →
      l < nv ∧ lookupLvl vs₁ nv i64 l = some b₁ ∧ lookupLvl vs₂ nv i64 l = some b₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
      (o.evalBits a₁ b₁ = true → ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (o.evalBits a₁ b₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
  have hcomm : ∀ x : BitVec 64, o.evalBits 0#64 x = o.evalBits x 0#64 := fun x => by
    rcases ho with rfl | rfl <;> simp only [CmpOp.evalBits]
    · exact decide_eq_decide.mpr eq_comm
    · exact decide_eq_decide.mpr ne_comm
  have hbd_kb : ∀ {r : RegionId},
      ((∃ bnd, ka = .optPtr r bnd) ∨ (∃ off, ka = .optHdr r off)) →
      (match boundedPtrRegion? kb with
       | some r' =>
           if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
       | none => none) = some vi →
      ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
        (o.evalBits a₁ b₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (o.evalBits a₁ b₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
    intro r hka_kind h0
    cases hbd : boundedPtrRegion? kb with
    | none => rw [hbd] at h0; cases h0
    | some r' =>
      rw [hbd] at h0; dsimp only at h0
      by_cases hc : (r < cfg.numRegions && r == r') = true
      · rw [ite_pos_p hc] at h0; cases h0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hr, hreq⟩; subst hreq
        have hka_opt := hka_kind.elim (fun h => opt_of_valRel ha (Or.inl h))
          (fun h => opt_of_valRel ha (Or.inr (Or.inl h)))
        exact checkCmpBits_eqNe_noRef
          (opt_pair_eqNe hvp ho hr hka_opt (opt_of_valRel hb (Or.inr (Or.inr (Or.inl hbd)))))
      · rw [ite_neg_p hc] at h0; cases h0
  have hbd_ka : ∀ {r' : RegionId},
      ((∃ bnd, kb = .optPtr r' bnd) ∨ (∃ off, kb = .optHdr r' off)) →
      (match boundedPtrRegion? ka with
       | some r =>
           if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
       | none => none) = some vi →
      ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
        (o.evalBits a₁ b₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (o.evalBits a₁ b₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
    intro r' hkb_kind h0
    cases hbd : boundedPtrRegion? ka with
    | none => rw [hbd] at h0; cases h0
    | some r =>
      rw [hbd] at h0; dsimp only at h0
      by_cases hc : (r < cfg.numRegions && r == r') = true
      · rw [ite_pos_p hc] at h0; cases h0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hr, hreq⟩; subst hreq
        have hkb_opt := hkb_kind.elim (fun h => opt_of_valRel hb (Or.inl h))
          (fun h => opt_of_valRel hb (Or.inr (Or.inl h)))
        exact checkCmpBits_eqNe_noRef
          (opt_pair_eqNe hvp ho hr (opt_of_valRel ha (Or.inr (Or.inr (Or.inl hbd)))) hkb_opt)
      · rw [ite_neg_p hc] at h0; cases h0
  have hsame_opt : ∀ {r r' : RegionId},
      ((∃ bnd, ka = .optPtr r bnd) ∨ (∃ off, ka = .optHdr r off)) →
      ((∃ bnd, kb = .optPtr r' bnd) ∨ (∃ off, kb = .optHdr r' off)) →
      (if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none) = some vi →
      ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
        (o.evalBits a₁ b₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (o.evalBits a₁ b₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
    intro r r' hka_k hkb_k h0
    by_cases hc : (r < cfg.numRegions && r == r') = true
    · rw [ite_pos_p hc] at h0; cases h0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hr, rfl⟩
      have h1 := hka_k.elim (fun h => opt_of_valRel ha (Or.inl h))
        (fun h => opt_of_valRel ha (Or.inr (Or.inl h)))
      have h2 := hkb_k.elim (fun h => opt_of_valRel hb (Or.inl h))
        (fun h => opt_of_valRel hb (Or.inr (Or.inl h)))
      exact checkCmpBits_eqNe_noRef (opt_pair_eqNe hvp ho hr h1 h2)
    · rw [ite_neg_p hc] at h0; cases h0
  cases ka with
  | optPtrOff _ | wrapLimit _ =>
    cases kb with
    | scal si =>
      cases si with
      | range lo hi _ => cases lo <;> cases hi <;> cases hchk
      | _ => cases hchk
    | _ => cases hchk
  | codePtr _ _ _ _ => exact checkCmpBits_eqNe_codePtr_sound ho hchk ha hb
  | optCodePtr _ _ _ _ => exact checkCmpBits_eqNe_optCodePtr_sound ho hchk ha hb hla
  | optPtr r bnd =>
    cases kb with
    | optPtr r' _ => exact hsame_opt (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩) hchk
    | optHdr r' _ => exact hsame_opt (Or.inl ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) hchk
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ => exact hbd_kb (Or.inl ⟨_, rfl⟩) hchk
    | scal si =>
      cases si with
      | range lo hi st =>
        cases lo with
        | succ _ => exact hbd_kb (Or.inl ⟨_, rfl⟩) hchk
        | zero =>
          cases hi with
          | succ _ => exact hbd_kb (Or.inl ⟨_, rfl⟩) hchk
          | zero =>
            have h0 : checkCmpBitsEqNe cfg o la lb (.optPtr r bnd) (.scal (.range 0 0 st)) =
                if r < cfg.numRegions then
                  let refs := Option.rec [] (fun l => [BranchRef.ptrNonNull l r bnd]) la
                  some (if o == .eq then ⟨.scal .any, [], refs, none⟩
                    else ⟨.scal .any, refs, [], none⟩)
                else none := by cases la <;> rfl
            rw [h0] at hchk
            by_cases hr : r < cfg.numRegions
            · rw [ite_pos_p hr] at hchk; cases hchk
              rcases hb with ⟨rfl, _, hhi0, _⟩
              obtain rfl : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
              obtain ⟨heq, htr, hfl⟩ := optPtr_zero_cmp_sound hvp ho hr la ha hla
              cases la <;> (
                by_cases ho_eq : o == .eq <;>
                  simp only [ho_eq, Bool.false_eq_true, ↓reduceIte] at htr hfl ⊢ <;>
                  exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩)
            · rw [ite_neg_p hr] at hchk; cases hchk
      | _ => exact hbd_kb (Or.inl ⟨_, rfl⟩) hchk
  | optHdr r off =>
    cases kb with
    | optHdr r' _ => exact hsame_opt (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) hchk
    | optPtr r' _ => exact hsame_opt (Or.inr ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩) hchk
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ => exact hbd_kb (Or.inr ⟨_, rfl⟩) hchk
    | scal si =>
      cases si with
      | range lo hi st =>
        cases lo with
        | succ _ => exact hbd_kb (Or.inr ⟨_, rfl⟩) hchk
        | zero =>
          cases hi with
          | succ _ => exact hbd_kb (Or.inr ⟨_, rfl⟩) hchk
          | zero =>
            have h0 : checkCmpBitsEqNe cfg o la lb (.optHdr r off) (.scal (.range 0 0 st)) =
                if r < cfg.numRegions then
                  let refs := Option.rec [] (fun l => [BranchRef.hdrNonNull l r off]) la
                  some (if o == .eq then ⟨.scal .any, [], refs, none⟩
                    else ⟨.scal .any, refs, [], none⟩)
                else none := by cases la <;> rfl
            rw [h0] at hchk
            by_cases hr : r < cfg.numRegions
            · rw [ite_pos_p hr] at hchk; cases hchk
              rcases hb with ⟨rfl, _, hhi0, _⟩
              obtain rfl : b₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
              obtain ⟨heq, htr, hfl⟩ := optHdr_zero_cmp_sound hvp ho hr la ha hla
              cases la <;> (
                by_cases ho_eq : o == .eq <;>
                  simp only [ho_eq, Bool.false_eq_true, ↓reduceIte] at htr hfl ⊢ <;>
                  exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩)
            · rw [ite_neg_p hr] at hchk; cases hchk
      | _ => exact hbd_kb (Or.inr ⟨_, rfl⟩) hchk
  | scal si =>
    have hscal_bad : (∀ st, si ≠ .range 0 0 st) →
        ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
          (o.evalBits a₁ b₁ = true →
            ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
          (o.evalBits a₁ b₁ = false →
            ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
          (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
      intro hnz
      cases si with
      | range l1 h1 _ =>
        cases l1 with
        | succ _ =>
          cases kb with
          | scal si2 =>
            cases si2 with
            | range l2 h2 _ => cases l2 <;> cases h2 <;> cases hchk
            | _ => cases hchk
          | _ => cases hchk
        | zero =>
          cases h1 with
          | zero => exact absurd rfl (hnz _)
          | succ _ =>
            cases kb with
            | scal si2 =>
              cases si2 with
              | range l2 h2 _ => cases l2 <;> cases h2 <;> cases hchk
              | _ => cases hchk
            | _ => cases hchk
      | _ =>
        cases kb with
        | scal si2 =>
          cases si2 with
          | range l2 h2 _ => cases l2 <;> cases h2 <;> cases hchk
          | _ => cases hchk
        | _ => cases hchk
    cases si with
    | range lo hi st =>
      cases lo with
      | succ _ => exact hscal_bad (fun _ h => by cases h)
      | zero =>
        cases hi with
        | succ _ => exact hscal_bad (fun _ h => by cases h)
        | zero =>
          have h14_arm :
              (match boundedPtrRegion? kb with
               | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
               | none => none) = some vi →
              ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
                (o.evalBits a₁ b₁ = true →
                  ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
                (o.evalBits a₁ b₁ = false →
                  ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
                (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
            intro h14
            cases hbd : boundedPtrRegion? kb with
            | none => rw [hbd] at h14; cases h14
            | some r =>
              rw [hbd] at h14; dsimp only at h14
              by_cases hr : r < cfg.numRegions
              · rw [ite_pos_p hr] at h14; cases h14
                exact checkCmpBits_eqNe_noRef (opt_pair_eqNe hvp ho hr
                  (opt_of_valRel ha (Or.inr (Or.inr (Or.inr ⟨st, rfl⟩))))
                  (opt_of_valRel hb (Or.inr (Or.inr (Or.inl hbd)))))
              · rw [ite_neg_p hr] at h14; cases h14
          cases kb with
          | optPtr r bnd =>
            have h0 : checkCmpBitsEqNe cfg o la lb (.scal (.range 0 0 st)) (.optPtr r bnd) =
                if r < cfg.numRegions then
                  let refs := Option.rec [] (fun l => [BranchRef.ptrNonNull l r bnd]) lb
                  some (if o == .eq then ⟨.scal .any, [], refs, none⟩
                    else ⟨.scal .any, refs, [], none⟩)
                else none := by cases lb <;> rfl
            rw [h0] at hchk
            by_cases hr : r < cfg.numRegions
            · rw [ite_pos_p hr] at hchk; cases hchk
              rcases ha with ⟨rfl, _, hhi0, _⟩
              obtain rfl : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
              rw [hcomm b₁, hcomm b₂]
              obtain ⟨heq, htr, hfl⟩ := optPtr_zero_cmp_sound hvp ho hr lb hb hlb
              cases lb <;> (
                by_cases ho_eq : o == .eq <;>
                  simp only [ho_eq, Bool.false_eq_true, ↓reduceIte] at htr hfl ⊢ <;>
                  exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩)
            · rw [ite_neg_p hr] at hchk; cases hchk
          | optHdr r off =>
            have h0 : checkCmpBitsEqNe cfg o la lb (.scal (.range 0 0 st)) (.optHdr r off) =
                if r < cfg.numRegions then
                  let refs := Option.rec [] (fun l => [BranchRef.hdrNonNull l r off]) lb
                  some (if o == .eq then ⟨.scal .any, [], refs, none⟩
                    else ⟨.scal .any, refs, [], none⟩)
                else none := by cases lb <;> rfl
            rw [h0] at hchk
            by_cases hr : r < cfg.numRegions
            · rw [ite_pos_p hr] at hchk; cases hchk
              rcases ha with ⟨rfl, _, hhi0, _⟩
              obtain rfl : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
              rw [hcomm b₁, hcomm b₂]
              obtain ⟨heq, htr, hfl⟩ := optHdr_zero_cmp_sound hvp ho hr lb hb hlb
              cases lb <;> (
                by_cases ho_eq : o == .eq <;>
                  simp only [ho_eq, Bool.false_eq_true, ↓reduceIte] at htr hfl ⊢ <;>
                  exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩)
            · rw [ite_neg_p hr] at hchk; cases hchk
          | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _ => exact h14_arm hchk
          | codePtr _ _ _ _ =>
            cases hchk
            rcases ha with ⟨rfl, _, hhi0, _⟩
            obtain rfl : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            have hb_raw : ∃ f, ρ₁.fnAddr f = some b₁ ∧ ρ₂.fnAddr f = some b₂ :=
              let ⟨f, h1, h2, _, _⟩ := hb; ⟨f, h1, h2⟩
            exact checkCmpBits_eqNe_noRef (code_pair_eqNe ho (Or.inl ⟨rfl, rfl⟩) (Or.inr hb_raw))
          | optCodePtr as bs aks rks =>
            have h0 : checkCmpBitsEqNe cfg o la lb (.scal (.range 0 0 st))
                (.optCodePtr as bs aks rks) =
                let refs := Option.rec []
                  (fun l => [BranchRef.codePtrNonNull l as bs aks rks]) lb
                some (if o == .eq then ⟨.scal .any, [], refs, none⟩
                  else ⟨.scal .any, refs, [], none⟩) := by cases lb <;> rfl
            rw [h0] at hchk; cases hchk
            rcases ha with ⟨rfl, _, hhi0, _⟩
            obtain rfl : a₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            rw [hcomm b₁, hcomm b₂]
            obtain ⟨heq, htr, hfl⟩ := optCode_zero_eqNe_sound ho lb hb hlb
            cases lb <;> (
              by_cases ho_eq : o == .eq <;>
                simp only [ho_eq, Bool.false_eq_true, ↓reduceIte] at htr hfl ⊢ <;>
                exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩)
          | scal si2 =>
            cases si2 with
            | range l2 h2 _ => cases l2 <;> cases h2 <;> cases hchk
            | _ => cases hchk
    | _ => exact hscal_bad (fun _ h => by cases h)
  | ptr r0 b0 =>
    cases kb with
    | optPtr r' _ => exact hbd_ka (Or.inl ⟨_, rfl⟩) hchk
    | optHdr r' _ => exact hbd_ka (Or.inr ⟨_, rfl⟩) hchk
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
    | scal si2 =>
      cases si2 with
      | range l2 h2 st2 =>
        cases l2 with
        | succ _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
        | zero =>
          cases h2 with
          | succ _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
          | zero =>
            change (match boundedPtrRegion? (.ptr r0 b0) with
              | some r => if r < cfg.numRegions then some (.ofKind (.scal .any)) else none
              | none => none) = some vi at hchk
            cases hbd : boundedPtrRegion? (.ptr r0 b0) with
            | none => rw [hbd] at hchk; cases hchk
            | some r =>
              rw [hbd] at hchk; dsimp only at hchk
              by_cases hr : r < cfg.numRegions
              · rw [ite_pos_p hr] at hchk; cases hchk
                exact checkCmpBits_eqNe_noRef (opt_pair_eqNe hvp ho hr
                  (opt_of_valRel ha (Or.inr (Or.inr (Or.inl hbd))))
                  (opt_of_valRel hb (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
              · rw [ite_neg_p hr] at hchk; cases hchk
      | _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
  | hdr r0 l0 h0_h st0 =>
    cases kb with
    | optPtr r' _ => exact hbd_ka (Or.inl ⟨_, rfl⟩) hchk
    | optHdr r' _ => exact hbd_ka (Or.inr ⟨_, rfl⟩) hchk
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | wrapLimit _
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
    | scal si2 =>
      cases si2 with
      | range l2 h2 st2 =>
        cases l2 with
        | succ _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
        | zero =>
          cases h2 with
          | succ _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk
          | zero =>
            change (if r0 < cfg.numRegions then some (.ofKind (.scal .any)) else none) =
              some vi at hchk
            by_cases hr : r0 < cfg.numRegions
            · rw [ite_pos_p hr] at hchk; cases hchk
              exact checkCmpBits_eqNe_noRef (opt_pair_eqNe hvp ho hr
                (opt_of_valRel ha (Or.inr (Or.inr (Or.inl rfl))))
                (opt_of_valRel hb (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
            · rw [ite_neg_p hr] at hchk; cases hchk
      | _ => exact checkCmpBits_eqNe_ptrCatch ho ha hb hchk

private theorem checkCmpBits_eq_nonScal (cfg : RelocCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : RKind) (hns : ka.isScal = false ∨ kb.isScal = false) :
    checkCmpBits cfg 64 o la lb ka kb = checkCmpBitsNonScal cfg o la lb ka kb := by
  cases ka with
  | scal _ =>
    cases kb with
    | scal _ => rcases hns with h | h <;> cases h
    | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => rfl
  | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ => rfl

public theorem checkCmpBits_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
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
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
  have hwrap_side : ∀ {kl ks : RKind} {x₁ x₂ y₁ y₂ : BitVec 64} {op : CmpOp},
      isUnsignedOrEqCmp op = true → isWrapPair cfg kl ks = true →
      ValRel cfg ρ₁ ρ₂ kl i64 x₁ x₂ → ValRel cfg ρ₁ ρ₂ ks i64 y₁ y₂ →
      op.evalBits x₁ y₁ = op.evalBits x₂ y₂ := by
    intro kl ks x₁ x₂ y₁ y₂ op hu hw hxl hys
    have hsw_u : isUnsignedOrEqCmp (swapCmpOp op) = true := by
      cases op <;> first | rfl | cases hu
    cases kl with
    | wrapLimit r =>
      cases ks with
      | scal si =>
        cases si with
        | regCap r' lo_c =>
          dsimp only [isWrapPair] at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
          rcases hw with ⟨hr, rfl⟩
          rcases hxl with ⟨_, rfl, rfl⟩; rcases hys with ⟨rfl, _, _, hhi⟩
          have hf1 := hvp.valid₁.fits r hr; have hf2 := hvp.valid₂.fits r hr
          have hsz := hvp.sameSize r hr; have hpos : 0 < relocSlack := by decide
          have hs1 := bv64_allOnes_sub_toNat (ρ₁.base r)
          have hs2 := bv64_allOnes_sub_toNat (ρ₂.base r)
          exact unsigned_lt_cmp_const hu (by omega) (by omega)
        | totalCap lo_c =>
          dsimp only [isWrapPair] at hw; simp only [decide_eq_true_eq] at hw
          rcases hxl with ⟨_, rfl, rfl⟩; rcases hys with ⟨rfl, _, _, hf1, hf2⟩
          have h1 := hf1 r hw; have h2 := hf2 r hw
          have hs1 := bv64_allOnes_sub_toNat (ρ₁.base r)
          have hs2 := bv64_allOnes_sub_toNat (ρ₂.base r)
          exact unsigned_lt_cmp_const hu (by omega) (by omega)
        | baseCap r' lo_c =>
          dsimp only [isWrapPair] at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
          rcases hw with ⟨_, rfl⟩
          rcases hxl with ⟨_, rfl, rfl⟩; rcases hys with ⟨rfl, _, _, _, hf1, hf2⟩
          have hs1 := bv64_allOnes_sub_toNat (ρ₁.base r)
          have hs2 := bv64_allOnes_sub_toNat (ρ₂.base r)
          exact unsigned_lt_cmp_const hu (by omega) (by omega)
        | range lo_c hi_c _ =>
          dsimp only [isWrapPair] at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          rcases hxl with ⟨hr, rfl, rfl⟩; rcases hys with ⟨rfl, _, hhi, _⟩
          have hf1 := hvp.valid₁.fits r hr; have hf2 := hvp.valid₂.fits r hr
          have hs1 := bv64_allOnes_sub_toNat (ρ₁.base r)
          have hs2 := bv64_allOnes_sub_toNat (ρ₂.base r)
          exact unsigned_lt_cmp_const hu (by omega) (by omega)
        | any | invTotalCap | invBaseCap _ => cases hw
      | _ => cases hw
    | hdr r lo hi step =>
      cases lo with
      | succ _ => cases ks <;> try (rename_i s0; cases s0) <;> cases hw
      | zero =>
        cases hi with
        | succ _ => cases ks <;> try (rename_i s0; cases s0) <;> cases hw
        | zero =>
          cases step with
          | succ _ => cases ks <;> try (rename_i s0; cases s0) <;> cases hw
          | zero =>
            cases ks with
            | scal si =>
              cases si with
              | invTotalCap =>
                change decide (r < cfg.numRegions) = true at hw
                simp only [decide_eq_true_eq] at hw
                rcases hxl with ⟨hr, off, _, hoff0, _, _, rfl, rfl⟩
                rcases hys with ⟨rfl, x, _, hvy, hf1, hf2⟩
                have hoff_eq : off = 0 := by omega
                subst hoff_eq; simp only [BitVec.add_zero]
                have h1 := hf1 r hr; have h2 := hf2 r hr
                rw [← swapCmpOp_evalBits op (ρ₁.base r) y₁,
                  ← swapCmpOp_evalBits op (ρ₂.base r) y₁]
                exact unsigned_lt_cmp_const hsw_u (by omega) (by omega)
              | invBaseCap r' =>
                change (decide (r < cfg.numRegions) && r == r') = true at hw
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
                rcases hw with ⟨_, rfl⟩
                rcases hxl with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
                rcases hys with ⟨rfl, _, x, _, hvy, hf1, hf2⟩
                have hoff_eq : off = 0 := by omega
                subst hoff_eq; simp only [BitVec.add_zero]
                rw [← swapCmpOp_evalBits op (ρ₁.base r) y₁,
                  ← swapCmpOp_evalBits op (ρ₂.base r) y₁]
                exact unsigned_lt_cmp_const hsw_u (by omega) (by omega)
              | _ => cases hw
            | _ => cases hw
    | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _
    | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
      cases ks <;> try (rename_i s0; cases s0) <;> cases hw
  have hnonscal : ∀ (hn : n = 64),
      (ka.isScal = false ∨ kb.isScal = false) →
      ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
        (o.evalBits a₁ b₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (o.evalBits a₁ b₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
    intro hn hns
    subst hn
    rw [checkCmpBits_eq_nonScal cfg o la lb ka kb hns] at hchk
    unfold checkCmpBitsNonScal at hchk
    by_cases hwrap : (isUnsignedOrEqCmp o && (isWrapPair cfg ka kb || isWrapPair cfg kb ka)) = true
    · simp only [hwrap, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hwrap
      refine ⟨⟨?_, trivial⟩, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ h => by cases h)⟩
      rcases hwrap.2 with hw1 | hw2
      · exact hwrap_side hwrap.1 hw1 ha hb
      · rw [← swapCmpOp_evalBits o a₁ b₁, ← swapCmpOp_evalBits o a₂ b₂]
        have hsw_u : isUnsignedOrEqCmp (swapCmpOp o) = true := by
          have hu := hwrap.1; cases o <;> first | rfl | cases hu
        exact hwrap_side hsw_u hw2 hb ha
    · have hwrap_f :
          (isUnsignedOrEqCmp o && (isWrapPair cfg ka kb || isWrapPair cfg kb ka)) = false :=
        Bool.eq_false_iff.mpr hwrap
      simp only [hwrap_f, Bool.false_eq_true, ↓reduceIte] at hchk
      have hord : (o = .ult ∨ o = .ule ∨ o = .ugt ∨ o = .uge) →
          (match boundedPtrRegion? ka, boundedPtrRegion? kb with
          | some r₁, some r₂ =>
              if r₁ < cfg.numRegions && r₁ == r₂ then
                let (tStrict, fStrict) := ordCmpRefs o r₁ la lb ka kb
                some ⟨.scal .any, tStrict, fStrict, none⟩
              else none
          | _, _ => none) = some vi →
          ValRel cfg ρ₁ ρ₂ vi.kind .bool (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) ∧
            (o.evalBits a₁ b₁ = true →
              ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
            (o.evalBits a₁ b₁ = false →
              ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
            (∀ kb', vi.knownBool = some kb' → o.evalBits a₁ b₁ = kb') := by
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
              obtain ⟨heq, htr, hfl⟩ := checkCmpBits_ord_sound hvp ho la lb hr hb1 hb2 ha hb hla hlb
              exact ⟨⟨heq, trivial⟩, htr, hfl, fun _ h => by cases h⟩
            · have hf : (r₁ < cfg.numRegions && r₁ == r₂) = false := Bool.eq_false_iff.mpr hcond
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hord_chk; cases hord_chk
      cases o with
      | eq => exact checkCmpBits_eqNe_sound hvp (Or.inl rfl) hchk ha hb hla hlb
      | ne => exact checkCmpBits_eqNe_sound hvp (Or.inr rfl) hchk ha hb hla hlb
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
      cases ka <;> try cases hka
      cases kb <;> try cases hkb
      exact checkCmpBits_scal_sound hchk ha hb hla hlb

end LeanQbe.T
