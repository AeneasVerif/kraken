module

public import BvDecideQbeTest.AddersBase
public import BvDecideQbeTest.AddersPrefix
public meta import BvDecideQbeTest.AddersBase
public meta import BvDecideQbeTest.AddersPrefix

set_option autoImplicit false

public section

namespace BvDecideQbeTest.Adders

/-! ## 7. Hybrid Adder Combinations & 3-Operand Carry-Save Adder (CSA) -/

/-- Kogge-Stone slice adder over `[lo .. lo + len)` with explicit carry-in `cin : BitVec 1`. -/
@[expose] def koggeStoneSlice {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : BitVec 1) :
    BitVec len × BitVec 1 :=
  match len with
  | 0 => (0#0, cin)
  | n + 1 =>
    let a' := BitVec.extractLsb' lo (n + 1) a
    let b' := BitVec.extractLsb' lo (n + 1) b
    let p0 := a' ^^^ b'
    let g0 := injectCin (n + 1) (a' &&& b') p0 cin
    let (gFinal, _) := koggeStoneLoop g0 p0 1 (by decide)
    let cVec := (gFinal <<< 1) ||| BitVec.setWidth (n + 1) cin
    (p0 ^^^ cVec, bit1 gFinal n)

/-- Brent-Kung slice adder over `[lo .. lo + len)` with explicit carry-in `cin : BitVec 1`. -/
@[expose] def brentKungSlice {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : BitVec 1) :
    BitVec len × BitVec 1 :=
  match len with
  | 0 => (0#0, cin)
  | n + 1 =>
    let a' := BitVec.extractLsb' lo (n + 1) a
    let b' := BitVec.extractLsb' lo (n + 1) b
    let p0 := a' ^^^ b'
    let g0 := injectCin (n + 1) (a' &&& b') p0 cin
    let (g1, p1, dTop) := bkUpLoop g0 p0 1 (by decide)
    let (gFinal, _) := bkDownLoop g1 p1 (dTop / 2)
    let cVec := (gFinal <<< 1) ||| BitVec.setWidth (n + 1) cin
    (p0 ^^^ cVec, bit1 gFinal n)

/-- Han-Carlson slice adder over `[lo .. lo + len)` with explicit carry-in `cin : BitVec 1`. -/
@[expose] def hanCarlsonSlice {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : BitVec 1) :
    BitVec len × BitVec 1 :=
  match len with
  | 0 => (0#0, cin)
  | n + 1 =>
    let a' := BitVec.extractLsb' lo (n + 1) a
    let b' := BitVec.extractLsb' lo (n + 1) b
    let p0 := a' ^^^ b'
    let g0 := injectCin (n + 1) (a' &&& b') p0 cin
    let oMask := oddMask (n + 1)
    let eMask := evenGt0Mask (n + 1)
    let (g1, p1) := prefixStepMask g0 p0 1 oMask
    let (g2, p2) := hcOddLoop g1 p1 oMask 2 (by decide)
    let (gFinal, _) := prefixStepMask g2 p2 1 eMask
    let cVec := (gFinal <<< 1) ||| BitVec.setWidth (n + 1) cin
    (p0 ^^^ cVec, bit1 gFinal n)

-- Generalize KoggeStone/BrentKung/HanCarlson correctness to arbitrary `(g0, p0)` with `injectCin`:
private theorem prefixLoop_koggeStoneVec {n : Nat} (g0 p0 : BitVec n) :
    ∀ (d : Nat) (hd : d ≥ 1) (g p : BitVec n),
      (∀ i, i < n →
        (i < d → g.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).1) ∧
        (d ≤ i → g.getLsbD i = (gpRangeVec g0 p0 (i + 1 - d) d).1 ∧
                 p.getLsbD i = (gpRangeVec g0 p0 (i + 1 - d) d).2)) →
      ∀ i, i < n → (koggeStoneLoop g p d hd).1.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).1 := by
  intro d
  induction hfuel : n - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    intro hd g p hinv i hi
    rw [koggeStoneLoop]
    split
    · next hdw =>
      let gp' := prefixStepUnmasked g p d
      have hinv' : ∀ j, j < n →
          (j < 2 * d → gp'.1.getLsbD j = (gpRangeVec g0 p0 0 (j + 1)).1) ∧
          (2 * d ≤ j → gp'.1.getLsbD j = (gpRangeVec g0 p0 (j + 1 - 2 * d) (2 * d)).1 ∧
                       gp'.2.getLsbD j = (gpRangeVec g0 p0 (j + 1 - 2 * d) (2 * d)).2) := by
        intro j hj
        have hstep := prefixStepUnmasked_getLsbD g p d j hj
        constructor
        · intro hj2d
          by_cases hjd : j < d
          · dsimp only [gp']
            simp only [hstep.1, show ¬(d ≤ j) by omega, ↓reduceIte, Bool.and_false, Bool.or_false]
            exact (hinv j hj).1 hjd
          · have hge : d ≤ j := by omega
            have hhi := (hinv j hj).2 hge
            have hlo := (hinv (j - d) (by omega)).1 (by omega)
            dsimp only [gp']
            simp only [hstep.1, hge, ↓reduceIte]
            rw [hhi.1, hhi.2, hlo]
            have hsplit : j + 1 = (j - d + 1) + d := by omega
            have hgp := gpRangeVec_append g0 p0 0 (j - d + 1) d
            rw [← hsplit, Nat.zero_add] at hgp
            rw [hgp, show j + 1 - d = j - d + 1 by omega]
            simp [gpOpB]
        · intro hj2d
          have hjd : d ≤ j := by omega
          have hhi := (hinv j hj).2 hjd
          have hlo := (hinv (j - d) (by omega)).2 (by omega)
          dsimp only [gp']
          simp only [hstep.1, hstep.2, hjd, ↓reduceIte]
          rw [hhi.1, hhi.2, hlo.1, hlo.2]
          have hsplit : 2 * d = d + d := by omega
          have hbase : j + 1 - 2 * d + d = j + 1 - d := by omega
          have hlo_base : j - d + 1 - d = j + 1 - 2 * d := by omega
          have hgp := gpRangeVec_append g0 p0 (j + 1 - 2 * d) d d
          rw [← hsplit, hbase] at hgp
          rw [hgp, hlo_base]
          constructor <;> simp [gpOpB]
      exact ih (n - 2 * d) (by omega) (2 * d) rfl (by omega) gp'.1 gp'.2 hinv' i hi
    · next hge =>
      exact (hinv i hi).1 (by omega)

private theorem slice_of_gFinal {w n : Nat} (a b : BitVec w) (lo : Nat) (cin : BitVec 1)
    (gFinal : BitVec (n + 1))
    (hg : ∀ i, i < n + 1 →
      gFinal.getLsbD i = carryFrom a b lo (cin.getLsbD 0) (i + 1)) :
    SliceAddOk a b lo (n + 1) (cin.getLsbD 0)
      ((BitVec.extractLsb' lo (n + 1) a ^^^ BitVec.extractLsb' lo (n + 1) b) ^^^
        ((gFinal <<< 1) ||| BitVec.setWidth (n + 1) cin)) ∧
    (bit1 gFinal n).getLsbD 0 = carryFrom a b lo (cin.getLsbD 0) (n + 1) := by
  constructor
  · intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      setWidth_bit1_getLsbD (n + 1) cin hi]
    cases i with
    | zero => simp [carryFrom]
    | succ i =>
      have hlt : ¬ (i + 1 < 1) := by omega
      simp only [hlt, decide_false, Nat.add_sub_cancel]
      rw [hg i (by omega)]
      cases a.getLsbD (lo + (i + 1)) <;> cases b.getLsbD (lo + (i + 1)) <;>
        cases carryFrom a b lo (cin.getLsbD 0) (i + 1) <;> cases cin.getLsbD 0 <;> rfl
  · rw [bit1_getLsbD_0, hg n (by omega)]

private theorem carryFrom_extractLsb' {w n : Nat} (a b : BitVec w) (lo : Nat) (cin : Bool)
    (k : Nat) (hk : k ≤ n) :
    carryFrom (BitVec.extractLsb' lo n a) (BitVec.extractLsb' lo n b) 0 cin k =
      carryFrom a b lo cin k := by
  induction k with
  | zero => simp [carryFrom]
  | succ k ih =>
    rw [carryFrom, carryFrom, ih (by omega), Nat.zero_add,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [show k < n by omega, decide_true, Bool.true_and]

theorem koggeStoneSlice_ok {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : BitVec 1) :
    SliceAddOk a b lo len (cin.getLsbD 0) (koggeStoneSlice a b lo len cin).1 ∧
    (koggeStoneSlice a b lo len cin).2.getLsbD 0 = carryFrom a b lo (cin.getLsbD 0) len := by
  cases len with
  | zero => exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
  | succ n =>
    rw [koggeStoneSlice]
    dsimp only
    apply slice_of_gFinal a b lo cin
    intro i hi
    let a' := BitVec.extractLsb' lo (n + 1) a
    let b' := BitVec.extractLsb' lo (n + 1) b
    let p0 := a' ^^^ b'
    let g0 := injectCin (n + 1) (a' &&& b') p0 cin
    have hloop := prefixLoop_koggeStoneVec g0 p0 1 (by decide) g0 p0 (fun j hj => by
      constructor
      · intro hj1
        have hj0 : j = 0 := by omega
        subst hj0; simp [gpRangeVec, gpOpB]
      · intro _; simp [gpRangeVec, gpOpB]) i hi
    rw [hloop, gpRangeVec_injectCin a' b' cin (by omega) i hi]
    exact carryFrom_extractLsb' a b lo (cin.getLsbD 0) (i + 1) (by omega)

-- Similar vector generalization for Han-Carlson and Brent-Kung slices:
private theorem hcOddLoopVec_ok {n : Nat} (g0 p0 : BitVec n) :
    ∀ (d : Nat) (hd : d ≥ 2) (hd_even : d % 2 = 0) (g p : BitVec n),
      (∀ i, i < n → i % 2 = 0 →
        g.getLsbD i = g0.getLsbD i ∧ p.getLsbD i = p0.getLsbD i) →
      (∀ i, i < n → i % 2 = 1 →
        (i < d → g.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).1) ∧
        (d ≤ i → g.getLsbD i = (gpRangeVec g0 p0 (i + 1 - d) d).1 ∧
                 p.getLsbD i = (gpRangeVec g0 p0 (i + 1 - d) d).2)) →
      ∀ i, i < n →
        (i % 2 = 0 →
          (hcOddLoop g p (oddMask n) d (by omega)).1.getLsbD i = g0.getLsbD i ∧
          (hcOddLoop g p (oddMask n) d (by omega)).2.getLsbD i = p0.getLsbD i) ∧
        (i % 2 = 1 → (hcOddLoop g p (oddMask n) d (by omega)).1.getLsbD i =
          (gpRangeVec g0 p0 0 (i + 1)).1) := by
  intro d
  induction hfuel : n - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    intro hd hd_even g p heven hodd i hi
    rw [hcOddLoop]
    split
    · next hdw =>
      let gp' := prefixStepMask g p d (oddMask n)
      have heven' : ∀ j, j < n → j % 2 = 0 →
          gp'.1.getLsbD j = g0.getLsbD j ∧ gp'.2.getLsbD j = p0.getLsbD j := by
        intro j hj hje
        have hstep := prefixStepMask_getLsbD g p (oddMask n) d j hj
        have hm : (oddMask n).getLsbD j = false := by
          rw [oddMask, mkMask_getLsbD _ hj]; simp [hje]
        dsimp only [gp']
        rw [hstep.1, hstep.2, hm]; exact heven j hj hje
      have hodd' : ∀ j, j < n → j % 2 = 1 →
          (j < 2 * d → gp'.1.getLsbD j = (gpRangeVec g0 p0 0 (j + 1)).1) ∧
          (2 * d ≤ j → gp'.1.getLsbD j = (gpRangeVec g0 p0 (j + 1 - 2 * d) (2 * d)).1 ∧
                       gp'.2.getLsbD j = (gpRangeVec g0 p0 (j + 1 - 2 * d) (2 * d)).2) := by
        intro j hj hjo
        have hstep := prefixStepMask_getLsbD g p (oddMask n) d j hj
        have hm : (oddMask n).getLsbD j = true := by
          rw [oddMask, mkMask_getLsbD _ hj]; simp [hjo]
        dsimp only [gp']
        simp only [hstep.1, hstep.2, hm, ↓reduceIte]
        constructor
        · intro hj2d
          by_cases hjd : j < d
          · simp only [show ¬(d ≤ j) by omega, ↓reduceIte,
              Bool.and_false, Bool.or_false]; exact (hodd j hj hjo).1 hjd
          · have hge : d ≤ j := by omega
            have hhi := (hodd j hj hjo).2 hge
            have hlo := (hodd (j - d) (by omega) (by omega)).1 (by omega)
            simp only [hge, ↓reduceIte]
            rw [hhi.1, hhi.2, hlo]
            have hsplit : j + 1 = (j - d + 1) + d := by omega
            have hgp := gpRangeVec_append g0 p0 0 (j - d + 1) d
            rw [← hsplit, Nat.zero_add] at hgp
            rw [hgp, show j + 1 - d = j - d + 1 by omega]; simp [gpOpB]
        · intro hj2d
          have hjd : d ≤ j := by omega
          have hhi := (hodd j hj hjo).2 hjd
          have hlo := (hodd (j - d) (by omega) (by omega)).2 (by omega)
          simp only [hjd, ↓reduceIte]
          rw [hhi.1, hhi.2, hlo.1, hlo.2]
          have hsplit : 2 * d = d + d := by omega
          have hbase : j + 1 - 2 * d + d = j + 1 - d := by omega
          have hlo_base : j - d + 1 - d = j + 1 - 2 * d := by omega
          have hgp := gpRangeVec_append g0 p0 (j + 1 - 2 * d) d d
          rw [← hsplit, hbase] at hgp
          rw [hgp, hlo_base]; constructor <;> simp [gpOpB]
      exact ih (n - 2 * d) (by omega) (2 * d) rfl (by omega) (by omega)
        gp'.1 gp'.2 heven' hodd' i hi
    · next hge => exact ⟨fun hje => heven i hi hje, fun hjo => (hodd i hi hjo).1 (by omega)⟩

theorem hanCarlsonSlice_ok {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : BitVec 1) :
    SliceAddOk a b lo len (cin.getLsbD 0) (hanCarlsonSlice a b lo len cin).1 ∧
    (hanCarlsonSlice a b lo len cin).2.getLsbD 0 = carryFrom a b lo (cin.getLsbD 0) len := by
  cases len with
  | zero => exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
  | succ n =>
    rw [hanCarlsonSlice]
    dsimp only
    apply slice_of_gFinal a b lo cin
    intro i hi
    let a' := BitVec.extractLsb' lo (n + 1) a
    let b' := BitVec.extractLsb' lo (n + 1) b
    let p0 := a' ^^^ b'
    let g0 := injectCin (n + 1) (a' &&& b') p0 cin
    let gp1 := prefixStepMask g0 p0 1 (oddMask (n + 1))
    have heven1 : ∀ j, j < n + 1 → j % 2 = 0 →
        gp1.1.getLsbD j = g0.getLsbD j ∧ gp1.2.getLsbD j = p0.getLsbD j := by
      intro j hj hje
      have hs := prefixStepMask_getLsbD g0 p0 (oddMask (n + 1)) 1 j hj
      have hm : (oddMask (n + 1)).getLsbD j = false := by
        rw [oddMask, mkMask_getLsbD _ hj]; simp [hje]
      dsimp only [gp1]
      rw [hs.1, hs.2, hm]; exact ⟨rfl, rfl⟩
    have hodd1 : ∀ j, j < n + 1 → j % 2 = 1 →
        (j < 2 → gp1.1.getLsbD j = (gpRangeVec g0 p0 0 (j + 1)).1) ∧
        (2 ≤ j → gp1.1.getLsbD j = (gpRangeVec g0 p0 (j + 1 - 2) 2).1 ∧
                 gp1.2.getLsbD j = (gpRangeVec g0 p0 (j + 1 - 2) 2).2) := by
      intro j hj hjo
      have hs := prefixStepMask_getLsbD g0 p0 (oddMask (n + 1)) 1 j hj
      have hm : (oddMask (n + 1)).getLsbD j = true := by
        rw [oddMask, mkMask_getLsbD _ hj]; simp [hjo]
      dsimp only [gp1]
      simp only [hs.1, hs.2, hm, show 1 ≤ j by omega, ↓reduceIte]
      constructor
      · intro hj2; have hj1 : j = 1 := by omega
        subst hj1; simp [gpRangeVec, gpOpB]
      · intro hj2
        rw [show j + 1 - 2 = j - 1 by omega, gpRangeVec, gpRangeVec, gpRangeVec,
          show j - 1 + 1 = j by omega]
        simp [gpOpB]
    let gp2 := hcOddLoop gp1.1 gp1.2 (oddMask (n + 1)) 2 (by decide)
    have hgp2_i := hcOddLoopVec_ok g0 p0 2 (by decide) (by decide) gp1.1 gp1.2 heven1 hodd1 i hi
    have hs3 := prefixStepMask_getLsbD gp2.1 gp2.2 (evenGt0Mask (n + 1)) 1 i hi
    have hfin : (prefixStepMask gp2.1 gp2.2 1 (evenGt0Mask (n + 1))).1.getLsbD i =
        (gpRangeVec g0 p0 0 (i + 1)).1 := by
      rw [hs3.1]
      by_cases hie : i % 2 = 0
      · by_cases hi0 : i = 0
        · subst hi0
          have hm : (evenGt0Mask (n + 1)).getLsbD 0 = false := by
            rw [evenGt0Mask, mkMask_getLsbD _ hi]; simp
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          simpa [gpRangeVec, gpOpB] using (hgp2_i.1 hie).1
        · have hm : (evenGt0Mask (n + 1)).getLsbD i = true := by
            rw [evenGt0Mask, mkMask_getLsbD _ hi]; simp [hie, Nat.pos_of_ne_zero hi0]
          have hprev := (hcOddLoopVec_ok g0 p0 2 (by decide) (by decide) gp1.1 gp1.2 heven1 hodd1
            (i - 1) (by omega)).2 (by omega)
          rw [show i - 1 + 1 = i by omega] at hprev
          have hgp_rhs : gpRangeVec g0 p0 0 (i + 1) =
              gpOpB (g0.getLsbD i, p0.getLsbD i) (gpRangeVec g0 p0 0 i) := by
            rw [gpRangeVec, Nat.zero_add]
          simp only [hm, show 1 ≤ i by omega, ↓reduceIte]
          rw [(hgp2_i.1 hie).1, (hgp2_i.1 hie).2, hprev, hgp_rhs]
          simp [gpOpB]
      · have hm : (evenGt0Mask (n + 1)).getLsbD i = false := by
          rw [evenGt0Mask, mkMask_getLsbD _ hi]; simp [hie]
        rw [hm]; exact hgp2_i.2 (by omega)
    rw [hfin, gpRangeVec_injectCin a' b' cin (by omega) i hi]
    exact carryFrom_extractLsb' a b lo (cin.getLsbD 0) (i + 1) (by omega)

-- Similarly `bkUpLoopVec_ok` + `bkDownLoopVec_ok` for `brentKungSlice_ok`:
private theorem bkUpLoopVec_ok {n : Nat} (g0 p0 : BitVec n) :
    ∀ (d : Nat) (hd : d ≥ 1), (∃ k, d = 2 ^ k) → ∀ (g p : BitVec n),
      (∀ i, i < n →
        let len := min d (lsbPow2 (i + 1))
        g.getLsbD i = (gpRangeVec g0 p0 (i + 1 - len) len).1 ∧
        p.getLsbD i = (gpRangeVec g0 p0 (i + 1 - len) len).2) →
      let (g1, p1, dTop) := bkUpLoop g p d hd
      n < 2 * dTop ∧ (∃ k, dTop = 2 ^ k) ∧ dTop ≥ 1 ∧
      (∀ i, i < n →
        let len := lsbPow2 (i + 1)
        g1.getLsbD i = (gpRangeVec g0 p0 (i + 1 - len) len).1 ∧
        p1.getLsbD i = (gpRangeVec g0 p0 (i + 1 - len) len).2) := by
  intro d
  induction hfuel : n - d using Nat.strongRecOn generalizing d with
  | ind m ih =>
    intro hd hd2 g p hinv
    rw [bkUpLoop]
    by_cases h2dw : 2 * d ≤ n
    · simp only [h2dw, ↓reduceDIte]
      let gp' := prefixStepMask g p d (bkUpMask n d)
      have hinv' : ∀ j, j < n →
          let len := min (2 * d) (lsbPow2 (j + 1))
          gp'.1.getLsbD j = (gpRangeVec g0 p0 (j + 1 - len) len).1 ∧
          gp'.2.getLsbD j = (gpRangeVec g0 p0 (j + 1 - len) len).2 := by
        intro j hj
        have hs := prefixStepMask_getLsbD g p (bkUpMask n d) d j hj
        have hm_eq : (bkUpMask n d).getLsbD j = ((j + 1) % (2 * d) == 0) := by
          rw [bkUpMask, mkMask_getLsbD _ hj]
        have h2d2 : ∃ k, 2 * d = 2 ^ k := by
          rcases hd2 with ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩
        have hdvd_iff := lsbPow2_dvd_iff (by omega : 0 < j + 1) h2d2
        rcases lsbPow2_is_pow2 (j + 1) with ⟨kl, hkl⟩
        rcases hd2 with ⟨kd, hkd⟩
        by_cases hdiv : (j + 1) % (2 * d) == 0
        · have h2d_dvd : 2 * d ∣ j + 1 := Nat.dvd_of_mod_eq_zero (by simpa using hdiv)
          have h2d_le_j1 : 2 * d ≤ j + 1 := Nat.le_of_dvd (by omega) h2d_dvd
          have h2d_le_l : 2 * d ≤ lsbPow2 (j + 1) :=
            Nat.le_of_dvd (lsbPow2_pos _) (hdvd_iff.mp h2d_dvd)
          have hl_eq : min (2 * d) (lsbPow2 (j + 1)) = 2 * d := Nat.min_eq_left h2d_le_l
          have hhi_len : min d (lsbPow2 (j + 1)) = d := Nat.min_eq_left (by omega)
          have hjmd_dvd : d ∣ (j - d + 1) := by
            rcases h2d_dvd with ⟨q, hq⟩
            have hq_pos : 1 ≤ q := by cases q with | zero => simp at hq | succ => omega
            refine ⟨2 * q - 1, ?_⟩
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, ← hq]
            omega
          have hd_le_lo : d ≤ lsbPow2 (j - d + 1) :=
            Nat.le_of_dvd (lsbPow2_pos _) ((lsbPow2_dvd_iff (by omega) ⟨kd, hkd⟩).mp hjmd_dvd)
          have hlo_len : min d (lsbPow2 (j - d + 1)) = d := Nat.min_eq_left hd_le_lo
          have hhi := hinv j hj; have hlo := hinv (j - d) (by omega)
          dsimp only at hhi hlo; rw [hhi_len] at hhi; rw [hlo_len] at hlo
          dsimp only [gp']
          simp only [hs.1, hs.2, hm_eq, hdiv, ↓reduceIte, show d ≤ j by omega]
          rw [hhi.1, hhi.2, hlo.1, hlo.2]
          rw [hl_eq]
          have hsplit : 2 * d = d + d := by omega
          have hbase : j + 1 - 2 * d + d = j + 1 - d := by omega
          have hlo_base : j - d + 1 - d = j + 1 - 2 * d := by omega
          have hgp := gpRangeVec_append g0 p0 (j + 1 - 2 * d) d d
          rw [← hsplit, hbase] at hgp
          rw [hgp, hlo_base]; constructor <;> simp [gpOpB]
        · have hndvd : ¬ (2 * d ∣ j + 1) := fun hc => by
            simp [Nat.mod_eq_zero_of_dvd hc] at hdiv
          have hnl : ¬ (2 * d ∣ lsbPow2 (j + 1)) := fun hc => hndvd (hdvd_iff.mpr hc)
          have hl_le : lsbPow2 (j + 1) ≤ d := by
            rw [hkl, hkd]; rw [hkl, hkd] at hnl
            by_cases hle : kl ≤ kd
            · exact Nat.pow_le_pow_right (by decide) hle
            · exfalso
              have hd2p : 2 * 2 ^ kd = 2 ^ (kd + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hd2p] at hnl; exact hnl (Nat.pow_dvd_pow 2 (by omega))
          have hhi := hinv j hj; dsimp only at hhi
          rw [show min d (lsbPow2 (j + 1)) = lsbPow2 (j + 1) by omega] at hhi
          dsimp only [gp']
          simp only [hs.1, hs.2, hm_eq, hdiv, Bool.false_eq_true, ↓reduceIte]
          rw [show min (2 * d) (lsbPow2 (j + 1)) = lsbPow2 (j + 1) by omega]; exact hhi
      exact ih (n - 2 * d) (by omega) (2 * d) rfl (by omega)
        (by rcases hd2 with ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩)
        gp'.1 gp'.2 hinv'
    · simp only [h2dw, ↓reduceDIte]
      refine ⟨by omega, hd2, hd, ?_⟩
      intro i hi
      have hl_lt_2d : lsbPow2 (i + 1) < 2 * d := by
        have := lsbPow2_le (by omega : 0 < i + 1); omega
      rcases lsbPow2_is_pow2 (i + 1) with ⟨kl, hkl⟩
      rcases hd2 with ⟨kd, hkd⟩
      have hl_le_d : lsbPow2 (i + 1) ≤ d := by
        rw [hkl, hkd] at hl_lt_2d ⊢
        have hlt_exp : kl < kd + 1 := by
          rcases Nat.lt_or_ge kl (kd + 1) with hlt | hge
          · exact hlt
          · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
            rw [Nat.pow_succ, Nat.mul_comm] at this; omega
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hi_inv := hinv i hi; dsimp only at hi_inv
      rwa [Nat.min_eq_right hl_le_d] at hi_inv

private theorem bkDownLoopVec_ok {n : Nat} (g0 p0 : BitVec n) :
    ∀ (d : Nat), (d = 0 ∨ ∃ k, d = 2 ^ k) → ∀ (g p : BitVec n),
      (∀ i, i < n →
        (g.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).1 ∧
         p.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).2) ∨
        (lsbPow2 (i + 1) ≤ d ∧
         g.getLsbD i = (gpRangeVec g0 p0 (i + 1 - lsbPow2 (i + 1)) (lsbPow2 (i + 1))).1 ∧
         p.getLsbD i = (gpRangeVec g0 p0 (i + 1 - lsbPow2 (i + 1)) (lsbPow2 (i + 1))).2)) →
      ∀ i, i < n → (bkDownLoop g p d).1.getLsbD i = (gpRangeVec g0 p0 0 (i + 1)).1 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd2 g p hinv i hi
    rw [bkDownLoop]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceDIte]
      rcases hinv i hi with hres | ⟨hl_le, _, _⟩
      · exact hres.1
      · have := lsbPow2_pos (i + 1); omega
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      rcases hd2 with rfl | ⟨kd, hkd⟩
      · omega
      simp only [hd0, ↓reduceDIte]
      let gp' := prefixStepMask g p d (bkDownMask n d)
      have hinv' : ∀ j, j < n →
          (gp'.1.getLsbD j = (gpRangeVec g0 p0 0 (j + 1)).1 ∧
           gp'.2.getLsbD j = (gpRangeVec g0 p0 0 (j + 1)).2) ∨
          (lsbPow2 (j + 1) ≤ d / 2 ∧
           gp'.1.getLsbD j = (gpRangeVec g0 p0 (j + 1 - lsbPow2 (j + 1)) (lsbPow2 (j + 1))).1 ∧
           gp'.2.getLsbD j = (gpRangeVec g0 p0 (j + 1 - lsbPow2 (j + 1)) (lsbPow2 (j + 1))).2) := by
        intro j hj
        have hs := prefixStepMask_getLsbD g p (bkDownMask n d) d j hj
        have hm_eq : (bkDownMask n d).getLsbD j =
            (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) := by
          rw [bkDownMask, mkMask_getLsbD _ hj]
        dsimp only [gp']
        rw [hs.1, hs.2, hm_eq]
        rcases hinv j hj with hres | ⟨hl_le, hl_g, hl_p⟩
        · by_cases hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = true
          · have hdj : d ≤ j := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmask).1
            have hmod : (j + 1) % (2 * d) = d := by simpa using ((Bool.and_eq_true _ _).mp hmask).2
            have hjm_ge : 2 * d ∣ (j - d + 1) := by
              have hdm := Nat.div_add_mod (j + 1) (2 * d)
              refine ⟨(j + 1) / (2 * d), ?_⟩; omega
            have hl_jm : 2 * d ≤ lsbPow2 (j - d + 1) :=
              Nat.le_of_dvd (lsbPow2_pos _) ((lsbPow2_dvd_iff (by omega)
                ⟨kd + 1, by rw [Nat.pow_succ, Nat.mul_comm, ← hkd]⟩).mp hjm_ge)
            have hjm_res : g.getLsbD (j - d) = (gpRangeVec g0 p0 0 (j - d + 1)).1 ∧
                p.getLsbD (j - d) = (gpRangeVec g0 p0 0 (j - d + 1)).2 := by
              rcases hinv (j - d) (by omega) with hlo | ⟨hlo_le, _, _⟩
              · exact hlo
              · omega
            simp only [hmask, ↓reduceIte]
            simp only [hdj, ↓reduceIte]
            rw [hres.1, hres.2, hjm_res.1, hjm_res.2]; left
            have hsplit : j + 1 = (j - d + 1) + d := by omega
            have hgp := gpRangeVec_append g0 p0 0 (j - d + 1) d
            rw [← hsplit, Nat.zero_add] at hgp
            rw [hgp]
            simp only [gpOpB]
            cases (gpRangeVec g0 p0 (j - d + 1) d).1 <;>
              cases (gpRangeVec g0 p0 (j - d + 1) d).2 <;>
              cases (gpRangeVec g0 p0 0 (j - d + 1)).1 <;>
              cases (gpRangeVec g0 p0 0 (j - d + 1)).2 <;> simp
          · simp only [hmask, Bool.false_eq_true, ↓reduceIte]; exact Or.inl hres
        · by_cases hl_eq_d : lsbPow2 (j + 1) = d
          · have hmod : (j + 1) % (2 * d) = d := by
              have hd_dvd : d ∣ j + 1 := hl_eq_d ▸ lsbPow2_dvd (by omega : 0 < j + 1)
              rcases hd_dvd with ⟨q, hq⟩
              have hq_odd : q % 2 = 1 := by
                have hq0 := lsbPow2_odd_quot (by omega : 0 < j + 1)
                rw [hl_eq_d, hq, Nat.mul_div_right q hd_pos] at hq0; exact hq0
              have hnum : d * (2 * (q / 2) + 1) = (2 * d) * (q / 2) + d := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2]
              rw [hq, show q = 2 * (q / 2) + 1 by omega, hnum, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)]
            by_cases hdj : d ≤ j
            · have hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = true := by
                simp [hdj, hmod]
              have hjm_ge : 2 * d ∣ (j - d + 1) := by
                have hdm := Nat.div_add_mod (j + 1) (2 * d)
                refine ⟨(j + 1) / (2 * d), ?_⟩; omega
              have hl_jm : 2 * d ≤ lsbPow2 (j - d + 1) :=
                Nat.le_of_dvd (lsbPow2_pos _) ((lsbPow2_dvd_iff (by omega)
                  ⟨kd + 1, by rw [Nat.pow_succ, Nat.mul_comm, ← hkd]⟩).mp hjm_ge)
              have hjm_res : g.getLsbD (j - d) = (gpRangeVec g0 p0 0 (j - d + 1)).1 ∧
                  p.getLsbD (j - d) = (gpRangeVec g0 p0 0 (j - d + 1)).2 := by
                rcases hinv (j - d) (by omega) with hlo | ⟨hlo_le, _, _⟩
                · exact hlo
                · omega
              simp only [hmask, ↓reduceIte]
              simp only [hdj, ↓reduceIte]
              rw [hl_g, hl_p, hjm_res.1, hjm_res.2, hl_eq_d]; left
              have hsplit : j + 1 = (j - d + 1) + d := by omega
              have hgp := gpRangeVec_append g0 p0 0 (j - d + 1) d
              rw [← hsplit, Nat.zero_add] at hgp
              rw [hgp, show j + 1 - d = j - d + 1 by omega]; constructor <;> simp [gpOpB]
            · have hj1_eq_d : j + 1 = d := by
                have := Nat.le_of_dvd (by omega : 0 < j + 1)
                  (hl_eq_d ▸ lsbPow2_dvd (by omega : 0 < j + 1))
                omega
              have hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = false := by simp [hdj]
              simp only [hmask, Bool.false_eq_true, ↓reduceIte]
              rw [hl_g, hl_p, hl_eq_d, hj1_eq_d, Nat.sub_self]
              exact Or.inl ⟨rfl, rfl⟩
          · rcases lsbPow2_is_pow2 (j + 1) with ⟨kl, hkl⟩
            have hlt_exp : kl < kd := by
              rcases Nat.lt_or_ge kl kd with hlt | hge
              · exact hlt
              · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
                rw [← hkl, ← hkd] at this; omega
            have hle_half : lsbPow2 (j + 1) ≤ d / 2 := by
              rw [hkl, hkd]
              have hd2 : 2 ^ kd / 2 = 2 ^ (kd - 1) := by
                have hk_eq : kd = (kd - 1) + 1 := by omega
                have hp : 2 ^ kd = 2 ^ (kd - 1) * 2 := by
                  have h0 := congrArg (2 ^ ·) hk_eq
                  rwa [Nat.pow_succ] at h0
                rw [hp, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
              rw [hd2]; exact Nat.pow_le_pow_right (by decide) (by omega)
            have hndvd_d : ¬ (d ∣ j + 1) := fun hc => by
              have hle := Nat.le_of_dvd (lsbPow2_pos _)
                ((lsbPow2_dvd_iff (by omega : 0 < j + 1) ⟨kd, hkd⟩).mp hc)
              omega
            have hmask : (decide (d ≤ j) && ((j + 1) % (2 * d) == d)) = false := by
              by_cases hdj : d ≤ j
              · by_cases hmod : (j + 1) % (2 * d) = d
                · exfalso; apply hndvd_d
                  have hdm := Nat.div_add_mod (j + 1) (2 * d)
                  rw [hmod] at hdm
                  refine ⟨2 * ((j + 1) / (2 * d)) + 1, ?_⟩
                  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, hdm]
                · simp [hdj, hmod]
              · simp [hdj]
            simp only [hmask, Bool.false_eq_true, ↓reduceIte]
            exact Or.inr ⟨hle_half, hl_g, hl_p⟩
      have hd2' : d / 2 = 0 ∨ ∃ k, d / 2 = 2 ^ k := by
        cases kd with
        | zero => left; rw [hkd]
        | succ k => right; refine ⟨k, ?_⟩
                    rw [hkd, Nat.pow_succ, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
      exact ih (d / 2) (Nat.div_lt_self hd_pos (by decide)) hd2' gp'.1 gp'.2 hinv' i hi

theorem brentKungSlice_ok {w : Nat} (a b : BitVec w) (lo len : Nat) (cin : BitVec 1) :
    SliceAddOk a b lo len (cin.getLsbD 0) (brentKungSlice a b lo len cin).1 ∧
    (brentKungSlice a b lo len cin).2.getLsbD 0 = carryFrom a b lo (cin.getLsbD 0) len := by
  cases len with
  | zero => exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
  | succ n =>
    rw [brentKungSlice]
    dsimp only
    apply slice_of_gFinal a b lo cin
    intro i hi
    let a' := BitVec.extractLsb' lo (n + 1) a
    let b' := BitVec.extractLsb' lo (n + 1) b
    let p0 := a' ^^^ b'
    let g0 := injectCin (n + 1) (a' &&& b') p0 cin
    have hup := bkUpLoopVec_ok g0 p0 1 (by decide) ⟨0, rfl⟩ g0 p0 (fun j hj => by
      dsimp only
      rw [Nat.min_eq_left (lsbPow2_pos _), Nat.add_sub_cancel]
      simp [gpRangeVec, gpOpB])
    rcases hup_eq : bkUpLoop g0 p0 1 (by decide) with ⟨g1, p1, dTop⟩
    rw [hup_eq] at hup
    dsimp only at hup
    rcases hup with ⟨hw_lt, ⟨kTop, hkTop⟩, hdTop_ge1, hup_inv⟩
    have hdTop2 : dTop / 2 = 0 ∨ ∃ k, dTop / 2 = 2 ^ k := by
      cases kTop with
      | zero => left; rw [hkTop]
      | succ k => right; refine ⟨k, ?_⟩
                  rw [hkTop, Nat.pow_succ, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
    dsimp only
    have hdown := bkDownLoopVec_ok g0 p0 (dTop / 2) hdTop2 g1 p1 (fun j hj => by
      rcases hup_inv j hj with ⟨hg, hp⟩
      by_cases hj1 : lsbPow2 (j + 1) ≤ dTop / 2
      · exact Or.inr ⟨hj1, hg, hp⟩
      · cases hkTop_case : kTop with
        | zero =>
          subst hkTop_case
          rw [hkTop, Nat.pow_zero] at hw_lt
          have hj0 : j = 0 := by omega
          subst hj0
          left
          rw [Nat.zero_add, show lsbPow2 1 = 1 by rw [lsbPow2]; simp, Nat.sub_self] at hg hp
          exact ⟨hg, hp⟩
        | succ kTopPred =>
          rcases lsbPow2_is_pow2 (j + 1) with ⟨kl, hkl⟩
          have hle_j1 : lsbPow2 (j + 1) ≤ n + 1 :=
            Nat.le_trans (lsbPow2_le (by omega : 0 < j + 1)) (by omega)
          have hkTop_eq : dTop = 2 ^ (kTopPred + 1) := hkTop_case ▸ hkTop
          have hdHalf : dTop / 2 = 2 ^ kTopPred := by
            rw [hkTop_eq, Nat.pow_succ, Nat.mul_comm, Nat.mul_div_right _ (by decide)]
          have hkl_ge : kTopPred + 1 ≤ kl := by
            rcases Nat.lt_or_ge kl (kTopPred + 1) with hlt | hge
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : kl ≤ kTopPred)
              rw [← hkl, ← hdHalf] at this; omega
            · exact hge
          have hkl_lt : kl < kTopPred + 2 := by
            rcases Nat.lt_or_ge kl (kTopPred + 2) with hlt | hge
            · exact hlt
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
              rw [Nat.pow_succ, Nat.mul_comm, ← hkTop_eq, ← hkl] at this; omega
          have hl_eq_dTop : lsbPow2 (j + 1) = dTop := by
            rw [hkl, hkTop_eq, show kl = kTopPred + 1 by omega]
          have hq_eq : j + 1 = dTop := by
            have hd_dvd := lsbPow2_dvd (by omega : 0 < j + 1)
            rw [hl_eq_dTop] at hd_dvd; rcases hd_dvd with ⟨q, hq⟩
            have hq_lt2 : q < 2 := by
              rcases Nat.lt_or_ge q 2 with hlt | hge
              · exact hlt
              · have hmul : 2 * dTop ≤ j + 1 := by
                  rw [Nat.mul_comm, hq]
                  exact Nat.mul_le_mul_left dTop hge
                omega
            have hq1 : q = 1 := by
              cases q with
              | zero => simp at hq
              | succ q => omega
            rw [hq, hq1, Nat.mul_one]
          left; rw [hl_eq_dTop, hq_eq, Nat.sub_self] at hg hp; rw [hq_eq]; exact ⟨hg, hp⟩) i hi
    exact hdown.trans (by
      rw [gpRangeVec_injectCin a' b' cin (by omega) i hi]
      exact carryFrom_extractLsb' a b lo (cin.getLsbD 0) (i + 1) (by omega))

/-- Hybrid 1: Carry-Select Adder with Kogge-Stone speculative block adders (`blk = 4` or `8`). -/
@[expose] def cselKoggeStoneCore {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1)
    (lo : Nat) :
    (len : Nat) → BitVec 1 → BitVec len × BitVec 1
  | 0, cin => (0#0, cin)
  | len + 1, cin =>
    if hle : len + 1 ≤ blk then
      koggeStoneSlice a b lo (len + 1) cin
    else
      let (s0, c0) := koggeStoneSlice a b lo blk 0#1
      let (s1, c1) := koggeStoneSlice a b lo blk 1#1
      let sBlk := muxBV blk cin s1 s0
      let cMid := mux1 cin c1 c0
      let (hiS, cout) := cselKoggeStoneCore a b blk hblk (lo + blk) (len + 1 - blk) cMid
      ((hiS ++ sBlk).cast (by omega), cout)
termination_by len => len

@[expose] def cselKoggeStoneAdd {w : Nat} (a b : BitVec w) (blk : Nat := 8) : BitVec w :=
  let blk' := if blk == 0 then 1 else blk
  (cselKoggeStoneCore a b blk' (by dsimp only [blk']; cases blk <;> simp) 0 w 0#1).1

theorem cselKoggeStoneCore_ok {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) :
    ∀ (len lo : Nat) (cin : BitVec 1),
      SliceAddOk a b lo len (cin.getLsbD 0) (cselKoggeStoneCore a b blk hblk lo len cin).1 ∧
      (cselKoggeStoneCore a b blk hblk lo len cin).2.getLsbD 0 =
        carryFrom a b lo (cin.getLsbD 0) len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo cin
    match len with
    | 0 => rw [cselKoggeStoneCore]; exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
    | m + 1 =>
      rw [cselKoggeStoneCore]
      split
      · exact koggeStoneSlice_ok a b lo (m + 1) cin
      · next hgt =>
        have hlt : m + 1 - blk < m + 1 := by omega
        have hr0 := koggeStoneSlice_ok a b lo blk 0#1
        have hr1 := koggeStoneSlice_ok a b lo blk 1#1
        dsimp only
        have hsMux : SliceAddOk a b lo blk (cin.getLsbD 0)
            (muxBV blk cin (koggeStoneSlice a b lo blk 1#1).1
              (koggeStoneSlice a b lo blk 0#1).1) := by
          intro i hi; rw [muxBV_getLsbD cin _ _ hi]
          cases hcin : cin.getLsbD 0
          · simpa using hr0.1 i hi
          · simpa using hr1.1 i hi
        have hcMux :
            (mux1 cin (koggeStoneSlice a b lo blk 1#1).2
              (koggeStoneSlice a b lo blk 0#1).2).getLsbD 0 =
              carryFrom a b lo (cin.getLsbD 0) blk := by
          rw [mux1_getLsbD]
          cases hcin : cin.getLsbD 0
          · simpa using hr0.2
          · simpa using hr1.2
        have hrest := ih (m + 1 - blk) hlt (lo + blk)
          (mux1 cin (koggeStoneSlice a b lo blk 1#1).2 (koggeStoneSlice a b lo blk 0#1).2)
        refine ⟨sliceAddOk_cast (by omega) a b lo (cin.getLsbD 0) _
          (sliceAddOk_append hsMux hcMux hrest.1), ?_⟩
        rw [hrest.2, hcMux, ← carryFrom_add]; congr 1; omega

theorem cselKoggeStoneAdd_eq_add {w : Nat} (a b : BitVec w) (blk : Nat := 8) :
    cselKoggeStoneAdd a b blk = a + b := by
  apply eq_add_of_sliceAddOk
  have h := (cselKoggeStoneCore_ok a b (if blk == 0 then 1 else blk)
    (by cases blk <;> simp) w 0 0#1).1
  simpa [cselKoggeStoneAdd] using h

/-- Hybrid 2: Han-Carlson upper `(w - k)` bits fed by a `k = w / 4` Ripple-Carry tail. -/
@[expose] def hanCarlsonRippleAdd {w : Nat} (a b : BitVec w) : BitVec w :=
  let lo := w / 4
  let hi := w - lo
  let (loS, cMid) := rcaSlice a b 0 lo 0#1
  let (hiS, _) := hanCarlsonSlice a b lo hi cMid
  (hiS ++ loS).cast (by omega)

theorem hanCarlsonRippleAdd_eq_add {w : Nat} (a b : BitVec w) :
    hanCarlsonRippleAdd a b = a + b := by
  apply eq_add_of_sliceAddOk
  dsimp only [hanCarlsonRippleAdd]
  have hlo := rcaSlice_ok a b (w / 4) 0 0#1
  have hhi := hanCarlsonSlice_ok a b (w / 4) (w - w / 4) (rcaSlice a b 0 (w / 4) 0#1).2
  exact sliceAddOk_cast (by omega) a b 0 false _
    (sliceAddOk_append hlo.1 (by simpa using hlo.2) (by simpa using hhi.1))

/-- Hybrid 3: Carry-Skip outer blocks using Brent-Kung internal block adders (`blk = 8`). -/
@[expose] def brentKungSkipCore {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) (lo : Nat) :
    (len : Nat) → BitVec 1 → BitVec len × BitVec 1
  | 0, cin => (0#0, cin)
  | len + 1, cin =>
    if hle : len + 1 ≤ blk then
      brentKungSlice a b lo (len + 1) cin
    else
      let (sBlk, cBk) := brentKungSlice a b lo blk cin
      let pBlk := blockProp a b lo blk
      let cMid := cBk ||| (pBlk &&& cin)
      let (hiS, cout) := brentKungSkipCore a b blk hblk (lo + blk) (len + 1 - blk) cMid
      ((hiS ++ sBlk).cast (by omega), cout)
termination_by len => len

@[expose] def brentKungSkipAdd {w : Nat} (a b : BitVec w) (blk : Nat := 8) : BitVec w :=
  let blk' := if blk == 0 then 1 else blk
  (brentKungSkipCore a b blk' (by dsimp only [blk']; cases blk <;> simp) 0 w 0#1).1

theorem brentKungSkipCore_ok {w : Nat} (a b : BitVec w) (blk : Nat) (hblk : blk ≥ 1) :
    ∀ (len lo : Nat) (cin : BitVec 1),
      SliceAddOk a b lo len (cin.getLsbD 0) (brentKungSkipCore a b blk hblk lo len cin).1 ∧
      (brentKungSkipCore a b blk hblk lo len cin).2.getLsbD 0 =
        carryFrom a b lo (cin.getLsbD 0) len := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo cin
    match len with
    | 0 => rw [brentKungSkipCore]; exact ⟨sliceAddOk_zero a b lo (cin.getLsbD 0), rfl⟩
    | m + 1 =>
      rw [brentKungSkipCore]
      split
      · exact brentKungSlice_ok a b lo (m + 1) cin
      · next hgt =>
        have hlt : m + 1 - blk < m + 1 := by omega
        have hr := brentKungSlice_ok a b lo blk cin
        dsimp only
        have hcMid :
            ((brentKungSlice a b lo blk cin).2 ||| (blockProp a b lo blk &&& cin)).getLsbD 0 =
              carryFrom a b lo (cin.getLsbD 0) blk := by
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hr.2, blockProp_ok]
          exact cskip_bypass_eq a b lo blk (cin.getLsbD 0)
        have hrest := ih (m + 1 - blk) hlt (lo + blk)
          ((brentKungSlice a b lo blk cin).2 ||| (blockProp a b lo blk &&& cin))
        refine ⟨sliceAddOk_cast (by omega) a b lo (cin.getLsbD 0) _
          (sliceAddOk_append hr.1 hcMid hrest.1), ?_⟩
        rw [hrest.2, hcMid, ← carryFrom_add]; congr 1; omega

theorem brentKungSkipAdd_eq_add {w : Nat} (a b : BitVec w) (blk : Nat := 8) :
    brentKungSkipAdd a b blk = a + b := by
  apply eq_add_of_sliceAddOk
  have h := (brentKungSkipCore_ok a b (if blk == 0 then 1 else blk)
    (by cases blk <;> simp) w 0 0#1).1
  simpa [brentKungSkipAdd] using h

/-! ## 8. 3-Operand Carry-Save Adder (CSA) + Prefix Final Adder -/

/-- 3:2 Carry-Save Adder compressor reducing `(a, b, c)` to `(sumVec, carryVec)` with
`sumVec + carryVec = a + b + c`. -/
@[expose, inline] def csaCompress {w : Nat} (a b c : BitVec w) : BitVec w × BitVec w :=
  let s := (a ^^^ b) ^^^ c
  let cy := ((a &&& b) ||| (b &&& c) ||| (a &&& c)) <<< 1
  (s, cy)

/-- Generic 3-operand CSA + final 2-operand adder. -/
@[expose, inline] def csaAdd3 {w : Nat} (finalAdd : BitVec w → BitVec w → BitVec w)
    (a b c : BitVec w) : BitVec w :=
  let (s, cy) := csaCompress a b c
  finalAdd s cy

@[expose, inline] def csaKoggeStone {w : Nat} (a b c : BitVec w) : BitVec w :=
  csaAdd3 koggeStoneAdd a b c

@[expose, inline] def csaBrentKung {w : Nat} (a b c : BitVec w) : BitVec w :=
  csaAdd3 brentKungAdd a b c

@[expose, inline] def csaSklansky {w : Nat} (a b c : BitVec w) : BitVec w :=
  csaAdd3 sklanskyAdd a b c

@[expose, inline] def csaHanCarlson {w : Nat} (a b c : BitVec w) : BitVec w :=
  csaAdd3 hanCarlsonAdd a b c

private theorem nat_xor_add_two_and (x y : Nat) : (x ^^^ y) + 2 * (x &&& y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h0 : x = 0 ∧ y = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hlt : x / 2 < x ∨ y / 2 < y := by omega
      have hdiv : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
        simpa using (Nat.xor_div_two_pow (a := x) (b := y) (n := 1))
      have hdiv2 : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        simpa using (Nat.and_div_two_pow (a := x) (b := y) (n := 1))
      have hmod1 : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
        simpa using Nat.xor_mod_two_pow (a := x) (b := y) (n := 1)
      have hmod2 : (x &&& y) % 2 = (x % 2) &&& (y % 2) := by
        simpa using Nat.and_mod_two_pow (a := x) (b := y) (n := 1)
      have hx : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have hy : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
      have hxy : x ^^^ y = 2 * ((x / 2) ^^^ (y / 2)) + ((x % 2) ^^^ (y % 2)) := by
        rw [← hdiv, ← hmod1]; exact (Nat.div_add_mod (x ^^^ y) 2).symm
      have ha : x &&& y = 2 * ((x / 2) &&& (y / 2)) + ((x % 2) &&& (y % 2)) := by
        rw [← hdiv2, ← hmod2]; exact (Nat.div_add_mod (x &&& y) 2).symm
      have hih : ((x / 2) ^^^ (y / 2)) + 2 * ((x / 2) &&& (y / 2)) = x / 2 + y / 2 := by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · exact ih (x / 2) (by omega) (y / 2)
      have hb : (x % 2 ^^^ y % 2) + 2 * (x % 2 &&& y % 2) = x % 2 + y % 2 := by
        have hx2 := Nat.mod_lt x (by decide : 0 < 2)
        have hy2 := Nat.mod_lt y (by decide : 0 < 2)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx2) with hx0 | hx1 <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy2) with hy0 | hy1
        · have hx0' : x % 2 = 0 := by omega
          have hy0' : y % 2 = 0 := by omega
          rw [hx0', hy0']; decide
        · have hx0' : x % 2 = 0 := by omega
          have hy1' : y % 2 = 1 := by omega
          rw [hx0', hy1']; decide
        · have hx1' : x % 2 = 1 := by omega
          have hy0' : y % 2 = 0 := by omega
          rw [hx1', hy0']; decide
        · have hx1' : x % 2 = 1 := by omega
          have hy1' : y % 2 = 1 := by omega
          rw [hx1', hy1']; decide
      omega

private theorem nat_or_add_and (x y : Nat) : (x ||| y) + (x &&& y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hdiv1 : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
        simpa using (Nat.or_div_two_pow (a := x) (b := y) (n := 1))
      have hdiv2 : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        simpa using (Nat.and_div_two_pow (a := x) (b := y) (n := 1))
      have hmod1 : (x ||| y) % 2 = (x % 2) ||| (y % 2) := by
        simpa using Nat.or_mod_two_pow (a := x) (b := y) (n := 1)
      have hmod2 : (x &&& y) % 2 = (x % 2) &&& (y % 2) := by
        simpa using Nat.and_mod_two_pow (a := x) (b := y) (n := 1)
      have hih := ih (x / 2) (by omega) (y / 2)
      have hb : (x % 2 ||| y % 2) + (x % 2 &&& y % 2) = x % 2 + y % 2 := by
        have hx2 := Nat.mod_lt x (by decide : 0 < 2)
        have hy2 := Nat.mod_lt y (by decide : 0 < 2)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx2) with hx0 | hx1 <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy2) with hy0 | hy1
        · have hx0' : x % 2 = 0 := by omega
          have hy0' : y % 2 = 0 := by omega
          rw [hx0', hy0']; decide
        · have hx0' : x % 2 = 0 := by omega
          have hy1' : y % 2 = 1 := by omega
          rw [hx0', hy1']; decide
        · have hx1' : x % 2 = 1 := by omega
          have hy0' : y % 2 = 0 := by omega
          rw [hx1', hy0']; decide
        · have hx1' : x % 2 = 1 := by omega
          have hy1' : y % 2 = 1 := by omega
          rw [hx1', hy1']; decide
      have hx := (Nat.div_add_mod x 2).symm
      have hy := (Nat.div_add_mod y 2).symm
      have hor := (Nat.div_add_mod (x ||| y) 2).symm
      have hand := (Nat.div_add_mod (x &&& y) 2).symm
      rw [hdiv1, hmod1] at hor
      rw [hdiv2, hmod2] at hand
      omega

private theorem add_eq_xor_add_and_shl1 {w : Nat} (x y : BitVec w) :
    (x ^^^ y) + ((x &&& y) <<< 1) = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm _ 2,
    nat_xor_add_two_and x.toNat y.toNat]

private theorem bv_or_eq_add_of_and_zero {w : Nat} {x y : BitVec w} (h : x &&& y = 0#w) :
    x ||| y = x + y := by
  apply BitVec.eq_of_toNat_eq
  have h0 : x.toNat &&& y.toNat = 0 := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using this
  have hsum := nat_or_add_and x.toNat y.toNat
  rw [h0, Nat.add_zero] at hsum
  have hlt : x.toNat + y.toNat < 2 ^ w := by
    have := (x ||| y).isLt
    simpa [BitVec.toNat_or, hsum] using this
  simp only [BitVec.toNat_or, BitVec.toNat_add, hsum]
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem bv_shl1_add {w : Nat} (x y : BitVec w) :
    (x + y) <<< 1 = (x <<< 1) + (y <<< 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_mod ((x.toNat + y.toNat) % 2 ^ w) 2 (2 ^ w), Nat.mod_mod,
    ← Nat.mul_mod (x.toNat + y.toNat) 2 (2 ^ w), Nat.add_mul, Nat.add_mod]

theorem csaCompress_add_eq {w : Nat} (a b c : BitVec w) :
    let (s, cy) := csaCompress a b c
    s + cy = a + b + c := by
  dsimp only [csaCompress]
  have hdisj : ((a &&& b) &&& ((a ^^^ b) &&& c)) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
  have hor_eq : ((a &&& b) ||| (b &&& c) ||| (a &&& c)) =
      (a &&& b) + ((a ^^^ b) &&& c) := by
    have h1 : ((a &&& b) ||| (b &&& c) ||| (a &&& c)) =
        (a &&& b) ||| ((a ^^^ b) &&& c) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl
    rw [h1]
    exact bv_or_eq_add_of_and_zero hdisj
  rw [hor_eq, bv_shl1_add, BitVec.add_comm ((a &&& b) <<< 1), ← BitVec.add_assoc,
    add_eq_xor_add_and_shl1 (a ^^^ b) c, BitVec.add_assoc, BitVec.add_comm c,
    ← BitVec.add_assoc, add_eq_xor_add_and_shl1 a b]

theorem csaAdd3_eq_add3 {w : Nat} {finalAdd : BitVec w → BitVec w → BitVec w}
    (hadd : ∀ x y, finalAdd x y = x + y) (a b c : BitVec w) :
    csaAdd3 finalAdd a b c = a + b + c := by
  dsimp only [csaAdd3]
  rw [hadd]
  exact csaCompress_add_eq a b c

theorem csaKoggeStone_eq_add3 {w : Nat} (a b c : BitVec w) :
    csaKoggeStone a b c = a + b + c :=
  csaAdd3_eq_add3 koggeStoneAdd_eq_add a b c

theorem csaBrentKung_eq_add3 {w : Nat} (a b c : BitVec w) :
    csaBrentKung a b c = a + b + c :=
  csaAdd3_eq_add3 brentKungAdd_eq_add a b c

theorem csaSklansky_eq_add3 {w : Nat} (a b c : BitVec w) :
    csaSklansky a b c = a + b + c :=
  csaAdd3_eq_add3 sklanskyAdd_eq_add a b c

theorem csaHanCarlson_eq_add3 {w : Nat} (a b c : BitVec w) :
    csaHanCarlson a b c = a + b + c :=
  csaAdd3_eq_add3 hanCarlsonAdd_eq_add a b c

end BvDecideQbeTest.Adders
