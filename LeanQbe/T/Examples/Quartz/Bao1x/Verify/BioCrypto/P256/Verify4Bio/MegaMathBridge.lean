/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CurveMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.WnafInvMath

/-!
# End-to-End 4-Core ECC & Shamir Mathematical Bridge (`P256.Verify4Bio.MegaMathBridge`)

Connects the 4-core word/Montgomery execution specifications (`Core0Phase0C`, `Core0Phase1`,
`Core0Phase2`, `Core1Driver`, `Core2Phase1`) directly to `BoringSsl.Ref.ecdsaP256VerifyFixed`
via `CurveMath` and `WnafInvMath`:
1. Phase-0B `bc_oncurve` ↔ `ecdsaP256OnCurveB`.
2. Phase-0C `c0Phase0CSpec` Co-Z table `{1Q, 3Q, 5Q, 7Q}` + nonzero `zFinal` & nonzero `y_j`.
3. Unified lockstep Phase-1 4-core `dbl4c`/`madd4c` Shamir merge builder (`megaShamirBuild`)
   refining `shamirMergeAff G_aff Q (wnafEnc 6 u1) (wnafEnc 4 u2)` and synchronizing
   Core 0 / Core 1 / Core 2 / Core 3 word streams by construction.
4. Phase-2 `c0Phase2Spec` (`cmp_x_coordinate`) ↔ `rx % n256 = r`.
5. Master verdict theorem: `(c0MainSpec d0).2 = MegaExpectedWord s r z qx qy`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Montgomery-Word ↔ `Fin p256` Bridge Lemmas -/

def MontWord (w : L32) : Prop :=
  w.length = 8 ∧ words32Nat w < p256

noncomputable def wordToFp (w : L32) : Fin p256 :=
  toFp (fromMont (words32Nat w))

theorem montWord_natToWords32 {x : Nat} (hx : x < p256) :
    MontWord (natToWords32 8 x) := by
  refine ⟨natToWords32_length .., ?_⟩
  rw [words32Nat_natToWords32, Nat.mod_eq_of_lt (Nat.lt_trans hx p256_lt_pow256)]
  exact hx

theorem words32Nat_natToWords32_of_lt {x : Nat} (hx : x < p256) :
    words32Nat (natToWords32 8 x) = x := by
  rw [words32Nat_natToWords32]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hx p256_lt_pow256)

theorem toFp_fromMont_montMul' (a b : Nat) :
    toFp (fromMont (montMul a b)) = toFp (fromMont a) * toFp (fromMont b) := by
  apply Fin.ext
  change fromMont (montMul a b) % p256 = (fromMont a % p256 * (fromMont b % p256)) % p256
  unfold fromMont montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  simp only [Nat.mod_mod]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  refine congrArg (· % p256) ?_
  rw [Nat.mul_assoc a b p256RInv, Nat.mul_comm b p256RInv, ← Nat.mul_assoc a p256RInv b,
    Nat.mul_assoc (a * p256RInv) b p256RInv, Nat.mul_comm p256RInv b]

theorem toFp_fromMont_fpAdd' (a b : Nat) :
    toFp (fromMont (fpAdd a b)) = toFp (fromMont a) + toFp (fromMont b) := by
  apply Fin.ext
  change fromMont (fpAdd a b) % p256 = (fromMont a % p256 + fromMont b % p256) % p256
  unfold fromMont fpAdd
  simp only [Nat.mod_mod]
  rw [Nat.mod_mul_mod, ← Nat.add_mod, Nat.add_mul]

theorem toFp_fromMont_fpSub' (a b : Nat) :
    toFp (fromMont (fpSub a b)) = toFp (fromMont a) - toFp (fromMont b) := by
  have h : toFp (fromMont (fpSub a b)) + toFp (fromMont b) = toFp (fromMont a) := by
    rw [← toFp_fromMont_fpAdd']
    apply Fin.ext
    change fromMont (fpAdd (fpSub a b) b) % p256 = fromMont a % p256
    unfold fromMont fpAdd fpSub
    simp only [Nat.mod_mod]
    have hadd : ((a % p256 + (p256 - b % p256)) % p256 + b) % p256 = a % p256 := by
      have hbm : b % p256 < p256 := Nat.mod_lt b (by decide)
      rw [Nat.mod_add_mod]
      have hdm : b / p256 * p256 + b % p256 = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b p256
      have heq : a % p256 + (p256 - b % p256) + b = a % p256 + (b / p256 + 1) * p256 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [Nat.mul_mod, hadd, ← Nat.mul_mod, Nat.mod_mul_mod]
  grobner

theorem toFp_fromMont_toMont' (x : Nat) :
    toFp (fromMont (montMul x (words32Nat constR2PWords))) = toFp x := by
  rw [words32Nat_constR2P]
  apply Fin.ext
  change fromMont (montMul x p256R2) % p256 = x % p256
  have hR2 : (p256R2 * p256RInv * p256RInv) % p256 = 1 := by decide
  unfold fromMont montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  rw [Nat.mod_mod, Nat.mod_mul_mod]
  have h1 : x * p256R2 * p256RInv * p256RInv = x * (p256R2 * p256RInv * p256RInv) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [h1, Nat.mul_mod, hR2, Nat.mul_one, Nat.mod_mod]

theorem toFp_fromMont_constRP : wordToFp constRPWords = 1 := by
  unfold wordToFp
  rw [words32Nat_constRP]
  decide

theorem toFp_fromMont_constBMont : wordToFp constBMontWords = toFp b256 := by
  unfold wordToFp
  rw [constBMont_fromMont]

theorem wordToFp_inj {a b : L32} (ha : MontWord a) (hb : MontWord b) :
    wordToFp a = wordToFp b ↔ a = b := by
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    change fromMont (words32Nat a) % p256 = fromMont (words32Nat b) % p256 at hv
    unfold fromMont at hv
    rw [Nat.mod_mod, Nat.mod_mod] at hv
    have hRR : (p256RInv * 2 ^ 256) % p256 = 1 := by
      rw [Nat.mul_comm]; exact p256R_mul_RInv
    have hmul : ∀ x, x < p256 → (x * p256RInv % p256 * 2 ^ 256) % p256 = x := fun x hx => by
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hRR, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt hx]
    have hna : words32Nat a = words32Nat b := by
      rw [← hmul (words32Nat a) ha.2, ← hmul (words32Nat b) hb.2, hv]
    exact words32Nat_inj (ha.1.trans hb.1.symm) hna
  · intro h; rw [h]

theorem wordToFp_eq_zero_iff {a : L32} (ha : MontWord a) :
    wordToFp a = 0 ↔ words32Nat a = 0 := by
  have hz : MontWord (natToWords32 8 0) := montWord_natToWords32 (by decide)
  have hz0 : wordToFp (natToWords32 8 0) = 0 := by
    unfold wordToFp; rw [words32Nat_natToWords32_of_lt (by decide)]; decide
  rw [← hz0, wordToFp_inj ha hz]
  constructor
  · intro h; rw [h, words32Nat_natToWords32_of_lt (by decide)]
  · intro h
    exact words32Nat_inj (ha.1.trans (natToWords32_length ..).symm)
      (h.trans (words32Nat_natToWords32_of_lt (by decide)).symm)

theorem wordToFp_mul {a b : L32} :
    wordToFp (natToWords32 8 (montMul (words32Nat a) (words32Nat b))) =
      wordToFp a * wordToFp b := by
  unfold wordToFp
  rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_montMul']

theorem wordToFp_add {a b : L32} :
    wordToFp (natToWords32 8 (fpAdd (words32Nat a) (words32Nat b))) =
      wordToFp a + wordToFp b := by
  unfold wordToFp
  rw [words32Nat_natToWords32_of_lt (fpAdd_lt ..), toFp_fromMont_fpAdd']

theorem wordToFp_sub {a b : L32} :
    wordToFp (natToWords32 8 (fpSub (words32Nat a) (words32Nat b))) =
      wordToFp a - wordToFp b := by
  unfold wordToFp
  rw [words32Nat_natToWords32_of_lt (fpSub_lt ..), toFp_fromMont_fpSub']

theorem wordToFp_neg (a : L32) :
    wordToFp (natToWords32 8 (fpSub 0 (words32Nat a))) = -wordToFp a := by
  unfold wordToFp
  rw [words32Nat_natToWords32_of_lt (fpSub_lt ..), toFp_fromMont_fpSub']
  have h0 : toFp (fromMont 0) = 0 := by decide
  rw [h0]; grobner

theorem wordToFp_mul3 (x : Nat) :
    wordToFp (natToWords32 8 ((3 * x) % p256)) = 3 * toFp (fromMont x) := by
  unfold wordToFp
  rw [words32Nat_natToWords32_of_lt (Nat.mod_lt _ (by decide))]
  have h3 : toFp (fromMont ((3 * x) % p256)) =
      toFp (fromMont (fpAdd (fpAdd x x) x)) := by
    apply Fin.ext
    change fromMont ((3 * x) % p256) % p256 = fromMont (fpAdd (fpAdd x x) x) % p256
    unfold fromMont fpAdd
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mul_mod, Nat.mod_mul_mod]
    have hadd : ((x + x) % p256 + x) % p256 = (3 * x) % p256 := by
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [Nat.mul_mod ((x + x) % p256 + x), hadd, ← Nat.mul_mod]
  rw [h3, toFp_fromMont_fpAdd', toFp_fromMont_fpAdd']
  grobner

theorem halve_lt_p256 {y : Nat} (hy : y < p256) :
    (y + (y % 2) * p256) / 2 < p256 := by
  have hm : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hm with h0 | h1
  · rw [h0]; omega
  · rw [h1]; omega

theorem wordToFp_halve {y : L32} (hy : words32Nat y < p256) :
    wordToFp (natToWords32 8 ((words32Nat y + (words32Nat y % 2) * p256) / 2)) =
      wordToFp y * toFp ((p256 + 1) / 2) := by
  have hlt : (words32Nat y + (words32Nat y % 2) * p256) / 2 < p256 := halve_lt_p256 hy
  have h2eq : fpAdd ((words32Nat y + (words32Nat y % 2) * p256) / 2)
      ((words32Nat y + (words32Nat y % 2) * p256) / 2) = words32Nat y := by
    unfold fpAdd
    have hodd : p256 % 2 = 1 := by decide
    have hsum : (words32Nat y + (words32Nat y % 2) * p256) / 2 +
        (words32Nat y + (words32Nat y % 2) * p256) / 2 =
        words32Nat y + (words32Nat y % 2) * p256 := by
      have hm : words32Nat y % 2 = 0 ∨ words32Nat y % 2 = 1 := by omega
      rcases hm with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have h2fp : (2 : Fin p256) * wordToFp (natToWords32 8 ((words32Nat y + (words32Nat y % 2) *
    p256) / 2)) =
      wordToFp y := by
    have ha := toFp_fromMont_fpAdd' ((words32Nat y + (words32Nat y % 2) * p256) / 2)
      ((words32Nat y + (words32Nat y % 2) * p256) / 2)
    rw [h2eq] at ha
    unfold wordToFp
    rw [words32Nat_natToWords32_of_lt hlt]
    rw [ha]; grobner
  have h2inv : toFp ((p256 + 1) / 2) * (2 : Fin p256) = 1 := by decide
  calc wordToFp (natToWords32 8 ((words32Nat y + (words32Nat y % 2) * p256) / 2))
      = 1 * wordToFp (natToWords32 8 ((words32Nat y + (words32Nat y % 2) * p256) / 2)) := by grobner
    _ = toFp ((p256 + 1) / 2) * (2 * wordToFp (natToWords32 8 ((words32Nat y + (words32Nat y % 2) *
      p256) / 2))) := by
        rw [← h2inv]; grobner
    _ = wordToFp y * toFp ((p256 + 1) / 2) := by rw [h2fp]; grobner

/-! ## 2. Phase-0B On-Curve Check (`bc_oncurve`) Equivalence -/

theorem constBMont_valid : MontWord constBMontWords := ⟨by decide, by decide⟩
theorem constR2P_valid : MontWord constR2PWords := ⟨by decide, by decide⟩
theorem constRP_valid : MontWord constRPWords := ⟨by decide, by decide⟩

theorem c0_oncurve_spec {qx qy : L32} (hqx : MontWord qx) (hqy : MontWord qy) :
    let qxM := natToWords32 8 (montMul (words32Nat qx) (words32Nat constR2PWords))
    let qyM := natToWords32 8 (montMul (words32Nat qy) (words32Nat constR2PWords))
    let rOn := c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM)
    rOn.2.valid ∧
    (rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ ↔
      ecdsaP256OnCurveB (words32Nat qx) (words32Nat qy) = true) := by
  intro qxM qyM rOn
  have hqxM : MontWord qxM := montWord_natToWords32 (montMul_lt ..)
  have hqyM : MontWord qyM := montWord_natToWords32 (montMul_lt ..)
  have hs0V : (c0OnBSlots qxM qyM).valid := fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => exact hqxM
    | 1, _ => exact hqyM
    | 2, _ => exact constBMont_valid
    | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact constR2P_valid
  obtain ⟨hvOut, hfpOut⟩ := c0BcProgSpec_toFp c0BcOncurve (c0OnBSlots qxM qyM) hs0V
  have hxF : c0SlotsToFp (c0OnBSlots qxM qyM) ⟨0, by decide⟩ = toFp (words32Nat qx) := by
    change wordToFp qxM = _
    unfold wordToFp qxM
    rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_toMont']
  have hyF : c0SlotsToFp (c0OnBSlots qxM qyM) ⟨1, by decide⟩ = toFp (words32Nat qy) := by
    change wordToFp qyM = _
    unfold wordToFp qyM
    rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_toMont']
  have hbF : c0SlotsToFp (c0OnBSlots qxM qyM) ⟨2, by decide⟩ = toFp b256 :=
    toFp_fromMont_constBMont
  have hev := evalBc_oncurve (c0SlotsToFp (c0OnBSlots qxM qyM))
    (toFp (words32Nat qx)) (toFp (words32Nat qy)) hxF hyF hbF
  refine ⟨hvOut, ?_⟩
  rw [← wordToFp_inj (hvOut ⟨3, by decide⟩) (hvOut ⟨4, by decide⟩)]
  have h3 : wordToFp (rOn.2 ⟨3, by decide⟩) = toFp (words32Nat qy) ^ 2 := by
    change c0SlotsToFp rOn.2 ⟨3, by decide⟩ = _
    rw [hfpOut]; exact hev.1
  have h4 : wordToFp (rOn.2 ⟨4, by decide⟩) =
      toFp (words32Nat qx) ^ 3 - 3 * toFp (words32Nat qx) + toFp b256 := by
    change c0SlotsToFp rOn.2 ⟨4, by decide⟩ = _
    rw [hfpOut]; exact hev.2
  rw [h3, h4, ← onCurve_iff_fin hqx.2 hqy.2]
  unfold ecdsaP256OnCurveB
  simp only [decide_eq_true_eq]
  rfl

/-! ## 3. Phase-0C Co-Z Table (`{1Q, 3Q, 5Q, 7Q}`) Exactness -/

noncomputable def c0Phase0CZFinal (qxM qyM : L32) : L32 :=
  let s0 := setC0Slot (setC0Slot (setC0Slot (c0OnBSlots qxM qyM) ⟨0, by decide⟩ qxM)
    ⟨1, by decide⟩ qyM) ⟨2, by decide⟩ constRPWords
  let rDblu := c0BcProgSpec c0BcDblu s0
  let sD := setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩)
  let rZ0 := c0BcProgSpec c0BcZaddu sD
  let rZ1 := c0BcProgSpec c0BcZaddu rZ0.2
  let rZ2 := c0BcProgSpec c0BcZaddu rZ1.2
  rZ2.2 ⟨4, by decide⟩

private theorem c0Phase0CSpec_indep' (qxM qyM dP u1 u2 : L32) (s1 s2 : C0Slots) :
    c0Phase0CSpec qxM qyM dP u1 u2 s1 = c0Phase0CSpec qxM qyM dP u1 u2 s2 := by
  unfold c0Phase0CSpec
  have hdblu : ∀ a b : C0Slots,
      a ⟨0, by decide⟩ = b ⟨0, by decide⟩ → a ⟨1, by decide⟩ = b ⟨1, by decide⟩ →
      a ⟨2, by decide⟩ = b ⟨2, by decide⟩ →
      (c0BcProgSpec c0BcDblu a).1 = (c0BcProgSpec c0BcDblu b).1 ∧
      ∀ i : Fin 8, i.val ≠ 7 → (c0BcProgSpec c0BcDblu a).2 i = (c0BcProgSpec c0BcDblu b).2 i := by
    intro a b ha0 ha1 ha2
    have h := c0BcProgSpec_agree_mask (prog := c0BcDblu) (s1 := a) (s2 := b)
      (m := fun i => decide (i.val < 3)) (by decide) (fun i hi => by
        have hlt := of_decide_eq_true hi
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [this]; exact ha0
        by_cases hi1 : i.val = 1
        · have : i = ⟨1, by decide⟩ := Fin.ext hi1; rw [this]; exact ha1
        have hi2 : i.val = 2 := by omega
        have : i = ⟨2, by decide⟩ := Fin.ext hi2; rw [this]; exact ha2)
    have hmOut : ∀ i : Fin 8, i.val ≠ 7 →
        c0BcProgMask c0BcDblu (fun j => decide (j.val < 3)) i = true := by decide
    exact ⟨h.1, fun i hi => h.2 i (hmOut i hi)⟩
  have hzaddu : ∀ a b : C0Slots,
      (∀ i : Fin 8, i.val ≠ 7 → a i = b i) →
      (c0BcProgSpec c0BcZaddu a).1 = (c0BcProgSpec c0BcZaddu b).1 ∧
      ∀ i : Fin 8, (c0BcProgSpec c0BcZaddu a).2 i = (c0BcProgSpec c0BcZaddu b).2 i := by
    intro a b hab
    have h := c0BcProgSpec_agree_mask (prog := c0BcZaddu) (s1 := a) (s2 := b)
      (m := fun i => decide (i.val ≠ 7)) (by decide) (fun i hi => hab i (of_decide_eq_true hi))
    have hmOut : ∀ i : Fin 8, c0BcProgMask c0BcZaddu (fun j => decide (j.val ≠ 7)) i = true := by
      decide
    exact ⟨h.1, fun i => h.2 i (hmOut i)⟩
  have hD := hdblu
    (setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
      by decide⟩ constRPWords)
    (setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM) ⟨2,
      by decide⟩ constRPWords)
    rfl rfl rfl
  have hSD : ∀ i : Fin 8, i.val ≠ 7 →
      setC0Slot (c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1,
        by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨2, by decide⟩
        ((c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s1 ⟨0, by decide⟩ qxM) ⟨1,
          by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨6, by decide⟩) i =
      setC0Slot (c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1,
        by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨2, by decide⟩
        ((c0BcProgSpec c0BcDblu (setC0Slot (setC0Slot (setC0Slot s2 ⟨0, by decide⟩ qxM) ⟨1,
          by decide⟩ qyM) ⟨2, by decide⟩ constRPWords)).2 ⟨6, by decide⟩) i := by
    intro i hi; dsimp only [setC0Slot]
    by_cases h2 : i = ⟨2, by decide⟩
    · simp only [h2, ↓reduceIte]; exact hD.2 ⟨6, by decide⟩ (by decide)
    · simp only [h2, ↓reduceIte]; exact hD.2 i hi
  have hZ0 := hzaddu _ _ hSD
  have hZ0eq : (c0BcProgSpec c0BcZaddu _).2 = (c0BcProgSpec c0BcZaddu _).2 := funext hZ0.2
  simp only [hD.1, hZ0.1, hZ0eq]

theorem c0Phase0C_zFinal_eq (qxM qyM dP u1 u2 : L32) (sInit : C0Slots) :
    (c0Phase0CSpec qxM qyM dP u1 u2 sInit).2.1 = c0Phase0CZFinal qxM qyM := by
  have hind := c0Phase0CSpec_indep' qxM qyM dP u1 u2 sInit (c0OnBSlots qxM qyM)
  exact congrArg (fun t => t.2.1) hind

/-- Full Phase-0C Co-Z table correctness:
1. `zFinal` is valid and nonzero (`1 ≤ words32Nat zFinal < p256`),
2. For any `dP` with `(words32Nat dP * words32Nat zFinal) % p256 = 2^600 % p256`, the output
   tables `tblXQ = ![qxM, x3Q, x5Q, x7Q]` and `tblYQ = ![qyM, y3Q, y5Q, y7Q]` are all valid
   `< p256`, have nonzero `y` (`1 ≤ words32Nat (tblYQ j)`), and represent exact affine
   `affNMul (2 * j.val + 1) (.pt qx qy)` in Montgomery form! -/
private theorem c0Phase0C_math_spec_aux {qx qy qxM qyM : L32}
    (hqx : MontWord qx) (hqy : MontWord qy)
    (hqxM : MontWord qxM) (hqyM : MontWord qyM)
    (hfpX : wordToFp qxM = toFp (words32Nat qx))
    (hfpY : wordToFp qyM = toFp (words32Nat qy))
    (hon : ecdsaP256OnCurveB (words32Nat qx) (words32Nat qy) = true) :
    let zFinal := c0Phase0CZFinal qxM qyM
    MontWord zFinal ∧ 1 ≤ words32Nat zFinal ∧
    ∀ (dP u1 u2 : L32) (sInit : C0Slots),
      (words32Nat dP * words32Nat zFinal) % p256 = 2 ^ 600 % p256 →
      let r0c := c0Phase0CSpec qxM qyM dP u1 u2 sInit
      let tblXQ : Fin 4 → L32 := fun j =>
        match j.val with | 0 => qxM | 1 => r0c.2.2.2.2.2.2.1 | 2 => r0c.2.2.2.2.1 | _ => r0c.2.2.1
      let tblYQ : Fin 4 → L32 := fun j =>
        match j.val with
        | 0 => qyM | 1 => r0c.2.2.2.2.2.2.2 | 2 => r0c.2.2.2.2.2.1 | _ => r0c.2.2.2.1
      (∀ j : Fin 4, MontWord (tblXQ j) ∧ MontWord (tblYQ j) ∧ 1 ≤ words32Nat (tblYQ j) ∧
        AffPt.pt (wordToFp (tblXQ j)).val (wordToFp (tblYQ j)).val =
          affNMul (2 * j.val + 1) (.pt (words32Nat qx) (words32Nat qy))) := by
  intro zFinal
  have hOnC : (AffPt.pt (words32Nat qx) (words32Nat qy)).onCurve := by
    unfold ecdsaP256OnCurveB at hon
    simp only [decide_eq_true_eq] at hon
    exact hon
  have hFinC : toFp (words32Nat qy) ^ 2 =
      toFp (words32Nat qx) ^ 3 - 3 * toFp (words32Nat qx) + toFp b256 :=
    (onCurve_iff_fin hqx.2 hqy.2).mp hOnC
  let s0 := setC0Slot (setC0Slot (setC0Slot (c0OnBSlots qxM qyM) ⟨0, by decide⟩ qxM)
    ⟨1, by decide⟩ qyM) ⟨2, by decide⟩ constRPWords
  have hs0V : s0.valid := fun i => by
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => exact hqxM
    | 1, _ => exact hqyM
    | 2, _ => exact constRP_valid
    | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact constR2P_valid
  obtain ⟨rDblu, hrDblu⟩ : ∃ x, x = c0BcProgSpec c0BcDblu s0 := ⟨_, rfl⟩
  obtain ⟨hDbluV, hDbluFp⟩ := hrDblu ▸ c0BcProgSpec_toFp c0BcDblu s0 hs0V
  let sD := setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩)
  have hsDV : sD.valid := fun i => by
    dsimp only [sD, setC0Slot]; by_cases hi : i = ⟨2, by decide⟩
    · rw [ite_eq_left hi]; exact hDbluV ⟨6, by decide⟩
    · rw [ite_eq_right hi]; exact hDbluV i
  have hsDFp : c0SlotsToFp sD = setBcSlot (c0SlotsToFp rDblu.2) ⟨2, by decide⟩
      (c0SlotsToFp rDblu.2 ⟨6, by decide⟩) := by
    funext i; dsimp only [c0SlotsToFp, sD, setC0Slot, setBcSlot]
    by_cases hi : i = ⟨2, by decide⟩
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  obtain ⟨rZ0, hrZ0⟩ : ∃ x, x = c0BcProgSpec c0BcZaddu sD := ⟨_, rfl⟩
  obtain ⟨hZ0V, hZ0Fp⟩ := hrZ0 ▸ c0BcProgSpec_toFp c0BcZaddu sD hsDV
  obtain ⟨rZ1, hrZ1⟩ : ∃ x, x = c0BcProgSpec c0BcZaddu rZ0.2 := ⟨_, rfl⟩
  obtain ⟨hZ1V, hZ1Fp⟩ := hrZ1 ▸ c0BcProgSpec_toFp c0BcZaddu rZ0.2 hZ0V
  obtain ⟨rZ2, hrZ2⟩ : ∃ x, x = c0BcProgSpec c0BcZaddu rZ1.2 := ⟨_, rfl⟩
  obtain ⟨hZ2V, hZ2Fp⟩ := hrZ2 ▸ c0BcProgSpec_toFp c0BcZaddu rZ1.2 hZ1V
  have hzFinalEq : zFinal = rZ2.2 ⟨4, by decide⟩ := by
    dsimp only [zFinal, c0Phase0CZFinal]
    change (c0BcProgSpec c0BcZaddu (c0BcProgSpec c0BcZaddu (c0BcProgSpec c0BcZaddu
      (setC0Slot (c0BcProgSpec c0BcDblu s0).2 ⟨2, by decide⟩ ((c0BcProgSpec c0BcDblu s0).2 ⟨6,
        by decide⟩))).2).2).2 ⟨4, by decide⟩ = _
    rw [← hrDblu, ← hrZ0, ← hrZ1, ← hrZ2]
  have hs0Fp : c0SlotsToFp s0 0 = toFp (words32Nat qx) ∧
      c0SlotsToFp s0 1 = toFp (words32Nat qy) ∧ c0SlotsToFp s0 2 = 1 :=
    ⟨hfpX, hfpY, toFp_fromMont_constRP⟩
  have hcoz := phase0c_coz_spec (x := toFp (words32Nat qx)) (y := toFp (words32Nat qy))
    hFinC (s0 := c0SlotsToFp s0) (sd := c0SlotsToFp rDblu.2)
    (s1 := c0SlotsToFp rZ0.2) (s2 := c0SlotsToFp rZ1.2) (s3 := c0SlotsToFp rZ2.2)
    hs0Fp hDbluFp (by rw [hZ0Fp, hsDFp]; rfl) hZ1Fp hZ2Fp
  have hzV : MontWord zFinal := hzFinalEq ▸ hZ2V ⟨4, by decide⟩
  have hzNe : words32Nat zFinal ≠ 0 := by
    intro h0
    have hfp0 : wordToFp zFinal = 0 := (wordToFp_eq_zero_iff hzV).mpr h0
    rw [hzFinalEq] at hfp0
    exact hcoz.2.2.2.1 hfp0
  refine ⟨hzV, Nat.pos_of_ne_zero hzNe, fun dP u1 u2 sInit hdP => ?_⟩
  have hind := c0Phase0CSpec_indep' qxM qyM dP u1 u2 sInit (c0OnBSlots qxM qyM)
  obtain ⟨invZ3, hinvZ3⟩ : ∃ x, x =
    natToWords32 8 (montMul (words32Nat dP) (words32Nat constInv2PR3Words)) := ⟨_, rfl⟩
  have hinvZ3V : MontWord invZ3 := hinvZ3 ▸ montWord_natToWords32 (montMul_lt ..)
  have hinvZ3Mul : wordToFp (rZ2.2 ⟨4, by decide⟩) * wordToFp invZ3 = 1 := by
    rw [hinvZ3]
    unfold wordToFp
    rw [words32Nat_natToWords32_of_lt (montMul_lt ..)]
    exact invVar_modP_spec (zMont := words32Nat (rZ2.2 ⟨4, by decide⟩)) (d := words32Nat dP)
      (hzFinalEq ▸ hdP)
  let sM0 := setC0Slot (setC0Slot rZ2.2 ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3
  let sB3 := setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (rZ2.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ2.2 ⟨3, by decide⟩)
  have hsB3V : sB3.valid := fun i => by
    dsimp only [sB3, sM0, setC0Slot]
    by_cases h1 : i = ⟨1, by decide⟩; · rw [ite_eq_left h1]; exact hZ2V ⟨3, by decide⟩
    rw [ite_eq_right h1]
    by_cases h0 : i = ⟨0, by decide⟩; · rw [ite_eq_left h0]; exact hZ2V ⟨2, by decide⟩
    rw [ite_eq_right h0]
    by_cases h4 : i = ⟨4, by decide⟩; · rw [ite_eq_left h4]; exact hinvZ3V
    rw [ite_eq_right h4]
    by_cases h5 : i = ⟨5, by decide⟩; · rw [ite_eq_left h5]; exact ⟨by decide, constInv2PR3_lt⟩
    rw [ite_eq_right h5]; exact hZ2V i
  obtain ⟨rN3, hrN3⟩ : ∃ x, x = c0BcProgSpec c0BcBwdNorm sB3 := ⟨_, rfl⟩
  obtain ⟨hN3V, hN3Fp⟩ := hrN3 ▸ c0BcProgSpec_toFp c0BcBwdNorm sB3 hsB3V
  have hN3_4 : rN3.2 ⟨4, by decide⟩ = invZ3 :=
    hrN3 ▸ c0BcProgSpec_unwritten (prog := c0BcBwdNorm) (s := sB3) (d := ⟨4, by decide⟩) (by decide)
  let h3 := rZ2.2 ⟨5, by decide⟩
  obtain ⟨invZ2, hinvZ2⟩ : ∃ x, x = natToWords32 8 (montMul (words32Nat (rN3.2 ⟨4,
    by decide⟩)) (words32Nat h3)) := ⟨_, rfl⟩
  have hinvZ2V : MontWord invZ2 := hinvZ2 ▸ montWord_natToWords32 (montMul_lt ..)
  let sM2 := setC0Slot (setC0Slot rN3.2 ⟨5, by decide⟩ h3) ⟨4, by decide⟩ invZ2
  let sB2 := setC0Slot (setC0Slot sM2 ⟨0, by decide⟩ (rZ1.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ1.2 ⟨3, by decide⟩)
  have hsB2V : sB2.valid := fun i => by
    dsimp only [sB2, sM2, setC0Slot]
    by_cases h1 : i = ⟨1, by decide⟩; · rw [ite_eq_left h1]; exact hZ1V ⟨3, by decide⟩
    rw [ite_eq_right h1]
    by_cases h0 : i = ⟨0, by decide⟩; · rw [ite_eq_left h0]; exact hZ1V ⟨2, by decide⟩
    rw [ite_eq_right h0]
    by_cases h4 : i = ⟨4, by decide⟩; · rw [ite_eq_left h4]; exact hinvZ2V
    rw [ite_eq_right h4]
    by_cases h5 : i = ⟨5, by decide⟩; · rw [ite_eq_left h5]; exact hZ2V ⟨5, by decide⟩
    rw [ite_eq_right h5]; exact hN3V i
  obtain ⟨rN2, hrN2⟩ : ∃ x, x = c0BcProgSpec c0BcBwdNorm sB2 := ⟨_, rfl⟩
  obtain ⟨hN2V, hN2Fp⟩ := hrN2 ▸ c0BcProgSpec_toFp c0BcBwdNorm sB2 hsB2V
  have hN2_4 : rN2.2 ⟨4, by decide⟩ = invZ2 :=
    hrN2 ▸ c0BcProgSpec_unwritten (prog := c0BcBwdNorm) (s := sB2) (d := ⟨4, by decide⟩) (by decide)
  let h2 := rZ1.2 ⟨5, by decide⟩
  obtain ⟨invZ1, hinvZ1⟩ : ∃ x, x = natToWords32 8 (montMul (words32Nat (rN2.2 ⟨4,
    by decide⟩)) (words32Nat h2)) := ⟨_, rfl⟩
  have hinvZ1V : MontWord invZ1 := hinvZ1 ▸ montWord_natToWords32 (montMul_lt ..)
  let sM1 := setC0Slot (setC0Slot rN2.2 ⟨5, by decide⟩ h2) ⟨4, by decide⟩ invZ1
  let sB1 := setC0Slot (setC0Slot sM1 ⟨0, by decide⟩ (rZ0.2 ⟨2, by decide⟩))
    ⟨1, by decide⟩ (rZ0.2 ⟨3, by decide⟩)
  have hsB1V : sB1.valid := fun i => by
    dsimp only [sB1, sM1, setC0Slot]
    by_cases h1 : i = ⟨1, by decide⟩; · rw [ite_eq_left h1]; exact hZ0V ⟨3, by decide⟩
    rw [ite_eq_right h1]
    by_cases h0 : i = ⟨0, by decide⟩; · rw [ite_eq_left h0]; exact hZ0V ⟨2, by decide⟩
    rw [ite_eq_right h0]
    by_cases h4 : i = ⟨4, by decide⟩; · rw [ite_eq_left h4]; exact hinvZ1V
    rw [ite_eq_right h4]
    by_cases h5 : i = ⟨5, by decide⟩; · rw [ite_eq_left h5]; exact hZ1V ⟨5, by decide⟩
    rw [ite_eq_right h5]; exact hN2V i
  obtain ⟨rN1, hrN1⟩ : ∃ x, x = c0BcProgSpec c0BcBwdNorm sB1 := ⟨_, rfl⟩
  obtain ⟨hN1V, hN1Fp⟩ := hrN1 ▸ c0BcProgSpec_toFp c0BcBwdNorm sB1 hsB1V
  have hr0cFields : let r0c := c0Phase0CSpec qxM qyM dP u1 u2 sInit
      r0c.2.2.1 = rN3.2 ⟨2, by decide⟩ ∧ r0c.2.2.2.1 = rN3.2 ⟨3, by decide⟩ ∧
      r0c.2.2.2.2.1 = rN2.2 ⟨2, by decide⟩ ∧ r0c.2.2.2.2.2.1 = rN2.2 ⟨3, by decide⟩ ∧
      r0c.2.2.2.2.2.2.1 = rN1.2 ⟨2, by decide⟩ ∧ r0c.2.2.2.2.2.2.2 = rN1.2 ⟨3, by decide⟩ := by
    have hs0Eq : setC0Slot (setC0Slot (setC0Slot (c0OnBSlots qxM qyM) ⟨0, by decide⟩ qxM)
        ⟨1, by decide⟩ qyM) ⟨2, by decide⟩ constRPWords = s0 := rfl
    have hrDblu' : c0BcProgSpec c0BcDblu s0 = rDblu := hrDblu.symm
    have hrZ0' : c0BcProgSpec c0BcZaddu (setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6,
      by decide⟩)) = rZ0 :=
      hrZ0.symm
    have hrZ1' : c0BcProgSpec c0BcZaddu rZ0.2 = rZ1 := hrZ1.symm
    have hrZ2' : c0BcProgSpec c0BcZaddu rZ1.2 = rZ2 := hrZ2.symm
    have hinvZ3' : natToWords32 8 (montMul (words32Nat dP) (words32Nat constInv2PR3Words)) =
      invZ3 :=
      hinvZ3.symm
    have hrN3' : c0BcProgSpec c0BcBwdNorm (setC0Slot (setC0Slot (setC0Slot (setC0Slot rZ2.2
        ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3)
        ⟨0, by decide⟩ (rZ2.2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (rZ2.2 ⟨3, by decide⟩)) = rN3 :=
      hrN3.symm
    have hinvZ2' : natToWords32 8 (montMul (words32Nat (rN3.2 ⟨4, by decide⟩))
        (words32Nat (rZ2.2 ⟨5, by decide⟩))) = invZ2 := hinvZ2.symm
    have hrN2' : c0BcProgSpec c0BcBwdNorm (setC0Slot (setC0Slot (setC0Slot (setC0Slot rN3.2
        ⟨5, by decide⟩ (rZ2.2 ⟨5, by decide⟩)) ⟨4, by decide⟩ invZ2)
        ⟨0, by decide⟩ (rZ1.2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (rZ1.2 ⟨3, by decide⟩)) = rN2 :=
      hrN2.symm
    have hinvZ1' : natToWords32 8 (montMul (words32Nat (rN2.2 ⟨4, by decide⟩))
        (words32Nat (rZ1.2 ⟨5, by decide⟩))) = invZ1 := hinvZ1.symm
    have hrN1' : c0BcProgSpec c0BcBwdNorm (setC0Slot (setC0Slot (setC0Slot (setC0Slot rN2.2
        ⟨5, by decide⟩ (rZ1.2 ⟨5, by decide⟩)) ⟨4, by decide⟩ invZ1)
        ⟨0, by decide⟩ (rZ0.2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (rZ0.2 ⟨3, by decide⟩)) = rN1 :=
      hrN1.symm
    have hstep : ∃ ops, c0Phase0CSpec qxM qyM dP u1 u2 sInit =
        (ops, rZ2.2 ⟨4, by decide⟩, rN3.2 ⟨2, by decide⟩, rN3.2 ⟨3, by decide⟩,
          rN2.2 ⟨2, by decide⟩, rN2.2 ⟨3, by decide⟩, rN1.2 ⟨2, by decide⟩, rN1.2 ⟨3, by decide⟩) :=
            by
      rw [hind]
      unfold c0Phase0CSpec
      dsimp only
      rw [hs0Eq, hrDblu', hrZ0', hrZ1', hrZ2', hinvZ3', hrN3', hinvZ2', hrN2', hinvZ1', hrN1']
      exact ⟨_, rfl⟩
    rcases hstep with ⟨ops, hops⟩
    dsimp only
    rw [hops]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNorm := hcoz.2.2.2.2 (wordToFp invZ3) hinvZ3Mul
    (c0SlotsToFp sB3) (c0SlotsToFp sB2) (c0SlotsToFp sB1)
    ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, by
      change wordToFp invZ2 = wordToFp invZ3 * wordToFp h3
      rw [hinvZ2, wordToFp_mul, hN3_4]⟩
    ⟨rfl, rfl, by
      change wordToFp invZ1 = wordToFp invZ3 * wordToFp h3 * wordToFp h2
      rw [hinvZ1, wordToFp_mul, hN2_4, hinvZ2, wordToFp_mul, hN3_4]⟩
  have hQeq : AffPt.pt (toFp (words32Nat qx)).val (toFp (words32Nat qy)).val =
      AffPt.pt (words32Nat qx) (words32Nat qy) := by
    simp only [toFp, Fin.val_mk, Nat.mod_eq_of_lt hqx.2, Nat.mod_eq_of_lt hqy.2]
  rw [hQeq] at hNorm
  have hyNeOfAff : ∀ (k : Nat) (xw yw : L32), MontWord yw →
      AffPt.pt (wordToFp xw).val (wordToFp yw).val =
        affNMul k (.pt (words32Nat qx) (words32Nat qy)) →
      1 ≤ words32Nat yw := by
    intro k xw yw hyw hpt
    have honK : (affNMul k (.pt (words32Nat qx) (words32Nat qy))).onCurve :=
      affNMul_onCurve hOnC k
    rw [← hpt] at honK
    have hfinK := (onCurve_iff_fin (wordToFp xw).isLt (wordToFp yw).isLt).mp honK
    have hxwV : toFp (wordToFp xw).val = wordToFp xw :=
      Fin.ext (Nat.mod_eq_of_lt (wordToFp xw).isLt)
    have hywV : toFp (wordToFp yw).val = wordToFp yw :=
      Fin.ext (Nat.mod_eq_of_lt (wordToFp yw).isLt)
    rw [hxwV, hywV] at hfinK
    have hy0 := (p256_no_3_5_7_torsion hfinK).1
    exact Nat.pos_of_ne_zero fun h0 => hy0 ((wordToFp_eq_zero_iff hyw).mpr h0)
  intro r0c tblXQ tblYQ j
  rcases j with ⟨jv, hjv⟩
  match jv, hjv with
  | 0, _ =>
    have hpt1 : AffPt.pt (wordToFp qxM).val (wordToFp qyM).val =
        affNMul 1 (.pt (words32Nat qx) (words32Nat qy)) := by
      rw [hfpX, hfpY, hQeq]; rfl
    exact ⟨hqxM, hqyM, hyNeOfAff 1 qxM qyM hqyM hpt1, hpt1⟩
  | 1, _ =>
    dsimp only [tblXQ, tblYQ, r0c]
    rw [hr0cFields.2.2.2.2.1, hr0cFields.2.2.2.2.2]
    have hpt3 : AffPt.pt (wordToFp (rN1.2 ⟨2, by decide⟩)).val
        (wordToFp (rN1.2 ⟨3, by decide⟩)).val =
        affNMul 3 (.pt (words32Nat qx) (words32Nat qy)) := by
      change AffPt.pt (c0SlotsToFp rN1.2 2).val (c0SlotsToFp rN1.2 3).val = _
      rw [hN1Fp]; exact hNorm.1
    exact ⟨hN1V ⟨2, by decide⟩, hN1V ⟨3, by decide⟩,
      hyNeOfAff 3 _ _ (hN1V ⟨3, by decide⟩) hpt3, hpt3⟩
  | 2, _ =>
    dsimp only [tblXQ, tblYQ, r0c]
    rw [hr0cFields.2.2.1, hr0cFields.2.2.2.1]
    have hpt5 : AffPt.pt (wordToFp (rN2.2 ⟨2, by decide⟩)).val
        (wordToFp (rN2.2 ⟨3, by decide⟩)).val =
        affNMul 5 (.pt (words32Nat qx) (words32Nat qy)) := by
      change AffPt.pt (c0SlotsToFp rN2.2 2).val (c0SlotsToFp rN2.2 3).val = _
      rw [hN2Fp]; exact hNorm.2.1
    exact ⟨hN2V ⟨2, by decide⟩, hN2V ⟨3, by decide⟩,
      hyNeOfAff 5 _ _ (hN2V ⟨3, by decide⟩) hpt5, hpt5⟩
  | 3, _ =>
    dsimp only [tblXQ, tblYQ, r0c]
    rw [hr0cFields.1, hr0cFields.2.1]
    have hpt7 : AffPt.pt (wordToFp (rN3.2 ⟨2, by decide⟩)).val
        (wordToFp (rN3.2 ⟨3, by decide⟩)).val =
        affNMul 7 (.pt (words32Nat qx) (words32Nat qy)) := by
      change AffPt.pt (c0SlotsToFp rN3.2 2).val (c0SlotsToFp rN3.2 3).val = _
      rw [hN3Fp]; exact hNorm.2.2
    exact ⟨hN3V ⟨2, by decide⟩, hN3V ⟨3, by decide⟩,
      hyNeOfAff 7 _ _ (hN3V ⟨3, by decide⟩) hpt7, hpt7⟩

theorem c0Phase0C_math_spec {qx qy : L32} (hqx : MontWord qx) (hqy : MontWord qy)
    (hon : ecdsaP256OnCurveB (words32Nat qx) (words32Nat qy) = true) :
    let qxM := natToWords32 8 (montMul (words32Nat qx) (words32Nat constR2PWords))
    let qyM := natToWords32 8 (montMul (words32Nat qy) (words32Nat constR2PWords))
    let zFinal := c0Phase0CZFinal qxM qyM
    MontWord zFinal ∧ 1 ≤ words32Nat zFinal ∧
    ∀ (dP u1 u2 : L32) (sInit : C0Slots),
      (words32Nat dP * words32Nat zFinal) % p256 = 2 ^ 600 % p256 →
      let r0c := c0Phase0CSpec qxM qyM dP u1 u2 sInit
      let tblXQ : Fin 4 → L32 := fun j =>
        match j.val with | 0 => qxM | 1 => r0c.2.2.2.2.2.2.1 | 2 => r0c.2.2.2.2.1 | _ => r0c.2.2.1
      let tblYQ : Fin 4 → L32 := fun j =>
        match j.val with
        | 0 => qyM | 1 => r0c.2.2.2.2.2.2.2 | 2 => r0c.2.2.2.2.2.1 | _ => r0c.2.2.2.1
      (∀ j : Fin 4, MontWord (tblXQ j) ∧ MontWord (tblYQ j) ∧ 1 ≤ words32Nat (tblYQ j) ∧
        AffPt.pt (wordToFp (tblXQ j)).val (wordToFp (tblYQ j)).val =
          affNMul (2 * j.val + 1) (.pt (words32Nat qx) (words32Nat qy))) :=
  c0Phase0C_math_spec_aux hqx hqy (montWord_natToWords32 (montMul_lt ..))
    (montWord_natToWords32 (montMul_lt ..))
    (by unfold wordToFp; rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_toMont'])
    (by unfold wordToFp; rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_toMont'])
    hon

/-! ## 4. Unified 4-Core Phase-1 Doubling, Mixed Addition, & Shamir Lockstep Builder -/

/-- Projective Jacobian-word representation of an affine point `P : AffPt`. -/
def JacWordsRepr (x1 y1 z1 : L32) (isInf : Bool) (P : AffPt) : Prop :=
  if isInf then P = .inf
  else MontWord x1 ∧ MontWord y1 ∧ MontWord z1 ∧
    ∃ px py : Nat, px < p256 ∧ py < p256 ∧ P = .pt px py ∧
      P.onCurve ∧ JacReprFin (wordToFp x1) (wordToFp y1) (wordToFp z1) (toFp px) (toFp py)

/-- All intermediate words produced by one 4-core `do_dbl4c_body` step. -/
structure MegaDblBundle where
  zsq : L32
  dFull : L32
  a1 : L32
  a : L32
  a2sq : L32
  d0 : L32
  d1 : L32
  d : L32
  d2 : L32
  d3 : L32
  y0 : L32
  y0h : L32
  x3 : L32
  dxFull : L32
  y3 : L32
  z3 : L32

noncomputable def mkMegaDbl (x1 y1 z1 : L32) : MegaDblBundle :=
  let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let dFull := natToWords32 8 (fpSub (words32Nat x1) (words32Nat zsq))
  let a1 := natToWords32 8 (fpAdd (words32Nat x1) (words32Nat zsq))
  let a := natToWords32 8 ((3 * montMul (words32Nat dFull) (words32Nat a1)) % p256)
  let a2sq := natToWords32 8 (montMul (words32Nat a) (words32Nat a))
  let d0 := natToWords32 8 (fpAdd (words32Nat y1) (words32Nat y1))
  let d1 := natToWords32 8 (montMul (words32Nat d0) (words32Nat d0))
  let d := natToWords32 8 (montMul (words32Nat d1) (words32Nat x1))
  let d2 := natToWords32 8 (fpAdd (words32Nat d) (words32Nat d))
  let d3 := natToWords32 8 (fpAdd (words32Nat d2) (words32Nat d))
  let y0 := natToWords32 8 (montMul (words32Nat d1) (words32Nat d1))
  let y0h := natToWords32 8 ((words32Nat y0 + (words32Nat y0 % 2) * p256) / 2)
  let x3 := natToWords32 8 (fpSub (words32Nat a2sq) (words32Nat d2))
  let dxFull := natToWords32 8 (fpSub (words32Nat d3) (words32Nat a2sq))
  let y3 := natToWords32 8 (fpSub (montMul (words32Nat dxFull) (words32Nat a)) (words32Nat y0h))
  let z3 := natToWords32 8 (montMul (words32Nat z1) (words32Nat d0))
  ⟨zsq, dFull, a1, a, a2sq, d0, d1, d, d2, d3, y0, y0h, x3, dxFull, y3, z3⟩

noncomputable def MegaDblBundle.toC0 (b : MegaDblBundle) : C0DblData :=
  ⟨b.dFull, b.d2, b.dxFull, b.y0h, b.z3⟩

noncomputable def MegaDblBundle.toC1 (z1 : L32) (b : MegaDblBundle) : C1DblData :=
  ⟨z1.drop 3, z1, b.zsq, b.a1, b.a, b.d3, b.a2sq, b.y0, b.x3⟩

theorem mkMegaDbl_valid {x1 y1 z1 : L32} (hz : z1.length = 8) :
    let b := mkMegaDbl x1 y1 z1
    MontWord b.x3 ∧ MontWord b.y3 ∧ MontWord b.z3 ∧
    b.toC0.valid ∧ (b.toC1 z1).valid ∧
    (c0DblBodySpec x1 y1 z1 b.toC0).2 = (b.x3, b.y3, b.z3) ∧
    (c2DblBodySpec x1 y1 z1 b.x3 b.y3).2 = b.z3 := by
  intro b
  have hy0V : MontWord b.y0 := montWord_natToWords32 (montMul_lt ..)
  have hy0hV : MontWord b.y0h := montWord_natToWords32 (halve_lt_p256 hy0V.2)
  refine ⟨montWord_natToWords32 (fpSub_lt ..), montWord_natToWords32 (fpSub_lt ..),
    montWord_natToWords32 (montMul_lt ..),
    ⟨(montWord_natToWords32 (fpSub_lt ..)).1, (montWord_natToWords32 (fpSub_lt ..)).2,
     (montWord_natToWords32 (fpAdd_lt ..)).1, (montWord_natToWords32 (fpAdd_lt ..)).2,
     (montWord_natToWords32 (fpSub_lt ..)).1, (montWord_natToWords32 (fpSub_lt ..)).2,
     hy0hV.1, hy0hV.2,
     (montWord_natToWords32 (montMul_lt ..)).1, (montWord_natToWords32 (montMul_lt ..)).2⟩,
    ⟨by change (z1.drop 3).length = 5; rw [List.length_drop, hz], hz,
     (montWord_natToWords32 (montMul_lt ..)).1, (montWord_natToWords32 (montMul_lt ..)).2,
     natToWords32_length .., natToWords32_length ..,
     (montWord_natToWords32 (fpAdd_lt ..)).1, (montWord_natToWords32 (fpAdd_lt ..)).2,
     (montWord_natToWords32 (montMul_lt ..)).1, (montWord_natToWords32 (montMul_lt ..)).2,
     hy0V.1, hy0V.2,
     (montWord_natToWords32 (fpSub_lt ..)).1, (montWord_natToWords32 (fpSub_lt ..)).2⟩,
    rfl, rfl⟩

theorem mkMegaDbl_repr {x1 y1 z1 : L32} {P : AffPt}
    (hr : JacWordsRepr x1 y1 z1 false P) :
    let b := mkMegaDbl x1 y1 z1
    JacWordsRepr b.x3 b.y3 b.z3 false (affAdd P P) := by
  rcases hr with ⟨hx1, hy1, hz1, px, py, hpx, hpy, rfl, hon, hjac⟩
  have hfinC := (onCurve_iff_fin hpx hpy).mp hon
  have hspec := dbl4cFin_spec hfinC hjac
  rcases hspec with ⟨x3, y3, hx3, hy3, hAdd, hJac3⟩
  let b := mkMegaDbl x1 y1 z1
  have hval := mkMegaDbl_valid (x1 := x1) (y1 := y1) (z1 := z1) hz1.1
  have hzsq : wordToFp b.zsq = wordToFp z1 * wordToFp z1 := wordToFp_mul
  have hdFull : wordToFp b.dFull = wordToFp x1 - wordToFp b.zsq := wordToFp_sub
  have ha1 : wordToFp b.a1 = wordToFp x1 + wordToFp b.zsq := wordToFp_add
  have ha : wordToFp b.a = 3 * (wordToFp b.dFull * wordToFp b.a1) := by
    change wordToFp (natToWords32 8 ((3 * montMul (words32Nat b.dFull) (words32Nat b.a1)) % p256)) =
      _
    rw [wordToFp_mul3, toFp_fromMont_montMul']; rfl
  have ha2sq : wordToFp b.a2sq = wordToFp b.a * wordToFp b.a := wordToFp_mul
  have hd0 : wordToFp b.d0 = wordToFp y1 + wordToFp y1 := wordToFp_add
  have hd1 : wordToFp b.d1 = wordToFp b.d0 * wordToFp b.d0 := wordToFp_mul
  have hd : wordToFp b.d = wordToFp b.d1 * wordToFp x1 := wordToFp_mul
  have hd2 : wordToFp b.d2 = wordToFp b.d + wordToFp b.d := wordToFp_add
  have hd3 : wordToFp b.d3 = wordToFp b.d2 + wordToFp b.d := wordToFp_add
  have hy0 : wordToFp b.y0 = wordToFp b.d1 * wordToFp b.d1 := wordToFp_mul
  have hy0h : wordToFp b.y0h = wordToFp b.y0 * toFp ((p256 + 1) / 2) :=
    wordToFp_halve (montWord_natToWords32 (montMul_lt ..)).2
  have hx3F : wordToFp b.x3 = wordToFp b.a2sq - wordToFp b.d2 := wordToFp_sub
  have hdxFull : wordToFp b.dxFull = wordToFp b.d3 - wordToFp b.a2sq := wordToFp_sub
  have hy3F : wordToFp b.y3 = wordToFp b.dxFull * wordToFp b.a - wordToFp b.y0h := by
    change wordToFp (natToWords32 8 (fpSub (montMul (words32Nat b.dxFull) (words32Nat b.a))
      (words32Nat b.y0h))) = _
    unfold wordToFp
    rw [words32Nat_natToWords32_of_lt (fpSub_lt ..), toFp_fromMont_fpSub', toFp_fromMont_montMul']
  have hz3F : wordToFp b.z3 = wordToFp z1 * wordToFp b.d0 := wordToFp_mul
  have hfpX : wordToFp b.x3 = (dbl4cFin (wordToFp x1) (wordToFp y1) (wordToFp z1)).1 := by
    dsimp only [dbl4cFin]; rw [hx3F, ha2sq, ha, hdFull, ha1, hzsq, hd2, hd, hd1, hd0]
  have hfpY : wordToFp b.y3 = (dbl4cFin (wordToFp x1) (wordToFp y1) (wordToFp z1)).2.1 := by
    dsimp only [dbl4cFin]
    rw [hy3F, hdxFull, hy0h, hy0, ha2sq, ha, hdFull, ha1, hzsq, hd3, hd2, hd, hd1, hd0]
  have hfpZ : wordToFp b.z3 = (dbl4cFin (wordToFp x1) (wordToFp y1) (wordToFp z1)).2.2 := by
    dsimp only [dbl4cFin]; rw [hz3F, hd0]
  have htpX : (toFp px).val = px := Nat.mod_eq_of_lt hpx
  have htpY : (toFp py).val = py := Nat.mod_eq_of_lt hpy
  rw [htpX, htpY] at hAdd
  refine ⟨hval.1, hval.2.1, hval.2.2.1, x3, y3, hx3, hy3, hAdd, affAdd_onCurve hon hon, ?_⟩
  rw [hfpX, hfpY, hfpZ]; exact hJac3

/-- All intermediate words produced by one 4-core `do_madd4c_body` step. -/
structure MaddS1 where
  z1z1 : L32
  u2 : L32
  h : L32
  hh : L32
  z13 : L32
  s2 : L32
  rW : L32

noncomputable def mkMaddS1 (x2 y2 x1 y1 z1 : L32) : MaddS1 :=
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let u2 := natToWords32 8 (montMul (words32Nat x2) (words32Nat z1z1))
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  let hh := natToWords32 8 (montMul (words32Nat h) (words32Nat h))
  let z13 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1z1))
  let s2 := natToWords32 8 (montMul (words32Nat z13) (words32Nat y2))
  let rW := natToWords32 8 (fpSub (words32Nat s2) (words32Nat y1))
  ⟨z1z1, u2, h, hh, z13, s2, rW⟩

structure MaddS2 where
  hhh : L32
  v : L32
  t2 : L32
  x3a : L32
  x3b : L32
  x3 : L32

noncomputable def mkMaddS2 (x1 y1 : L32) (s1 : MaddS1) : MaddS2 :=
  let hhh := natToWords32 8 (montMul (words32Nat s1.h) (words32Nat s1.hh))
  let v := natToWords32 8 (montMul (words32Nat x1) (words32Nat s1.hh))
  let t2 := natToWords32 8 (montMul (words32Nat y1) (words32Nat hhh))
  let x3a := natToWords32 8 (fpSub (montMul (words32Nat s1.rW) (words32Nat s1.rW)) (words32Nat hhh))
  let x3b := natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v))
  let x3 := natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v))
  ⟨hhh, v, t2, x3a, x3b, x3⟩

structure MegaMaddBundle where
  cmd : W32
  x1 : L32
  y1 : L32
  z1 : L32
  x2 : L32
  y2 : L32
  s1 : MaddS1
  s2 : MaddS2
  dv : L32
  y3 : L32
  z3 : L32
  dblB : MegaDblBundle

noncomputable def MegaMaddBundle.outX (b : MegaMaddBundle) : L32 :=
  if words32Nat b.s1.h = 0 then if words32Nat b.s1.rW = 0 then b.dblB.x3 else b.x1 else b.s2.x3

noncomputable def MegaMaddBundle.outY (b : MegaMaddBundle) : L32 :=
  if words32Nat b.s1.h = 0 then if words32Nat b.s1.rW = 0 then b.dblB.y3 else b.y1 else b.y3

noncomputable def MegaMaddBundle.outZ (b : MegaMaddBundle) : L32 :=
  if words32Nat b.s1.h = 0 then if words32Nat b.s1.rW = 0 then b.dblB.z3 else b.z1 else b.z3

noncomputable def MegaMaddBundle.outInf (b : MegaMaddBundle) : Bool :=
  if words32Nat b.s1.h = 0 then if words32Nat b.s1.rW = 0 then false else true else false

noncomputable def mkMegaMaddS3 (entry : W32) (x2 y2 x1 y1 z1 : L32)
    (s1 : MaddS1) (s2 : MaddS2) (dblB : MegaDblBundle) : MegaMaddBundle :=
  let dv := natToWords32 8 (fpSub (words32Nat s2.v) (words32Nat s2.x3))
  let y3 := natToWords32 8 (fpSub (montMul (words32Nat s1.rW) (words32Nat dv)) (words32Nat s2.t2))
  let z3 := natToWords32 8 (montMul (words32Nat s1.h) (words32Nat z1))
  ⟨((entry &&& 0x3f#32) <<< 2) ||| 2#32, x1, y1, z1, x2, y2, s1, s2, dv, y3, z3, dblB⟩

noncomputable def mkMegaMadd (entry : W32) (x2 y2 x1 y1 z1 : L32) : MegaMaddBundle :=
  let s1 := mkMaddS1 x2 y2 x1 y1 z1
  mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 (mkMaddS2 x1 y1 s1) (mkMegaDbl x1 y1 z1)

noncomputable def MegaMaddBundle.toC0 (b : MegaMaddBundle) : C0MaddData :=
  ⟨b.x2, b.s1.rW, b.s2.hhh, b.s2.t2, b.z3, b.dblB.toC0⟩

noncomputable def MegaMaddBundle.toC1 (x1 z1 : L32) (b : MegaMaddBundle) : C1MaddData :=
  let resp : C1MaddResp :=
    if words32Nat b.s1.h = 0 then
      if words32Nat b.s1.rW = 0 then .dbl (b.dblB.toC1 z1)
      else .inf
    else
      .cont (x1.drop 3) b.s1.hh (b.s1.rW.drop 3) b.s1.rW b.s2.hhh (b.s1.rW.drop 3) b.dv b.s2.t2
        b.s2.x3
  ⟨z1.drop 3, z1, b.s1.z1z1, b.s1.h.drop 3, b.s1.h, resp⟩

noncomputable def MegaMaddBundle.toC2 (b : MegaMaddBundle) : C2P1Cmd :=
  if words32Nat b.s1.h = 0 then
    if words32Nat b.s1.rW = 0 then .maddDbl b.cmd b.s1.z1z1 b.dblB.x3 b.dblB.y3
    else .maddInf b.cmd b.s1.z1z1
  else .maddCont b.cmd b.s1.z1z1 b.s1.h b.s1.hh b.s2.x3 b.y3

private theorem MegaMaddBundle.out_tt {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW = 0) :
    b.outX = b.dblB.x3 ∧ b.outY = b.dblB.y3 ∧ b.outZ = b.dblB.z3 ∧ b.outInf = false := by
  simp only [outX, outY, outZ, outInf, hh0, hr0, ↓reduceIte, and_self]

private theorem MegaMaddBundle.out_tf {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW ≠ 0) :
    b.outX = b.x1 ∧ b.outY = b.y1 ∧ b.outZ = b.z1 ∧ b.outInf = true := by
  simp only [outX, outY, outZ, outInf, hh0, hr0, ↓reduceIte, and_self]

private theorem MegaMaddBundle.out_f {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h ≠ 0) :
    b.outX = b.s2.x3 ∧ b.outY = b.y3 ∧ b.outZ = b.z3 ∧ b.outInf = false := by
  simp only [outX, outY, outZ, outInf, hh0, ↓reduceIte, and_self]

private theorem MegaMaddBundle.toC1_valid_tt {x1 z1 : L32} {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW = 0)
    (hz : z1.length = 8) (hz1z1 : b.s1.z1z1.length = 8) (hh : b.s1.h.length = 8)
    (hdbl : (b.dblB.toC1 z1).valid) : (b.toC1 x1 z1).valid := by
  unfold toC1 C1MaddData.valid
  dsimp only
  rw [ite_eq_left hh0, ite_eq_left hr0]
  exact ⟨by rw [List.length_drop, hz], hz, hz1z1, by rw [List.length_drop, hh], hh, hdbl⟩

private theorem MegaMaddBundle.toC1_valid_tf {x1 z1 : L32} {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW ≠ 0)
    (hz : z1.length = 8) (hz1z1 : b.s1.z1z1.length = 8) (hh : b.s1.h.length = 8) :
    (b.toC1 x1 z1).valid := by
  unfold toC1 C1MaddData.valid
  dsimp only
  rw [ite_eq_left hh0, ite_eq_right hr0]
  exact ⟨by rw [List.length_drop, hz], hz, hz1z1, by rw [List.length_drop, hh], hh, trivial⟩

private theorem MegaMaddBundle.toC1_valid_f {x1 z1 : L32} {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h ≠ 0)
    (hx1 : x1.length = 8) (hz : z1.length = 8) (hz1z1 : b.s1.z1z1.length = 8)
    (hh : b.s1.h.length = 8) (hhh : b.s1.hh.length = 8) (hrW : b.s1.rW.length = 8)
    (hhhh : b.s2.hhh.length = 8) (hdv : b.dv.length = 8) (ht2 : b.s2.t2.length = 8)
    (hx3 : MontWord b.s2.x3) : (b.toC1 x1 z1).valid := by
  unfold toC1 C1MaddData.valid
  dsimp only
  rw [ite_eq_right hh0]
  exact ⟨by rw [List.length_drop, hz], hz, hz1z1, by rw [List.length_drop, hh], hh,
    by rw [List.length_drop, hx1], hhh, by rw [List.length_drop, hrW], hrW, hhhh,
    by rw [List.length_drop, hrW], hdv, ht2, hx3.1, hx3.2⟩

private theorem MegaMaddBundle.toC2_valid_tt {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW = 0)
    (hcmd : b.cmd ≠ 0#32 ∧ b.cmd &&& 3#32 = 2#32 ∧ ((b.cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hz1z1 : MontWord b.s1.z1z1) (hx3 : MontWord b.dblB.x3) (hy3 : MontWord b.dblB.y3) :
    b.toC2.valid := by
  unfold toC2
  rw [ite_eq_left hh0, ite_eq_left hr0]
  exact ⟨hcmd.1, hcmd.2.1, hcmd.2.2, hz1z1.1, hz1z1.2, hx3.1, hx3.2, hy3.1, hy3.2⟩

private theorem MegaMaddBundle.toC2_valid_tf {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW ≠ 0)
    (hcmd : b.cmd ≠ 0#32 ∧ b.cmd &&& 3#32 = 2#32 ∧ ((b.cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hz1z1 : MontWord b.s1.z1z1) : b.toC2.valid := by
  unfold toC2
  rw [ite_eq_left hh0, ite_eq_right hr0]
  exact ⟨hcmd.1, hcmd.2.1, hcmd.2.2, hz1z1.1, hz1z1.2⟩

private theorem MegaMaddBundle.toC2_valid_f {b : MegaMaddBundle}
    (hh0 : words32Nat b.s1.h ≠ 0)
    (hcmd : b.cmd ≠ 0#32 ∧ b.cmd &&& 3#32 = 2#32 ∧ ((b.cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hz1z1 : MontWord b.s1.z1z1) (hh : MontWord b.s1.h) (hhh : MontWord b.s1.hh)
    (hx3 : MontWord b.s2.x3) (hy3 : MontWord b.y3) : b.toC2.valid := by
  unfold toC2
  rw [ite_eq_right hh0]
  exact ⟨hcmd.1, hcmd.2.1, hcmd.2.2, hz1z1.1, hz1z1.2, hh.1, hh.2, hhh.1, hhh.2,
    hx3.1, hx3.2, hy3.1, hy3.2⟩

theorem c1_cmd_low_bits (entry : W32) (low : W32) (hlow : low = 2#32 ∨ low = 3#32) :
    let cmd := ((entry &&& 0x3f#32) <<< 2) ||| low
    cmd ≠ 0#32 ∧ (cmd &&& 3#32) = low ∧
    ((cmd.ushiftRight 2) &&& 31#32) = (entry &&& 31#32) ∧
    ((cmd.ushiftRight 7) &&& 1#32) = ((entry.ushiftRight 5) &&& 1#32) := by
  intro cmd
  have h1 : cmd &&& 3#32 = low := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases hlow with rfl | rfl <;>
    · simp only [cmd, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases h2 : i < 2
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
      · have h30 : (3#32 : W32).getLsbD i = false := by
          simp only [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (3#32).toNat < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have h20 : (2#32 : W32).getLsbD i = false := by
          simp only [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (2#32).toNat < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h30, h20]
  have hne : cmd ≠ 0#32 := by
    intro h0; rw [h0] at h1; rcases hlow with rfl | rfl <;> cases h1
  have h2 : (cmd.ushiftRight 2) &&& 31#32 = entry &&& 31#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [show cmd.ushiftRight 2 = cmd >>> 2 from rfl]
    rcases hlow with rfl | rfl <;>
    · simp only [cmd, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft]
      by_cases h5 : i < 5
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
          rfl | rfl | rfl | rfl | rfl <;> simp
      · have h31 : (31#32 : W32).getLsbD i = false := by
          simp only [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (31#32).toNat < 2 ^ 5)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h31, Bool.and_false, Bool.and_false]
  have h3 : (cmd.ushiftRight 7) &&& 1#32 = (entry.ushiftRight 5) &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [show cmd.ushiftRight 7 = cmd >>> 7 from rfl,
      show entry.ushiftRight 5 = entry >>> 5 from rfl]
    rcases hlow with rfl | rfl <;>
    · simp only [cmd, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft]
      by_cases h0 : i = 0
      · subst h0; simp
      · have h10 : (1#32 : W32).getLsbD i = false := by
          simp only [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1#32).toNat < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h10, Bool.and_false, Bool.and_false]
  exact ⟨hne, h1, h2, h3⟩

private theorem c0MaddBodySpec_snd_tt {x1 y1 z1 : L32} {isInf : Bool} {m : C0MaddData}
    (hh0 : words32Nat (natToWords32 8 (fpSub (words32Nat (natToWords32 8
      (montMul (words32Nat m.x2Full) (words32Nat (natToWords32 8 (montMul (words32Nat z1)
        (words32Nat z1)))))))
      (words32Nat x1))) = 0)
    (hr0 : words32Nat m.rW = 0) :
    (c0MaddBodySpec x1 y1 z1 isInf m).2 =
      let d := (c0DblBodySpec x1 y1 z1 m.dblData).2
      (d.1, d.2.1, d.2.2, isInf) := by
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  have hEq : c0MaddBodySpec x1 y1 z1 isInf m =
      (c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
       c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
       c0MulMasterComm h h ++ m.rW.map (.fifoPop 3) ++
       [.fifoPush 0 1#32, .fifoPush 2 1#32] ++ (c0DblBodySpec x1 y1 z1 m.dblData).1,
       (c0DblBodySpec x1 y1 z1 m.dblData).2.1, (c0DblBodySpec x1 y1 z1 m.dblData).2.2.1,
       (c0DblBodySpec x1 y1 z1 m.dblData).2.2.2, isInf) := by
    unfold c0MaddBodySpec
    rw [ite_eq_left hh0, ite_eq_left hr0]
  exact congrArg Prod.snd hEq

private theorem c0MaddBodySpec_snd_tf {x1 y1 z1 : L32} {isInf : Bool} {m : C0MaddData}
    (hh0 : words32Nat (natToWords32 8 (fpSub (words32Nat (natToWords32 8
      (montMul (words32Nat m.x2Full) (words32Nat (natToWords32 8 (montMul (words32Nat z1)
        (words32Nat z1)))))))
      (words32Nat x1))) = 0)
    (hr0 : words32Nat m.rW ≠ 0) :
    (c0MaddBodySpec x1 y1 z1 isInf m).2 = (x1, y1, z1, true) := by
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  have hEq : c0MaddBodySpec x1 y1 z1 isInf m =
      (c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
       c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
       c0MulMasterComm h h ++ m.rW.map (.fifoPop 3) ++
       [.fifoPush 0 2#32, .fifoPush 2 2#32] ++ c0WaitComm,
       x1, y1, z1, true) := by
    unfold c0MaddBodySpec
    rw [ite_eq_left hh0, ite_eq_right hr0]
  exact congrArg Prod.snd hEq

private theorem c0MaddBodySpec_snd_f {x1 y1 z1 : L32} {isInf : Bool} {m : C0MaddData}
    {s1 : MaddS1} {s2 : MaddS2} {dv y3 : L32}
    (hs1z : s1.z1z1 = natToWords32 8 (montMul (words32Nat z1) (words32Nat z1)))
    (hs1u : s1.u2 = natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat s1.z1z1)))
    (hs1h : s1.h = natToWords32 8 (fpSub (words32Nat s1.u2) (words32Nat x1)))
    (hs1hh : s1.hh = natToWords32 8 (montMul (words32Nat s1.h) (words32Nat s1.h)))
    (hs2v : s2.v = natToWords32 8 (montMul (words32Nat x1) (words32Nat s1.hh)))
    (hs2a : s2.x3a = natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat m.rW)) (words32Nat
      m.hhh)))
    (hs2b : s2.x3b = natToWords32 8 (fpSub (words32Nat s2.x3a) (words32Nat s2.v)))
    (hs2x : s2.x3 = natToWords32 8 (fpSub (words32Nat s2.x3b) (words32Nat s2.v)))
    (hdv : dv = natToWords32 8 (fpSub (words32Nat s2.v) (words32Nat s2.x3)))
    (hy3 : y3 = natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat dv)) (words32Nat
      m.t2)))
    (hh0 : words32Nat s1.h ≠ 0) :
    (c0MaddBodySpec x1 y1 z1 isInf m).2 = (s2.x3, y3, m.z3, isInf) := by
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  let hh := natToWords32 8 (montMul (words32Nat h) (words32Nat h))
  let v := natToWords32 8 (montMul (words32Nat x1) (words32Nat hh))
  let x3a := natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat m.rW)) (words32Nat m.hhh))
  let x3b := natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v))
  let x3 := natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v))
  let dv' := natToWords32 8 (fpSub (words32Nat v) (words32Nat x3))
  let y3' := natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat dv')) (words32Nat m.t2))
  have hhEq : s1.h = h := by rw [hs1h, hs1u, hs1z]
  have hHz : words32Nat h ≠ 0 := hhEq ▸ hh0
  have hEq : c0MaddBodySpec x1 y1 z1 isInf m =
      ((c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
        c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
        c0MulMasterComm h h ++ m.rW.map (.fifoPop 3)) ++
       ([.fifoPush 0 0#32, .fifoPush 2 0#32] ++ h.map (.fifoPush 2) ++ hh.map (.fifoPush 2) ++
        c0MulMasterComm x1 hh ++ c0DispSubfifoComm m.rW m.rW m.hhh ++ x3.map (.fifoPush 2) ++
        c0DispSubfifoComm m.rW dv' m.t2 ++ c0DblTailComm x3 y3' m.z3),
       x3, y3', m.z3, isInf) := by
    unfold c0MaddBodySpec
    rw [ite_eq_right hHz]
  have h2 := congrArg Prod.snd hEq
  have hhhEq : s1.hh = hh := by rw [hs1hh, hhEq]
  have hvEq : s2.v = v := by rw [hs2v, hhhEq]
  have hx3aEq : s2.x3a = x3a := hs2a
  have hx3bEq : s2.x3b = x3b := by rw [hs2b, hx3aEq, hvEq]
  have hx3Eq : s2.x3 = x3 := by rw [hs2x, hx3bEq, hvEq]
  have hdvEq : dv = dv' := by rw [hdv, hvEq, hx3Eq]
  have hy3Eq : y3 = y3' := by rw [hy3, hdvEq]
  rw [hx3Eq, hy3Eq]
  exact h2

private theorem mkMaddS1_valid (x2 y2 x1 y1 z1 : L32) :
    let s1 := mkMaddS1 x2 y2 x1 y1 z1
    MontWord s1.z1z1 ∧ MontWord s1.h ∧ MontWord s1.hh ∧ MontWord s1.rW :=
  ⟨montWord_natToWords32 (montMul_lt ..), montWord_natToWords32 (fpSub_lt ..),
   montWord_natToWords32 (montMul_lt ..), montWord_natToWords32 (fpSub_lt ..)⟩

private theorem mkMaddS2_valid (x1 y1 : L32) (s1 : MaddS1) :
    let s2 := mkMaddS2 x1 y1 s1
    MontWord s2.hhh ∧ MontWord s2.t2 ∧ MontWord s2.x3 :=
  ⟨montWord_natToWords32 (montMul_lt ..), montWord_natToWords32 (montMul_lt ..),
   montWord_natToWords32 (fpSub_lt ..)⟩

private theorem mkMaddS1_fp {x2 y2 x1 y1 z1 : L32} {qx2 qy2 : Nat}
    (hfpX2 : wordToFp x2 = toFp qx2) (hfpY2 : wordToFp y2 = toFp qy2) :
    let s1 := mkMaddS1 x2 y2 x1 y1 z1
    wordToFp s1.h = toFp qx2 * (wordToFp z1 * wordToFp z1) - wordToFp x1 ∧
    wordToFp s1.rW = wordToFp z1 * (wordToFp z1 * wordToFp z1) * toFp qy2 - wordToFp y1 ∧
    wordToFp s1.hh = wordToFp s1.h * wordToFp s1.h := by
  intro s1
  have hz1z1F : wordToFp s1.z1z1 = wordToFp z1 * wordToFp z1 := wordToFp_mul
  have hu2F : wordToFp s1.u2 = wordToFp x2 * wordToFp s1.z1z1 := wordToFp_mul
  have hfpH : wordToFp s1.h = toFp qx2 * (wordToFp z1 * wordToFp z1) - wordToFp x1 := by
    have h1 : wordToFp s1.h = wordToFp s1.u2 - wordToFp x1 := wordToFp_sub
    rw [h1, hu2F, hz1z1F, hfpX2]
  have hz13F : wordToFp s1.z13 = wordToFp z1 * wordToFp s1.z1z1 := wordToFp_mul
  have hs2F : wordToFp s1.s2 = wordToFp s1.z13 * wordToFp y2 := wordToFp_mul
  have hfpR : wordToFp s1.rW = wordToFp z1 * (wordToFp z1 * wordToFp z1) * toFp qy2 - wordToFp y1 :=
    by
    have h1 : wordToFp s1.rW = wordToFp s1.s2 - wordToFp y1 := wordToFp_sub
    rw [h1, hs2F, hz13F, hz1z1F, hfpY2]
  exact ⟨hfpH, hfpR, wordToFp_mul⟩

private theorem mkMaddS2_fp (x1 y1 : L32) (s1 : MaddS1) :
    let s2 := mkMaddS2 x1 y1 s1
    wordToFp s2.hhh = wordToFp s1.h * wordToFp s1.hh ∧
    wordToFp s2.v = wordToFp x1 * wordToFp s1.hh ∧
    wordToFp s2.t2 = wordToFp y1 * wordToFp s2.hhh ∧
    wordToFp s2.x3a = wordToFp s1.rW * wordToFp s1.rW - wordToFp s2.hhh ∧
    wordToFp s2.x3b = wordToFp s2.x3a - wordToFp s2.v ∧
    wordToFp s2.x3 = wordToFp s2.x3b - wordToFp s2.v := by
  intro s2
  refine ⟨wordToFp_mul, wordToFp_mul, wordToFp_mul, ?_, wordToFp_sub, wordToFp_sub⟩
  change wordToFp (natToWords32 8 (fpSub (montMul (words32Nat s1.rW) (words32Nat s1.rW))
    (words32Nat s2.hhh))) = _
  unfold wordToFp
  rw [words32Nat_natToWords32_of_lt (fpSub_lt ..), toFp_fromMont_fpSub', toFp_fromMont_montMul']

private theorem madd4cFin_eq_none {X1 Y1 Z1 x2 y2 H r : Fin p256}
    (hH : H = x2 * (Z1 * Z1) - X1) (hH0 : H = 0)
    (hr : r = Z1 * (Z1 * Z1) * y2 - Y1) (hrne : r ≠ 0) :
    madd4cFin X1 Y1 Z1 x2 y2 = none := by
  unfold madd4cFin
  dsimp only
  rw [← hH, ite_eq_left hH0, ← hr, ite_eq_right hrne]

private theorem madd4cFin_eq_some {X1 Y1 Z1 x2 y2 H r HH HHH V T2 X3 dV Y3 Z3 : Fin p256}
    (hH : H = x2 * (Z1 * Z1) - X1) (hHne : H ≠ 0)
    (hr : r = Z1 * (Z1 * Z1) * y2 - Y1)
    (hHH : HH = H * H) (hHHH : HHH = H * HH) (hV : V = X1 * HH) (hT2 : T2 = Y1 * HHH)
    (hX3 : X3 = r * r - HHH - V - V) (hdV : dV = V - X3) (hY3 : Y3 = r * dV - T2)
    (hZ3 : Z3 = H * Z1) :
    madd4cFin X1 Y1 Z1 x2 y2 = some (X3, Y3, Z3) := by
  unfold madd4cFin
  dsimp only
  rw [← hH, ite_eq_right hHne, ← hr, ← hHH, ← hHHH, ← hV, ← hT2, ← hX3, ← hdV, ← hY3, ← hZ3]

private theorem mkMegaMaddS3_valid {entry : W32} {x2 y2 x1 y1 z1 : L32}
    {s1 : MaddS1} {s2 : MaddS2} {dblB : MegaDblBundle}
    (hidx : (entry &&& 31#32).toNat < 20)
    (hx2 : MontWord x2) (hx1 : MontWord x1) (hz1 : MontWord z1)
    (hs1Eq : s1 = mkMaddS1 x2 y2 x1 y1 z1)
    (hs2Eq : s2 = mkMaddS2 x1 y1 s1)
    (hdblEq : dblB = mkMegaDbl x1 y1 z1) :
    let b := mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB
    (C0P1Cmd.madd b.cmd b.toC0).valid ∧
    (b.toC1 x1 z1).valid ∧
    b.toC2.valid ∧
    (c0MaddBodySpec x1 y1 z1 false b.toC0).2 = (b.outX, b.outY, b.outZ, b.outInf) := by
  intro b
  have hbits := c1_cmd_low_bits entry 2#32 (Or.inl rfl)
  have hcmdEq : b.cmd = ((entry &&& 0x3f#32) <<< 2) ||| 2#32 := rfl
  have hcmdOk : b.cmd ≠ 0#32 ∧ b.cmd &&& 3#32 = 2#32 ∧
    ((b.cmd.ushiftRight 2) &&& 31#32).toNat < 20 := by
    rw [hcmdEq]
    exact ⟨hbits.1, hbits.2.1, by rw [hbits.2.2.1]; exact hidx⟩
  have hdblV := mkMegaDbl_valid (x1 := x1) (y1 := y1) (z1 := z1) hz1.1
  dsimp only at hdblV
  rw [← hdblEq] at hdblV
  have hs1V := mkMaddS1_valid x2 y2 x1 y1 z1
  dsimp only at hs1V
  rw [← hs1Eq] at hs1V
  have hs2V := mkMaddS2_valid x1 y1 s1
  dsimp only at hs2V
  rw [← hs2Eq] at hs2V
  have hdvV : MontWord b.dv := montWord_natToWords32 (fpSub_lt ..)
  have hy3V : MontWord b.y3 := montWord_natToWords32 (fpSub_lt ..)
  have hz3V : MontWord b.z3 := montWord_natToWords32 (montMul_lt ..)
  have hc0V : (C0P1Cmd.madd b.cmd b.toC0).valid :=
    ⟨hcmdOk.1, hcmdOk.2.1, hx2.1, hx2.2, hs1V.2.2.2.1, hs1V.2.2.2.2, hs2V.1.1, hs2V.1.2,
      hs2V.2.1.1, hs2V.2.1.2, hz3V.1, hz3V.2, hdblV.2.2.2.1⟩
  have hbH : natToWords32 8 (fpSub (words32Nat (natToWords32 8
      (montMul (words32Nat b.toC0.x2Full) (words32Nat (natToWords32 8 (montMul (words32Nat z1)
        (words32Nat z1)))))))
      (words32Nat x1)) = s1.h := by
    rw [hs1Eq]; rfl
  by_cases hh0 : words32Nat s1.h = 0
  · by_cases hr0 : words32Nat s1.rW = 0
    · have hout := b.out_tt hh0 hr0
      refine ⟨hc0V, b.toC1_valid_tt hh0 hr0 hz1.1 hs1V.1.1 hs1V.2.1.1 hdblV.2.2.2.2.1,
        b.toC2_valid_tt hh0 hr0 hcmdOk hs1V.1 hdblV.1 hdblV.2.1, ?_⟩
      rw [c0MaddBodySpec_snd_tt (m := b.toC0) (hbH ▸ hh0) hr0, hout.1, hout.2.1, hout.2.2.1,
        hout.2.2.2]
      exact congrArg (fun t => (t.1, t.2.1, t.2.2, false)) hdblV.2.2.2.2.2.1
    · have hout := b.out_tf hh0 hr0
      refine ⟨hc0V, b.toC1_valid_tf hh0 hr0 hz1.1 hs1V.1.1 hs1V.2.1.1,
        b.toC2_valid_tf hh0 hr0 hcmdOk hs1V.1, ?_⟩
      rw [c0MaddBodySpec_snd_tf (m := b.toC0) (hbH ▸ hh0) hr0, hout.1, hout.2.1, hout.2.2.1,
        hout.2.2.2]
      rfl
  · have hout := b.out_f hh0
    refine ⟨hc0V,
      b.toC1_valid_f hh0 hx1.1 hz1.1 hs1V.1.1 hs1V.2.1.1 hs1V.2.2.1.1 hs1V.2.2.2.1
        hs2V.1.1 hdvV.1 hs2V.2.1.1 hs2V.2.2,
      b.toC2_valid_f hh0 hcmdOk hs1V.1 hs1V.2.1 hs1V.2.2.1 hs2V.2.2 hy3V, ?_⟩
    rw [hout.1, hout.2.1, hout.2.2.1, hout.2.2.2]
    exact c0MaddBodySpec_snd_f (m := b.toC0) (s1 := s1) (s2 := s2) (dv := b.dv) (y3 := b.y3)
      (by rw [hs1Eq]; rfl) (by rw [hs1Eq]; rfl) (by rw [hs1Eq]; rfl) (by rw [hs1Eq]; rfl)
      (by rw [hs2Eq]; rfl)
      (by change s2.x3a = natToWords32 8 (fpSub (montMul (words32Nat s1.rW) (words32Nat s1.rW))
            (words32Nat s2.hhh)); rw [hs2Eq]; rfl)
      (by rw [hs2Eq]; rfl) (by rw [hs2Eq]; rfl) rfl rfl hh0

theorem mkMegaMadd_valid {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (hidx : (entry &&& 31#32).toNat < 20)
    (hx2 : MontWord x2) (hx1 : MontWord x1) (hz1 : MontWord z1) :
    let b := mkMegaMadd entry x2 y2 x1 y1 z1
    (C0P1Cmd.madd b.cmd b.toC0).valid ∧
    (b.toC1 x1 z1).valid ∧
    b.toC2.valid ∧
    (c0MaddBodySpec x1 y1 z1 false b.toC0).2 = (b.outX, b.outY, b.outZ, b.outInf) := by
  let s1 := mkMaddS1 x2 y2 x1 y1 z1
  let s2 := mkMaddS2 x1 y1 s1
  let dblB := mkMegaDbl x1 y1 z1
  exact mkMegaMaddS3_valid (s1 := s1) (s2 := s2) (dblB := dblB) hidx hx2 hx1 hz1 rfl rfl rfl

private theorem mkMegaMaddS3_repr {entry : W32} {x2 y2 x1 y1 z1 : L32} {P : AffPt}
    {s1 : MaddS1} {s2 : MaddS2} {dblB : MegaDblBundle}
    {qx2 qy2 : Nat} (hqx2 : qx2 < p256) (hqy2 : qy2 < p256)
    (hon2 : (AffPt.pt qx2 qy2).onCurve)
    (hfpX2 : wordToFp x2 = toFp qx2) (hfpY2 : wordToFp y2 = toFp qy2)
    (hr : JacWordsRepr x1 y1 z1 false P)
    (hs1Eq : s1 = mkMaddS1 x2 y2 x1 y1 z1)
    (hs2Eq : s2 = mkMaddS2 x1 y1 s1)
    (hdblEq : dblB = mkMegaDbl x1 y1 z1) :
    let b := mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB
    JacWordsRepr b.outX b.outY b.outZ b.outInf (affAdd P (.pt qx2 qy2)) := by
  intro b
  have hrCopy := hr
  rcases hr with ⟨hx1, hy1, hz1, px, py, hpx, hpy, rfl, hon1, hjac⟩
  have hfin1 := (onCurve_iff_fin hpx hpy).mp hon1
  have hfin2 := (onCurve_iff_fin hqx2 hqy2).mp hon2
  have hspec := madd4cFin_spec hfin1 hfin2 hjac
  have htpX : (toFp px).val = px := Nat.mod_eq_of_lt hpx
  have htpY : (toFp py).val = py := Nat.mod_eq_of_lt hpy
  have htpX2 : (toFp qx2).val = qx2 := Nat.mod_eq_of_lt hqx2
  have htpY2 : (toFp qy2).val = qy2 := Nat.mod_eq_of_lt hqy2
  have hs1V := mkMaddS1_valid x2 y2 x1 y1 z1; dsimp only at hs1V; rw [← hs1Eq] at hs1V
  have hs2V := mkMaddS2_valid x1 y1 s1; dsimp only at hs2V; rw [← hs2Eq] at hs2V
  have hs1F := mkMaddS1_fp (x1 := x1) (y1 := y1) (z1 :=
    z1) hfpX2 hfpY2; dsimp only at hs1F; rw [← hs1Eq] at hs1F
  have hs2F := mkMaddS2_fp x1 y1 s1; dsimp only at hs2F; rw [← hs2Eq] at hs2F
  by_cases hh0 : words32Nat s1.h = 0
  · have hH0 : toFp qx2 * (wordToFp z1 * wordToFp z1) - wordToFp x1 = 0 := by
      rw [← hs1F.1]; exact (wordToFp_eq_zero_iff hs1V.2.1).mpr hh0
    by_cases hr0 : words32Nat s1.rW = 0
    · have hR0 : wordToFp z1 * (wordToFp z1 * wordToFp z1) * toFp qy2 - wordToFp y1 = 0 := by
        rw [← hs1F.2.1]; exact (wordToFp_eq_zero_iff hs1V.2.2.2).mpr hr0
      have hsame : affAdd (.pt px py) (.pt qx2 qy2) = affAdd (.pt px py) (.pt px py) := by
        rcases hjac with ⟨hZ1, hX1, hY1⟩
        have hxEq : toFp px = toFp qx2 := by
          have hZ2 : wordToFp z1 ^ 2 ≠ 0 := by
            rw [show wordToFp z1 ^ 2 = wordToFp z1 * wordToFp z1 by grobner]
            exact fin_mul_ne_zero' hZ1 hZ1
          have h1 : wordToFp z1 ^ 2 * (toFp qx2 - toFp px) = 0 := by rw [hX1] at hH0; grobner
          have h2 := fp_mul_cancel hZ2 (h1.trans (Fin.mul_zero _).symm)
          grobner
        have hyEq : toFp py = toFp qy2 := by
          have hZ3 : wordToFp z1 ^ 3 ≠ 0 := by
            rw [show wordToFp z1 ^ 3 = wordToFp z1 * (wordToFp z1 * wordToFp z1) by grobner]
            exact fin_mul_ne_zero' hZ1 (fin_mul_ne_zero' hZ1 hZ1)
          have h1 : wordToFp z1 ^ 3 * (toFp qy2 - toFp py) = 0 := by rw [hY1] at hR0; grobner
          have h2 := fp_mul_cancel hZ3 (h1.trans (Fin.mul_zero _).symm)
          grobner
        have hpxq : px = qx2 := (toFp_eq_iff_mod hpx hqx2).mp hxEq
        have hpyq : py = qy2 := (toFp_eq_iff_mod hpy hqy2).mp hyEq
        rw [hpxq, hpyq]
      have hout := b.out_tt hh0 hr0
      rw [hout.1, hout.2.1, hout.2.2.1, hout.2.2.2]
      change JacWordsRepr dblB.x3 dblB.y3 dblB.z3 false _
      rw [hdblEq, hsame]
      exact mkMegaDbl_repr hrCopy
    · have hRne : wordToFp s1.rW ≠ 0 := fun h => hr0 ((wordToFp_eq_zero_iff hs1V.2.2.2).mp h)
      have hH0' : wordToFp s1.h = 0 := (wordToFp_eq_zero_iff hs1V.2.1).mpr hh0
      rw [madd4cFin_eq_none hs1F.1 hH0' hs1F.2.1 hRne] at hspec
      dsimp only at hspec
      rw [htpX, htpY, htpX2, htpY2] at hspec
      have hout := b.out_tf hh0 hr0
      rw [hout.1, hout.2.1, hout.2.2.1, hout.2.2.2]
      exact hspec
  · have hHne : wordToFp s1.h ≠ 0 := fun h => hh0 ((wordToFp_eq_zero_iff hs1V.2.1).mp h)
    have hdvF : wordToFp b.dv = wordToFp s2.v - wordToFp s2.x3 := wordToFp_sub
    have hy3F : wordToFp b.y3 = wordToFp s1.rW * wordToFp b.dv - wordToFp s2.t2 := by
      change wordToFp (natToWords32 8 (fpSub (montMul (words32Nat s1.rW) (words32Nat b.dv))
        (words32Nat s2.t2))) = _
      unfold wordToFp
      rw [words32Nat_natToWords32_of_lt (fpSub_lt ..), toFp_fromMont_fpSub', toFp_fromMont_montMul']
    have hz3F : wordToFp b.z3 = wordToFp s1.h * wordToFp z1 := wordToFp_mul
    have hx3F : wordToFp s2.x3 = wordToFp s1.rW * wordToFp s1.rW - wordToFp s2.hhh -
        wordToFp s2.v - wordToFp s2.v := by
      rw [hs2F.2.2.2.2.2, hs2F.2.2.2.2.1, hs2F.2.2.2.1]
    rw [madd4cFin_eq_some hs1F.1 hHne hs1F.2.1 hs1F.2.2 hs2F.1 hs2F.2.1 hs2F.2.2.1
      hx3F hdvF hy3F hz3F] at hspec
    dsimp only at hspec
    rcases hspec with ⟨x3n, y3n, hx3n, hy3n, hAdd, hJac3⟩
    rw [htpX, htpY, htpX2, htpY2] at hAdd
    have hout := b.out_f hh0
    rw [hout.1, hout.2.1, hout.2.2.1, hout.2.2.2]
    exact ⟨hs2V.2.2, montWord_natToWords32 (fpSub_lt ..),
      montWord_natToWords32 (montMul_lt ..), x3n, y3n, hx3n, hy3n, hAdd,
      affAdd_onCurve hon1 hon2, hJac3⟩

private theorem mkMegaMadd_eq_S3 (entry : W32) (x2 y2 x1 y1 z1 : L32)
    {s1 : MaddS1} {s2 : MaddS2} {dblB : MegaDblBundle}
    (hs1 : s1 = mkMaddS1 x2 y2 x1 y1 z1) (hs2 : s2 = mkMaddS2 x1 y1 s1)
    (hdbl : dblB = mkMegaDbl x1 y1 z1) :
    mkMegaMadd entry x2 y2 x1 y1 z1 = mkMegaMaddS3 entry x2 y2 x1 y1 z1 s1 s2 dblB := by
  subst hs1; subst hs2; subst hdbl; rfl

private theorem jacWordsRepr_congr_bundle {a b : MegaMaddBundle} {P : AffPt}
    (h : a = b) (hb : JacWordsRepr b.outX b.outY b.outZ b.outInf P) :
    JacWordsRepr a.outX a.outY a.outZ a.outInf P := h ▸ hb

theorem mkMegaMadd_repr {entry : W32} {x2 y2 x1 y1 z1 : L32} {P : AffPt}
    {qx2 qy2 : Nat} {b : MegaMaddBundle} (hb : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hqx2 : qx2 < p256) (hqy2 : qy2 < p256)
    (hon2 : (AffPt.pt qx2 qy2).onCurve)
    (_hx2 : MontWord x2) (_hy2 : MontWord y2)
    (hfpX2 : wordToFp x2 = toFp qx2) (hfpY2 : wordToFp y2 = toFp qy2)
    (hr : JacWordsRepr x1 y1 z1 false P) :
    JacWordsRepr b.outX b.outY b.outZ b.outInf (affAdd P (.pt qx2 qy2)) :=
  (fun (s1 : MaddS1) (hs1 : s1 = mkMaddS1 x2 y2 x1 y1 z1) =>
    (fun (s2 : MaddS2) (hs2 : s2 = mkMaddS2 x1 y1 s1) =>
      (fun (dblB : MegaDblBundle) (hdbl : dblB = mkMegaDbl x1 y1 z1) =>
        jacWordsRepr_congr_bundle
          (hb.trans (mkMegaMadd_eq_S3 entry x2 y2 x1 y1 z1 hs1 hs2 hdbl))
          (mkMegaMaddS3_repr (entry := entry) (s1 := s1) (s2 := s2) (dblB := dblB)
            hqx2 hqy2 hon2 hfpX2 hfpY2 hr hs1 hs2 hdbl))
      (mkMegaDbl x1 y1 z1) rfl)
    (mkMaddS2 x1 y1 s1) rfl)
  (mkMaddS1 x2 y2 x1 y1 z1) rfl

theorem c0Phase2_verdict_spec {rWs x1 y1 z1 : L32} {isInf : Bool} {R : AffPt}
    (_hrL : rWs.length = 8) (_hr1 : 1 ≤ words32Nat rWs) (hrN : words32Nat rWs < n256)
    (hR : JacWordsRepr x1 y1 z1 isInf R) :
    (c0Phase2Spec rWs x1 z1 isInf).2 =
      if (match R with | .inf => false | .pt rx _ => decide (rx % n256 = words32Nat rWs))
      then 1#32 else 0#32 := by
  unfold c0Phase2Spec
  cases isInf with
  | true =>
    dsimp only [JacWordsRepr] at hR
    rw [hR]; rfl
  | false =>
    rcases hR with ⟨hx1, _, hz1, rx, ry, hrx, hry, rfl, _, ⟨hZne, hXeq, _⟩⟩
    have hzNatNe : words32Nat z1 ≠ 0 := fun h0 => hZne ((wordToFp_eq_zero_iff hz1).mpr h0)
    simp only [Bool.false_eq_true, ↓reduceIte, hzNatNe]
    let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
    let rM := natToWords32 8 (montMul (words32Nat rWs) (words32Nat constR2PWords))
    let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
    have hrZ2V : MontWord rZ2 := montWord_natToWords32 (montMul_lt ..)
    have hrZ2Fp : wordToFp rZ2 = toFp (words32Nat rWs) * wordToFp z1 ^ 2 := by
      have hzsqF : wordToFp zsq = wordToFp z1 * wordToFp z1 := wordToFp_mul
      have hrMF : wordToFp rM = toFp (words32Nat rWs) := by
        unfold wordToFp rM
        rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_toMont']
      have hmul : wordToFp rZ2 = wordToFp rM * wordToFp zsq := wordToFp_mul
      rw [hmul, hrMF, hzsqF]; grobner
    have hcmp := cmpXCoord_iff (r := words32Nat rWs) (rx := rx) (X1 := wordToFp x1)
      (Z1 := wordToFp z1) hrN hrx hZne hXeq
    have hrZ2Iff : rZ2 = x1 ↔ wordToFp x1 = toFp (words32Nat rWs) * wordToFp z1 ^ 2 := by
      rw [← wordToFp_inj hrZ2V hx1, hrZ2Fp, eq_comm]
    by_cases h1 : rZ2 = x1
    · rw [ite_eq_left h1]
      have hmod : rx % n256 = words32Nat rWs := hcmp.mp (Or.inl (hrZ2Iff.mp h1))
      simp [hmod]
    · rw [ite_eq_right h1]
      by_cases hge256 : words32Nat rWs + n256 ≥ 2 ^ 256
      · rw [ite_eq_left hge256]
        have hne : rx % n256 ≠ words32Nat rWs := by
          intro hm
          rcases hcmp.mpr hm with ha | ⟨hlt, _⟩
          · exact h1 (hrZ2Iff.mpr ha)
          · have hp := p256_lt_pow256; omega
        simp [hne]
      · rw [ite_eq_right hge256]
        let rPlusN := natToWords32 8 ((words32Nat rWs + n256) % 2 ^ 256)
        have hrpnVal : words32Nat rPlusN = words32Nat rWs + n256 := by
          dsimp only [rPlusN]
          rw [words32Nat_natToWords32, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        by_cases hltP : words32Nat rPlusN < p256
        · rw [ite_eq_left hltP]
          let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
          let r2Z2 := natToWords32 8 (montMul (words32Nat r2M) (words32Nat zsq))
          have hr2Z2V : MontWord r2Z2 := montWord_natToWords32 (montMul_lt ..)
          have hr2Z2Fp : wordToFp r2Z2 = toFp (words32Nat rWs + n256) * wordToFp z1 ^ 2 := by
            have hzsqF : wordToFp zsq = wordToFp z1 * wordToFp z1 := wordToFp_mul
            have hr2MF : wordToFp r2M = toFp (words32Nat rWs + n256) := by
              unfold wordToFp r2M
              rw [words32Nat_natToWords32_of_lt (montMul_lt ..), toFp_fromMont_toMont', hrpnVal]
            have hmul : wordToFp r2Z2 = wordToFp r2M * wordToFp zsq := wordToFp_mul
            rw [hmul, hr2MF, hzsqF]; grobner
          have hr2Iff : r2Z2 = x1 ↔ wordToFp x1 = toFp (words32Nat rWs + n256) * wordToFp z1 ^ 2 :=
            by
            rw [← wordToFp_inj hr2Z2V hx1, hr2Z2Fp, eq_comm]
          by_cases h2 : r2Z2 = x1
          · rw [ite_eq_left h2]
            have hmod : rx % n256 = words32Nat rWs :=
              hcmp.mp (Or.inr ⟨by omega, hr2Iff.mp h2⟩)
            simp [hmod]
          · rw [ite_eq_right h2]
            have hne : rx % n256 ≠ words32Nat rWs := by
              intro hm
              rcases hcmp.mpr hm with ha | ⟨_, hb⟩
              · exact h1 (hrZ2Iff.mpr ha)
              · exact h2 (hr2Iff.mpr hb)
            simp [hne]
        · rw [ite_eq_right hltP]
          have hne : rx % n256 ≠ words32Nat rWs := by
            intro hm
            rcases hcmp.mpr hm with ha | ⟨hlt, _⟩
            · exact h1 (hrZ2Iff.mpr ha)
            · omega
          simp [hne]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
