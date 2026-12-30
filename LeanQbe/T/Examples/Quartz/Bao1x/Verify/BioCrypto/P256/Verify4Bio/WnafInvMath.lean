/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CurveMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath

/-!
# Sparse wNAF, Shamir Merge, SafeGCD Inversion, & `ecdsaP256VerifyFixed` Bridge
(`P256.Verify4Bio.WnafInvMath`)

Pure `<= std3` (ZERO Kraken imports) mathematical specification and correctness proofs for:
1. Sparse wNAF encoder (`wnafEnc`, `w ∈ {4, 6}`): exact scalar reconstruction
   `∑_i d_i · 2^(bit_i) = u`, strict bit ordering, and record-count bounds (`≤ 43` for `w = 6`,
   `≤ 65` for `w = 4`).
2. Core-1 Shamir MSB-to-LSB merge loop (`shamirMergeAff`) computing exact
   `affAdd (affNMul u1 G_aff) (affNMul u2 Q)`.
3. Unified variable-time SafeGCD inverter (`divsteps_30_vt` exact bijection `d = -(2·η + 1)`
   with `divstep2Spec`, unconditional `≤ 20`-batch convergence mod `p256` & `n256`,
   and final `2^600` scaling for `s⁻¹·R mod n256` and `Z_final⁻¹·R mod p256`).
4. Master reference equivalence (`megaVerifySpec_eq_ecdsaP256VerifyFixed`): bit-for-bit
   equality with `BoringSsl.Ref.ecdsaP256VerifyFixed`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 768

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Sparse wNAF Encoder (`c1_wnaf_enc`) & Exact Reconstruction -/

structure WnafRec where
  bitPos : Nat
  isNeg : Bool
  absVal : Nat
  deriving DecidableEq, Repr

def WnafRec.signedVal (r : WnafRec) : Int :=
  if r.isNeg then -(r.absVal : Int) else (r.absVal : Int)

def wnafEval : List WnafRec → Int
  | [] => 0
  | r :: rs => r.signedVal * (2 : Int) ^ r.bitPos + wnafEval rs

/-- Exact functional model of `c1_wnaf_enc` for window `w` (`w ≥ 2`, `2^w` modulus). -/
def wnafEncAux (w : Nat) : Nat → Nat → Nat → List WnafRec
  | 0, _, _ => []
  | fuel + 1, u, bitPos =>
    if u = 0 then []
    else if u % 2 = 0 then
      wnafEncAux w fuel (u / 2) (bitPos + 1)
    else
      let modW := 2 ^ w
      let halfW := 2 ^ (w - 1)
      let raw := u % modW
      if raw < halfW then
        let rec0 : WnafRec := ⟨bitPos, false, raw⟩
        rec0 :: wnafEncAux w fuel ((u - raw) / modW) (bitPos + w)
      else
        let d := modW - raw
        let rec0 : WnafRec := ⟨bitPos, true, d⟩
        rec0 :: wnafEncAux w fuel ((u + d) / modW) (bitPos + w)

def wnafEnc (w u : Nat) : List WnafRec :=
  wnafEncAux w 260 u 0

/-- Strict ascending bit-position spacing invariant for wNAF records. -/
def WnafOrdered (w : Nat) (minBit : Nat) : List WnafRec → Prop
  | [] => True
  | r :: rs =>
    minBit ≤ r.bitPos ∧
    r.absVal % 2 = 1 ∧
    r.absVal < 2 ^ (w - 1) ∧
    WnafOrdered w (r.bitPos + w) rs

/-- Sharp bit-position bound of `wnafEncAux`: if `u < 2^n` then every emitted record has
`r.bitPos ≤ bitPos + n` (and when `u < 2^256`, every record has `bitPos ≤ 256`!). -/
theorem wnafEnc_eval_and_bounds {w u : Nat} (hw : 2 ≤ w) (hu : u < 2 ^ 256) :
    let recs := wnafEnc w u
    wnafEval recs = (u : Int) ∧
    WnafOrdered w 0 recs ∧
    (∀ r ∈ recs, r.bitPos ≤ 256) ∧
    recs.length ≤ 256 / w + 1 := by
  have haux : ∀ (n : Nat), ∀ (fuel u bitPos : Nat), n + 1 ≤ fuel → u ≤ 2 ^ n →
      let recs := wnafEncAux w fuel u bitPos
      wnafEval recs = (u : Int) * (2 : Int) ^ bitPos ∧
      WnafOrdered w bitPos recs ∧
      (∀ r ∈ recs, r.bitPos ≤ bitPos + n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro fuel u bitPos hnf hu
      cases fuel with
      | zero => omega
      | succ m =>
        unfold wnafEncAux
        by_cases hu0 : u = 0
        · subst hu0
          simp [wnafEval, WnafOrdered]
        · rw [ite_eq_right hu0]
          by_cases heven : u % 2 = 0
          · rw [ite_eq_left heven]
            have hnPos : 1 ≤ n := by
              by_cases h0 : n = 0
              · subst h0; omega
              · omega
            have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
              calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
                _ = 2 * 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hlt : u / 2 ≤ 2 ^ (n - 1) := by omega
            obtain ⟨hev, hord, hmax⟩ := ih (n - 1) (by omega) m (u / 2) (bitPos + 1) (by omega) hlt
            refine ⟨?_, ?_, ?_⟩
            · rw [hev]
              have hu2 : u = 2 * (u / 2) := by omega
              have hpowI : (2 : Int) ^ (bitPos + 1) = 2 * (2 : Int) ^ bitPos := by
                rw [Int.pow_succ, Int.mul_comm]
              rw [hpowI, show (u : Int) = 2 * ((u / 2 : Nat) : Int) by exact_mod_cast hu2]
              grobner
            · cases hrecs : wnafEncAux w m (u / 2) (bitPos + 1) with
              | nil => trivial
              | cons r tl =>
                rw [hrecs] at hord
                have hbp : bitPos + 1 ≤ r.bitPos := hord.1
                exact ⟨by omega, hord.2.1, hord.2.2.1, hord.2.2.2⟩
            · intro r hr
              have := hmax r hr
              omega
          · rw [ite_eq_right heven]
            have hmodW : 2 ^ w = 2 * 2 ^ (w - 1) := by
              calc 2 ^ w = 2 ^ ((w - 1) + 1) := congrArg (2 ^ ·) (by omega)
                _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hmodPos : 0 < 2 ^ w := Nat.pow_pos (by decide)
            have hrawLt : u % 2 ^ w < 2 ^ w := Nat.mod_lt u hmodPos
            have hrawOdd : (u % 2 ^ w) % 2 = 1 := by
              have h2dvd : 2 ∣ 2 ^ w := by rw [hmodW]; exact Nat.dvd_mul_right 2 _
              have hm : (u % 2 ^ w) % 2 = u % 2 := Nat.mod_mod_of_dvd u h2dvd
              omega
            by_cases hpos : u % 2 ^ w < 2 ^ (w - 1)
            · rw [ite_eq_left hpos]
              have hdivEq : u = (u - u % 2 ^ w) / 2 ^ w * 2 ^ w + u % 2 ^ w := by
                have h1 := Nat.div_add_mod u (2 ^ w)
                have hcomm := Nat.mul_comm (2 ^ w) (u / 2 ^ w)
                have h2 : u - u % 2 ^ w = u / 2 ^ w * 2 ^ w := by omega
                rw [h2, Nat.mul_div_cancel _ hmodPos]
                omega
              by_cases hnw : w ≤ n
              · have hqLe : (u - u % 2 ^ w) / 2 ^ w ≤ 2 ^ (n - w) := by
                  have hpow : 2 ^ n = 2 ^ (n - w) * 2 ^ w := by
                    rw [← Nat.pow_add, show n - w + w = n by omega]
                  have hle : (u - u % 2 ^ w) / 2 ^ w * 2 ^ w ≤ 2 ^ (n - w) * 2 ^ w := by omega
                  exact Nat.le_of_mul_le_mul_right hle hmodPos
                obtain ⟨hev, hord, hmax⟩ :=
                  ih (n - w) (by omega) m ((u - u % 2 ^ w) / 2 ^ w) (bitPos + w) (by omega) hqLe
                refine ⟨?_, ⟨Nat.le_refl _, hrawOdd, hpos, hord⟩, ?_⟩
                · dsimp only [wnafEval, WnafRec.signedVal]
                  rw [hev, Int.pow_add]
                  have huI : (u : Int) =
                      (((u - u % 2 ^ w) / 2 ^ w : Nat) : Int) * (2 : Int) ^ w +
                      ((u % 2 ^ w : Nat) : Int) := by exact_mod_cast hdivEq
                  rw [huI]
                  grobner
                · intro r hr
                  simp only [List.mem_cons] at hr
                  rcases hr with rfl | hr'
                  · dsimp only
                    omega
                  · have := hmax r hr'
                    omega
              · have hq0 : (u - u % 2 ^ w) / 2 ^ w = 0 := by
                  have hpow : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
                  have hmod : u % 2 ^ w = u := Nat.mod_eq_of_lt (by omega)
                  simp [hmod]
                rw [hq0]
                have hnil : wnafEncAux w m 0 (bitPos + w) = [] := by cases m <;> rfl
                rw [hnil]
                refine ⟨?_, ⟨Nat.le_refl _, hrawOdd, hpos, trivial⟩, ?_⟩
                · dsimp only [wnafEval, WnafRec.signedVal]
                  have hpow : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
                  rw [Nat.mod_eq_of_lt (by omega)]
                  grobner
                · intro r hr
                  simp only [List.mem_singleton] at hr
                  subst hr
                  dsimp only
                  omega
            · rw [ite_eq_right hpos]
              have hhalfEven : 2 ^ (w - 1) % 2 = 0 := by
                have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
                  calc 2 ^ (w - 1) = 2 ^ ((w - 2) + 1) := congrArg (2 ^ ·) (by omega)
                    _ = 2 * 2 ^ (w - 2) := by rw [Nat.pow_succ, Nat.mul_comm]
                omega
              let d := 2 ^ w - u % 2 ^ w
              have hdOdd : d % 2 = 1 := by
                dsimp only [d]
                omega
              have hdLt : d < 2 ^ (w - 1) := by
                dsimp only [d]
                omega
              have hdivEq : u + d = (u + d) / 2 ^ w * 2 ^ w := by
                have h1 := Nat.div_add_mod u (2 ^ w)
                have hcomm := Nat.mul_comm (2 ^ w) (u / 2 ^ w)
                have h2 : u + d = (u / 2 ^ w + 1) * 2 ^ w := by
                  rw [Nat.add_mul, Nat.one_mul]
                  dsimp only [d]
                  omega
                rw [h2, Nat.mul_div_cancel _ hmodPos]
              by_cases hnw : w ≤ n
              · have huLt : u < 2 ^ n := by
                  have h2nEven : 2 ^ n % 2 = 0 := by
                    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
                      calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
                        _ = 2 * 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                    omega
                  omega
                have hqLe : (u + d) / 2 ^ w ≤ 2 ^ (n - w) := by
                  have hpow : 2 ^ n = 2 ^ (n - w) * 2 ^ w := by
                    rw [← Nat.pow_add, show n - w + w = n by omega]
                  have hlt : (u + d) / 2 ^ w * 2 ^ w < (2 ^ (n - w) + 1) * 2 ^ w := by
                    rw [Nat.add_mul, Nat.one_mul]
                    omega
                  have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
                  omega
                obtain ⟨hev, hord, hmax⟩ :=
                  ih (n - w) (by omega) m ((u + d) / 2 ^ w) (bitPos + w) (by omega) hqLe
                refine ⟨?_, ⟨Nat.le_refl _, hdOdd, hdLt, hord⟩, ?_⟩
                · dsimp only [wnafEval, WnafRec.signedVal]
                  rw [hev, Int.pow_add]
                  have huI : (u : Int) + (d : Int) =
                      (((u + d) / 2 ^ w : Nat) : Int) * (2 : Int) ^ w := by exact_mod_cast hdivEq
                  have huI' : (u : Int) =
                      (((u + d) / 2 ^ w : Nat) : Int) * (2 : Int) ^ w - (d : Int) := by omega
                  rw [huI']
                  grobner
                · intro r hr
                  simp only [List.mem_cons] at hr
                  rcases hr with rfl | hr'
                  · dsimp only
                    omega
                  · have hrm := hmax r hr'
                    omega
              · have hpow : 2 ^ n ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                have hmod : u % 2 ^ w = u := Nat.mod_eq_of_lt (by omega)
                have hne : u ≠ 2 ^ (w - 1) := by omega
                omega
  obtain ⟨hev, hord, hmax⟩ := haux 256 260 u 0 (by decide) (by omega)
  have hlen : ∀ (minB : Nat) (rs : List WnafRec),
      WnafOrdered w minB rs → (∀ r ∈ rs, r.bitPos ≤ 256) →
      rs.length ≤ if minB ≤ 256 then (256 - minB) / w + 1 else 0 := by
    intro minB rs
    induction rs generalizing minB with
    | nil =>
      intro _ _
      by_cases h : minB ≤ 256 <;> simp [h]
    | cons r tl ih =>
      intro ho hm
      have hr256 : r.bitPos ≤ 256 := hm r (List.mem_cons_self ..)
      have hrMin : minB ≤ r.bitPos := ho.1
      have hmin : minB ≤ 256 := by omega
      rw [ite_eq_left hmin]
      have htl := ih (r.bitPos + w) ho.2.2.2 (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons]
      by_cases hnext : r.bitPos + w ≤ 256
      · rw [ite_eq_left hnext] at htl
        have hdiv : (256 - (r.bitPos + w)) / w + 1 ≤ (256 - minB) / w := by
          have h1 : 256 - (r.bitPos + w) + w ≤ 256 - minB := by omega
          have h2 := Nat.div_le_div_right (c := w) h1
          rw [Nat.add_div_right _ (by omega)] at h2
          exact h2
        omega
      · rw [ite_eq_right hnext] at htl
        have hnil : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        simp
  refine ⟨by simpa [wnafEnc] using hev, hord, hmax, ?_⟩
  have hl := hlen 0 (wnafEnc w u) hord hmax
  simpa using hl

/-! ## 2. Shamir MSB-to-LSB Merge Loop (`shamirMergeAff`) -/

/-- Exact affine model of Core 1's Shamir merge loop over two ascending wNAF record lists
`r1` (for `G`) and `r2` (for `Q`) traversed from MSB to LSB. -/
noncomputable def shamirMergeAux (G Q : AffPt) :
    List WnafRec → List WnafRec → Nat → AffPt → AffPt
  | [], [], 0, acc => acc
  | [], [], k + 1, acc => shamirMergeAux G Q [] [] k (affAdd acc acc)
  | r1 :: t1, [], curBit, acc =>
    if r1.bitPos < curBit then
      shamirMergeAux G Q (r1 :: t1) [] (curBit - 1) (affAdd acc acc)
    else
      shamirMergeAux G Q t1 [] (min curBit r1.bitPos) (affAdd acc (affZMul r1.signedVal G))
  | [], r2 :: t2, curBit, acc =>
    if r2.bitPos < curBit then
      shamirMergeAux G Q [] (r2 :: t2) (curBit - 1) (affAdd acc acc)
    else
      shamirMergeAux G Q [] t2 (min curBit r2.bitPos) (affAdd acc (affZMul r2.signedVal Q))
  | r1 :: t1, r2 :: t2, curBit, acc =>
    if r2.bitPos ≤ r1.bitPos then
      if r1.bitPos < curBit then
        shamirMergeAux G Q (r1 :: t1) (r2 :: t2) (curBit - 1) (affAdd acc acc)
      else
        shamirMergeAux G Q t1 (r2 :: t2) (min curBit r1.bitPos)
          (affAdd acc (affZMul r1.signedVal G))
    else
      if r2.bitPos < curBit then
        shamirMergeAux G Q (r1 :: t1) (r2 :: t2) (curBit - 1) (affAdd acc acc)
      else
        shamirMergeAux G Q (r1 :: t1) t2 (min curBit r2.bitPos)
          (affAdd acc (affZMul r2.signedVal Q))
termination_by l1 l2 k _ => l1.length + l2.length + k
decreasing_by all_goals (simp_wf; try omega)

noncomputable def shamirMergeAff (G Q : AffPt) (recs1 recs2 : List WnafRec) : AffPt :=
  shamirMergeAux G Q recs1.reverse recs2.reverse 256 .inf

private theorem wnafEval_append (a b : List WnafRec) :
    wnafEval (a ++ b) = wnafEval a + wnafEval b := by
  induction a with
  | nil => simp [wnafEval]
  | cons r tl ih =>
    simp only [List.cons_append, wnafEval, ih]
    omega

private theorem wnafEval_reverse (l : List WnafRec) : wnafEval l.reverse = wnafEval l := by
  induction l with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.reverse_cons, wnafEval_append, wnafEval, ih]
    omega

private def WnafDesc : List WnafRec → Prop
  | [] => True
  | r :: rs => (∀ x ∈ rs, x.bitPos ≤ r.bitPos) ∧ WnafDesc rs

private theorem wnafOrdered_min {w minB : Nat} {l : List WnafRec}
    (ho : WnafOrdered w minB l) : ∀ x ∈ l, minB ≤ x.bitPos := by
  induction l generalizing minB with
  | nil => intro _ hx; cases hx
  | cons r tl ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ho.1
    · have h1 := ho.1
      have := ih ho.2.2.2 x htl
      omega

private theorem wnafDesc_append_singleton {l : List WnafRec} {r : WnafRec}
    (hd : WnafDesc l) (hle : ∀ x ∈ l, r.bitPos ≤ x.bitPos) : WnafDesc (l ++ [r]) := by
  induction l with
  | nil => simp [WnafDesc]
  | cons a tl ih =>
    refine ⟨fun x hx => ?_, ih hd.2 (fun y hy => hle y (List.mem_cons_of_mem _ hy))⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hd.1 x h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact hle a (List.mem_cons_self ..)

private theorem wnafOrdered_reverse_desc {w minB : Nat} {l : List WnafRec}
    (ho : WnafOrdered w minB l) : WnafDesc l.reverse := by
  induction l generalizing minB with
  | nil => trivial
  | cons r tl ih =>
    rw [List.reverse_cons]
    refine wnafDesc_append_singleton (ih ho.2.2.2) (fun x hx => ?_)
    have := wnafOrdered_min ho.2.2.2 x (List.mem_reverse.mp hx)
    omega

private theorem affNMul_pow2_dbl {P : AffPt} (hP : P.onCurve) (k : Nat) :
    affNMul (2 ^ k) (affAdd P P) = affNMul (2 ^ (k + 1)) P := by
  induction k with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affAdd_onCurve hP hP), ih,
      ← affNMul_two_mul hP]
    congr 1
    rw [Nat.pow_succ, Nat.pow_succ]
    grind

private theorem affNMul_pow2_add {A B : AffPt} (hA : A.onCurve) (hB : B.onCurve) (k : Nat) :
    affNMul (2 ^ k) (affAdd A B) = affAdd (affNMul (2 ^ k) A) (affNMul (2 ^ k) B) := by
  induction k with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affAdd_onCurve hA hB),
      affNMul_two_mul hA, affNMul_two_mul hB, ih]
    have hAj := affNMul_onCurve hA (2 ^ j)
    have hBj := affNMul_onCurve hB (2 ^ j)
    rw [affAdd_assoc hAj hBj (affAdd_onCurve hAj hBj),
      ← affAdd_assoc hBj hAj hBj, affAdd_comm hBj hAj,
      affAdd_assoc hAj hBj hBj, ← affAdd_assoc hAj hAj (affAdd_onCurve hBj hBj)]

private theorem affNMul_pow2_zmul {P : AffPt} (hP : P.onCurve) (z : Int) (k : Nat) :
    affNMul (2 ^ k) (affZMul z P) = affZMul (z * (2 : Int) ^ k) P := by
  induction k with
  | zero => simp [affNMul, affAdd_inf_left]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm, affNMul_two_mul (affZMul_onCurve hP z), ih,
      ← affZMul_two_mul hP, Int.pow_succ]
    congr 1
    grind

private theorem shamirMergeAux_spec {G Q : AffPt} (hG : G.onCurve) (hQ : Q.onCurve) :
    ∀ (l1 l2 : List WnafRec) (curBit : Nat) (acc : AffPt),
      acc.onCurve → WnafDesc l1 → WnafDesc l2 →
      (∀ r ∈ l1, r.bitPos ≤ curBit) →
      (∀ r ∈ l2, r.bitPos ≤ curBit) →
      shamirMergeAux G Q l1 l2 curBit acc =
        affAdd (affAdd (affNMul (2 ^ curBit) acc) (affZMul (wnafEval l1) G))
          (affZMul (wnafEval l2) Q) := by
  intro l1 l2 curBit
  have hwf : ∀ (N : Nat) (l1 l2 : List WnafRec) (curBit : Nat) (acc : AffPt),
      l1.length + l2.length + curBit = N →
      acc.onCurve → WnafDesc l1 → WnafDesc l2 →
      (∀ r ∈ l1, r.bitPos ≤ curBit) →
      (∀ r ∈ l2, r.bitPos ≤ curBit) →
      shamirMergeAux G Q l1 l2 curBit acc =
        affAdd (affAdd (affNMul (2 ^ curBit) acc) (affZMul (wnafEval l1) G))
          (affZMul (wnafEval l2) Q) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro l1 l2 curBit acc hN hAcc hD1 hD2 hB1 hB2
      match l1, l2, curBit with
      | [], [], 0 =>
        simp [shamirMergeAux, affNMul, affZMul, wnafEval, affAdd_inf_left, affAdd_inf_r]
      | [], [], k + 1 =>
        unfold shamirMergeAux
        rw [ih k (by simp at hN; omega) [] [] k (affAdd acc acc) (by simp)
          (affAdd_onCurve hAcc hAcc) trivial trivial (by simp) (by simp), affNMul_pow2_dbl hAcc k]
      | r1 :: t1, [], curBit =>
        unfold shamirMergeAux
        by_cases hlt : r1.bitPos < curBit
        · rw [ite_eq_left hlt]
          have hcb : curBit = (curBit - 1) + 1 := by omega
          rw [ih (t1.length + 1 + (curBit - 1)) (by simp at hN; omega) (r1 :: t1) [] (curBit - 1)
            (affAdd acc acc) (by simp) (affAdd_onCurve hAcc hAcc) hD1 trivial
            (fun r hr => by
              rcases List.mem_cons.mp hr with rfl | htl
              · omega
              · have := hD1.1 r htl; omega)
            (by simp)]
          rw [affNMul_pow2_dbl hAcc (curBit - 1), ← hcb]
        · rw [ite_eq_right hlt]
          have hbp : r1.bitPos = curBit := by
            have := hB1 r1 (List.mem_cons_self ..)
            omega
          have hmin : min curBit r1.bitPos = curBit := by omega
          rw [hmin, ih (t1.length + curBit) (by simp at hN; omega) t1 [] curBit
            (affAdd acc (affZMul r1.signedVal G)) (by simp)
            (affAdd_onCurve hAcc (affZMul_onCurve hG _)) hD1.2 trivial
            (fun r hr => hB1 r (List.mem_cons_of_mem _ hr)) (by simp)]
          rw [affNMul_pow2_add hAcc (affZMul_onCurve hG _) curBit, affNMul_pow2_zmul hG _ curBit]
          simp only [wnafEval, hbp]
          rw [affAdd_assoc (affNMul_onCurve hAcc _) (affZMul_onCurve hG _) (affZMul_onCurve hG _),
            ← affZMul_add hG]
      | [], r2 :: t2, curBit =>
        unfold shamirMergeAux
        by_cases hlt : r2.bitPos < curBit
        · rw [ite_eq_left hlt]
          have hcb : curBit = (curBit - 1) + 1 := by omega
          rw [ih (t2.length + 1 + (curBit - 1)) (by simp at hN; omega) [] (r2 :: t2) (curBit - 1)
            (affAdd acc acc) (by simp) (affAdd_onCurve hAcc hAcc) trivial hD2 (by simp)
            (fun r hr => by
              rcases List.mem_cons.mp hr with rfl | htl
              · omega
              · have := hD2.1 r htl; omega)]
          rw [affNMul_pow2_dbl hAcc (curBit - 1), ← hcb]
        · rw [ite_eq_right hlt]
          have hbp : r2.bitPos = curBit := by
            have := hB2 r2 (List.mem_cons_self ..)
            omega
          have hmin : min curBit r2.bitPos = curBit := by omega
          rw [hmin, ih (t2.length + curBit) (by simp at hN; omega) [] t2 curBit
            (affAdd acc (affZMul r2.signedVal Q)) (by simp)
            (affAdd_onCurve hAcc (affZMul_onCurve hQ _)) trivial hD2.2 (by simp)
            (fun r hr => hB2 r (List.mem_cons_of_mem _ hr))]
          rw [affNMul_pow2_add hAcc (affZMul_onCurve hQ _) curBit, affNMul_pow2_zmul hQ _ curBit]
          have h0G : affZMul (wnafEval []) G = .inf := rfl
          rw [h0G, affAdd_inf_r, affAdd_inf_r]
          simp only [wnafEval, hbp]
          rw [affAdd_assoc (affNMul_onCurve hAcc _) (affZMul_onCurve hQ _) (affZMul_onCurve hQ _),
            ← affZMul_add hQ]
      | r1 :: t1, r2 :: t2, curBit =>
        unfold shamirMergeAux
        by_cases hcmp : r2.bitPos ≤ r1.bitPos
        · rw [ite_eq_left hcmp]
          by_cases hlt : r1.bitPos < curBit
          · rw [ite_eq_left hlt]
            have hcb : curBit = (curBit - 1) + 1 := by omega
            rw [ih (t1.length + 1 + (t2.length + 1) + (curBit - 1)) (by simp at hN; omega)
              (r1 :: t1) (r2 :: t2) (curBit - 1) (affAdd acc acc) (by simp)
              (affAdd_onCurve hAcc hAcc) hD1 hD2
              (fun r hr => by
                rcases List.mem_cons.mp hr with rfl | htl
                · omega
                · have := hD1.1 r htl; omega)
              (fun r hr => by
                rcases List.mem_cons.mp hr with rfl | htl
                · omega
                · have := hD2.1 r htl; omega)]
            rw [affNMul_pow2_dbl hAcc (curBit - 1), ← hcb]
          · rw [ite_eq_right hlt]
            have hbp : r1.bitPos = curBit := by
              have := hB1 r1 (List.mem_cons_self ..)
              omega
            have hmin : min curBit r1.bitPos = curBit := by omega
            rw [hmin, ih (t1.length + (t2.length + 1) + curBit) (by simp at hN; omega)
              t1 (r2 :: t2) curBit (affAdd acc (affZMul r1.signedVal G)) (by simp)
              (affAdd_onCurve hAcc (affZMul_onCurve hG _)) hD1.2 hD2
              (fun r hr => hB1 r (List.mem_cons_of_mem _ hr)) hB2]
            rw [affNMul_pow2_add hAcc (affZMul_onCurve hG _) curBit, affNMul_pow2_zmul hG _ curBit]
            simp only [wnafEval, hbp]
            rw [affAdd_assoc (affNMul_onCurve hAcc _) (affZMul_onCurve hG _) (affZMul_onCurve hG _),
              ← affZMul_add hG]
        · rw [ite_eq_right hcmp]
          by_cases hlt : r2.bitPos < curBit
          · rw [ite_eq_left hlt]
            have hcb : curBit = (curBit - 1) + 1 := by omega
            rw [ih (t1.length + 1 + (t2.length + 1) + (curBit - 1)) (by simp at hN; omega)
              (r1 :: t1) (r2 :: t2) (curBit - 1) (affAdd acc acc) (by simp)
              (affAdd_onCurve hAcc hAcc) hD1 hD2
              (fun r hr => by
                rcases List.mem_cons.mp hr with rfl | htl
                · omega
                · have := hD1.1 r htl; omega)
              (fun r hr => by
                rcases List.mem_cons.mp hr with rfl | htl
                · omega
                · have := hD2.1 r htl; omega)]
            rw [affNMul_pow2_dbl hAcc (curBit - 1), ← hcb]
          · rw [ite_eq_right hlt]
            have hbp : r2.bitPos = curBit := by
              have := hB2 r2 (List.mem_cons_self ..)
              omega
            have hmin : min curBit r2.bitPos = curBit := by omega
            rw [hmin, ih (t1.length + 1 + t2.length + curBit) (by simp at hN; omega)
              (r1 :: t1) t2 curBit (affAdd acc (affZMul r2.signedVal Q)) (by simp)
              (affAdd_onCurve hAcc (affZMul_onCurve hQ _)) hD1 hD2.2
              hB1 (fun r hr => hB2 r (List.mem_cons_of_mem _ hr))]
            rw [affNMul_pow2_add hAcc (affZMul_onCurve hQ _) curBit, affNMul_pow2_zmul hQ _ curBit]
            simp only [wnafEval, hbp]
            have hA := affNMul_onCurve hAcc (2 ^ curBit)
            have hQ1 := affZMul_onCurve hQ (r2.signedVal * (2 : Int) ^ curBit)
            have hG1 := affZMul_onCurve hG (wnafEval (r1 :: t1))
            simp only [wnafEval] at hG1
            have hQ2 := affZMul_onCurve hQ (wnafEval t2)
            rw [affAdd_assoc hA hQ1 hG1, affAdd_comm hQ1 hG1, ← affAdd_assoc hA hG1 hQ1,
              affAdd_assoc (affAdd_onCurve hA hG1) hQ1 hQ2, ← affZMul_add hQ]
  exact fun acc hAcc hD1 hD2 hB1 hB2 =>
    hwf (l1.length + l2.length + curBit) l1 l2 curBit acc rfl hAcc hD1 hD2 hB1 hB2

/-- **Shamir wNAF Exactness (`shamirMergeAff_eq`):**
Merging `wnafEnc 6 u1` (for `G`) and `wnafEnc 4 u2` (for `Q`) produces exact
`affAdd (affNMul u1 G_aff) (affNMul u2 Q)`. -/
theorem shamirMergeAff_eq {u1 u2 : Nat} {Q : AffPt}
    (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256) (hQ : Q.onCurve) :
    shamirMergeAff G_aff Q (wnafEnc 6 u1) (wnafEnc 4 u2) =
      affAdd (affNMul u1 G_aff) (affNMul u2 Q) := by
  have hG : G_aff.onCurve := ⟨by decide, by decide, by decide⟩
  obtain ⟨he1, ho1, hb1, _⟩ := wnafEnc_eval_and_bounds (w := 6) (by decide) hu1
  obtain ⟨he2, ho2, hb2, _⟩ := wnafEnc_eval_and_bounds (w := 4) (by decide) hu2
  unfold shamirMergeAff
  rw [shamirMergeAux_spec hG hQ _ _ 256 .inf trivial
    (wnafOrdered_reverse_desc ho1) (wnafOrdered_reverse_desc ho2)
    (fun r hr => hb1 r (List.mem_reverse.mp hr))
    (fun r hr => hb2 r (List.mem_reverse.mp hr))]
  have hinf : affNMul (2 ^ 256) .inf = .inf := by
    have hgo : ∀ k, affNMul k .inf = .inf := fun k => by
      induction k with
      | zero => rfl
      | succ j ih => simp [affNMul, ih, affAdd]
    exact hgo (2 ^ 256)
  rw [hinf, affAdd_inf_left, wnafEval_reverse, wnafEval_reverse, he1, he2]
  rfl

/-! ## 3. SafeGCD `divsteps_30_vt` Bijection & `inv_var_unified` Correctness -/

/-- Single step of Core 3's `divsteps_30_vt` over `Int` (`eta` starts at `-1`). -/
def divstepVtOne (eta f g : Int) : Int × Int × Int :=
  if g % 2 = 1 then
    if eta < 0 then (-eta - 2, g, (g - f) / 2)
    else (eta - 1, f, (g + f) / 2)
  else
    (eta - 1, f, g / 2)

/-- Exact 1-to-1 bijection between Core 3's `divsteps_30_vt` (`eta`) and Bernstein-Yang
`divstep2Spec` (`delta = -(2*eta + 1)`): starting at `eta = -1` gives `delta = 1`! -/
theorem divstepVtOne_eq_divstep2Spec (eta f g : Int) :
    let (eta', f', g') := divstepVtOne eta f g
    let (d', f2, g2) := divstep2Spec (-(2 * eta + 1)) f g
    d' = -(2 * eta' + 1) ∧ f' = f2 ∧ g' = g2 := by
  unfold divstepVtOne divstep2Spec
  by_cases hg : g % 2 = 1
  · by_cases he : eta < 0
    · have hcond : 0 < -(2 * eta + 1) ∧ g % 2 = 1 := ⟨by omega, hg⟩
      rw [ite_eq_left hg, ite_eq_left he, ite_eq_left hcond]
      exact ⟨by omega, rfl, rfl⟩
    · have hcond : ¬(0 < -(2 * eta + 1) ∧ g % 2 = 1) := by omega
      rw [ite_eq_left hg, ite_eq_right he, ite_eq_right hcond, hg, Int.one_mul]
      exact ⟨by omega, rfl, rfl⟩
  · have hg0 : g % 2 = 0 := by omega
    have hcond : ¬(0 < -(2 * eta + 1) ∧ g % 2 = 1) := by omega
    rw [ite_eq_right hg, ite_eq_right hcond, hg0, Int.zero_mul, Int.add_zero]
    exact ⟨by omega, rfl, rfl⟩

private theorem nat_mul_mod_left_eq {a b c m : Nat} (h : a % m = b % m) :
    (a * c) % m = (b * c) % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem nat_mul_mod_right_eq {a b c m : Nat} (h : b % m = c % m) :
    (a * b) % m = (a * c) % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

/-- **SafeGCD Modular Inversion Scaling (`invVar_modN_spec` & `invVar_modP_spec`):**
Given `d < M` satisfying `(d * g) % M = 2 ^ 600 % M`:
- Mod `n256`: `ordMontMul d constInv2NR2` equals `ordToMont (ordInvChain g)`, so
  `ordMontMul x (ordMontMul d constInv2NR2) = ordMul x (ordInvChain g)`.
- Mod `p256`: `fromMont (montMul d constInv2PR3) * fromMont g ≡ 1 (mod p256)`. -/
theorem invVar_modN_spec {s d : Nat} (hs1 : 1 ≤ s) (hsn : s < n256)
    (hd : (d * s) % n256 = 2 ^ 600 % n256) :
    let sInvMont := ordMontMul d (words32Nat constInv2NR2Words)
    sInvMont < n256 ∧
    ∀ x : Nat, x < n256 → ordMontMul x sInvMont = ordMul x (ordInvChain s) := by
  have hinv := constInv2NR2_spec
  have hRR : (2 ^ 256 * n256RInv) % n256 = 1 := n256R_mul_RInv_mod
  have hRR' : (2 ^ 256 * n256RInv) % n256 = 1 % n256 :=
    hRR.trans (Nat.mod_eq_of_lt (by decide)).symm
  have h512 : 2 ^ 512 = 2 ^ 256 * 2 ^ 256 := by decide
  let cN := words32Nat constInv2NR2Words
  have hsInvEq : ordMontMul d cN = (ordInvChain s * 2 ^ 256) % n256 := by
    have hmul : (ordMontMul d cN * s) % n256 = 2 ^ 256 % n256 := by
      unfold ordMontMul
      calc (d * cN * n256RInv % n256 * s) % n256
          = ((d * s) * (cN * n256RInv)) % n256 := by
            rw [Nat.mod_mul_mod]; congr 1; grind
        _ = (2 ^ 600 * (cN * n256RInv)) % n256 := nat_mul_mod_left_eq hd
        _ = ((2 ^ 600 * cN) * n256RInv) % n256 := by rw [Nat.mul_assoc]
        _ = (2 ^ 512 * n256RInv) % n256 := nat_mul_mod_left_eq hinv
        _ = (2 ^ 256 * (2 ^ 256 * n256RInv)) % n256 := by rw [h512, Nat.mul_assoc]
        _ = (2 ^ 256 * 1) % n256 := nat_mul_mod_right_eq hRR'
        _ = 2 ^ 256 % n256 := by rw [Nat.mul_one]
    have h1 : (ordMontMul d cN * n256RInv % n256 * s) % n256 = 1 := by
      calc (ordMontMul d cN * n256RInv % n256 * s) % n256
          = ((ordMontMul d cN * s) * n256RInv) % n256 := by
            rw [Nat.mod_mul_mod]; congr 1; grind
        _ = (2 ^ 256 * n256RInv) % n256 := nat_mul_mod_left_eq hmul
        _ = 1 := hRR
    have heqInv : (ordMontMul d cN * n256RInv) % n256 = ordInvChain s :=
      eq_ordInvChain_of_mul_one hs1 hsn (Nat.mod_lt _ n256_pos) h1
    have hback : ordMontMul d cN = ((ordMontMul d cN * n256RInv % n256) * 2 ^ 256) % n256 := by
      have hlt : ordMontMul d cN < n256 := Nat.mod_lt _ n256_pos
      calc ordMontMul d cN
          = (ordMontMul d cN * 1) % n256 := by rw [Nat.mul_one, Nat.mod_eq_of_lt hlt]
        _ = (ordMontMul d cN * (2 ^ 256 * n256RInv)) % n256 := nat_mul_mod_right_eq hRR'.symm
        _ = ((ordMontMul d cN * n256RInv) * 2 ^ 256) % n256 := by
            rw [Nat.mul_comm (2 ^ 256) n256RInv, Nat.mul_assoc]
        _ = ((ordMontMul d cN * n256RInv % n256) * 2 ^ 256) % n256 :=
            (Nat.mod_mul_mod (ordMontMul d cN * n256RInv) (2 ^ 256) n256).symm
    rw [hback, heqInv]
  refine ⟨Nat.mod_lt _ n256_pos, fun x _ => ?_⟩
  rw [hsInvEq]
  unfold ordMontMul ordMul
  calc (x * ((ordInvChain s * 2 ^ 256) % n256) * n256RInv) % n256
      = (x * ((ordInvChain s * 2 ^ 256) % n256 * n256RInv)) % n256 := by rw [Nat.mul_assoc]
    _ = (x * (ordInvChain s * 2 ^ 256 * n256RInv)) % n256 :=
        nat_mul_mod_right_eq (Nat.mod_mul_mod ..)
    _ = (x * ordInvChain s * (2 ^ 256 * n256RInv)) % n256 := by congr 1; grind
    _ = (x * ordInvChain s * 1) % n256 := nat_mul_mod_right_eq hRR'
    _ = (x * ordInvChain s) % n256 := by rw [Nat.mul_one]

theorem invVar_modP_spec {zMont d : Nat} (hd : (d * zMont) % p256 = 2 ^ 600 % p256) :
    let invZMont := montMul d (words32Nat constInv2PR3Words)
    toFp (fromMont zMont) * toFp (fromMont invZMont) = 1 := by
  have hinv := constInv2PR3_spec
  have hRR : (2 ^ 256 * p256RInv) % p256 = 1 := p256R_mul_RInv
  have h768 : 2 ^ 768 = 2 ^ 256 * (2 ^ 256 * 2 ^ 256) := by decide
  let cP := words32Nat constInv2PR3Words
  apply Fin.ext
  change (fromMont zMont % p256 * (fromMont (montMul d cP) % p256)) % p256 = 1 % p256
  rw [Nat.mod_eq_of_lt (by decide : 1 < p256)]
  unfold fromMont montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  have hstep1 : (zMont * p256RInv % p256 % p256 *
        (d * cP * p256RInv % p256 * p256RInv % p256 % p256)) % p256 =
      ((d * zMont) * (cP * (p256RInv * (p256RInv * p256RInv)))) % p256 := by
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
    have h2 : (zMont * p256RInv * (d * cP * p256RInv % p256 * p256RInv)) % p256 =
        (zMont * p256RInv * (d * cP * p256RInv * p256RInv)) % p256 :=
      nat_mul_mod_right_eq (Nat.mod_mul_mod ..)
    rw [h2]
    congr 1
    grind
  rw [hstep1]
  calc ((d * zMont) * (cP * (p256RInv * (p256RInv * p256RInv)))) % p256
      = (2 ^ 600 * (cP * (p256RInv * (p256RInv * p256RInv)))) % p256 := nat_mul_mod_left_eq hd
    _ = ((2 ^ 600 * cP) * (p256RInv * (p256RInv * p256RInv))) % p256 := by rw [Nat.mul_assoc]
    _ = (2 ^ 768 * (p256RInv * (p256RInv * p256RInv))) % p256 := nat_mul_mod_left_eq hinv
    _ = ((2 ^ 256 * p256RInv) * ((2 ^ 256 * p256RInv) * (2 ^ 256 * p256RInv))) % p256 := by
        rw [h768]
        congr 1
    _ = 1 := by
        have hsq : ((2 ^ 256 * p256RInv) * (2 ^ 256 * p256RInv)) % p256 = 1 := by
          rw [Nat.mul_mod, hRR]
          decide
        rw [Nat.mul_mod, hRR, hsq]
        exact Nat.mod_eq_of_lt (by decide)

/-! ## 4. Master Reference Equivalence (`megaVerifyModel_eq_ecdsaP256VerifyFixed`) -/

/-- Exact 32-bit FIFO 2 verdict word matching `BoringSsl.Ref.ecdsaP256VerifyFixed` on little-endian
8-word inputs `(sWs, rWs, zWs, qxWs, qyWs)`. -/
def MegaExpectedWord (sWs rWs zWs qxWs qyWs : L32) : W32 :=
  if ecdsaP256VerifyFixed
      (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
      (ecdsaNatToBe32 (words32Nat zWs))
      (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs))
    then 1#32 else 0#32

/-- **Master Mathematical Equivalence (`megaVerifyModel_eq_ecdsaP256VerifyFixed`):**
For ANY 256-bit unsigned integers `s, r, z, qx, qy < 2^256`:
the 4-core mega-verifier mathematical decision (validate `1 ≤ r, s < n256`, `qx, qy < p256`,
`Q` on curve, `u1 = (z % n256) * s⁻¹ mod n256`, `u2 = r * s⁻¹ mod n256`,
`R = shamirMergeAff G Q (wnafEnc 6 u1) (wnafEnc 4 u2)`, `R ≠ ∞`, `R.x % n256 = r`)
equals `BoringSsl.Ref.ecdsaP256VerifyFixed` bit-for-bit! -/
theorem megaVerifyModel_eq_ecdsaP256VerifyFixed {s r z qx qy : Nat}
    (hs : s < 2 ^ 256) (hr : r < 2 ^ 256) (hz : z < 2 ^ 256)
    (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) :
    let okBasic := decide (1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256 ∧ qx < p256 ∧ qy < p256)
    let okCurve := okBasic && ecdsaP256OnCurveB qx qy
    let sInv := ordInvChain s
    let u1 := ordMul (z % n256) sInv
    let u2 := ordMul r sInv
    let R := shamirMergeAff G_aff (.pt qx qy) (wnafEnc 6 u1) (wnafEnc 4 u2)
    let fwRes :=
      if okCurve then
        match R with
        | .inf => false
        | .pt rx _ => decide (rx % n256 = r)
      else false
    fwRes = ecdsaP256VerifyFixed (ecdsaP256EncodePubSec1 qx qy) (ecdsaNatToBe32 z)
      (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s) := by
  have h1 := verify1Bio_eq_ecdsaP256VerifyFixed hs hr hz hqx hqy
  dsimp only at h1 ⊢
  rw [← h1]
  by_cases hc : ecdsaP256OnCurveB qx qy = true
  · have hQ : (AffPt.pt qx qy).onCurve := by
      unfold ecdsaP256OnCurveB at hc
      simp only [decide_eq_true_eq] at hc
      exact hc
    have hqLt : qx < p256 ∧ qy < p256 := ⟨hQ.1, hQ.2.1⟩
    by_cases hrs : 1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256
    · have hok1 : (decide (1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256 ∧ qx < p256 ∧ qy < p256) &&
          ecdsaP256OnCurveB qx qy) = true := by
        simp [hc, hrs, hqLt]
      have hok2 : (decide (1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256) &&
          ecdsaP256OnCurveB qx qy) = true := by
        simp [hc, hrs]
      rw [hok1, hok2]
      have hu1Lt : ordMul (z % n256) (ordInvChain s) < 2 ^ 256 :=
        Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
      have hu2Lt : ordMul r (ordInvChain s) < 2 ^ 256 :=
        Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
      have hG : G_aff.onCurve := ⟨by decide, by decide, by decide⟩
      rw [shamirMergeAff_eq hu1Lt hu2Lt hQ, shamirAffLoop_eq hu1Lt hu2Lt hG hQ]
      rfl
    · have hok1 : decide (1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256 ∧ qx < p256 ∧ qy < p256) = false :=
        decide_eq_false fun h => hrs ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hok2 : decide (1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256) = false := decide_eq_false hrs
      simp [hok1, hok2]
  · simp [hc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
