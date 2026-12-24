/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import Kraken.Float.NondetExactBridge

/-!
# Demmel–Nguyen (`ReproBLAS`) Bit-Reproducible Parallel Summation

Formal verification of Demmel–Nguyen bin-based reproducible summation against `RNEPortaFloat`:
1. Scaled bin extraction `(x + M) - M` and exact remainder `x - hi` (`binExtract_exact_lattice`).
2. Exact tree-independent lattice reduction (`evalAddRNE_exact_on_lattice`), bit-for-bit order
   independence (`reproSum_order_independent`), and error bound (`reproSum_error_bound`).
3. Concrete `F32` non-associativity separation witness (`rne_add_not_associative_f32`).
-/

@[expose] public section

namespace ReproSum

open Float.Model
open NondetFloatCore (Bits F32 Val Ideal WP Representable emin emax maxFinite)
open NondetExactBridge (packBits packBits_fields packBits_ofNat_toRat? bias_pos two_pow_expBits
  two_pow_mantBits bits_val_zero bits_neg_fields bits_neg_toRat? bits_val_sign_eq
  bits_toRat?_eq_some_iff bits_toRat?_sign_bound bits_sign_of_toRat?_pos bits_toRat?_inj_of_ne_zero
  minExponent_eq rat_zpow_pos rat_zpow_mono rat_pow2_mul exact_representable_iff
  representable_abs_le_maxFinite representable_zero)
open RNEPortaFloat (intRoundRNE Rounds Overflows signRNE)

/-! ## Definitions -/

/-- Scaled bin magic constant `M_k = 3 * 2^(k + f.mantissaBits - 2)` with ULP `2^k`. -/
def binMagicConst (f : Format) (k : Int) : Rat :=
  3 * (2 : Rat) ^ (k + f.mantissaBits - 2)

/-- Demmel–Nguyen bin extraction: `hi = (x + m) - m`, `lo = x - hi` in `RNEPortaFloat`. -/
def binExtractProg {f : Format} (x m : Bits f) (Q : Bits f × Bits f → Prop) : Prop :=
  RNEPortaFloat.add x m fun s =>
  RNEPortaFloat.sub s m fun hi =>
  RNEPortaFloat.sub x hi fun lo => Q (hi, lo)

/-- Binary reduction tree for parallel summation. -/
inductive RedTree (α : Type) where
  | leaf (a : α)
  | node (l r : RedTree α)

/-- In-order list of leaves of a reduction tree. -/
def RedTree.leaves {α : Type} : RedTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Integer sum of `g` over all leaves of a reduction tree. -/
def RedTree.sumInt {α : Type} (g : α → Int) : RedTree α → Int
  | .leaf a => g a
  | .node l r => l.sumInt g + r.sumInt g

/-- Every subtree integer sum stays strictly below `B` in magnitude. -/
def RedTree.AllSubtreesBounded {α : Type} (g : α → Int) (B : Nat) : RedTree α → Prop
  | .leaf a => (g a).natAbs < B
  | .node l r =>
      l.AllSubtreesBounded g B ∧ r.AllSubtreesBounded g B ∧
      (l.sumInt g + r.sumInt g).natAbs < B

/-- Evaluate a binary reduction tree using `RNEPortaFloat.add`. -/
def evalAddRNE {f : Format} : RedTree (Bits f) → WP (Bits f)
  | .leaf a, Q => Q a
  | .node l r, Q => evalAddRNE l fun vl => evalAddRNE r fun vr => RNEPortaFloat.add vl vr Q

/-- Reproducible bin-extracted summation over an arbitrary reduction tree. -/
def reproSum {f : Format} (m : Bits f) : RedTree (Bits f) → WP (Bits f)
  | .leaf x, Q => binExtractProg x m fun p => Q p.1
  | .node l r, Q => reproSum m l fun vl => reproSum m r fun vr => RNEPortaFloat.add vl vr Q

/-- Extracted bin integer `intRoundRNE (qx / 2^k)` for a finite float `x` (`0` if non-finite). -/
def binInt {f : Format} (k : Int) (x : Bits f) : Int :=
  match x.toRat? with
  | some qx => intRoundRNE (qx / (2 : Rat) ^ k)
  | none => 0

/-! ## Private Helpers -/

section Helpers

private theorem two_pow_pred (n : Nat) (h : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with | zero => omega | succ k => rw [Nat.pow_succ, Nat.mul_comm]; rfl

private theorem mantBits_succ (f : Format) :
    f.mantissaBits = f.mantissaBitsWithoutImplicit + 1 := by unfold Format.mantissaBits; omega

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by grind

private theorem zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add (by decide : (2 : Rat) ≠ 0) a b

private theorem zpow_succ (a : Int) : (2 : Rat) ^ (a + 1) = 2 * (2 : Rat) ^ a := by
  rw [zpow_add, Rat.zpow_one, Rat.mul_comm]

private theorem abs_mul_pos {a b : Rat} (hb : 0 < b) : (a * b).abs = a.abs * b := by
  by_cases ha : a < 0
  · have := Rat.mul_lt_mul_of_pos_right ha hb; grind [Rat.abs]
  · have := Rat.mul_le_mul_of_nonneg_right (show 0 ≤ a by grind) (Rat.le_of_lt hb); grind [Rat.abs]

private theorem abs_div_pos {a b : Rat} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [Rat.div_def, abs_mul_pos (Rat.inv_pos.mpr hb), ← Rat.div_def]

private theorem mul_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel c hc] using congrArg (· * c⁻¹) h

private theorem le_of_mul_pos {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel c (Rat.ne_of_gt hc)] using this

private theorem int_abs_rat (n : Int) : (n : Rat).abs = (n.natAbs : Rat) := by
  by_cases h : n < 0
  · rw [show n = -(n.natAbs : Int) by omega, Rat.intCast_neg, Rat.intCast_natCast]; grind [Rat.abs]
  · rw [show n = (n.natAbs : Int) by omega, Rat.intCast_natCast]; grind [Rat.abs]

private theorem binMagicConst_eq (f : Format) (k : Int) :
    binMagicConst f k = 3 * (2 : Rat) ^ (k + f.mantissaBitsWithoutImplicit - 1) := by
  unfold binMagicConst; rw [mantBits_succ]; congr 2; omega

private abbrev packNorm (f : Format) (s : Bool) (e m : Nat) : Bits f :=
  packBits f s (BitVec.ofNat f.exponentBits e) (BitVec.ofNat f.mantissaBitsWithoutImplicit m)

private theorem packNorm_val {f : Format} (s : Bool) {e m : Nat}
    (he0 : e ≠ 0) (he : e < 2 ^ f.exponentBits - 1)
    (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    (packNorm f s e m).val = .fin s (let mag : Rat :=
      ((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
        (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
      if s then -mag else mag) := by
  have htr := packBits_ofNat_toRat? f s he hm; simp only [he0, ↓reduceIte] at htr
  have hv := bits_toRat?_eq_some_iff.mp htr; rwa [(packBits_fields f s _ _).1] at hv

private theorem neg_fin {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.neg.val = .fin (!s) (-q) := by
  have hv := bits_toRat?_eq_some_iff.mp
    (bits_neg_toRat? (show a.toRat? = some q by simp [Bits.toRat?, h]))
  rwa [(bits_neg_fields a).1, bits_val_sign_eq h] at hv

private theorem not_ovf {f : Format} {q : Rat} (h : q.abs ≤ maxFinite f) : ¬ Overflows f q := by
  unfold Overflows RNEPortaFloat.halfMaxUlp
  have := rat_zpow_pos (emax f - f.mantissaBitsWithoutImplicit - 1); grind

private theorem rounds_uniq {f : Format} {q : Rat} {zs : Option Bool} {r1 r2 : Bits f}
    (h1 : Rounds f q zs r1) (h2 : Rounds f q zs r2) : r1 = r2 := by
  rw [RNEPortaFloatLattice.rounds_iff_eval] at h1 h2; exact h1.trans h2.symm

private theorem rl_mono {f : Format} {id : Ideal} {A B : Bits f → Prop}
    (h : ∀ x, A x → B x) (hA : RNEPortaFloat.realize f id A) : RNEPortaFloat.realize f id B := by
  cases id with | inf _ => exact h _ hA | _ => exact fun x hx => h x (hA x hx)

private theorem rnd_err (q : Rat) : (q - (intRoundRNE q : Rat)).abs ≤ 1 / 2 := by
  unfold intRoundRNE
  have := Rat.le_floor_iff.mp (Int.le_refl q.floor)
  have : q < ((q.floor + 1 : Int) : Rat) := by simpa [Rat.intCast_add] using Rat.lt_floor_add_one q
  dsimp only
  split <;> (try split) <;> (try split) <;>
    (try rw [Rat.intCast_add, Rat.intCast_one]) <;> grind [Rat.abs]

private theorem rnd_serr (q : Rat) (k : Int) :
    (q - (intRoundRNE (q / (2 : Rat) ^ k) : Rat) * (2 : Rat) ^ k).abs ≤ (2 : Rat) ^ (k - 1) := by
  have h2k := rat_zpow_pos k
  have h2 := Rat.mul_le_mul_of_nonneg_right (rnd_err (q / (2 : Rat) ^ k)) (Rat.le_of_lt h2k)
  rw [← abs_mul_pos h2k, show (q / (2 : Rat) ^ k - (intRoundRNE (q / (2 : Rat) ^ k) : Rat)) *
    (2 : Rat) ^ k = q - (intRoundRNE (q / (2 : Rat) ^ k) : Rat) * (2 : Rat) ^ k by
      rw [rat_sub_mul, Rat.div_mul_cancel (Rat.ne_of_gt h2k)]] at h2
  have h := zpow_succ (k - 1); rw [show k - 1 + 1 = k by omega] at h; grind

private theorem lattice_rep {f : Format} {e : Int} (hlo : f.minExponent ≤ e)
    (hhi : e + f.mantissaBitsWithoutImplicit ≤ emax f)
    {n : Int} (hn : n.natAbs < 2 ^ f.mantissaBits) :
    Representable f ((n : Rat) * (2 : Rat) ^ e) :=
  (exact_representable_iff f _).mp
    ⟨n, e, hn, hlo, by unfold ExactFloat.maxQExp emax at *; omega, rfl⟩

private theorem rl_rep_exact {f : Format} {q : Rat} (hrep : Representable f q) (zs : Option Bool) :
    RNEPortaFloat.realize f (.fin q zs) (fun r => r.val = .fin (signRNE q zs) q) := by
  have hno := not_ovf (representable_abs_le_maxFinite hrep)
  have ⟨r0, hr0⟩ : ∃ r0 : Bits f, r0.val = .fin (signRNE q zs) q := by
    by_cases hq : q = 0
    · subst hq; exact ⟨Bits.zero f (zs.getD false), by rw [bits_val_zero]; simp [signRNE]⟩
    · obtain ⟨r0, hr0⟩ := hrep; have hsb := bits_toRat?_sign_bound hr0
      refine ⟨r0, ?_⟩; rw [bits_toRat?_eq_some_iff.mp hr0]
      congr 1; unfold signRNE; cases hs : r0.sign <;> simp [hs] at hsb <;> grind
  intro r hr; refine (rounds_uniq hr ?_).symm ▸ hr0
  unfold Rounds; rw [hr0]; refine ⟨rfl, hno, fun y _ => ?_⟩
  simp only [Rat.sub_self, show (0 : Rat).abs = 0 by decide]
  exact ⟨Rat.abs_nonneg, fun _ hne => absurd (by grind [Rat.abs]) hne⟩

private theorem add_lat {f : Format} {k : Int} (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit ≤ emax f) {vl vr : Bits f} {sl sr : Bool}
    {nl nr : Int} (hvl : vl.val = .fin sl ((nl : Rat) * (2 : Rat) ^ k))
    (hvr : vr.val = .fin sr ((nr : Rat) * (2 : Rat) ^ k))
    (hb : (nl + nr).natAbs < 2 ^ f.mantissaBits) :
    RNEPortaFloat.add vl vr
      (fun r => ∃ s, r.val = .fin s (((nl + nr : Int) : Rat) * (2 : Rat) ^ k)) := by
  unfold RNEPortaFloat.add RNEPortaFloat.realize
  rw [hvl, hvr]; dsimp only [Val.add]; rw [← Rat.add_mul, ← Rat.intCast_add]
  exact fun res hres => ⟨_, rl_rep_exact (lattice_rep hlo hhi hb) _ res hres⟩

private theorem rep_ge_mul {f : Format} {k : Int} {y : Rat}
    (hrep : Representable f y) (hlo : (2 : Rat) ^ (k + f.mantissaBitsWithoutImplicit) ≤ y) :
    ∃ m : Nat, y = (m : Rat) * (2 : Rat) ^ k := by
  let p := f.mantissaBitsWithoutImplicit
  obtain ⟨sig, e, hsig_lt, _, _, rfl⟩ := (exact_representable_iff f y).mpr hrep
  have hsp : 0 < sig :=
    if h : 0 < sig then h
    else by
      have := Rat.mul_le_mul_of_nonneg_right
        (show (sig : Rat) ≤ 0 by simpa using Rat.intCast_le_intCast.mpr (by omega : sig ≤ 0))
        (Rat.le_of_lt (rat_zpow_pos e))
      have := rat_zpow_pos (k + p); grind
  have hse : (sig : Rat) = (sig.natAbs : Rat) := by
    rw [← Rat.intCast_natCast]; exact congrArg Int.cast (by omega)
  have hke : k ≤ e :=
    if h : k ≤ e then h
    else by
      have h1 := Rat.mul_lt_mul_of_pos_right
        (Rat.natCast_lt_natCast.mpr (by rwa [mantBits_succ] at hsig_lt)) (rat_zpow_pos e)
      rw [rat_pow2_mul, show ((p + 1 : Nat) : Int) + e = e + p + 1 by omega] at h1
      have := rat_zpow_mono (show e + p + 1 ≤ k + p by omega)
      rw [hse] at hlo; dsimp [p] at *; grind
  refine ⟨sig.natAbs * 2 ^ (e - k).toNat, ?_⟩
  rw [hse, Rat.natCast_mul, Rat.mul_assoc, rat_pow2_mul,
    show ((e - k).toNat : Int) + k = e by omega]

end Helpers

/-! ## Part 1: Scaled Bin Extraction (`binExtract_exact_lattice`) -/

/-- `binMagicConst f k = 3 * 2^(k + f.mantissaBits - 2)` is exactly representable as a positive
normal float whenever `3 ≤ f.mantissaBits`, `f.minExponent ≤ k`, and
`k + f.mantissaBitsWithoutImplicit ≤ emax f`. -/
theorem binMagicConst_representable {f : Format} {k : Int}
    (hmb : 3 ≤ f.mantissaBits)
    (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit ≤ emax f) :
    ∃ m : Bits f, m.val = .fin false (binMagicConst f k) := by
  let p := f.mantissaBitsWithoutImplicit
  have hp2 : 2 ≤ p := by unfold Format.mantissaBits at hmb; omega
  have h2p := two_pow_pred p (by omega)
  have hM : binMagicConst f k = (((3 * 2 ^ (p - 1) : Nat) : Int) : Rat) * (2 : Rat) ^ k := by
    rw [binMagicConst_eq, Rat.intCast_natCast, Rat.natCast_mul, Rat.mul_assoc, rat_pow2_mul,
      show ((p - 1 : Nat) : Int) + k = k + p - 1 by omega]; rfl
  obtain ⟨m, hm⟩ := lattice_rep hlo hhi (n := ((3 * 2 ^ (p - 1) : Nat) : Int)) <| by
    rw [Int.natAbs_natCast, two_pow_mantBits]
    have := Nat.two_pow_pos (p - 1); dsimp [p] at *; omega
  rw [← hM] at hm
  have hv := bits_toRat?_eq_some_iff.mp hm
  exact ⟨m, by
    rwa [bits_sign_of_toRat?_pos hm
      (by rw [binMagicConst_eq]; have := rat_zpow_pos (k + p - 1); grind)] at hv⟩

/-- **Scaled Bin Extraction Theorem (`RNEPortaFloat`)**:
for finite `x` with `|qx| ≤ 2^(k + f.mantissaBits - 2)` and `m` encoding `binMagicConst f k`,
`binExtractProg x m` yields exact `(hi, lo)` with `hi = intRoundRNE (qx / 2^k) * 2^k`,
`lo = qx - hi`, and `|lo| ≤ 2^(k - 1)`. -/
theorem binExtract_exact_lattice {f : Format} {k : Int}
    (hmb : 3 ≤ f.mantissaBits)
    (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit < emax f)
    {x m : Bits f} {sx : Bool} {qx : Rat}
    (hx : x.val = .fin sx qx)
    (hm : m.val = .fin false (binMagicConst f k))
    (hbound : qx.abs ≤ (2 : Rat) ^ (k + f.mantissaBits - 2)) :
    binExtractProg x m (fun p =>
      ∃ shi slo,
        p.1.val = .fin shi ((intRoundRNE (qx / (2 : Rat) ^ k) : Rat) * (2 : Rat) ^ k) ∧
        p.2.val = .fin slo (qx - (intRoundRNE (qx / (2 : Rat) ^ k) : Rat) * (2 : Rat) ^ k) ∧
        (qx - (intRoundRNE (qx / (2 : Rat) ^ k) : Rat) * (2 : Rat) ^ k).abs ≤
          (2 : Rat) ^ (k - 1)) := by
  let p := f.mantissaBitsWithoutImplicit
  have hp2 : 2 ≤ p := by unfold Format.mantissaBits at hmb; omega
  have h2k := rat_zpow_pos k; have h2k_ne := Rat.ne_of_gt h2k
  let n : Int := intRoundRNE (qx / (2 : Rat) ^ k)
  let M : Rat := binMagicConst f k
  have hM : M = 3 * (2 : Rat) ^ (k + p - 1) := binMagicConst_eq f k
  have hbound' : qx.abs ≤ (2 : Rat) ^ (k + p - 1) := by
    rwa [mantBits_succ, show k + ((p + 1 : Nat) : Int) - 2 = k + p - 1 by omega] at hbound
  have h2kp : (2 : Rat) ^ (k + p) = 2 * (2 : Rat) ^ (k + p - 1) := by
    simpa [show k + p - 1 + 1 = k + p by omega] using zpow_succ (k + p - 1)
  have h2kp1 : (2 : Rat) ^ (k + p + 1) = 4 * (2 : Rat) ^ (k + p - 1) := by
    rw [zpow_succ, h2kp]; grind
  have h2p1_mul : ((2 ^ (p - 1) : Nat) : Rat) * (2 : Rat) ^ k = (2 : Rat) ^ (k + p - 1) := by
    rw [rat_pow2_mul, show ((p - 1 : Nat) : Int) + k = k + p - 1 by omega]
  have hn_bound : n.natAbs ≤ 2 ^ (p - 1) := by
    have hq : (qx / (2 : Rat) ^ k).abs ≤ ((2 ^ (p - 1) : Nat) : Rat) := by
      rw [abs_div_pos h2k]
      exact le_of_mul_pos h2k (by rw [Rat.div_mul_cancel h2k_ne, h2p1_mul]; exact hbound')
    have := rnd_err (qx / (2 : Rat) ^ k)
    have hlt : (n : Rat).abs < ((2 ^ (p - 1) + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; grind [Rat.abs]
    rw [int_abs_rat] at hlt; have := Rat.natCast_lt_natCast.mp hlt; omega
  have hlo_sum : (2 : Rat) ^ (k + p) ≤ qx + M := by rw [hM, h2kp]; grind [Rat.abs]
  -- Construct exact float `s0` for `M + n * 2^k`
  have ⟨s0, hs0_val, hs0_even⟩ : ∃ s0 : Bits f,
      s0.val = .fin false (M + (n : Rat) * (2 : Rat) ^ k) ∧
      (n % 2 = 0 → s0.mant.toNat % 2 = 0) := by
    have := bias_pos f; have := two_pow_expBits f; have := two_pow_pred p (by omega)
    let eb := (k + p + f.exponentBias).toNat
    have heb : (eb : Int) = k + p + f.exponentBias ∧ eb ≠ 0 ∧ eb + 1 < 2 ^ f.exponentBits - 1 := by
      rw [minExponent_eq] at hlo; unfold emin at hlo; unfold emax at hhi; omega
    let m0 := (((2 ^ (p - 1) : Nat) : Int) + n).toNat
    have hm0_eq : (m0 : Int) = ((2 ^ (p - 1) : Nat) : Int) + n := by omega
    by_cases htop : n = ((2 ^ (p - 1) : Nat) : Int)
    · refine ⟨packNorm f false (eb + 1) 0, ?_,
        fun _ => by rw [(packBits_fields f false _ _).2.2]; simp⟩
      rw [packNorm_val false (by omega) heb.2.2 (Nat.two_pow_pos p)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; congr 1
      rw [rat_pow2_mul, show (p : Int) + (((eb + 1 : Nat) : Int) - f.exponentBias - p) =
        k + p + 1 by omega, h2kp1, hM, htop, Rat.intCast_natCast, h2p1_mul]; grind
    · have hm0_lt : m0 < 2 ^ p := by have := Int.le_natAbs (a := n); omega
      refine ⟨packNorm f false eb m0, ?_, fun hev => ?_⟩
      · rw [packNorm_val false heb.2.1 (by omega) hm0_lt]
        simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
        rw [Rat.natCast_add, Rat.add_mul, rat_pow2_mul,
          show (p : Int) + ((eb : Int) - f.exponentBias - p) = k + p by omega,
          show (eb : Int) - f.exponentBias - p = k by omega,
          show (m0 : Rat) = ((2 ^ (p - 1) : Nat) : Rat) + (n : Rat) by
            rw [← Rat.intCast_natCast, hm0_eq, Rat.intCast_add, Rat.intCast_natCast],
          Rat.add_mul, h2p1_mul, h2kp, hM]; grind
      · rw [(packBits_fields f false _ _).2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm0_lt]
        have : ((2 ^ (p - 1) : Nat) : Int) = 2 * ((2 ^ (p - 2) : Nat) : Int) := by
          rw [two_pow_pred (p - 1) (by omega), Int.natCast_mul]; rfl
        omega
  have hs0_no : ¬ Overflows f (qx + M) := not_ovf <| by
    have hrep_top : Representable f ((2 : Rat) ^ (k + p + 1)) := by
      have h := lattice_rep (f := f) (e := k + 1) (by omega) (by omega) (n := (2 ^ p : Nat))
        (by rw [Int.natAbs_natCast, two_pow_mantBits]
            have : 0 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.two_pow_pos _; dsimp [p]; omega)
      rwa [Rat.intCast_natCast, rat_pow2_mul, show (p : Int) + (k + 1) = k + p + 1 by omega] at h
    have := representable_abs_le_maxFinite hrep_top
    have := rat_zpow_pos (k + p); rw [hM, h2kp1] at *; grind [Rat.abs]
  -- Prove `Rounds f (qx + M) zs s0`
  have hs0_r : ∀ zs, Rounds f (qx + M) zs s0 := fun zs => by
    unfold Rounds; rw [hs0_val]
    have hpos : 0 < qx + M := by have := rat_zpow_pos (k + p); grind
    refine ⟨by unfold signRNE; simp [show ¬(qx + M < 0) by grind, hpos], hs0_no, fun y hy => ?_⟩
    have him :=
      (RNEPortaFloatLattice.intRoundRNE_iff_intRoundMode_rne (qx / (2 : Rat) ^ k) n).mp rfl
    unfold ArchFloatCore.IntRoundMode at him; dsimp only at him
    have hsc : ∀ j : Int, (M + (j : Rat) * (2 : Rat) ^ k - (qx + M)).abs =
        ((j : Rat) - qx / (2 : Rat) ^ k).abs * (2 : Rat) ^ k := fun j => by
      rw [← abs_mul_pos h2k, rat_sub_mul, Rat.div_mul_cancel h2k_ne]; grind
    by_cases hyl : y < (2 : Rat) ^ (k + p)
    · have hle := Rat.mul_le_mul_of_nonneg_right (him.1 (-(2 ^ (p - 1) : Nat))) (Rat.le_of_lt h2k)
      rw [← hsc, ← hsc, show M + ((-(2 ^ (p - 1) : Nat) : Int) : Rat) * (2 : Rat) ^ k =
        (2 : Rat) ^ (k + p) by
          rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.neg_mul, h2p1_mul, hM, h2kp]; grind] at hle
      have : ((2 : Rat) ^ (k + p) - (qx + M)).abs < (y - (qx + M)).abs := by grind [Rat.abs]
      exact ⟨by grind, fun _ _ => by grind⟩
    · obtain ⟨mu, rfl⟩ := rep_ge_mul (k := k) hy (by dsimp [p] at hyl; grind)
      let j : Int := (mu : Int) - ((3 * 2 ^ (p - 1) : Nat) : Int)
      have hyj : (mu : Rat) * (2 : Rat) ^ k = M + (j : Rat) * (2 : Rat) ^ k := by
        simp only [j, Rat.intCast_sub, Rat.intCast_natCast, Rat.natCast_mul]
        rw [rat_sub_mul, Rat.mul_assoc, h2p1_mul, hM]; grind
      rw [hyj, hsc, hsc]
      refine ⟨Rat.mul_le_mul_of_nonneg_right (him.1 j) (Rat.le_of_lt h2k), fun heq hne => ?_⟩
      exact hs0_even (him.2 j (mul_cancel h2k_ne heq) fun h => hne (by rw [h]))
  -- Steps 1–3: `s = x + m`, `hi = s - m`, `lo = x - hi`
  unfold binExtractProg RNEPortaFloat.sub RNEPortaFloat.add RNEPortaFloat.realize
  rw [hx, hm]; dsimp only [Val.add]; intro s hs
  rw [rounds_uniq hs (hs0_r _), hs0_val, neg_fin hm]; dsimp only [Val.add]
  rw [show M + (n : Rat) * (2 : Rat) ^ k + -M = (n : Rat) * (2 : Rat) ^ k by grind]
  intro hi hhi_r
  have hhi_val := rl_rep_exact (lattice_rep hlo (Int.le_of_lt hhi) (n := n) <| by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show p - 1 < f.mantissaBits by rw [mantBits_succ]; omega); omega) none hi hhi_r
  rw [neg_fin hhi_val]; dsimp only [Val.add]
  intro lo hlo_r
  rw [show qx + -((n : Rat) * (2 : Rat) ^ k) = qx - (n : Rat) * (2 : Rat) ^ k by grind] at hlo_r
  have hlo_rep : Representable f (qx - (n : Rat) * (2 : Rat) ^ k) := by
    by_cases hn0 : n = 0
    · rw [show qx - (n : Rat) * (2 : Rat) ^ k = qx by
        rw [hn0, Rat.intCast_zero, Rat.zero_mul]; grind]
      exact ⟨x, by simp [Bits.toRat?, hx]⟩
    · obtain ⟨sig, e, hsig_lt, he_lo, he_hi, hqx_eq⟩ :=
        (exact_representable_iff f qx).mpr ⟨x, by simp [Bits.toRat?, hx]⟩
      by_cases hek : k ≤ e
      · let sh := (e - k).toNat
        have hdiv : qx / (2 : Rat) ^ k = ((sig * ((2 ^ sh : Nat) : Int) : Int) : Rat) := by
          rw [hqx_eq, Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, Rat.mul_assoc]; congr 1
          rw [← Rat.zpow_neg, ← zpow_add, show e + -k = (sh : Int) by omega,
            Rat.zpow_natCast,
            show (2 : Rat) ^ sh = ((2 ^ sh : Nat) : Rat) by rw [Rat.natCast_pow]; rfl]
        have hn_eq : n = sig * ((2 ^ sh : Nat) : Int) := by
          dsimp [n]; rw [hdiv]; unfold intRoundRNE; dsimp only
          rw [Rat.floor_intCast, Rat.sub_self]; grind
        rw [show qx - (n : Rat) * (2 : Rat) ^ k = 0 by
          rw [hn_eq, ← hdiv, Rat.div_mul_cancel h2k_ne, Rat.sub_self]]
        exact representable_zero f
      · have hqx_ge : (2 : Rat) ^ (k - 1) ≤ qx.abs :=
          if h : (2 : Rat) ^ (k - 1) ≤ qx.abs then h
          else absurd (by
            have hd : (qx / (2 : Rat) ^ k).abs < 1 / 2 := by
              rw [abs_div_pos h2k, Rat.div_def, ← Rat.zpow_neg]
              have h1 := Rat.mul_lt_mul_of_pos_right (show qx.abs < (2 : Rat) ^ (k - 1) by grind)
                (rat_zpow_pos (-k))
              have h2 : (2 : Rat) ^ (k - 1) * (2 : Rat) ^ (-k) = 1 / 2 := by
                rw [← zpow_add, show k - 1 + -k = -1 by omega, Rat.zpow_neg, Rat.zpow_one,
                  Rat.div_def, Rat.one_mul]
              rwa [h2] at h1
            have := rnd_err (qx / (2 : Rat) ^ k)
            have hlt : (n : Rat).abs < 1 := by grind [Rat.abs]
            rw [int_abs_rat] at hlt
            have : n.natAbs < 1 := Rat.natCast_lt_natCast.mp hlt; omega) hn0
        have hke_le : k - 1 - e ≤ p :=
          if h : k - 1 - e ≤ p then h
          else by
            have hqx_lt : qx.abs < (2 : Rat) ^ (e + p + 1) := by
              rw [hqx_eq, abs_mul_pos (rat_zpow_pos e), int_abs_rat]
              have h1 := Rat.mul_lt_mul_of_pos_right
                (Rat.natCast_lt_natCast.mpr (by rwa [mantBits_succ] at hsig_lt)) (rat_zpow_pos e)
              rwa [rat_pow2_mul, show ((p + 1 : Nat) : Int) + e = e + p + 1 by omega] at h1
            have := rat_zpow_mono (show e + p + 1 ≤ k - 1 by omega); grind
        let sh := (k - e).toNat
        let t : Int := sig - n * ((2 ^ sh : Nat) : Int)
        have hdiff : qx - (n : Rat) * (2 : Rat) ^ k = (t : Rat) * (2 : Rat) ^ e := by
          rw [hqx_eq, show (t : Rat) = (sig : Rat) - (n : Rat) * ((2 ^ sh : Nat) : Rat) by
            dsimp [t]; rw [Rat.intCast_sub, Rat.intCast_mul]; rfl,
            rat_sub_mul, Rat.mul_assoc, rat_pow2_mul, show (sh : Int) + e = k by omega]
        rw [hdiff]
        refine lattice_rep he_lo (by unfold ExactFloat.maxQExp emax at *; omega) ?_
        have hle := Rat.natCast_le_natCast.mp <| le_of_mul_pos (rat_zpow_pos e) <| Rat.le_trans
          (by rw [← int_abs_rat, ← abs_mul_pos (rat_zpow_pos e), ← hdiff]; exact rnd_serr qx k)
          (by rw [rat_pow2_mul]; exact rat_zpow_mono (by omega) :
            (2 : Rat) ^ (k - 1) ≤ ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ e)
        rw [two_pow_mantBits]
        have : 0 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.two_pow_pos _; dsimp [p] at *; omega
  exact ⟨_, _, hhi_val, rl_rep_exact hlo_rep _ lo hlo_r, rnd_serr qx k⟩

/-! ## Part 2: Exact Tree-Independent Reduction & Bit-Reproducibility -/

/-- `RedTree.sumInt` equals the sum of `g` over `RedTree.leaves`. -/
theorem RedTree.sumInt_eq_leaves_sum {α : Type} (g : α → Int) (t : RedTree α) :
    t.sumInt g = (t.leaves.map g).sum := by
  induction t with
  | leaf a => simp [RedTree.sumInt, RedTree.leaves]
  | node l r ihl ihr =>
    simp [RedTree.sumInt, RedTree.leaves, List.map_append, List.sum_append, ihl, ihr]

/-- An L1 bound `∑ |g a| < B` automatically implies `AllSubtreesBounded g B`. -/
theorem RedTree.allSubtreesBounded_of_sum_natAbs_lt {α : Type} (g : α → Int) (B : Nat)
    (t : RedTree α) (h : (t.leaves.map (fun a => (g a).natAbs)).sum < B) :
    t.AllSubtreesBounded g B := by
  have hsum : ∀ u : RedTree α,
      (u.sumInt g).natAbs ≤ (u.leaves.map (fun a => (g a).natAbs)).sum := by
    intro u; induction u with
    | leaf a => simp [RedTree.sumInt, RedTree.leaves]
    | node l r ihl ihr =>
      simp only [RedTree.sumInt, RedTree.leaves, List.map_append, List.sum_append]
      have := Int.natAbs_add_le (l.sumInt g) (r.sumInt g); omega
  induction t with
  | leaf a => simpa [RedTree.AllSubtreesBounded, RedTree.leaves] using h
  | node l r ihl ihr =>
    simp only [RedTree.leaves, List.map_append, List.sum_append] at h
    have := hsum (.node l r)
    simp only [RedTree.sumInt, RedTree.leaves, List.map_append, List.sum_append] at this
    exact ⟨ihl (by omega), ihr (by omega), by omega⟩

private theorem evalAddRNE_mono {f : Format} (u : RedTree (Bits f)) :
    ∀ (P Q : Bits f → Prop), (∀ x, P x → Q x) → evalAddRNE u P → evalAddRNE u Q := by
  induction u with
  | leaf a => exact fun _ _ h hP => h a hP
  | node l r ihl ihr =>
    exact fun _ _ h hP => ihl _ _ (fun _ hvl => ihr _ _ (fun _ => rl_mono h) hvl) hP

/-- **Exact Tree-Independent Lattice Reduction (`RNEPortaFloat`)**:
when every leaf is on `ℤ · 2^k` and every subtree sum satisfies `|∑ n_i| < 2^f.mantissaBits`,
`evalAddRNE t` deterministically produces `(t.sumInt g) * 2^k`. -/
theorem evalAddRNE_exact_on_lattice {f : Format} {k : Int}
    (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit ≤ emax f)
    (g : Bits f → Int) (t : RedTree (Bits f))
    (hleaves : ∀ a ∈ t.leaves, ∃ s, a.val = .fin s ((g a : Rat) * (2 : Rat) ^ k))
    (hbound : t.AllSubtreesBounded g (2 ^ f.mantissaBits)) :
    evalAddRNE t (fun r => ∃ s, r.val = .fin s ((t.sumInt g : Rat) * (2 : Rat) ^ k)) := by
  induction t with
  | leaf a => exact hleaves a (by simp [RedTree.leaves])
  | node l r ihl ihr =>
    refine evalAddRNE_mono l _ _ (fun _ ⟨_, hvl⟩ =>
      evalAddRNE_mono r _ _ (fun _ ⟨_, hvr⟩ => add_lat hlo hhi hvl hvr hbound.2.2)
      (ihr (fun a ha => hleaves a (by simp [RedTree.leaves, ha])) hbound.2.1))
      (ihl (fun a ha => hleaves a (by simp [RedTree.leaves, ha])) hbound.1)

private theorem reproSum_mono {f : Format} {m : Bits f} (u : RedTree (Bits f)) :
    ∀ (P Q : Bits f → Prop), (∀ x, P x → Q x) → reproSum m u P → reproSum m u Q := by
  induction u with
  | leaf x => exact fun _ _ h => rl_mono fun _ => rl_mono fun hi => rl_mono fun _ => h hi
  | node l r ihl ihr =>
    exact fun _ _ h hP => ihl _ _ (fun _ hvl => ihr _ _ (fun _ => rl_mono h) hvl) hP

/-- `reproSum` computes the exact lattice sum of `binInt k` over any reduction tree. -/
theorem reproSum_exact_lattice {f : Format} {k : Int}
    (hmb : 3 ≤ f.mantissaBits)
    (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit < emax f)
    {m : Bits f} (hm : m.val = .fin false (binMagicConst f k))
    (t : RedTree (Bits f))
    (hleaves : ∀ x ∈ t.leaves, ∃ sx qx,
      x.val = .fin sx qx ∧ qx.abs ≤ (2 : Rat) ^ (k + f.mantissaBits - 2))
    (hbound : t.AllSubtreesBounded (binInt k) (2 ^ f.mantissaBits)) :
    reproSum m t (fun r => ∃ s, r.val = .fin s ((t.sumInt (binInt k) : Rat) * (2 : Rat) ^ k)) := by
  induction t with
  | leaf x =>
    obtain ⟨sx, qx, hx, hxb⟩ := hleaves x (by simp [RedTree.leaves])
    exact rl_mono (fun _ => rl_mono fun _ => rl_mono fun _ ⟨shi, _, hv, _, _⟩ =>
      ⟨shi, by simpa [RedTree.sumInt, binInt, Bits.toRat?, hx] using hv⟩)
      (binExtract_exact_lattice hmb hlo hhi hx hm hxb)
  | node l r ihl ihr =>
    refine reproSum_mono l _ _ (fun _ ⟨_, hvl⟩ =>
      reproSum_mono r _ _ (fun _ ⟨_, hvr⟩ => add_lat hlo (Int.le_of_lt hhi) hvl hvr hbound.2.2)
      (ihr (fun x hx => hleaves x (by simp [RedTree.leaves, hx])) hbound.2.1))
      (ihl (fun x hx => hleaves x (by simp [RedTree.leaves, hx])) hbound.1)

/-- **Bit-Reproducible, Order-Independent Summation (`reproSum_order_independent`)**:
any two trees with the same `sumInt (binInt k)` produce bit-identical `Bits f` when nonzero
and exact zero when zero. -/
theorem reproSum_order_independent {f : Format} {k : Int}
    (hmb : 3 ≤ f.mantissaBits)
    (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit < emax f)
    {m : Bits f} (hm : m.val = .fin false (binMagicConst f k))
    (t₁ t₂ : RedTree (Bits f))
    (hl₁ : ∀ x ∈ t₁.leaves, ∃ sx qx,
      x.val = .fin sx qx ∧ qx.abs ≤ (2 : Rat) ^ (k + f.mantissaBits - 2))
    (hl₂ : ∀ x ∈ t₂.leaves, ∃ sx qx,
      x.val = .fin sx qx ∧ qx.abs ≤ (2 : Rat) ^ (k + f.mantissaBits - 2))
    (hb₁ : t₁.AllSubtreesBounded (binInt k) (2 ^ f.mantissaBits))
    (hb₂ : t₂.AllSubtreesBounded (binInt k) (2 ^ f.mantissaBits))
    (hsame : t₁.sumInt (binInt k) = t₂.sumInt (binInt k)) :
    reproSum m t₁ fun r₁ =>
    reproSum m t₂ fun r₂ =>
      (t₁.sumInt (binInt k) ≠ 0 → r₁ = r₂) ∧
      (t₁.sumInt (binInt k) = 0 → r₁.toRat? = some 0 ∧ r₂.toRat? = some 0) := by
  refine reproSum_mono t₁ _ _ (fun r₁ ⟨_, hr₁⟩ =>
    reproSum_mono t₂ _ _ (fun r₂ ⟨_, hr₂⟩ => ?_)
      (reproSum_exact_lattice hmb hlo hhi hm t₂ hl₂ hb₂))
    (reproSum_exact_lattice hmb hlo hhi hm t₁ hl₁ hb₁)
  rw [← hsame] at hr₂
  refine ⟨fun hne => bits_toRat?_inj_of_ne_zero (q := (t₁.sumInt (binInt k) : Rat) * (2 : Rat) ^ k)
    (fun h0 => hne (Rat.intCast_inj.mp
      ((mul_cancel (b := 0) (Rat.ne_of_gt (rat_zpow_pos k))
        (by simpa using h0)).trans Rat.intCast_zero.symm)))
    (by simp [Bits.toRat?, hr₁]) (by simp [Bits.toRat?, hr₂]),
    fun h0 => by
      simp only [h0, Rat.intCast_zero, Rat.zero_mul] at hr₁ hr₂; simp [Bits.toRat?, hr₁, hr₂]⟩

/-- **Reproducible Summation Error Bound (`reproSum_error_bound`)**:
error between `reproSum` output and exact leaf sum is at most `t.leaves.length * 2^(k - 1)`. -/
theorem reproSum_error_bound {f : Format} {k : Int}
    (hmb : 3 ≤ f.mantissaBits)
    (hlo : f.minExponent ≤ k)
    (hhi : k + f.mantissaBitsWithoutImplicit < emax f)
    {m : Bits f} (hm : m.val = .fin false (binMagicConst f k))
    (t : RedTree (Bits f))
    (hleaves : ∀ x ∈ t.leaves, ∃ sx qx,
      x.val = .fin sx qx ∧ qx.abs ≤ (2 : Rat) ^ (k + f.mantissaBits - 2))
    (hbound : t.AllSubtreesBounded (binInt k) (2 ^ f.mantissaBits)) :
    reproSum m t (fun r => ∃ sr rv, r.val = .fin sr rv ∧
      (rv - (t.leaves.map (fun x => x.toRat?.getD 0)).sum).abs ≤
        (t.leaves.length : Rat) * (2 : Rat) ^ (k - 1)) := by
  have hlist : ∀ (xs : List (Bits f)),
      (((xs.map (binInt k)).sum : Rat) * (2 : Rat) ^ k -
        (xs.map (fun x => x.toRat?.getD 0)).sum).abs ≤
        (xs.length : Rat) * (2 : Rat) ^ (k - 1) := by
    intro xs; induction xs with
    | nil => simp; grind [Rat.abs]
    | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.intCast_add, Rat.add_mul,
        Rat.natCast_add]
      have hterm : ((binInt k x : Rat) * (2 : Rat) ^ k - x.toRat?.getD 0).abs ≤
          (2 : Rat) ^ (k - 1) := by
        cases htr : x.toRat? with
        | none =>
          simp only [binInt, htr, Option.getD_none, Rat.intCast_zero, Rat.zero_mul, Rat.sub_self]
          have := rat_zpow_pos (k - 1); grind [Rat.abs]
        | some q =>
          simp only [binInt, htr, Option.getD_some]; have := rnd_serr q k; grind [Rat.abs]
      have : ((1 : Nat) : Rat) = 1 := rfl; rw [this]; grind [Rat.abs]
  refine reproSum_mono t _ _ (fun _ ⟨sr, hr⟩ => ⟨sr, _, hr, ?_⟩)
    (reproSum_exact_lattice hmb hlo hhi hm t hleaves hbound)
  rw [RedTree.sumInt_eq_leaves_sum]; exact hlist t.leaves

/-! ## Part 3: Concrete `F32` Non-Associativity Separation Witness -/

/-- `F32` bit pattern for `1.0f` (`0x3f800000`). -/
def f32One : F32 := packBits Format.binary32 false (BitVec.ofNat 8 127) (BitVec.ofNat 23 0)
/-- `F32` bit pattern for `2^(-24)` (`0x33800000`, half an ULP at `1.0f`). -/
def f32HalfUlp : F32 := packBits Format.binary32 false (BitVec.ofNat 8 103) (BitVec.ofNat 23 0)
/-- `F32` bit pattern for `1.0f + 2^(-23)` (`0x3f800001`). -/
def f32OnePlusUlp : F32 := packBits Format.binary32 false (BitVec.ofNat 8 127) (BitVec.ofNat 23 1)

/-- **Concrete `F32` Non-Associativity Separation Witness (`RNEPortaFloat`)**:
for `a = 1.0f`, `b = c = 2^(-24)`, `((a + b) + c) = 1.0f` whereas `(a + (b + c)) = 1.0f + 2^(-23)`
with `r₁ ≠ r₂`. -/
theorem rne_add_not_associative_f32 :
    evalAddRNE (.node (.node (.leaf f32One) (.leaf f32HalfUlp)) (.leaf f32HalfUlp)) fun r₁ =>
    evalAddRNE (.node (.leaf f32One) (.node (.leaf f32HalfUlp) (.leaf f32HalfUlp))) fun r₂ =>
      r₁ = f32One ∧ r₂ = f32OnePlusUlp ∧ r₁ ≠ r₂ := by
  have hpack : ∀ e m : Nat, e ≠ 0 → e < 255 → m < 2 ^ 23 →
      (packNorm Format.binary32 false e m).val =
        .fin false (((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - 127 - 23)) :=
    fun _ _ h0 h1 h2 => by
      simpa [Format.binary32, Format.exponentBias] using
        packNorm_val (f := Format.binary32) false h0 h1 h2
  have ha : f32One.val = .fin false 1 := by
    rw [show f32One = packNorm Format.binary32 false 127 0 from rfl,
      hpack _ _ (by decide) (by decide) (by decide)]; congr 1; rw [Nat.add_zero, rat_pow2_mul]; simp
  have hb : f32HalfUlp.val = .fin false ((2 : Rat) ^ (-24 : Int)) := by
    rw [show f32HalfUlp = packNorm Format.binary32 false 103 0 from rfl,
      hpack _ _ (by decide) (by decide) (by decide)]; congr 1; rw [Nat.add_zero, rat_pow2_mul]; rfl
  have hbc : f32OnePlusUlp.val = .fin false (1 + (2 : Rat) ^ (-23 : Int)) := by
    rw [show f32OnePlusUlp = packNorm Format.binary32 false 127 1 from rfl,
      hpack _ _ (by decide) (by decide) (by decide)]
    congr 1; rw [Rat.natCast_add, Rat.add_mul, rat_pow2_mul]; simp
  have h24 := rat_zpow_pos (-24)
  have h23 : (2 : Rat) ^ (-23 : Int) = 2 * (2 : Rat) ^ (-24 : Int) := by
    simpa [show (-24 : Int) + 1 = -23 by omega] using zpow_succ (-24)
  have hab : ∀ zs, Rounds Format.binary32 (1 + (2 : Rat) ^ (-24 : Int)) zs f32One := fun zs => by
    unfold Rounds; rw [ha]
    have hno : ¬ Overflows Format.binary32 (1 + (2 : Rat) ^ (-24 : Int)) := not_ovf <| by
      have := representable_abs_le_maxFinite (f := Format.binary32) (q := 2)
        (by simpa using (lattice_rep (f := Format.binary32) (e := 0) (by decide) (by decide)
          (n := 2) (by decide)))
      have : (2 : Rat) ^ (-24 : Int) ≤ 1 := by
        simpa using rat_zpow_mono (e1 := -24) (e2 := 0) (by omega)
      grind [Rat.abs]
    refine ⟨by unfold signRNE; grind, hno, fun y hy => ?_⟩
    have heven : f32One.mant.toNat % 2 = 0 := by
      unfold f32One; rw [(packBits_fields Format.binary32 false _ _).2.2]; simp
    by_cases hyl : y ≤ 1
    · exact ⟨by grind [Rat.abs], fun _ _ => heven⟩
    · obtain ⟨m, rfl⟩ := rep_ge_mul (k := -23) hy
        (by simpa [Format.binary32] using Rat.le_of_lt (show 1 < y by grind))
      have hm_ge : (1 : Rat) + (2 : Rat) ^ (-23 : Int) ≤ (m : Rat) * (2 : Rat) ^ (-23 : Int) := by
        have hgt : 2 ^ 23 + 1 ≤ m :=
          if h : 2 ^ 23 < m then h
          else by
            have h1 := Rat.mul_le_mul_of_nonneg_right
              (Rat.natCast_le_natCast.mpr (show m ≤ 2 ^ 23 by omega))
              (Rat.le_of_lt (rat_zpow_pos (-23)))
            rw [rat_pow2_mul, show ((23 : Nat) : Int) + -23 = 0 by omega, Rat.zpow_zero] at h1
            grind
        have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hgt)
          (Rat.le_of_lt (rat_zpow_pos (-23)))
        rwa [Rat.natCast_add, Rat.add_mul, rat_pow2_mul, show ((23 : Nat) : Int) + -23 = 0 by omega,
          Rat.zpow_zero, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at h1
      exact ⟨by grind [Rat.abs], fun _ _ => heven⟩
  simp only [evalAddRNE, RNEPortaFloat.add, RNEPortaFloat.realize]
  rw [ha, hb]; dsimp only [Val.add]
  intro s1 hs1; rw [rounds_uniq hs1 (hab _), ha]; dsimp only [Val.add]
  intro r1 hr1; have hr1_eq : r1 = f32One := rounds_uniq hr1 (hab _)
  rw [show (2 : Rat) ^ (-24 : Int) + (2 : Rat) ^ (-24 : Int) =
    ((1 : Int) : Rat) * (2 : Rat) ^ (-23 : Int) by rw [Rat.intCast_one, Rat.one_mul, h23]; grind]
  intro s2 hs2
  rw [rl_rep_exact (lattice_rep (f := Format.binary32) (e := -23) (by decide) (by decide)
    (n := 1) (by decide)) none s2 hs2]; dsimp only [Val.add]
  rw [Rat.intCast_one, Rat.one_mul]
  intro r2 hr2
  have hr2_val := rl_rep_exact ⟨f32OnePlusUlp, by simp [Bits.toRat?, hbc]⟩ _ r2 hr2
  have hr2_eq : r2 = f32OnePlusUlp :=
    bits_toRat?_inj_of_ne_zero (q := 1 + (2 : Rat) ^ (-23 : Int))
      (by have := rat_zpow_pos (-23); grind)
      (by simp [Bits.toRat?, hr2_val]) (by simp [Bits.toRat?, hbc])
  exact ⟨hr1_eq, hr2_eq, by rw [hr1_eq, hr2_eq]; decide⟩

end ReproSum

end
