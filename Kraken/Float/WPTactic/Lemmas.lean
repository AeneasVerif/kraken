module

public import Init.Grind.Homo
public import Init.GrindInstances
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetFlushFloat

@[expose] public section

/-!
# WPTactic.Lemmas: Monad-Free WP Monotonicity, Single-Step, and Scaled-Integer Hoare Rules

Monad-free rules across the rounded models (`NondetNormalFloat`, `NondetFloat`,
`NondetFlushFloat`) plus scaled-integer (`Rep`, `Bnd`, faithful carry) rules.
-/

namespace WPTactic

open NondetFloatCore

/-! ## Layer 1: Core & Rounded-Model Monotonicity and Single-Step Rules -/

theorem wp_ite_mono {c : Prop} [Decidable c] {p1 p2 q1 q2 : Prop}
    (h1 : p1 → q1) (h2 : p2 → q2) : (if c then p1 else p2) → (if c then q1 else q2) := by
  split <;> assumption

private theorem intRound_mono {rnd : IntRnd} {signed : Bool} {w : Nat} {q : Rat}
    {Q Q' : BitVec w → Prop} (h : ∀ r, Q r → Q' r)
    (hq : ∀ t, rnd q t → if InRange signed w t then Q (.ofInt w t) else ∀ r, Q r) :
    ∀ t, rnd q t → if InRange signed w t then Q' (.ofInt w t) else ∀ r, Q' r := fun t ht => by
  have h1 := hq t ht; by_cases hr : InRange signed w t <;> simp only [hr, ↓reduceIte] at h1 ⊢
  · exact h _ h1
  · exact fun r => h r (h1 r)

section Layer1
variable {f : Format} {idl : Ideal} {rnd : IntRnd} {signed : Bool} {w : Nat}
  {p : CmpPred} {a b c x y z : Bits f} {q : Rat}
  {sa sb sx sy sz : Bool} {qa qb qx qy qz : Rat} {Q Q' : Bits f → Prop}

section CoreMono
variable (h : ∀ r, Q r → Q' r)
include h
theorem qnan_mono : qnan Q → qnan Q' := fun hq r hr => h r (hq r hr)
theorem neg_mono : neg a Q → neg a Q' := h a.neg
theorem abs_mono : abs a Q → abs a Q' := h a.abs
theorem copysign_mono : copysign x y Q → copysign x y Q' := h (x.copysign y)
end CoreMono

theorem neg_step (h : Q a.neg) : neg a Q := h
theorem abs_step (h : Q a.abs) : abs a Q := h
theorem copysign_step (h : Q (x.copysign y)) : copysign x y Q := h

set_option hygiene false in
local macro "defRealizeMono%" : command => `(
  theorem realize_mono (h : ∀ r, Q r → Q' r) : realize f idl Q → realize f idl Q' := by
    cases idl with
    | nan => exact qnan_mono h | inf _ => exact h _
    | fin _ _ => exact fun hq r hr => h r (hq r hr)
    | sqrt _ => exact fun hq r hr => h r (hq r hr))

set_option hygiene false in
local macro "defArithMono%" r1:ident r2:ident r3:ident : command => `(
  theorem add_mono (h : ∀ r, Q r → Q' r) : add a b Q → add a b Q' := $r2 h
  theorem sub_mono (h : ∀ r, Q r → Q' r) : sub a b Q → sub a b Q' := $r2 h
  theorem mul_mono (h : ∀ r, Q r → Q' r) : mul a b Q → mul a b Q' := $r2 h
  theorem div_mono (h : ∀ r, Q r → Q' r) : div a b Q → div a b Q' := $r2 h
  theorem sqrt_mono (h : ∀ r, Q r → Q' r) : sqrt a Q → sqrt a Q' := $r1 h
  theorem fma_mono (h : ∀ r, Q r → Q' r) : fma x y z Q → fma x y z Q' := $r3 h
  theorem ofRat_mono (h : ∀ r, Q r → Q' r) : ofRat q Q → ofRat q Q' := realize_mono h)

set_option hygiene false in
local macro "defCmpMono%" cmpP:term:max cmpPredP:term:max : command => `(
  theorem compare_mono {Q Q' : Option Ordering → Prop} (h : ∀ c, Q c → Q' c) :
      compare a b Q → compare a b Q' := $cmpP
  theorem cmpPred_mono {Q Q' : Bool → Prop} (h : ∀ c, Q c → Q' c) :
      cmpPred p a b Q → cmpPred p a b Q' := $cmpPredP)

set_option hygiene false in
local macro "defNormSteps%" r1:ident r2:ident r3:ident : command => `(
  theorem add_of_normVal? (ha : a.normVal? = some (.fin sa qa)) (hb : b.normVal? = some (.fin sb qb))
      (h : ∀ r, Rounds f (qa + qb) (if sa = sb then some sa else none) r → Q r) : add a b Q := $r2 (op := Val.add) ha hb h
  theorem mul_of_normVal? (ha : a.normVal? = some (.fin sa qa)) (hb : b.normVal? = some (.fin sb qb))
      (h : ∀ r, Rounds f (qa * qb) (some (sa ^^ sb)) r → Q r) : mul a b Q := $r2 (op := fun u v => u.mul v) ha hb h
  theorem div_of_normVal? (ha : a.normVal? = some (.fin sa qa)) (hb : b.normVal? = some (.fin sb qb)) (hqb : qb ≠ 0)
      (h : ∀ r, Rounds f (qa / qb) (some (sa ^^ sb)) r → Q r) : div a b Q :=
    $r2 (op := fun u v => u.div v) ha hb (by simpa [Val.div, Val.exact, realize, hqb] using h)
  theorem sqrt_of_normVal? (ha : a.normVal? = some (.fin false qa)) (hqa : qa ≠ 0)
      (h : ∀ r, SqrtRounds f qa r → Q r) : sqrt a Q :=
    $r1 (op := Val.sqrt) ha (by simpa [Val.sqrt, realize, hqa] using h)
  theorem fma_of_normVal? (hx : x.normVal? = some (.fin sx qx)) (hy : y.normVal? = some (.fin sy qy))
      (hz : z.normVal? = some (.fin sz qz))
      (h : ∀ r, Rounds f (qx * qy + qz) (if (sx ^^ sy) = sz then some (sx ^^ sy) else none) r → Q r) :
      fma x y z Q := $r3 (op := fun u v w => (u.mul v).add w) hx hy hz h)

/-! ### `NondetNormalFloat` -/
namespace Normal
open NondetNormalFloat

defRealizeMono%
theorem round1_mono {dst : Format} {op : Val → Ideal} {a : Bits f} {Q Q' : Bits dst → Prop}
    (h : ∀ r, Q r → Q' r) : round1 op a Q → round1 op a Q' := fun hq va hva => realize_mono h (hq va hva)
theorem round2_mono {op : Val → Val → Ideal} {a b : Bits f} {Q Q' : Bits f → Prop}
    (h : ∀ r, Q r → Q' r) : round2 op a b Q → round2 op a b Q' := fun hq va vb hva hvb => realize_mono h (hq va vb hva hvb)
theorem round3_mono {op : Val → Val → Val → Ideal} {a b c : Bits f} {Q Q' : Bits f → Prop}
    (h : ∀ r, Q r → Q' r) : round3 op a b c Q → round3 op a b c Q' := fun hq va vb vc hva hvb hvc => realize_mono h (hq va vb vc hva hvb hvc)
defArithMono% round1_mono round2_mono round3_mono
theorem convert_mono {src dst : Format} {a : Bits src} {Q Q' : Bits dst → Prop} (h : ∀ r, Q r → Q' r) :
    convert a Q → convert a Q' := round1_mono h
defCmpMono% (fun hq va vb hva hvb => h _ (hq va vb hva hvb)) (compare_mono fun c => h (p.holds c))

theorem toIntBy_mono {Q Q' : BitVec w → Prop} (h : ∀ r, Q r → Q' r) :
    toIntBy rnd signed w a Q → toIntBy rnd signed w a Q' := fun hq va hva => by
  cases va with
  | fin _ _ => exact intRound_mono h (hq _ hva)
  | nan | inf _ => exact fun r => h r (hq _ hva r)

theorem inVal_iff_of_normVal? {u v : Val} (ha : a.normVal? = some u) : InVal a v ↔ v = u := by
  simp [InVal, ha]
theorem normVal?_of_toNormalRat? (ha : a.toNormalRat? = some q) : ∃ s, a.normVal? = some (.fin s q) := by
  grind [Bits.toNormalRat?]

theorem round1_of_normVal? {dst : Format} {op : Val → Ideal} {a : Bits f} {va : Val}
    {Q : Bits dst → Prop} (ha : a.normVal? = some va) (h : realize dst (op va) Q) :
    round1 op a Q := fun _ hva => (inVal_iff_of_normVal? ha).mp hva ▸ h
theorem round2_of_normVal? {op : Val → Val → Ideal} {a b : Bits f} {va vb : Val}
    {Q : Bits f → Prop} (ha : a.normVal? = some va) (hb : b.normVal? = some vb)
    (h : realize f (op va vb) Q) : round2 op a b Q :=
  fun _ _ hva hvb => (inVal_iff_of_normVal? ha).mp hva ▸ (inVal_iff_of_normVal? hb).mp hvb ▸ h
theorem round3_of_normVal? {op : Val → Val → Val → Ideal} {a b c : Bits f}
    {va vb vc : Val} {Q : Bits f → Prop}
    (ha : a.normVal? = some va) (hb : b.normVal? = some vb) (hc : c.normVal? = some vc)
    (h : realize f (op va vb vc) Q) : round3 op a b c Q :=
  fun _ _ _ hva hvb hvc =>
    (inVal_iff_of_normVal? ha).mp hva ▸ (inVal_iff_of_normVal? hb).mp hvb ▸ (inVal_iff_of_normVal? hc).mp hvc ▸ h

defNormSteps% round1_of_normVal? round2_of_normVal? round3_of_normVal?

theorem ofRat_step (h : ∀ r, Rounds f q (some false) r → Q r) : ofRat q Q := h
theorem compare_of_normVal? {va vb : Val} {Q : Option Ordering → Prop}
    (ha : a.normVal? = some va) (hb : b.normVal? = some vb) (h : Q (va.cmp vb)) : compare a b Q :=
  fun _ _ hva hvb => (inVal_iff_of_normVal? ha).mp hva ▸ (inVal_iff_of_normVal? hb).mp hvb ▸ h
theorem cmpPred_of_normVal? {va vb : Val} {Q : Bool → Prop}
    (ha : a.normVal? = some va) (hb : b.normVal? = some vb) (h : Q (p.holds (va.cmp vb))) :
    cmpPred p a b Q := compare_of_normVal? ha hb h

end Normal

/-! ### `NondetFloat` -/
namespace Full
open NondetFloat

defRealizeMono%
defArithMono% realize_mono realize_mono realize_mono
theorem convert_mono {src dst : Format} {a : Bits src} {Q Q' : Bits dst → Prop} (h : ∀ r, Q r → Q' r) :
    convert a Q → convert a Q' := realize_mono h
defCmpMono% (h _) (h _)

theorem toIntBy_mono {Q Q' : BitVec w → Prop} (h : ∀ r, Q r → Q' r) :
    toIntBy rnd signed w a Q → toIntBy rnd signed w a Q' := by
  unfold toIntBy; cases a.toRat? with
  | none => exact fun hq r => h r (hq r)
  | some _ => exact intRound_mono h

theorem val_of_toRat? (ha : a.toRat? = some q) : ∃ s, a.val = .fin s q := by grind [Bits.toRat?]

theorem add_of_val (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (h : ∀ r, Rounds f (qa + qb) (if sa = sb then some sa else none) r → Q r) : add a b Q := by
  unfold add; rw [ha, hb]; exact h
theorem mul_of_val (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb)
    (h : ∀ r, Rounds f (qa * qb) (some (sa ^^ sb)) r → Q r) : mul a b Q := by
  unfold mul; rw [ha, hb]; exact h
theorem div_of_val (ha : a.val = .fin sa qa) (hb : b.val = .fin sb qb) (hqb : qb ≠ 0)
    (h : ∀ r, Rounds f (qa / qb) (some (sa ^^ sb)) r → Q r) : div a b Q := by
  unfold div; rw [ha, hb]; simpa [Val.div, Val.exact, realize, hqb] using h
theorem sqrt_of_val (ha : a.val = .fin false qa) (hqa : qa ≠ 0)
    (h : ∀ r, SqrtRounds f qa r → Q r) : sqrt a Q := by
  unfold sqrt; rw [ha]; simpa [Val.sqrt, realize, hqa] using h
theorem fma_of_val (hx : x.val = .fin sx qx) (hy : y.val = .fin sy qy) (hz : z.val = .fin sz qz)
    (h : ∀ r, Rounds f (qx * qy + qz) (if (sx ^^ sy) = sz then some (sx ^^ sy) else none) r → Q r) :
    fma x y z Q := by unfold fma; rw [hx, hy, hz]; exact h
theorem ofRat_step (h : ∀ r, Rounds f q (some false) r → Q r) : ofRat q Q := h

end Full

/-! ### `NondetFlushFloat` -/
namespace Flush
open NondetFlushFloat

defRealizeMono%
defArithMono% realize_mono realize_mono realize_mono
defCmpMono% (h _) (h _)

theorem toIntBy_mono {Q Q' : BitVec w → Prop} (h : ∀ r, Q r → Q' r) :
    toIntBy rnd signed w a Q → toIntBy rnd signed w a Q' := by
  unfold toIntBy; cases flushVal a with
  | fin _ _ => exact intRound_mono h
  | nan | inf _ => exact fun hq r => h r (hq r)

theorem flushVal_of_normVal? {u : Val} (ha : a.normVal? = some u) : flushVal a = u := by
  simp [flushVal, ha]

private theorem r1 {op : Val → Ideal} {va : Val} (ha : a.normVal? = some va) (h : realize f (op va) Q) :
    realize f (op (flushVal a)) Q := flushVal_of_normVal? ha ▸ h
private theorem r2 {op : Val → Val → Ideal} {va vb : Val} (ha : a.normVal? = some va) (hb : b.normVal? = some vb)
    (h : realize f (op va vb) Q) : realize f (op (flushVal a) (flushVal b)) Q :=
  flushVal_of_normVal? ha ▸ flushVal_of_normVal? hb ▸ h
private theorem r3 {op : Val → Val → Val → Ideal} {va vb vc : Val} (hx : x.normVal? = some va)
    (hy : y.normVal? = some vb) (hz : z.normVal? = some vc) (h : realize f (op va vb vc) Q) :
    realize f (op (flushVal x) (flushVal y) (flushVal z)) Q :=
  flushVal_of_normVal? hx ▸ flushVal_of_normVal? hy ▸ flushVal_of_normVal? hz ▸ h

defNormSteps% r1 r2 r3

end Flush
end Layer1

/-! ## Layer 3: Format-Parametric Scaled-Integer `Rep`, `Bnd`, & Faithful-Carry Rules -/

section ScaledInt
open NondetNormalFloat

abbrev fp64 : Format := Float.Model.Format.binary64
abbrev fp80 : Format := { mantissaBitsWithoutImplicit := 63, exponentBits := 15 }
abbrev fpConst (f : Format) (m e : Int) : WP (Bits f) := ofRat ((m : Rat) * (2 : Rat) ^ e)
def Rep (f : Format) (e m : Int) (x : Bits f) : Prop := x.toNormalRat? = some ((m : Rat) * (2 : Rat) ^ e)
def Bnd (B m : Int) : Prop := -B ≤ m ∧ m ≤ B

@[grind hom] theorem bnd_iff (B m : Int) : Bnd B m ↔ -B ≤ m ∧ m ≤ B := Iff.rfl

section BndLemmas
variable {A B a b c m q : Int}

theorem bnd_mono (h : Bnd A m) (hle : A ≤ B) : Bnd B m := by grind
theorem bnd_add (ha : Bnd A a) (hb : Bnd B b) : Bnd (A + B) (a + b) := by grind
theorem bnd_sub (ha : Bnd A a) (hb : Bnd B b) : Bnd (A + B) (a - b) := by grind
theorem bnd_mul (ha : Bnd A a) (hb : Bnd B b) : Bnd (A * B) (a * b) := by
  have := Int.natAbs_mul a b
  have := Nat.mul_le_mul (show a.natAbs ≤ A.toNat by grind) (show b.natAbs ≤ B.toNat by grind)
  grind
theorem bnd_mul_pos_right (ha : Bnd A a) (hc : 0 ≤ c) : Bnd (A * c) (a * c) := bnd_mul ha (by grind)
theorem bnd_carry_q {d : Nat} (hm : Bnd A m) (hr : Bnd ((2 : Int) ^ d - 1) (m - q * (2 : Int) ^ d)) :
    Bnd ((A + (2 : Int) ^ d - 1) / (2 : Int) ^ d) q := by
  have h (x : Int) := @Int.le_ediv_of_mul_le x (A + (2 : Int) ^ d - 1) ((2 : Int) ^ d) (Int.pow_pos (by decide))
  have := h (-q); have := h q; grind
theorem bnd_cast {B1 B2 m : Int} (hB : B1 = B2) : Bnd B1 m → Bnd B2 m := (hB ▸ ·)
theorem bnd_lit (m : Int) : Bnd (m.natAbs : Int) m := by grind

end BndLemmas

private theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
private theorem rat_zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b
private theorem rat_natCast_pow2 (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by
  simp [Rat.zpow_natCast]
private theorem rat_shift (m b : Int) (a : Nat) :
    (m : Rat) * 2 ^ (b + a) = ((m * 2 ^ a : Int) : Rat) * 2 ^ b := by
  rw [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat, ← Rat.zpow_natCast, Rat.mul_assoc, ← rat_zpow_add, Int.add_comm]
private theorem mul_zpow_le {a b e : Int} : (a : Rat) * 2 ^ e ≤ (b : Rat) * 2 ^ e ↔ a ≤ b :=
  ⟨fun h => Rat.intCast_le_intCast.mp (Rat.le_of_mul_le_mul_right h (rat_zpow_pos e)),
   fun h => Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt (rat_zpow_pos e))⟩
private theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  rw [show e2 = e1 + (e2 - e1).toNat by omega, rat_zpow_add, ← rat_natCast_pow2]
  simpa using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := (e2 - e1).toNat)))
    (Rat.le_of_lt (rat_zpow_pos e1))
private theorem two_pow_expBits (f : Format) : 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  have := f.he; have := Nat.one_le_two_pow (n := f.exponentBits - 1)
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
    rw [← Nat.pow_add 2 1, show 1 + (f.exponentBits - 1) = f.exponentBits by omega]
  unfold Float.Model.Format.exponentBias; omega

private theorem bits_mask_extract {f : Format} (a b : Bits f)
    (h : ∀ i, i + 1 < f.numBits → b.raw.getLsbD i = a.raw.getLsbD i) :
    b.exp = a.exp ∧ b.mant = a.mant ∧ 0 < f.numBits := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hx {s l : Nat} (_ : s + l < f.numBits) : b.raw.extractLsb' s l = a.raw.extractLsb' s l := by
    ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, h (s + i) (by omega)]
  exact ⟨hx (by omega), hx (by omega), by omega⟩

theorem bits_neg_toNormalRat? {f : Format} {a : Bits f} {q : Rat}
    (h : a.toNormalRat? = some q) : a.neg.toNormalRat? = some (-q) := by
  have ⟨_, _, hpos⟩ := bits_mask_extract a a.neg fun i hi => by
    simp [Bits.neg, Bits.signMask, BitVec.getLsbD_intMin]; grind
  have : a.neg.sign = !a.sign := by
    simp [Bits.neg, Bits.sign, Bits.signMask, BitVec.msb_xor, BitVec.msb_intMin, hpos]
  grind [Bits.toNormalRat?, Bits.normVal?]

theorem bits_abs_toNormalRat? {f : Format} {a : Bits f} {q : Rat}
    (h : a.toNormalRat? = some q) : a.abs.toNormalRat? = some q.abs := by
  have ⟨_, _, hpos⟩ := bits_mask_extract a a.abs fun i hi => by
    simp [Bits.abs, Bits.signMask, BitVec.getLsbD_intMin]; grind
  have : a.abs.sign = false := by
    simp [Bits.abs, Bits.sign, Bits.signMask, BitVec.msb_and, BitVec.msb_not, BitVec.msb_intMin, hpos]
  have : (0 : Rat) ≤ ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
      (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))
  grind [Bits.toNormalRat?, Bits.normVal?, Rat.abs]

theorem normalRep_int_zpow (f : Format) (m e : Int)
    (hm : Bnd ((2 : Int) ^ f.mantissaBits) m)
    (he1 : emin f ≤ e) (he2 : e + f.mantissaBits ≤ emax f) :
    NormalRep f ((m : Rat) * (2 : Rat) ^ e) := by
  open Float.Model.UnpackedFloat in
  by_cases hm0 : m = 0
  · exact ⟨⟨0⟩, by simp [hm0, Bits.toNormalRat?, Bits.normVal?, Bits.exp, Bits.mant,
      unpackExponent, unpackMantissa, Nat.ne_zero_of_lt f.he]⟩
  suffices hpos : NormalRep f ((m.natAbs : Rat) * (2 : Rat) ^ e) by
    obtain ⟨a, ha⟩ := hpos
    by_cases hlt : m < 0
    · exact ⟨a.neg, by rw [bits_neg_toNormalRat? ha, ← Rat.neg_mul, ← Rat.intCast_natCast,
        ← Rat.intCast_neg, show -(m.natAbs : Int) = m by omega]⟩
    · exact ⟨a, by rwa [← Rat.intCast_natCast, show (m.natAbs : Int) = m by omega] at ha⟩
  let p0 := f.mantissaBitsWithoutImplicit; have hp0 : f.mantissaBitsWithoutImplicit = p0 := rfl
  have hexp := two_pow_expBits f; have hmb : f.mantissaBits = 1 + p0 := rfl
  simp only [emin, emax] at he1 he2; generalize hn_eq : m.natAbs = n
  have hn_le : n ≤ 2 ^ f.mantissaBits := by
    have : ((2 ^ f.mantissaBits : Nat) : Int) = (2 : Int) ^ f.mantissaBits := by simp
    grind
  let k := n.log2
  have ⟨sig, hlo, hhi, hmul, hk_le⟩ :
      ∃ sig, 2 ^ p0 ≤ sig ∧ sig < 2 * 2 ^ p0 ∧ sig * 2 ^ k = n * 2 ^ p0 ∧ k ≤ f.mantissaBits := by
    by_cases htop : n = 2 ^ f.mantissaBits
    · have := Nat.one_le_two_pow (n := p0)
      exact ⟨2 ^ p0, by omega, by omega, by simp [k, htop, Nat.mul_comm], by simp [k, htop]⟩
    · have hkp : k < f.mantissaBits := (Nat.log2_lt (by omega)).mpr (by omega)
      let sh := p0 - k
      have hpow : 2 ^ k * 2 ^ sh = 2 ^ p0 := by rw [← Nat.pow_add, show k + sh = p0 by omega]
      refine ⟨n * 2 ^ sh, hpow ▸ Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega)), ?_,
        by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ sh), hpow], by omega⟩
      have := Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k))
        (Nat.one_le_two_pow (n := sh))
      rw [Nat.pow_succ', Nat.mul_assoc, hpow] at this; exact this
  let eNat := (e + k + f.exponentBias).toNat; let mant := sig - 2 ^ p0
  let raw := packComponents f .positive (.ofNat _ eNat) (.ofNat _ mant)
  have hmsb : raw.msb = false := by simp [raw, packComponents, BitVec.msb_append, Sign.toBitVec]
  have hsig : (sig : Rat) * (2 : Rat) ^ (k : Int) = (n : Rat) * (2 : Rat) ^ (p0 : Int) := by
    simpa [Rat.zpow_natCast] using congrArg (Nat.cast : Nat → Rat) hmul
  have hadd : (2 : Rat) ^ p0 + mant = sig := by
    simpa using congrArg (Nat.cast : Nat → Rat) (show 2 ^ p0 + mant = sig by omega)
  refine ⟨⟨raw⟩, ?_⟩
  simp [Bits.toNormalRat?, Bits.normVal?, Bits.sign, Bits.exp, Bits.mant, raw, hmsb, hp0,
    BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj,
    Nat.mod_eq_of_lt (show eNat < 2 ^ f.exponentBits by omega),
    Nat.mod_eq_of_lt (show mant < 2 ^ p0 by omega),
    show eNat ≠ 2 ^ f.exponentBits - 1 by omega, show eNat ≠ 0 by omega]
  rw [hadd, show (eNat : Int) - f.exponentBias - p0 = (k : Int) + (e - p0) by omega,
    rat_zpow_add, ← Rat.mul_assoc, hsig, Rat.mul_assoc, ← rat_zpow_add, show (p0 : Int) + (e - p0) = e by omega]

private theorem normalRep_bounds {f : Format} {q : Rat} (h : NormalRep f q) :
    (-maxFinite f ≤ q ∧ q ≤ maxFinite f) ∧ (q = 0 ∨ minNormal f ≤ q ∨ q ≤ -minNormal f) := by
  obtain ⟨a, ha⟩ := h
  have : (0 : Rat) < minNormal f := rat_zpow_pos _
  have : (0 : Rat) ≤ maxFinite f := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))
  have hle {x y : Nat} {u v : Int} (hxy : x ≤ y) (huv : u ≤ v) :
      (x : Rat) * (2 : Rat) ^ u ≤ (y : Rat) * (2 : Rat) ^ v :=
    Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hxy) (Rat.le_of_lt (rat_zpow_pos _)))
      (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono huv) Rat.natCast_nonneg)
  let p0 := f.mantissaBitsWithoutImplicit
  let mag : Rat := ((2 ^ p0 + a.mant.toNat : Nat) : Rat) *
    (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - p0)
  have hnb (h1 : a.exp ≠ -1#_) (h2 : a.exp ≠ 0#_) : minNormal f ≤ mag ∧ mag ≤ maxFinite f := by
    simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] at h1 h2
    have := two_pow_expBits f; have := a.exp.isLt; have : a.mant.toNat < 2 ^ p0 := a.mant.isLt
    have : 2 ^ f.mantissaBits = 2 * 2 ^ p0 := by
      simpa [Float.Model.Format.mantissaBits, p0] using Nat.pow_add 2 1 p0
    refine ⟨?_, by unfold maxFinite emax; exact hle (by omega) (by omega)⟩
    rw [show minNormal f = ((2 ^ p0 : Nat) : Rat) * (2 : Rat) ^ ((1 : Int) - f.exponentBias - p0) by
      unfold minNormal emin; rw [rat_natCast_pow2, ← rat_zpow_add]; congr 1; omega]
    exact hle (by omega) (by omega)
  grind [Bits.toNormalRat?, Bits.normVal?]

theorem rounds_exact {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hq : NormalRep f q) (hr : Rounds f q zs r) : r.toNormalRat? = some q := by
  have := normalRep_bounds hq; grind [Rounds, Bits.toNormalRat?, BracketsOn]

private theorem inVal_of_toNormalRat? {f : Format} {a : Bits f} {q : Rat} {v : Val}
    (ha : a.toNormalRat? = some q) (hv : InVal a v) : ∃ s, v = .fin s q := by
  grind [Bits.toNormalRat?, InVal]

local macro "exactWP%" f:term:max e:term:max m:term:max Q:term:max w:term : term =>
  `(Bnd (2 ^ ($f).mantissaBits) $m → emin $f ≤ $e → $e + ($f).mantissaBits ≤ emax $f →
    (∀ r, Rep $f $e $m r → $Q r) → $w)

section ExactWP
variable {f : Format} {e e1 e2 ex ey k m m' m1 m2 mx my mlo q : Int} {d : Nat}
  {x y s lo alpha : Bits f} {Q : Bits f → Prop}

private theorem wp_of_rounds {q : Rat} {zs : Option Bool}
    (hq : q = (m : Rat) * 2 ^ e) : exactWP% f e m Q (∀ r, Rounds f q zs r → Q r) :=
  fun hm h1 h2 hQ r hr => hQ r (rounds_exact (normalRep_int_zpow _ _ _ hm h1 h2) (hq ▸ hr))

theorem wp_ofRat (e m : Int) {Q : Bits f → Prop} : exactWP% f e m Q (ofRat ((m : Rat) * 2 ^ e) Q) := wp_of_rounds rfl

theorem wp_mul : Rep f ex mx x → Rep f ey my y → exactWP% f (ex + ey) (mx * my) Q (mul x y Q) :=
  fun hx hy hm h1 h2 hQ _ _ hvx hvy => by
    obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hx hvx; obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hy hvy
    exact wp_of_rounds (by rw [rat_zpow_add, Rat.intCast_mul]; grind) hm h1 h2 hQ

theorem wp_neg (hx : Rep f e m x) (hQ : ∀ r, Rep f e (-m) r → Q r) : NondetFloatCore.neg x Q :=
  hQ x.neg (by rw [Rep, bits_neg_toNormalRat? hx, Rat.intCast_neg, Rat.neg_mul])

theorem rep_shift_down (d : Nat) (hx : Rep f (e + d) m x) : Rep f e (m * 2 ^ d) x := by
  rw [Rep, hx, rat_shift]
theorem rep_shift_up (d : Nat) (hx : Rep f e m x) (heq : m = m' * 2 ^ d) : Rep f (e + d) m' x := by
  rw [Rep, hx, heq, ← rat_shift]

theorem wp_add_eq : Rep f e mx x → Rep f e my y → exactWP% f e (mx + my) Q (add x y Q) :=
  fun hx hy hm h1 h2 hQ _ _ hvx hvy => by
    obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hx hvx; obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hy hvy
    exact wp_of_rounds (by rw [Rat.intCast_add]; grind) hm h1 h2 hQ
theorem wp_add_shl : Rep f (e + d) mx x → Rep f e my y → exactWP% f e (mx * 2 ^ d + my) Q (add x y Q) :=
  fun hx => wp_add_eq (rep_shift_down d hx)
theorem wp_add_shr : Rep f e mx x → Rep f (e + d) my y → exactWP% f e (mx + my * 2 ^ d) Q (add x y Q) :=
  fun hx hy => wp_add_eq hx (rep_shift_down d hy)
theorem wp_sub_eq : Rep f e mx x → Rep f e my y → exactWP% f e (mx - my) Q (sub x y Q) :=
  fun hx hy hm h1 h2 hQ => wp_add_eq hx (wp_neg hy fun _ => id)
    (Int.sub_eq_add_neg ▸ hm) h1 h2 fun r hr => hQ r (Int.sub_eq_add_neg.symm ▸ hr)
theorem wp_sub_shl : Rep f (e + d) mx x → Rep f e my y → exactWP% f e (mx * 2 ^ d - my) Q (sub x y Q) :=
  fun hx => wp_sub_eq (rep_shift_down d hx)
theorem wp_sub_shr : Rep f e mx x → Rep f (e + d) my y → exactWP% f e (mx - my * 2 ^ d) Q (sub x y Q) :=
  fun hx hy => wp_sub_eq hx (rep_shift_down d hy)

theorem wp_convert {src dst : Format} {e m : Int} {x : Bits src} {Q : Bits dst → Prop} :
    Rep src e m x → exactWP% dst e m Q (convert x Q) :=
  fun hx hm h1 h2 hQ _ hvx => by
    obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hx hvx; exact wp_of_rounds rfl hm h1 h2 hQ

local macro "alphaWP%" f:term:max e:term:max mlo:term:max d:term:max Q:term:max w:term : term =>
  `(Bnd (2 ^ ($d + ($f).mantissaBits - 2) - 1) $mlo → emin $f ≤ $e + $d → $e + $d + ($f).mantissaBits ≤ emax $f →
    (∀ (q : Int) (s : Bits $f), Bnd (2 ^ $d - 1) ($mlo - q * 2 ^ $d) →
      Rep $f ($e + $d) (3 * 2 ^ (($f).mantissaBits - 2) + q) s → $Q s) → $w)

theorem wp_round_alpha : 2 ≤ f.mantissaBits → Rep f e mlo lo → Rep f (e + d + f.mantissaBits - 2) 3 alpha →
    alphaWP% f e mlo d Q (add lo alpha Q) := by
  intro hp hlo hα hmlo he1 he2 hQ _ _ hvlo hval
  obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hlo hvlo; obtain ⟨_, rfl⟩ := inVal_of_toNormalRat? hα hval
  intro r hr
  let p0 := f.mantissaBitsWithoutImplicit; let p2 := f.mantissaBits - 2
  let k : Int := e + d; let M : Int := 3 * 2 ^ p2; let D : Int := 2 ^ d; let qlo := mlo / D
  have hmb : f.mantissaBits = p0 + 1 := Nat.add_comm ..
  have hD : (0 : Int) < D := Int.pow_pos (by decide)
  have : (2 : Int) ^ (d + f.mantissaBits - 2) = D * 2 ^ p2 := (by omega : d + f.mantissaBits - 2 = d + p2) ▸ Int.pow_add ..
  have : (2 : Int) ^ p0 = 2 ^ p2 * 2 := (by omega : p0 = p2 + 1) ▸ Int.pow_succ ..
  have : (2 : Int) ^ f.mantissaBits = 2 ^ p0 * 2 := hmb ▸ Int.pow_succ ..
  have : qlo * D ≤ mlo := Int.ediv_mul_le mlo (Int.ne_of_gt hD)
  have : mlo < (qlo + 1) * D := Int.lt_ediv_add_one_mul_self mlo hD
  have : -(2 ^ p2) ≤ qlo := (Int.le_ediv_iff_mul_le hD).mpr (by grind)
  have : qlo < 2 ^ p2 := (Int.ediv_lt_iff_lt_mul hD).mpr (by grind)
  let y (i : Int) : Rat := ((M + i : Int) : Rat) * 2 ^ k
  have hy (i : Int) : (((M + i) * D : Int) : Rat) * 2 ^ e = y i := (rat_shift ..).symm
  have hr1 : NormalRep f (y qlo) := normalRep_int_zpow _ _ _ (by grind) he1 he2
  have hr2 : NormalRep f (y (qlo + 1)) := normalRep_int_zpow _ _ _ (by grind) he1 he2
  rw [show e + d + f.mantissaBits - 2 = k + p2 by omega, rat_shift, rat_shift, ← Rat.add_mul, ← Rat.intCast_add] at hr
  let x : Rat := ((mlo + M * D : Int) : Rat) * 2 ^ e
  have hle1 : y qlo ≤ x := hy qlo ▸ mul_zpow_le.mpr (by grind)
  have hle2 : x ≤ y (qlo + 1) := hy (qlo + 1) ▸ mul_zpow_le.mpr (by grind)
  have h2p0 : (2 : Rat) ^ (k + p0) ≤ y qlo := by
    rw [rat_zpow_add, ← rat_natCast_pow2, ← Rat.intCast_natCast, Rat.mul_comm]; exact mul_zpow_le.mpr (by grind)
  have : minNormal f ≤ y qlo := Rat.le_trans (rat_zpow_mono (by omega)) h2p0
  have := (normalRep_bounds hr2).1.2; have : (0 : Rat) < minNormal f := rat_zpow_pos _
  simp only [Rounds] at hr; split at hr
  · exact hr.elim
  · grind
  · next s rv heq =>
    have hs : s = false := hr.1.2.1 (by grind)
    have hlo_rv := (hr.2 _ hr1).1 hle1; have hrv_hi := (hr.2 _ hr2).2 hle2
    have hnv : rv = ((2 ^ p0 + r.mant.toNat : Nat) : Rat) * 2 ^ ((r.exp.toNat : Int) - f.exponentBias - p0) := by
      grind [Bits.normVal?]
    let E : Int := r.exp.toNat - f.exponentBias
    have : ¬ E + 1 ≤ k + p0 := fun _ => by
      have hlt := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr
        (show 2 ^ p0 + r.mant.toNat < 2 ^ (p0 + 1) by have : r.mant.toNat < 2 ^ p0 := r.mant.isLt; rw [Nat.pow_succ]; omega))
        (rat_zpow_pos (E - p0))
      rw [rat_natCast_pow2, ← rat_zpow_add] at hlt
      have := rat_zpow_mono (by omega : (p0 + 1 : Nat) + (E - p0) ≤ k + p0); grind
    let n : Int := (2 ^ p0 + r.mant.toNat : Nat) * 2 ^ (E - p0 - k).toNat
    have hmag : rv = (n : Rat) * 2 ^ k := by
      rw [hnv, show (r.exp.toNat : Int) - f.exponentBias - p0 = k + (E - p0 - k).toNat by omega,
        ← Rat.intCast_natCast, rat_shift]
    have hn1 := mul_zpow_le.mp (hmag ▸ hlo_rv); have hn2 := mul_zpow_le.mp (hmag ▸ hrv_hi)
    refine hQ (n - M) r ?_ ?_
    · show Bnd (D - 1) (mlo - (n - M) * D)
      have : (qlo + 1) * D = qlo * D + D := by grind
      rcases (by omega : n - M = qlo ∨ n - M = qlo + 1) with hq | hq <;> rw [hq]
      · exact ⟨by omega, by omega⟩
      · have : mlo - qlo * D ≠ 0 := fun _ => by
          have := mul_zpow_le.mp (hmag ▸ (hr.2 _ hr1).2 (hy qlo ▸ mul_zpow_le.mpr (by grind)))
          omega
        exact ⟨by omega, by omega⟩
    · simp only [Rep, Bits.toNormalRat?, heq, hmag]; congr 3; dsimp only [M, p2]; omega
  · grind

theorem wp_round_alpha_left {alpha lo : Bits f} {Q : Bits f → Prop} :
    2 ≤ f.mantissaBits → Rep f (e + d + f.mantissaBits - 2) 3 alpha → Rep f e mlo lo →
    alphaWP% f e mlo d Q (add alpha lo Q) :=
  fun hp hα hlo hm h1 h2 hQ va vb hva hvb =>
    (show va.add vb = vb.add va by cases va <;> cases vb <;> simp [Val.add] <;> grind) ▸
      wp_round_alpha hp hlo hα hm h1 h2 hQ vb va hvb hva

theorem wp_sub_alpha_cancel : 2 ≤ f.mantissaBits → Rep f k (3 * 2 ^ (f.mantissaBits - 2) + q) s →
    Rep f (k + f.mantissaBits - 2) 3 alpha → exactWP% f k q Q (sub s alpha Q) :=
  fun hp hs hα hq h1 h2 hQ =>
    wp_sub_eq (Int.add_comm _ q ▸ hs)
      (rep_shift_down (f.mantissaBits - 2) ((by omega : k + f.mantissaBits - 2 = k + (f.mantissaBits - 2 : Nat)) ▸ hα))
      ((Int.add_sub_cancel q _).symm ▸ hq) h1 h2 fun r hr => hQ r (Int.add_sub_cancel q _ ▸ hr)

theorem rep_cast_exp (he : e1 = e2) : Rep f e1 m x → Rep f e2 m x := (he ▸ ·)
theorem rep_eq (hx : Rep f e m1 x) (hm : m1 = m2) : Rep f e m2 x := hm ▸ hx

end ExactWP
end ScaledInt
end WPTactic
