/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetMaybeFlushFloat.Lemmas

namespace NondetMaybeFlushFloat

open Float.Model hiding inf
open UnpackedFloat hiding zero
open NondetFloatCore hiding Format
open NondetFloatCore.Bits (toRat? val zero inf signMask sign exp mant isQNaN)

@[expose] public section

inductive Piece (f : Format) where
  | point (b : Bits f)
  | qnan
  | interval (sign : Bool) (lo hi : Rat)
  | sqrtInterval (x : Rat)
  deriving DecidableEq

section
variable {f : Format}

abbrev Piece.round (s : Bool) (q : Rat) : Piece f := .interval s q q

def Piece.Mem : Piece f → Bits f → Prop
  | .point b, r => r = b
  | .qnan, r => r.isQNaN = true
  | .interval s lo hi, r => ∃ rv : Rat, r.val = .fin s rv ∧ Brackets f (· ≤ lo) (hi ≤ ·) rv
  | .sqrtInterval x, r =>
      ∃ rv : Rat, r.val = .fin false rv ∧
        Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv

def Piece.wp : Piece f → WP (Bits f)
  | .point b, Q => Q b
  | .qnan, Q => NondetFloatCore.qnan Q
  | .interval s lo hi, Q =>
      ∀ (r : Bits f) (rv : Rat), r.val = .fin s rv → Brackets f (· ≤ lo) (hi ≤ ·) rv → Q r
  | .sqrtInterval x, Q =>
      ∀ (r : Bits f) (rv : Rat), r.val = .fin false rv →
        Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv → Q r

def Piece.abs : Piece f → Piece f
  | .point b => if b.isNaN then .qnan else .point b.abs
  | .qnan => .qnan
  | .interval s lo hi => if s then .interval false (-hi) (-lo) else .interval false lo hi
  | .sqrtInterval x => .sqrtInterval x

def Pieces.wp : List (Piece f) → WP (Bits f)
  | [], _ => True
  | [p], Q => p.wp Q
  | p :: ps, Q => p.wp Q ∧ Pieces.wp ps Q

end

def realizePieces (f : Format) : Ideal → List (Piece f)
  | .nan => [.qnan]
  | .inf s => [.point (inf f s)]
  | .fin q zs =>
      if q = 0 then
        match zs with
        | some s => [.point (zero f s)]
        | none => [.point (zero f false), .point (zero f true)]
      else
        let s := decide (q < 0)
        .round s q ::
          if maxFinite f < q.abs then [.point (inf f s)]
          else if q.abs < minNormal f then [.point (zero f s)]
          else []
  | .sqrt x =>
      .sqrtInterval x ::
        if x < minNormal f * minNormal f then [.point (zero f false)] else []

def realizeRangePieces (f : Format) (s : Bool) (lo hi : Rat) : List (Piece f) :=
  .interval s lo hi ::
    ((if lo < -maxFinite f ∨ maxFinite f < hi then [.point (inf f s)] else []) ++
     (if -minNormal f < hi ∧ lo < minNormal f then [.point (zero f s)] else []))

def withDAZ {α : Type} (hasSub : Bool) (k : Bool → List α) : List α :=
  if hasSub then k false ++ k true else k false

def withDAZ1 {src : Format} {α : Type} (a : Bits src) (k : Bits src → List α) : List α :=
  withDAZ a.isSubnormal fun d => k (a.flush d)

def withDAZ2 {f : Format} {α : Type} (a b : Bits f) (k : Bits f → Bits f → List α) : List α :=
  withDAZ (a.isSubnormal || b.isSubnormal) fun d => k (a.flush d) (b.flush d)

def withDAZ3 {f : Format} {α : Type} (a b c : Bits f)
    (k : Bits f → Bits f → Bits f → List α) : List α :=
  withDAZ (a.isSubnormal || b.isSubnormal || c.isSubnormal) fun d =>
    k (a.flush d) (b.flush d) (c.flush d)

section CorePieces
variable {f : Format}

def round1Pieces {dst : Format} (op : Val → Ideal) (a : Bits f) : List (Piece dst) :=
  withDAZ1 a fun a => realizePieces dst (op a.val)

def round2Pieces (op : Val → Val → Ideal) (a b : Bits f) : List (Piece f) :=
  withDAZ2 a b fun a b => realizePieces f (op a.val b.val)

def round3Pieces (op : Val → Val → Val → Ideal) (a b c : Bits f) : List (Piece f) :=
  withDAZ3 a b c fun a b c => realizePieces f (op a.val b.val c.val)

def addPieces (a b : Bits f) : List (Piece f) := round2Pieces Val.add a b
abbrev subPieces (a b : Bits f) : List (Piece f) := addPieces a b.neg
def mulPieces (a b : Bits f) : List (Piece f) := round2Pieces (fun x y => x.mul y) a b
abbrev nmulPieces (a b : Bits f) : List (Piece f) := mulPieces a.neg b
def divPieces (a b : Bits f) : List (Piece f) := round2Pieces (fun x y => x.div y) a b
def sqrtPieces (a : Bits f) : List (Piece f) := round1Pieces Val.sqrt a
def fmaPieces (x y z : Bits f) : List (Piece f) :=
  round3Pieces (fun a b c => (a.mul b).add c) x y z
def convertPieces {src : Format} (dst : Format) (a : Bits src) : List (Piece dst) :=
  round1Pieces (dst := dst) Val.exact a

def negPieces (a : Bits f) : List (Piece f) := [.point a.neg]
def absPieces (a : Bits f) : List (Piece f) := [.point a.abs]
def copysignPieces (x y : Bits f) : List (Piece f) := [.point (x.copysign y)]
def ofRatPieces (f : Format) (q : Rat) : List (Piece f) := realizePieces f (.fin q (some false))
abbrev ofIntPieces (f : Format) (n : Int) : List (Piece f) := ofRatPieces f n

def selPieces (key : Bits f → Bits f) (max : Bool) (a b : Bits f) : List (Piece f) :=
  match (key a).val.cmp (key b).val with
  | some .lt => [.point (if max then b else a)]
  | some .gt => [.point (if max then a else b)]
  | _ => [.point a, .point b]

def minMaxPieces (max : Bool) (key : Bits f → Bits f) (a b : Bits f) : List (Piece f) :=
  withDAZ2 a b fun a b => if a.isNaN || b.isNaN then [.qnan] else selPieces key max a b

def minMaxNumPieces (max : Bool) (key : Bits f → Bits f) (a b : Bits f) : List (Piece f) :=
  withDAZ2 a b fun a b =>
    if a.isNaN && b.isNaN then [.qnan]
    else if a.isNaN then if a.isSNaN then [.point b, .qnan] else [.point b]
    else if b.isNaN then if b.isSNaN then [.point a, .qnan] else [.point a]
    else selPieces key max a b

def minMaxSSEPieces (max : Bool) (a b : Bits f) : List (Piece f) :=
  withDAZ2 a b fun a b =>
    [.point (if a.val.cmp b.val == some (if max then .gt else .lt) then a else b)]

def toIntOptList (lo hi : Int) (a : Bits f) : List (Option Int) :=
  withDAZ1 a fun a =>
    [match a.toRat? with
     | none => none
     | some q => let t := ratTrunc q; if lo ≤ t ∧ t ≤ hi then some t else none]

def compareList (a b : Bits f) : List (Option Ordering) :=
  withDAZ2 a b fun a b => [a.val.cmp b.val]

def cmpPredList (p : CmpPred) (a b : Bits f) : List Bool :=
  (compareList a b).map p.holds

end CorePieces

namespace IntRnd
def dynList (q : Rat) : List Int := [q.floor, q.ceil]
def truncList (q : Rat) : List Int := [ratTrunc q]
def floorList (q : Rat) : List Int := [q.floor]
def ceilList (q : Rat) : List Int := [q.ceil]
def tiesAwayList (q : Rat) : List Int :=
  [if 0 ≤ q then (q + 1 / 2).floor else (q - 1 / 2).ceil]
def tiesEvenList (q : Rat) : List Int :=
  let n := (q + 1 / 2).floor
  [if (n : Rat) = q + 1 / 2 ∧ n % 2 = 1 then n - 1 else n]
end IntRnd

section ExtraPieces
variable {f : Format}

def mulxPieces (a b : Bits f) : List (Piece f) := round2Pieces (fun x y => x.mulx y) a b
def recpsPieces (a b : Bits f) : List (Piece f) :=
  round2Pieces (fun x y => (Val.fin false 2).add (x.mul0 y)) a.neg b
def rsqrtsPieces (a b : Bits f) : List (Piece f) :=
  round2Pieces (fun x y => (Val.fin false (3 / 2)).add ((x.mul0 y).scale (1 / 2))) a.neg b
def scaleBPieces (n : Int) (a : Bits f) : List (Piece f) :=
  round1Pieces (fun x => x.scale ((2 : Rat) ^ n)) a
abbrev ofFixedPieces (f : Format) (n : Int) (fbits : Nat) : List (Piece f) :=
  ofRatPieces f ((n : Rat) * (2 : Rat) ^ (-(fbits : Int)))

def abdPieces (a b : Bits f) : List (Piece f) := (subPieces a b).map Piece.abs
def xorsignPieces (x y : Bits f) : List (Piece f) := [.point (x.xorsign y)]
def negAFPPieces (a : Bits f) : List (Piece f) :=
  if a.isNaN then [.point a.neg, .point a] else [.point a.neg]
def absAFPPieces (a : Bits f) : List (Piece f) :=
  if a.isNaN then [.point a.abs, .point a] else [.point a.abs]

def recipEstPieces (err : Rat) (a : Bits f) : List (Piece f) :=
  withDAZ1 a fun a =>
    match (Val.fin false 1).div a.val with
    | .fin s q =>
        if q = 0 then [.point (zero f s)]
        else if q < 0 then realizeRangePieces f s ((1 + err) * q) (min 0 ((1 - err) * q))
        else realizeRangePieces f s (max 0 ((1 - err) * q)) ((1 + err) * q)
    | v => realizePieces f v

def rsqrtEstZeroPieces (a : Bits f) : List (Piece f) :=
  withDAZ1 a fun a =>
    match a.val with
    | .nan | .inf true => [.qnan]
    | .inf false => [.point (zero f false)]
    | .fin s q =>
        if q = 0 then [.point (inf f s)]
        else if s then [.qnan]
        else
          let x := 1 / q
          realizePieces f (.sqrt x) ++
            (if maxFinite f * maxFinite f < x then [.point (inf f false)] else [])

def roundToIntPieces (cand : Rat → List Int) (k : Nat) (a : Bits f) : List (Piece f) :=
  withDAZ1 a fun a =>
    match a.val with
    | .nan => [.qnan]
    | .inf s => [.point (inf f s)]
    | .fin s q =>
        (cand (q * (2 : Rat) ^ k)).flatMap fun (t : Int) =>
          realizePieces f (.fin ((t : Rat) * (2 : Rat) ^ (-(k : Int))) (some s))

end ExtraPieces

end

public section

deriving instance Repr for Piece

theorem WP.allows_iff_of_wp_iff {α : Type} {w₁ w₂ : WP α}
    (h : ∀ Q, w₁ Q ↔ w₂ Q) (r : α) : w₁.Allows r ↔ w₂.Allows r :=
  forall_congr' fun Q => imp_congr_left (h Q)

section
variable {f : Format}

@[simp] theorem Piece.wp_point (b : Bits f) (Q : Bits f → Prop) :
    (Piece.point b).wp Q = Q b := rfl

@[simp] theorem Piece.wp_qnan (Q : Bits f → Prop) :
    (Piece.qnan (f := f)).wp Q = NondetFloatCore.qnan Q := rfl

@[simp] theorem Piece.wp_interval (s : Bool) (lo hi : Rat) (Q : Bits f → Prop) :
    (Piece.interval s lo hi).wp Q =
      ∀ (r : Bits f) (rv : Rat), r.val = .fin s rv → Brackets f (· ≤ lo) (hi ≤ ·) rv → Q r := rfl

@[simp] theorem Piece.wp_sqrtInterval (x : Rat) (Q : Bits f → Prop) :
    (Piece.sqrtInterval x).wp Q =
      ∀ (r : Bits f) (rv : Rat), r.val = .fin false rv →
        Brackets f (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv → Q r := rfl

theorem Piece.wp_iff_mem (p : Piece f) (Q : Bits f → Prop) :
    p.wp Q ↔ ∀ r, p.Mem r → Q r := by
  cases p <;> simp [Piece.Mem, NondetFloatCore.qnan]

@[simp] theorem Pieces.wp_nil (Q : Bits f → Prop) :
    Pieces.wp (f := f) [] Q ↔ True := Iff.rfl

@[simp] theorem Pieces.wp_singleton (p : Piece f) (Q : Bits f → Prop) :
    Pieces.wp [p] Q ↔ p.wp Q := Iff.rfl

@[simp] theorem Pieces.wp_cons (p : Piece f) (ps : List (Piece f)) (Q : Bits f → Prop) :
    Pieces.wp (p :: ps) Q ↔ p.wp Q ∧ Pieces.wp ps Q := by
  cases ps <;> simp [Pieces.wp]

@[simp] theorem Pieces.wp_append (ps qs : List (Piece f)) (Q : Bits f → Prop) :
    Pieces.wp (ps ++ qs) Q ↔ Pieces.wp ps Q ∧ Pieces.wp qs Q := by
  induction ps <;> simp [*, and_assoc]

@[simp] theorem Pieces.wp_ite {c : Prop} [Decidable c]
    (ps qs : List (Piece f)) (Q : Bits f → Prop) :
    Pieces.wp (if c then ps else qs) Q ↔ if c then Pieces.wp ps Q else Pieces.wp qs Q := by
  split <;> rfl

@[simp] theorem Pieces.wp_ite_nil {c : Prop} [Decidable c]
    (ps : List (Piece f)) (Q : Bits f → Prop) :
    Pieces.wp (if c then ps else []) Q ↔ (c → Pieces.wp ps Q) := by
  split <;> simp [*]

theorem Pieces.wp_iff_mem (ps : List (Piece f)) (Q : Bits f → Prop) :
    Pieces.wp ps Q ↔ ∀ p ∈ ps, ∀ r, p.Mem r → Q r := by
  induction ps <;> simp [Piece.wp_iff_mem, *]

theorem Pieces.allows_iff (ps : List (Piece f)) (r : Bits f) :
    (Pieces.wp ps).Allows r ↔ ∃ p ∈ ps, p.Mem r :=
  ⟨fun h => h (fun x => ∃ p ∈ ps, p.Mem x) ((Pieces.wp_iff_mem ps _).mpr fun p hp _ hx => ⟨p, hp, hx⟩),
   fun ⟨p, hp, hr⟩ Q hQ => (Pieces.wp_iff_mem ps Q).mp hQ p hp r hr⟩

theorem Pieces.wp_withDAZ {hasSub : Bool} {k : Bool → List (Piece f)}
    {Q : Bits f → Prop} (h : hasSub = false → k true = k false) :
    (∀ d : Bool, Pieces.wp (k d) Q) ↔ Pieces.wp (withDAZ hasSub k) Q := by
  cases hasSub <;> simp [withDAZ, Bool.forall_bool, *]

theorem Pieces.wp_withDAZ2 (a b : Bits f) (k : Bits f → Bits f → List (Piece f))
    (Q : Bits f → Prop) :
    (∀ d : Bool, Pieces.wp (k (a.flush d) (b.flush d)) Q) ↔ Pieces.wp (withDAZ2 a b k) Q :=
  wp_withDAZ fun h => by simp_all [Bits.flush_of_not_subnormal]

theorem Pieces.wp_withDAZ3 (a b c : Bits f)
    (k : Bits f → Bits f → Bits f → List (Piece f)) (Q : Bits f → Prop) :
    (∀ d : Bool, Pieces.wp (k (a.flush d) (b.flush d) (c.flush d)) Q) ↔
      Pieces.wp (withDAZ3 a b c k) Q :=
  wp_withDAZ fun h => by simp_all [Bits.flush_of_not_subnormal]

end

@[simp] theorem Pieces.wp_flatMap {α : Type} {f : Format} (xs : List α) (g : α → List (Piece f))
    (Q : Bits f → Prop) :
    Pieces.wp (xs.flatMap g) Q ↔ ∀ x ∈ xs, Pieces.wp (g x) Q := by
  induction xs <;> simp [*]

theorem Pieces.wp_withDAZ1 {src dst : Format} (a : Bits src) (k : Bits src → List (Piece dst))
    (Q : Bits dst → Prop) :
    (∀ d : Bool, Pieces.wp (k (a.flush d)) Q) ↔ Pieces.wp (withDAZ1 a k) Q :=
  wp_withDAZ fun h => by simp [Bits.flush_of_not_subnormal h]

private theorem zpow_pos (e : Int) : (0 : Rat) < 2 ^ e :=
  Rat.zpow_pos (by decide)

private theorem minNormal_le_maxFinite (f : Format) : minNormal f ≤ maxFinite f := by
  have := f.hm; have := f.he
  have : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by omega)
  have : 1 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.one_lt_two_pow (by omega)
  have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  have hmin : minNormal f = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) *
      2 ^ (emin f - f.mantissaBitsWithoutImplicit) := by
    rw [minNormal, Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]
    congr 1; omega
  let k := (emax f - emin f).toNat
  have hpow : (2 : Rat) ^ (emin f - f.mantissaBitsWithoutImplicit) ≤
      2 ^ (emax f - f.mantissaBitsWithoutImplicit) := by
    rw [show emax f - (f.mantissaBitsWithoutImplicit : Int) =
      emin f - f.mantissaBitsWithoutImplicit + k by
        dsimp only [k]; unfold emin emax Format.exponentBias; omega,
      Rat.zpow_add (by decide), Rat.zpow_natCast]
    simpa using Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))) (Rat.le_of_lt (zpow_pos _))
  rw [hmin, maxFinite]
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (Rat.le_of_lt (zpow_pos _)))
    (Rat.mul_le_mul_of_nonneg_left hpow Rat.natCast_nonneg)

private theorem bits_ext_fields {f : Format} {a b : Bits f}
    (hs : a.sign = b.sign) (he : a.exp = b.exp) (hm : a.mant = b.mant) : a = b := by
  rcases a with ⟨ar⟩; rcases b with ⟨br⟩; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  by_cases h1 : i < f.mantissaBitsWithoutImplicit
  · simpa [mant, unpackMantissa, h1] using congrArg (·.getLsbD i) hm
  · by_cases h2 : i < f.exponentBits + f.mantissaBitsWithoutImplicit
    · have := congrArg (·.getLsbD (i - f.mantissaBitsWithoutImplicit)) he
      simp only [exp, unpackExponent, BitVec.getLsbD_extractLsb',
        show i - f.mantissaBitsWithoutImplicit < f.exponentBits by omega, decide_true,
        Bool.true_and, show f.mantissaBitsWithoutImplicit + (i - f.mantissaBitsWithoutImplicit) = i by omega] at this
      exact this
    · have : i = f.numBits - 1 := by omega
      subst this; simpa [sign, BitVec.msb_eq_getLsbD_last] using hs

private theorem signMask_msb (f : Format) : (signMask f).raw.msb = true := by
  have := f.he; simp [signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin, Format.numBits]; omega

private theorem signMask_low {f : Format} {i : Nat}
    (hi : i < f.exponentBits + f.mantissaBitsWithoutImplicit) :
    (signMask f).raw.getLsbD i = false := by
  simp [signMask, BitVec.getLsbD_intMin, Format.numBits]; omega

private theorem bits_exp_mant_of_low {f : Format} {a b : Bits f}
    (h : ∀ i < f.exponentBits + f.mantissaBitsWithoutImplicit, a.raw.getLsbD i = b.raw.getLsbD i) :
    a.exp = b.exp ∧ a.mant = b.mant :=
  ⟨by ext i hi; simp [exp, unpackExponent]; exact h _ (by omega),
   by ext i hi; simp [mant, unpackMantissa]; exact h _ (by omega)⟩

private theorem bits_zero_fields (f : Format) (s : Bool) :
    (zero f s).sign = s ∧ (zero f s).exp = 0#_ ∧ (zero f s).mant = 0#_ :=
  ⟨by cases s <;> simp [sign, zero, signMask_msb],
   by have ⟨he, hm⟩ := bits_exp_mant_of_low (a := zero f s) (b := ⟨0⟩)
        (fun i hi => by cases s <;> simp [zero, signMask_low hi])
      exact ⟨by simpa [exp, unpackExponent] using he, by simpa [mant, unpackMantissa] using hm⟩⟩

private theorem bits_inf_fields (f : Format) (s : Bool) :
    (inf f s).sign = s ∧ (inf f s).exp = -1#_ ∧ (inf f s).mant = 0#_ :=
  ⟨by have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
      simp only [sign, inf, packedInfinity, packComponents, BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_append, show ¬(f.numBits - 1 < f.mantissaBitsWithoutImplicit) by omega,
        show ¬(f.numBits - 1 - f.mantissaBitsWithoutImplicit < f.exponentBits) by omega,
        show f.numBits - 1 - f.mantissaBitsWithoutImplicit - f.exponentBits = 0 by omega, ↓reduceIte]
      cases s <;> decide,
   by simp [exp, inf, packedInfinity], by simp [mant, inf, packedInfinity]⟩

private theorem bits_neg_fields {f : Format} (a : Bits f) :
    a.neg.sign = !a.sign ∧ a.neg.exp = a.exp ∧ a.neg.mant = a.mant :=
  ⟨by simp [sign, NondetFloatCore.Bits.neg, signMask_msb],
   bits_exp_mant_of_low fun i hi => by simp [NondetFloatCore.Bits.neg, signMask_low hi]⟩

private theorem bits_abs_fields {f : Format} (a : Bits f) :
    a.abs.sign = false ∧ a.abs.exp = a.exp ∧ a.abs.mant = a.mant :=
  ⟨by simp [sign, NondetFloatCore.Bits.abs, signMask_msb],
   bits_exp_mant_of_low fun i hi => by
     simp only [NondetFloatCore.Bits.abs, BitVec.getLsbD_and, BitVec.getLsbD_not, signMask_low hi,
       show i < f.numBits by unfold Format.numBits; omega, decide_true, Bool.not_false, Bool.and_true]⟩

private theorem bits_val_zero (f : Format) (s : Bool) : (zero f s).val = .fin s 0 := by
  simpa [(bits_zero_fields f s).1] using Bits.toRat?_eq_some_iff.mp (Bits.toRat?_zero f s)

private theorem bits_val_inf (f : Format) (s : Bool) : (inf f s).val = .inf s := by
  simp [val, bits_inf_fields]

private theorem bits_val_eq_fin_zero_iff {f : Format} {r : Bits f} {s : Bool} :
    r.val = .fin s 0 ↔ r = zero f s := by
  refine ⟨fun hv => ?_, fun h => h ▸ bits_val_zero f s⟩
  have hs := Bits.val_sign_eq hv
  unfold val at hv; split at hv
  · split at hv <;> cases hv
  · simp only [Val.fin.injEq] at hv
    have hneg0 {x : Rat} : (if r.sign = true then -x else x) = 0 → x = 0 := by cases r.sign <;> grind
    have hm0 := hneg0 hv.2
    split at hm0
    · rename_i hexp
      have hnat := Rat.natCast_eq_zero_iff.mp <|
        (Rat.mul_eq_zero.mp hm0).resolve_right (Rat.ne_of_gt (zpow_pos _))
      exact bits_ext_fields (hs.trans (bits_zero_fields f s).1.symm)
        ((beq_iff_eq.mp hexp).trans (bits_zero_fields f s).2.1.symm)
        ((BitVec.eq_of_toNat_eq (by simpa using hnat)).trans (bits_zero_fields f s).2.2.symm)
    · have hnat := Rat.natCast_eq_zero_iff.mp <|
        (Rat.mul_eq_zero.mp hm0).resolve_right (Rat.ne_of_gt (zpow_pos _))
      have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega

private theorem bits_val_eq_inf_iff {f : Format} {r : Bits f} {s : Bool} :
    r.val = .inf s ↔ r = inf f s := by
  refine ⟨fun hv => ?_, fun h => h ▸ bits_val_inf f s⟩
  have hs := Bits.val_inf_sign_eq hv
  unfold val at hv; split at hv
  · split at hv
    · exact bits_ext_fields (hs.trans (bits_inf_fields f s).1.symm)
        ((beq_iff_eq.mp ‹_›).trans (bits_inf_fields f s).2.1.symm)
        ((beq_iff_eq.mp ‹_›).trans (bits_inf_fields f s).2.2.symm)
    · cases hv
  · cases hv

private theorem bits_val_of_same_fields {f : Format} {a b : Bits f} {s : Bool} {q : Rat}
    (he : b.exp = a.exp) (hm : b.mant = a.mant) (h : a.val = .fin s q) :
    b.val = .fin b.sign (if b.sign == s then q else -q) := by
  unfold val at h ⊢; split at h
  · split at h <;> cases h
  · rename_i hn; rw [he, hm]; simp only [hn, Val.fin.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; cases a.sign <;> cases b.sign <;> simp

private theorem bits_val_neg_fin {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.neg.val = .fin (!s) (-q) := by
  have ⟨hs, he, hm⟩ := bits_neg_fields a
  have h1 := bits_val_of_same_fields he hm h
  rw [hs, Bits.val_sign_eq h] at h1; cases s <;> simpa using h1

private theorem bits_isNaN_false_of_fin {f : Format} {r : Bits f} {s : Bool} {q : Rat}
    (h : r.val = .fin s q) : r.isNaN = false := by
  rw [Bool.eq_false_iff, ne_eq, Bits.isNaN_iff_val_eq_nan, h]; simp

private theorem representable_neg {f : Format} {q : Rat} (h : Representable f q) :
    Representable f (-q) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a.neg, Bits.toRat?_eq_some_iff.mpr (by
    simpa [(bits_neg_fields a).1] using bits_val_neg_fin (Bits.toRat?_eq_some_iff.mp ha))⟩

private theorem exists_isQNaN (f : Format) : ∃ r : Bits f, r.isQNaN = true := by
  let qm := BitVec.intMin f.mantissaBitsWithoutImplicit
  have hmsb : qm.msb = true := by
    have := f.hm; simp only [qm, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin]
    exact decide_eq_true (by omega)
  have hne : qm ≠ 0#_ := fun h => by have := congrArg BitVec.msb h; simp [hmsb] at this
  exact ⟨⟨packComponents f .positive (-1#_) qm⟩,
    by simp [isQNaN, NondetFloatCore.Bits.isNaN, exp, mant, hmsb, hne]⟩

private theorem forall_withDAZ {α : Type} {hasSub : Bool} {k : Bool → List α} {P : α → Prop}
    (h : hasSub = false → k true = k false) :
    (∀ d : Bool, ∀ x ∈ k d, P x) ↔ ∀ x ∈ withDAZ hasSub k, P x := by
  cases hasSub <;> simp [withDAZ, Bool.forall_bool, *] <;> grind

theorem qnan_iff_pieces {f : Format} (Q : Bits f → Prop) :
    qnan Q ↔ Pieces.wp [.qnan] Q := Iff.rfl

theorem realizeRange_iff_pieces {f : Format} {s : Bool} {lo hi : Rat}
    (hle : lo ≤ hi) (hs_sign : if s then hi ≤ 0 else 0 ≤ lo) (Q : Bits f → Prop) :
    (∀ e : Rat, lo ≤ e → e ≤ hi → realize f (.fin e (some s)) Q) ↔
      Pieces.wp (realizeRangePieces f s lo hi) Q := by
  have hsign {e : Rat} (h1 : lo ≤ e) (h2 : e ≤ hi) (s' : Bool) : SignOk e (some s) s' ↔ s' = s := by
    unfold SignOk; cases s <;> cases s' <;> simp_all <;> grind
  simp only [realize, realizeRangePieces, Pieces.wp_cons, Piece.wp_interval, Pieces.wp_append,
    Pieces.wp_ite_nil, Pieces.wp_nil, Piece.wp_point, and_true]
  constructor
  · intro h
    refine ⟨fun r rv hrv hbr => ?_, fun hov => ?_, fun hun => ?_⟩
    · have ⟨e, h1, h2, hbr_e⟩ : ∃ e : Rat, lo ≤ e ∧ e ≤ hi ∧ Brackets f (· ≤ e) (e ≤ ·) rv := by
        by_cases h1 : rv < lo
        · exact ⟨lo, Rat.le_refl, hle, fun y hy => ⟨(hbr y hy).1, fun _ => by grind⟩⟩
        · by_cases h2 : hi < rv
          · exact ⟨hi, hle, Rat.le_refl, fun y hy => ⟨fun _ => by grind, (hbr y hy).2⟩⟩
          · exact ⟨rv, by grind, by grind, fun _ _ => ⟨id, id⟩⟩
      exact h e h1 h2 r (by unfold Rounds; rw [hrv]; exact ⟨(hsign h1 h2 s).mpr rfl, Or.inl hbr_e⟩)
    · rcases hov with h' | h'
      · exact h lo Rat.le_refl hle (inf f s)
          (by unfold Rounds; rw [bits_val_inf]; exact ⟨(hsign Rat.le_refl hle s).mpr rfl, Or.inl h'⟩)
      · exact h hi hle Rat.le_refl (inf f s)
          (by unfold Rounds; rw [bits_val_inf]; exact ⟨(hsign hle Rat.le_refl s).mpr rfl, Or.inr h'⟩)
    · have : (0 : Rat) < minNormal f := zpow_pos (emin f)
      let e := if s then hi else lo
      have h1 : lo ≤ e := by cases s <;> simp [e, hle]
      have h2 : e ≤ hi := by cases s <;> simp [e, hle]
      exact h e h1 h2 (zero f s) (by
        unfold Rounds; rw [bits_val_zero]
        exact ⟨(hsign h1 h2 s).mpr rfl, Or.inr ⟨rfl, by cases s <;> simp [e] at hs_sign ⊢ <;> grind [Rat.abs]⟩⟩)
  · rintro ⟨hbr, hov, hun⟩ e h1 h2 r hr
    unfold Rounds at hr; cases hv : r.val <;> rw [hv] at hr
    · exact hr.elim
    · have hs' := (hsign h1 h2 _).mp hr.1; subst hs'
      rw [bits_val_eq_inf_iff.mp hv]; exact hov (by grind [hr.2])
    · have hs' := (hsign h1 h2 _).mp hr.1; subst hs'
      rcases hr.2 with hbr_e | ⟨rfl, _⟩
      · exact hbr r _ hv fun y hy =>
          ⟨fun h => (hbr_e y hy).1 (Rat.le_trans h h1), fun h => (hbr_e y hy).2 (Rat.le_trans h2 h)⟩
      · rw [bits_val_eq_fin_zero_iff.mp hv]; exact hun ⟨by grind [Rat.abs], by grind [Rat.abs]⟩

theorem realize_iff_pieces (f : Format) (ideal : Ideal) (Q : Bits f → Prop) :
    realize f ideal Q ↔ Pieces.wp (realizePieces f ideal) Q := by
  have hpt {q : Rat} {s : Bool} (hs : if s then q ≤ 0 else 0 ≤ q) :
      realize f (.fin q (some s)) Q ↔ Pieces.wp (realizeRangePieces f s q q) Q := by
    rw [← realizeRange_iff_pieces Rat.le_refl hs Q]
    exact ⟨fun h e h1 h2 => Rat.le_antisymm h2 h1 ▸ h, fun h => h q Rat.le_refl Rat.le_refl⟩
  have : (0 : Rat) < minNormal f := zpow_pos (emin f)
  have := minNormal_le_maxFinite f
  cases ideal with
  | nan | inf _ => rfl
  | sqrt x =>
    simp only [realize, realizePieces, SqrtRounds, Pieces.wp_cons, Piece.wp_sqrtInterval,
      Pieces.wp_ite_nil, Pieces.wp_nil, Piece.wp_point, and_true]
    exact ⟨fun h => ⟨fun r rv hrv hbr => h r ⟨rv, hrv, Or.inl hbr⟩,
             fun hlt => h _ ⟨0, bits_val_zero f false, Or.inr ⟨rfl, hlt⟩⟩⟩,
           fun ⟨hbr, hftz⟩ r ⟨rv, hrv, hcase⟩ => hcase.elim (hbr r rv hrv) fun ⟨h0, hlt⟩ =>
             bits_val_eq_fin_zero_iff.mp (h0 ▸ hrv) ▸ hftz hlt⟩
  | fin q zs =>
    unfold realizePieces
    by_cases hq0 : q = 0
    · subst hq0; simp only [↓reduceIte]
      have hrep0 : Representable f 0 := ⟨zero f false, Bits.toRat?_zero f false⟩
      have h0 (s : Bool) : realize f (.fin 0 (some s)) Q ↔ Q (zero f s) :=
        ⟨fun h => h _ (by unfold Rounds; rw [bits_val_zero]; exact ⟨by simp [SignOk], Or.inr ⟨rfl, by simpa [Rat.abs]⟩⟩),
         fun hQ r hr => by
           have hs := (Rounds.signOk hr).2.2 rfl s rfl
           have hrv := Bits.toRat?_eq_some_iff.mp (Rounds.exact hrep0 (Or.inl rfl) hr)
           rw [hs] at hrv; rwa [bits_val_eq_fin_zero_iff.mp hrv]⟩
      cases zs with
      | some s => simpa using h0 s
      | none =>
        simp only [Pieces.wp_cons, Pieces.wp_nil, Piece.wp_point, and_true]
        refine ⟨fun h => ⟨(h0 false).mp fun _ hr => h _ (Rounds.weaken_zs hr),
                           (h0 true).mp fun _ hr => h _ (Rounds.weaken_zs hr)⟩,
                fun ⟨hF, hT⟩ r hr => ?_⟩
        rw [bits_val_eq_fin_zero_iff.mp (Bits.toRat?_eq_some_iff.mp (Rounds.exact hrep0 (Or.inl rfl) hr))]
        cases r.sign <;> assumption
    · simp only [hq0, ↓reduceIte]
      have hzs : realize f (.fin q zs) Q ↔ realize f (.fin q (some (decide (q < 0)))) Q :=
        forall_congr' fun r => imp_congr_left <| by
          unfold Rounds; cases r.val <;> simp [RoundsVal, SignOk, hq0]
      rw [hzs, hpt (by by_cases h : q < 0 <;> simp [h] <;> grind)]
      unfold realizeRangePieces
      have h1 : (q < -maxFinite f ∨ maxFinite f < q) ↔ maxFinite f < q.abs := by grind [Rat.abs]
      have h2 : (-minNormal f < q ∧ q < minNormal f) ↔ q.abs < minNormal f := by grind [Rat.abs]
      by_cases hov : maxFinite f < q.abs
      · simp [h1, h2, hov, show ¬ q.abs < minNormal f by grind]
      · by_cases hun : q.abs < minNormal f <;> simp [h1, h2, hov, hun]

theorem round1_iff_pieces {src dst : Format} (op : Val → Ideal) (a : Bits src)
    (Q : Bits dst → Prop) :
    round1 (dst := dst) op a Q ↔ Pieces.wp (round1Pieces (dst := dst) op a) Q := by
  unfold round1 fl1 round1Pieces; rw [← Pieces.wp_withDAZ1]
  exact forall_congr' fun _ => realize_iff_pieces dst _ Q

theorem convert_iff_pieces {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) :
    convert (dst := dst) a Q ↔ Pieces.wp (convertPieces dst a) Q :=
  round1_iff_pieces Val.exact a Q

namespace IntRnd
open NondetFloatCore.IntRnd (dyn trunc floor ceil tiesAway tiesEven)

theorem dyn_iff_mem (q : Rat) (t : Int) : dyn q t ↔ t ∈ dynList q := by simp [dyn, dynList]
theorem trunc_iff_mem (q : Rat) (t : Int) : trunc q t ↔ t ∈ truncList q := by simp [trunc, truncList]
theorem floor_iff_mem (q : Rat) (t : Int) : floor q t ↔ t ∈ floorList q := by simp [floor, floorList]
theorem ceil_iff_mem (q : Rat) (t : Int) : ceil q t ↔ t ∈ ceilList q := by simp [ceil, ceilList]
theorem tiesAway_iff_mem (q : Rat) (t : Int) : tiesAway q t ↔ t ∈ tiesAwayList q := by simp [tiesAway, tiesAwayList]
theorem tiesEven_iff_mem (q : Rat) (t : Int) : tiesEven q t ↔ t ∈ tiesEvenList q := by simp [tiesEven, tiesEvenList]

end IntRnd

section
variable {f : Format}

theorem round2_iff_pieces (op : Val → Val → Ideal) (a b : Bits f) (Q : Bits f → Prop) :
    round2 op a b Q ↔ Pieces.wp (round2Pieces op a b) Q := by
  unfold round2 fl2 round2Pieces; rw [← Pieces.wp_withDAZ2]
  exact forall_congr' fun _ => realize_iff_pieces f _ Q

theorem round3_iff_pieces (op : Val → Val → Val → Ideal) (a b c : Bits f) (Q : Bits f → Prop) :
    round3 op a b c Q ↔ Pieces.wp (round3Pieces op a b c) Q := by
  unfold round3 round3Pieces; rw [← Pieces.wp_withDAZ3]
  exact forall_congr' fun _ => realize_iff_pieces f _ Q

theorem add_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    add a b Q ↔ Pieces.wp (addPieces a b) Q := round2_iff_pieces Val.add a b Q

theorem sub_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    sub a b Q ↔ Pieces.wp (subPieces a b) Q := add_iff_pieces a b.neg Q

theorem mul_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    mul a b Q ↔ Pieces.wp (mulPieces a b) Q := round2_iff_pieces (fun x y => x.mul y) a b Q

theorem nmul_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    nmul a b Q ↔ Pieces.wp (nmulPieces a b) Q := mul_iff_pieces a.neg b Q

theorem div_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    div a b Q ↔ Pieces.wp (divPieces a b) Q := round2_iff_pieces (fun x y => x.div y) a b Q

theorem sqrt_iff_pieces (a : Bits f) (Q : Bits f → Prop) :
    sqrt a Q ↔ Pieces.wp (sqrtPieces a) Q := round1_iff_pieces Val.sqrt a Q

theorem fma_iff_pieces (x y z : Bits f) (Q : Bits f → Prop) :
    fma x y z Q ↔ Pieces.wp (fmaPieces x y z) Q :=
  round3_iff_pieces (fun a b c => (a.mul b).add c) x y z Q

theorem neg_iff_pieces (a : Bits f) (Q : Bits f → Prop) :
    neg a Q ↔ Pieces.wp (negPieces a) Q := Iff.rfl

theorem abs_iff_pieces (a : Bits f) (Q : Bits f → Prop) :
    abs a Q ↔ Pieces.wp (absPieces a) Q := Iff.rfl

theorem copysign_iff_pieces (x y : Bits f) (Q : Bits f → Prop) :
    copysign x y Q ↔ Pieces.wp (copysignPieces x y) Q := Iff.rfl

theorem ofRat_iff_pieces (q : Rat) (Q : Bits f → Prop) :
    ofRat (f := f) q Q ↔ Pieces.wp (ofRatPieces f q) Q :=
  realize_iff_pieces f (.fin q (some false)) Q

theorem ofInt_iff_pieces (n : Int) (Q : Bits f → Prop) :
    ofInt (f := f) n Q ↔ Pieces.wp (ofIntPieces f n) Q := ofRat_iff_pieces n Q

private theorem sel_iff_pieces (key : Bits f → Bits f) (max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) :
    (match (key a).val.cmp (key b).val with
      | some .lt => Q (if max then b else a)
      | some .gt => Q (if max then a else b)
      | _ => Q a ∧ Q b) ↔ Pieces.wp (selPieces key max a b) Q := by
  unfold selPieces; cases (key a).val.cmp (key b).val with | none => rfl | some o => cases o <;> rfl

theorem minMax_iff_pieces (max : Bool) (key : Bits f → Bits f) (a b : Bits f) (Q : Bits f → Prop) :
    minMax max key a b Q ↔ Pieces.wp (minMaxPieces max key a b) Q := by
  unfold minMax fl2 minMaxCore minMaxPieces; rw [← Pieces.wp_withDAZ2]
  refine forall_congr' fun _ => ?_; dsimp only; split
  · rfl
  · exact sel_iff_pieces key max _ _ Q

theorem minMaxNum_iff_pieces (max : Bool) (key : Bits f → Bits f) (a b : Bits f)
    (Q : Bits f → Prop) :
    minMaxNum max key a b Q ↔ Pieces.wp (minMaxNumPieces max key a b) Q := by
  unfold minMaxNum fl2 minMaxNumCore minMaxNumPieces; rw [← Pieces.wp_withDAZ2]
  refine forall_congr' fun d => ?_; dsimp only
  split
  · rfl
  · split
    · cases (a.flush d).isSNaN <;> simp
    · split
      · cases (b.flush d).isSNaN <;> simp
      · exact sel_iff_pieces key max _ _ Q

theorem minMaxSSE_iff_pieces (max : Bool) (a b : Bits f) (Q : Bits f → Prop) :
    minMaxSSE max a b Q ↔ Pieces.wp (minMaxSSEPieces max a b) Q := by
  unfold minMaxSSE fl2 minMaxSSEPieces; rw [← Pieces.wp_withDAZ2]; rfl

theorem toIntBy_iff_list {rnd : IntRnd} {cand : Rat → List Int}
    (hc : ∀ q t, rnd q t ↔ t ∈ cand q)
    (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    toIntBy rnd signed w a Q ↔
      ∀ a' ∈ withDAZ1 a (fun x => [x]),
        match a'.toRat? with
        | none => ∀ r, Q r
        | some q => ∀ t ∈ cand q, if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r := by
  unfold toIntBy fl1 withDAZ1
  rw [← forall_withDAZ (fun h => by simp [Bits.flush_of_not_subnormal h])]
  refine forall_congr' fun d => ?_
  simp only [List.mem_singleton, forall_eq]
  cases (a.flush d).toRat? with
  | none => rfl
  | some q => exact forall_congr' fun t => imp_congr_left (hc q t)

theorem toInt_iff_list (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    toInt signed w a Q ↔
      ∀ a' ∈ withDAZ1 a (fun x => [x]),
        match a'.toRat? with
        | none => ∀ r, Q r
        | some q =>
            ∀ t ∈ IntRnd.dynList q, if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r :=
  toIntBy_iff_list IntRnd.dyn_iff_mem signed w a Q

theorem toIntTrunc_iff_list (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    toIntTrunc signed w a Q ↔
      ∀ a' ∈ withDAZ1 a (fun x => [x]),
        match a'.toRat? with
        | none => ∀ r, Q r
        | some q =>
            ∀ t ∈ IntRnd.truncList q, if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r :=
  toIntBy_iff_list IntRnd.trunc_iff_mem signed w a Q

theorem toIntOpt_iff_list (lo hi : Int) (a : Bits f) (Q : Option Int → Prop) :
    toIntOpt lo hi a Q ↔ ∀ r ∈ toIntOptList lo hi a, Q r := by
  unfold toIntOpt fl1 toIntOptList withDAZ1
  rw [← forall_withDAZ (fun h => by simp [Bits.flush_of_not_subnormal h])]
  simp only [List.mem_singleton, forall_eq]; rfl

theorem compare_iff_list (a b : Bits f) (Q : Option Ordering → Prop) :
    compare a b Q ↔ ∀ c ∈ compareList a b, Q c := by
  unfold compare fl2 compareList withDAZ2
  rw [← forall_withDAZ (fun h => by simp_all [Bits.flush_of_not_subnormal])]; simp

theorem cmpPred_iff_list (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) :
    cmpPred p a b Q ↔ ∀ r ∈ cmpPredList p a b, Q r := by
  unfold cmpPred cmpPredList; rw [compare_iff_list]; simp

theorem mulx_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    mulx a b Q ↔ Pieces.wp (mulxPieces a b) Q := round2_iff_pieces (fun x y => x.mulx y) a b Q

theorem recps_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    recps a b Q ↔ Pieces.wp (recpsPieces a b) Q :=
  round2_iff_pieces (fun x y => (Val.fin false 2).add (x.mul0 y)) a.neg b Q

theorem rsqrts_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    rsqrts a b Q ↔ Pieces.wp (rsqrtsPieces a b) Q :=
  round2_iff_pieces (fun x y => (Val.fin false (3 / 2)).add ((x.mul0 y).scale (1 / 2))) a.neg b Q

theorem scaleB_iff_pieces (n : Int) (a : Bits f) (Q : Bits f → Prop) :
    scaleB n a Q ↔ Pieces.wp (scaleBPieces n a) Q :=
  round1_iff_pieces (fun x => x.scale ((2 : Rat) ^ n)) a Q

theorem ofFixed_iff_pieces (n : Int) (fbits : Nat) (Q : Bits f → Prop) :
    ofFixed (f := f) n fbits Q ↔ Pieces.wp (ofFixedPieces f n fbits) Q := ofRat_iff_pieces _ Q

theorem xorsign_iff_pieces (x y : Bits f) (Q : Bits f → Prop) :
    xorsign x y Q ↔ Pieces.wp (xorsignPieces x y) Q := Iff.rfl

theorem negAFP_iff_pieces (a : Bits f) (Q : Bits f → Prop) :
    negAFP a Q ↔ Pieces.wp (negAFPPieces a) Q := by
  unfold negAFP negAFPPieces; cases a.isNaN <;> simp

theorem absAFP_iff_pieces (a : Bits f) (Q : Bits f → Prop) :
    absAFP a Q ↔ Pieces.wp (absAFPPieces a) Q := by
  unfold absAFP absAFPPieces; cases a.isNaN <;> simp

private theorem brackets_neg {lo hi rv : Rat} :
    Brackets f (· ≤ lo) (hi ≤ ·) rv ↔ Brackets f (· ≤ -hi) (-lo ≤ ·) (-rv) := by
  have hdir {a b x : Rat} (h : Brackets f (· ≤ a) (b ≤ ·) x) :
      Brackets f (· ≤ -b) (-a ≤ ·) (-x) := fun y hy =>
    let ⟨h1, h2⟩ := h (-y) (representable_neg hy)
    ⟨fun _ => by have := h2 (by grind); grind, fun _ => by have := h1 (by grind); grind⟩
  exact ⟨hdir, fun h => by simpa using hdir h⟩

theorem Piece.wp_abs (p : Piece f) (Q : Bits f → Prop) :
    p.wp (fun t => if t.isNaN then NondetFloatCore.qnan Q else Q t.abs) ↔ p.abs.wp Q := by
  have habs_self {r : Bits f} (hs : r.sign = false) : r.abs = r :=
    bits_ext_fields ((bits_abs_fields r).1.trans hs.symm) (bits_abs_fields r).2.1 (bits_abs_fields r).2.2
  have hpos {r : Bits f} {rv : Rat} (h : r.val = .fin false rv) :
      (if r.isNaN then NondetFloatCore.qnan Q else Q r.abs) = Q r := by
    simp [bits_isNaN_false_of_fin h, habs_self (Bits.val_sign_eq h)]
  cases p with
  | point b => cases hb : b.isNaN <;> simp [Piece.abs, hb]
  | qnan =>
    simp only [Piece.abs, Piece.wp_qnan, NondetFloatCore.qnan]
    exact ⟨fun h r hr => by
             obtain ⟨t, ht⟩ := exists_isQNaN f
             have := h t ht; simp [(Bool.and_eq_true_iff.mp ht).1] at this; exact this r hr,
           fun h t ht => by simpa [(Bool.and_eq_true_iff.mp ht).1] using h⟩
  | sqrtInterval x =>
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun h => by simp [hpos h]
  | interval s lo hi =>
    cases s with
    | false =>
      exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun h => by simp [hpos h]
    | true =>
      simp only [Piece.abs, ↓reduceIte, Piece.wp_interval]
      have habs_neg {r : Bits f} (hs : r.sign = false) : r.neg.abs = r :=
        bits_ext_fields ((bits_abs_fields r.neg).1.trans hs.symm)
          ((bits_abs_fields r.neg).2.1.trans (bits_neg_fields r).2.1)
          ((bits_abs_fields r.neg).2.2.trans (bits_neg_fields r).2.2)
      refine ⟨fun h r rv hrv hbr => ?_, fun h t rv htv hbr => ?_⟩
      · have htrv : r.neg.val = .fin true (-rv) := by simpa using bits_val_neg_fin hrv
        simpa [bits_isNaN_false_of_fin htrv, habs_neg (Bits.val_sign_eq hrv)] using
          h r.neg (-rv) htrv (brackets_neg.mpr (by simpa using hbr))
      · have ⟨hs, he, hm⟩ := bits_abs_fields t
        rw [bits_isNaN_false_of_fin htv]
        exact h t.abs (-rv) (by simpa [hs] using bits_val_of_same_fields he hm htv) (brackets_neg.mp hbr)

theorem Pieces.wp_map_abs (ps : List (Piece f)) (Q : Bits f → Prop) :
    Pieces.wp ps (fun t => if t.isNaN then qnan Q else Q t.abs) ↔
      Pieces.wp (ps.map Piece.abs) Q := by
  induction ps <;> simp [Piece.wp_abs, *]

theorem abd_iff_pieces (a b : Bits f) (Q : Bits f → Prop) :
    abd a b Q ↔ Pieces.wp (abdPieces a b) Q := by
  unfold abd abdPieces; rw [sub_iff_pieces, Pieces.wp_map_abs]

private theorem recipEst_bounds_pos {err q : Rat} (herr : 0 ≤ err) (hq : 0 < q) :
    max 0 ((1 - err) * q) ≤ (1 + err) * q ∧ 0 ≤ max 0 ((1 - err) * q) ∧
    ∀ e : Rat, (0 ≤ e * q ∧ (e - q).abs ≤ err * q.abs) ↔
      max 0 ((1 - err) * q) ≤ e ∧ e ≤ (1 + err) * q := by
  have : 0 ≤ err * q := Rat.mul_nonneg herr (Rat.le_of_lt hq)
  have : (1 - err) * q = q - err * q := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
  have : (1 + err) * q = q + err * q := by rw [Rat.add_mul, Rat.one_mul]
  refine ⟨by grind, by grind, fun e => ?_⟩
  have hs : 0 ≤ e * q ↔ 0 ≤ e := by rw [← Rat.not_lt, ← Rat.not_lt, Rat.mul_neg_iff_of_pos_right hq]
  rw [hs, Rat.abs_of_nonneg (Rat.le_of_lt hq)]; unfold Rat.abs; split <;> grind

theorem recipEst_iff_pieces {err : Rat} (herr : 0 ≤ err) (a : Bits f) (Q : Bits f → Prop) :
    recipEst err a Q ↔ Pieces.wp (recipEstPieces err a) Q := by
  unfold recipEst recipEstPieces
  simp only [herr, true_and]; rw [← Pieces.wp_withDAZ1]
  refine forall_congr' fun d => ?_
  have hdiv_sign (x : Bits f) (s : Bool) (q : Rat)
      (h : (Val.fin false 1).div x.val = .fin s q) (hq0 : q ≠ 0) : s = decide (q < 0) := by
    cases hv : x.val <;> simp [hv, Val.div] at h
    · exact absurd h.2.symm hq0
    · rename_i t y; split at h
      · cases h
      · simp only [Val.fin.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have : 0 < 1 / y ↔ 0 < y := by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos
        have ht := Bits.toRat?_eq_some_iff.mpr (by rw [hv, Bits.val_sign_eq hv])
        cases t
        · have := Bits.toRat?_sign_nonneg ht (Bits.val_sign_eq hv); simp [show ¬ 1 / y < 0 by grind]
        · have := Bits.toRat?_sign_nonpos ht (Bits.val_sign_eq hv); simp [show 1 / y < 0 by grind]
  generalize hdv : (Val.fin false 1).div (a.flush d).val = v
  cases v with
  | nan | inf _ => exact realize_iff_pieces f _ Q
  | fin s q =>
    by_cases hq0 : q = 0
    · subst hq0; simp only [↓reduceIte, Pieces.wp_singleton, Piece.wp_point]
      have hreal0 : realize f (.fin 0 (some s)) Q ↔ Q (zero f s) := by
        simpa [realizePieces] using realize_iff_pieces f (.fin 0 (some s)) Q
      exact ⟨fun h => hreal0.mp (h 0 (by grind) (by simp [Rat.sub_self])),
             fun hQ e _ herr_e => by
               have : e = 0 := by simp only [Rat.abs_zero, Rat.mul_zero] at herr_e; grind [Rat.abs]
               subst this; exact hreal0.mpr hQ⟩
    · have hs_eq := hdiv_sign (a.flush d) s q hdv hq0
      by_cases hq_lt : q < 0
      · have hs : s = true := by simpa [hq_lt] using hs_eq
        subst hs; simp only [hq0, ↓reduceIte, hq_lt]
        have ⟨hlo_hi, h0_lo, hbp⟩ := recipEst_bounds_pos herr (by grind : 0 < -q)
        have := Rat.mul_neg (1 - err) q; have := Rat.mul_neg (1 + err) q
        have : max 0 ((1 - err) * (-q)) = -min 0 ((1 - err) * q) := by grind
        rw [← realizeRange_iff_pieces (by grind) (by simp; grind)]
        refine forall_congr' fun e => by
          rw [← and_imp, ← and_imp]; refine imp_congr_left ?_
          have hbe := hbp (-e)
          rw [show (-e) * (-q) = e * q by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg],
              show (-e - -q).abs = (e - q).abs by rw [show -e - -q = -(e - q) by grind, Rat.abs_neg],
              Rat.abs_neg] at hbe
          grind
      · have hs : s = false := by simpa [hq_lt] using hs_eq
        subst hs; simp only [hq0, ↓reduceIte, hq_lt]
        have ⟨hlo_hi, h0_lo, hbp⟩ := recipEst_bounds_pos herr (by grind : 0 < q)
        rw [← realizeRange_iff_pieces hlo_hi (by simpa using h0_lo)]
        exact forall_congr' fun e => by rw [← and_imp, ← and_imp, hbp e]

theorem rsqrtEst_zero_iff_pieces (a : Bits f) (Q : Bits f → Prop) :
    rsqrtEst 0 a Q ↔ Pieces.wp (rsqrtEstZeroPieces a) Q := by
  unfold rsqrtEst rsqrtEstZeroPieces
  simp only [Rat.le_refl, true_and, ↓reduceIte]; rw [← Pieces.wp_withDAZ1]
  refine forall_congr' fun d => ?_
  cases (a.flush d).val with
  | nan => rfl
  | inf s => cases s <;> rfl
  | fin s q =>
    by_cases hq0 : q = 0
    · simp [hq0]
    · cases s <;> simp [hq0, realize_iff_pieces]

theorem roundToInt_iff_pieces {rnd : IntRnd} {cand : Rat → List Int}
    (hc : ∀ q t, rnd q t ↔ t ∈ cand q)
    (k : Nat) (a : Bits f) (Q : Bits f → Prop) :
    roundToInt rnd k a Q ↔ Pieces.wp (roundToIntPieces cand k a) Q := by
  unfold roundToInt roundToIntPieces; rw [← Pieces.wp_withDAZ1]
  refine forall_congr' fun d => ?_
  cases (a.flush d).val with
  | nan | inf _ => rfl
  | fin s q =>
    simp only [Pieces.wp_flatMap]
    exact forall_congr' fun t => by rw [hc, realize_iff_pieces]

theorem toFixed_iff_list {rnd : IntRnd} {cand : Rat → List Int}
    (hc : ∀ q t, rnd q t ↔ t ∈ cand q)
    (signed : Bool) (w : Nat) (fbits : Nat) (a : Bits f) (Q : BitVec w → Prop) :
    toFixed rnd signed w fbits a Q ↔
      ∀ a' ∈ withDAZ1 a (fun x => [x]),
        match a'.toRat? with
        | none => ∀ r, Q r
        | some q =>
            ∀ t ∈ cand (q * (2 : Rat) ^ fbits),
              if InRange signed w t then Q (BitVec.ofInt w t) else ∀ r, Q r :=
  toIntBy_iff_list (fun q t => hc (q * (2 : Rat) ^ fbits) t) signed w a Q

end
end

end NondetMaybeFlushFloat
