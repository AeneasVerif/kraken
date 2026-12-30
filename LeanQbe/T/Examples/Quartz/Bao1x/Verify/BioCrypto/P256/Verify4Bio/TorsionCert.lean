/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.FieldMath

/-!
# Non-Existence of 3-, 5-, and 7-Torsion on NIST P-256 (`P256.Verify4Bio.TorsionCert`)

Pure `<= std3` (ZERO Kraken imports) Frobenius-Bézout + Legendre certificate proving that
for EVERY finite point `(x, y)` on NIST P-256 (`y^2 = x^3 - 3x + b` in `Fin p256`), the
division polynomials `ψ₃(x)`, `ψ₅(x)`, and `ψ₇(x)` are all nonzero.

This unconditionally guarantees that all Co-Z denominators (`2y`, `h₁`, `h₂`, `h₃`, and
`Z_final = 2y·h₁·h₂·h₃`) during Phase-0C table precomputation `{1Q, 3Q, 5Q, 7Q}` are
nonzero mod `p256` for EVERY valid on-curve public key `Q`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 768

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Polynomial Arithmetic over `𝔽_{p256}` & Frobenius-Bézout Soundness -/

noncomputable def polyEval (f : List Nat) (x : Fin p256) : Fin p256 :=
  f.foldr (fun c acc => toFp c + x * acc) 0

noncomputable def polyNorm (f : List Nat) : List Nat :=
  let rec go : List Nat → List Nat
    | [] => []
    | c :: rest =>
      let r := go rest
      let c' := c % p256
      if r.isEmpty && c' == 0 then [] else c' :: r
  go f

noncomputable def polyAdd : List Nat → List Nat → List Nat
  | [], g => g.map (· % p256)
  | f, [] => f.map (· % p256)
  | a :: fa, b :: fb => (a + b) % p256 :: polyAdd fa fb

noncomputable def polySub : List Nat → List Nat → List Nat
  | [], g => g.map fun b => (p256 - b % p256) % p256
  | f, [] => f.map (· % p256)
  | a :: fa, b :: fb => (a % p256 + p256 - b % p256) % p256 :: polySub fa fb

noncomputable def polyScale (c : Nat) (f : List Nat) : List Nat :=
  f.map fun a => (c * a) % p256

noncomputable def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: fa, g => polyAdd (polyScale a g) (0 :: polyMul fa g)

noncomputable def splitLast : List Nat → List Nat × Nat
  | [] => ([], 0)
  | [x] => ([], x)
  | x :: xs =>
    let p := splitLast xs
    (x :: p.1, p.2)

noncomputable def addScaled (c : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (· % p256)
  | xs, [] => xs.map fun a => (c * a) % p256
  | x :: xs, y :: ys => (c * x + y) % p256 :: addScaled c xs ys

noncomputable def polyMulXMod (fNegTail g : List Nat) : List Nat :=
  let p := splitLast g
  addScaled p.2 fNegTail (0 :: p.1)

noncomputable def polyMulMod (fNegTail a b : List Nat) : List Nat :=
  a.foldr (fun c acc => addScaled c b (polyMulXMod fNegTail acc))
    (List.replicate fNegTail.length 0)

noncomputable def polySqNMod (fNegTail : List Nat) : Nat → List Nat → List Nat
  | 0, g => g
  | n + 1, g =>
    let g' := polyMulMod fNegTail g g
    polySqNMod fNegTail n g'

noncomputable def polyPowP256Mod (f : List Nat) : List Nat :=
  let fNegTail := f.dropLast.map fun c => (p256 - c % p256) % p256
  let d := fNegTail.length
  let x1 := 0 :: 1 :: List.replicate (d - 2) 0
  let s2 := polyMulMod fNegTail (polySqNMod fNegTail 1 x1) x1
  let s4 := polyMulMod fNegTail (polySqNMod fNegTail 2 s2) s2
  let s8 := polyMulMod fNegTail (polySqNMod fNegTail 4 s4) s4
  let s16 := polyMulMod fNegTail (polySqNMod fNegTail 8 s8) s8
  let s32 := polyMulMod fNegTail (polySqNMod fNegTail 16 s16) s16
  let s32sh := polySqNMod fNegTail 32 s32
  let s64 := polyMulMod fNegTail s32sh s32
  let s96 := polyMulMod fNegTail (polySqNMod fNegTail 32 s64) s32
  let hi := polyMulMod fNegTail s32sh x1
  polyMulMod fNegTail (polySqNMod fNegTail 192 hi) s96

noncomputable def modPowAux (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := modPowAux m a fuel (e / 16)
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      let h8 := (h4 * h4) % m
      let h16 := (h8 * h8) % m
      (h16 * (a ^ (e % 16) % m)) % m

noncomputable def modPow (m a e : Nat) : Nat := modPowAux m a 65 e

private theorem toFp_pow (a e : Nat) : toFp (a ^ e) = toFp a ^ e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    apply Fin.ext
    have hk := congrArg Fin.val ih
    have hpow : (toFp a ^ (k + 1)).val = ((toFp a ^ k).val * (toFp a).val) % p256 := by
      rw [Fin.val_pow, Nat.pow_succ, Nat.mul_mod, ← Fin.val_pow, Nat.mod_eq_of_lt (toFp a).isLt]
    change a ^ (k + 1) % p256 = (toFp a ^ (k + 1)).val
    rw [hpow, ← hk, Nat.pow_succ, Nat.mul_mod]
    rfl

private theorem fin_pow_eq_toFp (x : Fin p256) (e : Nat) : x ^ e = toFp (x.val ^ e) := by
  have hx : toFp x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [toFp_pow, hx]

private theorem fin_pow_succ (x : Fin p256) (n : Nat) : x ^ (n + 1) = x ^ n * x := by
  rw [fin_pow_eq_toFp, fin_pow_eq_toFp, Nat.pow_succ]
  apply Fin.ext
  change (x.val ^ n * x.val) % p256 = ((x.val ^ n % p256) * x.val) % p256
  rw [Nat.mod_mul_mod]

private theorem fin_pow_add (x : Fin p256) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  rw [fin_pow_eq_toFp, fin_pow_eq_toFp, fin_pow_eq_toFp, Nat.pow_add]
  apply Fin.ext
  change (x.val ^ m * x.val ^ n) % p256 = ((x.val ^ m % p256) * (x.val ^ n % p256)) % p256
  rw [Nat.mul_mod]

private theorem fin_pow_mul (x : Fin p256) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  rw [fin_pow_eq_toFp, fin_pow_eq_toFp, fin_pow_eq_toFp, Nat.pow_mul]
  apply Fin.ext
  change (x.val ^ m) ^ n % p256 = (x.val ^ m % p256) ^ n % p256
  rw [Nat.pow_mod]

private theorem fin_mul_pow (x y : Fin p256) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  rw [fin_pow_eq_toFp, fin_pow_eq_toFp, fin_pow_eq_toFp]
  exact Fin.ext (by
    change ((x.val * y.val % p256) ^ n) % p256 = ((x.val ^ n % p256) * (y.val ^ n % p256)) % p256
    rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod])

private theorem modPowAux_eq (m a : Nat) :
    ∀ fuel e, e < 16 ^ fuel → modPowAux m a fuel e = a ^ e % m
  | 0, e, h => by
    have he : e = 0 := by omega
    subst he
    simp [modPowAux]
  | fuel + 1, e, h => by
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have hdiv : e / 16 < 16 ^ fuel := by
        rw [Nat.pow_succ] at h
        omega
      rw [modPowAux_eq m a fuel (e / 16) hdiv]
      have hsq : ∀ k, (a ^ k % m * (a ^ k % m)) % m = a ^ (2 * k) % m := fun k => by
        rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul]
      simp only [hsq]
      rw [← Nat.mul_mod, ← Nat.pow_add]
      congr 2
      omega

private theorem toFp_modPow {a e : Nat} (he : e < 16 ^ 65) :
    toFp (modPow p256 a e) = toFp a ^ e := by
  rw [modPow, modPowAux_eq p256 a 65 e he, ← toFp_pow]
  exact Fin.ext (Nat.mod_mod _ _)

theorem fin_pow_p256 (x : Fin p256) : x ^ p256 = x := by
  by_cases hx : x = 0
  · subst hx
    have hp : p256 = p256 - 1 + 1 := by decide
    have h1 : (0 : Fin p256) ^ p256 = (0 : Fin p256) ^ (p256 - 1 + 1) := congrArg _ hp
    rw [h1, fin_pow_succ, Fin.mul_zero]
  · have hmod : x.val % p256 ≠ 0 := by
      rw [Nat.mod_eq_of_lt x.isLt]
      intro h0
      exact hx (Fin.ext h0)
    have hinv := fpInv_mul_eq_one hmod
    have htx : toFp x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    have h1 : toFp (x.val ^ (p256 - 2) % p256) * toFp x.val = 1 := by
      rw [← toFp_mul]
      exact (congrArg toFp hinv).trans rfl
    have hpow : x ^ (p256 - 2) * x = 1 := by
      have h2 : toFp (x.val ^ (p256 - 2) % p256) = x ^ (p256 - 2) := by
        rw [fin_pow_eq_toFp]
        exact Fin.ext (Nat.mod_mod _ _)
      rw [h2, htx] at h1
      exact h1
    have hp : p256 = p256 - 2 + 1 + 1 := by decide
    calc x ^ p256 = x ^ (p256 - 2 + 1 + 1) := congrArg (x ^ ·) hp
      _ = x ^ (p256 - 2) * x * x := by rw [fin_pow_succ, fin_pow_succ]
      _ = x := by rw [hpow, Fin.one_mul]

private theorem polyEval_nil (x : Fin p256) : polyEval [] x = 0 := rfl

private theorem polyEval_cons (c : Nat) (f : List Nat) (x : Fin p256) :
    polyEval (c :: f) x = toFp c + x * polyEval f x := rfl

private theorem polyEval_map_mod (l : List Nat) (x : Fin p256) :
    polyEval (l.map (· % p256)) x = polyEval l x := by
  induction l with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.map_cons, polyEval_cons, ih]
    congr 1
    exact Fin.ext (Nat.mod_mod c p256)

private theorem polyEval_norm (f : List Nat) (x : Fin p256) :
    polyEval (polyNorm f) x = polyEval f x := by
  unfold polyNorm
  induction f with
  | nil => rfl
  | cons c rest ih =>
    dsimp only [polyNorm.go]
    by_cases h : ((polyNorm.go rest).isEmpty && c % p256 == 0) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih
      simp only [polyEval_cons, ← ih, polyEval_nil, Fin.mul_zero, Fin.add_zero]
      exact (Fin.ext (by simp [toFp, h.2])).symm
    · rw [ite_eq_right h]
      simp only [polyEval_cons, ih]
      congr 1
      exact Fin.ext (Nat.mod_mod c p256)

private theorem polyEval_add (f g : List Nat) (x : Fin p256) :
    polyEval (polyAdd f g) x = polyEval f x + polyEval g x := by
  induction f generalizing g with
  | nil =>
    simp only [polyAdd, polyEval_nil, Fin.zero_add]
    exact polyEval_map_mod g x
  | cons a fa ih =>
    cases g with
    | nil =>
      simp only [polyAdd, polyEval_nil, Fin.add_zero]
      exact polyEval_map_mod (a :: fa) x
    | cons b fb =>
      simp only [polyAdd, polyEval_cons, ih]
      have hab : toFp ((a + b) % p256) = toFp a + toFp b := by
        apply Fin.ext
        change (a + b) % p256 % p256 = (a % p256 + b % p256) % p256
        rw [Nat.mod_mod, Nat.add_mod]
      rw [hab]
      grobner

private theorem polyEval_sub (f g : List Nat) (x : Fin p256) :
    polyEval (polySub f g) x = polyEval f x - polyEval g x := by
  induction f generalizing g with
  | nil =>
    simp only [polySub, polyEval_nil]
    have hneg : ∀ l : List Nat,
        polyEval (l.map fun b => (p256 - b % p256) % p256) x = -polyEval l x := by
      intro l
      induction l with
      | nil =>
        change (0 : Fin p256) = -(0 : Fin p256)
        grobner
      | cons b fb ihg =>
        simp only [List.map_cons, polyEval_cons, ihg]
        have hb : toFp ((p256 - b % p256) % p256) = -toFp b := by
          rw [← toFp_opp]
          rfl
        rw [hb]
        grobner
    rw [hneg g]
    grobner
  | cons a fa ih =>
    cases g with
    | nil =>
      simp only [polySub, polyEval_nil]
      rw [polyEval_map_mod (a :: fa) x]
      grobner
    | cons b fb =>
      simp only [polySub, polyEval_cons, ih]
      have hab : toFp ((a % p256 + p256 - b % p256) % p256) = toFp a - toFp b := by
        have h1 : toFp ((a % p256 + p256 - b % p256) % p256) + toFp b = toFp a := by
          apply Fin.ext
          change ((a % p256 + p256 - b % p256) % p256 % p256 + b % p256) % p256 = a % p256
          have hb := Nat.mod_lt b (by decide : 0 < p256)
          have ha := Nat.mod_lt a (by decide : 0 < p256)
          rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a % p256 + p256 - b % p256 + b % p256 = a % p256 + p256 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        grobner
      rw [hab]
      grobner

private theorem polyEval_scale (c : Nat) (f : List Nat) (x : Fin p256) :
    polyEval (polyScale c f) x = toFp c * polyEval f x := by
  induction f with
  | nil => simp [polyScale, polyEval_nil, Fin.mul_zero]
  | cons a fa ih =>
    change polyEval ((c * a) % p256 :: polyScale c fa) x = toFp c * polyEval (a :: fa) x
    rw [polyEval_cons, polyEval_cons, ih]
    have hca : toFp ((c * a) % p256) = toFp c * toFp a := by
      apply Fin.ext
      change (c * a) % p256 % p256 = (c % p256 * (a % p256)) % p256
      rw [Nat.mod_mod, Nat.mul_mod]
    rw [hca]
    grobner

private theorem polyEval_mul (f g : List Nat) (x : Fin p256) :
    polyEval (polyMul f g) x = polyEval f x * polyEval g x := by
  induction f with
  | nil => simp [polyMul, polyEval_nil, Fin.zero_mul]
  | cons a fa ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval_cons, ih]
    have h0 : toFp 0 = 0 := rfl
    rw [h0]
    grobner

private theorem polyEval_append (a b : List Nat) (x : Fin p256) :
    polyEval (a ++ b) x = polyEval a x + x ^ a.length * polyEval b x := by
  induction a with
  | nil => simp [polyEval_nil, Fin.one_mul, Fin.zero_add]
  | cons c tl ih =>
    simp only [List.cons_append, List.length_cons, polyEval_cons, ih, fin_pow_succ]
    grobner

private theorem polyEval_replicate_zero_only (k : Nat) (x : Fin p256) :
    polyEval (List.replicate k 0) x = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, polyEval_cons, ih, Fin.mul_zero, Fin.add_zero]
    rfl

private theorem splitLast_spec (g : List Nat) (hg : g ≠ []) (x : Fin p256) :
    (splitLast g).1.length + 1 = g.length ∧
    polyEval g x = polyEval (splitLast g).1 x + toFp (splitLast g).2 * x ^ (g.length - 1) := by
  induction g with
  | nil => exact absurd rfl hg
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨rfl, ?_⟩
      simp only [splitLast, List.length_singleton, Nat.sub_self, polyEval_cons, polyEval_nil,
        Fin.mul_zero, Fin.add_zero, Fin.zero_add]
      change toFp a = toFp a * 1
      grobner
    | cons b tl' =>
      obtain ⟨hlen, heval⟩ := ih (List.cons_ne_nil b tl')
      refine ⟨by simp only [splitLast, List.length_cons] at hlen ⊢; omega, ?_⟩
      simp only [splitLast, polyEval_cons, heval]
      have hpow : x ^ ((b :: tl').length) = x ^ ((b :: tl').length - 1) * x := by
        simp only [List.length_cons, Nat.add_sub_cancel, fin_pow_succ]
      change toFp a + x * (polyEval (splitLast (b :: tl')).1 x +
          toFp (splitLast (b :: tl')).2 * x ^ ((b :: tl').length - 1)) =
        toFp a + x * polyEval (splitLast (b :: tl')).1 x +
          toFp (splitLast (b :: tl')).2 * x ^ (b :: tl').length
      rw [hpow]
      grobner

private theorem addScaled_length (c : Nat) (xs ys : List Nat) (h : xs.length = ys.length) :
    (addScaled c xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons a tl ih =>
    cases ys with
    | nil => cases h
    | cons b tl' =>
      simp only [addScaled, List.length_cons] at h ⊢
      rw [ih tl' (by omega)]

private theorem polyEval_addScaled (c : Nat) (xs ys : List Nat) (x : Fin p256) :
    polyEval (addScaled c xs ys) x = toFp c * polyEval xs x + polyEval ys x := by
  induction xs generalizing ys with
  | nil =>
    simp only [addScaled, polyEval_nil, Fin.mul_zero, Fin.zero_add]
    exact polyEval_map_mod ys x
  | cons a tl ih =>
    cases ys with
    | nil =>
      simp only [addScaled, polyEval_nil, Fin.add_zero]
      exact polyEval_scale c (a :: tl) x
    | cons b tl' =>
      simp only [addScaled, polyEval_cons, ih]
      have hcab : toFp ((c * a + b) % p256) = toFp c * toFp a + toFp b := by
        apply Fin.ext
        change (c * a + b) % p256 % p256 = (c % p256 * (a % p256) % p256 + b % p256) % p256
        rw [Nat.mod_mod, Nat.add_mod, Nat.mul_mod]
      rw [hcab]
      grobner

private theorem polyEval_mulXMod {fNegTail g : List Nat} {x : Fin p256}
    (hxd : x ^ fNegTail.length = polyEval fNegTail x)
    (hlen : g.length = fNegTail.length) (hne : g ≠ []) :
    (polyMulXMod fNegTail g).length = fNegTail.length ∧
    polyEval (polyMulXMod fNegTail g) x = x * polyEval g x := by
  obtain ⟨hspL, hspE⟩ := splitLast_spec g hne x
  unfold polyMulXMod
  refine ⟨addScaled_length _ _ _ (by simp [hspL, hlen]), ?_⟩
  rw [polyEval_addScaled, polyEval_cons, show toFp 0 = 0 from rfl, hspE, ← hxd]
  have hd : fNegTail.length = (g.length - 1) + 1 := by omega
  rw [hd, fin_pow_succ]
  grobner

private theorem polyEval_mulMod {fNegTail a b : List Nat} {x : Fin p256}
    (hxd : x ^ fNegTail.length = polyEval fNegTail x)
    (hne : fNegTail ≠ []) (hb : b.length = fNegTail.length) :
    (polyMulMod fNegTail a b).length = fNegTail.length ∧
    polyEval (polyMulMod fNegTail a b) x = polyEval a x * polyEval b x := by
  unfold polyMulMod
  induction a with
  | nil =>
    refine ⟨by simp, ?_⟩
    simp only [List.foldr_nil, polyEval_nil, Fin.zero_mul]
    exact polyEval_replicate_zero_only _ x
  | cons c tl ih =>
    obtain ⟨hL, hE⟩ := ih
    have haccNe : List.foldr (fun c acc => addScaled c b (polyMulXMod fNegTail acc))
        (List.replicate fNegTail.length 0) tl ≠ [] := by
      intro heq
      rw [heq] at hL
      exact hne (List.eq_nil_of_length_eq_zero hL.symm)
    obtain ⟨hxL, hxE⟩ := polyEval_mulXMod hxd hL haccNe
    simp only [List.foldr_cons, polyEval_cons]
    refine ⟨(addScaled_length c b _ (by omega)).trans hb, ?_⟩
    rw [polyEval_addScaled, hxE, hE]
    grobner

private theorem polyEval_sqNMod {fNegTail : List Nat} {x : Fin p256}
    (hxd : x ^ fNegTail.length = polyEval fNegTail x) (hne : fNegTail ≠ []) :
    ∀ n g, g.length = fNegTail.length →
      (polySqNMod fNegTail n g).length = fNegTail.length ∧
      polyEval (polySqNMod fNegTail n g) x = polyEval g x ^ (2 ^ n)
  | 0, g, hg => by
    refine ⟨hg, ?_⟩
    simp only [polySqNMod, Nat.pow_zero, fin_pow_eq_toFp, Nat.pow_one]
    exact (Fin.ext (Nat.mod_eq_of_lt (polyEval g x).isLt)).symm
  | n + 1, g, hg => by
    obtain ⟨hmL, hmE⟩ := polyEval_mulMod hxd hne hg
    obtain ⟨hsL, hsE⟩ := polyEval_sqNMod hxd hne n (polyMulMod fNegTail g g) hmL
    refine ⟨hsL, ?_⟩
    rw [polySqNMod, hsE, hmE, fin_mul_pow, ← fin_pow_add, ← Nat.two_mul,
      show 2 * 2 ^ n = 2 ^ (n + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

private theorem list_dropLast_append_getLastD :
    ∀ l : List Nat, l ≠ [] → l = l.dropLast ++ [l.getLastD 0]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: tl, _ => by
    have ih := list_dropLast_append_getLastD (b :: tl) (List.cons_ne_nil b tl)
    change a :: b :: tl = a :: (b :: tl).dropLast ++ [(b :: tl).getLastD 0]
    exact congrArg (a :: ·) ih

private theorem polyEval_powP256Mod {f : List Nat} {x : Fin p256}
    (hf : polyEval f x = 0) (hmonic : f.getLastD 0 = 1) (hd2 : 2 ≤ f.dropLast.length) :
    polyEval (polyPowP256Mod f) x = x ^ p256 := by
  let fNegTail := f.dropLast.map fun c => (p256 - c % p256) % p256
  have hdlLen : fNegTail.length = f.dropLast.length := List.length_map ..
  have hne : fNegTail ≠ [] := by
    intro h
    have h0 : fNegTail.length = 0 := congrArg List.length h
    omega
  have hneF : f ≠ [] := by
    intro h
    rw [h] at hd2
    simp at hd2
  have hfSplit : f = f.dropLast ++ [1] := by
    rw [← hmonic]
    exact list_dropLast_append_getLastD f hneF
  have hxd : x ^ fNegTail.length = polyEval fNegTail x := by
    have hneg : ∀ l : List Nat,
        polyEval (l.map fun c => (p256 - c % p256) % p256) x = -polyEval l x := by
      intro l
      induction l with
      | nil => change (0 : Fin p256) = -(0 : Fin p256); grobner
      | cons c tl ih =>
        simp only [List.map_cons, polyEval_cons, ih]
        have hc : toFp ((p256 - c % p256) % p256) = -toFp c := by rw [← toFp_opp]; rfl
        rw [hc]; grobner
    have hf0 := hf
    rw [hfSplit, polyEval_append] at hf0
    have h1 : polyEval [1] x = 1 := by simp [polyEval_cons, polyEval_nil]; rfl
    rw [h1, Fin.mul_one] at hf0
    rw [hdlLen, hneg]
    grobner
  have hx1L : (0 :: 1 :: List.replicate (fNegTail.length - 2) 0).length = fNegTail.length := by
    simp only [List.length_cons, List.length_replicate]
    omega
  have hx1E : polyEval (0 :: 1 :: List.replicate (fNegTail.length - 2) 0) x = x ^ 1 := by
    simp only [polyEval_cons, polyEval_replicate_zero_only]
    have h0 : toFp 0 = 0 := rfl
    have h1 : toFp 1 = 1 := rfl
    rw [h0, h1, fin_pow_eq_toFp, Nat.pow_one, Fin.mul_zero, Fin.add_zero, Fin.zero_add,
      Fin.mul_one]
    exact (Fin.ext (Nat.mod_eq_of_lt x.isLt)).symm
  have hstep : ∀ {a b : List Nat} {ea eb : Nat},
      (a.length = fNegTail.length ∧ polyEval a x = x ^ ea) →
      (b.length = fNegTail.length ∧ polyEval b x = x ^ eb) →
      (polyMulMod fNegTail a b).length = fNegTail.length ∧
      polyEval (polyMulMod fNegTail a b) x = x ^ (ea + eb) := by
    intro a b ea eb ha hb
    obtain ⟨hL, hE⟩ := polyEval_mulMod hxd hne hb.1 (a := a)
    exact ⟨hL, by rw [hE, ha.2, hb.2, ← fin_pow_add]⟩
  have hsq : ∀ (k : Nat) {a : List Nat} {ea : Nat},
      (a.length = fNegTail.length ∧ polyEval a x = x ^ ea) →
      (polySqNMod fNegTail k a).length = fNegTail.length ∧
      polyEval (polySqNMod fNegTail k a) x = x ^ (ea * 2 ^ k) := by
    intro k a ea ha
    obtain ⟨hL, hE⟩ := polyEval_sqNMod hxd hne k a ha.1
    exact ⟨hL, by rw [hE, ha.2, ← fin_pow_mul]⟩
  let x1 := 0 :: 1 :: List.replicate (fNegTail.length - 2) 0
  let s2 := polyMulMod fNegTail (polySqNMod fNegTail 1 x1) x1
  let s4 := polyMulMod fNegTail (polySqNMod fNegTail 2 s2) s2
  let s8 := polyMulMod fNegTail (polySqNMod fNegTail 4 s4) s4
  let s16 := polyMulMod fNegTail (polySqNMod fNegTail 8 s8) s8
  let s32 := polyMulMod fNegTail (polySqNMod fNegTail 16 s16) s16
  let s32sh := polySqNMod fNegTail 32 s32
  let s64 := polyMulMod fNegTail s32sh s32
  let s96 := polyMulMod fNegTail (polySqNMod fNegTail 32 s64) s32
  let hi := polyMulMod fNegTail s32sh x1
  have rx1 : x1.length = fNegTail.length ∧ polyEval x1 x = x ^ 1 := ⟨hx1L, hx1E⟩
  have rs2 : s2.length = fNegTail.length ∧ polyEval s2 x = x ^ 3 :=
    let h := hstep (hsq 1 rx1) rx1; ⟨h.1, h.2.trans (congrArg (x ^ ·) (by decide))⟩
  have rs4 : s4.length = fNegTail.length ∧ polyEval s4 x = x ^ 15 :=
    let h := hstep (hsq 2 rs2) rs2; ⟨h.1, h.2.trans (congrArg (x ^ ·) (by decide))⟩
  have rs8 : s8.length = fNegTail.length ∧ polyEval s8 x = x ^ 255 :=
    let h := hstep (hsq 4 rs4) rs4; ⟨h.1, h.2.trans (congrArg (x ^ ·) (by decide))⟩
  have rs16 : s16.length = fNegTail.length ∧ polyEval s16 x = x ^ 65535 :=
    let h := hstep (hsq 8 rs8) rs8; ⟨h.1, h.2.trans (congrArg (x ^ ·) (by decide))⟩
  have rs32 : s32.length = fNegTail.length ∧ polyEval s32 x = x ^ (2 ^ 32 - 1) :=
    let h := hstep (hsq 16 rs16) rs16; ⟨h.1, h.2.trans (congrArg (x ^ ·) (by decide))⟩
  have rs32sh := hsq 32 rs32
  have rs64 := hstep rs32sh rs32
  have rs96 := hstep (hsq 32 rs64) rs32
  have rhi := hstep rs32sh rx1
  have rfin := hstep (hsq 192 rhi) rs96
  have hexp : ((2 ^ 32 - 1) * 2 ^ 32 + 1) * 2 ^ 192 +
      (((2 ^ 32 - 1) * 2 ^ 32 + (2 ^ 32 - 1)) * 2 ^ 32 + (2 ^ 32 - 1)) = p256 := by decide
  rw [polyPowP256Mod]
  exact rfin.2.trans (congrArg (x ^ ·) hexp)

/-- **Frobenius-Bézout Irreducibility Witness (`poly_no_root_of_cert`):**
If `u * f + v * (x^p mod f - x) = 1` in `𝔽_{p256}[x]`, then `f` has NO roots in `Fin p256`. -/
theorem poly_no_root_of_cert (f u v : List Nat)
    (hmonic : f.getLastD 0 = 1) (hd2 : 2 ≤ f.dropLast.length)
    (hcert : polyNorm (polyAdd (polyMul u f)
      (polyMul v (polySub (polyPowP256Mod f) [0, 1]))) = [1]) :
    ∀ x : Fin p256, polyEval f x ≠ 0 := by
  intro x hfx
  have hx1 : polyEval [0, 1] x = x := by
    simp only [polyEval_cons, polyEval_nil]
    have h0 : toFp 0 = 0 := rfl
    have h1 : toFp 1 = 1 := rfl
    rw [h0, h1]
    grobner
  have hxp : polyEval (polyPowP256Mod f) x = x := by
    rw [polyEval_powP256Mod hfx hmonic hd2, fin_pow_p256]
  have h01 : (1 : Fin p256) = 0 := by
    have he := congrArg (fun g => polyEval g x) hcert
    rw [polyEval_norm, polyEval_add, polyEval_mul, polyEval_mul, polyEval_sub,
      hfx, hxp, hx1] at he
    have h1 : polyEval [1] x = 1 := by
      simp [polyEval_cons, polyEval_nil]
      rfl
    rw [h1] at he
    have hzero : polyEval u x * 0 + polyEval v x * (x - x) = 0 := by grobner
    exact he.symm.trans hzero
  exact absurd h01 (by decide)

/-- **Legendre Non-Residue Witness (`twist_x_not_onCurve`):**
If `(x0^3 - 3x0 + b)^((p256-1)/2) ≡ p256 - 1 (mod p256)`, then no `y : Fin p256` satisfies
`y^2 = x0^3 - 3x0 + b`. -/
theorem twist_x_not_onCurve (x0 : Nat)
    (hleg : modPow p256 ((x0 * x0 % p256 * x0 + (p256 - 3) * x0 + b256) % p256)
      ((p256 - 1) / 2) = p256 - 1) :
    ∀ y : Fin p256, y ^ 2 ≠ toFp x0 ^ 3 - 3 * toFp x0 + toFp b256 := by
  intro y hy
  have hrhs : toFp ((x0 * x0 % p256 * x0 + (p256 - 3) * x0 + b256) % p256) =
      toFp x0 ^ 3 - 3 * toFp x0 + toFp b256 := by
    have h3 : toFp (p256 - 3) = (-3 : Fin p256) := by decide
    have h1 : toFp ((x0 * x0 % p256 * x0 + (p256 - 3) * x0 + b256) % p256) =
        toFp (x0 * x0 % p256 * x0) + toFp ((p256 - 3) * x0) + toFp b256 := by
      apply Fin.ext
      simp [toFp, Nat.add_mod, Fin.add_def]
    have hcube : toFp (x0 * x0 % p256 * x0) = toFp x0 ^ 3 := by
      have hm1 : toFp (x0 * x0 % p256 * x0) = toFp (x0 * x0 % p256) * toFp x0 := by
        apply Fin.ext
        simp [toFp, Nat.mul_mod, Fin.mul_def]
      have hm2 : toFp (x0 * x0 % p256) = toFp x0 * toFp x0 := by
        apply Fin.ext
        simp [toFp, Nat.mul_mod, Fin.mul_def]
      rw [hm1, hm2]
      grobner
    rw [h1, hcube]
    rw [show toFp ((p256 - 3) * x0) = toFp (p256 - 3) * toFp x0 from by
      apply Fin.ext
      simp [toFp, Nat.mul_mod, Fin.mul_def], h3]
    grobner
  have hy_pow : y ^ (p256 - 1) = toFp (p256 - 1) := by
    have h1 := congrArg toFp hleg
    rw [toFp_modPow (by decide), hrhs, ← hy, ← fin_pow_mul,
      show 2 * ((p256 - 1) / 2) = p256 - 1 by decide] at h1
    exact h1
  have hy0 : y ≠ 0 := by
    intro h0
    subst h0
    have hpos : p256 - 1 = (p256 - 2) + 1 := by decide
    have h0p : (0 : Fin p256) ^ (p256 - 1) = 0 := by
      rw [show (0 : Fin p256) ^ (p256 - 1) = (0 : Fin p256) ^ ((p256 - 2) + 1) from
        congrArg ((0 : Fin p256) ^ ·) hpos, fin_pow_succ, Fin.mul_zero]
    rw [h0p] at hy_pow
    exact absurd hy_pow (by decide)
  have hflt : y ^ (p256 - 1) = 1 := by
    have h1 := fin_pow_p256 y
    have hp : p256 = (p256 - 1) + 1 := by decide
    have h1' : y ^ (p256 - 1) * y = y := by
      rw [← fin_pow_succ, ← congrArg (y ^ ·) hp]
      exact h1
    have h2 : y * y ^ (p256 - 1) = y * 1 := by rw [Fin.mul_comm, h1', Fin.mul_one]
    exact fp_mul_cancel hy0 h2
  rw [hflt] at hy_pow
  exact absurd hy_pow (by decide)

/-! ## 2. Division Polynomials `ψ₃`, `ψ₅`, `ψ₇` & Certified Factorizations -/

def psi3Poly (x : Fin p256) : Fin p256 :=
  3 * x ^ 4 - 18 * x ^ 2 + 12 * toFp b256 * x - 9

def f4Poly (x : Fin p256) : Fin p256 :=
  2 * x ^ 6 - 30 * x ^ 4 + 40 * toFp b256 * x ^ 3 - 90 * x ^ 2 +
    24 * toFp b256 * x + (54 - 16 * toFp b256 ^ 2)

def y2Poly (x : Fin p256) : Fin p256 :=
  4 * (x ^ 3 - 3 * x + toFp b256)

def psi5Poly (x : Fin p256) : Fin p256 :=
  y2Poly x ^ 2 * f4Poly x - psi3Poly x ^ 3

def psi7Poly (x : Fin p256) : Fin p256 :=
  psi5Poly x * psi3Poly x ^ 3 - y2Poly x ^ 2 * f4Poly x ^ 3

private def r3Nat : Nat := 0xefdde3b32872a9effcf3b94cbf73aa7b39f9683ece9121b9852167f4e3da609b
private def r5aNat : Nat := 0x18f9bae7747cd844e98525b7ccd0daf6e1d20a818b2175a9a91e4eae5343bc98
private def r5bNat : Nat := 0xc49524b2adfd8f5f972ef554652836e2efb2d306c6d3b0689234cec93ae73db5

private def q3F : List Nat := [
  0xdad5606ffcd413458884e0fc1c45d0e45eb87d6e6c01c6cb57095a8ec0d6cc7a,
  0xa5858faff0a3b9c724f071c5f67f97ee454f48451db9ee94301bb85e4334ed18,
  0xefdde3b32872a9effcf3b94cbf73aa7b39f9683ece9121b9852167f4e3da609b,
  0x1]

private def q3U : List Nat := [
  0xe1757aeaa4c517cfe735c5ef41311c243ced07998d0ef002dd67a9ce57100660,
  0xdcc4082668b536e42ea5059afcdfc8fec824ea5736b93471ee551e4601860998]

private def q3V : List Nat := [
  0x84f0c0aef27f6ec6040941f43faa185ce6c193771c30bf11f6673ef0fa6f1c11,
  0xf808341a33004d29ac19e902029d09023a2b22061b5870ec8b2185d2679d61dc,
  0x25493f7b83a3beb6050da378711efed224836a990169057fc5b17dc771ccb8fe]

private def q5_0F : List Nat := [
  0xd91bf82dc1d83ad8c8112754f26637088f16b6a0e11e3d72eea9f52a7adf0b4d,
  0x118d9d31322680c69b88828e77d400df7dc1067d61f8316c710ecbb2d7c951b9,
  0xb27b949e8dedc1becaf33a4fb7b6271b9a6beef2513462c7603339875fe8062c,
  0x9894d384d4361a3034e3206879ae2f9331b1849b63c396f65d5b99ccd67b8f3a,
  0x5cbab7d66fad2037d1a323dbc0a877405fec9558d1f60b6ee32cd8a349606de,
  0x1]

private def q5_0U : List Nat := [
  0xb8efe27789048d1acbeef081213743c42b201841797e678ff7bb9e2b1532ad53,
  0xa9d289dc6a3ae06576ec4c114dd2449d1f2a54e76b0ec520c4c24f29baec7697,
  0x9e0754964bce1a7694d04e8ac85151b2a1f900126a729f44ba28fdc62ac29010,
  0x8f92e94f8ded5d8d8588dd3104cd296149a6a1c05dc3ce45b8eeb5861cb9d18]

private def q5_0V : List Nat := [
  0xd477907c8cc75999b923257604643c0adfc45716b123c30b4b114a70df700bb6,
  0xb105ad822b48b8f3e923205475ad94396e02ee41a0071784c263d41899faf9ca,
  0xfc35417dbac104b27decae714236b4aad73250485261acd985291bdde1c5db47,
  0x608dbfac9278281741125eb3ff373750ab96af24e4fcb2b8b8d6a07bb241bc5e,
  0xd78ce34cdaf3a436b2c444f60e1834d0594545a03839200fa1f5ab766c505942]

private def q5_1F : List Nat := [
  0xebe12f1f9a9063b9f177ddbbc3c1d587c461341268adcac3c40b4bb9feeeb37a,
  0x391dcef49a4791aa3a3509d2fd698081ed73c0d711529222a113c38278c3db8c,
  0x9659ddf68d843a2b47b032a6b80acab734f5c804911454e2afdc2c2111895d89,
  0xdce35a94b31c8e9885c9a9a874e837521210f192c4a2af08f35f3959878bfa93,
  0xd7c3341cbb7f95a10399e8ce75ee8a65cb861432c4d5c55b4d204fed5994f36f,
  0x1]

private def q5_1U : List Nat := [
  0x7eb3ae64fd3e407cf4a3826211a6e2293863197470062f9e2d8fe2b0ad5718f5,
  0x173f559197ef8cb102a119017c9a8e9dcd45215952c9b2328c7d982e69f36f47,
  0xb557ed9c0e7fc044bd0be44a49e5203afa211b375cef8b4d67d32365f1298e4e,
  0x5f68c233d82d2017f422a32563d1c73bf21b2bceb6682847253adf778a6d69bb]

private def q5_1V : List Nat := [
  0xe3e7c0cce7ec56b7495956a160dd5b5d7f9f48fc75c7685e7f99d490ea0f5a6f,
  0x26bed669ca090cdb9850dbe1de424796c629547dd4fb3e54fb98c8e365640acf,
  0x23f60320acf9e0a743f75e6e45fe63d0f31c76098a574d79de167e3b51906158,
  0x686465631475976666468b3c0e568b629355a70ffd75aade1d24d4d23a3a79ba,
  0x9c4f0d78192fd3460b975ffd9e15637bbbdb979d44799d409da95602f806faa2]

private def p7_0F : List Nat := [
  0xa149494a9d8211f0beb3c4d421467b82b42482cc662f7e504e91b959ee3abc2e,
  0x95f515c8bb01f8795f9528a6019471a8c955fcb94d3c1a539382aced7ae84bad,
  0xbf1094af29ff2192725b36190a6d0f87fc82a255f5806564e42616f3e9631ea5,
  0x9991b560a1c7a2f0cf3bd644b35aa3c029f4c018cbf92b4ab124d4f7c0f03625,
  0x4d53e038a90f0f348ff7c185d7f1aec8e9f8f31a0b7985db7ab6a544f902152d,
  0x12a67676ebdf374048f6e3a7b6e482dbb28db3b7f1ee9b439f2cc5f41bda9891,
  0x182b324f389800462c8658a74bf240435aa5250cb8fe4eb797c45b5e83299e76,
  0x22d2bc40951ab35db562d780b24ac7dfc0b4a7689864bf8a21a69b291d7e01fe,
  0x1]

private def p7_0U : List Nat := [
  0xe3da9b09511e748918f647546f02017cb9243f5501ae1851b622a3303dbf19ad,
  0xf486e96a7a02ba0e67fba5d4b515c9a55b7c6dafedff8f98b32335e3643714ef,
  0x29e93c86313ece5c84ecaf0aff2860a5bc5b9fdc0502434ee5adda0fb4812fdb,
  0x90893c7e3013d15b2c4ce686ff5767e8fb2aeb9d9bf99945da39b9689942f58e,
  0xfb7daa54f4dee930063a1b7cafed3ad6b32ec60cc6e7d153cfaf1e100ed6527b,
  0xd655864ea12c7380453dcacaa5a2032a9b18ca8975fbe8f465419eef20f72d2f,
  0x651785c4742b654d13a5d1559f240c633fda189f6ac290257b4c3f7c29d302bd]

private def p7_0V : List Nat := [
  0x2122f16279eb65cfa9b852be95747640ab17b83e2500d8764d5625e7cb94a1a3,
  0x9f443257af65d8e87aa25f0892907d1baa136898a47c07fb3990b1faea306887,
  0xb43472d6d217770fa57bea62e1129c877b294a35b3af9ce12f57182a30c3ed58,
  0xa047a2ede9adfcfaa9ea1c8eafef3cd90ca56d105d830d1db59446d9ec4492cc,
  0xfb4f8bc7781701c0ec3a5405e06ae20f2b680b2b83de39a2a4cbb7041691c5ba,
  0xcb1185983868e6092eba5d58881bb8a846135bc90b3204323930598b4f809d1b,
  0x3447af934e997c9bf08775e9bd0fc5e93607d791942bafac6dead1089a29cfaa,
  0xf2bf0da315a81eac178d8b514b518ec1ce950fa7f934f220bc9a0248f1a35159]

private def p7_1F : List Nat := [
  0x264e46773c52faf0ac8bd5d1ed3083300231b360792e5f5adc13a4ec5e320c01,
  0x1b3c9a8d0469dd655e2db20119161cded55cd1cf474898a37dfaa385dfb4a19d,
  0x65ffe428f5f94d88e135de4b55fa64a96736228cfa322263338ae9f8688cdabc,
  0x26861650e4c753294e80d3bae837f01d932b3c813978d3d7cc74a7d888d2e6f4,
  0x3ab6d0be30ab0d4a97ddfecb873e07237ee9814dc08b533412813c21f7dbfdc1,
  0xbdcf17b03bebc0d2f8ba90c52f2d5137dd4150b7befc639fe18ef67244b88660,
  0xad596b59efe096595498a8151174151218e9149eaae861a08ecb59d78df429b,
  0x55a717076c25690694033c021bbf19a06fedd654efd80a3672fe3099d410d15e,
  0x1]

private def p7_1U : List Nat := [
  0x10cbf7eae4682b71f2eea677f7456b41343381abbb8d2d388a1c44ad9ecf3dce,
  0xa36c1c1a2334a3207545f79c72a3048fe5d6242027980336ac6ca3bf82a1ffca,
  0xcda7052dc1ba65da6b0f796d0a0f6599b1570be2b03fa2608d5468834e21ca3f,
  0x53dc84f9bc73183f345221723e5dffed448399c2eec60b8d1d6fbc75147ae2c6,
  0x175b600fcc67754593a2ecccfbe12507ba6d79584982a5d563b26c44775c1e62,
  0xc49a42e92725d90deae6dd395ebbd18258a9f1d82acfd43aaac968cdf0727002,
  0xe8f8283b8e9a509fc0caa16c9e409e1132ac853a83c62f22eeab41c81b68f969]

private def p7_1V : List Nat := [
  0xace9daee30c4aef59ee81e9a51f94e5c1304d08ddb42dfeaadbd5b331918762,
  0xc74533a2a025bae5102921f2f10126fb617239e26856c031cb316dc11e46fa26,
  0x2b5091181b2c7925b1eedec2569a8407789b8b9be0829c7e4b7813df240c8c8,
  0x2cfa2f1ca13078532ba8369d84ec3172eefb99ab47094aea908d41878f0ae1fb,
  0x91e57d46f4abec09f894d2507c5c2373b7d3684616a096a217a21d689c181b05,
  0x82fbbce3113e6451ed3eb9919fd33d0eacbd98818dd08f1f3c98c0f038875fe9,
  0xf39d24a919aea61d9322b57a023b184c11ec80be93cba4c6a25f4ace95b25387,
  0xe82fc9d5ab8bd12c78d77c8136eddb4f190eedc554c85fc5b039608b6a3256f4]

private def p7_2F : List Nat := [
  0x53b1cce792b534476d36ad15e3fab1cfc44ff54f6c8624c08ab28150dc6e8d46,
  0xfd5688b672ff7ec3b44b5c7126c8a1e34bfc8b3cc86e8bba7ac8cfde1214f8c0,
  0x70e5824e8351c2c160361bb1fb011ff8ea50303732b3199fa0c4f33b0edeb49,
  0x12f86b7faa62b60431e9c487aacca506f74cf1f019afdd8f5610bd7f0500f6df,
  0x2300cbd128969938105f4922116fb913223c8ca87e2e14bc0aa19f29d4c2df33,
  0xaf0fde3931d9c487b87430f8d236c81beeb1c6a4340e5cdf2ea64f09852e95ed,
  0xa698699c460ef6676afdcff2127d22df7b0d7e0b6aacb7b039c9ead8051bf4df,
  0x87862cb6febfe39cb699ec7d31f61e7fcf5d824377c3363f6b5b343d0e712ca3,
  0x1]

private def p7_2U : List Nat := [
  0x5c2c8aa04908950ddac38f074887aff9df82c4816ac90d3f0c37c647248b5d9d,
  0xa87ec7f587b069769554a8a89af1563120a1836024fa922b67274b94f7a9d4de,
  0xfcf2c3c3ea81405f24f77b0a80f224a44907b493fb820732621ba2a2e176409e,
  0x7f1762d4223fd6df34ff97da303ba95d992a2bb055feda0ca50653d99c2c6dd7,
  0xfcaa4b78b8dc4a0d1cc639884b9f38055c381119a9e41d9d76811cde599b2838,
  0x9781a59f2ec77300028aa7ac2051e69440766c653b3df4ad1d7fc5341431cc06,
  0x881b7b3a19ffc41e5f600e558616d0b7d5117c2f30708fd5ecd5d9268e80ffad]

private def p7_2V : List Nat := [
  0xc6228e33b1b5a7faed42ca19dd92eb75c388bccd6d2c557b424aefe7b91660ed,
  0xb1d058e4ddb19ff2a2da8d23dc8291f75f998dce4ec28f15b9514135e92898dd,
  0xe9f895074c45c556cfbe121cf7ac8a7f98288ed1252ed9d9a3324e105373ec2c,
  0x9dd30f90bc4774c99f657f8b9df28720be5ca0d4802845c52e6cb43847e15ab5,
  0x4d47db12c64794794761c99f8ebe002f5890f1a7a2bb1071648200ce5489542d,
  0xab3953ba25386fcc008bfa3038b9a90f555347e9d8c3e2934f46be9ed66bbe25,
  0x725192b2883dab20bcb13b5663eb0078c370038f94434cf2c8cd689f7b2c9c8f,
  0x3db50d8a18a773973849a760838d69a2d738dabd9e2df0133fadba7907d9f50c]

private theorem q3_no_root : ∀ x : Fin p256, polyEval q3F x ≠ 0 :=
  poly_no_root_of_cert q3F q3U q3V (by decide) (by decide) (by decide)
private theorem q5_0_no_root : ∀ x : Fin p256, polyEval q5_0F x ≠ 0 :=
  poly_no_root_of_cert q5_0F q5_0U q5_0V (by decide) (by decide) (by decide)
private theorem q5_1_no_root : ∀ x : Fin p256, polyEval q5_1F x ≠ 0 :=
  poly_no_root_of_cert q5_1F q5_1U q5_1V (by decide) (by decide) (by decide)
private theorem p7_0_no_root : ∀ x : Fin p256, polyEval p7_0F x ≠ 0 :=
  poly_no_root_of_cert p7_0F p7_0U p7_0V (by decide) (by decide) (by decide)
private theorem p7_1_no_root : ∀ x : Fin p256, polyEval p7_1F x ≠ 0 :=
  poly_no_root_of_cert p7_1F p7_1U p7_1V (by decide) (by decide) (by decide)
private theorem p7_2_no_root : ∀ x : Fin p256, polyEval p7_2F x ≠ 0 :=
  poly_no_root_of_cert p7_2F p7_2U p7_2V (by decide) (by decide) (by decide)

private noncomputable def y2List : List Nat := [4 * b256 % p256, (4 * (p256 - 3)) % p256, 0, 4]
private noncomputable def psi3List : List Nat :=
  [(p256 - 9) % p256, 12 * b256 % p256, (p256 - 18) % p256, 0, 3]
private noncomputable def f4List : List Nat :=
  [(54 + 16 * (p256 - b256 * b256 % p256)) % p256, 24 * b256 % p256, (p256 - 90) % p256,
   40 * b256 % p256, (p256 - 30) % p256, 0, 2]
private noncomputable def psi5List : List Nat :=
  polyNorm (polySub (polyMul (polyMul y2List y2List) f4List)
    (polyMul psi3List (polyMul psi3List psi3List)))
private noncomputable def psi7List : List Nat :=
  polyNorm (polySub (polyMul psi5List (polyMul psi3List (polyMul psi3List psi3List)))
    (polyMul (polyMul y2List y2List) (polyMul f4List (polyMul f4List f4List))))

private theorem psi3_factor_cert :
    polyNorm (polyMul (polyMul [3] [(p256 - r3Nat) % p256, 1]) q3F) = polyNorm psi3List := by decide
private theorem psi5_factor_cert :
    polyNorm (polyMul [5] (polyMul (polyMul [(p256 - r5aNat) % p256, 1]
      [(p256 - r5bNat) % p256, 1]) (polyMul q5_0F q5_1F))) = psi5List := by decide
private theorem psi7_factor_cert :
    polyNorm (polyMul [7] (polyMul p7_0F (polyMul p7_1F p7_2F))) = psi7List := by decide
private theorem r3_not_onCurve :
    ∀ y : Fin p256, y ^ 2 ≠ toFp r3Nat ^ 3 - 3 * toFp r3Nat + toFp b256 :=
  twist_x_not_onCurve r3Nat (by decide)
private theorem r5a_not_onCurve :
    ∀ y : Fin p256, y ^ 2 ≠ toFp r5aNat ^ 3 - 3 * toFp r5aNat + toFp b256 :=
  twist_x_not_onCurve r5aNat (by decide)
private theorem r5b_not_onCurve :
    ∀ y : Fin p256, y ^ 2 ≠ toFp r5bNat ^ 3 - 3 * toFp r5bNat + toFp b256 :=
  twist_x_not_onCurve r5bNat (by decide)

private theorem polyEval_psi3List (x : Fin p256) : polyEval psi3List x = psi3Poly x := by
  unfold psi3List psi3Poly
  simp only [polyEval_cons, polyEval_nil]
  have h0 : toFp 0 = 0 := rfl
  have h3 : toFp 3 = 3 := rfl
  have h9 : toFp ((p256 - 9) % p256) = -9 := by decide
  have h18 : toFp ((p256 - 18) % p256) = -18 := by decide
  have h12b : toFp (12 * b256 % p256) = 12 * toFp b256 := by decide
  rw [h0, h3, h9, h18, h12b]
  grobner

private theorem polyEval_y2List (x : Fin p256) : polyEval y2List x = y2Poly x := by
  unfold y2List y2Poly
  simp only [polyEval_cons, polyEval_nil]
  have h0 : toFp 0 = 0 := rfl
  have h4 : toFp 4 = 4 := rfl
  have hm12 : toFp (4 * (p256 - 3) % p256) = -12 := by decide
  have h4b : toFp (4 * b256 % p256) = 4 * toFp b256 := by decide
  rw [h0, h4, hm12, h4b]
  grobner

private theorem polyEval_f4List (x : Fin p256) : polyEval f4List x = f4Poly x := by
  unfold f4List f4Poly
  simp only [polyEval_cons, polyEval_nil]
  have h0 : toFp 0 = 0 := rfl
  have h2 : toFp 2 = 2 := rfl
  have hm30 : toFp ((p256 - 30) % p256) = -30 := by decide
  have hm90 : toFp ((p256 - 90) % p256) = -90 := by decide
  have h40b : toFp (40 * b256 % p256) = 40 * toFp b256 := by decide
  have h24b : toFp (24 * b256 % p256) = 24 * toFp b256 := by decide
  have hc0 : toFp ((54 + 16 * (p256 - b256 * b256 % p256)) % p256) = 54 - 16 * toFp b256 ^ 2 := by
    decide
  rw [h0, h2, hm30, hm90, h40b, h24b, hc0]
  grobner

private theorem polyEval_psi5List (x : Fin p256) : polyEval psi5List x = psi5Poly x := by
  unfold psi5List psi5Poly
  rw [polyEval_norm, polyEval_sub, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
    polyEval_y2List, polyEval_f4List, polyEval_psi3List]
  grobner

private theorem polyEval_psi7List (x : Fin p256) : polyEval psi7List x = psi7Poly x := by
  unfold psi7List psi7Poly
  rw [polyEval_norm, polyEval_sub, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
    polyEval_mul, polyEval_mul, polyEval_mul, polyEval_psi5List, polyEval_psi3List,
    polyEval_y2List, polyEval_f4List]
  grobner

private theorem fin_mul_ne_zero {a b : Fin p256} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  exact hb (fp_mul_cancel ha (by rw [hab, Fin.mul_zero]))

private theorem polyEval_linear {r : Nat} (hr : r < p256) (x : Fin p256) :
    polyEval [(p256 - r) % p256, 1] x = x - toFp r := by
  simp only [polyEval_cons, polyEval_nil]
  have h1 : toFp 1 = 1 := rfl
  have hneg : toFp ((p256 - r) % p256) = -toFp r := by
    have hsum : toFp ((p256 - r) % p256) + toFp r = 0 := by
      apply Fin.ext
      change ((p256 - r) % p256 % p256 + r % p256) % p256 = 0
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hr]
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · rw [Nat.mod_eq_of_lt (by omega : p256 - r < p256),
          show p256 - r + r = p256 by omega, Nat.mod_self]
    grobner
  rw [h1, hneg]
  grobner

private theorem fin_cub_eq (x : Fin p256) :
    x ^ 2 * x + (-3) * x + toFp b256 = x ^ 3 - 3 * x + toFp b256 := by
  grobner

/-- **Unconditional Non-Existence of 3-, 5-, and 7-Torsion on NIST P-256
(`p256_no_3_5_7_torsion`):**
For EVERY finite point `(x, y)` on NIST P-256 (`y^2 = x^3 - 3x + b` in `Fin p256`):
`y ≠ 0`, `ψ₃(x) ≠ 0`, `ψ₅(x) ≠ 0`, and `ψ₇(x) ≠ 0`. -/
theorem p256_no_3_5_7_torsion {x y : Fin p256} (hc : y ^ 2 = x ^ 3 - 3 * x + toFp b256) :
    y ≠ 0 ∧ psi3Poly x ≠ 0 ∧ psi5Poly x ≠ 0 ∧ psi7Poly x ≠ 0 := by
  have hy : y ≠ 0 := by
    intro h0
    subst h0
    apply p256_no_two_torsion x.val
    have ha256 : toFp a256 = -3 := by decide
    have hval : toFp (fpAdd (fpAdd (fpMul (fpSqr x.val) x.val) (fpMul a256 x.val)) b256) = 0 := by
      simp only [toFp_add, toFp_mul, toFp_sqr, ha256,
        show toFp x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)]
      have h0sq : (0 : Fin p256) ^ 2 = 0 := by
        rw [fin_pow_eq_toFp]
        rfl
      rw [h0sq] at hc
      exact (fin_cub_eq x).trans hc.symm
    have hv := congrArg Fin.val hval
    rw [toFp_val_of_lt (fpAdd_lt _ _)] at hv
    exact hv
  have h3 : psi3Poly x ≠ 0 := by
    have he := congrArg (fun g => polyEval g x) psi3_factor_cert
    rw [polyEval_norm, polyEval_norm, polyEval_psi3List, polyEval_mul, polyEval_mul] at he
    rw [← he]
    have hxne : x - toFp r3Nat ≠ 0 := fun h => by
      have hx : x = toFp r3Nat := by grobner
      subst hx
      exact r3_not_onCurve y hc
    have hc3 : polyEval [3] x = 3 := by
      simp only [polyEval_cons, polyEval_nil, Fin.mul_zero, Fin.add_zero]
      rfl
    rw [hc3, polyEval_linear (by decide)]
    exact fin_mul_ne_zero (fin_mul_ne_zero (by decide) hxne) (q3_no_root x)
  have h5 : psi5Poly x ≠ 0 := by
    have he := congrArg (fun g => polyEval g x) psi5_factor_cert
    rw [polyEval_norm, polyEval_psi5List, polyEval_mul, polyEval_mul, polyEval_mul,
      polyEval_mul] at he
    rw [← he]
    have hxnea : x - toFp r5aNat ≠ 0 := fun h => by
      have hx : x = toFp r5aNat := by grobner
      subst hx
      exact r5a_not_onCurve y hc
    have hxneb : x - toFp r5bNat ≠ 0 := fun h => by
      have hx : x = toFp r5bNat := by grobner
      subst hx
      exact r5b_not_onCurve y hc
    have hc5 : polyEval [5] x = 5 := by
      simp only [polyEval_cons, polyEval_nil, Fin.mul_zero, Fin.add_zero]
      rfl
    rw [hc5, polyEval_linear (by decide), polyEval_linear (by decide)]
    exact fin_mul_ne_zero (by decide)
      (fin_mul_ne_zero (fin_mul_ne_zero hxnea hxneb)
        (fin_mul_ne_zero (q5_0_no_root x) (q5_1_no_root x)))
  have h7 : psi7Poly x ≠ 0 := by
    have he := congrArg (fun g => polyEval g x) psi7_factor_cert
    rw [polyEval_norm, polyEval_psi7List, polyEval_mul, polyEval_mul, polyEval_mul] at he
    rw [← he]
    have hc7 : polyEval [7] x = 7 := by
      simp only [polyEval_cons, polyEval_nil, Fin.mul_zero, Fin.add_zero]
      rfl
    rw [hc7]
    exact fin_mul_ne_zero (by decide)
      (fin_mul_ne_zero (p7_0_no_root x) (fin_mul_ne_zero (p7_1_no_root x) (p7_2_no_root x)))
  exact ⟨hy, h3, h5, h7⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
