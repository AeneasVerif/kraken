/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.P256JacBridge

/-!
# 2Y-Scaled Jacobian/Co-Z Formulas, Signed Booth `w=3`, & SafeGCD Constants (`Curve2YMath`)

Pure zero-Kraken-TCB mathematical specification and algebraic correctness proofs for every
high-level algorithm in `p256_ecdh_1core.S`:
1. **9-Slot Bytecode Semantics (`Bc9Op`, `evalBc9Fp`, `evalBc9Mont`):** exact Montgomery-domain
   homomorphism `fromMont_evalBc9Mont` and encodings matching `.rodata` (`0xc70..0xd0e`).
2. **2Y-Scaled Jacobian & Co-Z Point Arithmetic (`Pt2Y`, `Pt2Y.represents`):**
   - `bcDblu2yProg` (`DBLU`): `(P) ↦ (P', 2P, Z1 = 2y)`
   - `bcZaddu2yProg` (`ZADDU`): `(P, Q, Z) ↦ (P', P+Q, Z', H)`
   - `bcBwdPtProg` (`bwd_pt`): backward affine normalization `(X, 2Y, Z⁻¹, H) ↦ (x, 2y, (Z/H)⁻¹)`
   - `bcDbl2yProg` (`dbl_2y`): 2Y-scaled Jacobian doubling (handling `O`, `2`-torsion, finite)
   - `bcMadd2yProg` (`madd_2y_8m3s`): 2Y-scaled mixed addition + `R == Q` detection (`Z'=0 ∧ r=0`).
3. **Signed Booth `w=3` Recoding (`booth3Digit`, `booth3Acc`):** exact telescoping identity
   `booth3Acc k 0 = k` and unconditional exception-freedom for all `0 ≤ k < n256` (including
   `k = n256 - 2` at window 0 and `k = 0`).
4. **SafeGCD #1 (`constE0Mont = 2⁻⁸⁸ mod p`) & SafeGCD #2 (`constE0Fin = 2⁻²¹⁶ mod p`):**
   exact modular inversion theorems + `g ≡ 0` zero-output theorem.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. 9-Slot Bytecode Language (`Bc9Op`) & Montgomery Homomorphism -/

/-- Decoded `p256_ecdh_1core` bytecode instruction on 9 stack-allocated field slots `S0..S8`. -/
inductive Bc9Op where
  | mul (dst s1 s2 : Fin 9)
  | sqr (dst s1 : Fin 9)
  | add (dst s1 s2 : Fin 9)
  | sub (dst s1 s2 : Fin 9)
  deriving DecidableEq, Repr

/-- Exact 16-bit halfword encoding matching `.macro B_OP op, dst, s1, s2=0`. -/
def Bc9Op.encode : Bc9Op → BitVec 16
  | .mul d s1 s2 => BitVec.ofNat 16 (s2.val * 256 + s1.val * 16 + d.val)
  | .sqr d s1 => BitVec.ofNat 16 (0x1000 + s1.val * 16 + d.val)
  | .add d s1 s2 => BitVec.ofNat 16 (0x2000 + s2.val * 256 + s1.val * 16 + d.val)
  | .sub d s1 s2 => BitVec.ofNat 16 (0x3000 + s2.val * 256 + s1.val * 16 + d.val)

/-- Standard-domain (`F_{p256}`) single-op bytecode semantics. -/
noncomputable def evalBc9OpFp (op : Bc9Op) (S : Fin 9 → Nat) : Fin 9 → Nat :=
  match op with
  | .mul d s1 s2 => fun i => if i = d then fpMul (S s1) (S s2) else S i
  | .sqr d s1 => fun i => if i = d then fpSqr (S s1) else S i
  | .add d s1 s2 => fun i => if i = d then fpAdd (S s1) (S s2) else S i
  | .sub d s1 s2 => fun i => if i = d then fpSub (S s1) (S s2) else S i

/-- Montgomery-domain (`F_{p256}`) single-op bytecode semantics. -/
noncomputable def evalBc9OpMont (op : Bc9Op) (S : Fin 9 → Nat) : Fin 9 → Nat :=
  match op with
  | .mul d s1 s2 => fun i => if i = d then montMul (S s1) (S s2) else S i
  | .sqr d s1 => fun i => if i = d then montMul (S s1) (S s1) else S i
  | .add d s1 s2 => fun i => if i = d then fpAdd (S s1) (S s2) else S i
  | .sub d s1 s2 => fun i => if i = d then fpSub (S s1) (S s2) else S i

noncomputable def evalBc9Fp : List Bc9Op → (Fin 9 → Nat) → (Fin 9 → Nat)
  | [], S => S
  | op :: ops, S => evalBc9Fp ops (evalBc9OpFp op S)

noncomputable def evalBc9Mont : List Bc9Op → (Fin 9 → Nat) → (Fin 9 → Nat)
  | [], S => S
  | op :: ops, S => evalBc9Mont ops (evalBc9OpMont op S)

theorem fromMont_evalBc9OpMont (op : Bc9Op) (S : Fin 9 → Nat) (i : Fin 9) :
    fromMont (evalBc9OpMont op S i) = evalBc9OpFp op (fun j => fromMont (S j)) i := by
  cases op <;> dsimp only [evalBc9OpMont, evalBc9OpFp] <;> split
  · exact fromMont_montMul _ _
  · rfl
  · exact fromMont_montSqr _
  · rfl
  · exact fromMont_fpAdd _ _
  · rfl
  · exact fromMont_fpSub _ _
  · rfl

theorem evalBc9Mont_nil (S : Fin 9 → Nat) : evalBc9Mont [] S = S := rfl
theorem evalBc9Mont_cons (op : Bc9Op) (ops : List Bc9Op) (S : Fin 9 → Nat) :
    evalBc9Mont (op :: ops) S = evalBc9Mont ops (evalBc9OpMont op S) := rfl
theorem evalBc9Fp_nil (S : Fin 9 → Nat) : evalBc9Fp [] S = S := rfl
theorem evalBc9Fp_cons (op : Bc9Op) (ops : List Bc9Op) (S : Fin 9 → Nat) :
    evalBc9Fp (op :: ops) S = evalBc9Fp ops (evalBc9OpFp op S) := rfl

theorem fromMont_evalBc9Mont (ops : List Bc9Op) (S : Fin 9 → Nat) (i : Fin 9) :
    fromMont (evalBc9Mont ops S i) = evalBc9Fp ops (fun j => fromMont (S j)) i := by
  induction ops generalizing S with
  | nil => rw [evalBc9Mont_nil, evalBc9Fp_nil]
  | cons op rest ih =>
    rw [evalBc9Mont_cons, evalBc9Fp_cons, ih (evalBc9OpMont op S)]
    have hfun : (fun j => fromMont (evalBc9OpMont op S j)) =
        evalBc9OpFp op (fun j => fromMont (S j)) :=
      funext (fromMont_evalBc9OpMont op S)
    rw [hfun]

theorem evalBc9Mont_congr (ops : List Bc9Op) {S₁ S₂ : Fin 9 → Nat}
    (heq : ∀ i, S₁ i % p256 = S₂ i % p256) (i : Fin 9) :
    evalBc9Mont ops S₁ i % p256 = evalBc9Mont ops S₂ i % p256 := by
  induction ops generalizing S₁ S₂ with
  | nil => exact heq i
  | cons op rest ih =>
    apply ih
    intro j
    cases op <;> dsimp only [evalBc9OpMont] <;> split
    · unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mul_mod (S₁ _), heq, heq,
        ← Nat.mul_mod (S₂ _), ← Nat.mul_mod]
    · exact heq j
    · unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mul_mod (S₁ _), heq,
        ← Nat.mul_mod (S₂ _), ← Nat.mul_mod]
    · exact heq j
    · unfold fpAdd; rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, heq, heq, ← Nat.add_mod]
    · exact heq j
    · unfold fpSub; rw [heq, heq]
    · exact heq j

/-! ## 2. The 5 Concrete Bytecode Programs of `p256_ecdh_1core` -/

def bcDblu2yProg : List Bc9Op :=
  [ .add 7 3 3, .sqr 4 7, .mul 5 2 4, .sqr 1 4, .sqr 4 2, .sub 4 4 0, .add 6 4 4, .add 4 4 6,
    .sqr 2 4, .add 6 5 5, .sub 2 2 6, .sub 6 5 2, .mul 3 4 6, .add 3 3 3, .sub 3 3 1 ]

def bcZaddu2yProg : List Bc9Op :=
  [ .sub 8 2 0, .add 8 8 8, .mul 7 7 8, .sqr 4 8, .mul 6 2 4, .mul 0 0 4, .sub 4 3 1,
    .sub 5 6 0, .mul 5 1 5, .add 1 5 5, .sqr 2 4, .sub 2 2 0, .sub 2 2 6, .sub 3 0 2,
    .mul 3 4 3, .sub 3 3 5, .add 3 3 3 ]

def bcBwdPtProg : List Bc9Op :=
  [ .sqr 4 7, .mul 5 4 7, .mul 0 2 4, .mul 1 3 5, .mul 7 7 8 ]

def bcDbl2yProg : List Bc9Op :=
  [ .sqr 6 2, .sqr 5 1, .mul 2 1 2, .add 7 0 6, .sub 6 0 6, .add 8 6 6, .add 6 8 6, .sqr 1 5,
    .mul 7 7 6, .mul 5 5 0, .sqr 0 7, .add 6 5 5, .sub 0 0 6, .sub 5 5 0, .mul 5 5 7,
    .add 5 5 5, .sub 1 5 1 ]

def bcMadd2yProg : List Bc9Op :=
  [ .sqr 5 2, .mul 6 3 5, .sub 6 6 0, .mul 7 2 5, .add 8 6 6, .mul 2 8 2, .mul 7 7 4, .sub 7 7 1,
    .sqr 5 8, .mul 8 6 5, .mul 6 0 5, .sqr 0 7, .add 5 6 6, .sub 0 0 8, .sub 0 0 5, .sub 5 6 0,
    .mul 5 5 7, .mul 6 8 1, .sub 5 5 6, .add 1 5 5 ]

/-! ## 3. 2Y-Scaled Jacobian Representation & Bytecode Correctness Proofs -/

/-- 2Y-scaled Jacobian triple `(X, Y', Z)` where `Y' = 2·Y`, representing `(X/Z², Y'/(2·Z³))`. -/
structure Pt2Y where
  X : Nat
  Y2 : Nat
  Z : Nat

/-- Standard-domain `Pt2Y` representation of an affine point `A : AffPt`. -/
def Pt2Y.represents (P : Pt2Y) : AffPt → Prop
  | .inf => P.Z % p256 = 0
  | .pt x y =>
    P.Z % p256 ≠ 0 ∧
    FpCong (P.X : Int) ((x : Int) * P.Z * P.Z) ∧
    FpCong (P.Y2 : Int) (2 * (y : Int) * P.Z * P.Z * P.Z)

/-- Montgomery-domain `Pt2Y` representation of an affine point `A : AffPt`. -/
def Pt2Y.representsMont (P : Pt2Y) (A : AffPt) : Prop :=
  Pt2Y.represents ⟨fromMont P.X, fromMont P.Y2, fromMont P.Z⟩ A

private theorem fpCong_of_nat_mod {a b : Nat} (h : a % p256 = b % p256) :
    FpCong (a : Int) (b : Int) := by
  unfold FpCong
  simpa [Int.natCast_emod] using congrArg (fun n : Nat => (n : Int)) h

private theorem fpMul_cong {a b : Nat} {ai bi : Int}
    (ha : FpCong (a : Int) ai) (hb : FpCong (b : Int) bi) :
    FpCong ((fpMul a b : Nat) : Int) (ai * bi) :=
  fpCong_trans (fpMul_int_cast a b) (fpCong_mul ha hb)

private theorem fpSqr_cong {a : Nat} {ai : Int} (ha : FpCong (a : Int) ai) :
    FpCong ((fpSqr a : Nat) : Int) (ai * ai) :=
  fpCong_trans (fpSqr_int_cast a) (fpCong_mul ha ha)

private theorem fpAdd_cong {a b : Nat} {ai bi : Int}
    (ha : FpCong (a : Int) ai) (hb : FpCong (b : Int) bi) :
    FpCong ((fpAdd a b : Nat) : Int) (ai + bi) :=
  fpCong_trans (fpAdd_int_cast a b) (fpCong_add ha hb)

private theorem fpSub_cong {a b : Nat} {ai bi : Int}
    (ha : FpCong (a : Int) ai) (hb : FpCong (b : Int) bi) :
    FpCong ((fpSub a b : Nat) : Int) (ai - bi) :=
  fpCong_trans (fpSub_int_cast a b) (fpCong_sub ha hb)

private theorem nat_mod_ne_zero_of_fpCong_ne {a : Nat} {ai : Int}
    (ha : FpCong (a : Int) ai) (hnz : ¬ FpCong ai 0) : a % p256 ≠ 0 := by
  intro h0
  apply hnz
  refine fpCong_trans (fpCong_symm ha) ?_
  unfold FpCong
  rw [← Int.natCast_emod, h0]; rfl

private theorem fpCong_ne_zero_of_nat_mod {a : Nat} (h : a % p256 ≠ 0) :
    ¬ FpCong (a : Int) 0 := by
  intro h0
  apply h
  unfold FpCong at h0
  have : ((a % p256 : Nat) : Int) = 0 := by rwa [Int.natCast_emod]
  exact Int.ofNat.inj this

private structure Slots9 where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat

private noncomputable def Slots9.ofFn (S : Fin 9 → Nat) : Slots9 :=
  ⟨S 0, S 1, S 2, S 3, S 4, S 5, S 6, S 7, S 8⟩

private noncomputable def Slots9.get (st : Slots9) : Fin 9 → Nat
  | ⟨0, _⟩ => st.s0 | ⟨1, _⟩ => st.s1 | ⟨2, _⟩ => st.s2 | ⟨3, _⟩ => st.s3 | ⟨4, _⟩ => st.s4
  | ⟨5, _⟩ => st.s5 | ⟨6, _⟩ => st.s6 | ⟨7, _⟩ => st.s7 | ⟨8, _⟩ => st.s8

private noncomputable def Slots9.set (st : Slots9) (d : Fin 9) (v : Nat) : Slots9 :=
  match d with
  | ⟨0, _⟩ => { st with s0 := v } | ⟨1, _⟩ => { st with s1 := v }
  | ⟨2, _⟩ => { st with s2 := v } | ⟨3, _⟩ => { st with s3 := v }
  | ⟨4, _⟩ => { st with s4 := v } | ⟨5, _⟩ => { st with s5 := v }
  | ⟨6, _⟩ => { st with s6 := v } | ⟨7, _⟩ => { st with s7 := v }
  | ⟨8, _⟩ => { st with s8 := v }

private noncomputable def evalBc9OpS9 (op : Bc9Op) (st : Slots9) : Slots9 :=
  match op with
  | .mul d a b => st.set d (fpMul (st.get a) (st.get b))
  | .sqr d a => st.set d (fpSqr (st.get a))
  | .add d a b => st.set d (fpAdd (st.get a) (st.get b))
  | .sub d a b => st.set d (fpSub (st.get a) (st.get b))

private noncomputable def evalBc9S9 : List Bc9Op → Slots9 → Slots9
  | [], st => st
  | op :: ops, st => evalBc9S9 ops (evalBc9OpS9 op st)

private theorem Slots9.get_set (st : Slots9) (d i : Fin 9) (v : Nat) :
    (st.set d v).get i = if i = d then v else st.get i := by
  match d with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ =>
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl

private theorem evalBc9Fp_eq_s9 (ops : List Bc9Op) (S : Fin 9 → Nat) :
    evalBc9Fp ops S = (evalBc9S9 ops (Slots9.ofFn S)).get := by
  suffices h : ∀ (ops : List Bc9Op) (st : Slots9),
      evalBc9Fp ops st.get = (evalBc9S9 ops st).get by
    have h0 : (Slots9.ofFn S).get = S := funext fun i => by
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
    rw [← h ops (Slots9.ofFn S), h0]
  intro ops
  induction ops with
  | nil => intro _; rfl
  | cons op rest ih =>
    intro st
    simp only [evalBc9Fp, evalBc9S9]
    rw [← ih (evalBc9OpS9 op st)]
    congr 1
    funext i
    cases op <;> simp [evalBc9OpFp, evalBc9OpS9, Slots9.get_set]

/-- **Correctness of `bc_dblu_2y`:** from `S 0 ≡ 1, S 2 ≡ x, S 3 ≡ y` for on-curve `(x, y)`
with `y ≠ 0`, outputs co-Z 2Y-scaled `(S' 5, S' 1, S' 7) ~ P` and `(S' 2, S' 3, S' 7) ~ 2P`. -/
theorem bcDblu2y_spec {S : Fin 9 → Nat} {x y : Nat}
    (hP : (AffPt.pt x y).onCurve) (hy0 : y ≠ 0)
    (hS0 : FpCong (S 0 : Int) 1) (hS2 : FpCong (S 2 : Int) x) (hS3 : FpCong (S 3 : Int) y) :
    let S' := evalBc9Fp bcDblu2yProg S
    Pt2Y.represents ⟨S' 5, S' 1, S' 7⟩ (.pt x y) ∧
    Pt2Y.represents ⟨S' 2, S' 3, S' 7⟩ (affAdd (.pt x y) (.pt x y)) := by
  dsimp only
  rw [evalBc9Fp_eq_s9]
  dsimp only [bcDblu2yProg, evalBc9S9, evalBc9OpS9, Slots9.ofFn, Slots9.get, Slots9.set]
  have hy_nz : ¬ FpCong (y : Int) 0 := fun h0 => hy0 (fpCong_nat_eq hP.2.1 p256_pos h0)
  have h2y_nz : ¬ FpCong (2 * (y : Int)) 0 := fun h0 =>
    (fpCong_mul_zero_iff h0).elim fpCong_two_ne_zero hy_nz
  let z1 : Int := 2 * y
  have cZ1 : FpCong ((fpAdd (S 3) (S 3) : Nat) : Int) z1 := by
    have h := fpAdd_cong hS3 hS3
    simpa [z1, show (y : Int) + y = 2 * y by omega] using h
  have cS4_1 := fpSqr_cong cZ1
  have cS5 := fpMul_cong hS2 cS4_1
  have cS1 := fpSqr_cong cS4_1
  have cS4_2 := fpSub_cong (fpSqr_cong hS2) hS0
  have cS6_1 := fpAdd_cong cS4_2 cS4_2
  have cM : FpCong ((fpAdd (fpSub (fpSqr (S 2)) (S 0)) (fpAdd (fpSub (fpSqr (S 2)) (S 0))
      (fpSub (fpSqr (S 2)) (S 0))) : Nat) : Int) (3 * (x : Int) * x - 3) := by
    have h := fpAdd_cong cS4_2 cS6_1
    have heq : (x : Int) * x - 1 + ((x : Int) * x - 1 + ((x : Int) * x - 1)) =
        3 * (x : Int) * x - 3 := by grind
    rwa [heq] at h
  have hZ1_nz : fpAdd (S 3) (S 3) % p256 ≠ 0 := nat_mod_ne_zero_of_fpCong_ne cZ1 h2y_nz
  refine ⟨⟨hZ1_nz, ?_, ?_⟩, ?_⟩
  · exact fpCong_trans cS5 (fpCong_trans (by congr 1; grind)
      (fpCong_symm (fpCong_mul (fpCong_mul (fpCong_refl (x : Int)) cZ1) cZ1)))
  · exact fpCong_trans cS1 (fpCong_trans (by dsimp only [z1]; congr 1; grind)
      (fpCong_symm (fpCong_mul (fpCong_mul (fpCong_mul (fpCong_refl (2 *
        (y : Int))) cZ1) cZ1) cZ1)))
  · cases h2P : affAdd (.pt x y) (.pt x y) with
    | inf => exact absurd ((affAdd_pt_eq_pt_iff hP hP).1.mp h2P).2 (by simp [hy0])
    | pt x3 y3 =>
      obtain ⟨_, _, lam, hs⟩ := (affAdd_pt_eq_pt_iff hP hP).2 x3 y3 h2P
      have hlam : FpCong (z1 * lam) (3 * (x : Int) * x - 3) := by
        simpa [z1, show (y : Int) + y = 2 * (y : Int) by omega,
          show (x : Int) * x + x * x + x * x - 3 = 3 * (x : Int) * x - 3 by grind] using hs.hslope
      have cM' : FpCong ((fpAdd (fpSub (fpSqr (S 2)) (S 0)) (fpAdd (fpSub (fpSqr (S 2)) (S 0))
          (fpSub (fpSqr (S 2)) (S 0))) : Nat) : Int) (z1 * lam) :=
        fpCong_trans cM (fpCong_symm hlam)
      have cX2 := fpSub_cong (fpSqr_cong cM') (fpAdd_cong cS5 cS5)
      have heqX2 : z1 * lam * (z1 * lam) - (x * (z1 * z1) + x * (z1 * z1)) =
          (lam * lam - 2 * x) * z1 * z1 := by grind
      rw [heqX2] at cX2
      have cY2 := fpSub_cong (fpAdd_cong (fpMul_cong cM' (fpSub_cong cS5 cX2))
        (fpMul_cong cM' (fpSub_cong cS5 cX2))) cS1
      have heqY2 : z1 * lam * ((x : Int) * (z1 * z1) - (lam * lam - 2 * x) * z1 * z1) +
          z1 * lam * ((x : Int) * (z1 * z1) - (lam * lam - 2 * x) * z1 * z1) -
          z1 * z1 * (z1 * z1) =
          2 * (lam * (x - (lam * lam - 2 * x)) - y) * z1 * z1 * z1 := by
        dsimp only [z1]; grind
      rw [heqY2] at cY2
      have hx3' : FpCong (lam * lam - 2 * (x : Int)) (x3 : Int) :=
        fpCong_symm (by simpa [show lam * lam - x - x = lam * lam - 2 * x by omega] using hs.hx3)
      have hy3' : FpCong (lam * ((x : Int) - (lam * lam - 2 * x)) - y) (y3 : Int) :=
        fpCong_trans (fpCong_sub (fpCong_mul (fpCong_refl lam)
          (fpCong_sub (fpCong_refl (x : Int)) hx3')) (fpCong_refl (y : Int)))
          (fpCong_symm hs.hy3)
      refine ⟨hZ1_nz, ?_, ?_⟩
      · exact fpCong_trans cX2 (fpCong_mul (fpCong_mul hx3' (fpCong_symm cZ1)) (fpCong_symm cZ1))
      · exact fpCong_trans cY2 (fpCong_mul (fpCong_mul (fpCong_mul
          (fpCong_mul (fpCong_refl 2) hy3') (fpCong_symm cZ1)) (fpCong_symm cZ1)) (fpCong_symm cZ1))

/-- **Correctness of `bc_zaddu_2y`:** from co-Z `(S 0, S 1, S 7) ~ P1` and `(S 2, S 3, S 7) ~ P2`
with `x1 ≠ x2`, updates `S' 7 = S 7 * S' 8`, `(S' 0, S' 1, S' 7) ~ P1`, and
`(S' 2, S' 3, S' 7) ~ P1 + P2`. -/
theorem bcZaddu2y_spec {S : Fin 9 → Nat} {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve) (hne : x1 ≠ x2)
    (hP1 : Pt2Y.represents ⟨S 0, S 1, S 7⟩ (.pt x1 y1))
    (hP2 : Pt2Y.represents ⟨S 2, S 3, S 7⟩ (.pt x2 y2)) :
    let S' := evalBc9Fp bcZaddu2yProg S
    S' 7 % p256 = fpMul (S 7) (S' 8) ∧
    Pt2Y.represents ⟨S' 0, S' 1, S' 7⟩ (.pt x1 y1) ∧
    Pt2Y.represents ⟨S' 2, S' 3, S' 7⟩ (affAdd (.pt x1 y1) (.pt x2 y2)) := by
  dsimp only
  rw [evalBc9Fp_eq_s9]
  dsimp only [bcZaddu2yProg, evalBc9S9, evalBc9OpS9, Slots9.ofFn, Slots9.get, Slots9.set]
  rcases hP1 with ⟨hZ_nz, hX1, hY1⟩
  dsimp only at hZ_nz hX1 hY1
  rcases hP2 with ⟨_, hX2, hY2⟩
  let Z : Int := S 7
  let dx : Int := (x2 : Int) - x1
  have hZnz : ¬ FpCong Z 0 := fpCong_ne_zero_of_nat_mod hZ_nz
  have hdx_nz : ¬ FpCong dx 0 := fun h0 =>
    hne (fpCong_nat_eq h2.1 h1.1 (fpCong_zero_iff.mp h0)).symm
  let H : Int := 2 * dx * Z * Z
  have cH : FpCong ((fpAdd (fpSub (S 2) (S 0)) (fpSub (S 2) (S 0)) : Nat) : Int) H := by
    have h := fpAdd_cong (fpSub_cong hX2 hX1) (fpSub_cong hX2 hX1)
    have heq : (x2 : Int) * Z * Z - x1 * Z * Z + (x2 * Z * Z - x1 * Z * Z) = H := by
      dsimp only [H, dx]; grind
    rwa [heq] at h
  have cZn : FpCong ((fpMul (S 7) _ : Nat) : Int) (Z * H) := fpMul_cong (fpCong_refl Z) cH
  have hH_nz : ¬ FpCong H 0 := fun h0 => by
    dsimp only [H] at h0
    rcases fpCong_mul_zero_iff h0 with h3 | h1z
    · rcases fpCong_mul_zero_iff h3 with h2z | h1z
      · exact (fpCong_mul_zero_iff h2z).elim fpCong_two_ne_zero hdx_nz
      · exact hZnz h1z
    · exact hZnz h1z
  have hZn_nz : fpMul (S 7) (fpAdd (fpSub (S 2) (S 0)) (fpSub (S 2) (S 0))) % p256 ≠ 0 :=
    nat_mod_ne_zero_of_fpCong_ne cZn (fun h0 => (fpCong_mul_zero_iff h0).elim hZnz hH_nz)
  have cH2 := fpSqr_cong cH
  have cW2 := fpMul_cong hX2 cH2
  have cW1 := fpMul_cong hX1 cH2
  have cR := fpSub_cong hY2 hY1
  have cS5 := fpMul_cong hY1 (fpSub_cong cW2 cW1)
  have cY1p := fpAdd_cong cS5 cS5
  refine ⟨Nat.mod_eq_of_lt (fpMul_lt _ _), ⟨hZn_nz, ?_, ?_⟩, ?_⟩
  · exact fpCong_trans cW1 (fpCong_trans (by congr 1; grind)
      (fpCong_symm (fpCong_mul (fpCong_mul (fpCong_refl (x1 : Int)) cZn) cZn)))
  · exact fpCong_trans cY1p (fpCong_trans (by dsimp only [H, dx]; congr 1; grind)
      (fpCong_symm (fpCong_mul (fpCong_mul (fpCong_mul (fpCong_refl (2 *
        (y1 : Int))) cZn) cZn) cZn)))
  · cases hAdd : affAdd (.pt x1 y1) (.pt x2 y2) with
    | inf => exact absurd ((affAdd_pt_eq_pt_iff h1 h2).1.mp hAdd).1 hne
    | pt x3 y3 =>
      obtain ⟨_, _, lam, hs⟩ := (affAdd_pt_eq_pt_iff h1 h2).2 x3 y3 hAdd
      have cR' : FpCong ((fpSub (S 3) (S 1) : Nat) : Int) (lam * (Z * H)) := by
        refine fpCong_trans cR ?_
        have h1' : 2 * (y2 : Int) * Z * Z * Z - 2 * y1 * Z * Z * Z =
            2 * ((y2 : Int) - y1) * Z * Z * Z := by grind
        rw [h1']
        have h2' := fpCong_mul (fpCong_mul (fpCong_refl 2) (fpCong_symm hs.hline))
          (fpCong_refl (Z * Z * Z))
        have h3' : 2 * (dx * lam) * (Z * Z * Z) = lam * (Z * H) := by dsimp only [H, dx]; grind
        have h4' : 2 * ((y2 : Int) - y1) * Z * Z * Z = 2 * ((y2 : Int) - y1) * (Z * Z * Z) := by
          grind
        rw [h4']; exact fpCong_trans h2' (by rw [h3'])
      have cX3 := fpSub_cong (fpSub_cong (fpSqr_cong cR') cW1) cW2
      have heqX3 : lam * (Z * H) * (lam * (Z * H)) - x1 * Z * Z * (H * H) - x2 * Z * Z * (H * H) =
          (lam * lam - x1 - x2) * (Z * H) * (Z * H) := by grind
      rw [heqX3] at cX3
      have cY3 := fpAdd_cong (fpSub_cong (fpMul_cong cR' (fpSub_cong cW1 cX3)) cS5)
        (fpSub_cong (fpMul_cong cR' (fpSub_cong cW1 cX3)) cS5)
      have heqY3 : lam * (Z * H) * (x1 * Z * Z * (H * H) - (lam * lam - x1 -
        x2) * (Z * H) * (Z * H)) -
          2 * y1 * Z * Z * Z * (x2 * Z * Z * (H * H) - x1 * Z * Z * (H * H)) +
          (lam * (Z * H) * (x1 * Z * Z * (H * H) - (lam * lam - x1 - x2) * (Z * H) * (Z * H)) -
          2 * y1 * Z * Z * Z * (x2 * Z * Z * (H * H) - x1 * Z * Z * (H * H))) =
          2 * (lam * (x1 - (lam * lam - x1 - x2)) - y1) * (Z * H) * (Z * H) * (Z * H) := by
        dsimp only [H, dx]; grind
      rw [heqY3] at cY3
      have hy3' : FpCong (lam * ((x1 : Int) - (lam * lam - x1 - x2)) - y1) (y3 : Int) :=
        fpCong_trans (fpCong_sub (fpCong_mul (fpCong_refl lam)
          (fpCong_sub (fpCong_refl (x1 : Int)) (fpCong_symm hs.hx3))) (fpCong_refl (y1 : Int)))
          (fpCong_symm hs.hy3)
      refine ⟨hZn_nz, ?_, ?_⟩
      · exact fpCong_trans cX3 (fpCong_mul (fpCong_mul (fpCong_symm hs.hx3) (fpCong_symm cZn))
          (fpCong_symm cZn))
      · exact fpCong_trans cY3 (fpCong_mul (fpCong_mul (fpCong_mul
          (fpCong_mul (fpCong_refl 2) hy3') (fpCong_symm cZn)) (fpCong_symm cZn)) (fpCong_symm cZn))

/-- **Correctness of `bc_bwd_pt`:** normalizes `(S 2, S 3, Z) ~ (x, y)` using `S 7 = Z⁻¹` to
`S' 0 ≡ x`, `S' 1 ≡ 2·y`, and advances `S' 7 = Z⁻¹ · S 8 = Zprev⁻¹`. -/
theorem bcBwdPt_spec {S : Fin 9 → Nat} {Z Zprev x y : Nat}
    (hrep : Pt2Y.represents ⟨S 2, S 3, Z⟩ (.pt x y))
    (hinv : FpCong ((Z : Int) * (S 7 : Int)) 1)
    (hZeq : FpCong (Z : Int) ((Zprev : Int) * (S 8 : Int))) :
    let S' := evalBc9Fp bcBwdPtProg S
    FpCong (S' 0 : Int) x ∧
    FpCong (S' 1 : Int) (2 * (y : Int)) ∧
    FpCong ((Zprev : Int) * (S' 7 : Int)) 1 := by
  dsimp only
  rw [evalBc9Fp_eq_s9]
  dsimp only [bcBwdPtProg, evalBc9S9, evalBc9OpS9, Slots9.ofFn, Slots9.get, Slots9.set]
  rcases hrep with ⟨_, hX, hY⟩
  have c4 := fpSqr_cong (fpCong_refl (S 7 : Int))
  have c5 := fpMul_cong c4 (fpCong_refl (S 7 : Int))
  refine ⟨?_, ?_, ?_⟩
  · have h1 := fpMul_cong hX c4
    have heq : (x : Int) * Z * Z * (S 7 * S 7) = x * ((Z * S 7) * (Z * S 7)) := by grind
    rw [heq] at h1
    exact fpCong_trans h1 (by simpa using fpCong_mul (fpCong_refl (x : Int)) (fpCong_mul hinv hinv))
  · have h1 := fpMul_cong hY c5
    have heq : 2 * (y : Int) * Z * Z * Z * (S 7 * S 7 * S 7) =
        2 * y * ((Z * S 7) * (Z * S 7) * (Z * S 7)) := by grind
    rw [heq] at h1
    exact fpCong_trans h1 (by
      simpa using fpCong_mul (fpCong_refl (2 * (y : Int))) (fpCong_mul (fpCong_mul hinv hinv) hinv))
  · have h2 : FpCong ((Zprev : Int) * (fpMul (S 7) (S 8) : Nat))
        (((Zprev : Int) * S 8) * S 7) := by
      have hm := fpMul_cong (fpCong_refl (S 7 : Int)) (fpCong_refl (S 8 : Int))
      have := fpCong_mul (fpCong_refl (Zprev : Int)) hm
      simpa [show (Zprev : Int) * ((S 7 : Int) * S 8) = ((Zprev : Int) * S 8) * S 7 by grind]
        using this
    exact fpCong_trans h2 (fpCong_trans (fpCong_mul (fpCong_symm hZeq) (fpCong_refl _)) hinv)

/-- **Correctness of `bc_dbl_2y`:** doubles any 2Y-scaled point `A`
(including `O` and `2`-torsion!). -/
theorem bcDbl2y_spec {S : Fin 9 → Nat} {A : AffPt}
    (hA : A.onCurve) (hrep : Pt2Y.represents ⟨S 0, S 1, S 2⟩ A) :
    let S' := evalBc9Fp bcDbl2yProg S
    Pt2Y.represents ⟨S' 0, S' 1, S' 2⟩ (affAdd A A) := by
  dsimp only
  rw [evalBc9Fp_eq_s9]
  dsimp only [bcDbl2yProg, evalBc9S9, evalBc9OpS9, Slots9.ofFn, Slots9.get, Slots9.set]
  cases A with
  | inf =>
    dsimp only [affAdd, Pt2Y.represents] at hrep ⊢
    unfold fpMul; rw [Nat.mod_mod, Nat.mul_mod, hrep]; simp
  | pt x y =>
    rcases hrep with ⟨hZ_nz, hX, hY⟩
    dsimp only at hZ_nz hX hY
    let Z : Int := S 2
    have hZnz : ¬ FpCong Z 0 := fpCong_ne_zero_of_nat_mod hZ_nz
    have cZ' : FpCong ((fpMul (S 1) (S 2) : Nat) : Int) (2 * (y : Int) * Z * Z * Z * Z) := by
      have h := fpMul_cong hY (fpCong_refl Z)
      simpa [show 2 * (y : Int) * Z * Z * Z * Z = 2 * (y : Int) * Z * Z * Z * Z from rfl] using h
    by_cases hy0 : y = 0
    · have hadd : affAdd (.pt x y) (.pt x y) = .inf := by simp [affAdd, hy0]
      rw [hadd]
      dsimp only [Pt2Y.represents]
      rw [hy0] at cZ'
      have h0 : FpCong ((fpMul (S 1) (S 2) : Nat) : Int) 0 := by simpa using cZ'
      exact fpCong_nat_eq (Nat.mod_lt _ p256_pos) p256_pos
        (fpCong_trans (by simp [FpCong]) h0)
    · have hy_nz : ¬ FpCong (y : Int) 0 := fun h0 => hy0 (fpCong_nat_eq hA.2.1 p256_pos h0)
      have hZ'_nz : fpMul (S 1) (S 2) % p256 ≠ 0 := nat_mod_ne_zero_of_fpCong_ne cZ' (fun h0 => by
        rcases fpCong_mul_zero_iff h0 with h5 | h1z
        · rcases fpCong_mul_zero_iff h5 with h4 | h1z
          · rcases fpCong_mul_zero_iff h4 with h3 | h1z
            · rcases fpCong_mul_zero_iff h3 with h2 | h1z
              · exact (fpCong_mul_zero_iff h2).elim fpCong_two_ne_zero hy_nz
              · exact hZnz h1z
            · exact hZnz h1z
          · exact hZnz h1z
        · exact hZnz h1z)
      cases h2A : affAdd (.pt x y) (.pt x y) with
      | inf => exact absurd ((affAdd_pt_eq_pt_iff hA hA).1.mp h2A).2 (by simp [hy0])
      | pt x3 y3 =>
        obtain ⟨_, _, lam, hs⟩ := (affAdd_pt_eq_pt_iff hA hA).2 x3 y3 h2A
        have hlam : FpCong (2 * (y : Int) * lam) (3 * (x : Int) * x - 3) := by
          simpa [show (y : Int) + y = 2 * (y : Int) by omega,
            show (x : Int) * x + x * x + x * x - 3 = 3 * (x : Int) * x - 3 by grind] using hs.hslope
        let Zn : Int := 2 * (y : Int) * Z * Z * Z * Z
        have cZ2 := fpSqr_cong (fpCong_refl Z)
        have cY2sq := fpSqr_cong hY
        have cA := fpAdd_cong hX cZ2
        have cB := fpSub_cong hX cZ2
        have c3B := fpAdd_cong (fpAdd_cong cB cB) cB
        have cY4 := fpSqr_cong cY2sq
        have cM : FpCong ((fpMul (fpAdd (S 0) (fpSqr (S 2)))
            (fpAdd (fpAdd (fpSub (S 0) (fpSqr (S 2))) (fpSub (S 0) (fpSqr (S 2))))
              (fpSub (S 0) (fpSqr (S 2)))) : Nat) : Int) (lam * Zn) :=
          fpCong_trans (fpMul_cong cA c3B) (by
            have h1 : ((x : Int) * Z * Z + Z * Z) *
                (((x : Int) * Z * Z - Z * Z + ((x : Int) * Z * Z - Z * Z)) +
                  ((x : Int) * Z * Z - Z * Z)) =
                (3 * (x : Int) * x - 3) * (Z * Z * Z * Z) := by grind
            rw [h1]
            have h2 := fpCong_mul (fpCong_symm hlam) (fpCong_refl (Z * Z * Z * Z))
            have h3 : 2 * (y : Int) * lam * (Z * Z * Z * Z) = lam * Zn := by dsimp only [Zn]; grind
            rwa [h3] at h2)
        have cS := fpMul_cong cY2sq hX
        have cX3 := fpSub_cong (fpSqr_cong cM) (fpAdd_cong cS cS)
        have heqX3 : lam * Zn * (lam * Zn) -
            (2 * (y : Int) * Z * Z * Z * (2 * y * Z * Z * Z) * (x * Z * Z) +
             2 * y * Z * Z * Z * (2 * y * Z * Z * Z) * (x * Z * Z)) =
            (lam * lam - 2 * x) * Zn * Zn := by dsimp only [Zn]; grind
        rw [heqX3] at cX3
        have cY3 := fpSub_cong (fpAdd_cong (fpMul_cong (fpSub_cong cS cX3) cM)
          (fpMul_cong (fpSub_cong cS cX3) cM)) cY4
        have heqY3 : (2 * (y : Int) * Z * Z * Z * (2 * y * Z * Z * Z) * (x * Z * Z) -
            (lam * lam - 2 * x) * Zn * Zn) * (lam * Zn) +
            (2 * y * Z * Z * Z * (2 * y * Z * Z * Z) * (x * Z * Z) -
            (lam * lam - 2 * x) * Zn * Zn) * (lam * Zn) -
            2 * y * Z * Z * Z * (2 * y * Z * Z * Z) *
            (2 * y * Z * Z * Z * (2 * y * Z * Z * Z)) =
            2 * (lam * (x - (lam * lam - 2 * x)) - y) * Zn * Zn * Zn := by
          dsimp only [Zn]; grind
        rw [heqY3] at cY3
        have hx3' : FpCong (lam * lam - 2 * (x : Int)) (x3 : Int) :=
          fpCong_symm (by simpa [show lam * lam - x - x = lam * lam - 2 * x by omega] using hs.hx3)
        have hy3' : FpCong (lam * ((x : Int) - (lam * lam - 2 * x)) - y) (y3 : Int) :=
          fpCong_trans (fpCong_sub (fpCong_mul (fpCong_refl lam)
            (fpCong_sub (fpCong_refl (x : Int)) hx3')) (fpCong_refl (y : Int)))
            (fpCong_symm hs.hy3)
        refine ⟨hZ'_nz, ?_, ?_⟩
        · exact fpCong_trans cX3 (fpCong_mul (fpCong_mul hx3' (fpCong_symm cZ')) (fpCong_symm cZ'))
        · exact fpCong_trans cY3 (fpCong_mul (fpCong_mul (fpCong_mul
            (fpCong_mul (fpCong_refl 2) hy3') (fpCong_symm cZ')) (fpCong_symm cZ'))
              (fpCong_symm cZ'))

/-- **Correctness of `bc_madd_2y_8m3s`:**
1. If `x1 ≠ x2`, `(S' 0, S' 1, S' 2) ~ P1 + P2` with `S' 2 % p256 ≠ 0`.
2. If `x1 = x2`, `S' 2 % p256 = 0` AND `S' 7 % p256 = 0 ↔ y1 = y2` (exact `R == Q` detector!). -/
theorem bcMadd2y_spec {S : Fin 9 → Nat} {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve)
    (hP1 : Pt2Y.represents ⟨S 0, S 1, S 2⟩ (.pt x1 y1))
    (hQx : FpCong (S 3 : Int) x2) (hQy : FpCong (S 4 : Int) (2 * (y2 : Int))) :
    let S' := evalBc9Fp bcMadd2yProg S
    (x1 ≠ x2 → Pt2Y.represents ⟨S' 0, S' 1, S' 2⟩ (affAdd (.pt x1 y1) (.pt x2 y2))) ∧
    (x1 = x2 → S' 2 % p256 = 0 ∧ (S' 7 % p256 = 0 ↔ y1 = y2)) := by
  dsimp only
  rw [evalBc9Fp_eq_s9]
  dsimp only [bcMadd2yProg, evalBc9S9, evalBc9OpS9, Slots9.ofFn, Slots9.get, Slots9.set]
  rcases hP1 with ⟨hZ_nz, hX1, hY1⟩
  dsimp only at hZ_nz hX1 hY1
  let Z : Int := S 2
  have hZnz : ¬ FpCong Z 0 := fpCong_ne_zero_of_nat_mod hZ_nz
  have cZ2 := fpSqr_cong (fpCong_refl Z)
  have cH := fpSub_cong (fpMul_cong hQx cZ2) hX1
  have cZ3 := fpMul_cong (fpCong_refl Z) cZ2
  have c2H := fpAdd_cong cH cH
  have cZ' := fpMul_cong c2H (fpCong_refl Z)
  have heqZ' : ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) * Z =
      2 * ((x2 : Int) - x1) * Z * Z * Z := by grind
  rw [heqZ'] at cZ'
  have cR := fpSub_cong (fpMul_cong cZ3 hQy) hY1
  have heqR : Z * (Z * Z) * (2 * (y2 : Int)) - 2 * y1 * Z * Z * Z =
      2 * ((y2 : Int) - y1) * Z * Z * Z := by grind
  rw [heqR] at cR
  constructor
  · intro hne
    have hdx_nz : ¬ FpCong ((x2 : Int) - x1) 0 := fun h0 =>
      hne (fpCong_nat_eq h2.1 h1.1 (fpCong_zero_iff.mp h0)).symm
    let Zn : Int := 2 * ((x2 : Int) - x1) * Z * Z * Z
    have hZ'_nz : fpMul (fpAdd (fpSub (fpMul (S 3) (fpSqr (S 2))) (S 0))
        (fpSub (fpMul (S 3) (fpSqr (S 2))) (S 0))) (S 2) % p256 ≠ 0 :=
      nat_mod_ne_zero_of_fpCong_ne cZ' (fun h0 => by
        rcases fpCong_mul_zero_iff h0 with h4 | h1z
        · rcases fpCong_mul_zero_iff h4 with h3 | h1z
          · rcases fpCong_mul_zero_iff h3 with h2 | h1z
            · exact (fpCong_mul_zero_iff h2).elim fpCong_two_ne_zero hdx_nz
            · exact hZnz h1z
          · exact hZnz h1z
        · exact hZnz h1z)
    cases hAdd : affAdd (.pt x1 y1) (.pt x2 y2) with
    | inf => exact absurd ((affAdd_pt_eq_pt_iff h1 h2).1.mp hAdd).1 hne
    | pt x3 y3 =>
      obtain ⟨_, _, lam, hs⟩ := (affAdd_pt_eq_pt_iff h1 h2).2 x3 y3 hAdd
      have cR' : FpCong ((fpSub (fpMul (fpMul (S 2) (fpSqr (S 2))) (S 4)) (S 1) : Nat) : Int)
          (lam * Zn) := fpCong_trans cR (by
        have h1' := fpCong_mul (fpCong_mul (fpCong_refl 2) (fpCong_symm hs.hline))
          (fpCong_refl (Z * Z * Z))
        have h2' : 2 * (((x2 : Int) - x1) * lam) * (Z * Z * Z) = lam * Zn := by
          dsimp only [Zn]; grind
        have h3' : 2 * ((y2 : Int) - y1) * Z * Z * Z = 2 * ((y2 : Int) - y1) * (Z * Z * Z) := by
          grind
        rw [h3']; exact fpCong_trans h1' (by rw [h2']))
      have cI := fpSqr_cong c2H
      have cJ := fpMul_cong cH cI
      have cV := fpMul_cong hX1 cI
      have cX3 := fpSub_cong (fpSub_cong (fpSqr_cong cR') cJ) (fpAdd_cong cV cV)
      have heqX3 : lam * Zn * (lam * Zn) -
          ((x2 : Int) * (Z * Z) - x1 * Z * Z) *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z))) -
          (x1 * Z * Z *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z))) +
           x1 * Z * Z *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)))) =
          (lam * lam - x1 - x2) * Zn * Zn := by dsimp only [Zn]; grind
      rw [heqX3] at cX3
      have cY3 := fpAdd_cong (fpSub_cong (fpMul_cong (fpSub_cong cV cX3) cR') (fpMul_cong cJ hY1))
        (fpSub_cong (fpMul_cong (fpSub_cong cV cX3) cR') (fpMul_cong cJ hY1))
      have heqY3 : (x1 * Z * Z *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z))) -
            (lam * lam - x1 - x2) * Zn * Zn) * (lam * Zn) -
          ((x2 : Int) * (Z * Z) - x1 * Z * Z) *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z))) *
            (2 * y1 * Z * Z * Z) +
          ((x1 * Z * Z *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z))) -
            (lam * lam - x1 - x2) * Zn * Zn) * (lam * Zn) -
          ((x2 : Int) * (Z * Z) - x1 * Z * Z) *
            (((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z)) *
             ((x2 : Int) * (Z * Z) - x1 * Z * Z + ((x2 : Int) * (Z * Z) - x1 * Z * Z))) *
            (2 * y1 * Z * Z * Z)) =
          2 * (lam * (x1 - (lam * lam - x1 - x2)) - y1) * Zn * Zn * Zn := by
        dsimp only [Zn]; grind
      rw [heqY3] at cY3
      have hy3' : FpCong (lam * ((x1 : Int) - (lam * lam - x1 - x2)) - y1) (y3 : Int) :=
        fpCong_trans (fpCong_sub (fpCong_mul (fpCong_refl lam)
          (fpCong_sub (fpCong_refl (x1 : Int)) (fpCong_symm hs.hx3))) (fpCong_refl (y1 : Int)))
          (fpCong_symm hs.hy3)
      refine ⟨hZ'_nz, ?_, ?_⟩
      · exact fpCong_trans cX3 (fpCong_mul (fpCong_mul (fpCong_symm hs.hx3) (fpCong_symm cZ'))
          (fpCong_symm cZ'))
      · exact fpCong_trans cY3 (fpCong_mul (fpCong_mul (fpCong_mul
          (fpCong_mul (fpCong_refl 2) hy3') (fpCong_symm cZ')) (fpCong_symm cZ')) (fpCong_symm cZ'))
  · intro heq
    subst heq
    have hZ0 : FpCong ((fpMul (fpAdd (fpSub (fpMul (S 3) (fpSqr (S 2))) (S 0))
        (fpSub (fpMul (S 3) (fpSqr (S 2))) (S 0))) (S 2) : Nat) : Int) 0 := by simpa using cZ'
    refine ⟨fpCong_nat_eq (Nat.mod_lt _ p256_pos) p256_pos
      (fpCong_trans (by simp [FpCong]) hZ0), ?_⟩
    constructor
    · intro hr0
      have h0 : FpCong (2 * ((y2 : Int) - y1) * Z * Z * Z) 0 :=
        fpCong_trans (fpCong_symm cR) (by unfold FpCong; rw [← Int.natCast_emod, hr0]; rfl)
      have hdy0 : FpCong ((y2 : Int) - y1) 0 := by
        rcases fpCong_mul_zero_iff h0 with h4 | h1z
        · rcases fpCong_mul_zero_iff h4 with h3 | h1z
          · rcases fpCong_mul_zero_iff h3 with h2 | h1z
            · exact (fpCong_mul_zero_iff h2).resolve_left fpCong_two_ne_zero
            · exact absurd h1z hZnz
          · exact absurd h1z hZnz
        · exact absurd h1z hZnz
      exact (fpCong_nat_eq h2.2.1 h1.2.1 (fpCong_zero_iff.mp hdy0)).symm
    · intro hyEq
      subst hyEq
      have h0 : FpCong ((fpSub (fpMul (fpMul (S 2) (fpSqr (S 2))) (S 4)) (S 1) : Nat) : Int) 0 := by
        simpa using cR
      exact fpCong_nat_eq (Nat.mod_lt _ p256_pos) p256_pos (fpCong_trans (by simp [FpCong]) h0)

/-! ## 4. Signed Booth `w=3` Recoding & Exception-Freedom -/

/-- Raw 4-bit Booth window `bits[3w+2 : 3w-1]` of `k` (with virtual bit `-1 = 0`). -/
def booth3Raw (k w : Nat) : Nat :=
  if w = 0 then (k * 2) % 16 else (k / 2 ^ (3 * w - 1)) % 16

/-- Sign bit of a 4-bit Booth window (`0` = positive, `1` = negative). -/
def booth3Sign (raw : Nat) : Nat := raw / 8

/-- Magnitude `∈ {0, 1, 2, 3, 4}` of a 4-bit Booth window. -/
def booth3Mag (raw : Nat) : Nat :=
  ((if raw / 8 = 1 then 15 - raw else raw) + 1) / 2

/-- Signed Booth `w=3` digit `∈ {-4..4}` at window `w`. -/
def booth3Digit (k w : Nat) : Int :=
  let r := booth3Raw k w
  if booth3Sign r = 1 then -(booth3Mag r : Int) else (booth3Mag r : Int)

/-- Top window 85 initial magnitude `((k >> 254) + 1) >> 1 ∈ {0, 1, 2}`. -/
def booth3InitMag (k : Nat) : Nat := (k / 2 ^ 254 + 1) / 2

/-- Running Booth scalar accumulator after processing windows `85` down to `w`. -/
def booth3Acc (k w : Nat) : Nat :=
  k / 8 ^ w + if w = 0 then 0 else (k / 2 ^ (3 * w - 1)) % 2

theorem booth3Digit_formula (r : Nat) (hr : r < 16) :
    (if booth3Sign r = 1 then -(booth3Mag r : Int) else (booth3Mag r : Int)) =
      (r % 2 : Int) + (r / 2 % 2 : Int) + 2 * (r / 4 % 2 : Int) - 4 * (r / 8 : Int) :=
  (by decide : ∀ r : Fin 16,
    (if booth3Sign r.val = 1 then -(booth3Mag r.val : Int) else (booth3Mag r.val : Int)) =
      (r.val % 2 : Int) + (r.val / 2 % 2 : Int) + 2 * (r.val / 4 % 2 : Int) - 4 * (r.val / 8 : Int))
    ⟨r, hr⟩

theorem booth3Mag_le_four (r : Nat) (hr : r < 16) : booth3Mag r ≤ 4 :=
  (by decide : ∀ r : Fin 16, booth3Mag r.val ≤ 4) ⟨r, hr⟩

theorem booth3Acc_85 {k : Nat} (hk : k < 2 ^ 256) :
    booth3Acc k 85 = booth3InitMag k := by
  unfold booth3Acc booth3InitMag
  have h8 : 8 ^ 85 = 2 ^ 255 := by decide
  have h254 : 3 * 85 - 1 = 254 := by decide
  have hlt4 : k / 2 ^ 254 < 4 := by
    have : 2 ^ 256 = 2 ^ 254 * 4 := by decide
    omega
  rw [h8, h254]
  have hdiv : k / 2 ^ 255 = (k / 2 ^ 254) / 2 := by rw [Nat.div_div_eq_div_mul]
  rw [hdiv]
  simp only [show (85 : Nat) ≠ 0 by decide, ↓reduceIte]
  omega

theorem booth3Acc_zero (k : Nat) : booth3Acc k 0 = k := by
  simp [booth3Acc]

/-- Exact Booth `w=3` recurrence: `acc(w) = 8 * acc(w + 1) + digit(w)` for ALL `k, w`! -/
theorem booth3Acc_step (k w : Nat) :
    (booth3Acc k w : Int) = 8 * (booth3Acc k (w + 1) : Int) + booth3Digit k w := by
  have hrlt : booth3Raw k w < 16 := by
    unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide)
  have hd := booth3Digit_formula (booth3Raw k w) hrlt
  change booth3Digit k w = _ at hd
  rw [hd]
  unfold booth3Acc booth3Raw
  cases w with
  | zero =>
    simp only [↓reduceIte, Nat.pow_zero, Nat.div_one, Nat.add_zero,
      show (1 : Nat) ≠ 0 by decide, show 3 * 1 - 1 = 2 by decide]
    have hdiv8 : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
    have hdiv4 : k / 2 ^ 2 % 2 = (k % 8) / 4 := by
      have : k / 4 = 2 * (k / 8) + (k % 8) / 4 := by omega
      omega
    have hr : (k * 2) % 16 = 2 * (k % 8) := by omega
    rw [hdiv4, hr]
    omega
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hne2 : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
    simp only [hne, hne2, ↓reduceIte]
    have hp1 : 8 ^ (m + 1) = 2 ^ (3 * (m + 1) - 1) * 2 := calc
      8 ^ (m + 1) = (2 ^ 3) ^ (m + 1) := rfl
      _ = 2 ^ (3 * (m + 1)) := (Nat.pow_mul 2 3 (m + 1)).symm
      _ = 2 ^ ((3 * (m + 1) - 1) + 1) := rfl
      _ = 2 ^ (3 * (m + 1) - 1) * 2 := Nat.pow_succ 2 _
    have hp2 : 8 ^ (m + 2) = 2 ^ (3 * (m + 1) - 1) * 16 := calc
      8 ^ (m + 2) = (2 ^ 3) ^ (m + 2) := rfl
      _ = 2 ^ (3 * (m + 2)) := (Nat.pow_mul 2 3 (m + 2)).symm
      _ = 2 ^ ((3 * (m + 1) - 1) + 4) := rfl
      _ = 2 ^ (3 * (m + 1) - 1) * 16 := Nat.pow_add 2 _ 4
    have hp3 : 2 ^ (3 * (m + 2) - 1) = 2 ^ (3 * (m + 1) - 1) * 8 := calc
      2 ^ (3 * (m + 2) - 1) = 2 ^ ((3 * (m + 1) - 1) + 3) := rfl
      _ = 2 ^ (3 * (m + 1) - 1) * 8 := Nat.pow_add 2 _ 3
    let q := k / 2 ^ (3 * (m + 1) - 1)
    have hq1 : k / 8 ^ (m + 1) = q / 2 := by rw [hp1, ← Nat.div_div_eq_div_mul]
    have hq2 : k / 8 ^ (m + 2) = q / 16 := by rw [hp2, ← Nat.div_div_eq_div_mul]
    have hq3 : k / 2 ^ (3 * (m + 2) - 1) = q / 8 := by rw [hp3, ← Nat.div_div_eq_div_mul]
    rw [hq1, hq2, hq3]
    change ((q / 2 + q % 2 : Nat) : Int) =
      8 * ((q / 16 + q / 8 % 2 : Nat) : Int) +
        (((q % 16) % 2 : Nat) + ((q % 16) / 2 % 2 : Nat) +
         2 * ((q % 16) / 4 % 2 : Nat) - 4 * ((q % 16) / 8 : Nat))
    omega

/-- **Exception-freedom of Booth `w=3` for `w ≥ 1`:** whenever `k < n256`, `acc(w+1) > 0`, and
`digit(w) ≠ 0`, we have `8 * acc(w+1) ≢ ±digit(w) (mod n256)`, so `x(8·acc(w+1)·P) ≠ x(d·P)`. -/
theorem booth3_window_ne_pm_of_pos {k w : Nat} (hk : k < n256) (hw : 1 ≤ w)
    (hacc : 0 < booth3Acc k (w + 1)) (_hdig : booth3Digit k w ≠ 0) :
    let s := 8 * booth3Acc k (w + 1)
    let m := booth3Mag (booth3Raw k w)
    (s + m) % n256 ≠ 0 ∧ (s - m) % n256 ≠ 0 ∧ m ≤ s := by
  have h8 : 64 ≤ 8 ^ (w + 1) := by
    have h2 : 2 ≤ w + 1 := by omega
    calc 64 = 8 ^ 2 := by decide
      _ ≤ 8 ^ (w + 1) := Nat.pow_le_pow_right (by decide) h2
  have hdiv : k / 8 ^ (w + 1) ≤ (n256 - 1) / 64 := by
    calc k / 8 ^ (w + 1) ≤ (n256 - 1) / 8 ^ (w + 1) := Nat.div_le_div_right (by omega)
      _ ≤ (n256 - 1) / 64 := Nat.div_le_div_left h8 (by decide)
  have hacc_le : booth3Acc k (w + 1) ≤ (n256 - 1) / 64 + 1 := by
    unfold booth3Acc
    have : (if w + 1 = 0 then 0 else k / 2 ^ (3 * (w + 1) - 1) % 2) ≤ 1 := by split <;> omega
    omega
  have hm_le : booth3Mag (booth3Raw k w) ≤ 4 := booth3Mag_le_four _ (by
    unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide))
  have hbound : 8 * ((n256 - 1) / 64 + 1) + 4 < n256 := by decide
  refine ⟨?_, ?_, by omega⟩
  · have hlt : 8 * booth3Acc k (w + 1) + booth3Mag (booth3Raw k w) < n256 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt : 8 * booth3Acc k (w + 1) - booth3Mag (booth3Raw k w) < n256 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega

/-- At window `0` with `1 ≤ k < n256`, `8 * acc(1)` and `d_0 ≠ 0` satisfy:
1. `8 * acc(1) + d_0 = k ≢ 0 (mod n256)` (so `R ≠ -Q`), AND
2. `R == Q` iff `k = n256 - 2` (in which case `2 * R = (n256 - 2) • P = k • P`!). -/
theorem booth3_win0_cases {k : Nat} (hk1 : 1 ≤ k) (hkn : k < n256)
    (hacc : 0 < booth3Acc k 1) (_hdig : booth3Digit k 0 ≠ 0) :
    let s := 8 * booth3Acc k 1
    let d := booth3Digit k 0
    (s : Int) + d = (k : Int) ∧
    (0 < (s : Int) + d ∧ (s : Int) + d < n256) ∧
    (((s : Int) - d) % (n256 : Int) = 0 ↔ k = n256 - 2) := by
  have hstep := booth3Acc_step k 0
  rw [booth3Acc_zero] at hstep
  simp only [Nat.zero_add] at hstep
  have hraw : booth3Raw k 0 < 16 := by unfold booth3Raw; exact Nat.mod_lt _ (by decide)
  have hm_le : booth3Mag (booth3Raw k 0) ≤ 4 := booth3Mag_le_four _ hraw
  have hd_bd : -4 ≤ booth3Digit k 0 ∧ booth3Digit k 0 ≤ 4 := by
    unfold booth3Digit; dsimp only; split <;> omega
  have hacc1_le : booth3Acc k 1 ≤ (n256 - 1) / 8 := by
    unfold booth3Acc
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.pow_one, show 3 * 1 - 1 = 2 by decide]
    have hn_mod : n256 % 8 = 1 := by decide
    omega
  have hn_mod : n256 % 8 = 1 := by decide
  refine ⟨hstep.symm, ⟨by omega, by omega⟩, ?_⟩
  constructor
  · intro hmod
    have hs_ge : 8 ≤ 8 * booth3Acc k 1 := by omega
    have hs_le : 8 * booth3Acc k 1 ≤ n256 - 1 := by omega
    have hdiff_lo : 4 ≤ (8 * booth3Acc k 1 : Int) - booth3Digit k 0 := by omega
    have hdiff_hi : (8 * booth3Acc k 1 : Int) - booth3Digit k 0 ≤ n256 + 3 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod
    rcases hdvd with ⟨c, hc⟩
    have hc1 : c = 1 := by
      have hn10 : (10 : Int) < n256 := by decide
      rcases (by omega : c ≤ 0 ∨ c = 1 ∨ c ≥ 2) with h0 | h1 | h2
      · have hle : (n256 : Int) * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h0
        omega
      · exact h1
      · have hge : (n256 : Int) * 2 ≤ (n256 : Int) * c :=
          Int.mul_le_mul_of_nonneg_left h2 (by omega)
        omega
    rw [hc1, Int.mul_one] at hc
    have hn8 : (n256 : Int) % 8 = 1 := by decide
    omega
  · intro hkEq
    subst hkEq
    have h1 : booth3Acc (n256 - 2) 1 = (n256 - 1) / 8 := by decide
    have h2 : booth3Digit (n256 - 2) 0 = -1 := by decide
    rw [h1, h2]
    decide

/-! ## 5. SafeGCD #1 (`constE0Mont`) & SafeGCD #2 (`constE0Fin`) Constants -/

/-- `const_e0_mont = 2⁻⁸⁸ mod p256` (`2⁶⁰⁰ · constE0Mont ≡ R² mod p256`). -/
def constE0Mont : Nat :=
  0x0000000000000000000000ffffffff0000000100000000000000000000000100

/-- `const_e0_fin = 2⁻²¹⁶ mod p256` (`2⁶⁰⁰ · constE0Fin ≡ 2³⁸⁴ mod p256`). -/
def constE0Fin : Nat :=
  0x000001ff_fffffe00_00000200_000000ff_ffffff00_00000300_000000ff_ffffff00

theorem constE0Mont_lt : constE0Mont < p256 := by decide
theorem constE0Fin_lt : constE0Fin < p256 := by decide

theorem constE0Mont_spec :
    (2 ^ 600 * constE0Mont) % p256 = p256R2 := by decide

theorem constE0Fin_spec :
    (2 ^ 600 * constE0Fin) % p256 = (2 ^ 384) % p256 := by decide

/-- SafeGCD #1 recovery: if `g` is Montgomery `Z * R` (`Z % p256 ≠ 0`) and
`d * g ≡ 2^600 * constE0Mont (mod p256)`, then `fromMont d` is the exact modular inverse of `Z`! -/
theorem safegcd_e0_mont_recovery {Z Zm d : Nat}
    (_hZ : Z % p256 ≠ 0) (hZm : FpCong (Zm : Int) ((Z : Int) * p256R))
    (hd : FpCong ((d : Int) * Zm) ((2 ^ 600 : Nat) * constE0Mont)) :
    FpCong ((Z : Int) * (fromMont d : Int)) 1 := by
  have h1 : FpCong (((2 ^ 600 : Nat) * constE0Mont : Nat) : Int) ((p256R : Int) * p256R) := by
    have hc : (2 ^ 600 * constE0Mont) % p256 = (p256R * p256R) % p256 :=
      constE0Mont_spec.trans p256R2_mod_eq.symm
    exact fpCong_of_nat_mod hc
  have h2 : FpCong ((d : Int) * (Z * p256R)) ((p256R : Int) * p256R) :=
    fpCong_trans (fpCong_mul (fpCong_refl (d : Int)) (fpCong_symm hZm)) (fpCong_trans hd h1)
  have hR_inv : FpCong ((p256R : Int) * p256RInv) 1 := by
    have : (p256R * p256RInv) % p256 = 1 % p256 := by rw [p256R_mul_RInv]; decide
    exact fpCong_of_nat_mod this
  have hR_nz : ¬ FpCong (p256R : Int) 0 := by decide
  have h3 : FpCong ((d : Int) * Z) p256R := by
    refine fpCong_cancel_left hR_nz ?_
    simpa [show (p256R : Int) * ((d : Int) * Z) = (d : Int) * (Z * p256R) by grind] using h2
  have h4 := fpCong_mul h3 (fpCong_refl (p256RInv : Int))
  have h5 : FpCong ((Z : Int) * (fromMont d : Int)) ((d : Int) * Z * p256RInv) := by
    have hf : FpCong (fromMont d : Int) ((d : Int) * p256RInv) := by
      unfold fromMont FpCong; simp [Int.natCast_emod, Int.natCast_mul]
    have hm := fpCong_mul (fpCong_refl (Z : Int)) hf
    simpa [show (Z : Int) * ((d : Int) * p256RInv) = (d : Int) * Z * p256RInv by grind] using hm
  exact fpCong_trans h5 (fpCong_trans h4 hR_inv)

/-- SafeGCD #2 direct affine x-recovery (ZERO `from_mont`!):
if `X_m ≡ x * Z^2 * R`, `Z_m ≡ Z * R` (`Z % p256 ≠ 0`), and `d * Z_m ≡ 2^600 * constE0Fin`,
then `montMul X_m (montMul d d) = x % p256`! -/
theorem safegcd_e0_fin_recovery {x Z Xm Zm d : Nat}
    (hZ : Z % p256 ≠ 0)
    (hXm : FpCong (Xm : Int) ((x : Int) * Z * Z * p256R))
    (hZm : FpCong (Zm : Int) ((Z : Int) * p256R))
    (hd : FpCong ((d : Int) * Zm) ((2 ^ 600 : Nat) * constE0Fin)) :
    montMul Xm (montMul d d) = x % p256 := by
  have hR_inv : FpCong ((p256R : Int) * p256RInv) 1 := by
    have : (p256R * p256RInv) % p256 = 1 % p256 := by rw [p256R_mul_RInv]; decide
    exact fpCong_of_nat_mod this
  have h384 : FpCong (((2 ^ 600 : Nat) * constE0Fin : Nat) : Int) ((2 ^ 384 : Nat) : Int) :=
    fpCong_of_nat_mod constE0Fin_spec
  have hdZ : FpCong ((d : Int) * Z * p256R) ((2 ^ 384 : Nat) : Int) := by
    have h1 := fpCong_trans (fpCong_mul (fpCong_refl (d : Int)) (fpCong_symm hZm))
      (fpCong_trans hd h384)
    simpa [Int.mul_assoc] using h1
  have hsq : FpCong ((d : Int) * d * (Z * Z) * (p256R * p256R)) ((p256R : Int) * p256R * p256R) :=
    by
    have h1 := fpCong_mul hdZ hdZ
    have hL : (d : Int) * Z * p256R * (d * Z * p256R) = d * d * (Z * Z) * (p256R * p256R) := by
      grind
    have hR : ((2 ^ 384 : Nat) : Int) * (2 ^ 384 : Nat) = (p256R : Int) * p256R * p256R := by
      have : (2 ^ 384 : Nat) * 2 ^ 384 = p256R * p256R * p256R := by decide
      exact_mod_cast this
    rwa [hL, hR] at h1
  have hR_nz : ¬ FpCong (p256R : Int) 0 := by decide
  have hZ_nz : ¬ FpCong (Z : Int) 0 := fpCong_ne_zero_of_nat_mod hZ
  have hd2Z2 : FpCong ((d : Int) * d * (Z * Z)) p256R := by
    refine fpCong_cancel_left hR_nz (fpCong_cancel_left hR_nz ?_)
    simpa [show (p256R : Int) * (p256R * ((d : Int) * d * (Z * Z))) =
      (d : Int) * d * (Z * Z) * (p256R * p256R) by grind,
      show (p256R : Int) * (p256R * p256R) = p256R * p256R * p256R by grind] using hsq
  have hmont : FpCong ((montMul Xm (montMul d d) : Nat) : Int)
      ((Xm : Int) * ((d : Int) * d * p256RInv) * p256RInv) := by
    unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul FpCong
    simp only [Int.natCast_emod, Int.natCast_mul, Int.mul_emod, Int.emod_emod]
  have hmulZ2 : FpCong ((Z : Int) * Z * (montMul Xm (montMul d d) : Nat))
      ((Z : Int) * Z * x) := by
    have h1 := fpCong_mul (fpCong_refl ((Z : Int) * Z)) hmont
    have h2 := fpCong_mul (fpCong_refl ((Z : Int) * Z))
      (fpCong_mul (fpCong_mul hXm (fpCong_refl ((d : Int) * d * p256RInv)))
        (fpCong_refl (p256RInv : Int)))
    have h3 : (Z : Int) * Z * ((x : Int) * Z * Z * p256R * (d * d * p256RInv) * p256RInv) =
        (Z : Int) * Z * x * ((d * d * (Z * Z)) * p256RInv) * (p256R * p256RInv) := by grind
    rw [h3] at h2
    have h4 := fpCong_mul (fpCong_mul (fpCong_refl ((Z : Int) * Z * x))
      (fpCong_trans (fpCong_mul hd2Z2 (fpCong_refl (p256RInv : Int))) hR_inv)) hR_inv
    simp only [Int.mul_one] at h4
    exact fpCong_trans h1 (fpCong_trans h2 h4)
  have hZ2_nz : ¬ FpCong ((Z : Int) * Z) 0 := fun h0 =>
    (fpCong_mul_zero_iff h0).elim hZ_nz hZ_nz
  exact fpCong_nat_eq (Nat.mod_lt _ p256_pos) (Nat.mod_lt _ p256_pos)
    (fpCong_trans (fpCong_cancel_left hZ2_nz hmulZ2) (by simp [FpCong]))

/-- SafeGCD #2 zero case: when `Z_m ≡ 0` (`k * P = O`), `d = 0` yields
`montMul X_m (montMul 0 0) = 0`. -/
theorem safegcd_e0_fin_zero (Xm : Nat) : montMul Xm (montMul 0 0) = 0 := by
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul; simp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
