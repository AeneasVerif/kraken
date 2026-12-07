/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.Examples.Bignum
import LeanQbe.T.FlatLemmas

/-!
# Bernstein-Yang Constant-Time `divstep` Math & Verified LeanQbe IR Kernels (`Divstep`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) port of Fiat-Crypto's `BYInv.v` single-step
Bernstein-Yang `divstep` arithmetic together with its 2×2 transition-matrix invariant and
branch-free constant-time LeanQbe IR kernels:

1. **Pure `Int` Bernstein-Yang `divstep` & 2×2 transition matrix invariant**:
   - `divstepSpec` (`BYInv.v:623`), `divstepSpecFull` (`BYInv.v:633`), `DivstepMat`, `divstepIter`.
   - `divstep_step_odd`, `divstep_step_mat` (`det = 2` and `M * (f, g) = (2 f', 2 g')`),
     `divstep_step_gcd`, `divstep_iter_invariant` (`det = 2^k`, `M_k * (f0, g0) = 2^k (f_k, g_k)`,
     `gcd f_k g_k = gcd f0 g0`), `divstep_modinv_corollary`, and `divstepSpecFull_step_inv`.
2. **Multi-limb saturated two's-complement model (`BYInv.v:47-1021`)**:
   - `twosComp`, `evalLimbs`, `evalTwosComp`, `satAdd`, `satOpp`, `satAshr1`, `satSelect`,
     `satMod2`, `divstepSat`.
   - `evalTwosComp_satAdd`, `evalTwosComp_satOpp`, `evalTwosComp_satAshr1`,
     `evalTwosComp_satSelect`, `evalTwosComp_satMod2`, `divstepSat_correct`, and
     `divstepSat_correct_full` (abstracting Montgomery `addMod`/`oppMod` cleanly).
3. **Branch-free constant-time LeanQbe IR kernels (`LeanQbe.T.Expr`, `.select` = `cmov`/`CSEL`)**:
   - `divstep64Fn` (`divstep64(out, d, f, g) -> d1`, writing `[f1, g1]` to `out`): single-word
     signed 64-bit CT `divstep`, zero branches, zero division.
   - `divstep4Fn` (`divstep4(out, d, pf, pg) -> d1`, writing 4-limb `f1` and 4-limb `g1` to `out`):
     256-bit (4×64-bit) saturated two's-complement CT `divstep` using `select4K`, `add4K`,
     `fshr`, and `ashr`, zero branches, zero division.
   - Weakest-precondition correctness proofs (`divstep64_wp`, `divstep4_wp`) and `*_wf`, `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.ByInv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Examples.Bignum

private theorem pow2_split {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc (2 : Nat) ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem int_pow2_split {w : Nat} (hw : 0 < w) :
    (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
  calc (2 : Int) ^ w = (2 : Int) ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * (2 : Int) ^ (w - 1) := by rw [Int.pow_succ, Int.mul_comm]

private theorem natCast_pow2 (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

/-! ## 1. Pure `Int` Bernstein-Yang `divstep` & Transition Matrix Invariant -/

@[expose] public section

/-- Single Bernstein-Yang `divstep` on `(d, f, g)` (`BYInv.v:623`).
Note: in Lean 4, `/` on `Int` is Euclidean/floor division for positive divisor `2`. -/
def divstepSpec (d f g : Int) : Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then
    (1 - d, g, (g - f) / 2)
  else
    (1 + d, f, (g + (g % 2) * f) / 2)

/-- Full 5-tuple Bernstein-Yang `divstep` tracking modular linear-combination state `(v, r)` mod `m`
(`BYInv.v:633`). -/
def divstepSpecFull (m d f g v r : Int) : Int × Int × Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then
    (1 - d, g, (g - f) / 2, (2 * r) % m, (r - v) % m)
  else
    (1 + d, f, (g + (g % 2) * f) / 2, (2 * v) % m, (r + (g % 2) * v) % m)

/-- 2×2 integer transition matrix `[[u, v], [q, r]]` for Bernstein-Yang `divstep`. -/
structure DivstepMat where
  u : Int
  v : Int
  q : Int
  r : Int
  deriving DecidableEq, Repr

def DivstepMat.id : DivstepMat := ⟨1, 0, 0, 1⟩

def DivstepMat.det (M : DivstepMat) : Int := M.u * M.r - M.v * M.q

def DivstepMat.mul (A B : DivstepMat) : DivstepMat :=
  ⟨A.u * B.u + A.v * B.q, A.u * B.v + A.v * B.r,
   A.q * B.u + A.r * B.q, A.q * B.v + A.r * B.r⟩

def DivstepMat.apply (M : DivstepMat) (f g : Int) : Int × Int :=
  (M.u * f + M.v * g, M.q * f + M.r * g)

/-- Per-step 2×2 transition matrix satisfying `M * (f, g)^T = 2 * (f', g')^T` and `det M = 2`. -/
def divstepMatStep (d _f g : Int) : DivstepMat :=
  if 0 < d ∧ g % 2 = 1 then ⟨0, 2, -1, 1⟩ else ⟨2, 0, g % 2, 1⟩

/-- `k`-fold iterate of `divstepSpec` together with its accumulated 2×2 transition matrix. -/
def divstepIter : Nat → Int → Int → Int → Int × Int × Int × DivstepMat
  | 0, d, f, g => (d, f, g, DivstepMat.id)
  | k + 1, d, f, g =>
    let (dk, fk, gk, mat) := divstepIter k d f g
    let (d', f', g') := divstepSpec dk fk gk
    (d', f', g', (divstepMatStep dk fk gk).mul mat)

end

public section

theorem DivstepMat.det_mul (A B : DivstepMat) : (A.mul B).det = A.det * B.det := by
  unfold DivstepMat.det DivstepMat.mul
  grind

theorem DivstepMat.apply_mul (A B : DivstepMat) (f g : Int) :
    (A.mul B).apply f g = A.apply (B.apply f g).1 (B.apply f g).2 := by
  unfold DivstepMat.apply DivstepMat.mul
  simp only [Prod.mk.injEq]
  constructor <;> grind

theorem divstep_step_odd {d f g : Int} (hf : f % 2 = 1) :
    (divstepSpec d f g).2.1 % 2 = 1 := by
  unfold divstepSpec
  split
  · rename_i h; exact h.2
  · exact hf

theorem divstep_step_mat {d f g : Int} (hf : f % 2 = 1) :
    let (_, f', g') := divstepSpec d f g
    let M := divstepMatStep d f g
    M.det = 2 ∧ M.apply f g = (2 * f', 2 * g') := by
  by_cases h : 0 < d ∧ g % 2 = 1
  · unfold divstepSpec divstepMatStep DivstepMat.det DivstepMat.apply
    simp only [h, and_self, ↓reduceIte, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
  · unfold divstepSpec divstepMatStep DivstepMat.det DivstepMat.apply
    rw [ite_eq_right h, ite_eq_right h]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, ?_⟩
    have hmod : g % 2 = 0 ∨ g % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

private theorem nat_gcd_two_mul_of_odd {a b : Nat} (ha : a % 2 = 1) :
    Nat.gcd a (2 * b) = Nat.gcd a b := by
  have hcop : Nat.Coprime 2 a := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, ha]
    decide
  rw [Nat.gcd_comm a (2 * b), hcop.gcd_mul_left_cancel b, Nat.gcd_comm]

private theorem int_gcd_two_mul_of_odd {f x : Int} (hf : f % 2 = 1) :
    Int.gcd f (2 * x) = Int.gcd f x := by
  unfold Int.gcd
  have hnat : (2 * x).natAbs = 2 * x.natAbs := Int.natAbs_mul 2 x
  have hodd : f.natAbs % 2 = 1 := by omega
  rw [hnat]
  exact nat_gcd_two_mul_of_odd hodd

private theorem int_gcd_add_right (a b : Int) : Int.gcd a (b + a) = Int.gcd a b := by
  have h1 : b + a = b + 1 * a := by omega
  rw [h1, Int.gcd_comm, Int.gcd_add_mul_right_left, Int.gcd_comm]

/-- A single Bernstein-Yang `divstep` preserves `Int.gcd f g` whenever `f` is odd. -/
theorem divstep_step_gcd {d f g : Int} (hf : f % 2 = 1) :
    let (_, f', g') := divstepSpec d f g
    Int.gcd f' g' = Int.gcd f g := by
  by_cases h : 0 < d ∧ g % 2 = 1
  · unfold divstepSpec
    rw [ite_eq_left h]
    dsimp only
    have h2g : 2 * ((g - f) / 2) = g - f := by omega
    rw [← int_gcd_two_mul_of_odd h.2, h2g]
    have hneg : Int.gcd g (g - f) = Int.gcd g (-f) := by
      have : g - f = (-f) + 1 * g := by omega
      rw [this, Int.gcd_comm, Int.gcd_add_mul_right_left, Int.gcd_comm]
    rw [hneg, Int.gcd_comm]
    simp [Int.gcd]
  · unfold divstepSpec
    rw [ite_eq_right h]
    dsimp only
    have hmod : g % 2 = 0 ∨ g % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0, Int.zero_mul, Int.add_zero]
      have h2g : 2 * (g / 2) = g := by omega
      rw [← int_gcd_two_mul_of_odd hf, h2g]
    · rw [h1, Int.one_mul]
      have h2g : 2 * ((g + f) / 2) = g + f := by omega
      rw [← int_gcd_two_mul_of_odd hf, h2g]
      exact int_gcd_add_right f g

/-- Main `k`-step Bernstein-Yang transition-matrix invariant:
after `k` steps from `(d0, f0, g0)` with `f0` odd:
1. `f_k` remains odd,
2. `det M_k = 2^k`,
3. `M_k * (f0, g0)^T = 2^k * (f_k, g_k)^T`,
4. `gcd(f_k, g_k) = gcd(f0, g0)`. -/
theorem divstep_iter_invariant (k : Nat) (d0 f0 g0 : Int) (hf0 : f0 % 2 = 1) :
    let (_, fk, gk, mat) := divstepIter k d0 f0 g0
    fk % 2 = 1 ∧
      mat.det = (2 : Int) ^ k ∧
      mat.apply f0 g0 = ((2 : Int) ^ k * fk, (2 : Int) ^ k * gk) ∧
      Int.gcd fk gk = Int.gcd f0 g0 := by
  induction k with
  | zero =>
    refine ⟨hf0, by decide, ?_, rfl⟩
    simp [DivstepMat.apply, DivstepMat.id]
  | succ k ih =>
    dsimp only [divstepIter]
    rcases hiter : divstepIter k d0 f0 g0 with ⟨dk, fk, gk, mat⟩
    rw [hiter] at ih
    obtain ⟨hfk_odd, hdet, happ, hgcd⟩ := ih
    have hstep_odd := divstep_step_odd (d := dk) (g := gk) hfk_odd
    have hstep_mat := divstep_step_mat (d := dk) (g := gk) hfk_odd
    have hstep_gcd := divstep_step_gcd (d := dk) (g := gk) hfk_odd
    rcases hsp : divstepSpec dk fk gk with ⟨d', f', g'⟩
    rw [hsp] at hstep_odd hstep_mat hstep_gcd
    obtain ⟨hmdet, hmapp⟩ := hstep_mat
    refine ⟨hstep_odd, ?_, ?_, hstep_gcd.trans hgcd⟩
    · rw [DivstepMat.det_mul, hmdet, hdet, Int.pow_succ, Int.mul_comm]
    · rw [DivstepMat.apply_mul, happ]
      have hlin : (divstepMatStep dk fk gk).apply ((2 : Int) ^ k * fk) ((2 : Int) ^ k * gk) =
          ((2 : Int) ^ k * ((divstepMatStep dk fk gk).apply fk gk).1,
           (2 : Int) ^ k * ((divstepMatStep dk fk gk).apply fk gk).2) := by
        unfold DivstepMat.apply
        simp only [Prod.mk.injEq]
        constructor <;> grind
      rw [hlin, hmapp]
      simp only [Prod.mk.injEq]
      constructor <;> (rw [Int.pow_succ]; grind)

/-- Modular inversion corollary: when `k` divsteps reduce `(m, g0)` to `(±1, 0)`,
`M_k.v * g0 ≡ ±2^k (mod m)`. -/
theorem divstep_modinv_corollary {k : Nat} {d0 m g0 s : Int} (hm : m % 2 = 1)
    (hres : let (_, fk, gk, _) := divstepIter k d0 m g0; fk = s ∧ gk = 0) :
    let (_, _, _, mat) := divstepIter k d0 m g0
    (mat.v * g0) % m = ((2 : Int) ^ k * s) % m := by
  have hinv := divstep_iter_invariant k d0 m g0 hm
  rcases hiter : divstepIter k d0 m g0 with ⟨dk, fk, gk, mat⟩
  rw [hiter] at hinv hres
  dsimp only at hinv hres ⊢
  obtain ⟨_, _, happ, _⟩ := hinv
  obtain ⟨hfk, _⟩ := hres
  unfold DivstepMat.apply at happ
  have heq : mat.u * m + mat.v * g0 = (2 : Int) ^ k * fk := (Prod.mk.inj happ).1
  rw [hfk] at heq
  rw [← heq, Int.mul_comm mat.u m, Int.mul_add_emod_self_left]

/-- Single-step invariant of `divstepSpecFull` (`BYInv.v:633`): preserves
`v * g0 ≡ p * f (mod m)` and `r * g0 ≡ p * g (mod m)` while doubling `p`. -/
theorem divstepSpecFull_step_inv {m d f g v r g0 p : Int} (hf : f % 2 = 1)
    (hv : (v * g0) % m = (p * f) % m) (hr : (r * g0) % m = (p * g) % m) :
    let (_, f', g', v', r') := divstepSpecFull m d f g v r
    (v' * g0) % m = (2 * p * f') % m ∧ (r' * g0) % m = (2 * p * g') % m := by
  have hmod_mul : ∀ a b : Int, (a % m * b) % m = (a * b) % m := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  by_cases h : 0 < d ∧ g % 2 = 1
  · unfold divstepSpecFull
    rw [ite_eq_left h]
    dsimp only
    have h2g : 2 * ((g - f) / 2) = g - f := by omega
    constructor
    · rw [hmod_mul, show 2 * r * g0 = 2 * (r * g0) by grind,
        Int.mul_emod, hr, ← Int.mul_emod, show 2 * (p * g) = 2 * p * g by grind]
    · have hmul2 : p * (g - f) = 2 * p * ((g - f) / 2) := by
        calc p * (g - f) = p * (2 * ((g - f) / 2)) := by rw [h2g]
          _ = 2 * p * ((g - f) / 2) := by grind
      rw [hmod_mul, show (r - v) * g0 = r * g0 - v * g0 by grind,
        Int.sub_emod, hr, hv, ← Int.sub_emod,
        show p * g - p * f = p * (g - f) by grind, hmul2]
  · unfold divstepSpecFull
    rw [ite_eq_right h]
    dsimp only
    have hmod : g % 2 = 0 ∨ g % 2 = 1 := by omega
    constructor
    · rw [hmod_mul, show 2 * v * g0 = 2 * (v * g0) by grind,
        Int.mul_emod, hv, ← Int.mul_emod, show 2 * (p * f) = 2 * p * f by grind]
    · rcases hmod with h0 | h1
      · rw [h0, Int.zero_mul, Int.add_zero, Int.zero_mul, Int.add_zero]
        have h2g : 2 * (g / 2) = g := by omega
        rw [hmod_mul, hr, show 2 * p * (g / 2) = p * (2 * (g / 2)) by grind, h2g]
      · rw [h1, Int.one_mul, Int.one_mul]
        have h2g : 2 * ((g + f) / 2) = g + f := by omega
        have hmul2 : p * (g + f) = 2 * p * ((g + f) / 2) := by
          calc p * (g + f) = p * (2 * ((g + f) / 2)) := by rw [h2g]
            _ = 2 * p * ((g + f) / 2) := by grind
        rw [hmod_mul, show (r + v) * g0 = r * g0 + v * g0 by grind,
          Int.add_emod, hr, hv, ← Int.add_emod,
          show p * g + p * f = p * (g + f) by grind, hmul2]

end

/-! ## 2. Multi-Limb Two's-Complement Saturated Model (`BYInv.v` Port) -/

@[expose] public section

/-- Signed `w`-bit two's complement interpretation of an unsigned `Nat`. -/
def twosComp (w : Nat) (x : Nat) : Int :=
  let r := x % 2 ^ w
  if r < 2 ^ (w - 1) then (r : Int) else (r : Int) - (2 ^ w : Nat)

/-- Little-endian unsigned value of `w`-bit limbs. -/
def evalLimbs (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ w * evalLimbs w xs

/-- Signed two's-complement value of `xs.length` limbs of width `w`. -/
def evalTwosComp (w : Nat) (xs : List Nat) : Int :=
  twosComp (w * xs.length) (evalLimbs w xs)

/-- Carry-propagating saturated multi-limb addition (dropping final carry, mod `2^(w*n)`). -/
def satAddCarry (w : Nat) : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | _, _, [] => []
  | c, a :: as, b :: bs =>
    let s := a + b + c
    (s % 2 ^ w) :: satAddCarry w (s / 2 ^ w) as bs

def satAdd (w : Nat) (xs ys : List Nat) : List Nat :=
  satAddCarry w 0 xs ys

def satZero (n : Nat) : List Nat := List.replicate n 0

def satOne : Nat → List Nat
  | 0 => []
  | n + 1 => 1 :: List.replicate n 0

def satOpp (w : Nat) (xs : List Nat) : List Nat :=
  satAdd w (satOne xs.length) (xs.map fun x => (2 ^ w - 1) - x)

/-- Arithmetic right shift by 1 on a saturated `w`-bit multi-limb two's-complement integer. -/
def satAshr1 (w : Nat) : List Nat → List Nat
  | [] => []
  | [x] =>
    let signBit := if x / 2 ^ (w - 1) = 0 then 0 else 2 ^ (w - 1)
    [x / 2 + signBit]
  | x :: y :: rest =>
    (x / 2 + (y % 2) * 2 ^ (w - 1)) :: satAshr1 w (y :: rest)

def satSelect (cond : Bool) (xs ys : List Nat) : List Nat :=
  if cond then ys else xs

def satMod2 (xs : List Nat) : Bool :=
  (xs.headD 0) % 2 == 1

/-- Pure multi-limb `BYInv.v` `divstep` model parameterized by abstract `addMod`/`oppMod`. -/
def divstepSat {M : Type} (w : Nat) (addMod : M → M → M) (oppMod : M → M) (zeroM : M)
    (d : Nat) (f g : List Nat) (v r : M) : Nat × List Nat × List Nat × M × M :=
  let cond := decide (0 < twosComp w d) && satMod2 g
  let d' := if cond then (2 ^ w - d % 2 ^ w) % 2 ^ w else d % 2 ^ w
  let f' := satSelect cond f g
  let g' := satSelect cond g (satOpp w f)
  let v' := if cond then r else v
  let v'' := addMod v' v'
  let r' := if cond then oppMod v else r
  let g0 := satMod2 g'
  let d'' := (d' + 1) % 2 ^ w
  let f'' := satSelect g0 (satZero f.length) f'
  let g'' := satAshr1 w (satAdd w g' f'')
  let v''' := if g0 then v' else zeroM
  let r'' := addMod r' v'''
  (d'', f', g'', v'', r'')

end

public section

theorem twosComp_bounds {w : Nat} (hw : 0 < w) (x : Nat) :
    -((2 : Int) ^ (w - 1)) ≤ twosComp w x ∧ twosComp w x < (2 : Int) ^ (w - 1) := by
  unfold twosComp
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow2_split hw
  have hlt : x % 2 ^ w < 2 ^ w := Nat.mod_lt x (Nat.pow_pos (by decide))
  dsimp only
  rw [← natCast_pow2 (w - 1)]
  split <;> omega

theorem twosComp_mod_eq {w : Nat} (_hw : 0 < w) (x : Nat) :
    twosComp w x % (2 : Int) ^ w = ((x % 2 ^ w : Nat) : Int) := by
  unfold twosComp
  have hlt : x % 2 ^ w < 2 ^ w := Nat.mod_lt x (Nat.pow_pos (by decide))
  dsimp only
  rw [← natCast_pow2 w]
  split
  · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  · have hsub : ((x % 2 ^ w : Nat) : Int) - ((2 ^ w : Nat) : Int) =
        ((x % 2 ^ w : Nat) : Int) + (-1) * ((2 ^ w : Nat) : Int) := by omega
    rw [hsub, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

theorem twosComp_unique {w : Nat} (hw : 0 < w) {x : Nat} {z : Int}
    (hlo : -((2 : Int) ^ (w - 1)) ≤ z) (hhi : z < (2 : Int) ^ (w - 1))
    (hmod : z % (2 : Int) ^ w = ((x % 2 ^ w : Nat) : Int)) :
    twosComp w x = z := by
  have hb := twosComp_bounds hw x
  have hm := twosComp_mod_eq hw x
  have hpow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := int_pow2_split hw
  have hdiff : (twosComp w x - z) % (2 : Int) ^ w = 0 := by
    rw [Int.sub_emod, hm, hmod, Int.sub_self, Int.zero_emod]
  have hdiv := Int.dvd_of_emod_eq_zero hdiff
  rcases hdiv with ⟨q, hq⟩
  have hq0 : q = 0 := by
    have hpos : (0 : Int) < (2 : Int) ^ (w - 1) := Int.pow_pos (by decide)
    by_cases h1 : 1 ≤ q
    · have : (2 : Int) ^ w ≤ (2 : Int) ^ w * q := by
        calc (2 : Int) ^ w = (2 : Int) ^ w * 1 := (Int.mul_one _).symm
          _ ≤ (2 : Int) ^ w * q := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      omega
    · by_cases h2 : q ≤ -1
      · have : (2 : Int) ^ w * q ≤ -((2 : Int) ^ w) := by
          calc (2 : Int) ^ w * q ≤ (2 : Int) ^ w * (-1) :=
                Int.mul_le_mul_of_nonneg_left h2 (by omega)
            _ = -((2 : Int) ^ w) := by omega
        omega
      · omega
  subst hq0
  omega

theorem twosComp_mod2 {w : Nat} (hw : 0 < w) (x : Nat) :
    twosComp w x % 2 = ((x % 2 : Nat) : Int) := by
  have h2dvd : (2 : Nat) ∣ 2 ^ w := ⟨2 ^ (w - 1), pow2_split hw⟩
  unfold twosComp
  have hmod : (x % 2 ^ w) % 2 = x % 2 := Nat.mod_mod_of_dvd x h2dvd
  have h2pow : ((2 ^ w : Nat) : Int) % 2 = 0 := by
    rcases h2dvd with ⟨k, hk⟩; rw [hk]; omega
  dsimp only
  split <;> omega

theorem evalLimbs_lt {w : Nat} : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < 2 ^ w) → evalLimbs w xs < 2 ^ (w * xs.length)
  | [], _ => by simp [evalLimbs]
  | x :: xs, h => by
    have hx : x < 2 ^ w := h x List.mem_cons_self
    have ih := evalLimbs_lt xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [evalLimbs, List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (2 ^ (w * xs.length))]
    have hmul : 2 ^ w * evalLimbs w xs + 2 ^ w ≤ 2 ^ w * 2 ^ (w * xs.length) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ ih
    omega

theorem evalLimbs_mod2 {w : Nat} (hw : 0 < w) : ∀ (xs : List Nat),
    evalLimbs w xs % 2 = xs.headD 0 % 2
  | [] => rfl
  | x :: xs => by
    simp only [evalLimbs, List.headD_cons]
    have h2 : (2 : Nat) ∣ 2 ^ w := ⟨2 ^ (w - 1), pow2_split hw⟩
    rcases h2 with ⟨k, hk⟩
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem satAddCarry_len (w : Nat) : ∀ (c : Nat) (xs ys : List Nat),
    xs.length = ys.length → (satAddCarry w c xs ys).length = xs.length
  | _, [], [], _ => rfl
  | c, a :: as, b :: bs, h => by
    simp only [satAddCarry, List.length_cons] at h ⊢
    exact congrArg Nat.succ (satAddCarry_len w _ as bs (by omega))

private theorem satAddCarry_bounds (w : Nat) (hw : 0 < w) :
    ∀ (c : Nat) (xs ys : List Nat) (z : Nat),
    z ∈ satAddCarry w c xs ys → z < 2 ^ w
  | _, [], _, _, hz => by simp [satAddCarry] at hz
  | _, _ :: _, [], _, hz => by simp [satAddCarry] at hz
  | c, a :: as, b :: bs, z, hz => by
    simp only [satAddCarry, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · exact satAddCarry_bounds w hw _ as bs z hrest

private theorem evalLimbs_satAddCarry (w : Nat) : ∀ (c : Nat) (xs ys : List Nat),
    xs.length = ys.length →
    evalLimbs w (satAddCarry w c xs ys) % 2 ^ (w * xs.length) =
      (evalLimbs w xs + evalLimbs w ys + c) % 2 ^ (w * xs.length)
  | c, [], [], _ => by simp [satAddCarry, evalLimbs, Nat.mod_one]
  | c, a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simp at h; exact h
    have ih := evalLimbs_satAddCarry w ((a + b + c) / 2 ^ w) as bs hlen
    simp only [satAddCarry, evalLimbs, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have h2w : 0 < 2 ^ w := Nat.pow_pos (by decide)
    have hdm := Nat.div_add_mod (a + b + c) (2 ^ w)
    have hcomm : 2 ^ (w * as.length) * 2 ^ w = 2 ^ w * 2 ^ (w * as.length) := Nat.mul_comm _ _
    rw [hcomm]
    have hmod_step : ∀ (r q B : Nat), r < 2 ^ w →
        (r + 2 ^ w * q) % (2 ^ w * B) = r + 2 ^ w * (q % B) := by
      intro r q B hr
      have hB : B = 0 ∨ 0 < B := Nat.eq_zero_or_pos B
      rcases hB with rfl | hBpos
      · simp
      · have hq := Nat.div_add_mod q B
        have h1 : r + 2 ^ w * q = (r + 2 ^ w * (q % B)) + (2 ^ w * B) * (q / B) := by
          have : 2 ^ w * q = 2 ^ w * (B * (q / B)) + 2 ^ w * (q % B) := by
            rw [← Nat.mul_add, hq]
          rw [this]; ac_rfl
        rw [h1, Nat.add_mul_mod_self_left]
        apply Nat.mod_eq_of_lt
        have hlt : q % B + 1 ≤ B := Nat.mod_lt q hBpos
        have hmul : 2 ^ w * (q % B) + 2 ^ w ≤ 2 ^ w * B := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
    rw [hmod_step _ _ _ (Nat.mod_lt _ h2w), ih]
    have hlhs : a + 2 ^ w * evalLimbs w as + (b + 2 ^ w * evalLimbs w bs) + c =
        (a + b + c) % 2 ^ w + 2 ^ w * (evalLimbs w as + evalLimbs w bs + (a + b + c) / 2 ^ w) := by
      have : 2 ^ w * (evalLimbs w as + evalLimbs w bs + (a + b + c) / 2 ^ w) =
          2 ^ w * evalLimbs w as + 2 ^ w * evalLimbs w bs + 2 ^ w * ((a + b + c) / 2 ^ w) := by
        rw [Nat.mul_add, Nat.mul_add]
      rw [this]; omega
    rw [hlhs, hmod_step _ _ _ (Nat.mod_lt _ h2w)]

theorem evalLimbs_satAdd {w : Nat} (hw : 0 < w) {xs ys : List Nat} (h : xs.length = ys.length) :
    evalLimbs w (satAdd w xs ys) =
      (evalLimbs w xs + evalLimbs w ys) % 2 ^ (w * xs.length) := by
  unfold satAdd
  have hlen := satAddCarry_len w 0 xs ys h
  have hlt := evalLimbs_lt (w := w) (satAddCarry w 0 xs ys) (satAddCarry_bounds w hw 0 xs ys)
  rw [hlen] at hlt
  have heq := evalLimbs_satAddCarry w 0 xs ys h
  rw [Nat.mod_eq_of_lt hlt, Nat.add_zero] at heq
  exact heq

theorem evalTwosComp_satAdd {w : Nat} (hw : 0 < w) {xs ys : List Nat}
    (hn : 0 < xs.length) (hlen : xs.length = ys.length)
    (hlo : -((2 : Int) ^ (w * xs.length - 1)) ≤ evalTwosComp w xs + evalTwosComp w ys)
    (hhi : evalTwosComp w xs + evalTwosComp w ys < (2 : Int) ^ (w * xs.length - 1)) :
    evalTwosComp w (satAdd w xs ys) = evalTwosComp w xs + evalTwosComp w ys := by
  have hlen' : (satAdd w xs ys).length = xs.length := satAddCarry_len w 0 xs ys hlen
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  unfold evalTwosComp at hlo hhi ⊢
  rw [hlen', evalLimbs_satAdd hw hlen]
  apply twosComp_unique hwn hlo hhi
  rw [Int.add_emod, twosComp_mod_eq hwn, ← hlen, twosComp_mod_eq hwn]
  have hmod1 : (evalLimbs w xs + evalLimbs w ys) % 2 ^ (w * xs.length) % 2 ^ (w * xs.length) =
      (evalLimbs w xs + evalLimbs w ys) % 2 ^ (w * xs.length) := Nat.mod_mod _ _
  rw [hmod1]
  have : (((evalLimbs w xs % 2 ^ (w * xs.length) : Nat) : Int) +
      ((evalLimbs w ys % 2 ^ (w * xs.length) : Nat) : Int)) % (2 : Int) ^ (w * xs.length) =
      (((evalLimbs w xs + evalLimbs w ys) % 2 ^ (w * xs.length) : Nat) : Int) := by
    rw [← Int.natCast_add, ← natCast_pow2, ← Int.natCast_emod, ← Nat.add_mod]
  exact this

private theorem evalLimbs_satOne (w : Nat) : ∀ n, 0 < n → evalLimbs w (satOne n) = 1
  | 0, h => by omega
  | n + 1, _ => by
    suffices ∀ m, evalLimbs w (List.replicate m 0) = 0 by
      simp [satOne, evalLimbs, this]
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, evalLimbs, ih]

private theorem evalLimbs_compl (w : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < 2 ^ w) →
    evalLimbs w xs + evalLimbs w (xs.map fun x => (2 ^ w - 1) - x) = 2 ^ (w * xs.length) - 1
  | [], _ => by simp [evalLimbs]
  | x :: xs, h => by
    have hx : x < 2 ^ w := h x List.mem_cons_self
    have ih := evalLimbs_compl w xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, evalLimbs, List.length_cons, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (2 ^ (w * xs.length))]
    have h1 : 1 ≤ 2 ^ w := Nat.pow_pos (by decide)
    have h2 : 1 ≤ 2 ^ (w * xs.length) := Nat.pow_pos (by decide)
    have hmul : 2 ^ w * (evalLimbs w xs + evalLimbs w (xs.map fun x => 2 ^ w - 1 - x)) =
        2 ^ w * (2 ^ (w * xs.length) - 1) := congrArg (2 ^ w * ·) ih
    rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one] at hmul
    have hle : 2 ^ w ≤ 2 ^ w * 2 ^ (w * xs.length) := Nat.le_mul_of_pos_right _ h2
    omega

theorem evalTwosComp_satOpp {w : Nat} (hw : 0 < w) {xs : List Nat}
    (hn : 0 < xs.length) (hxb : ∀ x ∈ xs, x < 2 ^ w)
    (hnc : evalTwosComp w xs ≠ -((2 : Int) ^ (w * xs.length - 1))) :
    evalTwosComp w (satOpp w xs) = -evalTwosComp w xs := by
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  have h1len : (satOne xs.length).length = xs.length := by
    cases h : xs.length with
    | zero => omega
    | succ m => simp [satOne]
  have hmlen : (xs.map fun x => (2 ^ w - 1) - x).length = xs.length := List.length_map _
  have hlen : (satOpp w xs).length = xs.length := by
    unfold satOpp satAdd
    rw [satAddCarry_len w 0 _ _ (by rw [h1len, hmlen]), h1len]
  have heval : evalLimbs w (satOpp w xs) =
      (2 ^ (w * xs.length) - evalLimbs w xs) % 2 ^ (w * xs.length) := by
    unfold satOpp
    rw [evalLimbs_satAdd hw (by rw [h1len, hmlen]), h1len, evalLimbs_satOne w _ hn]
    have hc := evalLimbs_compl w xs hxb
    have hlt := evalLimbs_lt xs hxb
    have h1 : 1 ≤ 2 ^ (w * xs.length) := Nat.pow_pos (by decide)
    congr 1; omega
  have hb := twosComp_bounds hwn (evalLimbs w xs)
  unfold evalTwosComp at hnc hb ⊢
  rw [hlen, heval]
  apply twosComp_unique hwn (by omega) (by omega)
  have hlt := evalLimbs_lt xs hxb
  have hmod1 : (2 ^ (w * xs.length) - evalLimbs w xs) % 2 ^ (w * xs.length) %
      2 ^ (w * xs.length) = (2 ^ (w * xs.length) - evalLimbs w xs) % 2 ^ (w * xs.length) :=
    Nat.mod_mod _ _
  rw [hmod1]
  have hm := twosComp_mod_eq hwn (evalLimbs w xs)
  rw [Nat.mod_eq_of_lt hlt] at hm
  by_cases hz : evalLimbs w xs = 0
  · have htc0 : twosComp (w * xs.length) 0 = 0 := by
      unfold twosComp; simp [Nat.pow_pos (by decide : 0 < 2)]
    rw [hz, htc0]; simp
  · have hsublt : 2 ^ (w * xs.length) - evalLimbs w xs < 2 ^ (w * xs.length) := by omega
    rw [Nat.mod_eq_of_lt hsublt, Int.neg_emod, hm]
    have hndvd : ¬ ((2 : Int) ^ (w * xs.length) ∣ twosComp (w * xs.length) (evalLimbs w xs)) := by
      intro hdvd
      have h0 := Int.emod_eq_zero_of_dvd hdvd
      rw [hm] at h0
      omega
    rw [ite_eq_right hndvd, ← natCast_pow2, Int.natAbs_natCast]
    omega

private theorem satAshr1_len (w : Nat) : ∀ (xs : List Nat), (satAshr1 w xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => congrArg Nat.succ (satAshr1_len w (y :: rest))

private theorem evalLimbs_satAshr1 (w : Nat) (hw : 0 < w) : ∀ (xs : List Nat),
    xs ≠ [] → (∀ x ∈ xs, x < 2 ^ w) →
    evalLimbs w (satAshr1 w xs) =
      evalLimbs w xs / 2 +
        if evalLimbs w xs < 2 ^ (w * xs.length - 1) then 0 else 2 ^ (w * xs.length - 1)
  | [], hne, _ => absurd rfl hne
  | [x], _, hxb => by
    have hx : x < 2 ^ w := hxb x List.mem_cons_self
    simp only [satAshr1, evalLimbs, List.length_singleton, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow2_split hw
    have h2p : 0 < 2 ^ (w - 1) := Nat.pow_pos (by decide)
    by_cases hlt : x < 2 ^ (w - 1)
    · have hd0 : x / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt hlt
      simp [hlt, hd0]
    · have hd1 : x / 2 ^ (w - 1) ≠ 0 := by
        intro h0
        have := (Nat.div_eq_zero_iff_lt h2p).1 h0
        omega
      simp [hlt, hd1]
  | x :: y :: rest, _, hxb => by
    have hx : x < 2 ^ w := hxb x List.mem_cons_self
    have hyr : ∀ z ∈ y :: rest, z < 2 ^ w := fun z hz => hxb z (List.mem_cons_of_mem _ hz)
    have ih := evalLimbs_satAshr1 w hw (y :: rest) (by simp) hyr
    simp only [satAshr1, evalLimbs] at ih ⊢
    rw [ih]
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow2_split hw
    have hlen_pos : 1 ≤ w * (y :: rest).length := Nat.mul_pos hw (by simp)
    have hpow_hi : 2 ^ (w * (x :: y :: rest).length - 1) =
        2 ^ w * 2 ^ (w * (y :: rest).length - 1) := by
      rw [← Nat.pow_add]
      congr 1
      simp only [List.length_cons, Nat.mul_succ]
      omega
    have hcmp : (x + 2 ^ w * evalLimbs w (y :: rest) < 2 ^ (w * (x :: y :: rest).length - 1)) ↔
        (evalLimbs w (y :: rest) < 2 ^ (w * (y :: rest).length - 1)) := by
      rw [hpow_hi]
      constructor
      · intro h
        by_cases hge : 2 ^ (w * (y :: rest).length - 1) ≤ evalLimbs w (y :: rest)
        · have := Nat.mul_le_mul_left (2 ^ w) hge; omega
        · omega
      · intro h
        have h1 : evalLimbs w (y :: rest) + 1 ≤ 2 ^ (w * (y :: rest).length - 1) := by omega
        have h2 : 2 ^ w * evalLimbs w (y :: rest) + 2 ^ w ≤
            2 ^ w * 2 ^ (w * (y :: rest).length - 1) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
        omega
    have hmod_y : evalLimbs w (y :: rest) % 2 = y % 2 := evalLimbs_mod2 hw (y :: rest)
    have hdiv_step : (x + 2 ^ w * evalLimbs w (y :: rest)) / 2 =
        x / 2 + (y % 2) * 2 ^ (w - 1) + 2 ^ w * (evalLimbs w (y :: rest) / 2) := by
      have hdm := Nat.div_add_mod (evalLimbs w (y :: rest)) 2
      rw [hmod_y] at hdm
      have h2e : 2 ^ w * evalLimbs w (y :: rest) =
          2 * (2 ^ w * (evalLimbs w (y :: rest) / 2) + (y % 2) * 2 ^ (w - 1)) := by
        calc 2 ^ w * evalLimbs w (y :: rest)
            = 2 ^ w * (2 * (evalLimbs w (y :: rest) / 2) + y % 2) := by rw [hdm]
          _ = 2 ^ w * (2 * (evalLimbs w (y :: rest) / 2)) + 2 ^ w * (y % 2) := Nat.mul_add _ _ _
          _ = 2 * (2 ^ w * (evalLimbs w (y :: rest) / 2)) + 2 * (2 ^ (w - 1) * (y % 2)) := by
              rw [hpow]; ac_rfl
          _ = 2 * (2 ^ w * (evalLimbs w (y :: rest) / 2) + (y % 2) * 2 ^ (w - 1)) := by
              rw [Nat.mul_add, Nat.mul_comm (y % 2)]
      rw [h2e, Nat.add_mul_div_left _ _ (by decide)]
      omega
    by_cases hlt : evalLimbs w (y :: rest) < 2 ^ (w * (y :: rest).length - 1)
    · have hlt2 : x + 2 ^ w * evalLimbs w (y :: rest) < 2 ^ (w * (x :: y :: rest).length - 1) :=
        hcmp.2 hlt
      simp only [evalLimbs, List.length_cons] at hlt hlt2 ⊢
      simp only [hlt, hlt2, ↓reduceIte, Nat.add_zero]
      simp only [evalLimbs] at hdiv_step
      omega
    · have hlt2 : ¬ (x + 2 ^ w * evalLimbs w (y :: rest) <
          2 ^ (w * (x :: y :: rest).length - 1)) := fun h => hlt (hcmp.1 h)
      simp only [evalLimbs, List.length_cons] at hlt hlt2 ⊢
      simp only [hlt, hlt2, ↓reduceIte]
      simp only [evalLimbs, List.length_cons] at hdiv_step hpow_hi
      rw [Nat.mul_add, ← hpow_hi]
      omega

theorem evalTwosComp_satAshr1 {w : Nat} (hw : 0 < w) {xs : List Nat}
    (hn : 0 < xs.length) (hxb : ∀ x ∈ xs, x < 2 ^ w) :
    evalTwosComp w (satAshr1 w xs) = evalTwosComp w xs / 2 := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos hn
  have hwn : 0 < w * xs.length := Nat.mul_pos hw hn
  unfold evalTwosComp
  rw [satAshr1_len, evalLimbs_satAshr1 w hw xs hne hxb]
  have hlt := evalLimbs_lt xs hxb
  have hpow : 2 ^ (w * xs.length) = 2 * 2 ^ (w * xs.length - 1) := pow2_split hwn
  unfold twosComp
  rw [Nat.mod_eq_of_lt hlt]
  by_cases hsign : evalLimbs w xs < 2 ^ (w * xs.length - 1)
  · simp only [hsign, ↓reduceIte, Nat.add_zero]
    have hlt2 : evalLimbs w xs / 2 < 2 ^ (w * xs.length - 1) := by omega
    rw [Nat.mod_eq_of_lt (by omega), ite_eq_left hlt2]
    exact (Int.natCast_ediv (evalLimbs w xs) 2).symm
  · simp only [hsign, ↓reduceIte]
    have hge : 2 ^ (w * xs.length - 1) ≤ evalLimbs w xs / 2 + 2 ^ (w * xs.length - 1) := by omega
    have hlt2 : evalLimbs w xs / 2 + 2 ^ (w * xs.length - 1) < 2 ^ (w * xs.length) := by omega
    rw [Nat.mod_eq_of_lt hlt2, ite_eq_right (show ¬ (evalLimbs w xs / 2 + 2 ^ (w * xs.length - 1) <
      2 ^ (w * xs.length - 1)) by omega)]
    have hsub : ((evalLimbs w xs : Int) - ((2 ^ (w * xs.length) : Nat) : Int)) / 2 =
        ((evalLimbs w xs / 2 : Nat) : Int) - ((2 ^ (w * xs.length - 1) : Nat) : Int) := by
      have h2 : ((2 ^ (w * xs.length) : Nat) : Int) =
          2 * ((2 ^ (w * xs.length - 1) : Nat) : Int) := by omega
      rw [h2, show (evalLimbs w xs : Int) - 2 * ((2 ^ (w * xs.length - 1) : Nat) : Int) =
          (evalLimbs w xs : Int) + (-((2 ^ (w * xs.length - 1) : Nat) : Int)) * 2 by omega,
        Int.add_mul_ediv_right _ _ (by decide),
        show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_ediv]
      omega
    rw [hsub]; omega

theorem evalTwosComp_satSelect (w : Nat) (cond : Bool) (xs ys : List Nat) :
    evalTwosComp w (satSelect cond xs ys) =
      if cond then evalTwosComp w ys else evalTwosComp w xs := by
  cases cond <;> rfl

theorem evalTwosComp_satMod2 {w : Nat} (hw : 0 < w) {xs : List Nat} (hn : 0 < xs.length) :
    satMod2 xs = decide (evalTwosComp w xs % 2 = 1) := by
  unfold satMod2 evalTwosComp
  rw [twosComp_mod2 (Nat.mul_pos hw hn), evalLimbs_mod2 hw xs]
  have hmod : xs.headD 0 % 2 = 0 ∨ xs.headD 0 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private theorem evalTwosComp_satZero {w n : Nat} (_hw : 0 < w) (_hn : 0 < n) :
    evalTwosComp w (satZero n) = 0 := by
  have hz : ∀ m, evalLimbs w (List.replicate m 0) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, evalLimbs, ih]
  unfold evalTwosComp satZero twosComp
  rw [hz, List.length_replicate, Nat.zero_mod]
  have hpos : 0 < 2 ^ (w * n - 1) := Nat.pow_pos (by decide)
  simp [hpos]

/-- Multi-limb `BYInv.v` single-step correctness for `(d, f, g)` (`BYInv.v:786`). -/
theorem divstepSat_correct {M : Type} {w : Nat} (addMod : M → M → M) (oppMod : M → M) (zeroM : M)
    (hw : 1 < w) {d : Nat} {f g : List Nat} {v r : M}
    (hn : 0 < f.length) (hlen : f.length = g.length)
    (hf_odd : evalTwosComp w f % 2 = 1)
    (hf_b : ∀ x ∈ f, x < 2 ^ w) (_hg_b : ∀ x ∈ g, x < 2 ^ w)
    (hd_lo : -((2 : Int) ^ (w - 1)) + 1 < twosComp w d)
    (hd_hi : twosComp w d < (2 : Int) ^ (w - 1) - 1)
    (hf_lo : -((2 : Int) ^ (w * f.length - 2)) < evalTwosComp w f)
    (hf_hi : evalTwosComp w f < (2 : Int) ^ (w * f.length - 2))
    (hg_lo : -((2 : Int) ^ (w * g.length - 2)) < evalTwosComp w g)
    (hg_hi : evalTwosComp w g < (2 : Int) ^ (w * g.length - 2)) :
    let (d1, f1, g1, _, _) := divstepSat w addMod oppMod zeroM d f g v r
    (twosComp w d1, evalTwosComp w f1, evalTwosComp w g1) =
      divstepSpec (twosComp w d) (evalTwosComp w f) (evalTwosComp w g) := by
  have hw0 : 0 < w := by omega
  have hwn2 : 2 ≤ w * f.length := by
    calc 2 ≤ w * 1 := by omega
      _ ≤ w * f.length := Nat.mul_le_mul_left w hn
  have hpow2 : (2 : Int) ^ (w * f.length - 1) = 2 * (2 : Int) ^ (w * f.length - 2) := by
    calc (2 : Int) ^ (w * f.length - 1) = (2 : Int) ^ ((w * f.length - 2) + 1) := by congr 1; omega
      _ = 2 * (2 : Int) ^ (w * f.length - 2) := by rw [Int.pow_succ, Int.mul_comm]
  have hgn : 0 < g.length := by omega
  have hmodg : satMod2 g = decide (evalTwosComp w g % 2 = 1) := evalTwosComp_satMod2 hw0 hgn
  have hf_nc : evalTwosComp w f ≠ -((2 : Int) ^ (w * f.length - 1)) := by omega
  have hopp_eval : evalTwosComp w (satOpp w f) = -evalTwosComp w f :=
    evalTwosComp_satOpp hw0 hn hf_b hf_nc
  have hopp_len : (satOpp w f).length = f.length := by
    unfold satOpp satAdd
    have h1l : (satOne f.length).length = f.length := by
      cases h : f.length with
      | zero => omega
      | succ m => simp [satOne]
    rw [satAddCarry_len w 0 _ _ (by rw [h1l, List.length_map]), h1l]
  have hd_mod := twosComp_mod_eq hw0 d
  have hg_lo' : -((2 : Int) ^ (w * f.length - 2)) < evalTwosComp w g := hlen ▸ hg_lo
  have hg_hi' : evalTwosComp w g < (2 : Int) ^ (w * f.length - 2) := hlen ▸ hg_hi
  unfold divstepSat divstepSpec
  rw [hmodg]
  by_cases hcond : 0 < twosComp w d ∧ evalTwosComp w g % 2 = 1
  · have hcb : (decide (0 < twosComp w d) && decide (evalTwosComp w g % 2 = 1)) = true := by
      simp [hcond]
    rw [hcb, ite_eq_left hcond]
    simp only [↓reduceIte, satSelect]
    have hg0 : satMod2 (satOpp w f) = true := by
      rw [evalTwosComp_satMod2 hw0 (by omega), hopp_eval]
      have : (-evalTwosComp w f) % 2 = 1 := by omega
      simp [this]
    rw [ite_eq_left hg0]
    have hd1_eq : twosComp w (((2 ^ w - d % 2 ^ w) % 2 ^ w + 1) % 2 ^ w) =
        1 - twosComp w d := by
      apply twosComp_unique hw0 (by omega) (by omega)
      have h1 : (((2 ^ w - d % 2 ^ w) % 2 ^ w + 1) % 2 ^ w) % 2 ^ w =
          ((2 ^ w - d % 2 ^ w) + 1) % 2 ^ w := by
        rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have hdm : d % 2 ^ w < 2 ^ w := Nat.mod_lt d (Nat.pow_pos (by decide))
      have h2 : (((2 ^ w - d % 2 ^ w + 1 : Nat) : Int)) % (2 : Int) ^ w =
          (1 - ((d % 2 ^ w : Nat) : Int)) % (2 : Int) ^ w := by
        have heq : ((2 ^ w - d % 2 ^ w + 1 : Nat) : Int) =
            (1 - ((d % 2 ^ w : Nat) : Int)) + 1 * (2 : Int) ^ w := by
          rw [← natCast_pow2]; omega
        rw [heq, Int.add_mul_emod_self_right]
      rw [Int.natCast_emod, natCast_pow2, h2, Int.sub_emod, hd_mod, Int.sub_emod]
      simp
    have hadd_eval : evalTwosComp w (satAdd w (satOpp w f) g) =
        evalTwosComp w g - evalTwosComp w f := by
      rw [evalTwosComp_satAdd hw0 (by omega) (by omega)
        (by rw [hopp_eval, hopp_len]; omega)
        (by rw [hopp_eval, hopp_len]; omega), hopp_eval]
      omega
    have hash_eval : evalTwosComp w (satAshr1 w (satAdd w (satOpp w f) g)) =
        (evalTwosComp w g - evalTwosComp w f) / 2 := by
      have hadd_len : (satAdd w (satOpp w f) g).length = f.length := by
        unfold satAdd; rw [satAddCarry_len w 0 _ _ (by omega), hopp_len]
      have hadd_b : ∀ x ∈ satAdd w (satOpp w f) g, x < 2 ^ w :=
        satAddCarry_bounds w hw0 0 _ _
      rw [evalTwosComp_satAshr1 hw0 (by omega) hadd_b, hadd_eval]
    rw [hd1_eq, hash_eval]
  · have hcb : (decide (0 < twosComp w d) && decide (evalTwosComp w g % 2 = 1)) = false := by
      by_cases h1 : 0 < twosComp w d
      · have h2 : evalTwosComp w g % 2 ≠ 1 := fun h => hcond ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    rw [hcb, ite_eq_right hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, satSelect]
    have hd1_eq : twosComp w ((d % 2 ^ w + 1) % 2 ^ w) = 1 + twosComp w d := by
      apply twosComp_unique hw0 (by omega) (by omega)
      rw [Nat.mod_mod, Int.add_emod, hd_mod]
      have : (1 + ((d % 2 ^ w : Nat) : Int)) % (2 : Int) ^ w =
          (((d % 2 ^ w + 1 : Nat) % 2 ^ w : Nat) : Int) := by
        rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, ← Int.natCast_add, ← natCast_pow2,
          ← Int.natCast_emod, Nat.add_comm]
      rw [show (1 % (2 : Int) ^ w + ((d % 2 ^ w : Nat) : Int)) % (2 : Int) ^ w =
          (1 + ((d % 2 ^ w : Nat) : Int)) % (2 : Int) ^ w by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]]
      exact this
    rw [hd1_eq]
    have hpow2g : (2 : Int) ^ (w * g.length - 1) = 2 * (2 : Int) ^ (w * g.length - 2) := by
      rw [← hlen]; exact hpow2
    have hmod_cases : evalTwosComp w g % 2 = 0 ∨ evalTwosComp w g % 2 = 1 := by omega
    rcases hmod_cases with hg0 | hg1
    · have hsg : satMod2 g = false := by rw [hmodg]; simp [hg0]
      simp only [hsg, Bool.false_eq_true, ↓reduceIte, hg0, Int.zero_mul, Int.add_zero]
      have hzlen : (satZero f.length).length = g.length := by simp [satZero, hlen]
      have hadd_len : (satAdd w g (satZero f.length)).length = g.length := by
        unfold satAdd; rw [satAddCarry_len w 0 _ _ hzlen.symm]
      have hadd_eval : evalTwosComp w (satAdd w g (satZero f.length)) = evalTwosComp w g := by
        rw [evalTwosComp_satAdd hw0 hgn hzlen.symm
          (by rw [evalTwosComp_satZero hw0 hn]; omega)
          (by rw [evalTwosComp_satZero hw0 hn]; omega),
          evalTwosComp_satZero hw0 hn, Int.add_zero]
      have hadd_b : ∀ x ∈ satAdd w g (satZero f.length), x < 2 ^ w :=
        satAddCarry_bounds w hw0 0 _ _
      rw [evalTwosComp_satAshr1 hw0 (by omega) hadd_b, hadd_eval]
    · have hsg : satMod2 g = true := by rw [hmodg]; simp [hg1]
      simp only [hsg, ↓reduceIte, hg1, Int.one_mul]
      have hadd_len : (satAdd w g f).length = g.length := by
        unfold satAdd; rw [satAddCarry_len w 0 _ _ hlen.symm]
      have hf_lo' : -((2 : Int) ^ (w * g.length - 2)) < evalTwosComp w f := hlen ▸ hf_lo
      have hf_hi' : evalTwosComp w f < (2 : Int) ^ (w * g.length - 2) := hlen ▸ hf_hi
      have hadd_eval : evalTwosComp w (satAdd w g f) = evalTwosComp w g + evalTwosComp w f := by
        rw [evalTwosComp_satAdd hw0 hgn hlen.symm (by omega) (by omega)]
      have hadd_b : ∀ x ∈ satAdd w g f, x < 2 ^ w := satAddCarry_bounds w hw0 0 _ _
      rw [evalTwosComp_satAshr1 hw0 (by omega) hadd_b, hadd_eval]

/-- Full 5-tuple `BYInv.v` single-step correctness (`BYInv.v:975`), parameterized by abstract
modular `addMod`/`oppMod` over any domain `M` with valuation `evalM : M → Int`. -/
theorem divstepSat_correct_full {M : Type} {w : Nat} {m : Int}
    (evalM : M → Int) (addMod : M → M → M) (oppMod : M → M) (zeroM : M)
    (haddM : ∀ x y, evalM (addMod x y) % m = (evalM x + evalM y) % m)
    (hoppM : ∀ x, evalM (oppMod x) % m = (-evalM x) % m)
    (hzeroM : evalM zeroM % m = 0 % m)
    (hw : 1 < w) {d : Nat} {f g : List Nat} {v r : M}
    (hn : 0 < f.length) (hlen : f.length = g.length)
    (hf_odd : evalTwosComp w f % 2 = 1)
    (hf_b : ∀ x ∈ f, x < 2 ^ w) (hg_b : ∀ x ∈ g, x < 2 ^ w)
    (hd_lo : -((2 : Int) ^ (w - 1)) + 1 < twosComp w d)
    (hd_hi : twosComp w d < (2 : Int) ^ (w - 1) - 1)
    (hf_lo : -((2 : Int) ^ (w * f.length - 2)) < evalTwosComp w f)
    (hf_hi : evalTwosComp w f < (2 : Int) ^ (w * f.length - 2))
    (hg_lo : -((2 : Int) ^ (w * g.length - 2)) < evalTwosComp w g)
    (hg_hi : evalTwosComp w g < (2 : Int) ^ (w * g.length - 2)) :
    let (d1, f1, g1, v1, r1) := divstepSat w addMod oppMod zeroM d f g v r
    (twosComp w d1, evalTwosComp w f1, evalTwosComp w g1, evalM v1 % m, evalM r1 % m) =
      divstepSpecFull m (twosComp w d) (evalTwosComp w f) (evalTwosComp w g)
        (evalM v) (evalM r) := by
  have hfg := divstepSat_correct (v := v) (r := r) addMod oppMod zeroM hw hn hlen hf_odd hf_b hg_b
    hd_lo hd_hi hf_lo hf_hi hg_lo hg_hi
  have hw0 : 0 < w := by omega
  have hgn : 0 < g.length := by omega
  have hmodg : satMod2 g = decide (evalTwosComp w g % 2 = 1) := evalTwosComp_satMod2 hw0 hgn
  have hwn2 : 2 ≤ w * f.length := by
    calc 2 ≤ w * 1 := by omega
      _ ≤ w * f.length := Nat.mul_le_mul_left w hn
  have hpow2 : (2 : Int) ^ (w * f.length - 1) = 2 * (2 : Int) ^ (w * f.length - 2) := by
    calc (2 : Int) ^ (w * f.length - 1) = (2 : Int) ^ ((w * f.length - 2) + 1) := by congr 1; omega
      _ = 2 * (2 : Int) ^ (w * f.length - 2) := by rw [Int.pow_succ, Int.mul_comm]
  have hopp_eval : evalTwosComp w (satOpp w f) = -evalTwosComp w f :=
    evalTwosComp_satOpp hw0 hn hf_b (by omega)
  have hopp_len : (satOpp w f).length = f.length := by
    unfold satOpp satAdd
    have h1l : (satOne f.length).length = f.length := by
      cases h : f.length with
      | zero => omega
      | succ k => simp [satOne]
    rw [satAddCarry_len w 0 _ _ (by rw [h1l, List.length_map]), h1l]
  rcases hds : divstepSat w addMod oppMod zeroM d f g v r with ⟨d1, f1, g1, v1, r1⟩
  rw [hds] at hfg
  dsimp only at hfg ⊢
  have hproj : (twosComp w d1, evalTwosComp w f1, evalTwosComp w g1) =
      divstepSpec (twosComp w d) (evalTwosComp w f) (evalTwosComp w g) := hfg
  have hvr : (evalM v1 % m, evalM r1 % m) =
      if 0 < twosComp w d ∧ evalTwosComp w g % 2 = 1 then
        ((2 * evalM r) % m, (evalM r - evalM v) % m)
      else
        ((2 * evalM v) % m, (evalM r + (evalTwosComp w g % 2) * evalM v) % m) := by
    unfold divstepSat at hds
    rw [hmodg] at hds
    by_cases hcond : 0 < twosComp w d ∧ evalTwosComp w g % 2 = 1
    · have hcb : (decide (0 < twosComp w d) && decide (evalTwosComp w g % 2 = 1)) = true := by
        simp [hcond]
      simp only [hcb, ↓reduceIte, satSelect] at hds
      have hg0 : satMod2 (satOpp w f) = true := by
        rw [evalTwosComp_satMod2 hw0 (by omega), hopp_eval]
        have : (-evalTwosComp w f) % 2 = 1 := by omega
        simp [this]
      simp only [hg0, ↓reduceIte, Prod.mk.injEq] at hds
      obtain ⟨_, _, _, hv1, hr1⟩ := hds
      rw [← hv1, ← hr1, ite_eq_left hcond, Prod.mk.injEq]
      constructor
      · rw [haddM, show evalM r + evalM r = 2 * evalM r by omega]
      · rw [haddM, Int.add_emod, hoppM, ← Int.add_emod,
          show -evalM v + evalM r = evalM r - evalM v by omega]
    · have hcb : (decide (0 < twosComp w d) && decide (evalTwosComp w g % 2 = 1)) = false := by
        by_cases h1 : 0 < twosComp w d
        · have h2 : evalTwosComp w g % 2 ≠ 1 := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hcb, Bool.false_eq_true, ↓reduceIte, satSelect] at hds
      have hmod_cases : evalTwosComp w g % 2 = 0 ∨ evalTwosComp w g % 2 = 1 := by omega
      rcases hmod_cases with hg0 | hg1
      · have hsg : satMod2 g = false := by rw [hmodg]; simp [hg0]
        simp only [hsg, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hds
        obtain ⟨_, _, _, hv1, hr1⟩ := hds
        rw [← hv1, ← hr1, ite_eq_right hcond, hg0, Int.zero_mul,
          Int.add_zero, Prod.mk.injEq]
        constructor
        · rw [haddM, show evalM v + evalM v = 2 * evalM v by omega]
        · rw [haddM, Int.add_emod, hzeroM, Int.zero_emod, Int.add_zero, Int.emod_emod]
      · have hsg : satMod2 g = true := by rw [hmodg]; simp [hg1]
        simp only [hsg, ↓reduceIte, Prod.mk.injEq] at hds
        obtain ⟨_, _, _, hv1, hr1⟩ := hds
        rw [← hv1, ← hr1, ite_eq_right hcond, hg1, Int.one_mul,
          Prod.mk.injEq]
        constructor
        · rw [haddM, show evalM v + evalM v = 2 * evalM v by omega]
        · rw [haddM]
  unfold divstepSpecFull
  unfold divstepSpec at hproj
  split
  · rename_i h
    rw [ite_eq_left h] at hproj hvr
    have hp1 := Prod.mk.inj hproj
    have hp2 := Prod.mk.inj hp1.2
    have hq1 := Prod.mk.inj hvr
    rw [hp1.1, hp2.1, hp2.2, hq1.1, hq1.2]
  · rename_i h
    rw [ite_eq_right h] at hproj hvr
    have hp1 := Prod.mk.inj hproj
    have hp2 := Prod.mk.inj hp1.2
    have hq1 := Prod.mk.inj hvr
    rw [hp1.1, hp2.1, hp2.2, hq1.1, hq1.2]

end

/-! ## 3. Branch-Free Constant-Time LeanQbe IR Kernels (`divstep64`, `divstep4`) -/

@[expose] public section

/-- Signed 256-bit two's-complement value of 4 little-endian `u64` limbs. -/
def evalTwosComp4 (xs : List (BitVec 64)) : Int :=
  twosComp 256 (limbsVal xs)

/-- Branch-free constant-time 64-bit Bernstein-Yang `divstep`:
`divstep64(out, d, f, g) -> d1`, storing `[f1, g1]` to `[out, out+8]`.
Uses `.select` (`cmov`/`CSEL`), `.neg`, `.add`, `.and`, `.ashr`, `.cmp` (0 branches, 0 divs). -/
def divstep64 : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %d:l, %f:l, %g:l) -> l {
    %pos:b   = csgtl %d, 0
    %gb:l    = and %g, 1
    %godd:b  = cnel %gb, 0
    %cond:b  = and %pos, %godd
    %nd:l    = neg %d
    %dp:l    = select %cond, %nd, %d
    %d1:l    = add %dp, 1
    %f1:l    = select %cond, %g, %f
    %nf:l    = neg %f
    %gp:l    = select %cond, %nf, %g
    %gpb:l   = and %gp, 1
    %gpodd:b = cnel %gpb, 0
    %fadd:l  = select %gpodd, %f1, 0
    %sum:l   = add %gp, %fadd
    %g1:l    = ashr %sum, 1
    store %f1, %out
    %out8:l  = add %out, 8
    store %g1, %out8
    ret %d1
  }

/-- Constant-time 4-limb two's-complement negation: `~x + 1` mod `2^256`. -/
def neg4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %n0:l        = not %x0
    %n1:l        = not %x1
    %n2:l        = not %x2
    %n3:l        = not %x3
    %r0:l, %c0:b = addc %n0, 1, false
    %r1:l, %c1:b = addc %n1, 0, %c0
    %r2:l, %c2:b = addc %n2, 0, %c1
    %r3:l, %_:b  = addc %n3, 0, %c2
    ⟨k r0 r1 r2 r3⟩
  }

/-- Constant-time 4-limb arithmetic right shift by 1 (`fshr` + `ashr`, zero branches). -/
def ashr1_4K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x0 x1 x2 x3 : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %r0:l = fshr %x1, %x0, 1
    %r1:l = fshr %x2, %x1, 1
    %r2:l = fshr %x3, %x2, 1
    %r3:l = ashr %x3, 1
    ⟨k r0 r1 r2 r3⟩
  }

/-- Branch-free constant-time 4×64-bit (256-bit signed two's-complement) Bernstein-Yang `divstep`:
`divstep4(out, d, pf, pg) -> d1`, storing 4-limb `f1` at `out[0..3]` and 4-limb `g1` at `out[4..7]`.
Zero branches, zero division (100% DOIT via `.select` / `addc` / `fshr` / `ashr`). -/
def divstep4 : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %d:l, %pf:l, %pg:l) -> l {
    %f0:l, %f1:l, %f2:l, %f3:l <- load4K(%pf)
    %g0:l, %g1:l, %g2:l, %g3:l <- load4K(%pg)
    %pos:b   = csgtl %d, 0
    %gb:l    = and %g0, 1
    %godd:b  = cnel %gb, 0
    %cond:b  = and %pos, %godd
    %nd:l    = neg %d
    %dp:l    = select %cond, %nd, %d
    %d1:l    = add %dp, 1
    %nf0:l, %nf1:l, %nf2:l, %nf3:l <- neg4K(%f0, %f1, %f2, %f3)
    %rf0:l, %rf1:l, %rf2:l, %rf3:l <- select4K(%cond, %g0, %g1, %g2, %g3, %f0, %f1, %f2, %f3)
    %gp0:l, %gp1:l, %gp2:l, %gp3:l <- select4K(%cond, %nf0, %nf1, %nf2, %nf3, %g0, %g1, %g2, %g3)
    %gpb:l   = and %gp0, 1
    %gpodd:b = cnel %gpb, 0
    %z0:l    = copy 0
    %fa0:l, %fa1:l, %fa2:l, %fa3:l <- select4K(%gpodd, %rf0, %rf1, %rf2, %rf3, %z0, %z0, %z0, %z0)
    %s0:l, %s1:l, %s2:l, %s3:l, %_:b <- add4K(%gp0, %gp1, %gp2, %gp3, %fa0, %fa1, %fa2, %fa3)
    %rg0:l, %rg1:l, %rg2:l, %rg3:l <- ashr1_4K(%s0, %s1, %s2, %s3)
    use store8K(%out, %rf0, %rf1, %rf2, %rf3, %rg0, %rg1, %rg2, %rg3)
    ret %d1
  }

def divstep64Fn : Fn := ⟨"divstep64", [i64, i64, i64, i64], [i64], divstep64⟩
def divstep4Fn : Fn := ⟨"divstep4", [i64, i64, i64, i64], [i64], divstep4⟩

def divstep64Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, d, f, g, ()) m Q _ =>
    ∃ (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      f.toInt % 2 = 1 ∧
      -(2 ^ 63 : Int) + 1 < d.toInt ∧ d.toInt < (2 ^ 63 : Int) - 1 ∧
      -(2 ^ 62 : Int) < f.toInt ∧ f.toInt < (2 ^ 62 : Int) ∧
      -(2 ^ 62 : Int) < g.toInt ∧ g.toInt < (2 ^ 62 : Int) ∧
      (array64 out [o0, o1] ⋆ R) m ∧
      ∀ (d1 f1 g1 : BitVec 64) m',
        (d1.toInt, f1.toInt, g1.toInt) = divstepSpec d.toInt f.toInt g.toInt →
        (array64 out [f1, g1] ⋆ R) m' → Q (d1, ()) m'

def divstep4Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, d, pf, pg, ()) m Q _ =>
    ∃ (fs gs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      fs.length = 4 ∧ gs.length = 4 ∧ out0.length = 8 ∧
      evalTwosComp4 fs % 2 = 1 ∧
      -(2 ^ 63 : Int) + 1 < d.toInt ∧ d.toInt < (2 ^ 63 : Int) - 1 ∧
      -(2 ^ 254 : Int) < evalTwosComp4 fs ∧ evalTwosComp4 fs < (2 ^ 254 : Int) ∧
      -(2 ^ 254 : Int) < evalTwosComp4 gs ∧ evalTwosComp4 gs < (2 ^ 254 : Int) ∧
      (array64 out out0 ⋆ array64 pf fs ⋆ array64 pg gs ⋆ R) m ∧
      ∀ (d1 : BitVec 64) (fs1 gs1 : List (BitVec 64)) m',
        fs1.length = 4 → gs1.length = 4 →
        (d1.toInt, evalTwosComp4 fs1, evalTwosComp4 gs1) =
          divstepSpec d.toInt (evalTwosComp4 fs) (evalTwosComp4 gs) →
        (array64 out (fs1 ++ gs1) ⋆ array64 pf fs ⋆ array64 pg gs ⋆ R) m' →
        Q (d1, ()) m'

end

/-! ## 4. BitVec Signed Arithmetic & 4-Limb Combinator WP Proofs (`<= std3`) -/

private theorem bv64_toInt_eq_twosComp (x : BitVec 64) :
    x.toInt = twosComp 64 x.toNat := by
  unfold twosComp
  rw [Nat.mod_eq_of_lt x.isLt, BitVec.toInt_eq_msb_cond]
  have hmsb : x.msb = decide (2 ^ 63 ≤ x.toNat) := by
    rw [BitVec.msb_eq_toNat]
  rw [hmsb]
  by_cases hlt : x.toNat < 2 ^ 63
  · simp [hlt, show ¬ (2 ^ 63 ≤ x.toNat) by omega]
  · simp [hlt, show 2 ^ 63 ≤ x.toNat by omega]

private theorem bv64_and1_ne0 (x : BitVec 64) :
    decide (x &&& 1 ≠ 0) = decide (x.toInt % 2 = 1) := by
  rw [bv64_toInt_eq_twosComp, twosComp_mod2 (by decide)]
  have h1 : (x &&& 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]
    have : (1 : BitVec 64).toNat = 1 := rfl
    rw [this, Nat.and_one_is_mod]
  have hne : (x &&& 1 ≠ 0) ↔ (x &&& 1).toNat ≠ 0 := by
    constructor
    · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; simpa using h0
    · intro h h0; rw [h0] at h; exact h rfl
  have hmod : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := by omega
  rcases hmod with h0 | h1m
  · have hfalse : ¬ (x &&& 1 ≠ 0) := by rw [hne, h1, h0]; omega
    rw [decide_eq_false hfalse, h0]; decide
  · have htrue : x &&& 1 ≠ 0 := by rw [hne, h1, h1m]; omega
    rw [decide_eq_true htrue, h1m]; decide

private theorem bv64_sgt0 (d : BitVec 64) :
    BitVec.slt 0 d = decide (0 < d.toInt) := by
  rw [BitVec.slt_eq_decide]
  have : (0 : BitVec 64).toInt = 0 := rfl
  rw [this]

private theorem bv64_toInt_neg {x : BitVec 64} (hnc : x.toInt ≠ -(2 ^ 63 : Int)) :
    (-x).toInt = -x.toInt := by
  rw [BitVec.toInt_neg]
  have hb := BitVec.le_toInt x
  have hb2 : x.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
  have hlt : -x.toInt < 2 ^ 63 := by omega
  have hge : -(2 ^ 63 : Int) ≤ -x.toInt := by omega
  exact Int.bmod_eq_of_le (by simpa using hge) (by simpa using hlt)

private theorem bv64_toInt_add {x y : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt) (hhi : x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by simpa using hlo) (by simpa using hhi)

private theorem bv64_toInt_ashr1 (x : BitVec 64) :
    (x.sshiftRight 1).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp

private theorem bv64_fshr1_toNat (hi lo : BitVec 64) :
    (((hi ++ lo) >>> 1).extractLsb' 0 64).toNat = lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_append]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_zero, Nat.div_one, Nat.shiftLeft_eq]
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have h1 : hi.toNat * 2 ^ 64 ||| lo.toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    by_cases hi64 : i < 64
    · have hnot : ¬ (64 ≤ i) := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_or]
      have hmod : (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ 64 = lo.toNat := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
      have htb1 : (hi.toNat * 2 ^ 64 + lo.toNat).testBit i =
          ((hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ 64).testBit i := by
        rw [Nat.testBit_mod_two_pow]; simp [hi64]
      rw [htb1, hmod]
    · have hge : 64 ≤ i := by omega
      have hlo0 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        calc lo.toNat < 2 ^ 64 := hlo
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge)
      simp only [hge, decide_true, Bool.true_and, hlo0, Bool.or_false]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpi : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpi, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi.toNat (2 ^ 64),
        Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hlo, Nat.add_zero]
  rw [h1]
  have hdiv : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 =
      hi.toNat * 2 ^ 63 + lo.toNat / 2 := by
    have : hi.toNat * 2 ^ 64 = 2 * (hi.toNat * 2 ^ 63) := by
      have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      rw [this]; ac_rfl
    rw [this, Nat.mul_add_div (by decide)]
  rw [hdiv]
  have hdm := Nat.div_add_mod hi.toNat 2
  have h2 : hi.toNat * 2 ^ 63 + lo.toNat / 2 =
      (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63) + 2 ^ 64 * (hi.toNat / 2) := by
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    calc hi.toNat * 2 ^ 63 + lo.toNat / 2
        = (2 * (hi.toNat / 2) + hi.toNat % 2) * 2 ^ 63 + lo.toNat / 2 := by rw [hdm]
      _ = 2 * (hi.toNat / 2) * 2 ^ 63 + (hi.toNat % 2) * 2 ^ 63 + lo.toNat / 2 := by
          rw [Nat.add_mul]
      _ = (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63) + 2 * 2 ^ 63 * (hi.toNat / 2) := by ac_rfl
      _ = (lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63) + 2 ^ 64 * (hi.toNat / 2) := by rw [← h64]
  rw [h2, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_ashr1_toNat (x : BitVec 64) :
    (x.sshiftRight 1).toNat = x.toNat / 2 + if x.toNat < 2 ^ 63 then 0 else 2 ^ 63 := by
  have h1 := bv64_toInt_ashr1 x
  rw [bv64_toInt_eq_twosComp, bv64_toInt_eq_twosComp] at h1
  unfold twosComp at h1
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt (x.sshiftRight 1).isLt] at h1
  have hlt := (x.sshiftRight 1).isLt
  by_cases hs : x.toNat < 2 ^ 63
  · simp only [hs, ↓reduceIte, Nat.add_zero] at h1 ⊢
    split at h1 <;> omega
  · simp only [hs, ↓reduceIte] at h1 ⊢
    split at h1 <;> omega

private theorem neg4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64,
      (limbsVal [r0, r1, r2, r3] + limbsVal [x0, x1, x2, x3]) % 2 ^ 256 = 0 →
      wp Γ Q X (k r0 r1 r2 r3) m) :
    wp Γ Q X (neg4K x0 x1 x2 x3 k) m := by
  unfold neg4K
  simp only [wp_let_not_eq, Arg.val, lift1]
  refine wp_addc_mk _ _ _ _ fun r0 c0 h0 => ?_
  refine wp_addc_mk _ _ _ _ fun r1 c1 h1 => ?_
  refine wp_addc_mk _ _ _ _ fun r2 c2 h2 => ?_
  refine wp_addc_mk _ _ _ _ fun r3 c3 h3 => ?_
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hn : ∀ w : BitVec 64, (~~~w).toNat + w.toNat = 2 ^ 64 - 1 := by
    intro w
    have hnot : (~~~w).toNat = 2 ^ 64 - 1 - w.toNat := BitVec.toNat_not
    have := w.isLt
    omega
  have h1val : (1 : BitVec 64).toNat = 1 := rfl
  have h0val : (0 : BitVec 64).toNat = 0 := rfl
  rw [h1val] at h0
  rw [h0val, Nat.add_zero] at h1 h2 h3
  have hsum : limbsVal [r0, r1, r2, r3] + limbsVal [x0, x1, x2, x3] + c3.toNat * 2 ^ 256 =
      2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq]
    have hn0 := hn x0; have hn1 := hn x1; have hn2 := hn x2; have hn3 := hn x3
    grind
  refine hk r0 r1 r2 r3 ?_
  have hmod : (limbsVal [r0, r1, r2, r3] + limbsVal [x0, x1, x2, x3]) % 2 ^ 256 =
      (limbsVal [r0, r1, r2, r3] + limbsVal [x0, x1, x2, x3] + c3.toNat * 2 ^ 256) % 2 ^ 256 := by
    rw [Nat.add_mul_mod_self_right]
  rw [hmod, hsum, Nat.mod_self]

private theorem ashr1_4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64,
      evalTwosComp4 [r0, r1, r2, r3] = evalTwosComp4 [x0, x1, x2, x3] / 2 →
      wp Γ Q X (k r0 r1 r2 r3) m) :
    wp Γ Q X (ashr1_4K x0 x1 x2 x3 k) m := by
  unfold ashr1_4K
  simp only [wp_let_fshr_eq, wp_let_ashr_eq, Arg.val, Ty.hasFloat, Bool.false_eq_true,
    ↓reduceIte, lift2]
  have h1m : (1 : BitVec 64).toNat % 64 = 1 := by decide
  rw [h1m]
  apply hk
  let r0 := ((x1 ++ x0) >>> 1).extractLsb' 0 64
  let r1 := ((x2 ++ x1) >>> 1).extractLsb' 0 64
  let r2 := ((x3 ++ x2) >>> 1).extractLsb' 0 64
  let r3 := x3.sshiftRight 1
  change evalTwosComp4 [r0, r1, r2, r3] = evalTwosComp4 [x0, x1, x2, x3] / 2
  have hr0 := bv64_fshr1_toNat x1 x0
  have hr1 := bv64_fshr1_toNat x2 x1
  have hr2 := bv64_fshr1_toNat x3 x2
  have hr3 := bv64_ashr1_toNat x3
  have hsat := evalTwosComp_satAshr1 (w := 64) (by decide)
    (xs := [x0.toNat, x1.toNat, x2.toNat, x3.toNat]) (by simp)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> exact BitVec.isLt _)
  have hlimbs_eq : limbsVal [x0, x1, x2, x3] =
      evalLimbs 64 [x0.toNat, x1.toNat, x2.toNat, x3.toNat] := by
    simp [limbsVal, evalLimbs]
  have hsat_r : limbsVal [r0, r1, r2, r3] =
      evalLimbs 64 (satAshr1 64 [x0.toNat, x1.toNat, x2.toNat, x3.toNat]) := by
    dsimp only [r0, r1, r2, r3]
    simp only [satAshr1, limbsVal, evalLimbs, hr0, hr1, hr2, hr3]
    have hsign : (if x3.toNat < 2 ^ 63 then 0 else 2 ^ 63) =
        (if x3.toNat / 2 ^ 63 = 0 then 0 else 2 ^ 63) := by
      have hx3 := x3.isLt
      by_cases hlt : x3.toNat < 2 ^ 63
      · have : x3.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt
        simp [hlt, this]
      · have : x3.toNat / 2 ^ 63 ≠ 0 := by
          intro h0
          have := (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 63)).1 h0
          omega
        simp [hlt, this]
    rw [hsign]
  unfold evalTwosComp4
  rw [hsat_r, hlimbs_eq]
  unfold evalTwosComp at hsat
  rw [satAshr1_len] at hsat
  simpa using hsat

public section

private theorem sep_swap12 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Q ⋆ R)) m) : (Q ⋆ (P ⋆ R)) m := by
  rwa [← sep_assoc, sep_comm P Q, sep_assoc] at h

private theorem array64_two {p a b : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p a ⋆ (cell64 (p + 8) b ⋆ R)) m) : (array64 p [a, b] ⋆ R) m := by
  simpa only [array64, BitVec.add_zero, sep_assoc, sep_emp] using h

private theorem bv64_and1_bne0 (x : BitVec 64) :
    (x &&& 1 != 0) = decide (x.toInt % 2 = 1) := by
  have h := bv64_and1_ne0 x
  cases hb : (x &&& 1 != 0)
  · have heq : x &&& 1 = 0 := by simpa [bne_iff_ne] using hb
    rw [decide_eq_false (by intro hne; exact hne heq)] at h
    exact h
  · have hne : x &&& 1 ≠ 0 := by simpa [bne_iff_ne] using hb
    rw [decide_eq_true hne] at h
    exact h

/-- Weakest-precondition correctness of branch-free CT `divstep64` (`<= std3`). -/
theorem divstep64_wp (Γ : Env) :
    ∀ args m Q X, divstep64Spec args m Q X → Func.spec Γ divstep64 args m Q X := by
  rintro ⟨out, d, f, g, ⟨⟩⟩ m Q X
    ⟨o0, o1, R, hf_odd, hd_lo, hd_hi, hf_lo, hf_hi, hg_lo, hg_hi, hm, hQ⟩
  unfold Func.spec Func.wp divstep64
  have hpos : BitVec.slt 0 d = decide (0 < d.toInt) := bv64_sgt0 d
  have hgodd : (g &&& 1 != 0) = decide (g.toInt % 2 = 1) := bv64_and1_bne0 g
  have hm' : (cell64 out o0 ⋆ (cell64 (out + 8) o1 ⋆ R)) m := by
    simpa only [array64, BitVec.add_zero, sep_assoc, sep_emp] using hm
  have hst1 : storeOk m i64 out := (store_cell64 0 (R := cell64 (out + 8) o1 ⋆ R) hm').1
  have hst2 : ∀ v0 : BitVec 64, storeOk (storeMem m i64 out v0) i64 (out + 8) := fun v0 =>
    (store_cell64 0 (R := cell64 out v0 ⋆ R)
      (sep_swap12 (store_cell64 v0 (R := cell64 (out + 8) o1 ⋆ R) hm').2)).1
  have hmem : ∀ v0 v1 : BitVec 64,
      (array64 out [v0, v1] ⋆ R) (storeMem (storeMem m i64 out v0) i64 (out + 8) v1) := fun v0 v1 =>
    array64_two (sep_swap12 (store_cell64 v1 (R := cell64 out v0 ⋆ R)
      (sep_swap12 (store_cell64 v0 (R := cell64 (out + 8) o1 ⋆ R) hm').2)).2)
  wp_unfold
  refine ⟨hst1, hst2 _, hQ _ _ _ _ ?_ (hmem _ _)⟩
  rw [hpos, hgodd]
  unfold divstepSpec
  by_cases hcond : 0 < d.toInt ∧ g.toInt % 2 = 1
  · have hcb : (decide (0 < d.toInt) && decide (g.toInt % 2 = 1)) = true := by simp [hcond]
    rw [hcb, ite_eq_left hcond]
    simp only [↓reduceIte]
    have hnf : (-f).toInt = -f.toInt := bv64_toInt_neg (by omega)
    have hnd : (-d).toInt = -d.toInt := bv64_toInt_neg (by omega)
    have hgpodd : ¬ ((-f) &&& 1 = 0) := by
      have hb := bv64_and1_ne0 (-f)
      rw [hnf] at hb
      have : (-f.toInt) % 2 = 1 := by omega
      simp only [this, decide_true, decide_eq_true_eq] at hb
      exact hb
    simp only [hgpodd, not_false_eq_true, ↓reduceIte, Prod.mk.injEq]
    have h1int : (1 : BitVec 64).toInt = 1 := rfl
    refine ⟨?_, trivial, ?_⟩
    · rw [bv64_toInt_add (by rw [hnd, h1int]; omega) (by rw [hnd, h1int]; omega), hnd, h1int]
      omega
    · rw [bv64_toInt_ashr1, bv64_toInt_add (by rw [hnf]; omega) (by rw [hnf]; omega), hnf,
        Int.add_comm, show g.toInt + -f.toInt = g.toInt - f.toInt by omega]
  · have hcb : (decide (0 < d.toInt) && decide (g.toInt % 2 = 1)) = false := by
      by_cases h1 : 0 < d.toInt
      · have h2 : g.toInt % 2 ≠ 1 := fun h => hcond ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    rw [hcb, ite_eq_right hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    have h1int : (1 : BitVec 64).toInt = 1 := rfl
    refine ⟨?_, trivial, ?_⟩
    · rw [bv64_toInt_add (by rw [h1int]; omega) (by rw [h1int]; omega), h1int]
      omega
    · have hm2c : g.toInt % 2 = 0 ∨ g.toInt % 2 = 1 := by omega
      rcases hm2c with h0 | h1
      · have hg0 : g &&& 1 = 0 := by
          have hb := bv64_and1_ne0 g
          rw [h0] at hb
          have : ¬ ((0 : Int) = 1) := by decide
          simp only [this, decide_false, decide_eq_false_iff_not, Classical.not_not] at hb
          exact hb
        simp only [hg0, not_true_eq_false, ↓reduceIte, h0, Int.zero_mul, Int.add_zero]
        rw [show g + 0 = g from BitVec.add_zero g]
        exact bv64_toInt_ashr1 g
      · have hg1 : ¬ (g &&& 1 = 0) := by
          have hb := bv64_and1_ne0 g
          rw [h1] at hb
          simp only [decide_true, decide_eq_true_eq] at hb
          exact hb
        simp only [hg1, not_false_eq_true, ↓reduceIte, h1, Int.one_mul]
        rw [bv64_toInt_ashr1, bv64_toInt_add (by omega) (by omega)]

private theorem evalTwosComp4_neg {rs xs : List (BitVec 64)}
    (hrs : rs.length = 4) (hxs : xs.length = 4)
    (hsum : (limbsVal rs + limbsVal xs) % 2 ^ 256 = 0)
    (hnc : evalTwosComp4 xs ≠ -(2 ^ 255 : Int)) :
    evalTwosComp4 rs = -evalTwosComp4 xs := by
  unfold evalTwosComp4 at hnc ⊢
  have hb := twosComp_bounds (w := 256) (by decide) (limbsVal xs)
  apply twosComp_unique (by decide) (by omega) (by omega)
  have hm := twosComp_mod_eq (w := 256) (by decide) (limbsVal xs)
  have hlt_r : limbsVal rs < 2 ^ 256 :=
    (congrArg (2 ^ ·) (show 64 * rs.length = 256 by omega)) ▸ limbsVal_lt_pow rs
  have hlt_x : limbsVal xs < 2 ^ 256 :=
    (congrArg (2 ^ ·) (show 64 * xs.length = 256 by omega)) ▸ limbsVal_lt_pow xs
  rw [Nat.mod_eq_of_lt hlt_x] at hm
  rw [Nat.mod_eq_of_lt hlt_r, Int.neg_emod, hm]
  by_cases hz : limbsVal xs = 0
  · have hr0 : limbsVal rs = 0 := by
      rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hlt_r] at hsum; exact hsum
    rw [hz, hr0]; rfl
  · have hndvd : ¬ ((2 : Int) ^ 256 ∣ twosComp 256 (limbsVal xs)) := by
      intro hdvd
      have h0 := Int.emod_eq_zero_of_dvd hdvd
      rw [hm] at h0
      omega
    rw [ite_eq_right hndvd]
    have hrx : limbsVal rs + limbsVal xs = 2 ^ 256 := by
      have hdvd := Nat.dvd_of_mod_eq_zero hsum
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by omega
      omega
    have hnat : ((2 : Int) ^ 256).natAbs = 2 ^ 256 := by decide
    rw [hnat]
    omega

private theorem evalTwosComp4_add {ss xs ys : List (BitVec 64)} {c : Bool}
    (_hss : ss.length = 4) (_hxs : xs.length = 4) (_hys : ys.length = 4)
    (hadd : c.toNat * 2 ^ 256 + limbsVal ss = limbsVal xs + limbsVal ys)
    (hlo : -(2 ^ 255 : Int) ≤ evalTwosComp4 xs + evalTwosComp4 ys)
    (hhi : evalTwosComp4 xs + evalTwosComp4 ys < 2 ^ 255) :
    evalTwosComp4 ss = evalTwosComp4 xs + evalTwosComp4 ys := by
  unfold evalTwosComp4 at hlo hhi ⊢
  apply twosComp_unique (by decide) hlo hhi
  have hmx := twosComp_mod_eq (w := 256) (by decide) (limbsVal xs)
  have hmy := twosComp_mod_eq (w := 256) (by decide) (limbsVal ys)
  rw [Int.add_emod, hmx, hmy]
  have hmod : (limbsVal xs + limbsVal ys) % 2 ^ 256 = limbsVal ss % 2 ^ 256 := by
    rw [← hadd, Nat.mul_add_mod_self_right]
  have : (((limbsVal xs % 2 ^ 256 : Nat) : Int) + ((limbsVal ys % 2 ^ 256 : Nat) : Int)) %
      (2 : Int) ^ 256 = ((limbsVal ss % 2 ^ 256 : Nat) : Int) := by
    rw [← Int.natCast_add, ← natCast_pow2, ← Int.natCast_emod, ← Nat.add_mod, hmod]
  exact this

private theorem evalTwosComp4_mod2 (x0 x1 x2 x3 : BitVec 64) :
    decide (x0 &&& 1 ≠ 0) = decide (evalTwosComp4 [x0, x1, x2, x3] % 2 = 1) := by
  unfold evalTwosComp4
  rw [twosComp_mod2 (by decide), limbsVal4_eq]
  have h2 : (2 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
  have hmod : (x0.toNat + 2 ^ 64 * (x1.toNat + 2 ^ 64 * (x2.toNat + 2 ^ 64 * x3.toNat))) % 2 =
      x0.toNat % 2 := by
    rcases h2 with ⟨k, hk⟩
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [hmod]
  have hb := bv64_and1_ne0 x0
  rw [bv64_toInt_eq_twosComp, twosComp_mod2 (by decide)] at hb
  exact hb

/-- Weakest-precondition correctness of branch-free CT 256-bit `divstep4` (`<= std3`). -/
theorem divstep4_wp (Γ : Env) :
    ∀ args m Q X, divstep4Spec args m Q X → Func.spec Γ divstep4 args m Q X := by
  rintro ⟨out, d, pf, pg, ⟨⟩⟩ m Q X
    ⟨fs, gs, out0, R, hfs, hgs, hout, hf_odd, hd_lo, hd_hi, hf_lo, hf_hi, hg_lo, hg_hi, hm, hQ⟩
  rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | _⟩⟩⟩⟩ <;> try (simp at hfs)
  rcases gs with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | _⟩⟩⟩⟩ <;> try (simp at hgs)
  dsimp only [Func.spec, Func.wp, divstep4]
  refine load4K_spec f0 f1 f2 f3 (R := array64 out out0 ⋆ array64 pg [g0, g1, g2, g3] ⋆ R)
    (sep_ac hm) ?_
  refine load4K_spec g0 g1 g2 g3 (R := array64 out out0 ⋆ array64 pf [f0, f1, f2, f3] ⋆ R)
    (sep_ac hm) ?_
  wp_unfold
  have hpos : BitVec.slt 0 d = decide (0 < d.toInt) := bv64_sgt0 d
  have hgodd : (g0 &&& 1 != 0) = decide (evalTwosComp4 [g0, g1, g2, g3] % 2 = 1) := by
    rw [bv64_and1_bne0, ← bv64_and1_ne0, evalTwosComp4_mod2 g0 g1 g2 g3]
  refine neg4K_spec f0 f1 f2 f3 _ fun nf0 nf1 nf2 nf3 hnf_sum => ?_
  have hnf_eval : evalTwosComp4 [nf0, nf1, nf2, nf3] = -evalTwosComp4 [f0, f1, f2, f3] :=
    evalTwosComp4_neg rfl rfl hnf_sum (by omega)
  rw [hpos, hgodd]
  refine select4K_spec (decide (0 < d.toInt) && decide (evalTwosComp4 [g0, g1, g2, g3] % 2 = 1))
    g0 g1 g2 g3 f0 f1 f2 f3 _ ?_
  by_cases hcond : 0 < d.toInt ∧ evalTwosComp4 [g0, g1, g2, g3] % 2 = 1
  · have hcb :
        (decide (0 < d.toInt) && decide (evalTwosComp4 [g0, g1, g2, g3] % 2 = 1)) = true := by
      simp [hcond]
    rw [hcb]
    simp only [↓reduceIte]
    refine select4K_spec true nf0 nf1 nf2 nf3 g0 g1 g2 g3 _ ?_
    simp only [↓reduceIte]
    wp_unfold
    have hgpodd : (nf0 &&& 1 != 0) = true := by
      rw [bv64_and1_bne0, ← bv64_and1_ne0, evalTwosComp4_mod2 nf0 nf1 nf2 nf3, hnf_eval]
      have : (-evalTwosComp4 [f0, f1, f2, f3]) % 2 = 1 := by omega
      simp [this]
    refine select4K_spec (nf0 &&& 1 != 0) g0 g1 g2 g3 0 0 0 0 _ ?_
    simp only [hgpodd, ↓reduceIte]
    refine add4K_spec nf0 nf1 nf2 nf3 g0 g1 g2 g3 _ fun s0 s1 s2 s3 c3 hadd => ?_
    refine ashr1_4K_spec s0 s1 s2 s3 _ fun rg0 rg1 rg2 rg3 hrsh => ?_
    refine store8K_spec hout
      (R := array64 pf [f0, f1, f2, f3] ⋆ array64 pg [g0, g1, g2, g3] ⋆ R)
      (sep_ac hm) fun m' hm' => ?_
    rw [wp_ret]
    simp only [vals_cons, vals_nil, Arg.val]
    refine hQ _ [g0, g1, g2, g3] [rg0, rg1, rg2, rg3] m' rfl rfl ?_ (sep_ac hm')
    unfold divstepSpec
    rw [ite_eq_left hcond]
    simp only [Prod.mk.injEq]
    have hnd : (-d).toInt = -d.toInt := bv64_toInt_neg (by omega)
    have hadd_ev : evalTwosComp4 [s0, s1, s2, s3] =
        evalTwosComp4 [g0, g1, g2, g3] - evalTwosComp4 [f0, f1, f2, f3] := by
      rw [evalTwosComp4_add rfl rfl rfl hadd (by rw [hnf_eval]; omega) (by rw [hnf_eval]; omega),
        hnf_eval]
      omega
    refine ⟨?_, trivial, by rw [hrsh, hadd_ev]⟩
    have h1int : (1 : BitVec 64).toInt = 1 := rfl
    rw [bv64_toInt_add (by rw [hnd, h1int]; omega) (by rw [hnd, h1int]; omega), hnd, h1int]
    omega
  · have hcb :
        (decide (0 < d.toInt) && decide (evalTwosComp4 [g0, g1, g2, g3] % 2 = 1)) = false := by
      by_cases h1 : 0 < d.toInt
      · have h2 : evalTwosComp4 [g0, g1, g2, g3] % 2 ≠ 1 := fun h => hcond ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    rw [hcb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine select4K_spec false nf0 nf1 nf2 nf3 g0 g1 g2 g3 _ ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_unfold
    refine select4K_spec (g0 &&& 1 != 0) f0 f1 f2 f3 0 0 0 0 _ ?_
    have hmod_cases : evalTwosComp4 [g0, g1, g2, g3] % 2 = 0 ∨
        evalTwosComp4 [g0, g1, g2, g3] % 2 = 1 := by omega
    rcases hmod_cases with hg0 | hg1
    · have hgb : (g0 &&& 1 != 0) = false := by rw [hgodd]; simp [hg0]
      simp only [hgb, Bool.false_eq_true, ↓reduceIte]
      refine add4K_spec g0 g1 g2 g3 0 0 0 0 _ fun s0 s1 s2 s3 c3 hadd => ?_
      refine ashr1_4K_spec s0 s1 s2 s3 _ fun rg0 rg1 rg2 rg3 hrsh => ?_
      refine store8K_spec hout
        (R := array64 pf [f0, f1, f2, f3] ⋆ array64 pg [g0, g1, g2, g3] ⋆ R)
        (sep_ac hm) fun m' hm' => ?_
      rw [wp_ret]
      simp only [vals_cons, vals_nil, Arg.val]
      refine hQ _ [f0, f1, f2, f3] [rg0, rg1, rg2, rg3] m' rfl rfl ?_ (sep_ac hm')
      unfold divstepSpec
      rw [ite_eq_right hcond]
      simp only [hg0, Int.zero_mul, Int.add_zero, Prod.mk.injEq]
      have hz0 : evalTwosComp4 [0, 0, 0, 0] = 0 := by decide
      have hadd_ev : evalTwosComp4 [s0, s1, s2, s3] = evalTwosComp4 [g0, g1, g2, g3] := by
        rw [evalTwosComp4_add rfl rfl rfl hadd (by rw [hz0]; omega) (by rw [hz0]; omega),
          hz0, Int.add_zero]
      refine ⟨?_, trivial, by rw [hrsh, hadd_ev]⟩
      have h1int : (1 : BitVec 64).toInt = 1 := rfl
      rw [bv64_toInt_add (by rw [h1int]; omega) (by rw [h1int]; omega), h1int]
      omega
    · have hgb : (g0 &&& 1 != 0) = true := by rw [hgodd]; simp [hg1]
      simp only [hgb, ↓reduceIte]
      refine add4K_spec g0 g1 g2 g3 f0 f1 f2 f3 _ fun s0 s1 s2 s3 c3 hadd => ?_
      refine ashr1_4K_spec s0 s1 s2 s3 _ fun rg0 rg1 rg2 rg3 hrsh => ?_
      refine store8K_spec hout
        (R := array64 pf [f0, f1, f2, f3] ⋆ array64 pg [g0, g1, g2, g3] ⋆ R)
        (sep_ac hm) fun m' hm' => ?_
      rw [wp_ret]
      simp only [vals_cons, vals_nil, Arg.val]
      refine hQ _ [f0, f1, f2, f3] [rg0, rg1, rg2, rg3] m' rfl rfl ?_ (sep_ac hm')
      unfold divstepSpec
      rw [ite_eq_right hcond]
      simp only [hg1, Int.one_mul, Prod.mk.injEq]
      have hadd_ev : evalTwosComp4 [s0, s1, s2, s3] =
          evalTwosComp4 [g0, g1, g2, g3] + evalTwosComp4 [f0, f1, f2, f3] :=
        evalTwosComp4_add rfl rfl rfl hadd (by omega) (by omega)
      refine ⟨?_, trivial, by rw [hrsh, hadd_ev]⟩
      have h1int : (1 : BitVec 64).toInt = 1 := rfl
      rw [bv64_toInt_add (by rw [h1int]; omega) (by rw [h1int]; omega), h1int]
      omega

theorem divstep64_wf : Func.Wf divstep64 := by t_wf_reify
theorem divstep4_wf : Func.Wf divstep4 := by t_wf_reify

end

end LeanQbe.T.Examples.FiatCrypto.ByInv
