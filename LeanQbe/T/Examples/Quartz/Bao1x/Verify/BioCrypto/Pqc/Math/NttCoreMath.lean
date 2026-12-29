/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemPlantardMath

/-!
# Shared Negacyclic NTT Core & CT/GS Layer Algebra (`NttCoreMath`)

Shared algebraic foundation (`<= std3`, `0` sorry, `0` Kraken TCB types) reused by both
7-layer incomplete NTT (`MlKemNttMath`: ML-KEM `3329`, `FNT-257`, `NTT-769`) and
8-layer complete NTT (`MlDsaFieldNttMath`: ML-DSA `8380417`, `NTT-7681`):
1. Generic 256-point Cooley-Tukey (`ctLayerGen`) & Gentleman-Sande (`gsLayerGen`) layers
   and negacyclic convolution `negacyclicMulQ`.
2. `powMod`, `Int` modular subtraction, and `sumRange` negacyclic re-indexing algebra.
3. Generic butterfly inversion (`gsLayerGen_ctLayerGen`, `ctLayerGen_gsLayerGen`) and
   arbitrary-depth layer-stack cancellation (`gsStack_ctStack`, `ctStack_gsStack`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Generic 256-Point CT / GS Layers & Negacyclic Convolution -/
/-- Generic 256-point Cooley-Tukey layer parameterized by twiddle table `rootFn`. -/
def ctLayerGen (q : Nat) (rootFn : Nat → Nat) (f : Poly) (step offset : Nat) : Poly :=
  (List.range mlkemN).map fun idx =>
    let blockSize := 2 * offset
    let blk := idx / blockSize
    let pos := idx % blockSize
    let root := rootFn (step + blk)
    if pos < offset then
      (f.getD idx 0 + root * f.getD (idx + offset) 0) % q
    else
      (f.getD (idx - offset) 0 + q - (root * f.getD idx 0) % q) % q

/-- Generic 256-point Gentleman-Sande layer parameterized by inverse twiddle table `invRootFn`. -/
def gsLayerGen (q : Nat) (invRootFn : Nat → Nat) (f : Poly) (step offset : Nat) : Poly :=
  (List.range mlkemN).map fun idx =>
    let blockSize := 2 * offset
    let blk := idx / blockSize
    let pos := idx % blockSize
    let root := invRootFn (step + blk)
    if pos < offset then
      (f.getD idx 0 + f.getD (idx + offset) 0) % q
    else
      (root * ((f.getD (idx - offset) 0 + q - (f.getD idx 0 % q)) % q)) % q


def negacyclicMulQ (q : Nat) (f g : Poly) : Poly :=
  (List.range mlkemN).map fun k =>
    let pos := (List.range (k + 1)).foldl
      (fun acc i => (acc + f.getD i 0 * g.getD (k - i) 0) % q) 0
    let neg := (List.range (mlkemN - 1 - k)).foldl
      (fun acc j =>
        let i := k + 1 + j
        (acc + f.getD i 0 * g.getD (mlkemN + k - i) 0) % q) 0
    (pos + q - neg) % q


theorem negacyclicMulQ_mlkem_eq : negacyclicMulQ mlkemQ = negacyclicMul := rfl

/-! ## 2. Shared `powMod`, `Int` Modular, & `sumRange` Negacyclic Algebra -/

theorem powMod_add (base a b m : Nat) (hm : 1 < m) :
    powMod base (a + b) m = (powMod base a m * powMod base b m) % m := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, powMod, Nat.mod_eq_of_lt hm, Nat.one_mul]
    cases b <;> simp [powMod, Nat.mod_eq_of_lt hm]
  | succ a ih =>
    rw [Nat.succ_add, powMod, ih, powMod,
      Nat.mul_mod base (powMod base a m * powMod base b m % m), Nat.mod_mod,
      ← Nat.mul_mod, ← Nat.mul_assoc]
    conv =>
      rhs
      rw [Nat.mul_mod (base * powMod base a m % m), Nat.mod_mod, ← Nat.mul_mod]

theorem powMod_mul (base a b m : Nat) (hm : 1 < m) :
    powMod base (a * b) m = powMod (powMod base a m) b m := by
  induction b with
  | zero => simp [powMod]
  | succ b ih => rw [Nat.mul_succ, Nat.add_comm, powMod_add base a (a * b) m hm, ih, powMod]

theorem powMod_eq_mod_exp (base e m : Nat) (hm : 1 < m) :
    powMod base e m = (base ^ e) % m := by
  induction e with
  | zero => simp [powMod, Nat.mod_eq_of_lt hm]
  | succ e ih =>
    rw [powMod, ih, Nat.pow_succ, Nat.mul_comm (base ^ e) base,
      Nat.mul_mod base (base ^ e % m), Nat.mod_mod, ← Nat.mul_mod]

theorem powMod_mod_period (base e m p : Nat) (hm : 1 < m) (hper : powMod base p m = 1) :
    powMod base e m = powMod base (e % p) m := by
  have hpow : ∀ k, powMod base (p * k) m = 1 := by
    intro k
    induction k with
    | zero => simp [powMod, Nat.mod_eq_of_lt hm]
    | succ k ih =>
      rw [Nat.mul_succ, powMod_add base (p * k) p m hm, ih, hper, Nat.one_mul, Nat.mod_eq_of_lt hm]
  conv =>
    lhs
    rw [(Nat.div_add_mod e p).symm, powMod_add base (p * (e / p)) (e % p) m hm, hpow, Nat.one_mul]
  cases e % p <;> simp [powMod, Nat.mod_eq_of_lt hm]

theorem nat_sub_mod_int_eq (q a x : Nat) (hq : 0 < q) :
    (((a + q - x % q) % q : Nat) : Int) % (q : Int) = ((a : Int) - (x : Int)) % (q : Int) := by
  have hx := Nat.mod_lt x hq
  rw [Int.natCast_emod, Int.emod_emod, Int.ofNat_sub (by omega), Int.natCast_add, Int.natCast_emod]
  have hdm := Int.mul_ediv_add_emod (x : Int) (q : Int)
  rw [show (a : Int) + (q : Int) - (x : Int) % (q : Int) =
    ((a : Int) - (x : Int)) + (q : Int) * (1 + (x : Int) / (q : Int)) by grind,
    Int.add_mul_emod_self_left]

theorem nat_eq_of_int_emod_eq (q a b : Nat) (ha : a < q) (hb : b < q)
    (heq : (a : Int) % (q : Int) = (b : Int) % (q : Int)) : a = b := by
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at heq
  omega

/-- Proof-only integer summation `∑_{i=0}^{n-1} g i` (shared by 7-layer and 8-layer NTT proofs). -/
noncomputable def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumRange n g + g n

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    grind

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    grind

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    grind

theorem sumRange_split (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    change sumRange ((a + b) + 1) f = _
    simp only [sumRange, ih]
    grind

theorem sumRange_comm (m n : Nat) (h : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => h i j)) =
      sumRange n (fun j => sumRange m (fun i => h i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [sumRange] using ih
  | succ m ih => simp only [sumRange, ih, sumRange_add]

theorem sumRange_mod_congr (q : Int) (n : Nat) (f g : Nat → Int)
    (h : ∀ i < n, f i % q = g i % q) : sumRange n f % q = sumRange n g % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [Int.add_emod, ih (fun i hi => h i (by omega)), h n (by omega), ← Int.add_emod]

theorem sumRange_negacyclic_reindex (n : Nat) (h : Nat → Nat → Int) :
    sumRange n (fun i => sumRange n (fun j => h i j)) =
      sumRange n (fun k =>
        sumRange (k + 1) (fun i => h i (k - i)) +
          sumRange (n - 1 - k) (fun j => h (k + 1 + j) (n + k - (k + 1 + j)))) := by
  have hrow : ∀ i < n, sumRange n (fun j => h i j) =
      sumRange n (fun k => if i ≤ k then h i (k - i) else h i (n + k - i)) := by
    intro i hi
    conv =>
      lhs
      rw [show n = (n - i) + i by omega, sumRange_split]
    conv =>
      rhs
      rw [show n = i + (n - i) by omega, sumRange_split]
    rw [Int.add_comm]
    congr 1
    · refine sumRange_congr fun k hk => ?_
      simp only [show ¬ (i ≤ k) by omega, ↓reduceIte]
      congr 1
      omega
    · refine sumRange_congr fun j hj => ?_
      simp only [show i ≤ i + j by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [sumRange_congr hrow, sumRange_comm]
  refine sumRange_congr fun k hk => ?_
  conv =>
    lhs
    rw [show n = (k + 1) + (n - 1 - k) by omega, sumRange_split]
  congr 1
  · exact sumRange_congr fun i hi => by simp only [show i ≤ k by omega, ↓reduceIte]
  · refine sumRange_congr fun j hj => ?_
    simp only [show ¬ (k + 1 + j ≤ k) by omega, ↓reduceIte]
    congr 1
    omega

theorem foldl_range_mod_eq_sumRange (q n : Nat) (f : Nat → Nat) :
    (((List.range n).foldl (fun acc i => (acc + f i) % q) 0 : Nat) : Int) % (q : Int) =
      sumRange n (fun i => (f i : Int)) % (q : Int) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [sumRange, Int.natCast_emod, Int.emod_emod, Int.natCast_add]
    rw [Int.add_emod, ih, ← Int.add_emod]

/-- Integer modulo-`q` characterization of each coefficient of `negacyclicMulQ q a b`
(reused by both 7-layer and 8-layer NTT convolution proofs). -/
theorem negacyclicMulQ_coeff_int (q : Nat) (a b : Poly) (hq : 0 < q) (k : Nat) (hk : k < mlkemN) :
    ((negacyclicMulQ q a b).getD k 0 : Int) % (q : Int) =
      (sumRange (k + 1) (fun i => (a.getD i 0 : Int) * (b.getD (k - i) 0 : Int)) -
        sumRange (mlkemN - 1 - k) (fun j =>
          (a.getD (k + 1 + j) 0 : Int) *
            (b.getD (mlkemN + k - (k + 1 + j)) 0 : Int))) % (q : Int) := by
  unfold negacyclicMulQ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  dsimp only [Option.map_some, Option.getD_some]
  have hneg_lt : ∀ (xs : List Nat) (init : Nat), init < q →
      xs.foldl (fun acc j => (acc + a.getD (k + 1 + j) 0 *
        b.getD (mlkemN + k - (k + 1 + j)) 0) % q) init < q := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons _ _ ih => exact fun _ _ => ih _ (Nat.mod_lt _ hq)
  rw [← Nat.mod_eq_of_lt (hneg_lt _ 0 hq), nat_sub_mod_int_eq q _ _ hq, Int.sub_emod,
    foldl_range_mod_eq_sumRange, foldl_range_mod_eq_sumRange, ← Int.sub_emod]
  rw [sumRange_congr (n := k + 1) (g := fun i => (a.getD i 0 : Int) * (b.getD (k - i) 0 : Int))
      (fun _ _ => Int.natCast_mul _ _),
    sumRange_congr (n := mlkemN - 1 - k)
      (g := fun j => (a.getD (k + 1 + j) 0 : Int) * (b.getD (mlkemN + k - (k + 1 + j)) 0 : Int))
      (fun _ _ => Int.natCast_mul _ _)]

/-! ## 3. Shared Generic CT / GS Layer Algebra & Stack Round-Trip -/

theorem ctLayerGen_length (q : Nat) (r : Nat → Nat) (f : Poly) (step offset : Nat) :
    (ctLayerGen q r f step offset).length = mlkemN := by
  simp [ctLayerGen]

theorem gsLayerGen_length (q : Nat) (r : Nat → Nat) (f : Poly) (step offset : Nat) :
    (gsLayerGen q r f step offset).length = mlkemN := by
  simp [gsLayerGen]

theorem negacyclicMulQ_length (q : Nat) (f g : Poly) : (negacyclicMulQ q f g).length = mlkemN := by
  simp [negacyclicMulQ]

theorem negacyclicMulQ_lt (q : Nat) (f g : Poly) (hq : 0 < q) (i : Nat) (hi : i < mlkemN) :
    (negacyclicMulQ q f g).getD i 0 < q := by
  unfold negacyclicMulQ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  exact Nat.mod_lt _ hq

theorem getD_ctLayerGen (q : Nat) (r : Nat → Nat) (f : Poly) (step offset idx : Nat)
    (hi : idx < mlkemN) :
    (ctLayerGen q r f step offset).getD idx 0 =
      if idx % (2 * offset) < offset then
        (f.getD idx 0 + r (step + idx / (2 * offset)) * f.getD (idx + offset) 0) % q
      else
        (f.getD (idx - offset) 0 + q - (r (step + idx / (2 * offset)) * f.getD idx 0) % q) % q := by
  unfold ctLayerGen
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem getD_gsLayerGen (q : Nat) (r : Nat → Nat) (f : Poly) (step offset idx : Nat)
    (hi : idx < mlkemN) :
    (gsLayerGen q r f step offset).getD idx 0 =
      if idx % (2 * offset) < offset then
        (f.getD idx 0 + f.getD (idx + offset) 0) % q
      else
        (r (step + idx / (2 * offset)) *
          ((f.getD (idx - offset) 0 + q - (f.getD idx 0 % q)) % q)) % q := by
  unfold gsLayerGen
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem getD_map_scale (q c : Nat) (f : Poly) (hl : f.length = mlkemN)
    (i : Nat) (hi : i < mlkemN) :
    (f.map fun x => (x * c) % q).getD i 0 = (f.getD i 0 * c) % q := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem layer_partner_lo {step offset i : Nat} (hoff : 0 < offset)
    (hsz : step * (2 * offset) = mlkemN) (hi : i < mlkemN) (hpos : i % (2 * offset) < offset) :
    i + offset < mlkemN ∧ (i + offset) / (2 * offset) = i / (2 * offset) ∧
    (i + offset) % (2 * offset) = i % (2 * offset) + offset := by
  have hblk : i / (2 * offset) < step := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm, hsz]
    exact hi)
  have hdm := Nat.div_add_mod i (2 * offset)
  have hre : i + offset = (i % (2 * offset) + offset) + i / (2 * offset) * (2 * offset) := by grind
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_right (2 * offset) hblk
    rw [hsz, Nat.succ_mul] at h1
    grind
  · rw [hre, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem layer_partner_hi {offset i : Nat} (hoff : 0 < offset) (hi : i < mlkemN)
    (hpos : ¬ i % (2 * offset) < offset) :
    i - offset < mlkemN ∧ i - offset + offset = i ∧
    (i - offset) / (2 * offset) = i / (2 * offset) ∧
    (i - offset) % (2 * offset) = i % (2 * offset) - offset ∧
    i % (2 * offset) - offset < offset := by
  have hdm := Nat.div_add_mod i (2 * offset)
  have hmod := Nat.mod_lt i (show 0 < 2 * offset by omega)
  have hre : i - offset = (i % (2 * offset) - offset) + i / (2 * offset) * (2 * offset) := by grind
  refine ⟨by omega, Nat.sub_add_cancel (by omega), ?_, ?_, by omega⟩
  · rw [hre, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_scale_eq (q a b c : Nat) (hq : 0 < q) :
    ((a * c) % q + (b * c) % q) % q = ((a + b) % q * c) % q := by
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  simp only [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod,
    Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  apply congrArg (· % (q : Int))
  grind

private theorem mod_sub_mul_scale_eq (q a b r c : Nat) (hq : 0 < q) :
    (r * (((a * c) % q + q - ((b * c) % q) % q) % q)) % q =
      ((r * ((a + q - b % q) % q)) % q * c) % q := by
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  have hl : ((r * (((a * c) % q + q - ((b * c) % q) % q) % q) % q : Nat) : Int) % (q : Int) =
      ((r : Int) * ((a : Int) * (c : Int) - (b : Int) * (c : Int))) % (q : Int) := by
    rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul, Int.mul_emod,
      nat_sub_mod_int_eq q _ _ hq, Int.sub_emod, Int.natCast_emod, Int.natCast_emod,
      Int.emod_emod, Int.emod_emod, ← Int.sub_emod, ← Int.mul_emod,
      Int.natCast_mul, Int.natCast_mul]
  have hr : ((((r * ((a + q - b % q) % q)) % q * c) % q : Nat) : Int) % (q : Int) =
      ((r : Int) * ((a : Int) - (b : Int)) * (c : Int)) % (q : Int) := by
    rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul, Int.mul_emod, Int.natCast_emod,
      Int.emod_emod, Int.natCast_mul, Int.mul_emod (r : Int), nat_sub_mod_int_eq q _ _ hq,
      ← Int.mul_emod (r : Int), ← Int.mul_emod]
  rw [hl, hr]
  apply congrArg (· % (q : Int))
  grind

private theorem mod_ct_add_scale_eq (q a b r c : Nat) (hq : 0 < q) :
    ((a * c) % q + r * ((b * c) % q)) % q = ((a + r * b) % q * c) % q := by
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  simp only [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul]
  rw [Int.add_emod, Int.emod_emod, Int.mul_emod _ (_ % _), Int.emod_emod, ← Int.mul_emod,
    ← Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  apply congrArg (· % (q : Int))
  grind

private theorem mod_ct_sub_scale_eq (q a b r c : Nat) (hq : 0 < q) :
    ((a * c) % q + q - (r * ((b * c) % q)) % q) % q =
      ((a + q - (r * b) % q) % q * c) % q := by
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  have hl : ((((a * c) % q + q - (r * ((b * c) % q)) % q) % q : Nat) : Int) % (q : Int) =
      ((a : Int) * (c : Int) - (r : Int) * ((b : Int) * (c : Int))) % (q : Int) := by
    rw [nat_sub_mod_int_eq q _ _ hq, Int.sub_emod, Int.natCast_emod, Int.emod_emod,
      Int.natCast_mul r, Int.mul_emod (r : Int), Int.natCast_emod, Int.emod_emod,
      ← Int.mul_emod (r : Int), ← Int.sub_emod, Int.natCast_mul, Int.natCast_mul]
  have hr : ((((a + q - (r * b) % q) % q * c) % q : Nat) : Int) % (q : Int) =
      (((a : Int) - (r : Int) * (b : Int)) * (c : Int)) % (q : Int) := by
    rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul, Int.mul_emod,
      nat_sub_mod_int_eq q _ _ hq, ← Int.mul_emod, Int.natCast_mul]
  rw [hl, hr]
  apply congrArg (· % (q : Int))
  grind

private theorem bfy_inv_even_eq (q a b r : Nat) (hq : 0 < q) :
    ((a + r * b) % q + (a + q - (r * b) % q) % q) % q = (a * 2) % q := by
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.add_emod,
    Int.natCast_emod, Int.emod_emod, nat_sub_mod_int_eq q _ _ hq, ← Int.add_emod]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, Int.emod_emod]
  apply congrArg (· % (q : Int))
  grind

private theorem bfy_inv_odd_eq (q a b r rinv : Nat) (hq : 1 < q) (hr : (r * rinv) % q = 1) :
    (rinv * (((a + r * b) % q + q - ((a + q - (r * b) % q) % q) % q) % q)) % q = (b * 2) % q := by
  have hri : ((rinv : Int) * (r : Int)) % (q : Int) = 1 % (q : Int) := by
    rw [Int.mul_comm, ← Int.natCast_mul, ← Int.natCast_emod, hr]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul, Int.mul_emod,
    nat_sub_mod_int_eq q _ _ (by omega), Int.sub_emod, Int.natCast_emod, Int.emod_emod,
    nat_sub_mod_int_eq q _ _ (by omega), ← Int.sub_emod, ← Int.mul_emod]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, Int.emod_emod]
  rw [show (rinv : Int) * ((a : Int) + (r : Int) * (b : Int) -
      ((a : Int) - (r : Int) * (b : Int))) = ((rinv : Int) * (r : Int)) * ((b : Int) * (2 : Nat))
      by grind, Int.mul_emod, hri, ← Int.mul_emod, Int.one_mul]

private theorem bfy_fwd_even_eq (q a b r rinv : Nat) (hq : 1 < q) (hr : (r * rinv) % q = 1) :
    ((a + b) % q + r * ((rinv * ((a + q - b % q) % q)) % q)) % q = (a * 2) % q := by
  have hri : ((r : Int) * (rinv : Int)) % (q : Int) = 1 % (q : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, hr]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hl : ((((a + b) % q + r * ((rinv * ((a + q - b % q) % q)) % q)) % q : Nat) : Int) %
      (q : Int) = (((a : Int) + (b : Int)) + ((r : Int) * (rinv : Int)) *
        ((a : Int) - (b : Int))) % (q : Int) := by
    rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.add_emod, Int.natCast_emod,
      Int.emod_emod, Int.natCast_mul, Int.mul_emod (r : Int), Int.natCast_emod, Int.emod_emod,
      Int.natCast_mul, Int.mul_emod (rinv : Int), nat_sub_mod_int_eq q _ _ (by omega),
      ← Int.mul_emod (rinv : Int), ← Int.mul_emod (r : Int), ← Int.mul_assoc,
      ← Int.add_emod, Int.natCast_add]
  rw [hl, Int.add_emod, Int.mul_emod ((r : Int) * _), hri, ← Int.mul_emod, Int.one_mul,
    ← Int.add_emod, Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
  apply congrArg (· % (q : Int))
  grind

private theorem bfy_fwd_odd_eq (q a b r rinv : Nat) (hq : 1 < q) (hr : (r * rinv) % q = 1) :
    ((a + b) % q + q - (r * ((rinv * ((a + q - b % q) % q)) % q)) % q) % q = (b * 2) % q := by
  have hri : ((r : Int) * (rinv : Int)) % (q : Int) = 1 % (q : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, hr]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  apply nat_eq_of_int_emod_eq q _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hl : ((((a + b) % q + q - (r * ((rinv * ((a + q - b % q) % q)) % q)) % q) % q : Nat) : Int) %
      (q : Int) = (((a : Int) + (b : Int)) - ((r : Int) * (rinv : Int)) *
        ((a : Int) - (b : Int))) % (q : Int) := by
    rw [nat_sub_mod_int_eq q _ _ (by omega), Int.sub_emod, Int.natCast_emod, Int.emod_emod,
      Int.natCast_mul, Int.mul_emod (r : Int), Int.natCast_emod, Int.emod_emod,
      Int.natCast_mul, Int.mul_emod (rinv : Int), nat_sub_mod_int_eq q _ _ (by omega),
      ← Int.mul_emod (rinv : Int), ← Int.mul_emod (r : Int), ← Int.mul_assoc,
      ← Int.sub_emod, Int.natCast_add]
  rw [hl, Int.sub_emod, Int.mul_emod ((r : Int) * _), hri, ← Int.mul_emod, Int.one_mul,
    ← Int.sub_emod, Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
  apply congrArg (· % (q : Int))
  grind

theorem getElem_eq_getD_256 (xs : Poly) (_hl : xs.length = mlkemN) (i : Nat)
    (hi : i < xs.length) : xs[i] = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem gsLayerGen_scale (q c : Nat) (r : Nat → Nat) (f : Poly) (step offset : Nat)
    (hq : 0 < q) (hl : f.length = mlkemN) (hoff : 0 < offset)
    (hsz : step * (2 * offset) = mlkemN) :
    gsLayerGen q r (f.map fun x => (x * c) % q) step offset =
      (gsLayerGen q r f step offset).map fun x => (x * c) % q := by
  apply List.ext_getElem
  · simp [gsLayerGen]
  · intro i hi1 _
    rw [gsLayerGen_length] at hi1
    rw [getElem_eq_getD_256 _ (gsLayerGen_length _ _ _ _ _),
      getElem_eq_getD_256 _ (by simp [gsLayerGen_length]),
      getD_map_scale q c _ (gsLayerGen_length _ _ _ _ _) i hi1,
      getD_gsLayerGen _ _ _ _ _ _ hi1, getD_gsLayerGen _ _ _ _ _ _ hi1]
    split
    · rename_i hpos
      have hp := layer_partner_lo hoff hsz hi1 hpos
      rw [getD_map_scale q c f hl i hi1, getD_map_scale q c f hl (i + offset) hp.1]
      exact mod_add_scale_eq q _ _ c hq
    · rename_i hpos
      have hp := layer_partner_hi hoff hi1 hpos
      rw [getD_map_scale q c f hl (i - offset) hp.1, getD_map_scale q c f hl i hi1]
      exact mod_sub_mul_scale_eq q _ _ _ c hq

theorem ctLayerGen_scale (q c : Nat) (r : Nat → Nat) (f : Poly) (step offset : Nat)
    (hq : 0 < q) (hl : f.length = mlkemN) (hoff : 0 < offset)
    (hsz : step * (2 * offset) = mlkemN) :
    ctLayerGen q r (f.map fun x => (x * c) % q) step offset =
      (ctLayerGen q r f step offset).map fun x => (x * c) % q := by
  apply List.ext_getElem
  · simp [ctLayerGen]
  · intro i hi1 _
    rw [ctLayerGen_length] at hi1
    rw [getElem_eq_getD_256 _ (ctLayerGen_length _ _ _ _ _),
      getElem_eq_getD_256 _ (by simp [ctLayerGen_length]),
      getD_map_scale q c _ (ctLayerGen_length _ _ _ _ _) i hi1,
      getD_ctLayerGen _ _ _ _ _ _ hi1, getD_ctLayerGen _ _ _ _ _ _ hi1]
    split
    · rename_i hpos
      have hp := layer_partner_lo hoff hsz hi1 hpos
      rw [getD_map_scale q c f hl i hi1, getD_map_scale q c f hl (i + offset) hp.1]
      exact mod_ct_add_scale_eq q _ _ _ c hq
    · rename_i hpos
      have hp := layer_partner_hi hoff hi1 hpos
      rw [getD_map_scale q c f hl (i - offset) hp.1, getD_map_scale q c f hl i hi1]
      exact mod_ct_sub_scale_eq q _ _ _ c hq

theorem gsLayerGen_ctLayerGen (q : Nat) (r rinv : Nat → Nat) (f : Poly) (step offset : Nat)
    (hq : 1 < q) (hl : f.length = mlkemN) (hoff : 0 < offset)
    (hsz : step * (2 * offset) = mlkemN)
    (hinv : ∀ blk < step, (r (step + blk) * rinv (step + blk)) % q = 1) :
    gsLayerGen q rinv (ctLayerGen q r f step offset) step offset =
      f.map fun x => (x * 2) % q := by
  apply List.ext_getElem
  · simp [gsLayerGen, hl]
  · intro i hi1 _
    rw [gsLayerGen_length] at hi1
    rw [getElem_eq_getD_256 _ (gsLayerGen_length _ _ _ _ _),
      getElem_eq_getD_256 _ (by simp [hl]),
      getD_map_scale q 2 f hl i hi1, getD_gsLayerGen _ _ _ _ _ _ hi1]
    have hblk : i / (2 * offset) < step :=
      Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm, hsz]
        exact hi1)
    split
    · rename_i hpos
      have hp := layer_partner_lo hoff hsz hi1 hpos
      rw [getD_ctLayerGen _ _ _ _ _ _ hi1, getD_ctLayerGen _ _ _ _ _ _ hp.1]
      simp only [hpos, hp.2.1, hp.2.2, show ¬ (i % (2 * offset) + offset < offset) by omega,
        Nat.add_sub_cancel, ↓reduceIte]
      exact bfy_inv_even_eq q _ _ _ (by omega)
    · rename_i hpos
      have hp := layer_partner_hi hoff hi1 hpos
      rw [getD_ctLayerGen _ _ _ _ _ _ hp.1, getD_ctLayerGen _ _ _ _ _ _ hi1]
      simp only [hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hpos, hp.2.1, ↓reduceIte]
      exact bfy_inv_odd_eq q _ _ _ _ hq (hinv _ hblk)

theorem ctLayerGen_gsLayerGen (q : Nat) (r rinv : Nat → Nat) (f : Poly) (step offset : Nat)
    (hq : 1 < q) (hl : f.length = mlkemN) (hoff : 0 < offset)
    (hsz : step * (2 * offset) = mlkemN)
    (hinv : ∀ blk < step, (r (step + blk) * rinv (step + blk)) % q = 1) :
    ctLayerGen q r (gsLayerGen q rinv f step offset) step offset =
      f.map fun x => (x * 2) % q := by
  apply List.ext_getElem
  · simp [ctLayerGen, hl]
  · intro i hi1 _
    rw [ctLayerGen_length] at hi1
    rw [getElem_eq_getD_256 _ (ctLayerGen_length _ _ _ _ _),
      getElem_eq_getD_256 _ (by simp [hl]),
      getD_map_scale q 2 f hl i hi1, getD_ctLayerGen _ _ _ _ _ _ hi1]
    have hblk : i / (2 * offset) < step :=
      Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm, hsz]
        exact hi1)
    split
    · rename_i hpos
      have hp := layer_partner_lo hoff hsz hi1 hpos
      rw [getD_gsLayerGen _ _ _ _ _ _ hi1, getD_gsLayerGen _ _ _ _ _ _ hp.1]
      simp only [hpos, hp.2.1, hp.2.2, show ¬ (i % (2 * offset) + offset < offset) by omega,
        Nat.add_sub_cancel, ↓reduceIte]
      exact bfy_fwd_even_eq q _ _ _ _ hq (hinv _ hblk)
    · rename_i hpos
      have hp := layer_partner_hi hoff hi1 hpos
      rw [getD_gsLayerGen _ _ _ _ _ _ hp.1, getD_gsLayerGen _ _ _ _ _ _ hi1]
      simp only [hp.2.2.2.1, hp.2.2.2.2, hpos, hp.2.1, ↓reduceIte]
      exact bfy_fwd_odd_eq q _ _ _ _ hq (hinv _ hblk)

theorem map_scale_comp (q a b : Nat) (f : Poly) :
    (f.map fun x => (x * a) % q).map (fun x => (x * b) % q) =
      f.map fun x => (x * (a * b)) % q := by
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp_def]
  rw [Nat.mul_mod (x * a % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

theorem map_mod_eq_self (q : Nat) (f : Poly) (hl : f.length = mlkemN)
    (hcan : ∀ i < mlkemN, f.getD i 0 < q) : f.map (· % q) = f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    rw [List.getElem_map]
    have hlt := hcan i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hlt
    exact Nat.mod_eq_of_lt hlt

/-- Generic stack cancellation: applying `gsLayerGen` along `layers.reverse` after `ctLayerGen`
along `layers` multiplies every coefficient by `2^(layers.length)` mod `q` (shared by 7-layer
and 8-layer NTTs!). -/
theorem gsStack_ctStack (q : Nat) (r rinv : Nat → Nat) (layers : List (Nat × Nat)) (f : Poly)
    (hq : 1 < q) (hl : f.length = mlkemN) (hcan : ∀ i < mlkemN, f.getD i 0 < q)
    (hvalid : ∀ p ∈ layers, 0 < p.2 ∧ p.1 * (2 * p.2) = mlkemN ∧
      ∀ blk < p.1, (r (p.1 + blk) * rinv (p.1 + blk)) % q = 1) :
    layers.reverse.foldl (fun acc p => gsLayerGen q rinv acc p.1 p.2)
      (layers.foldl (fun acc p => ctLayerGen q r acc p.1 p.2) f) =
      f.map fun x => (x * 2 ^ layers.length) % q := by
  induction layers generalizing f with
  | nil =>
    simp only [List.reverse_nil, List.foldl_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]
    exact (map_mod_eq_self q f hl hcan).symm
  | cons p rest ih =>
    have hp := hvalid p (.head _)
    have hrest : ∀ q' ∈ rest, 0 < q'.2 ∧ q'.1 * (2 * q'.2) = mlkemN ∧
        ∀ blk < q'.1, (r (q'.1 + blk) * rinv (q'.1 + blk)) % q = 1 :=
      fun q' hq' => hvalid q' (.tail _ hq')
    have hct_can : ∀ i < mlkemN, (ctLayerGen q r f p.1 p.2).getD i 0 < q := by
      intro i hi
      rw [getD_ctLayerGen _ _ _ _ _ _ hi]
      split <;> exact Nat.mod_lt _ (by omega)
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons,
      ih _ (ctLayerGen_length _ _ _ _ _) hct_can hrest,
      gsLayerGen_scale q _ rinv _ p.1 p.2 (by omega) (ctLayerGen_length _ _ _ _ _) hp.1 hp.2.1,
      gsLayerGen_ctLayerGen q r rinv f p.1 p.2 hq hl hp.1 hp.2.1 hp.2.2, map_scale_comp]
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm 2]

/-- Generic inverse stack cancellation: applying `ctLayerGen` along `layers` after `gsLayerGen`
along `layers.reverse` multiplies every coefficient by `2^(layers.length)` mod `q`. -/
theorem ctStack_gsStack (q : Nat) (r rinv : Nat → Nat) (layers : List (Nat × Nat)) (f : Poly)
    (hq : 1 < q) (hl : f.length = mlkemN) (hcan : ∀ i < mlkemN, f.getD i 0 < q)
    (hvalid : ∀ p ∈ layers, 0 < p.2 ∧ p.1 * (2 * p.2) = mlkemN ∧
      ∀ blk < p.1, (r (p.1 + blk) * rinv (p.1 + blk)) % q = 1) :
    layers.foldl (fun acc p => ctLayerGen q r acc p.1 p.2)
      (layers.reverse.foldl (fun acc p => gsLayerGen q rinv acc p.1 p.2) f) =
      f.map fun x => (x * 2 ^ layers.length) % q := by
  induction layers generalizing f with
  | nil =>
    simp only [List.reverse_nil, List.foldl_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]
    exact (map_mod_eq_self q f hl hcan).symm
  | cons p rest ih =>
    have hp := hvalid p (.head _)
    have hrest : ∀ q' ∈ rest, 0 < q'.2 ∧ q'.1 * (2 * q'.2) = mlkemN ∧
        ∀ blk < q'.1, (r (q'.1 + blk) * rinv (q'.1 + blk)) % q = 1 :=
      fun q' hq' => hvalid q' (.tail _ hq')
    have hgs_len : ∀ (ls : List (Nat × Nat)) (g : Poly), g.length = mlkemN →
        (ls.foldl (fun acc x => gsLayerGen q rinv acc x.1 x.2) g).length = mlkemN := by
      intro ls
      induction ls with
      | nil => exact fun _ h => h
      | cons x xs ihs => exact fun _ _ => ihs _ (gsLayerGen_length _ _ _ _ _)
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      ctLayerGen_gsLayerGen q r rinv _ p.1 p.2 hq (hgs_len _ _ hl) hp.1 hp.2.1 hp.2.2]
    have hct_scale : ∀ (ls : List (Nat × Nat)) (g : Poly) (c : Nat), g.length = mlkemN →
        (∀ x ∈ ls, 0 < x.2 ∧ x.1 * (2 * x.2) = mlkemN) →
        ls.foldl (fun acc x => ctLayerGen q r acc x.1 x.2) (g.map fun y => (y * c) % q) =
          (ls.foldl (fun acc x => ctLayerGen q r acc x.1 x.2) g).map fun y => (y * c) % q := by
      intro ls
      induction ls with
      | nil => exact fun _ _ _ _ => rfl
      | cons x xs ihs =>
        intro g c hgl hls
        have hx := hls x (.head _)
        rw [List.foldl_cons, List.foldl_cons,
          ctLayerGen_scale q c r g x.1 x.2 (by omega) hgl hx.1 hx.2,
          ihs _ c (ctLayerGen_length _ _ _ _ _) (fun y hy => hls y (.tail _ hy))]
    rw [hct_scale rest _ 2 (hgs_len _ _ hl) (fun x hx => ⟨(hrest x hx).1, (hrest x hx).2.1⟩),
      ih f hl hcan hrest, map_scale_comp]
    simp only [List.length_cons, Nat.pow_succ]


theorem ctStack_scale (q c : Nat) (r : Nat → Nat) (ls : List (Nat × Nat)) (g : Poly)
    (hq : 0 < q) (hgl : g.length = mlkemN) (hls : ∀ x ∈ ls, 0 < x.2 ∧ x.1 * (2 * x.2) = mlkemN) :
    ls.foldl (fun acc x => ctLayerGen q r acc x.1 x.2) (g.map fun y => (y * c) % q) =
      (ls.foldl (fun acc x => ctLayerGen q r acc x.1 x.2) g).map fun y => (y * c) % q := by
  induction ls generalizing g with
  | nil => rfl
  | cons x rest ih =>
    have hx := hls x (.head _)
    rw [List.foldl_cons, List.foldl_cons,
      ctLayerGen_scale q c r g x.1 x.2 hq hgl hx.1 hx.2,
      ih _ (ctLayerGen_length _ _ _ _ _) (fun y hy => hls y (.tail _ hy))]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
