/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.NttCoreMath

/-!
# Generic 7-Layer Incomplete Negacyclic NTT/INTT & Convolution (`MlKemNttMath`)

Pure algebraic proofs (`<= std3`, `0` sorry, `0` Kraken TCB types) for 7-layer incomplete
256-point negacyclic NTT in `ℤ_q[X] / (X^256 + 1)`:
1. `ntt7Q`, `invNtt7Q`, `multiplyNTTs7Q` — definitionally equal to
   `BoringSsl.Ref.MlKem768.{ntt, invNtt, multiplyNTTs}` at `q = 3329, ζ = 17`.
2. Generic 7-layer round-trip (`invNtt7Q_ntt7Q_roundtrip`, `ntt7Q_invNtt7Q_roundtrip`) and
   exact convolution (`invNtt7Q_multiplyNTTs7Q_ntt7Q`).
3. Instantiations for ML-KEM (`3329`), Kronecker `FNT-257` (`257`), and `NTT-769` (`769`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. 7-Layer Incomplete NTT / INTT / Pointwise Definitions -/
def nttRootQ (q ζ i : Nat) : Nat := powMod ζ (bitRev7 i) q
def invNttRootQ (q ζ i : Nat) : Nat := powMod ζ (256 - bitRev7 i) q
def modRootQ (q ζ i : Nat) : Nat := powMod ζ (2 * bitRev7 i + 1) q

def nttLayerQ (q ζ : Nat) (f : Poly) (step offset : Nat) : Poly :=
  ctLayerGen q (nttRootQ q ζ) f step offset

def ntt7Q (q ζ : Nat) (f : Poly) : Poly :=
  let layers := [(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2)]
  layers.foldl (fun acc (step, off) => nttLayerQ q ζ acc step off) (f.map (· % q))

def invNttLayerQ (q ζ : Nat) (f : Poly) (step offset : Nat) : Poly :=
  gsLayerGen q (invNttRootQ q ζ) f step offset

def invNtt7Q (q ζ inv128 : Nat) (f : Poly) : Poly :=
  let layers := [(64, 2), (32, 4), (16, 8), (8, 16), (4, 32), (2, 64), (1, 128)]
  let raw := layers.foldl (fun acc (step, off) => invNttLayerQ q ζ acc step off) (f.map (· % q))
  raw.map fun c => (c * inv128) % q

def baseCaseMulQ (q a0 a1 b0 b1 gamma : Nat) : Nat × Nat :=
  ((a0 * b0 + a1 * b1 * gamma) % q, (a0 * b1 + a1 * b0) % q)

def multiplyNTTs7Q (q ζ : Nat) (f g : Poly) : Poly :=
  ((List.range 128).map fun i =>
    let (c0, c1) := baseCaseMulQ q
      (f.getD (2 * i) 0) (f.getD (2 * i + 1) 0)
      (g.getD (2 * i) 0) (g.getD (2 * i + 1) 0) (modRootQ q ζ i)
    [c0, c1]).flatten


theorem ntt7Q_mlkem_eq : ntt7Q mlkemQ mlkemZeta = ntt := rfl
theorem invNtt7Q_mlkem_eq : invNtt7Q mlkemQ mlkemZeta mlkemInv128 = invNtt := rfl
theorem multiplyNTTs7Q_mlkem_eq : multiplyNTTs7Q mlkemQ mlkemZeta = multiplyNTTs := rfl

theorem nttLayerQ_length (q ζ : Nat) (f : Poly) (step offset : Nat) :
    (nttLayerQ q ζ f step offset).length = mlkemN :=
  ctLayerGen_length q _ f step offset

theorem invNttLayerQ_length (q ζ : Nat) (f : Poly) (step offset : Nat) :
    (invNttLayerQ q ζ f step offset).length = mlkemN :=
  gsLayerGen_length q _ f step offset

theorem ntt7Q_length (q ζ : Nat) (f : Poly) : (ntt7Q q ζ f).length = mlkemN := by
  simp [ntt7Q, nttLayerQ, ctLayerGen]

theorem invNtt7Q_length (q ζ inv128 : Nat) (f : Poly) :
    (invNtt7Q q ζ inv128 f).length = mlkemN := by
  simp [invNtt7Q, invNttLayerQ, gsLayerGen]


/-! ## 4. 7-Layer NTT Round-Trip & Convolution Theorems -/

private theorem bitRev7_lt_128_fin : ∀ i : Fin 128, bitRev7 i.val < 128 := by
  decide +kernel

theorem nttRootQ_mul_invNttRootQ (q ζ i : Nat) (hq : 1 < q)
    (hper : powMod ζ 256 q = 1) (hi : i < 128) :
    (nttRootQ q ζ i * invNttRootQ q ζ i) % q = 1 := by
  unfold nttRootQ invNttRootQ
  rw [← powMod_add ζ _ _ q hq]
  have hlt : bitRev7 i < 128 := bitRev7_lt_128_fin ⟨i, hi⟩
  rw [show bitRev7 i + (256 - bitRev7 i) = 256 by omega, hper]

private theorem ntt7_layers_valid (q ζ : Nat) (hq : 1 < q) (hper : powMod ζ 256 q = 1) :
    ∀ p ∈ ([(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2)] : List (Nat × Nat)),
      0 < p.2 ∧ p.1 * (2 * p.2) = mlkemN ∧
      ∀ blk < p.1, (nttRootQ q ζ (p.1 + blk) * invNttRootQ q ζ (p.1 + blk)) % q = 1 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, fun blk hb => nttRootQ_mul_invNttRootQ q ζ _ hq hper (by omega)⟩

/-- Generic 7-layer NTT/INTT round-trip: `invNtt7Q (ntt7Q f) = f`. -/
theorem invNtt7Q_ntt7Q_roundtrip (q ζ inv128 : Nat) (f : Poly)
    (hq : 1 < q) (hper : powMod ζ 256 q = 1) (hinv : (128 * inv128) % q = 1)
    (hl : f.length = mlkemN) (hcan : ∀ i < mlkemN, f.getD i 0 < q) :
    invNtt7Q q ζ inv128 (ntt7Q q ζ f) = f := by
  have hfmod := map_mod_eq_self q f hl hcan
  have hntt_can : ∀ i < mlkemN, (ntt7Q q ζ f).getD i 0 < q := by
    intro i hi
    unfold ntt7Q nttLayerQ
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_ctLayerGen _ _ _ _ _ _ hi]
    split <;> exact Nat.mod_lt _ (by omega)
  have hmap : (ntt7Q q ζ f).map (· % q) = ntt7Q q ζ f :=
    map_mod_eq_self q _ (ntt7Q_length _ _ _) hntt_can
  unfold invNtt7Q
  dsimp only
  rw [hmap]
  unfold ntt7Q
  dsimp only
  rw [hfmod]
  change ([(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2)].reverse.foldl
    (fun acc p => gsLayerGen q (invNttRootQ q ζ) acc p.1 p.2)
    ([(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2)].foldl
      (fun acc p => ctLayerGen q (nttRootQ q ζ) acc p.1 p.2) f)).map (fun c => (c * inv128) % q) = f
  rw [gsStack_ctStack q (nttRootQ q ζ) (invNttRootQ q ζ) _ f hq hl hcan
      (ntt7_layers_valid q ζ hq hper), map_scale_comp]
  have h128 : ∀ x, (x * (2 ^ 7 * inv128)) % q = x % q := fun x => by
    rw [Nat.mul_mod, show 2 ^ 7 * inv128 = 128 * inv128 from rfl, hinv, Nat.mul_one, Nat.mod_mod]
  simpa only [List.length_cons, List.length_nil, h128] using hfmod

/-- Generic 7-layer INTT/NTT round-trip: `ntt7Q (invNtt7Q f) = f`. -/
theorem ntt7Q_invNtt7Q_roundtrip (q ζ inv128 : Nat) (f : Poly)
    (hq : 1 < q) (hper : powMod ζ 256 q = 1) (hinv : (128 * inv128) % q = 1)
    (hl : f.length = mlkemN) (hcan : ∀ i < mlkemN, f.getD i 0 < q) :
    ntt7Q q ζ (invNtt7Q q ζ inv128 f) = f := by
  have hfmod := map_mod_eq_self q f hl hcan
  have hlayers := ntt7_layers_valid q ζ hq hper
  let ls : List (Nat × Nat) := [(1, 128), (2, 64), (4, 32), (8, 16), (16, 8), (32, 4), (64, 2)]
  have hraw_len : (ls.reverse.foldl (fun acc p => gsLayerGen q (invNttRootQ q ζ) acc p.1 p.2)
      f).length = mlkemN := by
    simp [ls, gsLayerGen]
  have hct_scale : ∀ (xs : List (Nat × Nat)) (g : Poly) (c : Nat), g.length = mlkemN →
      (∀ x ∈ xs, 0 < x.2 ∧ x.1 * (2 * x.2) = mlkemN) →
      xs.foldl (fun acc x => ctLayerGen q (nttRootQ q ζ) acc x.1 x.2)
        (g.map fun y => (y * c) % q) =
        (xs.foldl (fun acc x => ctLayerGen q (nttRootQ q ζ) acc x.1 x.2) g).map
          fun y => (y * c) % q := by
    intro xs
    induction xs with
    | nil => exact fun _ _ _ _ => rfl
    | cons x rest ih =>
      intro g c hgl hxs
      have hx := hxs x (.head _)
      rw [List.foldl_cons, List.foldl_cons,
        ctLayerGen_scale q c _ g x.1 x.2 (by omega) hgl hx.1 hx.2,
        ih _ c (ctLayerGen_length _ _ _ _ _) (fun y hy => hxs y (.tail _ hy))]
  unfold ntt7Q invNtt7Q
  dsimp only
  rw [hfmod]
  have hmod_idem : ∀ (g : Poly), (g.map fun c => (c * inv128) % q).map (· % q) =
      g.map fun c => (c * inv128) % q := fun g => by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => Nat.mod_mod _ _
  rw [hmod_idem]
  change ls.foldl (fun acc p => ctLayerGen q (nttRootQ q ζ) acc p.1 p.2)
    ((ls.reverse.foldl (fun acc p => gsLayerGen q (invNttRootQ q ζ) acc p.1 p.2) f).map
      fun c => (c * inv128) % q) = f
  rw [hct_scale ls _ inv128 hraw_len (fun x hx => ⟨(hlayers x hx).1, (hlayers x hx).2.1⟩),
    ctStack_gsStack q (nttRootQ q ζ) (invNttRootQ q ζ) ls f hq hl hcan hlayers, map_scale_comp]
  have h128 : ∀ x, (x * (2 ^ 7 * inv128)) % q = x % q := fun x => by
    rw [Nat.mul_mod, show 2 ^ 7 * inv128 = 128 * inv128 from rfl, hinv, Nat.mul_one, Nat.mod_mod]
  simpa only [ls, List.length_cons, List.length_nil, h128] using hfmod

private theorem ntt7_exp_id_fin :
    ∀ (L : Fin 7) (i : Fin 128),
      let step := 2 ^ L.val
      let m := 2 ^ (6 - L.val)
      (m * (2 * bitRev7 i.val + 1)) % 256 =
        (bitRev7 (step + i.val / (2 * m)) + 128 * ((i.val / m) % 2)) % 256 := by
  decide +kernel

theorem modRootQ_pow_layer (q ζ : Nat) (hq : 1 < q)
    (hneg : powMod ζ 128 q = q - 1) (hper : powMod ζ 256 q = 1)
    (L i : Nat) (hL : L < 7) (hi : i < 128) :
    let step := 2 ^ L
    let m := 2 ^ (6 - L)
    let r := nttRootQ q ζ (step + i / (2 * m))
    powMod (modRootQ q ζ i) m q =
      if (i / m) % 2 = 0 then r % q else (q - r % q) % q := by
  dsimp only [modRootQ, nttRootQ]
  rw [← powMod_mul ζ (2 * bitRev7 i + 1) (2 ^ (6 - L)) q hq,
    Nat.mul_comm (2 * bitRev7 i + 1), powMod_mod_period ζ _ q 256 hq hper]
  have hexp := ntt7_exp_id_fin ⟨L, hL⟩ ⟨i, hi⟩
  dsimp only at hexp
  rw [hexp, ← powMod_mod_period ζ _ q 256 hq hper]
  rcases (by omega : (i / 2 ^ (6 - L)) % 2 = 0 ∨ (i / 2 ^ (6 - L)) % 2 = 1) with h0 | h1
  · simp only [h0, Nat.mul_zero, Nat.add_zero, ↓reduceIte]
    rw [powMod_eq_mod_exp _ _ _ hq, Nat.mod_mod]
  · simp only [h1, Nat.mul_one, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
    rw [powMod_add ζ _ 128 q hq, hneg, powMod_eq_mod_exp ζ _ q hq]
    have hx : ζ ^ bitRev7 (2 ^ L + i / (2 * 2 ^ (6 - L))) % q < q := Nat.mod_lt _ (by omega)
    generalize ζ ^ bitRev7 (2 ^ L + i / (2 * 2 ^ (6 - L))) % q = x at hx ⊢
    rw [Nat.mod_eq_of_lt hx]
    apply mod_eq_of_add_mod_zero q (x * (q - 1)) (q - x) x (by omega)
    · rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right x (by omega)),
        Nat.mul_mod_left]
    · rw [Nat.sub_add_cancel (Nat.le_of_lt hx), Nat.mod_self]

private noncomputable def evalQuadRange (f : Poly) (base : Nat) : Nat → Int → Int × Int
  | 0, _ => (0, 0)
  | m + 1, γ =>
    let p := evalQuadRange f base m γ
    (p.1 + (f.getD (base + 2 * m) 0 : Int) * γ ^ m,
     p.2 + (f.getD (base + 2 * m + 1) 0 : Int) * γ ^ m)

private theorem evalQuadRange_add (f : Poly) (base m n : Nat) (γ : Int) :
    evalQuadRange f base (m + n) γ =
      let lo := evalQuadRange f base m γ
      let hi := evalQuadRange f (base + 2 * m) n γ
      (lo.1 + hi.1 * γ ^ m, lo.2 + hi.2 * γ ^ m) := by
  induction n with
  | zero => simp [evalQuadRange]
  | succ n ih =>
    change evalQuadRange f base ((m + n) + 1) γ = _
    simp only [evalQuadRange, ih, Int.pow_add,
      show base + 2 * (m + n) = base + 2 * m + 2 * n by omega]
    apply Prod.ext <;> grind

private theorem evalQuadRange_lin_comb (q : Nat) (f g : Poly) (dstBase srcBase off m : Nat)
    (γ c : Int)
    (h : ∀ k < 2 * m, (g.getD (dstBase + k) 0 : Int) % (q : Int) =
      ((f.getD (srcBase + k) 0 : Int) + c * (f.getD (srcBase + off + k) 0 : Int)) % (q : Int)) :
    (evalQuadRange g dstBase m γ).1 % (q : Int) =
      ((evalQuadRange f srcBase m γ).1 + c * (evalQuadRange f (srcBase + off) m γ).1) % (q : Int) ∧
    (evalQuadRange g dstBase m γ).2 % (q : Int) =
      ((evalQuadRange f srcBase m γ).2 + c * (evalQuadRange f (srcBase + off) m γ).2) %
        (q : Int) := by
  induction m with
  | zero => simp [evalQuadRange]
  | succ m ih =>
    have hm := ih (fun k hk => h k (by omega))
    have he := h (2 * m) (by omega)
    have ho := h (2 * m + 1) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at ho
    simp only [evalQuadRange]
    constructor
    · rw [Int.add_emod, hm.1, Int.mul_emod, he, ← Int.mul_emod, ← Int.add_emod]
      apply congrArg (· % (q : Int))
      grind
    · rw [Int.add_emod, hm.2, Int.mul_emod, ho, ← Int.mul_emod, ← Int.add_emod]
      apply congrArg (· % (q : Int))
      grind

private theorem evalQuadRange_nttLayerQ (q ζ : Nat) (f : Poly) (L i : Nat)
    (hq : 1 < q) (hneg : powMod ζ 128 q = q - 1) (hper : powMod ζ 256 q = 1)
    (hL : L < 7) (hi : i < 128) :
    let step := 2 ^ L
    let m := 2 ^ (6 - L)
    let γ : Int := (modRootQ q ζ i : Int)
    (evalQuadRange (nttLayerQ q ζ f step (2 * m)) (2 * (i / m * m)) m γ).1 % (q : Int) =
      (evalQuadRange f (2 * (i / (2 * m) * (2 * m))) (2 * m) γ).1 % (q : Int) ∧
    (evalQuadRange (nttLayerQ q ζ f step (2 * m)) (2 * (i / m * m)) m γ).2 % (q : Int) =
      (evalQuadRange f (2 * (i / (2 * m) * (2 * m))) (2 * m) γ).2 % (q : Int) := by
  dsimp only
  have hm_pos : 0 < 2 ^ (6 - L) := Nat.two_pow_pos _
  have hsz : 2 ^ L * (4 * 2 ^ (6 - L)) = mlkemN := by
    calc 2 ^ L * (4 * 2 ^ (6 - L)) = 4 * (2 ^ L * 2 ^ (6 - L)) := by ac_rfl
    _ = 4 * 2 ^ (L + (6 - L)) := by rw [← Nat.pow_add]
    _ = mlkemN := by
      rw [show L + (6 - L) = 6 by omega]
      decide
  have hpow := modRootQ_pow_layer q ζ hq hneg hper L i hL hi
  dsimp only at hpow
  rw [powMod_eq_mod_exp _ _ _ hq] at hpow
  generalize 2 ^ (6 - L) = m at hm_pos hsz hpow ⊢
  generalize 2 ^ L = step at hsz hpow ⊢
  have hsz128 : step * (2 * m) = 128 := by
    dsimp only [mlkemN] at hsz
    grind
  have hblk_lt : i / (2 * m) < step :=
    Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm, hsz128]
      exact hi)
  have hpbase : 2 * (i / (2 * m) * (2 * m)) + 4 * m ≤ mlkemN := by
    have hle := Nat.mul_le_mul_right (4 * m) hblk_lt
    rw [hsz, Nat.succ_mul] at hle
    grind
  have hpow_int : ((modRootQ q ζ i : Int) ^ m) % (q : Int) =
      ((if i / m % 2 = 0 then nttRootQ q ζ (step + i / (2 * m)) % q
        else (q - nttRootQ q ζ (step + i / (2 * m)) % q) % q : Nat) : Int) := by
    rw [← Int.natCast_pow, ← Int.natCast_emod, hpow]
  have hdiv2 : i / (2 * m) = (i / m) / 2 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
  have hdm2 := Nat.div_add_mod (i / m) 2
  have hsplit := evalQuadRange_add f (2 * (i / (2 * m) * (2 * m))) m m (modRootQ q ζ i : Int)
  rw [show m + m = 2 * m by omega] at hsplit
  have hcombine : ∀ (dst : Nat) (c : Int),
      ((modRootQ q ζ i : Int) ^ m) % (q : Int) = c % (q : Int) →
      (∀ k < 2 * m, ((nttLayerQ q ζ f step (2 * m)).getD (dst + k) 0 : Int) % (q : Int) =
        ((f.getD (2 * (i / (2 * m) * (2 * m)) + k) 0 : Int) +
          c * (f.getD (2 * (i / (2 * m) * (2 * m)) + 2 * m + k) 0 : Int)) % (q : Int)) →
      (evalQuadRange (nttLayerQ q ζ f step (2 * m)) dst m (modRootQ q ζ i : Int)).1 % (q : Int) =
        (evalQuadRange f (2 * (i / (2 * m) * (2 * m))) (2 * m) (modRootQ q ζ i : Int)).1 %
          (q : Int) ∧
      (evalQuadRange (nttLayerQ q ζ f step (2 * m)) dst m (modRootQ q ζ i : Int)).2 % (q : Int) =
        (evalQuadRange f (2 * (i / (2 * m) * (2 * m))) (2 * m) (modRootQ q ζ i : Int)).2 %
          (q : Int) := by
    intro dst c hc hlin_pt
    have hlin := evalQuadRange_lin_comb q f (nttLayerQ q ζ f step (2 * m)) dst
      (2 * (i / (2 * m) * (2 * m))) (2 * m) m (modRootQ q ζ i : Int) c hlin_pt
    rw [hsplit]
    dsimp only
    constructor
    · rw [hlin.1, Int.add_emod, Int.mul_emod, ← hc, ← Int.mul_emod,
        Int.mul_comm ((modRootQ q ζ i : Int) ^ m), ← Int.add_emod]
    · rw [hlin.2, Int.add_emod, Int.mul_emod, ← hc, ← Int.mul_emod,
        Int.mul_comm ((modRootQ q ζ i : Int) ^ m), ← Int.add_emod]
  rcases (by omega : i / m % 2 = 0 ∨ i / m % 2 = 1) with h0 | h1
  · rw [show 2 * (i / m * m) = 2 * (i / (2 * m) * (2 * m)) by
      rw [show i / m = 2 * (i / (2 * m)) by omega]
      ac_rfl]
    simp only [h0, ↓reduceIte] at hpow_int
    refine hcombine _ (nttRootQ q ζ (step + i / (2 * m)) : Int)
      (by rw [hpow_int, Int.natCast_emod]) fun k hk => ?_
    unfold nttLayerQ
    rw [getD_ctLayerGen _ _ _ _ _ _ (by omega)]
    have hre : 2 * (i / (2 * m) * (2 * m)) + k = k + i / (2 * m) * (2 * (2 * m)) := by grind
    have hd : (2 * (i / (2 * m) * (2 * m)) + k) / (2 * (2 * m)) = i / (2 * m) := by
      rw [hre, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hm' : (2 * (i / (2 * m) * (2 * m)) + k) % (2 * (2 * m)) = k := by
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hd, hm', hk, ↓reduceIte, Int.natCast_emod, Int.emod_emod, Int.natCast_add,
      Int.natCast_mul, show 2 * (i / (2 * m) * (2 * m)) + k + 2 * m =
        2 * (i / (2 * m) * (2 * m)) + 2 * m + k by omega]
  · rw [show 2 * (i / m * m) = 2 * (i / (2 * m) * (2 * m)) + 2 * m by
      rw [show i / m = 2 * (i / (2 * m)) + 1 by omega]
      grind]
    simp only [h1, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte] at hpow_int
    have hpow_neg : ((modRootQ q ζ i : Int) ^ m) % (q : Int) =
        (-(nttRootQ q ζ (step + i / (2 * m)) : Int)) % (q : Int) := by
      have hsub := nat_sub_mod_int_eq q 0 (nttRootQ q ζ (step + i / (2 * m))) (by omega)
      simp only [Nat.zero_add, Int.natCast_zero, Int.zero_sub] at hsub
      rw [hpow_int, ← hsub, Int.natCast_emod, Int.emod_emod]
    refine hcombine _ (-(nttRootQ q ζ (step + i / (2 * m)) : Int)) hpow_neg fun k hk => ?_
    unfold nttLayerQ
    rw [getD_ctLayerGen _ _ _ _ _ _ (by omega)]
    have hre : 2 * (i / (2 * m) * (2 * m)) + 2 * m + k =
        (2 * m + k) + i / (2 * m) * (2 * (2 * m)) := by grind
    have hd : (2 * (i / (2 * m) * (2 * m)) + 2 * m + k) / (2 * (2 * m)) = i / (2 * m) := by
      rw [hre, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hm' : (2 * (i / (2 * m) * (2 * m)) + 2 * m + k) % (2 * (2 * m)) = 2 * m + k := by
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hd, hm', show ¬ (2 * m + k < 2 * m) by omega, ↓reduceIte,
      show 2 * (i / (2 * m) * (2 * m)) + 2 * m + k - 2 * m =
        2 * (i / (2 * m) * (2 * m)) + k by omega]
    rw [nat_sub_mod_int_eq q _ _ (by omega), Int.natCast_mul, Int.neg_mul, ← Int.sub_eq_add_neg]

private theorem ntt7Q_evalQuad (q ζ : Nat) (f : Poly) (i : Nat)
    (hq : 1 < q) (hneg : powMod ζ 128 q = q - 1) (hper : powMod ζ 256 q = 1) (hi : i < 128) :
    ((ntt7Q q ζ f).getD (2 * i) 0 : Int) % (q : Int) =
      (evalQuadRange f 0 128 (modRootQ q ζ i : Int)).1 % (q : Int) ∧
    ((ntt7Q q ζ f).getD (2 * i + 1) 0 : Int) % (q : Int) =
      (evalQuadRange f 0 128 (modRootQ q ζ i : Int)).2 % (q : Int) := by
  unfold ntt7Q
  simp only [List.foldl_cons, List.foldl_nil]
  let f0 := f.map (· % q)
  let f1 := nttLayerQ q ζ f0 1 128
  let f2 := nttLayerQ q ζ f1 2 64
  let f3 := nttLayerQ q ζ f2 4 32
  let f4 := nttLayerQ q ζ f3 8 16
  let f5 := nttLayerQ q ζ f4 16 8
  let f6 := nttLayerQ q ζ f5 32 4
  let f7 := nttLayerQ q ζ f6 64 2
  have h6 := evalQuadRange_nttLayerQ q ζ f6 6 i hq hneg hper (by decide) hi
  have h5 := evalQuadRange_nttLayerQ q ζ f5 5 i hq hneg hper (by decide) hi
  have h4 := evalQuadRange_nttLayerQ q ζ f4 4 i hq hneg hper (by decide) hi
  have h3 := evalQuadRange_nttLayerQ q ζ f3 3 i hq hneg hper (by decide) hi
  have h2 := evalQuadRange_nttLayerQ q ζ f2 2 i hq hneg hper (by decide) hi
  have h1 := evalQuadRange_nttLayerQ q ζ f1 1 i hq hneg hper (by decide) hi
  have h0 := evalQuadRange_nttLayerQ q ζ f0 0 i hq hneg hper (by decide) hi
  simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.div_one, Nat.mul_one,
    Nat.div_eq_of_lt hi, Nat.zero_mul, Nat.mul_zero] at h6 h5 h4 h3 h2 h1 h0
  have hm0 : ∀ m, (evalQuadRange f0 0 m (modRootQ q ζ i : Int)).1 % (q : Int) =
      (evalQuadRange f 0 m (modRootQ q ζ i : Int)).1 % (q : Int) ∧
      (evalQuadRange f0 0 m (modRootQ q ζ i : Int)).2 % (q : Int) =
      (evalQuadRange f 0 m (modRootQ q ζ i : Int)).2 % (q : Int) := by
    intro m
    induction m with
    | zero => simp [evalQuadRange]
    | succ m ih =>
      have hk : ∀ j, (f0.getD j 0 : Int) % (q : Int) = (f.getD j 0 : Int) % (q : Int) := fun j => by
        simp only [f0, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases f[j]? <;> simp [Int.natCast_emod]
      simp only [evalQuadRange, Nat.zero_add]
      constructor
      · rw [Int.add_emod, ih.1, Int.mul_emod, hk, ← Int.mul_emod, ← Int.add_emod]
      · rw [Int.add_emod, ih.2, Int.mul_emod, hk, ← Int.mul_emod, ← Int.add_emod]
  have hbase : (evalQuadRange f7 (2 * i) 1 (modRootQ q ζ i : Int)).1 = (f7.getD (2 * i) 0 : Int) ∧
      (evalQuadRange f7 (2 * i) 1 (modRootQ q ζ i : Int)).2 = (f7.getD (2 * i + 1) 0 : Int) := by
    simp [evalQuadRange]
  exact ⟨by change (f7.getD (2 * i) 0 : Int) % (q : Int) = _
            rw [← hbase.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1, (hm0 128).1],
         by change (f7.getD (2 * i + 1) 0 : Int) % (q : Int) = _
            rw [← hbase.2, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2, h0.2, (hm0 128).2]⟩

private noncomputable def quadX (γ : Int) (k : Nat) : Int × Int :=
  if k % 2 = 0 then (γ ^ (k / 2), 0) else (0, γ ^ (k / 2))

private theorem quadX_mul (γ : Int) (i j : Nat) :
    (quadX γ i).1 * (quadX γ j).1 + (quadX γ i).2 * (quadX γ j).2 * γ = (quadX γ (i + j)).1 ∧
    (quadX γ i).1 * (quadX γ j).2 + (quadX γ i).2 * (quadX γ j).1 = (quadX γ (i + j)).2 := by
  unfold quadX
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · simp [hi, hj, show (i + j) % 2 = 0 by omega, show (i + j) / 2 = i / 2 + j / 2 by omega,
      Int.pow_add]
  · simp [hi, hj, show ¬ ((i + j) % 2 = 0) by omega, show (i + j) / 2 = i / 2 + j / 2 by omega,
      Int.pow_add]
  · simp [hi, hj, show ¬ ((i + j) % 2 = 0) by omega, show (i + j) / 2 = i / 2 + j / 2 by omega,
      Int.pow_add]
  · simp [hi, hj, show (i + j) % 2 = 0 by omega, show (i + j) / 2 = i / 2 + j / 2 + 1 by omega,
      Int.pow_add, Int.pow_one]

private theorem evalQuadRange_eq_sumRange (f : Poly) (m : Nat) (γ : Int) :
    (evalQuadRange f 0 m γ).1 = sumRange (2 * m) (fun k => (f.getD k 0 : Int) * (quadX γ k).1) ∧
    (evalQuadRange f 0 m γ).2 = sumRange (2 * m) (fun k => (f.getD k 0 : Int) * (quadX γ k).2) := by
  induction m with
  | zero => simp [evalQuadRange, sumRange]
  | succ m ih =>
    simp only [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sumRange, evalQuadRange, Nat.zero_add,
      quadX, show (2 * m) % 2 = 0 by omega, show ¬ ((2 * m + 1) % 2 = 0) by omega,
      show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega,
      ↓reduceIte, Int.mul_zero, Int.add_zero, ih, and_self]

private theorem evalQuad_negacyclicMulQ (q : Nat) (a b : Poly) (γ : Int) (hq : 1 < q)
    (hγ : (γ ^ 128 + 1) % (q : Int) = 0) :
    let ea := evalQuadRange a 0 128 γ
    let eb := evalQuadRange b 0 128 γ
    let ec := evalQuadRange (negacyclicMulQ q a b) 0 128 γ
    ec.1 % (q : Int) = (ea.1 * eb.1 + ea.2 * eb.2 * γ) % (q : Int) ∧
    ec.2 % (q : Int) = (ea.1 * eb.2 + ea.2 * eb.1) % (q : Int) := by
  dsimp only
  have h128 : γ ^ 128 % (q : Int) = (-1 : Int) % (q : Int) := by
    have hdm := Int.mul_ediv_add_emod (γ ^ 128 + 1) (q : Int)
    rw [hγ, Int.add_zero] at hdm
    rw [show γ ^ 128 = (-1 : Int) + (q : Int) * ((γ ^ 128 + 1) / (q : Int)) by omega,
      Int.add_mul_emod_self_left]
  have hwrap : ∀ k, (quadX γ (mlkemN + k)).1 % (q : Int) = (-(quadX γ k).1) % (q : Int) ∧
      (quadX γ (mlkemN + k)).2 % (q : Int) = (-(quadX γ k).2) % (q : Int) := by
    intro k
    unfold quadX mlkemN
    rw [show (256 + k) % 2 = k % 2 by omega, show (256 + k) / 2 = 128 + k / 2 by omega, Int.pow_add]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte, Int.neg_zero, and_true]
      rw [Int.mul_emod, h128, ← Int.mul_emod, Int.neg_one_mul]
    · simp only [hk, ↓reduceIte, Int.neg_zero, true_and]
      rw [Int.mul_emod, h128, ← Int.mul_emod, Int.neg_one_mul]
  have hcomp : ∀ (sel : Int × Int → Int),
      (∀ k, sel (quadX γ (mlkemN + k)) % (q : Int) = (-sel (quadX γ k)) % (q : Int)) →
      sumRange mlkemN (fun k => ((negacyclicMulQ q a b).getD k 0 : Int) * sel (quadX γ k)) %
          (q : Int) =
        sumRange mlkemN (fun i => sumRange mlkemN (fun j =>
          (a.getD i 0 : Int) * (b.getD j 0 : Int) * sel (quadX γ (i + j)))) % (q : Int) := by
    intro sel hsel
    rw [sumRange_negacyclic_reindex mlkemN]
    refine sumRange_mod_congr _ _ _ _ fun k hk => ?_
    rw [Int.mul_emod, negacyclicMulQ_coeff_int q a b (by omega) k hk, ← Int.mul_emod, Int.sub_mul,
      ← sumRange_mul_right, ← sumRange_mul_right, Int.sub_eq_add_neg, Int.add_emod]
    have hpos : sumRange (k + 1) (fun i => (a.getD i 0 : Int) * (b.getD (k - i) 0 : Int) *
        sel (quadX γ k)) = sumRange (k + 1) (fun i => (a.getD i 0 : Int) *
          (b.getD (k - i) 0 : Int) * sel (quadX γ (i + (k - i)))) :=
      sumRange_congr fun i hi => by rw [Nat.add_sub_of_le (by omega)]
    have hneg_eq : (-sumRange (mlkemN - 1 - k) (fun j => (a.getD (k + 1 + j) 0 : Int) *
        (b.getD (mlkemN + k - (k + 1 + j)) 0 : Int) * sel (quadX γ k))) % (q : Int) =
        sumRange (mlkemN - 1 - k) (fun j => (a.getD (k + 1 + j) 0 : Int) *
          (b.getD (mlkemN + k - (k + 1 + j)) 0 : Int) *
          sel (quadX γ (k + 1 + j + (mlkemN + k - (k + 1 + j))))) % (q : Int) := by
      rw [← Int.neg_one_mul, ← sumRange_mul_left]
      refine sumRange_mod_congr _ _ _ _ fun j hj => ?_
      have hadd : k + 1 + j + (mlkemN + k - (k + 1 + j)) = mlkemN + k := by
        dsimp only [mlkemN] at hk hj ⊢
        omega
      rw [hadd, show -1 * ((a.getD (k + 1 + j) 0 : Int) *
          (b.getD (mlkemN + k - (k + 1 + j)) 0 : Int) * sel (quadX γ k)) =
          (a.getD (k + 1 + j) 0 : Int) * (b.getD (mlkemN + k - (k + 1 + j)) 0 : Int) *
          (-sel (quadX γ k)) by grind, Int.mul_emod, Int.mul_emod _ (sel _), hsel k]
    rw [hpos, hneg_eq, ← Int.add_emod]
  have hprod_sum : ∀ (u v : Nat → Int),
      sumRange mlkemN (fun i => sumRange mlkemN (fun j => u i * v j)) =
        sumRange mlkemN u * sumRange mlkemN v := fun u v => by
    simp only [sumRange_mul_left, sumRange_mul_right]
  rw [(evalQuadRange_eq_sumRange (negacyclicMulQ q a b) 128 γ).1,
    (evalQuadRange_eq_sumRange (negacyclicMulQ q a b) 128 γ).2,
    (evalQuadRange_eq_sumRange a 128 γ).1, (evalQuadRange_eq_sumRange a 128 γ).2,
    (evalQuadRange_eq_sumRange b 128 γ).1, (evalQuadRange_eq_sumRange b 128 γ).2,
    show 2 * 128 = mlkemN from rfl]
  constructor
  · rw [hcomp Prod.fst (fun k => (hwrap k).1)]
    apply congrArg (· % (q : Int))
    have hs1 : sumRange mlkemN (fun i => sumRange mlkemN (fun j =>
        (a.getD i 0 : Int) * (b.getD j 0 : Int) * (quadX γ (i + j)).1)) =
        sumRange mlkemN (fun i =>
          sumRange mlkemN (fun j =>
            ((a.getD i 0 : Int) * (quadX γ i).1) * ((b.getD j 0 : Int) * (quadX γ j).1)) +
          sumRange mlkemN (fun j =>
            ((a.getD i 0 : Int) * (quadX γ i).2) * ((b.getD j 0 : Int) * (quadX γ j).2 * γ))) :=
      sumRange_congr fun i _ => by
        rw [← sumRange_add]
        refine sumRange_congr fun j _ => ?_
        rw [← (quadX_mul γ i j).1]
        grind (ematch := 0)
    rw [hs1, sumRange_add, hprod_sum, hprod_sum, sumRange_mul_right, Int.mul_assoc]
  · rw [hcomp Prod.snd (fun k => (hwrap k).2)]
    apply congrArg (· % (q : Int))
    have hs2 : sumRange mlkemN (fun i => sumRange mlkemN (fun j =>
        (a.getD i 0 : Int) * (b.getD j 0 : Int) * (quadX γ (i + j)).2)) =
        sumRange mlkemN (fun i =>
          sumRange mlkemN (fun j =>
            ((a.getD i 0 : Int) * (quadX γ i).1) * ((b.getD j 0 : Int) * (quadX γ j).2)) +
          sumRange mlkemN (fun j =>
            ((a.getD i 0 : Int) * (quadX γ i).2) * ((b.getD j 0 : Int) * (quadX γ j).1))) :=
      sumRange_congr fun i _ => by
        rw [← sumRange_add]
        refine sumRange_congr fun j _ => ?_
        rw [← (quadX_mul γ i j).2]
        grind (ematch := 0)
    rw [hs2, sumRange_add, hprod_sum, hprod_sum]

private theorem flatten_pairs_length (n : Nat) (h : Nat → Nat × Nat) :
    (((List.range n).map fun i => [(h i).1, (h i).2]).flatten).length = 2 * n := by
  have hgo : ∀ xs : List Nat,
      ((xs.map fun i => [(h i).1, (h i).2]).flatten).length = 2 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih =>
      simp [ih]
      omega
  rw [hgo, List.length_range]

private theorem flatten_pairs_getD (n : Nat) (h : Nat → Nat × Nat) (k : Nat) (hk : k < 2 * n) :
    (((List.range n).map fun i => [(h i).1, (h i).2]).flatten).getD k 0 =
      if k % 2 = 0 then (h (k / 2)).1 else (h (k / 2)).2 := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    have hlen := flatten_pairs_length m h
    by_cases hlt : k < 2 * m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih k hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      rcases (by omega : k = 2 * m ∨ k = 2 * m + 1) with rfl | rfl
      · simp
      · simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

theorem multiplyNTTs7Q_length (q ζ : Nat) (f g : Poly) :
    (multiplyNTTs7Q q ζ f g).length = mlkemN := by
  simpa [multiplyNTTs7Q, mlkemN] using flatten_pairs_length 128 _

/-- Generic 7-layer incomplete NTT Convolution Homomorphism. -/
theorem ntt7Q_negacyclicMulQ (q ζ : Nat) (a b : Poly) (hq : 1 < q)
    (hneg : powMod ζ 128 q = q - 1) (hper : powMod ζ 256 q = 1) :
    ntt7Q q ζ (negacyclicMulQ q a b) = multiplyNTTs7Q q ζ (ntt7Q q ζ a) (ntt7Q q ζ b) := by
  apply List.ext_getElem
  · rw [ntt7Q_length, multiplyNTTs7Q_length]
  · intro k hk1 _
    rw [ntt7Q_length] at hk1
    rw [getElem_eq_getD_256 _ (ntt7Q_length _ _ _),
      getElem_eq_getD_256 _ (multiplyNTTs7Q_length _ _ _ _)]
    have hi : k / 2 < 128 := by
      dsimp only [mlkemN] at hk1
      omega
    change _ = (((List.range 128).map fun i => _).flatten).getD k 0
    rw [flatten_pairs_getD 128 _ k (by
      dsimp only [mlkemN] at hk1
      omega)]
    have hγ128 : ((modRootQ q ζ (k / 2) : Int) ^ 128 + 1) % (q : Int) = 0 := by
      have hp : powMod (modRootQ q ζ (k / 2)) 128 q = q - 1 := by
        unfold modRootQ
        rw [← powMod_mul ζ (2 * bitRev7 (k / 2) + 1) 128 q hq,
          powMod_mod_period ζ _ q 256 hq hper,
          show ((2 * bitRev7 (k / 2) + 1) * 128) % 256 = 128 by omega]
        exact hneg
      rw [powMod_eq_mod_exp _ _ _ hq] at hp
      have h1mod : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod, ← Int.natCast_pow, ← Int.natCast_emod, hp, Int.ofNat_sub (by omega),
        h1mod, show ((q : Int) - (1 : Nat) + 1) = (q : Int) by omega, Int.emod_self]
    have hec := evalQuad_negacyclicMulQ q a b (modRootQ q ζ (k / 2) : Int) hq hγ128
    have hnc := ntt7Q_evalQuad q ζ (negacyclicMulQ q a b) (k / 2) hq hneg hper hi
    have hna := ntt7Q_evalQuad q ζ a (k / 2) hq hneg hper hi
    have hnb := ntt7Q_evalQuad q ζ b (k / 2) hq hneg hper hi
    have hlhs_lt : (ntt7Q q ζ (negacyclicMulQ q a b)).getD k 0 < q := by
      unfold ntt7Q nttLayerQ
      simp only [List.foldl_cons, List.foldl_nil]
      rw [getD_ctLayerGen _ _ _ _ _ _ hk1]
      split <;> exact Nat.mod_lt _ (by omega)
    apply nat_eq_of_int_emod_eq q _ _ hlhs_lt
    · unfold baseCaseMulQ
      split <;> exact Nat.mod_lt _ (by omega)
    · unfold baseCaseMulQ
      have hmc : ∀ x y x' y' : Int, x % (q : Int) = x' % (q : Int) →
          y % (q : Int) = y' % (q : Int) → (x * y) % (q : Int) = (x' * y') % (q : Int) := by
        intro x y x' y' hx hy
        rw [Int.mul_emod, hx, hy, ← Int.mul_emod]
      have hac : ∀ x y x' y' : Int, x % (q : Int) = x' % (q : Int) →
          y % (q : Int) = y' % (q : Int) → (x + y) % (q : Int) = (x' + y') % (q : Int) := by
        intro x y x' y' hx hy
        rw [Int.add_emod, hx, hy, ← Int.add_emod]
      split
      · conv =>
          lhs
          rw [show k = 2 * (k / 2) by omega]
        rw [hnc.1, hec.1]
        simp only [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul]
        exact hac _ _ _ _ (hmc _ _ _ _ hna.1.symm hnb.1.symm)
          (hmc _ _ _ _ (hmc _ _ _ _ hna.2.symm hnb.2.symm) rfl)
      · conv =>
          lhs
          rw [show k = 2 * (k / 2) + 1 by omega]
        rw [hnc.2, hec.2]
        simp only [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul]
        exact hac _ _ _ _ (hmc _ _ _ _ hna.1.symm hnb.2.symm) (hmc _ _ _ _ hna.2.symm hnb.1.symm)

/-- Generic 7-layer Negacyclic Convolution Theorem. -/
theorem invNtt7Q_multiplyNTTs7Q_ntt7Q (q ζ inv128 : Nat) (a b : Poly)
    (hq : 1 < q) (hneg : powMod ζ 128 q = q - 1) (hper : powMod ζ 256 q = 1)
    (hinv : (128 * inv128) % q = 1) :
    invNtt7Q q ζ inv128 (multiplyNTTs7Q q ζ (ntt7Q q ζ a) (ntt7Q q ζ b)) =
      negacyclicMulQ q a b := by
  rw [← ntt7Q_negacyclicMulQ q ζ a b hq hneg hper]
  exact invNtt7Q_ntt7Q_roundtrip q ζ inv128 (negacyclicMulQ q a b) hq hper hinv
    (negacyclicMulQ_length q a b) (fun i hi => negacyclicMulQ_lt q a b (by omega) i hi)

/-! ## 5. Instantiations for ML-KEM (`3329`), FNT-257 (`257`), and NTT-769 (`769`) -/

theorem mlkem_ntt_negacyclicMul (a b : Poly) :
    ntt (negacyclicMul a b) = multiplyNTTs (ntt a) (ntt b) :=
  ntt7Q_negacyclicMulQ mlkemQ mlkemZeta a b (by decide) (by decide +kernel) (by decide +kernel)

theorem mlkem_invNtt_ntt (f : Poly) (hl : f.length = mlkemN)
    (hcan : ∀ i < mlkemN, f.getD i 0 < mlkemQ) : invNtt (ntt f) = f :=
  invNtt7Q_ntt7Q_roundtrip mlkemQ mlkemZeta mlkemInv128 f (by decide) (by decide +kernel)
    (by decide) hl hcan

theorem mlkem_ntt_invNtt (f : Poly) (hl : f.length = mlkemN)
    (hcan : ∀ i < mlkemN, f.getD i 0 < mlkemQ) : ntt (invNtt f) = f :=
  ntt7Q_invNtt7Q_roundtrip mlkemQ mlkemZeta mlkemInv128 f (by decide) (by decide +kernel)
    (by decide) hl hcan

theorem mlkem_invNtt_multiplyNTTs_ntt (a b : Poly) :
    invNtt (multiplyNTTs (ntt a) (ntt b)) = negacyclicMul a b :=
  invNtt7Q_multiplyNTTs7Q_ntt7Q mlkemQ mlkemZeta mlkemInv128 a b (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

theorem fnt257_invNtt_ntt (f : Poly) (hl : f.length = mlkemN)
    (hcan : ∀ i < mlkemN, f.getD i 0 < fnt257Q) :
    invNtt7Q fnt257Q fnt257Zeta fnt257Inv128 (ntt7Q fnt257Q fnt257Zeta f) = f :=
  invNtt7Q_ntt7Q_roundtrip fnt257Q fnt257Zeta fnt257Inv128 f (by decide) (by decide +kernel)
    (by decide) hl hcan

theorem fnt257_invNtt_multiplyNTTs_ntt (a b : Poly) :
    invNtt7Q fnt257Q fnt257Zeta fnt257Inv128
      (multiplyNTTs7Q fnt257Q fnt257Zeta (ntt7Q fnt257Q fnt257Zeta a)
        (ntt7Q fnt257Q fnt257Zeta b)) = negacyclicMulQ fnt257Q a b :=
  invNtt7Q_multiplyNTTs7Q_ntt7Q fnt257Q fnt257Zeta fnt257Inv128 a b (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

theorem ntt769_invNtt_ntt (f : Poly) (hl : f.length = mlkemN)
    (hcan : ∀ i < mlkemN, f.getD i 0 < ntt769Q) :
    invNtt7Q ntt769Q ntt769Zeta ntt769Inv128 (ntt7Q ntt769Q ntt769Zeta f) = f :=
  invNtt7Q_ntt7Q_roundtrip ntt769Q ntt769Zeta ntt769Inv128 f (by decide) (by decide +kernel)
    (by decide) hl hcan

theorem ntt769_invNtt_multiplyNTTs_ntt (a b : Poly) :
    invNtt7Q ntt769Q ntt769Zeta ntt769Inv128
      (multiplyNTTs7Q ntt769Q ntt769Zeta (ntt7Q ntt769Q ntt769Zeta a)
        (ntt7Q ntt769Q ntt769Zeta b)) = negacyclicMulQ ntt769Q a b :=
  invNtt7Q_multiplyNTTs7Q_ntt7Q ntt769Q ntt769Zeta ntt769Inv128 a b (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

