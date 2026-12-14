module

public import LeanQbe.T.Examples.FiatCrypto.Sat.WeightStream
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
import LeanQbe.T.Logic.LimbGrindSyntax

/-!
# Pure Mathematical NIST P-256 ADX Montgomery Arithmetic (`FiatCrypto.P256.P256ADX`)

Faithful port of Andres Erbsen's `P256ADX.v` (`erbsen_543bbc4a.patch:13-355`) to Lean 4 over
`List Nat` limbs (`WS.bound64 := fun _ => 2^64`) with **all 11 runtime bound-check branches
and `Hcompiles` hypotheses discharged statically** (`<= std3`, `0` sorry, no Mathlib):
- `P256ADX.two_steps_correct`: modular congruence
  `(2^128 * eval (twoSteps xs)) % p256 = eval xs % p256`
  together with all three range-bound regimes of `P256ADX.v:116-122`.
- `P256ADX.eval_sqr4`: exact 4-limb squaring identity `eval (sqr4 xs) = eval xs * eval xs` and
  `Limbs64 8 (sqr4 xs)`.
- `P256ADX.eval_mul`: unconditional Montgomery multiplication correctness for any `Limbs64 4 x, y`
  with `eval y < p256` (no `Hcompiles` hypothesis!).
- `P256ADX.eval_sqr`: unconditional Montgomery squaring correctness for any `Limbs64 4 x` with
  `eval x < 2^256 - 2^223` (which covers all `eval x < p256`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256

namespace P256ADX

open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.LimbGrind

@[expose] public section

export P256AddSubMath (p256 p256R p256RInv p256MontMul p256MontSqr)

/-- Top 64-bit limb of `p256`: `p3 = 2^64 - 2^32 + 1 = 0xffffffff00000001`. -/
def p3 : Nat := 0xffffffff00000001

/-- 64-bit limb constants of `p256` in little-endian order. -/
def p256_0 : BitVec 64 := 0xffffffffffffffff#64
def p256_1 : BitVec 64 := 0x00000000ffffffff#64
def p256_2 : BitVec 64 := 0x0000000000000000#64
def p256_3 : BitVec 64 := 0xffffffff00000001#64

/-- Positional evaluation of 64-bit `Nat` limbs (`WS.eval WS.bound64`). -/
abbrev eval (xs : List Nat) : Nat := WS.eval WS.bound64 xs

/-- Exact `n`-limb 64-bit bound predicate (`xs.length = n ∧ ∀ w ∈ xs, w < 2^64`). -/
abbrev Limbs64 (n : Nat) (xs : List Nat) : Prop := WS.Limbs64 n xs

/-- Two steps of P-256 Montgomery reduction (`two_steps_of_p256_montgomery_reduction`,
`P256ADX.v:36-41`). -/
def twoSteps (xs : List Nat) : List Nat :=
  let x := xs.headD 0
  let y := xs.tail.headD 0
  let xt := (2 ^ 32 * x) % 2 ^ 64
  let h := (2 ^ 32 * x) / 2 ^ 64
  let xp := (y + xt) % 2 ^ 64
  let c := (y + xt) / 2 ^ 64
  WS.productScan_ WS.bound64 xs.tail.tail
    ([(2 ^ 32, xp), (p3, x), (p3, xp)] ++ List.replicate (xs.length - 5) (0, 0)) h c 0

/-- Pure branch-free P-256 Montgomery multiplication (`p256_mul'`, `P256ADX.v:43-51`). -/
def p256Mul (x y : List Nat) : List Nat :=
  let xlo := x.take 2
  let xhi := x.drop 2
  let a1 := WS.mul WS.bound64 xlo y
  let a2 := twoSteps a1
  let a3 := WS.addMul WS.bound64 a2 xhi y
  let a4 := twoSteps a3
  (WS.condSub WS.bound64 a4 (WS.encode WS.bound64 4 p256)).take 4

/-- Pure 4-limb squaring (`sqr4`, `P256ADX.v:54-60`). -/
def sqr4 (xs : List Nat) : List Nat :=
  let x0 := xs.getD 0 0
  let x1 := xs.getD 1 0
  let x2 := xs.getD 2 0
  let x3 := xs.getD 3 0
  let acc1 := WS.productScan_ WS.bound64 [] [(0, 0), (0, 0), (0, 0), (x1, x2)] 0 0 0
  let acc2 := WS.productScan_ WS.bound64 acc1
    [(0, 0), (x0, x1), (x0, x2), (x0, x3), (x1, x3), (x2, x3)] 0 0 0
  let acc3 := WS.add_ WS.bound64 0 acc2 acc2
  (WS.add WS.bound64 0 acc3 (WS.diagonal (2 ^ 64) [(x0, x0), (x1, x1), (x2, x2), (x3, x3)])).1

/-- Pure branch-free P-256 Montgomery squaring (`p256_sqr'`, `P256ADX.v:62-68`). -/
def p256Sqr (a : List Nat) : List Nat :=
  let a1 := sqr4 a
  let a2 := twoSteps a1
  let a3 := twoSteps a2
  (WS.condSub WS.bound64 a3 (WS.encode WS.bound64 4 p256)).take 4

end

/-! ## Algebraic & Range-Bound Proofs (`<= std3`) -/

@[local fc_limb] private theorem wsEval_bound64_eq_evalRadix (xs : List Nat) :
    WS.eval WS.bound64 xs = evalRadix (2 ^ 64) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ + 2 ^ 64 * ·) ih

@[local fc_limb] private theorem eval_eq_evalRadix (xs : List Nat) :
    eval xs = evalRadix (2 ^ 64) xs :=
  wsEval_bound64_eq_evalRadix xs

attribute [local fc_limb base] p256 p3 p256R p256RInv

public section

export P256AddSubMath (p256_pos p256_lt_pow256 p256R_mul_RInv_mod)
theorem p256_lt_sqr_bound : p256 < 2 ^ 256 - 2 ^ 223 := by decide

theorem encode_p256_eq :
    WS.encode WS.bound64 4 p256 =
      [p256_0.toNat, p256_1.toNat, p256_2.toNat, p256_3.toNat] := by
  decide

/-- Exact Montgomery inverse identity: if `2^256 * r ≡ prod (mod p256)` and `r < p256`,
then `r = (prod * p256RInv) % p256`. -/
theorem mont_eq_of_cong {r prod : Nat} (hlt : r < p256)
    (hcong : (p256R * r) % p256 = prod % p256) :
    r = (prod * p256RInv) % p256 :=
  mont_cancel_mod hcong p256R_mul_RInv_mod hlt

/-- Division-free `Nat` identity for `two_steps_of_p256_montgomery_reduction`. -/
theorem two_steps_p256_identity
    {xs_val rest x y xt h0 xp c0 z : Nat}
    (hxs : xs_val = x + 2 ^ 64 * y + 2 ^ 128 * rest)
    (hmul : h0 * 2 ^ 64 + xt = 2 ^ 32 * x)
    (hadd : c0 * 2 ^ 64 + xp = y + xt)
    (hz : z = rest + (h0 + c0) + 2 ^ 32 * xp +
      2 ^ 64 * (p3 * x) + 2 ^ 128 * (p3 * xp)) :
    2 ^ 128 * z = xs_val + (x + 2 ^ 64 * xp) * p256 := by
  have hp : p256 + 1 = 2 ^ 96 + 2 ^ 192 * p3 := by decide
  c0_limb

/-- Exact range bounds for all three P-256 Montgomery reduction regimes (`P256ADX.v:120-122`). -/
theorem two_steps_p256_bounds {xs_val x xp z : Nat}
    (hx : x < 2 ^ 64) (hxp : xp < 2 ^ 64)
    (hid : 2 ^ 128 * z = xs_val + (x + 2 ^ 64 * xp) * p256) :
    (xs_val ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) → z < p256 + p256) ∧
    (xs_val ≤ (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) → z < 2 ^ 256 + p256) ∧
    (xs_val ≤ (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) → z < 2 ^ 128 * p256) := by
  have hq : x + 2 ^ 64 * xp ≤ 2 ^ 128 - 1 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_pred_of_lt hx)
      (Nat.mul_le_mul_left _ (Nat.le_pred_of_lt hxp))) (by decide)
  have hmulq : (x + 2 ^ 64 * xp) * p256 ≤ (2 ^ 128 - 1) * p256 := Nat.mul_le_mul_right _ hq
  have hstep : ∀ {M R : Nat}, xs_val ≤ M → M + (2 ^ 128 - 1) * p256 < 2 ^ 128 * R → z < R :=
    fun hxs hlt => Nat.lt_of_mul_lt_mul_left
      (hid ▸ Nat.lt_of_le_of_lt (Nat.add_le_add hxs hmulq) hlt)
  exact ⟨fun h => hstep h (by decide), fun h => hstep h (by decide), fun h => hstep h (by decide)⟩

private theorem eval_replicate_zero_pairs :
    ∀ k, WS.eval WS.bound64 ((List.replicate k ((0 : Nat), (0 : Nat))).map fun p => p.1 * p.2) = 0
  | 0 => rfl
  | k + 1 => by
    simp [List.replicate_succ, WS.eval, WS.eval_replicate_zero]

private theorem eval_twoSteps_identity (xs : List Nat) :
    let x := xs.headD 0
    let y := xs.tail.headD 0
    let xt := (2 ^ 32 * x) % 2 ^ 64
    let xp := (y + xt) % 2 ^ 64
    2 ^ 128 * eval (twoSteps xs) = eval xs + (x + 2 ^ 64 * xp) * p256 := by
  dsimp only
  unfold eval twoSteps
  rw [WS.eval_product_scan_ WS.bound64_pos]
  let x := xs.headD 0
  let y := xs.tail.headD 0
  let xt := (2 ^ 32 * x) % 2 ^ 64
  let h0 := (2 ^ 32 * x) / 2 ^ 64
  let xp := (y + xt) % 2 ^ 64
  let c0 := (y + xt) / 2 ^ 64
  have hxs_split : WS.eval WS.bound64 xs =
      x + 2 ^ 64 * y + 2 ^ 128 * WS.eval WS.bound64 xs.tail.tail := by
    have h1 := (WS.eval_hd_tl WS.bound64 xs).symm
    have h2 := (WS.eval_hd_tl WS.bound64 xs.tail).symm
    change WS.eval WS.bound64 xs = x + 2 ^ 64 * WS.eval WS.bound64 xs.tail at h1
    change WS.eval WS.bound64 xs.tail = y + 2 ^ 64 * WS.eval WS.bound64 xs.tail.tail at h2
    rw [h1, h2]; c0_limb
  have hmul : h0 * 2 ^ 64 + xt = 2 ^ 32 * x := by
    have hdm := Nat.mod_add_div (2 ^ 32 * x) (2 ^ 64); c0_limb
  have hadd : c0 * 2 ^ 64 + xp = y + xt := by
    have hdm := Nat.mod_add_div (y + xt) (2 ^ 64); c0_limb
  have hpps : WS.eval WS.bound64
      (([(2 ^ 32, xp), (p3, x), (p3, xp)] ++
        List.replicate (xs.length - 5) ((0 : Nat), (0 : Nat))).map
          fun p : Nat × Nat => p.1 * p.2) =
      2 ^ 32 * xp + 2 ^ 64 * (p3 * x) + 2 ^ 128 * (p3 * xp) := by
    rw [List.map_append, WS.eval_app, WS.skipn_bound64, eval_replicate_zero_pairs,
      Nat.mul_zero, Nat.add_zero]
    simp only [List.map_cons, List.map_nil]
    c0_limb
  refine two_steps_p256_identity hxs_split hmul hadd ?_
  change WS.eval WS.bound64 xs.tail.tail + h0 + c0 + 0 +
      WS.eval WS.bound64
        (([(2 ^ 32, xp), (p3, x), (p3, xp)] ++
          List.replicate (xs.length - 5) ((0 : Nat), (0 : Nat))).map
            fun p : Nat × Nat => p.1 * p.2) = _
  rw [hpps, Nat.add_zero]; dsimp only [x, y, xt, xp]; simp only [Nat.add_assoc]

/-- Normative correctness & three-regime range theorem for `twoSteps` (`P256ADX.v:116-122`). -/
theorem two_steps_correct (xs : List Nat) :
    (2 ^ 128 * eval (twoSteps xs)) % p256 = eval xs % p256 ∧
    (xs.headD 0 < 2 ^ 64 → xs.tail.headD 0 < 2 ^ 64 →
      (eval xs ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) →
        eval (twoSteps xs) < p256 + p256) ∧
      (eval xs ≤ (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) →
        eval (twoSteps xs) < 2 ^ 256 + p256) ∧
      (eval xs ≤ (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) →
        eval (twoSteps xs) < 2 ^ 128 * p256)) := by
  have hid := eval_twoSteps_identity xs
  dsimp only at hid
  refine ⟨?_, fun hx _ => ?_⟩
  · rw [hid, Nat.add_mul_mod_self_right]
  · have hxp : (xs.tail.headD 0 + (2 ^ 32 * xs.headD 0) % 2 ^ 64) % 2 ^ 64 < 2 ^ 64 :=
      Nat.mod_lt _ (by decide)
    exact two_steps_p256_bounds hx hxp hid

/-! ## Limb-Length & 64-Bit Boundedness Invariants for `productScan_`, `addMul`, `twoSteps` -/

private theorem bounded_productScan_of_lt {acc : List Nat} {pps : List (Nat × Nat)}
    {h c o : Nat}
    (hlt : eval (WS.productScan_ WS.bound64 acc pps h c o) <
      WS.weight WS.bound64 (max acc.length pps.length + 1)) :
    WS.Bounded WS.bound64 (WS.productScan_ WS.bound64 acc pps h c o) := by
  have hev := WS.eval_product_scan_ WS.bound64_pos acc pps h c o
  change WS.eval WS.bound64 _ < _ at hlt
  rw [hev] at hlt
  unfold WS.productScan_
  rw [WS.product_scan_correct WS.bound64_pos acc pps h c o]
  dsimp only
  rw [WS.bounded_append, WS.length_encode, WS.skipn_bound64]
  refine ⟨WS.bounded_encode WS.bound64_pos pps.length _, ?_⟩
  split
  · rename_i hlt_len
    unfold WS.add_
    rw [WS.add_correct WS.bound64_pos]
    dsimp only
    rw [WS.bounded_append, WS.length_encode, WS.skipn_bound64]
    refine ⟨WS.bounded_encode WS.bound64_pos _ _, ?_, trivial⟩
    have hk : max (acc.drop pps.length).length
        ([(WS.eval WS.bound64 (acc.take pps.length) + h + c + o +
          WS.eval WS.bound64 (pps.map fun p => p.1 * p.2)) /
          WS.weight WS.bound64 pps.length]).length = acc.length - pps.length := by
      simp only [List.length_drop, List.length_singleton]
      generalize acc.length = na at hlt_len ⊢; generalize pps.length = np at hlt_len ⊢; omega
    rw [hk]
    have hacc : WS.eval WS.bound64 acc =
        WS.eval WS.bound64 (acc.take pps.length) +
          WS.weight WS.bound64 pps.length * WS.eval WS.bound64 (acc.drop pps.length) := by
      have h1 := WS.eval_app WS.bound64 (acc.take pps.length) (acc.drop pps.length)
      rw [List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hlt_len),
        WS.skipn_bound64] at h1
      exact h1
    let z0 := WS.eval WS.bound64 (acc.take pps.length) + h + c + o +
              WS.eval WS.bound64 (pps.map fun p => p.1 * p.2)
    let W := WS.weight WS.bound64 pps.length
    have hWpos : 0 < W := WS.weight_pos WS.bound64_pos pps.length
    have hz_eq : WS.eval WS.bound64 acc + h + c + o +
        WS.eval WS.bound64 (pps.map fun p => p.1 * p.2) =
        z0 + W * WS.eval WS.bound64 (acc.drop pps.length) := by
      rw [hacc]; dsimp only [z0, W]; omega
    have hs_eq : 0 + WS.eval WS.bound64 (acc.drop pps.length) +
        WS.eval WS.bound64 [z0 / W] =
        (WS.eval WS.bound64 acc + h + c + o +
          WS.eval WS.bound64 (pps.map fun p => p.1 * p.2)) / W := by
      rw [hz_eq, Nat.add_mul_div_left _ _ hWpos]
      simp only [WS.eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      omega
    change _ < 2 ^ 64
    rw [hs_eq, Nat.div_div_eq_div_mul]
    have hmulW : W * WS.weight WS.bound64 (acc.length - pps.length) =
        WS.weight WS.bound64 acc.length := by
      have hw := WS.weight_add WS.bound64 pps.length (acc.length - pps.length)
      rw [WS.skipn_bound64, show pps.length + (acc.length - pps.length) = acc.length by omega] at hw
      exact hw.symm
    rw [hmulW]
    have hmax : max acc.length pps.length = acc.length := Nat.max_eq_left (Nat.le_of_lt hlt_len)
    rw [hmax, WS.weight_add WS.bound64 acc.length 1, WS.skipn_bound64] at hlt
    have hw1 : WS.weight WS.bound64 1 = 2 ^ 64 := by simp [WS.weight, WS.bound64]
    rw [hw1] at hlt
    exact Nat.div_lt_of_lt_mul hlt
  · rename_i hge
    have hmax : max acc.length pps.length = pps.length := Nat.max_eq_right (by omega)
    have htake : acc.take pps.length = acc := List.take_of_length_le (by omega)
    rw [hmax, WS.weight_add WS.bound64 pps.length 1, WS.skipn_bound64] at hlt
    have hw1 : WS.weight WS.bound64 1 = 2 ^ 64 := by simp [WS.weight, WS.bound64]
    rw [hw1] at hlt
    refine ⟨?_, trivial⟩
    rw [htake]
    change _ < 2 ^ 64
    exact Nat.div_lt_of_lt_mul hlt

private theorem bounded_tail {xs : List Nat} (h : WS.Bounded WS.bound64 xs) :
    WS.Bounded WS.bound64 xs.tail := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

private theorem bounded_headD {xs : List Nat} (h : WS.Bounded WS.bound64 xs) :
    xs.headD 0 < 2 ^ 64 := by
  cases xs with
  | nil => decide
  | cons _ _ => exact h.1

private theorem bounded_addMulLimb_ {acc ys : List Nat} {x : Nat}
    (hacc : WS.Bounded WS.bound64 acc) (hx : x < 2 ^ 64) (hys : WS.Bounded WS.bound64 ys) :
    WS.Bounded WS.bound64 (WS.addMulLimb_ WS.bound64 acc x ys) := by
  unfold WS.addMulLimb_
  apply bounded_productScan_of_lt
  rw [List.length_map]
  let k := max acc.length ys.length
  have ha_lt : WS.eval WS.bound64 acc < 2 ^ (64 * k) := by
    have h1 := WS.bounded_eval_lt WS.bound64_pos hacc
    rw [WS.weight_bound64] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega))
  have hy_lt : WS.eval WS.bound64 ys < 2 ^ (64 * k) := by
    have h1 := WS.bounded_eval_lt WS.bound64_pos hys
    rw [WS.weight_bound64] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega))
  change WS.eval WS.bound64 (WS.addMulLimb_ WS.bound64 acc x ys) < WS.weight WS.bound64 (k + 1)
  rw [WS.eval_add_mul_limb_ WS.bound64_pos, WS.weight_bound64]
  have hmul : x * WS.eval WS.bound64 ys ≤ x * (2 ^ (64 * k) - 1) :=
    Nat.mul_le_mul_left x (Nat.le_pred_of_lt hy_lt)
  have hsum : WS.eval WS.bound64 acc + x * WS.eval WS.bound64 ys <
      (x + 1) * 2 ^ (64 * k) := by
    have hpos : 1 ≤ 2 ^ (64 * k) := Nat.one_le_pow _ _ (by decide)
    have hmul' : x * (2 ^ (64 * k) - 1) ≤ x * 2 ^ (64 * k) :=
      Nat.mul_le_mul_left x (Nat.sub_le _ _)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (x * 2 ^ (64 * k))]
    exact Nat.add_lt_add_of_lt_of_le ha_lt (Nat.le_trans hmul hmul')
  have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
    rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
  rw [hpow]
  exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_right _ hx)

private theorem bounded_addMul :
    ∀ {acc xs ys : List Nat},
      WS.Bounded WS.bound64 acc →
      WS.Bounded WS.bound64 xs →
      WS.Bounded WS.bound64 ys →
      WS.Bounded WS.bound64 (WS.addMul WS.bound64 acc xs ys)
  | _, [], _, hacc, _, _ => hacc
  | acc, x :: xs, ys, hacc, ⟨hx, hxs⟩, hys => by
    have h1 := bounded_addMulLimb_ hacc hx hys
    exact ⟨bounded_headD h1, bounded_addMul (bounded_tail h1) hxs hys⟩

private theorem length_twoSteps_pps {a b c : Nat × Nat} {k : Nat} :
    ([a, b, c] ++ List.replicate k (0, 0)).length = 3 + k := by
  rw [List.length_append, List.length_replicate]; rfl

private theorem length_twoSteps {xs : List Nat} (h : 5 ≤ xs.length) :
    (twoSteps xs).length = xs.length - 1 := by
  unfold twoSteps
  rw [WS.length_product_scan_, length_twoSteps_pps, List.length_tail, List.length_tail]
  generalize xs.length = n at h ⊢; omega

private theorem bounded_twoSteps {xs : List Nat} (hlen : 5 ≤ xs.length)
    (hlt : eval (twoSteps xs) < 2 ^ (64 * (xs.length - 1))) :
    WS.Bounded WS.bound64 (twoSteps xs) := by
  unfold twoSteps at hlt ⊢
  apply bounded_productScan_of_lt
  rw [length_twoSteps_pps, List.length_tail, List.length_tail,
    show max (xs.length - 1 - 1) (3 + (xs.length - 5)) + 1 = xs.length - 1 by
      generalize xs.length = n at hlen ⊢; omega,
    WS.weight_bound64]
  exact hlt

/-! ## Normative `eval_sqr4`, `eval_mul`, and `eval_sqr` Theorems (`<= std3`) -/

private theorem list4_nat_eq {xs : List Nat} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

/-- Exact 4-limb squaring identity (`P256ADX.v:175-196`). -/
theorem eval_sqr4 (xs : List Nat) (hx : Limbs64 4 xs) :
    eval (sqr4 xs) = eval xs * eval xs ∧ Limbs64 8 (sqr4 xs) := by
  unfold Limbs64 at hx ⊢
  rw [WS.limbs64_iff_bounded] at hx ⊢
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_nat_eq hx.1
  rcases hx.2 with ⟨hx0, hx1, hx2, hx3, _⟩
  obtain ⟨acc1, hacc1⟩ :
      ∃ v, WS.productScan_ WS.bound64 [] [(0, 0), (0, 0), (0, 0), (x1, x2)] 0 0 0 = v := ⟨_, rfl⟩
  obtain ⟨acc2, hacc2⟩ :
      ∃ v, WS.productScan_ WS.bound64 acc1
        [(0, 0), (x0, x1), (x0, x2), (x0, x3), (x1, x3), (x2, x3)] 0 0 0 = v := ⟨_, rfl⟩
  obtain ⟨acc3, hacc3⟩ : ∃ v, WS.add_ WS.bound64 0 acc2 acc2 = v := ⟨_, rfl⟩
  obtain ⟨diag, hdiag⟩ :
      ∃ v, WS.diagonal (2 ^ 64) [(x0, x0), (x1, x1), (x2, x2), (x3, x3)] = v := ⟨_, rfl⟩
  have hlen1 : acc1.length = 5 := by rw [← hacc1, WS.length_product_scan_]; rfl
  have hlen2 : acc2.length = 7 := by rw [← hacc2, WS.length_product_scan_, hlen1]; rfl
  have hlen3 : acc3.length = 8 := by rw [← hacc3, WS.length_add_, hlen2]; rfl
  have hlen_d : diag.length = 8 := by rw [← hdiag, WS.length_diagonal]; rfl
  have hmax8 : max acc3.length diag.length = 8 := by rw [hlen3, hlen_d]; rfl
  have hsq_eq : sqr4 [x0, x1, x2, x3] =
      WS.encode WS.bound64 8 (WS.eval WS.bound64 acc3 + WS.eval WS.bound64 diag) := by
    unfold sqr4
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hacc1, hacc2, hacc3, hdiag, WS.add_correct WS.bound64_pos acc3 diag 0]
    dsimp only
    rw [hmax8, Nat.zero_add]
  have hB_def : WS.bound64 = (fun _ => 2 ^ 64) := rfl
  have hev1 : WS.eval WS.bound64 acc1 = (2 ^ 64) ^ 3 * (x1 * x2) := by
    rw [← hacc1, WS.eval_product_scan_ WS.bound64_pos]
    simp only [List.map_cons, List.map_nil]; c0_limb
  have hev2 : WS.eval WS.bound64 acc2 =
      (2 ^ 64) ^ 3 * (x1 * x2) +
      2 ^ 64 * (x0 * x1 + 2 ^ 64 * (x0 * x2 + 2 ^ 64 * (x0 * x3 +
        2 ^ 64 * (x1 * x3 + 2 ^ 64 * (x2 * x3))))) := by
    rw [← hacc2, WS.eval_product_scan_ WS.bound64_pos, hev1]
    simp only [List.map_cons, List.map_nil]; c0_limb
  have hev3 : WS.eval WS.bound64 acc3 = 2 * WS.eval WS.bound64 acc2 := by
    rw [← hacc3, WS.eval_add_ WS.bound64_pos, Nat.zero_add, ← Nat.two_mul]
  have hev_d : WS.eval WS.bound64 diag =
      x0 * x0 + (2 ^ 64 * 2 ^ 64) * (x1 * x1 + (2 ^ 64 * 2 ^ 64) *
        (x2 * x2 + (2 ^ 64 * 2 ^ 64) * (x3 * x3))) := by
    rw [← hdiag, hB_def, WS.eval_diagonal (by decide : 0 < 2 ^ 64)]
    change x0 * x0 + (2 ^ 64 * 2 ^ 64) * (x1 * x1 + (2 ^ 64 * 2 ^ 64) *
      (x2 * x2 + (2 ^ 64 * 2 ^ 64) * (x3 * x3 + (2 ^ 64 * 2 ^ 64) * 0))) = _
    simp only [Nat.mul_zero, Nat.add_zero]
  have hpoly : WS.eval WS.bound64 acc3 + WS.eval WS.bound64 diag =
      eval [x0, x1, x2, x3] * eval [x0, x1, x2, x3] := by
    rw [hev3, hev2, hev_d]; c0_limb
  have hx_lt : eval [x0, x1, x2, x3] < 2 ^ 256 := by
    have h1 := WS.bounded_eval_lt WS.bound64_pos
      (xs := [x0, x1, x2, x3]) ⟨hx0, hx1, hx2, hx3, trivial⟩
    rwa [WS.weight_bound64] at h1
  have hprod_lt : eval [x0, x1, x2, x3] * eval [x0, x1, x2, x3] <
      WS.weight WS.bound64 8 := by
    rw [WS.weight_bound64, show (2 : Nat) ^ (64 * 8) = 2 ^ 256 * 2 ^ 256 by rw [← Nat.pow_add]]
    exact Nat.mul_lt_mul_of_lt_of_lt hx_lt hx_lt
  rw [hsq_eq, hpoly]
  exact ⟨by unfold eval; rw [WS.eval_encode WS.bound64_pos, Nat.mod_eq_of_lt hprod_lt],
    WS.length_encode _ _ _, WS.bounded_encode WS.bound64_pos 8 _⟩

private theorem condSub_take4_p256 {a : List Nat}
    (ha_bnd : WS.Bounded WS.bound64 a) (ha_lt : eval a < 2 ^ 256 + p256) :
    let res := (WS.condSub WS.bound64 a (WS.encode WS.bound64 4 p256)).take 4
    res.length = 4 ∧ WS.Bounded WS.bound64 res ∧
    eval res = (if eval a < p256 then eval a else eval a - p256) ∧
    eval res % p256 = eval a % p256 ∧
    (eval a < p256 + p256 → eval res < p256) := by
  dsimp only
  obtain ⟨pEnc, hpEnc⟩ : ∃ v, WS.encode WS.bound64 4 p256 = v := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ v, WS.condSub WS.bound64 a pEnc = v := ⟨_, rfl⟩
  rw [hpEnc, hcs]
  have hpEnc_bnd : WS.Bounded WS.bound64 pEnc := hpEnc ▸ WS.bounded_encode WS.bound64_pos 4 p256
  have hpEnc_len : pEnc.length = 4 := hpEnc ▸ WS.length_encode WS.bound64 4 p256
  have hpEnc_ev : WS.eval WS.bound64 pEnc = p256 := by
    rw [← hpEnc, WS.eval_encode WS.bound64_pos, WS.weight_bound64,
      Nat.mod_eq_of_lt p256_lt_pow256]
  have ⟨hcs_bnd, hcs_ev⟩ := WS.eval_condsub WS.bound64_pos ha_bnd hpEnc_bnd
  rw [hcs] at hcs_bnd hcs_ev; rw [hpEnc_ev] at hcs_ev
  change eval cs = if eval a < p256 then eval a else eval a - p256 at hcs_ev
  have hcs_len : 4 ≤ cs.length := by
    rw [← hcs, WS.length_condsub, hpEnc_len]; exact Nat.le_max_right _ _
  have hcs_lt256 : eval cs < 2 ^ 256 := by
    rw [hcs_ev]; split
    · exact Nat.lt_trans ‹_› p256_lt_pow256
    · exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ‹_›) (by rwa [Nat.add_comm])
  have htake_bnd := WS.bounded_take WS.bound64 4 cs hcs_bnd
  have htake_len : (cs.take 4).length = 4 := List.length_take_of_le hcs_len
  have htake_ev : eval (cs.take 4) = eval cs := by
    have hmod := WS.eval_firstn WS.bound64 4 cs
    have hlt1 : eval (cs.take 4) < WS.weight WS.bound64 4 := by
      simpa [htake_len] using WS.bounded_eval_lt WS.bound64_pos htake_bnd
    have hlt2 : eval cs < WS.weight WS.bound64 4 := by rwa [WS.weight_bound64]
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  refine ⟨htake_len, htake_bnd, htake_ev.trans hcs_ev, ?_, fun h2p => ?_⟩
  · rw [htake_ev, hcs_ev]; split
    · rfl
    · have heq := (Nat.sub_add_cancel (Nat.le_of_not_lt ‹_›)).symm
      conv => rhs; rw [heq]; rw [Nat.add_mod_right]
  · rw [htake_ev, hcs_ev]; split
    · assumption
    · exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ‹_›) h2p

private theorem mont_step_mod_congr {r a4 a3 rhs : Nat}
    (hcs : r % p256 = a4 % p256)
    (hts2 : (2 ^ 128 * a4) % p256 = a3 % p256)
    (hmid : (2 ^ 128 * a3) % p256 = rhs % p256) :
    (2 ^ 256 * r) % p256 = rhs % p256 := by
  have hR : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
  calc (2 ^ 256 * r) % p256
      = (2 ^ 256 * (r % p256)) % p256 := by rw [Nat.mul_mod_mod]
    _ = (2 ^ 256 * (a4 % p256)) % p256 := by rw [hcs]
    _ = (2 ^ 128 * ((2 ^ 128 * a4) % p256)) % p256 := by
          rw [Nat.mul_mod_mod, hR, Nat.mul_assoc, Nat.mul_mod_mod]
    _ = (2 ^ 128 * a3) % p256 := by rw [hts2, Nat.mul_mod_mod]
    _ = rhs % p256 := hmid

/-- Unconditional P-256 Montgomery multiplication correctness (`P256ADX.v:198-280`,
discharging all `11` runtime bound checks and `Hcompiles` statically in `<= std3`). -/
theorem eval_mul (x y : List Nat) (hx : Limbs64 4 x) (hy : Limbs64 4 y)
    (hyp : eval y < p256) :
    (2 ^ 256 * eval (p256Mul x y)) % p256 = (eval x * eval y) % p256 ∧
    Limbs64 4 (p256Mul x y) ∧
    (eval x < p256 → eval (p256Mul x y) < p256) := by
  unfold Limbs64 at hx hy ⊢
  rw [WS.limbs64_iff_bounded] at hx hy ⊢
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_nat_eq hx.1
  rcases hx.2 with ⟨hx0, hx1, hx2, hx3, _⟩
  obtain ⟨a1, ha1⟩ : ∃ v, WS.mul WS.bound64 [x0, x1] y = v := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ v, twoSteps a1 = v := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ v, WS.addMul WS.bound64 a2 [x2, x3] y = v := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ v, twoSteps a3 = v := ⟨_, rfl⟩
  have hmul_def : p256Mul [x0, x1, x2, x3] y =
      (WS.condSub WS.bound64 a4 (WS.encode WS.bound64 4 p256)).take 4 := by
    unfold p256Mul
    have ht : ([x0, x1, x2, x3] : List Nat).take 2 = [x0, x1] := rfl
    have hd : ([x0, x1, x2, x3] : List Nat).drop 2 = [x2, x3] := rfl
    dsimp only; rw [ht, hd, ha1, ha2, ha3, ha4]
  rw [hmul_def]
  have hB_def : WS.bound64 = (fun _ => 2 ^ 64) := rfl
  simp only [WS.tl_bound64] at hx1 hx2 hx3
  have hB0 : WS.bound64 0 = 2 ^ 64 := rfl
  rw [hB0] at hx0 hx1 hx2 hx3
  have hxlo_bnd : WS.Bounded WS.bound64 [x0, x1] := by
    rw [WS.bounded64_iff_forall]; simp [hx0, hx1]
  have hxhi_bnd : WS.Bounded WS.bound64 [x2, x3] := by
    rw [WS.bounded64_iff_forall]; simp [hx2, hx3]
  have ha1_len : a1.length = 6 := by rw [← ha1, WS.length_mul _ _ _ (by simp), hy.1]; rfl
  have ha1_bnd : WS.Bounded WS.bound64 a1 := ha1 ▸ bounded_addMul trivial hxlo_bnd hy.2
  have ha1_ev : eval a1 = eval [x0, x1] * eval y := by
    rw [← ha1]; change WS.eval WS.bound64 _ = _
    rw [hB_def, WS.eval_mul (by decide : 0 < 2 ^ 64)]; rfl
  have hxlo_lt : eval [x0, x1] < 2 ^ 128 := by
    have h1 := WS.bounded_eval_lt WS.bound64_pos hxlo_bnd; rwa [WS.weight_bound64] at h1
  have hxhi_lt : eval [x2, x3] < 2 ^ 128 := by
    have h1 := WS.bounded_eval_lt WS.bound64_pos hxhi_bnd; rwa [WS.weight_bound64] at h1
  have ha1_reg1 : eval a1 ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    rw [ha1_ev, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hyp) (by decide)) (Nat.le_pred_of_lt hxlo_lt)
  have hts1 := two_steps_correct a1; rw [ha2] at hts1
  have ha2_lt : eval a2 < p256 + p256 :=
    (hts1.2 (bounded_headD ha1_bnd) (bounded_headD (bounded_tail ha1_bnd))).1 ha1_reg1
  have ha2_len : a2.length = 5 := by rw [← ha2, length_twoSteps (by omega), ha1_len]
  have ha2_bnd : WS.Bounded WS.bound64 a2 := by
    rw [← ha2]; apply bounded_twoSteps (by omega); rw [ha2, ha1_len]
    exact Nat.lt_trans ha2_lt (by decide)
  have ha3_len : a3.length = 7 := by rw [← ha3, WS.length_add_mul, ha2_len, hy.1]; rfl
  have ha3_bnd : WS.Bounded WS.bound64 a3 := ha3 ▸ bounded_addMul ha2_bnd hxhi_bnd hy.2
  have ha3_ev : eval a3 = eval a2 + eval [x2, x3] * eval y := by
    rw [← ha3]; change WS.eval WS.bound64 _ = _
    rw [hB_def, WS.eval_add_mul (by decide : 0 < 2 ^ 64)]; rfl
  have ha3_reg2 : eval a3 ≤ (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) := by
    rw [ha3_ev]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt ha2_lt)
      (Nat.mul_le_mul (Nat.le_pred_of_lt hxhi_lt) (Nat.le_pred_of_lt hyp))) (by decide)
  have hts2 := two_steps_correct a3; rw [ha4] at hts2
  have ha4_lt : eval a4 < 2 ^ 256 + p256 :=
    (hts2.2 (bounded_headD ha3_bnd) (bounded_headD (bounded_tail ha3_bnd))).2.1 ha3_reg2
  have ha4_len : a4.length = 6 := by rw [← ha4, length_twoSteps (by omega), ha3_len]
  have ha4_bnd : WS.Bounded WS.bound64 a4 := by
    rw [← ha4]; apply bounded_twoSteps (by omega); rw [ha4, ha3_len]
    exact Nat.lt_trans ha4_lt (by decide)
  have ⟨htake_len, htake_bnd, _, hcs_mod, hcs_lt2p⟩ :=
    condSub_take4_p256 ha4_bnd ha4_lt
  have hx_split : eval [x0, x1, x2, x3] = eval [x0, x1] + 2 ^ 128 * eval [x2, x3] := by c0_limb
  have hmid : (2 ^ 128 * eval a3) % p256 = (eval [x0, x1, x2, x3] * eval y) % p256 := by
    rw [ha3_ev, Nat.mul_add, Nat.add_mod, hts1.1, ← Nat.add_mod, ha1_ev, hx_split,
      Nat.add_mul, Nat.mul_assoc]
  refine ⟨mont_step_mod_congr hcs_mod hts2.1 hmid, ⟨htake_len, htake_bnd⟩, fun hxp => ?_⟩
  have hxhi_le : eval [x2, x3] ≤ 2 ^ 128 - 2 ^ 96 + 2 ^ 64 := by
    have hdiv : p256 ≤ 2 ^ 128 * (2 ^ 128 - 2 ^ 96 + 2 ^ 64 + 1) := by decide
    have h1 : 2 ^ 128 * eval [x2, x3] < 2 ^ 128 * (2 ^ 128 - 2 ^ 96 + 2 ^ 64 + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by rw [hx_split]; exact Nat.le_add_left _ _) hxp) hdiv
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h1)
  have ha3_reg1 : eval a3 ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    rw [ha3_ev]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt ha2_lt)
      (Nat.mul_le_mul hxhi_le (Nat.le_pred_of_lt hyp))) (by decide)
  exact hcs_lt2p
    ((hts2.2 (bounded_headD ha3_bnd) (bounded_headD (bounded_tail ha3_bnd))).1 ha3_reg1)

/-- Exact Montgomery value corollary of `eval_mul` when both `eval x < p256` and `eval y < p256`. -/
theorem eval_mul_mont (x y : List Nat) (hx : Limbs64 4 x) (hy : Limbs64 4 y)
    (hxp : eval x < p256) (hyp : eval y < p256) :
    eval (p256Mul x y) = p256MontMul (eval x) (eval y) := by
  have ⟨hcong, _, hlt⟩ := eval_mul x y hx hy hyp
  exact mont_eq_of_cong (hlt hxp) hcong

/-- Unconditional P-256 Montgomery squaring correctness (`P256ADX.v:284-355`,
discharging all runtime bound checks and `Hcompiles` statically in `<= std3`). -/
theorem eval_sqr (x : List Nat) (hx : Limbs64 4 x) (hb : eval x < 2 ^ 256 - 2 ^ 223) :
    (2 ^ 256 * eval (p256Sqr x)) % p256 = (eval x * eval x) % p256 ∧
    Limbs64 4 (p256Sqr x) ∧
    eval (p256Sqr x) < p256 := by
  have ⟨hsq_ev, hsq_limbs⟩ := eval_sqr4 x hx
  unfold Limbs64 at hsq_limbs ⊢
  rw [WS.limbs64_iff_bounded] at hsq_limbs ⊢
  obtain ⟨a1, ha1⟩ : ∃ v, sqr4 x = v := ⟨_, rfl⟩
  rw [ha1] at hsq_ev hsq_limbs
  obtain ⟨a2, ha2⟩ : ∃ v, twoSteps a1 = v := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ v, twoSteps a2 = v := ⟨_, rfl⟩
  have hsqr_def : p256Sqr x =
      (WS.condSub WS.bound64 a3 (WS.encode WS.bound64 4 p256)).take 4 := by
    unfold p256Sqr; dsimp only; rw [ha1, ha2, ha3]
  rw [hsqr_def]
  have ha1_len : a1.length = 8 := hsq_limbs.1
  have ha1_bnd : WS.Bounded WS.bound64 a1 := hsq_limbs.2
  have ha1_reg3 : eval a1 ≤ (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) := by
    rw [hsq_ev]; exact Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hb)
  have hts1 := two_steps_correct a1; rw [ha2] at hts1
  have ha2_lt : eval a2 < 2 ^ 128 * p256 :=
    (hts1.2 (bounded_headD ha1_bnd) (bounded_headD (bounded_tail ha1_bnd))).2.2 ha1_reg3
  have ha2_len : a2.length = 7 := by rw [← ha2, length_twoSteps (by omega), ha1_len]
  have ha2_bnd : WS.Bounded WS.bound64 a2 := by
    rw [← ha2]; apply bounded_twoSteps (by omega); rw [ha2, ha1_len]
    exact Nat.lt_trans ha2_lt (by decide)
  have ha2_reg1 : eval a2 ≤ (p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) :=
    Nat.le_trans (Nat.le_of_lt ha2_lt) (by decide)
  have hts2 := two_steps_correct a2; rw [ha3] at hts2
  have ha3_lt : eval a3 < p256 + p256 :=
    (hts2.2 (bounded_headD ha2_bnd) (bounded_headD (bounded_tail ha2_bnd))).1 ha2_reg1
  have ha3_len : a3.length = 6 := by rw [← ha3, length_twoSteps (by omega), ha2_len]
  have ha3_bnd : WS.Bounded WS.bound64 a3 := by
    rw [← ha3]; apply bounded_twoSteps (by omega); rw [ha3, ha2_len]
    exact Nat.lt_trans ha3_lt (by decide)
  have ⟨htake_len, htake_bnd, _, hcs_mod, hcs_lt2p⟩ :=
    condSub_take4_p256 ha3_bnd
      (Nat.lt_trans ha3_lt (Nat.add_lt_add_right p256_lt_pow256 _))
  exact ⟨mont_step_mod_congr hcs_mod hts2.1 (hts1.1.trans (by rw [hsq_ev])),
    ⟨htake_len, htake_bnd⟩, hcs_lt2p ha3_lt⟩

/-- Exact Montgomery value corollary of `eval_sqr`. -/
theorem eval_sqr_mont (x : List Nat) (hx : Limbs64 4 x) (hb : eval x < 2 ^ 256 - 2 ^ 223) :
    eval (p256Sqr x) = p256MontSqr (eval x) := by
  have ⟨hcong, _, hlt⟩ := eval_sqr x hx hb
  exact mont_eq_of_cong hlt hcong

end

end P256ADX

end LeanQbe.T.Examples.FiatCrypto.P256
