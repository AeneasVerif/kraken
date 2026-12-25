/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-!
# `fe_mul_win4` Carry-Bound & Mod-`p25519` Arithmetic Foundations
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 3. `fe_mul_win4` Carry-Bound & Mod-`p25519` Correctness -/

/-- Little-endian radix-`2^32` evaluation of a list of 32-bit limbs. -/
def evalLimbs32 : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 32 * evalLimbs32 xs

/-- Predicate asserting every limb is strictly `< 2^32`. -/
def Limbs32Bounded (xs : List Nat) : Prop :=
  ∀ x ∈ xs, x < 2 ^ 32

/-- Exact 32-bit `WMAC_PP` multiply-accumulate step (`x25519_3core_common.inc:346-355`):
returns `(lo, c_out)` computing `ai * bj + wdst + cin` via 32-bit `mul`, `mulhu`, `add`, `sltu`. -/
def wmacPP (ai bj wdst cin : Nat) : Nat × Nat :=
  let lo0 := (ai * bj) % 2 ^ 32
  let hi0 := (ai * bj) / 2 ^ 32
  let s1 := (lo0 + cin) % 2 ^ 32
  let c1 := if s1 < cin then 1 else 0
  let s2 := (wdst + s1) % 2 ^ 32
  let c2 := if s2 < s1 then 1 else 0
  (s2, hi0 + c1 + c2)

/-- Exactness and 32-bit carry bound of `WMAC_PP`:
for `ai, bj, wdst, cin < 2^32`, BOTH `lo < 2^32` AND `c_out < 2^32`, and
`lo + 2^32 * c_out = ai * bj + wdst + cin`! -/
theorem wmacPP_exact (ai bj wdst cin : Nat)
    (ha : ai < 2 ^ 32) (hb : bj < 2 ^ 32) (hw : wdst < 2 ^ 32) (hc : cin < 2 ^ 32) :
    let (lo, cout) := wmacPP ai bj wdst cin
    lo < 2 ^ 32 ∧ cout < 2 ^ 32 ∧ lo + 2 ^ 32 * cout = ai * bj + wdst + cin := by
  unfold wmacPP
  dsimp only
  have hprod : ai * bj ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  have hdiv := Nat.div_add_mod (ai * bj) (2 ^ 32)
  have hlo0 : (ai * bj) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let s1 := ((ai * bj) % 2 ^ 32 + cin) % 2 ^ 32
  have hsum1 : s1 + 2 ^ 32 * (if s1 < cin then 1 else 0) = (ai * bj) % 2 ^ 32 + cin := by
    by_cases h : (ai * bj) % 2 ^ 32 + cin < 2 ^ 32
    · have hs : s1 = (ai * bj) % 2 ^ 32 + cin := Nat.mod_eq_of_lt h
      rw [hs]; split <;> omega
    · have hs : s1 = (ai * bj) % 2 ^ 32 + cin - 2 ^ 32 := by dsimp only [s1]; omega
      rw [hs]; split <;> omega
  have hs1 : s1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hsum2 : (wdst + s1) % 2 ^ 32 +
      2 ^ 32 * (if (wdst + s1) % 2 ^ 32 < s1 then 1 else 0) = wdst + s1 := by
    by_cases h : wdst + s1 < 2 ^ 32
    · rw [Nat.mod_eq_of_lt h]; split <;> omega
    · have hmod : (wdst + s1) % 2 ^ 32 = wdst + s1 - 2 ^ 32 := by omega
      rw [hmod]; split <;> omega
  have heq : (wdst + s1) % 2 ^ 32 +
      2 ^ 32 * (ai * bj / 2 ^ 32 + (if s1 < cin then 1 else 0) +
        (if (wdst + s1) % 2 ^ 32 < s1 then 1 else 0)) =
      ai * bj + wdst + cin := by omega
  refine ⟨Nat.mod_lt _ (by decide), ?_, heq⟩
  have h1 : (if s1 < cin then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if (wdst + s1) % 2 ^ 32 < s1 then 1 else 0) ≤ 1 := by split <;> omega
  dsimp only [s1] at heq h1 h2
  omega

/-- Single `P1_STEP` / `P2_STEP` of the 4-limb rotating sliding window (`a0, a1, a2, a3` against
one limb `bj`, adding optional existing limb `prev` and rotating window `(w0, w1, w2, w3)`). -/
def win4Step (a0 a1 a2 a3 bj prev w0 w1 w2 w3 : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (out, c0) := wmacPP a0 bj prev w0
  let (w1', c1) := wmacPP a1 bj w1 c0
  let (w2', c2) := wmacPP a2 bj w2 c1
  let (w3', c3) := wmacPP a3 bj w3 c2
  (out, w1', w2', w3', c3)

theorem win4Step_exact (a0 a1 a2 a3 bj prev w0 w1 w2 w3 : Nat)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (hb : bj < 2 ^ 32) (hp : prev < 2 ^ 32)
    (hw0 : w0 < 2 ^ 32) (hw1 : w1 < 2 ^ 32) (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32) :
    let (out, u0, u1, u2, u3) := win4Step a0 a1 a2 a3 bj prev w0 w1 w2 w3
    out < 2 ^ 32 ∧ u0 < 2 ^ 32 ∧ u1 < 2 ^ 32 ∧ u2 < 2 ^ 32 ∧ u3 < 2 ^ 32 ∧
    out + 2 ^ 32 * evalLimbs32 [u0, u1, u2, u3] =
      evalLimbs32 [a0, a1, a2, a3] * bj + prev + evalLimbs32 [w0, w1, w2, w3] := by
  unfold win4Step
  have h0 := wmacPP_exact a0 bj prev w0 ha0 hb hp hw0
  generalize wmacPP a0 bj prev w0 = p0 at h0 ⊢
  rcases p0 with ⟨out, c0⟩; dsimp only at h0 ⊢
  rcases h0 with ⟨hout, hc0, heq0⟩
  have h1 := wmacPP_exact a1 bj w1 c0 ha1 hb hw1 hc0
  generalize wmacPP a1 bj w1 c0 = p1 at h1 ⊢
  rcases p1 with ⟨w1', c1⟩; dsimp only at h1 ⊢
  rcases h1 with ⟨hw1', hc1, heq1⟩
  have h2 := wmacPP_exact a2 bj w2 c1 ha2 hb hw2 hc1
  generalize wmacPP a2 bj w2 c1 = p2 at h2 ⊢
  rcases p2 with ⟨w2', c2⟩; dsimp only at h2 ⊢
  rcases h2 with ⟨hw2', hc2, heq2⟩
  have h3 := wmacPP_exact a3 bj w3 c2 ha3 hb hw3 hc2
  generalize wmacPP a3 bj w3 c2 = p3 at h3 ⊢
  rcases p3 with ⟨w3', c3⟩; dsimp only at h3 ⊢
  rcases h3 with ⟨hw3', hc3, heq3⟩
  refine ⟨hout, hw1', hw2', hw3', hc3, ?_⟩
  simp only [evalLimbs32]
  clear ha0 ha1 ha2 ha3 hb hp hw0 hw1 hw2 hw3 hout hc0 hw1' hc1 hw2' hc2 hw3' hc3
  grind

/-- Run one 4-limb-window pass of `a_chunk = [a0, a1, a2, a3]` across `bs` while accumulating
into `prevs` (length `bs.length`), returning the `bs.length + 4` output limbs. -/
def win4Pass (a0 a1 a2 a3 : Nat) : List Nat → List Nat → Nat → Nat → Nat → Nat → List Nat
  | [], _, w0, w1, w2, w3 => [w0, w1, w2, w3]
  | bj :: bs, prevs, w0, w1, w2, w3 =>
    let prev := prevs.headD 0
    let (out, u0, u1, u2, u3) := win4Step a0 a1 a2 a3 bj prev w0 w1 w2 w3
    out :: win4Pass a0 a1 a2 a3 bs prevs.tail u0 u1 u2 u3

theorem win4Pass_correct (a0 a1 a2 a3 : Nat) (bs prevs : List Nat) (w0 w1 w2 w3 : Nat)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (hbs : Limbs32Bounded bs) (hp : Limbs32Bounded prevs) (hlen : prevs.length = bs.length)
    (hw0 : w0 < 2 ^ 32) (hw1 : w1 < 2 ^ 32) (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32) :
    let res := win4Pass a0 a1 a2 a3 bs prevs w0 w1 w2 w3
    res.length = bs.length + 4 ∧ Limbs32Bounded res ∧
    evalLimbs32 res =
      evalLimbs32 [a0, a1, a2, a3] * evalLimbs32 bs + evalLimbs32 prevs +
        evalLimbs32 [w0, w1, w2, w3] := by
  induction bs generalizing prevs w0 w1 w2 w3 with
  | nil =>
    cases prevs with
    | nil =>
      simp only [win4Pass, List.length_cons, List.length_nil, evalLimbs32, Nat.mul_zero,
        Nat.add_zero, Nat.zero_add, Limbs32Bounded, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨trivial, ?_, trivial⟩
      rintro x (rfl | rfl | rfl | rfl) <;> assumption
    | cons _ _ => simp at hlen
  | cons bj bs ih =>
    cases prevs with
    | nil => simp at hlen
    | cons p ps =>
      have hbj : bj < 2 ^ 32 := hbs bj List.mem_cons_self
      have hbs' : Limbs32Bounded bs := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      have hp0 : p < 2 ^ 32 := hp p List.mem_cons_self
      have hps : Limbs32Bounded ps := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      have hlen' : ps.length = bs.length := by simpa using hlen
      simp only [win4Pass, List.headD_cons, List.tail_cons]
      have hst := win4Step_exact a0 a1 a2 a3 bj p w0 w1 w2 w3
        ha0 ha1 ha2 ha3 hbj hp0 hw0 hw1 hw2 hw3
      generalize win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3 = st at hst ⊢
      rcases st with ⟨out, u0, u1, u2, u3⟩
      rcases hst with ⟨hout, hu0, hu1, hu2, hu3, hstep_eq⟩
      have hrec := ih ps u0 u1 u2 u3 hbs' hps hlen' hu0 hu1 hu2 hu3
      rcases hrec with ⟨hrlen, hrbnd, hreq⟩
      refine ⟨by simp [hrlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hout
        · exact hrbnd x hx'
      · simp only [evalLimbs32] at hstep_eq hreq ⊢
        clear ha0 ha1 ha2 ha3 hbs hp hlen hw0 hw1 hw2 hw3 hbj hbs' hp0 hps hlen'
          hout hu0 hu1 hu2 hu3 hrlen hrbnd ih
        grind

theorem evalLimbs32_append (xs ys : List Nat) :
    evalLimbs32 (xs ++ ys) = evalLimbs32 xs + 2 ^ (32 * xs.length) * evalLimbs32 ys := by
  induction xs with
  | nil => simp [evalLimbs32]
  | cons x xs ih =>
    simp only [List.cons_append, evalLimbs32, List.length_cons, ih]
    have hpow : 2 ^ (32 * (xs.length + 1)) = 2 ^ 32 * 2 ^ (32 * xs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow]; grind

/-- Complete 2-pass 4-limb rotating sliding-window 8×8 multiplication (`fe_mul` Pass 1 + Pass 2
in `x25519_3core_common.inc`), producing 16 limbs. -/
def feMulWin4Prod (a b : List Nat) : List Nat :=
  let a0 := a.getD 0 0; let a1 := a.getD 1 0; let a2 := a.getD 2 0; let a3 := a.getD 3 0
  let a4 := a.getD 4 0; let a5 := a.getD 5 0; let a6 := a.getD 6 0; let a7 := a.getD 7 0
  let p1 := win4Pass a0 a1 a2 a3 b (List.replicate 8 0) 0 0 0 0
  let lo4 := p1.take 4
  let hi8 := p1.drop 4
  let p2 := win4Pass a4 a5 a6 a7 b hi8 0 0 0 0
  lo4 ++ p2

/-- Exact 16-limb 512-bit product correctness of 2-pass `feMulWin4Prod`. -/
theorem feMulWin4Prod_correct (a b : List Nat)
    (ha_len : a.length = 8) (hb_len : b.length = 8)
    (ha_bnd : Limbs32Bounded a) (hb_bnd : Limbs32Bounded b) :
    let t := feMulWin4Prod a b
    t.length = 16 ∧ Limbs32Bounded t ∧
    evalLimbs32 t = evalLimbs32 a * evalLimbs32 b := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ |
    ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at ha_len)
  have ha0 : a0 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha1 : a1 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha2 : a2 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha3 : a3 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha4 : a4 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha5 : a5 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha6 : a6 < 2 ^ 32 := ha_bnd _ (by simp)
  have ha7 : a7 < 2 ^ 32 := ha_bnd _ (by simp)
  have hrep_bnd : Limbs32Bounded (List.replicate 8 0) := by
    intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; decide
  have hrep_eval : evalLimbs32 (List.replicate 8 0) = 0 := by decide
  unfold feMulWin4Prod
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hp1 := win4Pass_correct a0 a1 a2 a3 b (List.replicate 8 0) 0 0 0 0
    ha0 ha1 ha2 ha3 hb_bnd hrep_bnd (by simp [hb_len])
    (by decide) (by decide) (by decide) (by decide)
  generalize win4Pass a0 a1 a2 a3 b (List.replicate 8 0) 0 0 0 0 = p1 at hp1 ⊢
  rcases hp1 with ⟨hp1_len, hp1_bnd, hp1_eval⟩
  have hp1_len12 : p1.length = 12 := by omega
  have htake_len : (p1.take 4).length = 4 := by simp [hp1_len12]
  have hdrop_len : (p1.drop 4).length = 8 := by simp [hp1_len12]
  have hdrop_bnd : Limbs32Bounded (p1.drop 4) := fun x hx =>
    hp1_bnd x (List.mem_of_mem_drop hx)
  have htake_bnd : Limbs32Bounded (p1.take 4) := fun x hx =>
    hp1_bnd x (List.mem_of_mem_take hx)
  have hp2 := win4Pass_correct a4 a5 a6 a7 b (p1.drop 4) 0 0 0 0
    ha4 ha5 ha6 ha7 hb_bnd hdrop_bnd (by omega)
    (by decide) (by decide) (by decide) (by decide)
  generalize win4Pass a4 a5 a6 a7 b (p1.drop 4) 0 0 0 0 = p2 at hp2 ⊢
  rcases hp2 with ⟨hp2_len, hp2_bnd, hp2_eval⟩
  have hp2_len12 : p2.length = 12 := by omega
  refine ⟨by simp only [List.length_append, htake_len, hp2_len12], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact htake_bnd x h1
    · exact hp2_bnd x h2
  · rw [evalLimbs32_append, htake_len, hp2_eval]
    have hp1_split :
        evalLimbs32 p1 = evalLimbs32 (p1.take 4) + 2 ^ 128 * evalLimbs32 (p1.drop 4) := by
      have hsp := evalLimbs32_append (p1.take 4) (p1.drop 4)
      rw [List.take_append_drop, htake_len] at hsp
      exact hsp
    have hzero4 : evalLimbs32 [0, 0, 0, 0] = 0 := by decide
    have ha_split : evalLimbs32 [a0, a1, a2, a3, a4, a5, a6, a7] =
        evalLimbs32 [a0, a1, a2, a3] + 2 ^ 128 * evalLimbs32 [a4, a5, a6, a7] := by
      simpa using evalLimbs32_append [a0, a1, a2, a3] [a4, a5, a6, a7]
    rw [hrep_eval, hzero4] at hp1_eval
    rw [hzero4] at hp2_eval
    rw [ha_split]
    grind

/-- Core `2^256 ≡ 38 (mod p25519)` folding identity. -/
theorem mod_p25519_fold256 (lo hi : Nat) :
    (lo + 2 ^ 256 * hi) % p25519 = (lo + 38 * hi) % p25519 := by
  have h256 : 2 ^ 256 = 2 * p25519 + 38 := by decide
  rw [h256]
  have hre : lo + (2 * p25519 + 38) * hi = (lo + 38 * hi) + p25519 * (2 * hi) := by grind
  rw [hre, Nat.add_mul_mod_self_left]

/-- Single limb step of `.Lreduce512` (`RED_A` / `RED_B` / `RED_STEP_REG`). -/
def red512Loop : List Nat → List Nat → Nat → List Nat × Nat
  | [], _, c => ([], c)
  | l :: ls, hs, c =>
    let h := hs.headD 0
    let sum := l + 38 * h + c
    let (rest, c_out) := red512Loop ls hs.tail (sum / 2 ^ 32)
    (sum % 2 ^ 32 :: rest, c_out)

theorem red512Loop_correct (ls hs : List Nat) (c : Nat)
    (hlen : hs.length = ls.length) (hl : Limbs32Bounded ls) (hh : Limbs32Bounded hs)
    (hc : c ≤ 1463) :
    let (outs, cout) := red512Loop ls hs c
    outs.length = ls.length ∧ Limbs32Bounded outs ∧
    (ls ≠ [] → cout ≤ 39) ∧
    (ls = [] → cout = c) ∧
    evalLimbs32 outs + 2 ^ (32 * ls.length) * cout =
      evalLimbs32 ls + 38 * evalLimbs32 hs + c := by
  induction ls generalizing hs c with
  | nil =>
    cases hs with
    | nil =>
      simp [red512Loop, evalLimbs32, Limbs32Bounded]
    | cons _ _ => simp at hlen
  | cons l ls ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have hl0 : l < 2 ^ 32 := hl l List.mem_cons_self
      have hh0 : h < 2 ^ 32 := hh h List.mem_cons_self
      have hls : Limbs32Bounded ls := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hhs : Limbs32Bounded hs := fun x hx => hh x (List.mem_cons_of_mem _ hx)
      have hlen' : hs.length = ls.length := by simpa using hlen
      let sum := l + 38 * h + c
      have hc1 : sum / 2 ^ 32 ≤ 39 := by omega
      have hrec := ih hs (sum / 2 ^ 32) hlen' hls hhs (by omega)
      simp only [red512Loop, List.headD_cons, List.tail_cons]
      generalize red512Loop ls hs (sum / 2 ^ 32) = rec at hrec ⊢
      rcases rec with ⟨rest, cout⟩
      rcases hrec with ⟨hrlen, hrbnd, hrc_ne, hrc_eq, hreq⟩
      have hcout_le : cout ≤ 39 := by
        cases ls with
        | nil => rw [hrc_eq rfl]; exact hc1
        | cons _ _ => exact hrc_ne (by simp)
      refine ⟨by simp [hrlen], ?_, fun _ => hcout_le, fun h => by simp at h, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.mod_lt _ (by decide)
        · exact hrbnd x hx'
      · simp only [evalLimbs32, List.length_cons]
        have hpow : 2 ^ (32 * (ls.length + 1)) = 2 ^ 32 * 2 ^ (32 * ls.length) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        have hdiv : sum % 2 ^ 32 + 2 ^ 32 * (sum / 2 ^ 32) = sum := by
          rw [Nat.add_comm]; exact Nat.div_add_mod sum (2 ^ 32)
        rw [hpow]
        clear hlen hl hh hc hl0 hh0 hls hhs hlen' hc1 hrlen hrbnd hrc_ne hrc_eq hcout_le ih
        grind

/-- Exact single-pass `.Lreduce512` (`x25519_3core_common.inc:603-633`):
pre-folds `(t[7], t[15])` at bit 31 (`top ≤ 77`, `19 * top ≤ 1463`), then runs one single-pass
loop on limbs `0..6`, and sets `out[7] = rem7 + c7`! -/
def reduce512 (t : List Nat) : List Nat :=
  let t7 := t.getD 7 0
  let t15 := t.getD 15 0
  let acc7 := t7 + 38 * t15
  let top := acc7 / 2 ^ 31
  let rem7 := acc7 % 2 ^ 31
  let (lo7, c7) := red512Loop (t.take 7) ((t.drop 8).take 7) (19 * top)
  lo7 ++ [rem7 + c7]

/-- Exact carry-bounds and mod-`p25519` correctness of single-pass `.Lreduce512`:
- `top ≤ 77`, `19 * top ≤ 1463`, `c7 ≤ 39`, `out[7] ≤ 2^31 + 38 < 2^32`
- `evalLimbs32 (reduce512 t) % p25519 = evalLimbs32 t % p25519`
- `evalLimbs32 (reduce512 t) < 2^255 + 39 * 2^224 < 2^256`. -/
theorem reduce512_correct (t : List Nat) (hlen : t.length = 16) (hbnd : Limbs32Bounded t) :
    let out := reduce512 t
    out.length = 8 ∧ Limbs32Bounded out ∧
    out.getD 7 0 ≤ 2 ^ 31 + 38 ∧
    evalLimbs32 out < 2 ^ 255 + 39 * 2 ^ 224 ∧
    evalLimbs32 out % p25519 = evalLimbs32 t % p25519 := by
  have ht7_lt : t.getD 7 0 < 2 ^ 32 := by
    have : t.getD 7 0 = t[7]'(by omega) := by simp [List.getD_eq_getElem?_getD, hlen]
    rw [this]; exact hbnd _ (List.getElem_mem _)
  have ht15_lt : t.getD 15 0 < 2 ^ 32 := by
    have : t.getD 15 0 = t[15]'(by omega) := by simp [List.getD_eq_getElem?_getD, hlen]
    rw [this]; exact hbnd _ (List.getElem_mem _)
  let t7 := t.getD 7 0
  let t15 := t.getD 15 0
  let acc7 := t7 + 38 * t15
  let top := acc7 / 2 ^ 31
  let rem7 := acc7 % 2 ^ 31
  have htop_le : top ≤ 77 := by omega
  have h19top : 19 * top ≤ 1463 := by omega
  have hrem7_lt : rem7 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have hlo7_len : (t.take 7).length = 7 := by simp [hlen]
  have hhi7_len : ((t.drop 8).take 7).length = 7 := by simp [hlen]
  have hlo7_bnd : Limbs32Bounded (t.take 7) := fun x hx => hbnd x (List.mem_of_mem_take hx)
  have hhi7_bnd : Limbs32Bounded ((t.drop 8).take 7) := fun x hx =>
    hbnd x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hloop := red512Loop_correct (t.take 7) ((t.drop 8).take 7) (19 * top)
    (by omega) hlo7_bnd hhi7_bnd h19top
  unfold reduce512
  dsimp only
  generalize red512Loop (t.take 7) ((t.drop 8).take 7) (19 * top) = loop at hloop ⊢
  rcases loop with ⟨lo7, c7⟩
  rcases hloop with ⟨hlo_len, hlo_bnd, hc7_ne, _, hlo_eval⟩
  have htake_ne : t.take 7 ≠ [] := by intro h; rw [h] at hlo7_len; simp at hlo7_len
  have hc7_le : c7 ≤ 39 := hc7_ne htake_ne
  have hout7_le : rem7 + c7 ≤ 2 ^ 31 + 38 := by omega
  have hlo_len7 : lo7.length = 7 := by omega
  have hget7 : (lo7 ++ [rem7 + c7]).getD 7 0 = rem7 + c7 := by
    have : (lo7 ++ [rem7 + c7])[7]'(by simp [hlo_len7]) = rem7 + c7 := by
      rw [List.getElem_append_right (by omega)]; simp [hlo_len7]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlo_len7]), Option.getD_some,
      this]
  have hlo_lt224 : evalLimbs32 lo7 < 2 ^ 224 := by
    suffices ∀ xs : List Nat, Limbs32Bounded xs → evalLimbs32 xs < 2 ^ (32 * xs.length) by
      simpa [hlo_len7] using this lo7 hlo_bnd
    intro xs hxs
    induction xs with
    | nil => simp [evalLimbs32]
    | cons x xs ih =>
      have hx : x < 2 ^ 32 := hxs x List.mem_cons_self
      have ih' := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      simp only [evalLimbs32, List.length_cons]
      have hp : 2 ^ (32 * (xs.length + 1)) = 2 ^ 32 * 2 ^ (32 * xs.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hp]
      have hpos : 1 ≤ 2 ^ (32 * xs.length) := Nat.one_le_pow _ _ (by decide)
      omega
  have heval_out : evalLimbs32 (lo7 ++ [rem7 + c7]) =
      evalLimbs32 lo7 + 2 ^ 224 * (rem7 + c7) := by
    rw [evalLimbs32_append, hlo_len7]; simp [evalLimbs32]
  have hbound_val : evalLimbs32 (lo7 ++ [rem7 + c7]) < 2 ^ 255 + 39 * 2 ^ 224 := by
    rw [heval_out]; omega
  have ht_split : evalLimbs32 t =
      (evalLimbs32 (t.take 7) + 2 ^ 224 * t7) +
      2 ^ 256 * (evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t15) := by
    have h1 : t = t.take 8 ++ t.drop 8 := (List.take_append_drop 8 t).symm
    have h8 : (t.take 8).length = 8 := by simp [hlen]
    have h8' : (t.drop 8).length = 8 := by simp [hlen]
    have hlo_sp : t.take 8 = t.take 7 ++ [t7] := by
      have hsub := List.take_append_drop 7 (t.take 8)
      rw [List.take_take, Nat.min_eq_left (by decide)] at hsub
      have hd7 : (t.take 8).drop 7 = [t7] := by
        have hdlen : ((t.take 8).drop 7).length = 1 := by simp [h8]
        cases hdl : (t.take 8).drop 7 with
        | nil => rw [hdl] at hdlen; simp at hdlen
        | cons x xs =>
          rw [hdl] at hdlen
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hdlen)
          subst hxs
          have hx : x = t[7]'(by omega) := by
            have := congrArg (fun l => l[0]?) hdl
            simp only [List.getElem?_drop, List.getElem?_take, Nat.add_zero,
              show 7 < 8 by decide, ↓reduceIte, List.getElem?_cons_zero] at this
            rw [List.getElem?_eq_getElem (by omega)] at this
            exact Option.some.inj this.symm
          have ht7eq : t7 = t[7]'(by omega) := by simp [t7, List.getD_eq_getElem?_getD, hlen]
          rw [hx, ht7eq]
      rw [hd7] at hsub; exact hsub.symm
    have hhi_sp : t.drop 8 = (t.drop 8).take 7 ++ [t15] := by
      have hsub := List.take_append_drop 7 (t.drop 8)
      have hd7 : (t.drop 8).drop 7 = [t15] := by
        have hdlen : ((t.drop 8).drop 7).length = 1 := by simp [hlen]
        cases hdl : (t.drop 8).drop 7 with
        | nil => rw [hdl] at hdlen; simp at hdlen
        | cons x xs =>
          rw [hdl] at hdlen
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hdlen)
          subst hxs
          have hx : x = t[15]'(by omega) := by
            have := congrArg (fun l => l[0]?) hdl
            simp only [List.getElem?_drop, Nat.add_zero] at this
            rw [List.getElem?_eq_getElem (by omega)] at this
            exact Option.some.inj this.symm
          have ht15eq : t15 = t[15]'(by omega) := by simp [t15, List.getD_eq_getElem?_getD, hlen]
          rw [hx, ht15eq]
      rw [hd7] at hsub; exact hsub.symm
    have hlo_eval8 : evalLimbs32 (t.take 8) = evalLimbs32 (t.take 7) + 2 ^ 224 * t7 := by
      calc evalLimbs32 (t.take 8) = evalLimbs32 (t.take 7 ++ [t7]) := congrArg evalLimbs32 hlo_sp
        _ = evalLimbs32 (t.take 7) + 2 ^ 224 * t7 := by
            rw [evalLimbs32_append, hlo7_len]; simp [evalLimbs32]
    have hhi_eval8 : evalLimbs32 (t.drop 8) =
        evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t15 := by
      calc evalLimbs32 (t.drop 8)
          = evalLimbs32 ((t.drop 8).take 7 ++ [t15]) := congrArg evalLimbs32 hhi_sp
        _ = evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t15 := by
            rw [evalLimbs32_append, hhi7_len]; simp [evalLimbs32]
    calc evalLimbs32 t = evalLimbs32 (t.take 8 ++ t.drop 8) := congrArg evalLimbs32 h1
      _ = evalLimbs32 (t.take 8) + 2 ^ 256 * evalLimbs32 (t.drop 8) := by
          rw [evalLimbs32_append, h8]
      _ = (evalLimbs32 (t.take 7) + 2 ^ 224 * t7) +
          2 ^ 256 * (evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t15) := by
          rw [hlo_eval8, hhi_eval8]
  have hmod_eq : evalLimbs32 (lo7 ++ [rem7 + c7]) % p25519 = evalLimbs32 t % p25519 := by
    rw [ht_split, mod_p25519_fold256]
    have hacc : rem7 + 2 ^ 31 * top = t7 + 38 * t15 := by
      rw [Nat.add_comm]; exact Nat.div_add_mod acc7 (2 ^ 31)
    have h255 : 2 ^ 224 * 2 ^ 31 = p25519 + 19 := by decide
    have hrel : evalLimbs32 (lo7 ++ [rem7 + c7]) + p25519 * top =
        (evalLimbs32 (t.take 7) + 2 ^ 224 * t7) +
        38 * (evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t15) := by
      rw [heval_out]
      rw [hlo7_len] at hlo_eval
      grind
    rw [← hrel, Nat.add_mul_mod_self_left]
  refine ⟨by simp [hlo_len7], ?_, by rw [hget7]; exact hout7_le, hbound_val, hmod_eq⟩
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hlo_bnd x h1
  · simp only [List.mem_singleton] at h2; rw [h2]; omega

/-- End-to-end `fe_mul_win4` (`feMulWin4Prod` + `reduce512`). -/
def feMulWin4 (a b : List Nat) : List Nat :=
  reduce512 (feMulWin4Prod a b)

/-- End-to-end `fe_mul_win4` correctness: 8-limb output with all limbs `< 2^32`,
limb 7 `≤ 2^31 + 38`, value `< 2^255 + 39 * 2^224 < 2^256`, and exact mod-`p25519` product! -/
theorem feMulWin4_correct (a b : List Nat)
    (ha_len : a.length = 8) (hb_len : b.length = 8)
    (ha_bnd : Limbs32Bounded a) (hb_bnd : Limbs32Bounded b) :
    let out := feMulWin4 a b
    out.length = 8 ∧ Limbs32Bounded out ∧
    out.getD 7 0 ≤ 2 ^ 31 + 38 ∧
    evalLimbs32 out < 2 ^ 255 + 39 * 2 ^ 224 ∧
    evalLimbs32 out % p25519 = (evalLimbs32 a * evalLimbs32 b) % p25519 := by
  have hp := feMulWin4Prod_correct a b ha_len hb_len ha_bnd hb_bnd
  rcases hp with ⟨hp_len, hp_bnd, hp_eval⟩
  have hr := reduce512_correct (feMulWin4Prod a b) hp_len hp_bnd
  rcases hr with ⟨hr_len, hr_bnd, hr_7, hr_lt, hr_mod⟩
  unfold feMulWin4
  rw [hp_eval] at hr_mod
  exact ⟨hr_len, hr_bnd, hr_7, hr_lt, hr_mod⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
