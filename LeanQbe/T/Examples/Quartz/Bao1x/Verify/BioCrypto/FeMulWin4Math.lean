/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-! # `fe_mul_win4` Carry-Bound & Mod-`p25519` Arithmetic Foundations -/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## `fe_mul_win4` Carry-Bound & Mod-`p25519` Correctness -/

/-- Little-endian radix-`2^32` evaluation of a list of 32-bit limbs. -/
def evalLimbs32 : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 32 * evalLimbs32 xs

/-- Predicate asserting every limb is strictly `< 2^32`. -/
def Limbs32Bounded (xs : List Nat) : Prop :=
  ∀ x ∈ xs, x < 2 ^ 32

private theorem bndCons {x xs} (hx : x < 2 ^ 32) (hxs : Limbs32Bounded xs) :
    Limbs32Bounded (x :: xs) :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ hx) (hxs _)

private theorem bndAppend {xs ys} (hx : Limbs32Bounded xs) (hy : Limbs32Bounded ys) :
    Limbs32Bounded (xs ++ ys) :=
  fun _ h => (List.mem_append.mp h).elim (hx _) (hy _)

/-- Exact 32-bit `WMAC_PP` multiply-accumulate step computing `ai * bj + wdst + cin`. -/
def wmacPP (ai bj wdst cin : Nat) : Nat × Nat :=
  let lo0 := (ai * bj) % 2 ^ 32
  let hi0 := (ai * bj) / 2 ^ 32
  let s1 := (lo0 + cin) % 2 ^ 32
  let c1 := if s1 < cin then 1 else 0
  let s2 := (wdst + s1) % 2 ^ 32
  let c2 := if s2 < s1 then 1 else 0
  (s2, hi0 + c1 + c2)

theorem wmacPP_exact (ai bj wdst cin : Nat)
    (ha : ai < 2 ^ 32) (hb : bj < 2 ^ 32) (hw : wdst < 2 ^ 32) (hc : cin < 2 ^ 32) :
    let (lo, cout) := wmacPP ai bj wdst cin
    lo < 2 ^ 32 ∧ cout < 2 ^ 32 ∧ lo + 2 ^ 32 * cout = ai * bj + wdst + cin := by
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  grind [wmacPP]

/-- Single `P1_STEP` / `P2_STEP` of the 4-limb rotating sliding window. -/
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
  dsimp only
  have h0 := wmacPP_exact a0 bj prev w0 ha0 hb hp hw0
  generalize wmacPP a0 bj prev w0 = p0 at h0 ⊢
  have h1 := wmacPP_exact a1 bj w1 p0.2 ha1 hb hw1 h0.2.1
  generalize wmacPP a1 bj w1 p0.2 = p1 at h1 ⊢
  have h2 := wmacPP_exact a2 bj w2 p1.2 ha2 hb hw2 h1.2.1
  generalize wmacPP a2 bj w2 p1.2 = p2 at h2 ⊢
  have h3 := wmacPP_exact a3 bj w3 p2.2 ha3 hb hw3 h2.2.1
  generalize wmacPP a3 bj w3 p2.2 = p3 at h3 ⊢
  refine ⟨h0.1, h1.1, h2.1, h3.1, h3.2.1, ?_⟩
  simp only [evalLimbs32]
  grind (ematch := 0)

/-- Run one 4-limb-window pass of `[a0, a1, a2, a3]` across `bs` accumulating into `prevs`. -/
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
      refine ⟨rfl, ?_, by simp [win4Pass, evalLimbs32]⟩
      exact bndCons hw0 (bndCons hw1 (bndCons hw2 (bndCons hw3 (by simp [Limbs32Bounded]))))
    | cons _ _ => simp at hlen
  | cons bj bs ih =>
    cases prevs with
    | nil => simp at hlen
    | cons p ps =>
      have hst := win4Step_exact a0 a1 a2 a3 bj p w0 w1 w2 w3 ha0 ha1 ha2 ha3
        (hbs _ (.head _)) (hp _ (.head _)) hw0 hw1 hw2 hw3
      simp only [win4Pass, List.headD_cons, List.tail_cons]
      rcases hs : win4Step a0 a1 a2 a3 bj p w0 w1 w2 w3 with ⟨out, u0, u1, u2, u3⟩
      rw [hs] at hst
      have hrec := ih ps u0 u1 u2 u3
        (fun _ h => hbs _ (.tail _ h)) (fun _ h => hp _ (.tail _ h)) (by simpa using hlen)
        hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1
      refine ⟨by simp [hrec.1], bndCons hst.1 hrec.2.1, ?_⟩
      simp only [evalLimbs32] at hst hrec ⊢
      grind (ematch := 0)

private theorem pow32_succ (n : Nat) : 2 ^ (32 * (n + 1)) = 2 ^ 32 * 2 ^ (32 * n) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

theorem evalLimbs32_append (xs ys : List Nat) :
    evalLimbs32 (xs ++ ys) = evalLimbs32 xs + 2 ^ (32 * xs.length) * evalLimbs32 ys := by
  induction xs with
  | nil => simp [evalLimbs32]
  | cons x xs ih =>
    simp only [List.cons_append, evalLimbs32, List.length_cons, ih, pow32_succ]
    grind (ematch := 0)

/-- Complete 2-pass 4-limb rotating sliding-window 8×8 multiplication producing 16 limbs. -/
def feMulWin4Prod (a b : List Nat) : List Nat :=
  let a0 := a.getD 0 0
  let a1 := a.getD 1 0
  let a2 := a.getD 2 0
  let a3 := a.getD 3 0
  let a4 := a.getD 4 0
  let a5 := a.getD 5 0
  let a6 := a.getD 6 0
  let a7 := a.getD 7 0
  let p1 := win4Pass a0 a1 a2 a3 b (List.replicate 8 0) 0 0 0 0
  let lo4 := p1.take 4
  let hi8 := p1.drop 4
  let p2 := win4Pass a4 a5 a6 a7 b hi8 0 0 0 0
  lo4 ++ p2

theorem feMulWin4Prod_correct (a b : List Nat)
    (ha_len : a.length = 8) (hb_len : b.length = 8)
    (ha_bnd : Limbs32Bounded a) (hb_bnd : Limbs32Bounded b) :
    let t := feMulWin4Prod a b
    t.length = 16 ∧ Limbs32Bounded t ∧
    evalLimbs32 t = evalLimbs32 a * evalLimbs32 b := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩
    ⟩⟩⟩⟩⟩⟩⟩ <;> try simp_all
  simp only [Limbs32Bounded, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at ha_bnd
  rcases ha_bnd with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  have hz0 : 0 < 2 ^ 32 := by omega
  have hrep : Limbs32Bounded (List.replicate 8 0) := fun _ h => by
    simp only [List.mem_replicate] at h
    omega
  have hp1 := win4Pass_correct a0 a1 a2 a3 b (List.replicate 8 0) 0 0 0 0
    ha0 ha1 ha2 ha3 hb_bnd hrep (by simp [hb_len]) hz0 hz0 hz0 hz0
  unfold feMulWin4Prod
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  generalize win4Pass a0 a1 a2 a3 b (List.replicate 8 0) 0 0 0 0 = p1 at hp1 ⊢
  have hp2 := win4Pass_correct a4 a5 a6 a7 b (p1.drop 4) 0 0 0 0
    ha4 ha5 ha6 ha7 hb_bnd (fun _ h => hp1.2.1 _ (List.mem_of_mem_drop h))
    (by simp [hp1.1, hb_len]) hz0 hz0 hz0 hz0
  generalize win4Pass a4 a5 a6 a7 b (p1.drop 4) 0 0 0 0 = p2 at hp2 ⊢
  refine ⟨by simp [hp1.1, hp2.1, hb_len],
    bndAppend (fun _ h => hp1.2.1 _ (List.mem_of_mem_take h)) hp2.2.1, ?_⟩
  have htl : (p1.take 4).length = 4 := by simp [hp1.1, hb_len]
  have hsp := evalLimbs32_append (p1.take 4) (p1.drop 4)
  rw [List.take_append_drop, htl] at hsp
  have hsp2 := evalLimbs32_append [a0, a1, a2, a3] [a4, a5, a6, a7]
  dsimp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp2
  have hre : evalLimbs32 (List.replicate 8 0) = 0 := rfl
  have hz : evalLimbs32 [0, 0, 0, 0] = 0 := rfl
  rw [evalLimbs32_append, htl]
  grind (ematch := 0)

/-- Core `2^256 ≡ 38 (mod p25519)` folding identity. -/
theorem mod_p25519_fold256 (lo hi : Nat) :
    (lo + 2 ^ 256 * hi) % p25519 = (lo + 38 * hi) % p25519 := by
  grind [p25519]

/-- Single limb step of `.Lreduce512`. -/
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
    | nil => simp [red512Loop, evalLimbs32, Limbs32Bounded]
    | cons _ _ => simp at hlen
  | cons l ls ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have := hl _ (.head _)
      have := hh _ (.head _)
      let sum := l + 38 * h + c
      have hrec := ih hs (sum / 2 ^ 32) (by simpa using hlen)
        (fun _ hx => hl _ (.tail _ hx)) (fun _ hx => hh _ (.tail _ hx)) (by omega)
      simp only [red512Loop, List.headD_cons, List.tail_cons]
      rcases hr : red512Loop ls hs (sum / 2 ^ 32) with ⟨rest, cout⟩
      rw [hr] at hrec
      refine ⟨by simp [hrec.1], bndCons (Nat.mod_lt _ (by omega)) hrec.2.1, ?_,
        fun h => by simp at h, ?_⟩
      · intro _
        cases ls with
        | nil =>
          rw [hrec.2.2.2.1 rfl]
          omega
        | cons _ _ => exact hrec.2.2.1 (by simp)
      · have := pow32_succ ls.length
        have := Nat.div_add_mod sum (2 ^ 32)
        simp only [evalLimbs32, List.length_cons]
        grind (ematch := 0)

private theorem evalLimbs32_lt : ∀ xs, Limbs32Bounded xs → evalLimbs32 xs < 2 ^ (32 * xs.length)
  | [], _ => by simp [evalLimbs32]
  | x :: xs, h => by
    have := h _ (.head _)
    have := evalLimbs32_lt xs fun _ hy => h _ (.tail _ hy)
    have := pow32_succ xs.length
    have := Nat.one_le_pow (32 * xs.length) 2 (by omega)
    simp only [evalLimbs32, List.length_cons]
    omega

private theorem evalLimbs32_split8 (xs : List Nat) (h : xs.length = 8) :
    evalLimbs32 xs = evalLimbs32 (xs.take 7) + 2 ^ 224 * xs.getD 7 0 := by
  have h1 : xs = xs.take 7 ++ [xs[7]'(by omega)] := by
    have htk := List.take_succ_eq_append_getElem (l := xs) (i := 7) (by omega)
    rwa [List.take_of_length_le (by omega : xs.length ≤ 8)] at htk
  conv =>
    lhs
    rw [h1]
  rw [evalLimbs32_append]
  simp [evalLimbs32, List.getD_eq_getElem?_getD, h]

/-- Exact single-pass `.Lreduce512` pre-folding `(t[7], t[15])` at bit 31. -/
def reduce512 (t : List Nat) : List Nat :=
  let t7 := t.getD 7 0
  let t15 := t.getD 15 0
  let acc7 := t7 + 38 * t15
  let top := acc7 / 2 ^ 31
  let rem7 := acc7 % 2 ^ 31
  let (lo7, c7) := red512Loop (t.take 7) ((t.drop 8).take 7) (19 * top)
  lo7 ++ [rem7 + c7]

theorem reduce512_correct (t : List Nat) (hlen : t.length = 16) (hbnd : Limbs32Bounded t) :
    let out := reduce512 t
    out.length = 8 ∧ Limbs32Bounded out ∧
    out.getD 7 0 ≤ 2 ^ 31 + 38 ∧
    evalLimbs32 out < 2 ^ 255 + 39 * 2 ^ 224 ∧
    evalLimbs32 out % p25519 = evalLimbs32 t % p25519 := by
  have hget (i : Nat) (hi : i < 16) : t.getD i 0 < 2 ^ 32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hbnd _ (List.getElem_mem _)
  have := hget 7 (by omega)
  have := hget 15 (by omega)
  let acc7 := t.getD 7 0 + 38 * t.getD 15 0
  have hloop := red512Loop_correct (t.take 7) ((t.drop 8).take 7) (19 * (acc7 / 2 ^ 31))
    (by simp [hlen]) (fun _ h => hbnd _ (List.mem_of_mem_take h))
    (fun _ h => hbnd _ (List.mem_of_mem_drop (List.mem_of_mem_take h))) (by omega)
  unfold reduce512
  dsimp only
  rcases hl : red512Loop (t.take 7) ((t.drop 8).take 7) (19 * (acc7 / 2 ^ 31)) with ⟨lo7, c7⟩
  rw [hl] at hloop
  dsimp only
  have hlo7 : lo7.length = 7 := by simpa [hlen] using hloop.1
  have hc7 : c7 ≤ 39 := hloop.2.2.1 (by simp [← List.length_pos_iff, hlen])
  have hlo_lt : evalLimbs32 lo7 < 2 ^ 224 := by simpa [hlo7] using evalLimbs32_lt lo7 hloop.2.1
  have hout : evalLimbs32 (lo7 ++ [acc7 % 2 ^ 31 + c7]) =
      evalLimbs32 lo7 + 2 ^ 224 * (acc7 % 2 ^ 31 + c7) := by
    rw [evalLimbs32_append, hlo7]
    simp [evalLimbs32]
  have hget7 : (lo7 ++ [acc7 % 2 ^ 31 + c7]).getD 7 0 = acc7 % 2 ^ 31 + c7 := by
    simp [List.getD_eq_getElem?_getD, hlo7]
  refine ⟨by simp [hlo7],
    bndAppend hloop.2.1 (bndCons (by omega) (by simp [Limbs32Bounded])), ?_, ?_, ?_⟩
  · rw [hget7]
    omega
  · rw [hout]
    omega
  · have ht_sp : evalLimbs32 t = evalLimbs32 (t.take 8) + 2 ^ 256 * evalLimbs32 (t.drop 8) := by
      simpa [List.take_append_drop, hlen] using evalLimbs32_append (t.take 8) (t.drop 8)
    have hlo8 : evalLimbs32 (t.take 8) = evalLimbs32 (t.take 7) + 2 ^ 224 * t.getD 7 0 := by
      simpa [List.take_take, List.getD_eq_getElem?_getD, hlen] using
        evalLimbs32_split8 (t.take 8) (by simp [hlen])
    have hhi8 : evalLimbs32 (t.drop 8) =
        evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t.getD 15 0 := by
      simpa [List.getD_eq_getElem?_getD, hlen] using
        evalLimbs32_split8 (t.drop 8) (by simp [hlen])
    have hrel : evalLimbs32 (lo7 ++ [acc7 % 2 ^ 31 + c7]) + p25519 * (acc7 / 2 ^ 31) =
        evalLimbs32 (t.take 7) + 2 ^ 224 * t.getD 7 0 +
          38 * (evalLimbs32 ((t.drop 8).take 7) + 2 ^ 224 * t.getD 15 0) := by
      have htl : (t.take 7).length = 7 := by simp [hlen]
      have := hloop.2.2.2.2
      rw [htl] at this
      have := Nat.div_add_mod acc7 (2 ^ 31)
      have : p25519 + 19 = 2 ^ 255 := by
        unfold p25519
        omega
      grind (ematch := 0)
    rw [ht_sp, mod_p25519_fold256, hlo8, hhi8, ← hrel, Nat.add_mul_mod_self_left]

/-- End-to-end `fe_mul_win4` (`feMulWin4Prod` + `reduce512`). -/
def feMulWin4 (a b : List Nat) : List Nat :=
  reduce512 (feMulWin4Prod a b)

theorem feMulWin4_correct (a b : List Nat)
    (ha_len : a.length = 8) (hb_len : b.length = 8)
    (ha_bnd : Limbs32Bounded a) (hb_bnd : Limbs32Bounded b) :
    let out := feMulWin4 a b
    out.length = 8 ∧ Limbs32Bounded out ∧
    out.getD 7 0 ≤ 2 ^ 31 + 38 ∧
    evalLimbs32 out < 2 ^ 255 + 39 * 2 ^ 224 ∧
    evalLimbs32 out % p25519 = (evalLimbs32 a * evalLimbs32 b) % p25519 := by
  have hp := feMulWin4Prod_correct a b ha_len hb_len ha_bnd hb_bnd
  have hr := reduce512_correct (feMulWin4Prod a b) hp.1 hp.2.1
  grind [feMulWin4]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
