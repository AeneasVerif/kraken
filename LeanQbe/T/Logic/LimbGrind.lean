/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith

/-!
# `LimbGrind`: Multi-Radix, Symbolic-Carry, & Bit-Length Core (`Logic.LimbGrind`)

Pure leaf proof-automation library (zero tactic/meta imports, `<= std3`), auto-wired into
`LeanQbe.T.Logic.C0Grind` with global `[grind hom]` / `[grind hom_pred]` / `[grind =]`
registration:
1. Operand, `UInt*`, `BitVec` bitwise-zero, and `List.take`/`List.drop` over `List.set` bridges.
2. Generic multi-radix core (`radixPow`, `evalRadix`, `RadixBound`) + `limbsVal` compatibility.
3. Generic carry/borrow/widening-mul (`umulw`/`addc`/`subb`), conditional-subtraction
   (`condSub_ext_gen_spec`), modular subtraction (`modSub_select_spec`), and Montgomery
   cancellation (`mont_cancel_mod`, `mont_step_bound`) theorems.
4. Generic `limbBitLen`, `radixLen`, `trimLen`, and `BitVec` shift/mask/CLZ bridges.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.LimbGrind

open LeanQbe.T

/-! ## 1. Operand, BitVec, & `List.take`/`List.drop` Over `List.set` Bridges -/

theorem arg_val_var {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl

theorem arg_val_imm {t : Ty} (c : Val t) : (Arg.imm c).val = c := rfl

theorem uint8_ofBitVec_toNat (x : BitVec 8) : (UInt8.ofBitVec x).toNat = x.toNat := rfl

theorem uint64_ofBitVec_toNat (x : BitVec 64) : (UInt64.ofBitVec x).toNat = x.toNat := rfl

theorem bv_or_eq_zero {w : Nat} (a b : BitVec w) :
    (a ||| b) = 0#w ↔ a = 0#w ∧ b = 0#w := by
  constructor
  · intro h
    have hto := congrArg BitVec.toNat h
    rw [BitVec.toNat_or, BitVec.toNat_zero, Nat.or_eq_zero_iff] at hto
    exact ⟨BitVec.eq_of_toNat_eq hto.1, BitVec.eq_of_toNat_eq hto.2⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem bv_ofNat_eq_zero_of_lt {w a : Nat} (ha : a < 2 ^ w) (h : BitVec.ofNat w a = 0#w) :
    a = 0 := by
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.toNat_zero] at hto
  exact hto

theorem list_take_set_of_le {α : Type _} (xs : List α) (k n : Nat) (v : α) (h : n ≤ k) :
    (xs.set k v).take n = xs.take n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h))]
  · simp [List.getElem?_take, hi]

theorem list_drop_set_of_lt {α : Type _} (xs : List α) (k n : Nat) (v : α) (h : k < n) :
    (xs.set k v).drop n = xs.drop n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop,
    List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right n i)))]

/-! ## 2. Generic Multi-Radix Core (`radixPow`, `evalRadix`, `RadixBound`) -/

/-- Recursive radix power `B ^ n` (avoids kernel reduction of large powers like `2 ^ 384`). -/
def radixPow (B : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => B * radixPow B n

/-- Little-endian positional evaluation of `Nat` limbs in arbitrary radix `B`. -/
def evalRadix (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * evalRadix B xs

/-- Exact length `n` and per-limb strict upper bound `< B`. -/
def RadixBound (n B : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ ∀ x ∈ xs, x < B

theorem radixPow_zero (B : Nat) : radixPow B 0 = 1 := rfl
theorem radixPow_succ (B n : Nat) : radixPow B (n + 1) = B * radixPow B n := rfl

theorem radixPow_eq_pow (B : Nat) : ∀ n, radixPow B n = B ^ n
  | 0 => rfl
  | n + 1 => by rw [radixPow_succ, radixPow_eq_pow B n, Nat.pow_succ, Nat.mul_comm]

theorem radixPow_add (B m n : Nat) : radixPow B (m + n) = radixPow B m * radixPow B n := by
  rw [radixPow_eq_pow, radixPow_eq_pow, radixPow_eq_pow, Nat.pow_add]

theorem radixPow_two_pow (w n : Nat) : radixPow (2 ^ w) n = 2 ^ (w * n) := by
  rw [radixPow_eq_pow, ← Nat.pow_mul]

theorem radixPow_pos {B : Nat} (hB : 0 < B) (n : Nat) : 0 < radixPow B n := by
  rw [radixPow_eq_pow]; exact Nat.pow_pos hB

theorem two_pow_mul_add (w a b : Nat) : 2 ^ (w * (a + b)) = 2 ^ (w * a) * 2 ^ (w * b) := by
  rw [Nat.mul_add, Nat.pow_add]

theorem two_pow_mul_succ (w a : Nat) : 2 ^ (w * (a + 1)) = 2 ^ (w * a) * 2 ^ w := by
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]

theorem two_pow_mul_const (w k e : Nat) (h : e = w * k) :
    2 ^ e = radixPow (2 ^ w) k := by
  subst h; exact (radixPow_two_pow w k).symm

theorem two_pow_mul_eval (a b c : Nat) (h : a * b = c) : 2 ^ (a * b) = 2 ^ c :=
  congrArg (2 ^ ·) h

theorem nat_mul_le_pred_sq {x y B : Nat} (hx : x < B) (hy : y < B) :
    x * y ≤ (B - 1) * (B - 1) :=
  Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)

theorem nat_mul_le_pred {x y B1 B2 : Nat} (hx : x < B1) (hy : y < B2) :
    x * y ≤ (B1 - 1) * (B2 - 1) :=
  Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)

theorem nat_mul_le_lit {x y B1 B2 M : Nat} (hx : x < B1) (hy : y < B2)
    (hM : (B1 - 1) * (B2 - 1) = M) : x * y ≤ M :=
  hM ▸ nat_mul_le_pred hx hy

theorem evalRadix_nil (B : Nat) : evalRadix B [] = 0 := rfl

theorem evalRadix_cons (B x : Nat) (xs : List Nat) :
    evalRadix B (x :: xs) = x + B * evalRadix B xs := rfl

theorem evalRadix_singleton (B x : Nat) : evalRadix B [x] = x := by
  simp [evalRadix]

theorem evalRadix_append (B : Nat) (xs ys : List Nat) :
    evalRadix B (xs ++ ys) = evalRadix B xs + radixPow B xs.length * evalRadix B ys := by
  induction xs with
  | nil => simp [evalRadix, radixPow]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, evalRadix_cons, radixPow_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl

theorem evalRadix_snoc (B : Nat) (xs : List Nat) (x : Nat) :
    evalRadix B (xs ++ [x]) = evalRadix B xs + radixPow B xs.length * x := by
  rw [evalRadix_append, evalRadix_singleton]

theorem evalRadix_replicate_zero (B : Nat) : ∀ k, evalRadix B (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, evalRadix_cons, evalRadix_replicate_zero B k]

theorem evalRadix_take_zero (B : Nat) (xs : List Nat) : evalRadix B (xs.take 0) = 0 := rfl

theorem evalRadix_take_succ (B : Nat) {xs : List Nat} {k : Nat} (hk : k < xs.length) :
    evalRadix B (xs.take (k + 1)) = evalRadix B (xs.take k) + radixPow B k * xs[k] := by
  rw [List.take_succ_eq_append_getElem hk, evalRadix_snoc, List.length_take_of_le (Nat.le_of_lt hk)]

theorem evalRadix_take_one (B : Nat) {xs : List Nat} (h : 0 < xs.length) :
    evalRadix B (xs.take 1) = xs[0]'h := by
  have h1 := evalRadix_take_succ B (xs := xs) (k := 0) h
  simpa [evalRadix_take_zero, evalRadix_nil, radixPow_zero] using h1

theorem evalRadix_take_succ_set (B : Nat) {xs : List Nat} {k v : Nat} (hk : k < xs.length) :
    evalRadix B ((xs.set k v).take (k + 1)) = evalRadix B (xs.take k) + radixPow B k * v := by
  have hk' : k < (xs.set k v).length := by simp [hk]
  rw [evalRadix_take_succ B hk', list_take_set_of_le _ _ _ _ (Nat.le_refl k),
    List.getElem_set_self hk']

theorem evalRadix_drop_cons (B : Nat) {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    evalRadix B (xs.drop i) = xs[i] + B * evalRadix B (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, evalRadix_cons]

theorem evalRadix_split_at (B : Nat) (xs : List Nat) {k : Nat} (hk : k ≤ xs.length) :
    evalRadix B xs = evalRadix B (xs.take k) + radixPow B k * evalRadix B (xs.drop k) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [evalRadix_append, List.length_take_of_le hk]

theorem evalRadix_mod_base {B x : Nat} (xs : List Nat) (hx : x < B) :
    evalRadix B (x :: xs) % B = x := by
  rw [evalRadix_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem evalRadix_eq_zero_iff {B : Nat} (hB : 0 < B) :
    ∀ {xs : List Nat}, evalRadix B xs = 0 ↔ ∀ x ∈ xs, x = 0
  | [] => by simp [evalRadix]
  | x :: xs => by
    rw [evalRadix_cons]
    constructor
    · intro h
      have hx0 : x = 0 := (Nat.add_eq_zero_iff.mp h).1
      have hxs0 : evalRadix B xs = 0 :=
        (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h).2).resolve_left (Nat.ne_of_gt hB)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx0
      · exact (evalRadix_eq_zero_iff hB).mp hxs0 y hy'
    · intro h
      rw [h x (.head _), (evalRadix_eq_zero_iff hB).mpr fun y hy => h y (.tail _ hy)]
      simp

theorem radixBound_nil (B : Nat) : RadixBound 0 B [] :=
  ⟨rfl, fun _ h => nomatch h⟩

theorem radixBound_cons {n B x : Nat} {xs : List Nat}
    (hx : x < B) (hxs : RadixBound n B xs) : RadixBound (n + 1) B (x :: xs) :=
  ⟨by simp [hxs.1], fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hxs.2 y hy'⟩

theorem radixBound_append {m n B : Nat} {xs ys : List Nat}
    (hx : RadixBound m B xs) (hy : RadixBound n B ys) : RadixBound (m + n) B (xs ++ ys) :=
  ⟨by rw [List.length_append, hx.1, hy.1], fun z hz => by
    rcases List.mem_append.mp hz with h1 | h2
    · exact hx.2 z h1
    · exact hy.2 z h2⟩

theorem radixBound_take {m B : Nat} (k : Nat) {xs : List Nat}
    (h : RadixBound m B xs) (hk : k ≤ m) : RadixBound k B (xs.take k) :=
  ⟨by rw [List.length_take, h.1, Nat.min_eq_left hk], fun z hz => h.2 z (List.mem_of_mem_take hz)⟩

theorem radixBound_mono {n B1 B2 : Nat} {xs : List Nat}
    (hle : B1 ≤ B2) (h : RadixBound n B1 xs) : RadixBound n B2 xs :=
  ⟨h.1, fun z hz => Nat.lt_of_lt_of_le (h.2 z hz) hle⟩

theorem evalRadix_lt_radixPow {B : Nat} :
    ∀ {n : Nat} {xs : List Nat}, RadixBound n B xs → evalRadix B xs < radixPow B n
  | 0, [], _ => by simp [evalRadix, radixPow]
  | 0, _ :: _, ⟨hl, _⟩ => by simp at hl
  | _ + 1, [], ⟨hl, _⟩ => by simp at hl
  | n + 1, x :: xs, ⟨hl, hb⟩ => by
    rw [evalRadix_cons, radixPow_succ]
    have hx : x < B := hb x (.head _)
    have hxs : evalRadix B xs < radixPow B n :=
      evalRadix_lt_radixPow ⟨Nat.succ.inj hl, fun y hy => hb y (.tail _ hy)⟩
    have h1 : x + B * evalRadix B xs < B + B * evalRadix B xs := Nat.add_lt_add_right hx _
    have h2 : B + B * evalRadix B xs ≤ B * radixPow B n := by
      rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left B hxs
    exact Nat.lt_of_lt_of_le h1 h2

theorem evalRadix_lt_pow {n B : Nat} {xs : List Nat} (h : RadixBound n B xs) :
    evalRadix B xs < B ^ n := by
  rw [← radixPow_eq_pow]; exact evalRadix_lt_radixPow h

theorem evalRadix_le_replicate {W B : Nat} :
    ∀ {n : Nat} {xs : List Nat}, RadixBound n B xs →
      evalRadix W xs ≤ evalRadix W (List.replicate n (B - 1))
  | 0, [], _ => Nat.le_refl 0
  | 0, _ :: _, ⟨hl, _⟩ => by simp at hl
  | _ + 1, [], ⟨hl, _⟩ => by simp at hl
  | n + 1, x :: xs, ⟨hl, hb⟩ => by
    rw [List.replicate_succ, evalRadix_cons, evalRadix_cons]
    exact Nat.add_le_add (Nat.le_pred_of_lt (hb x (.head _)))
      (Nat.mul_le_mul_left W
        (evalRadix_le_replicate ⟨Nat.succ.inj hl, fun y hy => hb y (.tail _ hy)⟩))

theorem eq_of_radixBound_evalRadix_eq {B : Nat} (hB : 0 < B) :
    ∀ {n : Nat} {xs ys : List Nat},
      RadixBound n B xs → RadixBound n B ys → evalRadix B xs = evalRadix B ys → xs = ys
  | 0, [], [], _, _, _ => rfl
  | 0, _ :: _, _, ⟨hl, _⟩, _, _ => by simp at hl
  | 0, [], _ :: _, _, ⟨hl, _⟩, _ => by simp at hl
  | _ + 1, [], _, ⟨hl, _⟩, _, _ => by simp at hl
  | _ + 1, _ :: _, [], _, ⟨hl, _⟩, _ => by simp at hl
  | _ + 1, x :: xs, y :: ys, ⟨hlx, hbx⟩, ⟨hly, hby⟩, hev => by
    have hx : x < B := hbx x (.head _)
    have hy : y < B := hby y (.head _)
    have hlo : x = y := by
      have h1 := evalRadix_mod_base xs hx
      have h2 := evalRadix_mod_base ys hy
      rw [hev] at h1; exact h1.symm.trans h2
    subst hlo
    rw [evalRadix_cons, evalRadix_cons] at hev
    have hhi : evalRadix B xs = evalRadix B ys :=
      Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel hev)
    exact congrArg (x :: ·) (eq_of_radixBound_evalRadix_eq hB
      ⟨Nat.succ.inj hlx, fun z hz => hbx z (.tail _ hz)⟩
      ⟨Nat.succ.inj hly, fun z hz => hby z (.tail _ hz)⟩ hhi)

/-! ## 3. Positional `limbsVal` & Compatibility Bridge -/

theorem limbsVal_eq_evalRadix {n : Nat} (xs : List (BitVec n)) :
    limbsVal xs = evalRadix (2 ^ n) (xs.map BitVec.toNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [limbsVal_cons, evalRadix_cons, ih]

theorem limbsVal_snoc {n : Nat} (xs : List (BitVec n)) (x : BitVec n) :
    limbsVal (xs ++ [x]) = limbsVal xs + 2 ^ (n * xs.length) * x.toNat := by
  rw [limbsVal_append, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]

theorem limbsVal_take_zero_eq {n : Nat} (xs : List (BitVec n)) :
    limbsVal (xs.take 0) = 0 := rfl

theorem limbsVal_take_succ {n : Nat} {xs : List (BitVec n)} {k : Nat} (hk : k < xs.length) :
    limbsVal (xs.take (k + 1)) = limbsVal (xs.take k) + 2 ^ (n * k) * (xs[k]'hk).toNat := by
  rw [List.take_succ_eq_append_getElem hk, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hk)]

theorem limbsVal_take_one_eq {n : Nat} {xs : List (BitVec n)} (h : 0 < xs.length) :
    limbsVal (xs.take 1) = (xs[0]'h).toNat := by
  have h1 := limbsVal_take_succ (xs := xs) (k := 0) h
  simpa [limbsVal_take_zero_eq] using h1

theorem limbsVal_take_succ_set {n : Nat} {xs : List (BitVec n)} {k : Nat} {v : BitVec n}
    (hk : k < xs.length) :
    limbsVal ((xs.set k v).take (k + 1)) = limbsVal (xs.take k) + 2 ^ (n * k) * v.toNat := by
  have hk' : k < (xs.set k v).length := by simp [hk]
  rw [limbsVal_take_succ hk', list_take_set_of_le _ _ _ _ (Nat.le_refl k),
    List.getElem_set_self hk']

theorem limbsVal_take_set_lt {n : Nat} {xs : List (BitVec n)} {p M : Nat} {v : BitVec n}
    (hp : p < M) (hM : M ≤ xs.length) :
    limbsVal ((xs.set p v).take M) + 2 ^ (n * p) * (xs[p]'(Nat.lt_of_lt_of_le hp hM)).toNat =
      limbsVal (xs.take M) + 2 ^ (n * p) * v.toNat := by
  have hpLen : p < xs.length := Nat.lt_of_lt_of_le hp hM
  have hrem : M - p = (M - (p + 1)) + 1 := by
    apply Nat.add_right_cancel (m := p)
    rw [Nat.sub_add_cancel (Nat.le_of_lt hp), Nat.add_assoc, Nat.add_comm 1 p,
      Nat.sub_add_cancel hp]
  have h1 : xs.take M = xs.take p ++ xs[p] :: (xs.drop (p + 1)).take (M - (p + 1)) := by
    have hsp := (List.take_append_drop p (xs.take M)).symm
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hp), List.drop_take] at hsp
    rw [List.drop_eq_getElem_cons hpLen, hrem, List.take_succ_cons] at hsp
    exact hsp
  have h2 : (xs.set p v).take M =
      xs.take p ++ v :: (xs.drop (p + 1)).take (M - (p + 1)) := by
    have hp' : p < (xs.set p v).length := by simp [hpLen]
    have hsp := (List.take_append_drop p ((xs.set p v).take M)).symm
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hp), List.drop_take,
      list_take_set_of_le _ _ _ _ (Nat.le_refl p)] at hsp
    rw [List.drop_eq_getElem_cons hp', List.getElem_set_self hp',
      list_drop_set_of_lt _ _ _ _ (Nat.lt_succ_self p), hrem, List.take_succ_cons] at hsp
    exact hsp
  rw [h1, h2, limbsVal_append, limbsVal_append, limbsVal_cons, limbsVal_cons,
    List.length_take_of_le (Nat.le_of_lt hpLen)]
  simp only [Nat.mul_add]; ac_rfl

theorem limbsVal_drop_cons {n : Nat} {xs : List (BitVec n)} {i : Nat} (hi : i < xs.length) :
    limbsVal (xs.drop i) = (xs[i]'hi).toNat + 2 ^ n * limbsVal (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, limbsVal_cons]

theorem limbsVal_replicate_zero {n : Nat} (k : Nat) :
    limbsVal (List.replicate k (0#n)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem limbsVal_take_lt_two_pow {w : Nat} (xs : List (BitVec w)) (k : Nat) :
    limbsVal (xs.take k) < 2 ^ (w * k) :=
  Nat.lt_of_lt_of_le (limbsVal_lt_pow (xs.take k))
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (List.length_take_le k xs)))

theorem limbsVal_eq_zero_iff {w : Nat} :
    ∀ {xs : List (BitVec w)}, limbsVal xs = 0 ↔ ∀ x ∈ xs, x = 0#w
  | [] => by simp
  | x :: xs => by
    rw [limbsVal_cons]
    constructor
    · intro h
      have hx0 : x.toNat = 0 := (Nat.add_eq_zero_iff.mp h).1
      have hxs0 : limbsVal xs = 0 :=
        (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp h).2).resolve_left
          (Nat.ne_of_gt (Nat.two_pow_pos w))
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact BitVec.eq_of_toNat_eq hx0
      · exact limbsVal_eq_zero_iff.mp hxs0 y hy'
    · intro h
      rw [h x (.head _), limbsVal_eq_zero_iff.mpr fun y hy => h y (.tail _ hy)]
      simp

theorem limbsVal_take_eq_zero_iff {w : Nat} {xs : List (BitVec w)} {k : Nat} (hk : k ≤ xs.length) :
    limbsVal (xs.take k) = 0 ↔ ∀ i (hi : i < k), xs[i]'(Nat.lt_of_lt_of_le hi hk) = 0#w := by
  rw [limbsVal_eq_zero_iff]
  constructor
  · intro hall i hi
    have hmem : xs[i]'(Nat.lt_of_lt_of_le hi hk) ∈ xs.take k := by
      have : (xs.take k)[i]'(by rw [List.length_take_of_le hk]; exact hi) =
          xs[i]'(Nat.lt_of_lt_of_le hi hk) := List.getElem_take
      rw [← this]; exact List.getElem_mem _
    exact hall _ hmem
  · intro hall y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hilt : i < k := by rw [List.length_take_of_le hk] at hi; exact hi
    simpa [List.getElem_take] using hall i hilt

theorem limbsVal_take_ne_zero_iff_exists {w : Nat} {xs : List (BitVec w)} {k : Nat}
    (hk : k ≤ xs.length) :
    (∃ i < k, xs[i]! ≠ 0#w) ↔ limbsVal (xs.take k) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, hne⟩ h0
    have hall := (limbsVal_take_eq_zero_iff hk).mp h0 i hi
    exact hne (by rw [getElem!_pos xs i (Nat.lt_of_lt_of_le hi hk)]; exact hall)
  · intro hne
    apply Classical.byContradiction; intro hno
    apply hne; apply (limbsVal_take_eq_zero_iff hk).mpr; intro i hi
    apply Classical.byContradiction; intro hnz
    exact hno ⟨i, hi, by rw [getElem!_pos xs i (Nat.lt_of_lt_of_le hi hk)]; exact hnz⟩

theorem limbsVal_split_last {w : Nat} {xs : List (BitVec w)} {n : Nat}
    (hn : 1 ≤ n) (hlen : xs.length = n) :
    limbsVal xs = limbsVal (xs.take (n - 1)) +
      2 ^ (w * (n - 1)) *
        (xs[n - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt hn Nat.zero_lt_one) hlen.symm)).toNat := by
  have h1 := limbsVal_take_succ (xs := xs) (k := n - 1)
    (Nat.lt_of_lt_of_eq (Nat.sub_lt hn Nat.zero_lt_one) hlen.symm)
  have htake : xs.take n = xs := hlen ▸ List.take_length
  rwa [Nat.sub_add_cancel hn, htake] at h1

theorem limbsVal_split_last2 {w : Nat} {xs : List (BitVec w)} {n : Nat}
    (hn : 2 ≤ n) (hlen : xs.length = n) :
    limbsVal xs = limbsVal (xs.take (n - 2)) +
      2 ^ (w * (n - 2)) *
        (xs[n - 2]'(Nat.lt_of_lt_of_eq
          (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_two) hlen.symm)).toNat +
      2 ^ (w * (n - 1)) *
        (xs[n - 1]'(Nat.lt_of_lt_of_eq
          (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
            Nat.zero_lt_one) hlen.symm)).toNat := by
  have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
  rw [limbsVal_split_last hn1 hlen]
  have h2 := limbsVal_take_succ (xs := xs) (k := n - 2)
    (Nat.lt_of_lt_of_eq
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.zero_lt_two) hlen.symm)
  have hstep : n - 2 + 1 = n - 1 := by
    apply Nat.add_right_cancel (m := 1)
    rw [Nat.sub_add_cancel hn1, Nat.add_assoc, show 1 + 1 = 2 from rfl, Nat.sub_add_cancel hn]
  rw [hstep] at h2
  rw [h2]

theorem limbsVal_shl_words {w : Nat} (xs : List (BitVec w)) (ws : Nat) :
    limbsVal (List.replicate ws (0#w) ++ xs) = limbsVal xs * 2 ^ (w * ws) := by
  rw [limbsVal_append, limbsVal_replicate_zero, List.length_replicate, Nat.zero_add, Nat.mul_comm]

theorem limbsVal_shr_words {w : Nat} {xs : List (BitVec w)} {ws na : Nat}
    (hws : ws < na) (hna : na ≤ xs.length) :
    limbsVal ((xs.drop ws).take (na - ws)) = limbsVal (xs.take na) / 2 ^ (w * ws) := by
  have hsp : xs.take na = xs.take ws ++ (xs.drop ws).take (na - ws) := by
    have h1 := (List.take_append_drop ws (xs.take na)).symm
    rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hws), List.drop_take] at h1
  have hval : limbsVal (xs.take na) =
      limbsVal (xs.take ws) + 2 ^ (w * ws) * limbsVal ((xs.drop ws).take (na - ws)) := by
    conv => lhs; rw [hsp]
    rw [limbsVal_append, List.length_take_of_le (Nat.le_trans (Nat.le_of_lt hws) hna)]
  rw [hval, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (limbsVal_take_lt_two_pow xs ws), Nat.zero_add]

theorem limbsVal_take_mod_two_pow {w : Nat} {xs : List (BitVec w)} {na hw hb : Nat}
    (hlt : hw < na) (hna : na ≤ xs.length) (hhb : hb ≤ w) :
    limbsVal (xs.take na) % 2 ^ (w * hw + hb) =
      limbsVal (xs.take hw) +
        2 ^ (w * hw) * ((xs[hw]'(Nat.lt_of_lt_of_le hlt hna)).toNat % 2 ^ hb) := by
  have hhwLen : hw < xs.length := Nat.lt_of_lt_of_le hlt hna
  have hsp : xs.take na = xs.take hw ++ xs[hw] :: (xs.drop (hw + 1)).take (na - hw - 1) := by
    have h1 := (List.take_append_drop hw (xs.take na)).symm
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt), List.drop_take] at h1
    have hsub : na - hw = (na - hw - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)).symm
    rw [List.drop_eq_getElem_cons hhwLen, hsub, List.take_succ_cons] at h1
    exact h1
  have hvEq : limbsVal (xs.take na) = limbsVal (xs.take hw) +
      2 ^ (w * hw) * (xs[hw].toNat +
        2 ^ w * limbsVal ((xs.drop (hw + 1)).take (na - hw - 1))) := by
    conv => lhs; rw [hsp]
    rw [limbsVal_append, limbsVal_cons, List.length_take_of_le (Nat.le_of_lt hhwLen)]
  obtain ⟨c, hc⟩ : 2 ^ hb ∣ 2 ^ w := Nat.pow_dvd_pow 2 hhb
  have hlow := limbsVal_take_lt_two_pow xs hw
  have hm0 := Nat.mod_lt xs[hw].toNat (Nat.two_pow_pos hb)
  have hlt_r : limbsVal (xs.take hw) + 2 ^ (w * hw) * (xs[hw].toNat % 2 ^ hb) <
      2 ^ (w * hw) * 2 ^ hb := by
    have hm := Nat.mul_le_mul_left (2 ^ (w * hw)) (Nat.succ_le_of_lt hm0)
    rw [Nat.mul_succ, Nat.add_comm] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlow _) hm
  have hdm := (Nat.div_add_mod xs[hw].toNat (2 ^ hb)).symm
  have hrep : limbsVal (xs.take na) =
      (limbsVal (xs.take hw) + 2 ^ (w * hw) * (xs[hw].toNat % 2 ^ hb)) +
      (2 ^ (w * hw) * 2 ^ hb) *
        (xs[hw].toNat / 2 ^ hb + c * limbsVal ((xs.drop (hw + 1)).take (na - hw - 1))) := by
    rw [hvEq, hc]
    conv => lhs; arg 2; arg 2; arg 1; rw [hdm]
    generalize 2 ^ (w * hw) = P; generalize 2 ^ hb = Q
    generalize limbsVal ((xs.drop (hw + 1)).take (na - hw - 1)) = hi
    generalize xs[hw].toNat / Q = q; generalize xs[hw].toNat % Q = r
    simp only [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
  rw [Nat.pow_add, hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_r]

theorem limbsVal_pos_of_top {n : Nat} {xs : List (BitVec n)} {k : Nat}
    (hk0 : 0 < k) (hle : k ≤ xs.length) (htop : xs[k - 1]! ≠ 0#n) :
    0 < limbsVal (xs.take k) := by
  have hk : k - 1 < xs.length := Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hle
  have heq : xs.take k = xs.take (k - 1 + 1) := congrArg xs.take (Nat.sub_add_cancel hk0).symm
  rw [heq, limbsVal_take_succ hk]
  have hget : xs[k - 1]! = xs[k - 1]'hk := by simp [hk]
  rw [hget] at htop
  have hpos : 0 < (xs[k - 1]'hk).toNat :=
    Nat.pos_of_ne_zero fun h0 => htop (BitVec.eq_of_toNat_eq h0)
  have hmul : 0 < 2 ^ (n * (k - 1)) * (xs[k - 1]'hk).toNat :=
    Nat.mul_pos (Nat.two_pow_pos _) hpos
  exact Nat.lt_of_lt_of_le hmul (Nat.le_add_left _ _)

theorem list4_bv_eq {n : Nat} {xs : List (BitVec n)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

theorem limbsVal5_split (u0 u1 u2 u3 u4 : BitVec 64) :
    limbsVal [u0, u1, u2, u3, u4] = limbsVal [u0, u1, u2, u3] + 2 ^ 256 * u4.toNat := by
  have h := limbsVal_snoc [u0, u1, u2, u3] u4
  simpa using h

theorem limbsVal8_split (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) :
    limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
      limbsVal [r0, r1, r2, r3] + 2 ^ 256 * limbsVal [r4, r5, r6, r7] := by
  have h := limbsVal_append [r0, r1, r2, r3] [r4, r5, r6, r7]
  simpa using h

/-! ## 4. Carry / Borrow / Widening-Mul / Modular Reduction Laws -/

private theorem mul_mod_idemp_l (a b m : Nat) : (a % m * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_idemp_r (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem addc_nat_eq (B cin a b : Nat) :
    (cin + a + b) % B + B * ((cin + a + b) / B) = cin + a + b :=
  Nat.mod_add_div (cin + a + b) B

theorem umulw_nat_eq (B a b : Nat) :
    (a * b) % B + B * ((a * b) / B) = a * b :=
  Nat.mod_add_div (a * b) B

theorem drop_high_carry_r {k B s rhs : Nat} (h : s + B * k = rhs) (hlt : rhs < B) :
    s = rhs :=
  drop_high_carry (by rw [Nat.mul_comm, Nat.add_comm]; exact h) hlt

theorem carry_zero_of_lt {k B s rhs : Nat} (h : s + B * k = rhs) (hlt : rhs < B) :
    k = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hge : B ≤ B * (k' + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos k')
    exact absurd (h ▸ hlt) (Nat.not_lt.mpr (Nat.le_trans hge (Nat.le_add_left _ _)))

theorem bv_addc_toNat {n : Nat} (a b : BitVec n) (cin : Bool) :
    (decide (2 ^ n ≤ a.toNat + b.toNat + cin.toNat)).toNat * 2 ^ n +
        (a + b + BitVec.ofNat n cin.toNat).toNat =
      a.toNat + b.toNat + cin.toNat := by
  by_cases hn : n = 0
  · subst hn
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    have hb : b = 0#0 := Subsingleton.elim b 0#0
    subst ha hb; cases cin <;> decide
  · have hcin : cin.toNat ≤ 1 := Bool.toNat_le cin
    have h1lt : cin.toNat < 2 ^ n := Nat.lt_of_le_of_lt hcin (Nat.one_lt_two_pow hn)
    have ha := a.isLt; have hb := b.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
      Nat.mod_add_mod]
    by_cases h : 2 ^ n ≤ a.toNat + b.toNat + cin.toNat
    · have hlt2 : a.toNat + b.toNat + cin.toNat - 2 ^ n < 2 ^ n := by
        apply Nat.sub_lt_left_of_lt_add h
        have h1 : a.toNat + b.toNat + cin.toNat < 2 ^ n + 2 ^ n :=
          Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_sub_one_of_lt ha)
            (Nat.le_sub_one_of_lt hb)) hcin)
            (by rw [Nat.add_assoc (2 ^ n - 1), Nat.sub_add_cancel (Nat.two_pow_pos n)]
                exact Nat.add_lt_add_right (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one) _)
        exact h1
      rw [decide_eq_true h, Bool.toNat_true, Nat.one_mul, Nat.mod_eq_sub_mod h,
        Nat.mod_eq_of_lt hlt2, Nat.add_sub_of_le h]
    · rw [decide_eq_false h, Bool.toNat_false, Nat.zero_mul, Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

theorem bv_subb_toNat {n : Nat} (a b : BitVec n) (bin : Bool) :
    (a - b - BitVec.ofNat n bin.toNat).toNat + b.toNat + bin.toNat =
      a.toNat + (decide (a.toNat < b.toNat + bin.toNat)).toNat * 2 ^ n := by
  by_cases hn : n = 0
  · subst hn
    have ha : a = 0#0 := Subsingleton.elim a 0#0
    have hb : b = 0#0 := Subsingleton.elim b 0#0
    subst ha hb; cases bin <;> decide
  · have hbin : bin.toNat ≤ 1 := Bool.toNat_le bin
    have h1lt : bin.toNat < 2 ^ n := Nat.lt_of_le_of_lt hbin (Nat.one_lt_two_pow hn)
    have ha := a.isLt; have hb := b.isLt
    have hsub_ge : ∀ x y : Nat, y ≤ x → x < 2 ^ n → (2 ^ n - y + x) % 2 ^ n = x - y :=
      fun x y hyx hx => by
        have h1 : 2 ^ n - y + x = 2 ^ n + (x - y) := by
          apply Nat.add_right_cancel (m := y)
          rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_trans hyx (Nat.le_of_lt hx)),
            Nat.add_assoc, Nat.sub_add_cancel hyx]
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le x y) hx)]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
    by_cases h : a.toNat < b.toNat + bin.toNat
    · rw [decide_eq_true h, Bool.toNat_true, Nat.one_mul]
      by_cases hab : a.toNat < b.toNat
      · have h1lt' : 2 ^ n - b.toNat + a.toNat < 2 ^ n := by
          have := Nat.add_lt_add_left hab (2 ^ n - b.toNat)
          rwa [Nat.sub_add_cancel (Nat.le_of_lt hb)] at this
        have h1 : (2 ^ n - b.toNat + a.toNat) % 2 ^ n = 2 ^ n - b.toNat + a.toNat :=
          Nat.mod_eq_of_lt h1lt'
        have hge_bin : bin.toNat ≤ 2 ^ n - b.toNat + a.toNat :=
          Nat.le_trans hbin (Nat.le_trans (Nat.sub_pos_of_lt hb) (Nat.le_add_right _ _))
        rw [h1, hsub_ge _ _ hge_bin h1lt', Nat.add_right_comm _ b.toNat bin.toNat,
          Nat.sub_add_cancel hge_bin, Nat.add_right_comm,
          Nat.sub_add_cancel (Nat.le_of_lt hb), Nat.add_comm]
      · have hba : b.toNat ≤ a.toNat := Nat.le_of_not_lt hab
        have hsub0 : a.toNat - b.toNat = 0 := by
          have hlt1 : a.toNat - b.toNat < bin.toNat :=
            Nat.sub_lt_left_of_lt_add hba h
          exact Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt1 hbin))
        have hbin1 : bin.toNat = 1 := by
          have hpos : 0 < bin.toNat := by
            have := Nat.sub_lt_left_of_lt_add hba h
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
          exact Nat.le_antisymm hbin hpos
        have haeq : a.toNat = b.toNat :=
          Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub0) hba
        rw [hsub_ge a.toNat b.toNat hba ha, hsub0, Nat.add_zero, hbin1,
          Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one),
          Nat.add_right_comm, Nat.sub_add_cancel (Nat.two_pow_pos n), haeq, Nat.add_comm]
    · have hge : b.toNat + bin.toNat ≤ a.toNat := Nat.le_of_not_lt h
      have hba : b.toNat ≤ a.toNat := Nat.le_trans (Nat.le_add_right _ _) hge
      have hbin_le : bin.toNat ≤ a.toNat - b.toNat := Nat.le_sub_of_add_le' hge
      rw [decide_eq_false h, Bool.toNat_false, Nat.zero_mul, Nat.add_zero,
        hsub_ge a.toNat b.toNat hba ha,
        hsub_ge (a.toNat - b.toNat) bin.toNat hbin_le (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha),
        Nat.add_right_comm, Nat.sub_add_cancel hbin_le, Nat.sub_add_cancel hba]

theorem bv_umulw_toNat {n : Nat} (a b : BitVec n) :
    ((a.toNat * b.toNat) / 2 ^ n) * 2 ^ n + (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mul_comm]
  exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ n)

/-- Generic extended-limb conditional subtraction (`U < R + P`) for arbitrary radix `R`, top limb
base `B`, and modulus `P`: eliminates the 50-line borrow-case boilerplates in `p256CondSub5`,
`p384CondSub7`, and `c448_freeze`. -/
theorem condSub_ext_gen_spec {R B P U Ulo uHi D dHi wLo wHi : Nat}
    (hD : D < R) (hU_lt : U < R + P)
    (hU : U = Ulo + R * uHi)
    (hd : D + P = Ulo + wLo * R)
    (htop : dHi + 0 + wLo = uHi + wHi * B)
    (hdHi : dHi < B) (hwLo : wLo ≤ 1) (hwHi : wHi ≤ 1) :
    (if wHi = 0 then D else Ulo) % P = U % P ∧
    (U < 2 * P →
      (if wHi = 0 then D else Ulo) = U % P ∧ (if wHi = 0 then D else Ulo) < P) := by
  have hcomb : (D + R * dHi) + P = U + wHi * (R * B) := by
    rw [hU]
    have h1 : (D + R * dHi) + P = (D + P) + R * dHi := by ac_rfl
    rw [h1, hd]
    have htop' : dHi + wLo = uHi + wHi * B := by rwa [Nat.add_zero] at htop
    have h2 : R * (dHi + wLo) = R * (uHi + wHi * B) := congrArg (R * ·) htop'
    rw [Nat.mul_add, Nat.mul_add] at h2
    calc Ulo + wLo * R + R * dHi = Ulo + (R * dHi + R * wLo) := by rw [Nat.mul_comm wLo R]; ac_rfl
      _ = Ulo + (R * uHi + R * (wHi * B)) := by rw [h2]
      _ = Ulo + R * uHi + wHi * (R * B) := by ac_rfl
  by_cases hw0 : wHi = 0
  · simp only [hw0, ↓reduceIte]
    rw [hw0, Nat.zero_mul, Nat.add_zero] at hcomb
    have hdHi0 : dHi = 0 := by
      cases dHi with
      | zero => rfl
      | succ d' =>
        have hge : R + P ≤ (D + R * (d' + 1)) + P :=
          Nat.add_le_add_right (Nat.le_trans (Nat.le_mul_of_pos_right R (Nat.succ_pos d'))
            (Nat.le_add_left _ _)) P
        exact absurd (hcomb ▸ hU_lt) (Nat.not_lt.mpr hge)
    rw [hdHi0, Nat.mul_zero, Nat.add_zero] at hcomb
    refine ⟨by rw [← hcomb, Nat.add_mod_right], fun hlt2 => ?_⟩
    have hDlt : D < P := by
      rw [← hcomb, Nat.two_mul] at hlt2
      exact Nat.lt_of_add_lt_add_right hlt2
    have hmod : U % P = D := by rw [← hcomb, Nat.add_mod_right, Nat.mod_eq_of_lt hDlt]
    exact ⟨hmod.symm, hDlt⟩
  · simp only [hw0, ↓reduceIte]
    have hwHi1 : wHi = 1 := Nat.le_antisymm hwHi (Nat.pos_of_ne_zero hw0)
    rw [hwHi1, Nat.one_mul, Nat.add_zero] at htop
    have huHi0 : uHi = 0 := by
      cases uHi with
      | zero => rfl
      | succ u' =>
        have hge : B + 1 ≤ u' + 1 + B := by
          rw [Nat.add_comm B 1]; exact Nat.add_le_add_right (Nat.succ_pos u') B
        have hle : dHi + wLo ≤ (B - 1) + 1 := Nat.add_le_add (Nat.le_sub_one_of_lt hdHi) hwLo
        rw [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le dHi) hdHi)] at hle
        exact absurd (htop ▸ hge) (Nat.not_le.mpr (Nat.lt_succ_of_le hle))
    have hwLo1 : wLo = 1 := by
      rw [huHi0, Nat.zero_add] at htop
      rcases Nat.eq_zero_or_pos wLo with h0 | hp
      · rw [h0, Nat.add_zero] at htop; exact absurd (htop ▸ hdHi) (Nat.lt_irrefl _)
      · exact Nat.le_antisymm hwLo hp
    rw [huHi0, Nat.mul_zero, Nat.add_zero] at hU
    rw [hwLo1, Nat.one_mul] at hd
    have hUloLt : Ulo < P := by
      have h1 := Nat.add_lt_add_right hD P
      rw [hd, Nat.add_comm R P] at h1
      exact Nat.lt_of_add_lt_add_right h1
    rw [hU]
    exact ⟨rfl, fun _ => ⟨(Nat.mod_eq_of_lt hUloLt).symm, hUloLt⟩⟩

/-- Generic `U < 2 * P` specialization of `condSub_ext_gen_spec`. -/
theorem condSub_ext_spec {R B P U Ulo uHi D dHi wLo wHi : Nat}
    (hD : D < R) (hPR : P < R) (hU_lt : U < 2 * P)
    (hU : U = Ulo + R * uHi)
    (hd : D + P = Ulo + wLo * R)
    (htop : dHi + 0 + wLo = uHi + wHi * B)
    (hdHi : dHi < B) (hwLo : wLo ≤ 1) (hwHi : wHi ≤ 1) :
    (if wHi = 0 then D else Ulo) = U % P ∧ (if wHi = 0 then D else Ulo) < P := by
  have hRp : U < R + P :=
    Nat.lt_trans hU_lt (by rw [Nat.two_mul]; exact Nat.add_lt_add_right hPR P)
  exact (condSub_ext_gen_spec hD hRp hU hd htop hdHi hwLo hwHi).2 hU_lt

/-- Generic constant-time modular subtraction (`sub` + conditional `+ P`) over radix `R`. -/
theorem modSub_select_spec {R P A B D S bw c : Nat}
    (hA : A < P) (hB : B < P) (hD : D < R) (hS : S < R)
    (hbw : bw ≤ 1) (hc : c ≤ 1)
    (hd : D + B = A + bw * R) (hs : S + R * c = D + P) :
    let res := if bw = 0 then D else S
    res = (if B ≤ A then A - B else A + P - B) ∧
    (res : Int) = ((A : Int) - (B : Int)) % (P : Int) ∧
    res < P := by
  dsimp only
  by_cases h0 : bw = 0
  · simp only [h0, ↓reduceIte]
    rw [h0, Nat.zero_mul, Nat.add_zero] at hd
    have hle : B ≤ A := hd ▸ Nat.le_add_left B D
    simp only [hle, ↓reduceIte]
    have hval : D = A - B := by rw [← hd, Nat.add_sub_cancel]
    have hDlt : D < P := hval ▸ Nat.lt_of_le_of_lt (Nat.sub_le A B) hA
    refine ⟨hval, ?_, hDlt⟩
    have hsubI : (A : Int) - (B : Int) = ((A - B : Nat) : Int) := (Int.ofNat_sub hle).symm
    rw [hval, hsubI, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr (hval ▸ hDlt))]
  · simp only [h0, ↓reduceIte]
    have hbw1 : bw = 1 := Nat.le_antisymm hbw (Nat.pos_of_ne_zero h0)
    rw [hbw1, Nat.one_mul] at hd
    have hnotLe : ¬ B ≤ A := fun hle => by
      have h1 := Nat.add_lt_add_right hD B
      rw [hd] at h1
      exact Nat.not_lt.mpr (Nat.add_le_add_left hle R) (Nat.add_comm A R ▸ h1)
    simp only [hnotLe, ↓reduceIte]
    have hAltB : A < B := Nat.lt_of_not_ge hnotLe
    have hc1 : c = 1 := by
      cases c with
      | zero =>
        rw [Nat.mul_zero, Nat.add_zero] at hs
        have h1 : A + R + P = S + B := by
          calc A + R + P = (D + B) + P := by rw [hd]
            _ = (D + P) + B := by ac_rfl
            _ = S + B := by rw [hs]
        have hge : B + R ≤ S + B := by
          rw [← h1]
          exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hB) R)
            (by rw [Nat.add_comm P R, Nat.add_assoc]; exact Nat.le_add_left (R + P) A)
        exact absurd (Nat.add_lt_add_right hS B) (Nat.not_lt.mpr (Nat.add_comm B R ▸ hge))
      | succ c' => exact Nat.le_antisymm hc (Nat.succ_pos c')
    rw [hc1, Nat.mul_one] at hs
    have hSB : S + B = A + P := by
      apply Nat.add_right_cancel (m := R)
      calc S + B + R = (S + R) + B := by ac_rfl
        _ = (D + P) + B := by rw [hs]
        _ = (D + B) + P := by ac_rfl
        _ = (A + R) + P := by rw [hd]
        _ = A + P + R := by ac_rfl
    have hval : S = A + P - B := by rw [← hSB, Nat.add_sub_cancel]
    have hSlt : S < P := by
      have h1 := Nat.add_lt_add_right hAltB P
      rw [← hSB, Nat.add_comm B P] at h1
      exact Nat.lt_of_add_lt_add_right h1
    refine ⟨hval, ?_, hSlt⟩
    rw [hval]
    have hble : B ≤ A + P := Nat.le_trans (Nat.le_of_lt hB) (Nat.le_add_left P A)
    have hdiff : ((A : Int) - (B : Int)) = ((A + P - B : Nat) : Int) + (P : Int) * (-1) := by
      rw [Int.ofNat_sub hble, Int.natCast_add, Int.mul_neg_one, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.add_assoc (A : Int) (P : Int) (-(B : Int)),
        Int.add_comm (P : Int) (-(B : Int)), ← Int.add_assoc, Int.add_assoc,
        Int.add_right_neg, Int.add_zero]
    rw [hdiff, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hval ▸ hSlt))]

/-- Generic modular negation identity from `modSub_select_spec` at `A = 0`. -/
theorem modOpp_of_sub_zero {P A res : Nat} (hA : A < P)
    (hres : res = if A ≤ 0 then 0 - A else 0 + P - A) :
    res = (P - A) % P := by
  rw [hres]
  by_cases h0 : A ≤ 0
  · have ha0 : A = 0 := Nat.le_zero.mp h0
    subst ha0; simp
  · simp only [h0, ↓reduceIte, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le A) hA)
      (Nat.lt_of_not_ge h0))).symm

/-- Generic Montgomery cancellation `(R * x) % P = rhs % P → x = (rhs * RInv) % P`. -/
theorem mont_cancel_mod {R RInv P x rhs : Nat}
    (hmont : (R * x) % P = rhs % P) (hinv : (R * RInv) % P = 1) (hx : x < P) :
    x = (rhs * RInv) % P := by
  have h1 : ((R * x) * RInv) % P = (rhs * RInv) % P := by
    rw [← mul_mod_idemp_l (R * x), hmont, mul_mod_idemp_l]
  have h2 : ((R * x) * RInv) % P = x := by
    rw [Nat.mul_right_comm, ← mul_mod_idemp_l (R * RInv), hinv, Nat.one_mul, Nat.mod_eq_of_lt hx]
  exact h2.symm.trans h1

/-- Generic Montgomery single-step bound `U < 2 * P → u0 < B → 1 ≤ B → U + u0 * P < B * (2 * P)`. -/
theorem mont_step_bound {U u0 P B : Nat} (hU : U < 2 * P) (hu0 : u0 < B) (hB : 1 ≤ B) :
    U + u0 * P < B * (2 * P) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact absurd hU (Nat.not_lt_zero U)
  · have h1 : u0 * P ≤ (B - 1) * P := Nat.mul_le_mul_right P (Nat.le_pred_of_lt hu0)
    have h2 : (B - 1) * P + P = B * P := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left P hB)]
    have h3 : B * P + P ≤ B * P + B * P := Nat.add_le_add_left (Nat.le_mul_of_pos_left P hB) _
    have h4 : B * P + B * P = B * (2 * P) := by rw [Nat.mul_left_comm, Nat.two_mul]
    have h5 : U + u0 * P < 2 * P + (B - 1) * P :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right hU _) (Nat.add_le_add_left h1 _)
    have h6 : 2 * P + (B - 1) * P = B * P + P := by
      rw [Nat.two_mul, Nat.add_comm (P + P), ← Nat.add_assoc, h2]
    exact Nat.lt_of_lt_of_le (h6 ▸ h5) (h4 ▸ h3)

/-- Generic `w`-bit `step`-limb schoolbook `mul_1` invariant step. -/
theorem mul_inv_step {w step outP bP a0 carry s cy bj j : Nat}
    (hInv : outP + 2 ^ (w * j) * carry = bP * a0)
    (hStep : s + 2 ^ (w * step) * cy = bj * a0 + carry) :
    (outP + 2 ^ (w * j) * s) + 2 ^ (w * (j + step)) * cy =
      (bP + 2 ^ (w * j) * bj) * a0 := by
  have hP := congrArg (2 ^ (w * j) * ·) hStep
  rw [Nat.mul_add w j step, Nat.pow_add, Nat.add_mul bP]
  simp only [Nat.mul_add, ← Nat.mul_assoc] at hP ⊢
  calc (outP + 2 ^ (w * j) * s) + 2 ^ (w * j) * 2 ^ (w * step) * cy
      = outP + (2 ^ (w * j) * s + 2 ^ (w * j) * 2 ^ (w * step) * cy) := Nat.add_assoc ..
    _ = outP + (2 ^ (w * j) * bj * a0 + 2 ^ (w * j) * carry) := by rw [hP]
    _ = (outP + 2 ^ (w * j) * carry) + 2 ^ (w * j) * bj * a0 := by ac_rfl
    _ = bP * a0 + 2 ^ (w * j) * bj * a0 := by rw [hInv]

/-- Generic `w`-bit `step`-limb schoolbook `addmul_1` invariant step. -/
theorem addmul_inv_step {w step outPre outNew aPrev carry cy ai cur o bj bPre i j : Nat}
    (hSwap : outNew + 2 ^ (w * (i + j)) * cur = outPre + 2 ^ (w * (i + j)) * o)
    (hStep : o + 2 ^ (w * step) * cy = cur + bj * ai + carry)
    (hInv : outPre + 2 ^ (w * (i + j)) * carry = aPrev + 2 ^ (w * i) * (bPre * ai)) :
    outNew + 2 ^ (w * (i + (j + step))) * cy =
      aPrev + 2 ^ (w * i) * ((bPre + 2 ^ (w * j) * bj) * ai) := by
  have hp1 : 2 ^ (w * (i + (j + step))) = 2 ^ (w * (i + j)) * 2 ^ (w * step) := by
    rw [← Nat.add_assoc i j step, Nat.mul_add w (i + j) step, Nat.pow_add]
  have hp2 : 2 ^ (w * (i + j)) = 2 ^ (w * i) * 2 ^ (w * j) := by rw [Nat.mul_add, Nat.pow_add]
  have hP := congrArg ((2 ^ (w * i) * 2 ^ (w * j)) * ·) hStep
  rw [hp1]; rw [hp2] at hSwap hInv ⊢
  simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hP hSwap hInv ⊢
  apply Nat.add_right_cancel (m := 2 ^ (w * i) * 2 ^ (w * j) * cur)
  calc outNew + 2 ^ (w * i) * 2 ^ (w * j) * 2 ^ (w * step) * cy +
        2 ^ (w * i) * 2 ^ (w * j) * cur
      = (outNew + 2 ^ (w * i) * 2 ^ (w * j) * cur) +
        2 ^ (w * i) * 2 ^ (w * j) * 2 ^ (w * step) * cy := by ac_rfl
    _ = outPre + (2 ^ (w * i) * 2 ^ (w * j) * o +
        2 ^ (w * i) * 2 ^ (w * j) * 2 ^ (w * step) * cy) := by rw [hSwap, Nat.add_assoc]
    _ = (outPre + 2 ^ (w * i) * 2 ^ (w * j) * carry) +
        2 ^ (w * i) * 2 ^ (w * j) * bj * ai + 2 ^ (w * i) * 2 ^ (w * j) * cur := by
        rw [hP]; ac_rfl
    _ = aPrev + (2 ^ (w * i) * bPre * ai + 2 ^ (w * i) * 2 ^ (w * j) * bj * ai) +
        2 ^ (w * i) * 2 ^ (w * j) * cur := by rw [hInv]; ac_rfl

/-- Generic `w`-bit schoolbook row-completion identity. -/
theorem mul_row_finish_step {w outP aPrev ai bAll carry i nb : Nat}
    (hInv : outP + 2 ^ (w * (i + nb)) * carry = aPrev * bAll + 2 ^ (w * i) * (bAll * ai)) :
    outP + 2 ^ (w * (i + nb)) * carry = (aPrev + 2 ^ (w * i) * ai) * bAll := by
  rw [hInv, Nat.add_mul, Nat.mul_comm bAll ai, ← Nat.mul_assoc]

/-- Generic `w`-bit row-0 limb accumulation finish (`take (1 + nb)`). -/
theorem limbsVal_mul_row0_val {w : Nat} {aXs bXs outXs0 : List (BitVec w)} {nb : Nat}
    {carry0 : BitVec w} (ha0 : 0 < aXs.length) (hnbO : nb < outXs0.length)
    (hInv0 : limbsVal (outXs0.take nb) + 2 ^ (w * nb) * carry0.toNat =
      limbsVal (bXs.take nb) * (aXs[0]'ha0).toNat) :
    limbsVal ((outXs0.set nb carry0).take (1 + nb)) =
      limbsVal (aXs.take 1) * limbsVal (bXs.take nb) := by
  rw [Nat.add_comm 1 nb, limbsVal_take_succ_set hnbO, hInv0, limbsVal_take_one_eq ha0, Nat.mul_comm]

/-! ## 5. `limbBitLen`, `radixLen`, `trimLen`, & `BitVec` Shift/CLZ/Mask Bridges -/

/-- Canonical `Nat` bit-length (`0` for `0`, `⌊log2 n⌋ + 1` for `n > 0`). -/
def limbBitLen (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- Canonical `w`-bit limb count of `n : Nat` (`0` for `0`, `⌊log2 n / w⌋ + 1` for `n > 0`). -/
def radixLen (w n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n / w + 1

/-- Downward zero-limb trimming scan over `BitVec w` limbs. -/
def trimLen {w : Nat} (xs : List (BitVec w)) : Nat → Nat
  | 0 => 0
  | k + 1 => if xs[k]! == 0#w then trimLen xs k else k + 1

theorem bitLen_zero : limbBitLen 0 = 0 := rfl

theorem bitLen_eq_log2_succ {n : Nat} (hn : n ≠ 0) : limbBitLen n = Nat.log2 n + 1 := by
  simp [limbBitLen, hn]

theorem bitLen_pos {n : Nat} (hn : 0 < n) : 1 ≤ limbBitLen n := by
  rw [bitLen_eq_log2_succ (Nat.ne_of_gt hn)]; exact Nat.succ_pos _

theorem bitLen_bounds {n : Nat} (hn : n ≠ 0) :
    2 ^ (limbBitLen n - 1) ≤ n ∧ n < 2 ^ limbBitLen n := by
  rw [bitLen_eq_log2_succ hn, Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le hn, Nat.lt_log2_self⟩

theorem bitLen_lt_pow (n : Nat) : n < 2 ^ limbBitLen n := by
  by_cases hn : n = 0
  · subst hn; decide
  · exact (bitLen_bounds hn).2

theorem bitLen_le_iff {n k : Nat} : limbBitLen n ≤ k ↔ n < 2 ^ k := by
  by_cases hn : n = 0
  · subst hn; simp [bitLen_zero, Nat.two_pow_pos]
  · rw [bitLen_eq_log2_succ hn, ← Nat.log2_lt hn]
    exact Iff.rfl

theorem bitLen_eq_of_bounds {n k : Nat} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) ≤ n) (hhi : n < 2 ^ k) : limbBitLen n = k := by
  have _ := hk
  have hle : limbBitLen n ≤ k := bitLen_le_iff.mpr hhi
  have hge : k ≤ limbBitLen n := by
    by_cases hlt : limbBitLen n < k
    · exact absurd (bitLen_le_iff.mp (Nat.le_sub_one_of_lt hlt)) (Nat.not_lt.mpr hlo)
    · exact Nat.le_of_not_lt hlt
  exact Nat.le_antisymm hle hge

theorem bitLen_mono {a b : Nat} (h : a ≤ b) : limbBitLen a ≤ limbBitLen b :=
  bitLen_le_iff.mpr (Nat.lt_of_le_of_lt h (bitLen_lt_pow b))

theorem bitLen_mul_two_pow {n : Nat} (hn : n ≠ 0) (k : Nat) :
    limbBitLen (n * 2 ^ k) = limbBitLen n + k := by
  obtain ⟨hlo, hhi⟩ := bitLen_bounds hn
  have hpos := bitLen_pos (Nat.pos_of_ne_zero hn)
  apply bitLen_eq_of_bounds (Nat.le_trans hpos (Nat.le_add_right _ _))
  · rw [Nat.sub_add_comm hpos, Nat.pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) hlo
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos k)

theorem bitLen_succ_eq (n : Nat) : limbBitLen (n + 1) = 1 + limbBitLen ((n + 1) / 2) := by
  by_cases h1 : n + 1 < 2
  · have hn0 : n = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h1))
    subst hn0; decide
  · have hge2 : 2 ≤ n + 1 := Nat.le_of_not_lt h1
    have hdiv_pos : (n + 1) / 2 ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos_iff.mpr ⟨by decide, hge2⟩)
    obtain ⟨hlo1, hhi1⟩ := bitLen_bounds hdiv_pos
    apply bitLen_eq_of_bounds (Nat.le_add_right 1 _)
    · have hpos := bitLen_pos (Nat.pos_of_ne_zero hdiv_pos)
      rw [Nat.add_sub_assoc hpos, Nat.add_comm 1, Nat.pow_succ]
      have hdm := Nat.div_add_mod (n + 1) 2
      have hm := Nat.mul_le_mul_right 2 hlo1
      rw [Nat.mul_comm ((n + 1) / 2) 2] at hm
      exact Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdm))
    · rw [Nat.add_comm 1, Nat.pow_succ]
      have hdm := Nat.div_add_mod (n + 1) 2
      have hmod := Nat.mod_lt (n + 1) (by decide : 0 < 2)
      have hm := Nat.mul_le_mul_right 2 (Nat.succ_le_of_lt hhi1)
      rw [Nat.succ_mul, Nat.mul_comm ((n + 1) / 2) 2] at hm
      have hlt : n + 1 < 2 * ((n + 1) / 2) + 2 := by
        conv => lhs; rw [← hdm]
        exact Nat.add_lt_add_left hmod _
      exact Nat.lt_of_lt_of_le hlt hm

/-- Bridge any recursive `if n = 0 then 0 else 1 + f (n / 2)` bit-length to `limbBitLen`. -/
theorem bitLen_eq_of_div2_rec {f : Nat → Nat}
    (hf : ∀ n, f n = if n = 0 then 0 else 1 + f (n / 2)) (n : Nat) : f n = limbBitLen n := by
  refine Nat.strongRecOn n fun k ih => ?_
  rw [hf k]
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [ih _ (Nat.div_lt_self (Nat.succ_pos m) (by decide)), bitLen_succ_eq]

theorem radixLen_zero (w : Nat) : radixLen w 0 = 0 := rfl

theorem radixLen_lt_pow {w : Nat} (hw : 0 < w) (n : Nat) : n < 2 ^ (w * radixLen w n) := by
  by_cases h0 : n = 0
  · subst h0; simp [radixLen]
  · unfold radixLen; simp only [h0, ↓reduceIte]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by
        have hdm := Nat.div_add_mod (Nat.log2 n) w
        have hrm := Nat.mod_lt (Nat.log2 n) hw
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq hdm.symm)
          (Nat.add_lt_add_left hrm _))))

theorem radixLen_le_of_lt_pow {w n k : Nat} (hw : 0 < w) (h : n < 2 ^ (w * k)) :
    radixLen w n ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [radixLen]
  · unfold radixLen; simp only [h0, ↓reduceIte]
    have hlog : Nat.log2 n < w * k := (Nat.log2_lt h0).mpr h
    have hdiv : Nat.log2 n / w < k :=
      (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hlog)
    exact Nat.succ_le_of_lt hdiv

theorem bitLen_le_mul_radixLen {w : Nat} (hw : 0 < w) (n : Nat) :
    limbBitLen n ≤ w * radixLen w n :=
  bitLen_le_iff.mpr (radixLen_lt_pow hw n)

theorem bitLen_gt_mul_radixLen_pred {w n : Nat} (hn : n ≠ 0) :
    w * (radixLen w n - 1) < limbBitLen n := by
  rw [bitLen_eq_log2_succ hn]; unfold radixLen; simp only [hn, ↓reduceIte, Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (Nat.log2 n) w
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdm))

theorem radixLen_le_of_bitLen {w n p : Nat} (hw : 0 < w) (h : limbBitLen n ≤ p) :
    radixLen w n ≤ (p + (w - 1)) / w := by
  apply radixLen_le_of_lt_pow hw
  have h1 : n < 2 ^ p := bitLen_le_iff.mp h
  have h2 : p ≤ w * ((p + (w - 1)) / w) := by
    have hdm := Nat.div_add_mod (p + (w - 1)) w
    have hrm : (p + (w - 1)) % w ≤ w - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (p + (w - 1)) hw)
    have hle : p + (w - 1) ≤ w * ((p + (w - 1)) / w) + (w - 1) := by
      conv => lhs; rw [← hdm]
      exact Nat.add_le_add_left hrm _
    exact Nat.le_of_add_le_add_right hle
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

theorem radixLen_mul_two_pow_le {w : Nat} (hw : 0 < w) (n k : Nat) :
    radixLen w (n * 2 ^ k) ≤ radixLen w n + k / w + if k % w ≠ 0 then 1 else 0 := by
  apply radixLen_le_of_lt_pow hw
  have h1 := radixLen_lt_pow hw n
  have h2 : n * 2 ^ k < 2 ^ (w * radixLen w n + k) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
  have hdm := Nat.div_add_mod k w
  have hrm := Nat.mod_lt k hw
  have h3 : w * radixLen w n + k ≤
      w * (radixLen w n + k / w + if k % w ≠ 0 then 1 else 0) := by
    by_cases hmod : k % w = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero, Nat.mul_add]
      rw [hmod, Nat.add_zero] at hdm; rw [hdm]; exact Nat.le_refl _
    · simp only [hmod, ne_eq, not_false_eq_true, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hdm.symm) (Nat.add_le_add_left (Nat.le_of_lt hrm) _)) _
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) h3)

theorem radixLen_shr_rnd_le {w n q sh : Nat} (hw : 2 ≤ w) (hn : n ≠ 0) (hsh : 1 ≤ sh)
    (hq : q ≤ n / 2 ^ sh + 1) : radixLen w q ≤ radixLen w n := by
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 2) hw
  apply radixLen_le_of_lt_pow hw0
  have hna : 1 ≤ radixLen w n := by unfold radixLen; simp [hn]
  have hnlt := radixLen_lt_pow (w := w) hw0 n
  have h2le : 2 ≤ 2 ^ sh := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsh
  have hdiv : n / 2 ^ sh ≤ n / 2 := Nat.div_le_div_left h2le (by decide)
  have h2mul : 2 ≤ w * radixLen w n := Nat.le_trans hw (Nat.le_mul_of_pos_right w hna)
  have hpow2 : 2 ^ (w * radixLen w n) = 2 * 2 ^ (w * radixLen w n - 1) := by
    have heq : w * radixLen w n = (w * radixLen w n - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) h2mul)).symm
    conv => lhs; rw [heq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hge2 : 2 ≤ 2 ^ (w * radixLen w n - 1) := by
    have h1 : 1 ≤ w * radixLen w n - 1 := Nat.le_sub_of_add_le h2mul
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
  have hn2 : n / 2 < 2 ^ (w * radixLen w n - 1) := by
    rw [hpow2, Nat.mul_comm 2] at hnlt
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hnlt
  have hqle : q ≤ 2 ^ (w * radixLen w n - 1) :=
    Nat.le_trans hq (Nat.le_trans (Nat.add_le_add_right hdiv 1) (Nat.succ_le_of_lt hn2))
  rw [hpow2, Nat.two_mul]
  exact Nat.lt_of_le_of_lt hqle (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))

theorem trimLen_le {w : Nat} (xs : List (BitVec w)) : ∀ n, trimLen xs n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold trimLen; split
    · exact Nat.le_trans (trimLen_le xs k) (Nat.le_succ k)
    · exact Nat.le_refl _

theorem limbsVal_trimLen {w : Nat} (xs : List (BitVec w)) :
    ∀ n, n ≤ xs.length → limbsVal (xs.take (trimLen xs n)) = limbsVal (xs.take n)
  | 0, _ => rfl
  | k + 1, hk => by
    unfold trimLen; split
    · rename_i heq
      simp only [beq_iff_eq] at heq
      have hhk : k < xs.length := Nat.lt_of_succ_le hk
      rw [limbsVal_trimLen xs k (Nat.le_of_lt hhk), limbsVal_take_succ hhk]
      have hxk : xs[k] = 0#w := by simpa [getElem!_pos xs k hhk] using heq
      simp [hxk]
    · rfl

theorem bv_shl_toNat_eq_mod_mul {w s : Nat} (x : BitVec w) (hs : s ≤ w) :
    (x <<< s).toNat = (x.toNat % 2 ^ (w - s)) * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hpow : 2 ^ (w - s) * 2 ^ s = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have hlt : (x.toNat % 2 ^ (w - s)) * 2 ^ s < 2 ^ w := by
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have hdm := (Nat.div_add_mod x.toNat (2 ^ (w - s))).symm
  conv => lhs; arg 1; arg 1; rw [hdm]
  rw [Nat.add_mul, Nat.mul_comm (2 ^ (w - s)), Nat.mul_assoc, hpow,
    Nat.mul_comm _ (2 ^ w), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem bv_shl_eq_zero_iff_mod_eq_zero {w s : Nat} (x : BitVec w) (hs : s ≤ w) :
    (x <<< s = 0#w) ↔ x.toNat % 2 ^ (w - s) = 0 := by
  constructor
  · intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [bv_shl_toNat_eq_mod_mul x hs, BitVec.toNat_zero] at h1
    exact (Nat.mul_eq_zero.mp h1).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos s))
  · intro h0
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_toNat_eq_mod_mul x hs, h0, Nat.zero_mul, BitVec.toNat_zero]

theorem bv_shl_or_carry {w bs : Nat} {x carry : BitVec w}
    (hbs : bs < w) (hc : carry.toNat < 2 ^ bs) :
    ((x <<< bs) ||| carry).toNat + 2 ^ w * (x >>> (w - bs)).toNat =
      x.toNat * 2 ^ bs + carry.toNat ∧
    (x >>> (w - bs)).toNat < 2 ^ bs := by
  have hpow : 2 ^ (w - bs) * 2 ^ bs = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hbs)]
  have hshr : (x >>> (w - bs)).toNat = x.toNat / 2 ^ (w - bs) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshl := bv_shl_toNat_eq_mod_mul x (Nat.le_of_lt hbs)
  have hor : ((x <<< bs) ||| carry).toNat = (x.toNat % 2 ^ (w - bs)) * 2 ^ bs + carry.toNat := by
    rw [BitVec.toNat_or, hshl,
      show (x.toNat % 2 ^ (w - bs)) * 2 ^ bs = (x.toNat % 2 ^ (w - bs)) <<< bs by
        rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hc, Nat.shiftLeft_eq]
  have hdivLt : x.toNat / 2 ^ (w - bs) < 2 ^ bs := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow]; exact x.isLt
  refine ⟨?_, hshr ▸ hdivLt⟩
  rw [hor, hshr]
  have hdm := (Nat.div_add_mod x.toNat (2 ^ (w - bs))).symm
  conv => rhs; arg 1; arg 1; rw [hdm]
  rw [Nat.add_mul, Nat.mul_comm (2 ^ (w - bs)), Nat.mul_assoc, hpow, Nat.mul_comm _ (2 ^ w)]
  ac_rfl

theorem bv_shr_combine_mul {w bs : Nat} (loW hiW : BitVec w) (hbs : bs < w) :
    ((loW >>> bs) ||| (hiW <<< (w - bs))).toNat * 2 ^ bs + loW.toNat % 2 ^ bs =
      loW.toNat + 2 ^ w * (hiW.toNat % 2 ^ bs) := by
  have hpow : 2 ^ (w - bs) * 2 ^ bs = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hbs)]
  have hlo : (loW >>> bs).toNat = loW.toNat / 2 ^ bs := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloLt : loW.toNat / 2 ^ bs < 2 ^ (w - bs) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]; exact loW.isLt
  have hhi : (hiW <<< (w - bs)).toNat = (hiW.toNat % 2 ^ bs) * 2 ^ (w - bs) := by
    have hsub : w - (w - bs) = bs := Nat.sub_sub_self (Nat.le_of_lt hbs)
    simpa [hsub] using bv_shl_toNat_eq_mod_mul hiW (Nat.sub_le w bs)
  have hor : ((loW >>> bs) ||| (hiW <<< (w - bs))).toNat =
      (hiW.toNat % 2 ^ bs) * 2 ^ (w - bs) + loW.toNat / 2 ^ bs := by
    rw [BitVec.toNat_or, Nat.or_comm, hhi, hlo,
      show (hiW.toNat % 2 ^ bs) * 2 ^ (w - bs) = (hiW.toNat % 2 ^ bs) <<< (w - bs) by
        rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hloLt, Nat.shiftLeft_eq]
  rw [hor, Nat.add_mul, Nat.mul_assoc, hpow, Nat.mul_comm _ (2 ^ w)]
  have hdm := Nat.div_add_mod loW.toNat (2 ^ bs)
  rw [Nat.mul_comm (2 ^ bs)] at hdm
  rw [Nat.add_assoc, hdm, Nat.add_comm]

theorem bv_and_lowMask_toNat {w hb : Nat} (x : BitVec w) (hhb : hb < w) :
    (x &&& ((1#w <<< hb) - 1#w)).toNat = x.toNat % 2 ^ hb := by
  have hwne : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le hb) hhb)
  have hpowLt : 2 ^ hb < 2 ^ w := Nat.pow_lt_pow_right (by decide) hhb
  have h1 : (1#w : BitVec w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hwne)]
  have hshl : (1#w <<< hb).toNat = 2 ^ hb := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpowLt]
  have hmask : ((1#w <<< hb) - 1#w).toNat = 2 ^ hb - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hshl, h1]; exact Nat.two_pow_pos hb)),
      hshl, h1]
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]

theorem bv_shr_and_one_ne_zero_iff {w hb : Nat} (x : BitVec w) (hhb : hb < w) :
    (((x >>> hb) &&& 1#w) ≠ 0#w) ↔ 2 ^ hb ≤ x.toNat % 2 ^ (hb + 1) := by
  have hwne : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le hb) hhb)
  have h1 : (1#w : BitVec w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hwne)]
  have hbit : ((x >>> hb) &&& 1#w).toNat = (x.toNat / 2 ^ hb) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1,
      Nat.and_one_is_mod]
  have hmod2 : (x.toNat / 2 ^ hb) % 2 = 1 ↔ 2 ^ hb ≤ x.toNat % 2 ^ (hb + 1) := by
    let P := 2 ^ hb
    have hP : 0 < P := Nat.two_pow_pos hb
    have h2P : 2 ^ (hb + 1) = P * 2 := Nat.pow_succ ..
    have hd1 := Nat.div_add_mod x.toNat P
    have hd2 := Nat.div_add_mod (x.toNat / P) 2
    have hm1 := Nat.mod_lt x.toNat hP
    have hrep : x.toNat =
        (P * 2) * (x.toNat / P / 2) + (P * ((x.toNat / P) % 2) + x.toNat % P) := by
      have hmul : P * (x.toNat / P) = P * (2 * (x.toNat / P / 2) + (x.toNat / P) % 2) := by
        rw [hd2]
      rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
      conv => lhs; rw [← hd1, hmul, Nat.add_assoc]
    have hlt2P : P * ((x.toNat / P) % 2) + x.toNat % P < P * 2 := by
      rcases Nat.mod_two_eq_zero_or_one (x.toNat / P) with h | h
      · rw [h, Nat.mul_zero, Nat.zero_add, Nat.mul_two]
        exact Nat.lt_of_lt_of_le hm1 (Nat.le_add_right P P)
      · rw [h, Nat.mul_one, Nat.mul_two]; exact Nat.add_lt_add_left hm1 P
    have hmodEq : x.toNat % 2 ^ (hb + 1) = P * ((x.toNat / P) % 2) + x.toNat % P := by
      conv => lhs; rw [h2P, hrep, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2P]
    rw [hmodEq]
    rcases Nat.mod_two_eq_zero_or_one (x.toNat / P) with h | h
    · dsimp only [P] at h hm1 hP ⊢
      rw [h, Nat.mul_zero, Nat.zero_add]
      exact ⟨fun h01 => absurd h01 (by decide), fun hle => absurd hm1 (Nat.not_lt.mpr hle)⟩
    · dsimp only [P] at h hm1 hP ⊢
      rw [h, Nat.mul_one]
      exact ⟨fun _ => Nat.le_add_right _ _, fun _ => rfl⟩
  rw [← hmod2]
  constructor
  · intro hne
    have hpos : ((x >>> hb) &&& 1#w).toNat ≠ 0 := fun h0 =>
      hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [hbit] at hpos
    exact (Nat.mod_two_eq_zero_or_one _).resolve_left hpos
  · intro h1eq h0
    have hto := congrArg BitVec.toNat h0
    rw [hbit, h1eq, BitVec.toNat_zero] at hto
    exact Nat.one_ne_zero hto

theorem bv_clz_bits_bounds {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    1 ≤ w - x.clz.toNat ∧ x.clz.toNat < w ∧
    2 ^ (w - x.clz.toNat - 1) ≤ x.toNat ∧ x.toNat < 2 ^ (w - x.clz.toNat) := by
  have hx0 : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq h0)
  have hlt : x.toNat.log2 < w := (Nat.log2_lt hx0).mpr x.isLt
  have hclz : x.clz.toNat = w - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]
    have hne : x ≠ 0 := hx
    simp only [hne, ↓reduceIte]
  have hsub : w - x.clz.toNat = x.toNat.log2 + 1 := by
    rw [hclz]; exact Nat.sub_sub_self (Nat.succ_le_of_lt hlt)
  have hclzLt : x.clz.toNat < w := by
    rw [hclz]; exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) (Nat.succ_pos _)
  rw [hsub, Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _, hclzLt, Nat.log2_self_le hx0, Nat.lt_log2_self⟩

theorem bitLen_bv_eq_sub_clz {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    limbBitLen x.toNat = w - x.clz.toNat := by
  obtain ⟨h1, _, hlo, hhi⟩ := bv_clz_bits_bounds hx
  exact bitLen_eq_of_bounds h1 hlo hhi

theorem bitLen_limbsVal_eq {w : Nat} {xs : List (BitVec w)} {n : Nat}
    (hn : 1 ≤ n) (hlen : xs.length = n)
    (htop : xs[n - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt hn Nat.zero_lt_one) hlen.symm) ≠ 0#w) :
    limbBitLen (limbsVal xs) =
      (n - 1) * w +
        (w - (xs[n - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt hn Nat.zero_lt_one)
          hlen.symm)).clz.toNat) := by
  have hval := limbsVal_split_last hn hlen
  have hlow := limbsVal_take_lt_two_pow xs (n - 1)
  obtain ⟨hb1, _, hlo, hhi⟩ := bv_clz_bits_bounds htop
  let bt := w - (xs[n - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt hn Nat.zero_lt_one)
    hlen.symm)).clz.toNat
  apply bitLen_eq_of_bounds (Nat.le_trans hb1 (Nat.le_add_left _ _))
  · rw [Nat.add_sub_assoc hb1, Nat.mul_comm (n - 1) w, Nat.pow_add, hval]
    have hm := Nat.mul_le_mul_left (2 ^ (w * (n - 1))) hlo
    exact Nat.le_trans hm (Nat.le_add_left _ _)
  · rw [show (n - 1) * w + bt = w * (n - 1) + bt by rw [Nat.mul_comm], Nat.pow_add, hval]
    have hm := Nat.mul_le_mul_left (2 ^ (w * (n - 1))) (Nat.succ_le_of_lt hhi)
    rw [Nat.mul_succ, Nat.add_comm] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlow _) hm

theorem bv64_shl_clz_interval {w : BitVec 64} (hw : w ≠ 0#64) :
    2 ^ 63 ≤ (w <<< (w.clz.toNat % 64)).toNat ∧
    (w <<< (w.clz.toNat % 64)).toNat = w.toNat * 2 ^ (64 - limbBitLen w.toNat) := by
  obtain ⟨hb1, hclzLt, hlo, hhi⟩ := bv_clz_bits_bounds hw
  have hbl := bitLen_bv_eq_sub_clz hw
  have hmod : w.clz.toNat % 64 = w.clz.toNat := Nat.mod_eq_of_lt hclzLt
  have hfit : w.toNat * 2 ^ w.clz.toNat < 2 ^ 64 := by
    have hm := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos w.clz.toNat)
    rwa [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hclzLt)] at hm
  have heq : (w <<< (w.clz.toNat % 64)).toNat = w.toNat * 2 ^ w.clz.toNat := by
    rw [hmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfit]
  have hge : 2 ^ 63 ≤ w.toNat * 2 ^ w.clz.toNat := by
    have hm := Nat.mul_le_mul_right (2 ^ w.clz.toNat) hlo
    have hexp : 64 - w.clz.toNat - 1 + w.clz.toNat = 63 := by
      rw [← Nat.sub_add_comm hb1, Nat.sub_add_cancel (Nat.le_of_lt hclzLt)]
    rwa [← Nat.pow_add, hexp] at hm
  rw [heq, hbl, Nat.sub_sub_self (Nat.le_of_lt hclzLt)]
  exact ⟨hge, rfl⟩

/-! ## 6. Byte Encoding Bridge -/

theorem int_toBytes_nat (k : Nat) (x : BitVec (8 * k)) :
    Int.toBytes k x.toInt = Int.toBytes k (x.toNat : Int) := by
  rw [← Int.toBytes_emod k x.toInt, ← Int.toBytes_emod k (x.toNat : Int)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_toNat_bmod]
  have h1 : (2 : Int) ^ (8 * k) = ((2 ^ (8 * k) : Nat) : Int) := by simp
  rw [h1, Int.bmod_emod]

/-! ## 7. Auto-Wired `grind` Registration (Active Automatically in `C0Grind`, Zero Double Opt-In) -/

attribute [grind hom]
  radixPow_zero radixPow_succ radixPow_add radixPow_two_pow
  evalRadix_nil evalRadix_cons evalRadix_singleton evalRadix_append evalRadix_snoc
  evalRadix_replicate_zero evalRadix_take_zero
  limbsVal_nil limbsVal_cons limbsVal_append limbsVal_snoc limbsVal_replicate_zero
  limbsVal_take_zero_eq limbsVal_eq_evalRadix
  limbsArg_nil limbsArg_cons limbsArg_eq_limbsVal
  arg_val_var arg_val_imm
  BitVec.truncate_eq_setWidth
  uint8_ofBitVec_toNat uint64_ofBitVec_toNat
  bitLen_zero radixLen_zero

attribute [grind hom_pred]
  limbsVal_lt_pow bitLen_lt_pow

attribute [scoped grind =]
  list_take_set_of_le list_drop_set_of_lt
  limbsVal_take_succ limbsVal_drop_cons
  evalRadix_take_succ evalRadix_drop_cons
  int_toBytes_nat

end LeanQbe.T.LimbGrind

end
