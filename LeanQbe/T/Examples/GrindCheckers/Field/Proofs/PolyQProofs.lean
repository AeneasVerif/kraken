/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64DriverProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proofs for Mode 1 `PolyQ` and Top-Level Entry `field_rat_eq_bytes`
(`GrindCheckers.Field.Proofs.PolyQProofs`)

Verifies `frat_pq_swap4_wp`, `frat_pq_add_slot_wp`, `frat_polyq_check_wp`, and the dual-mode
entry point `field_rat_eq_bytes_wp` (`framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. `pqRawSlots`, `pqTermsOfWords`, and `signed128Val` Algebraic Lemmas -/

public theorem pqTermsOfWords_eq_map_raw :
    ∀ (N : Nat) (xs : List (BitVec 64)),
      pqTermsOfWords N xs =
        (pqRawSlots N xs).map fun (m, s, lo, hi) => (m.toNat, signed128Val s lo hi)
  | 0, _ => rfl
  | n + 1, m :: s :: lo :: hi :: rest => by
    simp only [pqTermsOfWords, pqRawSlots, List.map_cons, pqTermsOfWords_eq_map_raw n rest]
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | _ + 1, [_, _] => rfl
  | _ + 1, [_, _, _] => rfl

public theorem pqTermsOfWords_perm_of_raw {N : Nat} {xs ys : List (BitVec 64)}
    (hp : (pqRawSlots N xs).Perm (pqRawSlots N ys)) :
    (pqTermsOfWords N xs).Perm (pqTermsOfWords N ys) := by
  rw [pqTermsOfWords_eq_map_raw, pqTermsOfWords_eq_map_raw]
  exact hp.map _

public theorem pqRawSlots_length :
    ∀ {N : Nat} {xs : List (BitVec 64)}, 4 * N ≤ xs.length → (pqRawSlots N xs).length = N
  | 0, _, _ => rfl
  | n + 1, m :: s :: lo :: hi :: rest, hN => by
    simp only [pqRawSlots, List.length_cons]
    rw [pqRawSlots_length (by simp at hN; omega)]
  | _ + 1, [], hN => by simp at hN
  | _ + 1, [_], hN => by simp at hN; omega
  | _ + 1, [_, _], hN => by simp at hN; omega
  | _ + 1, [_, _, _], hN => by simp at hN; omega

public theorem pqRawSlots_getElem! :
    ∀ {N : Nat} {xs : List (BitVec 64)} {r : Nat},
      4 * N ≤ xs.length → r < N →
      (pqRawSlots N xs)[r]! = (xs[4 * r]!, xs[4 * r + 1]!, xs[4 * r + 2]!, xs[4 * r + 3]!)
  | 0, _, _, _, hr => by omega
  | n + 1, m :: s :: lo :: hi :: rest, 0, _, _ => rfl
  | n + 1, m :: s :: lo :: hi :: rest, r + 1, hN, hr => by
    have hrest : 4 * n ≤ rest.length := by simp at hN; omega
    have ih := pqRawSlots_getElem! (N := n) (xs := rest) (r := r) hrest (by omega)
    have hidx (c : Nat) :
        (m :: s :: lo :: hi :: rest)[4 * (r + 1) + c]! = rest[4 * r + c]! := by
      rw [show 4 * (r + 1) + c = (4 * r + c) + 4 by omega]; rfl
    have h0 : (m :: s :: lo :: hi :: rest)[4 * (r + 1)]! = rest[4 * r]! := by
      simpa using hidx 0
    rw [show (pqRawSlots (n + 1) (m :: s :: lo :: hi :: rest))[r + 1]! =
        (pqRawSlots n rest)[r]! from rfl,
      ih, h0, hidx 1, hidx 2, hidx 3]
  | _ + 1, [], _, hN, _ => by simp at hN
  | _ + 1, [_], _, hN, _ => by simp at hN; omega
  | _ + 1, [_, _], _, hN, _ => by simp at hN; omega
  | _ + 1, [_, _, _], _, hN, _ => by simp at hN; omega

public theorem pqRawSlots_ext {N : Nat} {xs ys : List (BitVec 64)}
    (hx : 4 * N ≤ xs.length) (hy : 4 * N ≤ ys.length)
    (h : ∀ k < 4 * N, xs[k]! = ys[k]!) :
    pqRawSlots N xs = pqRawSlots N ys := by
  apply List.ext_getElem
  · rw [pqRawSlots_length hx, pqRawSlots_length hy]
  · intro r hr1 hr2
    have hrN : r < N := by rw [pqRawSlots_length hx] at hr1; exact hr1
    rw [← getElem!_pos _ r hr1, ← getElem!_pos _ r hr2,
      pqRawSlots_getElem! hx hrN, pqRawSlots_getElem! hy hrN,
      h (4 * r) (by omega), h (4 * r + 1) (by omega),
      h (4 * r + 2) (by omega), h (4 * r + 3) (by omega)]

public theorem pqRawSlots_snoc {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * (N + 1) ≤ xs.length) :
    pqRawSlots (N + 1) xs =
      pqRawSlots N xs ++ [(xs[4 * N]!, xs[4 * N + 1]!, xs[4 * N + 2]!, xs[4 * N + 3]!)] := by
  have hl1 : (pqRawSlots (N + 1) xs).length = N + 1 := pqRawSlots_length hN
  have hl2 : (pqRawSlots N xs ++
      [(xs[4 * N]!, xs[4 * N + 1]!, xs[4 * N + 2]!, xs[4 * N + 3]!)]).length = N + 1 := by
    rw [List.length_append, pqRawSlots_length (by omega)]; rfl
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro r hr1 hr2
  have hrN1 : r < N + 1 := by omega
  rw [← getElem!_pos _ r hr1, ← getElem!_pos _ r hr2, pqRawSlots_getElem! hN hrN1]
  by_cases hlt : r < N
  · have hlenN : (pqRawSlots N xs).length = N := pqRawSlots_length (by omega)
    rw [getElem!_pos _ r hr2, List.getElem_append_left (by omega),
      ← getElem!_pos (pqRawSlots N xs) r (by omega),
      pqRawSlots_getElem! (by omega) hlt]
  · have hrEq : r = N := by omega
    subst hrEq
    have hlenN : (pqRawSlots r xs).length = r := pqRawSlots_length (by omega)
    rw [getElem!_pos _ r hr2, List.getElem_append_right (by omega)]
    simp only [hlenN, Nat.sub_self]; rfl

public theorem pqTermsOfWords_snoc {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * (N + 1) ≤ xs.length) :
    pqTermsOfWords (N + 1) xs =
      pqTermsOfWords N xs ++
        [(xs[4 * N]!.toNat, signed128Val xs[4 * N + 1]! xs[4 * N + 2]! xs[4 * N + 3]!)] := by
  rw [pqTermsOfWords_eq_map_raw, pqRawSlots_snoc hN, List.map_append,
    ← pqTermsOfWords_eq_map_raw, List.map_singleton]

public theorem pqTermsOfWords_length {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * N ≤ xs.length) : (pqTermsOfWords N xs).length = N := by
  rw [pqTermsOfWords_eq_map_raw, List.length_map, pqRawSlots_length hN]

public theorem pqTermsOfWords_getElem! {N r : Nat} {xs : List (BitVec 64)}
    (hN : 4 * N ≤ xs.length) (hr : r < N) :
    (pqTermsOfWords N xs)[r]! =
      (xs[4 * r]!.toNat, signed128Val xs[4 * r + 1]! xs[4 * r + 2]! xs[4 * r + 3]!) := by
  have hlenR : (pqRawSlots N xs).length = N := pqRawSlots_length hN
  rw [pqTermsOfWords_eq_map_raw,
    getElem!_pos _ r (by rw [List.length_map, hlenR]; exact hr),
    List.getElem_map, ← getElem!_pos (pqRawSlots N xs) r (by omega),
    pqRawSlots_getElem! hN hr]

private theorem list_set_head_perm {α : Type} [Inhabited α] (x : α) :
    ∀ (xs : List α) (k : Nat) (_hk : k < xs.length),
      (xs[k]! :: (xs.set k x)).Perm (x :: xs)
  | [], _, hk => nomatch hk
  | y :: ys, 0, _ => by
    change (y :: x :: ys).Perm (x :: y :: ys)
    exact List.Perm.swap x y ys
  | y :: ys, k + 1, hk => by
    have hk' : k < ys.length := by simp at hk; exact hk
    have ih := list_set_head_perm x ys k hk'
    change (ys[k]! :: y :: (ys.set k x)).Perm (x :: y :: ys)
    exact (List.Perm.swap y ys[k]! _).trans
      ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))

private theorem list_set_swap_perm {α : Type} [Inhabited α] :
    ∀ (L : List α) (i j : Nat) (_hi : i < L.length) (_hj : j < L.length),
      ((L.set i L[j]!).set j L[i]!).Perm L
  | [], _, _, hi, _ => nomatch hi
  | x :: xs, 0, 0, _, _ => List.Perm.refl _
  | x :: xs, 0, j + 1, _, hj => by
    have hj' : j < xs.length := by simp at hj; exact hj
    exact list_set_head_perm x xs j hj'
  | x :: xs, i + 1, 0, hi, _ => by
    have hi' : i < xs.length := by simp at hi; exact hi
    rw [List.set_comm _ _ (by omega)]
    exact list_set_head_perm x xs i hi'
  | x :: xs, i + 1, j + 1, hi, hj => by
    have hi' : i < xs.length := by simp at hi; exact hi
    have hj' : j < xs.length := by simp at hj; exact hj
    exact List.Perm.cons x (list_set_swap_perm xs i j hi' hj')

private def pqSwapWord (xs : List (BitVec 64)) (i j k : Nat) : List (BitVec 64) :=
  (xs.set (4 * i + k) xs[4 * j + k]!).set (4 * j + k) xs[4 * i + k]!

private def pqSwapPrefix : Nat → List (BitVec 64) → Nat → Nat → List (BitVec 64)
  | 0, xs, _, _ => xs
  | k + 1, xs, i, j => pqSwapWord (pqSwapPrefix k xs i j) i j k

private theorem pqSwapPrefix_length :
    ∀ (k : Nat) (xs : List (BitVec 64)) (i j : Nat),
      (pqSwapPrefix k xs i j).length = xs.length
  | 0, _, _, _ => rfl
  | k + 1, xs, i, j => by
    simp [pqSwapPrefix, pqSwapWord, pqSwapPrefix_length k xs i j]

private theorem pqSwapPrefix_untouched :
    ∀ (k : Nat) (xs : List (BitVec 64)) (i j idx : Nat),
      idx < xs.length →
      (∀ c < k, idx ≠ 4 * i + c ∧ idx ≠ 4 * j + c) →
      (pqSwapPrefix k xs i j)[idx]! = xs[idx]!
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, xs, i, j, idx, hlt, hne => by
    have hlen := pqSwapPrefix_length k xs i j
    have hne_k := hne k (by omega)
    simp only [pqSwapPrefix, pqSwapWord]
    rw [getElem!_pos _ idx (by rw [List.length_set, List.length_set]; omega),
      List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      ← getElem!_pos _ idx (by omega)]
    exact pqSwapPrefix_untouched k xs i j idx hlt (fun c hc => hne c (by omega))

private theorem pqSwapPrefix_slot_eq {xs : List (BitVec 64)} {N i j : Nat}
    (hN : 4 * N ≤ xs.length) (hi : i < N) (hj : j < N) :
    pqRawSlots N (pqSwapPrefix 4 xs i j) =
      ((pqRawSlots N xs).set i (pqRawSlots N xs)[j]!).set j (pqRawSlots N xs)[i]! := by
  have hlenS : (pqSwapPrefix 4 xs i j).length = xs.length := pqSwapPrefix_length 4 xs i j
  have hword : ∀ c < 4,
      (pqSwapPrefix 4 xs i j)[4 * i + c]! = xs[4 * j + c]! ∧
      (pqSwapPrefix 4 xs i j)[4 * j + c]! = xs[4 * i + c]! := by
    intro c hc
    have hstep_c :
        (pqSwapPrefix (c + 1) xs i j)[4 * i + c]! = xs[4 * j + c]! ∧
        (pqSwapPrefix (c + 1) xs i j)[4 * j + c]! = xs[4 * i + c]! := by
      have hi_pre := pqSwapPrefix_untouched c xs i j (4 * i + c) (by omega)
        (fun c' hc' => ⟨by omega, by omega⟩)
      have hj_pre := pqSwapPrefix_untouched c xs i j (4 * j + c) (by omega)
        (fun c' hc' => ⟨by omega, by omega⟩)
      have hl_c := pqSwapPrefix_length c xs i j
      simp only [pqSwapPrefix, pqSwapWord, hi_pre, hj_pre]
      by_cases hij : i = j
      · subst hij
        rw [getElem!_pos _ (4 * i + c) (by rw [List.length_set, List.length_set]; omega),
          List.getElem_set_self]
        exact ⟨rfl, rfl⟩
      · constructor
        · rw [getElem!_pos _ (4 * i + c) (by rw [List.length_set, List.length_set]; omega),
            List.getElem_set_ne (by omega), List.getElem_set_self]
        · rw [getElem!_pos _ (4 * j + c) (by rw [List.length_set, List.length_set]; omega),
            List.getElem_set_self]
    have hpres_after : ∀ m, c + 1 ≤ m → m ≤ 4 →
        (pqSwapPrefix m xs i j)[4 * i + c]! = (pqSwapPrefix (c + 1) xs i j)[4 * i + c]! ∧
        (pqSwapPrefix m xs i j)[4 * j + c]! = (pqSwapPrefix (c + 1) xs i j)[4 * j + c]! := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases heq : c = m
        · subst heq; exact ⟨rfl, rfl⟩
        · have ihm := ih (by omega) (by omega)
          have hlm := pqSwapPrefix_length m xs i j
          simp only [pqSwapPrefix, pqSwapWord]
          constructor
          · rw [getElem!_pos _ (4 * i + c) (by rw [List.length_set, List.length_set]; omega),
              List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              ← getElem!_pos (pqSwapPrefix m xs i j) (4 * i + c) (by omega)]
            exact ihm.1
          · rw [getElem!_pos _ (4 * j + c) (by rw [List.length_set, List.length_set]; omega),
              List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              ← getElem!_pos (pqSwapPrefix m xs i j) (4 * j + c) (by omega)]
            exact ihm.2
    have h4 := hpres_after 4 (by omega) (Nat.le_refl 4)
    exact ⟨h4.1.trans hstep_c.1, h4.2.trans hstep_c.2⟩
  apply List.ext_getElem
  · rw [pqRawSlots_length (by omega), List.length_set, List.length_set, pqRawSlots_length hN]
  · intro r hr1 _
    have hrN : r < N := by rw [pqRawSlots_length (by omega)] at hr1; exact hr1
    rw [← getElem!_pos _ r hr1, pqRawSlots_getElem! (by omega) hrN]
    by_cases hrj : r = j
    · subst hrj
      have h0 : (pqSwapPrefix 4 xs i r)[4 * r]! = xs[4 * i]! := by
        simpa only [Nat.add_zero] using (hword 0 (by decide)).2
      rw [List.getElem_set_self, pqRawSlots_getElem! hN hi,
        h0, (hword 1 (by decide)).2, (hword 2 (by decide)).2, (hword 3 (by decide)).2]
    · rw [List.getElem_set_ne (by omega)]
      by_cases hri : r = i
      · subst hri
        have h0 : (pqSwapPrefix 4 xs r j)[4 * r]! = xs[4 * j]! := by
          simpa only [Nat.add_zero] using (hword 0 (by decide)).1
        rw [List.getElem_set_self, pqRawSlots_getElem! hN hj,
          h0, (hword 1 (by decide)).1, (hword 2 (by decide)).1, (hword 3 (by decide)).1]
      · rw [List.getElem_set_ne (by omega),
          ← getElem!_pos _ r (by rw [pqRawSlots_length hN]; exact hrN),
          pqRawSlots_getElem! hN hrN]
        have hu (c : Nat) (hc : c < 4) :
            (pqSwapPrefix 4 xs i j)[4 * r + c]! = xs[4 * r + c]! :=
          pqSwapPrefix_untouched 4 xs i j (4 * r + c) (by omega)
            (fun c' hc' => ⟨by omega, by omega⟩)
        have hu0 : (pqSwapPrefix 4 xs i j)[4 * r]! = xs[4 * r]! := by
          simpa only [Nat.add_zero] using hu 0 (by decide)
        rw [hu0, hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]

/-- Exact signed-magnitude characterization of `signed128Val` for `s ∈ {0, 1}`. -/
public theorem signed128Val_eq_mag {s lo hi : BitVec 64} (hs : s = 0#64 ∨ s = 1#64) :
    signed128Val s lo hi =
      if s = 0#64 then ((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int)
      else -((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int) := by
  unfold signed128Val
  by_cases hz : (lo = 0#64 && hi = 0#64) = true
  · obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp hz
    rw [decide_eq_true_iff.mp hlo, decide_eq_true_iff.mp hhi]
    rcases hs with rfl | rfl <;> rfl
  · simp [hz]

public theorem signed128Val_norm_sign {s lo hi : BitVec 64} (hs : s = 0#64 ∨ s = 1#64) :
    let s' := if lo = 0#64 && hi = 0#64 then 0#64 else s
    (s' = 0#64 ∨ s' = 1#64) ∧
    signed128Val s' lo hi =
      if s = 0#64 then ((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int)
      else -((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int) := by
  dsimp only
  by_cases hz : (lo = 0#64 && hi = 0#64) = true
  · refine ⟨by rw [ite_eq_left hz]; exact Or.inl rfl, ?_⟩
    rw [ite_eq_left hz, ← signed128Val_eq_mag hs]
    unfold signed128Val; simp [hz]
  · rw [ite_eq_right hz]
    exact ⟨hs, signed128Val_eq_mag hs⟩

/-! ## 2. `frat_pq_swap4_wp` -/

public theorem frat_pq_swap4_wp (Γ : Env) :
    ∀ xs m Q X, fratPqSwap4Spec xs m Q X →
      Func.wp Γ frat_pq_swap4.body xs m Q X := by
  rintro ⟨basePtr, i, j, ⟨⟩⟩ m Q X ⟨xs, N, R, hN, hi, hj, hm, hQ⟩
  have hxsMax : xs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  dsimp only [Func.wp, frat_pq_swap4, frat_pq_swap4_body]
  t_wp_unfold
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop :=
    fun rem ⟨k, ⟨⟩⟩ mL =>
      rem = 4 - k.toNat ∧ k.toNat ≤ 4 ∧
      (array64 basePtr (pqSwapPrefix k.toNat xs i.toNat j.toNat) ⋆ R) mL
  refine wp_loop_group Inv ?_ ?_
  · rintro Jloop rem ⟨k, ⟨⟩⟩ mL hIH ⟨_, hkLe, hmL⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro hkLtB
      dsimp only [Arg.val, CmpOp.evalBits] at hkLtB
      have hkLt : k.toNat < 4 := of_decide_eq_true hkLtB
      have hxsCL : (pqSwapPrefix k.toNat xs i.toNat j.toNat).length = xs.length :=
        pqSwapPrefix_length k.toNat xs i.toNat j.toNat
      have hpAddr : (basePtr + (32 : BitVec 64) * i) + k * (8 : BitVec 64) =
          basePtr + BitVec.ofNat 64 (8 * (4 * i.toNat + k.toNat)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [show BitVec.toNat (32 : BitVec 64) = 32 from rfl,
          show BitVec.toNat (8 : BitVec 64) = 8 from rfl]
        congr 1; omega
      have hqAddr : (basePtr + (32 : BitVec 64) * j) + k * (8 : BitVec 64) =
          basePtr + BitVec.ofNat 64 (8 * (4 * j.toNat + k.toNat)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [show BitVec.toNat (32 : BitVec 64) = 32 from rfl,
          show BitVec.toNat (8 : BitVec 64) = 8 from rfl]
        congr 1; omega
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 4 * i.toNat + k.toNat)
        (by dsimp only [Arg.val]; exact hpAddr) (by omega) hmL ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 4 * j.toNat + k.toNat)
        (by dsimp only [Arg.val]; exact hqAddr) (by omega) hmL ?_
      refine wp_store_array64 (i := 4 * i.toNat + k.toNat)
        (by dsimp only [Arg.val]; exact hpAddr) (by omega) hmL ?_
      intro m1 hm1
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 4 * j.toNat + k.toNat)
        (by dsimp only [Arg.val]; exact hqAddr) (by rw [List.length_set]; omega) hm1 ?_
      intro m2 hm2
      refine wp_step_add_i64 ?_; rw [wp_jump]
      dsimp only [vals, Arg.val] at hm2 ⊢
      have hk1N : (k + 1#64).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hstepEq :
          (((pqSwapPrefix k.toNat xs i.toNat j.toNat).set (4 * i.toNat + k.toNat)
              ((pqSwapPrefix k.toNat xs i.toNat j.toNat)[4 * j.toNat + k.toNat]'(by omega))).set
            (4 * j.toNat + k.toNat)
              ((pqSwapPrefix k.toNat xs i.toNat j.toNat)[4 * i.toNat + k.toNat]'(by omega))) =
          pqSwapPrefix (k + 1#64).toNat xs i.toNat j.toNat := by
        rw [hk1N]; dsimp only [pqSwapPrefix, pqSwapWord]
        rw [getElem!_pos _ (4 * j.toNat + k.toNat) (by omega),
          getElem!_pos _ (4 * i.toNat + k.toNat) (by omega)]
      rw [hstepEq] at hm2
      exact hIH (4 - (k + 1#64).toNat) (k + 1#64, ()) m2 (by omega) ⟨rfl, by omega, hm2⟩
    · intro hkGeB
      dsimp only [Arg.val, CmpOp.evalBits] at hkGeB
      have hk4 : k.toNat = 4 := by
        have h := of_decide_eq_false hkGeB
        change ¬ (k.toNat < 4) at h; omega
      rw [wp_ret]
      rw [hk4] at hmL
      refine hQ (pqSwapPrefix 4 xs i.toNat j.toNat) mL
        (pqSwapPrefix_length 4 xs i.toNat j.toNat) ?_ hmL
      rw [pqSwapPrefix_slot_eq hN hi hj]
      exact list_set_swap_perm _ i.toNat j.toNat
        (by rw [pqRawSlots_length hN]; exact hi)
        (by rw [pqRawSlots_length hN]; exact hj)
  · intro Jloop hJloop
    rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJloop 4 (0#64, ()) m ⟨rfl, by decide, hm⟩

/-! ## 3. `frat_pq_add_slot_wp` -/

private theorem addc2_symbolic {B a0 a1 b0 b1 s0 s1 : Nat} {c1 : Bool}
    (h1 : c1.toNat * B + s0 = a0 + b0 + 0)
    (h2 : 0 * B + s1 = a1 + b1 + c1.toNat) :
    s0 + B * s1 = (a0 + B * a1) + (b0 + B * b1) := by
  rw [Nat.zero_mul, Nat.zero_add] at h2
  rw [h2, Nat.mul_add, Nat.mul_add]
  cases c1 with
  | false =>
    rw [Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at h1
    rw [Bool.toNat_false, Nat.mul_zero]
    omega
  | true =>
    rw [Bool.toNat_true, Nat.one_mul] at h1
    rw [Bool.toNat_true, Nat.mul_one]
    omega

private theorem addc128_val {lo1 hi1 lo2 hi2 lo hi : BitVec 64} {c1 : Bool}
    (h1 : c1.toNat * 2 ^ 64 + lo.toNat = lo1.toNat + lo2.toNat + (false : Bool).toNat)
    (h2 : (false : Bool).toNat * 2 ^ 64 + hi.toNat = hi1.toNat + hi2.toNat + c1.toNat) :
    lo.toNat + 2 ^ 64 * hi.toNat =
      (lo1.toNat + 2 ^ 64 * hi1.toNat) + (lo2.toNat + 2 ^ 64 * hi2.toNat) :=
  addc2_symbolic h1 h2

private theorem subb2_symbolic {B a0 a1 b0 b1 d0 d1 : Nat} {w0 w1 : Bool}
    (hd0 : d0 < B) (hd1 : d1 < B)
    (hle : b0 + B * b1 ≤ a0 + B * a1)
    (h1 : d0 + b0 + 0 = a0 + w0.toNat * B)
    (h2 : d1 + b1 + w0.toNat = a1 + w1.toNat * B) :
    d0 + B * d1 = (a0 + B * a1) - (b0 + B * b1) := by
  have hD : d0 + B * d1 < B * B := by
    calc d0 + B * d1 < B + B * d1 := Nat.add_lt_add_right hd0 _
      _ = B * (d1 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ B * B := Nat.mul_le_mul_left B hd1
  have h2B : B * (d1 + b1 + w0.toNat) = B * (a1 + w1.toNat * B) := congrArg (B * ·) h2
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2B
  cases w0 with
  | false =>
    cases w1 with
    | false =>
      rw [Bool.toNat_false, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h1
      rw [Bool.toNat_false, Nat.mul_zero, Nat.add_zero,
        Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h2B
      omega
    | true =>
      rw [Bool.toNat_false, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h1
      rw [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.add_zero,
        Nat.one_mul] at h2B
      omega
  | true =>
    cases w1 with
    | false =>
      rw [Bool.toNat_true, Nat.one_mul, Nat.add_zero] at h1
      rw [Bool.toNat_true, Bool.toNat_false, Nat.mul_one,
        Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h2B
      omega
    | true =>
      rw [Bool.toNat_true, Nat.one_mul, Nat.add_zero] at h1
      rw [Bool.toNat_true, Nat.mul_one, Nat.one_mul] at h2B
      omega

private theorem subb128_val {loA hiA loB hiB vlo vhi : BitVec 64} {b1 b2 : Bool}
    (hle : loB.toNat + 2 ^ 64 * hiB.toNat ≤ loA.toNat + 2 ^ 64 * hiA.toNat)
    (h1 : vlo.toNat + loB.toNat + (false : Bool).toNat = loA.toNat + b1.toNat * 2 ^ 64)
    (h2 : vhi.toNat + hiB.toNat + b1.toNat = hiA.toNat + b2.toNat * 2 ^ 64) :
    vlo.toNat + 2 ^ 64 * vhi.toNat =
      (loA.toNat + 2 ^ 64 * hiA.toNat) - (loB.toNat + 2 ^ 64 * hiB.toNat) :=
  subb2_symbolic vlo.isLt vhi.isLt hle h1 h2

public theorem frat_pq_add_slot_wp (Γ : Env) :
    ∀ xs m Q X, fratPqAddSlotSpec xs m Q X →
      Func.wp Γ frat_pq_add_slot.body xs m Q X := by
  rintro ⟨accPtr, termPtr, ⟨⟩⟩ m Q X ⟨accXs, termXs, R, haccL, htermL, hs1_01, hs2_01, hm, hQ⟩
  have hmTerm : (array64 termPtr termXs ⋆ (array64 accPtr accXs ⋆ R)) m := by framecalc using hm
  have hmAcc : (array64 accPtr accXs ⋆ (array64 termPtr termXs ⋆ R)) m := by framecalc using hm
  dsimp only [Func.wp, frat_pq_add_slot, frat_pq_add_slot_body]
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmAcc ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmAcc ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hmAcc ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmTerm ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmTerm ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hmTerm ?_
  have ha1 : accXs[1]'(by omega) = accXs[1]! := (getElem!_pos accXs 1 (by omega)).symm
  have ha2 : accXs[2]'(by omega) = accXs[2]! := (getElem!_pos accXs 2 (by omega)).symm
  have ha3 : accXs[3]'(by omega) = accXs[3]! := (getElem!_pos accXs 3 (by omega)).symm
  have ht1 : termXs[1]'(by omega) = termXs[1]! := (getElem!_pos termXs 1 (by omega)).symm
  have ht2 : termXs[2]'(by omega) = termXs[2]! := (getElem!_pos termXs 2 (by omega)).symm
  have ht3 : termXs[3]'(by omega) = termXs[3]! := (getElem!_pos termXs 3 (by omega)).symm
  let s1 := accXs[1]'(by omega)
  let lo1 := accXs[2]'(by omega)
  let hi1 := accXs[3]'(by omega)
  let s2 := termXs[1]'(by omega)
  let lo2 := termXs[2]'(by omega)
  let hi2 := termXs[3]'(by omega)
  have hs1' : s1 = 0#64 ∨ s1 = 1#64 := by dsimp [s1]; rwa [ha1]
  have hs2' : s2 = 0#64 ∨ s2 = 1#64 := by dsimp [s2]; rwa [ht1]
  have hStoreAcc : ∀ (sv vlo vhi : BitVec 64) (mS : Mem 64),
      (sv = 0#64 ∨ sv = 1#64) →
      signed128Val sv vlo vhi = signed128Val s1 lo1 hi1 + signed128Val s2 lo2 hi2 →
      (array64 accPtr (accXs.set 1 sv) ⋆ (array64 termPtr termXs ⋆ R)) mS →
      ∀ (eTail : Expr Val Cont [i64]),
      eTail = (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p5 =>
               Expr.let_ (op2 (.add i64) (Arg.var accPtr) (Arg.var p5.fst)) fun p6 =>
               Expr.store (Arg.var (t := i64) vlo) (Arg.var p6.fst)
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p7 =>
                  Expr.let_ (op2 (.add i64) (Arg.var accPtr) (Arg.var p7.fst)) fun p8 =>
                  Expr.store (Arg.var (t := i64) vhi) (Arg.var p8.fst)
                    (Expr.ret (Arg.imm 1#64, ())))) →
      wp Γ Q X eTail mS := by
    intro sv vlo vhi mS hsv01 hvalEq hmS eTail heTail
    subst heTail
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 2)
      (by dsimp [Arg.val]) (by rw [List.length_set]; omega) hmS ?_
    intro mS2 hmS2
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 3)
      (by dsimp [Arg.val]) (by simp [List.length_set]; omega) hmS2 ?_
    intro mS3 hmS3
    rw [wp_ret]
    dsimp only [Arg.val] at hmS3
    let acc' := ((accXs.set 1 sv).set 2 vlo).set 3 vhi
    have hlen' : acc'.length = accXs.length := by simp [acc']
    have hg0 : acc'[0]! = accXs[0]! := by
      dsimp [acc']
      rw [getElem!_pos _ 0 (by simp; omega), getElem!_pos accXs 0 (by omega),
        List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
        List.getElem_set_ne (by decide)]
    have hg1 : acc'[1]! = sv := by
      dsimp [acc']
      rw [getElem!_pos _ 1 (by simp; omega), List.getElem_set_ne (by decide),
        List.getElem_set_ne (by decide), List.getElem_set_self]
    have hg2 : acc'[2]! = vlo := by
      dsimp [acc']
      rw [getElem!_pos _ 2 (by simp; omega), List.getElem_set_ne (by decide), List.getElem_set_self]
    have hg3 : acc'[3]! = vhi := by
      dsimp [acc']
      rw [getElem!_pos _ 3 (by simp; omega), List.getElem_set_self]
    refine hQ 1#64 acc' mS3 hlen' (Or.inr rfl) (fun _ => ⟨hg0, ?_, ?_⟩)
      (by dsimp [acc']; framecalc using hmS3)
    · rw [hg1]; exact hsv01
    · rw [hg1, hg2, hg3, hvalEq]; dsimp [s1, lo1, hi1, s2, lo2, hi2]
      rw [ha1, ha2, ha3, ht1, ht2, ht3]
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · -- s1 == s2
    intro hsEqB
    dsimp only [Arg.val, CmpOp.evalBits] at hsEqB
    have hsEq : s1 = s2 := of_decide_eq_true hsEqB
    refine wp_addc _ _ _ _ fun lo c1 hadd1 => ?_
    refine wp_addc _ _ _ _ fun hi c2 hadd2 => ?_
    dsimp only [Arg.val] at hadd1 hadd2
    rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hQ 0#64 accXs m rfl (Or.inl rfl) (fun h => nomatch h) hm
    · intro hc2F
      dsimp only [Arg.val] at hc2F
      subst hc2F
      have hsum : lo.toNat + 2 ^ 64 * hi.toNat =
          (lo1.toNat + 2 ^ 64 * hi1.toNat) + (lo2.toNat + 2 ^ 64 * hi2.toNat) :=
        addc128_val hadd1 hadd2
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
      dsimp only
      have hAfterS : ∀ sv : BitVec 64,
          sv = (if lo = 0#64 && hi = 0#64 then 0#64 else s1) → Jsign (sv, ()) m := by
        intro sv hsv
        apply hJsign (sv, ()) m
        refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmAcc ?_
        intro m1 hm1
        dsimp only [Arg.val] at hm1
        have hnorm := signed128Val_norm_sign (lo := lo) (hi := hi) hs1'
        dsimp only at hnorm
        rw [← hsv] at hnorm
        refine hStoreAcc sv lo hi m1 hnorm.1 ?_ hm1 _ (by simp only [op2_eq_mk]; rfl)
        rw [hnorm.2, signed128Val_eq_mag hs1', ← hsEq, signed128Val_eq_mag hs1']
        change (if s1 = 0#64 then ((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int)
                else -((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int)) = _
        rw [hsum]
        rcases hs1' with h0 | h1
        · simp [h0]
        · simp [h1]; omega
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro hlo0B
        dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
        have hlo0 : lo = 0#64 := of_decide_eq_true hlo0B
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hhi0B
          dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
          have hhi0 : hi = 0#64 := of_decide_eq_true hhi0B
          rw [wp_jump]; exact hAfterS 0#64 (by simp [hlo0, hhi0])
        · intro hhiNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hhiNzB
          have hhiNz : hi ≠ 0#64 := of_decide_eq_false hhiNzB
          rw [wp_jump]; exact hAfterS s1 (by simp [hhiNz])
      · intro hloNzB
        dsimp only [Arg.val, CmpOp.evalBits] at hloNzB
        have hloNz : lo ≠ 0#64 := of_decide_eq_false hloNzB
        rw [wp_jump]; exact hAfterS s1 (by simp [hloNz])
  · -- s1 != s2
    intro hsNeB
    dsimp only [Arg.val, CmpOp.evalBits] at hsNeB
    have hsNe : s1 ≠ s2 := of_decide_eq_false hsNeB
    intro ⟨Jge, ⟨⟩⟩ ⟨hJge, _⟩
    dsimp only
    let mag1 := lo1.toNat + 2 ^ 64 * hi1.toNat
    let mag2 := lo2.toNat + 2 ^ 64 * hi2.toNat
    have hAfterGe : ∀ ge12 : Bool,
        (ge12 = true → mag2 ≤ mag1) →
        (ge12 = false → mag1 < mag2) →
        Jge (ge12, ()) m := by
      intro ge12 hgeT hgeF
      apply hJge (ge12, ()) m
      intro ⟨Jsub, ⟨⟩⟩ ⟨hJsub, _⟩
      dsimp only
      rw [wp_jnz]; constructor
      · -- ge12 = true (`mag2 <= mag1`)
        intro hge
        dsimp only [Arg.val] at hge
        have hle12 : mag2 ≤ mag1 := hgeT hge
        refine wp_subb _ _ _ _ fun vlo b1 hsub1 => ?_
        refine wp_subb _ _ _ _ fun vhi b2 hsub2 => ?_
        dsimp only [Arg.val] at hsub1 hsub2
        have hdiff : vlo.toNat + 2 ^ 64 * vhi.toNat = mag1 - mag2 :=
          subb128_val hle12 hsub1 hsub2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
        dsimp only
        have hAfterS1 : ∀ sv : BitVec 64,
            sv = (if vlo = 0#64 && vhi = 0#64 then 0#64 else s1) → Jsign (sv, ()) m := by
          intro sv hsv
          apply hJsign (sv, ()) m
          refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmAcc ?_
          intro m1 hm1
          rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
          apply hJsub _ m1
          have hnorm := signed128Val_norm_sign (lo := vlo) (hi := vhi) hs1'
          dsimp only at hnorm; rw [← hsv] at hnorm
          refine hStoreAcc sv vlo vhi m1 hnorm.1 ?_ hm1 _ (by simp only [op2_eq_mk]; rfl)
          rw [hnorm.2, signed128Val_eq_mag hs1', signed128Val_eq_mag hs2']
          change (if s1 = 0#64 then ((vlo.toNat + 2 ^ 64 * vhi.toNat : Nat) : Int)
                  else -((vlo.toNat + 2 ^ 64 * vhi.toNat : Nat) : Int)) =
            (if s1 = 0#64 then (mag1 : Int) else -(mag1 : Int)) +
            (if s2 = 0#64 then (mag2 : Int) else -(mag2 : Int))
          rw [hdiff]
          rcases hs1' with h1 | h1 <;> rcases hs2' with h2 | h2
          · exact absurd (h1.trans h2.symm) hsNe
          · simp only [h1, h2, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega
          · simp only [h1, h2, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega
          · exact absurd (h1.trans h2.symm) hsNe
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hlo0B
          dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
          have hlo0 : vlo = 0#64 := of_decide_eq_true hlo0B
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro hhi0B
            dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
            have hhi0 : vhi = 0#64 := of_decide_eq_true hhi0B
            rw [wp_jump]; exact hAfterS1 0#64 (by simp [hlo0, hhi0])
          · intro hhiNzB
            dsimp only [Arg.val, CmpOp.evalBits] at hhiNzB
            rw [wp_jump]
            exact hAfterS1 s1 (by simp [show vhi ≠ 0#64 from of_decide_eq_false hhiNzB])
        · intro hloNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hloNzB
          rw [wp_jump]; exact hAfterS1 s1 (by simp [show vlo ≠ 0#64 from of_decide_eq_false hloNzB])
      · -- ge12 = false (`mag1 < mag2`)
        intro hnge
        dsimp only [Arg.val] at hnge
        have hlt12 : mag1 < mag2 := hgeF hnge
        have hle21 : mag1 ≤ mag2 := Nat.le_of_lt hlt12
        refine wp_subb _ _ _ _ fun vlo b1 hsub1 => ?_
        refine wp_subb _ _ _ _ fun vhi b2 hsub2 => ?_
        dsimp only [Arg.val] at hsub1 hsub2
        have hdiff : vlo.toNat + 2 ^ 64 * vhi.toNat = mag2 - mag1 :=
          subb128_val hle21 hsub1 hsub2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
        dsimp only
        have hAfterS2 : ∀ sv : BitVec 64,
            sv = (if vlo = 0#64 && vhi = 0#64 then 0#64 else s2) → Jsign (sv, ()) m := by
          intro sv hsv
          apply hJsign (sv, ()) m
          refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmAcc ?_
          intro m1 hm1
          rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢
          apply hJsub _ m1
          have hnorm := signed128Val_norm_sign (lo := vlo) (hi := vhi) hs2'
          dsimp only at hnorm; rw [← hsv] at hnorm
          refine hStoreAcc sv vlo vhi m1 hnorm.1 ?_ hm1 _ (by simp only [op2_eq_mk]; rfl)
          rw [hnorm.2, signed128Val_eq_mag hs1', signed128Val_eq_mag hs2']
          change (if s2 = 0#64 then ((vlo.toNat + 2 ^ 64 * vhi.toNat : Nat) : Int)
                  else -((vlo.toNat + 2 ^ 64 * vhi.toNat : Nat) : Int)) =
            (if s1 = 0#64 then (mag1 : Int) else -(mag1 : Int)) +
            (if s2 = 0#64 then (mag2 : Int) else -(mag2 : Int))
          rw [hdiff]
          rcases hs1' with h1 | h1 <;> rcases hs2' with h2 | h2
          · exact absurd (h1.trans h2.symm) hsNe
          · simp only [h1, h2, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega
          · simp only [h1, h2, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]; omega
          · exact absurd (h1.trans h2.symm) hsNe
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hlo0B
          dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
          have hlo0 : vlo = 0#64 := of_decide_eq_true hlo0B
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro hhi0B
            dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
            have hhi0 : vhi = 0#64 := of_decide_eq_true hhi0B
            rw [wp_jump]; exact hAfterS2 0#64 (by simp [hlo0, hhi0])
          · intro hhiNzB
            dsimp only [Arg.val, CmpOp.evalBits] at hhiNzB
            rw [wp_jump]
            exact hAfterS2 s2 (by simp [show vhi ≠ 0#64 from of_decide_eq_false hhiNzB])
        · intro hloNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hloNzB
          rw [wp_jump]; exact hAfterS2 s2 (by simp [show vlo ≠ 0#64 from of_decide_eq_false hloNzB])
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro hgtB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hgtB
      have hgt : hi2.toNat < hi1.toNat := of_decide_eq_true hgtB
      rw [wp_jump]
      exact hAfterGe true
        (fun _ => by have := lo1.isLt; have := lo2.isLt; dsimp [mag1, mag2]; omega)
        (by simp)
    · intro hngtB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hngtB
      have hleHi : hi1.toNat ≤ hi2.toNat := Nat.le_of_not_lt (of_decide_eq_false hngtB)
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro heqHiB
        dsimp only [Arg.val, CmpOp.evalBits] at heqHiB
        have heqHi : hi1.toNat = hi2.toNat := congrArg BitVec.toNat (of_decide_eq_true heqHiB)
        refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
        · intro hgeLoB
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hgeLoB
          have hgeLo : lo2.toNat ≤ lo1.toNat := of_decide_eq_true hgeLoB
          rw [wp_jump]
          exact hAfterGe true (fun _ => by dsimp [mag1, mag2]; omega) (by simp)
        · intro hltLoB
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hltLoB
          have hltLo : lo1.toNat < lo2.toNat := Nat.lt_of_not_le (of_decide_eq_false hltLoB)
          rw [wp_jump]
          exact hAfterGe false (by simp) (fun _ => by dsimp [mag1, mag2]; omega)
      · intro hneHiB
        dsimp only [Arg.val, CmpOp.evalBits] at hneHiB
        have hltHi : hi1.toNat < hi2.toNat := by
          have hne : hi1.toNat ≠ hi2.toNat := fun h =>
            of_decide_eq_false hneHiB (BitVec.eq_of_toNat_eq h)
          omega
        rw [wp_jump]
        exact hAfterGe false (by simp)
          (fun _ => by have := lo1.isLt; have := lo2.isLt; dsimp [mag1, mag2]; omega)

/-! ## 4. `frat_polyq_check_wp` -/

private theorem parseW16Pairs_snoc :
    ∀ (k s : Nat),
      parseW16Pairs (k + 1) s =
        parseW16Pairs k s ++
          [((s >>> (128 * k)) &&& mask64,
            (BitVec.ofNat 64 ((s >>> (128 * k + 64)) &&& mask64)).toInt)]
  | 0, s => by simp [parseW16Pairs]
  | k + 1, s => by
    conv => lhs; unfold parseW16Pairs
    rw [parseW16Pairs_snoc k (s >>> 128)]
    simp only [parseW16Pairs, List.cons_append, ← Nat.shiftRight_add]
    rw [show 128 + 128 * k = 128 * (k + 1) by omega,
      show 128 + (128 * k + 64) = 128 * (k + 1) + 64 by omega]

private theorem bv64_slt_zero_abs (cw : BitVec 64) :
    let neg := CmpOp.slt.evalBits cw 0#64
    let mag : BitVec 64 := if neg then 0#64 - cw else cw
    (neg = true ↔ cw.toInt < 0) ∧
    (mag = 0#64 ↔ cw.toInt = 0) ∧
    mag.toNat = cw.toInt.natAbs := by
  dsimp only [CmpOp.evalBits, BitVec.slt]
  rw [show (0#64 : BitVec 64).toInt = 0 from rfl]
  have hlt := cw.isLt
  by_cases hneg : cw.toInt < 0
  · have hdec : decide (cw.toInt < 0) = true := decide_eq_true hneg
    rw [hdec, ite_eq_left rfl]
    refine ⟨⟨fun _ => hneg, fun _ => rfl⟩, ?_, ?_⟩
    · rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      have hnhalf : ¬ (2 * cw.toNat < 2 ^ 64) := by
        intro hh; simp only [hh, ↓reduceIte] at hneg; omega
      simp only [hnhalf, ↓reduceIte] at hneg ⊢
      have hsub : (0#64 - cw).toNat = 2 ^ 64 - cw.toNat := by
        rw [BitVec.toNat_sub]; change (2 ^ 64 - cw.toNat + 0) % 2 ^ 64 = 2 ^ 64 - cw.toNat
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨fun h => by
        have := congrArg BitVec.toNat h
        rw [hsub, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
        omega, fun h => by omega⟩
    · rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      have hnhalf : ¬ (2 * cw.toNat < 2 ^ 64) := by
        intro hh; simp only [hh, ↓reduceIte] at hneg; omega
      simp only [hnhalf, ↓reduceIte] at hneg ⊢
      rw [BitVec.toNat_sub]; change (2 ^ 64 - cw.toNat + 0) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hdec : decide (cw.toInt < 0) = false := decide_eq_false hneg
    rw [hdec, ite_eq_right (by decide)]
    refine ⟨⟨Bool.noConfusion, fun h => absurd h hneg⟩, ?_, ?_⟩
    · rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      have hhalf : 2 * cw.toNat < 2 ^ 64 :=
        Classical.byContradiction fun hh => by simp only [hh, ↓reduceIte] at hneg; omega
      simp only [hhalf, ↓reduceIte]
      exact ⟨fun h => by rw [h]; rfl,
        fun h => BitVec.eq_of_toNat_eq (by change cw.toNat = 0; omega)⟩
    · rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      have hhalf : 2 * cw.toNat < 2 ^ 64 :=
        Classical.byContradiction fun hh => by simp only [hh, ↓reduceIte] at hneg; omega
      simp only [hhalf, ↓reduceIte]
      exact (Int.natAbs_natCast cw.toNat).symm

private theorem signed128_scale_pos (cw d lo hi : BitVec 64)
    (hmul : hi.toNat * 2 ^ 64 + lo.toNat =
      (if CmpOp.slt.evalBits cw 0#64 then 0#64 - cw else cw).toNat * d.toNat) :
    let neg := CmpOp.slt.evalBits cw 0#64
    let mag := if neg then 0#64 - cw else cw
    let s := if mag = 0#64 then 0#64 else if neg then 1#64 else 0#64
    let s' := if lo = 0#64 && hi = 0#64 then 0#64 else s
    (s' = 0#64 ∨ s' = 1#64) ∧
    signed128Val s' lo hi = (d.toNat : Int) * cw.toInt := by
  intro neg mag s s'
  have hs01 : s = 0#64 ∨ s = 1#64 := by
    dsimp [s]; split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hnorm := signed128Val_norm_sign (s := s) (lo := lo) (hi := hi) hs01
  dsimp only at hnorm
  refine ⟨hnorm.1, ?_⟩
  have hmagProd : lo.toNat + 2 ^ 64 * hi.toNat = mag.toNat * d.toNat := by
    rw [Nat.add_comm, Nat.mul_comm (2 ^ 64), hmul]
  rw [hnorm.2, hmagProd]
  have habs := bv64_slt_zero_abs cw
  dsimp only at habs
  change (neg = true ↔ cw.toInt < 0) ∧ (mag = 0#64 ↔ cw.toInt = 0) ∧
    mag.toNat = cw.toInt.natAbs at habs
  rw [habs.2.2]
  dsimp [s]
  by_cases hm0 : mag = 0#64
  · have hcw0 : cw.toInt = 0 := habs.2.1.mp hm0
    simp [hm0, hcw0]
  · simp only [hm0, ↓reduceIte]
    by_cases hneg : neg = true
    · have hlt0 : cw.toInt < 0 := habs.1.mp hneg
      simp only [hneg, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]
      have habsNeg : (cw.toInt.natAbs : Int) = -cw.toInt := by omega
      rw [habsNeg, Int.neg_mul, Int.neg_neg, Int.mul_comm]
    · have hge0 : 0 ≤ cw.toInt := Int.not_lt.mp (fun h => hneg (habs.1.mpr h))
      simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      rw [Int.natAbs_of_nonneg hge0, Int.mul_comm]

private theorem signed128_scale_neg (cw d lo hi : BitVec 64)
    (hmul : hi.toNat * 2 ^ 64 + lo.toNat =
      (if CmpOp.slt.evalBits cw 0#64 then 0#64 - cw else cw).toNat * d.toNat) :
    let neg := CmpOp.slt.evalBits cw 0#64
    let mag := if neg then 0#64 - cw else cw
    let s := if mag = 0#64 then 0#64 else if neg then 0#64 else 1#64
    let s' := if lo = 0#64 && hi = 0#64 then 0#64 else s
    (s' = 0#64 ∨ s' = 1#64) ∧
    signed128Val s' lo hi = -(d.toNat : Int) * cw.toInt := by
  intro neg mag s s'
  have hs01 : s = 0#64 ∨ s = 1#64 := by
    dsimp [s]; split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hnorm := signed128Val_norm_sign (s := s) (lo := lo) (hi := hi) hs01
  dsimp only at hnorm
  refine ⟨hnorm.1, ?_⟩
  have hmagProd : lo.toNat + 2 ^ 64 * hi.toNat = mag.toNat * d.toNat := by
    rw [Nat.add_comm, Nat.mul_comm (2 ^ 64), hmul]
  rw [hnorm.2, hmagProd]
  have habs := bv64_slt_zero_abs cw
  dsimp only at habs
  change (neg = true ↔ cw.toInt < 0) ∧ (mag = 0#64 ↔ cw.toInt = 0) ∧
    mag.toNat = cw.toInt.natAbs at habs
  rw [habs.2.2]
  dsimp [s]
  by_cases hm0 : mag = 0#64
  · have hcw0 : cw.toInt = 0 := habs.2.1.mp hm0
    simp [hm0, hcw0]
  · simp only [hm0, ↓reduceIte]
    by_cases hneg : neg = true
    · have hlt0 : cw.toInt < 0 := habs.1.mp hneg
      simp only [hneg, ↓reduceIte]
      have habsNeg : (cw.toInt.natAbs : Int) = -cw.toInt := by omega
      rw [habsNeg, Int.neg_mul, Int.neg_mul, Int.mul_comm]
    · have hge0 : 0 ≤ cw.toInt := Int.not_lt.mp (fun h => hneg (habs.1.mpr h))
      simp only [hneg, Bool.false_eq_true, ↓reduceIte,
        show (1#64 : BitVec 64) ≠ 0#64 by decide]
      rw [Int.natAbs_of_nonneg hge0, Int.neg_mul, Int.mul_comm]

private theorem frat_pq_swap4_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_pq_swap4" fratPqSwap4Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {basePtr i j : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (xs : List (BitVec 64)) (N : Nat) {R : Mem 64 → Prop}
    (hN : 4 * N ≤ xs.length) (hi : i.val.toNat < N) (hj : j.val.toNat < N)
    (hm : (array64 basePtr.val xs ⋆ R) m)
    (hk : ∀ xs' m',
      xs'.length = xs.length →
      (pqRawSlots N xs').Perm (pqRawSlots N xs) →
      (array64 basePtr.val xs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "frat_pq_swap4"
      (basePtr, i, j, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨xs, N, R, hN, hi, hj, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem frat_pq_add_slot_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {accPtr termPtr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (accXs termXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (haL : 4 ≤ accXs.length) (htL : 4 ≤ termXs.length)
    (hsA : accXs[1]! = 0#64 ∨ accXs[1]! = 1#64)
    (hsT : termXs[1]! = 0#64 ∨ termXs[1]! = 1#64)
    (hm : (array64 accPtr.val accXs ⋆ array64 termPtr.val termXs ⋆ R) m)
    (hk : ∀ rc accXs' m',
      accXs'.length = accXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        accXs'[0]! = accXs[0]! ∧
        (accXs'[1]! = 0#64 ∨ accXs'[1]! = 1#64) ∧
        signed128Val accXs'[1]! accXs'[2]! accXs'[3]! =
          signed128Val accXs[1]! accXs[2]! accXs[3]! +
          signed128Val termXs[1]! termXs[2]! termXs[3]!) →
      (array64 accPtr.val accXs' ⋆ array64 termPtr.val termXs ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_pq_add_slot"
      (accPtr, termPtr, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨accXs, termXs, R, haL, htL, hsA, hsT, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

-- Inspect remaining helpers if needed or prove Phase 1, 2, 3 modularly!
private theorem polyq_phase2_shellsort_wp {Γ : Env}
    (hSwap : Γ.Has "frat_pq_swap4" fratPqSwap4Spec)
    {Q : Post [i64]} {X : XPost}
    {workPtr totRecs : Val i64} {wXsB : List (BitVec 64)}
    {R_rest : Mem 64 → Prop} {mB : Mem 64}
    {eNext : Expr Val Cont [i64]}
    (h4N : 4 * totRecs.toNat ≤ wXsB.length)
    (hmB : (array64 workPtr wXsB ⋆ R_rest) mB)
    (hk : ∀ wXsSorted mS,
      wXsSorted.length = wXsB.length →
      (pqRawSlots totRecs.toNat wXsSorted).Perm (pqRawSlots totRecs.toNat wXsB) →
      (array64 workPtr wXsSorted ⋆ R_rest) mS →
      wp Γ Q X eNext mS) :
    wp Γ Q X
      (Expr.let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun psh0 =>
       Expr.let_ (op2 (.lshr i64) (Arg.var totRecs) (Arg.var psh0.fst)) fun pgap0 =>
       Expr.group
         (fun (Jgap : Tup Cont [[i64]]) =>
           Blocks.cons (fun (sg : Tup Val [i64]) =>
             let gap := sg.fst
             Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var gap) (Arg.imm 0#64)) fun pcg =>
             Expr.jnz (Arg.var pcg.fst)
               (Expr.group
                 (fun (Jk : Tup Cont [[i64]]) =>
                   Blocks.cons (fun (sk : Tup Val [i64]) =>
                     let k := sk.fst
                     Expr.let_ (op2 (.cmp .ult i64 Ty.bool) (Arg.var k) (Arg.var totRecs))
                       fun pck =>
                     Expr.jnz (Arg.var pck.fst)
                       (Expr.group
                         (fun _ => Blocks.cons (fun (_ : Tup Val [i64]) =>
                           Expr.let_ (op2 (.add i64) (Arg.var k) (Arg.imm 1#64)) fun pk1 =>
                           Expr.jump Jk.fst (Arg.var pk1.fst, ())) Blocks.nil)
                         fun Jbrk =>
                         Expr.group
                           (fun (Jj : Tup Cont [[i64]]) =>
                             Blocks.cons (fun (sj : Tup Val [i64]) =>
                               let j := sj.fst
                               Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var j) (Arg.var gap))
                                 fun pcj =>
                               Expr.jnz (Arg.var pcj.fst)
                                 (Expr.let_ (op2 (.sub i64) (Arg.var j) (Arg.var gap)) fun pp1 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.imm 4#64) (Arg.var pp1.fst))
                                    fun p6 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.var p6.fst) (Arg.imm 8#64))
                                    fun p7 =>
                                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p7.fst))
                                    fun p8 =>
                                  Expr.load i64 (Arg.var p8.fst) fun m1 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.imm 4#64) (Arg.var j)) fun p9 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.var p9.fst) (Arg.imm 8#64))
                                    fun p10 =>
                                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p10.fst))
                                    fun p11 =>
                                  Expr.load i64 (Arg.var p11.fst) fun m2 =>
                                  Expr.let_ (op2 (.cmp .ule i64 Ty.bool) (Arg.var m1) (Arg.var m2))
                                    fun p12 =>
                                  Expr.jnz (Arg.var p12.fst)
                                    (Expr.jump Jbrk.fst (Arg.var j, ()))
                                    (Expr.call (as := [i64, i64, i64]) (bs := []) "frat_pq_swap4"
                                      (Arg.var workPtr, Arg.var pp1.fst, Arg.var j, ()) fun _ =>
                                     Expr.jump Jj.fst (Arg.var pp1.fst, ())))
                                 (Expr.jump Jbrk.fst (Arg.var j, ())))
                             Blocks.nil)
                           fun Jj => Expr.jump Jj.fst (Arg.var k, ()))
                       (Expr.let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun psh1 =>
                        Expr.let_ (op2 (.lshr i64) (Arg.var gap) (Arg.var psh1.fst)) fun pgap1 =>
                        Expr.jump Jgap.fst (Arg.var pgap1.fst, ())))
                   Blocks.nil)
                 fun Jk => Expr.jump Jk.fst (Arg.var gap, ()))
               eNext)
           Blocks.nil)
         fun Jgap => Expr.jump Jgap.fst (Arg.var pgap0.fst, ())) mB := by
  have hwMax : wXsB.length ≤ 2 ^ 61 := array64_length_le_pow61 hmB
  refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
  let InvGap : Nat → Tup Val [i64] → Mem 64 → Prop :=
    fun gNat ⟨gap, ⟨⟩⟩ mG =>
      ∃ wXsG, gNat = gap.toNat ∧ gap.toNat ≤ totRecs.toNat ∧
        wXsG.length = wXsB.length ∧
        (pqRawSlots totRecs.toNat wXsG).Perm (pqRawSlots totRecs.toNat wXsB) ∧
        (array64 workPtr wXsG ⋆ R_rest) mG
  refine wp_loop_group InvGap ?_ ?_
  · rintro Jgap gNat ⟨gap, ⟨⟩⟩ mG hIHg ⟨wXsG, hgEq, hgapLe, hwGL, hpermG, hmG⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro hgapPosB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hgapPosB
      have hgapPos : 0 < gap.toNat := of_decide_eq_true hgapPosB
      let InvK : Nat → Tup Val [i64] → Mem 64 → Prop :=
        fun kRem ⟨k, ⟨⟩⟩ mK =>
          ∃ wXsK, kRem = totRecs.toNat - k.toNat ∧ k.toNat ≤ totRecs.toNat ∧
            wXsK.length = wXsB.length ∧
            (pqRawSlots totRecs.toNat wXsK).Perm (pqRawSlots totRecs.toNat wXsB) ∧
            (array64 workPtr wXsK ⋆ R_rest) mK
      refine wp_loop_group InvK ?_ ?_
      · rintro Jk kRem ⟨k, ⟨⟩⟩ mK hIHk ⟨wXsK, hkEq, hkLe, hwKL, hpermK, hmK⟩
        dsimp only [Blocks.get_here]
        refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
        · intro hkLtB
          dsimp only [Arg.val, CmpOp.evalBits] at hkLtB
          have hkLt : k.toNat < totRecs.toNat := of_decide_eq_true hkLtB
          intro ⟨Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
          dsimp only
          have hBreak : ∀ (jEnd : BitVec 64) (wXsE : List (BitVec 64)) (mE : Mem 64),
              wXsE.length = wXsB.length →
              (pqRawSlots totRecs.toNat wXsE).Perm (pqRawSlots totRecs.toNat wXsB) →
              (array64 workPtr wXsE ⋆ R_rest) mE →
              Jbrk (jEnd, ()) mE := by
            intro jEnd wXsE mE hwEL hpermE hmE
            apply hJbrk (jEnd, ()) mE
            refine wp_step_add_i64 ?_; rw [wp_jump]
            dsimp only [vals, Arg.val]
            have hk1N : (k + 1#64).toNat = k.toNat + 1 := by
              have := totRecs.isLt
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            exact hIHk (totRecs.toNat - (k + 1#64).toNat) (k + 1#64, ()) mE (by omega)
              ⟨wXsE, rfl, by omega, hwEL, hpermE, hmE⟩
          let InvJ : Nat → Tup Val [i64] → Mem 64 → Prop :=
            fun jNat ⟨j, ⟨⟩⟩ mJ =>
              ∃ wXsJ, jNat = j.toNat ∧ j.toNat < totRecs.toNat ∧
                wXsJ.length = wXsB.length ∧
                (pqRawSlots totRecs.toNat wXsJ).Perm (pqRawSlots totRecs.toNat wXsB) ∧
                (array64 workPtr wXsJ ⋆ R_rest) mJ
          refine wp_loop_group InvJ ?_ ?_
          · rintro Jj jNat ⟨j, ⟨⟩⟩ mJ hIHj ⟨wXsJ, hjEq, hjLt, hwJL, hpermJ, hmJ⟩
            dsimp only [Blocks.get_here]
            refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
            · intro hjGeB
              dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hjGeB
              have hjGe : gap.toNat ≤ j.toNat := of_decide_eq_true hjGeB
              have hp1N : (j - gap).toNat = j.toNat - gap.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr hjGe)
              have hidx4Addr (idx : BitVec 64) (hidxLt : idx.toNat < totRecs.toNat) :
                  workPtr + ((4#64 * idx) * 8#64) =
                    workPtr + BitVec.ofNat 64 (8 * (4 * idx.toNat)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 4 * idx.toNat < 2 ^ 64),
                  Nat.mul_comm (4 * idx.toNat) 8]
              refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
              refine wp_step_add_i64 ?_
              refine wp_load_array64 (i := 4 * (j - gap).toNat)
                (by dsimp only [Arg.val]; exact hidx4Addr (j - gap) (by omega))
                (by omega) hmJ ?_
              refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_load_array64 (i := 4 * j.toNat)
                (by dsimp only [Arg.val]; exact hidx4Addr j hjLt)
                (by omega) hmJ ?_
              refine wp_step_cmp_i64 .ule ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_jump]; exact hBreak j wXsJ mJ hwJL hpermJ hmJ
              · intro _
                apply frat_pq_swap4_call_wp hSwap wXsJ totRecs.toNat
                  (by omega) (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; exact hjLt)
                  (by dsimp [Arg.val]; exact hmJ)
                intro wXsJ' mJ' hwJ'L hpermStep hmJ'
                rw [wp_jump]; dsimp only [vals, Arg.val] at hmJ' ⊢
                exact hIHj (j - gap).toNat (j - gap, ()) mJ' (by omega)
                  ⟨wXsJ', rfl, by omega, hwJ'L.trans hwJL, hpermStep.trans hpermJ, hmJ'⟩
            · intro _; rw [wp_jump]; exact hBreak j wXsJ mJ hwJL hpermJ hmJ
          · intro Jj hJj
            rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hJj k.toNat (k, ()) mK ⟨wXsK, rfl, hkLt, hwKL, hpermK, hmK⟩
        · intro _
          refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hsh : (gap >>> ((BitVec.signExtend 64 1#32).toNat % 64)).toNat =
              gap.toNat / 2 := by
            rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 by decide,
              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          exact hIHg (gap.toNat / 2) _ mK (by omega)
            ⟨wXsK, hsh.symm, by rw [hsh]; omega, hwKL, hpermK, hmK⟩
      · intro Jk hJk
        rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJk (totRecs.toNat - gap.toNat) (gap, ()) mG
          ⟨wXsG, rfl, hgapLe, hwGL, hpermG, hmG⟩
    · intro _
      exact hk wXsG mG hwGL hpermG hmG
  · intro Jgap hJgap
    rw [wp_jump]; dsimp only [vals, Arg.val]
    have hsh0 : (totRecs >>> ((BitVec.signExtend 64 1#32).toNat % 64)).toNat =
        totRecs.toNat / 2 := by
      rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 by decide,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact hJgap (totRecs.toNat / 2) _ mB
      ⟨wXsB, hsh0.symm, by rw [hsh0]; omega, rfl, List.Perm.refl _, hmB⟩

private theorem polyq_phase3_sweep_wp {Γ : Env}
    (hAddSlot : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec)
    {Q : Post [i64]} {X : XPost}
    {workPtr totRecs : Val i64} {wXsSorted : List (BitVec 64)}
    {R_rest : Mem 64 → Prop} {mS : Mem 64}
    (h1N : 1 ≤ totRecs.toNat) (h4N : 4 * totRecs.toNat ≤ wXsSorted.length)
    (hsigns : ∀ r < totRecs.toNat,
      wXsSorted[4 * r + 1]! = 0#64 ∨ wXsSorted[4 * r + 1]! = 1#64)
    (hmS : (array64 workPtr wXsSorted ⋆ R_rest) mS)
    (hDone : ∀ (rc : BitVec 64) (wXsF : List (BitVec 64)) (mF : Mem 64),
      wXsF.length = wXsSorted.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ {α : Type} [Lean.Grind.Field α] (ctx : Lean.Grind.CommRing.Context α),
        evalTerms ctx (pqTermsOfWords totRecs.toNat wXsSorted) = 0) →
      (array64 workPtr wXsF ⋆ R_rest) mF →
      Q (rc, ()) mF) :
    wp Γ Q X
      (Expr.group
        (fun (Jsw : Tup Cont [[i64]]) =>
          Blocks.cons (fun (si : Tup Val [i64]) =>
            let idx := si.fst
            Expr.let_ (op2 (.cmp .ult i64 Ty.bool) (Arg.var idx) (Arg.var totRecs)) fun pci =>
            Expr.jnz (Arg.var pci.fst)
              (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p3 =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p3.fst)) fun p4 =>
               Expr.load i64 (Arg.var p4.fst) fun cur_mon =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 32#64) (Arg.var idx)) fun p5 =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p5.fst)) fun pcur =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p7 =>
               Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var p7.fst)) fun p8 =>
               Expr.load i64 (Arg.var p8.fst) fun m_cur =>
               Expr.group
                 (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                   Expr.let_ (op2 (.add i64) (Arg.var idx) (Arg.imm 1#64)) fun pidx1 =>
                   Expr.jump Jsw.fst (Arg.var pidx1.fst, ())) Blocks.nil)
                 fun Jstep =>
                 Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var m_cur) (Arg.var cur_mon)) fun peq =>
                 Expr.jnz (Arg.var peq.fst)
                   (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_pq_add_slot"
                     (Arg.var workPtr, Arg.var pcur.fst, ()) fun prc =>
                    Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prc.fst) (Arg.imm 0#64))
                      fun pz =>
                    Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.jump Jstep.fst ()))
                   (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
                    Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld_lo =>
                    Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_lo) (Arg.imm 0#64)) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p =>
                       Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                       Expr.load i64 (Arg.var p.fst) fun ld_hi =>
                       Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_hi) (Arg.imm 0#64))
                         fun p =>
                       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                         (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pa0 =>
                          Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa0.fst))
                            fun pa0' =>
                          Expr.store (Arg.var m_cur) (Arg.var pa0'.fst)
                            (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun pa1 =>
                             Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa1.fst))
                               fun pa1' =>
                             Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun pc1 =>
                             Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var pc1.fst))
                               fun pc1' =>
                             Expr.load i64 (Arg.var pc1'.fst) fun lds =>
                             Expr.store (Arg.var lds) (Arg.var pa1'.fst)
                               (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun pa2 =>
                                Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa2.fst))
                                  fun pa2' =>
                                Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun pc2 =>
                                Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var pc2.fst))
                                  fun pc2' =>
                                Expr.load i64 (Arg.var pc2'.fst) fun ldlo =>
                                Expr.store (Arg.var ldlo) (Arg.var pa2'.fst)
                                  (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64))
                                    fun pa3 =>
                                   Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa3.fst))
                                     fun pa3' =>
                                   Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64))
                                     fun pc3 =>
                                   Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var pc3.fst))
                                     fun pc3' =>
                                   Expr.load i64 (Arg.var pc3'.fst) fun ldhi =>
                                   Expr.store (Arg.var ldhi) (Arg.var pa3'.fst)
                                     (Expr.jump Jstep.fst ()))))))))
              (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
               Expr.load i64 (Arg.var p.fst) fun ld_lo =>
               Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_lo) (Arg.imm 0#64)) fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld_hi =>
                  Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_hi) (Arg.imm 0#64)) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                    (Expr.ret (Arg.imm 1#64, ())))))
          Blocks.nil)
        fun Jsw => Expr.jump Jsw.fst (Arg.imm 1#64, ())) mS := by
  have hwMax : wXsSorted.length ≤ 2 ^ 61 := array64_length_le_pow61 hmS
  let terms0 := pqTermsOfWords totRecs.toNat wXsSorted
  have hterms0L : terms0.length = totRecs.toNat := pqTermsOfWords_length h4N
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop :=
    fun rem ⟨idx, ⟨⟩⟩ mC =>
      ∃ wXsC, rem = totRecs.toNat - idx.toNat ∧
        1 ≤ idx.toNat ∧ idx.toNat ≤ totRecs.toNat ∧
        wXsC.length = wXsSorted.length ∧
        (wXsC[1]! = 0#64 ∨ wXsC[1]! = 1#64) ∧
        (∀ k, 4 ≤ k → k < wXsSorted.length → wXsC[k]! = wXsSorted[k]!) ∧
        (∀ {α : Type} [Lean.Grind.Field α] (ctx : Lean.Grind.CommRing.Context α),
          evalTerms ctx (terms0.take idx.toNat) =
            (signed128Val wXsC[1]! wXsC[2]! wXsC[3]!) • pqMonK ctx 4 wXsC[0]!.toNat) ∧
        (array64 workPtr wXsC ⋆ R_rest) mC
  refine wp_loop_group Inv ?_ ?_
  · rintro Jsw rem ⟨idx, ⟨⟩⟩ mC hIH
      ⟨wXsC, _, hidx1, hidxLe, hwCL, hsC01, hpres4, hevalPre, hmC⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro hidxLtB
      dsimp only [Arg.val, CmpOp.evalBits] at hidxLtB
      have hidxLt : idx.toNat < totRecs.toNat := of_decide_eq_true hidxLtB
      have hcurAddr (c : Nat) (hc : c < 4) :
          (workPtr + 32#64 * idx) + BitVec.ofNat 64 c * 8#64 =
            workPtr + BitVec.ofNat 64 (8 * (4 * idx.toNat + c)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
        congr 1; omega
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmC ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 4 * idx.toNat + 0)
        (by dsimp only [Arg.val]; exact hcurAddr 0 (by decide)) (by omega) hmC ?_
      have hc0 : wXsC[0]'(by omega) = wXsC[0]! := (getElem!_pos wXsC 0 (by omega)).symm
      have hcur0 : wXsC[4 * idx.toNat + 0]'(by omega) = wXsSorted[4 * idx.toNat]! := by
        rw [← getElem!_pos wXsC _ (by omega), Nat.add_zero]
        exact hpres4 (4 * idx.toNat) (by omega) (by omega)
      have htakeSucc : terms0.take (idx.toNat + 1) =
          terms0.take idx.toNat ++
            [(wXsSorted[4 * idx.toNat]!.toNat,
              signed128Val wXsSorted[4 * idx.toNat + 1]!
                wXsSorted[4 * idx.toNat + 2]! wXsSorted[4 * idx.toNat + 3]!)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          ← getElem!_pos terms0 idx.toNat (by omega)]
        dsimp [terms0]; rw [pqTermsOfWords_getElem! h4N hidxLt]
      intro ⟨Jstep, ⟨⟩⟩ ⟨hJstep, _⟩
      dsimp only
      have hNext : ∀ (wXsN : List (BitVec 64)) (mN : Mem 64),
          wXsN.length = wXsSorted.length →
          (wXsN[1]! = 0#64 ∨ wXsN[1]! = 1#64) →
          (∀ k, 4 ≤ k → k < wXsSorted.length → wXsN[k]! = wXsSorted[k]!) →
          (∀ {α : Type} [Lean.Grind.Field α] (ctx : Lean.Grind.CommRing.Context α),
            evalTerms ctx (terms0.take (idx.toNat + 1)) =
              (signed128Val wXsN[1]! wXsN[2]! wXsN[3]!) • pqMonK ctx 4 wXsN[0]!.toNat) →
          (array64 workPtr wXsN ⋆ R_rest) mN →
          Jstep () mN := by
        intro wXsN mN hwNL hsN hpresN hevalN hmN
        apply hJstep () mN
        refine wp_step_add_i64 ?_; rw [wp_jump]
        dsimp only [vals, Arg.val]
        have hidx1N : (idx + 1#64).toNat = idx.toNat + 1 := by
          have := totRecs.isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        exact hIH (totRecs.toNat - (idx + 1#64).toNat) (idx + 1#64, ()) mN (by omega)
          ⟨wXsN, rfl, by omega, by omega, hwNL, hsN, hpresN,
            fun {α} [Lean.Grind.Field α] ctx => by rw [hidx1N]; exact hevalN ctx, hmN⟩
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · -- m_cur == cur_mon: call `frat_pq_add_slot(workPtr, cur)`
        intro hmonEqB
        dsimp only [Arg.val, CmpOp.evalBits] at hmonEqB
        have hmonEq : wXsSorted[4 * idx.toNat]! = wXsC[0]! := by
          have h := of_decide_eq_true hmonEqB; rwa [hcur0, hc0] at h
        let acc0 := wXsC.take 4
        let rest0 := wXsC.drop 4
        let mid0 := rest0.take (4 * idx.toNat - 4)
        let cur0 := (rest0.drop (4 * idx.toNat - 4)).take 4
        let post0 := rest0.drop (4 * idx.toNat - 4 + 4)
        have hacc0L : acc0.length = 4 := List.length_take_of_le (by omega)
        have hcur0L : cur0.length = 4 := by
          dsimp [cur0, rest0]
          rw [List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega)]
        have haccGet (c : Nat) (hc : c < 4) : acc0[c]! = wXsC[c]! := by
          rw [getElem!_pos acc0 c (by omega), getElem!_pos wXsC c (by omega)]
          exact List.getElem_take
        have hcurGet (c : Nat) (hc : c < 4) : cur0[c]! = wXsSorted[4 * idx.toNat + c]! := by
          rw [getElem!_pos cur0 c (by omega)]
          dsimp [cur0, rest0]
          rw [List.getElem_take, List.getElem_drop, List.getElem_drop,
            ← getElem!_pos wXsC (4 + (4 * idx.toNat - 4 + c)) (by omega),
            show 4 + (4 * idx.toNat - 4 + c) = 4 * idx.toNat + c by omega]
          exact hpres4 (4 * idx.toNat + c) (by omega) (by omega)
        have hcurBase : workPtr + 32#64 * idx =
            workPtr + BitVec.ofNat 64 (8 * (4 * idx.toNat)) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64)]
          congr 1; omega
        have hsplitAcc : array64 workPtr wXsC =
            (array64 workPtr acc0 ⋆ array64 (workPtr + 32#64) rest0) := by
          simpa only [show BitVec.ofNat 64 (8 * 4) = 32#64 by decide] using
            array64_split2 workPtr wXsC 4 (by omega)
        have hsplitRest : array64 (workPtr + 32#64) rest0 =
            (array64 (workPtr + 32#64) mid0 ⋆
              array64 ((workPtr + 32#64) + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4))) cur0 ⋆
              array64 ((workPtr + 32#64) + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4 + 4))) post0) :=
          array64_split3 (workPtr + 32#64) rest0 (4 * idx.toNat - 4) 4
            (by dsimp [rest0]; rw [List.length_drop]; omega)
        have hcurPtrEq : (workPtr + 32#64) + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4)) =
            workPtr + 32#64 * idx := by
          rw [hcurBase, BitVec.add_assoc]; congr 1
          rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 by decide, ← BitVec.ofNat_add]
          congr 1; omega
        apply frat_pq_add_slot_call_wp hAddSlot acc0 cur0
          (R := array64 (workPtr + 32#64) mid0 ⋆
            array64 ((workPtr + 32#64) + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4 + 4))) post0 ⋆
            R_rest)
          (by omega) (by omega)
          (by rw [haccGet 1 (by decide)]; exact hsC01)
          (by rw [hcurGet 1 (by decide)]; exact hsigns idx.toNat hidxLt)
          (by
            dsimp only [Arg.val]
            rw [hsplitAcc, hsplitRest, hcurPtrEq] at hmC
            framecalc using hmC)
        intro rc acc1 m1 hacc1L hrc hok1 hm1
        dsimp only [Arg.val] at hm1
        have hacc1L4 : acc1.length = 4 := hacc1L.trans hacc0L
        let wXsN := acc1 ++ rest0
        have hwNL : wXsN.length = wXsSorted.length := by
          dsimp [wXsN, rest0]; rw [List.length_append, hacc1L4, List.length_drop]; omega
        have hm1Full : (array64 workPtr wXsN ⋆ R_rest) m1 := by
          have hj1 : array64 workPtr wXsN =
              (array64 workPtr acc1 ⋆ array64 (workPtr + 32#64) rest0) := by
            dsimp only [wXsN]
            rw [array64_append, hacc1L4, show BitVec.ofNat 64 (8 * 4) = 32#64 by decide]
          rw [hj1, hsplitRest, hcurPtrEq]; framecalc using hm1
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]
          exact hDone 0#64 wXsN m1 hwNL (Or.inl rfl) (fun h => nomatch h) hm1Full
        · intro hrcNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hrcNzB
          have hrc1 : rc = 1#64 :=
            hrc.elim (fun h0 => absurd h0 (of_decide_eq_false hrcNzB)) id
          obtain ⟨h0Eq, hs1', hsumVal⟩ := hok1 hrc1
          rw [wp_jump]
          have hwNGet (c : Nat) (hc : c < 4) : wXsN[c]! = acc1[c]! := by
            rw [getElem!_pos wXsN c (by omega), getElem!_pos acc1 c (by omega)]
            dsimp only [wXsN]
            exact List.getElem_append_left (by omega)
          refine hNext wXsN m1 hwNL (by rw [hwNGet 1 (by decide)]; exact hs1')
            (fun k hk4 hkLt => by
              rw [getElem!_pos wXsN k (by omega)]
              dsimp only [wXsN, rest0]
              rw [List.getElem_append_right (by omega), List.getElem_drop,
                ← getElem!_pos wXsC (4 + (k - acc1.length)) (by omega),
                show 4 + (k - acc1.length) = k by omega]
              exact hpres4 k hk4 hkLt)
            (fun {α} [Lean.Grind.Field α] ctx => ?_) hm1Full
          rw [htakeSucc, evalTerms_append, hevalPre ctx]
          dsimp [evalTerms]
          rw [Lean.Grind.Semiring.add_zero, hmonEq,
            hwNGet 0 (by decide), h0Eq, haccGet 0 (by decide),
            hwNGet 1 (by decide), hwNGet 2 (by decide), hwNGet 3 (by decide),
            hsumVal,
            haccGet 1 (by decide), haccGet 2 (by decide), haccGet 3 (by decide),
            hcurGet 1 (by decide), hcurGet 2 (by decide), hcurGet 3 (by decide),
            Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Ring.zsmul_eq_intCast_mul,
            Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Ring.intCast_add,
            Lean.Grind.Semiring.right_distrib]
      · -- m_cur != cur_mon: check acc == 0, overwrite acc with cur
        intro _
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmC ?_
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hDone 0#64 wXsC mC hwCL (Or.inl rfl) (fun h => nomatch h) hmC
        · intro hlo0B
          dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
          have hlo0 : wXsC[2]! = 0#64 :=
            (getElem!_pos wXsC 2 (by omega)) ▸ Classical.not_not.mp (of_decide_eq_false hlo0B)
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hmC ?_
          refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]
            exact hDone 0#64 wXsC mC hwCL (Or.inl rfl) (fun h => nomatch h) hmC
          · intro hhi0B
            dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
            have hhi0 : wXsC[3]! = 0#64 :=
              (getElem!_pos wXsC 3 (by omega)) ▸ Classical.not_not.mp (of_decide_eq_false hhi0B)
            have hld1 : ∀ (v0 : BitVec 64) (h),
                (wXsC.set 0 v0)[4 * idx.toNat + 1]'h = wXsSorted[4 * idx.toNat + 1]! := by
              intro v0 _
              rw [List.getElem_set_ne (by omega), ← getElem!_pos wXsC _ (by omega)]
              exact hpres4 _ (by omega) (by omega)
            have hld2 : ∀ (v0 v1 : BitVec 64) (h),
                ((wXsC.set 0 v0).set 1 v1)[4 * idx.toNat + 2]'h =
                  wXsSorted[4 * idx.toNat + 2]! := by
              intro v0 v1 _
              rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                ← getElem!_pos wXsC _ (by omega)]
              exact hpres4 _ (by omega) (by omega)
            have hld3 : ∀ (v0 v1 v2 : BitVec 64) (h),
                (((wXsC.set 0 v0).set 1 v1).set 2 v2)[4 * idx.toNat + 3]'h =
                  wXsSorted[4 * idx.toNat + 3]! := by
              intro v0 v1 v2 _
              rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_ne (by omega), ← getElem!_pos wXsC _ (by omega)]
              exact hpres4 _ (by omega) (by omega)
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmC ?_
            intro m1 hm1
            dsimp only [Arg.val] at hm1; rw [hcur0] at hm1
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_load_array64 (i := 4 * idx.toNat + 1)
              (by dsimp only [Arg.val]; exact hcurAddr 1 (by decide))
              (by rw [List.length_set]; omega) hm1 ?_
            refine wp_store_array64 (i := 1)
              (by dsimp [Arg.val]) (by rw [List.length_set]; omega) hm1 ?_
            intro m2 hm2
            dsimp only [Arg.val] at hm2; rw [hld1] at hm2
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_load_array64 (i := 4 * idx.toNat + 2)
              (by dsimp only [Arg.val]; exact hcurAddr 2 (by decide))
              (by simp [List.length_set]; omega) hm2 ?_
            refine wp_store_array64 (i := 2)
              (by dsimp [Arg.val]) (by simp [List.length_set]; omega) hm2 ?_
            intro m3 hm3
            dsimp only [Arg.val] at hm3; rw [hld2] at hm3
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            refine wp_load_array64 (i := 4 * idx.toNat + 3)
              (by dsimp only [Arg.val]; exact hcurAddr 3 (by decide))
              (by simp [List.length_set]; omega) hm3 ?_
            refine wp_store_array64 (i := 3)
              (by dsimp [Arg.val]) (by simp [List.length_set]; omega) hm3 ?_
            intro m4 hm4
            rw [wp_jump]; dsimp only [Arg.val] at hm4; rw [hld3] at hm4
            let wXsN := (((wXsC.set 0 wXsSorted[4 * idx.toNat]!).set 1
                wXsSorted[4 * idx.toNat + 1]!).set 2 wXsSorted[4 * idx.toNat + 2]!).set 3
              wXsSorted[4 * idx.toNat + 3]!
            have hwNL : wXsN.length = wXsSorted.length := by simp [wXsN, hwCL]
            have hgN0 : wXsN[0]! = wXsSorted[4 * idx.toNat]! := by
              dsimp [wXsN]
              rw [getElem!_pos _ 0 (by simp; omega), List.getElem_set_ne (by decide),
                List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
                List.getElem_set_self]
            have hgN1 : wXsN[1]! = wXsSorted[4 * idx.toNat + 1]! := by
              dsimp [wXsN]
              rw [getElem!_pos _ 1 (by simp; omega), List.getElem_set_ne (by decide),
                List.getElem_set_ne (by decide), List.getElem_set_self]
            have hgN2 : wXsN[2]! = wXsSorted[4 * idx.toNat + 2]! := by
              dsimp [wXsN]
              rw [getElem!_pos _ 2 (by simp; omega), List.getElem_set_ne (by decide),
                List.getElem_set_self]
            have hgN3 : wXsN[3]! = wXsSorted[4 * idx.toNat + 3]! := by
              dsimp [wXsN]; rw [getElem!_pos _ 3 (by simp; omega), List.getElem_set_self]
            refine hNext wXsN m4 hwNL (by rw [hgN1]; exact hsigns idx.toNat hidxLt)
              (fun k hk4 hkLt => by
                dsimp [wXsN]
                rw [getElem!_pos _ k (by simp; omega),
                  List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                  List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                  ← getElem!_pos wXsC k (by omega)]
                exact hpres4 k hk4 hkLt)
              (fun {α} [Lean.Grind.Field α] ctx => ?_) hm4
            have haccZ : signed128Val wXsC[1]! wXsC[2]! wXsC[3]! = 0 := by
              unfold signed128Val; simp [hlo0, hhi0]
            rw [htakeSucc, evalTerms_append, hevalPre ctx, haccZ]
            dsimp [evalTerms]
            rw [hgN0, hgN1, hgN2, hgN3, Lean.Grind.Ring.zsmul_eq_intCast_mul,
              Lean.Grind.Ring.intCast_zero, Lean.Grind.Semiring.zero_mul,
              Lean.Grind.Semiring.add_zero, Lean.Grind.Semiring.add_comm 0,
              Lean.Grind.Semiring.add_zero]
    · -- idx == totRecs: final check `workPtr[2] == 0 && workPtr[3] == 0`
      intro hidxGeB
      dsimp only [Arg.val, CmpOp.evalBits] at hidxGeB
      have hidxEq : idx.toNat = totRecs.toNat := by
        have h := of_decide_eq_false hidxGeB; omega
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmC ?_
      refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hDone 0#64 wXsC mC hwCL (Or.inl rfl) (fun h => nomatch h) hmC
      · intro hlo0B
        dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
        have hlo0 : wXsC[2]! = 0#64 :=
          (getElem!_pos wXsC 2 (by omega)) ▸ Classical.not_not.mp (of_decide_eq_false hlo0B)
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hmC ?_
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hDone 0#64 wXsC mC hwCL (Or.inl rfl) (fun h => nomatch h) hmC
        · intro hhi0B
          dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
          have hhi0 : wXsC[3]! = 0#64 :=
            (getElem!_pos wXsC 3 (by omega)) ▸ Classical.not_not.mp (of_decide_eq_false hhi0B)
          rw [wp_ret]
          refine hDone 1#64 wXsC mC hwCL (Or.inr rfl)
            (fun _ {α} [Lean.Grind.Field α] ctx => ?_) hmC
          have haccZ : signed128Val wXsC[1]! wXsC[2]! wXsC[3]! = 0 := by
            unfold signed128Val; simp [hlo0, hhi0]
          have htkAll : terms0.take totRecs.toNat = terms0 :=
            List.take_of_length_le (by omega)
          have hev := hevalPre ctx
          rw [hidxEq, htkAll, haccZ, Lean.Grind.Ring.zsmul_eq_intCast_mul,
            Lean.Grind.Ring.intCast_zero, Lean.Grind.Semiring.zero_mul] at hev
          exact hev
  · intro Jsw hJsw
    rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJsw (totRecs.toNat - 1) (1#64, ()) mS
      ⟨wXsSorted, rfl, Nat.le_refl 1, h1N, rfl, by simpa using hsigns 0 (by omega),
        fun _ _ _ => rfl, fun {α} [Lean.Grind.Field α] ctx => ?_, hmS⟩
    have htk1 : terms0.take 1 =
        [(wXsSorted[0]!.toNat, signed128Val wXsSorted[1]! wXsSorted[2]! wXsSorted[3]!)] := by
      have h1 := List.take_add_one (l := terms0) (i := 0)
      rw [List.take_zero, List.nil_append, List.getElem?_eq_getElem (by omega),
        Option.toList_some, ← getElem!_pos terms0 0 (by omega)] at h1
      dsimp [terms0] at h1 ⊢
      rw [h1, pqTermsOfWords_getElem! h4N (by omega)]
    change evalTerms ctx (terms0.take 1) = _
    rw [htk1]; dsimp [evalTerms]; rw [Lean.Grind.Semiring.add_zero]

/-- Shared Phase-1 scaling loop WP (`isRhs = false` scales `[0..nL)` by `+dR`,
`isRhs = true` scales `[nL..totRecs)` by `-dL`). -/
private theorem polyq_scale_one_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr recsPtr workPtr dVal idx sTrue sFalse : Val i64} {pWords wXsI : List (BitVec 64)}
    {R : Mem 64 → Prop} {mI : Mem 64} {isRhs : Bool}
    {Jloop : Cont [i64]}
    (hrecs : recsPtr = probPtr + (32 : BitVec 64))
    (hsTrue : sTrue = if isRhs then 0#64 else 1#64)
    (hsFalse : sFalse = if isRhs then 1#64 else 0#64)
    (hprobFit : 8 * pWords.length < 2 ^ 64)
    (hworkMax : wXsI.length ≤ 2 ^ 61)
    (hpIdx : 4 + 2 * idx.toNat + 1 < pWords.length)
    (hwIdx : 4 * (idx.toNat + 1) ≤ wXsI.length)
    (hmI : (array64 probPtr pWords ⋆ array64 workPtr wXsI ⋆ R) mI)
    (hk : ∀ wXsI' mI',
      wXsI'.length = wXsI.length →
      (∀ k < 4 * idx.toNat, wXsI'[k]! = wXsI[k]!) →
      wXsI'[4 * idx.toNat]! = pWords[4 + 2 * idx.toNat]! →
      (wXsI'[4 * idx.toNat + 1]! = 0#64 ∨ wXsI'[4 * idx.toNat + 1]! = 1#64) →
      signed128Val wXsI'[4 * idx.toNat + 1]! wXsI'[4 * idx.toNat + 2]!
        wXsI'[4 * idx.toNat + 3]! =
        (if isRhs then -(dVal.toNat : Int) else (dVal.toNat : Int)) *
          pWords[4 + 2 * idx.toNat + 1]!.toInt →
      (array64 probPtr pWords ⋆ array64 workPtr wXsI' ⋆ R) mI' →
      Jloop (idx + 1#64, ()) mI') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 16) (Arg.var idx)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var recsPtr) (Arg.var p.fst)) fun pr =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 0) (Arg.imm 8)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var pr.fst) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun mon =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 1) (Arg.imm 8)) fun p3 =>
       Expr.let_ (op2 (.add i64) (Arg.var pr.fst) (Arg.var p3.fst)) fun p4 =>
       Expr.load i64 (Arg.var p4.fst) fun cw =>
       Expr.group
         (fun _ => Blocks.cons (fun (pmag : Tup Val [i64]) =>
           Expr.group
             (fun _ => Blocks.cons (fun (ps : Tup Val [i64]) =>
               Expr.let_ (op2 (.umulw 64) (Arg.var pmag.fst) (Arg.var dVal)) fun pmul =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 32) (Arg.var idx)) fun p5 =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p5.fst)) fun pw =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 0) (Arg.imm 8)) fun p7 =>
               Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p7.fst)) fun p8 =>
               Expr.store (Arg.var mon) (Arg.var p8.fst)
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 1) (Arg.imm 8)) fun p9 =>
                  Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p9.fst)) fun p10 =>
                  Expr.group
                    (fun _ => Blocks.cons (fun (ps' : Tup Val [i64]) =>
                      Expr.store (Arg.var ps'.fst) (Arg.var p10.fst)
                        (Expr.let_ (op2 (.mul i64) (Arg.imm 2) (Arg.imm 8)) fun p12 =>
                         Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p12.fst)) fun p13 =>
                         Expr.store (Arg.var pmul.fst) (Arg.var p13.fst)
                           (Expr.let_ (op2 (.mul i64) (Arg.imm 3) (Arg.imm 8)) fun p14 =>
                            Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p14.fst))
                              fun p15 =>
                            Expr.store (Arg.var pmul.snd.fst) (Arg.var p15.fst)
                              (Expr.let_ (op2 (.add i64) (Arg.var idx) (Arg.imm 1)) fun pidx1 =>
                               Expr.jump Jloop (Arg.var pidx1.fst, ())))))
                      Blocks.nil)
                    fun Jz =>
                    Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pmul.fst) (Arg.imm 0))
                      fun pz1 =>
                    Expr.jnz (Arg.var pz1.fst)
                      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool)
                        (Arg.var pmul.snd.fst) (Arg.imm 0)) fun pz2 =>
                       Expr.jnz (Arg.var pz2.fst)
                         (Expr.jump Jz.fst (Arg.imm 0, ()))
                         (Expr.jump Jz.fst (Arg.var ps.fst, ())))
                      (Expr.jump Jz.fst (Arg.var ps.fst, ()))))
               Blocks.nil)
             fun Js =>
             Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pmag.fst) (Arg.imm 0)) fun pm0 =>
             Expr.jnz (Arg.var pm0.fst)
               (Expr.jump Js.fst (Arg.imm 0, ()))
               (Expr.group
                 (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                   Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                 fun Js1 =>
                 Expr.let_ (op1 (.sext 32 64) (Arg.imm 0)) fun pz =>
                 Expr.let_ (op2 (.cmp .slt i64 Ty.bool) (Arg.var cw) (Arg.var pz.fst)) fun pslt =>
                 Expr.jnz (Arg.var pslt.fst)
                   (Expr.jump Js1.fst (Arg.imm sTrue, ()))
                   (Expr.jump Js1.fst (Arg.imm sFalse, ()))))
           Blocks.nil)
         fun Jmag =>
         Expr.let_ (op1 (.sext 32 64) (Arg.imm 0)) fun pz =>
         Expr.let_ (op2 (.cmp .slt i64 Ty.bool) (Arg.var cw) (Arg.var pz.fst)) fun pslt =>
         Expr.jnz (Arg.var pslt.fst)
           (Expr.let_ (op2 (.sub i64) (Arg.imm 0) (Arg.var cw)) fun pneg =>
            Expr.jump Jmag.fst (Arg.var pneg.fst, ()))
           (Expr.jump Jmag.fst (Arg.var cw, ()))) mI := by
  have hmWork : (array64 workPtr wXsI ⋆ (array64 probPtr pWords ⋆ R)) mI := by framecalc using hmI
  have hmProb : (array64 probPtr pWords ⋆ (array64 workPtr wXsI ⋆ R)) mI := by framecalc using hmI
  have hpAddr (c : Nat) (hc : c < 2) :
      (recsPtr + (16 : BitVec 64) * idx) + BitVec.ofNat 64 c * (8 : BitVec 64) =
        probPtr + BitVec.ofNat 64 (8 * (4 + 2 * idx.toNat + c)) := by
    rw [hrecs, BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show BitVec.toNat (32 : BitVec 64) = 32 from rfl,
      show BitVec.toNat (16 : BitVec 64) = 16 from rfl,
      show BitVec.toNat (8 : BitVec 64) = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx.toNat + c * 8 < 2 ^ 64)]
    congr 1; omega
  have hwAddr (c : Nat) (hc : c < 4) :
      (workPtr + (32 : BitVec 64) * idx) + BitVec.ofNat 64 c * (8 : BitVec 64) =
        workPtr + BitVec.ofNat 64 (8 * (4 * idx.toNat + c)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show BitVec.toNat (32 : BitVec 64) = 32 from rfl,
      show BitVec.toNat (8 : BitVec 64) = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    congr 1; omega
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 4 + 2 * idx.toNat + 0)
    (by dsimp only [Arg.val]; exact hpAddr 0 (by decide)) (by omega) hmProb ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 4 + 2 * idx.toNat + 1)
    (by dsimp only [Arg.val]; exact hpAddr 1 (by decide)) (by omega) hmProb ?_
  have hcwEq : pWords[4 + 2 * idx.toNat + 1]'(by omega) = pWords[4 + 2 * idx.toNat + 1]! :=
    (getElem!_pos pWords (4 + 2 * idx.toNat + 1) (by omega)).symm
  let cw := pWords[4 + 2 * idx.toNat + 1]'(by omega)
  let neg := CmpOp.slt.evalBits cw 0#64
  let magRef : BitVec 64 := if neg then 0#64 - cw else cw
  let sRef : BitVec 64 := if magRef = 0#64 then 0#64 else if neg then sTrue else sFalse
  intro ⟨Jmag, ⟨⟩⟩ ⟨hJmag, _⟩
  dsimp only
  have hAfterMag : Jmag (magRef, ()) mI := by
    apply hJmag (magRef, ()) mI
    intro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩
    dsimp only
    have hAfterS : Js (sRef, ()) mI := by
      apply hJs (sRef, ()) mI
      refine wp_umulw _ _ _ fun lo hi hmul => ?_
      dsimp only [Arg.val] at hmul
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 4 * idx.toNat + 0)
        (by dsimp only [Arg.val]; exact hwAddr 0 (by decide)) (by omega) hmWork ?_
      intro m1 hm1
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      intro ⟨Jz, ⟨⟩⟩ ⟨hJz, _⟩
      dsimp only
      let s'Ref : BitVec 64 := if lo = 0#64 && hi = 0#64 then 0#64 else sRef
      have hAfterZ : Jz (s'Ref, ()) m1 := by
        apply hJz (s'Ref, ()) m1
        refine wp_store_array64 (i := 4 * idx.toNat + 1)
          (by dsimp only [Arg.val]; exact hwAddr 1 (by decide))
          (by rw [List.length_set]; omega) hm1 ?_
        intro m2 hm2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 4 * idx.toNat + 2)
          (by dsimp only [Arg.val]; exact hwAddr 2 (by decide))
          (by simp [List.length_set]; omega) hm2 ?_
        intro m3 hm3
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 4 * idx.toNat + 3)
          (by dsimp only [Arg.val]; exact hwAddr 3 (by decide))
          (by simp [List.length_set]; omega) hm3 ?_
        intro m4 hm4
        refine wp_step_add_i64 ?_; rw [wp_jump]
        dsimp only [vals, Arg.val] at hm4 ⊢
        let wXs' := ((((wXsI.set (4 * idx.toNat + 0)
            (pWords[4 + 2 * idx.toNat + 0]'(by omega))).set
            (4 * idx.toNat + 1) s'Ref).set (4 * idx.toNat + 2) lo).set (4 * idx.toNat + 3) hi)
        have hw'L : wXs'.length = wXsI.length := by simp [wXs']
        have hg0 : wXs'[4 * idx.toNat]! = pWords[4 + 2 * idx.toNat]! := by
          dsimp [wXs']
          rw [getElem!_pos _ (4 * idx.toNat) (by simp; omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_self,
            ← getElem!_pos pWords (4 + 2 * idx.toNat) (by omega)]
        have hg1 : wXs'[4 * idx.toNat + 1]! = s'Ref := by
          dsimp [wXs']
          rw [getElem!_pos _ _ (by simp; omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
        have hg2 : wXs'[4 * idx.toNat + 2]! = lo := by
          dsimp [wXs']
          rw [getElem!_pos _ _ (by simp; omega),
            List.getElem_set_ne (by omega), List.getElem_set_self]
        have hg3 : wXs'[4 * idx.toNat + 3]! = hi := by
          dsimp [wXs']; rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
        have hpres : ∀ k < 4 * idx.toNat, wXs'[k]! = wXsI[k]! := by
          intro k hkLt
          dsimp [wXs']
          rw [getElem!_pos _ k (by simp; omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            ← getElem!_pos wXsI k (by omega)]
        have hsc : (s'Ref = 0#64 ∨ s'Ref = 1#64) ∧
            signed128Val s'Ref lo hi =
              (if isRhs then -(dVal.toNat : Int) else (dVal.toNat : Int)) * cw.toInt := by
          cases isRhs
          · simpa only [Bool.false_eq_true, ↓reduceIte, s'Ref, sRef, magRef, neg,
              hsTrue, hsFalse] using signed128_scale_pos cw dVal lo hi hmul
          · simpa only [↓reduceIte, s'Ref, sRef, magRef, neg,
              hsTrue, hsFalse] using signed128_scale_neg cw dVal lo hi hmul
        have h1Eq : (1 : BitVec 64) = 1#64 := rfl
        rw [h1Eq]
        refine hk wXs' m4 hw'L hpres hg0 (by rw [hg1]; exact hsc.1)
          (by rw [hg1, hg2, hg3, hsc.2]; dsimp [cw]; rw [hcwEq])
          (by
            change (array64 workPtr wXs' ⋆ (array64 probPtr pWords ⋆ R)) m4 at hm4
            framecalc using hm4)
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro hlo0B
        dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
        have hlo0 : lo = 0#64 := of_decide_eq_true hlo0B
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hhi0B
          dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
          have hhi0 : hi = 0#64 := of_decide_eq_true hhi0B
          rw [wp_jump]; dsimp only [vals, Arg.val]
          have heq : (0 : BitVec 64) = s'Ref := by simp [s'Ref, hlo0, hhi0]
          rw [heq]; exact hAfterZ
        · intro hhiNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hhiNzB
          have hhiNz : hi ≠ 0#64 := of_decide_eq_false hhiNzB
          rw [wp_jump]; dsimp only [vals, Arg.val]
          have heq : sRef = s'Ref := by simp [s'Ref, hhiNz]
          rw [heq]; exact hAfterZ
      · intro hloNzB
        dsimp only [Arg.val, CmpOp.evalBits] at hloNzB
        have hloNz : lo ≠ 0#64 := of_decide_eq_false hloNzB
        rw [wp_jump]; dsimp only [vals, Arg.val]
        have heq : sRef = s'Ref := by simp [s'Ref, hloNz]
        rw [heq]; exact hAfterZ
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hm0B
      dsimp only [Arg.val, CmpOp.evalBits] at hm0B
      have hm0 : magRef = 0#64 := of_decide_eq_true hm0B
      rw [wp_jump]; dsimp only [vals, Arg.val]
      have heq : (0 : BitVec 64) = sRef := by simp [sRef, hm0]
      rw [heq]; exact hAfterS
    · intro hmnzB
      dsimp only [Arg.val, CmpOp.evalBits] at hmnzB
      have hmnz : magRef ≠ 0#64 := of_decide_eq_false hmnzB
      intro ⟨Js1, ⟨⟩⟩ ⟨hJs1, _⟩
      dsimp only
      refine wp_step_sext32_64 ?_; refine wp_step_cmp_i64 .slt ?_; rw [wp_jnz]; constructor
      · intro hsltB
        dsimp only [Arg.val] at hsltB
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hsltB
        rw [wp_jump]; dsimp only [vals, Arg.val]
        apply hJs1 _ mI
        rw [wp_jump]; dsimp only [vals, Arg.val]
        have hnegT : neg = true := hsltB
        have heq : sTrue = sRef := by simp [sRef, hmnz, hnegT]
        rw [heq]; exact hAfterS
      · intro hnsltB
        dsimp only [Arg.val] at hnsltB
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hnsltB
        rw [wp_jump]; dsimp only [vals, Arg.val]
        apply hJs1 _ mI
        rw [wp_jump]; dsimp only [vals, Arg.val]
        have hnegF : neg = false := hnsltB
        have heq : sFalse = sRef := by simp [sRef, hmnz, hnegF]
        rw [heq]; exact hAfterS
  refine wp_step_sext32_64 ?_; refine wp_step_cmp_i64 .slt ?_; rw [wp_jnz]; constructor
  · intro hsltB
    dsimp only [Arg.val] at hsltB
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hsltB
    refine wp_step_sub_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
    have hnegT : neg = true := hsltB
    have heq : 0#64 - cw = magRef := by simp [magRef, hnegT]
    change Jmag (0#64 - cw, ()) mI
    rw [heq]; exact hAfterMag
  · intro hnsltB
    dsimp only [Arg.val] at hnsltB
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hnsltB
    rw [wp_jump]; dsimp only [vals, Arg.val]
    have hnegF : neg = false := hnsltB
    have heq : cw = magRef := by simp [magRef, hnegF]
    change Jmag (cw, ()) mI
    rw [heq]; exact hAfterMag

public theorem frat_polyq_check_wp (Γ : Env)
    (hSwap : Γ.Has "frat_pq_swap4" fratPqSwap4Spec)
    (hAddSlot : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec) :
    ∀ xs m Q X, fratPolyQCheckSpec xs m Q X →
      Func.wp Γ frat_polyq_check.body xs m Q X := by
  rintro ⟨probPtr, totalWords, workPtr, workWords, ⟨⟩⟩ m Q X
    ⟨probBs, wXs, R, hdiv, h32, hprobLt, htotW, hworkW, hmag, hm, hQ⟩
  have hprobMul : probBs.length = 8 * totalWords.toNat := by omega
  obtain ⟨pWords, hpLen, hpVal, hbytesEq⟩ :=
    bytes_to_array64_field (a := probPtr) hprobMul (by omega)
  have hmProb : (array64 probPtr pWords ⋆ (array64 workPtr wXs ⋆ R)) m := by
    rw [← hbytesEq]; framecalc using hm
  have hwMax : wXs.length ≤ 2 ^ 61 := by
    have hmW : (array64 workPtr wXs ⋆ (bytes probPtr probBs ⋆ R)) m := by framecalc using hm
    exact array64_length_le_pow61 hmW
  dsimp only [Func.wp, frat_polyq_check, frat_polyq_check_body]
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmProb ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmProb ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hmProb ?_
  have hp1 : pWords[1]'(by omega) = pWords[1]! := (getElem!_pos pWords 1 (by omega)).symm
  have hp2 : pWords[2]'(by omega) = pWords[2]! := (getElem!_pos pWords 2 (by omega)).symm
  have hp3 : pWords[3]'(by omega) = pWords[3]! := (getElem!_pos pWords 3 (by omega)).symm
  have hw1Val : pWords[1]!.toNat = (littleEndian probBs >>> 64) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hpVal]
  have hw2Val : pWords[2]!.toNat = (littleEndian probBs >>> 128) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hpVal]
  have hw3Val : pWords[3]!.toNat = (littleEndian probBs >>> 192) &&& mask64 := by
    rw [limbsVal_elem_toNat (by omega), hpVal]
  let nL := pWords[1]'(by omega)
  let dL := pWords[2]'(by omega)
  let dR := pWords[3]'(by omega)
  have hRej0 : Q (0#64, ()) m := hQ 0#64 wXs m rfl (Or.inl rfl) (by simp) hm
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hRej0
  · intro hdLNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hdLNzB
    have hdLPos : 0 < dL.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hdLNzB)
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hRej0
    · intro hdRNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hdRNzB
      have hdRPos : 0 < dR.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hdRNzB)
      refine wp_step_sub_i64 ?_; refine wp_step_and_i64 ?_
      refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hRej0
      · intro hevenB
        dsimp only [Arg.val, CmpOp.evalBits] at hevenB
        have hremN : (totalWords - (4 : BitVec 64)).toNat = totalWords.toNat - 4 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                rw [show BitVec.toNat (4 : BitVec 64) = 4 from rfl]; omega))]; rfl
        have heven : (totalWords.toNat - 4) % 2 = 0 := by
          have h := congrArg BitVec.toNat (Classical.not_not.mp (of_decide_eq_false hevenB))
          rw [BitVec.toNat_and, hremN, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
            show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.and_one_is_mod] at h
          exact h
        refine wp_step_udiv64 (by decide) ?_
        let totRecs := (totalWords - (4 : BitVec 64)) / (2 : BitVec 64)
        have htotRecsN : totRecs.toNat = (totalWords.toNat - 4) / 2 := by
          change ((totalWords - (4 : BitVec 64)) / (2 : BitVec 64)).toNat = _
          rw [BitVec.toNat_udiv, hremN]; rfl
        refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hRej0
        · intro hnLLeB
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hnLLeB
          have hnLLe : nL.toNat ≤ totRecs.toNat := Nat.le_of_not_lt (of_decide_eq_false hnLLeB)
          have h2nL : 2 * nL.toNat ≤ totalWords.toNat - 4 := by omega
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · -- tot_recs == 0 => nL == 0 && nR == 0 => trivially equal!
            intro htot0B
            dsimp only [Arg.val, CmpOp.evalBits] at htot0B
            have htot0 : totRecs.toNat = 0 := by
              have h : totRecs = (0 : BitVec 64) := of_decide_eq_true htot0B
              rw [h]; rfl
            have hnL0 : nL.toNat = 0 := by omega
            have hrem0 : totalWords.toNat - 4 = 0 := by omega
            rw [wp_ret]
            refine hQ 1#64 wXs m rfl (Or.inr rfl) (fun _ => ?_) hm
            refine ⟨hdiv, h32, hmag,
              by rw [← hw2Val, ← hp2]; exact hdLPos,
              by rw [← hw3Val, ← hp3]; exact hdRPos,
              by rw [← hw1Val, ← hp1, ← htotW]; exact h2nL,
              by rw [← htotW]; exact heven,
              fun {α} [Lean.Grind.Field α] ctx => ?_⟩
            dsimp only
            have hnL0' : ((littleEndian probBs >>> 64) &&& mask64) = 0 := by
              rw [← hw1Val, ← hp1]; exact hnL0
            have hnR0' : (probBs.length / 8 - 4 - 2 * 0) / 2 = 0 := by
              rw [← htotW]; omega
            rw [hnL0', hnR0']; simp [parseW16Pairs, evalTerms, Lean.Grind.Semiring.add_zero]
          · intro htotNzB
            dsimp only [Arg.val, CmpOp.evalBits] at htotNzB
            have htotPos : 1 ≤ totRecs.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false htotNzB)
            refine wp_step_udiv64 (by decide) ?_
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hRej0
            · intro hcapB
              dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcapB
              have h4TotLe : 4 * totRecs.toNat ≤ wXs.length := by
                have h : totRecs.toNat ≤ (workWords / (4 : BitVec 64)).toNat :=
                  Nat.le_of_not_lt (of_decide_eq_false hcapB)
                simp only [BitVec.toNat_udiv, show BitVec.toNat (4 : BitVec 64) = 4 from rfl] at h
                omega
              refine wp_step_add_i64 ?_
              have hpWordPair (k : Nat) (hk : k < totRecs.toNat) :
                  ((littleEndian probBs >>> (256 + 128 * k)) &&& mask64 =
                    pWords[4 + 2 * k]!.toNat) ∧
                  (BitVec.ofNat 64 ((littleEndian probBs >>> (256 + 128 * k + 64)) &&& mask64) =
                    pWords[4 + 2 * k + 1]!) := by
                have h1 := limbsVal_elem_toNat (xs := pWords) (i := 4 + 2 * k) (by omega)
                have h2 := limbsVal_elem_toNat (xs := pWords) (i := 4 + 2 * k + 1) (by omega)
                rw [hpVal, show 64 * (4 + 2 * k) = 256 + 128 * k by omega] at h1
                rw [hpVal, show 64 * (4 + 2 * k + 1) = 256 + 128 * k + 64 by omega] at h2
                refine ⟨h1.symm, ?_⟩
                apply BitVec.eq_of_toNat_eq
                rw [← h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pWords[4 + 2 * k + 1]!.isLt]
              -- Phase 1 Loop 1: `0 <= i < nL`
              let Inv1 : Nat → Tup Val [i64] → Mem 64 → Prop :=
                fun rem ⟨i, ⟨⟩⟩ m1 =>
                  ∃ wXs1, rem = nL.toNat - i.toNat ∧ i.toNat ≤ nL.toNat ∧
                    wXs1.length = wXs.length ∧
                    (∀ r < i.toNat, wXs1[4 * r + 1]! = 0#64 ∨ wXs1[4 * r + 1]! = 1#64) ∧
                    pqTermsOfWords i.toNat wXs1 =
                      (parseW16Pairs i.toNat (littleEndian probBs >>> 256)).map
                        (fun (mon, c) => (mon, (dR.toNat : Int) * c)) ∧
                    (array64 probPtr pWords ⋆ array64 workPtr wXs1 ⋆ R) m1
              refine wp_loop_group Inv1 ?_ ?_
              · rintro J1 rem ⟨i1, ⟨⟩⟩ m1 hIH1 ⟨wXs1, _, hi1Le, hw1L, hsg1, hterms1, hm1⟩
                dsimp only [Blocks.get_here]
                refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
                · intro hi1LtB
                  dsimp only [Arg.val, CmpOp.evalBits] at hi1LtB
                  have hi1Lt : i1.toNat < nL.toNat := of_decide_eq_true hi1LtB
                  refine polyq_scale_one_iter_wp (isRhs := false) (Jloop := J1)
                    rfl rfl rfl
                    (by omega) (by omega) (by omega) (by omega) hm1 ?_
                  intro wXs1' m1' hw1'L hpres1 hmEq1 hsg1' hval1 hm1'
                  have hi1_1 : (i1 + 1#64).toNat = i1.toNat + 1 := by
                    have := nL.isLt
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
                  refine hIH1 (nL.toNat - (i1 + 1#64).toNat) (i1 + 1#64, ()) m1' (by omega)
                    ⟨wXs1', rfl, by omega, hw1'L.trans hw1L, ?_, ?_, hm1'⟩
                  · intro r hr
                    rw [hi1_1] at hr
                    by_cases hre : r = i1.toNat
                    · subst hre; exact hsg1'
                    · rw [hpres1 (4 * r + 1) (by omega)]; exact hsg1 r (by omega)
                  · rw [hi1_1, pqTermsOfWords_snoc (by omega),
                      pqTermsOfWords_take_eq (by omega) hw1'L hpres1, hterms1,
                      parseW16Pairs_snoc i1.toNat (littleEndian probBs >>> 256),
                      List.map_append, List.map_singleton, ← Nat.shiftRight_add,
                      ← Nat.shiftRight_add,
                      show 256 + (128 * i1.toNat + 64) = 256 + 128 * i1.toNat + 64 by omega,
                      (hpWordPair i1.toNat (by omega)).1, (hpWordPair i1.toNat (by omega)).2,
                      hmEq1]
                    simpa using hval1
                · -- Exit Loop 1 (`i1 == nL`), enter Loop 2 (`nL <= i2 < totRecs`)
                  intro hi1GeB
                  dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hi1GeB
                  have hi1Eq : i1.toNat = nL.toNat := by
                    have h : ¬ (i1.toNat < nL.toNat) := of_decide_eq_false hi1GeB; omega
                  rw [hi1Eq] at hsg1 hterms1
                  let lhsScaled := (parseW16Pairs nL.toNat (littleEndian probBs >>> 256)).map
                    fun (mon, c) => (mon, (dR.toNat : Int) * c)
                  let Inv2 : Nat → Tup Val [i64] → Mem 64 → Prop :=
                    fun rem2 ⟨i2, ⟨⟩⟩ m2 =>
                      ∃ wXs2, rem2 = totRecs.toNat - i2.toNat ∧
                        nL.toNat ≤ i2.toNat ∧ i2.toNat ≤ totRecs.toNat ∧
                        wXs2.length = wXs.length ∧
                        (∀ r < i2.toNat, wXs2[4 * r + 1]! = 0#64 ∨ wXs2[4 * r + 1]! = 1#64) ∧
                        pqTermsOfWords i2.toNat wXs2 =
                          lhsScaled ++
                            (parseW16Pairs (i2.toNat - nL.toNat)
                              (littleEndian probBs >>> (256 + 128 * nL.toNat))).map
                              (fun (mon, c) => (mon, -(dL.toNat : Int) * c)) ∧
                        (array64 probPtr pWords ⋆ array64 workPtr wXs2 ⋆ R) m2
                  refine wp_loop_group Inv2 ?_ ?_
                  · rintro J2 rem2 ⟨i2, ⟨⟩⟩ m2 hIH2
                      ⟨wXs2, _, hi2Ge, hi2Le, hw2L, hsg2, hterms2, hm2⟩
                    dsimp only [Blocks.get_here]
                    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
                    · intro hi2LtB
                      dsimp only [Arg.val, CmpOp.evalBits] at hi2LtB
                      have hi2Lt : i2.toNat < totRecs.toNat := of_decide_eq_true hi2LtB
                      refine polyq_scale_one_iter_wp (isRhs := true) (Jloop := J2)
                        rfl rfl rfl
                        (by omega) (by omega) (by omega) (by omega) hm2 ?_
                      intro wXs2' m2' hw2'L hpres2 hmEq2 hsg2' hval2 hm2'
                      have hi2_1 : (i2 + 1#64).toNat = i2.toNat + 1 := by
                        have := totRecs.isLt
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
                      refine hIH2 (totRecs.toNat - (i2 + 1#64).toNat) (i2 + 1#64, ()) m2'
                        (by omega) ⟨wXs2', rfl, by omega, by omega, hw2'L.trans hw2L, ?_, ?_, hm2'⟩
                      · intro r hr
                        rw [hi2_1] at hr
                        by_cases hre : r = i2.toNat
                        · subst hre; exact hsg2'
                        · rw [hpres2 (4 * r + 1) (by omega)]; exact hsg2 r (by omega)
                      · have hsub1 : i2.toNat + 1 - nL.toNat = (i2.toNat - nL.toNat) + 1 := by
                          omega
                        rw [hi2_1, hsub1, pqTermsOfWords_snoc (by omega),
                          pqTermsOfWords_take_eq (by omega) hw2'L hpres2, hterms2,
                          parseW16Pairs_snoc (i2.toNat - nL.toNat)
                            (littleEndian probBs >>> (256 + 128 * nL.toNat)),
                          List.map_append, List.map_singleton, List.append_assoc,
                          ← Nat.shiftRight_add, ← Nat.shiftRight_add,
                          show 256 + 128 * nL.toNat + 128 * (i2.toNat - nL.toNat) =
                            256 + 128 * i2.toNat by omega,
                          show 256 + 128 * nL.toNat + (128 * (i2.toNat - nL.toNat) + 64) =
                            256 + 128 * i2.toNat + 64 by omega,
                          (hpWordPair i2.toNat hi2Lt).1, (hpWordPair i2.toNat hi2Lt).2,
                          hmEq2]
                        simpa using hval2
                    · -- Exit Loop 2 (`i2 == totRecs`), run Phase 2 Shellsort + Phase 3 Sweep!
                      intro hi2GeB
                      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hi2GeB
                      have hi2Eq : i2.toNat = totRecs.toNat := by
                        have h : ¬ (i2.toNat < totRecs.toNat) := of_decide_eq_false hi2GeB; omega
                      rw [hi2Eq] at hsg2 hterms2
                      have hm2Work : (array64 workPtr wXs2 ⋆ (array64 probPtr pWords ⋆ R)) m2 := by
                        framecalc using hm2
                      refine polyq_phase2_shellsort_wp (totRecs := totRecs)
                        hSwap (by omega) hm2Work ?_
                      intro wXsSorted mS hwSL hpermRaw hmS
                      have hsgSorted : ∀ r < totRecs.toNat,
                          wXsSorted[4 * r + 1]! = 0#64 ∨ wXsSorted[4 * r + 1]! = 1#64 := by
                        intro r hr
                        have hmem : (pqRawSlots totRecs.toNat wXsSorted)[r]! ∈
                            pqRawSlots totRecs.toNat wXsSorted := by
                          rw [getElem!_pos _ r (by rw [pqRawSlots_length (by omega)]; exact hr)]
                          exact List.getElem_mem _
                        have hmem2 := hpermRaw.mem_iff.mp hmem
                        rw [List.mem_iff_getElem] at hmem2
                        obtain ⟨r2, hr2Lt, hr2Eq⟩ := hmem2
                        have hr2N : r2 < totRecs.toNat := by
                          rw [pqRawSlots_length (by omega)] at hr2Lt; exact hr2Lt
                        rw [← getElem!_pos _ r2 hr2Lt,
                          pqRawSlots_getElem! (by omega) hr2N,
                          pqRawSlots_getElem! (by omega) hr] at hr2Eq
                        have hsEq : wXsSorted[4 * r + 1]! = wXs2[4 * r2 + 1]! :=
                          congrArg (fun x => x.2.1) hr2Eq.symm
                        rw [hsEq]; exact hsg2 r2 hr2N
                      refine polyq_phase3_sweep_wp (totRecs := totRecs)
                        hAddSlot htotPos (by omega) hsgSorted hmS ?_
                      intro rc wXsF mF hwFL hrc hsumZero hmF
                      have hmFOut : (bytes probPtr probBs ⋆ array64 workPtr wXsF ⋆ R) mF := by
                        rw [hbytesEq]; framecalc using hmF
                      refine hQ rc wXsF mF (hwFL.trans (hwSL.trans hw2L)) hrc (fun h1 => ?_) hmFOut
                      refine ⟨hdiv, h32, hmag,
                        by rw [← hw2Val, ← hp2]; exact hdLPos,
                        by rw [← hw3Val, ← hp3]; exact hdRPos,
                        by rw [← hw1Val, ← hp1, ← htotW]; exact h2nL,
                        by rw [← htotW]; exact heven,
                        fun {α} [Lean.Grind.Field α] ctx => ?_⟩
                      dsimp only
                      have hz := hsumZero h1 ctx
                      rw [evalTerms_perm ctx (pqTermsOfWords_perm_of_raw hpermRaw),
                        hterms2, evalTerms_append] at hz
                      dsimp only [lhsScaled, nL, dL, dR] at hz
                      rw [hp1, hp2, hp3, hw1Val, hw2Val, hw3Val] at hz
                      have hnREq' : (probBs.length / 8 - 4 -
                          2 * ((littleEndian probBs >>> 64) &&& mask64)) / 2 =
                          totRecs.toNat - ((littleEndian probBs >>> 64) &&& mask64) := by
                        rw [← hw1Val, ← hp1, ← htotW, htotRecsN]; omega
                      rw [hnREq']; exact hz
                  · intro J2 hJ2
                    rw [wp_jump]; dsimp only [vals, Arg.val]
                    exact hJ2 (totRecs.toNat - i1.toNat) (i1, ()) m1
                      ⟨wXs1, rfl, by omega, by omega, hw1L,
                        by rw [hi1Eq]; exact hsg1,
                        by rw [hi1Eq, Nat.sub_self, hterms1]; simp [lhsScaled, parseW16Pairs],
                        hm1⟩
              · intro J1 hJ1
                rw [wp_jump]; dsimp only [vals, Arg.val]
                have hm0 : (array64 probPtr pWords ⋆ array64 workPtr wXs ⋆ R) m := by
                  rw [← hbytesEq]; framecalc using hm
                exact hJ1 nL.toNat (0#64, ()) m
                  ⟨wXs, by simp, Nat.zero_le _, rfl, (fun _ h => by simp at h), rfl, hm0⟩

/-! ## 5. `field_rat_eq_bytes_wp` -/

private theorem frat_polyq_check_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_polyq_check" fratPolyQCheckSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr totalWords workPtr workWords : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (probBs : List UInt8) (wXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length) (hlt : probBs.length < 2 ^ 64)
    (htot : totalWords.val.toNat = probBs.length / 8)
    (hwork : workWords.val.toNat ≤ wXs.length)
    (hmag : (littleEndian probBs &&& mask64) = fratMagicPolyQ)
    (hm : (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs ⋆ R) m)
    (hk : ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratPolyQEq probBs) →
      (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "frat_polyq_check"
      (probPtr, totalWords, workPtr, workWords, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨probBs, wXs, R, hdiv, h32, hlt, htot, hwork, hmag, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem frat_eval_i64_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_eval_i64" fratEvalI64Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr totalWords workPtr workWords : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (probBs : List UInt8) (wXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length) (hlt : probBs.length < 2 ^ 64)
    (htot : totalWords.val.toNat = probBs.length / 8)
    (hwork : workWords.val.toNat ≤ wXs.length)
    (hmag : (littleEndian probBs &&& mask64) = fratMagicRpn)
    (hlOps : (littleEndian probBs >>> 64) &&& mask64 ≠ 0)
    (hrOps : (littleEndian probBs >>> 192) &&& mask64 ≠ 0)
    (hlW : 0 < (littleEndian probBs >>> 128) &&& mask64)
    (hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) < totalWords.val.toNat)
    (hm : (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs ⋆ R) m)
    (hk : ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → validFratRpnEq probBs) →
      (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "frat_eval_i64"
      (probPtr, totalWords, workPtr, workWords, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨probBs, wXs, R, hdiv, h32, hlt, htot, hwork, hmag,
      hlOps, hrOps, hlW, hltW, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem frat_eval_bn_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_eval_bn" fratEvalBnSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr totalWords workPtr workWords : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (probBs : List UInt8) (wXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length) (hlt : probBs.length < 2 ^ 64)
    (htot : totalWords.val.toNat = probBs.length / 8)
    (hwork : workWords.val.toNat ≤ wXs.length)
    (hmag : (littleEndian probBs &&& mask64) = fratMagicRpn)
    (hlOps : (littleEndian probBs >>> 64) &&& mask64 ≠ 0)
    (hrOps : (littleEndian probBs >>> 192) &&& mask64 ≠ 0)
    (hlW : 0 < (littleEndian probBs >>> 128) &&& mask64)
    (hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) < totalWords.val.toNat)
    (hm : (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs ⋆ R) m)
    (hk : ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratRpnEq probBs) →
      (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "frat_eval_bn"
      (probPtr, totalWords, workPtr, workWords, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨probBs, wXs, R, hdiv, h32, hlt, htot, hwork, hmag,
      hlOps, hrOps, hlW, hltW, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem region_to_array64_pad_sep {a : BitVec 64} {len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : len < 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = len / 8 ∧
      (array64 a xs ⋆
        region (a + BitVec.ofNat 64 (8 * (len / 8))) (len % 8) ⋆ R) m := by
  have hsum : len = 8 * (len / 8) + len % 8 := by omega
  have hsplit : region a len =
      (region a (8 * (len / 8)) ⋆
        region (a + BitVec.ofNat 64 (8 * (len / 8))) (len % 8)) := by
    conv => lhs; rw [hsum]
    exact region_split (by omega)
  rw [hsplit] at hm
  have hm1 : (region a (8 * (len / 8)) ⋆
      (region (a + BitVec.ofNat 64 (8 * (len / 8))) (len % 8) ⋆ R)) m := by
    framecalc using hm
  obtain ⟨xs, hres⟩ := sep_ex_l.mp
    (sep_mono (fun _ => region_to_array64 (len / 8) (by omega)) hm1)
  obtain ⟨hxl, ha⟩ := sep_pure_l.mp hres
  exact ⟨xs, hxl, by framecalc using ha⟩

public theorem field_rat_eq_bytes_wp (Γ : Env)
    (hPolyQ : Γ.Has "frat_polyq_check" fratPolyQCheckSpec)
    (hEvalI64 : Γ.Has "frat_eval_i64" fratEvalI64Spec)
    (hEvalBn : Γ.Has "frat_eval_bn" fratEvalBnSpec) :
    ∀ xs m Q X, fieldRatEqBytesSpec xs m Q X →
      Func.wp Γ field_rat_eq_bytes.body xs m Q X := by
  rintro ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨probBs, certBs, R, hprobLen, _, hprobLt, _, hworkLt, hm, hQ⟩
  dsimp only [Func.wp, field_rat_eq_bytes, field_rat_eq_bytes_body]
  have hRej0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) (by simp) hm
  refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hRej0
  · intro h32B
    dsimp only [Arg.val, CmpOp.evalBits] at h32B
    have h32 : 32 ≤ probBs.length := by
      have h := Nat.le_of_not_lt (of_decide_eq_false h32B)
      rw [hprobLen] at h; exact h
    refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hRej0
    · intro hdivB
      dsimp only [Arg.val, CmpOp.evalBits] at hdivB
      have hdiv : probBs.length % 8 = 0 := by
        have h := congrArg BitVec.toNat (Classical.not_not.mp (of_decide_eq_false hdivB))
        rw [BitVec.toNat_and, hprobLen, show BitVec.toNat (7 : BitVec 64) = 2 ^ 3 - 1 by decide,
          show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
          Nat.and_two_pow_sub_one_eq_mod] at h
        exact h
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
      let totalWords := probLen >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)
      let workWords := workLen >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)
      have htotW : totalWords.toNat = probBs.length / 8 := by
        change (probLen >>> 3).toNat = probBs.length / 8
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprobLen]
      have hworkW : workWords.toNat = workLen.toNat / 8 := by
        change (workLen >>> 3).toNat = workLen.toNat / 8
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hprobMul : probBs.length = 8 * totalWords.toNat := by omega
      obtain ⟨pWords, hpLen, hpVal, hbytesEq⟩ :=
        bytes_to_array64_field (a := probPtr) hprobMul (by omega)
      -- Convert `region workPtr workLen.toNat` to `array64 workPtr wXs ⋆ region ... tailLen`
      have hmReg : (region workPtr workLen.toNat ⋆
          (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R)) m := by framecalc using hm
      obtain ⟨wXs, hwXsL, hmWorkPad⟩ := region_to_array64_pad_sep hworkLt hmReg
      have hFinishWork : ∀ (rc : BitVec 64) (wXs' : List (BitVec 64)) (m' : Mem 64),
          wXs'.length = wXs.length →
          (rc = 0#64 ∨ rc = 1#64) →
          (rc = 1#64 → validFratEq probBs) →
          (bytes probPtr probBs ⋆ array64 workPtr wXs' ⋆
            (region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8))) (workLen.toNat % 8) ⋆
              bytes certPtr certBs ⋆ R)) m' →
          Q (rc, ()) m' := by
        intro rc wXs' m' hw'L hrc hok hm'
        have hmReg' : (array64 workPtr wXs' ⋆
            (region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8))) (workLen.toNat % 8) ⋆
              bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R)) m' := by framecalc using hm'
        have hmToReg : (region workPtr (8 * (workLen.toNat / 8)) ⋆
            (region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8))) (workLen.toNat % 8) ⋆
              bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R)) m' := by
          have h0 := sep_mono (@array64_to_region_len workPtr wXs'
            (by rw [hw'L, hwXsL]; omega)) hmReg'
          rwa [hw'L, hwXsL] at h0
        have hjoinReg : region workPtr workLen.toNat =
            (region workPtr (8 * (workLen.toNat / 8)) ⋆
              region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8)))
                (workLen.toNat % 8)) := by
          conv => lhs; rw [show workLen.toNat =
            8 * (workLen.toNat / 8) + workLen.toNat % 8 by omega]
          exact region_split (by omega)
        have hmFinal : (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆
            region workPtr workLen.toNat ⋆ R) m' := by
          rw [hjoinReg]; framecalc using hmToReg
        exact hQ rc m' hrc hok hmFinal
      have hmProb : (array64 probPtr pWords ⋆
          (array64 workPtr wXs ⋆
            region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8))) (workLen.toNat % 8) ⋆
            bytes certPtr certBs ⋆ R)) m := by
        rw [← hbytesEq]; framecalc using hmWorkPad
      have hmCall0 : (bytes probPtr probBs ⋆ array64 workPtr wXs ⋆
          (region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8))) (workLen.toNat % 8) ⋆
            bytes certPtr certBs ⋆ R)) m := by framecalc using hmWorkPad
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmProb ?_
      have hw0Val : (pWords[0]'(by omega)).toNat = (littleEndian probBs &&& mask64) := by
        rw [← getElem!_pos pWords 0 (by omega), limbsVal_elem_toNat (by omega), hpVal, Nat.mul_zero,
          Nat.shiftRight_zero]
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · -- Mode 1 (`magic == fratMagicPolyQ`)
        intro hmagPQB
        dsimp only [Arg.val, CmpOp.evalBits] at hmagPQB
        have hmagPQ : (littleEndian probBs &&& mask64) = fratMagicPolyQ := by
          rw [← hw0Val, of_decide_eq_true hmagPQB]; rfl
        apply frat_polyq_check_call_wp hPolyQ probBs wXs hdiv h32 hprobLt
          (by dsimp only [Arg.val]; exact htotW)
          (by dsimp only [Arg.val]; change workWords.toNat ≤ wXs.length;
              rw [hworkW, hwXsL]; exact Nat.le_refl _)
          hmagPQ
          (by dsimp only [Arg.val]; exact hmCall0)
        intro rc wXs' m' hw'L hrc hok hm'
        rw [wp_ret]; dsimp only [Arg.val] at hm'
        exact hFinishWork rc wXs' m' hw'L hrc (fun h1 => Or.inr (hok h1)) hm'
      · -- Check Mode 0 (`magic == fratMagicRpn`)
        intro _
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hRej0
        · intro hmagRpnB
          dsimp only [Arg.val, CmpOp.evalBits] at hmagRpnB
          have hmagRpn : (littleEndian probBs &&& mask64) = fratMagicRpn := by
            rw [← hw0Val, Classical.not_not.mp (of_decide_eq_false hmagRpnB)]; rfl
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmProb ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmProb ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 3) (by dsimp [Arg.val]) (by omega) hmProb ?_
          have hw1Val : (pWords[1]'(by omega)).toNat = (littleEndian probBs >>> 64) &&& mask64 := by
            rw [← getElem!_pos pWords 1 (by omega), limbsVal_elem_toNat (by omega), hpVal]
          have hw2Val : (pWords[2]'(by omega)).toNat =
              (littleEndian probBs >>> 128) &&& mask64 := by
            rw [← getElem!_pos pWords 2 (by omega), limbsVal_elem_toNat (by omega), hpVal]
          have hw3Val : (pWords[3]'(by omega)).toNat =
              (littleEndian probBs >>> 192) &&& mask64 := by
            rw [← getElem!_pos pWords 3 (by omega), limbsVal_elem_toNat (by omega), hpVal]
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hRej0
          · intro hlOpsB
            dsimp only [Arg.val, CmpOp.evalBits] at hlOpsB
            have hlOpsNz : (littleEndian probBs >>> 64) &&& mask64 ≠ 0 := by
              rw [← hw1Val]; exact Nat.ne_of_gt (bv64_toNat_pos_of_ne (of_decide_eq_false hlOpsB))
            refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hRej0
            · intro hrOpsB
              dsimp only [Arg.val, CmpOp.evalBits] at hrOpsB
              have hrOpsNz : (littleEndian probBs >>> 192) &&& mask64 ≠ 0 := by
                rw [← hw3Val]; exact Nat.ne_of_gt (bv64_toNat_pos_of_ne (of_decide_eq_false hrOpsB))
              refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_ret]; exact hRej0
              · intro hlWB
                dsimp only [Arg.val, CmpOp.evalBits] at hlWB
                have hlWPos : 0 < (littleEndian probBs >>> 128) &&& mask64 := by
                  rw [← hw2Val]; exact bv64_toNat_pos_of_ne (of_decide_eq_false hlWB)
                refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
                · intro _; rw [wp_ret]; exact hRej0
                · intro htot6B
                  dsimp only [Arg.val, CmpOp.evalBits] at htot6B
                  have htot6 : 6 ≤ totalWords.toNat := by
                    have h := of_decide_eq_false htot6B
                    change ¬ (totalWords.toNat < 6) at h; omega
                  refine wp_step_sub_i64 ?_; refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]
                  constructor
                  · intro _; rw [wp_ret]; exact hRej0
                  · intro hltWB
                    dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hltWB
                    have hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) <
                        totalWords.toNat := by
                      have h : (pWords[2]'(by omega)).toNat ≤
                          (totalWords - (5 : BitVec 64)).toNat :=
                        Nat.le_of_not_lt (of_decide_eq_false hltWB)
                      rw [hw2Val, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                            rw [show BitVec.toNat (5 : BitVec 64) = 5 from rfl]; omega)),
                        show BitVec.toNat (5 : BitVec 64) = 5 from rfl] at h
                      omega
                    apply frat_eval_i64_call_wp hEvalI64 probBs wXs hdiv h32 hprobLt
                      (by dsimp only [Arg.val]; exact htotW)
                      (by dsimp only [Arg.val]; change workWords.toNat ≤ wXs.length;
                          rw [hworkW, hwXsL]; exact Nat.le_refl _)
                      hmagRpn hlOpsNz hrOpsNz hlWPos
                      (by dsimp only [Arg.val]; exact hltW)
                      (by dsimp only [Arg.val]; exact hmCall0)
                    intro rcI wXs1 m1 hw1L hrcI hokI hm1
                    dsimp only [Arg.val] at hm1
                    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
                    · -- rc != 2: return rc (0 or 1)
                      intro hne2B
                      dsimp only [Arg.val, CmpOp.evalBits] at hne2B
                      have hrc01 : rcI = 0#64 ∨ rcI = 1#64 := by
                        rcases hrcI with h0 | h1 | h2
                        · exact Or.inl h0
                        · exact Or.inr h1
                        · exact absurd h2 (of_decide_eq_true hne2B)
                      rw [wp_ret]
                      exact hFinishWork rcI wXs1 m1 hw1L hrc01 (fun h1 => Or.inl (hokI h1)) hm1
                    · -- rc == 2: fallback to `frat_eval_bn`
                      intro _
                      apply frat_eval_bn_call_wp hEvalBn probBs wXs1 hdiv h32 hprobLt
                        (by dsimp only [Arg.val]; exact htotW)
                        (by dsimp only [Arg.val]; change workWords.toNat ≤ wXs1.length;
                            rw [hworkW, hw1L, hwXsL]; exact Nat.le_refl _)
                        hmagRpn hlOpsNz hrOpsNz hlWPos
                        (by dsimp only [Arg.val]; exact hltW)
                        (by dsimp only [Arg.val]; exact hm1)
                      intro rcB wXs2 m2 hw2L hrcB hokB hm2
                      rw [wp_ret]; dsimp only [Arg.val] at hm2
                      exact hFinishWork rcB wXs2 m2 (hw2L.trans hw1L) hrcB
                        (fun h1 => Or.inl (hokB h1)) hm2

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
