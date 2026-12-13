/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath

/-!
# Shared `BigNum` Representation & `limbLenNat` Lemmas (`Runtime.Proofs.Lib.BigNum`)

Lemmas about `RtC0State.Bounded48`, `limbLenNat`, `mpzNatCanon`, `natRep`, `intRep`, and
`DecNatRel` moved out of `LcnfC0BigNumSpec.lean`.

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

private theorem RtC0State.bounded48_of_preserves {st st' : RtC0State}
    (hb : st.Bounded48) (hp : st'.PreservesMeta st) : st'.Bounded48 := by
  rcases hp with ⟨_, _, _, hs, _⟩
  show st'.hdr.s_end.toNat < 2 ^ 48
  rw [← hs]
  exact hb

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

public theorem limbLenNat_zero : limbLenNat 0 = 0 := rfl

public theorem limbLenNat_pos_iff {n : Nat} : 0 < limbLenNat n ↔ 0 < n := by
  unfold limbLenNat
  split <;> omega

public theorem limbLenNat_eq_one_of_pos_lt {n : Nat} (hp : 0 < n) (hlt : n < 2 ^ 64) :
    limbLenNat n = 1 := by
  unfold limbLenNat
  have hnz : n ≠ 0 := by omega
  have hlog : n.log2 < 64 := (Nat.log2_lt hnz).mpr hlt
  simp [hnz, Nat.div_eq_of_lt hlog]

public theorem limbLenNat_lt_pow {n : Nat} : n < 2 ^ (64 * limbLenNat n) := by
  by_cases h0 : n = 0
  · subst h0; simp [limbLenNat]
  · unfold limbLenNat
    simp only [h0, ↓reduceIte]
    have hlog := Nat.lt_log2_self (n := n)
    have hle : n.log2 + 1 ≤ 64 * (n.log2 / 64 + 1) := by omega
    exact Nat.lt_of_lt_of_le (Nat.log2_lt h0 |>.mp (Nat.lt_succ_self _))
      (Nat.pow_le_pow_right (by decide) hle)

public theorem pow_le_of_limbLenNat {n : Nat} (hn : 0 < n) :
    2 ^ (64 * (limbLenNat n - 1)) ≤ n := by
  unfold limbLenNat
  have hnz : n ≠ 0 := by omega
  simp only [hnz, ↓reduceIte, Nat.add_sub_cancel]
  have h1 : 64 * (n.log2 / 64) ≤ n.log2 := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h1) ((Nat.le_log2 hnz).mp (Nat.le_refl _))

public theorem limbLenNat_mono {a b : Nat} (h : a ≤ b) : limbLenNat a ≤ limbLenNat b := by
  by_cases ha : a = 0
  · subst ha; simp [limbLenNat]
  · have hb : b ≠ 0 := by omega
    unfold limbLenNat
    simp only [ha, hb, ↓reduceIte]
    have hl : a.log2 ≤ b.log2 :=
      (Nat.le_log2 hb).mpr (Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) h)
    omega

public theorem limbLenNat_eq_length_of_trimmed {xs : List (BitVec 64)}
    (hne : xs ≠ []) (hlast : xs.getLast! ≠ 0#64) :
    limbLenNat (limbsVal xs) = xs.length := by
  have hsplit : xs = xs.dropLast ++ [xs.getLast!] := by
    rw [list_getLast!_eq_getLast xs hne]
    exact (List.dropLast_concat_getLast hne).symm
  have hval : limbsVal xs = limbsVal xs.dropLast +
    2 ^ (64 * xs.dropLast.length) * xs.getLast!.toNat := by
    conv => lhs; rw [hsplit, limbsVal_snoc]
  have hlen : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have hhi_pos : 0 < xs.getLast!.toNat := bv64_toNat_pos_of_ne hlast
  have hpow_pos : 0 < 2 ^ (64 * (xs.length - 1)) := Nat.pow_pos (by decide)
  have hlb : 2 ^ (64 * (xs.length - 1)) ≤ limbsVal xs := by
    rw [hval, hlen]
    have : 2 ^ (64 * (xs.length - 1)) * 1 ≤ 2 ^ (64 * (xs.length - 1)) * xs.getLast!.toNat :=
      Nat.mul_le_mul_left _ hhi_pos
    omega
  have hub : limbsVal xs < 2 ^ (64 * xs.length) := limbsVal_lt_pow xs
  have hpos : limbsVal xs ≠ 0 := by omega
  have hl1 : 64 * (xs.length - 1) ≤ (limbsVal xs).log2 := (Nat.le_log2 hpos).mpr hlb
  have hl2 : (limbsVal xs).log2 < 64 * xs.length := (Nat.log2_lt hpos).mpr hub
  have hlen_pos : 1 ≤ xs.length := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  unfold limbLenNat
  simp only [hpos, ↓reduceIte]
  omega

public theorem limbLenNat_trimLenLoop {xs : List (BitVec 64)} {n : Nat} (hn : n ≤ xs.length) :
    limbLenNat (limbsVal (xs.take n)) = trimLenLoop xs n := by
  rw [← limbsVal_trimLenLoop xs n hn]
  cases h : trimLenLoop xs n with
  | zero => simp [limbLenNat]
  | succ m =>
    have hlt : m + 1 ≤ xs.length := by rw [← h]; exact Nat.le_trans (trimLenLoop_le xs n) hn
    have hnz := trimLenLoop_nonzero xs n (by omega)
    rw [h, Nat.add_sub_cancel] at hnz
    have hne : xs.take (m + 1) ≠ [] := by
      intro heq
      have := congrArg List.length heq
      simp [List.length_take_of_le hlt] at this
    have hlast : (xs.take (m + 1)).getLast! ≠ 0#64 := by
      have hm : m < (xs.take (m + 1)).length := by simp [List.length_take_of_le hlt]
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem hne]
      simp only [List.length_take_of_le hlt, Nat.add_sub_cancel, List.getElem_take]
      simpa [getElem!_pos xs m (by omega)] using hnz
    rw [limbLenNat_eq_length_of_trimmed hne hlast, List.length_take_of_le hlt]

public theorem limbLenNat_le_max_of_natRep {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (h : natRep w n objs) : limbLenNat n ≤ mpzMaxLimbs := by
  by_cases hs : n < 2 ^ 63
  · by_cases h0 : n = 0
    · subst h0; simp [limbLenNat, mpzMaxLimbs]
    · have h1 := limbLenNat_eq_one_of_pos_lt (Nat.pos_of_ne_zero h0) (by omega)
      rw [h1]; decide
  · simp only [natRep, hs, ↓reduceIte] at h
    rcases h with ⟨_, obj, _, _, hc⟩
    rcases hc with ⟨_, _, _, _, h1, hmax, hlast, hval, _⟩
    have hne : obj.limbs ≠ [] := by intro he; simp [he] at h1
    rw [← hval, limbLenNat_eq_length_of_trimmed hne hlast]
    exact hmax

private theorem limbLenNat_le_max_of_intRep {w : BitVec 64} {z : Int} {objs : List LcnfObj}
    (h : intRep w z objs) : limbLenNat z.natAbs ≤ mpzMaxLimbs := by
  by_cases hs : -(2 ^ 62 : Int) ≤ z ∧ z < (2 ^ 62 : Int)
  · by_cases h0 : z.natAbs = 0
    · simp [limbLenNat, h0, mpzMaxLimbs]
    · have hlt : z.natAbs < 2 ^ 64 := by omega
      rw [limbLenNat_eq_one_of_pos_lt (Nat.pos_of_ne_zero h0) hlt]
      decide
  · simp only [intRep, hs, ↓reduceIte] at h
    rcases h with ⟨_, obj, _, _, hc⟩
    rcases hc with ⟨_, _, _, _, h1, hmax, hlast, hval, _, _⟩
    have hne : obj.limbs ≠ [] := by intro he; simp [he] at h1
    rw [← hval, limbLenNat_eq_length_of_trimmed hne hlast]
    exact hmax

private theorem mpzNatCanon_to_int {obj : LcnfObj} {n : Nat} (h : mpzNatCanon obj n) :
    mpzIntCanon obj (n : Int) := by
  rcases h with ⟨hwf, htag, hoth, harr, h1, hmax, hlast, hval, h63⟩
  refine ⟨hwf, htag, Or.inl hoth, harr, h1, hmax, hlast, ?_, ?_, ?_⟩
  · simpa using hval
  · constructor <;> intro hz <;> omega
  · right; omega

private theorem natRep_preserving {w : BitVec 64} {n : Nat} {objs objs' : List LcnfObj}
    (h : natRep w n objs) (hsub : ∀ o ∈ objs, o.addr = w → o ∈ objs') :
    natRep w n objs' := by
  dsimp only [natRep] at h ⊢
  split at h <;> rename_i hs
  · simp only [hs]; exact h
  · simp only [hs]; rcases h with ⟨hw, obj, hmem, had, hc⟩
    exact ⟨hw, obj, hsub obj hmem had, had, hc⟩

private theorem intRep_preserving {w : BitVec 64} {z : Int} {objs objs' : List LcnfObj}
    (h : intRep w z objs) (hsub : ∀ o ∈ objs, o.addr = w → o ∈ objs') :
    intRep w z objs' := by
  dsimp only [intRep] at h ⊢
  split at h <;> rename_i hs
  · simp only [hs]; exact h
  · simp only [hs]; rcases h with ⟨hw, obj, hmem, had, hc⟩
    exact ⟨hw, obj, hsub obj hmem had, had, hc⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

private theorem DecNatRel.preservesMeta {a : BitVec 64} {st st' : RtC0State}
    {objs objs' : List LcnfObj} (h : DecNatRel a st st' objs objs') :
    st'.PreservesMeta st := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, hp, _, _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hp

public theorem DecNatRel.rem_eq {a : BitVec 64} {st st' : RtC0State}
    {objs objs' : List LcnfObj} (h : DecNatRel a st st' objs objs') :
    st'.rem = st.rem := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, hr, _⟩
  · rfl
  · rfl
  · rfl
  · exact hr

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
