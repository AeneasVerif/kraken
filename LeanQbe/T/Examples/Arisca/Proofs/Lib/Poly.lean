/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mvanish
import LeanQbe.T.Logic.ProofKit

/-!
# Shared Polynomial Spec-Lifting & `PermN` Lemmas (`Arisca.Proofs.Lib.Poly`)

Shared pure lemmas for polynomial proofs:
- `Spec.Poly.PermN.{mem_lt,nodup,set_swap,insert_shift}`
- `Proofs.Lib.arMvanish_forall_of_spec` lifting `arMvanishSpec` to any non-empty family
  `Valid : (Nat → Bool) → Prop`.

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Spec.Poly

open LeanQbe.T.ProofUtil

private theorem getD_eq_getElem_p {α : Type} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getD_set_eq_p {α : Type} (xs : List α) (d v : α) {i j : Nat} (hi : i < xs.length) :
    (xs.set i v).getD j d = if j = i then v else xs.getD j d := by
  by_cases hji : j = i
  · subst hji; rw [getD_eq_getElem_p _ _ (by simp [hi])]; simp
  · have hij : i ≠ j := Ne.symm hji
    simp [List.getD_eq_getElem?_getD, hji, hij]

public theorem PermN.mem_lt {xs : List (BitVec 32)} {n : Nat} (hp : PermN xs n)
    {i : Nat} (hi : i < n) : (xs.getD i 0#32).toNat < n := by
  have hm : (xs.getD i 0#32).toNat ∈ (List.range n).map (fun k => (xs.getD k 0#32).toNat) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  exact List.mem_range.mp (hp.subset hm)

public theorem PermN.nodup {xs : List (BitVec 32)} {n : Nat} (hp : PermN xs n) :
    ((List.range n).map (fun i => (xs.getD i 0#32).toNat)).Nodup :=
  hp.nodup_iff.mpr List.nodup_range

public theorem PermN.set_swap {xs : List (BitVec 32)} {n i j : Nat}
    (hp : PermN xs n) (hi : i < xs.length) (hj : j < xs.length)
    (hin : i < n) (hjn : j < n) (hij : i ≠ j) :
    PermN ((xs.set i (xs.getD j 0#32)).set j (xs.getD i 0#32)) n := by
  let f : Nat → Nat := fun k => (xs.getD k 0#32).toNat
  let g : Nat → Nat := fun k =>
    (((xs.set i (xs.getD j 0#32)).set j (xs.getD i 0#32)).getD k 0#32).toNat
  have hfg : ∀ k, g k = if k = j then f i else if k = i then f j else f k := by
    intro k
    dsimp only [g, f]
    rw [getD_set_eq_p (xs.set i (xs.getD j 0#32)) 0#32 _ (by simp [hj])]
    by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte, getD_set_eq_p xs 0#32 _ hi]
      split <;> simp
  have hperm : ((List.range n).map g).Perm ((List.range n).map f) := by
    let base := ((List.range n).erase i).erase j
    have hi_mem : i ∈ List.range n := List.mem_range.mpr hin
    have hj_mem : j ∈ (List.range n).erase i :=
      (List.mem_erase_of_ne hij.symm).mpr (List.mem_range.mpr hjn)
    have hbase : (i :: j :: base).Perm (List.range n) := by
      have h1 : (j :: base).Perm ((List.range n).erase i) := (List.perm_cons_erase hj_mem).symm
      exact (List.Perm.cons i h1).trans (List.perm_cons_erase hi_mem).symm
    have hmem_base : ∀ k ∈ base, k ≠ i ∧ k ≠ j := by
      intro k hk
      have hk1 : k ∈ (List.range n).erase i := List.mem_of_mem_erase hk
      exact ⟨(List.nodup_range.mem_erase_iff.mp hk1).1,
        (List.Nodup.mem_erase_iff (List.nodup_range.erase i)).mp hk |>.1⟩
    have h1 := hbase.map g
    have h2 := hbase.map f
    have hswap : (g i :: g j :: base.map g).Perm (f i :: f j :: base.map f) := by
      have hgi : g i = f j := by rw [hfg, ite_eq_right hij, ite_eq_left rfl]
      have hgj : g j = f i := by rw [hfg, ite_eq_left rfl]
      have hbase_eq : base.map g = base.map f := List.map_congr_left fun k hk => by
        have ⟨hki, hkj⟩ := hmem_base k hk
        rw [hfg, ite_eq_right hkj, ite_eq_right hki]
      rw [hgi, hgj, hbase_eq]
      exact List.Perm.swap (f i) (f j) (base.map f)
    exact (h1.symm.trans hswap).trans h2
  exact hperm.trans hp

public theorem PermN.insert_shift {a4 : List (BitVec 32)} {n q : Nat} {x vqm1 : BitVec 32}
    (hq_gt : 0 < q) (hq_lt : q < a4.length) (hq_n : q < n)
    (hv : vqm1 = a4.getD (q - 1) 0#32)
    (hp : PermN (a4.set q x) n) :
    PermN ((a4.set q vqm1).set (q - 1) x) n := by
  have hsw := hp.set_swap (i := q - 1) (j := q) (by simp; omega)
    (by simp [hq_lt]) (by omega) hq_n (by omega)
  have hqx : (a4.set q x).getD q 0#32 = x := by
    rw [getD_set_eq_p a4 0#32 x hq_lt, ite_eq_left rfl]
  have heq : (((a4.set q x).set (q - 1) x).set q
      ((a4.set q x).getD (q - 1) 0#32)) = (a4.set q vqm1).set (q - 1) x := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hb1 : q - 1 < (a4.set q x).length := by simp; omega
      have hidx : idx < a4.length := by simpa using h2
      rw [← getD_eq_getElem_p _ 0#32 h1, ← getD_eq_getElem_p _ 0#32 h2,
        getD_set_eq_p _ 0#32 _ (by simp; exact hq_lt),
        getD_set_eq_p (a4.set q vqm1) 0#32 x (by simp; omega)]
      by_cases hqi : idx = q
      · simp only [hqi, ↓reduceIte]
        rw [getD_set_eq_p a4 0#32 x hq_lt, ite_eq_right (by omega),
          ite_eq_right (by omega), getD_set_eq_p a4 0#32 vqm1 hq_lt,
          ite_eq_left rfl, hv]
      · rw [ite_eq_right hqi, getD_set_eq_p (a4.set q x) 0#32 x hb1]
        by_cases hqm : idx = q - 1
        · simp only [hqm, ↓reduceIte]
        · simp only [hqm, ↓reduceIte, getD_set_eq_p a4 0#32 x hq_lt,
            getD_set_eq_p a4 0#32 vqm1 hq_lt, ite_eq_right hqi]
  rw [hqx] at hsw
  rwa [← heq]

end LeanQbe.T.Examples.Arisca.Spec.Poly

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-- Universal wrapper lifting `arMvanishSpec` to any non-empty family
`Valid : (Nat → Bool) → Prop`. -/
public theorem arMvanish_forall_of_spec (Γ : T.Env)
    (hMvan : ∀ xs m Q X, arMvanishSpec xs m Q X → Γ "ar_mvanish" [i64, i64] [.bool] xs m Q X)
    {cx mPtr mBase : BitVec 64} {s : ArCtxState} {partnerArr mArr : List (BitVec 32)}
    {mOff : Nat} {Valid : (Nat → Bool) → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hmPtr : mPtr = mBase + BitVec.ofNat 64 (4 * mOff))
    (hmo : MonoSliceOk mArr mOff mArr.length)
    (hm32 : (mArr.getD mOff 0#32).toNat + 1 < 2 ^ 32)
    (hnn32 : 2 * s.n_nets.toNat ≤ 2 ^ 32)
    (hNonEmpty : ∃ σ₀, Valid σ₀)
    (hPart : ∀ σ, Valid σ → PartnerRep σ s.n_nets.toNat partnerArr)
    (hm : (arCtxMem cx s ⋆ array (t := i32) s.partner partnerArr ⋆
      array (t := i32) mBase mArr ⋆ R) m)
    (hQ : ∀ ok : Bool,
      (ok = true → ∀ σ, Valid σ → monoValL σ (symListAt mArr mOff) = false) →
      Q (ok, ⟨⟩) m) :
    Γ "ar_mvanish" [i64, i64] [.bool] (cx, mPtr, ⟨⟩) m Q X := by
  classical
  by_cases hBad : ∃ σ₀, Valid σ₀ ∧ monoValL σ₀ (symListAt mArr mOff) = true
  · obtain ⟨σ₀, hV₀, hTrue⟩ := hBad
    refine hMvan (cx, mPtr, ⟨⟩) m Q X
      ⟨s, partnerArr, mBase, mArr, mOff, σ₀, R, hmPtr, hmo, hm32, hnn32, hPart σ₀ hV₀, hm,
        fun ok hvan => hQ ok fun hok σ _ => ?_⟩
    have hfalse := hvan hok
    rw [hfalse] at hTrue; cases hTrue
  · obtain ⟨σ₀, hV₀⟩ := hNonEmpty
    refine hMvan (cx, mPtr, ⟨⟩) m Q X
      ⟨s, partnerArr, mBase, mArr, mOff, σ₀, R, hmPtr, hmo, hm32, hnn32, hPart σ₀ hV₀, hm,
        fun ok _ => hQ ok fun _ σ hV => ?_⟩
    cases hmval : monoValL σ (symListAt mArr mOff)
    · rfl
    · exact absurd ⟨σ, hV, hmval⟩ hBad

end LeanQbe.T.Examples.Arisca.Proofs.Lib
