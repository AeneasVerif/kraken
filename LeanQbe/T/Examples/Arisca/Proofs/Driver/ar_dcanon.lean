/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dcanon
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cfrom_small
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `ar_dcanon` (`Arisca.Proofs.Driver.ar_dcanon`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

local macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

/-- Minimal slice-comparison spec for `ar_mcmp(a, b)` required by `ar_dcanon`
(mode 2 of `arMcmpCombSpec`). -/
@[expose] public def arMcmpSliceSpec : Spec [i64, i64] [i32] :=
  fun ⟨a, b, ⟨⟩⟩ m Q _ => arMcmpSlicePre a b m Q

/-! ## 1. Monomial Slice & `ar_mcmp` Framing Helpers -/

private theorem ar_mcmp_gsy_focus {Γ : LeanQbe.T.Env}
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {base : BitVec 64} {gsy : List (BitVec 32)} {offA offB off1 off2 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h1 : off1 + 5 ≤ gsy.length) (_h2 : off2 + 5 ≤ gsy.length) (hlt : off1 + 5 ≤ off2)
    (hA5 : offA + 5 ≤ gsy.length) (hB5 : offB + 5 ≤ gsy.length)
    (hAle : (gsy.getD offA 0#32).toNat ≤ 4) (hBle : (gsy.getD offB 0#32).toNat ≤ 4)
    (hp1 : offA = off1 ∧ offB = off2 ∨ offA = off2 ∧ offB = off1)
    (hm : (array (t := i32) base gsy ⋆ R) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 → symListAt gsy offA = symListAt gsy offB) → Q (r, ⟨⟩) m) :
    Γ "ar_mcmp" [i64, i64] [i32]
      (base + BitVec.ofNat 64 (4 * offA), base + BitVec.ofNat 64 (4 * offB), ⟨⟩) m Q X := by
  apply hMcmp; have hm1 := hm; rw [array_slice_focus (t := i32) base gsy h1] at hm1
  have hrem : (off2 - (off1 + 5)) + 5 ≤ (gsy.drop (off1 + 5)).length := by
    rw [List.length_drop]; omega
  rw [array_slice_focus (t := i32) _ (gsy.drop (off1 + 5)) hrem] at hm1
  have hadr : base + BitVec.ofNat 64 (4 * (off1 + 5)) +
      BitVec.ofNat 64 (4 * (off2 - (off1 + 5))) = base + BitVec.ofNat 64 (4 * off2) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsl : ((gsy.drop (off1 + 5)).drop (off2 - (off1 + 5))).take 5 = (gsy.drop off2).take 5 := by
    rw [List.drop_drop]; congr 1; congr 1; omega
  rw [show (i32 : Ty).bytes = 4 from by decide, hadr, hsl] at hm1
  refine ⟨(gsy.drop offA).take 5, (gsy.drop offB).take 5,
    (array (t := i32) base (gsy.take off1) ⋆ array (t := i32)
      (base + BitVec.ofNat 64 (4 * (off1 + 5))) ((gsy.drop (off1 + 5)).take (off2 - (off1 + 5))) ⋆
      array (t := i32) (base + BitVec.ofNat 64 (4 * (off1 + 5)) +
        BitVec.ofNat 64 (4 * ((off2 - (off1 + 5)) + 5)))
        ((gsy.drop (off1 + 5)).drop ((off2 - (off1 + 5)) + 5)) ⋆ R),
    monoSliceOk_drop_take5 hA5 hAle, monoSliceOk_drop_take5 hB5 hBle,
    by have hms := (monoSliceOk_drop_take5 hA5 hAle).2
       have htl := List.length_take_le 5 (gsy.drop offA)
       omega, ?_,
    fun r hr => hQ r fun h0 => ?_⟩
  · rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact sep_cast hm1 (by ac_rfl)
  · have := hr h0; rwa [symListAt_drop_take5 hA5 hAle, symListAt_drop_take5 hB5 hBle] at this

private theorem ar_mcmp_gsy_has {Γ : LeanQbe.T.Env}
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec) (offA offB : Nat)
    (hdisj : offA + 5 ≤ offB ∨ offB + 5 ≤ offA) :
    Γ.Has (as := [i64, i64]) (bs := [i32]) "ar_mcmp" (fun ⟨pA, pB, ⟨⟩⟩ m Q _ =>
      ∃ (base : BitVec 64) (gsy : List (BitVec 32)) (R : Mem 64 → Prop),
        pA = base + BitVec.ofNat 64 (4 * offA) ∧
        pB = base + BitVec.ofNat 64 (4 * offB) ∧
        offA + 5 ≤ gsy.length ∧ offB + 5 ≤ gsy.length ∧
        (gsy.getD offA 0#32).toNat ≤ 4 ∧ (gsy.getD offB 0#32).toNat ≤ 4 ∧
        (array (t := i32) base gsy ⋆ R) m ∧
        ∀ r : BitVec 32, (r = 0#32 → symListAt gsy offA = symListAt gsy offB) → Q (r, ⟨⟩) m) := by
  intro ⟨pA, pB, ⟨⟩⟩ m Q X ⟨base, gsy, R, hpA, hpB, hA5, hB5, hAle, hBle, hm, hQ⟩
  subst hpA hpB
  rcases hdisj with hlt | hlt
  · exact ar_mcmp_gsy_focus hMcmp hA5 hB5 hlt hA5 hB5 hAle hBle (Or.inl ⟨rfl, rfl⟩) hm hQ
  · exact ar_mcmp_gsy_focus hMcmp hB5 hA5 hlt hA5 hB5 hAle hBle (Or.inr ⟨rfl, rfl⟩) hm hQ

private theorem bv32_shr_and1_ne0 (mask j : Nat) (hm : mask < 16) (hj : j < 4) :
    (((BitVec.ofNat 32 mask >>> BitVec.ofNat 32 j) &&& 1#32) ≠ 0#32) ↔ mask.testBit j = true := by
  have H : ∀ m < 16, ∀ b < 4,
      (((BitVec.ofNat 32 m >>> BitVec.ofNat 32 b) &&& 1#32) ≠ 0#32) ↔ m.testBit b = true := by
    decide
  exact H mask hm j hj

private theorem bv32_shr_mod32_and1_eq (mask j : BitVec 32)
    (hm : mask.toNat < 16) (hj : j.toNat < 4) :
    (((mask >>> (j.toNat % 32)) &&& 1#32) ≠ 0#32) ↔ mask.toNat.testBit j.toNat = true := by
  rw [Nat.mod_eq_of_lt (by omega : j.toNat < 32), ← BitVec.ushiftRight_eq',
    ← bv32_shr_and1_ne0 mask.toNat j.toNat hm hj, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem phase1MaskInv_step_nonzero {s : ArCtxState} {d : List (BitVec 64)}
    {gsy0 gsy1 gsyJ : List (BitVec 32)} {gcl0 gcl1 gch0 gch1 : List (BitVec 64)}
    {n mask : Nat} {lenV : BitVec 32} {l h : BitVec 64}
    (hm1 : Phase1MaskInv s d gsy0 gsy1 gcl0 gcl1 gch0 gch1 n mask) (hm16 : mask < 16)
    (hj : Phase1JInv s gsy0 gsy1 gsyJ n mask 4 lenV.toNat)
    (h5 : 5 * n + 5 ≤ gsy0.length) (hnl : n < gcl0.length) (hnh : n < gch0.length)
    (hlh : coeff128 s.modW l h = BitVec.ofInt s.modW (d.getD mask 0#64).toInt) :
    Phase1MaskInv s d gsy0 (gsyJ.set (5 * n) lenV) gcl0 (gcl1.set n l) gch0 (gch1.set n h)
      (n + 1) (mask + 1) := by
  rcases hm1 with ⟨hn_le, hgsy1, hgcl1, hgch1, ⟨_, hinv1, hsort1⟩, heval1⟩
  rcases hj with ⟨_, hlen4, hgsyJ, hout, hmem, hpair⟩
  have hlen_eq : ((gsyJ.set (5 * n) lenV).getD (5 * n) 0#32).toNat = lenV.toNat := by
    rw [d_getD_set_eq gsyJ 0#32 lenV (by omega)]
  have hmem_new : ∀ z, z ∈ symListAt (gsyJ.set (5 * n) lenV) (5 * n) ↔
      ∃ b < 4, mask.testBit b = true ∧ (s.g_vs.getD b 0#32).toNat = z := by
    intro z; rw [mem_symListAt_iff, hlen_eq, ← hmem z]
    constructor
    · rintro ⟨r, hr1, hr2, rfl⟩; refine ⟨r - 1, by omega, ?_⟩
      rw [getD_set_ne gsyJ 0#32 lenV (by omega), show 5 * n + 1 + (r - 1) = 5 * n + r by omega]
    · rintro ⟨r, hr, rfl⟩; refine ⟨r + 1, by omega, by omega, ?_⟩
      rw [getD_set_ne gsyJ 0#32 lenV (by omega), show 5 * n + (r + 1) = 5 * n + 1 + r by omega]
  have hterm_old : ∀ i < n, symListAt (gsyJ.set (5 * n) lenV) (5 * i) = symListAt gsy1 (5 * i) :=
    fun i hi => symListAt_congr_eq (fun r _ => by
      rw [getD_set_ne gsyJ 0#32 lenV (by omega), hout (5 * i + r) (Or.inl (by omega))])
      (hinv1 i hi).2.1
  have hsym_new : symListAt (gsyJ.set (5 * n) lenV) (5 * n) =
      (List.range lenV.toNat).map (fun r => (gsyJ.getD (5 * n + 1 + r) 0#32).toNat) := by
    simp only [symListAt, hlen_eq]
    apply List.map_congr_left
    intro r _
    rw [Nat.add_assoc, getD_set_ne gsyJ 0#32 lenV (by omega)]
  refine ⟨by omega, by rw [List.length_set, hgsyJ], by rw [List.length_set, hgcl1],
    by rw [List.length_set, hgch1],
    ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩, fun σ => ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
    · refine ⟨monoSliceOk_of_le4 (by omega) (by omega), by omega, fun sym hs => ?_⟩
      obtain ⟨b, hb, _, rfl⟩ := (hmem_new sym).mp hs; exact ⟨b, hb, rfl⟩
    · obtain ⟨_, hle4, hvs⟩ := hinv1 i hilt
      have h0_eq : (gsyJ.set (5 * n) lenV).getD (5 * i) 0#32 = gsy1.getD (5 * i) 0#32 := by
        rw [getD_set_ne gsyJ 0#32 lenV (by omega), hout (5 * i) (Or.inl (by omega))]
      refine ⟨monoSliceOk_of_le4 (by rw [h0_eq]; exact hle4) (by omega),
        by rw [h0_eq]; exact hle4, by rw [hterm_old i hilt]; exact hvs⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hilt
    · dsimp only [MonoSorted]; rw [hsym_new]; exact hpair
    · exact monoSorted_congr (hterm_old i hilt).symm (hsort1 i hilt)
  · rw [polyEval_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← heval1 σ]
    have hp_old : polyEval s.modW σ (gsyJ.set (5 * n) lenV) gsyMOff
        (gcl1.set n l) (gch1.set n h) n = polyEval s.modW σ gsy1 gsyMOff gcl1 gch1 n := by
      refine polyEval_eq_of_perm s.modW σ _ _ _ _ _ _ n (by omega) ?_
      apply List.Perm.of_eq; apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
      rw [hterm_old t ht, getD_set_ne gcl1 0#64 l (by omega), getD_set_ne gch1 0#64 h (by omega)]
    rw [hp_old]; congr 1
    rw [termEval, gsyMOff_getD n (by omega), d_getD_set_eq gcl1 0#64 l (by omega),
      d_getD_set_eq gch1 0#64 h (by omega),
      monoValL_eq_denseMono σ s.g_vs _ (5 * n) mask hmem_new, hlh]

private def Phase2IInv (s : ArCtxState) (gsy0 gsy1 gsy : List (BitVec 32))
    (gcl1 gcl gch1 gch : List (BitVec 64)) (n : Nat) : Prop :=
  gsy.length = gsy0.length ∧ gcl.length = gcl1.length ∧ gch.length = gch1.length ∧
  DcanonTermInv s gsy n ∧
  ((List.range n).map fun t => (symListAt gsy (5 * t), gcl.getD t 0#64, gch.getD t 0#64)).Perm
    ((List.range n).map fun t => (symListAt gsy1 (5 * t), gcl1.getD t 0#64, gch1.getD t 0#64))

private def Phase2JInv (s : ArCtxState) (gsy0 gsy_s gsy : List (BitVec 32))
    (gcl_s gcl gch_s gch : List (BitVec 64)) (n i j : Nat) (tl th : BitVec 64) : Prop :=
  j ≤ i ∧ gsy.length = gsy0.length ∧ gcl.length = gcl_s.length ∧ gch.length = gch_s.length ∧
  (gsy.getD 80 0#32).toNat ≤ 4 ∧
  (∀ sym ∈ symListAt gsy 80, ∃ b < 4, sym = (s.g_vs.getD b 0#32).toNat) ∧ DcanonTermInv s gsy n ∧
  ((List.range n).map fun t =>
    if t = j then (symListAt gsy 80, tl, th)
    else (symListAt gsy (5 * t), gcl.getD t 0#64, gch.getD t 0#64)).Perm
    ((List.range n).map fun t => (symListAt gsy_s (5 * t), gcl_s.getD t 0#64, gch_s.getD t 0#64)) ∧
  MonoSorted gsy 80

private theorem phase2_start_j {s : ArCtxState} {gsy0 gsy1 gsy_s gsy' : List (BitVec 32)}
    {gcl1 gcl_s gch1 gch_s : List (BitVec 64)} {n i : Nat} (hi : i < n)
    (hiInv : Phase2IInv s gsy0 gsy1 gsy_s gcl1 gcl_s gch1 gch_s n)
    (hcp : Copy5Inv gsy_s gsy' 80 (5 * i) 5) :
    Phase2JInv s gsy0 gsy_s gsy' gcl_s gcl_s gch_s gch_s n i i
      (gcl_s.getD i 0#64) (gch_s.getD i 0#64) := by
  rcases hiInv with ⟨hgsy, _, _, ⟨hn16, hinv, hsort⟩, _⟩
  have h80_sym : symListAt gsy' 80 = symListAt gsy_s (5 * i) :=
    symListAt_congr_eq hcp.2.2.1 (hinv i hi).2.1
  have h80_0 : (gsy'.getD 80 0#32).toNat = (gsy_s.getD (5 * i) 0#32).toNat := by
    rw [← Nat.add_zero 80, hcp.2.2.1 0 (by decide), Nat.add_zero]
  have hout_sym : ∀ t < n, symListAt gsy' (5 * t) = symListAt gsy_s (5 * t) := fun t ht =>
    symListAt_congr_eq (fun r _ => hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))) (hinv t ht).2.1
  refine ⟨Nat.le_refl i, by rw [hcp.2.1, hgsy], rfl, rfl, by rw [h80_0]; exact (hinv i hi).2.1,
    by rw [h80_sym]; exact (hinv i hi).2.2,
    ⟨hn16, fun t ht => ?_, fun t ht => monoSorted_congr (hout_sym t ht).symm (hsort t ht)⟩,
    ?_, monoSorted_congr h80_sym.symm (hsort i hi)⟩
  · have h0 : gsy'.getD (5 * t) 0#32 = gsy_s.getD (5 * t) 0#32 :=
      hcp.2.2.2.1 (5 * t) (Or.inl (by omega))
    exact ⟨monoSliceOk_of_le4 (by rw [h0]; exact (hinv t ht).2.1) (by omega),
      by rw [h0]; exact (hinv t ht).2.1, by rw [hout_sym t ht]; exact (hinv t ht).2.2⟩
  · apply List.Perm.of_eq; apply List.map_congr_left
    intro t ht; rw [List.mem_range] at ht
    by_cases hti : t = i
    · subst hti; simp only [↓reduceIte, h80_sym]
    · simp only [hti, ↓reduceIte, hout_sym t ht]

private theorem phase2_step_j {s : ArCtxState} {gsy0 gsy_s gsy gsy' : List (BitVec 32)}
    {gcl_s gcl gch_s gch : List (BitVec 64)} {n i j : Nat} {tl th : BitVec 64}
    (hj0 : 0 < j) (hj : Phase2JInv s gsy0 gsy_s gsy gcl_s gcl gch_s gch n i j tl th)
    (_hin : i < n) (hcp : Copy5Inv gsy gsy' (5 * j) (5 * (j - 1)) 5)
    (hjl : j < gcl.length) (hjh : j < gch.length) :
    Phase2JInv s gsy0 gsy_s gsy' gcl_s (gcl.set j (gcl.getD (j - 1) 0#64)) gch_s
      (gch.set j (gch.getD (j - 1) 0#64)) n i (j - 1) tl th := by
  rcases hj with ⟨hji, hgsy, hgcl, hgch, h80le, h80vs, ⟨hn16, hinv, hsort⟩, hperm, h80s⟩
  have h80_sym : symListAt gsy' 80 = symListAt gsy 80 :=
    symListAt_congr_eq (fun r _ => hcp.2.2.2.1 (80 + r) (Or.inr (by omega))) h80le
  have h80_0 : gsy'.getD 80 0#32 = gsy.getD 80 0#32 := hcp.2.2.2.1 80 (Or.inr (by omega))
  have hslot_j : symListAt gsy' (5 * j) = symListAt gsy (5 * (j - 1)) :=
    symListAt_congr_eq hcp.2.2.1 (hinv (j - 1) (by omega)).2.1
  have hslot_o : ∀ t < n, t ≠ j → symListAt gsy' (5 * t) = symListAt gsy (5 * t) := fun t ht htj =>
    symListAt_congr_eq (fun r _ => by
      rcases show 5 * t + 5 ≤ 5 * j ∨ 5 * j + 5 ≤ 5 * t by omega with hlt | hlt
      · exact hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))
      · exact hcp.2.2.2.1 (5 * t + r) (Or.inr (by omega))) (hinv t ht).2.1
  refine ⟨by omega, by rw [hcp.2.1, hgsy], by rw [List.length_set, hgcl],
    by rw [List.length_set, hgch],
    by rw [h80_0]; exact h80le, by rw [h80_sym]; exact h80vs,
    ⟨hn16, fun t ht => ?_, fun t ht => ?_⟩,
    ?_, monoSorted_congr h80_sym.symm h80s⟩
  · by_cases htj : t = j
    · subst htj
      have h0 : (gsy'.getD (5 * t) 0#32).toNat ≤ 4 := by
        rw [← Nat.add_zero (5 * t), hcp.2.2.1 0 (by decide), Nat.add_zero]
        exact (hinv (t - 1) (by omega)).2.1
      exact ⟨monoSliceOk_of_le4 h0 (by omega), h0,
        by rw [hslot_j]; exact (hinv (t - 1) (by omega)).2.2⟩
    · have h0 : (gsy'.getD (5 * t) 0#32).toNat ≤ 4 := by
        rcases show 5 * t + 5 ≤ 5 * j ∨ 5 * j + 5 ≤ 5 * t by omega with hlt | hlt
        · rw [hcp.2.2.2.1 (5 * t) (Or.inl (by omega))]; exact (hinv t ht).2.1
        · rw [hcp.2.2.2.1 (5 * t) (Or.inr (by omega))]; exact (hinv t ht).2.1
      exact ⟨monoSliceOk_of_le4 h0 (by omega), h0, by rw [hslot_o t ht htj]; exact (hinv t ht).2.2⟩
  · by_cases htj : t = j
    · subst htj; exact monoSorted_congr hslot_j.symm (hsort (t - 1) (by omega))
    · exact monoSorted_congr (hslot_o t ht htj).symm (hsort t ht)
  · refine List.Perm.trans ?_ hperm
    refine range_map_swap_perm _ _ n j hj0 (by omega) ?_ ?_ (fun t ht h1 h2 => ?_)
    · rw [ite_eq_left rfl, ite_eq_left rfl, h80_sym]
    · rw [ite_eq_right (by omega : j ≠ j - 1), ite_eq_right (by omega : j - 1 ≠ j), hslot_j,
        d_getD_set_eq gcl 0#64 _ hjl, d_getD_set_eq gch 0#64 _ hjh]
    · rw [ite_eq_right h1, ite_eq_right h2, hslot_o t ht h2,
        getD_set_ne gcl 0#64 _ h2, getD_set_ne gch 0#64 _ h2]

private theorem phase2_finish_j {s : ArCtxState} {gsy0 gsy1 gsy_s gsy gsy' : List (BitVec 32)}
    {gcl1 gcl_s gcl gch1 gch_s gch : List (BitVec 64)} {n i j : Nat} {tl th : BitVec 64}
    (hiInv : Phase2IInv s gsy0 gsy1 gsy_s gcl1 gcl_s gch1 gch_s n)
    (hj : Phase2JInv s gsy0 gsy_s gsy gcl_s gcl gch_s gch n i j tl th)
    (_hin : i < n) (hcp : Copy5Inv gsy gsy' (5 * j) 80 5)
    (hjl : j < gcl.length) (hjh : j < gch.length) :
    Phase2IInv s gsy0 gsy1 gsy' gcl1 (gcl.set j tl) gch1 (gch.set j th) n := by
  rcases hj with ⟨_, hgsy, hgcl, hgch, h80le, h80vs, ⟨hn16, hinv, hsort⟩, hperm, h80s⟩
  have hslot_j : symListAt gsy' (5 * j) = symListAt gsy 80 := symListAt_congr_eq hcp.2.2.1 h80le
  have hslot_o : ∀ t < n, t ≠ j → symListAt gsy' (5 * t) = symListAt gsy (5 * t) := fun t ht htj =>
    symListAt_congr_eq (fun r _ => by
      rcases show 5 * t + 5 ≤ 5 * j ∨ 5 * j + 5 ≤ 5 * t by omega with hlt | hlt
      · exact hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))
      · exact hcp.2.2.2.1 (5 * t + r) (Or.inr (by omega))) (hinv t ht).2.1
  refine ⟨by rw [hcp.2.1, hgsy], by rw [List.length_set, hgcl, hiInv.2.1],
    by rw [List.length_set, hgch, hiInv.2.2.1], ⟨hn16, fun t ht => ?_, fun t ht => ?_⟩,
    List.Perm.trans ?_ (List.Perm.trans hperm hiInv.2.2.2.2)⟩
  · by_cases htj : t = j
    · subst htj
      have h0 : (gsy'.getD (5 * t) 0#32).toNat ≤ 4 := by
        rw [← Nat.add_zero (5 * t), hcp.2.2.1 0 (by decide), Nat.add_zero]; exact h80le
      exact ⟨monoSliceOk_of_le4 h0 (by omega), h0, by rw [hslot_j]; exact h80vs⟩
    · have h0 : (gsy'.getD (5 * t) 0#32).toNat ≤ 4 := by
        rcases show 5 * t + 5 ≤ 5 * j ∨ 5 * j + 5 ≤ 5 * t by omega with hlt | hlt
        · rw [hcp.2.2.2.1 (5 * t) (Or.inl (by omega))]; exact (hinv t ht).2.1
        · rw [hcp.2.2.2.1 (5 * t) (Or.inr (by omega))]; exact (hinv t ht).2.1
      exact ⟨monoSliceOk_of_le4 h0 (by omega), h0, by rw [hslot_o t ht htj]; exact (hinv t ht).2.2⟩
  · by_cases htj : t = j
    · subst htj; exact monoSorted_congr hslot_j.symm h80s
    · exact monoSorted_congr (hslot_o t ht htj).symm (hsort t ht)
  · apply List.Perm.of_eq; apply List.map_congr_left
    intro t ht; rw [List.mem_range] at ht
    by_cases htj : t = j
    · subst htj; rw [ite_eq_left rfl, hslot_j, d_getD_set_eq gcl 0#64 _ hjl,
        d_getD_set_eq gch 0#64 _ hjh]
    · rw [ite_eq_right htj, hslot_o t ht htj, getD_set_ne gcl 0#64 _ htj,
        getD_set_ne gch 0#64 _ htj]

private def Phase3IInv (s : ArCtxState) (gsy0 gsy2 gsy : List (BitVec 32))
    (gcl2 gcl gch2 gch : List (BitVec 64)) (n k i : Nat) : Prop :=
  k ≤ i ∧ i ≤ n ∧ gsy.length = gsy0.length ∧ gcl.length = gcl2.length ∧ gch.length = gch2.length ∧
  DcanonTermInv s gsy k ∧ (∀ t, i ≤ t → t < n → slice5 gsy (5 * t) = slice5 gsy2 (5 * t) ∧
    gcl.getD t 0#64 = gcl2.getD t 0#64 ∧ gch.getD t 0#64 = gch2.getD t 0#64) ∧
  ∀ σ : Nat → Bool, polyEval s.modW σ gsy gsyMOff gcl gch k +
    polyEvalRange s.modW σ gsy2 gsyMOff gcl2 gch2 i (n - i) =
    polyEval s.modW σ gsy2 gsyMOff gcl2 gch2 n

private theorem phase3_step_zero {s : ArCtxState} {gsy0 gsy2 gsy : List (BitVec 32)}
    {gcl2 gcl gch2 gch : List (BitVec 64)} {n k i j : Nat}
    (hp : Phase3IInv s gsy0 gsy2 gsy gcl2 gcl gch2 gch n k i)
    (hinv2 : DcanonTermInv s gsy2 n) (hij : i < j) (hjn : j ≤ n)
    (hsym : ∀ d < j - i, symListAt gsy2 (5 * (i + d)) = symListAt gsy2 (5 * i))
    (hlh0 : (List.range (j - i)).foldl (fun acc d =>
      acc + coeff128 s.modW (gcl2.getD (i + d) 0#64) (gch2.getD (i + d) 0#64))
      0#(s.modW) = 0#(s.modW)) :
    Phase3IInv s gsy0 gsy2 gsy gcl2 gcl gch2 gch n k j := by
  rcases hp with ⟨hki, _, hgsy, hgcl, hgch, hinvk, htail, heval⟩
  refine ⟨by omega, hjn, hgsy, hgcl, hgch, hinvk, fun t ht1 ht2 => htail t (by omega) ht2,
    fun σ => ?_⟩
  rw [← heval σ]; congr 1
  rw [show n - i = (j - i) + (n - j) by omega, polyEvalRange_add, show i + (j - i) = j by omega]
  have hzero :
      polyEvalRange s.modW σ gsy2 gsyMOff gcl2 gch2 i (j - i) = 0#(s.modW) := by
    have := hinv2.1
    rw [polyEvalRange_combine_raw s.modW σ gsy2 gcl2 gch2 i (j - i) (by omega) hsym, hlh0]
    cases monoValL σ (symListAt gsy2 (5 * i)) <;> rfl
  rw [hzero, BitVec.zero_add]

private theorem phase3_step_nonzero {s : ArCtxState} {gsy0 gsy2 gsy gsy' : List (BitVec 32)}
    {gcl2 gcl gch2 gch : List (BitVec 64)} {n k i j : Nat} {l h : BitVec 64}
    (hp : Phase3IInv s gsy0 gsy2 gsy gcl2 gcl gch2 gch n k i)
    (hinv2 : DcanonTermInv s gsy2 n) (hij : i < j) (hjn : j ≤ n)
    (hcp : Copy5Inv gsy gsy' (5 * k) (5 * i) 5) (hkl : k < gcl.length) (hkh : k < gch.length)
    (hsym : ∀ d < j - i, symListAt gsy2 (5 * (i + d)) = symListAt gsy2 (5 * i))
    (hlh : coeff128 s.modW l h = (List.range (j - i)).foldl (fun acc d =>
      acc + coeff128 s.modW (gcl2.getD (i + d) 0#64) (gch2.getD (i + d) 0#64))
      0#(s.modW)) :
    Phase3IInv s gsy0 gsy2 gsy' gcl2 (gcl.set k l) gch2 (gch.set k h) n (k + 1) j := by
  rcases hp with ⟨hki, _, hgsy, hgcl, hgch, ⟨_, hinvk, hsortk⟩, htail, heval⟩
  have hn16 := hinv2.1
  have h0i : gsy.getD (5 * i) 0#32 = gsy2.getD (5 * i) 0#32 := by
    have := congrArg (fun x => x.getD 0 0#32) (htail i (Nat.le_refl i) (by omega)).1
    rw [slice5_getD _ _ 0 (by decide), slice5_getD _ _ 0 (by decide)] at this
    simpa only [Nat.add_zero] using this
  have hslot_k : symListAt gsy' (5 * k) = symListAt gsy2 (5 * i) := by
    refine symListAt_congr_slice5
      ((copy5Inv_slice5 hcp).trans (htail i (Nat.le_refl i) (by omega)).1) ?_
    rw [← Nat.add_zero (5 * k), hcp.2.2.1 0 (by decide), Nat.add_zero, h0i]
    exact (hinv2.2.1 i (by omega)).2.1
  have hslot_old : ∀ t < k, symListAt gsy' (5 * t) = symListAt gsy (5 * t) := fun t ht =>
    symListAt_congr_eq (fun r _ => hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))) (hinvk t ht).2.1
  refine ⟨by omega, hjn, by rw [hcp.2.1, hgsy], by rw [List.length_set, hgcl],
    by rw [List.length_set, hgch],
    ⟨by omega, fun t ht => ?_, fun t ht => ?_⟩, fun t ht1 ht2 => ?_, fun σ => ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
    · have h0 : (gsy'.getD (5 * t) 0#32).toNat ≤ 4 := by
        rw [← Nat.add_zero (5 * t), hcp.2.2.1 0 (by decide), Nat.add_zero, h0i]
        exact (hinv2.2.1 i (by omega)).2.1
      exact ⟨monoSliceOk_of_le4 h0 (by omega), h0,
        by rw [hslot_k]; exact (hinv2.2.1 i (by omega)).2.2⟩
    · have h0 : (gsy'.getD (5 * t) 0#32).toNat ≤ 4 := by
        rw [hcp.2.2.2.1 (5 * t) (Or.inl (by omega))]; exact (hinvk t hlt).2.1
      exact ⟨monoSliceOk_of_le4 h0 (by omega), h0, by rw [hslot_old t hlt]; exact (hinvk t hlt).2.2⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
    · exact monoSorted_congr hslot_k.symm (hinv2.2.2 i (by omega))
    · exact monoSorted_congr (hslot_old t hlt).symm (hsortk t hlt)
  · refine ⟨slice5_eq_of_eq fun r hr => ?_,
      by rw [getD_set_ne gcl 0#64 _ (by omega)]; exact (htail t (by omega) ht2).2.1,
      by rw [getD_set_ne gch 0#64 _ (by omega)]; exact (htail t (by omega) ht2).2.2⟩
    rw [hcp.2.2.2.1 (5 * t + r) (Or.inr (by omega))]
    have := congrArg (fun x => x.getD r 0#32) (htail t (by omega) ht2).1
    rwa [slice5_getD _ _ r hr, slice5_getD _ _ r hr] at this
  · rw [← heval σ, polyEval_succ]
    have hp_old : polyEval s.modW σ gsy' gsyMOff (gcl.set k l) (gch.set k h) k =
        polyEval s.modW σ gsy gsyMOff gcl gch k := by
      refine polyEval_eq_of_perm s.modW σ _ _ _ _ _ _ k (by omega) ?_
      apply List.Perm.of_eq; apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
      rw [hslot_old t ht, getD_set_ne gcl 0#64 l (by omega), getD_set_ne gch 0#64 h (by omega)]
    rw [hp_old, show n - i = (j - i) + (n - j) by omega, polyEvalRange_add,
      show i + (j - i) = j by omega, BitVec.add_assoc]
    congr 1; congr 1
    rw [termEval, gsyMOff_getD k (by omega), hslot_k, d_getD_set_eq gcl 0#64 l hkl,
      d_getD_set_eq gch 0#64 h hkh, polyEvalRange_combine_raw s.modW σ gsy2 gcl2 gch2 i
      (j - i) (by omega) hsym, hlh]

private def Phase1KInv (_s : ArCtxState) (gsy0 gsy1 gsy_j gsy : List (BitVec 32))
    (n q len k : Nat) : Prop :=
  q ≤ k ∧ k ≤ len ∧ gsy.length = gsy0.length ∧
  (∀ idx, (idx < 5 * n + 1 ∨ 5 * n + 5 ≤ idx) → gsy.getD idx 0#32 = gsy1.getD idx 0#32) ∧
  (∀ r, 1 ≤ r → r ≤ k → gsy.getD (5 * n + r) 0#32 = gsy_j.getD (5 * n + r) 0#32) ∧
  (∀ r, k + 2 ≤ r → r ≤ len + 1 → gsy.getD (5 * n + r) 0#32 = gsy_j.getD (5 * n + (r - 1)) 0#32)

private theorem phase1KInv_step {_s : ArCtxState} {gsy0 gsy1 gsy_j gsy : List (BitVec 32)}
    {n q len k : Nat} (hk : Phase1KInv _s gsy0 gsy1 gsy_j gsy n q len k)
    (hgt : q < k) (_hkl : len < 4) (h5 : 5 * n + 5 ≤ gsy0.length) :
    Phase1KInv _s gsy0 gsy1 gsy_j (gsy.set (5 * n + k + 1) (gsy.getD (5 * n + k) 0#32))
      n q len (k - 1) := by
  rcases hk with ⟨hqk, hkle, hgl, hout, hle, hge⟩
  refine ⟨by omega, by omega, by rw [List.length_set, hgl], fun idx hidx => ?_, fun r hr1 hr2 => ?_,
    fun r hr1 hr2 => ?_⟩
  · rw [getD_set_ne gsy 0#32 _ (by omega)]; exact hout idx hidx
  · rw [getD_set_ne gsy 0#32 _ (by omega)]; exact hle r hr1 (by omega)
  · by_cases heq : r = k + 1
    · subst heq
      rw [show 5 * n + (k + 1) = 5 * n + k + 1 by omega, d_getD_set_eq gsy 0#32 _ (by omega),
        show k + 1 - 1 = k by omega]
      exact hle k (by omega) (Nat.le_refl k)
    · rw [getD_set_ne gsy 0#32 _ (by omega)]; exact hge r (by omega) hr2

private theorem phase1_shift_mem {gsy0 gsy : List (BitVec 32)} {off len q : Nat} {x : BitVec 32}
    (hq : q ≤ len) (hle : ∀ r, 1 ≤ r → r ≤ q → gsy.getD (off + r) 0#32 = gsy0.getD (off + r) 0#32)
    (hge : ∀ r, q + 2 ≤ r → r ≤ len + 1 → gsy.getD (off + r) 0#32 = gsy0.getD (off + (r - 1)) 0#32)
    (hq1 : gsy.getD (off + q + 1) 0#32 = x) :
    ∀ z, (∃ r < len + 1, (gsy.getD (off + 1 + r) 0#32).toNat = z) ↔
      (z = x.toNat ∨ ∃ r < len, (gsy0.getD (off + 1 + r) 0#32).toNat = z) := by
  intro z; constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases hlt : r < q
    · right; exact ⟨r, by omega, by
        rw [show off + 1 + r = off + (1 + r) by omega, hle (1 + r) (by omega) (by omega)]⟩
    · by_cases heq : r = q
      · left; subst heq; rw [show off + 1 + r = off + r + 1 by omega, hq1]
      · right; refine ⟨r - 1, by omega, ?_⟩
        rw [show off + 1 + r = off + (1 + r) by omega, hge (1 + r) (by omega) (by omega)]
        congr 2; omega
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨q, by omega, by rw [show off + 1 + q = off + q + 1 by omega, hq1]⟩
    · by_cases hlt : r < q
      · exact ⟨r, by omega, by
          rw [show off + 1 + r = off + (1 + r) by omega, hle (1 + r) (by omega) (by omega)]⟩
      · refine ⟨r + 1, by omega, ?_⟩
        rw [show off + 1 + (r + 1) = off + (r + 2) by omega, hge (r + 2) (by omega) (by omega)]
        congr 2; omega

private theorem phase1KInv_done {s : ArCtxState} {gsy0 gsy1 gsy_j gsy : List (BitVec 32)}
    {n mask j q len : Nat} (hj : Phase1JInv s gsy0 gsy1 gsy_j n mask j len)
    (hk : Phase1KInv s gsy0 gsy1 gsy_j gsy n q len q)
    (hj4 : j < 4) (hbit : mask.testBit j = true) (h5 : 5 * n + 5 ≤ gsy0.length)
    (hq0 : q = 0 ∨ (gsy_j.getD (5 * n + q) 0#32).toNat < (s.g_vs.getD j 0#32).toNat)
    (hqlen : ∀ r, q + 1 ≤ r → r ≤ len →
      (s.g_vs.getD j 0#32).toNat < (gsy_j.getD (5 * n + r) 0#32).toNat) :
    Phase1JInv s gsy0 gsy1 (gsy.set (5 * n + q + 1) (s.g_vs.getD j 0#32))
      n mask (j + 1) (len + 1) := by
  rcases hj with ⟨_, hlj, _, _, hmem, hpair⟩
  rcases hk with ⟨_, hql, hgl, hout, hle, hge⟩; let x := s.g_vs.getD j 0#32
  have hdst : 5 * n + q + 1 < gsy.length := by omega
  have hpm := phase1_shift_mem (gsy0 := gsy_j) (gsy := gsy.set (5 * n + q + 1) x) hql
    (fun r hr1 hr2 => by
      change (gsy.set (5 * n + q + 1) x).getD (5 * n + r) 0#32 = _
      rw [getD_set_ne gsy 0#32 x (by omega)]; exact hle r hr1 hr2)
    (fun r hr1 hr2 => by
      change (gsy.set (5 * n + q + 1) x).getD (5 * n + r) 0#32 = _
      rw [getD_set_ne gsy 0#32 x (by omega)]; exact hge r (by omega) hr2)
    (d_getD_set_eq gsy 0#32 x hdst)
  have hpair_get : ∀ a b, a < b → b < len →
      (gsy_j.getD (5 * n + 1 + a) 0#32).toNat < (gsy_j.getD (5 * n + 1 + b) 0#32).toNat := by
    rw [List.pairwise_iff_getElem] at hpair
    intro a b hab hb
    have h := hpair a b (by rw [List.length_map, List.length_range]; omega)
      (by rw [List.length_map, List.length_range]; omega) hab
    simp only [List.getElem_map, List.getElem_range] at h; exact h
  have hpair_new :
      ((List.range (len + 1)).map (fun r =>
        ((gsy.set (5 * n + q + 1) x).getD (5 * n + 1 + r) 0#32).toNat)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b hlenA hlenB hab
    simp only [List.length_map, List.length_range] at hlenA hlenB
    simp only [List.getElem_map, List.getElem_range]
    have hval : ∀ r < len + 1,
        ((gsy.set (5 * n + q + 1) x).getD (5 * n + 1 + r) 0#32).toNat =
          if r < q then (gsy_j.getD (5 * n + 1 + r) 0#32).toNat
          else if r = q then x.toNat
          else (gsy_j.getD (5 * n + r) 0#32).toNat := by
      intro r hr
      by_cases hrq : r < q
      · rw [ite_eq_left hrq, getD_set_ne gsy 0#32 x (by omega)]
        exact congrArg BitVec.toNat (hle (r + 1) (by omega) (by omega) |> fun h => by
          simpa only [Nat.add_assoc, show 1 + r = r + 1 from Nat.add_comm 1 r] using h)
      · by_cases hreq : r = q
        · subst hreq; rw [ite_eq_right hrq, ite_eq_left rfl, show 5 * n + 1 + r = 5 * n + r + 1 by
            omega, d_getD_set_eq gsy 0#32 x hdst]
        · rw [ite_eq_right hrq, ite_eq_right hreq, getD_set_ne gsy 0#32 x (by omega)]
          exact congrArg BitVec.toNat (hge (r + 1) (by omega) (by omega) |> fun h => by
            simpa only [Nat.add_assoc, show 1 + r = r + 1 from Nat.add_comm 1 r,
              Nat.add_sub_cancel] using h)
    rw [hval a (by omega), hval b hlenB]
    have hax : ∀ t < q, (gsy_j.getD (5 * n + 1 + t) 0#32).toNat < x.toNat := by
      intro t ht
      have hqlt : (gsy_j.getD (5 * n + q) 0#32).toNat < x.toNat := by
        rcases hq0 with rfl | hlt
        · omega
        · exact hlt
      by_cases ht1 : t + 1 = q
      · rw [Nat.add_assoc, show 1 + t = q by omega]; exact hqlt
      · have := hpair_get t (q - 1) (by omega) (by omega)
        rw [show 5 * n + 1 + (q - 1) = 5 * n + q by omega] at this
        exact Nat.lt_trans (by simpa only [Nat.add_assoc] using this) hqlt
    by_cases ha : a < q <;> by_cases hb : b < q
    · simp only [ha, hb, ↓reduceIte]; exact hpair_get a b hab (by omega)
    · by_cases hbeq : b = q
      · simp only [ha, hbeq, Nat.lt_irrefl, ↓reduceIte]; exact hax a ha
      · simp only [ha, hb, hbeq, ↓reduceIte]
        exact Nat.lt_trans (hax a ha) (hqlen b (by omega) (by omega))
    · exfalso; omega
    · by_cases haeq : a = q
      · subst haeq
        have hbnq : ¬ b = a := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, hbnq, hb]
        exact hqlen b (by omega) (by omega)
      · have hbnq : ¬ b = q := by omega
        simp only [ha, haeq, hb, hbnq, ↓reduceIte]
        have := hpair_get (a - 1) (b - 1) (by omega) (by omega)
        simpa only [Nat.add_assoc, show 1 + (a - 1) = a by omega,
          show 1 + (b - 1) = b by omega] using this
  refine ⟨by omega, by omega, by rw [List.length_set, hgl],
    fun idx hidx => by rw [getD_set_ne gsy 0#32 x (by omega)]; exact hout idx hidx, fun z => ?_,
    hpair_new⟩
  dsimp only [x] at hpm ⊢; rw [hpm z, hmem z]
  refine ⟨fun h => ?_, fun ⟨b, hb, hbt, hbz⟩ => ?_⟩
  · rcases h with rfl | ⟨b, hb, hbt, hbz⟩
    · exact ⟨j, by omega, hbit, rfl⟩
    · exact ⟨b, by omega, hbt, hbz⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hb) with rfl | hblt
    · exact Or.inl hbz.symm
    · exact Or.inr ⟨b, hblt, hbt, hbz⟩

/-! ## 2. Sub-Phase WP Proofs & `ar_dcanon_wp` -/

private abbrev DcanonMem (cx dPtr : Val i64) (s : ArCtxState) (d : List (BitVec 64))
    (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy ⋆
    array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ R

private abbrev DcanonPost (cx dPtr : Val i64) (s : ArCtxState) (d : List (BitVec 64))
    (gsy0 : List (BitVec 32)) (gcl0 gch0 : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  ∀ (k : BitVec 32) (gsy' : List (BitVec 32)) (gcl' gch' : List (BitVec 64)) (m' : Mem 64),
    k.toNat ≤ 16 → gsy'.length = gsy0.length →
    gcl'.length = gcl0.length → gch'.length = gch0.length →
    (∀ i < k.toNat, MonoSliceOk gsy' (5 * i) 80 ∧ (gsy'.getD (5 * i) 0#32).toNat ≤ 4 ∧
      ∀ sym ∈ symListAt gsy' (5 * i), ∃ j < 4, sym = (s.g_vs.getD j 0#32).toNat) →
    (∀ i < k.toNat, MonoSorted gsy' (5 * i)) →
    (∀ σ : Nat → Bool, polyEval s.modW σ gsy' gsyMOff gcl' gch' k.toNat =
        denseEvalNOut s.modW σ s.g_vs d) →
    DcanonMem cx dPtr s d gsy' gcl' gch' R m' → Q (k, ⟨⟩) m'

private theorem gsy_slot5_le {n len : Nat} (hn : n < 16) (hgsy : 85 ≤ len) :
    5 * n + 5 ≤ len := by omega

private theorem gsy_slot_lt {n k len : Nat} (hn : n < 16) (hk : k < 5) (hgsy : 85 ≤ len) :
    5 * n + k < len := by omega

private theorem gsy_scratch_lt {k len : Nat} (hk : k < 5) (hgsy : 85 ≤ len) :
    80 + k < len := by omega

private theorem gsy_mul5_lt32 {n : Nat} (hn : n ≤ 16) : 5 * n < 2 ^ 32 := by omega

private theorem bv32_add1_lt16 {x : BitVec 32} (hx : x.toNat < 16) :
    (x + 1).toNat = x.toNat + 1 :=
  bv32_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide : 17 < 2 ^ 32))

private theorem bv32_add1_lt5 {x : BitVec 32} (hx : x.toNat < 5) :
    (x + 1).toNat = x.toNat + 1 :=
  bv32_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide : 6 < 2 ^ 32))

private theorem phase_step_rem_lt {rem : Nat} {tot i : BitVec 32}
    (hrem : rem = tot.toNat - i.toNat) (hi : i.toNat < tot.toNat)
    (hip1 : (i + 1).toNat = i.toNat + 1) :
    tot.toNat - (i + 1).toNat < rem := by omega

private theorem phase_copy5_rem_lt {rem : Nat} {k : BitVec 32}
    (hrem : rem = 5 - k.toNat) (hk : k.toNat < 5) (hkp1 : (k + 1).toNat = k.toNat + 1) :
    5 - (k + 1).toNat < rem := by omega

private theorem phase_step16_rem_lt {rem : Nat} {m : BitVec 32}
    (hrem : rem = 16 - m.toNat) (hm : m.toNat < 16) (hmp1 : (m + 1).toNat = m.toNat + 1) :
    16 - (m + 1).toNat < rem := by omega

private theorem ar_dcanon_ptr4_eq {base : BitVec 64} {idx : BitVec 32} {k : Nat}
    (hidx : idx.toNat = k) :
    base + BitVec.setWidth 64 idx * 4#64 = base + BitVec.ofNat 64 (4 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hlt : 4 * idx.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left idx.isLt (by decide)) (by decide)
  rw [BitVec.toNat_mul, bv64_sw_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mul_comm idx.toNat 4, Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat, hidx,
    Nat.mod_eq_of_lt (hidx ▸ hlt)]

private theorem dcanonMem_iff_gate {cx dPtr : Val i64} {s : ArCtxState}
    {d : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} :
    DcanonMem cx dPtr s d gsy gcl gch R m ↔
      ArCtxLengthsOk s ∧
        (array64 cx s.blk0 ⋆ array (t := i32) (cx + 616#64) s.u32Blk ⋆
         arCtxGateMem cx s ⋆ arCtxNonGateEval cx s ⋆
         (array64 dPtr d ⋆ arrayPad i32 s.gsy gsy ⋆ array64 s.gcl gcl ⋆
          array64 s.gch gch ⋆ R)) m := by
  dsimp only [DcanonMem]
  simp only [Std.ExtHashMap.sep_assoc]
  rw [arCtxMem_iff_gate]
  simp only [Std.ExtHashMap.sep_assoc]

private theorem dcanonMem_repack_gsy {cx dPtr : Val i64} {s : ArCtxState}
    {d : List (BitVec 64)} {gsy0 gsy' : List (BitVec 32)}
    (hlen : gsy'.length = gsy0.length) {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (arCtxMem cx s ⋆ (array64 dPtr d ⋆ (array (t := i32) s.gsy gsy' ⋆
      (region (s.gsy + BitVec.ofNat 64 ((32 + 7) / 8 * gsy0.length))
         (align8 ((32 + 7) / 8 * gsy0.length) - (32 + 7) / 8 * gsy0.length) ⋆
        (array64 s.gcl gcl ⋆ (array64 s.gch gch ⋆ R)))))) m) :
    DcanonMem cx dPtr s d gsy' gcl gch R m := by
  dsimp only [DcanonMem]
  rw [fc_arrayPad (ty := i32),
    show (i32 : Ty).bytes = (32 + 7) / 8 from rfl, hlen]
  exact sep_cast hm (by simp only [Std.ExtHashMap.sep_assoc])

private theorem dcanonMem_repack_gcl_gch {cx dPtr : Val i64} {s : ArCtxState}
    (hl : ArCtxLengthsOk s) {d : List (BitVec 64)} {gsy : List (BitVec 32)}
    {gcl gch : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cx (s.toArCtx.set_gcl s.toArCtx.gcl).toBytes ⋆
      (array64 dPtr d ⋆ (arrayPad i32 s.gsy gsy ⋆
        (array64 s.gcl gcl ⋆ (array64 s.gch gch ⋆ R))))) m) :
    DcanonMem cx dPtr s d gsy gcl gch R m := by
  rw [toArCtx_set_gcl, show { s with gcl := s.toArCtx.gcl } = s from rfl,
    ← arCtxMem_eq_bytes hl] at hm
  exact sep_cast hm (by simp only [Std.ExtHashMap.sep_assoc])

private theorem dcanonMem_repack_gsy_gcl_gch {cx dPtr : Val i64} {s : ArCtxState}
    (hl : ArCtxLengthsOk s) {d : List (BitVec 64)} {gsy0 gsy' : List (BitVec 32)}
    (hlen : gsy'.length = gsy0.length) {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cx (s.toArCtx.set_gcl s.toArCtx.gcl).toBytes ⋆
      (array64 dPtr d ⋆ (array (t := i32) s.gsy gsy' ⋆
        (region (s.gsy + BitVec.ofNat 64 ((32 + 7) / 8 * gsy0.length))
           (align8 ((32 + 7) / 8 * gsy0.length) - (32 + 7) / 8 * gsy0.length) ⋆
          (array64 s.gcl gcl ⋆ (array64 s.gch gch ⋆ R)))))) m) :
    DcanonMem cx dPtr s d gsy' gcl gch R m := by
  rw [toArCtx_set_gcl, show { s with gcl := s.toArCtx.gcl } = s from rfl,
    ← arCtxMem_eq_bytes hl] at hm
  exact dcanonMem_repack_gsy hlen hm

private theorem ar_dcanon_shr_ne0 {maskV idx : BitVec 32}
    (h : ¬ ((maskV >>> (idx.toNat % 32)) &&& BitVec.ofNat 32 1) = BitVec.ofNat 32 0) :
    (maskV >>> (idx.toNat % 32)) &&& 1#32 ≠ 0#32 := by
  simpa only [BitVec.ofNat_eq_ofNat] using h

private theorem ar_dcanon_shr_eq0 {maskV idx : BitVec 32}
    (h : ((maskV >>> (idx.toNat % 32)) &&& BitVec.ofNat 32 1) = BitVec.ofNat 32 0) :
    ¬ (maskV >>> (idx.toNat % 32)) &&& 1#32 ≠ 0#32 :=
  fun hne => hne (by simpa only [BitVec.ofNat_eq_ofNat] using h)

private theorem ar_dcanon_eq0 {r : BitVec 32} (h : r = BitVec.ofNat 32 0) : r = 0#32 := by
  simpa only [BitVec.ofNat_eq_ofNat] using h

c0_subexpr! dcanonP23 from ar_dcanon_body at [letSkip 1, loadSkip 1, body 0, letSkip 1, jnzF]
c0_subexpr! dcanonP3 from ar_dcanon_body at
  [letSkip 1, loadSkip 1, body 0, letSkip 1, jnzF, body 0, letSkip 1, jnzF]

private theorem ar_dcanon_p3 (Γ : LeanQbe.T.Env)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {cx dPtr : Val i64} {nV : Val i32} {s : ArCtxState}
    {d gcl0 gch0 gcl2 gch2 : List (BitVec 64)}
    {gsy0 gsy2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {m2 : Mem 64}
    (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hgsy_len : 85 ≤ gsy0.length) (hgcl_len : 16 ≤ gcl0.length) (hgch_len : 16 ≤ gch0.length)
    (hgsy2 : gsy2.length = gsy0.length)
    (hgcl2 : gcl2.length = gcl0.length) (hgch2 : gch2.length = gch0.length)
    (hinv2 : DcanonTermInv s gsy2 nV.toNat) (heval2 : ∀ σ : Nat → Bool,
      polyEval s.modW σ gsy2 gsyMOff gcl2 gch2 nV.toNat =
        denseEvalNOut s.modW σ s.g_vs d)
    (hm2 : DcanonMem cx dPtr s d gsy2 gcl2 gch2 R m2)
    (hQ : DcanonPost cx dPtr s d gsy0 gcl0 gch0 R Q) :
    wp Γ Q X (dcanonP3 cx s.gsy nV) m2 := by
  have hs_ok : ArCtxLengthsOk s := (dcanonMem_iff_gate.mp hm2).1
  refine wp_loop_group (fun rem3 ⟨iV3, kV, ⟨⟩⟩ m3 =>
      rem3 = nV.toNat - iV3.toNat ∧ ∃ gsy3 gcl3 gch3,
        Phase3IInv s gsy0 gsy2 gsy3 gcl2 gcl3 gch2 gch3 nV.toNat kV.toNat iV3.toNat ∧
        DcanonMem cx dPtr s d gsy3 gcl3 gch3 R m3) ?_ ?_
  · intro Jp3 rem3 ⟨iV3, kV, ⟨⟩⟩ m3 hrecp3 ⟨_, gsy3, gcl3, gch3, hp3i, hm3⟩
    have hki := hp3i.1; have hin3 := hp3i.2.1; have hgsy3 := hp3i.2.2.1
    have hgcl3 := hp3i.2.2.2.1; have hgch3 := hp3i.2.2.2.2.1
    have htail3 := hp3i.2.2.2.2.2.2.1; have hn16 := hinv2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : iV3.toNat < nV.toNat := by c0_omega
          have hip1 := bv32_add1_lt16 (Nat.lt_of_lt_of_le hi_lt hn16)
          refine wp_loop_group (fun remj ⟨lV, hV, jV, ⟨⟩⟩ mj =>
              iV3.toNat + 1 ≤ jV.toNat ∧ jV.toNat ≤ nV.toNat ∧ remj = nV.toNat - jV.toNat ∧
              mj = m3 ∧ (∀ dlt < jV.toNat - iV3.toNat,
                symListAt gsy2 (5 * (iV3.toNat + dlt)) = symListAt gsy2 (5 * iV3.toNat)) ∧
              coeff128 s.modW lV hV = (List.range (jV.toNat - iV3.toNat)).foldl
                (fun acc dlt => acc + coeff128 s.modW
                  (gcl2.getD (iV3.toNat + dlt) 0#64) (gch2.getD (iV3.toNat + dlt) 0#64))
                0#(s.modW)) ?_ ?_
          · intro Jj remj ⟨lV, hV, jV, ⟨⟩⟩ mj hrecj ⟨hij, hjn, _, hmj_eq, hsymj, hlhj⟩; subst mj
            refine wp_join0 (fun mj' => mj' = m3) (fun _ mj' hmj' => by
              subst mj'
              refine wp_join_group (fun ⟨kN, ⟨⟩⟩ mk' => ∃ gsy_k gcl_k gch_k,
                  Phase3IInv s gsy0 gsy2 gsy_k gcl2 gcl_k gch2 gch_k nV.toNat kN.toNat jV.toNat ∧
                  DcanonMem cx dPtr s d gsy_k gcl_k gch_k R mk')
                (fun _ ⟨kN, ⟨⟩⟩ mk' ⟨gsy_k, gcl_k, gch_k, hpn, hmk'⟩ => by
                  sym => fsteps; tactic =>
                    exact hrecp3 (nV.toNat - jV.toNat) (jV, kN, ⟨⟩) mk' (by wnf_omega)
                      ⟨rfl, gsy_k, gcl_k, gch_k, hpn, hmk'⟩)
                (fun _Jkn _hJkn => by
                  refine wp_join0 (fun mk' => mk' = m3 ∧ (lV ≠ 0#64 ∨ hV ≠ 0#64))
                    (fun _ mk' ⟨hmk', _⟩ => by
                      subst mk'
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_loop_group (fun remq ⟨qV, ⟨⟩⟩ mq => remq = 5 - qV.toNat ∧
                            ∃ gsy_q, Copy5Inv gsy3 gsy_q (5 * kV.toNat) (5 * iV3.toNat) qV.toNat ∧
                            DcanonMem cx dPtr s d gsy_q gcl3 gch3 R mq) ?_ ?_
                        · intro Jq remq ⟨qV, ⟨⟩⟩ mq hrecq ⟨_, gsy_q, hcpq, hmq⟩
                          have hq_le := hcpq.1; have hgl_q := hcpq.2.1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hq5 : qV.toNat < 5 := by c0_omega
                                have hqp1 := bv32_add1_lt5 hq5
                                have hq_glen := gsy_slot_lt (Nat.lt_of_lt_of_le hi_lt hn16) hq5
                                  (hgl_q ▸ hgsy3 ▸ hgsy_len)
                                sym => fsteps; ftactic =>
                                  refine hrecq (5 - (qV + 1).toNat) (qV + 1, ⟨⟩) _
                                    (phase_copy5_rem_lt (by assumption) hq5 hqp1)
                                    ⟨rfl, gsy_q.set (5 * kV.toNat + qV.toNat)
                                      (gsy_q.getD (5 * iV3.toNat + qV.toNat) 0#32), ?_, ?_⟩
                                  · rw [hqp1]; exact copy5Inv_step hcpq hq5
                                      (gsy_slot5_le
                                        (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hki hi_lt) hn16)
                                        (hgl_q ▸ hgsy3 ▸ hgsy_len))
                                      (gsy_slot5_le (Nat.lt_of_lt_of_le hi_lt hn16)
                                        (hgl_q ▸ hgsy3 ▸ hgsy_len))
                                      (by rcases Nat.eq_or_lt_of_le hki with _ | _
                                          · exact Or.inl (by wnf_omega)
                                          · exact Or.inr (Or.inl (by wnf_omega)))
                                  · rw [d_getD_eq_getElem gsy_q 0#32 hq_glen]
                                    rename_i pk_h _ hm'
                                    rw [pk_h] at hm'
                                    exact dcanonMem_repack_gsy List.length_set hm'
                            · ftactic =>
                                have hq5 : qV.toNat = 5 := by c0_omega
                                rw [hq5] at hcpq
                                have hkp1 := bv32_add1_lt16
                                  (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hki hi_lt) hn16)
                                sym => fsteps; ftactic =>
                                  rename_i pk_h1 _ _ _ _ pk_h _ hm'
                                  rw [pk_h, pk_h1] at hm'
                                  refine ⟨gsy_q, gcl3.set kV.toNat lV, gch3.set kV.toNat hV, ?_, ?_⟩
                                  · rw [hkp1]; exact phase3_step_nonzero hp3i hinv2 hij hjn hcpq
                                      (by wnf_omega) (by wnf_omega) hsymj hlhj
                                  · exact dcanonMem_repack_gcl_gch hs_ok hm'
                        · intro Jq hJq; sym => fsteps; tactic =>
                            exact hJq 5 (0#32, ⟨⟩) m3 ⟨rfl, gsy3, copy5Inv_init gsy3 _ _, hm3⟩)
                    (fun _Js _hJs => by
                      sym =>
                        fsteps
                        · ftactic => exact ⟨rfl, Or.inl (by assumption)⟩
                        · ftactic => exact ⟨rfl, Or.inr (by assumption)⟩
                        · ftactic =>
                            rw [‹lV = 0#64›, ‹hV = 0#64›, coeff128_zero] at hlhj
                            exact ⟨gsy3, gcl3, gch3,
                              phase3_step_zero hp3i hinv2 hij hjn hsymj hlhj.symm, hm3⟩)))
              (fun _Jex3 _hJex3 => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hjn' : jV.toNat < nV.toNat := by c0_omega
                      have hjp1 := bv32_add1_lt16 (Nat.lt_of_lt_of_le hjn' hn16)
                      have hsi_0 : (gsy3.getD (5 * iV3.toNat) 0#32).toNat ≤ 4 := by
                        have := congrArg (fun x => x.getD 0 0#32)
                          (htail3 iV3.toNat (Nat.le_refl _) hi_lt).1
                        rw [slice5_getD _ _ 0 (by decide), slice5_getD _ _ 0 (by decide)] at this
                        have ht0 :
                            gsy3.getD (5 * iV3.toNat) 0#32 = gsy2.getD (5 * iV3.toNat) 0#32 := by
                          simpa only [Nat.add_zero] using this
                        rw [ht0]; exact (hinv2.2.1 iV3.toNat hi_lt).2.1
                      have hsj_0 : (gsy3.getD (5 * jV.toNat) 0#32).toNat ≤ 4 := by
                        have := congrArg (fun x => x.getD 0 0#32)
                          (htail3 jV.toNat (by wnf_omega) hjn').1
                        rw [slice5_getD _ _ 0 (by decide), slice5_getD _ _ 0 (by decide)] at this
                        have ht0 :
                            gsy3.getD (5 * jV.toNat) 0#32 = gsy2.getD (5 * jV.toNat) 0#32 := by
                          simpa only [Nat.add_zero] using this
                        rw [ht0]; exact (hinv2.2.1 jV.toNat hjn').2.1
                      sym =>
                        fsteps_nogrp
                        fcall (ar_mcmp_gsy_has hMcmp (5 * jV.toNat) (5 * iV3.toNat)
                          (Or.inr (by wnf_omega)))
                        · fsteps_nogrp
                          · fcall hCadd
                            · fsteps
                              ftactic =>
                                rename_i r hr l' h' hlh'
                                simp only [toArCtxState_set_gcl] at hlh'
                                dsimp only [ArCtxState.modW, toArCtxState,
                                  ArCtxState.toArCtx] at hlh'
                                change coeff128 s.modW l' h' =
                                  coeff128 s.modW lV hV +
                                    coeff128 s.modW gcl3[jV.toNat] gch3[jV.toNat] at hlh'
                                have hr0 : r = 0#32 := ar_dcanon_eq0 (by assumption)
                                have hsym_j :
                                    symListAt gsy2 (5 * jV.toNat) =
                                      symListAt gsy2 (5 * iV3.toNat) := by
                                  have h3 := hr hr0
                                  have hsj := symListAt_congr_slice5
                                    (htail3 jV.toNat (by wnf_omega) hjn').1 hsj_0
                                  have hsi := symListAt_congr_slice5
                                    (htail3 iV3.toNat (Nat.le_refl _) hi_lt).1 hsi_0
                                  rw [hsj, hsi] at h3; exact h3
                                refine hrecj (nV.toNat - (jV + 1).toNat) (l', h', jV + 1, ⟨⟩) m3
                                  (phase_step_rem_lt (by assumption) hjn' hjp1)
                                  ⟨by wnf_omega, by wnf_omega, rfl, rfl, fun dlt hdlt => ?_, ?_⟩
                                · rw [hjp1] at hdlt
                                  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (by wnf_omega :
                                      dlt < (jV.toNat - iV3.toNat) + 1)) with rfl | hlt
                                  · have hij : iV3.toNat + (jV.toNat - iV3.toNat) = jV.toNat := by
                                      wnf_omega
                                    simpa only [hij]
                                      using hsym_j
                                  · exact hsymj dlt (by wnf_omega)
                                · rw [hjp1, show jV.toNat + 1 - iV3.toNat =
                                      (jV.toNat - iV3.toNat) + 1 by wnf_omega,
                                    List.range_succ, List.foldl_append, List.foldl_cons,
                                    List.foldl_nil,
                                    show iV3.toNat + (jV.toNat - iV3.toNat) = jV.toNat by wnf_omega,
                                    ← hlhj, ← (htail3 jV.toNat (by wnf_omega) hjn').2.1,
                                    ← (htail3 jV.toNat (by wnf_omega) hjn').2.2]
                                  have hj_gcl := d_getD_eq_getElem gcl3 0#64 (i := jV.toNat)
                                    (by wnf_omega)
                                  have hj_gch := d_getD_eq_getElem gch3 0#64 (i := jV.toNat)
                                    (by wnf_omega)
                                  simpa only [hj_gcl, hj_gch] using hlh'
                            · ftactic =>
                                simp only [toArCtxState_set_gcl]
                                dsimp only [ArCtxState.modW, toArCtxState, ArCtxState.toArCtx]
                                exact hmasks
                          · ftactic => rfl
                        all_goals ftactic =>
                          first
                          | assumption
                          | wnf_omega
                          | exact ar_dcanon_ptr4_eq (bv32_mul5_toNat (by wnf_omega))
                  · ftactic => rfl)
          · intro Jj hJj; sym => fsteps; ftactic =>
              simp only [← d_getD_eq_getElem gcl3 0#64 (i := iV3.toNat) (by wnf_omega),
                ← d_getD_eq_getElem gch3 0#64 (i := iV3.toNat) (by wnf_omega)]
              refine hJj (nV.toNat - (iV3 + 1).toNat)
                (gcl3.getD iV3.toNat 0#64, gch3.getD iV3.toNat 0#64, iV3 + 1, ⟨⟩) m3
                ⟨by wnf_omega, by wnf_omega, rfl, rfl, fun dlt hdlt => ?_, ?_⟩
              · rw [show dlt = 0 by wnf_omega, Nat.add_zero]
              · rw [hip1, show iV3.toNat + 1 - iV3.toNat = 1 by wnf_omega, List.range_one,
                  List.foldl_cons, List.foldl_nil, BitVec.zero_add,
                  (htail3 iV3.toNat (Nat.le_refl _) hi_lt).2.1,
                  (htail3 iV3.toNat (Nat.le_refl _) hi_lt).2.2, Nat.add_zero]
      · ftactic =>
          have hin_eq : iV3.toNat = nV.toNat := by c0_omega
          have hpe := hp3i.2.2.2.2.2.2.2
          simp only [hin_eq, Nat.sub_self, polyEvalRange_zero, BitVec.add_zero] at hpe
          exact hQ kV gsy3 gcl3 gch3 m3 (by wnf_omega) hgsy3 (by wnf_omega) (by wnf_omega)
            hp3i.2.2.2.2.2.1.2.1 hp3i.2.2.2.2.2.1.2.2 (fun σ => by rw [hpe σ, heval2 σ]) hm3
  · intro Jp3 hJp3; sym => fsteps; tactic =>
      exact hJp3 nV.toNat (0#32, 0#32, ⟨⟩) m2 ⟨Nat.sub_zero _, gsy2, gcl2, gch2,
        ⟨Nat.zero_le _, Nat.zero_le _, hgsy2, rfl, rfl,
          ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
            fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
          fun _ _ _ => ⟨rfl, rfl, rfl⟩,
          fun σ => by
            rw [show (0#32 : BitVec 32).toNat = 0 from rfl, polyEval_zero,
              BitVec.zero_add, Nat.sub_zero]; rfl⟩, hm2⟩

private theorem ar_dcanon_p2 (Γ : LeanQbe.T.Env)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {cx dPtr : Val i64} {nV : Val i32} {s : ArCtxState}
    {d gcl0 gch0 gcl1 gch1 : List (BitVec 64)}
    {gsy0 gsy1 : List (BitVec 32)} {R : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {m1 : Mem 64}
    (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hgsy_len : 85 ≤ gsy0.length) (hgcl_len : 16 ≤ gcl0.length) (hgch_len : 16 ≤ gch0.length)
    (hpinv : Phase1MaskInv s d gsy0 gsy1 gcl0 gcl1 gch0 gch1 nV.toNat 16)
    (hm1 : DcanonMem cx dPtr s d gsy1 gcl1 gch1 R m1)
    (hQ : DcanonPost cx dPtr s d gsy0 gcl0 gch0 R Q) :
    wp Γ Q X (dcanonP23 cx s.gsy nV) m1 := by
  have hs_ok : ArCtxLengthsOk s := (dcanonMem_iff_gate.mp hm1).1
  have hgsy1 := hpinv.2.1; have hgcl1 := hpinv.2.2.1; have hgch1 := hpinv.2.2.2.1
  refine wp_loop_group (fun rem2 ⟨iV, ⟨⟩⟩ m2 =>
      (iV.toNat ≤ nV.toNat ∨ nV.toNat = 0 ∧ iV.toNat = 1) ∧ rem2 = nV.toNat - iV.toNat ∧
      ∃ gsy2 gcl2 gch2, Phase2IInv s gsy0 gsy1 gsy2 gcl1 gcl2 gch1 gch2 nV.toNat ∧
        DcanonMem cx dPtr s d gsy2 gcl2 gch2 R m2) ?_ ?_
  · intro Jp2 rem2 ⟨iV, ⟨⟩⟩ m2 hrecp2 ⟨hi_b, _, gsy2, gcl2, gch2, hp2i, hm2⟩
    have hgsy2 := hp2i.1; have hgcl2 := hp2i.2.1; have hgch2 := hp2i.2.2.1
    have hn16 := hp2i.2.2.2.1.1
    have hm2_s : Unit → _ := fun _ => hm2; clear hm2
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm2 := hm2_s (); clear hm2_s
          have hi_n : iV.toNat < nV.toNat := by c0_omega
          have h5i := bv32_mul5_toNat (gsy_mul5_lt32 (Nat.le_trans (Nat.le_of_lt hi_n) hn16))
          have hi_gcl : iV.toNat < gcl2.length := by wnf_omega
          have hi_gch : iV.toNat < gch2.length := by wnf_omega
          sym => fsteps_nogrp; ftactic =>
            let tl := gcl2[iV.toNat]'hi_gcl
            let th := gch2[iV.toNat]'hi_gch
            have htl_eq : tl = gcl2.getD iV.toNat 0#64 := getElem_eq_getD 0#64 hi_gcl rfl
            have hth_eq : th = gch2.getD iV.toNat 0#64 := getElem_eq_getD 0#64 hi_gch rfl
            refine wp_loop_group (fun remc ⟨kV, ⟨⟩⟩ mc => remc = 5 - kV.toNat ∧ ∃ gsy_c,
                Copy5Inv gsy2 gsy_c 80 (5 * iV.toNat) kV.toNat ∧
                DcanonMem cx dPtr s d gsy_c gcl2 gch2 R mc) ?_ ?_
            · intro Jc remc ⟨kV, ⟨⟩⟩ mc hrecc ⟨_, gsy_c, hcp, hmc⟩
              have hk_le := hcp.1; have hgl_c := hcp.2.1
              have hmc_s : Unit → _ := fun _ => hmc; clear hmc
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hmc := hmc_s (); clear hmc_s
                    have hk5 : kV.toNat < 5 := by c0_omega
                    have hkp1 := bv32_add1_lt5 hk5
                    have hk_glen := gsy_slot_lt (Nat.lt_of_lt_of_le hi_n hn16) hk5
                      (hgl_c ▸ hgsy2 ▸ hgsy_len)
                    sym => fsteps; ftactic =>
                      refine hrecc (5 - (kV + 1).toNat) (kV + 1, ⟨⟩) _
                        (phase_copy5_rem_lt (by assumption) hk5 hkp1)
                        ⟨rfl, gsy_c.set (80 + kV.toNat)
                          (gsy_c.getD (5 * iV.toNat + kV.toNat) 0#32), ?_, ?_⟩
                      · rw [hkp1]
                        exact copy5Inv_step hcp hk5 (hgl_c ▸ hgsy2 ▸ hgsy_len)
                          (gsy_slot5_le (Nat.lt_of_lt_of_le hi_n hn16) (hgl_c ▸ hgsy2 ▸ hgsy_len))
                          (Or.inr (Or.inr (by wnf_omega)))
                      · rw [d_getD_eq_getElem gsy_c 0#32 hk_glen]
                        rename_i pk_h _ hm'
                        rw [pk_h, Nat.add_comm kV.toNat 80] at hm'
                        exact dcanonMem_repack_gsy List.length_set hm'
                · ftactic =>
                    have hmc := hmc_s (); clear hmc_s
                    have hk5 : kV.toNat = 5 := by c0_omega
                    refine wp_loop_group (fun remj ⟨_kV, jV, ⟨⟩⟩ mj => remj = jV.toNat ∧
                        ∃ gsy_j gcl_j gch_j, Phase2JInv s gsy0 gsy2 gsy_j gcl2 gcl_j gch2 gch_j
                          nV.toNat iV.toNat jV.toNat tl th ∧
                        DcanonMem cx dPtr s d gsy_j gcl_j gch_j R mj) ?_ ?_
                    · intro Jj remj ⟨_kV, jV, ⟨⟩⟩ mj hrecj ⟨_, gsy_j, gcl_j, gch_j, hjinv, hmj⟩
                      have hji := hjinv.1; have hgsy_j := hjinv.2.1
                      have hgcl_j := hjinv.2.2.1; have hgch_j := hjinv.2.2.2.1
                      refine wp_join0 (fun mj' => DcanonMem cx dPtr s d gsy_j gcl_j gch_j R mj')
                        (fun _ mj' hmj' => by
                          have hmj'_s : Unit → _ := fun _ => hmj'; clear hmj'
                          sym => fsteps_nogrp; ftactic =>
                            have hmj' := hmj'_s (); clear hmj'_s
                            refine wp_loop_group (fun remf ⟨kVf, ⟨⟩⟩ mf =>
                                remf = 5 - kVf.toNat ∧ ∃ gsy_f,
                                  Copy5Inv gsy_j gsy_f (5 * jV.toNat) 80 kVf.toNat ∧
                                  DcanonMem cx dPtr s d gsy_f gcl_j gch_j R mf) ?_ ?_
                            · intro Jf remf ⟨kVf, ⟨⟩⟩ mf hrecf ⟨_, gsy_f, hcpf, hmf⟩
                              have hk_le' := hcpf.1; have hgl_f := hcpf.2.1
                              have hmf_s : Unit → _ := fun _ => hmf; clear hmf
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hmf := hmf_s (); clear hmf_s
                                    have hk5f : kVf.toNat < 5 := by c0_omega
                                    have hkp1 := bv32_add1_lt5 hk5f
                                    have hkf_80 := gsy_scratch_lt hk5f
                                      (hgl_f ▸ hgsy_j ▸ hgsy_len)
                                    sym => fsteps; ftactic =>
                                      refine hrecf (5 - (kVf + 1).toNat) (kVf + 1, ⟨⟩) _
                                        (phase_copy5_rem_lt (by assumption) hk5f hkp1)
                                        ⟨rfl, gsy_f.set (5 * jV.toNat + kVf.toNat)
                                          (gsy_f.getD (80 + kVf.toNat) 0#32), ?_, ?_⟩
                                      · rw [hkp1]
                                        exact copy5Inv_step hcpf hk5f (by wnf_omega)
                                          (hgl_f ▸ hgsy_j ▸ hgsy_len)
                                          (Or.inr (Or.inl (by wnf_omega)))
                                      · rw [d_getD_eq_getElem gsy_f 0#32 hkf_80]
                                        rename_i pk_h _ hm'
                                        rw [pk_h] at hm'
                                        simp only [Nat.add_comm kVf.toNat 80] at hm'
                                        exact dcanonMem_repack_gsy List.length_set hm'
                                · ftactic =>
                                    have hmf := hmf_s (); clear hmf_s
                                    have hk5f : kVf.toNat = 5 := by c0_omega
                                    rw [hk5f] at hcpf
                                    have hip1 := bv32_add1_lt16 (Nat.lt_of_lt_of_le hi_n hn16)
                                    sym => fsteps; ftactic =>
                                      rename_i pk_h1 _ _ _ _ pk_h _ hm'
                                      rw [pk_h, pk_h1] at hm'
                                      refine hrecp2 (nV.toNat - (iV + 1).toNat) (iV + 1, ⟨⟩) _
                                        (phase_step_rem_lt (by assumption) hi_n hip1)
                                        ⟨Or.inl (by wnf_omega), rfl, _, _, _,
                                          phase2_finish_j hp2i hjinv hi_n hcpf
                                            (by wnf_omega) (by wnf_omega), ?_⟩
                                      dsimp only [tl, th]
                                      exact dcanonMem_repack_gcl_gch hs_ok hm'
                            · intro Jf hJf; have hmj'_s : Unit → _ := fun _ => hmj'; clear hmj'
                              sym => fsteps; tactic =>
                                have hmj' := hmj'_s (); clear hmj'_s
                                exact hJf 5 (0#32, ⟨⟩) mj'
                                  ⟨rfl, gsy_j, copy5Inv_init gsy_j _ _, hmj'⟩)
                        (fun _Jex2 _hJex2 => by
                          have hmj_s : Unit → _ := fun _ => hmj; clear hmj
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hmj := hmj_s (); clear hmj_s
                                have hj0 : 0 < jV.toNat := by c0_omega
                                have hjm1 := bv32_sub1_toNat hj0
                                have h5jm1 : (5 * (jV - 1)).toNat = 5 * (jV.toNat - 1) := by
                                  rw [bv32_mul5_toNat (by wnf_omega), hjm1]
                                have hAle :=
                                  (hjinv.2.2.2.2.2.2.1.2.1 (jV.toNat - 1) (by wnf_omega)).2.1
                                have hBle := hjinv.2.2.2.2.1
                                sym =>
                                  fsteps_nogrp
                                  fcall (ar_mcmp_gsy_has hMcmp (5 * (jV.toNat - 1)) 80
                                    (Or.inl (by wnf_omega)))
                                  · fsteps_nogrp
                                    · ftactic =>
                                        refine wp_loop_group (fun remm ⟨kVm, ⟨⟩⟩ mm =>
                                            remm = 5 - kVm.toNat ∧ ∃ gsy_m,
                                              Copy5Inv gsy_j gsy_m (5 * jV.toNat)
                                                (5 * (jV.toNat - 1)) kVm.toNat ∧
                                              DcanonMem cx dPtr s d gsy_m gcl_j gch_j R mm) ?_ ?_
                                        · intro Jm remm ⟨kVm, ⟨⟩⟩ mm hrecm ⟨_, gsy_m, hcpm, hmm⟩
                                          have hk_lem := hcpm.1; have hgl_m := hcpm.2.1
                                          have hmm_s : Unit → _ := fun _ => hmm; clear hmm
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hmm := hmm_s (); clear hmm_s
                                                have hk5m : kVm.toNat < 5 := by c0_omega
                                                have hkp1 := bv32_add1_lt5 hk5m
                                                sym => fsteps; ftactic =>
                                                  refine hrecm (5 - (kVm + 1).toNat)
                                                    (kVm + 1, ⟨⟩) _
                                                    (phase_copy5_rem_lt (by assumption) hk5m hkp1)
                                                    ⟨rfl, gsy_m.set (5 * jV.toNat + kVm.toNat)
                                                      (gsy_m.getD
                                                        (5 * (jV.toNat - 1) + kVm.toNat) 0#32),
                                                      ?_, ?_⟩
                                                  · rw [hkp1]
                                                    exact copy5Inv_step hcpm hk5m
                                                      (by wnf_omega) (by wnf_omega)
                                                      (Or.inr (Or.inr (by wnf_omega)))
                                                  · rw [d_getD_eq_getElem gsy_m 0#32 (by wnf_omega)]
                                                    rename_i pk_h _ hm'
                                                    rw [pk_h] at hm'
                                                    exact dcanonMem_repack_gsy List.length_set hm'
                                            · ftactic =>
                                                have hmm := hmm_s (); clear hmm_s
                                                have hk5m : kVm.toNat = 5 := by c0_omega
                                                rw [hk5m] at hcpm
                                                sym => fsteps; ftactic =>
                                                  rename_i pk_h1 _ _ _ _ pk_h _ hm'
                                                  rw [pk_h, pk_h1] at hm'
                                                  refine hrecj (jV - 1).toNat
                                                    (kVm, jV - 1, ⟨⟩) _ (by wnf_omega)
                                                    ⟨rfl, gsy_m,
                                                      gcl_j.set jV.toNat
                                                        (gcl_j.getD (jV.toNat - 1) 0#64),
                                                      gch_j.set jV.toNat
                                                        (gch_j.getD (jV.toNat - 1) 0#64), ?_, ?_⟩
                                                  · rw [hjm1]
                                                    exact phase2_step_j hj0 hjinv hi_n hcpm
                                                      (by wnf_omega) (by wnf_omega)
                                                  · rw [d_getD_eq_getElem gcl_j 0#64 (by wnf_omega),
                                                      d_getD_eq_getElem gch_j 0#64 (by wnf_omega)]
                                                    exact dcanonMem_repack_gcl_gch hs_ok hm'
                                        · intro Jm hJm
                                          have hmj_s : Unit → _ := fun _ => hmj; clear hmj
                                          sym => fsteps; tactic =>
                                            have hmj := hmj_s (); clear hmj_s
                                            exact hJm 5 (0#32, ⟨⟩) mj
                                              ⟨rfl, gsy_j, copy5Inv_init gsy_j _ _, hmj⟩
                                    · ftactic => exact hmj
                                  all_goals ftactic =>
                                    first
                                    | assumption
                                    | rfl
                                    | wnf_omega
                                    | exact ar_dcanon_ptr4_eq h5jm1
                            · ftactic => have hmj := hmj_s (); exact hmj)
                    · intro Jj hJj; have hmc_s : Unit → _ := fun _ => hmc; clear hmc
                      sym => fsteps; tactic =>
                        have hmc := hmc_s (); clear hmc_s
                        exact hJj iV.toNat (kV, iV, ⟨⟩) mc ⟨rfl, gsy_c, gcl2, gch2,
                          htl_eq ▸ hth_eq ▸ phase2_start_j hi_n hp2i (hk5 ▸ hcp), hmc⟩
            · intro Jc hJc; have hm2_s : Unit → _ := fun _ => hm2; clear hm2
              sym => fsteps; tactic =>
                have hm2 := hm2_s (); clear hm2_s
                exact hJc 5 (0#32, ⟨⟩) m2 ⟨rfl, gsy2, copy5Inv_init gsy2 _ _, hm2⟩
      · ftactic =>
          have hm2 := hm2_s (); clear hm2_s
          have heval2 : ∀ σ : Nat → Bool, polyEval s.modW σ gsy2 gsyMOff gcl2 gch2 nV.toNat =
              denseEvalNOut s.modW σ s.g_vs d := fun σ => by
            rw [polyEval_eq_of_perm s.modW σ gsy2 gsy1 gcl2 gch2 gcl1 gch1 nV.toNat hn16
              hp2i.2.2.2.2, hpinv.2.2.2.2.2 σ]; rfl
          exact ar_dcanon_p3 Γ hCadd hMcmp hmasks hgsy_len hgcl_len hgch_len hgsy2
            (hgcl2.trans hgcl1) (hgch2.trans hgch1) hp2i.2.2.2.1 heval2 hm2 hQ
  · intro Jp2 hJp2; have hm1_s : Unit → _ := fun _ => hm1; clear hm1; sym => fsteps; tactic =>
      have hm1 := hm1_s (); clear hm1_s
      refine hJp2 (nV.toNat - 1) (1#32, ⟨⟩) m1 ⟨?_, rfl, gsy1, gcl1, gch1,
        ⟨hgsy1, rfl, rfl, hpinv.2.2.2.2.1, List.Perm.refl _⟩, hm1⟩
      by_cases hn0 : nV.toNat = 0
      · exact Or.inr ⟨hn0, by decide⟩
      · exact Or.inl (Nat.one_le_iff_ne_zero.mpr hn0)

/-- WP soundness proof for `ar_dcanon` against `arDcanonSpec`. -/
public theorem ar_dcanon_wp (Γ : LeanQbe.T.Env)
    (hCfrom : Γ.Has "ar_cfrom_small" arCfromSmallSpec)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec) :
    ∀ xs m Q X, arDcanonSpec xs m Q X → Func.wp Γ ar_dcanon_body xs m Q X := by
  rintro ⟨cx, dPtr, ⟨⟩⟩ m Q X
    ⟨s, d, gcl0, gch0, gsy0, R, hmasks, hd_len, hgsy_len, hgcl_len, hgch_len, hm, hQ⟩
  have hs_ok : ArCtxLengthsOk s := by ar_ctx_lengths
  have hvs_len : s.g_vs.length = 4 := hs_ok.g_vs
  sym => fsteps_nogrp; ftactic =>
    refine wp_loop_group (fun rem ⟨nV, maskV, ⟨⟩⟩ m1 =>
        maskV.toNat ≤ 16 ∧ rem = 16 - maskV.toNat ∧
        ∃ gsy1 gcl1 gch1, Phase1MaskInv s d gsy0 gsy1 gcl0 gcl1 gch0 gch1 nV.toNat maskV.toNat ∧
          DcanonMem cx dPtr s d gsy1 gcl1 gch1 R m1) ?_ ?_
    · intro J1 rem ⟨nV, maskV, ⟨⟩⟩ m1 hrec1 ⟨hmask_le, _, gsy1, gcl1, gch1, hpinv, hm1⟩
      have hn_le := hpinv.1; have hgsy1 := hpinv.2.1
      have hgcl1 := hpinv.2.2.1; have hgch1 := hpinv.2.2.2.1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hmask16 : maskV.toNat < 16 := by c0_omega
            refine wp_join_group (fun ⟨n2V, ⟨⟩⟩ m2 => ∃ gsy2 gcl2 gch2,
                Phase1MaskInv s d gsy0 gsy2 gcl0 gcl2 gch0 gch2 n2V.toNat (maskV.toNat + 1) ∧
                DcanonMem cx dPtr s d gsy2 gcl2 gch2 R m2)
              (fun _ ⟨n2V, ⟨⟩⟩ m2 ⟨gsy2, gcl2, gch2, hpinv2, hm2⟩ => by
                sym => fsteps; ftactic =>
                  have hmp1 := bv32_add1_lt16 hmask16
                  exact hrec1 (16 - (maskV + 1).toNat) (n2V, maskV + 1, ⟨⟩) m2
                    (phase_step16_rem_lt (by assumption) hmask16 hmp1)
                    ⟨by wnf_omega, rfl, gsy2, gcl2, gch2, by rw [hmp1]; exact hpinv2, hm2⟩)
              (fun J2 hJ2 => by
                have hd_idx := Nat.lt_of_lt_of_le hmask16 hd_len
                sym =>
                  fsteps_nogrp
                  · fcall hCfrom
                    ftactic =>
                      rename_i l h hlh
                      try simp only [toArCtxState_set_gsy, toArCtxState_toArCtx] at hlh
                      refine wp_join_group (fun ⟨n2V, ⟨⟩⟩ m2 => ∃ gsy2 gcl2 gch2,
                          Phase1MaskInv s d gsy0 gsy2 gcl0 gcl2 gch0 gch2
                            n2V.toNat (maskV.toNat + 1) ∧
                          DcanonMem cx dPtr s d gsy2 gcl2 gch2 R m2)
                        (fun _ ⟨n2V, ⟨⟩⟩ m2 h2 => hJ2 (n2V, ⟨⟩) m2 h2)
                        (fun _J2a _hJ2a => by
                          refine wp_join0 (fun m' => m' = m1 ∧ (l ≠ 0#64 ∨ h ≠ 0#64)) ?_ ?_
                          · rintro _ m' ⟨rfl, _⟩
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_loop_group (fun rem ⟨lenV, jV, ⟨⟩⟩ mj =>
                                  rem = 4 - jV.toNat ∧ ∃ gsy_j,
                                    Phase1JInv s gsy0 gsy1 gsy_j nV.toNat maskV.toNat
                                      jV.toNat lenV.toNat ∧
                                    DcanonMem cx dPtr s d gsy_j gcl1 gch1 R mj) ?_ ?_
                              · intro Jj rem ⟨lenV, jV, ⟨⟩⟩ mj hrecj ⟨_, gsy_j, hjinv, hmj⟩
                                have hlen_le := hjinv.2.1; have hgsy_j := hjinv.2.2.1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hj4 : jV.toNat < 4 := by c0_omega
                                      refine wp_join_group (fun ⟨lenN, ⟨⟩⟩ mj' => ∃ gsy_n,
                                          Phase1JInv s gsy0 gsy1 gsy_n nV.toNat maskV.toNat
                                            (jV.toNat + 1) lenN.toNat ∧
                                          DcanonMem cx dPtr s d gsy_n gcl1 gch1 R mj')
                                        (fun _ ⟨lenN, ⟨⟩⟩ mj' ⟨gsy_n, hninv, hmj'⟩ => by
                                          sym => fsteps; ftactic =>
                                            have hjp1 := bv32_add1_lt5
                                              (Nat.lt_trans hj4 (by decide : 4 < 5))
                                            exact hrecj (4 - (jV + 1).toNat) (lenN, jV + 1, ⟨⟩) mj'
                                              (by wnf_omega)
                                              ⟨rfl, gsy_n, by rw [hjp1]; exact hninv, hmj'⟩)
                                        (fun Jjn hJjn => by
        have ⟨hlens_j, hmj_g⟩ := dcanonMem_iff_gate.mp hmj
        dsimp only [arCtxGateMem] at hmj_g; clear hmj
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hmj : DcanonMem cx dPtr s d gsy_j gcl1 gch1 R mj :=
                dcanonMem_iff_gate.mpr ⟨hlens_j, by dsimp only [arCtxGateMem]; exact hmj_g⟩
              clear hmj_g
              have hbit : maskV.toNat.testBit jV.toNat = true :=
                (bv32_shr_mod32_and1_eq maskV jV hmask16 hj4).mp
                  (ar_dcanon_shr_ne0 (by assumption))
              have h5n := bv32_mul5_toNat (gsy_mul5_lt32 (Nat.le_trans hn_le hmask_le))
              have h5nr := bv32_mul5_r_toNat (gsy_mul5_lt32 (Nat.le_trans hn_le hmask_le))
              refine wp_loop_group (fun remq ⟨qV, ⟨⟩⟩ mq =>
                  mj = mq ∧ qV.toNat ≤ lenV.toNat ∧ remq = qV.toNat ∧
                  (∀ r, qV.toNat + 1 ≤ r → r ≤ lenV.toNat →
                    (s.g_vs.getD jV.toNat 0#32).toNat <
                      (gsy_j.getD (5 * nV.toNat + r) 0#32).toNat)) ?_ ?_
              · rintro Jq remq ⟨qV, ⟨⟩⟩ mq hrecq ⟨rfl, hq_le, _, hq_gt⟩
                refine wp_join0 (fun mq' => mj = mq' ∧ (qV.toNat = 0 ∨
                    (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat ≤
                      (s.g_vs.getD jV.toNat 0#32).toNat)) ?_ ?_
                · rintro _ mq' ⟨rfl, hq_le_x⟩
                  refine wp_join_group (fun ⟨lenN, ⟨⟩⟩ mj' => ∃ gsy_n,
                      Phase1JInv s gsy0 gsy1 gsy_n nV.toNat maskV.toNat
                        (jV.toNat + 1) lenN.toNat ∧
                      DcanonMem cx dPtr s d gsy_n gcl1 gch1 R mj')
                    (fun _ ⟨lenN, ⟨⟩⟩ mj' h => hJjn (lenN, ⟨⟩) mj' h)
                    (fun _Jdup _hJdup => by
                      refine wp_join0 (fun mq' => mj = mq' ∧ (qV.toNat = 0 ∨
                          (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat <
                            (s.g_vs.getD jV.toNat 0#32).toNat)) ?_ ?_
                      · rintro _ mq' ⟨rfl, hq_lt_x⟩
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_loop_group (fun remk ⟨kV, ⟨⟩⟩ mk =>
                              remk = kV.toNat - qV.toNat ∧ ∃ gsy_k,
                                Phase1KInv s gsy0 gsy1 gsy_j gsy_k nV.toNat
                                  qV.toNat lenV.toNat kV.toNat ∧
                                DcanonMem cx dPtr s d gsy_k gcl1 gch1 R mk) ?_ ?_
                          · intro Jk remk ⟨kV, ⟨⟩⟩ mk hreck ⟨_, gsy_k, hkinv, hmk⟩
                            have hqk := hkinv.1; have hkl := hkinv.2.1
                            have hgsy_k := hkinv.2.2.1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hkgt : qV.toNat < kV.toNat := by c0_omega
                                  have hkp1 := bv32_add1_lt5
                                    (Nat.lt_trans
                                      (Nat.lt_of_le_of_lt (Nat.le_trans hkl hlen_le) hj4)
                                      (by decide : 4 < 5))
                                  have hkm1 :=
                                    bv32_sub1_toNat (Nat.lt_of_le_of_lt (Nat.zero_le _) hkgt)
                                  have hk_src : (5 * nV).toNat + kV.toNat < gsy_k.length := by
                                    rw [h5n]; wnf_omega
                                  have hk_dst : (5 * nV).toNat + (kV + 1).toNat <
                                      gsy_k.length := by rw [h5n, hkp1]; wnf_omega
                                  sym => fsteps; ftactic =>
                                    refine hreck ((kV - 1).toNat - qV.toNat) (kV - 1, ⟨⟩) _
                                      (by wnf_omega) ⟨rfl, gsy_k.set (5 * nV.toNat + kV.toNat + 1)
                                        (gsy_k.getD (5 * nV.toNat + kV.toNat) 0#32), ?_, ?_⟩
                                    · rw [hkm1]
                                      exact phase1KInv_step hkinv hkgt (by wnf_omega) (by wnf_omega)
                                    · rw [d_getD_eq_getElem gsy_k 0#32 (by wnf_omega)]
                                      rename_i pk_h _ hm'
                                      rw [pk_h, (Nat.add_comm (kV.toNat + 1) (5 * nV.toNat)).trans
                                        (Nat.add_assoc (5 * nV.toNat) kV.toNat 1).symm] at hm'
                                      simp only [Nat.add_comm kV.toNat (5 * nV.toNat)] at hm'
                                      exact dcanonMem_repack_gsy List.length_set hm'
                              · ftactic =>
                                  have hkeq : kV.toNat = qV.toNat := by c0_omega
                                  rw [hkeq] at hkinv
                                  have hqp1 := bv32_add1_lt5
                                    (Nat.lt_trans
                                      (Nat.lt_of_le_of_lt (Nat.le_trans hkinv.2.1 hlen_le) hj4)
                                      (by decide : 4 < 5))
                                  have hlp1 := bv32_add1_lt5
                                    (Nat.lt_trans (Nat.lt_of_le_of_lt hlen_le hj4)
                                      (by decide : 4 < 5))
                                  have hdst : (5 * nV).toNat + (qV + 1).toNat <
                                      gsy_k.length := by rw [h5n, hqp1]; wnf_omega
                                  sym => fsteps; ftactic =>
                                    refine ⟨gsy_k.set (5 * nV.toNat + qV.toNat + 1)
                                      (s.g_vs.getD jV.toNat 0#32), ?_, ?_⟩
                                    · rw [hlp1]
                                      exact phase1KInv_done hjinv hkinv hj4 hbit
                                        (by wnf_omega) hq_lt_x hq_gt
                                    · rw [d_getD_eq_getElem s.g_vs 0#32 (hvs_len ▸ hj4)]
                                      rename_i pk_h _ hm'
                                      rw [pk_h, (Nat.add_comm (qV.toNat + 1) (5 * nV.toNat)).trans
                                        (Nat.add_assoc (5 * nV.toNat) qV.toNat 1).symm] at hm'
                                      exact dcanonMem_repack_gsy List.length_set hm'
                          · intro Jk hJk; sym => fsteps; tactic =>
                              exact hJk (lenV.toNat - qV.toNat) (lenV, ⟨⟩) mj
                                ⟨rfl, gsy_j, ⟨hq_le, Nat.le_refl _, hgsy_j,
                                  hjinv.2.2.2.1, fun _ _ _ => rfl, fun _ _ _ => by wnf_omega⟩, hmj⟩
                      · intro _Jndup _hJndup
                        by_cases hq0 : 0 < qV.toNat
                        · have h5q_lt : (5 * nV).toNat + qV.toNat < gsy_j.length := by
                            rw [h5n]; wnf_omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hmemq : gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32 =
                                    s.g_vs.getD jV.toNat 0#32 := by
                                  rw [d_getD_eq_getElem gsy_j 0#32 (by wnf_omega),
                                    d_getD_eq_getElem s.g_vs 0#32 (hvs_len ▸ hj4)]
                                  simpa only [h5n, h5nr, Nat.add_comm] using
                                    (by assumption : gsy_j[_]'_ = s.g_vs[_]'_)
                                exact ⟨gsy_j, phase1JInv_dup hjinv hj4 hbit hq0 hq_le hmemq, hmj⟩
                            · ftactic =>
                                refine ⟨rfl, Or.inr ?_⟩
                                have hne : gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32 ≠
                                    s.g_vs.getD jV.toNat 0#32 := by
                                  intro he
                                  rw [d_getD_eq_getElem gsy_j 0#32 (by wnf_omega),
                                    d_getD_eq_getElem s.g_vs 0#32 (hvs_len ▸ hj4)] at he
                                  exact ‹¬ gsy_j[_]'_ = s.g_vs[_]'_›
                                    (by simpa only [h5n, h5nr, Nat.add_comm] using he)
                                rcases hq_le_x with h0 | hle
                                · exact False.elim (Nat.ne_of_gt hq0 h0)
                                · exact Nat.lt_of_le_of_ne hle fun h =>
                                    hne (BitVec.eq_of_toNat_eq h)
                        · sym =>
                            fsteps_nogrp
                            all_goals ftactic =>
                              first | c0_omega | exact ⟨rfl, Or.inl (by wnf_omega)⟩)
                · intro _Jwhile _hJwhile
                  by_cases hq0 : 0 < qV.toNat
                  · have h5q_lt : (5 * nV).toNat + qV.toNat < gsy_j.length := by
                      rw [h5n]; wnf_omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hqm1 := bv32_sub1_toNat hq0
                          have hgt : (s.g_vs.getD jV.toNat 0#32).toNat <
                              (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat := by
                            rw [d_getD_eq_getElem gsy_j 0#32 (by wnf_omega),
                              d_getD_eq_getElem s.g_vs 0#32 (hvs_len ▸ hj4)]
                            c0_grind
                          exact hrecq (qV - 1).toNat (qV - 1, ⟨⟩) mj (by wnf_omega)
                            ⟨rfl, by wnf_omega, rfl, fun r hr1 hr2 => by
                              rw [hqm1] at hr1
                              by_cases hrq : r = qV.toNat
                              · subst hrq; exact hgt
                              · exact hq_gt r (by wnf_omega) hr2⟩
                      · ftactic =>
                          have hnotlt : (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat ≤
                              (s.g_vs.getD jV.toNat 0#32).toNat := by
                            rw [d_getD_eq_getElem gsy_j 0#32 (by wnf_omega),
                              d_getD_eq_getElem s.g_vs 0#32 (hvs_len ▸ hj4)]
                            c0_grind
                          exact ⟨rfl, Or.inr hnotlt⟩
                  · sym =>
                      fsteps_nogrp
                      all_goals ftactic =>
                        first | c0_omega | exact ⟨rfl, Or.inl (by wnf_omega)⟩
              · intro Jq hJq; sym => fsteps; tactic =>
                  exact hJq lenV.toNat (lenV, ⟨⟩) mj
                    ⟨rfl, Nat.le_refl _, rfl, fun _ _ _ => by wnf_omega⟩
          · ftactic =>
              have hmj : DcanonMem cx dPtr s d gsy_j gcl1 gch1 R mj :=
                dcanonMem_iff_gate.mpr ⟨hlens_j, by dsimp only [arCtxGateMem]; exact hmj_g⟩
              have hnbit : maskV.toNat.testBit jV.toNat = false :=
                Bool.eq_false_iff.mpr fun hb =>
                  ar_dcanon_shr_eq0 (by assumption)
                    ((bv32_shr_mod32_and1_eq maskV jV hmask16 hj4).mpr hb)
              exact ⟨gsy_j, phase1JInv_skip hjinv hj4 hnbit, hmj⟩)
                                  · ftactic =>
                                      have hjeq : jV.toNat = 4 := by have := hjinv.1; c0_omega
                                      rw [hjeq] at hjinv hlen_le
                                      have h5n := bv32_mul5_toNat
                                        (gsy_mul5_lt32
                                          (Nat.le_of_lt (Nat.lt_of_le_of_lt hn_le hmask16)))
                                      have h5n0 : (5 * nV).toNat < gsy_j.length := by
                                        rw [h5n]; wnf_omega
                                      have hgcl_lt : nV.toNat < gcl1.length := by wnf_omega
                                      have hgch_lt : nV.toNat < gch1.length := by wnf_omega
                                      have hnp1 : (nV + 1).toNat = nV.toNat + 1 := by c0_omega
                                      sym => fsteps; ftactic =>
                                        rename_i pk_h2 _ _ _ _ _ _ _ pk_h1 _ _ _ _ pk_h _ hm'
                                        rw [pk_h, pk_h1, pk_h2] at hm'
                                        refine ⟨gsy_j.set (5 * nV.toNat) lenV,
                                          gcl1.set nV.toNat l, gch1.set nV.toNat h, ?_, ?_⟩
                                        · rw [hnp1]
                                          refine phase1MaskInv_step_nonzero hpinv hmask16 hjinv
                                            (by wnf_omega) (by wnf_omega) (by wnf_omega) ?_
                                          rw [d_getD_eq_getElem d 0#64 hd_idx]; exact hlh
                                        · exact dcanonMem_repack_gsy_gcl_gch hs_ok
                                            List.length_set hm'
                              · intro Jj hJj; sym => fsteps; tactic =>
                                  exact hJj 4 (0#32, 0#32, ⟨⟩) m' ⟨rfl, gsy1,
                                    ⟨by decide, by decide, hgsy1, fun _ _ => rfl,
                                      fun _ => by simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                                        Nat.not_lt_zero, false_and, exists_false],
                                      List.Pairwise.nil⟩, hm1⟩
                          · intro _Js1 _hJs1
                            sym =>
                              fsteps
                              · ftactic => exact ⟨rfl, Or.inl (by assumption)⟩
                              · ftactic => exact ⟨rfl, Or.inr (by assumption)⟩
                              · ftactic =>
                                  rw [‹l = 0#64›, ‹h = 0#64›, coeff128_zero] at hlh
                                  refine ⟨gsy1, gcl1, gch1, phase1MaskInv_step_zero hpinv ?_, hm1⟩
                                  rw [d_getD_eq_getElem d 0#64 hd_idx, ← hlh])
                  · ftactic =>
                      have hdz : d.getD maskV.toNat 0#64 = 0#64 := by
                        rw [d_getD_eq_getElem d 0#64 hd_idx]; assumption
                      exact ⟨gsy1, gcl1, gch1,
                        phase1MaskInv_step_zero hpinv (by rw [hdz]; rfl), hm1⟩)
        · ftactic =>
            have hmeq : maskV.toNat = 16 := by c0_omega
            rw [hmeq] at hpinv
            exact ar_dcanon_p2 Γ hCadd hMcmp hmasks hgsy_len hgcl_len hgch_len hpinv hm1 hQ
    · intro J1 hJ1; sym => fsteps; tactic =>
        exact hJ1 16 (0#32, 0#32, ⟨⟩) m ⟨by decide, rfl, gsy0, gcl0, gch0,
          ⟨by decide, rfl, rfl, rfl,
            ⟨by decide, fun _ hk => absurd hk (Nat.not_lt_zero _),
              fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
            fun σ => by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, polyEval_zero]; rfl⟩, hm⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
