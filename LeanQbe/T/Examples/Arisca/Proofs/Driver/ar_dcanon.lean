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
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `ar_dcanon` (`Arisca.Proofs.Driver.ar_dcanon`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

/-- Minimal slice-comparison spec for `ar_mcmp(a, b)` required by `ar_dcanon`
(mode 2 of `arMcmpCombSpec`). -/
@[expose] public def arMcmpSliceSpec : Spec [i64, i64] [i32] :=
  fun ⟨a, b, ⟨⟩⟩ m Q _ => arMcmpSlicePre a b m Q

/-! ## 1. Monomial Slice & `ar_mcmp` Framing Helpers -/

private theorem ar_mcmp_gsy_focus {Γ : LeanQbe.T.Env}
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {base : BitVec 64} {gsy : List (BitVec 32)} {offA offB off1 off2 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h1 : off1 + 5 ≤ gsy.length) (h2 : off2 + 5 ≤ gsy.length) (hlt : off1 + 5 ≤ off2)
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
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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
  · rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> framecalc
  · have := hr h0; rwa [symListAt_drop_take5 hA5 hAle, symListAt_drop_take5 hB5 hBle] at this

private theorem ar_mcmp_gsy {Γ : LeanQbe.T.Env}
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {base pA pB : BitVec 64} {gsy : List (BitVec 32)} {offA offB : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hpA : pA = base + BitVec.ofNat 64 (4 * offA)) (hpB : pB = base + BitVec.ofNat 64 (4 * offB))
    (hA5 : offA + 5 ≤ gsy.length) (hB5 : offB + 5 ≤ gsy.length)
    (hdisj : offA + 5 ≤ offB ∨ offB + 5 ≤ offA)
    (hAle : (gsy.getD offA 0#32).toNat ≤ 4) (hBle : (gsy.getD offB 0#32).toNat ≤ 4)
    (hm : (array (t := i32) base gsy ⋆ R) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 → symListAt gsy offA = symListAt gsy offB) → Q (r, ⟨⟩) m) :
    Γ "ar_mcmp" [i64, i64] [i32] (pA, pB, ⟨⟩) m Q X := by
  subst hpA hpB
  rcases hdisj with hlt | hlt
  · exact ar_mcmp_gsy_focus hMcmp hA5 hB5 hlt hA5 hB5 hAle hBle (Or.inl ⟨rfl, rfl⟩) hm hQ
  · exact ar_mcmp_gsy_focus hMcmp hB5 hA5 hlt hA5 hB5 hAle hBle (Or.inr ⟨rfl, rfl⟩) hm hQ

private theorem bv32_shr_and1_ne0 (mask j : Nat) (hm : mask < 16) (hj : j < 4) :
    (((BitVec.ofNat 32 mask >>> BitVec.ofNat 32 j) &&& 1#32) ≠ 0#32) ↔ mask.testBit j = true := by
  have hsh : (BitVec.ofNat 32 mask >>> BitVec.ofNat 32 j).toNat = mask >>> j := by
    rw [bv_c0_toNat_ushiftRight_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : mask < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
      Nat.shiftRight_eq_div_pow]
  have hand : ((BitVec.ofNat 32 mask >>> BitVec.ofNat 32 j) &&& 1#32).toNat = (mask >>> j) % 2 := by
    rw [BitVec.toNat_and, hsh, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  constructor
  · intro hne
    have h1 : ((BitVec.ofNat 32 mask >>> BitVec.ofNat 32 j) &&& 1#32).toNat ≠ 0 :=
      fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [hand, Nat.shiftRight_eq_div_pow] at h1
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, bne_iff_ne]
    rw [Nat.and_comm 1, Nat.and_one_is_mod]; omega
  · intro ht h0; have h0' := congrArg BitVec.toNat h0
    rw [hand, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.shiftRight_eq_div_pow] at h0'
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, bne_iff_ne] at ht
    rw [Nat.and_comm 1, Nat.and_one_is_mod] at ht; omega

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
    fun i hi => symListAt_congr_eq (fun r hr => by
      rw [getD_set_ne gsyJ 0#32 lenV (by omega), hout (5 * i + r) (Or.inl (by omega))])
      (hinv1 i hi).2.1
  have hsym_new : symListAt (gsyJ.set (5 * n) lenV) (5 * n) =
      (List.range lenV.toNat).map (fun r => (gsyJ.getD (5 * n + 1 + r) 0#32).toNat) := by
    simp only [symListAt, hlen_eq]
    apply List.map_congr_left
    intro r hr
    rw [Nat.add_assoc, getD_set_ne gsyJ 0#32 lenV (by omega)]
  refine ⟨by omega, by simp [hgsyJ], by simp [hgcl1], by simp [hgch1],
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
  rcases hiInv with ⟨hgsy, hgcl, hgch, ⟨hn16, hinv, hsort⟩, hperm⟩
  have h80_sym : symListAt gsy' 80 = symListAt gsy_s (5 * i) :=
    symListAt_congr_eq hcp.2.2.1 (hinv i hi).2.1
  have h80_0 : (gsy'.getD 80 0#32).toNat = (gsy_s.getD (5 * i) 0#32).toNat := by
    rw [← Nat.add_zero 80, hcp.2.2.1 0 (by decide), Nat.add_zero]
  have hout_sym : ∀ t < n, symListAt gsy' (5 * t) = symListAt gsy_s (5 * t) := fun t ht =>
    symListAt_congr_eq (fun r hr => hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))) (hinv t ht).2.1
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
    · subst hti; simp [h80_sym]
    · simp [hti, hout_sym t ht]

private theorem phase2_step_j {s : ArCtxState} {gsy0 gsy_s gsy gsy' : List (BitVec 32)}
    {gcl_s gcl gch_s gch : List (BitVec 64)} {n i j : Nat} {tl th : BitVec 64}
    (hj0 : 0 < j) (hj : Phase2JInv s gsy0 gsy_s gsy gcl_s gcl gch_s gch n i j tl th)
    (_hin : i < n) (hcp : Copy5Inv gsy gsy' (5 * j) (5 * (j - 1)) 5)
    (hjl : j < gcl.length) (hjh : j < gch.length) :
    Phase2JInv s gsy0 gsy_s gsy' gcl_s (gcl.set j (gcl.getD (j - 1) 0#64)) gch_s
      (gch.set j (gch.getD (j - 1) 0#64)) n i (j - 1) tl th := by
  rcases hj with ⟨hji, hgsy, hgcl, hgch, h80le, h80vs, ⟨hn16, hinv, hsort⟩, hperm, h80s⟩
  have h80_sym : symListAt gsy' 80 = symListAt gsy 80 :=
    symListAt_congr_eq (fun r hr => hcp.2.2.2.1 (80 + r) (Or.inr (by omega))) h80le
  have h80_0 : gsy'.getD 80 0#32 = gsy.getD 80 0#32 := hcp.2.2.2.1 80 (Or.inr (by omega))
  have hslot_j : symListAt gsy' (5 * j) = symListAt gsy (5 * (j - 1)) :=
    symListAt_congr_eq hcp.2.2.1 (hinv (j - 1) (by omega)).2.1
  have hslot_o : ∀ t < n, t ≠ j → symListAt gsy' (5 * t) = symListAt gsy (5 * t) := fun t ht htj =>
    symListAt_congr_eq (fun r hr => by
      rcases show 5 * t + 5 ≤ 5 * j ∨ 5 * j + 5 ≤ 5 * t by omega with hlt | hlt
      · exact hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))
      · exact hcp.2.2.2.1 (5 * t + r) (Or.inr (by omega))) (hinv t ht).2.1
  refine ⟨by omega, by rw [hcp.2.1, hgsy], by simp [hgcl], by simp [hgch],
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
  rcases hj with ⟨hji, hgsy, hgcl, hgch, h80le, h80vs, ⟨hn16, hinv, hsort⟩, hperm, h80s⟩
  have hslot_j : symListAt gsy' (5 * j) = symListAt gsy 80 := symListAt_congr_eq hcp.2.2.1 h80le
  have hslot_o : ∀ t < n, t ≠ j → symListAt gsy' (5 * t) = symListAt gsy (5 * t) := fun t ht htj =>
    symListAt_congr_eq (fun r hr => by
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
    symListAt_congr_eq (fun r hr => hcp.2.2.2.1 (5 * t + r) (Or.inl (by omega))) (hinvk t ht).2.1
  refine ⟨by omega, hjn, by rw [hcp.2.1, hgsy], by simp [hgcl], by simp [hgch],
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
  refine ⟨by omega, by omega, by simp [hgl], fun idx hidx => ?_, fun r hr1 hr2 => ?_,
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
    have h := hpair a b (by simp; omega) (by simp; omega) hab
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
      have hqpos : 0 < q := by omega
      have hqlt : (gsy_j.getD (5 * n + q) 0#32).toNat < x.toNat := by
        rcases hq0 with rfl | hlt
        · omega
        · exact hlt
      by_cases ht1 : t + 1 = q
      · rw [Nat.add_assoc, show 1 + t = q by omega]; exact hqlt
      · have := hpair_get t (q - 1) (by omega) (by omega)
        rw [show 5 * n + 1 + (q - 1) = 5 * n + q by omega] at this
        exact lt_trans (by simpa only [Nat.add_assoc] using this) hqlt
    by_cases ha : a < q <;> by_cases hb : b < q
    · simp only [ha, hb, ↓reduceIte]; exact hpair_get a b hab (by omega)
    · by_cases hbeq : b = q
      · simp only [ha, hbeq, Nat.lt_irrefl, ↓reduceIte]; exact hax a ha
      · simp only [ha, hb, hbeq, ↓reduceIte]
        exact lt_trans (hax a ha) (hqlen b (by omega) (by omega))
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
  refine ⟨by omega, by omega, by simp [hgl],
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

private abbrev DcanonRpad (s : ArCtxState) (gsy0 : List (BitVec 32)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  region (s.gsy + BitVec.ofNat 64 (4 * gsy0.length))
    (align8 (4 * gsy0.length) - 4 * gsy0.length) ⋆ R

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
    (arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy' ⋆
      array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆ R) m' → Q (k, ⟨⟩) m'

private def dcanonP23 (cx tPtr : Val i64) (n : Val i32) : Expr Val Cont [i32] :=
  match ar_dcanon_body Val Cont (cx, cx, ()) with
  | @Expr.let_ _ _ _ [.bits 64] _ k1 => match k1 (cx, ()) with
    | @Expr.load _ _ _ (.bits 64) _ k2 => match k2 tPtr with
      | @Expr.group _ _ _ [[.bits 32, .bits 32]] bs _ => match bs (fun _ _ => False, ()) with
        | .cons b _ => match b (n, 0#32, ()) with
          | @Expr.let_ _ _ _ [.bool] _ k3 => match k3 (false, ()) with
            | .jnz _ _ f => f
            | _ => .ret (Arg.imm 0, ())
          | _ => .ret (Arg.imm 0, ())
        | _ => .ret (Arg.imm 0, ())
      | _ => .ret (Arg.imm 0, ())
    | _ => .ret (Arg.imm 0, ())
  | _ => .ret (Arg.imm 0, ())

private def evalSimple : {rs : List Ty} → Op Val rs → Option (Tup Val rs)
  | [.bits 64], ⟨.sext 32 64, (a, ())⟩ => some (BitVec.signExtend 64 a.val, ())
  | [.bits 64], ⟨.zext 32 64, (a, ())⟩ => some (BitVec.setWidth 64 a.val, ())
  | [.bits 64], ⟨.add (.bits 64), (a, b, ())⟩ => some (a.val + b.val, ())
  | [.bits 64], ⟨.mul (.bits 64), (a, b, ())⟩ => some (a.val * b.val, ())
  | [.bits 32], ⟨.add (.bits 32), (a, b, ())⟩ => some (a.val + b.val, ())
  | [.bits 32], ⟨.sub (.bits 32), (a, b, ())⟩ => some (a.val - b.val, ())
  | [.bits 32], ⟨.mul (.bits 32), (a, b, ())⟩ => some (a.val * b.val, ())
  | _, _ => none

private def skipToJc (gclPtr tl gchPtr th : Val i64) :
    Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | n, .let_ op k =>
    match evalSimple op with | some r => skipToJc gclPtr tl gchPtr th n (k r) | none => .hlt
  | 0, .load (.bits 64) _ k => skipToJc gclPtr tl gchPtr th 1 (k gclPtr)
  | 1, .load (.bits 64) _ k => skipToJc gclPtr tl gchPtr th 2 (k tl)
  | 2, .load (.bits 64) _ k => skipToJc gclPtr tl gchPtr th 3 (k gchPtr)
  | 3, .load (.bits 64) _ k => skipToJc gclPtr tl gchPtr th 4 (k th)
  | _, e => e

private def dcanonP2J (cx gsyPtr gclPtr gchPtr : Val i64) (nV iV kV : Val i32)
    (tl th : Val i64) (Jp2 : Cont [i32]) : Expr Val Cont [i32] :=
  match dcanonP23 cx gsyPtr nV with
  | @Expr.group _ _ _ [[.bits 32]] bs2 _ => match bs2 (Jp2, ()) with
    | .cons b2 _ => match b2 (iV, ()) with
      | @Expr.let_ _ _ _ [.bool] _ kc => match kc (false, ()) with
        | .jnz _ ti _ => match skipToJc gclPtr tl gchPtr th 0 ti with
          | @Expr.group _ _ _ [[.bits 32]] bsc _ => match bsc (fun _ _ => False, ()) with
            | .cons bc _ => match bc (kV, ()) with
              | @Expr.let_ _ _ _ [.bool] _ k => match k (false, ()) with
                | .jnz _ _ fc => fc
                | _ => .ret (Arg.imm 0, ())
              | _ => .ret (Arg.imm 0, ())
            | _ => .ret (Arg.imm 0, ())
          | _ => .ret (Arg.imm 0, ())
        | _ => .ret (Arg.imm 0, ())
      | _ => .ret (Arg.imm 0, ())
    | _ => .ret (Arg.imm 0, ())
  | _ => .ret (Arg.imm 0, ())

private def dcanonP3 (cx tPtr : Val i64) (n : Val i32) : Expr Val Cont [i32] :=
  match dcanonP23 cx tPtr n with
  | @Expr.group _ _ _ [[.bits 32]] bs _ => match bs (fun _ _ => False, ()) with
    | .cons b _ => match b (n, ()) with
      | @Expr.let_ _ _ _ [.bool] _ k => match k (false, ()) with
        | .jnz _ _ f => f
        | _ => .ret (Arg.imm 0, ())
      | _ => .ret (Arg.imm 0, ())
    | _ => .ret (Arg.imm 0, ())
  | _ => .ret (Arg.imm 0, ())

private theorem ar_dcanon_p3 (Γ : LeanQbe.T.Env)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {cx dPtr : Val i64} {nV : Val i32} {s : ArCtxState} {d gcl0 gch0 gcl2 gch2 : List (BitVec 64)}
    {gsy0 gsy2 : List (BitVec 32)} {R Rpad : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {m2 : Mem 64} (hRpad : Rpad = DcanonRpad s gsy0 R)
    (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hgsy_len : 85 ≤ gsy0.length) (hgcl_len : 16 ≤ gcl0.length) (hgch_len : 16 ≤ gch0.length)
    (hgsy2 : gsy2.length = gsy0.length)
    (hgcl2 : gcl2.length = gcl0.length) (hgch2 : gch2.length = gch0.length)
    (hinv2 : DcanonTermInv s gsy2 nV.toNat) (heval2 : ∀ σ : Nat → Bool,
      polyEval s.modW σ gsy2 gsyMOff gcl2 gch2 nV.toNat =
        denseEvalNOut s.modW σ s.g_vs d)
    (hm2 : (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy2 ⋆
      array64 s.gcl gcl2 ⋆ array64 s.gch gch2 ⋆ Rpad) m2)
    (hQ : DcanonPost cx dPtr s d gsy0 gcl0 gch0 R Q) :
    wp Γ Q X (dcanonP3 cx s.gsy nV) m2 := by
  unfold dcanonP3 dcanonP23
  refine wp_loop_group (fun rem3 ⟨iV3, kV, ⟨⟩⟩ m3 =>
      rem3 = nV.toNat - iV3.toNat ∧ ∃ gsy3 gcl3 gch3,
        Phase3IInv s gsy0 gsy2 gsy3 gcl2 gcl3 gch2 gch3 nV.toNat kV.toNat iV3.toNat ∧
        (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy3 ⋆
          array64 s.gcl gcl3 ⋆ array64 s.gch gch3 ⋆ Rpad) m3) ?_ ?_
  · intro Jp3 rem3 ⟨iV3, kV, ⟨⟩⟩ m3 hrecp3 ⟨_, gsy3, gcl3, gch3, hp3i, hm3⟩
    have hki := hp3i.1; have hin3 := hp3i.2.1; have hgsy3 := hp3i.2.2.1
    have hgcl3 := hp3i.2.2.2.1; have hgch3 := hp3i.2.2.2.2.1
    have htail3 := hp3i.2.2.2.2.2.2.1; have hn16 := hinv2.1
    ar_hsteps_nogrp
    · have hi_lt : iV3.toNat < nV.toNat := hc
      have hip1 := bv32_add1_toNat (by omega : iV3.toNat + 1 < 2 ^ 32)
      have hi_gcl3 : (BitVec.setWidth 64 iV3).toNat < gcl3.length := by rw [bv64_sw_toNat]; omega
      have hi_gch3 : (BitVec.setWidth 64 iV3).toNat < gch3.length := by rw [bv64_sw_toNat]; omega
      ar_hsteps_nogrp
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
                (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_k ⋆
                  array64 s.gcl gcl_k ⋆ array64 s.gch gch_k ⋆ Rpad) mk')
              (fun _ ⟨kN, ⟨⟩⟩ mk' ⟨gsy_k, gcl_k, gch_k, hpn, hmk'⟩ => by
                ar_hsteps; exact hrecp3 (nV.toNat - jV.toNat) (jV, kN, ⟨⟩) mk' (by omega)
                  ⟨rfl, gsy_k, gcl_k, gch_k, hpn, hmk'⟩)
              (fun Jkn hJkn => by
                refine wp_join0 (fun mk' => mk' = m3 ∧ (lV ≠ 0#64 ∨ hV ≠ 0#64))
                  (fun _ mk' ⟨hmk', _⟩ => by
                    subst mk'; ar_hsteps_nogrp
                    refine wp_loop_group (fun remq ⟨qV, ⟨⟩⟩ mq => remq = 5 - qV.toNat ∧
                        ∃ gsy_q, Copy5Inv gsy3 gsy_q (5 * kV.toNat) (5 * iV3.toNat) qV.toNat ∧
                        (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_q ⋆
                          array64 s.gcl gcl3 ⋆ array64 s.gch gch3 ⋆ Rpad) mq) ?_ ?_
                    · intro Jq remq ⟨qV, ⟨⟩⟩ mq hrecq ⟨_, gsy_q, hcpq, hmq⟩
                      have hq_le := hcpq.1; have hgl_q := hcpq.2.1
                      ar_hsteps_nogrp
                      · have hq5 : qV.toNat < 5 := hc; clear hc
                        have hqp1 := bv32_add1_toNat (by omega : qV.toNat + 1 < 2 ^ 32)
                        have h5k := bv32_mul5_toNat (by omega : 5 * kV.toNat < 2 ^ 32)
                        have h5i3 := bv32_mul5_toNat (by omega : 5 * iV3.toNat < 2 ^ 32)
                        have h5kq : (BitVec.setWidth 64 (5 * kV + qV)).toNat < gsy_q.length :=
                          bv64_sw_mul5_add_lt (by omega) hq5 (by omega)
                        ar_hsteps_nogrp
                        refine hrecq (5 - (qV + 1).toNat) (qV + 1, ⟨⟩) _ (by omega)
                          ⟨rfl, gsy_q.set (5 * kV.toNat + qV.toNat)
                            (gsy_q.getD (5 * iV3.toNat + qV.toNat) 0#32), ?_, ?_⟩
                        · rw [hqp1]; exact copy5Inv_step hcpq hq5 (by omega) (by omega)
                            (by rcases Nat.eq_or_lt_of_le hki with he | _
                                · exact Or.inl (by omega)
                                · exact Or.inr (Or.inl (by omega)))
                        · rw [set_eq_of_eq (j := 5 * kV.toNat + qV.toNat)
                              (w := gsy_q.getD (5 * iV3.toNat + qV.toNat) 0#32)
                              (bv64_sw_mul5_add_eq (by omega) hq5)
                              (getElem_eq_getD 0#32 (by rw [h5i3]; omega) (by rw [h5i3]))] at hm
                          framecalc
                      · have hq5 : qV.toNat = 5 := by simp only [BitVec.reduceToNat] at hc; omega
                        rw [hq5] at hcpq
                        have hkp1 := bv32_add1_toNat (by omega : kV.toNat + 1 < 2 ^ 32); ar_hsteps
                        refine hJkn (kV + 1, ⟨⟩) _
                          ⟨gsy_q, gcl3.set kV.toNat lV, gch3.set kV.toNat hV, ?_, ?_⟩
                        · rw [hkp1]; exact phase3_step_nonzero hp3i hinv2 hij hjn hcpq
                            (by omega) (by omega) hsymj hlhj
                        · rw [set_eq_of_eq (j := kV.toNat) (w := hV) bv64_sw_toNat rfl,
                            set_eq_of_eq (j := kV.toNat) (w := lV) bv64_sw_toNat rfl] at hm
                          framecalc
                    · intro Jq hJq; ar_hsteps
                      exact hJq 5 (0#32, ⟨⟩) m3 ⟨rfl, gsy3, copy5Inv_init gsy3 _ _, hm3⟩)
                  (fun Js hJs => by
                    ar_hsteps
                    · exact hJs m3 ⟨rfl, Or.inl hc⟩
                    · exact hJs m3 ⟨rfl, Or.inr hc⟩
                    · rw [‹lV = 0#64›, ‹hV = 0#64›, coeff128_zero] at hlhj
                      exact hJkn (kV, ⟨⟩) m3 ⟨gsy3, gcl3, gch3,
                        phase3_step_zero hp3i hinv2 hij hjn hsymj hlhj.symm, hm3⟩)))
          (fun Jex3 hJex3 => by
            ar_hsteps_nogrp
            · have hjn' : jV.toNat < nV.toNat := hc; clear hc
              have hjp1 := bv32_add1_toNat (by omega : jV.toNat + 1 < 2 ^ 32)
              have hsi_0 : (gsy3.getD (5 * iV3.toNat) 0#32).toNat ≤ 4 := by
                have := congrArg (fun x => x.getD 0 0#32) (htail3 iV3.toNat (by omega) (by omega)).1
                rw [slice5_getD _ _ 0 (by decide), slice5_getD _ _ 0 (by decide)] at this
                have ht0 : gsy3.getD (5 * iV3.toNat) 0#32 = gsy2.getD (5 * iV3.toNat) 0#32 := by
                  simpa only [Nat.add_zero] using this
                rw [ht0]; exact (hinv2.2.1 iV3.toNat hi_lt).2.1
              have hsj_0 : (gsy3.getD (5 * jV.toNat) 0#32).toNat ≤ 4 := by
                have := congrArg (fun x => x.getD 0 0#32) (htail3 jV.toNat (by omega) hjn').1
                rw [slice5_getD _ _ 0 (by decide), slice5_getD _ _ 0 (by decide)] at this
                have ht0 : gsy3.getD (5 * jV.toNat) 0#32 = gsy2.getD (5 * jV.toNat) 0#32 := by
                  simpa only [Nat.add_zero] using this
                rw [ht0]; exact (hinv2.2.1 jV.toNat hjn').2.1
              ar_hsteps_nogrp; dsimp only [Arg.val]; apply wp_call_of_spec
              refine ar_mcmp_gsy hMcmp (offA := 5 * jV.toNat) (offB := 5 * iV3.toNat)
                (base := s.gsy) (gsy := gsy3)
                (R := arCtxMem cx s ⋆ array64 dPtr d ⋆ array64 s.gcl gcl3 ⋆
                  array64 s.gch gch3 ⋆ Rpad)
                ?_ ?_ (by omega) (by omega) (Or.inr (by omega)) hsj_0 hsi_0
                (by framecalc) fun r hr => ?_
              · dsimp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, bv64_sw_toNat, bv32_mul5_toNat (by omega),
                  BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              · dsimp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, bv64_sw_toNat, bv32_mul5_toNat (by omega),
                  BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              · ar_hsteps_nogrp
                · have hr0 : r = 0#32 := hc
                  have hsym_j : symListAt gsy2 (5 * jV.toNat) = symListAt gsy2 (5 * iV3.toNat) := by
                    have h3 := hr hr0
                    have hsj := symListAt_congr_slice5 (htail3 jV.toNat (by omega) hjn').1 hsj_0
                    have hsi := symListAt_congr_slice5
                      (htail3 iV3.toNat (by omega) (by omega)).1 hsi_0
                    rw [hsj, hsi] at h3; exact h3
                  clear hc; apply wp_call_of_spec; apply hCadd
                  refine ⟨s, array64 dPtr d ⋆ array (t := i32) s.gsy gsy3 ⋆
                      array64 s.gcl gcl3 ⋆ array64 s.gch gch3 ⋆ Rpad,
                    hmasks, by dsimp only [Arg.val]; framecalc, fun l' h' hlh' => ?_⟩
                  ar_hsteps
                  refine hrecj (nV.toNat - (jV + 1).toNat) (l', h', jV + 1, ⟨⟩) m3
                    (by omega) ⟨by omega, by omega, rfl, rfl, fun dlt hdlt => ?_, ?_⟩
                  · rw [hjp1] at hdlt; have hdlt' : dlt < (jV.toNat - iV3.toNat) + 1 := by omega
                    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hdlt') with rfl | hlt
                    · simpa [show iV3.toNat + (jV.toNat - iV3.toNat) = jV.toNat by omega]
                        using hsym_j
                    · exact hsymj dlt (by omega)
                  · rw [hjp1, show jV.toNat + 1 - iV3.toNat = (jV.toNat - iV3.toNat) + 1 by omega,
                      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                      show iV3.toNat + (jV.toNat - iV3.toNat) = jV.toNat by omega,
                      ← hlhj, ← (htail3 jV.toNat (by omega) hjn').2.1,
                      ← (htail3 jV.toNat (by omega) hjn').2.2]
                    dsimp only [Arg.val] at hlh'
                    simpa only [bv64_sw_toNat,
                      d_getD_eq_getElem gcl3 0#64 (i := jV.toNat) (by omega),
                      d_getD_eq_getElem gch3 0#64 (i := jV.toNat) (by omega)] using hlh'
                · exact hJex3 m3 rfl
            · exact hJex3 m3 rfl)
      · intro Jj hJj; ar_hsteps
        simp only [bv64_sw_toNat, ← d_getD_eq_getElem gcl3 0#64 (i := iV3.toNat) (by omega),
          ← d_getD_eq_getElem gch3 0#64 (i := iV3.toNat) (by omega)]
        refine hJj (nV.toNat - (iV3 + 1).toNat)
          (gcl3.getD iV3.toNat 0#64, gch3.getD iV3.toNat 0#64, iV3 + 1, ⟨⟩) m3
          ⟨by omega, by omega, rfl, rfl, fun dlt hdlt => ?_, ?_⟩
        · rw [show dlt = 0 by omega, Nat.add_zero]
        · rw [hip1, show iV3.toNat + 1 - iV3.toNat = 1 by omega, List.range_one,
            List.foldl_cons, List.foldl_nil, BitVec.zero_add,
            (htail3 iV3.toNat (Nat.le_refl _) hi_lt).2.1,
            (htail3 iV3.toNat (Nat.le_refl _) hi_lt).2.2, Nat.add_zero]
    · have hin_eq : iV3.toNat = nV.toNat := by omega
      have hpe := hp3i.2.2.2.2.2.2.2
      simp only [hin_eq, Nat.sub_self, polyEvalRange_zero, BitVec.add_zero] at hpe; ar_hsteps
      have hm_pad : (arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy3 ⋆
          array64 s.gcl gcl3 ⋆ array64 s.gch gch3 ⋆ R) m3 := by
        have hm3' : (array (t := i32) s.gsy gsy3 ⋆
            region (s.gsy + BitVec.ofNat 64 (4 * gsy3.length))
              (align8 (4 * gsy3.length) - 4 * gsy3.length) ⋆
            (arCtxMem cx s ⋆ array64 dPtr d ⋆ array64 s.gcl gcl3 ⋆
              array64 s.gch gch3 ⋆ R)) m3 := by
          rw [hRpad, DcanonRpad] at hm3; rw [hgsy3]; framecalc
        have hm3p := region_merge_pad_u32 hm3'
        framecalc using hm3p
      refine hQ kV gsy3 gcl3 gch3 m3 (by omega) hgsy3 (by omega) (by omega)
        hp3i.2.2.2.2.2.1.2.1 hp3i.2.2.2.2.2.1.2.2 (fun σ => ?_) hm_pad
      rw [hpe σ, heval2 σ]
  · intro Jp3 hJp3; ar_hsteps
    exact hJp3 nV.toNat (0#32, 0#32, ⟨⟩) m2 ⟨Nat.sub_zero _, gsy2, gcl2, gch2,
      ⟨Nat.zero_le _, Nat.zero_le _, hgsy2, rfl, rfl,
        ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
        fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun σ => by simp [polyEval_zero]; rfl⟩, hm2⟩

private theorem ar_dcanon_p2_j (Γ : LeanQbe.T.Env)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {cx dPtr : Val i64} {nV iV kV : Val i32} {tl th : BitVec 64} {s : ArCtxState}
    {d gcl0 gch0 gcl1 gch1 gcl2 gch2 : List (BitVec 64)} {gsy0 gsy1 gsy2 gsy_c : List (BitVec 32)}
    {Rpad : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Jp2 : Cont [i32]} {mc : Mem 64}
    (hgsy_len : 85 ≤ gsy0.length) (hgcl_len : 16 ≤ gcl0.length) (hgch_len : 16 ≤ gch0.length)
    (hgsy1 : gsy1.length = gsy0.length)
    (hgcl1 : gcl1.length = gcl0.length) (hgch1 : gch1.length = gch0.length)
    (hp2i : Phase2IInv s gsy0 gsy1 gsy2 gcl1 gcl2 gch1 gch2 nV.toNat) (hi_n : iV.toNat < nV.toNat)
    (htl : tl = gcl2.getD iV.toNat 0#64) (hth : th = gch2.getD iV.toNat 0#64)
    (hcp : Copy5Inv gsy2 gsy_c 80 (5 * iV.toNat) kV.toNat) (hk5 : kV.toNat = 5)
    (hmc : (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_c ⋆
      array64 s.gcl gcl2 ⋆ array64 s.gch gch2 ⋆ Rpad) mc)
    (hrecp2 : ∀ rem' (xs' : Tup Val [i32]) m', rem' < nV.toNat - iV.toNat → (match xs' with
      | (i', ⟨⟩) => (i'.toNat ≤ nV.toNat ∨ nV.toNat = 0 ∧ i'.toNat = 1) ∧
        rem' = nV.toNat - i'.toNat ∧
        ∃ gsy' gcl' gch', Phase2IInv s gsy0 gsy1 gsy' gcl1 gcl' gch1 gch' nV.toNat ∧
          (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy' ⋆
            array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆ Rpad) m') → Jp2 xs' m') :
    wp Γ Q X (dcanonP2J cx s.gsy s.gcl s.gch nV iV kV tl th Jp2) mc := by
  have hgsy2 := hp2i.1; have hgcl2 := hp2i.2.1; have hgch2 := hp2i.2.2.1
  have hn16 := hp2i.2.2.2.1.1
  have hi_gcl : iV.toNat < gcl2.length := by omega
  have hi_gch : iV.toNat < gch2.length := by omega
  unfold dcanonP2J dcanonP23
  refine wp_loop_group (fun remj ⟨_kV, jV, ⟨⟩⟩ mj => remj = jV.toNat ∧
      ∃ gsy_j gcl_j gch_j, Phase2JInv s gsy0 gsy2 gsy_j gcl2 gcl_j gch2 gch_j
        nV.toNat iV.toNat jV.toNat tl th ∧
      (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_j ⋆
        array64 s.gcl gcl_j ⋆ array64 s.gch gch_j ⋆ Rpad) mj) ?_ ?_
  · intro Jj remj ⟨_kV, jV, ⟨⟩⟩ mj hrecj ⟨_, gsy_j, gcl_j, gch_j, hjinv, hmj⟩
    have hji := hjinv.1; have hgsy_j := hjinv.2.1
    have hgcl_j := hjinv.2.2.1; have hgch_j := hjinv.2.2.2.1
    refine wp_join0 (fun mj' =>
        (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_j ⋆
          array64 s.gcl gcl_j ⋆ array64 s.gch gch_j ⋆ Rpad) mj')
      (fun _ mj' hmj' => by
        ar_hsteps_nogrp
        refine wp_loop_group (fun remf ⟨kV, ⟨⟩⟩ mf => remf = 5 - kV.toNat ∧ ∃ gsy_f,
            Copy5Inv gsy_j gsy_f (5 * jV.toNat) 80 kV.toNat ∧
            (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_f ⋆
              array64 s.gcl gcl_j ⋆ array64 s.gch gch_j ⋆ Rpad) mf) ?_ ?_
        · intro Jf remf ⟨kV, ⟨⟩⟩ mf hrecf ⟨_, gsy_f, hcpf, hmf⟩
          have hk_le := hcpf.1; have hgl_f := hcpf.2.1
          ar_hsteps_nogrp
          · have hk5f : kV.toNat < 5 := hc
            have hkp1 := bv32_add1_toNat (by omega : kV.toNat + 1 < 2 ^ 32)
            have h5jk : (BitVec.setWidth 64 (5 * jV + kV)).toNat < gsy_f.length :=
              bv64_sw_mul5_add_lt (by omega) hk5f (by omega)
            have h80k :
                (BitVec.ofNat 64 80).toNat + (BitVec.setWidth 64 kV).toNat < gsy_f.length := by
              rw [BitVec.toNat_ofNat, bv64_sw_toNat, Nat.mod_eq_of_lt (by decide)]; omega
            ar_hsteps_nogrp
            refine hrecf (5 - (kV + 1).toNat) (kV + 1, ⟨⟩) _ (by omega)
              ⟨rfl, gsy_f.set (5 * jV.toNat + kV.toNat) (gsy_f.getD (80 + kV.toNat) 0#32), ?_, ?_⟩
            · rw [hkp1]
              exact copy5Inv_step hcpf hk5f (by omega) (by omega) (Or.inr (Or.inl (by omega)))
            · have h80k' : BitVec.toNat (80 : BitVec 64) + BitVec.toNat kV < gsy_f.length := by
                rw [show (80 : BitVec 64).toNat = 80 from rfl]; omega
              have hm1 : (arCtxMem cx s ⋆ array64 dPtr d ⋆
                  array (t := i32) s.gsy (gsy_f.set (BitVec.setWidth 64 (5 * jV + kV)).toNat
                    (gsy_f[BitVec.toNat (80 : BitVec 64) + BitVec.toNat kV]'h80k')) ⋆
                  array64 s.gcl gcl_j ⋆ array64 s.gch gch_j ⋆ Rpad) m := by framecalc
              have hi1 : (BitVec.setWidth 64 (5 * jV + kV)).toNat = 5 * jV.toNat + kV.toNat :=
                bv64_sw_mul5_add_eq (by omega) hk5f
              have hv1 : gsy_f[BitVec.toNat (80 : BitVec 64) + BitVec.toNat kV]'h80k' =
                  gsy_f.getD (80 + kV.toNat) 0#32 :=
                getElem_eq_getD 0#32 h80k' (by rw [show (80 : BitVec 64).toNat = 80 from rfl])
              rwa [set_eq_of_eq hi1 hv1] at hm1
          · have hk5f : kV.toNat = 5 := by simp only [BitVec.reduceToNat] at hc; omega
            rw [hk5f] at hcpf; have hip1 := bv32_add1_toNat (by omega : iV.toNat + 1 < 2 ^ 32)
            ar_hsteps
            refine hrecp2 (nV.toNat - (iV + 1).toNat) (iV + 1, ⟨⟩) _ (by omega)
              ⟨Or.inl (by omega), rfl, _, _, _,
                phase2_finish_j hp2i hjinv hi_n hcpf (by omega) (by omega), ?_⟩
            rw [set_eq_of_eq (j := jV.toNat) (w := th) bv64_sw_toNat rfl,
              set_eq_of_eq (j := jV.toNat) (w := tl) bv64_sw_toNat rfl] at hm
            framecalc
        · intro Jf hJf; ar_hsteps
          exact hJf 5 (0#32, ⟨⟩) mj' ⟨rfl, gsy_j, copy5Inv_init gsy_j _ _, hmj'⟩)
      (fun Jex2 hJex2 => by
        ar_hsteps_nogrp
        · have hj0 : 0 < jV.toNat := hc; have hjm1 := bv32_sub1_toNat hj0
          have h5jm1 : (5 * (jV - 1)).toNat = 5 * (jV.toNat - 1) := by
            rw [bv32_mul5_toNat (by omega), hjm1]
          ar_hsteps_nogrp; dsimp only [Arg.val]; apply wp_call_of_spec
          refine ar_mcmp_gsy hMcmp (offA := 5 * (jV.toNat - 1)) (offB := 80)
            (base := s.gsy) (gsy := gsy_j)
            (R := arCtxMem cx s ⋆ array64 dPtr d ⋆ array64 s.gcl gcl_j ⋆
              array64 s.gch gch_j ⋆ Rpad)
            ?_ rfl (by omega) (by omega)
            (Or.inl (by omega)) (hjinv.2.2.2.2.2.2.1.2.1 (jV.toNat - 1) (by omega)).2.1
            hjinv.2.2.2.2.1 (by framecalc) fun r _ => ?_
          · dsimp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, bv64_sw_toNat, h5jm1, BitVec.toNat_ofNat,
              show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
          · ar_hsteps_nogrp
            · clear hc
              refine wp_loop_group (fun remm ⟨kV, ⟨⟩⟩ mm =>
                  remm = 5 - kV.toNat ∧ ∃ gsy_m,
                    Copy5Inv gsy_j gsy_m (5 * jV.toNat) (5 * (jV.toNat - 1)) kV.toNat ∧
                    (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_m ⋆
                      array64 s.gcl gcl_j ⋆ array64 s.gch gch_j ⋆ Rpad) mm) ?_ ?_
              · intro Jm remm ⟨kV, ⟨⟩⟩ mm hrecm ⟨_, gsy_m, hcpm, hmm⟩
                have hk_le := hcpm.1; have hgl_m := hcpm.2.1
                ar_hsteps_nogrp
                · have hk5m : kV.toNat < 5 := hc
                  have hkp1 := bv32_add1_toNat (by omega : kV.toNat + 1 < 2 ^ 32)
                  have h5jk : (BitVec.setWidth 64 (5 * jV + kV)).toNat < gsy_m.length :=
                    bv64_sw_mul5_add_lt (by omega) hk5m (by omega)
                  ar_hsteps_nogrp
                  refine hrecm (5 - (kV + 1).toNat) (kV + 1, ⟨⟩) _ (by omega)
                    ⟨rfl, gsy_m.set (5 * jV.toNat + kV.toNat)
                      (gsy_m.getD (5 * (jV.toNat - 1) + kV.toNat) 0#32), ?_, ?_⟩
                  · rw [hkp1]; exact copy5Inv_step hcpm hk5m (by omega) (by omega)
                      (Or.inr (Or.inr (by omega)))
                  · rw [set_eq_of_eq (j := 5 * jV.toNat + kV.toNat)
                        (w := gsy_m.getD (5 * (jV.toNat - 1) + kV.toNat) 0#32)
                        (bv64_sw_mul5_add_eq (by omega) hk5m)
                        (getElem_eq_getD 0#32 (by rw [h5jm1]; omega) (by rw [h5jm1]))] at hm
                    framecalc
                · have hk5m : kV.toNat = 5 := by simp only [BitVec.reduceToNat] at hc; omega
                  rw [hk5m] at hcpm; ar_hsteps
                  refine hrecj (jV - 1).toNat (kV, jV - 1, ⟨⟩) m (by omega)
                    ⟨rfl, gsy_m, gcl_j.set jV.toNat (gcl_j.getD (jV.toNat - 1) 0#64),
                      gch_j.set jV.toNat (gch_j.getD (jV.toNat - 1) 0#64), ?_, ?_⟩
                  · rw [hjm1]; exact phase2_step_j hj0 hjinv hi_n hcpm (by omega) (by omega)
                  · rw [set_eq_of_eq (j := jV.toNat) (w := gch_j.getD (jV.toNat - 1) 0#64)
                        bv64_sw_toNat
                        (getElem_eq_getD 0#64 (by rw [bv64_sw_toNat, hjm1]; omega)
                          (by rw [bv64_sw_toNat, hjm1])),
                      set_eq_of_eq (j := jV.toNat) (w := gcl_j.getD (jV.toNat - 1) 0#64)
                        bv64_sw_toNat
                        (getElem_eq_getD 0#64 (by rw [bv64_sw_toNat, hjm1]; omega)
                          (by rw [bv64_sw_toNat, hjm1]))] at hm
                    framecalc
              · intro Jm hJm; ar_hsteps
                exact hJm 5 (0#32, ⟨⟩) mj ⟨rfl, gsy_j, copy5Inv_init gsy_j _ _, hmj⟩
            · exact hJex2 mj hmj
        · exact hJex2 mj hmj)
  · intro Jj hJj; ar_hsteps
    exact hJj iV.toNat (kV, iV, ⟨⟩) mc ⟨rfl, gsy_c, gcl2, gch2,
      htl ▸ hth ▸ phase2_start_j hi_n hp2i (hk5 ▸ hcp), hmc⟩

private theorem ar_dcanon_p2 (Γ : LeanQbe.T.Env)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec)
    {cx dPtr : Val i64} {nV : Val i32} {s : ArCtxState} {d gcl0 gch0 gcl1 gch1 : List (BitVec 64)}
    {gsy0 gsy1 : List (BitVec 32)} {R Rpad : Mem 64 → Prop}
    {Q : Post [i32]} {X : XPost} {m1 : Mem 64} (hRpad : Rpad = DcanonRpad s gsy0 R)
    (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hgsy_len : 85 ≤ gsy0.length) (hgcl_len : 16 ≤ gcl0.length) (hgch_len : 16 ≤ gch0.length)
    (hpinv : Phase1MaskInv s d gsy0 gsy1 gcl0 gcl1 gch0 gch1 nV.toNat 16)
    (hm1 : (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy1 ⋆
      array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad) m1)
    (hQ : DcanonPost cx dPtr s d gsy0 gcl0 gch0 R Q) :
    wp Γ Q X (dcanonP23 cx s.gsy nV) m1 := by
  have hgsy1 := hpinv.2.1; have hgcl1 := hpinv.2.2.1; have hgch1 := hpinv.2.2.2.1; unfold dcanonP23
  refine wp_loop_group (fun rem2 ⟨iV, ⟨⟩⟩ m2 =>
      (iV.toNat ≤ nV.toNat ∨ nV.toNat = 0 ∧ iV.toNat = 1) ∧ rem2 = nV.toNat - iV.toNat ∧
      ∃ gsy2 gcl2 gch2, Phase2IInv s gsy0 gsy1 gsy2 gcl1 gcl2 gch1 gch2 nV.toNat ∧
        (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy2 ⋆
          array64 s.gcl gcl2 ⋆ array64 s.gch gch2 ⋆ Rpad) m2) ?_ ?_
  · intro Jp2 rem2 ⟨iV, ⟨⟩⟩ m2 hrecp2 ⟨hi_b, _, gsy2, gcl2, gch2, hp2i, hm2⟩
    have hgsy2 := hp2i.1; have hgcl2 := hp2i.2.1; have hgch2 := hp2i.2.2.1
    have hn16 := hp2i.2.2.2.1.1
    ar_hsteps_nogrp
    · have hi_n : iV.toNat < nV.toNat := hc
      have h5i := bv32_mul5_toNat (by omega : 5 * iV.toNat < 2 ^ 32)
      have hi_gcl : iV.toNat < gcl2.length := by omega
      have hi_gch : iV.toNat < gch2.length := by omega
      have hi_gcl' : (BitVec.setWidth 64 iV).toNat < gcl2.length := by rw [bv64_sw_toNat]; omega
      have hi_gch' : (BitVec.setWidth 64 iV).toNat < gch2.length := by rw [bv64_sw_toNat]; omega
      ar_hsteps_nogrp
      let tl := gcl2[(BitVec.setWidth 64 iV).toNat]'hi_gcl'
      let th := gch2[(BitVec.setWidth 64 iV).toNat]'hi_gch'
      have htl_eq : tl = gcl2.getD iV.toNat 0#64 := getElem_eq_getD 0#64 hi_gcl' bv64_sw_toNat
      have hth_eq : th = gch2.getD iV.toNat 0#64 := getElem_eq_getD 0#64 hi_gch' bv64_sw_toNat
      refine wp_loop_group (fun remc ⟨kV, ⟨⟩⟩ mc => remc = 5 - kV.toNat ∧ ∃ gsy_c,
          Copy5Inv gsy2 gsy_c 80 (5 * iV.toNat) kV.toNat ∧
          (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_c ⋆
            array64 s.gcl gcl2 ⋆ array64 s.gch gch2 ⋆ Rpad) mc) ?_ ?_
      · intro Jc remc ⟨kV, ⟨⟩⟩ mc hrecc ⟨_, gsy_c, hcp, hmc⟩
        have hk_le := hcp.1; have hgl_c := hcp.2.1
        ar_hsteps_nogrp
        · have hk5 : kV.toNat < 5 := hc
          have hkp1 := bv32_add1_toNat (by omega : kV.toNat + 1 < 2 ^ 32)
          have hsrc : (5 * iV).toNat + kV.toNat < gsy_c.length := by rw [h5i]; omega
          have h80k :
              (BitVec.ofNat 64 80).toNat + (BitVec.setWidth 64 kV).toNat < gsy_c.length := by
            rw [BitVec.toNat_ofNat, bv64_sw_toNat, Nat.mod_eq_of_lt (by decide)]; omega
          ar_hsteps_nogrp
          refine hrecc (5 - (kV + 1).toNat) (kV + 1, ⟨⟩) _ (by omega)
            ⟨rfl, gsy_c.set (80 + kV.toNat) (gsy_c.getD (5 * iV.toNat + kV.toNat) 0#32), ?_, ?_⟩
          · rw [hkp1]
            exact copy5Inv_step hcp hk5 (by omega) (by omega) (Or.inr (Or.inr (by omega)))
          · rw [set_eq_of_eq (j := 80 + kV.toNat) (w := gsy_c.getD (5 * iV.toNat + kV.toNat) 0#32)
                (by rw [BitVec.toNat_ofNat, bv64_sw_toNat, Nat.mod_eq_of_lt (by decide)])
                (getElem_eq_getD 0#32 (by rw [h5i]; omega) (by rw [h5i]))] at hm
            framecalc
        · have hk5 : kV.toNat = 5 := by simp only [BitVec.reduceToNat] at hc; omega
          ar_hsteps_nogrp
          change wp Γ Q X (dcanonP2J cx s.gsy s.gcl s.gch nV iV kV tl th Jp2) mc
          exact ar_dcanon_p2_j Γ hMcmp hgsy_len hgcl_len hgch_len hgsy1 hgcl1 hgch1
            hp2i hi_n htl_eq hth_eq hcp hk5 hmc (fun r x m' h => hrecp2 r x m' (by omega))
      · intro Jc hJc; ar_hsteps; exact hJc 5 (0#32, ⟨⟩) m2 ⟨rfl, gsy2, copy5Inv_init gsy2 _ _, hm2⟩
    · have heval2 : ∀ σ : Nat → Bool, polyEval s.modW σ gsy2 gsyMOff gcl2 gch2 nV.toNat =
          denseEvalNOut s.modW σ s.g_vs d := fun σ => by
        rw [polyEval_eq_of_perm s.modW σ gsy2 gsy1 gcl2 gch2 gcl1 gch1 nV.toNat hn16
          hp2i.2.2.2.2, hpinv.2.2.2.2.2 σ]; rfl
      change wp Γ Q X (dcanonP3 cx s.gsy nV) m2
      exact ar_dcanon_p3 Γ hCadd hMcmp hRpad hmasks hgsy_len hgcl_len hgch_len hgsy2
        (hgcl2.trans hgcl1) (hgch2.trans hgch1) hp2i.2.2.2.1 heval2 hm2 hQ
  · intro Jp2 hJp2; ar_hsteps
    refine hJp2 (nV.toNat - 1) (1#32, ⟨⟩) m1 ⟨?_, rfl, gsy1, gcl1, gch1,
      ⟨hgsy1, rfl, rfl, hpinv.2.2.2.2.1, List.Perm.refl _⟩, hm1⟩
    by_cases hn0 : nV.toNat = 0
    · exact Or.inr ⟨hn0, by decide⟩
    · exact Or.inl (by simp; omega)

/-- WP soundness proof for `ar_dcanon` against `arDcanonSpec`. -/
public theorem ar_dcanon_wp (Γ : LeanQbe.T.Env)
    (hCfrom : Γ.Has "ar_cfrom_small" arCfromSmallSpec)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hMcmp : Γ.Has "ar_mcmp" arMcmpSliceSpec) :
    ∀ xs m Q X, arDcanonSpec xs m Q X → Func.wp Γ ar_dcanon_body xs m Q X := by
  rintro ⟨cx, dPtr, ⟨⟩⟩ m Q X
    ⟨s, d, gcl0, gch0, gsy0, R, hmasks, hd_len, hgsy_len, hgcl_len, hgch_len, hm, hQ⟩
  rw [arrayPad, SlabSeg.ofArrayAlign8, SlabSeg.ofArray] at hm
  dsimp only [Ty.bytes, Ty.size, Nat.reduceDiv, Nat.reduceAdd] at hm
  let Rpad : Mem 64 → Prop :=
    region (s.gsy + BitVec.ofNat 64 (4 * gsy0.length))
      (align8 (4 * gsy0.length) - 4 * gsy0.length) ⋆ R
  have hm0 : (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy0 ⋆
      array64 s.gcl gcl0 ⋆ array64 s.gch gch0 ⋆ Rpad) m := by
    dsimp only [Rpad]; framecalc
  have hm0' : (arCtxMem cx s ⋆ (array64 dPtr d ⋆ array (t := i32) s.gsy gsy0 ⋆
      array64 s.gcl gcl0 ⋆ array64 s.gch gch0 ⋆ Rpad)) m := by framecalc using hm0
  have hvs_len : s.g_vs.length = 4 := (arCtxLengths_of_mem hm0').g_vs
  ar_hsteps_nogrp
  refine wp_loop_group (fun rem ⟨nV, maskV, ⟨⟩⟩ m1 =>
      maskV.toNat ≤ 16 ∧ rem = 16 - maskV.toNat ∧
      ∃ gsy1 gcl1 gch1, Phase1MaskInv s d gsy0 gsy1 gcl0 gcl1 gch0 gch1 nV.toNat maskV.toNat ∧
        (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy1 ⋆
          array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad) m1) ?_ ?_
  · intro J1 rem ⟨nV, maskV, ⟨⟩⟩ m1 hrec1 ⟨hmask_le, _, gsy1, gcl1, gch1, hpinv, hm1⟩
    have hn_le := hpinv.1; have hgsy1 := hpinv.2.1
    have hgcl1 := hpinv.2.2.1; have hgch1 := hpinv.2.2.2.1
    ar_hsteps_nogrp
    · have hmask16 : maskV.toNat < 16 := hc; clear hc
      refine wp_join_group (fun ⟨n2V, ⟨⟩⟩ m2 => ∃ gsy2 gcl2 gch2,
          Phase1MaskInv s d gsy0 gsy2 gcl0 gcl2 gch0 gch2 n2V.toNat (maskV.toNat + 1) ∧
          (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy2 ⋆
            array64 s.gcl gcl2 ⋆ array64 s.gch gch2 ⋆ Rpad) m2)
        (fun _ ⟨n2V, ⟨⟩⟩ m2 ⟨gsy2, gcl2, gch2, hpinv2, hm2⟩ => by
          ar_hsteps; have hmp1 := bv32_add1_toNat (by omega : maskV.toNat + 1 < 2 ^ 32)
          exact hrec1 (16 - (maskV + 1).toNat) (n2V, maskV + 1, ⟨⟩) m2 (by omega)
            ⟨by omega, rfl, gsy2, gcl2, gch2, by simpa [hmp1] using hpinv2, hm2⟩)
        (fun J2 hJ2 => by
          have hd_idx : maskV.toNat < d.length := by omega
          ar_hsteps_nogrp
          · clear hc; dsimp only [Arg.val]; apply wp_call_of_spec; apply hCfrom
            refine ⟨s, array64 dPtr d ⋆ array (t := i32) s.gsy gsy1 ⋆
                array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad,
              hmasks, by dsimp only [Arg.val]; framecalc, fun l h hlh => ?_⟩
            dsimp only [Arg.val] at hlh; simp only [bv64_sw_toNat] at hlh
            refine wp_join_group (fun ⟨n2V, ⟨⟩⟩ m2 => ∃ gsy2 gcl2 gch2,
                Phase1MaskInv s d gsy0 gsy2 gcl0 gcl2 gch0 gch2 n2V.toNat (maskV.toNat + 1) ∧
                (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy2 ⋆
                  array64 s.gcl gcl2 ⋆ array64 s.gch gch2 ⋆ Rpad) m2)
              (fun _ ⟨n2V, ⟨⟩⟩ m2 h => hJ2 (n2V, ⟨⟩) m2 h)
              (fun J2a hJ2a => by
                refine wp_join0 (fun m' => m' = m1 ∧ (l ≠ 0#64 ∨ h ≠ 0#64)) (fun _ m' ⟨hm', _⟩ => by
                    subst hm'; ar_hsteps_nogrp
                    refine wp_loop_group (fun rem ⟨lenV, jV, ⟨⟩⟩ mj =>
                        rem = 4 - jV.toNat ∧ ∃ gsy_j,
                          Phase1JInv s gsy0 gsy1 gsy_j nV.toNat maskV.toNat jV.toNat lenV.toNat ∧
                          (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_j ⋆
                            array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad) mj) ?_ ?_
                    · intro Jj rem ⟨lenV, jV, ⟨⟩⟩ mj hrecj ⟨_, gsy_j, hjinv, hmj⟩
                      have hlen_le := hjinv.2.1; have hgsy_j := hjinv.2.2.1
                      ar_hsteps_nogrp
                      · have hj4 : jV.toNat < 4 := hc; clear hc
                        refine wp_join_group (fun ⟨lenN, ⟨⟩⟩ mj' => ∃ gsy_n,
                            Phase1JInv s gsy0 gsy1 gsy_n nV.toNat maskV.toNat
                              (jV.toNat + 1) lenN.toNat ∧
                            (arCtxMem cx s ⋆ array64 dPtr d ⋆ array (t := i32) s.gsy gsy_n ⋆
                              array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad) mj')
                          (fun _ ⟨lenN, ⟨⟩⟩ mj' ⟨gsy_n, hninv, hmj'⟩ => by
                            ar_hsteps
                            have hjp1 := bv32_add1_toNat (by omega : jV.toNat + 1 < 2 ^ 32)
                            exact hrecj (4 - (jV + 1).toNat) (lenN, jV + 1, ⟨⟩) mj' (by omega)
                              ⟨rfl, gsy_n, by simpa [hjp1] using hninv, hmj'⟩)
                          (fun Jjn hJjn => by
                            ar_hsteps_nogrp
                            · have hbit : maskV.toNat.testBit jV.toNat = true := by
                                rw [← bv32_shr_and1_ne0 maskV.toNat jV.toNat hmask16 hj4]
                                simpa [BitVec.ofNat_toNat] using hc
                              clear hc
                              have h5n := bv32_mul5_toNat (by omega : 5 * nV.toNat < 2 ^ 32)
                              ar_hsteps_nogrp
                              refine wp_loop_group (fun remq ⟨qV, ⟨⟩⟩ mq =>
                                  mq = mj ∧ qV.toNat ≤ lenV.toNat ∧ remq = qV.toNat ∧
                                  (∀ r, qV.toNat + 1 ≤ r → r ≤ lenV.toNat →
                                    (s.g_vs.getD jV.toNat 0#32).toNat <
                                      (gsy_j.getD (5 * nV.toNat + r) 0#32).toNat)) ?_ ?_
                              · intro Jq remq ⟨qV, ⟨⟩⟩ mq hrecq ⟨hmq, hq_le, _, hq_gt⟩; subst mq
                                refine wp_join0 (fun mq' => mq' = mj ∧
                                    (qV.toNat = 0 ∨
                                      (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat ≤
                                        (s.g_vs.getD jV.toNat 0#32).toNat))
                                  (fun _ mq' ⟨hmq', hq_le_x⟩ => by
                                    subst mq'
                                    refine wp_join_group (fun ⟨lenN, ⟨⟩⟩ mj' => ∃ gsy_n,
                                        Phase1JInv s gsy0 gsy1 gsy_n nV.toNat maskV.toNat
                                          (jV.toNat + 1) lenN.toNat ∧
                                        (arCtxMem cx s ⋆ array64 dPtr d ⋆
                                          array (t := i32) s.gsy gsy_n ⋆
                                          array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad) mj')
                                      (fun _ ⟨lenN, ⟨⟩⟩ mj' h => hJjn (lenN, ⟨⟩) mj' h)
                                      (fun Jdup hJdup => by
                                        refine wp_join0 (fun mq' => mq' = mj ∧
                                            (qV.toNat = 0 ∨
                                              (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat <
                                                (s.g_vs.getD jV.toNat 0#32).toNat))
                                          (fun _ mq' ⟨hmq', hq_lt_x⟩ => by
                                            subst mq'; ar_hsteps_nogrp
                                            refine wp_loop_group (fun remk ⟨kV, ⟨⟩⟩ mk =>
                                                remk = kV.toNat - qV.toNat ∧ ∃ gsy_k,
                                                  Phase1KInv s gsy0 gsy1 gsy_j gsy_k
                                                    nV.toNat qV.toNat
                                                    lenV.toNat kV.toNat ∧
                                                  (arCtxMem cx s ⋆ array64 dPtr d ⋆
                                                    array (t := i32) s.gsy gsy_k ⋆
                                                    array64 s.gcl gcl1 ⋆ array64 s.gch gch1 ⋆ Rpad)
                                                    mk) ?_ ?_
                                            · intro Jk remk ⟨kV, ⟨⟩⟩ mk hreck ⟨_, gsy_k, hkinv, hmk⟩
                                              have hqk := hkinv.1; have hkl := hkinv.2.1
                                              have hgsy_k := hkinv.2.2.1
                                              ar_hsteps_nogrp
                                              · have hkgt : qV.toNat < kV.toNat := hc
                                                have hkp1 :=
                                                  bv32_add1_toNat (by omega : kV.toNat + 1 < 2 ^ 32)
                                                have hkm1 :=
                                                  bv32_sub1_toNat (by omega : 1 ≤ kV.toNat)
                                                have h5nr :=
                                                  bv32_mul5_r_toNat
                                                    (by omega : 5 * nV.toNat < 2 ^ 32)
                                                have hk_src :
                                                    (5 * nV).toNat + kV.toNat < gsy_k.length := by
                                                  rw [h5n]; omega
                                                have hk_dst : (5 * nV).toNat + (kV + 1).toNat <
                                                    gsy_k.length := by rw [h5n, hkp1]; omega
                                                ar_hsteps_nogrp
                                                refine hreck ((kV - 1).toNat - qV.toNat)
                                                  (kV - 1, ⟨⟩) _ (by omega)
                                                  ⟨rfl, gsy_k.set (5 * nV.toNat + kV.toNat + 1)
                                                    (gsy_k.getD (5 * nV.toNat + kV.toNat)
                                                      0#32), ?_, ?_⟩
                                                · rw [hkm1]; exact phase1KInv_step hkinv hkgt
                                                    (by omega) (by omega)
                                                · rw [set_eq_of_eq
                                                      (j := 5 * nV.toNat + kV.toNat + 1)
                                                      (w := gsy_k.getD
                                                        (5 * nV.toNat + kV.toNat) 0#32)
                                                      (by rw [hkp1, h5n]; omega)
                                                      (getElem_eq_getD 0#32 (by rw [h5n]; omega)
                                                        (by rw [h5n]))] at hm
                                                  framecalc
                                              · have hkeq : kV.toNat = qV.toNat := by omega
                                                rw [hkeq] at hkinv
                                                have hqp1 :=
                                                  bv32_add1_toNat (by omega : qV.toNat + 1 < 2 ^ 32)
                                                have hlp1 :=
                                                  bv32_add1_toNat
                                                    (by omega : lenV.toNat + 1 < 2 ^ 32)
                                                have hdst : (5 * nV).toNat + (qV + 1).toNat <
                                                    gsy_k.length := by rw [h5n, hqp1]; omega
                                                ar_hsteps
                                                refine hJdup (lenV + 1, ⟨⟩) _
                                                  ⟨gsy_k.set (5 * nV.toNat + qV.toNat + 1)
                                                    (s.g_vs.getD jV.toNat 0#32), ?_, ?_⟩
                                                · rw [hlp1]
                                                  exact phase1KInv_done hjinv hkinv hj4 hbit
                                                    (by omega) hq_lt_x hq_gt
                                                · rw [set_eq_of_eq
                                                      (j := 5 * nV.toNat + qV.toNat + 1)
                                                      (w := s.g_vs.getD jV.toNat 0#32)
                                                      (by rw [hqp1, h5n]; omega)
                                                      (getElem_eq_getD 0#32 (by omega) rfl)] at hm
                                                  framecalc
                                            · intro Jk hJk; ar_hsteps
                                              exact hJk (lenV.toNat - qV.toNat) (lenV, ⟨⟩) mj
                                                ⟨rfl, gsy_j, ⟨hq_le, Nat.le_refl _, hgsy_j,
                                                  hjinv.2.2.2.1, fun _ _ _ => rfl,
                                                  fun r hr1 hr2 => by omega⟩, hmj⟩)
                                          (fun Jndup hJndup => by
                                            by_cases hq0 : 0 < qV.toNat
                                            · have h5nr :=
                                                bv32_mul5_r_toNat (by omega : 5 * nV.toNat < 2 ^ 32)
                                              ar_hsteps_nogrp
                                              · have hmemq :
                                                  gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32 =
                                                    s.g_vs.getD jV.toNat 0#32 := by
                                                  rw [d_getD_eq_getElem gsy_j 0#32 (by omega),
                                                    d_getD_eq_getElem s.g_vs 0#32 (by omega)]
                                                  simpa [h5nr, Nat.add_comm] using hc
                                                exact hJdup (lenV, ⟨⟩) mj
                                                  ⟨gsy_j, phase1JInv_dup hjinv hj4 hbit hq0 hq_le
                                                    hmemq, hmj⟩
                                              · refine hJndup mj ⟨rfl, Or.inr ?_⟩
                                                have hne :
                                                    gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32 ≠
                                                    s.g_vs.getD jV.toNat 0#32 := by
                                                  intro he
                                                  rw [d_getD_eq_getElem gsy_j 0#32 (by omega),
                                                    d_getD_eq_getElem s.g_vs 0#32 (by omega)] at he
                                                  exact hc (by simpa [h5nr, Nat.add_comm] using he)
                                                rcases hq_le_x with h0 | hle
                                                · omega
                                                · exact Nat.lt_of_le_of_ne hle
                                                    (fun h => hne (BitVec.eq_of_toNat_eq h))
                                            · ar_hsteps_nogrp <;>
                                                exact hJndup mj ⟨rfl, Or.inl (by omega)⟩)))
                                  (fun Jwhile hJwhile => by
                                    by_cases hq0 : 0 < qV.toNat
                                    · have h5nr :=
                                        bv32_mul5_r_toNat (by omega : 5 * nV.toNat < 2 ^ 32)
                                      ar_hsteps_nogrp
                                      · have hqm1 := bv32_sub1_toNat hq0
                                        have hgt : (s.g_vs.getD jV.toNat 0#32).toNat <
                                            (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat := by
                                          rw [d_getD_eq_getElem gsy_j 0#32 (by omega),
                                            d_getD_eq_getElem s.g_vs 0#32 (by omega)]
                                          simpa [BitVec.lt_def, h5nr, Nat.add_comm] using hc
                                        exact hrecq (qV - 1).toNat (qV - 1, ⟨⟩) mj (by omega)
                                          ⟨rfl, by omega, rfl, fun r hr1 hr2 => by
                                            rw [hqm1] at hr1
                                            by_cases hrq : r = qV.toNat
                                            · subst hrq; exact hgt
                                            · exact hq_gt r (by omega) hr2⟩
                                      · have hnotlt :
                                            (gsy_j.getD (5 * nV.toNat + qV.toNat) 0#32).toNat ≤
                                              (s.g_vs.getD jV.toNat 0#32).toNat := by
                                          rw [d_getD_eq_getElem gsy_j 0#32 (by omega),
                                            d_getD_eq_getElem s.g_vs 0#32 (by omega)]
                                          have hnot : ¬ (s.g_vs[jV.toNat]'(by omega)).toNat <
                                              (gsy_j[5 * nV.toNat + qV.toNat]'(by omega)).toNat :=
                                            by simpa [BitVec.lt_def, h5nr, Nat.add_comm] using hc
                                          omega
                                        exact hJwhile mj ⟨rfl, Or.inr hnotlt⟩
                                    · ar_hsteps_nogrp <;> exact hJwhile mj ⟨rfl, Or.inl (by omega)⟩)
                              · intro Jq hJq; ar_hsteps
                                exact hJq lenV.toNat (lenV, ⟨⟩) mj
                                  ⟨rfl, Nat.le_refl _, rfl, fun r hr1 hr2 => by omega⟩
                            · have hnbit : maskV.toNat.testBit jV.toNat = false := by
                                cases hb0 : maskV.toNat.testBit jV.toNat
                                · rfl
                                · exfalso
                                  have hne :=
                                    (bv32_shr_and1_ne0 maskV.toNat jV.toNat hmask16 hj4).mpr hb0
                                  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat] at hne
                                  simp only [Nat.mod_eq_of_lt (by omega : jV.toNat < 32)] at hc
                                  exact hne hc
                              ar_hsteps
                              exact hJjn (lenV, ⟨⟩) mj
                                ⟨gsy_j, phase1JInv_skip hjinv hj4 hnbit, hmj⟩)
                      · have hjeq : jV.toNat = 4 := by
                          have := hjinv.1; simp only [BitVec.reduceToNat] at hc; omega
                        rw [hjeq] at hjinv hlen_le
                        have h5n0 : (5 * nV).toNat + (BitVec.ofNat 64 0 * 4).toNat / 4 <
                            gsy_j.length := by
                          rw [bv32_mul5_toNat (by omega),
                            show (BitVec.ofNat 64 0 * 4).toNat = 0 from rfl,
                            Nat.zero_div, Nat.add_zero]; omega
                        have h5n0_mod : (BitVec.ofNat 64 0 * 4).toNat % 4 = 0 := rfl
                        have hgcl_lt : nV.toNat < gcl1.length := by omega
                        have hgch_lt : nV.toNat < gch1.length := by omega
                        ar_hsteps_nogrp
                        have hnp1 := bv32_add1_toNat (by omega : nV.toNat + 1 < 2 ^ 32)
                        refine hJ2a (nV + 1, ⟨⟩) _
                          ⟨gsy_j.set (5 * nV.toNat) lenV, gcl1.set nV.toNat l, gch1.set nV.toNat h,
                            ?_, ?_⟩
                        · rw [hnp1]
                          refine phase1MaskInv_step_nonzero hpinv hmask16 hjinv (by omega)
                            (by omega) (by omega) ?_
                          rw [d_getD_eq_getElem d 0#64 hd_idx]; exact hlh
                        · have h5n' : (5 * nV).toNat + (BitVec.ofNat 64 0 * 4).toNat / 4 =
                              5 * nV.toNat := by
                            rw [bv32_mul5_toNat (by omega),
                              show (BitVec.ofNat 64 0 * 4).toNat = 0 from rfl,
                              Nat.zero_div, Nat.add_zero]
                          rw [bv64_sw_toNat, h5n'] at hm
                          framecalc
                    · intro Jj hJj; ar_hsteps
                      exact hJj 4 (0#32, 0#32, ⟨⟩) m' ⟨rfl, gsy1, ⟨by decide, by decide, hgsy1,
                        fun _ _ => rfl, fun z => by
                          simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_lt_zero,
                            false_and, exists_false], List.Pairwise.nil⟩, hm1⟩)
                  (fun Js1 hJs1 => by
                    ar_hsteps
                    · exact hJs1 m1 ⟨rfl, Or.inl hc⟩
                    · exact hJs1 m1 ⟨rfl, Or.inr hc⟩
                    · rw [‹l = 0#64›, ‹h = 0#64›, coeff128_zero] at hlh
                      refine hJ2a (nV, ⟨⟩) m1
                        ⟨gsy1, gcl1, gch1, phase1MaskInv_step_zero hpinv ?_, hm1⟩
                      rw [d_getD_eq_getElem d 0#64 hd_idx, ← hlh]))
          · have hdz : d.getD maskV.toNat 0#64 = 0#64 := by
              rw [d_getD_eq_getElem d 0#64 hd_idx]; exact hc
            ar_hsteps
            refine hJ2 (nV, ⟨⟩) m1 ⟨gsy1, gcl1, gch1, phase1MaskInv_step_zero hpinv ?_, hm1⟩
            rw [hdz]; rfl)
    · have hmeq : maskV.toNat = 16 := by simp only [BitVec.reduceToNat] at hc; omega
      rw [hmeq] at hpinv; ar_hsteps_nogrp; change wp Γ Q X (dcanonP23 cx s.gsy nV) m1
      exact ar_dcanon_p2 Γ hCadd hMcmp rfl hmasks hgsy_len hgcl_len hgch_len hpinv hm1 hQ
  · intro J1 hJ1; ar_hsteps
    refine hJ1 16 (0#32, 0#32, ⟨⟩) m ⟨by decide, rfl, gsy0, gcl0, gch0,
      ⟨by decide, rfl, rfl, rfl,
        ⟨by decide, fun _ hk => absurd hk (Nat.not_lt_zero _),
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
        fun σ => by simp [polyEval_zero]⟩, hm0⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
