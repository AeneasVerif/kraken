/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_eq
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_eq` (`Proofs.OpsCore.bv_blast_eq`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

open scoped LeanQbe.T.C0Grind

private theorem decide_forall_lt_succ {j : Nat} {P : Nat → Prop}
    [∀ i, Decidable (P i)] :
    decide (∀ i < j + 1, P i) = (decide (∀ i < j, P i) && decide (P j)) := by
  by_cases h1 : ∀ i < j, P i
  · by_cases h2 : P j
    · have h3 : ∀ i < j + 1, P i := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact h1 i hlt
        · exact h2
      rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]; rfl
    · have h3 : ¬ ∀ i < j + 1, P i := fun hall => h2 (hall j (Nat.lt_succ_self j))
      rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false h3]; rfl
  · have h3 : ¬ ∀ i < j + 1, P i := fun hall =>
      h1 fun i hi => hall i (Nat.lt_trans hi (Nat.lt_succ_self j))
    rw [decide_eq_false h1, decide_eq_false h3]; rfl

private structure EqSt where
  acc : BitVec 32
  j : BitVec 32
  hdr : BVHdrState
  g : Ref.Aig
  aigW : List (BitVec 64)
  htS : List (BitVec 32)

private def EqInv (a_off b_off w : BitVec 32) (hdr0 : BVHdrState) (g0 : Ref.Aig)
    (lits0 : List (BitVec 32)) (st : EqSt) : Prop :=
  st.j.toNat ≤ w.toNat ∧
  hdr0.AigFrame st.hdr ∧
  st.hdr.oom = 0#32 ∧
  g0 ≤ st.g ∧
  st.g.nodes.size ≤ g0.nodes.size + 4 * st.j.toNat ∧
  AigInv st.hdr st.g st.aigW st.htS ∧
  (st.acc >>> 1).toNat < st.hdr.aig_len.toNat ∧
  ∀ ρ : Nat → Bool,
    st.g.evalLit ρ (UInt32.ofBitVec st.acc) =
      decide (∀ i < st.j.toNat,
        g0.evalLit ρ (UInt32.ofBitVec (lits0.getD (a_off.toNat + i) 0#32)) =
          g0.evalLit ρ (UInt32.ofBitVec (lits0.getD (b_off.toNat + i) 0#32)))

private theorem eq_oom_exit {h : BitVec 64} {a_off b_off w : BitVec 32}
    {hdr hdr1 hdr2 : BVHdrState} {g g1 g2 : Ref.Aig}
    {aig2 : List (BitVec 64)} {ht2 lits0 : List (BitVec 32)}
    {m2 : Mem 64} {R : Mem 64 → Prop} {Q : (BitVec 32 × PUnit) → Mem 64 → Prop}
    {j k : Nat}
    (hjlt : j < w.toNat) (hk4 : k ≤ 4)
    (hfr0 : hdr.AigFrame hdr2)
    (hgg01 : g ≤ g1) (hfr01 : hdr.AigFrame hdr1) (ho1 : hdr1.oom = 0#32)
    (hsz1 : g1.nodes.size ≤ g.nodes.size + 4 * j)
    (hgg12 : g1 ≤ g2) (hsz2 : g2.nodes.size ≤ g1.nodes.size + k)
    (hinv2 : AigInv hdr2 g2 aig2 ht2)
    (hne : hdr2.oom ≠ 0#32)
    (hok : hdr1.oom = 0#32 → g1.A + 1 + g1.nodes.size + k ≤ hdr1.aig_cap.toNat →
      g1.nodes.size + k ≤ bvMaxGates → hdr2.oom = 0#32)
    (hm2 : (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aig2 ⋆
      array (t := i32) hdr2.ht_ptr ht2 ⋆ array (t := i32) hdr2.lits_ptr lits0 ⋆ R) m2)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig)
      (aig' : List (BitVec 64)) (ht' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 4 * w.toNat →
      AigInv hdr' g' aig' ht' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true →
        sliceBoundsOk hdr b_off w = true →
        g.A + 1 + g.nodes.size + 4 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 4 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧
        sliceBoundsOk hdr b_off w = true ∧ (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ : Nat → Bool, g'.evalLit ρ (UInt32.ofBitVec ret) =
          decide (∀ j < w.toNat,
            g.evalLit ρ (UInt32.ofBitVec (lits0.getD (a_off.toNat + j) 0#32)) =
              g.evalLit ρ (UInt32.ofBitVec (lits0.getD (b_off.toNat + j) 0#32)))) →
      (hdr'.oom ≠ 0#32 → ret = 0#32) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lits0 ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (0#32, ⟨⟩) m2 := by
  have hmul : 4 * (j + 1) ≤ 4 * w.toNat := Nat.mul_le_mul_left 4 (by c0_grind)
  rw [Nat.mul_succ] at hmul
  refine hQ 0#32 hdr2 g2 aig2 ht2 m2 hfr0 (Ref.Aig.extends_trans hgg01 hgg12) (by c0_grind) hinv2
    (fun _ => hne) ?_ (fun h0' => absurd h0' hne) (fun _ => rfl) hm2
  intro _ _ _ haig_cap hmaxg
  apply hok ho1
  · rw [← hgg01.1, hfr01.aig_cap]; c0_grind
  · c0_grind

private theorem eqInv_step {a_off b_off w : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Ref.Aig} {aig0 : List (BitVec 64)} {ht0 : List (BitVec 32)}
    {lits0 : List (BitVec 32)} {st : EqSt} {hdr1 hdr2 : BVHdrState} {g1 g2 : Ref.Aig}
    {aig1 aig2 : List (BitVec 64)} {ht1 ht2 : List (BitVec 32)} {eqb acc2 : BitVec 32}
    (hwfA : SliceAigWf hdr0.aig_len.toNat lits0 a_off.toNat w.toNat)
    (hwfB : SliceAigWf hdr0.aig_len.toNat lits0 b_off.toNat w.toNat)
    (hinv0 : AigInv hdr0 g0 aig0 ht0)
    (hinv : EqInv a_off b_off w hdr0 g0 lits0 st)
    (hlt : st.j.toNat < w.toNat)
    (_hinv1 : AigInv hdr1 g1 aig1 ht1) (hgg1 : st.g ≤ g1)
    (_heqb_lt : (eqb >>> 1).toNat < hdr1.aig_len.toNat)
    (heqb_ev : ∀ ρ : Nat → Bool, g1.evalLit ρ (UInt32.ofBitVec eqb) =
      (st.g.evalLit ρ (UInt32.ofBitVec (lits0.getD (a_off.toNat + st.j.toNat) 0#32)) ==
        st.g.evalLit ρ (UInt32.ofBitVec (lits0.getD (b_off.toNat + st.j.toNat) 0#32))))
    (hfr2 : hdr0.AigFrame hdr2) (ho2 : hdr2.oom = 0#32)
    (hgg12 : g1 ≤ g2) (hsz2 : g2.nodes.size ≤ st.g.nodes.size + 4)
    (hinv2 : AigInv hdr2 g2 aig2 ht2)
    (hacc_lt : (acc2 >>> 1).toNat < hdr2.aig_len.toNat)
    (hacc_ev : ∀ ρ : Nat → Bool, g2.evalLit ρ (UInt32.ofBitVec acc2) =
      (g1.evalLit ρ (UInt32.ofBitVec st.acc) && g1.evalLit ρ (UInt32.ofBitVec eqb))) :
    (st.j + 1#32).toNat = st.j.toNat + 1 ∧
      EqInv a_off b_off w hdr0 g0 lits0
        { acc := acc2, j := st.j + 1#32, hdr := hdr2, g := g2, aigW := aig2, htS := ht2 } := by
  have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
    have := w.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hgg_s2 := Ref.Aig.extends_trans hgg1 hgg12
  refine ⟨hj1, by dsimp only; c0_grind, hfr2, ho2,
    Ref.Aig.extends_trans hinv.2.2.2.1 hgg_s2,
    by dsimp only; have := hinv.2.2.2.2.1; rw [hj1, Nat.mul_succ]; c0_grind,
    hinv2, hacc_lt, ?_⟩
  intro ρ
  dsimp only
  rw [hj1, hacc_ev ρ, evalLit_extend_of_lt hinv.2.2.2.2.2.1 hgg1 hinv.2.2.2.2.2.2.1 ρ,
    hinv.2.2.2.2.2.2.2 ρ, heqb_ev ρ,
    sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.1 hwfA ρ hlt,
    sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.1 hwfB ρ hlt,
    Bool.beq_eq_decide_eq, ← decide_forall_lt_succ]

/-- WP soundness proof for `bv_blast_eq` against `bvBlastEqSpec`. -/
public theorem bv_blast_eq_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hAigBeq : Γ.Has "bv_aig_beq" bvAigBeqSpec) :
    ∀ xs m Q X, bvBlastEqSpec xs m Q X →
      Func.wp Γ bv_blast_eq_body xs m Q X := by
  rintro ⟨h, a_off, b_off, w, ⟨⟩⟩ m Q X
    ⟨hdr, g, aigW, htS, lits0, R, hinv0, hlits_len, hwf, hm, hQ⟩
  refine wp_join_group (ts := [])
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧
      sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true))
    (fun _ _ ml ⟨hml, hfail⟩ => by
      subst hml
      sym =>
        fsteps
        ftactic =>
          let hdr' : BVHdrState := { hdr with oom := (1 : BitVec 32) }
          have hfr : hdr.AigFrame hdr' := Modifies.set_oom _ hdr 1#32
          refine hQ 0#32 hdr' g aigW htS _ hfr (aig_le_refl g) (Nat.le_add_right _ _)
            (aigInv_set_oom (1 : BitVec 32) hinv0) (fun _ => by simp [hdr'])
            (fun h0 h1 h2 _ _ => False.elim (hfail ⟨h0, h1, h2⟩))
            (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => rfl) ?_
        fframe)
    (fun J hJ => by
      sym =>
        fsteps
        · tactic => exact ⟨rfl, fun ⟨h0, _⟩ => hc h0⟩
        · ftactic =>
            have h0 : hdr.oom = 0#32 := hc; clear hc
            fcall
          fsteps
          · ftactic =>
              have hsA : sliceBoundsOk hdr a_off w = true := hc; clear hc
              obtain ⟨_, _, hsA_sum⟩ := sliceBoundsOk_sum hsA
              fcall
            fsteps_nogrp
            · ftactic =>
                have hsB : sliceBoundsOk hdr b_off w = true := hc; clear hc
                obtain ⟨_, _, hsB_sum⟩ := sliceBoundsOk_sum hsB
                obtain ⟨hwfA, hwfB⟩ := hwf h0 hsA hsB
                refine wp_while_record
                  (proj := fun st : EqSt => (st.acc, st.j, ⟨⟩))
                  (μ := fun st => w.toNat - st.j.toNat)
                  (Inv := EqInv a_off b_off w hdr g lits0)
                  (MemPred := fun st => bvHdrMem h st.hdr ⋆
                    array64 st.hdr.aig_ptr st.aigW ⋆ array (t := i32) st.hdr.ht_ptr st.htS ⋆
                    array (t := i32) st.hdr.lits_ptr lits0)
                  (R := R)
                  (fun Jw hJw => by
                    sym =>
                      fsteps
                      tactic =>
                        have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                        refine hJw ⟨1#32, 0#32, hdr, g, aigW, htS⟩ m ?_ hm
                        refine ⟨by dsimp only; rw [hz]; c0_grind, Modifies.refl _ hdr, h0,
                          aig_le_refl g, by dsimp only; rw [hz]; c0_grind, hinv0,
                          by dsimp only; exact aigInv_true_lit_bound hinv0, ?_⟩
                        intro ρ; dsimp only; rw [hz, evalLit_one]; simp)
                  (fun Jw st ml hinv hml hrec => by
                    sym =>
                      fsteps
                      · ftactic =>
                          have hlt : st.j.toNat < w.toNat := hc; clear hc
                          have hwa : a_off.toNat + st.j.toNat < 2 ^ 32 := by
                            have := hdr.lits_len.isLt; c0_grind
                          have hia : a_off.toNat + st.j.toNat < lits0.length := by c0_grind
                          have hwb : b_off.toNat + st.j.toNat < 2 ^ 32 := by
                            have := hdr.lits_len.isLt; c0_grind
                          have hib : b_off.toNat + st.j.toNat < lits0.length := by c0_grind
                          have _ := hinv.2.1.lits_ptr
                        fsteps
                        ftactic =>
                          rw [ops_list_getElem_eq_getD lits0 0#32 hia rfl,
                            ops_list_getElem_eq_getD lits0 0#32 hib rfl]
                          have hlen0 := aigInv_aigLen_mono hinv0 hinv.2.2.2.2.2.1 hinv.2.2.2.1
                          have ha_lt :
                              (lits0.getD (a_off.toNat + st.j.toNat) 0#32 >>> 1).toNat <
                              st.hdr.aig_len.toNat := Nat.lt_of_lt_of_le (hwfA _ hlt) hlen0
                          have hb_lt :
                              (lits0.getD (b_off.toNat + st.j.toNat) 0#32 >>> 1).toNat <
                              st.hdr.aig_len.toNat := Nat.lt_of_lt_of_le (hwfB _ hlt) hlen0
                          refine wp_call_of_spec _ _ (hAigBeq _ _ _ _ ?_)
                          try simp only [vals, Arg.val]
                          refine ⟨st.hdr, st.g, st.aigW, st.htS,
                              array (t := i32) st.hdr.lits_ptr lits0 ⋆ R,
                              hinv.2.2.2.2.2.1, fun _ => ⟨ha_lt, hb_lt⟩,
                              by framecalc, ?_⟩
                          intro eqb hdr1 g1 aig1 ht1 m1 hfr1 hgg1 hsz1 hinv1 _ hok1 hpost1 hm1
                          dsimp only
                          sym =>
                            fsteps
                            · tactic =>
                                exact eq_oom_exit (k := 3) hlt (by decide) (hinv.2.1.trans hfr1)
                                  hinv.2.2.2.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2.1 hgg1 hsz1 hinv1
                                  hc hok1 (by have _ := hfr1.lits_ptr; framecalc) hQ
                            · ftactic =>
                                have ho1 : hdr1.oom = 0#32 := hc; clear hc
                                obtain ⟨heqb_lt, heqb_ev⟩ := hpost1 ho1
                                have hlen1 := aigInv_aigLen_mono hinv.2.2.2.2.2.1 hinv1 hgg1
                                refine wp_call_of_spec _ _ (hMkAnd _ _ _ _ ?_)
                                try simp only [vals, Arg.val]
                                refine ⟨hdr1, g1, aig1, ht1,
                                    array (t := i32) hdr1.lits_ptr lits0 ⋆ R, hinv1,
                                    fun _ => ⟨Nat.lt_of_lt_of_le hinv.2.2.2.2.2.2.1 hlen1,
                                      heqb_lt⟩,
                                    by have _ := hfr1.lits_ptr; framecalc, ?_⟩
                                intro acc2 hdr2 g2 aig2 ht2 m2 hfr2 hgg2 hsz2 hinv2 _ hok2
                                  hpost2 hm2; dsimp only
                                sym =>
                                  fsteps
                                  · tactic =>
                                      exact eq_oom_exit (k := 4) hlt (by decide)
                                        ((hinv.2.1.trans hfr1).trans hfr2)
                                        hinv.2.2.2.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.2.1
                                        (Ref.Aig.extends_trans hgg1 hgg2) (by c0_grind) hinv2 hc
                                        (fun _ _ _ => by
                                          apply hok2 ho1
                                          · rw [← hgg1.1, hfr1.aig_cap]; c0_grind
                                          · c0_grind)
                                        (by have _ := hfr2.lits_ptr; framecalc) hQ
                                  · ftactic =>
                                      have ho2 : hdr2.oom = 0#32 := hc
                                      obtain ⟨hacc_lt, hacc_ev⟩ := hpost2 ho2
                                      obtain ⟨hj1, hinv'⟩ := eqInv_step hwfA hwfB hinv0 hinv hlt
                                        hinv1 hgg1 heqb_lt heqb_ev
                                        ((hinv.2.1.trans hfr1).trans hfr2)
                                        ho2 hgg2 (by c0_grind) hinv2 hacc_lt hacc_ev
                                      have _ := hfr2.lits_ptr
                                      refine hrec ⟨acc2, st.j + 1#32, hdr2, g2, aig2, ht2⟩ m2
                                        (by dsimp only; c0_grind) hinv' ?_
                                    fframe
                      · tactic =>
                          have hge : w.toNat ≤ st.j.toNat := Nat.le_of_not_lt hc
                          have heq : st.j.toNat = w.toNat := by have := hinv.1; c0_grind
                          refine hQ st.acc st.hdr st.g st.aigW st.htS ml hinv.2.1 hinv.2.2.2.1
                            (heq ▸ hinv.2.2.2.2.1) hinv.2.2.2.2.2.1 (fun hne => absurd h0 hne)
                            (fun _ _ _ _ _ => hinv.2.2.1) ?_
                            (fun hne => absurd hinv.2.2.1 hne) hml
                          intro _
                          exact ⟨h0, hsA, hsB, hinv.2.2.2.2.2.2.1,
                            fun ρ => by rw [← heq]; exact hinv.2.2.2.2.2.2.2 ρ⟩)
            · tactic => refine ⟨rfl, fun ⟨_, _, hs⟩ => by simp [hs] at hc⟩
          · tactic => refine ⟨rfl, fun ⟨_, hs, _⟩ => by simp [hs] at hc⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
