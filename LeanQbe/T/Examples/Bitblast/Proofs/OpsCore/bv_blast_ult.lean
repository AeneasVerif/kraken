/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_ult
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_full_adder_carry
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_ult` (`Proofs.OpsCore.bv_blast_ult`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore
open scoped LeanQbe.T.FC

attribute [local framecalc] bvHdrMem_eq_bytes

private structure UltSt where
  cin : BitVec 32
  j : BitVec 32
  hdr : BVHdrState
  g : Ref.Aig
  aigW : List (BitVec 64)
  htS : List (BitVec 32)

private def UltInv (a_off b_off w : BitVec 32) (hdr0 : BVHdrState) (g0 : Ref.Aig)
    (lits0 : List (BitVec 32)) (st : UltSt) : Prop :=
  st.j.toNat ≤ w.toNat ∧
  hdr0.AigFrame st.hdr ∧
  st.hdr.oom = 0#32 ∧
  g0 ≤ st.g ∧
  st.g.nodes.size ≤ g0.nodes.size + 6 * st.j.toNat ∧
  AigInv st.hdr st.g st.aigW st.htS ∧
  (st.cin >>> 1).toNat < st.hdr.aig_len.toNat ∧
  ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
    SliceDenotes g0 ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
    st.g.evalLit ρ (UInt32.ofBitVec st.cin) = BitVec.carry st.j.toNat vA (~~~vB) true

private theorem ult_oom_exit {h : BitVec 64} {a_off b_off w : BitVec 32}
    {hdr hdr1 hdr2 : BVHdrState} {g g1 g2 : Ref.Aig}
    {aig2 : List (BitVec 64)} {ht2 lits0 : List (BitVec 32)}
    {m2 : Mem 64} {R : Mem 64 → Prop} {Q : (BitVec 32 × PUnit) → Mem 64 → Prop}
    {j : Nat}
    (hjlt : j < w.toNat)
    (hfr0 : hdr.AigFrame hdr2)
    (hgg01 : g ≤ g1) (hfr01 : hdr.AigFrame hdr1) (ho1 : hdr1.oom = 0#32)
    (hsz1 : g1.nodes.size ≤ g.nodes.size + 6 * j)
    (hgg12 : g1 ≤ g2) (hsz2 : g2.nodes.size ≤ g1.nodes.size + 6)
    (hinv2 : AigInv hdr2 g2 aig2 ht2)
    (hne : hdr2.oom ≠ 0#32)
    (hok : hdr1.oom = 0#32 → g1.A + 1 + g1.nodes.size + 6 ≤ hdr1.aig_cap.toNat →
      g1.nodes.size + 6 ≤ bvMaxGates → hdr2.oom = 0#32)
    (hm2 : (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aig2 ⋆
      array (t := i32) hdr2.ht_ptr ht2 ⋆ array (t := i32) hdr2.lits_ptr lits0 ⋆ R) m2)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig)
      (aig' : List (BitVec 64)) (ht' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 6 * w.toNat →
      AigInv hdr' g' aig' ht' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true →
        sliceBoundsOk hdr b_off w = true →
        g.A + 1 + g.nodes.size + 6 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 6 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧
        sliceBoundsOk hdr b_off w = true ∧ (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
          SliceDenotes g ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
          SliceDenotes g ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
          g'.evalLit ρ (UInt32.ofBitVec ret) = vA.ult vB) →
      (hdr'.oom ≠ 0#32 → ret = 0#32) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lits0 ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (0#32, ⟨⟩) m2 := by
  have hmul : 6 * (j + 1) ≤ 6 * w.toNat := Nat.mul_le_mul_left 6 (by omega)
  rw [Nat.mul_succ] at hmul
  refine hQ 0#32 hdr2 g2 aig2 ht2 m2 hfr0 (Ref.Aig.extends_trans hgg01 hgg12) (by omega) hinv2
    (fun _ => hne) ?_ (fun h0' => absurd h0' hne) (fun _ => rfl) hm2
  intro _ _ _ haig_cap hmaxg
  apply hok ho1
  · rw [← hgg01.1, hfr01.aig_cap]; omega
  · omega

private theorem ultInv_step {a_off b_off w : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Ref.Aig} {aig0 : List (BitVec 64)} {ht0 : List (BitVec 32)}
    {lits0 : List (BitVec 32)} {st : UltSt} {hdr1 : BVHdrState} {g1 : Ref.Aig}
    {aig1 : List (BitVec 64)} {ht1 : List (BitVec 32)} {nc : BitVec 32}
    (hle_a : a_off.toNat + w.toNat ≤ lits0.length)
    (hle_b : b_off.toNat + w.toNat ≤ lits0.length)
    (hwfA : SliceAigWf hdr0.aig_len.toNat lits0 a_off.toNat w.toNat)
    (hwfB : SliceAigWf hdr0.aig_len.toNat lits0 b_off.toNat w.toNat)
    (hinv0 : AigInv hdr0 g0 aig0 ht0)
    (hinv : UltInv a_off b_off w hdr0 g0 lits0 st)
    (hlt : st.j.toNat < w.toNat)
    (hfr1 : hdr0.AigFrame hdr1) (ho1 : hdr1.oom = 0#32)
    (hgg1 : st.g ≤ g1) (hsz1 : g1.nodes.size ≤ st.g.nodes.size + 6)
    (hinv1 : AigInv hdr1 g1 aig1 ht1)
    (hnc_lt : (nc >>> 1).toNat < hdr1.aig_len.toNat)
    (hnc_ev : ∀ ρ : Nat → Bool, g1.evalLit ρ (UInt32.ofBitVec nc) =
      (st.g.evalLit ρ (UInt32.ofBitVec (lits0.getD (a_off.toNat + st.j.toNat) 0#32))).atLeastTwo
        (st.g.evalLit ρ
          (UInt32.ofBitVec (lits0.getD (b_off.toNat + st.j.toNat) 0#32 ^^^ 1#32)))
        (st.g.evalLit ρ (UInt32.ofBitVec st.cin))) :
    (st.j + 1#32).toNat = st.j.toNat + 1 ∧
      UltInv a_off b_off w hdr0 g0 lits0
        { cin := nc, j := st.j + 1#32, hdr := hdr1, g := g1, aigW := aig1, htS := ht1 } := by
  have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
    have := w.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hj1, by dsimp only; omega, hfr1, ho1,
    Ref.Aig.extends_trans hinv.2.2.2.1 hgg1,
    by dsimp only; have := hinv.2.2.2.2.1; rw [hj1, Nat.mul_succ]; omega,
    hinv1, hnc_lt, ?_⟩
  intro ρ vA vB hdA hdB
  dsimp only
  rw [hj1, hnc_ev ρ, evalLit_xor1,
    sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.1 hwfA ρ hlt,
    sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.1 hwfB ρ hlt,
    sliceDenotes_bit hle_a hlt hdA, sliceDenotes_bit hle_b hlt hdB,
    hinv.2.2.2.2.2.2.2 ρ vA vB hdA hdB, BitVec.carry_succ, BitVec.getLsbD_not,
    decide_eq_true hlt, Bool.true_and]

/-- WP soundness proof for `bv_blast_ult` against `bvBlastUltSpec`. -/
public theorem bv_blast_ult_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hAigNot : Γ.Has "bv_aig_not" bvAigNotSpec)
    (hFac : Γ.Has "bv_full_adder_carry" bvFullAdderCarrySpec) :
    ∀ xs m Q X, bvBlastUltSpec xs m Q X →
      Func.wp Γ bv_blast_ult_body xs m Q X := by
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
                  (proj := fun st : UltSt => (st.cin, st.j, ⟨⟩))
                  (μ := fun st => w.toNat - st.j.toNat)
                  (Inv := UltInv a_off b_off w hdr g lits0)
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
                        refine ⟨by dsimp only; rw [hz]; omega, Modifies.refl _ hdr, h0,
                          aig_le_refl g, by dsimp only; rw [hz]; omega, hinv0,
                          by dsimp only; exact aigInv_true_lit_bound hinv0, ?_⟩
                        intro ρ vA vB _ _; dsimp only; rw [hz, evalLit_one, bv_carry_zero])
                  (fun Jw st ml hinv hml hrec => by
                    sym =>
                      fsteps
                      · ftactic =>
                          have hlt : st.j.toNat < w.toNat := hc; clear hc
                          have hwb : b_off.toNat + st.j.toNat < 2 ^ 32 := by
                            have := hdr.lits_len.isLt; omega
                          have hib : b_off.toNat + st.j.toNat < lits0.length := by omega
                          have hwa : a_off.toNat + st.j.toNat < 2 ^ 32 := by
                            have := hdr.lits_len.isLt; omega
                          have hia : a_off.toNat + st.j.toNat < lits0.length := by omega
                          have _ := hinv.2.1.lits_ptr
                        fsteps
                        ftactic =>
                          rw [ops_list_getElem_eq_getD lits0 0#32 _
                            (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwb])]
                          fcall
                        fsteps
                        ftactic =>
                          rw [ops_list_getElem_eq_getD lits0 0#32 _
                            (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwa])]
                          have hlen0 := aigInv_aigLen_mono hinv0 hinv.2.2.2.2.2.1 hinv.2.2.2.1
                          have ha_lt :
                              (lits0.getD (a_off.toNat + st.j.toNat) 0#32 >>> 1).toNat <
                              st.hdr.aig_len.toNat := Nat.lt_of_lt_of_le (hwfA _ hlt) hlen0
                          have hb_lt :
                              (lits0.getD (b_off.toNat + st.j.toNat) 0#32 >>> 1).toNat <
                              st.hdr.aig_len.toNat := Nat.lt_of_lt_of_le (hwfB _ hlt) hlen0
                          have hbn_lt :
                              ((lits0.getD (b_off.toNat + st.j.toNat) 0#32 ^^^ 1#32) >>> 1).toNat <
                              st.hdr.aig_len.toNat := by
                            rw [bv32_xor1_lsr1]; exact hb_lt
                          c0_hcall hFac
                          refine ⟨st.hdr, st.g, st.aigW, st.htS,
                              array (t := i32) st.hdr.lits_ptr lits0 ⋆ R, hinv.2.2.2.2.2.1,
                              fun _ => ⟨ha_lt, hbn_lt, hinv.2.2.2.2.2.2.1⟩,
                              by framecalc, ?_⟩
                          intro nc hdr1 g1 aig1 ht1 m1 hfr1 hgg1 hsz1 hinv1 _ hok1 hpost1 _ hm1
                          sym =>
                            fsteps
                            · tactic =>
                                exact ult_oom_exit hlt (hinv.2.1.trans hfr1) hinv.2.2.2.1 hinv.2.1
                                  hinv.2.2.1 hinv.2.2.2.2.1 hgg1 hsz1 hinv1 hc hok1
                                  (by have _ := hfr1.lits_ptr; framecalc) hQ
                            · ftactic =>
                                have ho1 : hdr1.oom = 0#32 := hc
                                obtain ⟨_, hnc_lt, hnc_ev⟩ := hpost1 ho1
                                obtain ⟨hj1, hinv'⟩ := ultInv_step (by omega) (by omega) hwfA hwfB
                                  hinv0 hinv hlt (hinv.2.1.trans hfr1) ho1 hgg1 hsz1 hinv1 hnc_lt
                                  hnc_ev
                                have _ := hfr1.lits_ptr
                                refine hrec ⟨nc, st.j + 1#32, hdr1, g1, aig1, ht1⟩ m1
                                  (by dsimp only; omega) hinv' ?_
                              fframe
                      · ftactic =>
                          have hge : w.toNat ≤ st.j.toNat := Nat.le_of_not_lt hc
                          have heq : st.j.toNat = w.toNat := by have := hinv.1; omega
                          fcall
                        fsteps
                        tactic =>
                          refine hQ (st.cin ^^^ 1#32) st.hdr st.g st.aigW st.htS ml
                            hinv.2.1 hinv.2.2.2.1 (heq ▸ hinv.2.2.2.2.1) hinv.2.2.2.2.2.1
                            (fun hne => absurd h0 hne) (fun _ _ _ _ _ => hinv.2.2.1) ?_
                            (fun hne => absurd hinv.2.2.1 hne) hml
                          intro _
                          refine ⟨h0, hsA, hsB,
                            by rw [bv32_xor1_lsr1]; exact hinv.2.2.2.2.2.2.1, ?_⟩
                          intro ρ vA vB hdA hdB
                          rw [evalLit_xor1, hinv.2.2.2.2.2.2.2 ρ vA vB hdA hdB,
                            BitVec.ult_eq_not_carry, show st.j.toNat = w.toNat from heq])
            · tactic => refine ⟨rfl, fun ⟨_, _, hs⟩ => by simp [hs] at hc⟩
          · tactic => refine ⟨rfl, fun ⟨_, hs, _⟩ => by simp [hs] at hc⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
