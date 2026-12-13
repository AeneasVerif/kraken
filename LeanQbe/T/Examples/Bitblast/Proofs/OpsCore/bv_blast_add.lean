/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_add
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_full_adder_carry
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_add` (`Proofs.OpsCore.bv_blast_add`)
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

private structure AddSt where
  cin : BitVec 32
  j : BitVec 32
  hdr : BVHdrState
  g : Ref.Aig
  aigW : List (BitVec 64)
  htS : List (BitVec 32)
  xs : List (BitVec 32)

private def AddInv (a_off b_off w : BitVec 32) (hdr0 : BVHdrState) (g0 : Ref.Aig)
    (lits0 : List (BitVec 32)) (st : AddSt) : Prop :=
  st.j.toNat ≤ w.toNat ∧
  hdr0.BlastFrame st.hdr ∧
  st.hdr.lits_len = hdr0.lits_len + w ∧
  st.hdr.oom = 0#32 ∧
  g0 ≤ st.g ∧
  st.g.nodes.size ≤ g0.nodes.size + 12 * st.j.toNat ∧
  AigInv st.hdr st.g st.aigW st.htS ∧
  st.xs.length = lits0.length ∧
  (∀ i < hdr0.lits_len.toNat, st.xs.getD i 0#32 = lits0.getD i 0#32) ∧
  (st.cin >>> 1).toNat < st.hdr.aig_len.toNat ∧
  (st.j.toNat < w.toNat → ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
    SliceDenotes g0 ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
    st.g.evalLit ρ (UInt32.ofBitVec st.cin) = BitVec.carry st.j.toNat vA vB false) ∧
  SliceAigWf st.hdr.aig_len.toNat st.xs hdr0.lits_len.toNat st.j.toNat ∧
  ∀ i < st.j.toNat, ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
    SliceDenotes g0 ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
    SliceDenotes g0 ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
    st.g.evalLit ρ (UInt32.ofBitVec (st.xs.getD (hdr0.lits_len.toNat + i) 0#32)) =
      (vA + vB).getLsbD i

private theorem add_oom_exit {h : BitVec 64} {a_off b_off w : BitVec 32}
    {hdr hdr1 hdr2 : BVHdrState} {g g1 g2 : Ref.Aig}
    {aig2 : List (BitVec 64)} {ht2 xs lits0 : List (BitVec 32)}
    {m2 : Mem 64} {R : Mem 64 → Prop} {Q : (BitVec 32 × PUnit) → Mem 64 → Prop}
    {j k : Nat}
    (hjlt : j < w.toNat) (hk12 : k ≤ 12)
    (hroom : w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat)
    (hfr0 : hdr.BlastFrame hdr2) (hlen2 : hdr2.lits_len = hdr.lits_len + w)
    (hgg01 : g ≤ g1) (hfr01 : hdr.BlastFrame hdr1) (ho1 : hdr1.oom = 0#32)
    (hsz1 : g1.nodes.size ≤ g.nodes.size + 12 * j)
    (hgg12 : g1 ≤ g2) (hsz2 : g2.nodes.size ≤ g1.nodes.size + k)
    (hinv2 : AigInv hdr2 g2 aig2 ht2)
    (hxlen : xs.length = lits0.length)
    (hpref : ∀ i < hdr.lits_len.toNat, xs.getD i 0#32 = lits0.getD i 0#32)
    (hne : hdr2.oom ≠ 0#32)
    (hok : hdr1.oom = 0#32 → g1.A + 1 + g1.nodes.size + k ≤ hdr1.aig_cap.toNat →
      g1.nodes.size + k ≤ bvMaxGates → hdr2.oom = 0#32)
    (hm2 : (bvHdrMem h hdr2 ⋆ array64 hdr2.aig_ptr aig2 ⋆
      array (t := i32) hdr2.ht_ptr ht2 ⋆ array (t := i32) hdr2.lits_ptr xs ⋆ R) m2)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig)
      (aig' : List (BitVec 64)) (ht' lits' : List (BitVec 32)) (m' : Mem 64),
      hdr.BlastFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 12 * w.toNat →
      AigInv hdr' g' aig' ht' → lits'.length = lits0.length →
      (∀ i < hdr.lits_len.toNat, lits'.getD i 0#32 = lits0.getD i 0#32) →
      hdr.lits_len.toNat ≤ hdr'.lits_len.toNat →
      hdr'.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat →
      (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat) →
      (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → sliceBoundsOk hdr a_off w = true →
        sliceBoundsOk hdr b_off w = true →
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 12 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 12 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off w = true ∧
        sliceBoundsOk hdr b_off w = true ∧
        w.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat ∧
        ret = hdr.lits_len ∧ hdr'.lits_len = hdr.lits_len + w ∧
        SliceAigWf hdr'.aig_len.toNat lits' ret.toNat w.toNat ∧
        ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
          SliceDenotes g ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
          SliceDenotes g ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
          SliceDenotes g' ρ (litsSlice lits' ret.toNat w.toNat) (vA + vB)) →
      (hdr'.oom ≠ 0#32 → ret = 0xFFFFFFFF#32) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lits' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Q (0xFFFFFFFF#32, ⟨⟩) m2 := by
  have hmul : 12 * (j + 1) ≤ 12 * w.toNat := Nat.mul_le_mul_left 12 (by c0_grind)
  rw [Nat.mul_succ] at hmul
  have hlen_le : hdr.lits_len.toNat ≤ hdr2.lits_len.toNat := by
    have := hdr.lits_cap.isLt
    rw [hlen2, BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
    c0_grind
  have hlen_sum : hdr2.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat := by
    rw [hlen2, BitVec.toNat_add]; exact Nat.mod_le _ _
  refine hQ 0xFFFFFFFF#32 hdr2 g2 aig2 ht2 xs m2 hfr0 (Ref.Aig.extends_trans hgg01 hgg12)
    (by c0_grind) hinv2 hxlen hpref hlen_le hlen_sum
    (fun _ => by rw [hfr0.lits_cap]; c0_grind) (fun _ => hne) ?_
    (fun h0' => absurd h0' hne) (fun _ => rfl) hm2
  intro _ _ _ _ haig_cap hmaxg
  apply hok ho1
  · rw [← hgg01.1, hfr01.aig_cap]; c0_grind
  · c0_grind

private def AddCarryJoinPred (h : BitVec 64) (a_off b_off w : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Ref.Aig) (lits0 : List (BitVec 32))
    (j : BitVec 32) (xs' : List (BitVec 32))
    (st_g g2 : Ref.Aig) (R : Mem 64 → Prop) : Tup Val [i32] → Mem 64 → Prop :=
  fun (nc, ⟨⟩) ml =>
    ∃ hdr3 g3 aig3 ht3,
      hdr0.BlastFrame hdr3 ∧
      hdr3.lits_len = hdr0.lits_len + w ∧
      hdr3.oom = 0#32 ∧
      g2 ≤ g3 ∧
      g3.nodes.size ≤ st_g.nodes.size + 12 ∧
      AigInv hdr3 g3 aig3 ht3 ∧
      (nc >>> 1).toNat < hdr3.aig_len.toNat ∧
      (j.toNat + 1 < w.toNat → ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
        SliceDenotes g0 ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
        SliceDenotes g0 ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
        g3.evalLit ρ (UInt32.ofBitVec nc) = BitVec.carry (j.toNat + 1) vA vB false) ∧
      (bvHdrMem h hdr3 ⋆ array64 hdr3.aig_ptr aig3 ⋆
        array (t := i32) hdr3.ht_ptr ht3 ⋆ array (t := i32) hdr3.lits_ptr xs' ⋆ R) ml

private theorem addInv_step {a_off b_off w : BitVec 32}
    {hdr0 : BVHdrState} {g0 : Ref.Aig} {lits0 : List (BitVec 32)} {st : AddSt}
    {hdr2 hdr3 : BVHdrState} {g2 g3 : Ref.Aig}
    {aig2 aig3 : List (BitVec 64)} {ht2 ht3 : List (BitVec 32)} {sum2 nc : BitVec 32}
    (_hle_a : a_off.toNat + w.toNat ≤ lits0.length)
    (_hle_b : b_off.toNat + w.toNat ≤ lits0.length)
    (hinv : AddInv a_off b_off w hdr0 g0 lits0 st)
    (_hlt : st.j.toNat < w.toNat) (hi_out : hdr0.lits_len.toNat + st.j.toNat < st.xs.length)
    (hgg2 : st.g ≤ g2) (hinv2 : AigInv hdr2 g2 aig2 ht2)
    (hsum_lt : (sum2 >>> 1).toNat < hdr2.aig_len.toNat)
    (hsum_ev : ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
      SliceDenotes g0 ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
      g2.evalLit ρ (UInt32.ofBitVec sum2) = (vA + vB).getLsbD st.j.toNat)
    (hfr3 : hdr0.BlastFrame hdr3) (hlen3 : hdr3.lits_len = hdr0.lits_len + w)
    (ho3 : hdr3.oom = 0#32) (hgg23 : g2 ≤ g3)
    (_hsz3 : g3.nodes.size ≤ st.g.nodes.size + 12) (hinv3 : AigInv hdr3 g3 aig3 ht3)
    (hnc_lt : (nc >>> 1).toNat < hdr3.aig_len.toNat)
    (hnc_ev : st.j.toNat + 1 < w.toNat → ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
      SliceDenotes g0 ρ (litsSlice lits0 a_off.toNat w.toNat) vA →
      SliceDenotes g0 ρ (litsSlice lits0 b_off.toNat w.toNat) vB →
      g3.evalLit ρ (UInt32.ofBitVec nc) = BitVec.carry (st.j.toNat + 1) vA vB false) :
    (st.j + 1#32).toNat = st.j.toNat + 1 ∧
      AddInv a_off b_off w hdr0 g0 lits0
        { cin := nc, j := st.j + 1#32, hdr := hdr3, g := g3, aigW := aig3, htS := ht3,
          xs := st.xs.set (hdr0.lits_len.toNat + st.j.toNat) sum2 } := by
  have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
    have := w.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
      c0_grind)]
  have hlen23 := aigInv_aigLen_mono hinv2 hinv3 hgg23
  have hgg_s3 := Ref.Aig.extends_trans hgg2 hgg23
  have hlen_s3 := aigInv_aigLen_mono hinv.2.2.2.2.2.2.1 hinv3 hgg_s3
  refine ⟨hj1, by dsimp only; c0_grind, hfr3, hlen3, ho3,
    Ref.Aig.extends_trans hinv.2.2.2.2.1 hgg_s3,
    by dsimp only; have := hinv.2.2.2.2.2.1; rw [hj1, Nat.mul_succ]; c0_grind,
    hinv3, by simp [hinv.2.2.2.2.2.2.2.1], ?_, hnc_lt, ?_, ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by c0_grind)]
    exact hinv.2.2.2.2.2.2.2.2.1 i hi
  · intro hj1lt ρ vA vB hdA hdB
    dsimp only at hj1lt ⊢; rw [hj1] at hj1lt ⊢
    exact hnc_ev hj1lt ρ vA vB hdA hdB
  · intro i hi
    by_cases hie : i = st.j.toNat
    · subst hie; rw [list_getD_set_self st.xs 0#32 _ hi_out]
      exact Nat.lt_of_lt_of_le hsum_lt hlen23
    · rw [list_getD_set_ne (by c0_grind)]
      exact Nat.lt_of_lt_of_le (hinv.2.2.2.2.2.2.2.2.2.2.2.1 i (by dsimp only at hi; c0_grind))
        hlen_s3
  · intro i hi ρ vA vB hdA hdB
    by_cases hie : i = st.j.toNat
    · subst hie
      rw [list_getD_set_self st.xs 0#32 _ hi_out,
        evalLit_extend_of_lt hinv2 hgg23 hsum_lt ρ, hsum_ev ρ vA vB hdA hdB]
    · rw [list_getD_set_ne (by c0_grind)]
      have hlt_i : i < st.j.toNat := by dsimp only at hi; c0_grind
      have hext := sliceAigWf_evalLit_extend hinv.2.2.2.2.2.2.1 hgg_s3
        hinv.2.2.2.2.2.2.2.2.2.2.2.1 (off := hdr0.lits_len.toNat) ρ hlt_i
      rw [hext]
      exact hinv.2.2.2.2.2.2.2.2.2.2.2.2 i hlt_i ρ vA vB hdA hdB

/-- WP soundness proof for `bv_blast_add` against `bvBlastAddSpec`. -/
public theorem bv_blast_add_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hAigXor : Γ.Has "bv_aig_xor" bvAigXorSpec)
    (hFac : Γ.Has "bv_full_adder_carry" bvFullAdderCarrySpec) :
    ∀ xs m Q X, bvBlastAddSpec xs m Q X →
      Func.wp Γ bv_blast_add_body xs m Q X := by
  rintro ⟨h, a_off, b_off, w, ⟨⟩⟩ m Q X
    ⟨hdr, g, aigW, htS, lits0, R, hinv0, hlits_cap, hwf, hm, hQ⟩
  refine wp_join_group (ts := [])
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧
      sliceBoundsOk hdr a_off w = true ∧ sliceBoundsOk hdr b_off w = true))
    (fun _ _ ml ⟨hml, hfail⟩ => by
      subst hml
      sym =>
        fsteps
        ftactic =>
          let hdr' : BVHdrState := { hdr with oom := (1 : BitVec 32) }
          have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
          refine hQ 0xFFFFFFFF#32 hdr' g aigW htS lits0 _ hfr (aig_le_refl g)
            (Nat.le_add_right _ _) (aigInv_set_oom (1 : BitVec 32) hinv0) rfl (fun _ _ => rfl)
            (Nat.le_refl _) (Nat.le_add_right _ _) id (fun _ => by simp [hdr'])
            (fun h0 h1 h2 _ _ _ => False.elim (hfail ⟨h0, h1, h2⟩))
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
              obtain ⟨hsA_cap, _, hsA_sum⟩ := sliceBoundsOk_sum hsA
              fcall
            fsteps
            · ftactic =>
                have hsB : sliceBoundsOk hdr b_off w = true := hc; clear hc
                obtain ⟨_, _, hsB_sum⟩ := sliceBoundsOk_sum hsB
                obtain ⟨hwfA, hwfB⟩ := hwf h0 hsA hsB
                fcall
                split
                · next hroom =>
                  intro m1 hm1
                  obtain ⟨_, _, hroom'⟩ := hroom
                  let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + w }
                  have hm1' : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aigW ⋆
                      array (t := i32) hdr1.ht_ptr htS ⋆
                      array (t := i32) hdr1.lits_ptr lits0 ⋆ R) m1 := by framecalc
                  clear hm1
                  have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_lits_len _ hdr _
                  have hinv1 := aigInv_set_litsLen (hdr.lits_len + w) hinv0
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine wp_while_record
                        (proj := fun st : AddSt => (st.cin, st.j, ⟨⟩))
                        (μ := fun st => w.toNat - st.j.toNat)
                        (Inv := AddInv a_off b_off w hdr g lits0)
                        (MemPred := fun st => bvHdrMem h st.hdr ⋆
                          array64 st.hdr.aig_ptr st.aigW ⋆
                          array (t := i32) st.hdr.ht_ptr st.htS ⋆
                          array (t := i32) st.hdr.lits_ptr st.xs)
                        (R := R)
                        (fun Jw hJw => by
                          sym =>
                            fsteps
                            tactic =>
                              have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                              refine hJw ⟨0#32, 0#32, hdr1, g, aigW, htS, lits0⟩ m1 ?_ hm1'
                              refine ⟨by dsimp only; rw [hz]; c0_grind, hfr1, rfl, h0,
                                aig_le_refl g, by dsimp only; rw [hz]; c0_grind, hinv1, rfl,
                                fun _ _ => rfl, by dsimp only; exact aigInv_false_lit_bound hinv1,
                                ?_, fun i hi => by dsimp only at hi; rw [hz] at hi; c0_grind,
                                fun i hi => by dsimp only at hi; rw [hz] at hi; c0_grind⟩
                              intro _ ρ vA vB _ _
                              dsimp only
                              rw [hz, evalLit_zero, bv_carry_zero])
                        (fun Jw st ml2 hinv hml2 hrec => by
                          sym =>
                            fsteps
                            · ftactic =>
                                have hlt : st.j.toNat < w.toNat := hc; clear hc
                                have hwa : a_off.toNat + st.j.toNat < 2 ^ 32 := by
                                  have := hdr.lits_len.isLt; c0_grind
                                have hia : a_off.toNat + st.j.toNat < st.xs.length := by
                                  have := hinv.2.2.2.2.2.2.2.1; c0_grind
                                have hwb : b_off.toNat + st.j.toNat < 2 ^ 32 := by
                                  have := hdr.lits_len.isLt; c0_grind
                                have hib : b_off.toNat + st.j.toNat < st.xs.length := by
                                  have := hinv.2.2.2.2.2.2.2.1; c0_grind
                                have hwo : hdr.lits_len.toNat + st.j.toNat < 2 ^ 32 := by
                                  have := hdr.lits_cap.isLt; c0_grind
                                have hio : hdr.lits_len.toNat + st.j.toNat < st.xs.length := by
                                  have := hinv.2.2.2.2.2.2.2.1; c0_grind
                                have _ := hinv.2.1.lits_ptr
                              fsteps_nogrp
                              ftactic =>
                                rw [ops_list_getElem_eq_getD st.xs 0#32 hia rfl,
                                  ops_list_getElem_eq_getD st.xs 0#32 hib rfl]
                                have hlen0 := aigInv_aigLen_mono hinv0 hinv.2.2.2.2.2.2.1
                                  hinv.2.2.2.2.1
                                have ha_lt :
                                    (st.xs.getD (a_off.toNat + st.j.toNat) 0#32 >>> 1).toNat <
                                    st.hdr.aig_len.toNat := by
                                  rw [hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind)]
                                  exact Nat.lt_of_lt_of_le (hwfA _ hlt) hlen0
                                have hb_lt :
                                    (st.xs.getD (b_off.toNat + st.j.toNat) 0#32 >>> 1).toNat <
                                    st.hdr.aig_len.toNat := by
                                  rw [hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind)]
                                  exact Nat.lt_of_lt_of_le (hwfB _ hlt) hlen0
                                refine wp_call_of_spec _ _ (hAigXor _ _ _ _ ?_)
                                try simp only [vals, Arg.val]
                                refine ⟨st.hdr, st.g, st.aigW, st.htS,
                                    array (t := i32) st.hdr.lits_ptr st.xs ⋆ R,
                                    hinv.2.2.2.2.2.2.1, fun _ => ⟨ha_lt, hb_lt⟩,
                                    by framecalc, ?_⟩
                                intro s1 hdr_x g_x aig_x ht_x m_x hfr_x hgg_x hsz_x hinv_x _
                                  hok_x hpost_x hm_x; dsimp only
                                sym =>
                                  fsteps
                                  · tactic =>
                                      exact add_oom_exit (k := 3) hlt (by decide) hroom'
                                        (hinv.2.1.trans hfr_x.mono)
                                        (hfr_x.lits_len.trans hinv.2.2.1) hinv.2.2.2.2.1 hinv.2.1
                                        hinv.2.2.2.1 hinv.2.2.2.2.2.1 hgg_x hsz_x hinv_x
                                        hinv.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1 hc
                                        (fun ho hcap hmg => hok_x ho hcap hmg)
                                        (by have _ := hfr_x.lits_ptr; framecalc) hQ
                                  · ftactic =>
                                      have ho_x : hdr_x.oom = 0#32 := hc; clear hc
                                      obtain ⟨hs1_lt, hs1_ev⟩ := hpost_x ho_x
                                      have hlen_sx := aigInv_aigLen_mono hinv.2.2.2.2.2.2.1 hinv_x
                                        hgg_x
                                      refine wp_call_of_spec _ _ (hAigXor _ _ _ _ ?_)
                                      try simp only [vals, Arg.val]
                                      refine ⟨hdr_x, g_x, aig_x, ht_x,
                                          array (t := i32) hdr_x.lits_ptr st.xs ⋆ R, hinv_x,
                                          fun _ => ⟨hs1_lt, Nat.lt_of_lt_of_le
                                            hinv.2.2.2.2.2.2.2.2.2.1 hlen_sx⟩,
                                          by have _ := hfr_x.lits_ptr; framecalc, ?_⟩
                                      intro s2 hdr2 g2 aig2 ht2 m2 hfr2 hgg2 hsz2 hinv2 _ hok2
                                        hpost2 hm2; dsimp only
                                      have hfr02 := (hinv.2.1.trans hfr_x.mono).trans hfr2.mono
                                      have _ := (hinv.2.1.trans hfr_x.mono).lits_ptr
                                      have _ := hfr02.lits_ptr
                                      sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            exact add_oom_exit (k := 6) hlt (by decide) hroom'
                                              hfr02 (hfr2.lits_len.trans (hfr_x.lits_len.trans
                                                hinv.2.2.1))
                                              hinv.2.2.2.2.1 hinv.2.1 hinv.2.2.2.1 hinv.2.2.2.2.2.1
                                              (Ref.Aig.extends_trans hgg_x hgg2) (by c0_grind) hinv2
                                              hinv.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.1 hc
                                              (fun _ _ _ => by
                                                apply hok2 ho_x
                                                · rw [← hgg_x.1, hfr_x.aig_cap]; c0_grind
                                                · c0_grind)
                                              (by have _ := hfr2.lits_ptr; framecalc) hQ
                                        · tactic =>
                                            have ho2 : hdr2.oom = 0#32 := hc; clear hc
                                            obtain ⟨hs2_lt, hs2_ev⟩ := hpost2 ho2
                                            have hlen02 : hdr2.lits_len = hdr.lits_len + w :=
                                              hfr2.lits_len.trans (hfr_x.lits_len.trans hinv.2.2.1)
                                            have hgg_s2 := Ref.Aig.extends_trans hgg_x hgg2
                                            let xs' :=
                                              st.xs.set (hdr.lits_len.toNat + st.j.toNat) s2
                                            have hsum_ev :
                                                ∀ (ρ : Nat → Bool) (vA vB : BitVec w.toNat),
                                                  SliceDenotes g ρ
                                                    (litsSlice lits0 a_off.toNat w.toNat) vA →
                                                  SliceDenotes g ρ
                                                    (litsSlice lits0 b_off.toNat w.toNat) vB →
                                                  g2.evalLit ρ (UInt32.ofBitVec s2) =
                                                    (vA + vB).getLsbD st.j.toNat := by
                                              intro ρ vA vB hdA hdB
                                              have hla_eq :
                                                  st.g.evalLit ρ (UInt32.ofBitVec
                                                    (st.xs.getD (a_off.toNat + st.j.toNat) 0#32)) =
                                                  vA.getLsbD st.j.toNat := by
                                                rw [hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind),
                                                  sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.2.1
                                                    hwfA ρ hlt,
                                                  sliceDenotes_bit (by c0_grind) hlt hdA]
                                              have hlb_eq :
                                                  st.g.evalLit ρ (UInt32.ofBitVec
                                                    (st.xs.getD (b_off.toNat + st.j.toNat) 0#32)) =
                                                  vB.getLsbD st.j.toNat := by
                                                rw [hinv.2.2.2.2.2.2.2.2.1 _ (by c0_grind),
                                                  sliceAigWf_evalLit_extend hinv0 hinv.2.2.2.2.1
                                                    hwfB ρ hlt,
                                                  sliceDenotes_bit (by c0_grind) hlt hdB]
                                              rw [hs2_ev ρ, hs1_ev ρ,
                                                evalLit_extend_of_lt hinv.2.2.2.2.2.2.1 hgg_x
                                                  hinv.2.2.2.2.2.2.2.2.2.1 ρ,
                                                hla_eq, hlb_eq,
                                                hinv.2.2.2.2.2.2.2.2.2.2.1 hlt ρ vA vB hdA hdB]
                                              dsimp only
                                              rw [show ∀ x y : Bool, (x != y) = (x ^^ y) from
                                                  fun _ _ => rfl,
                                                Bool.xor_assoc, ← BitVec.getLsbD_add hlt]
                                            refine wp_join_group (ts := [i32])
                                              (AddCarryJoinPred h a_off b_off w hdr g lits0 st.j xs'
                                                st.g g2 R)
                                              (fun Jc ⟨nc, ⟨⟩⟩ mlc
                                                  ⟨hdr3, g3, aig3, ht3, hfr3, hlen3, ho3, hgg23,
                                                    hsz3, hinv3, hnc_lt, hnc_ev, hmlc⟩ => by
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    obtain ⟨hj1, hinv'⟩ := addInv_step
                                                      (by c0_grind) (by c0_grind) hinv hlt hio
                                                        hgg_s2
                                                      hinv2 hs2_lt hsum_ev hfr3 hlen3 ho3 hgg23
                                                      hsz3 hinv3 hnc_lt hnc_ev
                                                    exact hrec
                                                      ⟨nc, st.j + 1#32, hdr3, g3, aig3, ht3, xs'⟩
                                                      mlc (by dsimp only; c0_grind) hinv' hmlc)
                                              (fun Jc hJc => by
                                                sym =>
                                                  fsteps
                                                  · ftactic =>
                                                      have hj1_lt : st.j.toNat + 1 < w.toNat := by
                                                        have := w.isLt
                                                        have h1 : (st.j + 1#32).toNat =
                                                            st.j.toNat + 1 := by
                                                          rw [BitVec.toNat_add,
                                                            show (1#32 : BitVec 32).toNat = 1 from
                                                              rfl,
                                                            Nat.mod_eq_of_lt (by c0_grind)]
                                                        rw [← h1]; exact hc
                                                      clear hc
                                                      have hlen_s2 := aigInv_aigLen_mono
                                                        hinv.2.2.2.2.2.2.1 hinv2 hgg_s2
                                                      refine wp_call_of_spec _ _
                                                        (hFac _ _ _ _ ?_)
                                                      try simp only [vals, Arg.val]
                                                      refine ⟨hdr2, g2, aig2, ht2,
                                                          array (t := i32) hdr2.lits_ptr xs' ⋆ R,
                                                          hinv2,
                                                          fun _ => ⟨Nat.lt_of_lt_of_le ha_lt
                                                              hlen_s2,
                                                            Nat.lt_of_lt_of_le hb_lt hlen_s2,
                                                            Nat.lt_of_lt_of_le
                                                              hinv.2.2.2.2.2.2.2.2.2.1 hlen_s2⟩,
                                                          (by framecalc), ?_⟩
                                                      intro nc hdr3 g3 aig3 ht3 mlc hfr3 hgg23
                                                        hsz3 hinv3 _ hok3 hpost3 _ hmlc; dsimp only
                                                      sym =>
                                                        fsteps
                                                        · tactic =>
                                                            exact add_oom_exit (xs := xs') (k := 12)
                                                              hlt (by decide) hroom'
                                                              (hfr02.trans hfr3.mono)
                                                              (hfr3.lits_len.trans hlen02)
                                                              hinv.2.2.2.2.1 hinv.2.1 hinv.2.2.2.1
                                                              hinv.2.2.2.2.2.1
                                                              (Ref.Aig.extends_trans hgg_s2 hgg23)
                                                              (by c0_grind) hinv3
                                                              (by
                                                                dsimp only [xs']
                                                                simp [hinv.2.2.2.2.2.2.2.1])
                                                              (fun i hi => by
                                                                dsimp only [xs']
                                                                rw [list_getD_set_ne (by c0_grind)]
                                                                exact hinv.2.2.2.2.2.2.2.2.1 i hi)
                                                              hc (fun _ _ _ => by
                                                                apply hok3 ho2
                                                                · rw [← hgg_s2.1, hfr02.aig_cap,
                                                                    ← hinv.2.1.aig_cap]
                                                                  c0_grind
                                                                · c0_grind)
                                                              (by
                                                                have _ := hfr3.lits_ptr
                                                                framecalc)
                                                              hQ
                                                        · tactic =>
                                                            have ho3 : hdr3.oom = 0#32 := hc
                                                            obtain ⟨_, hnc_lt, hnc_ev⟩ :=
                                                              hpost3 ho3
                                                            refine ⟨hdr3, g3, aig3,
                                                              ht3, hfr02.trans hfr3.mono,
                                                              hfr3.lits_len.trans hlen02, ho3,
                                                              hgg23, by c0_grind, hinv3, hnc_lt, ?_,
                                                              by have _ := hfr3.lits_ptr; framecalc⟩
                                                            intro _ ρ vA vB hdA hdB
                                                            have hla_eq :
                                                                g2.evalLit ρ (UInt32.ofBitVec
                                                                  (st.xs.getD
                                                                    (a_off.toNat + st.j.toNat)
                                                                    0#32)) =
                                                                vA.getLsbD st.j.toNat := by
                                                              rw [evalLit_extend_of_lt
                                                                  hinv.2.2.2.2.2.2.1 hgg_s2
                                                                  ha_lt ρ,
                                                                hinv.2.2.2.2.2.2.2.2.1 _ (by
                                                                  c0_grind),
                                                                sliceAigWf_evalLit_extend hinv0
                                                                  hinv.2.2.2.2.1 hwfA ρ hlt,
                                                                sliceDenotes_bit (by c0_grind)
                                                                  hlt hdA]
                                                            have hlb_eq :
                                                                g2.evalLit ρ (UInt32.ofBitVec
                                                                  (st.xs.getD
                                                                    (b_off.toNat + st.j.toNat)
                                                                    0#32)) =
                                                                vB.getLsbD st.j.toNat := by
                                                              rw [evalLit_extend_of_lt
                                                                  hinv.2.2.2.2.2.2.1 hgg_s2
                                                                  hb_lt ρ,
                                                                hinv.2.2.2.2.2.2.2.2.1 _ (by
                                                                  c0_grind),
                                                                sliceAigWf_evalLit_extend hinv0
                                                                  hinv.2.2.2.2.1 hwfB ρ hlt,
                                                                sliceDenotes_bit (by c0_grind)
                                                                  hlt hdB]
                                                            have hcin_eq :
                                                                g2.evalLit ρ
                                                                  (UInt32.ofBitVec st.cin) =
                                                                BitVec.carry st.j.toNat vA vB
                                                                  false := by
                                                              rw [evalLit_extend_of_lt
                                                                  hinv.2.2.2.2.2.2.1 hgg_s2
                                                                  hinv.2.2.2.2.2.2.2.2.2.1 ρ,
                                                                hinv.2.2.2.2.2.2.2.2.2.2.1 hlt ρ
                                                                  vA vB hdA hdB]
                                                            rw [hnc_ev ρ, hla_eq, hlb_eq, hcin_eq,
                                                              BitVec.carry_succ]
                                                  · ftactic =>
                                                      have hj1_ge : ¬ st.j.toNat + 1 < w.toNat := by
                                                        have := w.isLt
                                                        have h1 : (st.j + 1#32).toNat =
                                                            st.j.toNat + 1 := by
                                                          rw [BitVec.toNat_add,
                                                            show (1#32 : BitVec 32).toNat = 1 from
                                                              rfl,
                                                            Nat.mod_eq_of_lt (by c0_grind)]
                                                        rw [← h1]; exact hc
                                                      have hlen_s2 := aigInv_aigLen_mono
                                                        hinv.2.2.2.2.2.2.1 hinv2 hgg_s2
                                                      refine ⟨hdr2, g2, aig2, ht2,
                                                        hfr02, hlen02, ho2, aig_le_refl g2,
                                                        by c0_grind, hinv2,
                                                        Nat.lt_of_lt_of_le
                                                          hinv.2.2.2.2.2.2.2.2.2.1 hlen_s2,
                                                        fun hlt1 => False.elim (hj1_ge hlt1), ?_⟩
                                                    fframe)
                            · tactic =>
                                have hge : w.toNat ≤ st.j.toNat := Nat.le_of_not_lt hc
                                have heq : st.j.toNat = w.toNat := by have := hinv.1; c0_grind
                                have hlen_le : hdr.lits_len.toNat ≤ st.hdr.lits_len.toNat := by
                                  have := hdr.lits_cap.isLt
                                  rw [hinv.2.2.1, BitVec.toNat_add, Nat.mod_eq_of_lt (by c0_grind)]
                                  c0_grind
                                have hlen_sum :
                                    st.hdr.lits_len.toNat ≤ hdr.lits_len.toNat + w.toNat := by
                                  rw [hinv.2.2.1, BitVec.toNat_add]; exact Nat.mod_le _ _
                                refine hQ hdr.lits_len st.hdr st.g st.aigW st.htS st.xs ml2
                                  hinv.2.1 hinv.2.2.2.2.1 (heq ▸ hinv.2.2.2.2.2.1)
                                  hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.1
                                  hinv.2.2.2.2.2.2.2.2.1 hlen_le hlen_sum
                                  (fun _ => by rw [hinv.2.1.lits_cap]; c0_grind)
                                  (fun hne => absurd h0 hne) (fun _ _ _ _ _ _ => hinv.2.2.2.1)
                                  ?_ (fun hne => absurd hinv.2.2.2.1 hne) hml2
                                intro _
                                refine ⟨h0, hsA, hsB, hroom', rfl, hinv.2.2.1,
                                  heq ▸ hinv.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
                                intro ρ vA vB hdA hdB
                                rw [sliceDenotes_iff (by have := hinv.2.2.2.2.2.2.2.1; c0_grind)]
                                intro i hi
                                exact hinv.2.2.2.2.2.2.2.2.2.2.2.2 i (heq ▸ hi) ρ vA vB hdA hdB)
                · next hnroom =>
                  intro m1 hm1
                  let hdr1 : BVHdrState :=
                    { hdr with oom := if hdr.oom ≠ 0#32 then hdr.oom else 1#32 }
                  have hoom1 : hdr1.oom = 1#32 := by simp [hdr1, h0]
                  have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_oom _ hdr _
                  sym =>
                    fsteps
                    ftactic =>
                      refine hQ 0xFFFFFFFF#32 hdr1 g aigW htS lits0 m1 hfr1
                        (aig_le_refl g) (Nat.le_add_right _ _) (aigInv_set_oom _ hinv0)
                        rfl (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_add_right _ _) id
                        (fun hne => absurd h0 hne)
                        (fun _ _ _ hr _ _ => False.elim (hnroom ⟨h0, hsA_cap, hr⟩))
                        (fun h0' => absurd h0' (by rw [hoom1]; decide)) (fun _ => rfl) ?_
                    fframe
            · tactic => refine ⟨rfl, fun ⟨_, _, hs⟩ => by simp [hs] at hc⟩
          · tactic => refine ⟨rfl, fun ⟨_, hs, _⟩ => by simp [hs] at hc⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
