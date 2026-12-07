/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_extract
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_extract` (`Proofs.OpsCore.bv_blast_extract`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

attribute [local framecalc] bvHdrMem_eq_bytes

private def extractLoopInv (a_off aw start len : BitVec 32) (hdr0 : BVHdrState)
    (litsPool0 : List (BitVec 32)) : (BitVec 32 × List (BitVec 32)) → Prop :=
  fun (j, xs) =>
    j.toNat ≤ len.toNat ∧
    xs.length = litsPool0.length ∧
    (∀ i < hdr0.lits_len.toNat, xs.getD i 0#32 = litsPool0.getD i 0#32) ∧
    (∀ i < j.toNat, xs.getD (hdr0.lits_len.toNat + i) 0#32 =
      if start.toNat + i < aw.toNat then
        litsPool0.getD (a_off.toNat + (start.toNat + i)) 0#32
      else 0#32)

private theorem extractLoopInv_step {a_off aw start len j : BitVec 32} {hdr0 : BVHdrState}
    {litsPool0 xs : List (BitVec 32)}
    (hinv : extractLoopInv a_off aw start len hdr0 litsPool0 (j, xs)) (hj : j.toNat < len.toNat)
    (hi_out : hdr0.lits_len.toNat + j.toNat < xs.length) :
    let v := if start.toNat + j.toNat < aw.toNat then
        litsPool0.getD (a_off.toNat + (start.toNat + j.toNat)) 0#32 else 0#32
    (j + 1#32).toNat = j.toNat + 1 ∧
      extractLoopInv a_off aw start len hdr0 litsPool0
        (j + 1#32, xs.set (hdr0.lits_len.toNat + j.toNat) v) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    have := len.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hj1, by omega, by simp [hinv.2.1], ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by omega)]; exact hinv.2.2.1 i hi
  · intro i hi
    by_cases hie : i = j.toNat
    · subst hie; rw [list_getD_set_self xs 0#32 _ hi_out]
    · rw [list_getD_set_ne (by omega)]
      exact hinv.2.2.2 i (by rw [hj1] at hi; omega)

/-- WP soundness proof for `bv_blast_extract` against `bvBlastExtractSpec`. -/
public theorem bv_blast_extract_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastExtractSpec xs m Q X →
      Func.wp Γ bv_blast_extract_body xs m Q X := by
  rintro ⟨h, a_off, aw, start, len, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hcap, hQ⟩
  refine wp_join_group
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off aw = true))
    (fun _ ⟨⟩ ml ⟨hml, hfail⟩ => by
      subst hml
      dsimp only [Blocks.get_here]
      sym =>
        fsteps
        ftactic =>
          let hdr' : BVHdrState := { hdr with oom := 1#32 }
          have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
          exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
            (fun _ => by simp [hdr'])
            (fun h0 hex _ => False.elim (hfail ⟨h0, (Bool.and_eq_true _ _ ▸ hex).1⟩))
            (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => ⟨rfl, rfl, rfl⟩)
            (by framecalc))
    (fun J hJ => by
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, fun ⟨h0, _⟩ => by bv_omega⟩
        · ftactic =>
            have h0 : hdr.oom = 0#32 := by bv_omega
            c0_hcall hSliceOk
            · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R, ops_sep_assoc_r hm, ?_⟩
              dsimp only [Arg.val]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsok : sliceBoundsOk hdr a_off aw = true := by assumption
                    obtain ⟨hs_cap, _, hs_sum⟩ := sliceBoundsOk_sum hsok
                    refine wp_join_group
                      (fun _ ml => ml = m ∧ extractValidOk hdr a_off aw len = true)
                      (fun _ ⟨⟩ ml ⟨hml, hext⟩ => by
                        subst hml
                        dsimp only [Blocks.get_here]
                        c0_hcall hLitsAlloc
                        · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R,
                              ops_sep_assoc_r hm, ?_⟩
                          dsimp only [Arg.val]
                          split
                          · next hroom =>
                            intro m1 hm1
                            obtain ⟨_, _, hroom'⟩ := hroom
                            let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + len }
                            have hm1' : (bvHdrMem h hdr1 ⋆
                                array (t := i32) hdr1.lits_ptr litsPool ⋆ R) m1 :=
                              ops_sep_assoc_l hm1
                            clear hm1
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hfr : hdr.BlastFrame hdr1 := Modifies.set_lits_len _ hdr _
                                refine wp_while_record
                                  (ts := [i32])
                                  (proj := fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
                                  (μ := fun st => len.toNat - st.1.toNat)
                                  (Inv := extractLoopInv a_off aw start len hdr litsPool)
                                  (MemPred := fun st =>
                                    bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr st.2)
                                  (R := R)
                                  (fun Jw hJw => by
                                    have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                                    try simp only
                                    exact hJw (0#32, litsPool) m1
                                      ⟨by omega, rfl, fun _ _ => rfl, fun i hi => by omega⟩ hm1')
                                  (fun Jw ⟨j, xs⟩ ml2 hinv hml hrec => by
                                    dsimp only [Blocks.get_here] at *
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hlt : j.toNat < len.toNat := by bv_omega
                                          have hwrap_o : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                                            have := hdr.lits_cap.isLt; omega
                                          have hi_o : hdr.lits_len.toNat + j.toNat < xs.length := by
                                            have := hinv.2.1; omega
                                          have hpos_v :
                                              (BitVec.setWidth 64 start +
                                                BitVec.setWidth 64 j).toNat =
                                              start.toNat + j.toNat := by
                                            have h1 := start.isLt; have h2 := j.isLt
                                            simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
                                              Nat.mod_eq_of_lt (by omega : start.toNat < 2 ^ 64),
                                              Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64),
                                              Nat.mod_eq_of_lt
                                                (by omega : start.toNat + j.toNat < 2 ^ 64)]
                                          let vj : BitVec 32 :=
                                            if start.toNat + j.toNat < aw.toNat then
                                              litsPool.getD (a_off.toNat + (start.toNat + j.toNat))
                                                0#32
                                            else 0#32
                                          let xs' := xs.set (hdr.lits_len.toNat + j.toNat) vj
                                          refine wp_join0 (fun ml' =>
                                              (bvHdrMem h hdr1 ⋆
                                                array (t := i32) hdr1.lits_ptr xs' ⋆ R) ml')
                                            (fun _ ml' hm' => by
                                              dsimp only [Blocks.get_here]
                                              obtain ⟨hj1, hinv'⟩ :=
                                                extractLoopInv_step hinv hlt hi_o
                                              exact hrec (j + 1#32, xs') ml' (by rw [hj1]; omega)
                                                hinv' hm')
                                            (fun Js1 hJs1 => by
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hlt_aw :
                                                        start.toNat + j.toNat < aw.toNat := by
                                                      rw [← hpos_v]; exact hc
                                                    have hpos32 : (BitVec.setWidth 64 start +
                                                        BitVec.setWidth 64 j).toNat < 2 ^ 32 := by
                                                      have := aw.isLt; omega
                                                    have hwa :
                                                        a_off.toNat + (BitVec.setWidth 64 start +
                                                          BitVec.setWidth 64 j).toNat < 2 ^ 32 := by
                                                      have := hdr.lits_len.isLt; omega
                                                    have hia :
                                                        a_off.toNat + (BitVec.setWidth 64 start +
                                                          BitVec.setWidth 64 j).toNat <
                                                          xs.length := by
                                                      have := hinv.2.1; omega
                                                    have hpos32_eq :
                                                        (BitVec.setWidth 32
                                                          (BitVec.setWidth 64 start +
                                                            BitVec.setWidth 64 j)).toNat =
                                                        start.toNat + j.toNat := by
                                                      rw [BitVec.toNat_setWidth, hpos_v,
                                                        Nat.mod_eq_of_lt (by omega)]
                                                    have ha_idx :
                                                        (a_off + BitVec.setWidth 32
                                                          (BitVec.setWidth 64 start +
                                                            BitVec.setWidth 64 j)).toNat =
                                                        a_off.toNat + (start.toNat + j.toNat) := by
                                                      rw [BitVec.toNat_add, hpos32_eq,
                                                        Nat.mod_eq_of_lt
                                                          (by rw [← hpos_v]; exact hwa)]
                                                    have ha_lt :
                                                        (a_off + BitVec.setWidth 32
                                                          (BitVec.setWidth 64 start +
                                                            BitVec.setWidth 64 j)).toNat <
                                                          xs.length := by
                                                      rw [ha_idx, ← hpos_v]; exact hia
                                                    have ho_lt :
                                                        (hdr.lits_len + j).toNat < xs.length := by
                                                      rw [BitVec.toNat_add,
                                                        Nat.mod_eq_of_lt hwrap_o]
                                                      exact hi_o
                                                    sym =>
                                                      fsteps
                                                      ftactic =>
                                                        have ho_idx :
                                                            (hdr.lits_len + j).toNat =
                                                              hdr.lits_len.toNat + j.toNat := by
                                                          rw [BitVec.toNat_add,
                                                            Nat.mod_eq_of_lt hwrap_o]
                                                        subst_vars
                                                        try simp only [Prod.snd]
                                                        rw [ho_idx] at *
                                                        rw [ops_list_getElem_eq_getD xs 0#32
                                                          ha_lt ha_idx] at *
                                                        have hidx_lt : a_off.toNat +
                                                            (start.toNat + j.toNat) <
                                                            hdr.lits_len.toNat := by omega
                                                        rw [hinv.2.2.1 _ hidx_lt] at *
                                                        have hget_vj : litsPool.getD
                                                            (a_off.toNat + (start.toNat + j.toNat))
                                                            0#32 = vj := by
                                                          simp [vj, hlt_aw]
                                                        rw [hget_vj] at *
                                                        framecalc
                                                · ftactic =>
                                                    have hge_aw :
                                                        ¬ start.toNat + j.toNat < aw.toNat := by
                                                      rw [← hpos_v]; exact hc
                                                    have ho_lt :
                                                        (hdr.lits_len + j).toNat < xs.length := by
                                                      rw [BitVec.toNat_add,
                                                        Nat.mod_eq_of_lt hwrap_o]
                                                      exact hi_o
                                                    sym =>
                                                      fsteps
                                                      ftactic =>
                                                        have ho_idx :
                                                            (hdr.lits_len + j).toNat =
                                                              hdr.lits_len.toNat + j.toNat := by
                                                          rw [BitVec.toNat_add,
                                                            Nat.mod_eq_of_lt hwrap_o]
                                                        subst_vars
                                                        try simp only [Prod.snd]
                                                        have hveq : (0 : BitVec 32) = vj := by
                                                          simp [vj, hge_aw]
                                                        rw [ho_idx, hveq] at *
                                                        framecalc)
                                      · ftactic =>
                                          have hge : len.toNat ≤ j.toNat := by bv_omega
                                          have heq : j.toNat = len.toNat := by have := hinv.1; omega
                                          refine hQ hdr.lits_len hdr1 xs ml2 hfr rfl hinv.2.1
                                            hinv.2.2.1 (fun hne => absurd h0 hne)
                                            (fun _ _ _ => h0) ?_ (fun hne => absurd h0 hne) hml
                                          intro _
                                          refine ⟨h0, hext, hroom', rfl, rfl, fun k hk => ?_⟩
                                          exact hinv.2.2.2 k (heq ▸ hk))
                          · next hnroom =>
                            intro m1 hm1
                            let hdr1 : BVHdrState :=
                              { hdr with oom := if hdr.oom ≠ 0#32 then hdr.oom else 1#32 }
                            have hoom1 : hdr1.oom = 1#32 := by simp [hdr1, h0]
                            have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_oom _ hdr _
                            sym =>
                              fsteps
                              ftactic =>
                                exact hQ 0xFFFFFFFF#32 hdr1 litsPool m1 hfr1 rfl rfl
                                  (fun _ _ => rfl)
                                  (fun hne => absurd h0 hne)
                                  (fun _ _ hr => False.elim (hnroom ⟨h0, hs_cap, hr⟩))
                                  (fun h0' => absurd h0' (by rw [hoom1]; decide))
                                  (fun _ => ⟨rfl, rfl, rfl⟩) (ops_sep_assoc_l hm1))
                      (fun J2 hJ2 => by
                        sym =>
                          fsteps
                          · ftactic =>
                              have hlen_pos : 0 < len.toNat := by bv_omega
                              let hdr' : BVHdrState := { hdr with oom := 1#32 }
                              have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
                              have hne_ex : extractValidOk hdr a_off aw len = false := by
                                simp only [extractValidOk, hsok, Bool.true_and,
                                  decide_eq_false_iff_not]
                                intro hcon; exact hcon hlen_pos hc
                              exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
                                (fun hne => absurd h0 hne)
                                (fun _ hex _ => by rw [hne_ex] at hex; cases hex)
                                (fun h0' => False.elim (by simp [hdr'] at h0'))
                                (fun _ => ⟨rfl, rfl, rfl⟩) (by framecalc)
                          · ftactic =>
                              have hext : extractValidOk hdr a_off aw len = true := by
                                simp only [extractValidOk, hsok, Bool.true_and,
                                  decide_eq_true_eq]
                                exact fun _ => hc
                              exact ⟨rfl, hext⟩
                          · ftactic =>
                              have hext : extractValidOk hdr a_off aw len = true := by
                                simp only [extractValidOk, hsok, Bool.true_and, decide_eq_true_eq]
                                intro hpos; exfalso; exact hc (by bv_omega)
                              exact ⟨rfl, hext⟩)
                · ftactic => exact ⟨rfl, fun ⟨_, hs⟩ => by simp_all⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
