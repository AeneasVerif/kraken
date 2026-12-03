/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_assign_cone_vars
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute_kitten
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute_kissat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_cone_refute` (`Cec.Proofs.ConeSat.cec_cone_refute`)

Proves `cec_cone_refute_wp` (`Γ`-parametric `Func.wp` soundness for `cec_cone_refute`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## `cec_cone_refute_wp` -/

/-- WP soundness proof for `cec_cone_refute` against `cecConeRefuteSpec`. -/
public theorem cec_cone_refute_wp (Γ : Env)
    (hAssign : Γ.Has "cec_assign_cone_vars" cecAssignConeVarsSpec)
    (hKitten : Γ.Has "cec_cone_refute_kitten" cecConeRefuteKittenSpec)
    (hKissat : Γ.Has "cec_cone_refute_kissat" cecConeRefuteKissatSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec) :
    ∀ xs m Q X, cecConeRefuteSpec xs m Q X →
      Func.wp Γ cec_cone_refute_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCone, tickLim, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, lits, dimBs, ng, R,
      hcx, haig, hclr, hl2n_len, hlits_len, hdim_cap, hdim_fit, hdim_len,
      hsubw_le, hbuf, hm, hQ⟩
  subst hcx
  have hm_at : (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆ array64 s.new_aig newW ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ array (t := i32) s.lits_buf lits ⋆
      bytesMem s.dimacs_buf dimBs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m := by
    unfold coneSatMem at hm; rw [cecCtxMem_eq_At] at hm; framecalc using hm
  unfold Func.wp cec_cone_refute_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hlhs_eq : lhs = rhs := by simpa using ‹_›
        subst hlhs_eq
        exact hQ true s n2l l2n lits dimBs m rfl hclr hl2n_len hlits_len hdim_len hm
          (fun _ _ => rfl)
    · tactic =>
        exact hQ false s n2l l2n lits dimBs m rfl hclr hl2n_len hlits_len hdim_len hm
          (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        refine wp_join_group (ts := [i32, i32])
          (fun (a, b, ()) ml =>
            ((a = lhs ∧ b = rhs ∧ 2 ≤ lhs.toNat) ∨
             (a = rhs ∧ b = lhs ∧ lhs.toNat < 2)) ∧ m = ml)
          (fun J1 (a, b, ()) ml ⟨hab, hml_eq⟩ => by
            subst hml_eq
            sym =>
              fsteps_nogrp
              · tactic =>
                  exact hQ false s n2l l2n lits dimBs m rfl hclr hl2n_len hlits_len
                    hdim_len hm (fun h => False.elim (Bool.noConfusion h))
              · tactic =>
                  exact hQ false s n2l l2n lits dimBs m rfl hclr hl2n_len hlits_len
                    hdim_len hm (fun h => False.elim (Bool.noConfusion h))
              · tactic =>
                  have ha_ge : 2 ≤ a.toNat := by
                    simp only [show BitVec.toNat (2 : BitVec 32) = 2 from rfl] at *
                    omega
                  have ha_lt : (a >>> 1).toNat < s.new_len.toNat := by
                    have h_nle : ¬ s.new_len.toNat ≤ a.toNat / 2 := by
                      simpa only [Nat.pow_one] using
                        ‹¬ s.new_len.toNat ≤ a.toNat / 2 ^ OfNat.ofNat 1›
                    change (a >>> (1 : Nat)).toNat < s.new_len.toNat
                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
                    omega
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine wp_join_group (ts := [])
                            (fun () ml =>
                              (b.toNat ≥ 2 → (b >>> 1).toNat < s.new_len.toNat) ∧ m = ml)
                            (fun Jb () ml ⟨hb_lt, hml_b⟩ => by
                              subst hml_b
                              sym =>
                                fsteps
                                tactic =>
                                  clear hm_at
                                  c0_call hAssign
                                  dsimp only [vals, Arg.val]
                                  refine ⟨s, newW, n2l, l2n, cone, ng,
                                    (array (t := i32) s.lits_buf lits ⋆
                                      bytesMem s.dimacs_buf dimBs ⋆
                                      cecSubWorkMem s.sub_work
                                        (s.work_end.toNat - s.sub_work.toNat)
                                        (s.kitten_ok != 0#32) s.kissat_hdr
                                        s.kitten_max_v.toNat ⋆ R),
                                    haig, hclr, hl2n_len, hbuf, ha_ge, ha_lt, hb_lt,
                                    (by rw [coneSatMem_eq_coneMapMem] at hm; framecalc using hm),
                                    ?_⟩
                                  intro ok nv n2l1 l2n1 m1 hm1 hinv1 hfail1
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        have hinv1' := hinv1 ‹ok = true›
                                        have hm1_kit :
                                            (coneMapMem s.work_base s newW n2l1 l2n1 cone ⋆
                                            array (t := i32) s.lits_buf lits ⋆
                                            cecSubWorkMem s.sub_work
                                              (s.work_end.toNat - s.sub_work.toNat)
                                              (s.kitten_ok != 0#32) s.kissat_hdr
                                              s.kitten_max_v.toNat ⋆
                                            (bytesMem s.dimacs_buf dimBs ⋆ R)) m1 := by
                                          framecalc using hm1
                                        clear hm1
                                        c0_call hKitten
                                        refine ⟨s, newW, n2l1, l2n1, cone, lits,
                                          (bytesMem s.dimacs_buf dimBs ⋆ R),
                                          hinv1', hlits_len, hm1_kit, ?_⟩
                                        intro refuted1 lits1 m2 hlits1 hm2 hunsat1
                                        dsimp only [vals, Arg.val] at hm2 hunsat1
                                        sym =>
                                          fsteps_nogrp
                                          tactic =>
                                            refine wp_join_group (ts := [.bool])
                                              (fun (refuted2, ()) ml =>
                                                ∃ (s' : CecCtxState) (dimBs' : List UInt8),
                                                  s' = { s with
                                                    kissat_hdr := s'.kissat_hdr,
                                                    kitten_ok := s'.kitten_ok,
                                                    kitten_max_v := s'.kitten_max_v } ∧
                                                  dimBs'.length = s.dimacs_cap.toNat ∧
                                                  (coneSatMem s' newW n2l1 l2n1 cone lits1 dimBs' ⋆
                                                    R) ml ∧
                                                  (refuted2 = true →
                                                    (coneCnf1 newW n2l1 cone (UInt32.ofBitVec a)
                                                      (UInt32.ofBitVec b) nCone.toNat).Unsat))
                                              (fun J2 (refuted2, ()) ml
                                                  ⟨s', dimBs', hs'_eq, hdim'_len, hml2, hunsat2⟩ =>
                                                by
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    have hpm1 : ConePartialMap s.new_len.toNat
                                                        s.new_cap.toNat nv.toNat n2l1 l2n1 :=
                                                      hinv1'.2.2.2.1
                                                    have hpm1' : ConePartialMap s'.new_len.toNat
                                                        s'.new_cap.toNat nv.toNat n2l1 l2n1 := by
                                                      rw [hs'_eq]; exact hpm1
                                                    have hml2_clr : (cecCtxMem s'.work_base s' ⋆
                                                        array (t := i32) s'.node_to_local n2l1 ⋆
                                                        array (t := i32) s'.local_to_node l2n1 ⋆
                                                        (array64 s'.new_aig newW ⋆
                                                          array (t := i32) s'.cone_buf cone ⋆
                                                          array (t := i32) s'.lits_buf lits1 ⋆
                                                          bytesMem s'.dimacs_buf dimBs' ⋆
                                                          cecSubWorkMem s'.sub_work
                                                            (s'.work_end.toNat - s'.sub_work.toNat)
                                                            (s'.kitten_ok != 0#32) s'.kissat_hdr
                                                            s'.kitten_max_v.toNat ⋆ R)) ml := by
                                                      unfold coneSatMem at hml2
                                                      framecalc using hml2
                                                    clear hml2
                                                    c0_call hClear
                                                    have hwb_eq : s'.work_base = s.work_base := by
                                                      rw [hs'_eq]
                                                    rw [hwb_eq] at hml2_clr
                                                    refine ⟨s', n2l1, l2n1, _, hpm1', hml2_clr, ?_⟩
                                                    intro n2l2 m3 hclr2 hm3
                                                    have hl2n1' : l2n1.length =
                                                        s.new_cap.toNat :=
                                                      hpm1.2.1
                                                    have hclr2' :
                                                        LocalClearInv s.new_cap.toNat n2l2 := by
                                                      rwa [← show s'.new_cap = s.new_cap by
                                                        rw [hs'_eq]]
                                                    have hm3_sat :
                                                        (coneSatMem s' newW n2l2 l2n1 cone
                                                          lits1 dimBs' ⋆ R) m3 := by
                                                      dsimp only [vals, Arg.val] at hm3
                                                      unfold coneSatMem
                                                      rw [hwb_eq]
                                                      framecalc using hm3
                                                    sym =>
                                                      fsteps
                                                      tactic =>
                                                        refine hQ refuted2 s' n2l2 l2n1 lits1 dimBs'
                                                          m3 hs'_eq hclr2' hl2n1' hlits1 hdim'_len
                                                          hm3_sat ?_
                                                        intro href ρ
                                                        have hunsat := hunsat2 href
                                                        have haig' : NewAigInv s newW ng := haig
                                                        have hsound := coneCnf1_unsat_sound haig'
                                                          hbuf hinv1' ha_ge hunsat ρ
                                                        rcases hab with
                                                          ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                                                        · exact hsound
                                                        · exact hsound.symm)
                                              (fun J2 hJ2 => by
                                                sym =>
                                                  fsteps
                                                  · tactic =>
                                                      have hr1 : refuted1 = true :=
                                                        ‹refuted1 = true›
                                                      refine ⟨s, dimBs, rfl, hdim_len, ?_,
                                                        fun _ => hunsat1 hr1⟩
                                                      rw [coneSatMem_eq_coneMapMem]
                                                      framecalc using hm2
                                                  · tactic =>
                                                      have hr1 : refuted1 = false :=
                                                        ‹refuted1 = false›
                                                      have hm2_sat : (coneSatMem s newW n2l1 l2n1
                                                          cone lits1 dimBs ⋆ R) m2 := by
                                                        rw [coneSatMem_eq_coneMapMem]
                                                        framecalc using hm2
                                                      clear hm2
                                                      c0_call hKissat
                                                      dsimp only [vals, Arg.val]
                                                      refine ⟨s, newW, n2l1, l2n1, cone, lits1,
                                                        dimBs, R, rfl, hdim_cap, hdim_fit, hdim_len,
                                                        hsubw_le, hinv1', hm2_sat, ?_⟩
                                                      intro ok2 s' dimBs' m3 hs'_eq hdim'_len hm3
                                                        hunsat2
                                                      sym =>
                                                        fsteps
                                                        tactic =>
                                                          exact ⟨s', dimBs', hs'_eq, hdim'_len, hm3,
                                                            hunsat2⟩)
                                    · tactic =>
                                        obtain ⟨hclr1, hl2n1⟩ := hfail1 ‹ok = false›
                                        have hm1_sat :
                                            (coneSatMem s newW n2l1 l2n1 cone lits dimBs ⋆
                                              R) m1 := by
                                          rw [coneSatMem_eq_coneMapMem]
                                          framecalc using hm1
                                        exact hQ false s n2l1 l2n1 lits dimBs m1 rfl hclr1 hl2n1
                                          hlits_len hdim_len hm1_sat
                                          (fun h => False.elim (Bool.noConfusion h)))
                            (fun Jb hJb => by
                              sym =>
                                fsteps
                                · tactic =>
                                    exact hQ false s n2l l2n lits dimBs m rfl hclr hl2n_len
                                      hlits_len hdim_len hm
                                      (fun h => False.elim (Bool.noConfusion h))
                                · tactic =>
                                    refine ⟨fun _ => by
                                      have h_nle : ¬ s.new_len.toNat ≤ b.toNat / 2 := by
                                        simpa only [Nat.pow_one] using
                                          ‹¬ s.new_len.toNat ≤ b.toNat / 2 ^ OfNat.ofNat 1›
                                      change (b >>> (1 : Nat)).toNat < s.new_len.toNat
                                      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                                        Nat.pow_one]
                                      omega, rfl⟩
                                · tactic =>
                                    refine ⟨fun hb2 => by exfalso; bv_omega, rfl⟩))
          (fun J1 hJ1 => by
            sym =>
              fsteps
              · tactic =>
                  refine ⟨Or.inr ⟨rfl, rfl, by bv_omega⟩, rfl⟩
              · tactic =>
                  refine ⟨Or.inl ⟨rfl, rfl, by bv_omega⟩, rfl⟩)

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
