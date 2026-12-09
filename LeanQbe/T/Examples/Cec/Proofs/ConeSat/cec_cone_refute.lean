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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# WP Soundness Proof for `cec_cone_refute` (`Cec.Proofs.ConeSat.cec_cone_refute`)

Proves `cec_cone_refute_wp` (`Γ`-parametric `Func.wp` soundness for `cec_cone_refute`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

private def crOuterRest (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (dimBs : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
  array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
  array (t := i32) s.lits_buf lits ⋆ bytesMem s.dimacs_buf dimBs ⋆
  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
    (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R

private theorem cr_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem cr_unpack_ctx {s : CecCtxState} {newW : List (BitVec 64)}
    {n2l l2n cone lits : List (BitVec 32)} {dimBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (coneSatMem s newW n2l l2n cone lits dimBs ⋆ R) m) :
    (Eq ((toCecCtx s).toBytes.At s.work_base) ⋆
      crOuterRest s newW n2l l2n cone lits dimBs R) m := by
  unfold coneSatMem at hm; rw [cecCtxMem_eq_At] at hm
  unfold crOuterRest; exact cr_sep_of_eq hm (by ac_rfl)

private theorem cr_ge2_of_not_lt {a : BitVec 32} (h : ¬ a.toNat < (2 : BitVec 32).toNat) :
    2 ≤ a.toNat := Nat.le_of_not_lt h

private theorem cr_lt2_of_lt {a : BitVec 32} (h : a.toNat < (2 : BitVec 32).toNat) :
    a.toNat < 2 := h

private theorem cr_ushr1_lt {x n : BitVec 32} (h : ¬ n.toNat ≤ x.toNat / 2 ^ OfNat.ofNat 1) :
    (x >>> 1).toNat < n.toNat := by
  simp only [Nat.pow_one] at h
  change (x >>> (1 : Nat)).toNat < n.toNat
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  exact Nat.lt_of_not_le h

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
  have hm_at := cr_unpack_ctx hm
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
    · fjoin (fun (a, b, ()) ml =>
        ((a = lhs ∧ b = rhs ∧ 2 ≤ lhs.toNat) ∨
         (a = rhs ∧ b = lhs ∧ lhs.toNat < 2)) ∧ m = ml)
      · tactic =>
            rename_i a b ml hab hml_eq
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
                  have ha_ge : 2 ≤ a.toNat := cr_ge2_of_not_lt ‹_›
                  have ha_lt : (a >>> 1).toNat < s.new_len.toNat := cr_ushr1_lt ‹_›
                  sym =>
                    fsteps_nogrp
                    fjoin0 (fun (ml : Mem 64) =>
                      (b.toNat ≥ 2 → (b >>> 1).toNat < s.new_len.toNat) ∧ m = ml)
                    · tactic =>
                          rename_i _Jb ml hb_lt hml_b
                          symm at hml_b; subst hml_b
                          sym =>
                            fsteps
                            tactic =>
                              clear hm_at
                              refine LeanQbe.T.wp_call_of_spec _ _ (hAssign _ _ _ _ ?_)
                              dsimp only [vals, Arg.val]
                              refine ⟨s, newW, n2l, l2n, cone, ng,
                                (array (t := i32) s.lits_buf lits ⋆
                                  bytesMem s.dimacs_buf dimBs ⋆
                                  cecSubWorkMem s.sub_work
                                    (s.work_end.toNat - s.sub_work.toNat)
                                    (s.kitten_ok != 0#32) s.kissat_hdr
                                    s.kitten_max_v.toNat ⋆ R),
                                haig, hclr, hl2n_len, hbuf, ha_ge, ha_lt, hb_lt,
                                (by
                                  rw [coneSatMem_eq_coneMapMem] at hm
                                  exact cr_sep_of_eq hm (by ac_rfl)),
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
                                        (bytesMem s.dimacs_buf dimBs ⋆ R)) m1 :=
                                      cr_sep_of_eq hm1 (by ac_rfl)
                                    clear hm1
                                    refine LeanQbe.T.wp_call_of_spec _ _ (hKitten _ _ _ _ ?_)
                                    dsimp only [vals, Arg.val]
                                    refine ⟨s, newW, n2l1, l2n1, cone, lits,
                                      (bytesMem s.dimacs_buf dimBs ⋆ R),
                                      hinv1', hlits_len, hm1_kit, ?_⟩
                                    intro refuted1 lits1 m2 hlits1 hm2 hunsat1
                                    sym =>
                                      fsteps_nogrp
                                      fjoin (fun (refuted2, ()) ml =>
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
                                      · tactic =>
                                            rename_i _J2 refuted2 ml s' dimBs' hs'_eq hdim'_len hml2
                                              hunsat2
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
                                                  exact cr_sep_of_eq hml2 (by ac_rfl)
                                                clear hml2
                                                refine LeanQbe.T.wp_call_of_spec _ _
                                                  (hClear _ _ _ _ ?_)
                                                dsimp only [vals, Arg.val]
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
                                                  unfold coneSatMem
                                                  rw [hwb_eq]
                                                  exact cr_sep_of_eq hm3 (by ac_rfl)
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
                                                    · exact hsound.symm
                                      · fsteps
                                        · tactic =>
                                            have hr1 : refuted1 = true :=
                                              ‹refuted1 = true›
                                            refine ⟨s, dimBs, rfl, hdim_len, ?_,
                                              fun _ => hunsat1 hr1⟩
                                            rw [coneSatMem_eq_coneMapMem]
                                            exact cr_sep_of_eq hm2 (by ac_rfl)
                                        · tactic =>
                                            have hr1 : refuted1 = false :=
                                              ‹refuted1 = false›
                                            have hm2_sat : (coneSatMem s newW n2l1 l2n1
                                                cone lits1 dimBs ⋆ R) m2 := by
                                              rw [coneSatMem_eq_coneMapMem]
                                              exact cr_sep_of_eq hm2 (by ac_rfl)
                                            clear hm2
                                            refine LeanQbe.T.wp_call_of_spec _ _
                                              (hKissat _ _ _ _ ?_)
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
                                                  hunsat2⟩
                                · tactic =>
                                    obtain ⟨hclr1, hl2n1⟩ := hfail1 ‹ok = false›
                                    have hm1_sat :
                                        (coneSatMem s newW n2l1 l2n1 cone lits dimBs ⋆
                                          R) m1 := by
                                      rw [coneSatMem_eq_coneMapMem]
                                      exact cr_sep_of_eq hm1 (by ac_rfl)
                                    exact hQ false s n2l1 l2n1 lits dimBs m1 rfl hclr1 hl2n1
                                      hlits_len hdim_len hm1_sat
                                      (fun h => False.elim (Bool.noConfusion h))
                    · fsteps
                      · tactic =>
                          exact hQ false s n2l l2n lits dimBs m rfl hclr hl2n_len
                            hlits_len hdim_len hm
                            (fun h => False.elim (Bool.noConfusion h))
                      · tactic =>
                          exact ⟨fun _ => cr_ushr1_lt ‹_›, rfl⟩
                      · tactic =>
                          exact ⟨fun hb2 =>
                            False.elim (‹¬ (2 : BitVec 32).toNat ≤ b.toNat› hb2), rfl⟩
      · fsteps
        · tactic =>
            exact ⟨Or.inr ⟨rfl, rfl, cr_lt2_of_lt ‹_›⟩, rfl⟩
        · tactic =>
            exact ⟨Or.inl ⟨rfl, rfl, cr_ge2_of_not_lt ‹_›⟩, rfl⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
