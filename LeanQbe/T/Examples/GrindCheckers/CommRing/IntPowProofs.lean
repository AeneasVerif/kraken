/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntPowStepProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.IntPowProofs`: Profile B Exponentiation WP Proof

Proves `crp_int_op_pow_wp` (`<= std3`, `0` sorry), delegating the post-initialization
`exp == 0` and `while (e > 0)` binary-exponentiation loop/exit to `intRpnKit` (`RpnEvalStepKit`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-- `crp_int_op_pow` satisfies `intOpPowSpec`. -/
public theorem crp_int_op_pow_wp (Γ : Env)
    (hPowStep : Γ.Has "crp_int_pow_step" intPowStepSpec) :
    ∀ xs m Q X, intOpPowSpec xs m Q X → Func.wp Γ crp_int_op_pow_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (exp : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hwf, hideal, hQ⟩
  have hm0 : IntRpnMemWf unit.toNat
      ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩ :=
    (intRpnKit.splitHdr hm).2.1
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, _, hu58, Rhdr, hsepH, hreH⟩ := intWorkMem_split_hdr hm
  clear hm
  have hspLe0 : (hdr[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact hwf.2.2.2.2.2.2.1
  unfold Func.wp crp_int_op_pow_body; dsimp only
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem
          (hreH hdr mem hhL hsepH) (fun h => absurd rfl h)
    · tactic =>
        exact hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem
          (hreH hdr mem hhL hsepH) (fun h => absurd rfl h)
    · tactic =>
        rename_i hcSp
        have hcFit := hc
        have hwm0 := hreH hdr mem hhL hsepH
        clear hsepH hreH
        have hspEq0 : hdr[2]'(by omega) = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr (by omega) rfl
        have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
          rw [hspEq0] at hcSp; change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp; omega
        have httEq0 : hdr[1]'(by omega) = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr (by omega) rfl
        have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
          rw [httEq0] at hcFit; change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcFit; omega
        generalize httV : hdr[1]'(by omega) = ttop at httEq0 ⊢
        have httLtT : ttop.toNat < tmon.length := by rw [httEq0]; omega
        have httLtC : ttop.toNat < tcoef.length := by rw [httEq0]; omega
        obtain ⟨_, _, _, _, _, _, _, Rhtmc, hsepHTMC, hreHTMC⟩ := intWorkMem_split_htmc hwm0
        clear hwm0 hcFit hc httV
        dsimp only [intPtrTmon, intPtrTcoef, intPtrPool] at hsepHTMC; dsimp only
        generalize hpTC : work + 2048 * 8 + 3 * unit * 8 + unit * 8 = pTC at hsepHTMC ⊢
        generalize hpTM : work + 2048 * 8 + 3 * unit * 8 = pTM at hsepHTMC ⊢
        have hre' : ∀ hdr' tmon' tcoef' m', hdr'.length = 2048 → tmon'.length = unit.toNat →
            tcoef'.length = unit.toNat →
            (array64 work hdr' ⋆ array64 pTM tmon' ⋆ array64 pTC tcoef' ⋆ Rhtmc) m' →
            (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool bnA
              bnB bnOut ⋆ R) m' := fun h' tm' tc' m' hh' ht' hc' hm' =>
          hreHTMC h' tm' tc' m' hh' ht' hc' (by
            dsimp only [intPtrTmon, intPtrTcoef, intPtrPool]; rw [hpTC, hpTM]; exact hm')
        clear hreHTMC hpTM hpTC
        sym =>
          fsteps_nogrp
          · -- exp == 0
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ m4 pkH4 hpkH4 _ hm4
              have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by rw [hpkM, httEq0]
              have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat 3#64 := by rw [hpkC, httEq0]
              have hpkH1' : pkH1 = hdr.set 1 (hdr.getD 1 0#64 + 1#64) := by rw [hpkH1, httEq0]
              have hpkH4' : pkH4 = ((pkH1.set (64 + ((hdr.getD 2 0#64).toNat - 1))
                  (hdr.getD 1 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
                  (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
                rw [hpkH4, hpkH3, hpkH2, hspEq0, httEq0,
                  show (hdr.getD 2 0#64).toNat + 63 = 64 + ((hdr.getD 2 0#64).toNat - 1) by omega,
                  show (hdr.getD 2 0#64).toNat + 127 = 128 + ((hdr.getD 2 0#64).toNat - 1) by omega,
                  show (hdr.getD 2 0#64).toNat + 191 = 192 + ((hdr.getD 2 0#64).toNat - 1) by omega]
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                int_op_pow_init_one hhL hpL htmL htcL hbpL hwf hideal rfl httLt hu58
                  hpkM' hpkC' hpkH1'
              have hwm4 := hre' pkH4 pkM pkC m4 (by rw [hpkH4', hpkH1']; simp [hhL])
                (by rw [hpkM']; simp [htmL]) (by rw [hpkC']; simp [htcL]) (by framecalc using hm4)
              have hm1 : IntRpnMemWf unit.toNat
                  ⟨pool, pkM, pkC, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩ :=
                (intRpnKit.splitHdr hwm4).2.1
              have hpost := intRpnKit.op_pow_exp0_finish (exp := exp) hhL hm0 hm1 hwf
                ((intRpnKit_ideal_iff _ _).mpr hideal) hwf1
                ((intRpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 (by rw [hc]; rfl) h1Bnd
                (fun ⟨α, inst⟩ ctx => @honeDen α inst ctx) hpkH1' hpkH4'
              exact hQ 1#64 pkH4 pool pkM pkC tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut m4 hwm4
                fun _ => ⟨hpost.1, hpost.2.1, (intRpnKit_ideal_iff _ _).mp hpost.2.2.1,
                  hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
                  fun {α : Type} [inst : CommRing α] ctx => hpost.2.2.2.2.2.2.2 ⟨α, inst⟩ ctx⟩
          · -- exp > 0: delegate loop + exit to `intRpnKit.op_pow_loop_wp`
            tactic =>
              rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ m5 pkH5 hpkH5 _ hm5
              have hexpPos : 0 < exp.toNat := by
                have : exp.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz); omega
              have h63 : (hdr[2]'(by omega)).toNat + 63 =
                  64 + ((hdr.getD 2 0#64).toNat - 1) := by rw [hspEq0]; omega
              have h127 : (hdr[2]'(by omega)).toNat + 127 =
                  128 + ((hdr.getD 2 0#64).toNat - 1) := by rw [hspEq0]; omega
              have h191 : (hdr[2]'(by omega)).toNat + 191 =
                  192 + ((hdr.getD 2 0#64).toNat - 1) := by rw [hspEq0]; omega
              generalize hcbV : hdr[(hdr[2]'(by omega)).toNat + 63]'(by omega) = curB at ⊢
              generalize hclV : hdr[(hdr[2]'(by omega)).toNat + 127]'(by omega) = curL at ⊢
              generalize haidV : hdr[(hdr[2]'(by omega)).toNat + 191]'(by omega) = aid at ⊢
              generalize hspV : hdr[2]'(by omega) = sp at ⊢
              have hspEq : sp = hdr.getD 2 0#64 := hspV.symm.trans hspEq0
              have hcbEq : curB = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hcbV.symm.trans (bv64_getElem_getD0 hdr (by omega) h63)
              have hclEq : curL = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                hclV.symm.trans (bv64_getElem_getD0 hdr (by omega) h127)
              have haidEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
                haidV.symm.trans (bv64_getElem_getD0 hdr (by omega) h191)
              have hpkH5' : pkH5 = (((pkH1.set 10 ttop).set 11 1#64).set 12 curB).set 13 curL := by
                rw [hpkH5, hpkH4, hpkH3, hpkH2, hcbV, hclV]
              obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
                int_op_pow_init_one hhL hpL htmL htcL hbpL hwf hideal httEq0
                  (by rw [httEq0]; exact httLt) hu58 hpkM hpkC hpkH1
              have hwm5 := hre' pkH5 pkM pkC m5 (by rw [hpkH5', hpkH1]; simp [hhL])
                (by rw [hpkM]; simp [htmL]) (by rw [hpkC]; simp [htcL]) (by framecalc using hm5)
              exact intRpnKit.op_pow_loop_wp "crp_int_pow_step" Γ (int_has_powStep hPowStep)
                work unit exp ttop curB curL aid sp hdr pkH1 pkH5
                ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩
                ⟨pool, pkM, pkC, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩ R m5 Q X
                hhL hm0 hwf ((intRpnKit_ideal_iff _ _).mpr hideal) hwm5
                hwf1 ((intRpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 hexpPos
                hspEq httEq0 hcbEq hclEq haidEq h1Bnd
                (fun ⟨α, inst⟩ ctx => @honeDen α inst ctx) hpkH1 hpkH5'
                fun r hdr' st' m' hm' hpost =>
                  hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2
                    st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr =>
                      let hp := hpost hr
                      ⟨hp.1, hp.2.1, (intRpnKit_ideal_iff _ _).mp hp.2.2.1, hp.2.2.2.1,
                        hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
                        fun {α : Type} [inst : CommRing α] ctx => hp.2.2.2.2.2.2.2 ⟨α, inst⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
