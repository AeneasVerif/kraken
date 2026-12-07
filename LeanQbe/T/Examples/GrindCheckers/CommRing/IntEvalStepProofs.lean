/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalOp26Proofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntEvalStepProofs`: Profile B Cert Opcodes & `crp_int_eval_step_wp`

Proves `crp_int_eval_step_wp` (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

private theorem int_eval_op78_finish {unit : Nat} {hdr pool tmon tcoef bnPool pk4 : List
    (BitVec 64)}
    {b l : BitVec 64} (hhL : hdr.length = 2048) (hpL : pool.length = 3 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit) (hbpL : bnPool.length = 4 * unit)
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hideal : IntIdealSound hdr pool tmon tcoef bnPool) (hspLt : (hdr.getD 2 0#64).toNat < 64)
    (hbnd : b.toNat + l.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hzero : ∀ {α : Type} [CommRing α] (ctx : Context α),
      (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
      polyDenB ctx pool bnPool (polySlice tmon tcoef b.toNat l.toNat) = 0)
    (hpk4 : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat) b).set
      (128 + (hdr.getD 2 0#64).toNat) l).set (192 + (hdr.getD 2 0#64).toNat) 1#64).set
      2 (hdr.getD 2 0#64 + 1#64)) :
    IntStateWf unit pk4 pool tmon tcoef bnPool ∧ IntIdealSound pk4 pool tmon tcoef bnPool ∧
    IntExtends hdr pool tmon tcoef bnPool pk4 pool tmon tcoef bnPool := by
  have hpost := int_eval_push_post (mtop' := hdr.getD 0 0#64) (ttop' := hdr.getD 1 0#64)
    (hdr' := pk4) (base' := b) (len' := l) (id' := 1#64) hhL hpL hpL htmL htmL htcL htcL hbpL
    hwf hideal hspLt (Nat.le_refl _) hwf.2.1 rfl (Nat.le_refl _) hwf.2.2.2.2.2.1 rfl rfl
    hwf.2.2.2.2.2.2.2.2.2.1 hbnd (Or.inr rfl) (fun ctx hh _ => hzero ctx hh)
    (by rw [int_set_self_noop hdr 0 (by omega), int_set_self_noop hdr 1 (by omega), hpk4])
  exact ⟨hpost.1, hpost.2.1, hpost.2.2.1⟩

private structure EvalCertCtx (work unit w allow_cert : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R Rhdr : Mem 64 → Prop) (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hfail : Q (0#64, ()) mem
  hreH : ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rhdr) m' →
    (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m'
  hQ : IntEvalStepQ work unit w allow_cert hdr pool tmon tcoef bnPool R Q

private theorem eval_step_cert_wp (Γ : Env) (work unit w allow_cert : BitVec 64)
    (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopGe7 : 7 ≤ (w &&& 255#64).toNat)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem hm
      (fun h => absurd rfl h)
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, _, _, Rhdr, hsepH, hreH⟩ := intWorkMem_split_hdr hm
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.2.2.1
  have hnhLe : (hdr.getD 3 0#64).toNat ≤ 256 := hwf.2.2.2.2.2.2.2.1
  have hnsLe : (hdr.getD 4 0#64).toNat ≤ 512 := hwf.2.2.2.2.2.2.2.2.1
  have hctx : EvalCertCtx work unit w allow_cert hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut R Rhdr mem Q :=
    ⟨hpL, htmL, htcL, hbpL, hwf, hideal, hfail, hreH, hQ⟩
  clear hm hpL htmL htcL hbpL hwf hideal hfail hreH hQ
  have hspAdd : ∀ c (sp : BitVec 64), c < 2000 → sp.toNat < 64 →
      ((BitVec.ofNat 64 c + sp) * 8#64).toNat / 8 = c + sp.toNat := fun c sp hc hsp => by
    rw [bv64_add_mul8_div8 _ sp (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haAdd : ∀ c (a : BitVec 64), c < 2000 → a.toNat < 512 →
      ((BitVec.ofNat 64 c + a) * 8#64).toNat / 8 = c + a.toNat := fun c a hc ha => by
    rw [bv64_add_mul8_div8 _ a (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp crp_int_eval_step_body
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep
    · fsteps_nogrp
      tactic => exact hctx.hfail
    · tactic =>
        have hallowNe : allow_cert ≠ 0#64 := hc
        clear hopGe7 hc
        sym =>
                        fstep; fstep
                        · -- op == 7 (PUSH_HYP)
                          fsteps_nogrp
                          · tactic => exact hctx.hfail
                          · tactic => exact hctx.hfail
                          · ftactic =>
                              rename_i _ hcSp; have hcArg := hc
                              have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                                rw [bv64_getElem_getD0 hdr (by omega : 16 / 8 < hdr.length) rfl]
                                  at hcSp
                                change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                              have hargLt : (w >>> (8 : Nat)).toNat <
                                  (hdr.getD 3 0#64).toNat := by
                                rw [bv64_getElem_getD0 hdr (by omega : 24 / 8 < hdr.length) rfl]
                                  at hcArg
                                change ¬(hdr.getD 3 0#64).toNat ≤ (w >>> (8 : Nat)).toNat
                                  at hcArg; omega
                              generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                              have hsEq : sp = hdr.getD 2 0#64 :=
                                hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                              have hsB := hspAdd 64 sp (by omega) (by rw [hsEq]; exact hspLt)
                              have hsL := hspAdd 128 sp (by omega) (by rw [hsEq]; exact hspLt)
                              have hsI := hspAdd 192 sp (by omega) (by rw [hsEq]; exact hspLt)
                              have haB := haAdd 256 (w >>> (8 : Nat)) (by omega) (by omega)
                              have haL := haAdd 512 (w >>> (8 : Nat)) (by omega) (by omega)
                              have hsBLt : ((64#64 + sp) * 8#64).toNat / 8 < hdr.length := by
                                rw [hsB, hsEq]; omega
                              have hsLLt : ((128#64 + sp) * 8#64).toNat / 8 < hdr.length := by
                                rw [hsL, hsEq]; omega
                              have hsILt : ((192#64 + sp) * 8#64).toNat / 8 < hdr.length := by
                                rw [hsI, hsEq]; omega
                              have haBLt : ((256#64 + w >>> (8 : Nat)) * 8#64).toNat / 8 <
                                  hdr.length := by rw [haB]; omega
                              have haLLt : ((512#64 + w >>> (8 : Nat)) * 8#64).toNat / 8 <
                                  hdr.length := by rw [haL]; omega
                              clear hcSp hcArg hc hsV hspAdd haAdd
                            fsteps_nogrp
                            tactic =>
                              rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4 hpk4 _
                                hmF
                              have hpk1' : pk1 = hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                  (hdr.getD (256 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                rw [hpk1, hsB, hsEq, bv64_getElem_getD0 hdr haBLt haB]
                              have hpk2' : pk2 = pk1.set (128 + (hdr.getD 2 0#64).toNat)
                                  (hdr.getD (512 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                rw [hpk2, hsL, hsEq, bv64_getElem_getD0 pk1
                                    (by rw [hpk1', List.length_set]; exact haLLt) haL,
                                  hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                              have hpk4' : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                  (hdr.getD (256 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                  (128 + (hdr.getD 2 0#64).toNat)
                                  (hdr.getD (512 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                  (192 + (hdr.getD 2 0#64).toNat) 1#64).set
                                  2 (hdr.getD 2 0#64 + 1#64) := by
                                rw [hpk4, hpk3, hsI, hsEq, hpk2', hpk1']
                              have hwmF := hctx.hreH pk4 mF (by rw [hpk4']; simp [hhL]) hmF
                              have hpost := int_eval_op78_finish hhL hctx.hpL hctx.htmL hctx.htcL
                                hctx.hbpL hctx.hwf hctx.hideal hspLt
                                (hctx.hwf.2.2.2.2.2.2.2.2.2.2.2.1 _ hargLt)
                                (fun ctx hhyps => hhyps _ hargLt) hpk4'
                              exact hctx.hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool
                                bnA bnB bnOut mF hwmF fun _ =>
                                ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
                        · fstep; fstep
                          · -- op == 8 (PUSH_STEP)
                            fsteps_nogrp
                            · tactic => exact hctx.hfail
                            · tactic => exact hctx.hfail
                            · ftactic =>
                                rename_i _ hcSp; have hcArg := hc
                                have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                                  rw [bv64_getElem_getD0 hdr (by omega : 16 / 8 < hdr.length) rfl]
                                    at hcSp
                                  change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                                have hargLt : (w >>> (8 : Nat)).toNat <
                                    (hdr.getD 4 0#64).toNat := by
                                  rw [bv64_getElem_getD0 hdr (by omega : 32 / 8 < hdr.length) rfl]
                                    at hcArg
                                  change ¬(hdr.getD 4 0#64).toNat ≤ (w >>> (8 : Nat)).toNat
                                    at hcArg; omega
                                generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                                have hsEq : sp = hdr.getD 2 0#64 :=
                                  hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                                have hsB := hspAdd 64 sp (by omega) (by rw [hsEq]; exact hspLt)
                                have hsL := hspAdd 128 sp (by omega) (by rw [hsEq]; exact hspLt)
                                have hsI := hspAdd 192 sp (by omega) (by rw [hsEq]; exact hspLt)
                                have haB := haAdd 768 (w >>> (8 : Nat)) (by omega) (by omega)
                                have haL := haAdd 1280 (w >>> (8 : Nat)) (by omega) (by omega)
                                have hsBLt : ((64#64 + sp) * 8#64).toNat / 8 < hdr.length := by
                                  rw [hsB, hsEq]; omega
                                have hsLLt : ((128#64 + sp) * 8#64).toNat / 8 < hdr.length := by
                                  rw [hsL, hsEq]; omega
                                have hsILt : ((192#64 + sp) * 8#64).toNat / 8 < hdr.length := by
                                  rw [hsI, hsEq]; omega
                                have haBLt : ((768#64 + w >>> (8 : Nat)) * 8#64).toNat / 8 <
                                    hdr.length := by rw [haB]; omega
                                have haLLt : ((1280#64 + w >>> (8 : Nat)) * 8#64).toNat / 8 <
                                    hdr.length := by rw [haL]; omega
                                clear hcSp hcArg hc hsV hspAdd haAdd
                              fsteps_nogrp
                              tactic =>
                                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4 hpk4
                                  _ hmF
                                have hpk1' : pk1 = hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                    (hdr.getD (768 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                  rw [hpk1, hsB, hsEq, bv64_getElem_getD0 hdr haBLt haB]
                                have hpk2' : pk2 = pk1.set (128 + (hdr.getD 2 0#64).toNat)
                                    (hdr.getD (1280 + (w >>> (8 : Nat)).toNat) 0#64) := by
                                  rw [hpk2, hsL, hsEq, bv64_getElem_getD0 pk1
                                      (by rw [hpk1', List.length_set]; exact haLLt) haL,
                                    hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                                have hpk4' : pk4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
                                    (hdr.getD (768 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                    (128 + (hdr.getD 2 0#64).toNat)
                                    (hdr.getD (1280 + (w >>> (8 : Nat)).toNat) 0#64)).set
                                    (192 + (hdr.getD 2 0#64).toNat) 1#64).set
                                    2 (hdr.getD 2 0#64 + 1#64) := by
                                  rw [hpk4, hpk3, hsI, hsEq, hpk2', hpk1']
                                have hwmF := hctx.hreH pk4 mF (by rw [hpk4']; simp [hhL]) hmF
                                have hpost := int_eval_op78_finish hhL hctx.hpL hctx.htmL
                                  hctx.htcL hctx.hbpL hctx.hwf hctx.hideal hspLt
                                  (hctx.hwf.2.2.2.2.2.2.2.2.2.2.2.2 _ hargLt)
                                  (fun ctx hhyps => (hctx.hideal ctx hhyps).2 _ hargLt) hpk4'
                                exact hctx.hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2
                                  bnPool bnA bnB bnOut mF hwmF fun _ =>
                                  ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
                          · fstep; fstep
                            · -- op == 9 (STORE_STEP)
                              fsteps_nogrp
                              · tactic => exact hctx.hfail
                              · tactic => exact hctx.hfail
                              · ftactic =>
                                  rename_i _ hcSp; have hcNs := hc
                                  have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
                                    rw [bv64_getElem_getD0 hdr
                                      (by omega : 16 / 8 < hdr.length) rfl] at hcSp
                                    change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp; omega
                                  have hnsLt : (hdr.getD 4 0#64).toNat < 512 := by
                                    rw [bv64_getElem_getD0 hdr
                                      (by omega : 32 / 8 < hdr.length) rfl] at hcNs
                                    change ¬512 ≤ (hdr.getD 4 0#64).toNat at hcNs; omega
                                  generalize hsV : hdr[16 / 8]'(by omega) = sp at ⊢
                                  generalize hnV : hdr[32 / 8]'(by omega) = ns at ⊢
                                  have hsEq : sp = hdr.getD 2 0#64 :=
                                    hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                                  have hnEq : ns = hdr.getD 4 0#64 :=
                                    hnV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
                                  have hiB : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
                                      64 + ((hdr.getD 2 0#64).toNat - 1) := by
                                    rw [hsEq]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
                                  have hiL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
                                      128 + ((hdr.getD 2 0#64).toNat - 1) := by
                                    rw [hsEq]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
                                  have hiI : ((192#64 + sp - 1#64) * 8#64).toNat / 8 =
                                      192 + ((hdr.getD 2 0#64).toNat - 1) := by
                                    rw [hsEq]; exact bv64_slot_idx 192 1 _ (by omega) hsp1 hspLe
                                  have hsB := haAdd 768 ns (by omega) (by rw [hnEq]; exact hnsLt)
                                  have hsL := haAdd 1280 ns (by omega) (by rw [hnEq]; exact hnsLt)
                                  have hiBLt : ((64#64 + sp - 1#64) * 8#64).toNat / 8 <
                                      hdr.length := by rw [hiB]; omega
                                  have hiLLt : ((128#64 + sp - 1#64) * 8#64).toNat / 8 <
                                      hdr.length := by rw [hiL]; omega
                                  have hiILt : ((192#64 + sp - 1#64) * 8#64).toNat / 8 <
                                      hdr.length := by rw [hiI]; omega
                                  have hsBLt : ((768#64 + ns) * 8#64).toNat / 8 < hdr.length := by
                                    rw [hsB, hnEq]; omega
                                  have hsLLt : ((1280#64 + ns) * 8#64).toNat / 8 < hdr.length := by
                                    rw [hsL, hnEq]; omega
                                  clear hcSp hcNs hc hsV hnV hspAdd haAdd
                                fsteps_nogrp
                                · tactic => exact hctx.hfail
                                · tactic =>
                                    rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ mF pk4
                                      hpk4 _ hmF
                                    have hid1 : hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1))
                                        0#64 = 1#64 := by
                                      have hidx : (2 ^ 64 - 1 % 2 ^ 64 + (192 + sp.toNat)) %
                                          2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                                          192 + ((hdr.getD 2 0#64).toNat - 1) := by
                                        rw [hsEq]; omega
                                      simp only [hidx] at hc
                                      rw [← bv64_getElem_getD0 hdr (by omega) rfl]; exact hc
                                    have hpk1' : pk1 = hdr.set (768 + (hdr.getD 4 0#64).toNat)
                                        (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
                                      rw [hpk1, hsB, hnEq, bv64_getElem_getD0 hdr hiBLt hiB]
                                    have hpk2' : pk2 = pk1.set (1280 + (hdr.getD 4 0#64).toNat)
                                        (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64) := by
                                      rw [hpk2, hsL, hnEq, bv64_getElem_getD0 pk1
                                          (by rw [hpk1', List.length_set]; exact hiLLt) hiL,
                                        hpk1', bv64_getD_set_ne _ _ _ _ (by omega)]
                                    have hpk4' : pk4 = (((hdr.set (768 + (hdr.getD 4 0#64).toNat)
                                        (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
                                        (1280 + (hdr.getD 4 0#64).toNat)
                                        (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)).set
                                        4 (hdr.getD 4 0#64 + 1#64)).set
                                        2 (hdr.getD 2 0#64 - 1#64) := by
                                      rw [hpk4, hpk3, hsEq, hnEq, hpk2', hpk1']
                                    have hwmF := hctx.hreH pk4 mF (by rw [hpk4']; simp [hhL]) hmF
                                    have hpost := int_eval_op9_post hhL hctx.hpL hctx.htmL
                                      hctx.htcL hctx.hbpL hctx.hwf hctx.hideal hsp1 hnsLt hid1 hpk4'
                                    exact hctx.hQ 1#64 pk4 pool tmon tcoef tmpMon tmpCoef ix ix2
                                      bnPool bnA bnB bnOut mF hwmF fun _ =>
                                      ⟨hpost.1, hpost.2.1, hpost.2.2, fun h0 => absurd h0 hallowNe⟩
                            · fsteps_nogrp
                              tactic => exact hctx.hfail

/-- `crp_int_eval_step` satisfies `intEvalStepSpec`. -/
public theorem crp_int_eval_step_wp (Γ : Env)
    (hAdd : Γ.Has "crp_int_op_addsub" intOpAddSubSpec)
    (hNeg : Γ.Has "crp_int_op_neg" intOpNegSpec)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec)
    (hPow : Γ.Has "crp_int_op_pow" intOpPowSpec) :
    ∀ xs m Q X, intEvalStepSpec xs m Q X → Func.wp Γ crp_int_eval_step_body xs m Q X := by
  rintro ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q X hspec
  by_cases h2 : (w &&& 255#64).toNat < 2
  · exact eval_step_op01_wp Γ work unit w allow_cert mem Q X h2 hspec
  · by_cases h7 : (w &&& 255#64).toNat < 7
    · exact eval_step_op26_wp Γ hAdd hNeg hMul hPow work unit w allow_cert mem Q X
        (by omega) h7 hspec
    · exact eval_step_cert_wp Γ work unit w allow_cert mem Q X (by omega) hspec

end LeanQbe.T.Examples.GrindCheckers.CommRing
