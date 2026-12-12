/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntEvalLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.IntEvalOp01Proofs`: Profile B `PUSH_VAR` & `PUSH_INT64` WP Proofs

Proves `eval_step_op01_wp` (`op ∈ {0, 1}`) (`<= std3`, `0` sorry).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

private theorem op01_sep_assoc_l5 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)

public abbrev IntEvalStepQ (work unit w allow_cert : BitVec 64)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64)
    (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
    (mem' : Mem 64),
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
      bnB' bnOut' ⋆ R) mem' →
    (r ≠ 0#64 →
      IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
      IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
      IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
      (allow_cert = 0#64 →
        hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
        ∀ {α : Type} [CommRing α] (ctx : Context α),
          intStkList ctx hdr' pool' tmon' tcoef' bnPool' (hdr'.getD 2 0#64).toNat =
            rpnStepK ctx w.toNat
              (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat))) →
    Q (r, ()) mem'

private structure EvalOp01Ctx (work unit w allow_cert : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (R Rrest : Mem 64 → Prop) (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop where
  hpL : pool.length = 3 * unit.toNat
  htmL : tmon.length = unit.toNat
  htcL : tcoef.length = unit.toNat
  hbpL : bnPool.length = 4 * unit.toNat
  hu58 : 2048 + 16 * unit.toNat < 2 ^ 58
  hwf : IntStateWf unit.toNat hdr pool tmon tcoef bnPool
  hideal : IntIdealSound hdr pool tmon tcoef bnPool
  hfail : Q (0#64, ()) mem
  hre : ∀ hdr' pool' tmon' tcoef' m', hdr'.length = 2048 → pool'.length = 3 * unit.toNat →
    tmon'.length = unit.toNat → tcoef'.length = unit.toNat →
    (array64 work hdr' ⋆ array64 (intPtrPool work) pool' ⋆ array64 (intPtrTmon work unit) tmon' ⋆
      array64 (intPtrTcoef work unit) tcoef' ⋆ Rrest) m' →
    (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m'
  hQ : IntEvalStepQ work unit w allow_cert hdr pool tmon tcoef bnPool R Q

public theorem eval_step_op01_wp (Γ : Env) (work unit w allow_cert : BitVec 64)
    (mem : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (hopLt2 : (w &&& 255#64).toNat < 2)
    (hspec : intEvalStepSpec (work, unit, w, allow_cert, ()) mem Q X) :
    Func.wp Γ crp_int_eval_step_body (work, unit, w, allow_cert, ()) mem Q X := by
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem hm
      (fun h => absurd rfl h)
  obtain ⟨hhL, hpL, htmL, htcL, hbpL, _, hu58, Rrest, hsep, hre⟩ := intWorkMem_split_hptc_eval hm
  rw [intPtrPool_eq_c0, intPtrTmon_eq_c0, intPtrTcoef_eq_c0] at hsep
  have hmtopLe : (hdr.getD 0 0#64).toNat ≤ 3 * unit.toNat := hwf.2.1
  have httopLe : (hdr.getD 1 0#64).toNat ≤ unit.toNat := hwf.2.2.2.2.2.1
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.2.2.1
  have hctx : EvalOp01Ctx work unit w allow_cert hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut R Rrest mem Q :=
    ⟨hpL, htmL, htcL, hbpL, hu58, hwf, hideal, hfail, hre, hQ⟩
  clear hm hpL htmL htcL hbpL hu58 hwf hideal hfail hre hQ
  unfold Func.wp crp_int_eval_step_body; dsimp only
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep; fstep; fstep; fstep
    · -- op == 0 (PUSH_VAR)
      tactic =>
        have hop0 : (w &&& 255#64).toNat = 0 := by
          rw [show (w &&& 255#64) = (w &&& 255) from rfl, hc]; rfl
        clear hopLt2 hc
        sym =>
          fsteps
          · tactic => exact hctx.hfail
          · tactic => exact hctx.hfail
          · tactic => exact hctx.hfail
          · tactic => exact hctx.hfail
          · ftactic =>
              rename_i hcArg hcSp hcM
              have hcT := hc
              have hu58 := hctx.hu58
              have hargLt : (w >>> 8#64).toNat < 2 ^ 32 := by
                change ¬(4294967296#64 : BitVec 64).toNat ≤ (w >>> (8 : Nat)).toNat at hcArg
                have hsh : (w >>> 8#64).toNat = (w >>> (8 : Nat)).toNat := by
                  rw [BitVec.ushiftRight_eq']; rfl
                rw [show (4294967296#64 : BitVec 64).toNat = 4294967296 from rfl] at hcArg; omega
              have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                rw [bv64_getElem_getD0 hdr (by omega : 2 < hdr.length) rfl] at hcSp
                change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
              have hmtopFit : (hdr.getD 0 0#64).toNat + 2 ≤ 3 * unit.toNat := by
                rw [bv64_getElem_getD0 hdr (by omega : 0 < hdr.length) rfl] at hcM
                have h3u : (3 * unit).toNat = 3 * unit.toNat := by
                  rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hm2 : (hdr.getD 0 0#64 + 2#64).toNat = (hdr.getD 0 0#64).toNat + 2 := by
                  rw [bv64_add_toNat _ 2#64
                    (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
                change ¬(3 * unit).toNat < (hdr.getD 0 0#64 + 2#64).toNat at hcM
                rw [h3u, hm2] at hcM; omega
              have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
                rw [bv64_getElem_getD0 hdr (by omega : 1 < hdr.length) rfl] at hcT
                change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcT; omega
              generalize hmV : hdr[0]'(by omega) = mtop at ⊢
              generalize htV : hdr[1]'(by omega) = ttop at ⊢
              generalize hsV : hdr[2]'(by omega) = sp at ⊢
              have hmEq : mtop = hdr.getD 0 0#64 :=
                hmV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have htEq : ttop = hdr.getD 1 0#64 :=
                htV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hsEq : sp = hdr.getD 2 0#64 :=
                hsV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
              have hpL := hctx.hpL; have htmL := hctx.htmL; have htcL := hctx.htcL
              have hmtopFit' : mtop.toNat + 2 ≤ 3 * unit.toNat := by rw [hmEq]; exact hmtopFit
              have httLt' : ttop.toNat < unit.toNat := by rw [htEq]; exact httLt
              have hspLt' : sp.toNat < 64 := by rw [hsEq]; exact hspLt
              clear hcArg hcSp hcM hcT hc hmV htV hsV
            fsteps_nogrp
            tactic =>
              rename_i _ pkP1 hpkP1 _ _ _ pkP2 hpkP2 _ _ _ pkM hpkM _ _ _ pkC hpkC _ _
                _ pkH1 hpkH1 _ _ _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _
                _ pkH5 hpkH5 _ _ mF pkH6 hpkH6 _ hmF
              have hpkP2' : pkP2 = (pool.set mtop.toNat 1#64).set (mtop.toNat + 1)
                  (packMonWord (w >>> 8#64) 1#64) := by
                rw [hpkP2, hpkP1]; rfl
              have hpkM' : pkM = tmon.set ttop.toNat mtop := hpkM
              have hpkC' : pkC = tcoef.set ttop.toNat 3#64 := hpkC
              have hpkH6' : pkH6 = (((((hdr.set 0 (mtop + 2#64)).set 1 (ttop + 1#64)).set
                  (64 + (hdr.getD 2 0#64).toNat) ttop).set (128 + (hdr.getD 2 0#64).toNat)
                  1#64).set (192 + (hdr.getD 2 0#64).toNat) 0#64).set
                  2 (hdr.getD 2 0#64 + 1#64) := by
                rw [hpkH6, hpkH5, hpkH4, hpkH3, hpkH2, hpkH1, hsEq,
                  Nat.add_comm _ 64, Nat.add_comm _ 128, Nat.add_comm _ 192]
              rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0, ← intPtrPool_eq_c0] at hmF
              have hwmF := hctx.hre pkH6 pkP2 pkM pkC mF (by rw [hpkH6']; simp [hhL])
                (by rw [hpkP2']; simp [hctx.hpL]) (by rw [hpkM']; simp [hctx.htmL])
                (by rw [hpkC']; simp [hctx.htcL]) (op01_sep_assoc_l5 hmF)
              have hpost := int_eval_op0_finish hhL hctx.hpL hctx.htmL hctx.htcL hctx.hbpL
                hctx.hwf hctx.hideal hctx.hu58 hop0 hargLt hspLt hmtopFit httLt hmEq htEq
                hpkP2' hpkM' hpkC' hpkH6'
              exact hctx.hQ 1#64 pkH6 pkP2 pkM pkC tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut
                mF hwmF fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩
    · -- op == 1 (PUSH_INT64, since op < 2 and op != 0)
      tactic =>
        have hopNe0 : (w &&& 255#64).toNat ≠ 0 := fun hz =>
          hc (BitVec.eq_of_toNat_eq (by rw [show (w &&& 255) = (w &&& 255#64) from rfl, hz]; rfl))
        have hop1 : (w &&& 255#64).toNat = 1 := by omega
        have hop1BV : (w &&& 255 : BitVec 64) = 1#64 :=
          BitVec.eq_of_toNat_eq (by rw [show (w &&& 255) = (w &&& 255#64) from rfl, hop1]; rfl)
        clear hopLt2 hopNe0 hc
        sym =>
          fstep; fstep
          · -- op == 1
            fsteps
            · tactic => exact hctx.hfail
            · tactic => exact hctx.hfail
            · -- sv == 0
              tactic =>
                rename_i _ hcSp _ _ pkH1 hpkH1 _ _ _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ mF pkH4
                  hpkH4 _ hmF
                have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                  rw [bv64_getElem_getD0 hdr (by omega : 2 < hdr.length) rfl] at hcSp
                  change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                have hsEq : hdr[2]'(by omega) = hdr.getD 2 0#64 :=
                  bv64_getElem_getD0 hdr (by omega) rfl
                have htEq : hdr[1]'(by omega) = hdr.getD 1 0#64 :=
                  bv64_getElem_getD0 hdr (by omega) rfl
                have hpkH4' : pkH4 = (((hdr.set (64 + (hdr.getD 2 0#64).toNat)
                    (hdr.getD 1 0#64)).set (128 + (hdr.getD 2 0#64).toNat) 0#64).set
                    (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
                  rw [hpkH4, hpkH3, hpkH2, hpkH1, hsEq, htEq,
                    Nat.add_comm _ 64, Nat.add_comm _ 128, Nat.add_comm _ 192]
                rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0, ← intPtrPool_eq_c0] at hmF
                have hwmF := hctx.hre pkH4 pool tmon tcoef mF (by rw [hpkH4']; simp [hhL])
                  hctx.hpL hctx.htmL hctx.htcL (op01_sep_assoc_l5 hmF)
                have hpost := int_eval_op1z_finish hhL hctx.hpL hctx.htmL hctx.htcL hctx.hbpL
                  hctx.hwf hctx.hideal hop1 hc hspLt rfl hpkH4'
                exact hctx.hQ 1#64 pkH4 pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB
                  bnOut mF hwmF fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩
            · -- sv != 0
              ftactic =>
                rename_i _ hcSp hcT
                have hspLt : (hdr.getD 2 0#64).toNat < 64 := by
                  rw [bv64_getElem_getD0 hdr (by omega : 2 < hdr.length) rfl] at hcSp
                  change ¬64 ≤ (hdr.getD 2 0#64).toNat at hcSp; omega
                have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := by
                  rw [bv64_getElem_getD0 hdr (by omega : 1 < hdr.length) rfl] at hcT
                  change ¬unit.toNat ≤ (hdr.getD 1 0#64).toNat at hcT; omega
                have htEq : hdr[1]'(by omega) = hdr.getD 1 0#64 :=
                  bv64_getElem_getD0 hdr (by omega) rfl
                have hsEq : hdr[2]'(by omega) = hdr.getD 2 0#64 :=
                  bv64_getElem_getD0 hdr (by omega) rfl
                have htmL := hctx.htmL; have htcL := hctx.htcL; have hu58 := hctx.hu58
                have httLt' : (hdr[1]'(by omega)).toNat < unit.toNat := by rw [htEq]; exact httLt
                have hspLt' : (hdr[2]'(by omega)).toNat < 64 := by rw [hsEq]; exact hspLt
                clear hcSp hcT hc
              fsteps
              tactic =>
                rename_i _ pkM hpkM _ _ _ pkC hpkC _ _ _ pkH1 hpkH1 _ _
                  _ pkH2 hpkH2 _ _ _ pkH3 hpkH3 _ _ _ pkH4 hpkH4 _ _ mF pkH5 hpkH5 _ hmF
                have hpkM' : pkM = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by
                  rw [hpkM, htEq]
                have hpkC' : pkC = tcoef.set (hdr.getD 1 0#64).toNat
                    ((w.sshiftRight 8 <<< 1#64) ||| 1#64) := by
                  rw [hpkC, htEq, BitVec.shiftLeft_eq']; rfl
                have hpkH5' : pkH5 = ((((hdr.set 1 (hdr.getD 1 0#64 + 1#64)).set
                    (64 + (hdr.getD 2 0#64).toNat) (hdr.getD 1 0#64)).set
                    (128 + (hdr.getD 2 0#64).toNat) 1#64).set
                    (192 + (hdr.getD 2 0#64).toNat) 0#64).set 2 (hdr.getD 2 0#64 + 1#64) := by
                  rw [hpkH5, hpkH4, hpkH3, hpkH2, hpkH1, hsEq, htEq,
                    Nat.add_comm _ 64, Nat.add_comm _ 128, Nat.add_comm _ 192]
                rw [← intPtrTcoef_eq_c0, ← intPtrTmon_eq_c0, ← intPtrPool_eq_c0] at hmF
                have hwmF := hctx.hre pkH5 pool pkM pkC mF (by rw [hpkH5']; simp [hhL]) hctx.hpL
                  (by rw [hpkM']; simp [hctx.htmL]) (by rw [hpkC']; simp [hctx.htcL])
                  (op01_sep_assoc_l5 hmF)
                have hpost := int_eval_op1nz_finish hhL hctx.hpL hctx.htmL hctx.htcL hctx.hbpL
                  hctx.hwf hctx.hideal hctx.hu58 hop1 hspLt httLt rfl hpkM' hpkC' hpkH5'
                exact hctx.hQ 1#64 pkH5 pool pkM pkC tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut
                  mF hwmF fun _ => ⟨hpost.1, hpost.2.1, hpost.2.2.1, fun _ => hpost.2.2.2⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
