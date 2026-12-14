/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntMulLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# `GrindCheckers.CommRing.IntPowProofs`: Profile B Exponentiation WP Proofs

Proves `crp_int_pow_step_wp` and `crp_int_op_pow_wp` (`<= std3`, `0` sorry), specializing
`CrpRpnKit.pow_step_wp` and delegating the post-initialization `exp == 0` / `while (e > 0)`
exponentiation paths to `intRpnKit` (`RpnProofKit`, `RpnEvalStepKit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Examples.GrindCheckers.Common

local fc_recipe! pow_load_slot (off hlt hsep) := "
  refine wp_add_sub_mul_add (wp_load_array64
    (addr_pow_slot work $off _ (by decide) (by decide) hsp1' hspLe) $hlt $hsep ?_)
"

local fc_recipe! pow_store_slot (off hlt hmem m hm) := "
  refine wp_add_sub_mul_add (wp_store_array64
    (addr_pow_slot work $off _ (by decide) (by decide) hsp1' hspLe) $hlt $hmem fun $m $hm => ?_)
"

local fc_recipe! pow_store_imm (idx hlt hmem m hm) := "
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm work $idx) $hlt $hmem fun $m $hm => ?_)
"

/-- `crp_int_pow_step` satisfies `intPowStepSpec`. -/
public theorem crp_int_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_int_mul_slices" intMulSlicesSpec) :
    ∀ xs m Q X, intPowStepSpec xs m Q X → Func.wp Γ crp_int_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_pow_step_body crp_int_pow_step_body
    (work, unit, e, ()) mem Q X rfl ?_
  refine intRpnKit.pow_step_wp (fun s => Γ (bv64ToIntSym s)) (int_has_mulSlices hMul)
    (work, unit, e, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩, R, hm, hwf,
      (intRpnKit_ideal_iff _ _).mpr hideal, hePos, hrBnd, hcBnd,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (intRpnKit_ideal_iff _ _).mp hideal', hext', h2, h4, hstk, hr', hc',
    fun {α : Type} [inst : CommRing α] ctx => hden ⟨α, inst⟩ ctx⟩

private theorem addr_pow_slot (p : BitVec 64) (c : Nat) (sp : BitVec 64)
    (hc1 : 1 ≤ c) (hc : c ≤ 256) (h1 : 1 ≤ sp.toNat) (h64 : sp.toNat ≤ 64) :
    p + (BitVec.ofNat 64 c + sp - 1) * 8 = p + BitVec.ofNat 64 (8 * (c + (sp.toNat - 1))) := by
  have hadd : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hc h64) (by decide))]
  have hsub : (BitVec.ofNat 64 c + sp - 1).toNat = c + (sp.toNat - 1) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hadd, show (1 : BitVec 64).toNat = 1 from rfl]; omega)),
      hadd, show (1 : BitVec 64).toNat = 1 from rfl]
    have _ := hc1; omega
  exact Common.addr_mul8 p _ _ hsub

/-- `crp_int_op_pow` satisfies `intOpPowSpec`. -/
public theorem crp_int_op_pow_wp (Γ : Env)
    (hPowStep : Γ.Has "crp_int_pow_step" intPowStepSpec) :
    ∀ xs m Q X, intOpPowSpec xs m Q X → Func.wp Γ crp_int_op_pow_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (exp : BitVec 64), ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut,
    R, hs⟩
  rcases hs with ⟨hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mem hm
      (fun h => absurd rfl h)
  have hm0 : IntRpnMemWf unit.toNat
      ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩ :=
    (intRpnKit.splitHdr hm).2.1
  have hspT := intWorkMem_split_htmc hm
  have hhL := hspT.1; have hpL := hspT.2.1; have htmL := hspT.2.2.1
  have htcL := hspT.2.2.2.1; have hbpL := hspT.2.2.2.2.1; have hu58 := hspT.2.2.2.2.2.2.1
  rcases hspT.2.2.2.2.2.2.2 with ⟨Rhtmc, hsep, hre⟩
  clear hspT hm
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh2 : 2 < hdr.length := hhL ▸ by decide
  have hspEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
  have httEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hspLe : (hdr[2]'hh2).toNat ≤ 64 := hspEq.symm ▸ hwf.2.2.2.2.2.2.1
  unfold Func.wp crp_int_op_pow_body
  dsimp only [op1, op2]
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) hh2 (sep3_1 hsep) ?_)
  refine wp_jnz_ult (fun _ => hfail) fun hsp1' => ?_
  have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := hspEq ▸ hsp1'
  have hspMlt : (hdr[2]'hh2).toNat - 1 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hsp1' Nat.zero_lt_one) hspLe
  have hhB : 64 + ((hdr[2]'hh2).toNat - 1) < hdr.length :=
    hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspMlt 64) (by decide)
  have hhLv : 128 + ((hdr[2]'hh2).toNat - 1) < hdr.length :=
    hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspMlt 128) (by decide)
  have hhI : 192 + ((hdr[2]'hh2).toNat - 1) < hdr.length :=
    hhL ▸ Nat.lt_trans (Nat.add_lt_add_left hspMlt 192) (by decide)
  frecipe pow_load_slot 64 hhB (sep3_1 hsep)
  frecipe pow_load_slot 128 hhLv (sep3_1 hsep)
  frecipe pow_load_slot 192 hhI (sep3_1 hsep)
  refine wp_mul_add (wp_load_array64 (i := 1) (addr_mul8_imm work 1) hh1 (sep3_1 hsep) ?_)
  refine wp_jnz_uge (fun _ => hfail) fun httLt' => ?_
  have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := httEq ▸ httLt'
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTmon work unit) _)
    (htmL ▸ httLt') (sep3_2 hsep) fun m1 hm1 => ?_)
  refine wp_mul_add (wp_store_array64 (addr_mul8_var (intPtrTcoef work unit) _)
    (htcL ▸ httLt') (sep3_3 (sep3_2_back hm1)) fun m2 hm2 => ?_)
  refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (addr_mul8_imm work 1) hh1
    (sep3_1 (sep3_3_back hm2)) fun m3 hm3 => ?_))
  dsimp only [Arg.val] at hm3
  have hpkM : tmon.set (hdr[1]'hh1).toNat 0 = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by
    rw [httEq]; rfl
  have hpkC : tcoef.set (hdr[1]'hh1).toNat 3 = tcoef.set (hdr.getD 1 0#64).toNat 3#64 := by
    rw [httEq]; rfl
  have hpkH1 : hdr.set 1 (hdr[1]'hh1 + 1) = hdr.set 1 (hdr.getD 1 0#64 + 1#64) := by
    rw [httEq]; rfl
  obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
    int_op_pow_init_one hhL hpL htmL htcL hbpL hwf hideal rfl httLt hu58 hpkM hpkC hpkH1
  refine wp_jnz_eq (fun hcExp0 => ?_) fun hcExpNe => ?_
  · -- exp == 0
    frecipe pow_store_slot 64 (set_lt hhB) hm3 m4 hm4
    frecipe pow_store_slot 128 (set_lt (set_lt hhLv)) hm4 m5 hm5
    frecipe pow_store_slot 192 (set_lt (set_lt (set_lt hhI))) hm5 mF hmF
    dsimp only [Arg.val] at hcExp0 hmF
    have hpkH4 : ((((hdr.set 1 (hdr[1]'hh1 + 1)).set (64 + ((hdr[2]'hh2).toNat - 1))
        (hdr[1]'hh1)).set (128 + ((hdr[2]'hh2).toNat - 1)) 1).set
        (192 + ((hdr[2]'hh2).toNat - 1)) 0) =
        (((hdr.set 1 (hdr[1]'hh1 + 1)).set (64 + ((hdr.getD 2 0#64).toNat - 1))
          (hdr.getD 1 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
          (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
      rw [hspEq, httEq]; rfl
    have hwmF := hre _ _ _ mF
      (len_set (len_set (len_set (len_set hhL))))
      (len_set htmL) (len_set htcL) (sep3_1_back hmF)
    have hm1' : IntRpnMemWf unit.toNat
        ⟨pool, _, _, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩ :=
      (intRpnKit.splitHdr hwmF).2.1
    have hpost := intRpnKit.op_pow_exp0_finish (exp := exp) hhL hm0 hm1' hwf
      ((intRpnKit_ideal_iff _ _).mpr hideal) hwf1
      ((intRpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 (by rw [hcExp0]; rfl) h1Bnd
      (fun ⟨α, inst⟩ ctx => @honeDen α inst ctx) hpkH1 hpkH4
    exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut mF hwmF
      fun _ => ⟨hpost.1, hpost.2.1, (intRpnKit_ideal_iff _ _).mp hpost.2.2.1,
        hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
        fun {α : Type} [inst : CommRing α] ctx => hpost.2.2.2.2.2.2.2 ⟨α, inst⟩ ctx⟩
  · -- exp > 0
    have hexpPos : 0 < exp.toNat := by
      dsimp only [Arg.val] at hcExpNe
      exact Nat.pos_of_ne_zero fun hz => hcExpNe (BitVec.eq_of_toNat_eq hz)
    have hh10 : 10 < hdr.length := hhL ▸ by decide
    have hh11 : 11 < hdr.length := hhL ▸ by decide
    have hh12 : 12 < hdr.length := hhL ▸ by decide
    have hh13 : 13 < hdr.length := hhL ▸ by decide
    frecipe pow_store_imm 10 (set_lt hh10) hm3 m4 hm4
    frecipe pow_store_imm 11 (set_lt (set_lt hh11)) hm4 m5 hm5
    frecipe pow_store_imm 12 (set_lt (set_lt (set_lt hh12))) hm5 m6 hm6
    frecipe pow_store_imm 13 (set_lt (set_lt (set_lt (set_lt hh13)))) hm6 mF hmF
    dsimp only [Arg.val] at hmF
    have hwmF := hre _ _ _ mF
      (len_set (len_set (len_set (len_set (len_set hhL)))))
      (len_set htmL) (len_set htcL) (sep3_1_back hmF)
    have hcbEq : hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB =
        hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
      bv64_getElem_getD0 hdr hhB (by rw [hspEq])
    have hclEq : hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv =
        hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
      bv64_getElem_getD0 hdr hhLv (by rw [hspEq])
    have haidEq : hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hhI =
        hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
      bv64_getElem_getD0 hdr hhI (by rw [hspEq])
    exact intRpnKit.op_pow_loop_wp "crp_int_pow_step" Γ (int_has_powStep hPowStep)
      work unit exp (hdr[1]'hh1) (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB)
      (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv) (hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hhI)
      (hdr[2]'hh2) hdr (hdr.set 1 (hdr[1]'hh1 + 1)) _
      ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩
      ⟨pool, _, _, tmpMon, tmpCoef, ix, ix2, bnPool, bnA, bnB, bnOut⟩ R mF Q X
      hhL hm0 hwf ((intRpnKit_ideal_iff _ _).mpr hideal) hwmF
      hwf1 ((intRpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 hexpPos
      hspEq httEq hcbEq hclEq haidEq (httEq.symm ▸ h1Bnd)
      (fun ⟨α, inst⟩ ctx => httEq.symm ▸ @honeDen α inst ctx) rfl rfl
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2
          st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm' fun hr =>
            let hp := hpost hr
            ⟨hp.1, hp.2.1, (intRpnKit_ideal_iff _ _).mp hp.2.2.1, hp.2.2.2.1,
              hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
              fun {α : Type} [inst : CommRing α] ctx => hp.2.2.2.2.2.2.2 ⟨α, inst⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
