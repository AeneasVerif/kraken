/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1PropHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1PropNonbin
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc `Func.wp` Proof for `kitten_propagate` (`Proofs.Kitten.kitten_propagate`)

Certifies `kitten_propagate_wp` (`kittenPropagateSpec`) against `Src.Kitten.kitten_propagate_body`
with `set_option framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private structure K1L0St where
  prop : BitVec 32
  te : BitVec 32
  ticks : BitVec 64
  hdrTe : BitVec 32
  ks : KittenState

private def K1PropBox (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  K1PropMem E kPtr ksHdr ks R

private def k1pHdrTail (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                (kittenInterleave ks.wnext ks.wblit) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenPropRest E kPtr ks ⋆ R))))))))))))

private theorem k1p_box_hdr (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) :
    K1PropBox E kPtr ksHdr ks R =
      (array (t := i32) kPtr (kittenHdrWords ksHdr) ⋆ k1pHdrTail E kPtr ks R) := rfl

private def k1pTrlWhTail (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ksHdr) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
              (kittenInterleave ks.wnext ks.wblit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                        (kittenPropRest E kPtr ks ⋆ R)))))))))))

private theorem k1p_box_trl_wh (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) :
    K1PropBox E kPtr ksHdr ks R =
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
          k1pTrlWhTail E kPtr ksHdr ks R)) := by
  unfold K1PropBox K1PropMem k1pTrlWhTail; rw [k1p_pull3]; congr 1; exact k1p_pull5

private def k1pVisitTail (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ksHdr) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                        (kittenPropRest E kPtr ks ⋆ R)))))))))))

private theorem k1p_box_visit (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) :
    K1PropBox E kPtr ksHdr ks R =
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (kittenInterleave ks.wnext ks.wblit) ⋆
          k1pVisitTail E kPtr ksHdr ks R)) := by
  unfold K1PropBox K1PropMem k1pVisitTail; rw [k1p_pull5]; congr 1; exact k1p_pull6

private structure K1L1St where
  chains : List (List Nat)
  wslot : Nat → Nat
  done : List Nat
  todo : List Nat
  te1 : BitVec 32
  tk1 : BitVec 64
  vis1 : BitVec 64
  prev1 : BitVec 32
  w1 : BitVec 32
  hdrTe : BitVec 32
  ks1 : KittenState

private theorem k1_prop_bin_confl_hyps {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks1 : KittenState} {prop te1 nl w1 : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hsi1 : K1PropStateInv E P ks0 prop te1 ks1)
    (hw0_nc : w0 < 2 * ks1.nc.toNat) (hws_lt : ws < 2)
    (hw0_div2 : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2)
    (hprop_lt : prop.toNat < te1.toNat)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbin_iff : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32 ↔
      kittenClauseSize ks1 (w0 / 2) = 2)
    (hbin_eq : kittenClauseSize ks1 (w0 / 2) = 2 →
      (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
      (ks1.arena[kittenClauseOff ks1 (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (hnl_f1 : ks1.vals[nl.toNat]? = some 2#8)
    (hblit_nb : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32)
    (hbv_f : ks1.vals[(ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat]? = some 2#8) :
    (prop + 1#32).toNat ≤ ks1.trl_end.toNat ∧
    w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32 ∧
    (w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat ∧
    ∀ l ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat, ks1.vals[l]? = some 2#8 := by
  have hcid_eq : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2 := hw0_div2
  have hsz_eq : kittenClauseSize ks1 (w1 >>> (1 : BitVec 32)).toNat = 2 := by
    rw [hcid_eq, ← hbin_iff]; exact hblit_nb
  have hcid_nc : (w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat := by rw [hcid_eq]; wnf_omega
  have hcid_ne : w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32 := by
    have := (kittenInv_clauses_at hE hsi1.inv hsi1.mv_eq).nc_le
    have := kittenSub_maxCl_bounds hE; wnf_omega
  have hprop1_le : (prop + 1#32).toNat ≤ ks1.trl_end.toNat := by
    have := hsi1.inv.assign.trl_end_le
    have := (kittenInv_clauses_at hE hsi1.inv hsi1.mv_eq).nv_le
    have := kittenSub_effV_bounds hE
    rw [hsi1.te_eq] at *; wnf_omega
  have hconfl := k1_prop_bin_confl hE hsi1.inv hsi1.mv_eq (by wnf_omega) hws_lt
    (by rw [← hcid_eq]; exact hsz_eq) har_slot hbin_eq hnl_f1 hbv_f
  rw [← hcid_eq] at hconfl
  exact ⟨hprop1_le, hcid_ne, hcid_nc, hconfl⟩

private theorem k1_prop_bin0_setup {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks1 : KittenState} {prop te1 nl w1 bv : BitVec 32} {w0 ws : Nat}
    {hbv_vals : bv.toNat < ks1.vals.length}
    (hE : E.Valid) (hsi1 : K1PropStateInv E P ks0 prop te1 ks1)
    (hw0_nc : w0 < 2 * ks1.nc.toNat) (hws_lt : ws < 2)
    (hw0_div2 : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2)
    (har_slot : (ks1.arena[kittenClauseOff ks1 (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbv_eq : bv = ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32)
    (hbv_nv : (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * ks1.nv.toNat)
    (hbv_mem : (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∈ kittenClauseLits ks1 (w0 / 2))
    (hbin_iff : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32 ↔
      kittenClauseSize ks1 (w0 / 2) = 2)
    (hbin_eq : kittenClauseSize ks1 (w0 / 2) = 2 →
      (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
      (ks1.arena[kittenClauseOff ks1 (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (hnl_lt1 : nl.toNat < 2 * ks1.nv.toNat) (hnl_f1 : ks1.vals[nl.toNat]? = some 2#8)
    (hblit_nb : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32)
    (hbv_ne1 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals) ≠ BitVec.ofNat 32 1)
    (hbv_ne2 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals) ≠ BitVec.ofNat 32 2) :
    bv.toNat < 2 * ks1.nv.toNat ∧
    ks1.vals[bv.toNat]? = some 0#8 ∧
    (ks1.lvl = 0#32 → kittenSemEntails P [bv.toNat]) ∧
    (w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32) ∧
    ((w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat ∧
      bv.toNat ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat ∧
      (∀ x ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat,
        x = bv.toNat ∨ ks1.vals[x]? = some 2#8) ∧
      ∀ x ∈ kittenClauseLits ks1 (w1 >>> (1 : BitVec 32)).toNat, x ≠ bv.toNat →
        ∃ j < ks1.trl_end.toNat, (ks1.trl[j]?.getD 0#32).toNat = x ^^^ 1) := by
  have hbv_ne1' : ks1.vals[bv.toNat]'hbv_vals ≠ 1#8 := fun h => by apply hbv_ne1; rw [h]; decide
  have hbv_ne2' : ks1.vals[bv.toNat]'hbv_vals ≠ 2#8 := fun h => by apply hbv_ne2; rw [h]; decide
  have hbv_nv' : bv.toNat < 2 * ks1.nv.toNat := by rw [hbv_eq]; exact hbv_nv
  have hbv_0 : ks1.vals[bv.toNat]? = some 0#8 := by
    rw [List.getElem?_eq_getElem hbv_vals]
    rcases hsi1.inv.assign.vals_dom bv.toNat hbv_nv' with h0 | h1 | h2
    · rw [List.getElem?_eq_getElem hbv_vals, Option.getD_some] at h0; rw [h0]
    · rw [List.getElem?_eq_getElem hbv_vals, Option.getD_some] at h1; exact absurd h1 hbv_ne1'
    · rw [List.getElem?_eq_getElem hbv_vals, Option.getD_some] at h2; exact absurd h2 hbv_ne2'
  have hcid_eq : (w1 >>> (1 : BitVec 32)).toNat = w0 / 2 := hw0_div2
  have hsz_eq : kittenClauseSize ks1 (w1 >>> (1 : BitVec 32)).toNat = 2 := by
    rw [hcid_eq, ← hbin_iff]; exact hblit_nb
  have hcid_nc : (w1 >>> (1 : BitVec 32)).toNat < ks1.nc.toNat := by rw [hcid_eq]; wnf_omega
  have hcid_ne : w1 >>> (1 : BitVec 32) ≠ 0xFFFFFFFF#32 := by
    intro h; rw [h] at hcid_nc
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    wnf_omega
  obtain ⟨hl0, hcid_ok⟩ := k1_prop_bin_assign_hyps hE hsi1.inv hsi1.mv_eq hsi1.sync
    (by wnf_omega) hws_lt (by rw [← hcid_eq]; exact hsz_eq) har_slot hbin_eq hbv_nv hbv_mem
    hnl_lt1 hnl_f1 (by rw [← hbv_eq]; exact hbv_0)
  rw [← hbv_eq] at hl0 hcid_ok
  rw [← hcid_eq] at hcid_ok
  exact ⟨hbv_nv', hbv_0, hl0, hcid_ne, hcid_ok⟩

private theorem k1_prop_l1_exit_hyps {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ksW ks1 : KittenState} {prop te te1 : BitVec 32}
    (hsiW : K1PropStateInv E P ks0 prop te ksW)
    (hsi1 : K1PropStateInv E P ks0 prop te1 ks1) (hprop_lt : prop.toNat < te1.toNat) :
    (prop + 1#32).toNat ≤ ks1.trl_end.toNat ∧
    ks1.nv.toNat - (prop + 1#32).toNat < ksW.nv.toNat - prop.toNat := by
  have hte_nv := hsi1.inv.assign.trl_end_le
  have hnv_eq : ks1.nv = ksW.nv := hsi1.pres.nv.trans hsiW.pres.nv.symm
  rw [hsi1.te_eq] at hte_nv
  rw [hnv_eq] at hte_nv
  have := ksW.nv.isLt
  have hadd : (prop + 1#32).toNat = prop.toNat + 1 := by wnf_omega
  refine ⟨by rw [hsi1.te_eq, hadd]; wnf_omega, ?_⟩
  rw [hnv_eq, hadd]; wnf_omega

private theorem k1_prop_nl_setup {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ksW : KittenState} {prop te : BitVec 32}
    (hE : E.Valid) (hsiW : K1PropStateInv E P ks0 prop te ksW)
    (hprop_lt : prop.toNat < te.toNat) :
    ∃ hprop_trl : prop.toNat < ksW.trl.length,
      let nl := ksW.trl[prop.toNat]'hprop_trl ^^^ 1#32
      nl.toNat < 2 * ksW.nv.toNat ∧ nl.toNat < ksW.whead.length ∧
      ksW.vals[nl.toNat]? = some 2#8 := by
  have hshW := kittenInv_shapes_at hE hsiW.inv hsiW.mv_eq
  have hclW := kittenInv_clauses_at hE hsiW.inv hsiW.mv_eq
  have hnvW := hclW.nv_le
  have hprop_lt_te : prop.toNat < ksW.trl_end.toNat := by rw [hsiW.te_eq]; exact hprop_lt
  have htrl_le : ksW.trl_end.toNat ≤ ksW.trl.length := by
    rw [hshW.trl_len]; have := hsiW.inv.assign.trl_end_le; wnf_omega
  have hprop_trl : prop.toNat < ksW.trl.length := Nat.lt_of_lt_of_le hprop_lt_te htrl_le
  let lit := ksW.trl[prop.toNat]'hprop_trl
  have hlit_mem : lit.toNat ∈ kittenTrailLits ksW := by
    have hm := kitten_mem_trailLits_of_lt hprop_lt_te htrl_le
    rwa [List.getElem?_eq_getElem hprop_trl, Option.getD_some] at hm
  have hlit_nv : lit.toNat < 2 * ksW.nv.toNat := hsiW.inv.assign.trl_lt _ hlit_mem
  let nl := lit ^^^ 1#32
  have hnl_eq : nl.toNat = lit.toNat ^^^ 1 := (k1_bv32_xor1_lt hlit_nv).1
  have hnl_nv : nl.toNat < 2 * ksW.nv.toNat := by rw [hnl_eq]; exact (k1_bv32_xor1_lt hlit_nv).2
  have hnl_wh : nl.toNat < ksW.whead.length := by rw [hshW.whead_len]; wnf_omega
  have hnl_f : ksW.vals[nl.toNat]? = some 2#8 := by
    have hs := (hsiW.sync prop.toNat hprop_lt_te).2
    rwa [List.getElem?_eq_getElem hprop_trl, Option.getD_some, ← hnl_eq] at hs
  exact ⟨hprop_trl, hnl_nv, hnl_wh, hnl_f⟩

private theorem k1_prop_wl_idx {E : KittenSub} {ks1 : KittenState} {w1 : BitVec 32} {w0 : Nat}
    (_hE : E.Valid) (hsh1 : KittenState.ShapesOk E ks1) (hw0_nat : w1.toNat = w0)
    (hw0_len : w0 < ks1.wnext.length) :
    ks1.wnext.length = ks1.wblit.length ∧
    2 * w1.toNat < (kittenInterleave ks1.wnext ks1.wblit).length ∧
    2 * w1.toNat + 1 < (kittenInterleave ks1.wnext ks1.wblit).length := by
  have hwl_eq : ks1.wnext.length = ks1.wblit.length := hsh1.wnext_len.trans hsh1.wblit_len.symm
  have hw_wl_ev : 2 * w1.toNat < (kittenInterleave ks1.wnext ks1.wblit).length := by
    rw [kittenInterleave_length hwl_eq, hw0_nat]; wnf_omega
  have hw_wl_od : 2 * w1.toNat + 1 < (kittenInterleave ks1.wnext ks1.wblit).length := by
    rw [kittenInterleave_length hwl_eq, hw0_nat]; wnf_omega
  exact ⟨hwl_eq, hw_wl_ev, hw_wl_od⟩

private theorem k1_prop_wl_get {E : KittenSub} {ks1 : KittenState} {w1 : BitVec 32} {w0 : Nat}
    {wl0 : List (BitVec 32)} {hw_wl_ev : 2 * w1.toNat < wl0.length}
    {hw_wl_od : 2 * w1.toNat + 1 < wl0.length}
    (hsh1 : KittenState.ShapesOk E ks1) (hwl_eq : ks1.wnext.length = ks1.wblit.length)
    (hw0_nat : w1.toNat = w0) (hw0_len : w0 < ks1.wnext.length) (hw0_mc : w0 < 2 * E.maxCl)
    (hwl0 : wl0 = kittenInterleave ks1.wnext ks1.wblit)
    (hbv_nv : (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * ks1.nv.toNat)
    (hnv1 : ks1.nv.toNat ≤ E.effV) :
    wl0[2 * w1.toNat + 1]'hw_wl_od = ks1.wblit[w0]?.getD 0#32 ∧
    ks1.wnext[w0]?.getD 0#32 = wl0[2 * w1.toNat]'hw_wl_ev ∧
    ((wl0[2 * w1.toNat + 1]'hw_wl_od) &&& 0x7FFFFFFF#32).toNat < ks1.vals.length ∧
    (wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31 < ks1.vals.length := by
  have hwl_od_eq : wl0[2 * w1.toNat + 1]'hw_wl_od =
      ks1.wblit[w0]'(by rw [hsh1.wblit_len]; exact hw0_mc) := by
    simp only [hwl0, hw0_nat]; exact kittenInterleave_getElem_odd hwl_eq hw0_len
  have hwl_ev_eq : wl0[2 * w1.toNat]'hw_wl_ev = ks1.wnext[w0]'hw0_len := by
    simp only [hwl0, hw0_nat]; exact kittenInterleave_getElem_even hwl_eq hw0_len
  have hwb_eq : wl0[2 * w1.toNat + 1]'hw_wl_od = ks1.wblit[w0]?.getD 0#32 := by
    rw [hwl_od_eq, List.getElem?_eq_getElem (by rw [hsh1.wblit_len]; exact hw0_mc),
      Option.getD_some]
  have hnxt_eq : ks1.wnext[w0]?.getD 0#32 = wl0[2 * w1.toNat]'hw_wl_ev := by
    rw [hwl_ev_eq, List.getElem?_eq_getElem hw0_len, Option.getD_some]
  have hbv_vals : ((wl0[2 * w1.toNat + 1]'hw_wl_od) &&& 0x7FFFFFFF#32).toNat <
      ks1.vals.length := by rw [hwb_eq, hsh1.vals_len]; wnf_omega
  have hbv_mod : (wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31 < ks1.vals.length := by
    rwa [← FC.bv32_and_7fffffff_toNat]
  exact ⟨hwb_eq, hnxt_eq, hbv_vals, hbv_mod⟩

private theorem k1_prop_predrain_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {R : Mem 64 → Prop} {m : Mem 64}
    (Jbrk : Cont [i32, i64]) (hE : E.Valid)
    (hsi0 : K1PropStateInv E P ks ks.prop ks.trl_end ks)
    (hm : K1PropBox E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R m)
    (hJbrk : ∀ pt m', m' = m ∧ K1PropStateInv E P ks pt.1 ks.trl_end ks → Jbrk pt m') :
    wp Γ Q X
      (Expr.group (sig := [[i32, i64]])
        (fun Js_1 => Blocks.cons (fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var ks.trl_end, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p_2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_2.fst, Arg.imm 4#64, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p_3.fst, ()) }
              fun p_4 =>
            Expr.load i32 (Arg.var p_4.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.xor i32,
                args := (Arg.var ld, Arg.imm 1#32, ()) } fun p_5 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_5.fst, ()) }
              fun p_6 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_6.fst, Arg.imm 4#64, ()) } fun p_7 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), Arg.var p_7.fst, ()) }
              fun p_8 =>
            Expr.load i32 (Arg.var p_8.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 4294967295#32, ()) } fun p_9 =>
            Expr.jnz (Arg.var p_9.fst)
              (Expr.jump Jbrk (Arg.var p.fst, Arg.var p.snd.fst, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p.fst, Arg.imm 1#32, ()) } fun p_10 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.snd.fst, Arg.imm 1#64, ()) } fun p =>
              Expr.jump Js_1.fst (Arg.var p_10.fst, Arg.var p.fst, ())))
            (Expr.jump Jbrk (Arg.var p.fst, Arg.var p.snd.fst, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var ks.prop, Arg.imm 0#64, ())) m := by
  have _hev := kittenSub_effV_bounds hE
  have _hsh := kittenInv_shapes_at hE hsi0.inv hsi0.mv_eq
  refine wp_while_state (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
    (fun st => (st.1, st.2, ()))
    (fun st => ks.trl_end.toNat - st.1.toNat)
    (fun st mW => mW = m ∧ K1PropStateInv E P ks st.1 ks.trl_end ks ∧
      K1PropBox E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R mW) ?_ ?_
  · intro Lpre hLpre
    exact wp_jump_state (proj := fun st : BitVec 32 × BitVec 64 => (st.1, st.2, ()))
      (ks.prop, 0#64) rfl (hLpre _ m ⟨rfl, hsi0, hm⟩)
  · rintro Lpre ⟨prop0, ticks0⟩ mW ⟨hmEq, hsiPre, hmT⟩ hLpre
    dsimp only at hsiPre hmT ⊢
    rw [Blocks.get_here]
    sym =>
      fstep
      fstep
      · ftactic =>
          have hprop_lt : prop0.toNat < ks.trl_end.toNat := by assumption
          obtain ⟨hprop_trl, _, hnl_wh, _⟩ := k1_prop_nl_setup hE hsiPre hprop_lt
          have hmT_v := hmT
          rw [k1p_box_trl_wh] at hmT_v
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨hmEq, hsiPre⟩
            · ftactic =>
                clear hmT_v
                have hadd : (prop0 + 1#32).toNat = prop0.toNat + 1 := by
                  have := hsiPre.inv.assign.trl_end_le
                  have := (kittenInv_clauses_at hE hsiPre.inv hsiPre.mv_eq).nv_le
                  have := kittenSub_effV_bounds hE; wnf_omega
                exact hLpre (prop0 + 1#32, ticks0 + 1#64) mW (by dsimp only; wnf_omega)
                  ⟨hmEq, { hsiPre with prop_le := by dsimp only; wnf_omega }, hmT⟩
      · ftactic =>
          exact hJbrk (prop0, ticks0, ()) mW ⟨hmEq, hsiPre⟩

private c0_subexpr_slice! k1PropOuterSub from kitten_propagate_body at []
  cut [cont at [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]]
private c0_subexpr! k1PropMainLoopSub from kitten_propagate_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]
private c0_subexpr! k1PropWatchLoopSub from k1PropMainLoopSub at
  [body 0, to_jnz, jnzT, to_group]
private c0_subexpr! k1PropWatchVisitSub from k1PropWatchLoopSub at
  [body 0, to_jnz, jnzT]
private c0_subexpr_slice! k1PropVisitHeadSub from k1PropWatchVisitSub at []
  cut [contConfl at [to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzT],
       contBin0  at [to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzF],
       contNb    at [to_jnz, jnzF, to_jnz, jnzF]]

private theorem k1_prop_visit_head_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {oVals oWLink : BitVec 64} {vals : List (BitVec 8)} {wl0 : List (BitVec 32)}
    {L1 : Cont [i32, i64, i64, i32, i32]} {te1 w1 : BitVec 32} {tk1 vis1 : BitVec 64}
    {R_v : Mem 64 → Prop} {m1 : Mem 64}
    {contConfl : BitVec 32 → BitVec 64 → BitVec 32 → Expr Val Cont [i32]}
    {contBin0 : BitVec 32 → BitVec 64 → BitVec 32 → BitVec 8 → BitVec 32 → Expr Val Cont [i32]}
    {contNb : BitVec 32 → BitVec 32 → BitVec 64 → BitVec 32 → Expr Val Cont [i32]}
    (hw_wl_ev : 2 * w1.toNat < wl0.length)
    (hw_wl_od : 2 * w1.toNat + 1 < wl0.length)
    (_hw1_lt : 2 * w1.toNat < 131072)
    (_hbv_vals : ((wl0[2 * w1.toNat + 1]'hw_wl_od) &&& (2147483647 : BitVec 32)).toNat <
      vals.length)
    (hbv_mod : (wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31 < vals.length)
    (hm1_v : (array (t := i8) oVals vals ⋆ (array (t := i32) oWLink wl0 ⋆ R_v)) m1)
    (_h1 : L1 (te1, tk1, vis1 + 1#64, w1, wl0[2 * w1.toNat]'hw_wl_ev, ()) m1)
    (h2 : ¬wl0[2 * w1.toNat + 1]'hw_wl_od &&& 0x80000000#32 = 0#32 →
      BitVec.setWidth 32 (vals[(wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31]'hbv_mod) =
        BitVec.ofNat 32 2 →
      wp Γ Q X (contConfl (wl0[2 * w1.toNat]'hw_wl_ev) (vis1 + 1#64)
        (w1 >>> (OfNat.ofNat 1 : BitVec 32))) m1)
    (h3 : ¬wl0[2 * w1.toNat + 1]'hw_wl_od &&& 0x80000000#32 = 0#32 →
      BitVec.setWidth 32 (vals[(wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31]'hbv_mod) ≠
        BitVec.ofNat 32 1 →
      BitVec.setWidth 32 (vals[(wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31]'hbv_mod) ≠
        BitVec.ofNat 32 2 →
      wp Γ Q X (contBin0 (wl0[2 * w1.toNat]'hw_wl_ev) (vis1 + 1#64)
        (wl0[2 * w1.toNat + 1]'hw_wl_od &&& (2147483647 : BitVec 32))
        (vals[(wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31]'hbv_mod)
        (w1 >>> (OfNat.ofNat 1 : BitVec 32))) m1)
    (h4 : wl0[2 * w1.toNat + 1]'hw_wl_od &&& 0x80000000#32 = 0#32 →
      wp Γ Q X (contNb (w1 <<< (OfNat.ofNat 1 : BitVec 32)) (wl0[2 * w1.toNat]'hw_wl_ev)
        (vis1 + 1#64) (w1 >>> (OfNat.ofNat 1 : BitVec 32))) m1) :
    wp Γ Q X (k1PropVisitHeadSub oVals oWLink (L1, ()) te1 tk1 vis1 w1
      contConfl contBin0 contNb) m1 := by
  dsimp only [k1PropVisitHeadSub]
  sym =>
    fsteps_nogrp
    · ftactic => exact h2 ‹_› ‹_›
    · ftactic => exact h3 ‹_› ‹_› ‹_›
    · ftactic => exact h4 ‹_›

private theorem k1_prop_watch_visit {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks ks1 : KittenState} {prop te nl te1 prev1 w1 hdrTe1 : BitVec 32} {tk1 vis1 : BitVec 64}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo : List Nat}
    {L1 : Cont [i32, i64, i64, i32, i32]} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid)
    (hsi1 : K1PropStateInv E P ks prop te1 ks1)
    (hkl1 : ks1.lvl = ks.lvl)
    (hte_le : te.toNat ≤ te1.toNat)
    (hprop_lt : prop.toNat < te.toNat)
    (hnl_lt1 : nl.toNat < 2 * ks1.nv.toNat)
    (hnl_f1 : ks1.vals[nl.toNat]? = some 2#8)
    (hwc1 : K1WChainCursor ks1 nl.toNat chains wslot done todo prev1 w1)
    (hw_ne : w1 ≠ 0xFFFFFFFF#32)
    (hm1 : K1PropBox E kPtr (k1PropHdrState ks.prop hdrTe1 ks1) ks1 R m1)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks ks' confl → (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m')
    (hL1 : ∀ (st' : K1L1St) (m' : Mem 64), st'.todo.length < todo.length →
      K1PropStateInv E P ks prop st'.te1 st'.ks1 ∧
      st'.ks1.lvl = ks.lvl ∧ te.toNat ≤ st'.te1.toNat ∧
      st'.ks1.vals[nl.toNat]? = some 2#8 ∧
      K1WChainCursor st'.ks1 nl.toNat st'.chains st'.wslot st'.done st'.todo st'.prev1 st'.w1 ∧
      K1PropBox E kPtr (k1PropHdrState ks.prop st'.hdrTe st'.ks1) st'.ks1 R m' →
      L1 (st'.te1, st'.tk1, st'.vis1, st'.prev1, st'.w1, ()) m') :
    wp Γ Q X
      (k1PropWatchVisitSub kPtr
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oVals))
        (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        (prop + 1#32) nl (L1, ()) te1 tk1 vis1 prev1 w1) m1 := by
  have _hev := kittenSub_effV_bounds hE
  have _hmc := kittenSub_maxCl_bounds hE
  have hsh1 := kittenInv_shapes_at hE hsi1.inv hsi1.mv_eq
  have hcl1 := kittenInv_clauses_at hE hsi1.inv hsi1.mv_eq
  have hnv1 := hcl1.nv_le
  have hnc1 := hcl1.nc_le
  obtain ⟨w0, todo', hw0_len, rfl, hw_bn, hw0_nc, hw0_mc, hw0_nat,
    hw0_div2, hws_lt, _hws_xor, hsz_ge, har_slot, hbv_nv, hbv_mem,
    hbin_iff, hbin_eq, htail_wc⟩ := hwc1.step_unfold hE hnc1 hnl_lt1 hw_ne
  have hwc_bn : K1WChainCursor ks1 nl.toNat chains wslot done
      (w0 :: todo') prev1 (BitVec.ofNat 32 w0) := by
    rw [hw_bn] at hwc1; exact hwc1
  obtain ⟨hwl_eq, hw_wl_ev, hw_wl_od⟩ := k1_prop_wl_idx hE hsh1 hw0_nat hw0_len
  obtain ⟨wl0, hwl0⟩ : ∃ wl0, wl0 = kittenInterleave ks1.wnext ks1.wblit := ⟨_, rfl⟩
  have hm1_v := hm1
  rw [k1p_box_visit] at hm1_v
  rw [← hwl0] at hm1_v hw_wl_ev hw_wl_od
  obtain ⟨hwb_eq, hnxt_eq, hbv_vals, hbv_mod⟩ := k1_prop_wl_get
    hsh1 hwl_eq hw0_nat hw0_len hw0_mc hwl0 hbv_nv hnv1
  have hwc1' : K1WChainCursor ks1 nl.toNat chains wslot
      (done ++ [w0]) todo' w1 (wl0[2 * w1.toNat]'hw_wl_ev) := by
    have hwc' := k1WatchSkip_cursor hE hsh1 hwc_bn hw0_len
    rw [← hnxt_eq, hw_bn]; exact hwc'
  have _hw1_mc : w1.toNat < 2 * E.maxCl := hw0_nat ▸ hw0_mc
  have _hbv_ofnat :
      (wl0[2 * w1.toNat + 1]'hw_wl_od &&& (2147483647 : BitVec 32)).toNat < ks1.vals.length :=
    hbv_vals
  rw [k1PropVisitHeadSub_eq]
  refine k1_prop_visit_head_wp hw_wl_ev hw_wl_od (by wnf_omega) hbv_vals hbv_mod hm1_v
    (hL1 ⟨chains, wslot, done ++ [w0], todo', te1, tk1, vis1 + 1#64, w1,
      wl0[2 * w1.toNat]'hw_wl_ev, hdrTe1, ks1⟩ m1 (Nat.lt_succ_self _)
      ⟨hsi1, hkl1, hte_le, hnl_f1, hwc1', hm1⟩)
    (fun hc_nb0 hc2 => ?_)
    (fun hc_nb0 hraw1 hraw2 => ?_)
    (fun hc_b0 => ?_)
  · clear hm1_v
    have hblit_nb : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32 := by rwa [← hwb_eq]
    have hbv_eq : (wl0[2 * w1.toNat + 1]'hw_wl_od &&& 0x7FFFFFFF#32) =
        (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32) := by rw [hwb_eq]
    have hbv_f : ks1.vals[(ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat]? = some 2#8 := by
      have hu2 := k1_u8_of_sw32 (by decide) hc2
      rw [← hbv_eq, FC.bv32_and_7fffffff_toNat, List.getElem?_eq_getElem hbv_mod, hu2]
    obtain ⟨hprop1_le, hcid_ne, hcid_nc, hconfl⟩ :=
      k1_prop_bin_confl_hyps hE hsi1 hw0_nc hws_lt hw0_div2
        (by wnf_omega) har_slot hbin_iff hbin_eq hnl_f1 hblit_nb hbv_f
    exact k1_prop_tail_commit (tk := tk1) (vis := vis1 + 1#64) hE
      { hsi1 with prop_le := hprop1_le }
      (by
        change KittenWChain ks1.wnext (wl0[2 * w1.toNat]'hw_wl_ev) todo'
        rw [← hnxt_eq]; exact htail_wc)
      (fun h => absurd h hcid_ne)
      (fun _ => ⟨hcid_nc, hconfl⟩) hm1 hQ
  · clear hm1_v
    obtain ⟨bv, hbv_def⟩ : ∃ bv,
        bv = wl0[2 * w1.toNat + 1]'hw_wl_od &&& 0x7FFFFFFF#32 := ⟨_, rfl⟩
    have hbv_vals_bv : bv.toNat < ks1.vals.length := by rw [hbv_def]; exact hbv_vals
    have hbv_mod_eq : (wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31 = bv.toNat := by
      rw [hbv_def, FC.bv32_and_7fffffff_toNat]
    have hblit_nb : ¬ks1.wblit[w0]?.getD 0#32 &&& 0x80000000#32 = 0#32 := by rwa [← hwb_eq]
    have hbv_eq : bv = (ks1.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32) := by rw [hbv_def, hwb_eq]
    have hc1 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals_bv) ≠ BitVec.ofNat 32 1 := by
      simpa only [hbv_mod_eq] using hraw1
    have hc2 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals_bv) ≠ BitVec.ofNat 32 2 := by
      simpa only [hbv_mod_eq] using hraw2
    obtain ⟨hbv_nv', hbv_0, hl0, hcid_ne, hcid_ok'⟩ :=
      k1_prop_bin0_setup hE hsi1 hw0_nc hws_lt hw0_div2 har_slot hbv_eq hbv_nv hbv_mem
        hbin_iff hbin_eq hnl_lt1 hnl_f1 hblit_nb hc1 hc2
    refine wp_join_group (ts := [i32])
      (fun arg m2 => ∃ (ks' : KittenState) (hdrTe' : BitVec 32) (wslot' : Nat → Nat),
        arg.1 = ks'.trl_end ∧
        K1PropStateInv E P ks prop ks'.trl_end ks' ∧
        te1.toNat ≤ ks'.trl_end.toNat ∧
        ks'.vals[nl.toNat]? = some 2#8 ∧
        K1WChainCursor ks' nl.toNat chains wslot'
          (done ++ [w0]) todo' w1 (wl0[2 * w1.toNat]'hw_wl_ev) ∧
        K1PropBox E kPtr (k1PropHdrState ks.prop hdrTe' ks') ks' R m2) ?_ ?_
    · rintro _ ⟨te2, ⟨⟩⟩ m2 ⟨ks', hdrTe', wslot', rfl, hsi', hte', hnl', hwc'', hm'⟩
      rw [Blocks.get_here]
      exact hL1 ⟨chains, wslot', done ++ [w0], todo', ks'.trl_end, tk1, vis1 + 1#64, w1,
        wl0[2 * w1.toNat]'hw_wl_ev, hdrTe', ks'⟩ m2 (Nat.lt_succ_self _)
        ⟨hsi', hsi'.pres.lvl, Nat.le_trans hte_le hte', hnl', hwc'', hm'⟩
    · intro Js hJs
      sym =>
        fstep; fstep; fstep; fstep; fstep
        · ftactic =>
            have hbv_g : ∀ h,
                (wl0[2 * w1.toNat + 1]'h &&& (2147483647 : BitVec 32)) = bv :=
              fun _ => hbv_def.symm
            try rw [hbv_g _]
            try rw [show wl0[2 * w1.toNat + 1]'hw_wl_od &&& 0x7FFFFFFF#32 = bv from hbv_def.symm]
            exact k1_prop_assign_or_call (ks0 := ks) (ks := ks1) Js hAssign hE hsi1 hnl_lt1
              hnl_f1 hwc1' hbv_nv' hbv_0 hl0 hcid_ne hcid_ok' hm1
              fun ks' hdrTe' wslot' m' hsi' hte' hnl' hwc'' hm' =>
                hJs _ m' ⟨ks', hdrTe', wslot', rfl, hsi', hte', hnl', hwc'', hm'⟩
        · ftactic =>
            have hbv_ne0 : ks1.vals[bv.toNat]'hbv_vals_bv ≠ 0#8 := fun h => by
              have hraw0 : BitVec.setWidth 32
                  (ks1.vals[(wl0[2 * w1.toNat + 1]'hw_wl_od).toNat % 2 ^ 31]'hbv_mod) ≠
                  BitVec.ofNat 32 0 := by assumption
              have hc0 : BitVec.setWidth 32 (ks1.vals[bv.toNat]'hbv_vals_bv) ≠
                  BitVec.ofNat 32 0 := by simpa only [hbv_mod_eq] using hraw0
              apply hc0; rw [h]; decide
            rw [List.getElem?_eq_getElem hbv_vals_bv] at hbv_0
            exact absurd (Option.some.inj hbv_0) hbv_ne0
  · clear hm1_v
    have hsz_ne2 : kittenClauseSize ks1 (w1.toNat / 2) ≠ 2 := by
      rw [hw0_nat]; intro h; rw [← hbin_iff, ← hwb_eq] at h; exact h hc_b0
    sym =>
      fstep; fstep; fstep
      ftactic =>
        exact k1_prop_nonbin_load L1 hAssign hE hsi1 (by wnf_omega) hnl_lt1 hnl_f1 hw_ne
          (by rw [hw0_nat]; exact hwc1)
          (by rw [hw0_nat]; exact hw0_len)
          (by rw [hw0_nat]; wnf_omega)
          (by rw [hw0_nat]; exact hw0_mc)
          (by rw [hw0_nat]; exact hws_lt) rfl
          (by
            change wl0[2 * w1.toNat]'hw_wl_ev = ks1.wnext[w1.toNat]?.getD 0#32
            rw [← hnxt_eq, hw0_nat])
          (by
            change KittenWChain ks1.wnext (wl0[2 * w1.toNat]'hw_wl_ev) todo'
            rw [← hnxt_eq]; exact htail_wc)
          (by rw [hw0_nat]; exact hsz_ge) hsz_ne2
          (by rw [hw0_nat]; exact har_slot) hm1 hQ
          (fun chains' wslot' done' prev' ks' hdrTe' m' hsi' hte' hnl' hwc' hm' =>
            hL1 ⟨chains', wslot', done', todo', ks'.trl_end, tk1 + 1#64, vis1 + 1#64,
              prev', wl0[2 * w1.toNat]'hw_wl_ev, hdrTe', ks'⟩ m' (Nat.lt_succ_self _)
              ⟨hsi', hsi'.pres.lvl, Nat.le_trans hte_le hte', hnl', hwc', hm'⟩)

private theorem k1_prop_watch_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks ksW : KittenState} {prop te hdrTe nl whead0 : BitVec 32} {ticks : BitVec 64}
    {L0 : Cont [i32, i32, i64]} {R : Mem 64 → Prop} {mW : Mem 64}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid)
    (hsiW : K1PropStateInv E P ks prop te ksW)
    (hklW : ksW.lvl = ks.lvl)
    (hprop_lt : prop.toNat < te.toNat)
    (hnl_nv : nl.toNat < 2 * ksW.nv.toNat)
    (hnl_f : ksW.vals[nl.toNat]? = some 2#8)
    (hwhead0 : ksW.whead[nl.toNat]? = some whead0)
    (hmW : K1PropBox E kPtr (k1PropHdrState ks.prop hdrTe ksW) ksW R mW)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks ks' confl → (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m')
    (hL0 : ∀ (st' : K1L0St) (m' : Mem 64),
      st'.ks.nv.toNat - st'.prop.toNat < ksW.nv.toNat - prop.toNat →
      K1PropStateInv E P ks st'.prop st'.te st'.ks ∧
      st'.ks.lvl = ks.lvl ∧
      K1PropBox E kPtr (k1PropHdrState ks.prop st'.hdrTe st'.ks) st'.ks R m' →
      L0 (st'.prop, st'.te, st'.ticks, ()) m') :
    wp Γ Q X
      (k1PropWatchLoopSub kPtr
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oVals))
        (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        (L0, ()) te ticks (prop + 1#32) nl whead0) mW := by
  have hshW := kittenInv_shapes_at hE hsiW.inv hsiW.mv_eq
  have hnvW := (kittenInv_clauses_at hE hsiW.inv hsiW.mv_eq).nv_le
  obtain ⟨chains0, wslot0, hwc0⟩ := K1WChainCursor.init hE hshW hnvW hsiW.inv.watches hnl_nv
  dsimp only [k1PropWatchLoopSub]
  refine wp_while_state (ts := [i32, i64, i64, i32, i32])
    (α := K1L1St)
    (fun st => (st.te1, st.tk1, st.vis1, st.prev1, st.w1, ()))
    (fun st => st.todo.length)
    (fun st m1 => K1PropStateInv E P ks prop st.te1 st.ks1 ∧
      st.ks1.lvl = ks.lvl ∧ te.toNat ≤ st.te1.toNat ∧
      st.ks1.vals[nl.toNat]? = some 2#8 ∧
      K1WChainCursor st.ks1 nl.toNat st.chains st.wslot st.done st.todo st.prev1 st.w1 ∧
      K1PropBox E kPtr (k1PropHdrState ks.prop st.hdrTe st.ks1) st.ks1 R m1) ?_ ?_
  · intro L1 hL1
    exact wp_jump_state
      (proj := fun st : K1L1St => (st.te1, st.tk1, st.vis1, st.prev1, st.w1, ()))
      ⟨chains0, wslot0, [], chains0[nl.toNat]?.getD [], te, ticks, 0#64, 0xFFFFFFFF#32,
        whead0, hdrTe, ksW⟩
      rfl
      (hL1 _ mW ⟨hsiW, hklW, Nat.le_refl _, hnl_f, by
        rwa [hwhead0, Option.getD_some] at hwc0, hmW⟩)
  · rintro L1 ⟨chains, wslot, done, todo, te1, tk1, vis1, prev1, w1, hdrTe1, ks1⟩ m1
      ⟨hsi1, hkl1, hte_le, hnl_f1, hwc1, hm1⟩ hL1
    dsimp only at hsi1 hkl1 hte_le hnl_f1 hwc1 hm1 ⊢
    rw [Blocks.get_here]
    have hnl_lt1 : nl.toNat < 2 * ks1.nv.toNat := by
      rw [hsi1.pres.nv, ← hsiW.pres.nv]; exact hnl_nv
    sym =>
      fstep
      fstep
      · ftactic =>
          have hw_ne : w1 ≠ 0xFFFFFFFF#32 := by assumption
          exact k1_prop_watch_visit hAssign hE hsi1 hkl1 hte_le hprop_lt hnl_lt1 hnl_f1 hwc1
            hw_ne hm1 hQ hL1
      · ftactic =>
          obtain ⟨hprop1_le, hdec⟩ := k1_prop_l1_exit_hyps hsiW hsi1 (by wnf_omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL0 ⟨prop + 1#32, te1, tk1 + (vis1 >>> (4#64 : BitVec 64)) + 1#64,
                hdrTe1, ks1⟩ m1 hdec ⟨{ hsi1 with prop_le := hprop1_le }, hkl1, hm1⟩

private theorem k1_prop_main_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {prop0 : BitVec 32} {ticks0 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid)
    (hsiPre : K1PropStateInv E P ks prop0 ks.trl_end ks)
    (hm : K1PropBox E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks ks' confl → (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m') :
    wp Γ Q X
      (k1PropMainLoopSub kPtr ks.trl_end
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oVals))
        (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        prop0 ticks0
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
        (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))) m := by
  refine wp_while_state (ts := [i32, i32, i64]) (α := K1L0St)
    (fun st => (st.prop, st.te, st.ticks, ()))
    (fun st => st.ks.nv.toNat - st.prop.toNat)
    (fun st mW => K1PropStateInv E P ks st.prop st.te st.ks ∧
      st.ks.lvl = ks.lvl ∧
      K1PropBox E kPtr (k1PropHdrState ks.prop st.hdrTe st.ks) st.ks R mW) ?_ ?_
  · intro L0 hL0
    exact wp_jump_state (proj := fun st : K1L0St => (st.prop, st.te, st.ticks, ()))
      ⟨prop0, ks.trl_end, ticks0, ks.trl_end, ks⟩ rfl
      (hL0 _ m ⟨hsiPre, rfl, hm⟩)
  · rintro L0 ⟨prop, te, ticks, hdrTe, ksW⟩ mW ⟨hsiW, hklW, hmW⟩ hL0
    dsimp only at hsiW hklW hmW ⊢
    rw [Blocks.get_here]
    sym =>
      fstep
      fstep
      · ftactic =>
          have hprop_lt : prop.toNat < te.toNat := by assumption
          obtain ⟨hprop_trl, hnl_nv, hnl_wh, hnl_f⟩ := k1_prop_nl_setup hE hsiW hprop_lt
          have hmW_v := hmW
          rw [k1p_box_trl_wh] at hmW_v
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hmW_v
              exact k1_prop_watch_loop hAssign hE hsiW hklW hprop_lt hnl_nv hnl_f
                (List.getElem?_eq_getElem hnl_wh) hmW hQ hL0
      · ftactic =>
          have hpe_ge : ¬ prop.toNat < te.toNat := by assumption
          have hprop_eq_te : prop = te := BitVec.eq_of_toNat_eq (by
            have := hsiW.prop_le; rw [hsiW.te_eq] at this; wnf_omega)
          dsimp only
          exact k1_prop_commit hE hsiW hprop_eq_te hmW fun tk' m' hpost hm' =>
            hQ _ _ _ hpost (by rw [kittenMem_eq_prop_fr]; exact hm')

private theorem k1_prop_outer_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hm_orig : (kittenMem E kPtr ks ⋆ R) m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks ks' confl → (kittenMem E kPtr ks' ⋆ R) m' → Q (confl, ()) m')
    (hcont : ∀ prop0 ticks0,
      K1PropStateInv E P ks prop0 ks.trl_end ks →
      K1PropBox E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R m →
      wp Γ Q X
        (cont ks.trl_end
          (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
          (kPtr + BitVec.ofNat 64 (4 * E.oVals))
          (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          prop0 ticks0
          (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
          (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
          (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
          (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
          (kPtr + BitVec.ofNat 64 (4 * E.oArena))) m) :
    wp Γ Q X (k1PropOuterSub kPtr cont) m := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hsi0 := K1PropStateInv.init hinv hmv hsync
  have hm := hm_orig
  rw [kittenMem_eq_prop_fr] at hm
  have hmB0 : K1PropBox E kPtr ks ks R m := hm
  have hmB : K1PropBox E kPtr (k1PropHdrState ks.prop ks.trl_end ks) ks R m := hm
  clear hm
  rw [k1p_box_hdr] at hmB0
  dsimp only [k1PropOuterSub]
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hmB0 hmB
        have hc : ((kittenHdrWords ks)[16 / 4]'(by rw [hkh]; decide)).toNat ≤
            ((kittenHdrWords ks)[12 / 4]'(by rw [hkh]; decide)).toNat := by assumption
        have hpe : ks.trl_end.toNat ≤ ks.prop.toNat := by
          dsimp only [kittenHdrWords] at hc; exact hc
        have hpe_le := hinv.assign.prop_le
        have hpost := k1_prop_post_of (tk' := ks.ticks) hE hsi0
          (fun _ => BitVec.eq_of_toNat_eq (by wnf_omega)) (fun h => absurd rfl h)
        exact hQ 0xFFFFFFFF#32 ks m hpost hm_orig
    · ftactic =>
        clear hm_orig
        rw [show (kittenHdrWords ks)[12 / 4]'(by rw [hkh]; decide) = ks.prop from rfl,
          show (kittenHdrWords ks)[16 / 4]'(by rw [hkh]; decide) = ks.trl_end from rfl,
          show (kittenHdrWords ks)[84 / 4]'(by rw [hkh]; decide) = E.mv32 from hmv,
          k1_ptr_trl kPtr hE, k1_ptr_vals_of_trl kPtr hE, k1_ptr_whead_step kPtr hE]
        refine wp_join_group (ts := [i32, i64])
          (fun pt mPre => mPre = m ∧ K1PropStateInv E P ks pt.1 ks.trl_end ks)
          (?_) (fun Jbrk hJbrk => k1_prop_predrain_loop Jbrk hE hsi0 hmB hJbrk)
        rintro _ ⟨prop0, ticks0, ⟨⟩⟩ _ ⟨rfl, hsiPre⟩
        dsimp only at hsiPre ⊢
        rw [Blocks.get_here]
        sym =>
          fstep
          fstep
          · ftactic =>
              clear hmB0
              have hge : ks.trl_end.toNat ≤ prop0.toNat := by assumption
              have hprop_eq : prop0 = ks.trl_end :=
                BitVec.eq_of_toNat_eq (by have := hsiPre.prop_le; wnf_omega)
              dsimp only
              exact k1_prop_predrain_commit hE hsiPre hprop_eq hmB fun tk' m' hpost hm' =>
                hQ _ _ _ hpost (by rw [kittenMem_eq_prop_fr]; exact hm')
          · ftactic =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hmB0
                  dsimp only
                  rw [show (kittenHdrWords ks)[92 / 4]'(by rw [hkh]; decide) = E.mc32 from
                      hcl.max_cl_eq,
                    k1_ptr_wlink_step kPtr hE, k1_ptr_cloff_step kPtr hE,
                    k1_ptr_clsz_step kPtr hE, k1_ptr_wtail_step kPtr hE,
                    k1_ptr_arena_of_wtail kPtr hE]
                  exact hcont prop0 ticks0 hsiPre hmB

public theorem kitten_propagate_wp (Γ : Env)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (_hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenPropagateSpec args m Q X →
      Func.wp Γ kitten_propagate_body args m Q X := by
  rintro ⟨kPtr, ⟨⟩⟩ m Q X ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync⟩, hm, hQ⟩
  unfold Func.wp
  rw [k1PropOuterSub_eq]
  exact k1_prop_outer_wp hE hinv hmv hsync hm hQ fun prop0 ticks0 hsiPre hmB =>
    k1_prop_main_loop hAssign hE hsiPre hmB hQ
end LeanQbe.T.Examples.Kissat.Proofs.Kitten
