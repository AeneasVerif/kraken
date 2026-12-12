/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_record_extend
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_record_extend`
(`Proofs.Compact.kissat_compact_record_extend`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext hiding bv64_add1_toNat bv64_mul4_div4
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private def cntFix (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (hi : Nat) : Nat :=
  (List.range hi).countP (fun u =>
    decide (lvl[u]?.getD 0#32 = 0#32 ∧ vals[2 * u]?.getD 0#8 ≠ 0#8))

private theorem cntFix_step (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (u : Nat) :
    cntFix vals lvl (u + 1) =
      cntFix vals lvl u +
        (if lvl[u]?.getD 0#32 = 0#32 ∧ vals[2 * u]?.getD 0#8 ≠ 0#8 then 1 else 0) := by
  dsimp only [cntFix]
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  by_cases hne : lvl[u]?.getD 0#32 = 0#32 ∧ vals[2 * u]?.getD 0#8 ≠ 0#8 <;> simp [hne]

private theorem cntFix_mono (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    {a b : Nat} (hab : a ≤ b) :
    cntFix vals lvl a ≤ cntFix vals lvl b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, cntFix_step]
    exact Nat.le_trans (ih (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

/-! ## Polymorphic 5-Atom Frame Permutations -/

private theorem cre_focus_hdr {H A1 A2 A3 A4 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ R) m) :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) m := by
  framecalc

private theorem cre_unfocus_hdr {H A1 A2 A3 A4 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) m) :
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ R) m := by
  framecalc

private theorem cre_to_l1 {H A1 A2 A3 A4 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) m) :
    (A1 ⋆ (A2 ⋆ (H ⋆ (A3 ⋆ (A4 ⋆ R))))) m := by
  framecalc

private theorem cre_to_l2 {H A1 A2 A3 A4 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) m) :
    (A1 ⋆ (A2 ⋆ (A4 ⋆ (A3 ⋆ (H ⋆ R))))) m := by
  framecalc

private theorem cre_l2_to_tag {A1 A2 A4 A3 H R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A1 ⋆ (A2 ⋆ (A4 ⋆ (A3 ⋆ (H ⋆ R))))) m) :
    (A4 ⋆ (A3 ⋆ (H ⋆ (A1 ⋆ (A2 ⋆ R))))) m := by
  framecalc

private theorem cre_tag_to_l3 {A4 A3 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A4 ⋆ (A3 ⋆ Rest)) m) : (A3 ⋆ (A4 ⋆ Rest)) m := by
  framecalc

private theorem cre_l3_to_exit {A3 A4 H A1 A2 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A3 ⋆ (A4 ⋆ (H ⋆ (A1 ⋆ (A2 ⋆ R))))) m) :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) m := by
  framecalc

/-! ## Sub-AST Extraction -/

private c0_subexpr_slice! creGuard from kissat_compact_record_extend_body at []
  cut [kPastGuard at [to_jnz, jnzF, to_jnz, jnzF]]
private c0_subexpr crePastGuard from kissat_compact_record_extend_body
  at [to_jnz, jnzF, to_jnz, jnzF]
private c0_subexpr_slice! creLoads from crePastGuard at [] cut [kL1 at [to_group]]
private c0_subexpr creG1 from crePastGuard at [to_group]
private c0_subexpr! creL1Body from creG1 at [body 0]
private c0_subexpr_slice! creHead1 from creL1Body at []
  cut [kIn1 at [to_jnz, jnzT], kOut1 at [to_jnz, jnzF]]
private c0_subexpr creL1In from creL1Body at [to_jnz, jnzT]
private c0_subexpr creAfter1 from creL1Body at [to_jnz, jnzF]
private c0_subexpr_slice! creNeedChk from creAfter1 at []
  cut [kL2Pre at [to_jnz, jnzF, to_group]]
private c0_subexpr creG2 from creAfter1 at [to_jnz, jnzF, to_group]
private c0_subexpr! creL2Body from creG2 at [body 0]
private c0_subexpr_slice! creHead2 from creL2Body at []
  cut [kIn2 at [to_jnz, jnzT], kOut2 at [to_jnz, jnzF]]
private c0_subexpr creL2In from creL2Body at [to_jnz, jnzT]
private c0_subexpr creAfter2 from creL2Body at [to_jnz, jnzF]
private c0_subexpr_slice! creTagSt from creAfter2 at [] cut [kL3 at [to_group]]
private c0_subexpr creG3 from creAfter2 at [to_group]
private c0_subexpr! creL3Body from creG3 at [body 0]
private c0_subexpr_slice! creHead3 from creL3Body at []
  cut [kIn3 at [to_jnz, jnzT], kOut3 at [to_jnz, jnzF]]
private c0_subexpr creL3In from creL3Body at [to_jnz, jnzT]
private c0_subexpr creExit from creL3Body at [to_jnz, jnzF]

/-! ## Standalone 1–3 Atom Slice Lemmas -/

private theorem creGuard_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp old_cv ncv : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kPastGuard : Expr Val Cont [Ty.bool]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hFail : Q (false, ()) m)
    (hOk : wp Γ Q X kPastGuard m) :
    wp Γ Q X (creGuard hp old_cv ncv kPastGuard) m := by
  unfold creGuard
  sym =>
    fsteps_nogrp
    ftactic => exact hOk

private theorem creLoads_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kL1 : Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [Ty.bool]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kL1 h.values h.level h.work_stk2 h.extend_stk) m) :
    wp Γ Q X (creLoads hp kL1) m := by
  unfold creLoads
  sym =>
    fsteps_nogrp
    ftactic => exact hk

private theorem creL1In_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {p_vals p_lvl nfix v : BitVec 64} {Js : Tup Cont [[i64, i64]]}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    {old_cv : Nat}
    (hold_lt : old_cv < 2 * 268435456) (hv_lt : v.toNat < old_cv) (hnf_le : nfix.toNat ≤ v.toNat)
    (hv_len : 2 * old_cv ≤ vals.length) (hlvl_len : old_cv ≤ lvl.length)
    (hm : (array (t := i8) p_vals vals ⋆ (array (t := i32) p_lvl lvl ⋆ R_sub)) m)
    (hk : ∀ nfix' : BitVec 64,
      (v + 1).toNat = v.toNat + 1 →
      nfix'.toNat ≤ (v + 1).toNat →
      nfix'.toNat = nfix.toNat +
        (if lvl[v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v.toNat]?.getD 0#8 ≠ 0#8 then 1 else 0) →
      Js.1 (nfix', v + 1, ()) m) :
    wp Γ Q X (creL1In p_vals p_lvl Js nfix v) m := by
  have hv1_eq : (v + 1).toNat = v.toNat + 1 := bv64_add1_toNat (by omega)
  have hnf1_eq : (nfix + 1).toNat = nfix.toNat + 1 := bv64_add1_toNat (by omega)
  have hv_lvl : v.toNat < lvl.length := by omega
  have hv4_div : v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = v.toNat := by omega
  have h2v_eq : (v <<< (1 : BitVec 64)).toNat = 2 * v.toNat := bv64_shl1_bv_toNat (by omega)
  have h2v_lt : (v <<< (1 : BitVec 64)).toNat < vals.length := by rw [h2v_eq]; omega
  unfold creL1In
  refine wp_join_group (ts := [i64])
    (fun (nfix', ()) mJ => mJ = m ∧ nfix'.toNat ≤ (v + 1).toNat ∧
      nfix'.toNat = nfix.toNat +
        (if lvl[v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v.toNat]?.getD 0#8 ≠ 0#8 then 1 else 0))
    (fun _ ⟨nfix', ⟨⟩⟩ mJ ⟨hmJ, hle, hcnt⟩ => by
      subst hmJ; rw [Blocks.get_here]; dsimp only
      sym => fsteps_nogrp; ftactic => exact hk nfix' hv1_eq hle hcnt)
    ?_
  intro _ _
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hl0 : lvl[v.toNat]?.getD 0#32 = 0#32 := by
          rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]
          simpa [hv4_div] using
            (by assumption : lvl[v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega) = 0#32)
        have hsext : (vals[(v <<< (1 : BitVec 64)).toNat]'h2v_lt).signExtend 32 ≠ 0#32 := by
          simpa using hc
        have hnz : lvl[v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v.toNat]?.getD 0#8 ≠ 0#8 := by
          refine ⟨hl0, ?_⟩
          rw [List.getElem?_eq_getElem (by omega : 2 * v.toNat < vals.length), Option.getD_some]
          intro hz; apply hsext
          rw [show (vals[(v <<< (1 : BitVec 64)).toNat]'h2v_lt) = 0#8 by
            simpa only [h2v_eq] using hz]; rfl
        exact ⟨rfl, by rw [hv1_eq, hnf1_eq]; omega, by rw [hnf1_eq, ite_eq_left hnz]⟩
    · ftactic =>
        have hsext : (vals[(v <<< (1 : BitVec 64)).toNat]'h2v_lt).signExtend 32 = 0#32 := by
          simpa using hc
        have hze : ¬ (lvl[v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v.toNat]?.getD 0#8 ≠ 0#8) := by
          intro ⟨_, hne⟩
          rw [List.getElem?_eq_getElem (by omega : 2 * v.toNat < vals.length),
            Option.getD_some] at hne
          exact hne (bv8_sext32_eq0_of_eq0 (by simpa only [h2v_eq] using hsext))
        exact ⟨rfl, by rw [hv1_eq]; omega, by rw [ite_eq_right hze, Nat.add_zero]⟩
    · ftactic =>
        have hlne : lvl[v.toNat]?.getD 0#32 ≠ 0#32 := by
          rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]
          simpa [hv4_div] using hc
        have hze : ¬ (lvl[v.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v.toNat]?.getD 0#8 ≠ 0#8) :=
          fun ⟨hl0, _⟩ => hlne hl0
        exact ⟨rfl, by rw [hv1_eq]; omega, by rw [ite_eq_right hze, Nat.add_zero]⟩

private def CreL1Inv (old_cv : Nat) (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (m0 : Mem 64) (st : BitVec 64 × BitVec 64) (m : Mem 64) : Prop :=
  m = m0 ∧ st.2.toNat ≤ old_cv ∧ st.1.toNat ≤ st.2.toNat ∧
    st.1.toNat = cntFix vals lvl st.2.toNat

private theorem creG1_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp old_cv ncv p_vals p_lvl p_ws2 p_ext : BitVec 64}
    {vals : List (BitVec 8)} {lvl : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hold_lt : old_cv.toNat < 2 * 268435456)
    (hv_len : 2 * old_cv.toNat ≤ vals.length) (hlvl_len : old_cv.toNat ≤ lvl.length)
    (hm : (array (t := i8) p_vals vals ⋆ (array (t := i32) p_lvl lvl ⋆ R_sub)) m)
    (hOut : ∀ nfix : BitVec 64,
      nfix.toNat ≤ old_cv.toNat → nfix.toNat = cntFix vals lvl old_cv.toNat →
      wp Γ Q X (creAfter1 hp old_cv ncv p_vals p_lvl p_ws2 p_ext nfix) m) :
    wp Γ Q X (creG1 hp old_cv ncv p_vals p_lvl p_ws2 p_ext) m := by
  unfold creG1
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => old_cv.toNat - st.2.toNat)
    (CreL1Inv old_cv.toNat vals lvl m) ?_ ?_
  · intro J hJ; rw [wp_jump]
    exact hJ (0#64, 0#64) m ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl⟩
  · rintro J ⟨nfix, v⟩ m1 ⟨hm1, hv_le, hnf_le, hcnt⟩ hL
    subst hm1
    dsimp only at hv_le hnf_le hcnt
    rw [Blocks.get_here]; dsimp only
    change wp Γ Q X (creL1Body hp old_cv ncv p_vals p_lvl p_ws2 p_ext (J, ()) nfix v) m1
    rw [creHead1_eq]; unfold creHead1
    sym =>
      fstep
      fstep
      · ftactic =>
          have hv_lt : v.toNat < old_cv.toNat := ‹_›
          change wp Γ Q X (creL1In p_vals p_lvl (J, ()) nfix v) m1
          refine creL1In_wp hold_lt hv_lt hnf_le hv_len hlvl_len hm
            (fun nfix' hv1_eq hle' hcnt' => ?_)
          exact hL (nfix', v + 1) m1 (by dsimp only; rw [hv1_eq]; omega)
            ⟨rfl, by dsimp only; rw [hv1_eq]; omega, hle',
              by dsimp only; rw [hv1_eq, cntFix_step, hcnt', hcnt]⟩
      · ftactic =>
          have hv_eq : v.toNat = old_cv.toNat := by have := ‹¬ v.toNat < old_cv.toNat›; omega
          exact hOut nfix (hv_eq ▸ hnf_le) (hv_eq ▸ hcnt)

private theorem creNeedChk_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp ncv nfix : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kL2Pre : Val i64 → Expr Val Cont [Ty.bool]}
    (hnf_lt : nfix.toNat < 2 * 268435456) (hncv_lt : ncv.toNat < 2 * 268435456)
    (hel_le : h.extend_len.toNat ≤ h.extend_cap.toNat) (hec_lt : h.extend_cap.toNat < 268435456)
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hFail : Q (false, ()) m)
    (hOk : nfix.toNat + ncv.toNat + 1 ≤ h.extend_cap.toNat - h.extend_len.toNat →
      wp Γ Q X (kL2Pre h.extend_len) m) :
    wp Γ Q X (creNeedChk hp ncv nfix kL2Pre) m := by
  unfold creNeedChk
  sym =>
    fsteps_nogrp
    ftactic =>
      have hneed_le : nfix.toNat + ncv.toNat + 1 ≤ h.extend_cap.toNat - h.extend_len.toNat := by
        have hcmp : (nfix + ncv + 1#64).toNat ≤ (h.extend_cap - h.extend_len).toNat := by
          bv_omega
        grind (instances := 0)
      exact hOk hneed_le

private theorem creL2In_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {p_vals p_lvl p_ext v2 p : BitVec 64} {Js : Tup Cont [[i64, i64]]}
    {vals : List (BitVec 8)} {lvl ext2 : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    {old_cv : Nat}
    (hold_lt : old_cv < 2 * 268435456) (hv2_lt : v2.toNat < old_cv)
    (hv_len : 2 * old_cv ≤ vals.length) (hv_lt : vals.length < 2 ^ 62)
    (hlvl_len : old_cv ≤ lvl.length) (hlvl_lt : lvl.length < 2 ^ 62)
    (hext_lt : ext2.length < 2 ^ 61)
    (hp_bd : lvl[v2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8 →
      p.toNat < ext2.length)
    (hm : (array (t := i8) p_vals vals ⋆
      (array (t := i32) p_lvl lvl ⋆ (array (t := i32) p_ext ext2 ⋆ R_sub))) m)
    (hk : ∀ (p' : BitVec 64) (extJ : List (BitVec 32)) (mJ : Mem 64),
      (v2 + 1).toNat = v2.toNat + 1 →
      p'.toNat = p.toNat +
        (if lvl[v2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8 then 1 else 0) →
      extJ.length = ext2.length →
      (array (t := i8) p_vals vals ⋆
        (array (t := i32) p_lvl lvl ⋆ (array (t := i32) p_ext extJ ⋆ R_sub))) mJ →
      Js.1 (v2 + 1, p', ()) mJ) :
    wp Γ Q X (creL2In p_vals p_lvl p_ext Js v2 p) m := by
  have hv2_1_eq : (v2 + 1).toNat = v2.toNat + 1 := bv64_add1_toNat (by omega)
  have hv2_lvl : v2.toNat < lvl.length := by omega
  have hv2_4_div : v2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = v2.toNat := by omega
  have h2v2_eq : (v2 <<< (1 : BitVec 64)).toNat = 2 * v2.toNat := bv64_shl1_bv_toNat (by omega)
  have h2v2_lt : (v2 <<< (1 : BitVec 64)).toNat < vals.length := by rw [h2v2_eq]; omega
  have _ := hv_lt; have _ := hlvl_lt; have _ := hext_lt
  unfold creL2In
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (p', ()) mJ =>
          p'.toNat = p.toNat +
            (if lvl[v2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8
              then 1 else 0) ∧
          ∃ extJ : List (BitVec 32), extJ.length = ext2.length ∧
            (array (t := i8) p_vals vals ⋆
              (array (t := i32) p_lvl lvl ⋆ (array (t := i32) p_ext extJ ⋆ R_sub))) mJ)
        (fun _ ⟨p', ⟨⟩⟩ mJ ⟨hp', extJ, hextJ, hmJ⟩ => by
          rw [Blocks.get_here]; dsimp only
          sym => fsteps_nogrp; ftactic => exact hk p' extJ mJ hv2_1_eq hp' hextJ hmJ)
        ?_
      intro _ _
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hl0 : lvl[v2.toNat]?.getD 0#32 = 0#32 := by
              rw [List.getElem?_eq_getElem hv2_lvl, Option.getD_some]
              simpa [hv2_4_div] using
                (by assumption : lvl[v2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega) = 0#32)
            have hsext :
                BitVec.signExtend 32 (vals[(v2 <<< (1 : BitVec 64)).toNat]'h2v2_lt) ≠ 0#32 := by
              simpa using hc
            have hnz2 : lvl[v2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8 := by
              refine ⟨hl0, ?_⟩
              rw [List.getElem?_eq_getElem (by omega : 2 * v2.toNat < vals.length),
                Option.getD_some]
              intro hz; apply hsext
              rw [show (vals[(v2 <<< (1 : BitVec 64)).toNat]'h2v2_lt) = 0#8 by
                simpa only [h2v2_eq] using hz]; rfl
            have hp_lt : p.toNat < ext2.length := hp_bd hnz2
            have hp1_eq : (p + 1).toNat = p.toNat + 1 := bv64_add1_toNat (by omega)
            have _ := hp_lt
            sym =>
              fsteps
              · ftactic =>
                  rename_i mJ extJ hpk hlenJ hmJ
                  exact ⟨by rw [hp1_eq, ite_eq_left hnz2], extJ, hlenJ, by framecalc using hmJ⟩
              · ftactic =>
                  rename_i mJ extJ hpk hlenJ hmJ
                  exact ⟨by rw [hp1_eq, ite_eq_left hnz2], extJ, hlenJ, by framecalc using hmJ⟩
        · ftactic =>
            have hsext :
                BitVec.signExtend 32 (vals[(v2 <<< (1 : BitVec 64)).toNat]'h2v2_lt) = 0#32 := by
              simpa using hc
            have hze2 : ¬ (lvl[v2.toNat]?.getD 0#32 = 0#32 ∧
                vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8) := by
              intro ⟨_, hne⟩
              rw [List.getElem?_eq_getElem (by omega : 2 * v2.toNat < vals.length),
                Option.getD_some] at hne
              exact hne (bv8_sext32_eq0_of_eq0 (by simpa only [h2v2_eq] using hsext))
            exact ⟨by rw [ite_eq_right hze2, Nat.add_zero], ext2, rfl, hm⟩
        · ftactic =>
            have hlne : lvl[v2.toNat]?.getD 0#32 ≠ 0#32 := by
              rw [List.getElem?_eq_getElem hv2_lvl, Option.getD_some]
              simpa [hv2_4_div] using hc
            have hze2 : ¬ (lvl[v2.toNat]?.getD 0#32 = 0#32 ∧
                vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8) := fun ⟨hl0, _⟩ => hlne hl0
            exact ⟨by rw [ite_eq_right hze2, Nat.add_zero], ext2, rfl, hm⟩

private def CreL2Inv (p_vals p_lvl p_ext : BitVec 64) (old_cv elen ext_len : Nat)
    (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (R_sub : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64) (m : Mem 64) : Prop :=
  st.1.toNat ≤ old_cv ∧ st.2.toNat = elen + cntFix vals lvl st.1.toNat ∧
  ∃ ext2 : List (BitVec 32), ext2.length = ext_len ∧
    (array (t := i8) p_vals vals ⋆
      (array (t := i32) p_lvl lvl ⋆ (array (t := i32) p_ext ext2 ⋆ R_sub))) m

private theorem creG2_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp old_cv ncv p_vals p_lvl p_ws2 p_ext p0 : BitVec 64}
    {vals : List (BitVec 8)} {lvl ext0 : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hold_lt : old_cv.toNat < 2 * 268435456)
    (hv_len : 2 * old_cv.toNat ≤ vals.length) (hv_lt : vals.length < 2 ^ 62)
    (hlvl_len : old_cv.toNat ≤ lvl.length) (hlvl_lt : lvl.length < 2 ^ 62)
    (hext_lt : ext0.length < 2 ^ 61)
    (hcap_ok : p0.toNat + cntFix vals lvl old_cv.toNat < ext0.length)
    (hm : (array (t := i8) p_vals vals ⋆
      (array (t := i32) p_lvl lvl ⋆ (array (t := i32) p_ext ext0 ⋆ R_sub))) m)
    (hOut : ∀ (p_end : BitVec 64) (ext2 : List (BitVec 32)) (m2 : Mem 64),
      p_end.toNat = p0.toNat + cntFix vals lvl old_cv.toNat →
      ext2.length = ext0.length →
      (array (t := i8) p_vals vals ⋆
        (array (t := i32) p_lvl lvl ⋆ (array (t := i32) p_ext ext2 ⋆ R_sub))) m2 →
      wp Γ Q X (creAfter2 hp ncv p_ws2 p_ext p_end) m2) :
    wp Γ Q X (creG2 hp old_cv ncv p_vals p_lvl p_ws2 p_ext p0) m := by
  unfold creG2
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => old_cv.toNat - st.1.toNat)
    (CreL2Inv p_vals p_lvl p_ext old_cv.toNat p0.toNat ext0.length vals lvl R_sub) ?_ ?_
  · intro J hJ; rw [wp_jump]
    exact hJ (0#64, p0) m ⟨Nat.zero_le _, by simp [cntFix], ext0, rfl, hm⟩
  · rintro J ⟨v2, p⟩ m2 ⟨hv2_le, hp_eq, ext2, hext2, hm2⟩ hL
    dsimp only at hv2_le hp_eq
    rw [Blocks.get_here]; dsimp only
    change wp Γ Q X (creL2Body hp old_cv ncv p_vals p_lvl p_ws2 p_ext (J, ()) v2 p) m2
    rw [creHead2_eq]; unfold creHead2
    sym =>
      fstep
      fstep
      · ftactic =>
          have hv2_lt : v2.toNat < old_cv.toNat := ‹_›
          have hp_bd : lvl[v2.toNat]?.getD 0#32 = 0#32 ∧ vals[2 * v2.toNat]?.getD 0#8 ≠ 0#8 →
              p.toNat < ext2.length := fun hnz => by
            have h1 := cntFix_step vals lvl v2.toNat
            rw [ite_eq_left hnz] at h1
            have h2 := cntFix_mono vals lvl (show v2.toNat + 1 ≤ old_cv.toNat by omega)
            omega
          change wp Γ Q X (creL2In p_vals p_lvl p_ext (J, ()) v2 p) m2
          refine creL2In_wp hold_lt hv2_lt hv_len hv_lt hlvl_len hlvl_lt (hext2 ▸ hext_lt)
            hp_bd hm2 (fun p' extJ mJ hv1_eq hp' hextJ hmJ => ?_)
          exact hL (v2 + 1, p') mJ (by dsimp only; rw [hv1_eq]; omega)
            ⟨by dsimp only; rw [hv1_eq]; omega,
              by dsimp only; rw [hv1_eq, cntFix_step, hp', hp_eq]; omega,
              extJ, hextJ.trans hext2, hmJ⟩
      · ftactic =>
          have hv2_eq : v2.toNat = old_cv.toNat := by have := ‹¬ v2.toNat < old_cv.toNat›; omega
          exact hOut p ext2 m2 (hv2_eq ▸ hp_eq) hext2 hm2

private theorem creTagSt_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {ncv p_ext p_end : BitVec 64} {ext2 : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    {kL3 : Val i64 → Expr Val Cont [Ty.bool]}
    (hp_lt : p_end.toNat < ext2.length) (hext_lt : ext2.length < 2 ^ 61)
    (hm : (array (t := i32) p_ext ext2 ⋆ R_sub) m)
    (hk : ∀ (ext2_tag : List (BitVec 32)) (m_tag : Mem 64),
      (p_end + 1).toNat = p_end.toNat + 1 →
      ext2_tag.length = ext2.length →
      (array (t := i32) p_ext ext2_tag ⋆ R_sub) m_tag →
      wp Γ Q X (kL3 (p_end + 1)) m_tag) :
    wp Γ Q X (creTagSt ncv p_ext p_end kL3) m := by
  have hp1_eq : (p_end + 1).toNat = p_end.toNat + 1 := bv64_add1_toNat (by omega)
  have _ := hp_lt; have _ := hext_lt
  unfold creTagSt
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_tag ext_tag _ hlen_tag hm_tag
      exact hk ext_tag m_tag hp1_eq hlen_tag hm_tag

private def CreL3Inv (p_ws2 p_ext : BitVec 64) (ncv p0 ext_len : Nat)
    (ws2 : List (BitVec 32)) (R_sub : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64) (m : Mem 64) : Prop :=
  st.2.toNat ≤ ncv ∧ st.1.toNat ≤ p0 + 1 + st.2.toNat ∧
  ∃ ext3 : List (BitVec 32), ext3.length = ext_len ∧
    (array (t := i32) p_ws2 ws2 ⋆ (array (t := i32) p_ext ext3 ⋆ R_sub)) m

private theorem creL3In_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {p_ws2 p_ext p3 nv : BitVec 64} {Js : Tup Cont [[i64, i64]]}
    {ws2 ext3 : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hnv_ws2 : nv.toNat < ws2.length) (hws2_lt : ws2.length < 2 ^ 62)
    (hp3_lt : p3.toNat < ext3.length) (hext_lt : ext3.length < 2 ^ 61)
    (hm : (array (t := i32) p_ws2 ws2 ⋆ (array (t := i32) p_ext ext3 ⋆ R_sub)) m)
    (hk : ∀ (ext3' : List (BitVec 32)) (m3' : Mem 64),
      (p3 + 1).toNat = p3.toNat + 1 →
      (nv + 1).toNat = nv.toNat + 1 →
      ext3'.length = ext3.length →
      (array (t := i32) p_ws2 ws2 ⋆ (array (t := i32) p_ext ext3' ⋆ R_sub)) m3' →
      Js.1 (p3 + 1, nv + 1, ()) m3') :
    wp Γ Q X (creL3In p_ws2 p_ext Js p3 nv) m := by
  have hp3_1_eq : (p3 + 1).toNat = p3.toNat + 1 := bv64_add1_toNat (by omega)
  have hnv1_eq : (nv + 1).toNat = nv.toNat + 1 := bv64_add1_toNat (by omega)
  have _ := hnv_ws2; have _ := hws2_lt; have _ := hp3_lt; have _ := hext_lt
  unfold creL3In
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m3' ext3' _ hlen3' hm3'
      exact hk ext3' m3' hp3_1_eq hnv1_eq hlen3' (by framecalc using hm3')

private theorem creG3_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp ncv p_ws2 p_ext p_init : BitVec 64} {p0 : Nat}
    {ws2 ext_tag : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hp_init : p_init.toNat = p0 + 1)
    (hws2_len : ncv.toNat ≤ ws2.length) (hws2_lt : ws2.length < 2 ^ 62)
    (hext_lt : ext_tag.length < 2 ^ 61) (hcap_ok : p0 + 1 + ncv.toNat ≤ ext_tag.length)
    (hm : (array (t := i32) p_ws2 ws2 ⋆ (array (t := i32) p_ext ext_tag ⋆ R_sub)) m)
    (hOut : ∀ (p_fin : BitVec 64) (ext3 : List (BitVec 32)) (m3 : Mem 64),
      p_fin.toNat ≤ p0 + 1 + ncv.toNat →
      ext3.length = ext_tag.length →
      (array (t := i32) p_ws2 ws2 ⋆ (array (t := i32) p_ext ext3 ⋆ R_sub)) m3 →
      wp Γ Q X (creExit hp p_fin) m3) :
    wp Γ Q X (creG3 hp ncv p_ws2 p_ext p_init) m := by
  unfold creG3
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => ncv.toNat - st.2.toNat)
    (CreL3Inv p_ws2 p_ext ncv.toNat p0 ext_tag.length ws2 R_sub) ?_ ?_
  · intro J hJ; rw [wp_jump]
    exact hJ (p_init, 0#64) m ⟨Nat.zero_le _, by dsimp only; omega, ext_tag, rfl, hm⟩
  · rintro J ⟨p3, nv⟩ m3 ⟨hnv_le, hp3_le, ext3, hext3, hm3⟩ hL
    dsimp only at hnv_le hp3_le
    rw [Blocks.get_here]; dsimp only
    change wp Γ Q X (creL3Body hp ncv p_ws2 p_ext (J, ()) p3 nv) m3
    rw [creHead3_eq]; unfold creHead3
    sym =>
      fstep
      fstep
      · ftactic =>
          have hnv_lt : nv.toNat < ncv.toNat := ‹_›
          change wp Γ Q X (creL3In p_ws2 p_ext (J, ()) p3 nv) m3
          refine creL3In_wp (by omega) hws2_lt (by omega) (hext3 ▸ hext_lt) hm3
            (fun ext3' m3' hp3_1 hnv1 hext3' hm3' => ?_)
          exact hL (p3 + 1, nv + 1) m3' (by dsimp only; rw [hnv1]; omega)
            ⟨by dsimp only; rw [hnv1]; omega,
              by dsimp only; rw [hp3_1, hnv1]; omega,
              ext3', hext3'.trans hext3, hm3'⟩
      · ftactic =>
          have hnv_eq : nv.toNat = ncv.toNat := by have := ‹¬ nv.toNat < ncv.toNat›; omega
          exact hOut p3 ext3 m3 (hnv_eq ▸ hp3_le) hext3 hm3

private theorem creExit_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp p_fin : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : ∀ m', (Eq ((h.set_extend_len p_fin).At hp) ⋆ R_hdr) m' → Q (true, ()) m') :
    wp Γ Q X (creExit hp p_fin) m := by
  unfold creExit
  sym =>
    fsteps_nogrp
    ftactic => framecalc

/-- Canonical FrameCalc WP proof for `kissat_compact_record_extend`. -/
public theorem kissat_compact_record_extend_wp (Γ : Env) :
    ∀ a m Q X, compactRecordExtSpec a m Q X →
      Func.wp Γ kissat_compact_record_extend_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X hs
  obtain ⟨h, vals, lvl, ws2, ext0, R, hok, hm, hQ⟩ := hs
  have hold_lt := hok.old_cv_lt
  have hec_lt := hok.extend_cap_lt
  have hncv_le := hok.ncv_le
  have hel_le := hok.extend_len_le
  have hv_len := hok.vals_len
  have hv_lt := hok.vals_lt
  have hlvl_len := hok.lvl_len
  have hlvl_lt := hok.lvl_lt
  have hws2_len := hok.ws2_len
  have hws2_lt := hok.ws2_lt
  have hext_len := hok.extStk_len
  unfold dimacsBound at hold_lt hec_lt
  have hset_self : h.set_extend_len h.extend_len = h := by cases h; rfl
  have hFail : Q (false, ()) m :=
    hQ false h.extend_len ext0 m rfl hel_le (fun _ => ⟨rfl, rfl⟩) (by rw [hset_self]; exact hm)
  have hm_f := cre_focus_hdr hm
  unfold Func.wp
  rw [creGuard_eq]
  refine creGuard_wp hm_f hFail ?_
  change wp Γ Q X (crePastGuard hp old_cv ncv) m
  rw [creLoads_eq]
  refine creLoads_wp hm_f ?_
  refine creG1_wp hold_lt hv_len hlvl_len (cre_to_l1 hm_f) (fun nfix hnf_le hnf_tot => ?_)
  rw [creNeedChk_eq]
  refine creNeedChk_wp (by omega) (by omega) hel_le hec_lt hm_f hFail (fun hneed_le => ?_)
  have hext_lt : ext0.length < 2 ^ 61 := by rw [hext_len]; omega
  refine creG2_wp hold_lt hv_len hv_lt hlvl_len hlvl_lt hext_lt
    (by rw [hext_len, ← hnf_tot]; omega) (cre_to_l2 hm_f)
    (fun p_end ext2 m2 hp_end hext2 hm2 => ?_)
  rw [creTagSt_eq]
  refine creTagSt_wp (by rw [hext2, hext_len, hp_end, ← hnf_tot]; omega)
    (hext2 ▸ hext_lt) (cre_l2_to_tag hm2)
    (fun ext_tag m_tag hp_init hext_tag hm_tag => ?_)
  have hext_tag_len : ext_tag.length = ext0.length := hext_tag.trans hext2
  refine creG3_wp hp_init hws2_len hws2_lt (hext_tag_len ▸ hext_lt)
    (by rw [hext_tag_len, hext_len, hp_end, ← hnf_tot]; omega)
    (cre_tag_to_l3 hm_tag)
    (fun p_fin ext3 m3 hp_fin hext3 hm3 => ?_)
  refine creExit_wp (cre_l3_to_exit hm3) (fun m_ret hm_ret => ?_)
  exact hQ true p_fin ext3 m_ret (hext3.trans hext_tag_len)
    (by rw [hp_end, ← hnf_tot] at hp_fin; omega)
    (fun hfalse => Bool.noConfusion hfalse)
    (cre_unfocus_hdr hm_ret)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
