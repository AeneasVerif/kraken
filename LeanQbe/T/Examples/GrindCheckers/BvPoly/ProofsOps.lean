/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
import LeanQbe.T.Examples.GrindCheckers.BvPoly.ProofsParse
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.BvPoly.ProofsOps`: Polynomial Copy, Merge-Sort, Zero-Check, & Multiply WP Proofs

Proves (`set_option framecalc.check true`, `<= std3`) the SoA polynomial manipulation,
bottom-up merge-sort, zero-cancellation, and SWAR multiply-accumulate functions of `bvpoly_module`:
`bvpoly_copy_range`, `bvpoly_monom_le`, `bvpoly_merge_run`, `bvpoly_merge_pass`, `bvpoly_sort`,
`bvpoly_check_zero`, `bvpoly_mul_row`, and `bvpoly_mul_acc`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.BvPoly

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Copy-Range & Bottom-Up Merge-Sort WP Proofs -/

private theorem copy_range_step_post {ss ds ds' pk : List (BitVec 64)}
    {cap srcI srcEnd dstI s d rem : BitVec 64}
    (hd'l : ds'.length = ds.length) (hdl : ds.length = 3 * cap.toNat)
    (hs1 : srcI.toNat ≤ s.toNat) (hsLt : s.toNat < srcEnd.toNat)
    (hsendc : srcEnd.toNat ≤ cap.toNat)
    (hdcap : dstI.toNat + (srcEnd.toNat - srcI.toNat) ≤ cap.toNat)
    (hcapLt : cap.toNat < 2 ^ 30)
    (hremEq : rem.toNat = srcEnd.toNat - s.toNat)
    (hdEq : d.toNat = dstI.toNat + (s.toNat - srcI.toNat))
    (hpre : termsSlice ds' cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat)
    (hcopied : termsSlice ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat) =
      termsSlice ss cap.toNat srcI.toNat (s.toNat - srcI.toNat))
    (hpk0 : pk = ((ds'.set d.toNat (ss.getD s.toNat 0#64)).set
      (cap.toNat + d.toNat) (ss.getD (cap.toNat + s.toNat) 0#64)).set
      (2 * cap.toNat + d.toNat) (ss.getD (2 * cap.toNat + s.toNat) 0#64)) :
    pk.length = ds.length ∧
    srcI.toNat ≤ (s + 1).toNat ∧ (s + 1).toNat ≤ srcEnd.toNat ∧
    (rem - 1).toNat = srcEnd.toNat - (s + 1).toNat ∧
    (d + 1).toNat = dstI.toNat + ((s + 1).toNat - srcI.toNat) ∧
    termsSlice pk cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat ∧
    termsSlice pk cap.toNat dstI.toNat ((s + 1).toNat - srcI.toNat) =
      termsSlice ss cap.toNat srcI.toNat ((s + 1).toNat - srcI.toNat) := by
  have hs1' : (s + 1).toNat = s.toNat + 1 := bv64_add1_lt (Nat.lt_of_lt_of_le hsLt hsendc) hcapLt
  have hsub_lt : s.toNat - srcI.toNat < srcEnd.toNat - srcI.toNat :=
    Nat.sub_lt_sub_right hs1 hsLt
  have hdsnoc : dstI.toNat + (s.toNat - srcI.toNat) < cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsub_lt _) hdcap
  have hdLt' : d.toNat < cap.toNat := hdEq ▸ hdsnoc
  have hd1' : (d + 1).toNat = d.toNat + 1 := bv64_add1_lt hdLt' hcapLt
  have hremPos : 0 < rem.toNat := hremEq ▸ Nat.sub_pos_of_lt hsLt
  have hrem1 : (rem - 1).toNat = rem.toNat - 1 := bv64_sub1_toNat hremPos
  have hpkl : pk.length = ds.length := by simp only [hpk0, List.length_set, hd'l]
  have hdlo : 0 + dstI.toNat ≤ d.toNat := by
    rw [Nat.zero_add, hdEq]; exact Nat.le_add_right _ _
  have hsub1 : s.toNat + 1 - srcI.toNat = (s.toNat - srcI.toNat) + 1 :=
    @Nat.sub_add_comm s.toNat 1 srcI.toNat hs1
  have hssnoc : srcI.toNat + (s.toNat - srcI.toNat) = s.toNat := Nat.add_sub_of_le hs1
  have h3ds : 3 * cap.toNat ≤ ds'.length := hd'l ▸ Nat.le_of_eq hdl.symm
  refine ⟨hpkl, hs1' ▸ Nat.le_succ_of_le hs1, hs1' ▸ hsLt, ?_, ?_, ?_, ?_⟩
  · rw [hrem1, hremEq, hs1', ← Nat.sub_add_eq]
  · rw [hd1', hdEq, hs1', hsub1, Nat.add_assoc]
  · rw [hpk0, termsSlice_write_lt _ _ _ _ _ _ _ _ hdlo hdLt', hpre]
  · rw [hpk0, hs1', hsub1]
    have hws := termsSlice_write_snoc ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat)
      (ss.getD s.toNat 0#64) (ss.getD (cap.toNat + s.toNat) 0#64)
      (ss.getD (2 * cap.toNat + s.toNat) 0#64) hdsnoc h3ds
    rw [← hdEq] at hws
    rw [hws, hcopied, termsSlice_snoc, hssnoc]
    rfl

/-- `bvpoly_copy_range` satisfies `copyRangeSpec`. -/
public theorem bvpoly_copy_range_wp (Γ : Env) :
    ∀ xs m Q X, copyRangeSpec xs m Q X → Func.wp Γ bvpoly_copy_range_body xs m Q X := by
  rintro ⟨src, dst, cap, srcI, srcEnd, dstI, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hsle, hsendc, hdcap, hcapLt, hQ⟩
  change BitVec 64 at src dst cap srcI srcEnd dstI
  unfold Func.wp bvpoly_copy_range_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (s, d, rem, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧
          srcI.toNat ≤ s.toNat ∧ s.toNat ≤ srcEnd.toNat ∧
          rem.toNat = srcEnd.toNat - s.toNat ∧
          d.toNat = dstI.toNat + (s.toNat - srcI.toNat) ∧
          termsSlice ds' cap.toNat 0 dstI.toNat = termsSlice ds cap.toNat 0 dstI.toNat ∧
          termsSlice ds' cap.toNat dstI.toNat (s.toNat - srcI.toNat) =
            termsSlice ss cap.toNat srcI.toNat (s.toNat - srcI.toNat) ∧
          (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
        (fun (_, _, rem, ()) _ => rem.toNat)
        (fun J hJ => ?_) (fun J (s, d, rem, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ds, rfl, Nat.le_refl _, hsle, BitVec.toNat_sub_of_le hsle,
              by rw [Nat.sub_self, Nat.add_zero], rfl,
              by simp only [Nat.sub_self, termsSlice, List.range_zero, List.map_nil], hm⟩
      · rcases hinv with ⟨ds', hd'l, hs1, hs2, hremEq, hdEq, hpre, hcopied, hml⟩
        sym =>
          fsteps
          · tactic =>
              have hrem1 : (rem - 1).toNat = rem.toNat - 1 := bv64_sub1_toNat (by wnf_omega)
              rw [hrem1]; exact Nat.sub_lt (by wnf_omega) Nat.zero_lt_one
          · tactic =>
              rename_i pk1 pk1_h hpk1 _ _ pk2 pk2_h hpk2 _ _ pk pk_h hpk _
              have hpk0 : pk = ((ds'.set d.toNat (ss.getD s.toNat 0#64)).set
                  (cap.toNat + d.toNat) (ss.getD (cap.toNat + s.toNat) 0#64)).set
                  (2 * cap.toNat + d.toNat) (ss.getD (2 * cap.toNat + s.toNat) 0#64) := by
                rw [pk_h, pk2_h, pk1_h, getElem_eq_getD0 ss _ rfl, getElem_eq_getD0 ss _ rfl,
                  getElem_eq_getD0 ss _ rfl]
              have hr := copy_range_step_post hd'l hdl hs1 (by wnf_omega) hsendc hdcap hcapLt
                hremEq hdEq hpre hcopied hpk0
              exact ⟨pk, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
                hr.2.2.2.2.2.2, by framecalc⟩
          · tactic =>
              have hrem0 : rem.toNat = 0 := by wnf_omega
              have hsEq : s.toNat = srcEnd.toNat :=
                Nat.le_antisymm hs2 (Nat.le_of_sub_eq_zero (hrem0 ▸ hremEq.symm))
              have hdRet : d = dstI + (srcEnd - srcI) := by
                apply BitVec.eq_of_toNat_eq
                rw [hsEq] at hdEq
                have hdLt : dstI.toNat + (srcEnd.toNat - srcI.toNat) < 2 ^ 64 :=
                  Nat.lt_trans (Nat.lt_of_le_of_lt hdcap hcapLt) (by decide)
                rw [hdEq, BitVec.toNat_add, BitVec.toNat_sub_of_le hsle, Nat.mod_eq_of_lt hdLt]
              rw [hdRet]
              exact hQ ds' ml hd'l hpre (hsEq ▸ hcopied) hml

/-- `bvpoly_monom_le` satisfies `monomLeSpec`. -/
public theorem bvpoly_monom_le_wp (Γ : Env) :
    ∀ xs m Q X, monomLeSpec xs m Q X → Func.wp Γ bvpoly_monom_le_body xs m Q X := by
  rintro ⟨am0, am1, bm0, bm1, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bvpoly_monom_le_body
  sym => fsteps

private theorem merge_stepP_arith {lo mid hi p q o cap : Nat}
    (hlp : lo ≤ p) (hpLt : p < mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hhic : hi ≤ cap) (hoEq : o = p + (q - mid)) :
    p + 1 ≤ mid ∧ o < cap ∧ o + 1 = (p + 1) + (q - mid) ∧
    0 + lo ≤ o ∧ lo ≤ o ∧ o + 1 - lo = (o - lo) + 1 ∧
    p + 1 - lo = (p - lo) + 1 ∧ lo + (o - lo) = o ∧ lo + (p - lo) = p := by
  have hmc : mid ≤ cap := Nat.le_trans hmq (Nat.le_trans hqh hhic)
  have hqc : q - mid ≤ cap - mid := Nat.sub_le_sub_right (Nat.le_trans hqh hhic) mid
  have hoLt : o < cap := by
    rw [hoEq]
    have hlt := Nat.add_lt_add_of_lt_of_le hpLt hqc
    rwa [Nat.add_sub_of_le hmc] at hlt
  have hlo : lo ≤ o := Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p _)
  exact ⟨hpLt, hoLt, hoEq ▸ Nat.add_right_comm p (q - mid) 1,
    by rw [Nat.zero_add]; exact hlo, hlo, @Nat.sub_add_comm o 1 lo hlo,
    @Nat.sub_add_comm p 1 lo hlp, Nat.add_sub_of_le hlo, Nat.add_sub_of_le hlp⟩

private theorem merge_stepQ_arith {lo mid hi p q o cap : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqLt : q < hi)
    (hhic : hi ≤ cap) (hoEq : o = p + (q - mid)) :
    q + 1 ≤ hi ∧ o < cap ∧ o + 1 = p + (q + 1 - mid) ∧
    0 + lo ≤ o ∧ lo ≤ o ∧ o + 1 - lo = (o - lo) + 1 ∧
    q + 1 - mid = (q - mid) + 1 ∧ lo + (o - lo) = o ∧ mid + (q - mid) = q := by
  have hmh : mid ≤ hi := Nat.le_trans hmq (Nat.le_of_lt hqLt)
  have hqm : q - mid < hi - mid := Nat.sub_lt_sub_right hmq hqLt
  have hoLt : o < cap := by
    rw [hoEq]
    have hlt := Nat.add_lt_add_of_le_of_lt hpm hqm
    rw [Nat.add_sub_of_le hmh] at hlt
    exact Nat.lt_of_lt_of_le hlt hhic
  have hlo : lo ≤ o := Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p _)
  have hq1 : q + 1 - mid = (q - mid) + 1 := @Nat.sub_add_comm q 1 mid hmq
  exact ⟨hqLt, hoLt, by rw [hoEq, hq1, ← Nat.add_assoc],
    by rw [Nat.zero_add]; exact hlo, hlo, @Nat.sub_add_comm o 1 lo hlo,
    hq1, Nat.add_sub_of_le hlo, Nat.add_sub_of_le hmq⟩

private theorem merge_drain_arith {lo mid hi p q o : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hoEq : o = p + (q - mid)) :
    lo ≤ o ∧ o ≤ o + (mid - p) ∧
    o + (mid - p) - lo + (hi - q) = hi - lo ∧
    lo + (o + (mid - p) - lo) = o + (mid - p) ∧
    o - lo + (mid - p) = o + (mid - p) - lo ∧
    lo + (o - lo) = o ∧
    o + (mid - p) - o = mid - p ∧
    p - lo + (mid - p) = mid - lo ∧
    lo + (p - lo) = p ∧
    q - mid + (hi - q) = hi - mid ∧
    mid + (q - mid) = q ∧
    mid - lo + (hi - mid) = hi - lo ∧
    lo + (mid - lo) = mid := by
  have hlo : lo ≤ o := Nat.le_trans hlp (hoEq ▸ Nat.le_add_right p _)
  have hmo : lo ≤ o + (mid - p) := Nat.le_trans hlo (Nat.le_add_right _ _)
  have hlmi : lo ≤ mid := Nat.le_trans hlp hpm
  have hmh : mid ≤ hi := Nat.le_trans hmq hqh
  have hplm : p - lo + (mid - p) = mid - lo :=
    (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hpm hlp)
  have hqmh : q - mid + (hi - q) = hi - mid :=
    (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hqh hmq)
  have hmhl : mid - lo + (hi - mid) = hi - lo :=
    (Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hmh hlmi)
  have ho_eq3 : o + (mid - p) = q := by
    rw [hoEq, Nat.add_right_comm, Nat.add_sub_of_le hpm, Nat.add_sub_of_le hmq]
  have h1 : o + (mid - p) - lo + (hi - q) = hi - lo := by
    rw [ho_eq3, Nat.add_comm]
    exact Nat.sub_add_sub_cancel hqh (Nat.le_trans hlmi hmq)
  exact ⟨hlo, Nat.le_add_right _ _, h1, Nat.add_sub_of_le hmo,
    (@Nat.sub_add_comm o (mid - p) lo hlo).symm, Nat.add_sub_of_le hlo,
    Nat.add_sub_cancel_left _ _, hplm, Nat.add_sub_of_le hlp, hqmh,
    Nat.add_sub_of_le hmq, hmhl, Nat.add_sub_of_le hlmi⟩

private theorem merge_write_stepP {ss ds ds' pk0 : List (BitVec 64)}
    {cap lo mid hi p q o : BitVec 64}
    (hd'l : ds'.length = ds.length) (hdl : ds.length = 3 * cap.toNat)
    (hlp : lo.toNat ≤ p.toNat) (hpLt : p.toNat < mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqh : q.toNat ≤ hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)))
    (hpk0 : pk0 = ((ds'.set o.toNat (ss.getD p.toNat 0#64)).set
      (cap.toNat + o.toNat) (ss.getD (cap.toNat + p.toNat) 0#64)).set
      (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + p.toNat) 0#64)) :
    pk0.length = ds.length ∧
    lo.toNat ≤ (p + 1).toNat ∧ (p + 1).toNat ≤ mid.toNat ∧
    mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
    (o + 1).toNat = (p + 1).toNat + (q.toNat - mid.toNat) ∧
    termsSlice pk0 cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
    List.Perm (termsSlice pk0 cap.toNat lo.toNat ((o + 1).toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat ((p + 1).toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)) := by
  have ha := merge_stepP_arith hlp hpLt hmq hqh hhic hoEq
  have hp1 : (p + 1).toNat = p.toNat + 1 :=
    bv64_add1_lt (Nat.lt_of_lt_of_le hpLt (Nat.le_trans hmq (Nat.le_trans hqh hhic))) hcapLt
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_lt ha.2.1 hcapLt
  have hloP : lo.toNat ≤ (p + 1).toNat := hp1 ▸ Nat.le_succ_of_le hlp
  have h3ds : 3 * cap.toNat ≤ ds'.length := hd'l ▸ Nat.le_of_eq hdl.symm
  refine ⟨by simp only [hpk0, List.length_set, hd'l], hloP, hp1 ▸ ha.1, hmq, hqh,
    by rw [ho1, hp1]; exact ha.2.2.1, ?_, ?_⟩
  · rw [hpk0, termsSlice_write_lt _ _ _ _ _ _ _ _ ha.2.2.2.1 ha.2.1, hpre]
  · rw [hpk0, ho1, hp1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1]
    have hws := termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
      (ss.getD p.toNat 0#64) (ss.getD (cap.toNat + p.toNat) 0#64)
      (ss.getD (2 * cap.toNat + p.toNat) 0#64)
      (by rw [ha.2.2.2.2.2.2.2.1]; exact ha.2.1) h3ds
    rw [ha.2.2.2.2.2.2.2.1] at hws
    rw [hws, termsSlice_snoc, ha.2.2.2.2.2.2.2.2]
    refine (hperm.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

private theorem merge_write_stepQ {ss ds ds' pk0 : List (BitVec 64)}
    {cap lo mid hi p q o : BitVec 64}
    (hd'l : ds'.length = ds.length) (hdl : ds.length = 3 * cap.toNat)
    (hlp : lo.toNat ≤ p.toNat) (hpm : p.toNat ≤ mid.toNat)
    (hmq : mid.toNat ≤ q.toNat) (hqLt : q.toNat < hi.toNat)
    (hhic : hi.toNat ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hoEq : o.toNat = p.toNat + (q.toNat - mid.toNat))
    (hpre : termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat)
    (hperm : List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)))
    (hpk0 : pk0 = ((ds'.set o.toNat (ss.getD q.toNat 0#64)).set
      (cap.toNat + o.toNat) (ss.getD (cap.toNat + q.toNat) 0#64)).set
      (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + q.toNat) 0#64)) :
    pk0.length = ds.length ∧
    lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
    mid.toNat ≤ (q + 1).toNat ∧ (q + 1).toNat ≤ hi.toNat ∧
    (o + 1).toNat = p.toNat + ((q + 1).toNat - mid.toNat) ∧
    termsSlice pk0 cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
    List.Perm (termsSlice pk0 cap.toNat lo.toNat ((o + 1).toNat - lo.toNat))
      (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
       termsSlice ss cap.toNat mid.toNat ((q + 1).toNat - mid.toNat)) := by
  have ha := merge_stepQ_arith hlp hpm hmq hqLt hhic hoEq
  have hq1 : (q + 1).toNat = q.toNat + 1 :=
    bv64_add1_lt (Nat.lt_of_lt_of_le hqLt hhic) hcapLt
  have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_lt ha.2.1 hcapLt
  have hmq1 : mid.toNat ≤ (q + 1).toNat := hq1 ▸ Nat.le_succ_of_le hmq
  have h3ds : 3 * cap.toNat ≤ ds'.length := hd'l ▸ Nat.le_of_eq hdl.symm
  refine ⟨by simp only [hpk0, List.length_set, hd'l], hlp, hpm, hmq1, hq1 ▸ ha.1,
    by rw [ho1, hq1]; exact ha.2.2.1, ?_, ?_⟩
  · rw [hpk0, termsSlice_write_lt _ _ _ _ _ _ _ _ ha.2.2.2.1 ha.2.1, hpre]
  · rw [hpk0, ho1, hq1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1]
    have hws := termsSlice_write_snoc ds' cap.toNat lo.toNat (o.toNat - lo.toNat)
      (ss.getD q.toNat 0#64) (ss.getD (cap.toNat + q.toNat) 0#64)
      (ss.getD (2 * cap.toNat + q.toNat) 0#64)
      (by rw [ha.2.2.2.2.2.2.2.1]; exact ha.2.1) h3ds
    rw [ha.2.2.2.2.2.2.2.1] at hws
    rw [hws, termsSlice_snoc, ha.2.2.2.2.2.2.2.2, ← List.append_assoc]
    exact hperm.append_right _

private theorem merge_drain_perm {ss ds ds' ds2 ds3 : List (BitVec 64)}
    {cap lo mid hi p q o : Nat}
    (hlp : lo ≤ p) (hpm : p ≤ mid) (hmq : mid ≤ q) (hqh : q ≤ hi)
    (hoEq : o = p + (q - mid))
    (hpre : termsSlice ds' cap 0 lo = termsSlice ds cap 0 lo)
    (hperm : List.Perm (termsSlice ds' cap lo (o - lo))
      (termsSlice ss cap lo (p - lo) ++ termsSlice ss cap mid (q - mid)))
    (hpre2 : termsSlice ds2 cap 0 o = termsSlice ds' cap 0 o)
    (hcp2 : termsSlice ds2 cap o (mid - p) = termsSlice ss cap p (mid - p))
    (hpre3 : termsSlice ds3 cap 0 (o + (mid - p)) = termsSlice ds2 cap 0 (o + (mid - p)))
    (hcp3 : termsSlice ds3 cap (o + (mid - p)) (hi - q) = termsSlice ss cap q (hi - q)) :
    termsSlice ds3 cap 0 lo = termsSlice ds cap 0 lo ∧
    List.Perm (termsSlice ds3 cap lo (hi - lo)) (termsSlice ss cap lo (hi - lo)) := by
  have ha := merge_drain_arith hlp hpm hmq hqh hoEq
  have ⟨h2lo, h2mid⟩ := termsSlice_sub_of_eq ha.1 hpre2
  have ⟨h3o, h3p⟩ := termsSlice_sub_of_eq ha.2.1 hpre3
  have ⟨h3lo, h3mid⟩ := termsSlice_sub_of_eq ha.1 h3o
  refine ⟨h3lo.trans (h2lo.trans hpre), ?_⟩
  have hds3 : termsSlice ds3 cap lo (hi - lo) =
      termsSlice ds' cap lo (o - lo) ++ termsSlice ss cap p (mid - p) ++
      termsSlice ss cap q (hi - q) := by
    have hA := termsSlice_append ds3 cap lo (o + (mid - p) - lo) (hi - q)
    rw [ha.2.2.1, ha.2.2.2.1] at hA
    have hB := termsSlice_append ds3 cap lo (o - lo) (mid - p)
    rw [ha.2.2.2.2.1, ha.2.2.2.2.2.1] at hB
    rw [ha.2.2.2.2.2.2.1] at h3p
    rw [hA, hB, h3mid, h2mid, h3p, hcp2, hcp3]
  rw [hds3]
  have h1 : List.Perm
      (termsSlice ds' cap lo (o - lo) ++ termsSlice ss cap p (mid - p) ++
        termsSlice ss cap q (hi - q))
      ((termsSlice ss cap lo (p - lo) ++ termsSlice ss cap mid (q - mid)) ++
        termsSlice ss cap p (mid - p) ++ termsSlice ss cap q (hi - q)) :=
    ((hperm.append_right _).append_right _)
  refine h1.trans ?_
  have hswap : List.Perm
      ((termsSlice ss cap lo (p - lo) ++ termsSlice ss cap mid (q - mid)) ++
        termsSlice ss cap p (mid - p))
      ((termsSlice ss cap lo (p - lo) ++ termsSlice ss cap p (mid - p)) ++
        termsSlice ss cap mid (q - mid)) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  refine (hswap.append_right _).trans ?_
  have hleft := termsSlice_append ss cap lo (p - lo) (mid - p)
  rw [ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1] at hleft
  have hright := termsSlice_append ss cap mid (q - mid) (hi - q)
  rw [ha.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.1] at hright
  have hfull := termsSlice_append ss cap lo (mid - lo) (hi - mid)
  rw [ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2] at hfull
  rw [← hleft, List.append_assoc, ← hright, ← hfull]

/-- `bvpoly_merge_run` satisfies `mergeRunSpec`. -/
public theorem bvpoly_merge_run_wp (Γ : Env)
    (hML : Γ.Has "bvpoly_monom_le" monomLeSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ bvpoly_merge_run_body xs m Q X := by
  rintro ⟨src, dst, cap, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hlom, hmhi, hhic, hcapLt, hQ⟩
  change BitVec 64 at src dst cap lo mid hi
  unfold Func.wp bvpoly_merge_run_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧
          lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
          mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
          o.toNat = p.toNat + (q.toNat - mid.toNat) ∧
          termsSlice ds' cap.toNat 0 lo.toNat = termsSlice ds cap.toNat 0 lo.toNat ∧
          List.Perm (termsSlice ds' cap.toNat lo.toNat (o.toNat - lo.toNat))
            (termsSlice ss cap.toNat lo.toNat (p.toNat - lo.toNat) ++
             termsSlice ss cap.toNat mid.toNat (q.toNat - mid.toNat)) ∧
          (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
        (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
        (fun J hJ => ?_) (fun J (p, q, o, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ds, rfl, Nat.le_refl _, hlom, Nat.le_refl _, hmhi,
              (Nat.sub_self mid.toNat).symm ▸ Nat.add_zero lo.toNat |>.symm, rfl,
              by simp only [Nat.sub_self, termsSlice, List.range_zero, List.map_nil,
                List.append_nil]; exact List.Perm.nil, hm⟩
      · rcases hinv with ⟨ds', hd'l, hlp, hpm, hmq, hqh, hoEq, hpre, hperm, hml⟩
        sym =>
          fsteps
          · fcall hML
            rename_i rle
            fsteps
            · tactic => wnf_omega
            · tactic =>
                rename_i pk1 pk1_h hpk1 _ _ pk2 pk2_h hpk2 _ _ pk pk_h hpk _
                have hpk0 : pk = ((ds'.set o.toNat (ss.getD p.toNat 0#64)).set
                    (cap.toNat + o.toNat) (ss.getD (cap.toNat + p.toNat) 0#64)).set
                    (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + p.toNat) 0#64) := by
                  rw [pk_h, pk2_h, pk1_h, getElem_eq_getD0 ss _ rfl, getElem_eq_getD0 ss _ rfl,
                    getElem_eq_getD0 ss _ rfl]
                have hs := merge_write_stepP hd'l hdl hlp
                  (by wnf_omega) hmq hqh hhic hcapLt hoEq hpre hperm hpk0
                exact ⟨pk, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
                  hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2, by framecalc⟩
            · tactic => wnf_omega
            · tactic =>
                rename_i pk1 pk1_h hpk1 _ _ pk2 pk2_h hpk2 _ _ pk pk_h hpk _
                have hpk0 : pk = ((ds'.set o.toNat (ss.getD q.toNat 0#64)).set
                    (cap.toNat + o.toNat) (ss.getD (cap.toNat + q.toNat) 0#64)).set
                    (2 * cap.toNat + o.toNat) (ss.getD (2 * cap.toNat + q.toNat) 0#64) := by
                  rw [pk_h, pk2_h, pk1_h, getElem_eq_getD0 ss _ rfl, getElem_eq_getD0 ss _ rfl,
                    getElem_eq_getD0 ss _ rfl]
                have hs := merge_write_stepQ hd'l hdl hlp
                  hpm hmq (by wnf_omega) hhic hcapLt hoEq hpre hperm hpk0
                exact ⟨pk, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
                  hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2, by framecalc⟩
          · fcall hCR
            rename_i _ ds2 ml2 hd2l hpre2 hcp2
            fsteps
            fcall hCR
            rename_i ds3 ml3 hd3l hpre3 hcp3
            fsteps
            tactic =>
              have ho2 : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by wnf_omega
              rw [ho2] at hpre3 hcp3
              have ⟨hlo3, hperm3⟩ := merge_drain_perm hlp hpm hmq hqh hoEq hpre hperm
                hpre2 hcp2 hpre3 hcp3
              exact hQ ds3 ml3 (hd3l.trans (hd2l.trans hd'l)) hlo3 hperm3 (by framecalc using hm)
          · fcall hCR
            rename_i ds2 ml2 hd2l hpre2 hcp2
            fsteps
            fcall hCR
            rename_i ds3 ml3 hd3l hpre3 hcp3
            fsteps
            tactic =>
              have ho2 : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by wnf_omega
              rw [ho2] at hpre3 hcp3
              have ⟨hlo3, hperm3⟩ := merge_drain_perm hlp hpm hmq hqh hoEq hpre hperm
                hpre2 hcp2 hpre3 hcp3
              exact hQ ds3 ml3 (hd3l.trans (hd2l.trans hd'l)) hlo3 hperm3 (by framecalc using hm)

private theorem merge_pass_combine {ss ds2 : List (BitVec 64)} {cap lo hi : Nat}
    (hle : lo ≤ hi)
    (hperm : List.Perm (termsSlice ds2 cap 0 lo) (termsSlice ss cap 0 lo))
    (hrun : List.Perm (termsSlice ds2 cap lo (hi - lo)) (termsSlice ss cap lo (hi - lo))) :
    List.Perm (termsSlice ds2 cap 0 hi) (termsSlice ss cap 0 hi) := by
  have h1 := termsSlice_append ds2 cap 0 lo (hi - lo)
  have h2 := termsSlice_append ss cap 0 lo (hi - lo)
  rw [Nat.zero_add, Nat.add_sub_of_le hle] at h1 h2
  rw [h1, h2]
  exact hperm.append hrun

/-- `bvpoly_merge_pass` satisfies `mergePassSpec`. -/
public theorem bvpoly_merge_pass_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ bvpoly_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, cap, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hsl, hdl, hncap, hwPos, hwLt, hcapLt, hQ⟩
  unfold Func.wp bvpoly_merge_pass_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (lo, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧
          lo.toNat ≤ n.toNat ∧
          List.Perm (termsSlice ds' cap.toNat 0 lo.toNat) (termsSlice ss cap.toNat 0 lo.toNat) ∧
          (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) ml)
        (fun (lo, ()) _ => n.toNat - lo.toNat)
        (fun J hJ => ?_) (fun J (lo, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ds, rfl, Nat.zero_le _,
              by simp only [show (0 : BitVec 64).toNat = 0 from rfl, termsSlice,
                List.range_zero, List.map_nil, List.Perm.nil], hm⟩
      · rcases hinv with ⟨ds', hd'l, hlon, hperm, hml⟩
        sym =>
          fsteps
          · fcall hMR
            rename_i ds2 ml2 hd2l hpre2 hpermRun
            fsteps
            · tactic => wnf_omega
            · tactic =>
                exact ⟨ds2, hd2l.trans hd'l, Nat.le_refl _,
                  merge_pass_combine hlon (hpre2 ▸ hperm) hpermRun, by framecalc⟩
          · fcall hMR
            rename_i ds2 ml2 hd2l hpre2 hpermRun
            fsteps
            · tactic => wnf_omega
            · tactic =>
                exact ⟨ds2, hd2l.trans hd'l, Nat.le_refl _,
                  merge_pass_combine hlon (hpre2 ▸ hperm) hpermRun, by framecalc⟩
          · fcall hMR
            rename_i ds2 ml2 hd2l hpre2 hpermRun
            fsteps
            · tactic => wnf_omega
            · tactic =>
                exact ⟨ds2, hd2l.trans hd'l, by wnf_omega,
                  merge_pass_combine (by wnf_omega) (hpre2 ▸ hperm) hpermRun, by framecalc⟩
          · tactic =>
              have hloEq : lo.toNat = n.toNat := by wnf_omega
              exact hQ ds' ml hd'l (hloEq ▸ hperm) hml

private theorem nat_mul_lt_pow64 {k n : Nat} (hk : k ≤ 64) (hn : n < 2 ^ 33) :
    k * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n hk)
    (Nat.mul_lt_mul_of_pos_left hn (by decide))) (by decide)

private theorem bv64_mul_const_toNat {c : Nat} (hc : c ≤ 64) {x : BitVec 64}
    (hx : x.toNat < 2 ^ 33) : (BitVec.ofNat 64 c * x).toNat = c * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
    Nat.mod_eq_of_lt (nat_mul_lt_pow64 hc hx)]

private theorem bv64_mul24_eq (x : BitVec 64) (hx : x.toNat < 2 ^ 30) :
    BitVec.ofNat 64 (8 * (3 * x.toNat)) = 3#64 * x * 8#64 := by
  have hx33 : x.toNat < 2 ^ 33 := Nat.lt_trans hx (by decide)
  have h3x : (3#64 * x).toNat = 3 * x.toNat := bv64_mul_const_toNat (by decide) hx33
  have h24 : 8 * (3 * x.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 3 (Nat.le_of_lt hx))) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, h3x, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm (3 * x.toNat) 8, Nat.mod_eq_of_lt h24]

private theorem sort_tmp_addr (work cap : BitVec 64) (hcapLt : cap.toNat < 2 ^ 30) :
    work + BitVec.ofNat 64 (8 * (3 * cap.toNat)) = work + 3#64 * cap * 8#64 := by
  rw [bv64_mul24_eq cap hcapLt]

/-- `bvpoly_sort` satisfies `sortSpec`. -/
public theorem bvpoly_sort_wp (Γ : Env)
    (hMP : Γ.Has "bvpoly_merge_pass" mergePassSpec)
    (hCR : Γ.Has "bvpoly_copy_range" copyRangeSpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ bvpoly_sort_body xs m Q X := by
  rintro ⟨work, cap, n, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hwl, hncap, hcapLt, hQ⟩
  unfold Func.wp bvpoly_sort_body
  have hcap33 : cap.toNat < 2 ^ 33 := Nat.lt_trans hcapLt (by decide)
  have hfit : 8 * ws.length ≤ 2 ^ 64 := by
    rw [hwl, ← Nat.mul_assoc]; exact Nat.le_of_lt (nat_mul_lt_pow64 (by decide) hcap33)
  have h3le : 3 * cap.toNat ≤ ws.length := by
    rw [hwl]; exact Nat.mul_le_mul_right cap.toNat (by decide)
  have hsplit := array64_split work ws (3 * cap.toNat) h3le hfit
  have htmpAddr : work + BitVec.ofNat 64 (8 * (3 * cap.toNat)) = work + 3#64 * cap * 8#64 :=
    sort_tmp_addr work cap hcapLt
  rw [htmpAddr] at hsplit
  have hmSplit : (array (t := i64) work (ws.take (3 * cap.toNat)) ⋆
      array (t := i64) (work + 3#64 * cap * 8#64) (ws.drop (3 * cap.toNat)) ⋆ R) mem := by
    rw [hsplit] at hm
    framecalc using hm
  have hrejoin : ∀ (a b : List (BitVec 64)) (m' : Mem 64),
      a.length = 3 * cap.toNat → b.length = 3 * cap.toNat →
      (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        ws'.take (3 * cap.toNat) = a ∧ (array (t := i64) work ws' ⋆ R) m' := by
    intro a b m' hal hbl hm'
    have habLen : (a ++ b).length = ws.length := by
      rw [List.length_append, hal, hbl, hwl, ← Nat.add_mul]
    refine ⟨a ++ b, habLen, List.take_left' hal, ?_⟩
    have hsp := array64_split work (a ++ b) (3 * cap.toNat)
      (by rw [List.length_append, hal]; exact Nat.le_add_right _ _)
      (habLen ▸ hfit)
    rw [htmpAddr, List.take_left' hal, List.drop_left' hal] at hsp
    rw [hsp]
    framecalc using hm'
  have h0n : 0 + n.toNat ≤ cap.toNat := Nat.zero_add _ ▸ hncap
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (width, ()) ml => ∃ (a b : List (BitVec 64)),
          a.length = 3 * cap.toNat ∧ b.length = 3 * cap.toNat ∧
          0 < width.toNat ∧ width.toNat < 2 ^ 31 ∧
          List.Perm (termsSlice a cap.toNat 0 n.toNat) (termsSlice ws cap.toNat 0 n.toNat) ∧
          (array (t := i64) work a ⋆ array (t := i64) (work + 3#64 * cap * 8#64) b ⋆ R) ml)
        (fun (width, ()) _ => n.toNat - width.toNat)
        (fun J hJ => ?_) (fun J (width, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨ws.take (3 * cap.toNat), ws.drop (3 * cap.toNat),
              List.length_take_of_le h3le,
              by rw [List.length_drop, hwl]; exact Nat.sub_eq_of_eq_add (Nat.add_mul 3 3 cap.toNat),
              by decide, by decide, ?_, hmSplit⟩
            rw [termsSlice_take_eq ws cap.toNat 0 n.toNat h0n h3le]
      · rcases hinv with ⟨a, b, hal, hbl, hwPos, hwLt, hperm, hml⟩
        sym =>
          fsteps
          · fcall hMP
            rename_i b1 ml1 hb1l hperm1
            fsteps
            · fcall hMP
              rename_i a2 ml2 ha2l hperm2
              fsteps
              · tactic => wnf_omega
              · tactic =>
                  exact ⟨a2, b1, ha2l.trans hal, hb1l.trans hbl, by wnf_omega, by wnf_omega,
                    hperm2.trans (hperm1.trans hperm), by framecalc⟩
            · fcall hCR
              rename_i a2 ml2 ha2l _ hcopy
              fsteps
              tactic =>
                obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a2 b1 ml2 (ha2l.trans hal)
                  (hb1l.trans hbl) (by framecalc)
                have h3ws' : 3 * cap.toNat ≤ ws'.length := hws'l ▸ h3le
                have hpermOut : List.Perm (termsSlice ws' cap.toNat 0 n.toNat)
                    (termsSlice ws cap.toNat 0 n.toNat) := by
                  rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat h0n h3ws', htk]
                  rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] at hcopy
                  rw [hcopy]
                  exact hperm1.trans hperm
                exact hQ ws' ml2 hws'l hpermOut hmOut
          · tactic =>
              obtain ⟨ws', hws'l, htk, hmOut⟩ := hrejoin a b ml hal hbl hml
              have h3ws' : 3 * cap.toNat ≤ ws'.length := hws'l ▸ h3le
              have hpermOut : List.Perm (termsSlice ws' cap.toNat 0 n.toNat)
                  (termsSlice ws cap.toNat 0 n.toNat) := by
                rw [← termsSlice_take_eq ws' cap.toNat 0 n.toNat h0n h3ws', htk]
                exact hperm
              exact hQ ws' ml hws'l hpermOut hmOut

/-! ## 2. Zero-Cancellation & SWAR Polynomial Multiplication WP Proofs -/

private theorem check_zero_reset_step {w : Nat} {ws : List (BitVec 64)}
    {cap i : BitVec 64} {mask sum km0 km1 : BitVec 64}
    (hvw : ValidWidth w) (hmask : mask = widthMask w) (hsum : (sum &&& mask) = 0#64)
    (hi1' : (i + 1).toNat = i.toNat + 1)
    (heval : ∀ env : Nat → BitVec w,
      evalPoly env (termsSlice ws cap.toNat 0 i.toNat) =
        sum.truncate w * evalMonom km0 km1 env) :
    ∀ env : Nat → BitVec w,
      evalPoly env (termsSlice ws cap.toNat 0 (i + 1).toNat) =
        (ws.getD i.toNat 0#64).truncate w *
          evalMonom (ws.getD (cap.toNat + i.toNat) 0#64)
            (ws.getD (2 * cap.toNat + i.toNat) 0#64) env := by
  intro env
  have hsum0 : sum.truncate w = 0#w :=
    (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hsum)
  rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env, hsum0, BitVec.zero_mul, BitVec.zero_add]
  simp only [Nat.zero_add, evalTerm, termAt, BitVec.truncate]

/-- `bvpoly_check_zero` satisfies `checkZeroSpec`. -/
public theorem bvpoly_check_zero_wp (Γ : Env) :
    ∀ xs m Q X, checkZeroSpec xs m Q X → Func.wp Γ bvpoly_check_zero_body xs m Q X := by
  rintro ⟨work, cap, n, mask, ⟨⟩⟩ mem Q X ⟨ws, w, R, hm, h3, hncap, hcapLt, hvw, hmask, hQ⟩
  change BitVec 64 at work cap n mask
  unfold Func.wp bvpoly_check_zero_body
  have hwLe64 : w ≤ 64 := validWidth_le64 hvw
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inr rfl
    · tactic =>
        intro _ env
        have hn0 : n.toNat = 0 := by wnf_omega
        rw [hn0]; rfl
    · ftactic =>
        have hnPos : 0 < n.toNat := by wnf_omega
        have hcapPos : 0 < cap.toNat := Nat.lt_of_lt_of_le hnPos hncap
        have hws0 : 0 < ws.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hcapPos) h3
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i64, i64, i64])
              (fun (km0, km1, sum, i, ()) ml =>
                ml = mem ∧ 1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
                ∀ env : Nat → BitVec w,
                  evalPoly env (termsSlice ws cap.toNat 0 i.toNat) =
                    sum.truncate w * evalMonom km0 km1 env)
              (fun (_, _, _, i, ()) _ => n.toNat - i.toNat)
              (fun J hJ => ?_) (fun J (km0, km1, sum, i, ()) ml hinv ih => ?_)
            · have hwsCons : ws = ws[0] :: ws.drop 1 := List.drop_eq_getElem_cons hws0
              rw [hwsCons] at hm
              sym =>
                fsteps
                tactic =>
                  refine ⟨rfl, Nat.le_refl _, hnPos, fun env => ?_⟩
                  have h1 : termsSlice ws cap.toNat 0 (1 : BitVec 64).toNat =
                      [termAt ws cap.toNat 0] := by
                    simp only [show (1 : BitVec 64).toNat = 1 from rfl, termsSlice,
                      List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
                  rw [h1]
                  simp only [evalPoly, BitVec.add_zero, evalTerm, termAt, Nat.add_zero,
                    BitVec.truncate]
                  rw [getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl,
                    getElem_eq_getD0 ws _ rfl]
            · rcases hinv with ⟨rfl, hi1, hile, heval⟩
              have hi1' : (i + 1).toNat = i.toNat + 1 :=
                bv64_add1_le (Nat.le_trans hile hncap) hcapLt
              have h1ile : 1 ≤ (i + 1).toNat := hi1' ▸ Nat.le_add_left 1 _
              sym =>
                fsteps
                · tactic => rw [hi1']; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by wnf_omega
                    have hiCap : i.toNat < cap.toNat := Nat.lt_of_lt_of_le hiLt hncap
                    refine ⟨rfl, h1ile, hi1' ▸ hiLt, fun env => ?_⟩
                    rw [hi1', termsSlice_snoc, evalPoly_snoc, heval env]
                    simp only [Nat.zero_add, evalTerm, termAt]
                    have hm0' : ws.getD (cap.toNat + i.toNat) 0#64 = km0 := by
                      rw [← getElem_eq_getD0 ws
                        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiCap cap.toNat)
                          (Nat.le_trans (Nat.le_of_eq (Nat.two_mul cap.toNat).symm)
                            (Nat.le_trans
                              (Nat.mul_le_mul_right cap.toNat (by decide : 2 ≤ 3)) h3)))
                        rfl]
                      assumption
                    have hm1' : ws.getD (2 * cap.toNat + i.toNat) 0#64 = km1 := by
                      rw [← getElem_eq_getD0 ws
                        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiCap (2 * cap.toNat))
                          (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 2 cap.toNat).symm) h3)) rfl]
                      assumption
                    rw [hm0', hm1', evalTerm_add_same_monom hwLe64 env,
                      ← getElem_eq_getD0 ws _ rfl]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => rw [hi1']; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by wnf_omega
                    refine ⟨rfl, h1ile, hi1' ▸ hiLt, fun env => ?_⟩
                    rw [check_zero_reset_step hvw hmask hc hi1' heval env,
                      getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl,
                      getElem_eq_getD0 ws _ rfl]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => rw [hi1']; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
                · tactic =>
                    have hiLt : i.toNat < n.toNat := by wnf_omega
                    refine ⟨rfl, h1ile, hi1' ▸ hiLt, fun env => ?_⟩
                    rw [check_zero_reset_step hvw hmask hc hi1' heval env,
                      getElem_eq_getD0 ws _ rfl, getElem_eq_getD0 ws _ rfl,
                      getElem_eq_getD0 ws _ rfl]
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => exact Or.inr rfl
                · tactic =>
                    intro _ env
                    have hiEq : i.toNat = n.toNat := by wnf_omega
                    have hsum0 : BitVec.setWidth w sum = 0#w :=
                      (truncate_eq_zero_iff_and_mask hvw sum).mpr (hmask ▸ hc)
                    rw [← hiEq, heval env, hsum0, BitVec.zero_mul]

private theorem decodeTermsAt_1_getElem {ws : List (BitVec 64)} {pt : List BvTerm} {i : Nat}
    (hpos : 0 < ws.length) (hpt : pt = decodeTermsAt ws 1 (ws.getD 0 0#64).toNat)
    (hi : i < ws[0].toNat) :
    pt[i]'(by rw [hpt, decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) =
      ⟨ws.getD (1 + 3 * i) 0#64, ws.getD (2 + 3 * i) 0#64, ws.getD (3 + 3 * i) 0#64⟩ := by
  have hd := decodeTermsAt_getElem ws (ws.getD 0 0#64).toNat 1 i
    (by rw [getD0_eq_getElem _ _ hpos]; exact hi)
  have hcast : pt[i]'(by rw [hpt, decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) =
      (decodeTermsAt ws 1 (ws.getD 0 0#64).toNat)[i]'(by
        rw [decodeTermsAt_length, getD0_eq_getElem _ _ hpos]; exact hi) := by
    cases hpt; rfl
  have ha1 : 1 + 3 * i + 1 = 2 + 3 * i := by
    rw [Nat.add_comm (1 + 3 * i) 1, ← Nat.add_assoc]
  have ha2 : 1 + 3 * i + 2 = 3 + 3 * i := by
    rw [Nat.add_comm (1 + 3 * i) 2, ← Nat.add_assoc]
  rw [hcast, hd, ha1, ha2]

private theorem mul_row_step_post {ts1 ws2 ws ws' pk : List (BitVec 64)}
    {pt2 : List BvTerm} {cap out0 sign out j : BitVec 64}
    (hws'l : ws'.length = ws.length) (h3cap : 3 * cap.toNat ≤ ws.length)
    (h2pos : 0 < ws2.length) (hpt2Eq : pt2 = decodeTermsAt ws2 1 (ws2.getD 0 0#64).toNat)
    (hn2Eq : ws2[0].toNat = pt2.length)
    (houtCap : out0.toNat + pt2.length ≤ cap.toNat) (hcapLt : cap.toNat < 2 ^ 30)
    (hjLt : j.toNat < ws2[0].toNat) (houtEq : out.toNat = out0.toNat + j.toNat)
    (hmAValid : monomValid (ts1.getD 1 0#64) (ts1.getD 2 0#64))
    (hmBValid : monomValid (ws2.getD (2 + 3 * j.toNat) 0#64) (ws2.getD (3 + 3 * j.toNat) 0#64))
    (heval : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
        evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
        sign.truncate w *
          (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
            evalPoly env (pt2.take j.toNat)))
    (hpk0 : pk = ((ws'.set out.toNat
        (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)).set
        (cap.toNat + out.toNat)
        (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)).set
        (2 * cap.toNat + out.toNat)
        (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64)) :
    pk.length = ws.length ∧
    (j + 1).toNat ≤ ws2[0].toNat ∧
    (out + 1).toNat = out0.toNat + (j + 1).toNat ∧
    (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice pk cap.toNat 0 (out + 1).toNat) =
        evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
        sign.truncate w *
          (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
            evalPoly env (pt2.take (j + 1).toNat))) := by
  have hjLtPt2 : j.toNat < pt2.length := hn2Eq ▸ hjLt
  have houtLt : out.toNat < cap.toNat :=
    houtEq ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLtPt2 _) houtCap
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    bv64_add1_lt (Nat.lt_of_lt_of_le hjLtPt2 (Nat.le_trans (Nat.le_add_left _ _) houtCap)) hcapLt
  have hout1 : (out + 1).toNat = out.toNat + 1 := bv64_add1_lt houtLt hcapLt
  have ht2Eq : pt2[j.toNat] =
      ⟨ws2.getD (1 + 3 * j.toNat) 0#64, ws2.getD (2 + 3 * j.toNat) 0#64,
       ws2.getD (3 + 3 * j.toNat) 0#64⟩ :=
    decodeTermsAt_1_getElem h2pos hpt2Eq hjLt
  refine ⟨by simp only [hpk0, List.length_set, hws'l], hj1 ▸ hjLt,
    by rw [hout1, hj1, houtEq, Nat.add_assoc], fun w hw env => ?_⟩
  rw [hout1, hj1, hpk0]
  have hwsS := termsSlice_write_snoc ws' cap.toNat 0 out.toNat
    (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)
    (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)
    (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64)
    (Nat.zero_add _ ▸ houtLt) (hws'l ▸ h3cap)
  simp only [Nat.zero_add] at hwsS
  rw [hwsS, evalPoly_snoc, heval w hw env, evalPoly_take_snoc env pt2 j.toNat hjLtPt2,
    BitVec.mul_add, BitVec.mul_add, BitVec.add_assoc]
  congr 1
  rw [ht2Eq]
  unfold evalTerm
  rw [truncate_mul hw, truncate_mul hw, evalMonom_add _ _ _ _ hmAValid hmBValid env]
  simp only [BitVec.truncate]
  ac_rfl

/-- `bvpoly_mul_row` satisfies `mulRowSpec`. -/
public theorem bvpoly_mul_row_wp (Γ : Env) :
    ∀ xs m Q X, mulRowSpec xs m Q X → Func.wp Γ bvpoly_mul_row_body xs m Q X := by
  rintro ⟨t1, p2, work, cap, out0, sign, ⟨⟩⟩ mem Q X
    ⟨ts1, ws2, ws, pt2, R, hm, hts1l, hp2, hlt2, h3cap, houtCap, hcapLt, hQ⟩
  change BitVec 64 at t1 p2 work cap out0 sign
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by
    rw [h2len, getD0_eq_getElem _ _ h2pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  unfold Func.wp bvpoly_mul_row_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        have hmAValid : monomValid (ts1.getD 1 0#64) (ts1.getD 2 0#64) := by
          apply monomValid_of_or_and_eq_zero
          rw [← getElem_eq_getD0 ts1 (hts1l ▸ by decide) rfl,
            ← getElem_eq_getD0 ts1 (hts1l ▸ by decide) rfl]
          exact hc
        refine wp_loop_inv (ts := [i64, i64])
          (fun (out, j, ()) ml => ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            j.toNat ≤ ws2[0].toNat ∧
            out.toNat = out0.toNat + j.toNat ∧
            (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 out0.toNat) +
                sign.truncate w *
                  (evalTerm env ⟨ts1.getD 0 0#64, ts1.getD 1 0#64, ts1.getD 2 0#64⟩ *
                    evalPoly env (pt2.take j.toNat))) ∧
            (array (t := i64) t1 ts1 ⋆ array (t := i64) p2 ws2 ⋆
              array (t := i64) work ws' ⋆ R) ml)
          (fun (_, j, ()) _ => ws2[0].toNat - j.toNat)
          (fun J hJ => ?_) (fun J (out, j, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨ws, rfl, Nat.zero_le _, by simp only [show (0 : BitVec 64).toNat = 0 from rfl,
                Nat.add_zero], fun w _ env => ?_, hm⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, evalPoly,
                BitVec.mul_zero, BitVec.add_zero]
        · rcases hinv with ⟨ws', hws'l, hjLe, houtEq, heval, hml⟩
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            bv64_add1_le (Nat.le_trans hjLe (hn2Eq ▸ Nat.le_trans (Nat.le_add_left _ _) houtCap))
              hcapLt
          sym =>
            fsteps_nogrp
            · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws' ml hws'l hml (fun h => absurd rfl h)
            · tactic => rw [hj1]; exact Nat.sub_succ_lt_self _ _ (by wnf_omega)
            · tactic =>
                rename_i pk1 pk1_h hpk1 _ _ pk2 pk2_h hpk2 _ _ pk pk_h hpk _
                have hjLt : j.toNat < ws2[0].toNat := by wnf_omega
                have hmBValid : monomValid (ws2.getD (2 + 3 * j.toNat) 0#64)
                    (ws2.getD (3 + 3 * j.toNat) 0#64) := by
                  apply monomValid_of_or_and_eq_zero
                  have hc' := hc
                  rw [getElem_eq_getD0 ws2 _ rfl, getElem_eq_getD0 ws2 _ rfl,
                      Nat.add_comm (3 * j.toNat) 2, Nat.add_comm (3 * j.toNat) 3] at hc'
                  exact hc'
                have hpk0 : pk = ((ws'.set out.toNat
                    (ts1.getD 0 0#64 * sign * ws2.getD (1 + 3 * j.toNat) 0#64)).set
                    (cap.toNat + out.toNat)
                    (ts1.getD 1 0#64 + ws2.getD (2 + 3 * j.toNat) 0#64)).set
                    (2 * cap.toNat + out.toNat)
                    (ts1.getD 2 0#64 + ws2.getD (3 + 3 * j.toNat) 0#64) := by
                  rw [pk_h, pk2_h, pk1_h,
                    getElem_eq_getD0 ts1 _ rfl, getElem_eq_getD0 ts1 _ rfl,
                    getElem_eq_getD0 ts1 _ rfl, getElem_eq_getD0 ws2 _ rfl,
                    getElem_eq_getD0 ws2 _ rfl, getElem_eq_getD0 ws2 _ rfl,
                    Nat.add_comm (3 * j.toNat) 1, Nat.add_comm (3 * j.toNat) 2,
                    Nat.add_comm (3 * j.toNat) 3]
                have hr := mul_row_step_post hws'l h3cap h2pos hpt2Eq hn2Eq houtCap hcapLt
                  hjLt houtEq hmAValid hmBValid heval hpk0
                exact ⟨pk, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, by framecalc⟩
            · tactic =>
                have hjEq : j.toNat = ws2[0].toNat := by wnf_omega
                have houtEq' : out.toNat = out0.toNat + pt2.length := by
                  rw [houtEq, hjEq, hn2Eq]
                refine hQ out ws' ml hws'l hml (fun _ => ⟨houtEq', fun w hw env => ?_⟩)
                have h := heval w hw env
                rw [hjEq, hn2Eq, List.take_length] at h
                exact h

private theorem mul_acc_row_addr (p1 i : BitVec 64) (hiLt : i.toNat < 2 ^ 30) :
    p1 + BitVec.ofNat 64 (8 * (1 + 3 * i.toNat)) = p1 + 1#64 * 8#64 + 3#64 * i * 8#64 := by
  rw [BitVec.add_assoc]; congr 1
  rw [← bv64_mul24_eq i hiLt]
  apply BitVec.eq_of_toNat_eq
  have h8lt : 8 + 8 * (3 * i.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 3 (Nat.le_of_lt hiLt))) 8)
    (by decide)
  have h24 : 8 * (3 * i.toNat) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ 8) h8lt
  rw [Nat.mul_add, Nat.mul_one, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1#64 * 8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt h8lt, Nat.mod_eq_of_lt h24, Nat.mod_eq_of_lt h8lt]

private theorem mul_acc_step_post {ws1 ws'' ws' ws ws0 : List (BitVec 64)}
    {pt1 pt2 : List BvTerm} {cap accLen sign out out' i : BitVec 64} {ws2Len : Nat}
    (h1pos : 0 < ws1.length)
    (hpt1Eq : pt1 = decodeTermsAt ws1 1 (ws1.getD 0 0#64).toNat)
    (hn1Eq : ws1[0].toNat = pt1.length) (hws''l : ws''.length = ws.length)
    (hiLt1 : i.toNat < ws1[0].toNat) (hi1 : (i + 1).toNat = i.toNat + 1)
    (hout'Eq : out'.toNat = out.toNat + pt2.length)
    (houtEq : out.toNat = accLen.toNat + i.toNat * ws2Len)
    (hn2Len : ws2Len = pt2.length)
    (hrowEval : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws'' cap.toNat 0 out'.toNat) =
        evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) +
        sign.truncate w *
          (evalTerm env ⟨((ws1.drop (1 + 3 * i.toNat)).take 3).getD 0 0#64,
            ((ws1.drop (1 + 3 * i.toNat)).take 3).getD 1 0#64,
            ((ws1.drop (1 + 3 * i.toNat)).take 3).getD 2 0#64⟩ *
           evalPoly env pt2))
    (hevalOut : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
        evalPoly env (termsSlice ws0 cap.toNat 0 accLen.toNat) +
        sign.truncate w * (evalPoly env (pt1.take i.toNat) * evalPoly env pt2)) :
    ws''.length = ws.length ∧
    (i + 1).toNat ≤ ws1[0].toNat ∧
    out'.toNat = accLen.toNat + (i + 1).toNat * ws2Len ∧
    (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice ws'' cap.toNat 0 out'.toNat) =
        evalPoly env (termsSlice ws0 cap.toNat 0 accLen.toNat) +
        sign.truncate w * (evalPoly env (pt1.take (i + 1).toNat) * evalPoly env pt2)) := by
  have hiLtPt1 : i.toNat < pt1.length := hn1Eq ▸ hiLt1
  have hgetT : ∀ k < 3,
      ((ws1.drop (1 + 3 * i.toNat)).take 3).getD k 0#64 =
        ws1.getD (1 + 3 * i.toNat + k) 0#64 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hk, List.getElem?_drop]
  have ht1Eq : pt1[i.toNat] =
      ⟨ws1.getD (1 + 3 * i.toNat) 0#64, ws1.getD (2 + 3 * i.toNat) 0#64,
       ws1.getD (3 + 3 * i.toNat) 0#64⟩ :=
    decodeTermsAt_1_getElem h1pos hpt1Eq hiLt1
  refine ⟨hws''l, hi1 ▸ hiLt1, ?_, fun w hw env => ?_⟩
  · rw [hi1, Nat.add_mul, Nat.one_mul, hout'Eq, houtEq, ← hn2Len, Nat.add_assoc]
  · rw [hi1, hrowEval w hw env, hevalOut w hw env,
      evalPoly_take_snoc env pt1 i.toNat hiLtPt1,
      hgetT 0 (by decide), hgetT 1 (by decide), hgetT 2 (by decide)]
    have htm : (⟨ws1.getD (1 + 3 * i.toNat + 0) 0#64,
        ws1.getD (1 + 3 * i.toNat + 1) 0#64,
        ws1.getD (1 + 3 * i.toNat + 2) 0#64⟩ : BvTerm) = pt1[i.toNat] := by
      have ha1 : 1 + 3 * i.toNat + 1 = 2 + 3 * i.toNat := by
        rw [Nat.add_comm (1 + 3 * i.toNat) 1, ← Nat.add_assoc]
      have ha2 : 1 + 3 * i.toNat + 2 = 3 + 3 * i.toNat := by
        rw [Nat.add_comm (1 + 3 * i.toNat) 2, ← Nat.add_assoc]
      rw [ht1Eq, Nat.add_zero, ha1, ha2]
    rw [htm, BitVec.add_mul, BitVec.mul_add, BitVec.add_assoc]

private theorem bv64_sub_toNat_mod (a c : Nat) (hac : a ≤ c) (hc : c < 2 ^ 64) :
    (2 ^ 64 - a + c) % 2 ^ 64 = c - a := by
  have ha : a ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt hac hc)
  have hlt : c - a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le c a) hc
  rw [← Nat.sub_add_comm ha, Nat.add_sub_assoc hac, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

/-- `bvpoly_mul_acc` satisfies `mulAccSpec`. -/
public theorem bvpoly_mul_acc_wp (Γ : Env)
    (hMR : Γ.Has "bvpoly_mul_row" mulRowSpec) :
    ∀ xs m Q X, mulAccSpec xs m Q X → Func.wp Γ bvpoly_mul_acc_body xs m Q X := by
  rintro ⟨p1, p2, work, cap, accLen, sign, ⟨⟩⟩ mem Q X
    ⟨ws1, ws2, ws, pt1, pt2, R, hm, hp1, hp2, hlt1, hlt2, h3cap, haccCap, hcapLt, hQ⟩
  change BitVec 64 at p1 p2 work cap accLen sign
  obtain ⟨h1pos, h1nt, h13, hpt1Eq, h1len⟩ := parsePolyAt_elim hp1
  obtain ⟨h2pos, h2nt, h23, hpt2Eq, h2len⟩ := parsePolyAt_elim hp2
  have hws1Len : ws1.length = 1 + 3 * ws1[0].toNat := by
    rw [h1len, getD0_eq_getElem _ _ h1pos]
  have hws2Len : ws2.length = 1 + 3 * ws2[0].toNat := by
    rw [h2len, getD0_eq_getElem _ _ h2pos]
  have hn1Eq : ws1[0].toNat = pt1.length := by
    rw [hpt1Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h1pos]
  have hn2Eq : ws2[0].toNat = pt2.length := by
    rw [hpt2Eq, decodeTermsAt_length, getD0_eq_getElem _ _ h2pos]
  unfold Func.wp bvpoly_mul_acc_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn1z : pt1.length = 0 := by rw [← hn1Eq]; wnf_omega
        have hnil : pt1 = [] := List.eq_nil_of_length_eq_zero hn1z
        refine hQ accLen ws mem rfl hm (fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩)
        simp only [hnil, evalPoly, BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero]
    · tactic =>
        have hn2z : pt2.length = 0 := by rw [← hn2Eq]; wnf_omega
        have hnil : pt2 = [] := List.eq_nil_of_length_eq_zero hn2z
        refine hQ accLen ws mem rfl hm (fun _ => ⟨Nat.le_refl _, haccCap, fun w _ env => ?_⟩)
        simp only [hnil, evalPoly, BitVec.mul_zero, BitVec.add_zero]
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · tactic => exact hQ 0xFFFFFFFFFFFFFFFF#64 ws mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hn1Ne hn2Ne hn1Le hn2Le
        have hn1LeC : ws1[0].toNat ≤ cap.toNat := by wnf_omega
        have hn2LeC : ws2[0].toNat ≤ cap.toNat := by wnf_omega
        have hmulLt64 : ws1[0].toNat * ws2[0].toNat < 2 ^ 64 := by
          have h1 : ws1[0].toNat ≤ 2 ^ 30 := Nat.le_of_lt (Nat.lt_of_le_of_lt hn1LeC hcapLt)
          have h2 : ws2[0].toNat ≤ 2 ^ 30 := Nat.le_of_lt (Nat.lt_of_le_of_lt hn2LeC hcapLt)
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
        have hprodLeC : ws1[0].toNat * ws2[0].toNat ≤ cap.toNat - accLen.toNat := by
          rw [Nat.mod_eq_of_lt hmulLt64,
            bv64_sub_toNat_mod accLen.toNat cap.toNat haccCap cap.isLt] at hc
          exact Nat.le_of_not_lt hc
        refine wp_loop_inv (ts := [i64, i64])
          (fun (out, i, ()) ml => ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            i.toNat ≤ ws1[0].toNat ∧
            out.toNat = accLen.toNat + i.toNat * ws2[0].toNat ∧
            (∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
              evalPoly env (termsSlice ws' cap.toNat 0 out.toNat) =
                evalPoly env (termsSlice ws cap.toNat 0 accLen.toNat) +
                sign.truncate w * (evalPoly env (pt1.take i.toNat) * evalPoly env pt2)) ∧
            (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
              array (t := i64) work ws' ⋆ R) ml)
          (fun (_, i, ()) _ => ws1[0].toNat - i.toNat)
          (fun J hJ => ?_) (fun J (out, i, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨ws, rfl, Nat.zero_le _, by simp only [show (0 : BitVec 64).toNat = 0 from rfl,
                Nat.zero_mul, Nat.add_zero], fun w _ env => ?_, hm⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, evalPoly,
                BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero]
        · rcases hinv with ⟨ws', hws'l, hiLe, houtEq, hevalOut, hml⟩
          have hi1 : (i + 1).toNat = i.toNat + 1 :=
            bv64_add1_le (Nat.le_trans hiLe hn1LeC) hcapLt
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt1 : i.toNat < ws1[0].toNat := by wnf_omega
                have houtCap : out.toNat + pt2.length ≤ cap.toNat := by
                  have hmul : (i.toNat + 1) * ws2[0].toNat ≤ ws1[0].toNat * ws2[0].toNat :=
                    Nat.mul_le_mul_right _ hiLt1
                  rw [Nat.add_mul, Nat.one_mul] at hmul
                  have hle := Nat.add_le_add_left (Nat.le_trans hmul hprodLeC) accLen.toNat
                  rw [Nat.add_sub_of_le haccCap, ← Nat.add_assoc] at hle
                  rwa [houtEq, ← hn2Eq]
                have h4le : 4 + 3 * i.toNat ≤ ws1.length := by
                  rw [hws1Len, show 4 + 3 * i.toNat = 1 + 3 * (i.toNat + 1) by
                    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (3 * i.toNat) 3, ← Nat.add_assoc]]
                  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 hiLt1) 1
                have h4eq : 4 + 3 * i.toNat = (1 + 3 * i.toNat) + 3 := by
                  rw [Nat.add_comm (1 + 3 * i.toNat) 3, ← Nat.add_assoc]
                have hsp1 := array64_split_slice p1 ws1 (1 + 3 * i.toNat) (4 + 3 * i.toNat)
                  (Nat.add_le_add_right (by decide) _) h4le
                  (nat_mul_lt_pow64 (by decide) (Nat.lt_trans hlt1 (by decide)))
                rw [h4eq, Nat.add_sub_cancel_left,
                  mul_acc_row_addr p1 i (Nat.lt_trans hiLt1 (Nat.lt_of_le_of_lt hn1LeC hcapLt))]
                  at hsp1
                have hml' : (array (t := i64) (p1 + 1#64 * 8#64 + 3#64 * i * 8#64)
                      ((ws1.drop (1 + 3 * i.toNat)).take 3) ⋆
                    array (t := i64) p2 ws2 ⋆ array (t := i64) work ws' ⋆
                    (array (t := i64) p1 (ws1.take (1 + 3 * i.toNat)) ⋆
                     array (t := i64) (p1 + BitVec.ofNat 64 (8 * (4 + 3 * i.toNat)))
                       (ws1.drop (4 + 3 * i.toNat)) ⋆ R)) ml := by
                  rw [hsp1] at hml
                  framecalc using hml
                have h3eq : ((ws1.drop (1 + 3 * i.toNat)).take 3).length = 3 := by
                  rw [List.length_take, List.length_drop, Nat.min_eq_left]
                  exact Nat.le_sub_of_add_le' (h4eq ▸ h4le)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec
                    apply hMR
                    dsimp only [vals, Arg.val]
                    refine ⟨_, _, _, pt2, _, hml', h3eq, hp2, hlt2, hws'l ▸ h3cap, houtCap, hcapLt,
                      fun out' ws'' ml' hws''l hmlOut hrowOk => ?_⟩
                    sym =>
                      fsteps
                      · tactic =>
                          have hmlBack : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
                              array (t := i64) work ws'' ⋆ R) ml' := by
                            rw [hsp1]; framecalc using hmlOut
                          exact hQ 0xFFFFFFFFFFFFFFFF#64 ws'' ml' (hws''l.trans hws'l) hmlBack
                            (fun h => absurd rfl h)
                      · tactic => rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt1
                      · tactic =>
                          obtain ⟨hout'Eq, hrowEval⟩ := hrowOk hc
                          have hmlBack : (array (t := i64) p1 ws1 ⋆ array (t := i64) p2 ws2 ⋆
                              array (t := i64) work ws'' ⋆ R) ml' := by
                            rw [hsp1]; framecalc using hmlOut
                          have hs := mul_acc_step_post h1pos hpt1Eq hn1Eq (hws''l.trans hws'l)
                            hiLt1 hi1 hout'Eq houtEq hn2Eq hrowEval hevalOut
                          exact ⟨ws'', hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hmlBack⟩
            · tactic =>
                have hiEq : i.toNat = ws1[0].toNat := by wnf_omega
                rw [hiEq] at houtEq
                have houtCap : out.toNat ≤ cap.toNat := by
                  have hle := Nat.add_le_add_left hprodLeC accLen.toNat
                  rw [Nat.add_sub_of_le haccCap] at hle
                  exact houtEq ▸ hle
                have houtGe : accLen.toNat ≤ out.toNat := houtEq ▸ Nat.le_add_right _ _
                refine hQ out ws' ml hws'l hml (fun _ => ⟨houtGe, houtCap, fun w hw env => ?_⟩)
                have h := hevalOut w hw env
                rw [hiEq, hn1Eq, List.take_length] at h
                exact h

end LeanQbe.T.Examples.GrindCheckers.BvPoly
