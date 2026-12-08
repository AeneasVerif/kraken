/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp1b
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes

/-!
# FrameCalc WP Proofs: `BVP1` Polynomial Matching & Hypothesis Justification (`HelpersSubBvp2`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_bv_check_poly_match`
- `sc_bv_check_diff_eq`
- `sc_bv_lit_matches_hyp`
- `sc_bv_justify_hyp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open scoped LeanQbe.T.FC

public section

/-! ## 1. Shared SoA Scratch Carving & Sub-Checker Call Wrappers -/

theorem bv_termsSlice_append_left (ws1 ws2 : List (BitVec 64)) (cap n : Nat)
    (h1 : ws1.length = 3 * cap) (hn : n ≤ cap) :
    termsSlice (ws1 ++ ws2) cap 0 n = termsSlice ws1 cap 0 n := by
  unfold termsSlice; apply List.map_congr_left
  intro k hk; rw [List.mem_range] at hk; unfold termAt
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : k < ws1.length),
    List.getElem?_append_left (by omega : cap + k < ws1.length),
    List.getElem?_append_left (by omega : 2 * cap + k < ws1.length)]

theorem bv_subwork_carve_soa {scr : BitVec 64} {swLen cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hge : 1088 ≤ swLen) (hsw32 : swLen < 2 ^ 32) (hcap : cap = (swLen - 1024) / 64)
    (hm : (region scr swLen ⋆ R) m) :
    ∃ (t0 t1 t2 t3 : BitVec 64) (soa1 soa2 : List (BitVec 64)) (Rem : Mem 64 → Prop),
      soa1.length = 3 * cap ∧ soa2.length = 3 * cap ∧
      (region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
        region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) soa2 ⋆ Rem ⋆ R) m ∧
      (∀ (t0' t1' t2' t3' : BitVec 64) (soa1' soa2' : List (BitVec 64)) (m' : Mem 64),
        soa1'.length = 3 * cap → soa2'.length = 3 * cap →
        (region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', t3'] ⋆
          region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1' ⋆
          array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) soa2' ⋆ Rem ⋆ R) m' →
        (region scr swLen ⋆ R) m') ∧
      (∀ (t0' t1' t2' t3' : BitVec 64) (soaAll : List (BitVec 64)) (m' : Mem 64),
        soaAll.length = 6 * cap →
        (region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', t3'] ⋆
          region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soaAll ⋆ Rem ⋆ R) m' →
        (region scr swLen ⋆ R) m') := by
  have h48 : 48 * cap ≤ swLen - 1024 := by omega
  have hsp1 := region_split_eq (a := scr) (n1 := 768) (n2 := swLen - 768) (n := swLen)
    (by omega) (by omega)
  have hm1 : (region (scr + 768#64) (swLen - 768) ⋆ (region scr 768 ⋆ R)) m := by
    rw [hsp1] at hm; change (region scr 768 ⋆ region (scr + 768#64) _ ⋆ R) m at hm
    framecalc using hm
  obtain ⟨tmpWs, htmpL, hm2⟩ := region_carve_array64_frame (cnt := 4) (by omega) (by omega) hm1
  rcases tmpWs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩ <;> try (simp at htmpL)
  rw [array64_eq_array, show scr + 768#64 + BitVec.ofNat 64 (8 * 4) = scr + 800#64 by
    change scr + BitVec.ofNat 64 768 + BitVec.ofNat 64 32 = scr + BitVec.ofNat 64 800
    exact ptr_add_ofNat_assoc scr 768 32] at hm2
  have hsp2 := region_split_eq (a := scr + 800#64) (n1 := 224) (n2 := swLen - 1024)
    (n := swLen - 768 - 8 * 4) (by omega) (by omega)
  rw [show scr + 800#64 + BitVec.ofNat 64 224 = scr + 1024#64 by
    change scr + BitVec.ofNat 64 800 + BitVec.ofNat 64 224 = scr + BitVec.ofNat 64 1024
    exact ptr_add_ofNat_assoc scr 800 224] at hsp2
  have hm3 : (region (scr + 1024#64) (swLen - 1024) ⋆
      (region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
        region (scr + 800#64) 224 ⋆ R)) m := by rw [hsp2] at hm2; framecalc using hm2
  obtain ⟨soa1, hsoa1L, hm4⟩ :=
    region_carve_array64_frame (cnt := 3 * cap) (by omega) (by omega) hm3
  rw [array64_eq_array, show 8 * (3 * cap) = 24 * cap by omega] at hm4
  have hm4' : (region (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) (swLen - 1024 - 24 * cap) ⋆
      (array (t := i64) (scr + 1024#64) soa1 ⋆ region scr 768 ⋆
        array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆ R)) m := by
    framecalc using hm4
  obtain ⟨soa2, hsoa2L, hm5⟩ :=
    region_carve_array64_frame (cnt := 3 * cap) (by omega) (by omega) hm4'
  rw [array64_eq_array, show 8 * (3 * cap) = 24 * cap by omega, ptr_add_ofNat_assoc,
    show 24 * cap + 24 * cap = 48 * cap by omega,
    show swLen - 1024 - 24 * cap - 24 * cap = swLen - 1024 - 48 * cap by omega] at hm5
  let Rem : Mem 64 → Prop :=
    region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024 - 48 * cap)
  have hmergeAll : ∀ (t0' t1' t2' t3' : BitVec 64) (soaAll : List (BitVec 64)) (m' : Mem 64),
      soaAll.length = 6 * cap →
      (region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', t3'] ⋆
        region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soaAll ⋆ Rem ⋆ R) m' →
      (region scr swLen ⋆ R) m' := by
    intro t0' t1' t2' t3' soaAll m' hallL hm'
    have hA : (array64 (scr + 768#64) [t0', t1', t2', t3'] ⋆ (array64 (scr + 1024#64) soaAll ⋆
        (region scr 768 ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ R))) m' := by
      simp only [array64_eq_array]; framecalc using hm'
    have hB := sep_mono (fun _ h => array64_to_region_len (n := 4) rfl (by decide) h) hA
    change (region (scr + 768#64) 32 ⋆ _) m' at hB
    have hC : (array64 (scr + 1024#64) soaAll ⋆ (region scr 768 ⋆ region (scr + 768#64) 32 ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ R)) m' := by framecalc using hB
    have hD := sep_mono (fun _ h => array64_to_region_len hallL (by omega) h) hC
    change (region (scr + 1024#64) (8 * (6 * cap)) ⋆ _) m' at hD
    rw [show 8 * (6 * cap) = 48 * cap by omega] at hD
    have hE : (((region scr 768 ⋆ region (scr + 768#64) 32) ⋆ region (scr + 800#64) 224) ⋆
        (region (scr + 1024#64) (48 * cap) ⋆ Rem) ⋆ R) m' := by framecalc using hD
    rw [region_merge_of_sum rfl (show 768 + 32 = 800 from rfl) (by decide),
      region_merge_of_sum rfl (show 800 + 224 = 1024 from rfl) (by decide)] at hE
    dsimp only [Rem] at hE
    rw [region_merge_of_sum rfl
      (by omega : 48 * cap + (swLen - 1024 - 48 * cap) = swLen - 1024) (by omega)] at hE
    have hF : ((region scr 1024 ⋆ region (scr + 1024#64) (swLen - 1024)) ⋆ R) m' := by
      framecalc using hE
    rwa [region_merge_of_sum rfl (by omega : 1024 + (swLen - 1024) = swLen) (by omega)] at hF
  refine ⟨t0, t1, t2, t3, soa1, soa2, Rem, hsoa1L, hsoa2L,
    by dsimp only [Rem]; framecalc using hm5, ?_, hmergeAll⟩
  intro t0' t1' t2' t3' soa1' soa2' m' hs1' hs2' hm'
  have happ := array_append (t := i64) (scr + 1024#64) soa1' soa2'
  rw [show i64.bytes * soa1'.length = 24 * cap by change 8 * _ = _; omega] at happ
  refine hmergeAll t0' t1' t2' t3' (soa1' ++ soa2') m' (by simp [hs1', hs2']; omega) ?_
  rw [happ]; framecalc using hm'

theorem bv_soa_merge_pair {p : BitVec 64} {cap : Nat} {soa1 soa2 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : soa1.length = 3 * cap)
    (hm : (array (t := i64) p soa1 ⋆
      array (t := i64) (p + BitVec.ofNat 64 (24 * cap)) soa2 ⋆ R) m) :
    (array (t := i64) p (soa1 ++ soa2) ⋆ R) m := by
  have happ := array_append (t := i64) p soa1 soa2
  rw [show i64.bytes * soa1.length = 24 * cap by change 8 * _ = _; omega] at happ
  rw [happ]; framecalc using hm

theorem wp_bv_width_mask_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    {width : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ r : BitVec 64, (r ≠ 0#64 → ValidWidth width.toNat ∧ r = widthMask width.toNat) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "bvpoly_width_mask" (Arg.var width, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, hMask (width, ()) m _ X hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_sort_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSort : Γ.Has "bvpoly_sort" sortSpec)
    {work cap n : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (array (t := i64) work ws ⋆ R) m)
    (hlen : ws.length = 6 * cap.toNat) (hn : n.toNat ≤ cap.toNat) (hcap : cap.toNat < 2 ^ 30)
    (hk : ∀ ws' m', ws'.length = ws.length →
      List.Perm (termsSlice ws' cap.toNat 0 n.toNat) (termsSlice ws cap.toNat 0 n.toNat) →
      (array (t := i64) work ws' ⋆ R) m' → wp Γ Q X (k (n, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort"
      (Arg.var work, Arg.var cap, Arg.var n, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hSort (work, cap, n, ()) m _ X ⟨ws, R, hm, hlen, hn, hcap, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_check_zero_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec)
    {work cap n mask : BitVec 64} {ws : List (BitVec 64)} {w : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (array (t := i64) work ws ⋆ R) m)
    (hlen : 3 * cap.toNat ≤ ws.length) (hn : n.toNat ≤ cap.toNat) (hcap : cap.toNat < 2 ^ 30)
    (hw : ValidWidth w) (hmask : mask = widthMask w)
    (hk : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → ∀ env : Nat → BitVec w, evalPoly env (termsSlice ws cap.toNat 0 n.toNat) = 0#w) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero"
      (Arg.var work, Arg.var cap, Arg.var n, Arg.var mask, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hZero (work, cap, n, mask, ()) m _ X ⟨ws, w, R, hm, hlen, hn, hcap, hw, hmask, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_accum_expr_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAcc : Γ.Has "sc_bv_accum_expr" scBvAccumExprSpec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr tid sign vmapPtr nvAndCap scr t0 t1 t2 accLen : BitVec 64}
    {soaWs : List (BitVec 64)} {w : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
      array (t := i64) (scr + 768#64) [t0, t1, t2, accLen] ⋆ region (scr + 800#64) 224 ⋆
      array (t := i64) (scr + 1024#64) soaWs ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth w) (hvmap : BvVmapValid prob vmapBytes (nvAndCap.toNat % 2 ^ 32) w)
    (htid : NodeHasBvWidth prob tid.toNat w)
    (hcapPos : 0 < nvAndCap.toNat / 2 ^ 32) (hcap30 : nvAndCap.toNat / 2 ^ 32 < 2 ^ 30)
    (hsoaL : soaWs.length = 3 * (nvAndCap.toNat / 2 ^ 32))
    (haccLe : accLen.toNat ≤ nvAndCap.toNat / 2 ^ 32)
    (hk : ∀ (r t0' t1' t2' accLen' : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
      soaWs'.length = 3 * (nvAndCap.toNat / 2 ^ 32) →
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
        array (t := i64) (scr + 768#64) [t0', t1', t2', accLen'] ⋆ region (scr + 800#64) 224 ⋆
        array (t := i64) (scr + 1024#64) soaWs' ⋆ R) m' →
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
        r = accLen' ∧ accLen.toNat ≤ r.toNat ∧ r.toNat ≤ nvAndCap.toNat / 2 ^ 32 ∧
        let vmap := bvVmapFromBytes vmapBytes (nvAndCap.toNat % 2 ^ 32)
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let env := mkBvPolyEnv prob M ρ w vmap
          evalPoly env (termsSlice soaWs' (nvAndCap.toNat / 2 ^ 32) 0 r.toNat) =
            evalPoly env (termsSlice soaWs (nvAndCap.toNat / 2 ^ 32) 0 accLen.toNat) +
            sign.truncate w * evalBvNode prob M ρ w tid.toNat) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_accum_expr"
      (Arg.var probPtr, Arg.var tid, Arg.imm sign, Arg.var vmapPtr, Arg.var nvAndCap,
       Arg.var scr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hAcc (probPtr, tid, sign, vmapPtr, nvAndCap, scr, ()) m _ X
      ⟨prob, probBytes, vmapBytes, w, t0, t1, t2, accLen, soaWs, R,
       hm, hprob, hwf, htyp, hw, hvmap, htid, hcapPos, hcap30, hsoaL, haccLe, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_neg_poly_acc_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hNeg : Γ.Has "sc_bv_neg_poly_acc" scBvNegPolyAccSpec)
    {polyBytes : List UInt8} {polyWs soaWs : List (BitVec 64)} {poly : List BvTerm}
    {polyPtr soaPtr cap accLen : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes polyPtr polyBytes ⋆ array (t := i64) soaPtr soaWs ⋆ R) m)
    (hbo : bytesOf (t := i64) polyWs = polyBytes)
    (hparse : parsePolyAt polyWs 0 = some (poly, polyWs.length))
    (h60 : polyBytes.length < 2 ^ 60)
    (hcapPos : 0 < cap.toNat) (hcap30 : cap.toNat < 2 ^ 30)
    (hsoaL : soaWs.length = 3 * cap.toNat) (haccLe : accLen.toNat ≤ cap.toNat)
    (hk : ∀ (r : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
      soaWs'.length = 3 * cap.toNat →
      (bytes polyPtr polyBytes ⋆ array (t := i64) soaPtr soaWs' ⋆ R) m' →
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
        accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
        ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
          evalPoly env (termsSlice soaWs' cap.toNat 0 r.toNat) =
            evalPoly env (termsSlice soaWs cap.toNat 0 accLen.toNat) - evalPoly env poly) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_bv_neg_poly_acc"
      (Arg.var polyPtr, Arg.var soaPtr, Arg.var cap, Arg.var accLen, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hNeg (polyPtr, soaPtr, cap, accLen, ()) m _ X
      ⟨polyBytes, polyWs, soaWs, poly, R, hm, hbo, hparse, h60, hcapPos, hcap30, hsoaL,
       haccLe, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_store_tmp3_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {tmpPtr t0 t1 t2 t3 : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hm : (array (t := i64) tmpPtr [t0, t1, t2, t3] ⋆ R) m)
    (hk : ∀ m', (array (t := i64) tmpPtr [t0, t1, t2, 0#64] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 3, ())) fun i3 =>
      .let_ (Op.mk (.mul i64) (Arg.var i3.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var tmpPtr, Arg.var o3.fst, ())) fun p3 =>
      .store (t := i64) (Arg.imm 0) (Arg.var p3.fst) k) m := by
  sym => fsteps_nogrp; tactic => apply hk; framecalc

theorem wp_bv_pack_or_shl32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {lo hi : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (lo ||| (hi <<< (32 : Nat)), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (Arg.var hi, Arg.imm 32, ())) fun s =>
      .let_ (Op.mk (.or i64) (Arg.var lo, Arg.var s.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem bv_pack32_parts {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32) :
    (lo ||| (hi <<< (32 : Nat))).toNat % 2 ^ 32 = lo.toNat ∧
    (lo ||| (hi <<< (32 : Nat))).toNat / 2 ^ 32 = hi.toNat := by
  have hsh : (hi <<< (32 : Nat)).toNat = hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hor : (lo ||| (hi <<< (32 : Nat))).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_or, hsh]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi32 : i < 32
    · have h1 : (hi.toNat * 2 ^ 32).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp; omega
      have h2 : (lo.toNat + hi.toNat * 2 ^ 32).testBit i = lo.toNat.testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlo]; simp [hi32]
      rw [h1, h2, Bool.or_false]
    · have h1 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        calc lo.toNat < 2 ^ 32 := hlo
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (lo.toNat + hi.toNat * 2 ^ 32).testBit i = (hi.toNat * 2 ^ 32).testBit i := by
        have hge : 32 ≤ i := by omega
        rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlo,
          Nat.testBit_two_pow_mul]; simp [hi32, hge]
      rw [h1, h2, Bool.false_or]
  rw [hor]; constructor <;> omega

theorem bv_and_ff_toNat (x : BitVec 64) : (x &&& 0xFF#64).toNat = x.toNat % 256 := by
  have hm : (0xFF#64).toNat = 2 ^ 8 - 1 := by decide
  rw [BitVec.toNat_and, hm]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

theorem bv_and_u32_toNat (x : BitVec 64) : (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  have hm : (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 := by decide
  rw [BitVec.toNat_and, hm]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem wp_let_cmp_eq_var_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hne : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hne (by assumption)

theorem wp_bv_check_poly_match_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hPM : Γ.Has "sc_bv_check_poly_match" scBvCheckPolyMatchSpec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes vmapBytes polyBytes : List UInt8} {polyWs : List (BitVec 64)}
    {poly : List BvTerm} {tid vmapPtr nvAndW polyPtr : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (htid : NodeHasBvWidth prob tid.toNat ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) polyWs = polyBytes)
    (hparse : parsePolyAt polyWs 0 = some (poly, polyWs.length))
    (h60 : polyBytes.length < 2 ^ 60) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) tid.toNat =
            evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256) vmap) poly) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_check_poly_match"
      (Arg.var st.workPtr, Arg.var tid, Arg.var vmapPtr, Arg.var nvAndW, Arg.var polyPtr, ()) k)
      m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hPM (st.workPtr, tid, vmapPtr, nvAndW, polyPtr, ()) m _ X
      ⟨st, prob, probBytes, vmapBytes, polyBytes, polyWs, poly, R,
       rfl, hprob, hwf, htyp, hw, hvmap, htid, hbo, hparse, h60, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. `sc_bv_check_poly_match_wp` -/

theorem sc_bv_check_poly_match_wp (Γ : Env)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hAcc : Γ.Has "sc_bv_accum_expr" scBvAccumExprSpec)
    (hNeg : Γ.Has "sc_bv_neg_poly_acc" scBvNegPolyAccSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec)
    (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) :
    ∀ xs m Q X, scBvCheckPolyMatchSpec xs m Q X →
      Func.wp Γ sc_bv_check_poly_match_body xs m Q X := by
  rintro ⟨statePtr, tidBv, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, vmapBytes, polyBytes, polyWs, poly, R,
     hstPtr, hprob, hwf, htyp, hw, hvmap, htid, hbo, hparse, hpb60, hsw32, hm, hQ⟩
  subst hstPtr; unfold Func.wp sc_bv_check_poly_match_body
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M := hret0 mem hm
  obtain ⟨⟨_, hc0⟩, _, ⟨_, hc32⟩, _, ⟨_, hc104⟩, ⟨_, hc112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by framecalc using hm)
  dsimp only
  refine wp_load_cell64_off hc112 ?_; refine wp_let_cmp_ult_imm_ret0 hret0M fun hswGe => ?_
  change 1088 ≤ st.subWorkLen.toNat at hswGe
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_
  refine wp_let_and_imm ?_; dsimp only
  let nVarsBv := nvAndW &&& 255
  let widthBv := (nvAndW >>> (8 : Nat)) &&& 255
  have hnvE : nVarsBv.toNat = nvAndW.toNat % 256 := bv_and_ff_toNat nvAndW
  have hwE : widthBv.toNat = (nvAndW.toNat / 256) % 256 := by
    change ((nvAndW >>> (8 : Nat)) &&& 0xFF#64).toNat = _
    rw [bv_and_ff_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine wp_bv_width_mask_at hMask fun maskBv hmaskOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hmaskNe0 => ?_
  have hmaskEq : maskBv = widthMask ((nvAndW.toNat / 256) % 256) := by
    rw [← hwE]; exact (hmaskOk hmaskNe0).2
  refine wp_load_cell64_off hc32 ?_; refine wp_load_cell64_off hc104 ?_
  refine wp_let_add_var ?_; dsimp only
  refine wp_load_cell64_off hc112 ?_; refine wp_let_sub_imm_bv ?_; dsimp only
  refine wp_let_lshr_imm (n := 6) rfl (by decide) ?_; dsimp only
  let scr := st.workPtr + st.subWorkOff
  let capBv := (st.subWorkLen - 1024) >>> (6 : Nat)
  have hcapE : capBv.toNat = (st.subWorkLen.toNat - 1024) / 64 := by
    dsimp only [capBv]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv64_sub_toNat_eq (by change 1024 ≤ st.subWorkLen.toNat; omega)]; rfl
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hcapNe0 => ?_
  refine wp_let_cmp_uge_imm_ret0 hret0M fun hcapLt30 => ?_
  have hcapPos : 0 < capBv.toNat := bv64_ne0_toNat_pos hcapNe0
  have hcap30 : capBv.toNat < 2 ^ 30 := by change capBv.toNat < 0x40000000 at hcapLt30; omega
  obtain ⟨t0, t1, t2, t3, soa1, soa2, Rem, hs1L, hs2L, hmCarv, hUnPair, hUnAll⟩ :=
    bv_subwork_carve_soa (scr := scr) (swLen := st.subWorkLen.toNat) (cap := capBv.toNat)
      hswGe hsw32 hcapE (m := mem) (by framecalc using hm)
  refine wp_let_add_imm_bv ?_; dsimp only
  have htmpM : (array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
      (region scr 768 ⋆ region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        bytes polyPtr polyBytes ⋆ R)) mem := by framecalc using hmCarv
  refine wp_bv_store_tmp3_zero htmpM fun m0 hm0 => ?_
  obtain ⟨⟨_, hc0_0⟩, _, _, _, _, _⟩ := sundanceStateAt_fields (m := m0) (by framecalc using hm0)
  refine wp_load_cell64_0 hc0_0 ?_; refine wp_bv_pack_or_shl32 ?_; dsimp only
  have hpk := bv_pack32_parts (lo := nVarsBv) (hi := capBv) (by omega) (by omega)
  have hmAcc : (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
      array (t := i64) (scr + 768#64) [t0, t1, t2, 0#64] ⋆ region (scr + 800#64) 224 ⋆
      array (t := i64) (scr + 1024#64) soa1 ⋆
      (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ bytes polyPtr polyBytes ⋆ R)) m0 := by framecalc using hm0
  refine wp_bv_accum_expr_at hAcc hmAcc hprob hwf htyp hw
    (by rw [hpk.1, hnvE]; exact hvmap) htid (by rw [hpk.2]; exact hcapPos)
    (by rw [hpk.2]; exact hcap30) (by rw [hpk.2]; exact hs1L) (Nat.zero_le _)
    fun r1 t0' t1' t2' al' soa1' m1 hs1' hm1 haccOk => ?_
  have hret0_1 : Q (0#64, ()) m1 :=
    hret0 m1 (by have h := hUnPair t0' t1' t2' al' soa1' soa2 m1
                   (by rw [hpk.2] at hs1'; exact hs1') hs2L (by framecalc using hm1)
                 framecalc using h)
  refine wp_let_cmp_eq_var_ret0 hret0_1 fun hr1Ne => ?_
  have hr1Ne' : r1 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hr1Ne (h.trans BitVec.ofNat_eq_ofNat)
  obtain ⟨_, _, hr1Le, hev1⟩ := haccOk hr1Ne'
  rw [hpk.2] at hs1' hr1Le
  refine wp_let_add_imm_bv ?_; dsimp only
  have hmNeg : (bytes polyPtr polyBytes ⋆ array (t := i64) (scr + 1024#64) soa1' ⋆
      (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
        array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ R)) m1 := by framecalc using hm1
  refine wp_bv_neg_poly_acc_at hNeg hmNeg hbo hparse hpb60 hcapPos hcap30 hs1' hr1Le
    fun r2 soa1'' m2 hs1'' hm2 hnegOk => ?_
  have hret0_2 : Q (0#64, ()) m2 :=
    hret0 m2 (by
      have h := hUnPair t0' t1' t2' al' soa1'' soa2 m2 hs1'' hs2L (by framecalc using hm2)
      framecalc using h)
  refine wp_let_cmp_eq_var_ret0 hret0_2 fun hr2Ne => ?_
  have hr2Ne' : r2 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hr2Ne (h.trans BitVec.ofNat_eq_ofNat)
  obtain ⟨_, hr2Le, hev2⟩ := hnegOk hr2Ne'
  refine wp_let_add_imm_bv ?_; dsimp only
  have hmSort : (array (t := i64) (scr + 1024#64) (soa1'' ++ soa2) ⋆
      (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆ R)) m2 :=
    bv_soa_merge_pair hs1'' (by framecalc using hm2)
  refine wp_bv_sort_at hSort hmSort (by simp [hs1'', hs2L]; omega) hr2Le hcap30
    fun soaS m3 hsoaSL hperm hm3 => ?_
  have hsoaSL' : soaS.length = 6 * capBv.toNat := by simp [hs1'', hs2L] at hsoaSL; omega
  refine wp_bv_check_zero_at hZero hm3 (by change 3 * capBv.toNat ≤ soaS.length; omega)
    hr2Le hcap30 hw hmaskEq
    fun rc h01 hzeroOk => ?_; dsimp only; simp only [wp]
  have hmFinal : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region scr st.subWorkLen.toNat ⋆ R) m3 := by
    have h := hUnAll t0' t1' t2' al' soaS m3 hsoaSL' (by framecalc using hm3)
    framecalc using h
  refine hQ rc m3 h01 hmFinal fun hrc1 M ρ => ?_
  have h0 := hzeroOk hrc1 (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
    (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)))
  rw [evalPoly_perm _ hperm, bv_termsSlice_append_left soa1'' soa2 capBv.toNat r2.toNat hs1'' hr2Le,
    hev2 _ (validWidth_le64 hw)] at h0
  have h1 := hev1 M ρ
  rw [hpk.1, hpk.2, hnvE] at h1
  change evalPoly _ (termsSlice soa1' capBv.toNat 0 r1.toNat) =
    evalPoly _ (termsSlice soa1 capBv.toNat 0 0) +
      (1#64).truncate ((nvAndW.toNat / 256) % 256) *
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) tidBv.toNat at h1
  rw [show termsSlice soa1 capBv.toNat 0 0 = [] from rfl, evalPoly_nil, BitVec.zero_add,
    truncate_one (validWidth_pos hw), BitVec.one_mul] at h1
  rw [h1] at h0
  exact bv_eq_of_sub_zero h0

/-! ## 3. `sc_bv_check_diff_eq_wp` -/

theorem sc_bv_check_diff_eq_wp (Γ : Env)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hAcc : Γ.Has "sc_bv_accum_expr" scBvAccumExprSpec)
    (hNeg : Γ.Has "sc_bv_neg_poly_acc" scBvNegPolyAccSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec)
    (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) :
    ∀ xs m Q X, scBvCheckDiffEqSpec xs m Q X →
      Func.wp Γ sc_bv_check_diff_eq_body xs m Q X := by
  rintro ⟨statePtr, t1t2, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, vmapBytes, polyBytes, polyWs, poly, R,
     hstPtr, hprob, hwf, htyp, hw, hvmap, ht1, ht2, hbo, hparse, hpb60, hsw32, hm, hQ⟩
  subst hstPtr; unfold Func.wp sc_bv_check_diff_eq_body
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M := hret0 mem hm
  obtain ⟨⟨_, hc0⟩, _, ⟨_, hc32⟩, _, ⟨_, hc104⟩, ⟨_, hc112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by framecalc using hm)
  dsimp only
  refine wp_load_cell64_off hc112 ?_; refine wp_let_cmp_ult_imm_ret0 hret0M fun hswGe => ?_
  change 1088 ≤ st.subWorkLen.toNat at hswGe
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 32) rfl (by decide) ?_
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_
  refine wp_let_and_imm ?_; dsimp only
  let t1Bv := t1t2 &&& 4294967295
  let t2Bv := t1t2 >>> (32 : Nat)
  let nVarsBv := nvAndW &&& 255
  let widthBv := (nvAndW >>> (8 : Nat)) &&& 255
  have ht1E : t1Bv.toNat = t1t2.toNat % 2 ^ 32 := bv_and_u32_toNat t1t2
  have ht2E : t2Bv.toNat = t1t2.toNat / 2 ^ 32 := by
    dsimp only [t2Bv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnvE : nVarsBv.toNat = nvAndW.toNat % 256 := bv_and_ff_toNat nvAndW
  have hwE : widthBv.toNat = (nvAndW.toNat / 256) % 256 := by
    change ((nvAndW >>> (8 : Nat)) &&& 0xFF#64).toNat = _
    rw [bv_and_ff_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine wp_bv_width_mask_at hMask fun maskBv hmaskOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hmaskNe0 => ?_
  have hmaskEq : maskBv = widthMask ((nvAndW.toNat / 256) % 256) := by
    rw [← hwE]; exact (hmaskOk hmaskNe0).2
  refine wp_load_cell64_off hc32 ?_; refine wp_load_cell64_off hc104 ?_
  refine wp_let_add_var ?_; dsimp only
  refine wp_load_cell64_off hc112 ?_; refine wp_let_sub_imm_bv ?_; dsimp only
  refine wp_let_lshr_imm (n := 6) rfl (by decide) ?_; dsimp only
  let scr := st.workPtr + st.subWorkOff
  let capBv := (st.subWorkLen - 1024) >>> (6 : Nat)
  have hcapE : capBv.toNat = (st.subWorkLen.toNat - 1024) / 64 := by
    dsimp only [capBv]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv64_sub_toNat_eq (by change 1024 ≤ st.subWorkLen.toNat; omega)]; rfl
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hcapNe0 => ?_
  refine wp_let_cmp_uge_imm_ret0 hret0M fun hcapLt30 => ?_
  have hcapPos : 0 < capBv.toNat := bv64_ne0_toNat_pos hcapNe0
  have hcap30 : capBv.toNat < 2 ^ 30 := by change capBv.toNat < 0x40000000 at hcapLt30; omega
  obtain ⟨t0, t1, t2, t3, soa1, soa2, Rem, hs1L, hs2L, hmCarv, hUnPair, hUnAll⟩ :=
    bv_subwork_carve_soa (scr := scr) (swLen := st.subWorkLen.toNat) (cap := capBv.toNat)
      hswGe hsw32 hcapE (m := mem) (by framecalc using hm)
  refine wp_let_add_imm_bv ?_; dsimp only
  have htmpM : (array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
      (region scr 768 ⋆ region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        bytes polyPtr polyBytes ⋆ R)) mem := by framecalc using hmCarv
  refine wp_bv_store_tmp3_zero htmpM fun m0 hm0 => ?_
  obtain ⟨⟨_, hc0_0⟩, _, _, _, _, _⟩ := sundanceStateAt_fields (m := m0) (by framecalc using hm0)
  refine wp_load_cell64_0 hc0_0 ?_; refine wp_bv_pack_or_shl32 ?_; dsimp only
  have hpk := bv_pack32_parts (lo := nVarsBv) (hi := capBv) (by omega) (by omega)
  have hmAcc1 : (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
      array (t := i64) (scr + 768#64) [t0, t1, t2, 0#64] ⋆ region (scr + 800#64) 224 ⋆
      array (t := i64) (scr + 1024#64) soa1 ⋆
      (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ bytes polyPtr polyBytes ⋆ R)) m0 := by framecalc using hm0
  refine wp_bv_accum_expr_at hAcc hmAcc1 hprob hwf htyp hw
    (by rw [hpk.1, hnvE]; exact hvmap) (by rw [ht1E]; exact ht1)
    (by rw [hpk.2]; exact hcapPos) (by rw [hpk.2]; exact hcap30) (by rw [hpk.2]; exact hs1L)
    (Nat.zero_le _) fun r1 t0' t1' t2' al1 soa1' m1 hs1' hm1 hacc1Ok => ?_
  have hret0_1 : Q (0#64, ()) m1 :=
    hret0 m1 (by have h := hUnPair t0' t1' t2' al1 soa1' soa2 m1
                   (by rw [hpk.2] at hs1'; exact hs1') hs2L (by framecalc using hm1)
                 framecalc using h)
  refine wp_let_cmp_eq_var_ret0 hret0_1 fun hr1Ne => ?_
  have hr1Ne' : r1 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hr1Ne (h.trans BitVec.ofNat_eq_ofNat)
  obtain ⟨hr1Al, _, hr1Le, hev1⟩ := hacc1Ok hr1Ne'
  obtain ⟨⟨_, hc0_1⟩, _, _, _, _, _⟩ := sundanceStateAt_fields (m := m1) (by framecalc using hm1)
  refine wp_load_cell64_0 hc0_1 ?_; refine wp_bv_pack_or_shl32 ?_; dsimp only
  refine wp_bv_accum_expr_at hAcc hm1 hprob hwf htyp hw
    (by rw [hpk.1, hnvE]; exact hvmap) (by rw [ht2E]; exact ht2)
    (by rw [hpk.2]; exact hcapPos) (by rw [hpk.2]; exact hcap30) hs1'
    (by rw [← hr1Al]; exact hr1Le) fun r2 t0'' t1'' t2'' al2 soa1'' m2 hs1'' hm2 hacc2Ok => ?_
  have hret0_2 : Q (0#64, ()) m2 :=
    hret0 m2 (by have h := hUnPair t0'' t1'' t2'' al2 soa1'' soa2 m2
                   (by rw [hpk.2] at hs1''; exact hs1'') hs2L (by framecalc using hm2)
                 framecalc using h)
  refine wp_let_cmp_eq_var_ret0 hret0_2 fun hr2Ne => ?_
  have hr2Ne' : r2 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hr2Ne (h.trans BitVec.ofNat_eq_ofNat)
  obtain ⟨_, _, hr2Le, hev2⟩ := hacc2Ok hr2Ne'
  rw [hpk.2] at hs1'' hr2Le
  refine wp_let_add_imm_bv ?_; dsimp only
  have hmNeg : (bytes polyPtr polyBytes ⋆ array (t := i64) (scr + 1024#64) soa1'' ⋆
      (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ region scr 768 ⋆
        array (t := i64) (scr + 768#64) [t0'', t1'', t2'', al2] ⋆ region (scr + 800#64) 224 ⋆
        array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * capBv.toNat)) soa2 ⋆ Rem ⋆
        SundanceStateAt st.workPtr st ⋆ R)) m2 := by framecalc using hm2
  refine wp_bv_neg_poly_acc_at hNeg hmNeg hbo hparse hpb60 hcapPos hcap30 hs1'' hr2Le
    fun r3 soa1''' m3 hs1''' hm3 hnegOk => ?_
  have hret0_3 : Q (0#64, ()) m3 :=
    hret0 m3 (by have h := hUnPair t0'' t1'' t2'' al2 soa1''' soa2 m3 hs1''' hs2L
                   (by framecalc using hm3)
                 framecalc using h)
  refine wp_let_cmp_eq_var_ret0 hret0_3 fun hr3Ne => ?_
  have hr3Ne' : r3 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => hr3Ne (h.trans BitVec.ofNat_eq_ofNat)
  obtain ⟨_, hr3Le, hev3⟩ := hnegOk hr3Ne'
  refine wp_let_add_imm_bv ?_; dsimp only
  have hmSort : (array (t := i64) (scr + 1024#64) (soa1''' ++ soa2) ⋆
      (bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0'', t1'', t2'', al2] ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ SundanceStateAt st.workPtr st ⋆ R)) m3 :=
    bv_soa_merge_pair hs1''' (by framecalc using hm3)
  refine wp_bv_sort_at hSort hmSort (by simp [hs1''', hs2L]; omega) hr3Le hcap30
    fun soaS m4 hsoaSL hperm hm4 => ?_
  have hsoaSL' : soaS.length = 6 * capBv.toNat := by simp [hs1''', hs2L] at hsoaSL; omega
  refine wp_bv_check_zero_at hZero hm4 (by change 3 * capBv.toNat ≤ soaS.length; omega)
    hr3Le hcap30 hw hmaskEq
    fun rc h01 hzeroOk => ?_; dsimp only; simp only [wp]
  have hmFinal : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region scr st.subWorkLen.toNat ⋆ R) m4 := by
    have h := hUnAll t0'' t1'' t2'' al2 soaS m4 hsoaSL' (by framecalc using hm4)
    framecalc using h
  refine hQ rc m4 h01 hmFinal fun hrc1 M ρ => ?_
  have h0 := hzeroOk hrc1 (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256)
    (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)))
  rw [evalPoly_perm _ hperm,
    bv_termsSlice_append_left soa1''' soa2 capBv.toNat r3.toNat hs1''' hr3Le,
    hev3 _ (validWidth_le64 hw)] at h0
  have h1 := hev1 M ρ; have h2 := hev2 M ρ
  rw [hpk.1, hpk.2, hnvE, ht1E] at h1
  rw [hpk.1, hpk.2, hnvE, ht2E, ← hr1Al] at h2
  change evalPoly _ (termsSlice soa1' capBv.toNat 0 r1.toNat) =
    evalPoly _ (termsSlice soa1 capBv.toNat 0 0) +
      (1#64).truncate ((nvAndW.toNat / 256) % 256) *
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) (t1t2.toNat % 2 ^ 32) at h1
  rw [show termsSlice soa1 capBv.toNat 0 0 = [] from rfl, evalPoly_nil, BitVec.zero_add,
    truncate_one (validWidth_pos hw), BitVec.one_mul] at h1
  have hneg1 : (0xFFFFFFFFFFFFFFFF : BitVec 64) = 0xFFFFFFFFFFFFFFFF#64 :=
    BitVec.ofNat_eq_ofNat.symm
  change evalPoly _ (termsSlice soa1'' capBv.toNat 0 r2.toNat) =
    evalPoly _ (termsSlice soa1' capBv.toNat 0 r1.toNat) +
      (0xFFFFFFFFFFFFFFFF : BitVec 64).truncate ((nvAndW.toNat / 256) % 256) *
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) (t1t2.toNat / 2 ^ 32) at h2
  rw [h1, hneg1, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul,
    ← BitVec.sub_eq_add_neg] at h2
  rw [h2] at h0
  exact bv_eq_of_sub_zero h0

/-! ## 4. `sc_bv_lit_matches_hyp_wp` & `sc_bv_justify_hyp_wp` -/

private theorem wp_bv_check_diff_eq_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hDiff : Γ.Has "sc_bv_check_diff_eq" scBvCheckDiffEqSpec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes vmapBytes polyBytes : List UInt8} {polyWs : List (BitVec 64)}
    {poly : List BvTerm} {t1t2 vmapPtr nvAndW polyPtr : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (ht1 : NodeHasBvWidth prob (t1t2.toNat % 2 ^ 32) ((nvAndW.toNat / 256) % 256))
    (ht2 : NodeHasBvWidth prob (t1t2.toNat / 2 ^ 32) ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) polyWs = polyBytes)
    (hparse : parsePolyAt polyWs 0 = some (poly, polyWs.length))
    (h60 : polyBytes.length < 2 ^ 60) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) (t1t2.toNat % 2 ^ 32) -
            evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) (t1t2.toNat / 2 ^ 32) =
            evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256) vmap) poly) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_check_diff_eq"
      (Arg.var st.workPtr, Arg.var t1t2, Arg.var vmapPtr, Arg.var nvAndW, Arg.var polyPtr, ()) k)
      m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hDiff (st.workPtr, t1t2, vmapPtr, nvAndW, polyPtr, ()) m _ X
      ⟨st, prob, probBytes, vmapBytes, polyBytes, polyWs, poly, R,
       rfl, hprob, hwf, htyp, hw, hvmap, ht1, ht2, hbo, hparse, h60, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_unwrap_not_at_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr nodeOff tid : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m) (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (hno : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (htid : tid.toNat < prob.nodes.size)
    (hk : ∀ r : BitVec 64,
      (r ≠ 0xFFFFFFFF#64 →
        ∃ nd : NodeRec, prob.nodes[tid.toNat]? = some nd ∧
          nd.op = NodeOp.not.toUInt16 ∧ nd.ar = .inline1 ∧
          r.toNat = nd.a0.toNat ∧ nd.a0.toNat < prob.nodes.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_unwrap_not"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var tid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hUnwrap (probPtr, nodeOff, tid, ()) m _ X ⟨prob, probBytes, R, hm, hprob, hwf, hno, htid, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_let_cmp_ne_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

theorem bv_sortKind_eq_bv {k : SortKind} (h : k.toUInt32.toNat = 3) : k = .bv := by
  cases k <;> simp [SortKind.toUInt32] at h; rfl

theorem sc_bv_lit_matches_hyp_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hDiff : Γ.Has "sc_bv_check_diff_eq" scBvCheckDiffEqSpec) :
    ∀ xs m Q X, scBvLitMatchesHypSpec xs m Q X →
      Func.wp Γ sc_bv_lit_matches_hyp_body xs m Q X := by
  rintro ⟨statePtr, tidBv, isNegBv, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, vmapBytes, polyBytes, polyWs, poly, R,
     hstPtr, hprob, hwf, htyp, hw, hvmap, htidLt, hisNegLe, hbo, hparse, hpb60, hsw32, hm, hQ⟩
  subst hstPtr; unfold Func.wp sc_bv_lit_matches_hyp_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound; have hnNodes32 := hpv.nNodes_lt
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M := hret0 mem hm
  obtain ⟨⟨_, hc0⟩, _, _, _, _, _⟩ := sundanceStateAt_fields (m := mem) (by framecalc using hm)
  have hpbMem : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  dsimp only
  refine wp_load_cell64_0 hc0 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_; refine wp_let_and_imm ?_; dsimp only
  let sortOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (0#64).toNat)
  let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
  let widthBv := (nvAndW >>> (8 : Nat)) &&& 0xFF#64
  have hsoEq : sortOff.toNat = prob.hdr.layout.sortOff :=
    probSecOff_bv64_toNat hph 0#64 (by change prob.hdr.layout.sortOff < _; omega)
  have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
    probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  have hwE : widthBv.toNat = (nvAndW.toNat / 256) % 256 := by
    change ((nvAndW >>> (8 : Nat)) &&& 0xFF#64).toNat = _
    rw [bv_and_ff_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine wp_join_grp2_bv
    (P := fun eqTid wantOp m' => m' = mem ∧ eqTid.toNat < prob.nodes.size ∧
      ((wantOp = 13#64 ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (if isNegBv = 0#64 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)) →
          evalBoolNode (probToDag prob) M ρ (UInt32.ofNat eqTid.toNat)) ∨
       (wantOp = 14#64 ∧ isNegBv = 1#64 ∧ eqTid = tidBv)))
    ?_ ?_
  · rintro eqTid wantOp m' ⟨rfl, heqLt, hwant⟩
    obtain ⟨nd, hndAt, ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get eqTid.toNat heqLt
    have hrec : (nodeOff + eqTid * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * eqTid.toNat := by
      rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
    have hr4 : (nodeOff + eqTid * 16#64 + 4#64).toNat =
        prob.hdr.layout.nodeOff + 16 * eqTid.toNat + 4 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
    have hr8 : (nodeOff + eqTid * 16#64 + 8#64).toNat =
        prob.hdr.layout.nodeOff + 16 * eqTid.toNat + 8 := by
      rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + eqTid * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
    let w2Bv := rd32Bv64 probBytes (nodeOff + eqTid * 16#64 + 8#64).toNat
    have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
      rd32Bv64_u16_of_off (nodeOff + eqTid * 16#64 + 8#64) hr8 hopW
    have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
      rd32Bv64_hi16_u16_of_off (nodeOff + eqTid * 16#64 + 8#64) hr8 harW
    refine wp_let_and_imm ?_; refine wp_let_cmp_ne_ret0 hret0M fun hopEqBv => ?_
    refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
    refine wp_let_cmp_ne_imm_ret0 hret0M fun harEqBv => ?_
    have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
      have h := congrArg BitVec.toNat harEqBv; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
    refine wp_rd32_at hRd32 hpbMem hplen60
      (by change (nodeOff + eqTid * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + eqTid * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
    let t1Bv := rd32Bv64 probBytes (nodeOff + eqTid * 16#64).toNat
    let t2Bv := rd32Bv64 probBytes (nodeOff + eqTid * 16#64 + 4#64).toNat
    have ht1E : t1Bv.toNat = nd.a0.toNat := rd32Bv64_u32_of_off (nodeOff + eqTid * 16#64) hrec ha0W
    have ht2E : t2Bv.toNat = nd.a1.toNat :=
      rd32Bv64_u32_of_off (nodeOff + eqTid * 16#64 + 4#64) hr4 ha1W
    have hchLt := (hwf.1.2 eqTid.toNat heqLt nd hndAt).2.2
    have ht1Lt : t1Bv.toNat < prob.nodes.size := by
      have h := hchLt nd.a0.toNat (by simp [dagNodeChildIds, harEq]); omega
    have ht2Lt : t2Bv.toNat < prob.nodes.size := by
      have h := hchLt nd.a1.toNat (by simp [dagNodeChildIds, harEq]); omega
    obtain ⟨c0, hc0At, hc0Sid⟩ := hpv.node_sortId t1Bv.toNat ht1Lt
    have hto12 : (nodeOff + t1Bv * 16#64 + 12#64).toNat =
        prob.hdr.layout.nodeOff + 16 * t1Bv.toNat + 12 := by
      rw [bv64_add_mul16_add_toNat_fast (by rw [hnoEq]; change _ + _ + 12 < _; omega), hnoEq]; rfl
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (nodeOff + t1Bv * 16#64 + 12#64).toNat + 4 ≤ _; rw [hto12]; omega) ?_; dsimp only
    let sidBv := rd32Bv64 probBytes (nodeOff + t1Bv * 16#64 + 12#64).toNat
    have hsidE : sidBv.toNat = c0.sortId.toNat := by
      dsimp only [sidBv]; rw [rd32Bv64_toNat, hto12, ← hc0Sid]
    have hsidLt : sidBv.toNat < prob.sorts.size := by
      rw [hsidE]; exact (hwf.1.2 t1Bv.toNat (by change _ < prob.nodes.size; omega) c0 hc0At).2.1
    obtain ⟨sr, hsrAt, hsrK, hsrA⟩ := hpv.sort_get sidBv.toNat hsidLt
    have hso4 : (sortOff + sidBv * 16#64 + 4#64).toNat =
        prob.hdr.layout.sortOff + 16 * sidBv.toNat + 4 := by
      rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 4 < _; omega), hsoEq]; rfl
    have hso8 : (sortOff + sidBv * 16#64 + 8#64).toNat =
        prob.hdr.layout.sortOff + 16 * sidBv.toNat + 8 := by
      rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 8 < _; omega), hsoEq]; rfl
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (sortOff + sidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hso4]; omega) ?_; dsimp only
    refine wp_let_cmp_ne_imm_ret0 hret0M fun hsk3 => ?_
    have hsrBv : sr.kind = .bv := bv_sortKind_eq_bv (by
      have h := congrArg BitVec.toNat hsk3
      change (rd32Bv64 probBytes (sortOff + sidBv * 16#64 + 4#64).toNat).toNat = 3 at h
      rw [rd32Bv64_toNat, hso4, ← hsrK] at h; exact h)
    refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
      (by change (sortOff + sidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hso8]; omega) ?_; dsimp only
    refine wp_let_cmp_ne_ret0 hret0M fun hswEq => ?_
    have hsrW : sr.a.toNat = (nvAndW.toNat / 256) % 256 := by
      have h := congrArg BitVec.toNat hswEq
      change (rd32Bv64 probBytes (sortOff + sidBv * 16#64 + 8#64).toNat).toNat = widthBv.toNat at h
      rw [rd32Bv64_toNat, hso8, ← hsrA, hwE] at h; exact h
    have hndEq : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        (if isNegBv = 0#64 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)
         else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat)) →
        evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) t1Bv.toNat =
          evalBvNode prob M ρ ((nvAndW.toNat / 256) % 256) t2Bv.toNat := by
      intro M ρ hcond
      have heqU32 : (UInt32.ofNat eqTid.toNat).toNat = eqTid.toNat := by
        change eqTid.toNat % 2 ^ 32 = eqTid.toNat
        exact Nat.mod_eq_of_lt (by omega)
      have hbe := evalBoolNode_bv_eq_distinct hwf htyp M ρ (validWidth_pos hw)
        (tid := UInt32.ofNat eqTid.toNat) (by rw [heqU32]; exact hndAt)
        harEq (by rw [← ht1E]; exact hc0At) (by rw [← hsidE]; exact hsrAt) hsrBv hsrW
      rcases hwant with ⟨rfl, hEval⟩ | ⟨rfl, his1, heqTid⟩
      · have hop13 : nd.op = NodeOp.eq.toUInt16 := u16_eq_of_toNat (by
          have h := congrArg BitVec.toNat hopEqBv
          change (w2Bv &&& 65535#64).toNat = 13 at h; show nd.op.toNat = 13; omega)
        rw [ht1E, ht2E]; exact (hbe.1 hop13).2.mp (hEval M ρ hcond)
      · have hop14 : nd.op = NodeOp.distinct.toUInt16 := u16_eq_of_toNat (by
          have h := congrArg BitVec.toNat hopEqBv
          change (w2Bv &&& 65535#64).toNat = 14 at h; show nd.op.toNat = 14; omega)
        have hndis : ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat eqTid.toNat) := by
          rw [heqTid]; simpa [his1, show (1#64 = 0#64) ↔ False by decide] using hcond
        rw [ht1E, ht2E]
        exact Classical.byContradiction fun hne => hndis ((hbe.2 hop14).2.mpr hne)
    have ht1BvOk : NodeHasBvWidth prob t1Bv.toNat ((nvAndW.toNat / 256) % 256) :=
      ⟨ht1Lt, c0, hc0At, sr, by rw [← hsidE]; exact hsrAt, hsrBv, hsrW⟩
    have ht2BvOk : NodeHasBvWidth prob t2Bv.toNat ((nvAndW.toNat / 256) % 256) := by
      have h13or14 : nd.op = NodeOp.eq.toUInt16 ∨ nd.op = NodeOp.distinct.toUInt16 := by
        rcases hwant with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
        · left; exact u16_eq_of_toNat (by
            have h := congrArg BitVec.toNat hopEqBv
            change (w2Bv &&& 65535#64).toNat = 13 at h; show nd.op.toNat = 13; omega)
        · right; exact u16_eq_of_toNat (by
            have h := congrArg BitVec.toNat hopEqBv
            change (w2Bv &&& 65535#64).toNat = 14 at h; show nd.op.toNat = 14; omega)
      obtain ⟨_, hn', _, _, hbody⟩ := htyp.2 eqTid.toNat heqLt
      rw [hndAt, Option.some.injEq] at hn'; subst hn'; rw [harEq] at hbody
      obtain ⟨c0', c1, hc0', hc1, _, _, _, _, hcases⟩ := hbody
      rw [← ht1E, hc0At, Option.some.injEq] at hc0'; subst hc0'
      have hs1 : c1.sortId = c0.sortId := by
        rcases hcases with ⟨ho, _, _, _⟩ | ⟨_, hsame, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
          ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩
        · rcases h13or14 with h | h <;>
            (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
        · exact hsame.symm
        · rcases h13or14 with h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
        · rcases h13or14 with h | h <;>
            (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
        · rcases h13or14 with h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
        · rcases h13or14 with h | h <;>
            (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
        · rcases h13or14 with h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
      exact ⟨ht2Lt, c1, by rw [ht2E]; exact hc1, sr, by rw [hs1, ← hsidE]; exact hsrAt, hsrBv, hsrW⟩
    have ht1u32 : t1Bv.toNat < 2 ^ 32 := by rw [ht1E]; exact UInt32.toNat_lt_size _
    have ht2u32 : t2Bv.toNat < 2 ^ 32 := by rw [ht2E]; exact UInt32.toNat_lt_size _
    have hpk1 := bv_pack32_parts ht1u32 ht2u32
    have hpk2 := bv_pack32_parts ht2u32 ht1u32
    refine wp_bv_pack_or_shl32 ?_; dsimp only
    refine wp_bv_check_diff_eq_at hDiff hprob hwf htyp hw hvmap
      (by change NodeHasBvWidth prob ((t1Bv ||| (t2Bv <<< (32 : Nat))).toNat % 2 ^ 32) _;
          rw [hpk1.1]; exact ht1BvOk)
      (by change NodeHasBvWidth prob ((t1Bv ||| (t2Bv <<< (32 : Nat))).toNat / 2 ^ 32) _;
          rw [hpk1.2]; exact ht2BvOk) hbo hparse hpb60 hsw32 hm
      fun r1 m1 hr101 hm1 hr1Ok => ?_
    refine wp_let_cmp_eq_imm_split (fun hr1_1 => ?_) (fun _ => ?_)
    · simp only [wp]; refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ M ρ hcond => ?_
      have hd := hr1Ok hr1_1 M ρ
      change evalBvNode _ _ _ _ ((t1Bv ||| (t2Bv <<< (32 : Nat))).toNat % 2 ^ 32) -
        evalBvNode _ _ _ _ ((t1Bv ||| (t2Bv <<< (32 : Nat))).toNat / 2 ^ 32) = _ at hd
      rw [hpk1.1, hpk1.2, hndEq M ρ hcond, BitVec.sub_self] at hd; exact hd.symm
    · refine wp_bv_pack_or_shl32 ?_; dsimp only
      refine wp_bv_check_diff_eq_at hDiff hprob hwf htyp hw hvmap
        (by change NodeHasBvWidth prob ((t2Bv ||| (t1Bv <<< (32 : Nat))).toNat % 2 ^ 32) _;
            rw [hpk2.1]; exact ht2BvOk)
        (by change NodeHasBvWidth prob ((t2Bv ||| (t1Bv <<< (32 : Nat))).toNat / 2 ^ 32) _;
            rw [hpk2.2]; exact ht1BvOk) hbo hparse hpb60 hsw32 hm1
        fun r2 m2 hr201 hm2 hr2Ok => ?_; dsimp only; simp only [wp]
      refine hQ r2 m2 hr201 hm2 fun hr2_1 M ρ hcond => ?_
      have hd := hr2Ok hr2_1 M ρ
      change evalBvNode _ _ _ _ ((t2Bv ||| (t1Bv <<< (32 : Nat))).toNat % 2 ^ 32) -
        evalBvNode _ _ _ _ ((t2Bv ||| (t1Bv <<< (32 : Nat))).toNat / 2 ^ 32) = _ at hd
      rw [hpk2.1, hpk2.2, hndEq M ρ hcond, BitVec.sub_self] at hd; exact hd.symm
  · rintro J hJ
    refine wp_let_cmp_eq_imm_split (fun his1 => ?_) (fun hisNe1 => ?_)
    · refine wp_unwrap_not_at_bv hUnwrap hpbMem hprob hwf hnoEq htidLt fun inner hinner => ?_
      refine wp_join_grp2_fwd_bv fun J2 hJ2 => ?_
      refine wp_let_cmp_ne_imm_split (fun hne => ?_) (fun _ => ?_)
      · simp only [wp]
        obtain ⟨nd, hndAt, hop, har, hinEq, ha0Lt⟩ := hinner (fun h => hne (by exact h))
        refine hJ2 inner 13#64 mem (hJ inner 13#64 mem
          ⟨rfl, by rw [hinEq]; exact ha0Lt, Or.inl ⟨rfl, fun M ρ hcond => ?_⟩⟩)
        have hnot : ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tidBv.toNat) := by
          simpa [his1, show (1#64 = 0#64) ↔ False by decide] using hcond
        have htidU32 : (UInt32.ofNat tidBv.toNat).toNat = tidBv.toNat := by
          change tidBv.toNat % 2 ^ 32 = tidBv.toNat
          exact Nat.mod_eq_of_lt (by omega)
        have hni := evalBoolNode_not_iff hwf htyp M ρ (tid := UInt32.ofNat tidBv.toNat)
          (by rw [htidU32]; exact hndAt) hop har
        rw [hni] at hnot
        have hEqId : UInt32.ofNat inner.toNat = nd.a0 := by
          rw [hinEq]; exact UInt32.ofNat_toNat
        rw [hEqId]; exact Classical.not_not.mp hnot
      · simp only [wp]
        exact hJ2 tidBv 14#64 mem (hJ tidBv 14#64 mem ⟨rfl, htidLt, Or.inr ⟨rfl, his1, rfl⟩⟩)
    · simp only [wp]
      have his0 : isNegBv = 0#64 := BitVec.eq_of_toNat_eq (by
        have hne1 : isNegBv.toNat ≠ 1 := fun h => hisNe1 (BitVec.eq_of_toNat_eq h)
        change isNegBv.toNat = 0; omega)
      exact hJ tidBv 13#64 mem ⟨rfl, htidLt, Or.inl ⟨rfl, fun M ρ hcond => by
        simpa [his0] using hcond⟩⟩

private theorem wp_bv_lit_matches_hyp_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLit : Γ.Has "sc_bv_lit_matches_hyp" scBvLitMatchesHypSpec)
    {st : SundanceStateView} {prob : SundanceProb}
    {probBytes vmapBytes polyBytes : List UInt8} {polyWs : List (BitVec 64)}
    {poly : List BvTerm} {tid isNeg vmapPtr nvAndW polyPtr : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (htid : tid.toNat < prob.nodes.size) (hisNeg : isNeg.toNat ≤ 1)
    (hbo : bytesOf (t := i64) polyWs = polyBytes)
    (hparse : parsePolyAt polyWs 0 = some (poly, polyWs.length))
    (h60 : polyBytes.length < 2 ^ 60) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          (if isNeg = 0#64 then evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)
           else ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid.toNat)) →
          evalPoly (mkBvPolyEnv prob M ρ ((nvAndW.toNat / 256) % 256) vmap) poly = 0#_) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_lit_matches_hyp"
      (Arg.var st.workPtr, Arg.var tid, Arg.imm isNeg, Arg.var vmapPtr, Arg.var nvAndW,
       Arg.var polyPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hLit (st.workPtr, tid, isNeg, vmapPtr, nvAndW, polyPtr, ()) m _ X
      ⟨st, prob, probBytes, vmapBytes, polyBytes, polyWs, poly, R,
       rfl, hprob, hwf, htyp, hw, hvmap, htid, hisNeg, hbo, hparse, h60, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_bv_load_fact_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {factPtr pidBv : BitVec 64} {factTerms : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hpid : pidBv.toNat < factTerms.length) (hft32 : factTerms.length < 2 ^ 30)
    (hm : (array (t := i32) factPtr factTerms ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 (factTerms.getD pidBv.toNat 0xFFFFFFFF#32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var pidBv, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var factPtr, Arg.var o.fst, ())) fun p =>
      .load i32 (Arg.var p.fst) fun raw =>
      .let_ (Op.mk (.zext 32 64) (Arg.var raw, ())) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have heq : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hcongr : ∀ a b (ha : a < factTerms.length) (hb : b < factTerms.length),
          a = b → factTerms[a]'ha = factTerms[b]'hb := by rintro a _ _ _ rfl; rfl
      have hget : factTerms[(pidBv * 4#64).toNat / 4]'(by omega) =
          factTerms.getD pidBv.toNat 0xFFFFFFFF#32 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hcongr _ _ _ _ heq
      simpa only [hget] using hk

private theorem wp_bv_prem_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soff pBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (soff + (4#64 + pBv) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var pBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bv_pool_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {poolOff poBv kBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (poolOff + (poBv + kBv) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var poBv, Arg.var kBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_join_grp0_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P : Mem 64 → Prop} {body : Tup Val [] → Expr Val Cont [i64]}
    {e : Tup Cont [[]] → Expr Val Cont [i64]}
    (hbody : ∀ m', P m' → wp Γ Q X (body ()) m')
    (he : ∀ Js : Tup Cont [[]], (∀ m', P m' → Js.fst () m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) e) m := by
  simp only [wp]; rintro ⟨J, ⟨⟩⟩ hCl
  exact he (J, ()) fun m' hp => hCl.1 () m' (hbody m' hp)

theorem sc_bv_justify_hyp_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hLit : Γ.Has "sc_bv_lit_matches_hyp" scBvLitMatchesHypSpec) :
    ∀ xs m Q X, scBvJustifyHypSpec xs m Q X → Func.wp Γ sc_bv_justify_hyp_body xs m Q X := by
  rintro ⟨statePtr, soff, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, vmapBytes, polyBytes, factTerms, polyWs,
     stepIdx, step, poly, R, hstPtr, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt,
     hconclLt, hftLen, hsoffEq, hw, hvmap, hbo, hparse, hpb60, hsw32, hm, hQ⟩
  subst hstPtr; unfold Func.wp sc_bv_justify_hyp_body
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnoB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnNodes32 := hpv.nNodes_lt
  have hclen60 := hcv.len_lt; have hstepB := hcv.step_bound; have hauxB := hcv.aux_bound
  have hstLeAux := hcv.step_le_aux; have hsteps30 := hcv.steps_size_lt
  have hstepLt : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hstepAt; cases hstepAt
  obtain ⟨step', hstep', hwEnd, _, _, hconclW, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  rw [hstepAt, Option.some.injEq] at hstep'; subst hstep'
  let certPref := certBytes.take cert.hdr.layout.auxOff
  have hcpLen : certPref.length = cert.hdr.layout.auxOff := by
    simp only [certPref, List.length_take]; omega
  have hcp60 : certPref.length < 2 ^ 60 := by omega
  have hrdPref : ∀ off, off + 4 ≤ cert.hdr.layout.auxOff →
      rd32Bs certPref off = rd32Bs certBytes off := fun off hoff => by
    unfold rd32Bs certPref
    have h1 : ∀ r < 4, (certBytes.take cert.hdr.layout.auxOff).getD (off + r) 0 =
        certBytes.getD (off + r) 0 := fun r hr => by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega : off + r < cert.hdr.layout.auxOff)]
    have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
    rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
  have hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨⟨_, hc0⟩, ⟨_, hc16⟩, ⟨_, hc32⟩, _, _, _⟩ :=
    sundanceStateAt_fields (m := mem) (by framecalc using hm)
  have hc80 : ∃ Rf, (cell64 (st.workPtr + 80#64) st.factOff ⋆ Rf) mem := by
    have h1 : (SundanceStateAt st.workPtr st ⋆ (bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
    unfold SundanceStateAt SundanceStateView.toWords64 at h1
    rw [array_cons, array_cons, array_cons, array_cons, array_cons, array_cons, array_cons,
      array_cons, array_cons, array_cons, array_cons] at h1
    exact ⟨_, by rw [show st.workPtr + 80#64 = st.workPtr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 +
      8#64 + 8#64 + 8#64 + 8#64 + 8#64 by bv_omega]; framecalc using h1⟩
  obtain ⟨_, hc80M⟩ := hc80
  have hpbMem : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  have hcpMem : (bytes st.certPtr certPref ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  dsimp only
  refine wp_load_cell64_0 hc0 ?_; refine wp_load_cell64_off hc16 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  have hs4 : (soff + 4#64).toNat = soff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have hs8 : (soff + 8#64).toNat = soff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  refine wp_let_add_imm_rd32 hRd32 hcpMem hcp60
    (by change (soff + 4#64).toNat + 4 ≤ _; rw [hs4, hcpLen]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcpMem hcp60
    (by change (soff + 8#64).toNat + 4 ≤ _; rw [hs8, hcpLen]; omega) ?_; dsimp only
  refine wp_load_cell64_off hc32 ?_; refine wp_load_cell64_off hc80M ?_
  refine wp_let_add_var ?_; dsimp only
  let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
  let poolOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (3#64).toNat)
  let conclBv := rd32Bv64 certPref (soff + 4#64).toNat
  let npBv := rd32Bv64 certPref (soff + 8#64).toNat
  have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
    probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  have hpoEq : poolOff.toNat = prob.hdr.layout.poolOff :=
    probSecOff_bv64_toNat hph 3#64 (by change prob.hdr.layout.poolOff < _; omega)
  have hconclE : conclBv.toNat = step.hdr.concl.toNat := by
    dsimp only [conclBv]; rw [rd32Bv64_toNat, hrdPref _ (by rw [hs4]; omega), hs4, hsoffEq,
      show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 =
        cert.hdr.layout.stepOff + (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 1) * 4
        by omega, ← hconclW]
  have hnpE : npBv.toNat = step.hdr.nPrem.toNat := by
    dsimp only [npBv]; rw [rd32Bv64_toNat, hrdPref _ (by rw [hs8]; omega), hs8, hsoffEq,
      show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 8 =
        cert.hdr.layout.stepOff + (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 2) * 4
        by omega, ← hnpW]
  -- Loop 1: check proven premises `while (p < np)`
  refine wp_loop_inv (ts := [i64])
    (fun (pBv, ()) ml => pBv.toNat ≤ npBv.toNat ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) ml)
    (fun (pBv, ()) _ => npBv.toNat - pBv.toNat)
    (by rintro Jp hJp; simp only [wp]; exact hJp (0#64, ()) mem ⟨Nat.zero_le _, hm⟩) ?_
  rintro Jp ⟨pBv, ⟨⟩⟩ ml ⟨hpLe, hmL⟩ ihP
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hpLt => ?_) (fun hpGe => ?_)
  · dsimp only at hpLt; change pBv.toNat < npBv.toNat at hpLt
    have hpo : (soff + (4#64 + pBv) * 4#64).toNat = soff.toNat + 4 * (4 + pBv.toNat) := by
      have h4p : (4#64 + pBv).toNat = 4 + pBv.toNat := by
        rw [bv64_add_toNat_eq (by change 4 + pBv.toNat < _; omega)]; change 4 + _ = _; omega
      have hm4 : ((4#64 + pBv) * 4#64).toNat = 4 * (4 + pBv.toNat) := by
        rw [bv64_mul_toNat_eq (by rw [h4p]; change _ * 4 < _; omega), h4p]; change _ * 4 = _; omega
      rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4]
    have hcpL : (bytes st.certPtr certPref ⋆ (SundanceStateAt st.workPtr st ⋆
        bytes st.probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_prem_off ?_; dsimp only
    refine wp_rd32_at hRd32 hcpL hcp60
      (by change (soff + (4#64 + pBv) * 4#64).toNat + 4 ≤ _; rw [hpo, hcpLen]; omega) ?_; dsimp only
    let pidBv := rd32Bv64 certPref (soff + (4#64 + pBv) * 4#64).toNat
    have hpidAt : step.prems[pBv.toNat]? = some (UInt32.ofNat pidBv.toNat) := by
      have hpw := hpremW pBv.toNat (by omega)
      have hpidE : pidBv.toNat = (rd32Bs certBytes (cert.hdr.layout.stepOff +
          (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + pBv.toNat) * 4)).toNat := by
        dsimp only [pidBv]; rw [rd32Bv64_toNat, hrdPref _ (by rw [hpo]; omega), hpo, hsoffEq]
        congr 2; omega
      rw [hpw]; congr 1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change _ = pidBv.toNat % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by rw [hpidE]; exact UInt32.toNat_lt_size _), hpidE]; rfl
    have hpidLt : pidBv.toNat < stepIdx := by
      have hmem : UInt32.ofNat pidBv.toNat ∈ step.prems.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hpidAt)
      have hwfP := (hcdag.2.2.1 stepIdx hstepLt step hstepAt).2.2 (UInt32.ofNat pidBv.toNat) hmem
      have h32 : (UInt32.ofNat pidBv.toNat).toNat = pidBv.toNat := by
        change pidBv.toNat % 2 ^ 32 = pidBv.toNat
        exact Nat.mod_eq_of_lt (by
          dsimp only [pidBv]; rw [rd32Bv64_toNat]; exact UInt32.toNat_lt_size _)
      omega
    have hft32 : factTerms.length < 2 ^ 30 := by omega
    have hftL : (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_load_fact_u32 (by change pidBv.toNat < factTerms.length; omega) hft32 hftL ?_
    dsimp only
    let raw32 := factTerms.getD pidBv.toNat 0xFFFFFFFF#32
    let ftidBv := BitVec.zeroExtend 64 raw32
    have hftidNat : ftidBv.toNat = raw32.toNat := by
      dsimp only [ftidBv]
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (lt_trans raw32.isLt (by decide))]
    refine wp_join_grp0_bv
      (P := fun m' =>
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m')
      (fun m' hm' => by
        refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
        have hp1 : (pBv + 1#64).toNat = pBv.toNat + 1 := bv64_toNat_add_one (by omega)
        exact ihP (pBv + 1#64, ()) m' (by dsimp only; rw [hp1]; omega) ⟨by omega, hm'⟩) ?_
    rintro Jnext hJnext
    refine wp_let_cmp_ne_imm_split (fun hneNone => ?_) (fun _ => by
      simp only [wp]; exact hJnext ml hmL)
    obtain ⟨_, _, _, ⟨_, hc48L⟩, _, _⟩ := sundanceStateAt_fields (m := ml) (by framecalc using hmL)
    refine wp_load_cell64_off hc48L ?_
    refine wp_let_cmp_ult_split (fun hftLt => ?_) (fun _ => by simp only [wp]; exact hJnext ml hmL)
    have hftLtN : ftidBv.toNat < prob.nodes.size := by rw [← hnpn]; exact hftLt
    have hmLit : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes st.certPtr certPref ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) ml :=
      by framecalc using hmL
    refine wp_bv_lit_matches_hyp_at hLit hprob hwf htyp hw hvmap hftLtN (by decide) hbo hparse
      hpb60 hsw32 hmLit fun rcL m1 h01L hm1 hokL => ?_
    have hm1' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1 := by framecalc using hm1
    refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => by
      simp only [wp]; exact hJnext m1 hm1')
    simp only [wp]
    refine hQ 1#64 m1 (Or.inr rfl) hm1' fun _ M _ hFacts _ => ?_
    have hrawNe : raw32 ≠ 0xFFFFFFFF#32 := fun h => hneNone (by
      have h' : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := h
      rw [h']; decide)
    have hfactH := hFacts pidBv.toNat hpidLt hrawNe (by rw [← hftidNat]; exact hftLtN)
    have hEqId : UInt32.ofNat ftidBv.toNat = UInt32.ofBitVec raw32 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ftidBv.toNat % 2 ^ 32 = raw32.toNat
      rw [hftidNat, Nat.mod_eq_of_lt raw32.isLt]
    refine hokL hrc1 M (defaultVarEnv M) ?_
    simp only [show (0 = 0#64) ↔ True by decide, ↓reduceIte]
    change evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat ftidBv.toNat)
    rw [hEqId]; exact hfactH
  · -- Loop 2: `concl` `or`-chain `while (budget > 0)`
    refine wp_loop_inv (ts := [i64, i64])
      (fun (curBv, budBv, ()) mlC =>
        curBv.toNat < prob.nodes.size ∧
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
          bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mlC ∧
        ∀ (M : Model (probToSig prob)),
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat curBv.toNat))
      (fun (_, budBv, ()) _ => budBv.toNat)
      (by rintro Jc hJc; simp only [wp]
          refine hJc (conclBv, 1024#64, ()) ml
            ⟨by rw [hconclE]; exact hconclLt, hmL, fun M hnc => ?_⟩
          have hEqC : UInt32.ofNat conclBv.toNat = step.hdr.concl := by
            rw [hconclE]; exact UInt32.ofNat_toNat
          rwa [hEqC]) ?_
    rintro Jc ⟨curBv, budBv, ⟨⟩⟩ mlC ⟨hcurLt, hmC, hcurNeg⟩ ihC
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ugt_imm_split_bv (fun hbudPos => ?_) (fun _ => by
      simp only [wp]; exact hret0 mlC hmC)
    dsimp only at hbudPos; change 0 < budBv.toNat at hbudPos
    have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
      rw [bv64_sub_toNat_eq (by change 1 ≤ budBv.toNat; omega)]
      change budBv.toNat - 1 < budBv.toNat; omega
    refine wp_let_sub_imm_bv ?_; dsimp only
    have hmLitC : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R))
        mlC := by framecalc using hmC
    refine wp_bv_lit_matches_hyp_at hLit hprob hwf htyp hw hvmap hcurLt (by decide) hbo hparse
      hpb60 hsw32 hmLitC fun rc1 m1 h01_1 hm1 hok1 => ?_
    have hm1' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m1 := by framecalc using hm1
    refine wp_let_cmp_eq_imm_split (fun hrc1 => ?_) (fun _ => ?_)
    · exact hQ 1#64 m1 (Or.inr rfl) hm1' fun _ M _ _ hnc =>
        hok1 hrc1 M (defaultVarEnv M) (hcurNeg M hnc)
    · obtain ⟨nd, hndAt, ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get curBv.toNat hcurLt
      have hrec : (nodeOff + curBv * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * curBv.toNat := by
        rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
      have hr4 : (nodeOff + curBv * 16#64 + 4#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat + 4 := by
        rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
      have hr8 : (nodeOff + curBv * 16#64 + 8#64).toNat =
          prob.hdr.layout.nodeOff + 16 * curBv.toNat + 8 := by
        rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
      have hpb1 : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
          bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m1 := by
          framecalc using hm1'
      refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
      refine wp_let_add_imm_rd32 hRd32 hpb1 hplen60
        (by change (nodeOff + curBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
      let w2Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 8#64).toNat
      have hopE : (w2Bv &&& 65535#64).toNat = nd.op.toNat :=
        rd32Bv64_u16_of_off (nodeOff + curBv * 16#64 + 8#64) hr8 hopW
      have harE : (w2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
        rd32Bv64_hi16_u16_of_off (nodeOff + curBv * 16#64 + 8#64) hr8 harW
      refine wp_let_and_imm ?_; refine wp_let_cmp_ne_imm_ret0 (hret0 m1 hm1') fun hopOr => ?_
      have hopEq : nd.op = NodeOp.or.toUInt16 := u16_eq_of_toNat (by
        have h := congrArg BitVec.toNat hopOr
        change (w2Bv &&& 65535#64).toNat = 10 at h; show nd.op.toNat = 10; omega)
      refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_; dsimp only
      refine wp_let_cmp_eq_imm_split (fun har2 => ?_) (fun _ => ?_)
      · -- `SC_AR_INLINE2`
        have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
          have h := congrArg BitVec.toNat har2; change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
        refine wp_rd32_at hRd32 hpb1 hplen60
          (by change (nodeOff + curBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
        let l0Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64).toNat
        have hl0E : l0Bv.toNat = nd.a0.toNat :=
          rd32Bv64_u32_of_off (nodeOff + curBv * 16#64) hrec ha0W
        have hchLt := (hwf.1.2 curBv.toNat hcurLt nd hndAt).2.2
        have hl0Lt : l0Bv.toNat < prob.nodes.size := by
          have h := hchLt nd.a0.toNat (by simp [dagNodeChildIds, harEq]); omega
        have hnegOr : ∀ (M : Model (probToSig prob)),
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) nd.a0 ∧
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) nd.a1 := by
          intro M hnc
          have hncC := hcurNeg M hnc
          have hcurU32 : (UInt32.ofNat curBv.toNat).toNat = curBv.toNat := by
            change curBv.toNat % 2 ^ 32 = curBv.toNat; exact Nat.mod_eq_of_lt (by omega)
          rw [evalBoolNode_or_inline2_iff hwf htyp M (defaultVarEnv M)
            (tid := UInt32.ofNat curBv.toNat) (by rw [hcurU32]; exact hndAt) hopEq harEq]
            at hncC
          exact not_or.mp hncC
        refine wp_bv_lit_matches_hyp_at hLit hprob hwf htyp hw hvmap hl0Lt (by decide) hbo hparse
          hpb60 hsw32 hm1 fun rc2 m2 h01_2 hm2 hok2 => ?_
        have hm2' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m2 := by
          framecalc using hm2
        refine wp_let_cmp_eq_imm_split (fun hrc2 => ?_) (fun _ => ?_)
        · refine hQ 1#64 m2 (Or.inr rfl) hm2' fun _ M _ _ hnc => hok2 hrc2 M (defaultVarEnv M) ?_
          simp only [show (1 = 0#64) ↔ False by decide, ↓reduceIte]
          change ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat l0Bv.toNat)
          rw [hl0E, UInt32.ofNat_toNat]; exact (hnegOr M hnc).1
        · have hpb2 : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
              bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
              array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
              region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m2 := by
            framecalc using hm2'
          refine wp_let_add_imm_rd32 hRd32 hpb2 hplen60
            (by change (nodeOff + curBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_
          dsimp only; simp only [wp]
          let l1Bv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 4#64).toNat
          have hl1E : l1Bv.toNat = nd.a1.toNat :=
            rd32Bv64_u32_of_off (nodeOff + curBv * 16#64 + 4#64) hr4 ha1W
          have hl1Lt : l1Bv.toNat < prob.nodes.size := by
            have h := hchLt nd.a1.toNat (by simp [dagNodeChildIds, harEq]); omega
          refine ihC (l1Bv, budBv - 1#64, ()) m2 hbud1 ⟨hl1Lt, hm2', fun M hnc => ?_⟩
          rw [hl1E, UInt32.ofNat_toNat]; exact (hnegOr M hnc).2
      · refine wp_let_cmp_eq_imm_split (fun har3 => ?_) (fun _ => by
          simp only [wp]; exact hret0 m1 hm1')
        -- `SC_AR_POOLED`
        have harEq : nd.ar = .pooled := by
          have h := congrArg BitVec.toNat har3
          change (w2Bv >>> (16 : Nat)).toNat = 3 at h
          cases ha : nd.ar <;> simp [ha, ArityCode.toUInt16] at harE h <;> try omega
          rfl
        refine wp_rd32_at hRd32 hpb1 hplen60
          (by change (nodeOff + curBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
        refine wp_let_add_imm_rd32 hRd32 hpb1 hplen60
          (by change (nodeOff + curBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
        let poBv := rd32Bv64 probBytes (nodeOff + curBv * 16#64).toNat
        let lenBv := rd32Bv64 probBytes (nodeOff + curBv * 16#64 + 4#64).toNat
        have hpoE : poBv.toNat = nd.a0.toNat :=
          rd32Bv64_u32_of_off (nodeOff + curBv * 16#64) hrec ha0W
        have hlenE : lenBv.toNat = nd.a1.toNat :=
          rd32Bv64_u32_of_off (nodeOff + curBv * 16#64 + 4#64) hr4 ha1W
        have hpFit : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by
          obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 curBv.toNat hcurLt
          rw [hndAt, Option.some.injEq] at hn'; subst hn'; rw [harEq] at hbody; exact hbody.1
        refine wp_loop_inv (ts := [i64])
          (fun (kBv, ()) mlK => kBv.toNat ≤ lenBv.toNat ∧
            (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
              bytes st.certPtr certPref ⋆
              bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
              array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
              region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mlK)
          (fun (kBv, ()) _ => lenBv.toNat - kBv.toNat)
          (by rintro Jk hJk; simp only [wp]; exact hJk (0#64, ()) m1 ⟨Nat.zero_le _, hm1'⟩) ?_
        rintro Jk ⟨kBv, ⟨⟩⟩ mlK ⟨hkLe, hmK⟩ ihK
        try dsimp only [Blocks.get]
        refine wp_let_cmp_ult_split (fun hkLt => ?_) (fun _ => by
          simp only [wp]; exact hret0 mlK hmK)
        dsimp only at hkLt; change kBv.toNat < lenBv.toNat at hkLt
        have hpOff : (poolOff + (poBv + kBv) * 4#64).toNat =
            prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat) := by
          rw [bv64_add_add_mul4_toNat_fast (by rw [hpoEq]; omega), hpoEq]
        have hpbK : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
            bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mlK := by
          framecalc using hmK
        refine wp_bv_pool_off ?_; dsimp only
        refine wp_rd32_at hRd32 hpbK hplen60
          (by change (poolOff + (poBv + kBv) * 4#64).toNat + 4 ≤ _; rw [hpOff]; omega) ?_
        dsimp only
        let lkBv := rd32Bv64 probBytes (poolOff + (poBv + kBv) * 4#64).toNat
        let dk := rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (poBv.toNat + kBv.toNat))
        have hdkAt : prob.pool[poBv.toNat + kBv.toNat]? = some dk :=
          hpv.pool_get (poBv.toNat + kBv.toNat) (by omega)
        have hlkE : lkBv.toNat = dk.toNat := by
          dsimp only [lkBv, dk]; rw [rd32Bv64_toNat, hpOff]
        have hlkLt : lkBv.toNat < prob.nodes.size := by
          have hch := (hwf.1.2 curBv.toNat hcurLt nd hndAt).2.2 dk.toNat (by
            unfold dagNodeChildIds; rw [harEq]
            refine List.mem_map.mpr ⟨dk, ?_, rfl⟩
            rw [Array.mem_toList_iff, Array.mem_iff_getElem]
            refine ⟨kBv.toNat, by simp [probToDag]; omega, ?_⟩
            rw [Array.getElem_extract]
            have hget := hdkAt
            rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
            simpa [probToDag, hpoE] using hget)
          omega
        have hmLitK : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
            (bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R))
            mlK := by framecalc using hmK
        refine wp_bv_lit_matches_hyp_at hLit hprob hwf htyp hw hvmap hlkLt (by decide) hbo hparse
          hpb60 hsw32 hmLitK fun rcK mK h01K hmK' hokK => ?_
        have hmK'' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes st.certPtr certPref ⋆ bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mK := by
          framecalc using hmK'
        refine wp_let_cmp_eq_imm_split (fun hrcK => ?_) (fun _ => ?_)
        · refine hQ 1#64 mK (Or.inr rfl) hmK'' fun _ M _ _ hnc => hokK hrcK M (defaultVarEnv M) ?_
          simp only [show (1 = 0#64) ↔ False by decide, ↓reduceIte]
          change ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat lkBv.toNat)
          rw [hlkE, UInt32.ofNat_toNat]
          intro hdkH
          have hncC := hcurNeg M hnc
          have hcurU32 : (UInt32.ofNat curBv.toNat).toNat = curBv.toNat := by
            change curBv.toNat % 2 ^ 32 = curBv.toNat; exact Nat.mod_eq_of_lt (by omega)
          have hpool := (evalBoolNode_or_pooled_iff hwf htyp M (defaultVarEnv M)
            (tid := UInt32.ofNat curBv.toNat) (by rw [hcurU32]; exact hndAt) hopEq harEq).mpr
            ⟨kBv.toNat, by omega, dk, by rw [← hpoE]; exact hdkAt, hdkH⟩
          exact hncC hpool
        · refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
          have hk1 : (kBv + 1#64).toNat = kBv.toNat + 1 := bv64_toNat_add_one (by omega)
          exact ihK (kBv + 1#64, ()) mK (by dsimp only; rw [hk1]; omega) ⟨by omega, hmK''⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
