/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.SortHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# LSD Radix Sort Branch of `kissat_sort_bump_queue` (`Proofs.Bump.SortRadix`)

FrameCalc WP proof of the 4-pass LSD radix sort branch (`64 ≤ n` and `512 ≤ h.scratch_cap`)
for `kissat_sort_bump_queue` (`set_option framecalc.check true`, zero `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem sort_radix_finish {Q : Post []} {hp n : BitVec 64} {h : FullHdr}
    {qs ana rp ws sb : List (BitVec 32)} {rk1 s_list d_list : List (BitVec 64)}
    {cnt2 ana3 : List (BitVec 32)} {sir : Bool}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hok : SortBumpQueuePre h qs ana rp ws sb n) (hcap : 512 ≤ h.scratch_cap.toNat)
    (hsl : s_list.length = if sir then rp.length / 2 else ws.length / 2)
    (hdl : d_list.length = if sir then ws.length / 2 else rp.length / 2)
    (hcl : cnt2.length = 256) (hrk1 : rk1.length = rp.length / 2)
    (hpk1 : ∀ k < n.toNat,
      (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32)
    (hpm_s : (s_list.take n.toNat).Perm (rk1.take n.toNat))
    (hana3 : ana3.length = ana.length)
    (hcp3 : ∀ k < n.toNat, ana3[k]? = some ((s_list[k]?.getD 0#64).setWidth 32))
    (htl3 : ∀ k, n.toNat ≤ k → ana3[k]? = ana[k]?)
    (hQ : ∀ ana' rp' ws' sb' m', SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
        array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.scratch_buf sb' ⋆ R) m' → Q () m')
    (hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana3 ⋆
      array64 (if sir then h.repr else h.wsort) s_list ⋆
      array64 (if sir then h.wsort else h.repr) d_list ⋆
      array (t := i32) h.scratch_buf cnt2 ⋆
      array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m3) :
    Q () m3 := by
  have hn_ana := hok.n_le_ana
  have hn_rk : n.toNat ≤ rk1.length := by have := hok.n2_le_rp; omega
  have hrp62 := hok.rp_lt
  have hws62 := hok.ws_lt
  have hsb_ge : 256 ≤ sb.length := by have := hok.scap_le_sb; omega
  have hns : n.toNat ≤ s_list.length := by
    have := hok.n2_le_rp; have := hok.n2_le_ws; cases sir <;> simp_all <;> omega
  have htake : ana3.take n.toNat = (s_list.take n.toNat).map (·.setWidth 32) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n.toNat
    · rw [List.getElem?_take_of_lt hk, List.getElem?_map, List.getElem?_take_of_lt hk, hcp3 k hk]
      simp [List.getElem?_eq_getElem (by omega : k < s_list.length)]
    · rw [List.getElem?_take, List.getElem?_map, List.getElem?_take]; simp [hk]
  have hinit_map : (rk1.take n.toNat).map (·.setWidth 32) = ana.take n.toNat := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < n.toNat
    · rw [List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk]
      have h1 := hpk1 k hk
      simp only [List.getElem?_eq_getElem (by omega : k < rk1.length),
        List.getElem?_eq_getElem (by omega : k < ana.length), Option.getD_some] at h1 ⊢
      exact congrArg some h1
    · rw [List.getElem?_map, List.getElem?_take, List.getElem?_take]; simp [hk]
  have hpm_end : (ana3.take n.toNat).Perm (ana.take n.toNat) := by
    rw [htake, ← hinit_map]; exact hpm_s.map _
  have hcov_end : ∀ k < n.toNat, (ana3[k]?.getD 0#32).toNat < h.cur_vars.toNat :=
    ana_cov_of_perm ana ana3 hn_ana (by omega) hpm_end hok.cov
  cases sir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 hsl hdl
    have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
        array (t := i32) h.work_stk1 ana3 ⋆
        array64 h.repr d_list ⋆ array64 h.wsort s_list ⋆
        (array (t := i32) h.scratch_buf cnt2 ⋆
          array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256)) ⋆ R) m3 := by
      framecalc
    rw [array64_eq_array32_unpack h.repr d_list (by omega),
      array64_eq_array32_unpack h.wsort s_list (by omega),
      array32_cnt256_replace h.scratch_buf sb cnt2 hsb_ge hcl] at hm3'
    exact hQ ana3 (unpackPairs32 d_list) (unpackPairs32 s_list) (cnt2 ++ sb.drop 256) m3
      ⟨hana3, by rw [unpackPairs32_length, hdl]; have := hok.rp_even; omega,
       by rw [unpackPairs32_length, hsl]; have := hok.ws_even; omega,
       by rw [List.length_append, hcl, List.length_drop]; omega,
       hpm_end, htl3, hcov_end⟩ hm3'
  · simp only [↓reduceIte] at hm3 hsl hdl
    have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
        array (t := i32) h.work_stk1 ana3 ⋆
        array64 h.repr s_list ⋆ array64 h.wsort d_list ⋆
        (array (t := i32) h.scratch_buf cnt2 ⋆
          array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256)) ⋆ R) m3 := by
      framecalc
    rw [array64_eq_array32_unpack h.repr s_list (by omega),
      array64_eq_array32_unpack h.wsort d_list (by omega),
      array32_cnt256_replace h.scratch_buf sb cnt2 hsb_ge hcl] at hm3'
    exact hQ ana3 (unpackPairs32 s_list) (unpackPairs32 d_list) (cnt2 ++ sb.drop 256) m3
      ⟨hana3, by rw [unpackPairs32_length, hsl]; have := hok.rp_even; omega,
       by rw [unpackPairs32_length, hdl]; have := hok.ws_even; omega,
       by rw [List.length_append, hcl, List.length_drop]; omega,
       hpm_end, htl3, hcov_end⟩ hm3'

private theorem sort_radix_pack_hibits_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp n : BitVec 64} {q0 : BitVec 32} {h : FullHdr} {qs ana : List (BitVec 32)}
    {rk0 : List (BitVec 64)}
    {Frame : Mem 64 → Prop} {m : Mem 64} {next : Tup Val [i64, i64] → Expr Val Cont []}
    (hn_cv : n.toNat ≤ h.cur_vars.toNat) (hcv_qs : h.cur_vars.toNat ≤ qs.length)
    (hn_ana : n.toNat ≤ ana.length) (hqs_lt : qs.length < 2 ^ 62)
    (hana_lt : ana.length < 2 ^ 62) (hn_rk0 : n.toNat ≤ rk0.length)
    (hrk0_lt : rk0.length < 2 ^ 61)
    (hcov0 : ∀ k < n.toNat, (ana[k]?.getD 0#32).toNat < h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
      array64 h.repr rk0 ⋆ Frame) m)
    (hnext : ∀ rk1 (hib : BitVec 64) m1, rk1.length = rk0.length →
      (∀ k < n.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array64 h.repr rk1 ⋆ Frame) m1 →
      wp Γ Q X (next (hib, n, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js => .cons (fun p =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (.var p.snd.fst, .var n, ()) } fun p_1 =>
        .jnz (.var p_1.fst)
          (.let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.snd.fst, .imm 4, ()) } fun p_2 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var h.work_stk1, .var p_2.fst, ()) } fun p_3 =>
           .load i32 (.var p_3.fst) fun ld =>
           .group (sig := [[i32]]) (fun _Js_1 => .cons (fun p_4 =>
             .let_ { sig := [i32, i32], code := .xor i32,
                     args := (.var p_4.fst, .var q0, ()) } fun p_x =>
             .let_ { sig := [i32], code := .zext 32 64, args := (.var p_x.fst, ()) } fun p_5 =>
             .let_ { sig := [i64, i64], code := .or i64,
                     args := (.var p.fst, .var p_5.fst, ()) } fun p_6 =>
             .let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.snd.fst, .imm 8, ()) } fun p_7 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var h.repr, .var p_7.fst, ()) } fun p_8 =>
             .let_ { sig := [i32], code := .zext 32 64, args := (.var p_4.fst, ()) } fun p_9 =>
             .let_ { sig := [i32], code := .sext 32 64, args := (.imm 32, ()) } fun p_10 =>
             .let_ { sig := [i64, i64], code := .shl i64,
                     args := (.var p_9.fst, .var p_10.fst, ()) } fun p_11 =>
             .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p_12 =>
             .let_ { sig := [i64, i64], code := .or i64,
                     args := (.var p_11.fst, .var p_12.fst, ()) } fun p_13 =>
             .store (.var p_13.fst) (.var p_8.fst)
             (.let_ { sig := [i64, i64], code := .add i64,
                      args := (.var p.snd.fst, .imm 1, ()) } fun p =>
              .jump Js.fst (.var p_6.fst, .var p.fst, ()))) .nil)
             fun Js =>
             .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
             .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                     args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
             .jnz (.var p.fst)
               (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.fst, .imm 4, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var h.q_stamp, .var p.fst, ()) } fun p =>
                .load i32 (.var p.fst) fun ld => .jump Js.fst (.var ld, ()))
               (.jump Js.fst (.imm 0, ())))
          (next p)) .nil)
        fun Js => .jump Js.fst (.imm 0, .imm 0, ())) m := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (_hib, i, ()) m1 => ∃ rk1 : List (BitVec 64),
      rk1.length = rk0.length ∧ i.toNat ≤ n.toNat ∧
      (∀ k < i.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array64 h.repr rk1 ⋆ Frame) m1)
    (fun (_hib, i, ()) _ => n.toNat - i.toNat)
    (fun Jp hJp => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rk0, rfl, Nat.zero_le _, fun _ hk => by simp at hk, hm⟩)
    (fun Jp (hib, i, ()) m1 ⟨rk1, hrk1, hi_le, hpk1, hm1⟩ ihp => ?_)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hi_lt : i.toNat < n.toNat := by bv_omega
        have hi_ana : i.toNat < ana.length := by omega
        have hi_rk1 : i.toNat < rk1.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i32]) (fun (_, ()) m2 => m1 = m2) ?_ ?_
            · intro _ ⟨q, ⟨⟩⟩ m2 hm2
              rw [Blocks.get_here]; dsimp only
              rcases hm2 with rfl
              sym =>
                fsteps_nogrp
                · ftactic => bv_omega
                · ftactic =>
                    refine ⟨rk1.set i.toNat (packPair64 (ana[i.toNat]'hi_ana) q),
                      by simp [hrk1], by bv_omega,
                      fun k hk => pack_rk_step hi_ana hi_rk1 q hpk1 k (by bv_omega), ?_⟩
                    dsimp only [packPair64]; framecalc
            · intro Jq hJq
              let av := ana[i.toNat]'hi_ana
              have hav_cv : av.toNat < h.cur_vars.toNat := by
                have h1 := hcov0 i.toNat hi_lt
                rwa [List.getElem?_eq_getElem hi_ana, Option.getD_some] at h1
              have hav_qs : (av.setWidth 64).toNat < qs.length := by
                rw [bv32_setWidth64_toNat]; omega
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
    · ftactic =>
        have hneq_nat : i.toNat = n.toNat := by bv_omega
        have hneq : i = n := BitVec.eq_of_toNat_eq hneq_nat
        rw [hneq_nat] at hpk1
        rw [hneq]
        exact hnext rk1 hib m1 hrk1 hpk1 hm1

private theorem sort_radix_copy_wp {Γ : Env} {Q : Post []} {X : XPost}
    {ana_ptr s_arr n : BitVec 64} {ana : List (BitVec 32)} {s_list : List (BitVec 64)}
    {Frame : Mem 64 → Prop} {m : Mem 64}
    (hn_ana : n.toNat ≤ ana.length) (hana_lt : ana.length < 2 ^ 62)
    (hns_len : n.toNat ≤ s_list.length) (hs62 : s_list.length < 2 ^ 61)
    (hm : (array (t := i32) ana_ptr ana ⋆ array64 s_arr s_list ⋆ Frame) m)
    (hdone : ∀ ana3 m3, ana3.length = ana.length →
      (∀ j < n.toNat, ana3[j]? = some ((s_list[j]?.getD 0#64).setWidth 32)) →
      (∀ j, n.toNat ≤ j → ana3[j]? = ana[j]?) →
      (array (t := i32) ana_ptr ana3 ⋆ array64 s_arr s_list ⋆ Frame) m3 →
      Q () m3) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (.var p.fst, .var n, ()) } fun p_3 =>
        .jnz (.var p_3.fst)
          (.let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.fst, .imm 4, ()) } fun p_4 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var ana_ptr, .var p_4.fst, ()) } fun p_5 =>
           .let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.fst, .imm 8, ()) } fun p_6 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var s_arr, .var p_6.fst, ()) } fun p_7 =>
           .load i64 (.var p_7.fst) fun ld =>
           .let_ { sig := [i64], code := .trunc 64 32, args := (.var ld, ()) } fun p_8 =>
           .store (.var p_8.fst) (.var p_5.fst)
           (.let_ { sig := [i64, i64], code := .add i64,
                    args := (.var p.fst, .imm 1, ()) } fun p =>
            .jump Js.fst (.var p.fst, ())))
          (.ret ())) .nil)
        fun Js => .jump Js.fst (.imm 0, ())) m := by
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) m3 => ∃ ana3 : List (BitVec 32),
      ana3.length = ana.length ∧ k.toNat ≤ n.toNat ∧
      (∀ j < k.toNat, ana3[j]? = some ((s_list[j]?.getD 0#64).setWidth 32)) ∧
      (∀ j, k.toNat ≤ j → ana3[j]? = ana[j]?) ∧
      (array (t := i32) ana_ptr ana3 ⋆ array64 s_arr s_list ⋆ Frame) m3)
    (fun (k, ()) _ => n.toNat - k.toNat)
    (fun Jc hJc => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨ana, rfl, Nat.zero_le _, fun _ hj => by simp at hj, fun _ _ => rfl, hm⟩)
    (fun Jc (k, ()) m3 ⟨ana3, hana3, hk_le, hcp3, htl3, hm3⟩ ihc => ?_)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic => bv_omega
    · ftactic =>
        have hk_lt : k.toNat < n.toNat := by bv_omega
        have hk_sl : k.toNat < s_list.length := by omega
        have hk_ana3 : k.toNat < ana3.length := by omega
        refine ⟨ana3.set k.toNat ((s_list[k.toNat]'hk_sl).setWidth 32),
          by simp [hana3], by bv_omega,
          fun j hj => copy_ana_step hk_sl hk_ana3 hcp3 j (by bv_omega),
          fun j hj => by
            rw [List.getElem?_set_ne (by bv_omega)]
            exact htl3 j (by bv_omega),
          ?_⟩
        framecalc
    · ftactic =>
        have hkeq : k.toNat = n.toNat := by bv_omega
        rw [hkeq] at hcp3 htl3
        exact hdone ana3 m3 hana3 hcp3 htl3 hm3

private theorem sort_radix_scatter_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {qs ana rp ws sb cnt4 : List (BitVec 32)} {rk1 s_list d_list : List (BitVec 64)}
    {sir : Bool} {s_arr d_arr shift : BitVec 64} {Jsw : Cont [i64, i64, i64, i64]}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hrp_lt : rp.length < 2 ^ 62) (hws_lt : ws.length < 2 ^ 62)
    (hn32 : n.toNat < 2 ^ 32) (hn2_rp : n.toNat ≤ rp.length / 2)
    (hn2_ws : n.toNat ≤ ws.length / 2)
    (hsa : s_arr = if sir then h.repr else h.wsort) (hda : d_arr = if sir then h.wsort else h.repr)
    (hsl : s_list.length = if sir then rp.length / 2 else ws.length / 2)
    (hdl : d_list.length = if sir then ws.length / 2 else rp.length / 2)
    (hcl4 : cnt4.length = 256) (hsh_lt : shift.toNat < 64)
    (hpm_s : (s_list.take n.toNat).Perm (rk1.take n.toNat))
    (hhist4 : ∀ k < 256, (cnt4[k]?.getD 0#32).toNat = rdxSeen shift.toNat s_list n.toNat k)
    (hm4 : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
      array64 s_arr s_list ⋆ array64 d_arr d_list ⋆ array (t := i32) h.scratch_buf cnt4 ⋆
      array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m4)
    (hJsw : ∀ x m_next,
      (match x with
      | (_iv', s_arr', d_arr', _b', ()) =>
        ∃ (sir' : Bool) (s_list' d_list' : List (BitVec 64)) (cnt' : List (BitVec 32)),
          s_arr' = (if sir' then h.repr else h.wsort) ∧
          d_arr' = (if sir' then h.wsort else h.repr) ∧
          s_list'.length = (if sir' then rp.length / 2 else ws.length / 2) ∧
          d_list'.length = (if sir' then ws.length / 2 else rp.length / 2) ∧
          cnt'.length = 256 ∧
          (s_list'.take n.toNat).Perm (rk1.take n.toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
            array (t := i32) h.work_stk1 ana ⋆ array64 s_arr' s_list' ⋆
            array64 d_arr' d_list' ⋆ array (t := i32) h.scratch_buf cnt' ⋆
            array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m_next) →
      Jsw x m_next) :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                args := (.var p.fst, .imm 256, ()) } fun p_1 =>
        .jnz (.var p_1.fst)
          (.let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.fst, .imm 4, ()) } fun p_2 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var h.scratch_buf, .var p_2.fst, ()) } fun p_3 =>
           .load i32 (.var p_3.fst) fun ld =>
           .let_ { sig := [i64, i64], code := .mul i64,
                   args := (.var p.fst, .imm 4, ()) } fun p_4 =>
           .let_ { sig := [i64, i64], code := .add i64,
                   args := (.var h.scratch_buf, .var p_4.fst, ()) } fun p_5 =>
           .store (.var p.snd.fst) (.var p_5.fst)
           (.let_ { sig := [i32, i32], code := .add i32,
                    args := (.var p.snd.fst, .var ld, ()) } fun p_6 =>
            .let_ { sig := [i64, i64], code := .add i64, args := (.var p.fst, .imm 1, ()) } fun p =>
            .jump Js.fst (.var p.fst, .var p_6.fst, ())))
          (.group (sig := [[i64]]) (fun Js => .cons (fun p_2 =>
            .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                    args := (.var p_2.fst, .var n, ()) } fun p_3 =>
            .jnz (.var p_3.fst)
              (.let_ { sig := [i64, i64], code := .mul i64,
                       args := (.var p_2.fst, .imm 8, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var s_arr, .var p.fst, ()) } fun p =>
               .load i64 (.var p.fst) fun ld =>
               .let_ { sig := [i64, i64], code := .lshr i64,
                       args := (.var ld, .var shift, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .and i64,
                       args := (.var p.fst, .imm 255, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .mul i64,
                       args := (.var p.fst, .imm 4, ()) } fun p_4 =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var h.scratch_buf, .var p_4.fst, ()) } fun p_5 =>
               .load i32 (.var p_5.fst) fun ld_1 =>
               .let_ { sig := [i64, i64], code := .mul i64,
                       args := (.var p.fst, .imm 4, ()) } fun p =>
               .let_ { sig := [i64, i64], code := .add i64,
                       args := (.var h.scratch_buf, .var p.fst, ()) } fun p =>
               .let_ { sig := [i32, i32], code := .add i32,
                       args := (.var ld_1, .imm 1, ()) } fun p_6 =>
               .store (.var p_6.fst) (.var p.fst)
               (.let_ { sig := [i32], code := .zext 32 64, args := (.var ld_1, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var p.fst, .imm 8, ()) } fun p =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var d_arr, .var p.fst, ()) } fun p =>
                .store (.var ld) (.var p.fst)
                (.let_ { sig := [i64, i64], code := .add i64,
                         args := (.var p_2.fst, .imm 1, ()) } fun p =>
                 .jump Js.fst (.var p.fst, ()))))
              (.jump (Jsw, ()).fst (.var p_2.fst, .var d_arr, .var s_arr, .var p.fst, ()))) .nil)
            fun Js => .jump Js.fst (.imm 0, ()))) .nil)
        fun Js => .jump Js.fst (.imm 0, .imm 0, ())) m4 := by
  have hsh_mod : shift.toNat % 64 = shift.toNat := Nat.mod_eq_of_lt hsh_lt
  have hns_len : n.toNat ≤ s_list.length := by rw [hsl]; cases sir <;> simp <;> omega
  have hnd_len : n.toNat ≤ d_list.length := by rw [hdl]; cases sir <;> simp <;> omega
  have hs62 : s_list.length < 2 ^ 61 := by rw [hsl]; cases sir <;> simp <;> omega
  have hd62 : d_list.length < 2 ^ 61 := by rw [hdl]; cases sir <;> simp <;> omega
  refine wp_loop_inv (ts := [i64, i32])
    (fun (b, pos, ()) m5 => ∃ cnt5 : List (BitVec 32),
      cnt5.length = 256 ∧ b.toNat ≤ 256 ∧
      pos.toNat = rdxStart (fun k => rdxSeen shift.toNat s_list n.toNat k) b.toNat ∧
      (∀ k < b.toNat,
        (cnt5[k]?.getD 0#32).toNat =
          rdxStart (fun j => rdxSeen shift.toNat s_list n.toNat j) k) ∧
      (∀ k, b.toNat ≤ k → k < 256 →
        (cnt5[k]?.getD 0#32).toNat = rdxSeen shift.toNat s_list n.toNat k) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array64 s_arr s_list ⋆ array64 d_arr d_list ⋆
        array (t := i32) h.scratch_buf cnt5 ⋆
        array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m5)
    (fun (b, _) _ => 256 - b.toNat)
    (fun Jp hJp => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨cnt4, hcl4, Nat.zero_le _, by simp [rdxStart_zero],
            fun _ hk => False.elim (Nat.not_lt_zero _ hk), fun k _ hk => hhist4 k hk, hm4⟩)
    (fun Jp (b, pos, ()) m5 ⟨cnt5, hcl5, hb_le, hpos5, hpr5, htl5, hm5⟩ ihp => ?_)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic => bv_omega
    · ftactic =>
        have hb_lt : b.toNat < 256 := by bv_omega
        have hb_c5 : b.toNat < cnt5.length := by rw [hcl5]; exact hb_lt
        have hbp1 : (b + 1 : BitVec 64).toNat = b.toNat + 1 := by bv_omega
        have hb4 : (b * 4#64).toNat / 4 = b.toNat := by bv_omega
        have hc5_val :
            (cnt5[b.toNat]'hb_c5).toNat = rdxSeen shift.toNat s_list n.toNat b.toNat := by
          have h1 := htl5 b.toNat (Nat.le_refl _) hb_lt
          simpa [List.getElem?_eq_getElem hb_c5] using h1
        have hpos_p1 : (pos + cnt5[b.toNat]'hb_c5).toNat =
            rdxStart (fun k => rdxSeen shift.toNat s_list n.toNat k) (b.toNat + 1) := by
          have hsum := rdxStart_mono (fun k => rdxSeen shift.toNat s_list n.toNat k)
            (by omega : b.toNat + 1 ≤ 256)
          rw [rdxStart_sum_all shift.toNat s_list hns_len] at hsum
          rw [BitVec.toNat_add, hpos5, hc5_val, ← rdxStart_succ, Nat.mod_eq_of_lt (by omega)]
        have hpos_p1' : (pos + cnt5[(b * 4#64).toNat / 4]'(by rw [hb4]; exact hb_c5)).toNat =
            rdxStart (fun k => rdxSeen shift.toNat s_list n.toNat k) (b.toNat + 1) := by
          simpa only [hb4] using hpos_p1
        refine ⟨cnt5.set b.toNat pos, by simp [hcl5], by bv_omega, by rw [hbp1]; exact hpos_p1',
          fun k hk => by
            by_cases hkb : k = b.toNat
            · subst hkb; rw [List.getElem?_set_self hb_c5, Option.getD_some, hpos5]
            · rw [List.getElem?_set_ne (Ne.symm hkb)]; exact hpr5 k (by omega),
          fun k hk1 hk2 => by
            rw [hbp1] at hk1
            rw [List.getElem?_set_ne (by omega)]; exact htl5 k (by omega) hk2,
          ?_⟩
        framecalc
    · ftactic =>
        have hb256 : b.toNat = 256 := by bv_omega
        rw [hb256] at hpr5
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) m6 => ∃ (d_list6 : List (BitVec 64)) (cnt6 : List (BitVec 32)),
            d_list6.length = d_list.length ∧ cnt6.length = 256 ∧ i.toNat ≤ n.toNat ∧
            (∀ k < 256, (cnt6[k]?.getD 0#32).toNat =
              rdxStart (fun b => rdxSeen shift.toNat s_list n.toNat b) k +
                rdxSeen shift.toNat s_list i.toNat k) ∧
            (∀ y, ((List.range 256).flatMap fun b =>
              (d_list6.drop (rdxStart (fun b => rdxSeen shift.toNat s_list n.toNat b) b)).take
                (rdxSeen shift.toNat s_list i.toNat b)).count y = (s_list.take i.toNat).count y) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
              array64 s_arr s_list ⋆ array64 d_arr d_list6 ⋆
              array (t := i32) h.scratch_buf cnt6 ⋆
              array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m6)
          (fun (i, ()) _ => n.toNat - i.toNat)
          (fun Jsc hJsc => by
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨d_list, cnt5, rfl, hcl5, Nat.zero_le _, fun k hk => by
                  rw [show (0 : BitVec 64).toNat = 0 from rfl, rdxSeen_zero, Nat.add_zero]
                  exact hpr5 k hk,
                  fun y => by
                    rw [show (0 : BitVec 64).toNat = 0 from rfl]
                    exact rdx_flatMap_zero_count shift.toNat s_list d_list n.toNat y,
                  hm5⟩)
          (fun Jsc (i, ()) m6 ⟨d_list6, cnt6, hdl6, hcl6, hi_le, hcnt6, hflat6, hm6⟩ ihsc => ?_)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < n.toNat := by bv_omega
              have hi_sl : i.toNat < s_list.length := by omega
              have hi8 : (i * 8#64).toNat / 8 = i.toNat := by bv_omega
              let xi := s_list[i.toNat]'hi_sl
              let bvi := (xi >>> shift.toNat) &&& 255#64
              have hbvi_c6 : bvi.toNat < cnt6.length := by rw [hcl6]; exact rdxBkt_lt _ _
              have hb4 : (bvi * 4#64).toNat / 4 = bvi.toNat := by bv_omega
              let p32 := cnt6[bvi.toNat]'hbvi_c6
              have hsc := rdx_scatter_step_inv (i := i.toNat) (n := n.toNat) (shift := shift.toNat)
                hi_lt hns_len (by rw [hdl6]; exact hnd_len) hn32 hcl6 hcnt6 hflat6
              dsimp only at hsc
              have hp32_dl : p32.toNat < d_list6.length := hsc.1
              have hp32_div : (BitVec.setWidth 64 p32 * 8#64).toNat / 8 = p32.toNat := by
                grind (instances := 0)
              have hp32_8 : (BitVec.setWidth 64 p32 * 8#64).toNat / 8 < d_list6.length := by
                omega
              have hidx_eq : ((s_list[(i * 8#64).toNat / 8] >>> (shift.toNat % 64) &&& 255#64) *
                  4#64).toNat / 4 = bvi.toNat := by
                grind (instances := 0)
              sym =>
                fsteps_nogrp
                · ftactic => bv_omega
                · ftactic =>
                    have hip1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by bv_omega
                    refine ⟨d_list6.set p32.toNat xi, cnt6.set bvi.toNat (p32 + 1#32),
                      by simp [hdl6], by simp [hcl6], by bv_omega,
                      fun k hk => by rw [hip1]; exact hsc.2.1 k hk,
                      fun y => by rw [hip1]; exact hsc.2.2 y,
                      ?_⟩
                    dsimp only [xi, p32]
                    simp only [hi8, hsh_mod, hb4] at *
                    rw [← hp32_div]
                    framecalc
          · ftactic =>
              have hieq : i.toNat = n.toNat := by bv_omega
              rw [hieq] at hflat6
              have hpm_d : (d_list6.take n.toNat).Perm (s_list.take n.toNat) :=
                radix_pass_perm shift.toNat s_list d_list6 hns_len (by rw [hdl6]; exact hnd_len)
                  hflat6
              exact ⟨!sir, d_list6, s_list, cnt6,
                by rw [hda]; cases sir <;> rfl,
                by rw [hsa]; cases sir <;> rfl,
                by rw [hdl6, hdl]; cases sir <;> rfl,
                by rw [hsl]; cases sir <;> rfl,
                hcl6, hpm_d.trans hpm_s, by framecalc⟩

/-- FrameCalc WP proof for the `24 ≤ n ∧ 512 ≤ h.scratch_cap` LSD radix-sort branch of
`kissat_sort_bump_queue`. -/
public theorem sort_ana_radix_wp {Γ : Env} {Q : Post []} {X : XPost} {hp n : BitVec 64}
    {h : FullHdr} {qs ana rp ws sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hok : SortBumpQueuePre h qs ana rp ws sb n)
    (hn_ge24 : 24 ≤ n.toNat) (hcap : 512 ≤ h.scratch_cap.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
      array (t := i32) h.scratch_buf sb ⋆ R) m)
    (hQ : ∀ ana' rp' ws' sb' m', SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
        array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.scratch_buf sb' ⋆ R) m' → Q () m') :
    Func.wp Γ kissat_sort_bump_queue_body (hp, n, ()) m Q X := by
  have hn_cv := hok.n_le_cv
  have hcv_qs := hok.cv_le_qs
  have hn_ana := hok.n_le_ana
  have hqs_lt := hok.qs_lt
  have hana_lt := hok.ana_lt
  have hrp_lt := hok.rp_lt
  have hws_lt := hok.ws_lt
  have hsb_lt := hok.sb_lt
  have hn32 := hok.n_lt32
  have hcov0 := hok.cov
  have hsb_ge : 256 ≤ sb.length := by have := hok.scap_le_sb; omega
  let rk0 := packPairs64 rp
  let ws0 := packPairs64 ws
  let cnt0 := sb.take 256
  have hrk0_len : rk0.length = rp.length / 2 := packPairs64_length rp
  have hws0_len : ws0.length = ws.length / 2 := packPairs64_length ws
  have hcnt0_len : cnt0.length = 256 := List.length_take_of_le hsb_ge
  have hn_rk0 : n.toNat ≤ rk0.length := by have := hok.n2_le_rp; omega
  have hn_ws0 : n.toNat ≤ ws0.length := by have := hok.n2_le_ws; omega
  have h0_ana : 0 < ana.length := by omega
  have ha0_cv : (ana[0]'h0_ana).toNat < h.cur_vars.toNat := by
    have h1 := hcov0 0 (by omega)
    rwa [List.getElem?_eq_getElem h0_ana, Option.getD_some] at h1
  have ha0_qs : ((ana[0]'h0_ana).setWidth 64).toNat < qs.length := by
    rw [bv32_setWidth64_toNat]; omega
  rw [array32_eq_array64_pack h.repr rp hok.rp_even (by omega),
    array32_eq_array64_pack h.wsort ws hok.ws_even (by omega),
    array32_cnt256_focus h.scratch_buf sb hsb_ge] at hm
  unfold Func.wp kissat_sort_bump_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32]) (fun (_, ()) m0 => m = m0) ?_
        (fun Jq0 hJq0 => by
          sym =>
            fsteps_nogrp
            ftactic => rfl)
      rintro _ ⟨q0, ⟨⟩⟩ m0 rfl
      rw [Blocks.get_here]; dsimp only
      refine sort_radix_pack_hibits_wp (q0 := q0) hn_cv hcv_qs hn_ana hqs_lt hana_lt hn_rk0
        (by omega) hcov0 (by framecalc) fun rk1 hib m1 hrk1 hpk1 hm1 => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          dsimp only
          refine wp_loop_inv (ts := [i64, i64, i64, i64])
            (fun (_iv, s_arr, d_arr, shift, ()) m2 =>
              ∃ (sir : Bool) (s_list d_list : List (BitVec 64))
                (cnt2 : List (BitVec 32)),
                s_arr = (if sir then h.repr else h.wsort) ∧
                d_arr = (if sir then h.wsort else h.repr) ∧
                s_list.length = (if sir then rp.length / 2 else ws.length / 2) ∧
                d_list.length = (if sir then ws.length / 2 else rp.length / 2) ∧
                cnt2.length = 256 ∧ 32 ≤ shift.toNat ∧ shift.toNat ≤ 64 ∧
                shift.toNat % 8 = 0 ∧ (s_list.take n.toNat).Perm (rk1.take n.toNat) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                  array (t := i32) h.work_stk1 ana ⋆
                  array64 s_arr s_list ⋆ array64 d_arr d_list ⋆
                  array (t := i32) h.scratch_buf cnt2 ⋆
                  array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m2)
            (fun (_iv, _s_arr, _d_arr, shift, ()) _ => 64 - shift.toNat)
            (fun Jo hJo => by
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨true, rk1, ws0, cnt0, rfl, rfl, hrk1.trans hrk0_len, hws0_len, hcnt0_len,
                    by decide, by decide, by decide, List.Perm.refl _, ?_⟩
                  framecalc)
            (fun Jo (_iv, s_arr, d_arr, shift, ()) m2
              ⟨sir, s_list, d_list, cnt2, hsa, hda, hsl, hdl, hcl,
                hsh_ge, hsh_le, hsh_m8, hpm_s, hm2⟩ iho => ?_)
          rw [Blocks.get_here]; dsimp only
          refine wp_join_group (ts := []) (fun _ m_ex => m2 = m_ex) ?_ ?_
          · rintro _ ⟨⟩ m_ex rfl
            rw [Blocks.get_here]
            have hns_len : n.toNat ≤ s_list.length := by
              rw [hsl]; cases sir <;> simp <;> omega
            have hs62 : s_list.length < 2 ^ 61 := by
              rw [hsl]; cases sir <;> simp <;> omega
            have hm2_cp : (array (t := i32) h.work_stk1 ana ⋆ array64 s_arr s_list ⋆
                (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array64 d_arr d_list ⋆
                  array (t := i32) h.scratch_buf cnt2 ⋆
                  array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R)) m2 := by
              framecalc
            refine sort_radix_copy_wp hn_ana hana_lt hns_len hs62 hm2_cp
              fun ana3 m3 hana3 hcp3 htl3 hm3 => ?_
            subst hsa; subst hda
            have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                array (t := i32) h.work_stk1 ana3 ⋆
                array64 (if sir then h.repr else h.wsort) s_list ⋆
                array64 (if sir then h.wsort else h.repr) d_list ⋆
                array (t := i32) h.scratch_buf cnt2 ⋆
                array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m3 := by
              framecalc
            exact sort_radix_finish hok hcap hsl hdl hcl (hrk1.trans hrk0_len) hpk1 hpm_s
              hana3 hcp3 htl3 hQ hm3'
          · intro Jex hJex
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hsh_lt : shift.toNat < 64 := by bv_omega
                  have hshp8 : (shift + 8#64).toNat = shift.toNat + 8 := by bv_omega
                  refine wp_join_group (ts := [i64, i64, i64])
                    (fun (_ivo, s_arro, d_arro, ()) m_out =>
                      ∃ (siro : Bool) (s_listo d_listo : List (BitVec 64))
                        (cnto : List (BitVec 32)),
                        s_arro = (if siro then h.repr else h.wsort) ∧
                        d_arro = (if siro then h.wsort else h.repr) ∧
                        s_listo.length = (if siro then rp.length / 2 else ws.length / 2) ∧
                        d_listo.length = (if siro then ws.length / 2 else rp.length / 2) ∧
                        cnto.length = 256 ∧
                        (s_listo.take n.toNat).Perm (rk1.take n.toNat) ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                          array (t := i32) h.work_stk1 ana ⋆
                          array64 s_arro s_listo ⋆ array64 d_arro d_listo ⋆
                          array (t := i32) h.scratch_buf cnto ⋆
                          array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m_out)
                    ?_ ?_
                  · intro _ ⟨_ivo, s_arro, d_arro, ⟨⟩⟩ m_out
                      ⟨siro, s_listo, d_listo, cnto, hsao, hdao, hslo, hdlo, hclo, hpm_so, hm_out⟩
                    rw [Blocks.get_here]; dsimp only
                    have hshp8' : (shift + 8 : BitVec 64).toNat = shift.toNat + 8 := by bv_omega
                    sym =>
                      fsteps_nogrp
                      · ftactic => bv_omega
                      · ftactic =>
                          exact ⟨siro, s_listo, d_listo, cnto, hsao, hdao, hslo, hdlo, hclo,
                            by bv_omega, by bv_omega,
                            by rw [hshp8', Nat.add_mod_right]; exact hsh_m8,
                            hpm_so, hm_out⟩
                  · intro Jsk hJsk
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_loop_inv (ts := [i64])
                            (fun (b, ()) m3 => ∃ cnt3 : List (BitVec 32),
                              cnt3.length = 256 ∧ b.toNat ≤ 256 ∧
                              (∀ k < b.toNat, cnt3[k]? = some 0#32) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                array (t := i32) h.work_stk1 ana ⋆
                                array64 s_arr s_list ⋆ array64 d_arr d_list ⋆
                                array (t := i32) h.scratch_buf cnt3 ⋆
                                array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆ R) m3)
                            (fun (b, ()) _ => 256 - b.toNat)
                            (fun Jz hJz => by
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨cnt2, hcl, Nat.zero_le _,
                                    fun _ hk => False.elim (Nat.not_lt_zero _ hk), hm2⟩)
                            (fun Jz (b, ()) m3 ⟨cnt3, hcl3, hb_le, hzero3, hm3⟩ ihz => ?_)
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic =>
                                have hb_lt : b.toNat < 256 := by bv_omega
                                have hb_c3 : b.toNat < cnt3.length := by rw [hcl3]; exact hb_lt
                                refine ⟨cnt3.set b.toNat 0#32, by simp [hcl3], by bv_omega,
                                  fun k hk => by
                                    by_cases hkb : k = b.toNat
                                    · subst hkb; exact List.getElem?_set_self hb_c3
                                    · rw [List.getElem?_set_ne (Ne.symm hkb)]
                                      exact hzero3 k (by bv_omega),
                                  ?_⟩
                                framecalc
                            · ftactic =>
                                refine wp_loop_inv (ts := [i64])
                                  (fun (i, ()) m4 => ∃ cnt4 : List (BitVec 32),
                                    cnt4.length = 256 ∧ i.toNat ≤ n.toNat ∧
                                    (∀ k < 256,
                                      (cnt4[k]?.getD 0#32).toNat =
                                        rdxSeen shift.toNat s_list i.toNat k) ∧
                                    (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                      array (t := i32) h.work_stk1 ana ⋆
                                      array64 s_arr s_list ⋆ array64 d_arr d_list ⋆
                                      array (t := i32) h.scratch_buf cnt4 ⋆
                                      array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256) ⋆
                                      R) m4)
                                  (fun (i, ()) _ => n.toNat - i.toNat)
                                  (fun Jh hJh => by
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨cnt3, hcl3, Nat.zero_le _, fun k hk => by
                                          have hb256 : b.toNat = 256 := by bv_omega
                                          rw [show (0 : BitVec 64).toNat = 0 from rfl,
                                            rdxSeen_zero, hzero3 k (by omega)]; rfl, hm3⟩)
                                  (fun Jh (i, ()) m4 ⟨cnt4, hcl4, hi_le, hhist4, hm4⟩ ihh => ?_)
                                rw [Blocks.get_here]; dsimp only
                                have hsh_mod : shift.toNat % 64 = shift.toNat :=
                                  Nat.mod_eq_of_lt hsh_lt
                                have hns_len : n.toNat ≤ s_list.length := by
                                  rw [hsl]; cases sir <;> simp <;> omega
                                have hs62 : s_list.length < 2 ^ 61 := by
                                  rw [hsl]; cases sir <;> simp <;> omega
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => bv_omega
                                  · ftactic =>
                                      have hi_lt : i.toNat < n.toNat := by bv_omega
                                      have hi_sl : i.toNat < s_list.length := by omega
                                      have hip1 : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
                                        bv_omega
                                      let xi := s_list[i.toNat]'hi_sl
                                      let bvi := (xi >>> shift.toNat) &&& 255#64
                                      have hbvi_c4 : bvi.toNat < cnt4.length := by
                                        rw [hcl4]; exact rdxBkt_lt shift.toNat xi
                                      have hhist4' := rdx_hist_step_inv hi_sl hcl4 hi_lt
                                        hn32 hhist4
                                      refine ⟨cnt4.set bvi.toNat
                                        ((cnt4[bvi.toNat]'hbvi_c4) + 1#32),
                                        by simp [hcl4], by bv_omega,
                                        by rw [hip1]; simpa [xi, bvi] using hhist4', ?_⟩
                                      framecalc
                                  · ftactic =>
                                      have h0_sl : 0 < s_list.length := by omega
                                      have hbv0_c4 :
                                          ((s_list[0]'h0_sl >>> (shift.toNat % 64)) &&&
                                            255#64).toNat < cnt4.length := by
                                        rw [hsh_mod, hcl4]; exact rdxBkt_lt _ _
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_group (ts := [i64, i64, i64, i64])
                                            (fun (_iv', s_arr', d_arr', _b', ()) m_next =>
                                              ∃ (sir' : Bool) (s_list' d_list' : List (BitVec 64))
                                                (cnt' : List (BitVec 32)),
                                                s_arr' = (if sir' then h.repr else h.wsort) ∧
                                                d_arr' = (if sir' then h.wsort else h.repr) ∧
                                                s_list'.length =
                                                  (if sir' then rp.length / 2 else ws.length / 2) ∧
                                                d_list'.length =
                                                  (if sir' then ws.length / 2 else rp.length / 2) ∧
                                                cnt'.length = 256 ∧
                                                (s_list'.take n.toNat).Perm (rk1.take n.toNat) ∧
                                                (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆
                                                  array (t := i32) h.work_stk1 ana ⋆
                                                  array64 s_arr' s_list' ⋆
                                                  array64 d_arr' d_list' ⋆
                                                  array (t := i32) h.scratch_buf cnt' ⋆
                                                  array (t := i32) (h.scratch_buf + 1024#64)
                                                    (sb.drop 256) ⋆ R) m_next)
                                            ?_ ?_
                                          · intro _ ⟨iv', s_arr', d_arr', _b', ⟨⟩⟩ m_next
                                              ⟨sir', s_list', d_list', cnt', hsa', hda',
                                                hsl', hdl', hcl', hpm_s', hm_next⟩
                                            rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact ⟨sir', s_list', d_list', cnt', hsa', hda',
                                                  hsl', hdl', hcl', hpm_s', hm_next⟩
                                          · intro Jsw hJsw
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hieq : i.toNat = n.toNat := by bv_omega
                                                  rw [hieq] at hhist4
                                                  exact sort_radix_scatter_wp hrp_lt hws_lt hn32
                                                    (by have := hok.n2_le_rp; omega)
                                                    (by have := hok.n2_le_ws; omega)
                                                    hsa hda hsl hdl hcl4
                                                    hsh_lt hpm_s hhist4 hm4 hJsw
                                              · ftactic =>
                                                  exact ⟨sir, s_list, d_list, cnt4, hsa, hda, hsl,
                                                    hdl, hcl4, hpm_s, hm4⟩
                      · ftactic =>
                          exact ⟨sir, s_list, d_list, cnt2, hsa, hda, hsl, hdl, hcl, hpm_s, hm2⟩
              · ftactic => exact rfl
              · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Bump