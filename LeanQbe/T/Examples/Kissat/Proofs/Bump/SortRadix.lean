/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# LSD Radix Sort Branch of `kissat_sort_bump_queue` (`Proofs.Bump.SortRadix`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
open LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
open LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas

private def BumpRadixTail (hp : BitVec 64) (h : FullHdr) (qs tail : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) (h.scratch_buf + 1024#64) tail ⋆ R

private def BumpPackTail (hp : BitVec 64) (h : FullHdr) (ws0 : List (BitVec 64))
    (cnt0 tail : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 h.wsort ws0 ⋆ array (t := i32) h.scratch_buf cnt0 ⋆
    array (t := i32) (h.scratch_buf + 1024#64) tail ⋆ R

private abbrev BumpRadixMem (hp : BitVec 64) (h : FullHdr) (qs ana : List (BitVec 32))
    (s_arr d_arr : BitVec 64) (s_list d_list : List (BitVec 64))
    (cnt tail : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.work_stk1 ana ⋆ array64 s_arr s_list ⋆ array64 d_arr d_list ⋆
    array (t := i32) h.scratch_buf cnt ⋆ BumpRadixTail hp h qs tail R

section MemFocus
variable {hp s_arr d_arr : BitVec 64} {h : FullHdr} {qs ana cnt tail : List (BitVec 32)}
  {s_list d_list : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem brm_src (hm : BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m) :
    (array64 s_arr s_list ⋆ (array (t := i32) h.work_stk1 ana ⋆ array64 d_arr d_list ⋆
      array (t := i32) h.scratch_buf cnt ⋆ BumpRadixTail hp h qs tail R)) m := by
  dsimp only [BumpRadixMem] at hm; framecalc
private theorem brm_dst (hm : BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m) :
    (array64 d_arr d_list ⋆ (array (t := i32) h.work_stk1 ana ⋆ array64 s_arr s_list ⋆
      array (t := i32) h.scratch_buf cnt ⋆ BumpRadixTail hp h qs tail R)) m := by
  dsimp only [BumpRadixMem] at hm; framecalc
private theorem brm_of_dst (hm : (array64 d_arr d_list ⋆ (array (t := i32) h.work_stk1 ana ⋆
    array64 s_arr s_list ⋆ array (t := i32) h.scratch_buf cnt ⋆
    BumpRadixTail hp h qs tail R)) m) :
    BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m := by
  dsimp only [BumpRadixMem]; framecalc
private theorem brm_cnt (hm : BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m) :
    (array (t := i32) h.scratch_buf cnt ⋆ (array (t := i32) h.work_stk1 ana ⋆
      array64 s_arr s_list ⋆ array64 d_arr d_list ⋆ BumpRadixTail hp h qs tail R)) m := by
  dsimp only [BumpRadixMem] at hm; framecalc
private theorem brm_of_cnt (hm : (array (t := i32) h.scratch_buf cnt ⋆
    (array (t := i32) h.work_stk1 ana ⋆ array64 s_arr s_list ⋆ array64 d_arr d_list ⋆
      BumpRadixTail hp h qs tail R)) m) :
    BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m := by
  dsimp only [BumpRadixMem]; framecalc
private theorem brm_swap (hm : BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m) :
    BumpRadixMem hp h qs ana d_arr s_arr d_list s_list cnt tail R m := by
  dsimp only [BumpRadixMem] at hm ⊢; framecalc
private theorem brm_copy (hm : BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m) :
    (array (t := i32) h.work_stk1 ana ⋆ array64 s_arr s_list ⋆
      (array64 d_arr d_list ⋆ array (t := i32) h.scratch_buf cnt ⋆
        BumpRadixTail hp h qs tail R)) m := by
  dsimp only [BumpRadixMem] at hm; framecalc
private theorem brm_of_copy (hm : (array (t := i32) h.work_stk1 ana ⋆ array64 s_arr s_list ⋆
    (array64 d_arr d_list ⋆ array (t := i32) h.scratch_buf cnt ⋆
      BumpRadixTail hp h qs tail R)) m) :
    BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt tail R m := by
  dsimp only [BumpRadixMem]; framecalc

end MemFocus

private theorem sort_radix_finish {Q : Post []} {hp n : BitVec 64} {h : FullHdr}
    {qs ana rp ws sb cnt2 ana3 : List (BitVec 32)} {rk1 s_list d_list : List (BitVec 64)}
    {sir : Bool} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hok : SortBumpQueuePre h qs ana rp ws sb n) (hcap : 512 ≤ h.scratch_cap.toNat)
    (hsl : s_list.length = if sir then rp.length / 2 else ws.length / 2)
    (hdl : d_list.length = if sir then ws.length / 2 else rp.length / 2)
    (hcl : cnt2.length = 256) (hrk1 : rk1.length = rp.length / 2)
    (hpk1 : ∀ k < n.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32)
    (hpm_s : (s_list.take n.toNat).Perm (rk1.take n.toNat))
    (hana3 : ana3.length = ana.length)
    (hcp3 : ∀ k < n.toNat, ana3[k]? = some ((s_list[k]?.getD 0#64).setWidth 32))
    (htl3 : ∀ k, n.toNat ≤ k → ana3[k]? = ana[k]?)
    (hQ : ∀ ana' rp' ws' sb' m', SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
        array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
        array (t := i32) h.scratch_buf sb' ⋆ R) m' → Q () m')
    (hm3 : BumpRadixMem hp h qs ana3 (if sir then h.repr else h.wsort)
      (if sir then h.wsort else h.repr) s_list d_list cnt2 (sb.drop 256) R m3) : Q () m3 := by
  have hn_rk : n.toNat ≤ rk1.length := by have := hok.n2_le_rp; pruned_omega
  have hsb_ge : 256 ≤ sb.length := by have := hok.scap_le_sb; pruned_omega
  have hns : n.toNat ≤ s_list.length := by
    have := hok.n2_le_rp; have := hok.n2_le_ws; cases sir <;> simp_all <;> omega
  have hpm_end : (ana3.take n.toNat).Perm (ana.take n.toNat) := by
    have htake : ana3.take n.toNat = (s_list.take n.toNat).map (·.setWidth 32) :=
      List.ext_getElem (by simp [hana3, hok.n_le_ana, hns]) fun k hk1 _ => by
        have hkn : k < n.toNat := by simp [hana3, hok.n_le_ana] at hk1; exact hk1
        have hck := hcp3 k hkn
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hkn (hana3 ▸ hok.n_le_ana)),
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hkn hns), Option.getD_some,
          Option.some.injEq] at hck
        simpa only [List.getElem_take, List.getElem_map] using hck
    have hinit : (rk1.take n.toNat).map (·.setWidth 32) = ana.take n.toNat :=
      List.ext_getElem (by simp [hn_rk, hok.n_le_ana]) fun k hk1 _ => by
        have hkn : k < n.toNat := by simp [hn_rk] at hk1; exact hk1
        have h1 := hpk1 k hkn
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hkn hn_rk),
          List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hkn hok.n_le_ana),
          Option.getD_some, Option.getD_some] at h1
        simpa only [List.getElem_map, List.getElem_take] using h1
    rw [htake, ← hinit]; exact hpm_s.map _
  have hcov_end := ana_cov_of_perm ana ana3 hok.n_le_ana (hana3 ▸ hok.n_le_ana) hpm_end hok.cov
  have hrp_lt := hok.rp_lt; have hws_lt := hok.ws_lt
  have hrp_ev := hok.rp_even; have hws_ev := hok.ws_even
  dsimp only [BumpRadixMem] at hm3
  unfold BumpRadixTail at hm3
  cases sir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm3 hsl hdl
    have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana3 ⋆
        array64 h.repr d_list ⋆ array64 h.wsort s_list ⋆
        (array (t := i32) h.scratch_buf cnt2 ⋆
          array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256)) ⋆ R) m3 := by framecalc
    rw [array64_eq_array_i32_unpack h.repr d_list,
      array64_eq_array_i32_unpack h.wsort s_list,
      array32_cnt256_replace h.scratch_buf sb cnt2 hcl] at hm3'
    exact hQ ana3 (unpackU64ToU32 d_list) (unpackU64ToU32 s_list) (cnt2 ++ sb.drop 256) m3
      ⟨hana3, by rw [unpackU64ToU32_length, hdl]; omega, by rw [unpackU64ToU32_length, hsl]; omega,
       by rw [List.length_append, hcl, List.length_drop]; omega, hpm_end, htl3, hcov_end⟩ hm3'
  · simp only [↓reduceIte] at hm3 hsl hdl
    have hm3' : (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana3 ⋆
        array64 h.repr s_list ⋆ array64 h.wsort d_list ⋆
        (array (t := i32) h.scratch_buf cnt2 ⋆
          array (t := i32) (h.scratch_buf + 1024#64) (sb.drop 256)) ⋆ R) m3 := by framecalc
    rw [array64_eq_array_i32_unpack h.repr s_list,
      array64_eq_array_i32_unpack h.wsort d_list,
      array32_cnt256_replace h.scratch_buf sb cnt2 hcl] at hm3'
    exact hQ ana3 (unpackU64ToU32 s_list) (unpackU64ToU32 d_list) (cnt2 ++ sb.drop 256) m3
      ⟨hana3, by rw [unpackU64ToU32_length, hsl]; omega, by rw [unpackU64ToU32_length, hdl]; omega,
       by rw [List.length_append, hcl, List.length_drop]; omega, hpm_end, htl3, hcov_end⟩ hm3'

private theorem sort_radix_pack_hibits_wp {Γ : Env} {Q : Post []} {X : XPost}
    {n : BitVec 64} {q0 : BitVec 32} {h : FullHdr} {qs ana : List (BitVec 32)}
    {rk0 : List (BitVec 64)} {Frame : Mem 64 → Prop} {m : Mem 64}
    {next : Tup Val [i64, i64] → Expr Val Cont []}
    (hcv_qs : h.cur_vars.toNat ≤ qs.length) (hn_ana : n.toNat ≤ ana.length)
    (hn_rk0 : n.toNat ≤ rk0.length)
    (hm : (array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
      array64 h.repr rk0 ⋆ Frame) m)
    (hnext : ∀ rk1 (hib : BitVec 64) m1, rk1.length = rk0.length →
      (∀ k < n.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) →
      (array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array64 h.repr rk1 ⋆ Frame) m1 → wp Γ Q X (next (hib, n, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.2.1, .var n, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.2.1, .imm 4, ())) fun p2 =>
           .let_ (Op.mk (.add i64) (.var h.work_stk1, .var p2.1, ())) fun p3 =>
           .load i32 (.var p3.1) fun ld =>
           .group (sig := [[i32]]) (fun _ => .cons (fun p4 =>
             .let_ (Op.mk (.xor i32) (.var p4.1, .var q0, ())) fun px =>
             .let_ (Op.mk (.zext 32 64) (.var px.1, ())) fun p5 =>
             .let_ (Op.mk (.or i64) (.var p.1, .var p5.1, ())) fun p6 =>
             .let_ (Op.mk (.mul i64) (.var p.2.1, .imm 8, ())) fun p7 =>
             .let_ (Op.mk (.add i64) (.var h.repr, .var p7.1, ())) fun p8 =>
             .let_ (Op.mk (.zext 32 64) (.var p4.1, ())) fun p9 =>
             .let_ (Op.mk (.sext 32 64) (.imm 32, ())) fun p10 =>
             .let_ (Op.mk (.shl i64) (.var p9.1, .var p10.1, ())) fun p11 =>
             .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p12 =>
             .let_ (Op.mk (.or i64) (.var p11.1, .var p12.1, ())) fun p13 =>
             .store (.var p13.1) (.var p8.1)
               (.let_ (Op.mk (.add i64) (.var p.2.1, .imm 1, ())) fun p14 =>
                .jump Js.1 (.var p6.1, .var p14.1, ()))) .nil)
             fun Js1 =>
             .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p =>
             .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.1, .var h.cur_vars, ())) fun p =>
             .jnz (.var p.1)
               (.let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p =>
                .let_ (Op.mk (.mul i64) (.var p.1, .imm 4, ())) fun p =>
                .let_ (Op.mk (.add i64) (.var h.q_stamp, .var p.1, ())) fun p =>
                .load i32 (.var p.1) fun ld => .jump Js1.1 (.var ld, ()))
               (.jump Js1.1 (.imm 0, ())))
          (next p)) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, ())) m := by
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun (hib, i, _) => (hib, i, ())) (fun (_, i, _) => n.toNat - i.toNat)
    (fun (_, i, rk1) m1 => rk1.length = rk0.length ∧ i.toNat ≤ n.toNat ∧
      (∀ k < i.toNat, (rk1[k]?.getD 0#64).setWidth 32 = ana[k]?.getD 0#32) ∧
      (array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array64 h.repr rk1 ⋆ Frame) m1)
    (fun _ hJ => by
      rw [wp_jump]
      exact hJ (0#64, 0#64, rk0) m
        ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩)
    fun _ ⟨hib, i, rk1⟩ m1 ⟨hrk1, hi_le, hpk1, hm1⟩ ih => ?_
  rw [Blocks.get_here]; dsimp only
  refine bv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · have hi_ana : i.toNat < ana.length := Nat.lt_of_lt_of_le hi_lt hn_ana
    have hi_rk1 : i.toNat < rk1.length := hrk1 ▸ Nat.lt_of_lt_of_le hi_lt hn_rk0
    have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
    have hm1_ana : (array (t := i32) h.work_stk1 ana ⋆ (array (t := i32) h.q_stamp qs ⋆
        array64 h.repr rk1 ⋆ Frame)) m1 := by framecalc using hm1
    have hm1_qs : (array (t := i32) h.q_stamp qs ⋆ (array (t := i32) h.work_stk1 ana ⋆
        array64 h.repr rk1 ⋆ Frame)) m1 := by framecalc using hm1
    have hm1_rk : (array64 h.repr rk1 ⋆ (array (t := i32) h.q_stamp qs ⋆
        array (t := i32) h.work_stk1 ana ⋆ Frame)) m1 := by framecalc using hm1
    refine bv_load_u32 hm1_ana hi_ana <| bv_tarjan_join _ hm1_qs hcv_qs _ fun q => ?_
    rw [wp_let_xor_eq]; refine rdx_zext_32_64 ?_; rw [wp_let_or_eq]
    refine rdx_addr_u64 <| rdx_zext_32_64 <| rdx_sext_32_64 ?_
    rw [wp_let_shl_eq]
    refine rdx_zext_32_64 ?_; rw [wp_let_or_eq]; dsimp only [lift2, Arg.val]
    have hsh32 : ((32 : BitVec 32).signExtend 64).toNat % 64 = 32 := rfl
    refine rdx_store_at_u64 hm1_rk hi_rk1 fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2; rw [hsh32] at hm2; rw [wp_let_add_eq, wp_jump]
    exact ih (_, i + 1#64, rk1.set i.toNat (u32PairToU64 (ana[i.toNat]'hi_ana) q)) m2
      (by dsimp only; rw [hip1]; pruned_omega)
      ⟨by rw [List.length_set, hrk1], by rw [hip1]; pruned_omega,
       by rw [hip1]; exact pack_rk_step hi_ana hi_rk1 q hpk1,
       by dsimp only [u32PairToU64]; framecalc using hm2⟩
  · cases BitVec.eq_of_toNat_eq (Nat.le_antisymm hi_le hi_ge)
    exact hnext rk1 hib m1 hrk1 hpk1 hm1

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
  have hn_cv := hok.n_le_cv; have hcv_qs := hok.cv_le_qs; have hn_ana := hok.n_le_ana
  have hana_lt := hok.ana_lt; have hrp_lt := hok.rp_lt; have hws_lt := hok.ws_lt
  have hn32 := hok.n_lt32; have hsb_ge : 256 ≤ sb.length := by have := hok.scap_le_sb; pruned_omega
  let rk0 := packU32ToU64 rp; let ws0 := packU32ToU64 ws; let cnt0 := sb.take 256
  have hrk0_len : rk0.length = rp.length / 2 := packU32ToU64_length rp
  have hws0_len : ws0.length = ws.length / 2 := packU32ToU64_length ws
  have hcnt0_len : cnt0.length = 256 := List.length_take_of_le hsb_ge
  have hn_rk0 : n.toNat ≤ rk0.length := by have := hok.n2_le_rp; omega
  have h0_ana : 0 < ana.length := by pruned_omega
  rw [array_i32_eq_array64_pack h.repr rp hok.rp_even,
    array_i32_eq_array64_pack h.wsort ws hok.ws_even,
    array32_cnt256_focus h.scratch_buf sb hsb_ge] at hm
  unfold Func.wp kissat_sort_bump_queue_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine bv_tarjan_join (ana[0]'h0_ana) (by framecalc) hcv_qs _ fun q0 => ?_
      refine sort_radix_pack_hibits_wp (q0 := q0)
        (Frame := BumpPackTail hp h ws0 cnt0 (sb.drop 256) R)
        hcv_qs hn_ana hn_rk0 (by unfold BumpPackTail; framecalc)
        fun rk1 hib m1 hrk1 hpk1 hm1 => ?_
      unfold BumpPackTail at hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          let PassPost (s_arr' d_arr' : BitVec 64) (m' : Mem 64) : Prop :=
            ∃ (sir' : Bool) (s_list' d_list' : List (BitVec 64)) (cnt' : List (BitVec 32)),
              s_arr' = (if sir' then h.repr else h.wsort) ∧
              d_arr' = (if sir' then h.wsort else h.repr) ∧
              s_list'.length = (if sir' then rp.length / 2 else ws.length / 2) ∧
              d_list'.length = (if sir' then ws.length / 2 else rp.length / 2) ∧
              cnt'.length = 256 ∧ (s_list'.take n.toNat).Perm (rk1.take n.toNat) ∧
              BumpRadixMem hp h qs ana s_arr' d_arr' s_list' d_list' cnt' (sb.drop 256) R m'
          refine wp_loop_inv (ts := [i64, i64, i64, i64])
            (fun (_, s_arr, d_arr, shift, ()) m2 =>
              32 ≤ shift.toNat ∧ shift.toNat ≤ 64 ∧ shift.toNat % 8 = 0 ∧
              PassPost s_arr d_arr m2)
            (fun (_, _, _, shift, ()) _ => 64 - shift.toNat)
            (fun _ hJo => by
              rw [wp_jump]; dsimp only [vals, Arg.val]
              exact hJo _ m1 ⟨by decide, by decide, by decide,
                true, rk1, ws0, cnt0, rfl, rfl, hrk1.trans hrk0_len, hws0_len, hcnt0_len,
                .refl _, by dsimp only [BumpRadixMem]; unfold BumpRadixTail; framecalc⟩)
            fun Jo ⟨iv, s_arr, d_arr, shift, ()⟩ m2
              ⟨hsh_ge, hsh_le, hsh_m8, sir, s_list, d_list, cnt2,
                hsa, hda, hsl, hdl, hcl, hpm_s, hm2⟩ iho => ?_
          rw [Blocks.get_here]; dsimp only
          have hns_len : n.toNat ≤ s_list.length := by
            have := hok.n2_le_rp; have := hok.n2_le_ws; rw [hsl]; cases sir <;> simp <;> omega
          have hnd_len : n.toNat ≤ d_list.length := by
            have := hok.n2_le_rp; have := hok.n2_le_ws; rw [hdl]; cases sir <;> simp <;> omega
          refine wp_join_group (ts := []) (fun _ m_ex => m2 = m_ex) ?_ ?_
          · rintro _ ⟨⟩ _ rfl; rw [Blocks.get_here]
            refine rdx_copy_trunc64_to_32_wp hn_ana hns_len (brm_copy hm2)
              fun _ ana3 m3 _ hana3 hcp3 htl3 hm3 => ?_
            rw [wp_ret]; subst hsa; subst hda
            exact sort_radix_finish hok hcap hsl hdl hcl (hrk1.trans hrk0_len) hpk1 hpm_s
              hana3 hcp3 htl3 hQ (brm_of_copy hm3)
          · intro Jex hJex
            have hex : wp (rs := []) Γ Q X (.jump Jex ()) m2 := by
              rw [wp_jump]; exact hJex () m2 rfl
            refine rdx_jnz_ult (fun hsh_lt => ?_) (fun _ => hex)
            change shift.toNat < 64 at hsh_lt
            have hsh_sub : (shift - 32#64).toNat < 64 := by
              rw [bv64_sub_off_toNat 32 (by decide) hsh_ge]; pruned_omega
            refine bv_sub_u64 ?_; rw [wp_let_lshr_eq]
            refine rdx_jnz_ne (fun _ => ?_) (fun _ => hex)
            refine wp_join_group (ts := [i64, i64, i64])
              (fun (_, s_arro, d_arro, ()) m_out => PassPost s_arro d_arro m_out) ?_ ?_
            · intro _ ⟨ivo, s_arro, d_arro, ()⟩ m_out hpost_o
              rw [Blocks.get_here]; dsimp only
              have hshp8 : (shift + 8#64).toNat = shift.toNat + 8 :=
                bv64_add_off_toNat 8 (by pruned_omega)
              refine bv_add_u64 ?_; rw [wp_jump]
              exact iho (ivo, s_arro, d_arro, shift + 8#64, ()) m_out
                (by dsimp only; rw [hshp8]; pruned_omega)
                ⟨by rw [hshp8]; pruned_omega, by rw [hshp8]; pruned_omega,
                 by rw [hshp8, Nat.add_mod_right]; exact hsh_m8, hpost_o⟩
            · intro Jsk hJsk
              refine bv_sub_u64 <| rdx_byte64 hsh_sub <| rdx_jnz_ne (fun _ => ?_) (fun _ => by
                rw [wp_jump]
                exact hJsk (iv, s_arr, d_arr, ()) m2
                  ⟨sir, s_list, d_list, cnt2, hsa, hda, hsl, hdl, hcl, hpm_s, hm2⟩)
              let f (j : Nat) := ((s_list[j]?.getD 0#64 >>> shift.toNat) &&& 255#64).toNat
              refine rdx_zero_cnt32_wp (hcl ▸ Nat.le_refl 256) (brm_cnt hm2)
                fun _ cnt3 m3 _ hcl3 hz3 hm3 => ?_
              -- Histogram loop
              refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                (·.1) (fun (i, _) => n.toNat - i.toNat)
                (fun (i, cnt4) m4 => cnt4.length = 256 ∧ i.toNat ≤ n.toNat ∧
                  (∀ k < 256, (cnt4[k]?.getD 0#32).toNat = rdxCount f i.toNat k) ∧
                  BumpRadixMem hp h qs ana s_arr d_arr s_list d_list cnt4 (sb.drop 256) R m4)
                (fun _ hJ => by
                  rw [wp_jump]
                  refine hJ (0#64, cnt3) m3
                    ⟨hcl3.trans hcl, Nat.zero_le _, fun k hk => ?_, brm_of_cnt hm3⟩
                  rw [bv64_zero_toNat, rdxCount_zero, hz3 k hk, Option.getD_some]; rfl)
                fun _ ⟨ic, cnt4⟩ m4 ⟨hcl4, hi_le, hhist4, hm4⟩ ihh => ?_
              rw [Blocks.get_here]; dsimp only
              refine bv_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
              · have hi_sl : ic.toNat < s_list.length := Nat.lt_of_lt_of_le hi_lt hns_len
                have hip1 : (ic + 1#64).toNat = ic.toNat + 1 := by bv_arith
                let bvi := ((s_list[ic.toNat]'hi_sl) >>> shift.toNat) &&& 255#64
                have hbvi_lt : bvi.toNat < 256 := bv64_byte_nat_lt _ _
                have hbvi_len : bvi.toNat < cnt4.length := hcl4 ▸ hbvi_lt
                have hbvi_eq : bvi.toNat = f ic.toNat := by
                  dsimp only [bvi, f]; rw [List.getElem?_eq_getElem hi_sl, Option.getD_some]
                refine rdx_load_u64 (brm_src hm4) hi_sl <| rdx_byte64 hsh_lt <| rdx_addr_u32 <|
                  bv_load_u32 (brm_cnt hm4) hbvi_len ?_
                rw [wp_let_add_eq]; dsimp only [lift2, Arg.val]
                refine rdx_store_at_u32 (brm_cnt hm4) hbvi_len fun m5 hm5 => ?_
                rw [wp_let_add_eq, wp_jump]
                exact ihh (ic + 1#64, cnt4.set bvi.toNat (cnt4[bvi.toNat]'hbvi_len + 1#32)) m5
                  (by dsimp only; rw [hip1]; pruned_omega)
                  ⟨by rw [List.length_set, hcl4], by rw [hip1]; pruned_omega,
                   by rw [hip1]; exact rdx_hist_step32 (by pruned_omega) hbvi_lt hbvi_len hbvi_eq
                        hhist4,
                   brm_of_cnt hm5⟩
              · have hieq : ic.toNat = n.toNat := Nat.le_antisymm hi_le hi_ge
                have h0_sl : 0 < s_list.length := by pruned_omega
                refine rdx_sext_32_64 <| rdx_load_u64 (brm_src hm4)
                  (show (0#64).toNat < s_list.length from h0_sl) <| rdx_byte64 hsh_lt ?_
                let bv0 := ((s_list[0]'h0_sl) >>> shift.toNat) &&& 255#64
                have hbv0_len : bv0.toNat < cnt4.length := hcl4 ▸ bv64_byte_nat_lt _ _
                refine wp_join_group (ts := [i64, i64, i64, i64])
                  (fun (_, s_arr', d_arr', _, ()) m_next => PassPost s_arr' d_arr' m_next)
                  (fun _ ⟨iv', s_arr', d_arr', _, ()⟩ m_next hp_n => by
                    rw [Blocks.get_here, wp_jump]; exact hJsk (iv', s_arr', d_arr', ()) m_next hp_n)
                  fun Jsw hJsw => ?_
                refine bv_load_u32 (brm_cnt hm4) hbv0_len <| rdx_zext_32_64 <|
                  rdx_jnz_ne (fun _ => ?_) (fun _ => by
                    rw [wp_jump]; dsimp only [vals, Arg.val]
                    exact hJsw _ m4
                      ⟨sir, s_list, d_list, cnt4, hsa, hda, hsl, hdl, hcl4, hpm_s, hm4⟩)
                refine rdx_prefix_cnt32_wp hn32 (hcl4 ▸ Nat.le_refl 256)
                  (fun k hk => hieq ▸ hhist4 k hk) (brm_cnt hm4)
                  fun b_end _ cnt5 m5 _ hcl5 hpref5 hm5 => ?_
                -- Scatter loop
                refine wp_while_state1 (t := i64)
                  (α := BitVec 64 × List (BitVec 64) × List (BitVec 32))
                  (·.1) (fun (i, _) => n.toNat - i.toNat)
                  (fun (i, d_list6, cnt6) m6 => d_list6.length = d_list.length ∧
                    cnt6.length = 256 ∧ i.toNat ≤ n.toNat ∧
                    (∀ k < 256, (cnt6[k]?.getD 0#32).toNat =
                      rdxPrefix f n.toNat k + rdxCount f i.toNat k) ∧
                    (∀ j < i.toNat, d_list6[rdxPlace f n.toNat j]? = s_list[j]?) ∧
                    BumpRadixMem hp h qs ana s_arr d_arr s_list d_list6 cnt6 (sb.drop 256) R m6)
                  (fun _ hJ => by
                    rw [wp_jump]
                    refine hJ (0#64, d_list, cnt5) m5 ⟨rfl, hcl5.trans hcl4, Nat.zero_le _,
                      fun k hk => ?_, fun _ h => absurd h (Nat.not_lt_zero _), brm_of_cnt hm5⟩
                    rw [bv64_zero_toNat, rdxCount_zero, Nat.add_zero]; exact hpref5 k hk)
                  fun _ ⟨i, d_list6, cnt6⟩ m6 ⟨hdl6, hcl6, hi_le6, hcnt6, hplace6, hm6⟩ ihs => ?_
                rw [Blocks.get_here]; dsimp only
                refine bv_jnz_ult (fun hi_lt6 => ?_) (fun hi_ge6 => ?_)
                · have hi_sl : i.toNat < s_list.length := Nat.lt_of_lt_of_le hi_lt6 hns_len
                  have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_arith
                  let xi := s_list[i.toNat]'hi_sl
                  let bvi := (xi >>> shift.toNat) &&& 255#64
                  have hbvi_lt : bvi.toNat < 256 := bv64_byte_nat_lt _ _
                  have hbvi_len : bvi.toNat < cnt6.length := hcl6 ▸ hbvi_lt
                  have hbvi_eq : bvi.toNat = f i.toNat := by
                    dsimp only [bvi, xi, f]; rw [List.getElem?_eq_getElem hi_sl, Option.getD_some]
                  obtain ⟨_, hp_lt_d, hcnt_next, hplace_next⟩ :=
                    rdx_scatter_step32 hi_lt6 hns_len (hdl6 ▸ hnd_len) hn32 hbvi_lt hbvi_len
                      hbvi_eq hcnt6 hplace6
                  let p32 := cnt6[bvi.toNat]'hbvi_len
                  refine rdx_load_u64 (brm_src hm6) hi_sl <| rdx_byte64 hsh_lt <|
                    bv_load_u32 (brm_cnt hm6) hbvi_len <| rdx_addr_u32 ?_
                  rw [wp_let_add_eq]; dsimp only [lift2, Arg.val]
                  refine rdx_store_at_u32 (brm_cnt hm6) hbvi_len fun m7 hm7 => ?_
                  refine rdx_zext_store_u64 (brm_dst (brm_of_cnt hm7)) hp_lt_d fun m8 hm8 => ?_
                  rw [wp_let_add_eq, wp_jump]
                  exact ihs (i + 1#64, d_list6.set p32.toNat xi, cnt6.set bvi.toNat (p32 + 1#32))
                    m8 (by dsimp only; rw [hip1]; pruned_omega)
                    ⟨by rw [List.length_set, hdl6], by rw [List.length_set, hcl6],
                     by rw [hip1]; pruned_omega, by rw [hip1]; exact hcnt_next,
                     by rw [hip1]; exact hplace_next, brm_of_dst hm8⟩
                · have hieq6 : i.toNat = n.toNat := Nat.le_antisymm hi_le6 hi_ge6
                  have hpm_d := rdx_scatter_perm hns_len (hdl6 ▸ hnd_len)
                    (fun j hj => hplace6 j (hieq6 ▸ hj))
                  rw [wp_jump]; dsimp only [vals, Arg.val]
                  exact hJsw _ m6 ⟨!sir, d_list6, s_list, cnt6,
                    by rw [hda]; cases sir <;> rfl, by rw [hsa]; cases sir <;> rfl,
                    by rw [hdl6, hdl]; cases sir <;> rfl, by rw [hsl]; cases sir <;> rfl,
                    hcl6, hpm_d.trans hpm_s, brm_swap hm6⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump
