/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkCompact
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkShuffle
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_shrink_and_shuffle`
(`Proofs.Definition.kissat_def_kitten_shrink_and_shuffle`)

Composes structured `FC.Head` prologue combinators (`shrink_guard_wp`, `shrink_off12_wp`,
`shrink_hdr6_wp`), reset loops (`shrink_vi_loop_wp`, `shrink_pi_loop_wp`), and four shrink/shuffle
phase lemmas (`shrink_compact_wp`, `shrink_qshuffle_wp`, `shrink_wshuffle_wp`, `shrink_tail_wp`)
over `FidK6BufOk`, `ShrinkInv`, and `DefK6Inv`/`DefK6OrigSubset`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def ShrinkBase (scr0 scr : List (BitVec 32)) (mv acap : BitVec 32) : Prop :=
  FidK6BufOk scr ∧ scr[fkhMaxV]? = some mv ∧ scr[fkhAcap]? = some acap ∧
    scr[fkhNc]? = scr0[fkhNc]? ∧ ShrinkInv scr0 scr mv acap

private theorem ss_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem ss_ld_hdr_scr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hk : wp Γ Q X (k h.scratch_buf) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 920#64, ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes 920 8 (hbl.symm ▸ (by decide)) (hbl.symm ▸ (by decide))
    rw [FullHdr.slice_scratch_buf h] at hsp
    have hm1 : (bytes hp h.toBytes ⋆ (array (t := i32) h.scratch_buf scr ⋆ R)) m :=
      sep_assoc (Eq (h.At hp)) _ R ▸ hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem ss_reg0_lt_len {mv x acap len : Nat} (hx : x < mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + x < len := by
  have h := k_reg_lt_len 0 1 (k_mul1 hx) hfit rfl; rwa [Nat.zero_mul, Nat.add_zero] at h
private theorem ss_reg1_lt_len {mv x acap len : Nat} (hx : x < mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + mv + x < len := by
  have h := k_reg_lt_len 1 1 (k_mul1 hx) hfit rfl; rwa [Nat.one_mul] at h
private theorem ss_reg0_lt_reg1 {mv x y : Nat} (hx : x < mv) : 4224 + x < 4224 + mv + y := by
  have h := k_reg0_lt_reg 1 (y := y) hx rfl; rwa [Nat.one_mul] at h
private theorem ss_shl2_toNat {mv : BitVec 32} (hmv : mv.toNat ≤ 8192) :
    (mv <<< (2 : Nat)).toNat = 4 * mv.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hmv) (by decide))]
private theorem shrink_off_const (mv : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) :
    (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have h0 := shrink_off_add mv 0#32 hmv hk (by decide)
  simpa only [BitVec.add_zero, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] using h0

private theorem shrink_hdr1_step {scr0 scr : List (BitVec 32)} {mv acap v : BitVec 32} {idx : Nat}
    (hb : ShrinkBase scr0 scr mv acap) (hmin : fidK6MinLen ≤ scr.length)
    (hidx : 4195 ≤ idx ∧ idx ≤ 4203) :
    ShrinkBase scr0 (scr.set idx v) mv acap ∧ fidK6MinLen ≤ (scr.set idx v).length := by
  have h4224 : idx < 4224 := Nat.lt_of_le_of_lt hidx.2 (by decide)
  have hne_mv : idx ≠ fkhMaxV := Nat.ne_of_lt (Nat.lt_of_le_of_lt hidx.2 (by decide))
  have hne_nc : idx ≠ fkhNc := n_ne_gt_d hidx.1 rfl
  have hne_al : idx ≠ fkhAlen := Nat.ne_of_lt (Nat.lt_of_le_of_lt hidx.2 (by decide))
  have hne_ac : idx ≠ fkhAcap := Nat.ne_of_lt (Nat.lt_of_le_of_lt hidx.2 (by decide))
  have hs' := shrinkInv_set hb.2.2.2.2 (v := v)
    (Nat.lt_of_le_of_lt hidx.2 (Nat.lt_of_lt_of_le (by decide) hmin))
    (Or.inr ⟨Nat.le_trans (by decide) hidx.1, hne_mv, hne_ac⟩)
  exact ⟨⟨fidK6BufOk_of_pres hb.1 List.length_set
    (List.getElem?_set_ne hne_mv) (List.getElem?_set_ne hne_nc)
    (List.getElem?_set_ne hne_al) (List.getElem?_set_ne hne_ac) fun _ _ =>
      ⟨List.getElem?_set_ne (k_hdr_ne_reg h4224),
       by rw [List.getElem?_set_ne (k_hdr_ne_reg h4224)],
       by rw [List.getElem?_set_ne (k_hdr_ne_reg h4224)],
       List.getElem?_set_ne (k_hdr_ne_reg h4224)⟩,
    hs'.2.2.2.1, hs'.2.2.2.2, (List.getElem?_set_ne hne_nc).trans hb.2.2.2.1, hs'⟩,
    List.length_set.symm ▸ hmin⟩

private noncomputable def ssOffExpr (mv c : BitVec 32)
    (K : BitVec 32 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.mul i32) (.imm c, .var mv, ())) fun m =>
  .let_ (Op.mk (.add i32) (.imm 4224, .var m.1, ())) fun o => K o.1
private theorem ss_off_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {mv c : BitVec 32} {K : BitVec 32 → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (K (4224#32 + c * mv)) m) : wp Γ Q X (ssOffExpr mv c K) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl hk
private noncomputable def shrinkGuardExpr (hp : BitVec 64)
    (K : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]) :
    Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 920#64, ())) fun p0 => .load i64 (.var p0.1) fun s =>
  scrIdxPtr s (.imm 4214) fun p1 => .load i32 (.var p1.1) fun mv =>
  scrIdxPtr s (.imm 4192) fun p2 => .load i32 (.var p2.1) fun nv =>
  scrIdxPtr s (.imm 4194) fun p3 => .load i32 (.var p3.1) fun onc =>
  scrIdxPtr s (.imm 4207) fun p4 => .load i32 (.var p4.1) fun ac =>
  .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var mv, .imm 256, ())) fun c1 =>
  .jnz (.var c1.1) (.ret (.imm false, ()))
    (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var mv, .imm 8192, ())) fun c2 =>
    .jnz (.var c2.1) (.ret (.imm false, ()))
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var nv, .imm 0, ())) fun c3 =>
      .jnz (.var c3.1) (.ret (.imm false, ()))
        (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var nv, .var mv, ())) fun c4 =>
        .jnz (.var c4.1) (.ret (.imm false, ()))
          (.let_ (Op.mk (.shl i32) (.var mv, .imm 2, ())) fun sh =>
          .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var onc, .var sh.1, ())) fun c5 =>
          .jnz (.var c5.1) (.ret (.imm false, ())) (K s mv nv onc ac)))))
private noncomputable def shrinkOff12Expr (mv : BitVec 32)
    (K : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.shl i32) (.var mv, .imm 2, ())) fun mc =>
  ssOffExpr mv 2 fun o1 => ssOffExpr mv 3 fun o2 => ssOffExpr mv 4 fun o3 =>
  ssOffExpr mv 9 fun o4 => ssOffExpr mv 11 fun o5 => ssOffExpr mv 13 fun o6 =>
  ssOffExpr mv 29 fun o7 => ssOffExpr mv 33 fun o8 => ssOffExpr mv 37 fun o9 =>
  ssOffExpr mv 41 fun o10 => ssOffExpr mv 45 fun o11 => ssOffExpr mv 47 fun o12 =>
  K mc.1 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12
private noncomputable def shrinkHdr6Expr (s : BitVec 64) (nv : BitVec 32)
    (K : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  scrIdxPtr s (.imm 4195) fun p1 => .store (t := i32) (.imm 0) (.var p1.1)
  (scrIdxPtr s (.imm 4196) fun p2 => .store (t := i32) (.imm 0) (.var p2.1)
  (scrIdxPtr s (.imm 4197) fun p3 => .store (t := i32) (.imm 0) (.var p3.1)
  (scrIdxPtr s (.imm 4198) fun p4 => .store (t := i32) (.var nv) (.var p4.1)
  (scrIdxPtr s (.imm 4202) fun p5 =>
   scrIdxPtr s (.imm 4201) fun p6 => .load i32 (.var p6.1) fun qv =>
   .store (t := i32) (.var qv) (.var p5.1)
  (scrIdxPtr s (.imm 4199) fun p7 => .store (t := i32) (.imm 4294967295) (.var p7.1) K)))))
private noncomputable def shrinkViLoopExpr (s : BitVec 64) (mv nv : BitVec 32)
    (K : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .group (fun Js => Blocks.cons (fun p : Tup Val [i32] =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.1, .var nv, ())) fun c =>
    .jnz (.var c.1) (scrOffPtr s (.imm 4224) (.var p.1) fun p5 =>
      .store (t := i32) (.imm 0) (.var p5.1)
        (.let_ (Op.mk (.add i32) (.imm 4224, .var mv, ())) fun p6 =>
        scrOffPtr s (.var p6.1) (.var p.1) fun p10 =>
        .store (t := i32) (.imm 4294967295) (.var p10.1)
          (.let_ (Op.mk (.add i32) (.var p.1, .imm 1, ())) fun p =>
          .jump Js.1 (.var p.1, ())))) K) Blocks.nil) fun Js => .jump Js.1 (.imm 0, ())
private noncomputable def shrinkPiLoopExpr (s : BitVec 64) (nv o_vl o_wh o_wt : BitVec 32)
    (K : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .group (fun Js => Blocks.cons (fun p : Tup Val [i32] =>
    .let_ (Op.mk (.shl i32) (.var nv, .imm 1, ())) fun p1 =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.1, .var p1.1, ())) fun p2 =>
    .jnz (.var p2.1) (scrOffPtr s (.var o_vl) (.var p.1) fun p6 =>
      .store (t := i32) (.imm 0) (.var p6.1) (scrOffPtr s (.var o_wh) (.var p.1) fun p10 =>
      .store (t := i32) (.imm 4294967295) (.var p10.1)
        (scrOffPtr s (.var o_wt) (.var p.1) fun p14 =>
        .store (t := i32) (.imm 4294967295) (.var p14.1)
          (.let_ (Op.mk (.add i32) (.var p.1, .imm 1, ())) fun p =>
          .jump Js.1 (.var p.1, ()))))) K) Blocks.nil) fun Js => .jump Js.1 (.imm 0, ())

private theorem shrink_guard_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {K : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hok : FidK6BufOk scr) (hnv_pos : 0 < (scr[fkhNv]?.getD 0#32).toNat)
    (hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ (scr[fkhMaxV]?.getD 0#32).toNat)
    (honc_le : (scr[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * (scr[fkhMaxV]?.getD 0#32).toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK : ∀ mv nv onc acap,
      scr[fkhMaxV]? = some mv → scr[fkhNv]? = some nv →
      scr[fkhOrigNc]? = some onc → scr[fkhAcap]? = some acap →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 → 0 < nv.toNat → nv.toNat ≤ mv.toNat →
      onc.toNat ≤ 2 * mv.toNat → wp Γ Q X (K h.scratch_buf mv nv onc acap) m) :
    wp Γ Q X (shrinkGuardExpr hp K) m := by
  unfold shrinkGuardExpr
  have hmin := fidK6BufOk_min_len hok
  have hlt : ∀ i, decide (i < 4224) = true → i < scr.length := fun _ hi =>
    Nat.lt_of_lt_of_le (of_decide_eq_true hi) (Nat.le_trans (by decide) hmin)
  refine ss_ld_hdr_scr hm <| scr_imm_load_wp (n := 4214) rfl (hlt 4214 rfl) hm <|
    scr_imm_load_wp (n := 4192) rfl (hlt 4192 rfl) hm <|
    scr_imm_load_wp (n := 4194) rfl (hlt 4194 rfl) hm <|
    scr_imm_load_wp (n := 4207) rfl (hlt 4207 rfl) hm ?_
  generalize hmv_d : scr[4214]'(hlt 4214 rfl) = mv
  generalize hnv_d : scr[4192]'(hlt 4192 rfl) = nv
  generalize honc_d : scr[4194]'(hlt 4194 rfl) = onc
  generalize hac_d : scr[4207]'(hlt 4207 rfl) = acap
  have hmv_s : scr[fkhMaxV]? = some mv := hmv_d ▸ List.getElem?_eq_getElem (hlt 4214 rfl)
  have hnv_s : scr[fkhNv]? = some nv := hnv_d ▸ List.getElem?_eq_getElem (hlt 4192 rfl)
  have honc_s : scr[fkhOrigNc]? = some onc := honc_d ▸ List.getElem?_eq_getElem (hlt 4194 rfl)
  have hac_s : scr[fkhAcap]? = some acap := hac_d ▸ List.getElem?_eq_getElem (hlt 4207 rfl)
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  rw [hmv_s, Option.getD_some] at hmv_lo hmv_hi hnv_le honc_le
  rw [hnv_s, Option.getD_some] at hnv_pos hnv_le; rw [honc_s, Option.getD_some] at honc_le
  have honc4 : onc.toNat ≤ 4 * mv.toNat :=
    Nat.le_trans honc_le (Nat.mul_le_mul_right mv.toNat (by decide))
  exact scr_jnz_ult_imm (fun h => absurd h (Nat.not_lt.mpr hmv_lo)) fun _ =>
    scr_jnz_ugt_imm (fun h => absurd h (Nat.not_lt.mpr hmv_hi)) fun _ =>
    scr_jnz_eq_imm (fun h => absurd (congrArg BitVec.toNat h) (Nat.ne_of_gt hnv_pos)) fun _ =>
    scr_jnz_ugt (fun h => absurd h (Nat.not_lt.mpr hnv_le)) fun _ =>
    head_wp_shl_imm (c := 2) rfl rfl <|
    scr_jnz_ugt (fun h => absurd (ss_shl2_toNat hmv_hi ▸ h) (Nat.not_lt.mpr honc4)) fun _ =>
    hK mv nv onc acap hmv_s hnv_s honc_s hac_s hmv_lo hmv_hi hnv_pos hnv_le honc_le

private theorem shrink_off12_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {mv : BitVec 32}
    {K : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool]}
    (hk : wp Γ Q X (K (mv <<< (2 : Nat))
      (4224#32 + 2#32 * mv) (4224#32 + 3#32 * mv) (4224#32 + 4#32 * mv) (4224#32 + 9#32 * mv)
      (4224#32 + 11#32 * mv) (4224#32 + 13#32 * mv) (4224#32 + 29#32 * mv) (4224#32 + 33#32 * mv)
      (4224#32 + 37#32 * mv) (4224#32 + 41#32 * mv) (4224#32 + 45#32 * mv)
      (4224#32 + 47#32 * mv)) m) :
    wp Γ Q X (shrinkOff12Expr mv K) m :=
  head_wp_shl_imm (c := 2) rfl rfl <| ss_off_wp <| ss_off_wp <| ss_off_wp <| ss_off_wp <|
    ss_off_wp <| ss_off_wp <| ss_off_wp <| ss_off_wp <| ss_off_wp <| ss_off_wp <|
    ss_off_wp <| ss_off_wp hk

private theorem shrink_hdr6_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {mv nv acap : BitVec 32} {K : Expr Val Cont [.bool]}
    (hok : FidK6BufOk scr) (hmv : scr[fkhMaxV]? = some mv) (hac : scr[fkhAcap]? = some acap)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK : ∀ scr_h m_h, ShrinkBase scr scr_h mv acap →
      (∀ idx, (idx < 4195 ∨ 4203 ≤ idx) → scr_h[idx]? = scr[idx]?) →
      scr_h[fkhLvl]?.getD 0#32 = 0#32 → scr_h[fkhTrlEnd]?.getD 0#32 = 0#32 →
      scr_h[fkhIncons]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_h ⋆ R) m_h → wp Γ Q X K m_h) :
    wp Γ Q X (shrinkHdr6Expr h.scratch_buf nv K) m := by
  unfold shrinkHdr6Expr
  have hmin := fidK6BufOk_min_len hok
  have hlt : ∀ {xs : List (BitVec 32)} {i}, xs.length = scr.length → decide (i < 4224) = true →
      i < xs.length := fun hlen hi =>
    hlen.symm ▸ Nat.lt_of_lt_of_le (of_decide_eq_true hi) (Nat.le_trans (by decide) hmin)
  have hl1 : (scr.set 4195 0#32).length = scr.length := List.length_set
  have hl2 : ((scr.set 4195 0#32).set 4196 0#32).length = scr.length := by rw [List.length_set, hl1]
  have hl3 : (((scr.set 4195 0#32).set 4196 0#32).set 4197 0#32).length = scr.length := by
    rw [List.length_set, hl2]
  have hl4 : ((((scr.set 4195 0#32).set 4196 0#32).set 4197 0#32).set 4198 nv).length =
      scr.length := by rw [List.length_set, hl3]
  have h4201 := hlt hl4 (i := 4201) rfl
  let qv := ((((scr.set 4195 0#32).set 4196 0#32).set 4197 0#32).set 4198 nv)[4201]'h4201
  have hl5 : (((((scr.set 4195 0#32).set 4196 0#32).set 4197 0#32).set 4198 nv).set
      4202 qv).length = scr.length := by rw [List.length_set, hl4]
  refine scr_imm_store_imm_wp (n := 4195) rfl (hlt rfl rfl) hm fun _ hm1 =>
    scr_imm_store_imm_wp (n := 4196) rfl (hlt hl1 rfl) hm1 fun _ hm2 =>
    scr_imm_store_imm_wp (n := 4197) rfl (hlt hl2 rfl) hm2 fun _ hm3 =>
    scr_imm_store_wp (n := 4198) rfl (hlt hl3 rfl) hm3 fun _ hm4 =>
    scr_imm_ptr_wp (n := 4202) rfl <| scr_imm_load_wp (n := 4201) rfl h4201 hm4 <|
    scr_store_at_wp (n := 4202) (hlt hl4 rfl) hm4 fun _ hm5 =>
    scr_imm_store_imm_wp (n := 4199) rfl (hlt hl5 rfl) hm5 fun m_h hm_h => ?_
  have hb0 : ShrinkBase scr scr mv acap := ⟨hok, hmv, hac, rfl, shrinkInv_init hok hmv hac⟩
  have h1 := shrink_hdr1_step (idx := 4195) (v := 0#32) hb0 hmin (by decide)
  have h2 := shrink_hdr1_step (idx := 4196) (v := 0#32) h1.1 h1.2 (by decide)
  have h3 := shrink_hdr1_step (idx := 4197) (v := 0#32) h2.1 h2.2 (by decide)
  have h4 := shrink_hdr1_step (idx := 4198) (v := nv) h3.1 h3.2 (by decide)
  have h5 := shrink_hdr1_step (idx := 4202) (v := qv) h4.1 h4.2 (by decide)
  have h6 := shrink_hdr1_step (idx := 4199) (v := 4294967295#32) h5.1 h5.2 (by decide)
  refine hK _ m_h h6.1 (fun idx hor => ?_) ?_ ?_ ?_ hm_h
  · have hne : ∀ k, decide (4195 ≤ k ∧ k < 4203) = true → k ≠ idx := fun k hk =>
      have ⟨ha, hb⟩ := of_decide_eq_true hk
      hor.elim (fun hlo => Nat.ne_of_gt (Nat.lt_of_lt_of_le hlo ha))
        (fun hhi => Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hhi))
    rw [List.getElem?_set_ne (hne 4199 rfl), List.getElem?_set_ne (hne 4202 rfl),
      List.getElem?_set_ne (hne 4198 rfl), List.getElem?_set_ne (hne 4197 rfl),
      List.getElem?_set_ne (hne 4196 rfl), List.getElem?_set_ne (hne 4195 rfl)]
  · unfold fkhLvl
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_self (hlt rfl rfl), Option.getD_some]
  · unfold fkhTrlEnd
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_self (hlt hl2 rfl), Option.getD_some]
  · unfold fkhIncons
    rw [List.getElem?_set_self (hlt hl5 rfl), Option.getD_some]

private theorem shrink_vi_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr_h : List (BitVec 32)} {mv nv acap : BitVec 32}
    {K_after : Expr Val Cont [.bool]} {m_h : Mem 64}
    (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hb0 : ShrinkBase scr0 scr_h mv acap)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_h ⋆ R) m_h)
    (hK : ∀ scr1 m1, ShrinkBase scr0 scr1 mv acap →
      (∀ idx, (idx < 4224 ∨ 4224 + 2 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) →
      (∀ v < nv.toNat, scr1[4224 + v]?.getD 0#32 = 0#32 ∧
        scr1[4224 + mv.toNat + v]?.getD 0#32 = 0xFFFFFFFF#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1 →
      wp Γ Q X K_after m1) :
    wp Γ Q X (shrinkViLoopExpr h.scratch_buf mv nv K_after) m_h := by
  unfold shrinkViLoopExpr
  refine wp_while_state (fun vi : BitVec 32 => (vi, ())) (fun vi => nv.toNat - vi.toNat)
    (fun vi m1 => ∃ scr1 : List (BitVec 32), vi.toNat ≤ nv.toNat ∧ ShrinkBase scr0 scr1 mv acap ∧
      (∀ idx, (idx < 4224 ∨ 4224 + 2 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) ∧
      (∀ v < vi.toNat, scr1[4224 + v]?.getD 0#32 = 0#32 ∧
        scr1[4224 + mv.toNat + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_h ⟨scr_h, Nat.zero_le _, hb0,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)) ?_
  rintro _ vi m1 ⟨scr1, _, hb1, hpres1, hlr1, hm1⟩ ih
  obtain ⟨hok1, hmv1, hac1, hnc1, hs1⟩ := hb1
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hvi_lt => ?_)
    (fun hvi_ge => hK scr1 m1 ⟨hok1, hmv1, hac1, hnc1, hs1⟩ hpres1
      (fun v hv => hlr1 v (Nat.lt_of_lt_of_le hv hvi_ge)) hm1)
  have hvi_mv : vi.toNat < mv.toNat := Nat.lt_of_lt_of_le hvi_lt hnv_le
  have hvi_30 : vi.toNat < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_lt_of_le hvi_mv hmv_hi) (by decide)
  have hvi1 : (vi + 1#32).toNat = vi.toNat + 1 :=
    scr_bv32_add1 (n_succ_lt_u32 1 (k_mul1 hvi_mv) hmv_hi rfl)
  have hi_lv : 4224 + vi.toNat < scr1.length := ss_reg0_lt_len hvi_mv hfit1
  have hi_rs : 4224 + mv.toNat + vi.toNat < scr1.length := ss_reg1_lt_len hvi_mv hfit1
  refine scr_imm_off_store_imm_wp (scr_off0_add hvi_30) hi_lv hm1 fun _ hm2 =>
    head_wp_add (va := 4224#32) (vb := mv) rfl rfl <|
    scr_off_store_imm_wp (scr_off1_add hmv_hi hvi_30) (scr_len_set_lt hi_rs) hm2 fun m3 hm3 =>
    head_wp_add (va := vi) (vb := 1#32) rfl rfl ?_
  have hba := shrink_bufOk_set_outside (idx := 4224 + vi.toNat) (v := (0 : BitVec 32))
    hok1 hmv1 rfl (Or.inr (Or.inl ⟨Nat.le_add_right _ _, k_reg0_lt_base 29 hvi_mv rfl⟩))
  have hbb := shrink_bufOk_set_outside (idx := 4224 + mv.toNat + vi.toNat)
    (v := (4294967295 : BitVec 32)) hba.1 hba.2.1 rfl
    (Or.inr (Or.inl ⟨k_ge4224, k_reg1_lt_base 29 hvi_mv rfl⟩))
  have hsb := shrinkInv_k_ge (idx := 4224 + mv.toNat + vi.toNat) (v := (4294967295 : BitVec 32))
    (shrinkInv_k_ge (idx := 4224 + vi.toNat) (v := (0 : BitVec 32))
      hs1 hi_lv (Nat.le_add_right _ _)) (scr_len_set_lt hi_rs) k_ge4224
  refine head_wp_jump rfl rfl (ih (vi + 1#32) m3
    (hvi1 ▸ Nat.sub_lt_sub_left hvi_lt (Nat.lt_succ_self _))
    ⟨_, hvi1 ▸ Nat.succ_le_of_lt hvi_lt,
      ⟨hbb.1, hbb.2.1, by rw [hbb.2.2.1, hba.2.2.1, hac1],
        by rw [hbb.2.2.2.1, hba.2.2.2.1, hnc1], hsb⟩, fun idx hor => ?_, fun v hv => ?_, hm3⟩)
  · rcases hor with hlo | hhi
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (k_hdr_lt_reg hlo)),
        List.getElem?_set_ne (Nat.ne_of_gt (k_hdr_lt_kbase hlo)), hpres1 idx (Or.inl hlo)]
    · rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg1_lt_base 2 hvi_mv rfl)
          hhi)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg0_lt_base 2 hvi_mv rfl) hhi)),
        hpres1 idx (Or.inr hhi)]
  · rw [hvi1] at hv
    by_cases hve : v = vi.toNat
    · subst hve
      rw [List.getElem?_set_ne (Nat.ne_of_gt (ss_reg0_lt_reg1 hvi_mv)),
        List.getElem?_set_self hi_lv, List.getElem?_set_self (scr_len_set_lt hi_rs),
        Option.getD_some]
      exact ⟨rfl, rfl⟩
    · have hv_lt := n_lt_of_lt_succ_ne hv hve
      rw [List.getElem?_set_ne (Nat.ne_of_gt (ss_reg0_lt_reg1 (Nat.lt_trans hv_lt hvi_mv))),
        List.getElem?_set_ne (k_reg_same_ne (Ne.symm hve)),
        List.getElem?_set_ne (k_reg_same_ne (Ne.symm hve)),
        List.getElem?_set_ne (Nat.ne_of_lt (ss_reg0_lt_reg1 hvi_mv))]
      exact hlr1 v hv_lt

private theorem shrink_pi_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr_h : List (BitVec 32)} {mv nv acap o_vl o_wh o_wt : BitVec 32}
    {K_after : Expr Val Cont [.bool]} {m_h : Mem 64}
    (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (ho_vl : o_vl.toNat = 4224 + 9 * mv.toNat)
    (ho_wh : o_wh.toNat = 4224 + 11 * mv.toNat)
    (ho_wt : o_wt.toNat = 4224 + 45 * mv.toNat)
    (hb0 : ShrinkBase scr0 scr_h mv acap)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_h ⋆ R) m_h)
    (hK : ∀ scr1 m1, ShrinkBase scr0 scr1 mv acap →
      (∀ idx, (idx < 4224 + 9 * mv.toNat ∨
        (4224 + 13 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        4224 + 47 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) →
      (∀ l < 2 * nv.toNat,
        scr1[4224 + 9 * mv.toNat + l]?.getD 0#32 = 0#32 ∧
        scr1[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1 →
      wp Γ Q X K_after m1) :
    wp Γ Q X (shrinkPiLoopExpr h.scratch_buf nv o_vl o_wh o_wt K_after) m_h := by
  unfold shrinkPiLoopExpr
  have hnl : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat :=
    scr_bv32_shl1_nat (Nat.lt_of_le_of_lt (n_mul2_le hnv_le) (n_mul_u32 2 hmv_hi rfl))
  refine wp_while_state (fun pi : BitVec 32 => (pi, ())) (fun pi => 2 * nv.toNat - pi.toNat)
    (fun pi m1 => ∃ scr1 : List (BitVec 32), pi.toNat ≤ 2 * nv.toNat ∧
      ShrinkBase scr0 scr1 mv acap ∧
      (∀ idx, (idx < 4224 + 9 * mv.toNat ∨
        (4224 + 13 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        4224 + 47 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) ∧
      (∀ l < pi.toNat,
        scr1[4224 + 9 * mv.toNat + l]?.getD 0#32 = 0#32 ∧
        scr1[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_h ⟨scr_h, Nat.zero_le _, hb0,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)) ?_
  rintro _ pi m1 ⟨scr1, _, hb1, hpres1, hvw1, hm1⟩ ih
  obtain ⟨hok1, hmv1, hac1, hnc1, hs1⟩ := hb1
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1; have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl <|
    scr_jnz_ult (fun hpi_sh => ?_)
      (fun hpi_ge => hK scr1 m1 ⟨hok1, hmv1, hac1, hnc1, hs1⟩ hpres1
        (fun l hl => hvw1 l (Nat.lt_of_lt_of_le hl (hnl ▸ hpi_ge))) hm1)
  have hpi_lt : pi.toNat < 2 * nv.toNat := hnl ▸ hpi_sh
  have hpi_2mv : pi.toNat < 2 * mv.toNat := Nat.lt_of_lt_of_le hpi_lt (n_mul2_le hnv_le)
  have hpi1 : (pi + 1#32).toNat = pi.toNat + 1 :=
    scr_bv32_add1 (n_succ_lt_u32 2 hpi_2mv hmv_hi rfl)
  have hl_vl := k_reg_lt_len 9 2 hpi_2mv hfit1 rfl
  have hl_wh := k_reg_lt_len 11 2 hpi_2mv hfit1 rfl
  have hl_wt := k_reg_lt_len 45 2 hpi_2mv hfit1 rfl
  refine scr_off_store_imm_wp (scr_base_add_lt ho_vl hl_vl hlt1) hl_vl hm1 fun _ hm2 =>
    scr_off_store_imm_wp (scr_base_add_lt ho_wh hl_wh hlt1) (scr_len_set_lt hl_wh) hm2 fun _ hm3 =>
    scr_off_store_imm_wp (scr_base_add_lt ho_wt hl_wt hlt1)
      (scr_len_set_lt (scr_len_set_lt hl_wt)) hm3 fun m4 hm4 =>
    head_wp_add (va := pi) (vb := 1#32) rfl rfl ?_
  have hba := shrink_bufOk_set_outside (idx := 4224 + 9 * mv.toNat + pi.toNat)
    (v := (0 : BitVec 32)) hok1 hmv1 rfl
    (Or.inr (Or.inl ⟨k_ge4224, k_reg_lt_base 9 2 29 hpi_2mv rfl⟩))
  have hbb := shrink_bufOk_set_outside (idx := 4224 + 11 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32)) hba.1 hba.2.1 rfl
    (Or.inr (Or.inl ⟨k_ge4224, k_reg_lt_base 11 2 29 hpi_2mv rfl⟩))
  have hbc := shrink_bufOk_set_outside (idx := 4224 + 45 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32)) hbb.1 hbb.2.1 rfl (Or.inr (Or.inr (k_reg_ge_base 41 45 rfl)))
  have hsc := shrinkInv_k_ge (idx := 4224 + 45 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32))
    (shrinkInv_k_ge (idx := 4224 + 11 * mv.toNat + pi.toNat) (v := (4294967295 : BitVec 32))
      (shrinkInv_k_ge (idx := 4224 + 9 * mv.toNat + pi.toNat) (v := (0 : BitVec 32))
        hs1 hl_vl scr_ge4224) (scr_len_set_lt hl_wh) scr_ge4224)
    (scr_len_set_lt (scr_len_set_lt hl_wt)) scr_ge4224
  refine head_wp_jump rfl rfl (ih (pi + 1#32) m4
    (hpi1 ▸ Nat.sub_lt_sub_left hpi_lt (Nat.lt_succ_self _))
    ⟨_, hpi1 ▸ Nat.succ_le_of_lt hpi_lt,
      ⟨hbc.1, hbc.2.1, by rw [hbc.2.2.1, hbb.2.2.1, hba.2.2.1, hac1],
        by rw [hbc.2.2.2.1, hbb.2.2.2.1, hba.2.2.2.1, hnc1], hsc⟩,
      fun idx hor => ?_, fun l hl => ?_, hm4⟩)
  · rcases hor with hlo | ⟨h1, h2⟩ | hhi
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlo (k_reg_ge_base 9 45 rfl))),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlo (k_reg_ge_base 9 11 rfl))),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlo (Nat.le_add_right _ _))),
        hpres1 idx (Or.inl hlo)]
    · have hne11 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 11 2 13 hpi_2mv rfl) h1)
      have hne9 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 9 2 13 hpi_2mv rfl) h1)
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))),
        List.getElem?_set_ne hne11, List.getElem?_set_ne hne9,
        hpres1 idx (Or.inr (Or.inl ⟨h1, h2⟩))]
    · have hne45 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 45 2 47 hpi_2mv rfl) hhi)
      have hne11 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 11 2 47 hpi_2mv rfl) hhi)
      have hne9 := Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg_lt_base 9 2 47 hpi_2mv rfl) hhi)
      rw [List.getElem?_set_ne hne45, List.getElem?_set_ne hne11, List.getElem?_set_ne hne9,
        hpres1 idx (Or.inr (Or.inr hhi))]
  · rw [hpi1] at hl
    by_cases hle : l = pi.toNat
    · subst hle
      rw [List.getElem?_set_ne (k_reg_ne_hi 9 2 45 hpi_2mv rfl),
        List.getElem?_set_ne (k_reg_ne_hi 9 2 11 hpi_2mv rfl), List.getElem?_set_self hl_vl,
        List.getElem?_set_ne (k_reg_ne_hi 11 2 45 hpi_2mv rfl),
        List.getElem?_set_self (scr_len_set_lt hl_wh),
        List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt hl_wt)), Option.getD_some]
      exact ⟨rfl, rfl, rfl⟩
    · have hl_lt := n_lt_of_lt_succ_ne hl hle; have hl_2mv := Nat.lt_trans hl_lt hpi_2mv
      rw [List.getElem?_set_ne (k_reg_ne_hi 9 2 45 hl_2mv rfl),
        List.getElem?_set_ne (k_reg_ne_hi 9 2 11 hl_2mv rfl),
        List.getElem?_set_ne (k_reg_same_ne (Ne.symm hle)),
        List.getElem?_set_ne (k_reg_ne_hi 11 2 45 hl_2mv rfl),
        List.getElem?_set_ne (k_reg_same_ne (Ne.symm hle)),
        List.getElem?_set_ne (k_reg_ne_lo 9 2 11 hpi_2mv rfl),
        List.getElem?_set_ne (k_reg_same_ne (Ne.symm hle)),
        List.getElem?_set_ne (k_reg_ne_lo 11 2 45 hpi_2mv rfl),
        List.getElem?_set_ne (k_reg_ne_lo 9 2 45 hpi_2mv rfl)]
      exact hvw1 l hl_lt

/-- FrameCalc WP soundness proof for `kissat_def_kitten_shrink_and_shuffle`, certifying
`Spec.Definition.defKittenShrinkAndShuffleSpec`. -/
public theorem kissat_def_kitten_shrink_and_shuffle_wp (Γ : Env)
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec) :
    ∀ a m Q X, defKittenShrinkAndShuffleSpec a m Q X →
      Func.wp Γ kissat_def_kitten_shrink_and_shuffle_body a m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hnv_pos, hnv_le, honc_le, honc_nc, hm, hSpec⟩
  have hfuel : h.set_fuel h.fuel = h := by cases h; rfl
  refine ss_func_wp (e := shrinkGuardExpr hp fun s mv nv onc ac =>
    shrinkOff12Expr mv fun mc o_qp o_qn o_qs o_vl o_wh o_wn o_of o_mt o_ax o_un o_wt o_ar =>
    shrinkHdr6Expr s nv (shrinkViLoopExpr s mv nv (shrinkPiLoopExpr s nv o_vl o_wh o_wt
      (shrinkCompactExpr hp s onc ac o_of o_mt o_ax o_un o_ar fun dst_off nunits =>
        shrinkQShuffleExpr hp s nv o_qp o_qn o_qs
          (shrinkWShuffleExpr hp s nv mc ac dst_off o_wh o_wn o_wt o_ar
            (shrinkTailExpr hp tick_lim s nunits o_un o_mt o_ax)))))) rfl ?_
  refine shrink_guard_wp hok hnv_pos hnv_le honc_le hm ?_
  intro mv nv onc acap hmv_s hnv_s honc_s hac_s hmv_lo hmv_hi hnv_pos' hnv_le' honc_le'
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by rw [hmv_s, Option.getD_some]
  have hnv_eq : scr[fkhNv]?.getD 0#32 = nv := by rw [hnv_s, Option.getD_some]
  have honc_eq : scr[fkhOrigNc]?.getD 0#32 = onc := by rw [honc_s, Option.getD_some]
  rw [honc_eq] at honc_nc
  have hmc := ss_shl2_toNat hmv_hi
  have honc_le4 : onc.toNat ≤ 4 * mv.toNat :=
    Nat.le_trans honc_le' (Nat.mul_le_mul_right mv.toNat (by decide))
  let ho := fun (k : Nat) (hk : k ≤ 47) => shrink_off_const mv hmv_hi hk
  refine shrink_off12_wp (mv := mv) <| shrink_hdr6_wp hok hmv_s hac_s hm ?_
  intro scr_h m_h hb_h hpres_h hlvl_h hte_h hinc_h hm_h
  refine shrink_vi_loop_wp (mv := mv) (nv := nv) hmv_hi hnv_le' hb_h hm_h ?_
  intro scr_v m_v hb_v hpres_v hlr_v hm_v
  refine shrink_pi_loop_wp (mv := mv) (nv := nv) hmv_hi hnv_le'
    (ho 9 (by decide)) (ho 11 (by decide)) (ho 45 (by decide)) hb_v hm_v ?_
  intro scr1 m1 ⟨hok1, hmv1, hac1, hnc1, hs1⟩ hpres1 hvw1 hm1
  have hscr1_hdr : ∀ idx, (idx < 4195 ∨ (4203 ≤ idx ∧ idx < 4224)) →
      scr1[idx]? = scr[idx]? := fun idx hor => by
    have h4224 : idx < 4224 := hor.elim (fun h => Nat.lt_trans h (by decide)) (fun h => h.2)
    rw [hpres1 idx (Or.inl (k_hdr_lt_kbase h4224)), hpres_v idx (Or.inl h4224),
      hpres_h idx (hor.imp id fun h => h.1)]
  have hscr1_cl : ∀ idx, (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
      4224 + 47 * mv.toNat ≤ idx → scr1[idx]? = scr[idx]? := fun idx hor => by
    have hge2 : 4224 + 2 * mv.toNat ≤ idx := hor.elim
      (fun ⟨h1, _⟩ => Nat.le_trans (k_base_le_base 2 29 rfl) h1)
      (fun h => Nat.le_trans (k_base_le_base 2 47 rfl) h)
    have hge4203 : 4203 ≤ idx :=
      Nat.le_trans (by decide) (Nat.le_trans (Nat.le_add_right 4224 _) hge2)
    rw [hpres1 idx (Or.inr (hor.imp
        (fun ⟨h1, h2⟩ => ⟨Nat.le_trans (k_base_le_base 13 29 rfl) h1, h2⟩) id)),
      hpres_v idx (Or.inr hge2), hpres_h idx (Or.inr hge4203)]
  refine shrink_compact_wp hWatch (nv := nv) (onc := onc)
    hmv_lo hmv_hi hnv_le' honc_le' (by rw [hnc1]; exact honc_nc) hmv_s hnv_s honc_s
    (ho 29 (by decide)) (ho 33 (by decide)) (ho 37 (by decide))
    (ho 41 (by decide)) (ho 47 (by decide)) hok1 hmv1 hac1 hs1 (fun hinv0 => by
      have hmv_10 := hscr1_hdr fkhMaxV (Or.inr (by decide))
      have hnv_10 := hscr1_hdr fkhNv (Or.inl (by decide))
      have honc_10 := hscr1_hdr fkhOrigNc (Or.inl (by decide))
      have hal_10 := hscr1_hdr fkhAlen (Or.inr (by decide))
      have hnc_le0 : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := hmv_eq ▸ hok.2.2.2.2.1
      have hcl_reg : ∀ {k c}, decide (29 ≤ k ∧ k + 4 ≤ 45) = true → c < 4 * mv.toNat →
          scr1[4224 + k * mv.toNat + c]? = scr[4224 + k * mv.toNat + c]? := fun {k c} hk hc =>
        have ⟨hlo, hhi⟩ := of_decide_eq_true hk
        hscr1_cl _ (Or.inl ⟨k_reg_ge_base 29 k (decide_eq_true hlo),
          k_reg_lt_base k 4 45 hc (decide_eq_true hhi)⟩)
      have hhdr1 : ∀ {i}, i < 4224 → scr1[i]? = scr_h[i]? := fun {i} hi =>
        (hpres1 i (Or.inl (k_hdr_lt_kbase hi))).trans (hpres_v i (Or.inl hi))
      have hfl_10 : DefK6FlagsClean scr1 :=
        dk6_flagsClean_congr hmv_10 hnv_10 (fun v hv => by
          rw [hnv_eq] at hv; rw [hmv_eq]
          rw [hpres1 _ (Or.inl (k_reg_lt_base 6 1 9 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le')) rfl)),
            hpres_v _ (Or.inr (k_reg_ge_base 2 6 rfl)),
            hpres_h _ (Or.inr (Nat.le_trans (by decide) k_ge4224))]) hinv0.2.2.2.2.2
      refine ⟨dk6_clauses_congr hmv_10 hnv_10 hnc1 honc_10 hal_10 (fun c hc => by
          have hc4 := Nat.lt_of_lt_of_le hc hnc_le0; rw [hmv_eq]
          exact ⟨hcl_reg (k := 29) rfl hc4, hcl_reg (k := 33) rfl hc4, hcl_reg (k := 37) rfl hc4⟩)
        (fun _ _ => by rw [hmv_eq]; exact hscr1_cl _ (Or.inr (Nat.le_add_right _ _))) hinv0.2.1,
        ⟨hmv_10, honc_10, fun c hc =>
          let hc4 := Nat.lt_of_lt_of_le hc honc_le4
          ⟨hcl_reg (k := 29) rfl hc4, hcl_reg (k := 33) rfl hc4, hcl_reg (k := 37) rfl hc4⟩,
        fun _ _ => hscr1_cl _ (Or.inr (Nat.le_add_right _ _))⟩, hal_10,
        compactSem_init hinv0 (congrArg BitVec.toNat hmv_eq) (congrArg BitVec.toNat hnv_eq)
          (congrArg BitVec.toNat honc_eq) hmv_10 hnv_10 hnc1 honc_10 hal_10
          (by rw [hhdr1 (i := fkhLvl) (by decide)]; exact hlvl_h)
          (by rw [hhdr1 (i := fkhTrlEnd) (by decide)]; exact hte_h)
          (by rw [hhdr1 (i := fkhIncons) (by decide)]; exact hinc_h)
          (fun v hv => by
            have hv_mv := Nat.lt_of_lt_of_le hv hnv_le'
            rw [hpres1 (4224 + v) (Or.inl (k_reg0_lt_base 9 hv_mv rfl)),
              hpres1 (4224 + mv.toNat + v) (Or.inl (k_reg1_lt_base 9 hv_mv rfl))]
            exact hlr_v v hv) hvw1 hfl_10⟩)
    hm1 (fun scr' m' hs' hm' => hSpec false h.fuel scr' m' hs'.1 (Nat.le_refl _) hs'.2.1 hs'.2.2.1
      (fun _ h => by cases h) (by rw [hfuel]; exact hm')) ?_
  intro dst_off nunits scr2 m2 hdo_le hnu_le ⟨onc', honc', hnc2, honc2⟩
    hnv2 hal2 hnu2 hok2 hs2 hsem2 hm2
  have hnv2' : scr2[fkhNv]? = some nv := by
    rw [hnv2, hscr1_hdr fkhNv (Or.inl (by decide)), hnv_s]
  refine shrink_qshuffle_wp hRand hmv_lo hmv_hi hnv_pos' hnv_le'
    (ho 2 (by decide)) (ho 3 (by decide)) (ho 4 (by decide)) hok2 hs2.2.2.2.1
    (by rw [hs2.2.2.2.2, Option.getD_some]; exact hs2) hsem2 hm2 ?_
  intro scr3 m3 hok3 hmv3 _ hnc3 honc3 hnv3 hal3 hnu3 hs3 hsem3 hm3
  rw [hs2.2.2.2.2, Option.getD_some] at hs3
  refine shrink_wshuffle_wp hRand hmv_lo hmv_hi hnv_le' hmc hdo_le
    (ho 11 (by decide)) (ho 13 (by decide)) (ho 45 (by decide)) (ho 47 (by decide))
    hok3 hmv3 (hnv3.trans hnv2') (hal3.trans hal2) hs3 hsem3 hm3 ?_
  intro scr4 m4 hok4 hmv4 _ hnc4 honc4 hnu4 hs4 hsem4 hm4
  exact shrink_tail_wp hRand hSolve hCore hmv_lo hmv_hi honc' hnu_le
    (ho 41 (by decide)) (ho 33 (by decide)) (ho 37 (by decide))
    hok4 hmv4 (honc4.trans (honc3.trans honc2)) (hnc4.trans (hnc3.trans hnc2))
    (hnu4.trans (hnu3.trans hnu2)) hs4 hsem4 hm4 hSpec

end LeanQbe.T.Examples.Kissat.Proofs.Definition
