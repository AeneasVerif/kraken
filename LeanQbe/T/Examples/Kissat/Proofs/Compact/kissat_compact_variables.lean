/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Compact.VarsState
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_variables` (`Proofs.Compact.kissat_compact_variables`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.fcall.v2 true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat bv32_shr1_toNat
open LeanQbe.T.FC.Ext hiding bv64_mul4_div4 bv64_add1_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Grouped Separation Footprint & `O(1)` Direct `wp` Array Combinators -/

private def Mid13Mem {vs : ArrVals} (h : FullHdr) (m : VarsMidSt vs) : Mem 64 → Prop :=
  array (t := i32) h.pos m.posL ⋆ array (t := i32) h.q_next m.qnL ⋆
  array (t := i32) h.q_prev m.qpL ⋆ array (t := i32) h.q_stamp m.qsL ⋆
  array (t := i8) h.walk_best m.wbL ⋆ array (t := i8) h.phases_best m.pbL ⋆
  array (t := i8) h.phases_target m.ptL ⋆ array (t := i8) h.phases m.phL ⋆
  array64 h.score m.scL ⋆ array (t := i32) h.reason m.reasonL ⋆
  array (t := i32) h.level m.levelL ⋆ array (t := i32) h.flags m.flagsL ⋆
  array (t := i8) h.values m.valsL

private def Tail5Mem (h : FullHdr) (trl tpos ft fd gu : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
  array (t := i32) h.frame_trail ft ⋆ array (t := i32) h.frame_dec fd ⋆
  array (t := i32) h.glue_used gu

private def CompactArrsMem {vs : ArrVals} (h : FullHdr) (mid : VarsMidSt vs)
    (trl tpos ft fd gu : List (BitVec 32)) : Mem 64 → Prop :=
  Mid13Mem h mid ⋆ Tail5Mem h trl tpos ft fd gu ⋆
  array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2

private theorem arrSet_eq_compactArrsMem {h : FullHdr} {vs : ArrVals} {mid : VarsMidSt vs}
    {trl tpos ft fd gu : List (BitVec 32)} :
    ArrSet h compactVarsArrs (mid.apply vs trl tpos ft fd gu) =
      CompactArrsMem h mid trl tpos ft fd gu := by
  rw [compactVars_arrSet_eq]
  sep_perm [CompactArrsMem, Mid13Mem, Tail5Mem, VarsMidSt.apply]

@[reducible] private def mkMid0 (vs : ArrVals) : VarsMidSt vs :=
  ⟨vs.values, vs.flags, vs.level, vs.reason, vs.phases, vs.phases_target, vs.phases_best,
   vs.walk_best, vs.score, vs.q_stamp, vs.q_prev, vs.q_next, vs.pos,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mid0_apply_eq (vs : ArrVals) :
    (mkMid0 vs).apply vs vs.trail vs.trail_pos vs.frame_trail vs.frame_dec vs.glue_used = vs := by
  cases vs; rfl

section
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
private theorem sep_peel_r {Rest A Acc : Mem 64 → Prop} (h : ((Rest ⋆ A) ⋆ Acc) m) :
    (A ⋆ (Rest ⋆ Acc)) m := by fperm h
private theorem sep_push_r {A Rest Acc : Mem 64 → Prop} (h : (A ⋆ (Rest ⋆ Acc)) m) :
    (Rest ⋆ (A ⋆ Acc)) m := by fperm h
private theorem wp_ld_hdr64 {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.toBytes.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (by omega) (by omega); rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  exact wp_load_of (loadVal_cell64 hm1) hk
private theorem wp_st_hdr64 {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.toBytes.At p) ⋆ R) m) (hk : ∀ m', (Eq (h'.toBytes.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [bytes_slice p h.toBytes off 8 (by omega) (by omega), sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (p + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  show (bytes p h'.toBytes ⋆ R) _
  rw [← hupd, bytes_slice_replace p h.toBytes (Int.toBytes 8 v.val.toInt) off 8 (by omega)
    (Int.toBytes_length _ _) (by omega), sep_assoc]
  exact Mem.storeInt_sep (p + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt
private theorem wp_let_ld_hdr64 {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.toBytes.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (.var p, .imm (Int.ofNat off), ()) }
      fun q => .load i64 (.var q.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_hdr64 hoff hslice hm hk
private theorem wp_let_st_hdr64 {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.toBytes.At p) ⋆ R) m) (hk : ∀ m', (Eq (h'.toBytes.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (.var p, .imm (Int.ofNat off), ()) }
      fun q => .store (t := i64) v (.var q.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_st_hdr64 hoff hupd hm hk
private theorem wp_ld_hdr64_0 {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont []} (hslice : h.toBytes.take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.toBytes.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var p) k) m := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    wp_ld_hdr64 (off := 0) (by decide) (by simpa using hslice) hm hk
private theorem wp_st_hdr64_0 {h h' : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {v : Arg Val i64}
    {k : Expr Val Cont []} (hrep : Int.toBytes 8 v.val.toInt ++ h.toBytes.drop 8 = h'.toBytes)
    (hm : (Eq (h.toBytes.At p) ⋆ R) m) (hk : ∀ m', (Eq (h'.toBytes.At p) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var p) k) m := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    wp_st_hdr64 (off := 0) (by decide) (by simpa using hrep) hm hk
private theorem wp_ld8 {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont []} (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx)
    (hi : idx < xs.length) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array8 hm hi'
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_ld32 {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont []} (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx)
    (hi : idx < xs.length) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_ld64 {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i64 → Expr Val Cont []} (hm : (array64 a xs ⋆ R) m) (hidx : i.toNat = idx)
    (hi : idx < xs.length) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i64 (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array64 hm hi'
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_st8 {a i : BitVec 64} {v : Arg Val i8} {xs : List (BitVec 8)}
    {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont []} (hm : (array (t := i8) a xs ⋆ R) m)
    (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i8) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) v (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array8 v.val hm hi'; rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩
private theorem wp_st32 {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont []} (hm : (array (t := i32) a xs ⋆ R) m)
    (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm hi' rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩
private theorem wp_st64 {a i : BitVec 64} {v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont []} (hm : (array64 a xs ⋆ R) m)
    (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array64 a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array64 v.val hm hi'; rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩
private theorem wp_st8_s {a i : BitVec 64} {v : Arg Val i8} {xs : List (BitVec 8)}
    {Rest Acc : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont []}
    (hm : ((Rest ⋆ array (t := i8) a xs) ⋆ Acc) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (Rest ⋆ (array (t := i8) a (xs.set idx v.val) ⋆ Acc)) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) v (.var (a + i)) k) m :=
  wp_st8 (sep_peel_r hm) hidx hi fun m' hm' => hk m' (sep_push_r hm')
private theorem wp_st32_s {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)}
    {Rest Acc : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont []}
    (hm : ((Rest ⋆ array (t := i32) a xs) ⋆ Acc) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (Rest ⋆ (array (t := i32) a (xs.set idx v.val) ⋆ Acc)) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m :=
  wp_st32 (sep_peel_r hm) hidx hi fun m' hm' => hk m' (sep_push_r hm')
private theorem wp_st64_s {a i : BitVec 64} {v : Arg Val i64} {xs : List (BitVec 64)}
    {Rest Acc : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont []}
    (hm : ((Rest ⋆ array64 a xs) ⋆ Acc) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (Rest ⋆ (array64 a (xs.set idx v.val) ⋆ Acc)) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (a + i * 8#64)) k) m :=
  wp_st64 (sep_peel_r hm) hidx hi fun m' hm' => hk m' (sep_push_r hm')
end

private theorem get_eq_tail {α : Type} {xs0 xs : List α} {i : Nat} (d : α) (hi : i < xs.length)
    (ht : xs[i]? = xs0[i]?) : xs[i]'hi = xs0[i]?.getD d := by
  have h1 := (List.getElem?_eq_getElem hi).symm.trans ht
  rw [← h1, Option.getD_some]

private theorem vars_bv32_remap_eq (mv x : BitVec 32) (hmv : mv.toNat < 2 ^ 31) :
    (mv <<< (1 : Nat)) ||| (x &&& 1#32) = BitVec.ofNat 32 (2 * mv.toNat + x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

private theorem shl_sext1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat :=
  bv64_shl1_bv_toNat (by omega)

private theorem shl_sext1_or1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< BitVec.signExtend 64 1#32) ||| 1#64).toNat = 2 * x.toNat + 1 :=
  vars_shl1_or1 hx

private theorem bv32_ne_zero_of_lt {x : BitVec 32} (h : (0#32 : BitVec 32).toNat < x.toNat) :
    x ≠ 0#32 := fun h0 => by rw [h0] at h; exact Nat.lt_irrefl _ h

private theorem bv32_eq_zero_of_not_lt {x : BitVec 32}
    (h : ¬ (0#32 : BitVec 32).toNat < x.toNat) : x = 0#32 :=
  BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h))

private theorem bv8_eq_zero_of_sext {x : BitVec 8} (h : x.signExtend 32 = 0#32) : x = 0#8 :=
  bv8_sext32_eq0_of_eq0 (by simpa using h)

private theorem bv8_ne_zero_of_sext {x : BitVec 8} (h : x.signExtend 32 ≠ 0#32) : x ≠ 0#8 :=
  fun h0 => h (by rw [h0]; rfl)

noncomputable section
private c0_subexpr_slice! varsEntrySliceSub from kissat_compact_variables_body at []
  cut [raw k_body at [to_group]]
private c0_subexpr! varsQsiSub from kissat_compact_variables_body at [to_group, entry]
private c0_subexpr! varsAfterQsiSub from kissat_compact_variables_body at [to_group, body 0]
private c0_subexpr! varsMfLoopSub from varsAfterQsiSub at [to_group, entry]
private c0_subexpr! varsLoop2Sub from varsAfterQsiSub at [to_group, body 0, to_group]
private c0_subexpr_slice! varsLoop2SliceSub from varsAfterQsiSub at [to_group, body 0, to_group]
  cut [raw k_exit at [body 0, to_jnz, jnzF]]
private c0_subexpr! varsLoop2MfSub from varsLoop2Sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]
private c0_subexpr! varsLoop2RegSub from varsLoop2Sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]
private c0_subexpr! varsRsnSub from varsLoop2RegSub at [to_group, body 0, to_group, entry]
private c0_subexpr! varsAfterLoop2Sub from varsLoop2Sub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! varsLoop3Sub from varsAfterLoop2Sub at [to_group]
  cut [raw k_exit at [body 0, to_jnz, jnzF]]
private c0_subexpr! varsLoop3StepSub from varsLoop3Sub at [body 0, to_jnz, jnzT]
private c0_subexpr! varsAfterLoop3Sub from varsAfterLoop2Sub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! varsCurLvlPosSub from varsAfterLoop3Sub at
  [to_group, entry, to_jnz, jnzT]
private c0_subexpr_slice! varsTrailSliceSub from varsCurLvlPosSub at [to_group]
  cut [raw k_exit at [body 0, to_jnz, jnzF]]
private c0_subexpr! varsFdecLoopSub from varsCurLvlPosSub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! varsPostClSub from varsAfterLoop3Sub at [to_group, body 0]
private c0_subexpr! varsSwpSub from varsPostClSub at [to_group, entry]
private c0_subexpr! varsSwpLoopSub from varsSwpSub at [to_jnz, jnzT, to_group]
private c0_subexpr! varsSwpStepSub from varsSwpSub at
  [to_jnz, jnzT, to_group, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry]
private c0_subexpr! varsPostClTailSub from varsPostClSub at [to_group, body 0]
private c0_subexpr! varsTailIfSub from varsPostClTailSub at [to_group, entry]
end

/-! ## 2. Phase Helpers (`qsi`, `mf`, `loop2`, `loop3`, `cur_level`, `swp`, `tail`) -/

private theorem vars_qsi_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv : BitVec 64) (h : FullHdr) (vs : ArrVals) (R_q : Mem 64 → Prop)
    (m : Mem 64) (Jq : Cont [i64])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs)
    (hm : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.q_next vs.q_next ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_q) m)
    (hJq : ∀ qsi_new : BitVec 64, Jq (qsi_new, ()) m) :
    wp Γ Q X (varsQsiSub hp old_cv h.q_next h.work_stk1 (Jq, ())) m := by
  have hqn := hL.q_next; have hwk1 := hL.work_stk1
  have hm_h : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.q_next vs.q_next ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_q)) m := by fperm hm
  have hm_wk : (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (Eq (h.toBytes.At hp) ⋆
      array (t := i32) h.q_next vs.q_next ⋆ R_q)) m := by fperm hm
  have hm_qn : (array (t := i32) h.q_next vs.q_next ⋆ (Eq (h.toBytes.At hp) ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_q)) m := by fperm hm
  unfold varsQsiSub
  refine wp_let_ld_hdr64 (by decide) (FullHdr.slice_q_search_idx h) hm_h ?_; c0_hfast_nogrp_nobound
  · have hqsi_lt : h.q_search_idx.toNat < old_cv.toNat := hc
    refine wp_let_ld_hdr64 (by decide) (FullHdr.slice_q_search_idx h) hm_h <|
      wp_let_ld_hdr64 (by decide) (FullHdr.slice_q_first h) hm_h ?_
    refine wp_while_state_pure (ts := [i64, i64, i64, i64])
      (fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
      (fun s => old_cv.toNat - s.2.2.2.toNat) (fun s => s.2.2.2.toNat ≤ old_cv.toNat)
      (fun _ hJ => by
        c0_hfast_nogrp_nobound
        exact hJ (0xFFFFFFFF#64, h.q_search_idx, h.q_first, 0#64) (Nat.zero_le _))
      (fun _ ⟨qsi, srch, qcur, qst⟩ hqs_le hRec => ?_)
    rw [Blocks.get_here]
    refine wp_join_group (ts := []) (fun _ m1 => m = m1) (fun _ _ m1 hm1 => ?_) (fun Jx hJx => ?_)
    · subst hm1; rw [Blocks.get_here]
      refine wp_join_group (ts := [i64]) (fun _ m1 => m = m1)
        (fun _ ⟨q, ⟨⟩⟩ m1 hm1 => by
          subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJq q)
        (fun Jy hJy => ?_)
      c0_hfast_nogrp_nobound
      · refine wp_let_ld_hdr64 (by decide) (FullHdr.slice_q_search_idx h) hm_h ?_
        c0_hfast_nogrp_nobound
        refine wp_ld32 hm_wk rfl (by omega) ?_; c0_hfast_nogrp_nobound; exact hJy _ m rfl
      · exact hJy _ m rfl
    · c0_hfast_nogrp_nobound
      · have hqc_lt : qcur.toNat < old_cv.toNat := by assumption
        have hqs_lt : qst.toNat < old_cv.toNat := hc
        refine wp_ld32 hm_wk rfl (by omega) ?_; c0_hfast_nogrp_nobound
        refine wp_join_group (ts := [i64, i64]) (fun _ m1 => m = m1)
          (fun _ ⟨qsi', srch', ⟨⟩⟩ m1 hm1 => ?_) (fun Ji hJi => ?_)
        · subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine wp_ld32 hm_qn rfl (by omega) ?_; c0_hfast_nogrp_nobound
          have hqs1 : (qst + 1#64).toNat = qst.toNat + 1 := Common.bv64_add1_toNat (by omega)
          exact hRec (qsi', srch', _, qst + 1#64) (by dsimp only; rw [hqs1]; omega)
            (by dsimp only; rw [hqs1]; omega)
        · c0_hfast_nogrp_nobound
          all_goals exact hJi _ m rfl
      · exact hJx () m rfl
      · exact hJx () m rfl
  · exact hJq _

private theorem vars_mf_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (old_cv ncv : BitVec 64) (R_mf : Mem 64 → Prop)
    (m : Mem 64) (J_mf : Cont [i64, i8, i64])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_mf) m)
    (hJ_mf : ∀ stMF : VarsMfSt vs ncv.toNat old_cv.toNat,
      J_mf (stMF.mf_nv, stMF.mf_val, stMF.nv_exit, ()) m) :
    wp Γ Q X (varsMfLoopSub ncv h.values h.level h.work_stk2 0#8 (J_mf, ())) m := by
  unfold varsMfLoopSub
  refine wp_while_state_pure (ts := [i64]) (fun nv : BitVec 64 => (nv, ()))
    (fun nv => ncv.toNat - nv.toNat) (fun nv => nv.toNat ≤ ncv.toNat)
    (fun _ hJ => by c0_hfast_nogrp_nobound; exact hJ 0#64 (Nat.zero_le _))
    (fun _ nv hnv_le hRec => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hnv_lt : nv.toNat < ncv.toNat := hc
    have hnv_wk : nv.toNat < vs.work_stk2.length := by have := hL.work_stk2; omega
    have hov_lt : (vs.work_stk2[nv.toNat]'hnv_wk).toNat < old_cv.toNat := by
      have h := (hstk_lt nv.toNat hnv_lt).2
      rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at h
    let ov := vs.work_stk2[nv.toNat]'hnv_wk
    have hov_v : 2 * ov.toNat < vs.values.length := by dsimp only [ov]; rw [hL.values]; omega
    have hov_l : ov.toNat < vs.level.length := by dsimp only [ov]; have := hL.level; omega
    refine wp_ld32 (by fperm hm) rfl hnv_wk ?_; c0_hfast_nogrp_nobound
    refine wp_ld8 (by fperm hm)
      (by dsimp only [ov]; rw [vars_shl1_nat (by rw [bv32_setWidth64_toNat]; omega),
            bv32_setWidth64_toNat])
      hov_v ?_; c0_hfast_nogrp_nobound
    have hnv1 : (nv + 1#64).toNat = nv.toNat + 1 := Common.bv64_add1_toNat (by omega)
    refine wp_join0 (fun m1 => m1 = m)
      (fun _ m1 hm1 => by
        subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hRec (nv + 1#64) (by rw [hnv1]; omega) (by rw [hnv1]; omega))
      (fun J1 hJ1 => ?_)
    c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hm) (bv32_setWidth64_toNat ov) hov_l ?_
    c0_hfast_nogrp_nobound
    · have hlv0 : vs.level[ov.toNat]'hov_l = 0#32 := by assumption
      have hvv_ne : vs.values[2 * ov.toNat]'hov_v ≠ 0#8 := bv8_ne_zero_of_sext (by assumption)
      exact hJ_mf ⟨nv, vs.values[2 * ov.toNat]'hov_v, nv, Or.inr ⟨hnv_lt, ov,
        List.getElem?_eq_getElem hnv_wk, hov_lt, by rw [List.getElem?_eq_getElem hov_l, hlv0],
        List.getElem?_eq_getElem hov_v, hvv_ne⟩⟩
    · exact hJ1 m rfl
    · exact hJ1 m rfl
  · exact hJ_mf ⟨0xFFFFFFFFFFFFFFFF#64, 0#8, nv, Or.inl rfl⟩

private theorem vars_loopA_reg_rsn_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (lvL rsL : List (BitVec 32)) (R_rsn : Mem 64 → Prop)
    (nv old_cv : BitVec 64) (ov : BitVec 32) (vp : BitVec 8) (rv : BitVec 32)
    (m : Mem 64) (J_rsn : Cont [])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs)
    (hrsn0_len : rsL.length = vs.reason.length) (hlvL_len : lvL.length = vs.level.length)
    (hwk : vs.work_stk2[nv.toNat]? = some ov)
    (_hnv_le_ov : nv.toNat ≤ ov.toNat) (hov_lt_old : ov.toNat < old_cv.toNat)
    (hvp_eq : vp = vs.values[2 * ov.toNat]?.getD 0#8)
    (hrv_eq : rv = vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32)
    (hlv_tail : lvL[ov.toNat]? = vs.level[ov.toNat]?)
    (hrsn_tail : ∀ k, nv.toNat ≤ k → rsL[k]? = vs.reason[k]?)
    (hrsn_prev : VarsRsnOk nv.toNat old_cv.toNat
      vs.work_stk2 vs.work_stk1 vs.values vs.level vs.reason rsL)
    (hm : (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason rsL ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m)
    (hJ_rsn : ∀ (stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat) (m' : Mem 64),
      (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m' → J_rsn () m') :
    wp Γ Q X (varsRsnSub old_cv h.level h.reason h.work_stk1 nv ov vp rv (J_rsn, ())) m := by
  have hnv_rs : nv.toNat < rsL.length := by rw [hrsn0_len]; have := hL.reason; omega
  have hov_lv : ov.toNat < lvL.length := by rw [hlvL_len]; have := hL.level; omega
  have hlv_get : lvL[ov.toNat]'hov_lv = vs.level[ov.toNat]?.getD 0#32 :=
    get_eq_tail 0#32 hov_lv hlv_tail
  have hwk_n : (vs.work_stk2[nv.toNat]?.getD 0#32).toNat = ov.toNat := by
    rw [hwk, Option.getD_some]
  let mkSt (v : BitVec 32)
      (hv : v = VarsRsnAt old_cv.toNat vs.work_stk1 vs.values vs.level vs.reason
        (vs.work_stk2[nv.toNat]?.getD 0#32).toNat) : VarsLoop2RsnSt vs nv.toNat old_cv.toNat :=
    ⟨rsL.set nv.toNat v, (List.length_set ..).trans hrsn0_len,
     hv ▸ vars_rsnOk_step hrsn_prev (by omega) rfl,
     fun k hk => by rw [List.getElem?_set_ne (by omega)]; exact hrsn_tail k (by omega)⟩
  have h7f (x : BitVec 32) : (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by wnf_omega
  unfold varsRsnSub
  refine wp_join0
    (fun m1 => m = m1 ∧ (vp = 0#8 ∨ vs.level[ov.toNat]?.getD 0#32 = 0#32 ∨
      ¬(rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32))) ?_ ?_
  · rintro _ m1 ⟨rfl, hcond⟩; rw [Blocks.get_here]
    refine wp_join0
      (fun m3 => ∃ stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat,
        (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m3)
      (fun _ m3 ⟨stR, hm3⟩ => by
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ_rsn stR m3 hm3)
      (fun J3 hJ3 => ?_)
    refine wp_join0
      (fun m2 => m = m2 ∧ (vp = 0#8 ∨ vs.level[ov.toNat]?.getD 0#32 = 0#32))
      (fun _ m2 ⟨rfl, hor⟩ => by
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        refine wp_st32 (by fperm hm) rfl hnv_rs fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        exact hJ3 m3 ⟨mkSt 0xFFFFFFFF#32 (by
          rw [hwk_n, vars_rsnAt_neg1]; rwa [← hvp_eq]), by fperm hm3⟩)
      (fun J4 hJ4 => ?_)
    c0_hfast_nogrp_nobound
    · have hvp_ne : vs.values[2 * ov.toNat]?.getD 0#8 ≠ 0#8 :=
        hvp_eq ▸ bv8_ne_zero_of_sext (by assumption)
      refine wp_ld32 (by fperm hm) (bv32_setWidth64_toNat ov) hov_lv ?_
      c0_hfast_nogrp_nobound
      · have hlv_ne : vs.level[ov.toNat]?.getD 0#32 ≠ 0#32 :=
          hlv_get ▸ bv32_ne_zero_of_lt (by assumption)
        refine wp_st32 (by fperm hm) rfl hnv_rs fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        have hnb : ¬(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) := by
          rcases hcond with h0 | h0 | h0
          · exact absurd (hvp_eq ▸ h0) hvp_ne
          · exact absurd h0 hlv_ne
          · rwa [← hrv_eq]
        exact hJ3 m3 ⟨mkSt rv (by
          rw [hwk_n, vars_rsnAt_keep hvp_ne hlv_ne hnb, ← hrv_eq]), by fperm hm3⟩
      · exact hJ4 m ⟨rfl, Or.inr (hlv_get ▸ bv32_eq_zero_of_not_lt (by assumption))⟩
    · exact hJ4 m ⟨rfl, Or.inl (bv8_eq_zero_of_sext (by assumption))⟩
  · intro J0 hJ0
    c0_hfast_nogrp_nobound
    · have hvp_ne : vs.values[2 * ov.toNat]?.getD 0#8 ≠ 0#8 :=
        hvp_eq ▸ bv8_ne_zero_of_sext (by assumption)
      refine wp_ld32 (by fperm hm) (bv32_setWidth64_toNat ov) hov_lv ?_
      c0_hfast_nogrp_nobound
      · have hlv_ne : vs.level[ov.toNat]?.getD 0#32 ≠ 0#32 :=
          hlv_get ▸ bv32_ne_zero_of_lt (by assumption)
        have hrn : vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
          hrv_eq ▸ (by assumption)
        have hrb : (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 :=
          hrv_eq ▸ (by assumption)
        let idx2 := (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32).toNat % 2 ^ 31 / 2
        refine wp_join0
          (fun m4 => ∃ stR : VarsLoop2RsnSt vs nv.toNat old_cv.toNat,
            (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆
              array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_rsn) m4)
          (fun _ m4 ⟨stR, hm4⟩ => by
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ_rsn stR m4 hm4)
          (fun J4 hJ4 => ?_)
        refine wp_join0
          (fun m4 => m = m4 ∧ ¬(idx2 < old_cv.toNat ∧
            vs.work_stk1[idx2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32))
          (fun _ m4 ⟨rfl, hno⟩ => by
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            refine wp_st32 (by fperm hm) rfl hnv_rs fun m5 hm5 => ?_
            c0_hfast_nogrp_nobound
            have hno' : ¬(((vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2) < old_cv.toNat ∧
                vs.work_stk1[(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                  0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) := by
              rwa [h7f]
            exact hJ4 m5 ⟨mkSt 0xFFFFFFFF#32 (by
              rw [hwk_n, vars_rsnAt_bin_neg1 hvp_ne hlv_ne hrn hrb hno']), by fperm hm5⟩)
          (fun J5 hJ5 => ?_)
        c0_hfast_nogrp_nobound
        · have hov2_eq : ((rv &&& 0x7FFFFFFF#32) >>> (1 : Nat)).toNat = idx2 := by
            dsimp only [idx2]; rw [hrv_eq]; wnf_omega
          have hidx2_lt : idx2 < old_cv.toNat := by
            have hlt : ((rv &&& 0x7FFFFFFF#32) >>> (1 : Nat)).toNat % 2 ^ 64 < old_cv.toNat := by
              assumption
            rw [hov2_eq, Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
          have hidx2_bd : idx2 < vs.work_stk1.length := by have := hL.work_stk1; omega
          have hwk_get : vs.work_stk1[idx2]'hidx2_bd =
              vs.work_stk1[idx2]?.getD 0xFFFFFFFF#32 := by
            rw [List.getElem?_eq_getElem hidx2_bd, Option.getD_some]
          refine wp_ld32 (by fperm hm)
            (by rw [bv32_setWidth64_toNat]; exact hov2_eq) hidx2_bd ?_
          c0_hfast_nogrp_nobound
          · have hmv : vs.work_stk1[idx2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
              rw [← hwk_get]; assumption
            have hov2_lt' : (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2 < old_cv.toNat := by rwa [h7f]
            have hmv' : vs.work_stk1[(vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
              rwa [h7f]
            refine wp_ld32 (by fperm hm)
              (by rw [bv32_setWidth64_toNat]; exact hov2_eq) hidx2_bd ?_
            c0_hfast_nogrp_nobound
            refine wp_st32 (by fperm hm) rfl hnv_rs fun m5 hm5 => ?_
            c0_hfast_nogrp_nobound
            refine hJ4 m5 ⟨mkSt _ ?_, by fperm hm5⟩
            rw [hwk_n, vars_rsnAt_bin_ok hvp_ne hlv_ne hrn hrb hov2_lt' hmv', hwk_get]
            have hidx2_eq : idx2 = (vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 &&&
                0x7FFFFFFF#32).toNat / 2 := by dsimp only [idx2]; rw [h7f]
            dsimp only [Arg.val]; rw [hidx2_eq, hrv_eq]; c0_bv_bit_grind
          · exact hJ5 m ⟨rfl, fun ⟨_, hne⟩ => hne (hwk_get ▸ (by assumption))⟩
        · have hov2_eq : ((rv &&& 0x7FFFFFFF#32) >>> (1 : Nat)).toNat = idx2 := by
            dsimp only [idx2]; rw [hrv_eq]; wnf_omega
          have hnlt : ¬ idx2 < old_cv.toNat := by
            have hlt : ¬ ((rv &&& 0x7FFFFFFF#32) >>> (1 : Nat)).toNat % 2 ^ 64 < old_cv.toNat := by
              assumption
            rw [hov2_eq, Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
          exact hJ5 m ⟨rfl, fun ⟨hlt, _⟩ => hnlt hlt⟩
      · exact hJ0 m ⟨rfl, Or.inr (Or.inr fun ⟨_, hrb⟩ => hrb (by assumption))⟩
      · exact hJ0 m ⟨rfl, Or.inr (Or.inr fun ⟨hrn, _⟩ => hrn (by assumption))⟩
      · exact hJ0 m ⟨rfl, Or.inr (Or.inl (hlv_get ▸ bv32_eq_zero_of_not_lt (by assumption)))⟩
    · exact hJ0 m ⟨rfl, Or.inl (bv8_eq_zero_of_sext (by assumption))⟩

private theorem vars_loop2_reg_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (fl1 : List (BitVec 32))
    (ov : BitVec 32) (R_hdr : Mem 64 → Prop) (m_fl : Mem 64) (J_b : Cont [i64, i64, i64])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hnv_lt : st2.nv.toNat < ncv.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk : vs.work_stk2[st2.nv.toNat]? = some ov)
    (hnv_le_ov : st2.nv.toNat ≤ ov.toNat) (hov_lt_old : ov.toNat < old_cv.toNat)
    (hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32))
    (hlen_fl1 : fl1.length = st2.mid.flagsL.length)
    (hm_fl : (array (t := i32) h.flags fl1 ⋆
      array (t := i8) h.values st2.mid.valsL ⋆ array (t := i32) h.level st2.mid.levelL ⋆
      array (t := i32) h.reason st2.mid.reasonL ⋆ array64 h.score st2.mid.scL ⋆
      array (t := i8) h.phases st2.mid.phL ⋆ array (t := i8) h.phases_target st2.mid.ptL ⋆
      array (t := i8) h.phases_best st2.mid.pbL ⋆ array (t := i8) h.walk_best st2.mid.wbL ⋆
      array (t := i32) h.q_stamp st2.mid.qsL ⋆ array (t := i32) h.q_prev st2.mid.qpL ⋆
      array (t := i32) h.q_next st2.mid.qnL ⋆ array (t := i32) h.pos st2.mid.posL ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_hdr) m_fl)
    (hJ_b : ∀ (stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat) (m' : Mem 64),
      (Mid13Mem h stB.mid ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_hdr) m' →
        J_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m') :
    wp Γ Q X
      (varsLoop2RegSub old_cv h.values h.level h.reason h.phases h.phases_target h.phases_best
        h.walk_best h.score h.q_stamp h.pos h.work_stk1 st2.nv st2.tgt_asg st2.bst_asg
        st2.n_unass ov (J_b, ())) m_fl := by
  have hnv_63 : st2.nv.toNat < 2 ^ 63 := by omega
  have hov_63 : (ov.setWidth 64).toNat < 2 ^ 63 := by rw [bv32_setWidth64_toNat]; omega
  have hnv_shl : (st2.nv <<< BitVec.signExtend 64 1#32).toNat = 2 * st2.nv.toNat :=
    shl_sext1_toNat hnv_63
  have hnv_shl1 : ((st2.nv <<< BitVec.signExtend 64 1#32) ||| 1#64).toNat = 2 * st2.nv.toNat + 1 :=
    shl_sext1_or1_toNat hnv_63
  have hov_shl : (ov.setWidth 64 <<< BitVec.signExtend 64 1#32).toNat = 2 * ov.toNat := by
    rw [shl_sext1_toNat hov_63, bv32_setWidth64_toNat]
  have hov_shl1 : ((ov.setWidth 64 <<< BitVec.signExtend 64 1#32) ||| 1#64).toNat =
      2 * ov.toNat + 1 := by rw [shl_sext1_or1_toNat hov_63, bv32_setWidth64_toNat]
  have hov_z : (ov.setWidth 64).toNat = ov.toNat := bv32_setWidth64_toNat ov
  have h20_nv : 2 * st2.nv.toNat < st2.mid.valsL.length := by rw [st2.mid.hvals, hL.values]; omega
  have h21_nv : 2 * st2.nv.toNat + 1 < st2.mid.valsL.length := by
    rw [st2.mid.hvals, hL.values]; omega
  have h20_ov : 2 * ov.toNat < st2.mid.valsL.length := by rw [st2.mid.hvals, hL.values]; omega
  have h21_ov : 2 * ov.toNat + 1 < st2.mid.valsL.length := by rw [st2.mid.hvals, hL.values]; omega
  have hnv_lv : st2.nv.toNat < st2.mid.levelL.length := by
    rw [st2.mid.hlevel]; have := hL.level; omega
  have hov_lv : ov.toNat < st2.mid.levelL.length := by rw [st2.mid.hlevel]; have := hL.level; omega
  have hov_rs : ov.toNat < st2.mid.reasonL.length := by
    rw [st2.mid.hreason]; have := hL.reason; omega
  have hnv_ph : st2.nv.toNat < st2.mid.phL.length := by rw [st2.mid.hph]; have := hL.phases; omega
  have hov_ph : ov.toNat < st2.mid.phL.length := by rw [st2.mid.hph]; have := hL.phases; omega
  have hnv_pt : st2.nv.toNat < st2.mid.ptL.length := by
    rw [st2.mid.hpt]; have := hL.phases_target; omega
  have hov_pt : ov.toNat < st2.mid.ptL.length := by
    rw [st2.mid.hpt]; have := hL.phases_target; omega
  have hnv_pb : st2.nv.toNat < st2.mid.pbL.length := by
    rw [st2.mid.hpb]; have := hL.phases_best; omega
  have hov_pb : ov.toNat < st2.mid.pbL.length := by
    rw [st2.mid.hpb]; have := hL.phases_best; omega
  have hnv_wb : st2.nv.toNat < st2.mid.wbL.length := by
    rw [st2.mid.hwb]; have := hL.walk_best; omega
  have hov_wb : ov.toNat < st2.mid.wbL.length := by rw [st2.mid.hwb]; have := hL.walk_best; omega
  have hnv_sc : st2.nv.toNat < st2.mid.scL.length := by rw [st2.mid.hsc]; have := hL.score; omega
  have hov_sc : ov.toNat < st2.mid.scL.length := by rw [st2.mid.hsc]; have := hL.score; omega
  have hnv_qs : st2.nv.toNat < st2.mid.qsL.length := by rw [st2.mid.hqs]; have := hL.q_stamp; omega
  have hov_qs : ov.toNat < st2.mid.qsL.length := by rw [st2.mid.hqs]; have := hL.q_stamp; omega
  have hnv_ps : st2.nv.toNat < st2.mid.posL.length := by rw [st2.mid.hpos]; have := hL.pos; omega
  let Rtail : Mem 64 → Prop :=
    array (t := i32) h.flags fl1 ⋆ array (t := i32) h.q_prev st2.mid.qpL ⋆
    array (t := i32) h.q_next st2.mid.qnL ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_hdr
  let Rtail7 : Mem 64 → Prop :=
    array (t := i32) h.pos st2.mid.posL ⋆ array (t := i32) h.q_stamp st2.mid.qsL ⋆
    array64 h.score st2.mid.scL ⋆ array (t := i8) h.walk_best st2.mid.wbL ⋆
    array (t := i8) h.phases_best st2.mid.pbL ⋆ array (t := i8) h.phases_target st2.mid.ptL ⋆
    array (t := i8) h.phases st2.mid.phL ⋆ Rtail
  have hm0 : (array (t := i8) h.values st2.mid.valsL ⋆
      (array (t := i32) h.level st2.mid.levelL ⋆ array (t := i32) h.reason st2.mid.reasonL ⋆
        Rtail7)) m_fl := by fperm [Rtail7, Rtail] hm_fl
  unfold varsLoop2RegSub
  c0_hfast_nogrp_nobound
  refine wp_ld8 hm0 hov_shl h20_ov ?_; c0_hfast_nogrp_nobound
  refine wp_ld8 hm0 hov_shl1 h21_ov ?_; c0_hfast_nogrp_nobound
  refine wp_st8 hm0 hnv_shl h20_nv fun m_v0 hm_v0 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8 hm_v0 hnv_shl1 (by rw [List.length_set]; exact h21_nv) fun m_v1 hm_v1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_join_group (ts := [i64]) (fun _ m1 => m_v1 = m1)
    (fun _ ⟨n_un', ⟨⟩⟩ m1 hm1 => ?_)
    (fun _ hJ => by c0_hfast_nogrp_nobound <;> exact hJ _ m_v1 rfl)
  subst hm1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  let vL0 := st2.mid.valsL.set (2 * st2.nv.toNat) (st2.mid.valsL[2 * ov.toNat]'h20_ov)
  let vL1 := vL0.set (2 * st2.nv.toNat + 1) (st2.mid.valsL[2 * ov.toNat + 1]'h21_ov)
  have hm_lv0 : (array (t := i32) h.level st2.mid.levelL ⋆
      (array (t := i32) h.reason st2.mid.reasonL ⋆ array (t := i8) h.values vL1 ⋆ Rtail7))
      m_v1 := by
    fperm hm_v1
  refine wp_ld32 hm_lv0 hov_z hov_lv ?_
  refine wp_st32 hm_lv0 rfl hnv_lv fun m_lv hm_lv => ?_; c0_hfast_nogrp_nobound
  let lvL := st2.mid.levelL.set st2.nv.toNat (st2.mid.levelL[ov.toNat]'hov_lv)
  have hm_rs0 : (array (t := i32) h.reason st2.mid.reasonL ⋆
      (array (t := i32) h.level lvL ⋆ array (t := i8) h.values vL1 ⋆ Rtail7)) m_lv := by
    fperm hm_lv
  refine wp_ld32 hm_rs0 hov_z hov_rs ?_; c0_hfast_nogrp_nobound
  have hvp_get : st2.mid.valsL[2 * ov.toNat]'h20_ov = vs.values[2 * ov.toNat]?.getD 0#8 :=
    get_eq_tail 0#8 h20_ov (st2.htail_vals _ (by omega))
  have hvn_get : st2.mid.valsL[2 * ov.toNat + 1]'h21_ov = vs.values[2 * ov.toNat + 1]?.getD 0#8 :=
    get_eq_tail 0#8 h21_ov (st2.htail_vals _ (by omega))
  have hlv_get : st2.mid.levelL[ov.toNat]'hov_lv = vs.level[ov.toNat]?.getD 0#32 :=
    get_eq_tail 0#32 hov_lv (st2.htail_lvl _ hnv_le_ov)
  have hrv_get : st2.mid.reasonL[ov.toNat]'hov_rs = vs.reason[ov.toNat]?.getD 0xFFFFFFFF#32 :=
    get_eq_tail 0xFFFFFFFF#32 hov_rs (st2.htail_rsn _ hnv_le_ov)
  have hlv_tail : lvL[ov.toNat]? = vs.level[ov.toNat]? := by
    dsimp only [lvL]; by_cases heq : st2.nv.toNat = ov.toNat
    · have hov_orig : ov.toNat < vs.level.length := by have := hL.level; omega
      rw [heq, List.getElem?_set_self hov_lv, hlv_get, List.getElem?_eq_getElem hov_orig,
        Option.getD_some]
    · rw [List.getElem?_set_ne heq]; exact st2.htail_lvl _ hnv_le_ov
  let R_postRsn : Mem 64 → Prop :=
    array (t := i8) h.values vL1 ⋆ array (t := i32) h.flags fl1 ⋆
    array (t := i32) h.q_prev st2.mid.qpL ⋆ array (t := i32) h.q_next st2.mid.qnL ⋆
    array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_hdr
  refine wp_join0 (fun mR => ∃ stR : VarsLoop2RsnSt vs st2.nv.toNat old_cv.toNat,
    ((array (t := i32) h.pos st2.mid.posL ⋆ array (t := i32) h.q_stamp st2.mid.qsL ⋆
      array64 h.score st2.mid.scL ⋆ array (t := i8) h.walk_best st2.mid.wbL ⋆
      array (t := i8) h.phases_best st2.mid.pbL ⋆ array (t := i8) h.phases_target st2.mid.ptL ⋆
      array (t := i8) h.phases st2.mid.phL) ⋆
      (array (t := i32) h.level lvL ⋆ array (t := i32) h.reason stR.rsnL ⋆ R_postRsn)) mR) ?_ ?_
  · rintro _ mR ⟨stR, hmR⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_ld8 (sep_peel_r hmR) hov_z hov_ph ?_
    refine wp_st8_s hmR rfl hnv_ph fun m_ph hm_ph => ?_; c0_hfast_nogrp_nobound
    refine wp_ld8 (sep_peel_r hm_ph) hov_z hov_pt ?_; c0_hfast_nogrp_nobound
    refine wp_ld8 (by fperm hm_ph) hov_z hov_pb ?_; c0_hfast_nogrp_nobound
    refine wp_st8_s hm_ph rfl hnv_pt fun m_pt hm_pt => ?_; c0_hfast_nogrp_nobound
    refine wp_st8_s hm_pt rfl hnv_pb fun m_pb hm_pb => ?_; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64]) (fun _ m2 => m_pb = m2)
      (fun _ ⟨tgt', ⟨⟩⟩ m2 hm2 => ?_)
      (fun _ hJ => by c0_hfast_nogrp_nobound <;> exact hJ _ m_pb rfl)
    subst hm2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64]) (fun _ m3 => m_pb = m3)
      (fun _ ⟨bst', ⟨⟩⟩ m3 hm3 => ?_)
      (fun _ hJ => by c0_hfast_nogrp_nobound <;> exact hJ _ m_pb rfl)
    subst hm3; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_ld8 (sep_peel_r hm_pb) hov_z hov_wb ?_
    refine wp_st8_s hm_pb rfl hnv_wb fun m_wb hm_wb => ?_; c0_hfast_nogrp_nobound
    refine wp_ld64 (sep_peel_r hm_wb) hov_z hov_sc ?_
    refine wp_st64_s hm_wb rfl hnv_sc fun m_sc hm_sc => ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (sep_peel_r hm_sc) hov_z hov_qs ?_
    refine wp_st32_s hm_sc rfl hnv_qs fun m_qs hm_qs => ?_; c0_hfast_nogrp_nobound
    refine wp_st32 hm_qs rfl hnv_ps fun m_ps hm_ps => ?_; c0_hfast_nogrp_nobound
    let stB := vars_loop2_reg_body (vL0 := vL0) (vL1 := vL1) (lvL := lvL)
      (phL := st2.mid.phL.set st2.nv.toNat (st2.mid.phL[ov.toNat]'hov_ph))
      (ptL := st2.mid.ptL.set st2.nv.toNat (st2.mid.ptL[ov.toNat]'hov_pt))
      (pbL := st2.mid.pbL.set st2.nv.toNat (st2.mid.pbL[ov.toNat]'hov_pb))
      (wbL := st2.mid.wbL.set st2.nv.toNat (st2.mid.wbL[ov.toNat]'hov_wb))
      (scL := st2.mid.scL.set st2.nv.toNat (st2.mid.scL[ov.toNat]'hov_sc))
      (qsL := st2.mid.qsL.set st2.nv.toNat (st2.mid.qsL[ov.toNat]'hov_qs))
      (qpL := st2.mid.qpL) (qnL := st2.mid.qnL)
      (psL := st2.mid.posL.set st2.nv.toNat 0xFFFFFFFF#32)
      st2 stR tgt' bst' n_un' hwk (by dsimp only [vL0]; rw [hvp_get])
      (by dsimp only [vL1]; rw [hvn_get]) hfl1_eq (by dsimp only [lvL]; rw [hlv_get])
      (by rw [get_eq_tail 0#8 hov_ph (st2.htail_ph _ hnv_le_ov)])
      (by rw [get_eq_tail 0#8 hov_pt (st2.htail_pt _ hnv_le_ov)])
      (by rw [get_eq_tail 0#8 hov_pb (st2.htail_pb _ hnv_le_ov)])
      (by rw [get_eq_tail 0#8 hov_wb (st2.htail_wb _ hnv_le_ov)])
      (by rw [get_eq_tail 0#64 hov_sc (st2.htail_sc _ hnv_le_ov)])
      (by rw [get_eq_tail 0#32 hov_qs (st2.htail_qs _ hnv_le_ov)])
      (List.length_set ..) (List.length_set ..) hlen_fl1 (List.length_set ..)
      (List.length_set ..) (List.length_set ..) (List.length_set ..) (List.length_set ..)
      (List.length_set ..) (List.length_set ..) rfl rfl (List.length_set ..)
      h20_nv (by rw [List.length_set]; exact h21_nv) hnv_lv
      (by rw [hL.values]; omega) (by rw [hL.values]; omega) (by have := hL.level; omega)
    exact hJ_b stB m_ps (by fperm [Mid13Mem, R_postRsn] hm_ps)
  · intro J_rsn hJ_rsn
    refine vars_loopA_reg_rsn_wp Γ Q X h vs lvL st2.mid.reasonL _ st2.nv old_cv ov _ _ m_lv J_rsn
      _hmax_bd' hold_le hL st2.mid.hreason ((List.length_set ..).trans st2.mid.hlevel) hwk hnv_le_ov
      hov_lt_old hvp_get hrv_get hlv_tail st2.htail_rsn st2.hrsn
      (by fperm [Rtail7, Rtail] hm_rs0) fun stR m' hm' =>
      hJ_rsn m' ⟨stR, by fperm [R_postRsn, Rtail7, Rtail] hm'⟩

private theorem vars_loop3_step_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat) (R_hdr : Mem 64 → Prop) (m3 : Mem 64)
    (J3 : Cont [i64])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hv_lt : st3.v.toNat < old_cv.toNat)
    (hm3 : (Mid13Mem h st3.mid ⋆ R_hdr) m3)
    (hJ3 : ∀ (st3' : VarsLoop3St vs ncv.toNat old_cv.toNat) (m' : Mem 64),
      st3'.v = st3.v + 1#64 →
      old_cv.toNat - st3'.v.toNat < old_cv.toNat - st3.v.toNat →
      (Mid13Mem h st3'.mid ⋆ R_hdr) m' → J3 (st3'.v, ()) m') :
    wp Γ Q X
      (varsLoop3StepSub h.values h.flags h.level h.reason h.phases h.phases_target
        h.phases_best h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos (J3, ()) st3.v) m3 := by
  have hv_63 : st3.v.toNat < 2 ^ 63 := by omega
  have hv_shl : (st3.v <<< BitVec.signExtend 64 1#32).toNat = 2 * st3.v.toNat :=
    shl_sext1_toNat hv_63
  have hv_shl1 : ((st3.v <<< BitVec.signExtend 64 1#32) ||| 1#64).toNat = 2 * st3.v.toNat + 1 :=
    shl_sext1_or1_toNat hv_63
  have hv_v0 : 2 * st3.v.toNat < st3.mid.valsL.length := by rw [st3.mid.hvals, hL.values]; omega
  have hv_v1 : 2 * st3.v.toNat + 1 < st3.mid.valsL.length := by rw [st3.mid.hvals, hL.values]; omega
  have hv_fl : st3.v.toNat < st3.mid.flagsL.length := by
    rw [st3.mid.hflags]; have := hL.flags; omega
  have hv_lv : st3.v.toNat < st3.mid.levelL.length := by
    rw [st3.mid.hlevel]; have := hL.level; omega
  have hv_rs : st3.v.toNat < st3.mid.reasonL.length := by
    rw [st3.mid.hreason]; have := hL.reason; omega
  have hv_sc : st3.v.toNat < st3.mid.scL.length := by rw [st3.mid.hsc]; have := hL.score; omega
  have hv_ph : st3.v.toNat < st3.mid.phL.length := by rw [st3.mid.hph]; have := hL.phases; omega
  have hv_pt : st3.v.toNat < st3.mid.ptL.length := by
    rw [st3.mid.hpt]; have := hL.phases_target; omega
  have hv_pb : st3.v.toNat < st3.mid.pbL.length := by
    rw [st3.mid.hpb]; have := hL.phases_best; omega
  have hv_wb : st3.v.toNat < st3.mid.wbL.length := by rw [st3.mid.hwb]; have := hL.walk_best; omega
  have hv_qs : st3.v.toNat < st3.mid.qsL.length := by rw [st3.mid.hqs]; have := hL.q_stamp; omega
  have hv_qp : st3.v.toNat < st3.mid.qpL.length := by rw [st3.mid.hqp]; have := hL.q_prev; omega
  have hv_qn : st3.v.toNat < st3.mid.qnL.length := by rw [st3.mid.hqn]; have := hL.q_next; omega
  have hv_ps : st3.v.toNat < st3.mid.posL.length := by rw [st3.mid.hpos]; have := hL.pos; omega
  have hv1_eq : (st3.v + 1#64).toNat = st3.v.toNat + 1 := Common.bv64_add1_toNat (by omega)
  dsimp only [Mid13Mem] at hm3
  unfold varsLoop3StepSub
  c0_hfast_nogrp_nobound
  refine wp_st8 (sep_peel_r hm3) hv_shl hv_v0 fun m0 hm0 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8 hm0 hv_shl1 (by rw [List.length_set]; exact hv_v1) fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_st32_s (sep_push_r hm1) rfl hv_fl fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm2 rfl hv_lv fun m3 hm3 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm3 rfl hv_rs fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
  refine wp_st64_s hm4 rfl hv_sc fun m5 hm5 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm5 rfl hv_ph fun m6 hm6 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm6 rfl hv_pt fun m7 hm7 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm7 rfl hv_pb fun m8 hm8 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm8 rfl hv_wb fun m9 hm9 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm9 rfl hv_qs fun m10 hm10 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm10 rfl hv_qp fun m11 hm11 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm11 rfl hv_qn fun m12 hm12 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32 hm12 rfl hv_ps fun m13 hm13 => ?_; c0_hfast_nogrp_nobound
  let st3' := vars_loop3_step
    (fl1 := st3.mid.flagsL.set st3.v.toNat 0#32)
    (sc1 := st3.mid.scL.set st3.v.toNat 0#64)
    (ph1 := st3.mid.phL.set st3.v.toNat 0#8)
    (pt1 := st3.mid.ptL.set st3.v.toNat 0#8)
    (pb1 := st3.mid.pbL.set st3.v.toNat 0#8)
    (wb1 := st3.mid.wbL.set st3.v.toNat 1#8)
    (qs1 := st3.mid.qsL.set st3.v.toNat 0#32)
    (qp1 := st3.mid.qpL.set st3.v.toNat 0xFFFFFFFF#32)
    (qn1 := st3.mid.qnL.set st3.v.toNat 0xFFFFFFFF#32)
    (ps1 := st3.mid.posL.set st3.v.toNat 0xFFFFFFFF#32)
    st3 hv_lt (by omega) rfl rfl rfl rfl
    (List.length_set ..) (List.length_set ..) (List.length_set ..) (List.length_set ..)
    (List.length_set ..) (List.length_set ..) (List.length_set ..) (List.length_set ..)
    (List.length_set ..) (List.length_set ..) (List.length_set ..) (List.length_set ..)
    (List.length_set ..) (List.length_set ..)
  exact hJ3 st3' m13 rfl (by dsimp only [st3', vars_loop3_step]; rw [hv1_eq]; omega)
    (by fperm [Mid13Mem] hm13)

private theorem vars_loop3_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (mid0 : VarsMidSt vs) (ncv old_cv : BitVec 64)
    (R_hdr : Mem 64 → Prop) (m0 : Mem 64) (k_exit : Expr Val Cont [])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hvl0 : VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level mid0.valsL mid0.levelL)
    (hrsn0 : VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
      vs.reason mid0.reasonL)
    (hm0 : (Mid13Mem h mid0 ⋆ R_hdr) m0)
    (hExit : ∀ (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat) (m' : Mem 64),
      ¬ st3.v.toNat < old_cv.toNat → (Mid13Mem h st3.mid ⋆ R_hdr) m' → wp Γ Q X k_exit m') :
    wp Γ Q X
      (varsLoop3Sub old_cv ncv h.values h.flags h.level h.reason h.phases h.phases_target
        h.phases_best h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos k_exit) m0 := by
  unfold varsLoop3Sub
  refine wp_while_state1 (fun v : BitVec 64 => v) (fun v => old_cv.toNat - v.toNat)
    (fun v m3 => ∃ st3 : VarsLoop3St vs ncv.toNat old_cv.toNat, st3.v = v ∧
      (Mid13Mem h st3.mid ⋆ R_hdr) m3)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ ncv m0 ⟨⟨ncv, mid0, Nat.le_refl _, hncv_le, hvl0, hrsn0⟩, rfl, hm0⟩)
    (fun J3 v m3 ⟨st3, hv_eq, hm3⟩ hRec => ?_)
  subst hv_eq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · exact vars_loop3_step_wp Γ Q X h vs st3 R_hdr m3 J3 _hmax_bd' hold_le hL hc hm3
      fun st3' m' _ hdec hm' => hRec st3'.v m' hdec ⟨st3', rfl, hm'⟩
  · exact hExit st3 m3 hc hm3

private theorem vars_fdec_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (hp old_cv ncv : BitVec 64)
    (fd1 trlL tposL : List (BitVec 32)) (R_fd : Mem 64 → Prop) (mT : Mem 64) (J_cl : Cont [])
    (hne0 : h.cur_level ≠ 0#64) (hmax_bd32 : h.max_vars.toNat < 2 ^ 31)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs) (hfd1_eq : fd1 = vs.frame_dec.set 0 0xFFFFFFFF#32)
    (hlen_fd : fd1.length = vs.frame_dec.length)
    (htrl_len : trlL.length = vs.trail.length) (htpos_len : tposL.length = vs.trail_pos.length)
    (hpos2 : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
      let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
      dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (htrl_ok : ∀ i < h.trail_end.toNat,
      let tl := (vs.trail[i]?.getD 0#32).toNat
      let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      trlL[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧ ((∀ j, i < j → j < h.trail_end.toNat →
        (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
        (tposL[mv]?.getD 0#32).toNat = i))
    (hmT : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.frame_dec fd1 ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_fd) mT)
    (hJ_cl : ∀ (st : VarsCurLvlOut h ncv vs) (m' : Mem 64),
      st.trlL = trlL → st.tposL = tposL →
      (Eq ({ h with trail_end := st.trl_end', propagated := st.prop' }.toBytes.At hp) ⋆
        array (t := i32) h.frame_dec st.fdecL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_fd) m' → J_cl () m') :
    wp Γ Q X (varsFdecLoopSub hp h.frame_dec h.work_stk1 (J_cl, ())) mT := by
  unfold varsFdecLoopSub
  refine wp_while_state1 (fun li : BitVec 64 => li) (fun li => h.cur_level.toNat + 1 - li.toNat)
    (fun li mF => ∃ stF : VarsFdecSt fd1 vs.work_stk1 h.cur_level.toNat, stF.li = li ∧
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.frame_dec stF.fdecL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_fd) mF)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 1#64 mT ⟨⟨1#64, fd1, by decide, by change 1 ≤ _; omega, rfl, fun _ _ => rfl,
        fun _ _ h2 => absurd h2 (by change ¬ _ < 1; omega)⟩, rfl, hmT⟩)
    (fun _ li mF ⟨stF, hli_eq, hmF⟩ hRec => ?_)
  subst hli_eq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_cur_level h) (by fperm hmF) ?_
  c0_hfast_nogrp_nobound
  · have hli_le : stF.li.toNat ≤ h.cur_level.toNat := hc
    have hli_fd : stF.li.toNat < stF.fdecL.length := by
      rw [stF.hfdec, hlen_fd]; have := hL.frame_dec; omega
    have hfd1_ne : fd1[stF.li.toNat]? = vs.frame_dec[stF.li.toNat]? :=
      (congrArg (fun l => l[stF.li.toNat]?) hfd1_eq).trans
        (List.getElem?_set_ne (by have := stF.hli; omega))
    have hdl_eq : stF.fdecL[stF.li.toNat]'hli_fd = vs.frame_dec[stF.li.toNat]?.getD 0#32 :=
      get_eq_tail 0#32 hli_fd ((stF.htail stF.li.toNat (Nat.le_refl _)).trans hfd1_ne)
    obtain ⟨hpre1, hpre2⟩ := hpos2 stF.li.toNat stF.hli hli_le
    let dl := stF.fdecL[stF.li.toNat]'hli_fd
    have hwk_s : dl.toNat / 2 < vs.work_stk1.length := by
      dsimp only [dl]; rw [hdl_eq]; have := hL.work_stk1; omega
    have hmv_s : vs.work_stk1[dl.toNat / 2]'hwk_s =
        vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
      have hidx : dl.toNat / 2 = (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2 := by
        dsimp only [dl]; rw [hdl_eq]
      rw [← (List.getElem?_eq_getElem hwk_s).symm.trans
        (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
    refine wp_ld32 (by fperm hmF) rfl hli_fd ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hmF) (by rw [bv32_setWidth64_toNat, bv32_shr1_toNat]) hwk_s ?_
    c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmF) rfl hli_fd fun m_fd hm_fd => ?_; c0_hfast_nogrp_nobound
    have hli1_eq : (stF.li + 1#64).toNat = stF.li.toNat + 1 := Common.bv64_add1_toNat (by omega)
    let ml := BitVec.ofNat 32
      (2 * (vs.work_stk1[(vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat + (vs.frame_dec[stF.li.toNat]?.getD 0#32).toNat % 2)
    have hmv_bd : (vs.work_stk1[dl.toNat / 2]'hwk_s).toNat < 2 ^ 31 := by
      rw [hmv_s]
      exact Nat.lt_of_lt_of_le hpre2
        (Nat.le_trans hncv_le (Nat.le_trans hold_le (Nat.le_of_lt hmax_bd32)))
    have hml_eq : (vs.work_stk1[dl.toNat / 2]'hwk_s <<< (1 : Nat)) ||| (dl &&& 1#32) = ml := by
      dsimp only [ml, dl]; rw [vars_bv32_remap_eq _ _ hmv_bd, hmv_s, hdl_eq]
    have hm_fd' : (array (t := i32) h.frame_dec (stF.fdecL.set stF.li.toNat ml) ⋆
        (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_fd))) m_fd := by
      rw [← hml_eq]; exact hm_fd
    refine hRec (stF.li + 1#64) m_fd (by rw [hli1_eq]; omega)
      ⟨⟨stF.li + 1#64, stF.fdecL.set stF.li.toNat ml, by rw [hli1_eq]; omega,
        by rw [hli1_eq]; omega, (List.length_set ..).trans stF.hfdec,
        fun k hk => by
          rw [hli1_eq] at hk; rw [List.getElem?_set_ne (by omega)]; exact stF.htail k (by omega),
        by rw [hli1_eq]
           exact vars_fdec_step hli_fd (by dsimp only [ml]; rw [hfd1_ne]) stF.hok⟩,
       rfl, by fperm hm_fd'⟩
  · have hli_gt : h.cur_level.toNat + 1 ≤ stF.li.toNat := by omega
    have hfd_ok : FrameDecOk { h with cur_vars := ncv } stF.fdecL := by
      intro L hL1 hL2; dsimp only at hL2; have hfd1_L : fd1[L]? = vs.frame_dec[L]? :=
        (congrArg (fun l => l[L]?) hfd1_eq).trans (List.getElem?_set_ne (by omega))
      have h1 := stF.hok L hL1 (by omega); dsimp only at h1; rw [hfd1_L] at h1
      have hmvl := (hpos2 L hL1 hL2).2
      rw [h1, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change _ < 2 * ncv.toNat; omega
    have hfd_remap : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dl := (vs.frame_dec[L]?.getD 0#32).toNat
        let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
        stF.fdecL[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2)) := by
      intro L h1 h2; have hfd1_L : fd1[L]? = vs.frame_dec[L]? :=
        (congrArg (fun l => l[L]?) hfd1_eq).trans (List.getElem?_set_ne (by omega))
      have h_ := stF.hok L h1 (by omega); dsimp only at h_ ⊢; rwa [hfd1_L] at h_
    exact hJ_cl ⟨trlL, tposL, stF.fdecL, h.trail_end, h.propagated, htrl_len, htpos_len,
      stF.hfdec.trans hlen_fd, by simp [hne0], by simp [hne0], fun he => absurd he hne0,
      hfd_ok, fun _ => ⟨htrl_ok, hfd_remap⟩⟩ mF rfl rfl (by simpa [hne0] using hmF)

private theorem vars_trail_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (hp old_cv ncv : BitVec 64)
    (R_tr : Mem 64 → Prop) (m0 : Mem 64) (k_exit : Expr Val Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hL : VarsArrLens h vs)
    (hpos1 : ∀ i < h.trail_end.toNat,
      let v := (vs.trail[i]?.getD 0#32).toNat / 2
      v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm0 : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
      array (t := i32) h.trail_pos vs.trail_pos ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_tr) m0)
    (hExit : ∀ (stT : VarsTrailSt vs.trail vs.trail_pos vs.work_stk1 h.trail_end.toNat ncv.toNat)
        (mT : Mem 64),
      ¬ stT.ti.toNat < h.trail_end.toNat →
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail stT.trlL ⋆
        array (t := i32) h.trail_pos stT.tposL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_tr) mT →
      wp Γ Q X k_exit mT) :
    wp Γ Q X (varsTrailSliceSub hp h.work_stk1 h.trail h.trail_pos k_exit) m0 := by
  unfold varsTrailSliceSub
  refine wp_while_state1 (fun ti : BitVec 64 => ti) (fun ti => h.trail_end.toNat - ti.toNat)
    (fun ti mT =>
      ∃ stT : VarsTrailSt vs.trail vs.trail_pos vs.work_stk1 h.trail_end.toNat ncv.toNat,
      stT.ti = ti ∧
      (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail stT.trlL ⋆
        array (t := i32) h.trail_pos stT.tposL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_tr) mT)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ 0#64 m0 ⟨⟨0#64, vs.trail, vs.trail_pos, Nat.zero_le _, rfl, rfl, fun _ _ => rfl,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, rfl, hm0⟩)
    (fun _ ti mT ⟨stT, hti_eq, hmT⟩ hRec => ?_)
  subst hti_eq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail_end h) (by fperm hmT) ?_
  c0_hfast_nogrp_nobound
  · have hti_lt : stT.ti.toNat < h.trail_end.toNat := hc
    have hti_trl : stT.ti.toNat < stT.trlL.length := by
      rw [stT.htrl]; have := hL.trail; omega
    have htl_eq : stT.trlL[stT.ti.toNat]'hti_trl = vs.trail[stT.ti.toNat]?.getD 0#32 :=
      get_eq_tail 0#32 hti_trl (stT.htail stT.ti.toNat (Nat.le_refl _))
    have hpre := hpos1 stT.ti.toNat hti_lt
    let tl := stT.trlL[stT.ti.toNat]'hti_trl
    have hwk_s : tl.toNat / 2 < vs.work_stk1.length := by
      dsimp only [tl]; rw [htl_eq]; have := hL.work_stk1; omega
    have hmv_s : vs.work_stk1[tl.toNat / 2]'hwk_s =
        vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
      have hidx : tl.toNat / 2 = (vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2 := by
        dsimp only [tl]; rw [htl_eq]
      rw [← (List.getElem?_eq_getElem hwk_s).symm.trans
        (congrArg (fun k => vs.work_stk1[k]?) hidx), Option.getD_some]
    let mv := vs.work_stk1[tl.toNat / 2]'hwk_s
    have hmv_tp : mv.toNat < stT.tposL.length := by
      dsimp only [mv]; rw [stT.htpos, hmv_s]; have := hL.trail_pos; have := hpre.2; omega
    refine wp_ld32 (by fperm hmT) rfl hti_trl ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hmT) (by rw [bv32_setWidth64_toNat, bv32_shr1_toNat]) hwk_s ?_
    c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hmT) rfl hti_trl fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32 (by fperm hm1) (bv32_setWidth64_toNat mv) hmv_tp fun m2 hm2 => ?_
    c0_hfast_nogrp_nobound
    have hti1_eq : (stT.ti + 1#64).toNat = stT.ti.toNat + 1 := Common.bv64_add1_toNat (by omega)
    let ml := BitVec.ofNat 32
      (2 * (vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat + (vs.trail[stT.ti.toNat]?.getD 0#32).toNat % 2)
    have hmv_bd : mv.toNat < 2 ^ 31 := by
      dsimp only [mv]; rw [hmv_s]
      exact Nat.lt_of_lt_of_le hpre.2
        (Nat.le_trans hncv_le (Nat.le_trans hold_le (Nat.le_of_lt hmax_bd32)))
    have hml_eq : (mv <<< (1 : Nat)) ||| (tl &&& 1#32) = ml := by
      rw [vars_bv32_remap_eq _ _ hmv_bd]; dsimp only [ml, mv, tl]; rw [hmv_s, htl_eq]
    have hm2' : (array (t := i32) h.trail_pos (stT.tposL.set mv.toNat (stT.ti.setWidth 32)) ⋆
        (array (t := i32) h.trail (stT.trlL.set stT.ti.toNat ml) ⋆
          (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_tr)))) m2 := by
      rw [← hml_eq]; exact hm2
    refine hRec (stT.ti + 1#64) m2 (by rw [hti1_eq]; omega)
      ⟨⟨stT.ti + 1#64, stT.trlL.set stT.ti.toNat ml, stT.tposL.set mv.toNat (stT.ti.setWidth 32),
        by rw [hti1_eq]; omega, (List.length_set ..).trans stT.htrl,
        (List.length_set ..).trans stT.htpos,
        fun k hk => by
          rw [hti1_eq] at hk; rw [List.getElem?_set_ne (by omega)]; exact stT.htail k (by omega),
        by rw [hti1_eq]; dsimp only [mv]; rw [hmv_s]
           exact vars_trail_step
             (mv := vs.work_stk1[(vs.trail[stT.ti.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
             hti_trl (by rw [stT.htpos]; have := hL.trail_pos; have := hpre.2; omega)
             (by omega) rfl rfl stT.hok⟩,
       rfl, by fperm hm2'⟩
  · exact hExit stT mT hc hmT

private theorem vars_cur_lvl_pos_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) (hp old_cv ncv : BitVec 64)
    (fd1 : List (BitVec 32)) (R_cl : Mem 64 → Prop) (m0 : Mem 64) (J_cl : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat) (hpos : 0 < h.cur_level.toNat)
    (hL : VarsArrLens h vs) (hfd1_eq : fd1 = vs.frame_dec.set 0 0xFFFFFFFF#32)
    (hlen_fd : fd1.length = vs.frame_dec.length)
    (hpos_pre : (∀ i < h.trail_end.toNat,
        let v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm0 : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
      array (t := i32) h.trail_pos vs.trail_pos ⋆ array (t := i32) h.frame_dec fd1 ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m0)
    (hJ_cl : ∀ (st : VarsCurLvlOut h ncv vs) (m' : Mem 64),
      (Eq ({ h with trail_end := st.trl_end', propagated := st.prop' }.toBytes.At hp) ⋆
        array (t := i32) h.trail st.trlL ⋆ array (t := i32) h.trail_pos st.tposL ⋆
        array (t := i32) h.frame_dec st.fdecL ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R_cl) m' → J_cl () m') :
    wp Γ Q X (varsCurLvlPosSub hp h.frame_dec h.work_stk1 (J_cl, ())) m0 := by
  have hne0 : h.cur_level ≠ 0#64 := fun he => by rw [he] at hpos; simp at hpos
  unfold varsCurLvlPosSub
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail h) (by fperm hm0) ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_trail_pos h) (by fperm hm0) ?_
  c0_hfast_nogrp_nobound
  refine vars_trail_loop_wp Γ Q X h vs hp old_cv ncv _ m0 _
    hmax_bd32 hold_le hncv_le htrl_le hL hpos_pre.1 (by fperm hm0) fun stT mT hc hmT => ?_
  have hti_eq : stT.ti.toNat = h.trail_end.toNat := by have := stT.hti; omega
  exact vars_fdec_loop_wp Γ Q X h vs hp old_cv ncv fd1 stT.trlL stT.tposL _ mT
    J_cl hne0 hmax_bd32 hold_le hncv_le hlvl_le hL hfd1_eq hlen_fd stT.htrl stT.htpos
    hpos_pre.2 (fun i hi => by
      have hti_lt : i < stT.ti.toNat := by omega
      exact ⟨(stT.hok i hti_lt).1, fun huniq => (stT.hok i hti_lt).2 fun j hj1 hj2 =>
        huniq j hj1 (by omega)⟩)
    (by fperm hmT) fun st m' htr htp hm' => by
      rw [← htr, ← htp] at hm'; exact hJ_cl st m' (by fperm hm')

private theorem vars_swp_step_wp (Γ : Env) (Q : Post []) (X : XPost)
    (old_cv ncv swp_p : BitVec 64) (sq si ovs : BitVec 32) (lim : Nat) (h : FullHdr)
    (sched0 schedL wk1L flL : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m1 : Mem 64)
    (Js3 : Cont [i32]) (_hmax_bd32 : h.max_vars.toNat < 2 ^ 31)
    (hsq_le : sq.toNat ≤ si.toNat) (hsi_lt : si.toNat < lim) (hlim_le : lim ≤ h.max_vars.toNat + 1)
    (hlen : schedL.length = sched0.length)
    (hsch_len : sched0.length = 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8))
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hm1 : (array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
      array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m1)
    (hJs3 : ∀ sqo m3, (sqo.toNat ≤ si.toNat + 1 ∧ ∃ sc3, sc3.length = sched0.length ∧
      (array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc3 ⋆
        array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m3) → Js3 (sqo, ()) m3) :
    wp Γ Q X (varsSwpStepSub old_cv ncv h.flags h.work_stk1 swp_p sq ovs (Js3, ())) m1 := by
  unfold varsSwpStepSub
  c0_hfast_nogrp_nobound
  · have hov_lt : ovs.toNat < old_cv.toNat := by have := ovs.isLt; omega
    have hov_wk : ovs.toNat < wk1L.length := by omega
    refine wp_ld32 (by fperm hm1) (bv32_setWidth64_toNat ovs) hov_wk ?_; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i32])
      (fun ⟨sq4, ⟨⟩⟩ m4 => sq4.toNat ≤ si.toNat + 1 ∧ ∃ sc4, sc4.length = sched0.length ∧
        (array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc4 ⋆
          array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m4)
      (fun _ ⟨sq4, ⟨⟩⟩ m4 ⟨hsq4, sc4, hl4, hm4⟩ => by
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJs3 sq4 m4 ⟨hsq4, sc4, hl4, hm4⟩)
      (fun J4 hJ4 => ?_)
    c0_hfast_nogrp_nobound
    · have hnvs_lt : (wk1L[ovs.toNat]'hov_wk).toNat < ncv.toNat := by
        have := (wk1L[ovs.toNat]'hov_wk).isLt; omega
      have hnvs_fl : (wk1L[ovs.toNat]'hov_wk).toNat < flL.length := by omega
      refine wp_ld32 (by fperm hm1) (bv32_setWidth64_toNat _) hnvs_fl ?_
      c0_hfast_nogrp_nobound
      · have hsq_sc : sq.toNat < schedL.length := by rw [hlen, hsch_len]; omega
        refine wp_st32 (by fperm hm1) (bv32_setWidth64_toNat sq) hsq_sc fun m_sc hm_sc => ?_
        c0_hfast_nogrp_nobound
        exact hJ4 (sq + 1#32, ()) m_sc
          ⟨by rw [Common.bv32_add1_toNat (by omega)]; omega, _,
           (List.length_set ..).trans hlen, by fperm hm_sc⟩
      · exact hJ4 (sq, ()) m1 ⟨by omega, schedL, hlen, hm1⟩
    · exact hJ4 (sq, ()) m1 ⟨by omega, schedL, hlen, hm1⟩
    · exact hJ4 (sq, ()) m1 ⟨by omega, schedL, hlen, hm1⟩
  · exact hJs3 sq m1 ⟨by omega, schedL, hlen, hm1⟩

private theorem vars_swp_loop_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv ncv swp_p : BitVec 64) (slen : BitVec 32) (h h_cl2 : FullHdr)
    (guL flL sched0 wk1L : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m0 : Mem 64)
    (J_swp : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hgu : 64 ≤ guL.length)
    (hsch_len : sched0.length = 2 * ((4 * (h.max_vars.toNat + 1) + 7) / 8))
    (_hcap_ge : h.max_vars.toNat + 1 ≤ sched0.length)
    (h_mv : h_cl2.max_vars = h.max_vars)
    (hm_sch : (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
      array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sched0 ⋆
      array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m0)
    (hOut : ∀ (gu' schedL : List (BitVec 32)) (m_gu : Mem 64),
      gu'.length = guL.length → (gu'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      schedL.length = sched0.length →
      (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
        array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
        array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_gu → J_swp () m_gu) :
    wp Γ Q X (varsSwpLoopSub hp old_cv ncv h.flags h.work_stk1 h.glue_used slen (J_swp, ())
      swp_p) m0 := by
  let lim := min slen.toNat (h.max_vars.toNat + 1)
  unfold varsSwpLoopSub
  refine wp_while_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 × PUnit => p)
    (fun p => lim - p.2.1.toNat)
    (fun ⟨sq, si, ⟨⟩⟩ m_w => sq.toNat ≤ si.toNat ∧ si.toNat ≤ lim ∧
      ∃ schedL, schedL.length = sched0.length ∧
        (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
          array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
          array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_w)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#32, 0#32, ()) m0 ⟨Nat.le_refl _, Nat.zero_le _, sched0, rfl, hm_sch⟩)
    (fun _ ⟨sq, si, ⟨⟩⟩ m1 ⟨hsq_le, hsi_le, schedL, hlen, hm1⟩ hRec => ?_)
  rw [Blocks.get_here]
  refine wp_join0
    (fun m_e => (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
      array (t := i32) h.flags flL ⋆ array (t := i32) swp_p schedL ⋆
      array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m_e)
    (fun _ m_e hm_e => by
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      refine wp_st32 (by fperm hm_e) (by decide) (by omega : 23 < guL.length) fun m_gu hm_gu => ?_
      c0_hfast_nogrp_nobound
      have hgu23_v : ((guL.set 23 sq)[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
        rw [List.getElem?_set_self (by omega), Option.getD_some]; dsimp only [lim] at hsi_le; omega
      exact hOut _ schedL m_gu (List.length_set ..) hgu23_v hlen (by fperm hm_gu))
    (fun Je hJe => ?_)
  c0_hfast_nogrp_nobound
  · have hsi_sl : si.toNat < slen.toNat := hc
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_max_vars h_cl2) (by fperm hm1) ?_
    c0_hfast_nogrp_nobound
    · have hsi_mv : si.toNat ≤ h.max_vars.toNat := by
        have := si.isLt; rw [h_mv] at *; omega
      have hsi_lt : si.toNat < lim := by dsimp only [lim]; omega
      have hsi_sc : si.toNat < schedL.length := by rw [hlen]; omega
      refine wp_ld32 (by fperm hm1) (bv32_setWidth64_toNat si) hsi_sc ?_
      c0_hfast_nogrp_nobound
      refine wp_join_group (ts := [i32])
        (fun ⟨sqo, ⟨⟩⟩ m3 => sqo.toNat ≤ si.toNat + 1 ∧ ∃ sc3, sc3.length = sched0.length ∧
          (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
            array (t := i32) h.flags flL ⋆ array (t := i32) swp_p sc3 ⋆
            array (t := i32) h.work_stk1 wk1L ⋆ R_swp) m3)
        (fun _ ⟨sqo, ⟨⟩⟩ m3 ⟨hsq3, sc3, hlen3, hm3⟩ => by
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          have hsi1 : (si + 1#32).toNat = si.toNat + 1 := Common.bv32_add1_toNat (by omega)
          exact hRec (sqo, si + 1#32, ()) m3 (by dsimp only; rw [hsi1]; omega)
            ⟨by rw [hsi1]; exact hsq3, by rw [hsi1]; omega, sc3, hlen3, hm3⟩)
        (fun J3 hJ3 =>
          vars_swp_step_wp Γ Q X old_cv ncv swp_p sq si _ lim h sched0 schedL wk1L flL
            (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆ R_swp) m1 J3
            hmax_bd32 hsq_le hsi_lt (Nat.min_le_right _ _) hlen hsch_len hwk1 hfl
            hold_le hncv_le (by fperm hm1)
            (fun sqo m3 ⟨hq, sc3, hl, hm3⟩ => hJ3 (sqo, ()) m3 ⟨hq, sc3, hl, by fperm hm3⟩))
    · exact hJe m1 hm1
  · exact hJe m1 hm1

private theorem vars_swp_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv ncv : BitVec 64) (slen : BitVec 32) (h h_cl2 : FullHdr)
    (guL flL wk1L : List (BitVec 32)) (R_swp : Mem 64 → Prop) (m0 : Mem 64) (J_swp : Cont [])
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hwk1 : h.max_vars.toNat ≤ wk1L.length) (hfl : h.max_vars.toNat ≤ flL.length)
    (hgu : 64 ≤ guL.length) (hslen : guL[23]? = some slen)
    (h_mv : h_cl2.max_vars = h.max_vars) (h_ar : h_cl2.arena = h.arena)
    (hm0 : (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL ⋆
      array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆
      swpSchedRegion h ⋆ R_swp) m0)
    (hJ_swp : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = guL.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used guL' ⋆
        array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆
        swpSchedRegion h ⋆ R_swp) m' → J_swp () m') :
    wp Γ Q X (varsSwpSub hp old_cv ncv h.flags h.work_stk1 h.glue_used slen (J_swp, ())) m0 := by
  unfold varsSwpSub
  c0_hfast_nogrp_nobound
  · refine wp_ld_hdr64 (by decide) (FullHdr.slice_max_vars h_cl2) (by fperm hm0) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_arena h_cl2) (by fperm hm0) ?_
    c0_hfast_nogrp_nobound
    rw [h_mv, h_ar]
    let swp_p := h.arena - ((h.max_vars + 1#64) <<< BitVec.signExtend 64 2#32 + 7#64 &&&
      18446744073709551608#64)
    have hswp_eq : swp_p = h.arena - ((((h.max_vars + 1#64) <<< 2#64) + 7#64) &&& ~~~7#64) :=
      congrArg (h.arena - ·) (by c0_bv_bit_grind)
    obtain ⟨hcap_ge, _, sched0, hsch_len, hm_sch⟩ :=
      vars_swp_region_open hmax_bd' (by fperm hm0)
    rw [← hswp_eq] at hm_sch
    refine vars_swp_loop_wp Γ Q X hp old_cv ncv swp_p slen h h_cl2 guL flL sched0 wk1L _ m0 J_swp
      hmax_bd32 hold_le hncv_le hwk1 hfl hgu hsch_len (hsch_len.symm ▸ hcap_ge) h_mv
      (by fperm hm_sch) fun gu' schedL m_gu hlen_gu hgu23_v hlen hm_gu => ?_
    have hm_c1 : (array (t := i32) swp_p schedL ⋆
        (Eq (h_cl2.toBytes.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
          array (t := i32) h.flags flL ⋆ array (t := i32) h.work_stk1 wk1L ⋆ R_swp)) m_gu := by
      fperm hm_gu
    rw [hswp_eq] at hm_c1
    exact hJ_swp gu' m_gu hlen_gu hgu23_v
      (by fperm (vars_swp_region_close hmax_bd' (hlen.trans hsch_len) hm_c1))
  · have hslen0 : slen = 0#32 := bv32_eq_zero_of_not_lt hc
    exact hJ_swp guL m0 rfl (by rw [hslen, Option.getD_some, hslen0]; exact Nat.zero_le _) hm0

private theorem vars_tail_if_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp ncv tgt bst n_unass qsi' : BitVec 64) (h h1 : FullHdr) (R_tail : Mem 64 → Prop)
    (m0 : Mem 64) (Jt : Cont [])
    (hh1 : h1 = { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
      unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, q_search_idx := qsi'
      target_assigned := tgt, best_assigned := bst, cur_vars := ncv, unassigned := n_unass })
    (hm0 : (Eq (h1.toBytes.At hp) ⋆ R_tail) m0)
    (hJt : ∀ m' : Mem 64,
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆ R_tail) m' →
        Jt () m') :
    wp Γ Q X (varsTailIfSub hp ncv (Jt, ())) m0 := by
  unfold varsTailIfSub
  refine wp_ld_hdr64_0 (FullHdr.slice_d_mv h1) hm0 ?_; c0_hfast_nogrp_nobound
  · have hlt : ncv.toNat < h.d.mv.toNat := by subst hh1; exact hc
    refine wp_st_hdr64_0 (FullHdr.set_d_mv_toBytes h1 ncv) hm0 fun m1 hm1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_ld_hdr64 (by decide) (FullHdr.slice_max_vars (h1.set_d_mv ncv)) hm1 ?_
    c0_hfast_nogrp_nobound
    refine wp_st_hdr64 (by decide) (FullHdr.set_bva_cap_toBytes (h1.set_d_mv ncv)
      ((h1.set_d_mv ncv).max_vars - ncv)) hm1 fun m2 hm2 => ?_
    c0_hfast_nogrp_nobound; refine hJt m2 ?_
    subst hh1; rw [compactVarsUpdHdr_eq_shrink hlt]; exact hm2
  · have hge : ¬ ncv.toNat < h.d.mv.toNat := by subst hh1; exact hc
    refine hJt m0 ?_; subst hh1; rw [compactVarsUpdHdr_eq_keep hge]; exact hm0

private theorem vars_post_cl_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp qsi' old_cv ncv tgt bst n_unass : BitVec 64) (h h_cl : FullHdr) (vs : ArrVals)
    (mid : VarsMidSt vs) (trlL tposL ft1 fdecL : List (BitVec 32))
    (R : Mem 64 → Prop) (m0 : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hL : VarsArrLens h vs)
    (hh_cl : h_cl = { h with
      trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
      propagated := if h.cur_level = 0#64 then 0#64 else h.propagated })
    (hm0 : (Eq (h_cl.toBytes.At hp) ⋆ CompactArrsMem h mid trlL tposL ft1 fdecL vs.glue_used ⋆
      swpSchedRegion h ⋆ R) m0)
    (hQ_post : ∀ (guL' : List (BitVec 32)) (m' : Mem 64),
      guL'.length = vs.glue_used.length → (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 →
      (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
        CompactArrsMem h mid trlL tposL ft1 fdecL guL' ⋆ swpSchedRegion h ⋆ R) m' → Q () m') :
    wp Γ Q X (varsPostClSub hp old_cv ncv h.flags h.work_stk1 qsi' tgt bst n_unass) m0 := by
  have hgu_eq : h_cl.glue_used = h.glue_used := by rw [hh_cl]
  have hgu23_lt : 23 < vs.glue_used.length := by have := hL.glue_used; omega
  let R_gu : Mem 64 → Prop :=
    Mid13Mem h mid ⋆ array (t := i32) h.trail trlL ⋆ array (t := i32) h.trail_pos tposL ⋆
    array (t := i32) h.frame_trail ft1 ⋆ array (t := i32) h.frame_dec fdecL ⋆
    array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
    swpSchedRegion h ⋆ R
  have hm_gu : (Eq (h_cl.toBytes.At hp) ⋆ (array (t := i32) h.glue_used vs.glue_used ⋆ R_gu)) m0 :=
    by fperm [CompactArrsMem, Tail5Mem, R_gu] hm0
  clear hm0; unfold varsPostClSub
  refine wp_let_st_hdr64 (by decide) (FullHdr.set_q_search_idx_toBytes _ qsi') hm_gu fun m1 hm1 =>
    wp_let_st_hdr64 (by decide) (FullHdr.set_unflushed_toBytes _ 0#64) hm1 fun m2 hm2 =>
    wp_let_st_hdr64 (by decide) (FullHdr.set_confl_ref_toBytes _ 0xFFFFFFFF#64) hm2 fun m3 hm3 =>
    wp_let_st_hdr64 (by decide) (FullHdr.set_confl_type_toBytes _ 0#64) hm3 fun m4 hm4 =>
    wp_let_st_hdr64 (by decide) (FullHdr.set_target_assigned_toBytes _ tgt) hm4 fun m5 hm5 =>
    wp_let_st_hdr64 (by decide) (FullHdr.set_best_assigned_toBytes _ bst) hm5 fun m6 hm6 => ?_
  let h_cl2 : FullHdr := { h_cl with
    q_search_idx := qsi', unflushed := 0#64, confl_ref := 0xFFFFFFFF#64,
    confl_type := 0#64, target_assigned := tgt, best_assigned := bst }
  change (Eq (h_cl2.toBytes.At hp) ⋆ _) m6 at hm6
  refine wp_let_ld_hdr64 (by decide) (FullHdr.slice_glue_used h_cl2) hm6 ?_; c0_hfast_nogrp_nobound
  have hgu_eq2 : h_cl2.glue_used = h.glue_used := hgu_eq
  rw [hgu_eq2]
  refine wp_ld32 (by fperm hm6) (by decide) hgu23_lt ?_; c0_hfast_nogrp_nobound
  refine wp_join0 (fun m_j => ∃ guL' : List (BitVec 32),
      guL'.length = vs.glue_used.length ∧ (guL'[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 ∧
      (Eq (h_cl2.toBytes.At hp) ⋆ CompactArrsMem h mid trlL tposL ft1 fdecL guL' ⋆
        swpSchedRegion h ⋆ R) m_j)
    (fun _ m_j h_j => ?_) (fun Js hJs => ?_)
  · obtain ⟨guL', hlen_gu, hgu23, hm_j⟩ := h_j; rw [Blocks.get_here]
    refine wp_let_st_hdr64 (by decide) (FullHdr.set_cur_vars_toBytes h_cl2 ncv)
      (by fperm hm_j) fun m7 hm7 =>
      wp_let_st_hdr64 (by decide) (FullHdr.set_unassigned_toBytes _ n_unass) hm7 fun m8 hm8 => ?_
    refine wp_join0 (fun m_r =>
        (Eq ((compactVarsUpdHdr h ncv tgt bst n_unass qsi').toBytes.At hp) ⋆
          CompactArrsMem h mid trlL tposL ft1 fdecL guL' ⋆ swpSchedRegion h ⋆ R) m_r)
      (fun _ m_r hm_r => by
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hQ_post guL' m_r hlen_gu hgu23 hm_r)
      (fun Jr hJr => ?_)
    have hhdr_eq : ((h_cl2.set_cur_vars ncv).set_unassigned n_unass) =
        { h with
          trail_end := if h.cur_level = 0#64 then 0#64 else h.trail_end
          propagated := if h.cur_level = 0#64 then 0#64 else h.propagated
          unflushed := 0#64, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64
          q_search_idx := qsi', target_assigned := tgt, best_assigned := bst
          cur_vars := ncv, unassigned := n_unass } := by
      dsimp only [h_cl2]; rw [hh_cl]; rfl
    rw [hhdr_eq] at hm8
    exact vars_tail_if_wp Γ Q X hp ncv tgt bst n_unass qsi' h _ _ m8 Jr rfl hm8
      (fun m_r hm_r => hJr m_r (by fperm hm_r))
  · have hfl_len : h.max_vars.toNat ≤ mid.flagsL.length := by rw [mid.hflags]; exact hL.flags
    exact vars_swp_wp Γ Q X hp old_cv ncv (vs.glue_used[23]'hgu23_lt) h h_cl2
      vs.glue_used mid.flagsL vs.work_stk1 _ m6 Js hmax_bd32 hmax_bd' hold_le hncv_le
      hL.work_stk1 hfl_len hL.glue_used (List.getElem?_eq_getElem hgu23_lt)
      (by dsimp only [h_cl2]; rw [hh_cl]) (by dsimp only [h_cl2]; rw [hh_cl])
      (by fperm [Mid13Mem, R_gu] hm6)
      (fun guL' m' h1 h2 hm' => hJs m' ⟨guL', h1, h2,
        by fperm [CompactArrsMem, Mid13Mem, Tail5Mem, R_gu] hm'⟩)

private theorem vars_after_loop3_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp qsi' old_cv ncv tgt_asg bst_asg n_unass : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (st3 : VarsLoop3St vs ncv.toNat old_cv.toNat)
    (R : Mem 64 → Prop) (m3 : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hlens : ArrLensOk h compactVarsArrs vs) (hL : VarsArrLens h vs)
    (hpos_pre : 0 < h.cur_level.toNat →
      (∀ i < h.trail_end.toNat,
        let v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm3 : (Eq (h.toBytes.At hp) ⋆ CompactArrsMem h st3.mid vs.trail vs.trail_pos
      vs.frame_trail vs.frame_dec vs.glue_used ⋆ swpSchedRegion h ⋆ R) m3)
    (hQ : ∀ (vs' : ArrVals) (m' : Mem 64),
      let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
      ArrLensOk h' compactVarsArrs vs' →
      vs'.frame_trail = vs.frame_trail.set 0 0#32 →
      (h.cur_level = 0#64 → vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32) →
      FrameDecOk h' vs'.frame_dec →
      VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level vs'.values vs'.level →
      VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
        vs.reason vs'.reason →
      (0 < h.cur_level.toNat →
        (∀ i < h.trail_end.toNat,
          let tl := (vs.trail[i]?.getD 0#32).toNat
          let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
          ((∀ j, i < j → j < h.trail_end.toNat →
            (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
            (vs'.trail_pos[mv]?.getD 0#32).toNat = i)) ∧
        ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
          let dl := (vs.frame_dec[L]?.getD 0#32).toNat
          let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.frame_dec[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2))) →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (varsAfterLoop3Sub hp old_cv ncv h.flags h.frame_trail h.frame_dec h.work_stk1
      qsi' tgt_asg bst_asg n_unass) m3 := by
  have hft0 : 0 < vs.frame_trail.length := hL.frame_trail
  have hfd0 : 0 < vs.frame_dec.length := by have := hL.frame_dec; omega
  let R_ftfd : Mem 64 → Prop :=
    Mid13Mem h st3.mid ⋆ array (t := i32) h.trail vs.trail ⋆
    array (t := i32) h.trail_pos vs.trail_pos ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
    array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
    swpSchedRegion h ⋆ R
  have hm_ftfd : (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
      array (t := i32) h.frame_dec vs.frame_dec ⋆ R_ftfd) m3 := by
    fperm [CompactArrsMem, Tail5Mem, R_ftfd] hm3
  clear hm3; unfold varsAfterLoop3Sub; c0_hfast_nogrp_nobound
  refine wp_st32 (by fperm hm_ftfd) (by decide) hft0 fun m_ft hm_ft => ?_
  c0_hfast_nogrp_nobound
  refine wp_st32 (by fperm hm_ft) (by decide) hfd0 fun m_fd hm_fd => ?_
  let ft1 := vs.frame_trail.set 0 0#32; let fd1 := vs.frame_dec.set 0 0xFFFFFFFF#32
  have hlen_ft : ft1.length = vs.frame_trail.length := List.length_set
  have hlen_fd : fd1.length = vs.frame_dec.length := List.length_set
  refine wp_join0 (fun m' => ∃ x : VarsCurLvlOut h ncv vs,
      (Eq ({ h with trail_end := x.trl_end', propagated := x.prop' }.toBytes.At hp) ⋆
        CompactArrsMem h st3.mid x.trlL x.tposL ft1 x.fdecL vs.glue_used ⋆
        swpSchedRegion h ⋆ R) m')
    (fun _ m' hx => ?_) (fun J_cl hJ_cl => ?_)
  · obtain ⟨x, hm'⟩ := hx
    rw [Blocks.get_here]
    refine vars_post_cl_wp Γ Q X hp qsi' old_cv ncv tgt_asg bst_asg n_unass h
      { h with trail_end := x.trl_end', propagated := x.prop' } vs st3.mid
      x.trlL x.tposL ft1 x.fdecL R m' hmax_bd32 hmax_bd' hold_le hncv_le hL
      (by rw [x.htrl_end_eq, x.hprop_eq]) hm'
      fun guL' m_fin hlen_gu hgu23 hm_fin => ?_
    let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
    have hcompat : CompactCfgCompat h h' := compactVarsUpdHdr_compat (by omega)
    let vs' := st3.mid.apply vs x.trlL x.tposL ft1 x.fdecL guL'
    have hlens' : ArrLensOk h compactVarsArrs vs' :=
      vars_apply_lensOk (mid := st3.mid) hlens x.htrl x.htpos hlen_ft x.hfdec hlen_gu
    have hlens_upd : ArrLensOk h' compactVarsArrs vs' := fun a ha =>
      (hlens' a ha).trans (hcompat.expectedArrLen_eq a).symm
    have hm_upd : (Eq (h'.toBytes.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆
        swpSchedRegion h' ⋆ R) m_fin := by
      rw [← arrSet_eq_compactArrsMem, ← vars_arrSet_compactVarsUpdHdr h ncv tgt_asg
        bst_asg n_unass qsi', ← hcompat.swpSchedRegion_eq] at hm_fin
      exact hm_fin
    have hfd_ok_res : FrameDecOk h' vs'.frame_dec := by
      dsimp only [FrameDecOk, h', compactVarsUpdHdr]; split <;> exact x.hfdec_ok
    have hgu_res : (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
      rw [hcompat.max_vars_eq]; exact hgu23
    exact hQ vs' m_fin hlens_upd rfl x.hfdec0 hfd_ok_res st3.hvl st3.hrsn x.htrl_ok rfl rfl
      hgu_res hm_upd
  · refine wp_let_ld_hdr64 (by decide) (FullHdr.slice_cur_level h) (by fperm hm_fd) ?_
    c0_hfast_nogrp_nobound
    · exact vars_cur_lvl_pos_wp Γ Q X h vs hp old_cv ncv fd1 _ _ J_cl
        hmax_bd32 hold_le hncv_le htrl_le hlvl_le hc hL rfl hlen_fd
        (hpos_pre hc) (by fperm [R_ftfd] hm_fd)
        (fun st m' hm' => hJ_cl m' ⟨st, by fperm [CompactArrsMem, Tail5Mem, R_ftfd] hm'⟩)
    · refine wp_st_hdr64 (by decide) (FullHdr.set_trail_end_toBytes h 0#64)
        (by fperm hm_fd) fun m_t hm_t =>
        wp_let_st_hdr64 (by decide) (FullHdr.set_propagated_toBytes _ 0#64) hm_t
          fun m_cl hm_cl => ?_
      c0_hfast_nogrp_nobound
      have hcl0 : h.cur_level = 0#64 :=
        BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hc))
      have hfd_ok : FrameDecOk { h with cur_vars := ncv } fd1 := by
        dsimp only [FrameDecOk]; intro L _ h2; rw [hcl0] at h2; change L ≤ 0 at h2; omega
      refine hJ_cl m_cl ⟨⟨vs.trail, vs.trail_pos, fd1, 0#64, 0#64, rfl, rfl,
        hlen_fd, by simp [hcl0], by simp [hcl0], fun _ => rfl, hfd_ok,
        fun hpos => absurd hpos (by rw [hcl0]; simp)⟩, ?_⟩
      change (Eq ({ h with trail_end := 0#64, propagated := 0#64 }.toBytes.At hp) ⋆ _) m_cl at hm_cl
      fperm [CompactArrsMem, Tail5Mem, R_ftfd] hm_cl

private theorem vars_loop2_mf_wp (Γ : Env) (Q : Post []) (X : XPost)
    (h : FullHdr) (vs : ArrVals) {ncv old_cv : BitVec 64}
    (stMF : VarsMfSt vs ncv.toNat old_cv.toNat)
    (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (fl1 : List (BitVec 32))
    (R_hdr : Mem 64 → Prop) (m_fl : Mem 64) (J_b : Cont [i64, i64, i64])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hnv_lt : st2.nv.toNat < ncv.toNat) (hnv_eq_mf : st2.nv = stMF.mf_nv)
    (hnv_wk : st2.nv.toNat < vs.work_stk2.length)
    (hov_fl : (vs.work_stk2[st2.nv.toNat]'hnv_wk).toNat < st2.mid.flagsL.length)
    (hfl1 : fl1 = st2.mid.flagsL.set st2.nv.toNat
      (st2.mid.flagsL[(vs.work_stk2[st2.nv.toNat]'hnv_wk).toNat]'hov_fl))
    (hlen_fl1 : fl1.length = st2.mid.flagsL.length)
    (hm_fl : (array (t := i32) h.flags fl1 ⋆
      array (t := i8) h.values st2.mid.valsL ⋆ array (t := i32) h.level st2.mid.levelL ⋆
      array (t := i32) h.reason st2.mid.reasonL ⋆ array64 h.score st2.mid.scL ⋆
      array (t := i8) h.phases st2.mid.phL ⋆ array (t := i8) h.phases_target st2.mid.ptL ⋆
      array (t := i8) h.phases_best st2.mid.pbL ⋆ array (t := i8) h.walk_best st2.mid.wbL ⋆
      array (t := i32) h.q_stamp st2.mid.qsL ⋆ array (t := i32) h.q_prev st2.mid.qpL ⋆
      array (t := i32) h.q_next st2.mid.qnL ⋆ array (t := i32) h.pos st2.mid.posL ⋆
      R_hdr) m_fl)
    (hJ_b : ∀ (stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat) (m' : Mem 64),
      (Mid13Mem h stB.mid ⋆ R_hdr) m' →
      J_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m') :
    wp Γ Q X
      (varsLoop2MfSub h.values h.level h.reason h.phases h.phases_target h.phases_best
        h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos stMF.mf_val st2.nv
        st2.tgt_asg st2.bst_asg st2.n_unass (J_b, ())) m_fl := by
  rcases stMF.hmf with hff | ⟨_, ov0, hov0_wk, _, hov0_lv, hov0_v, hov0_ne⟩
  · rw [hnv_eq_mf, hff] at hnv_lt
    exact absurd hnv_lt (by have := ncv.isLt; change ¬ (2 ^ 64 - 1) < ncv.toNat; omega)
  have hnv_63 : st2.nv.toNat < 2 ^ 63 := by omega
  have hnv_shl : (st2.nv <<< BitVec.signExtend 64 1#32).toNat = 2 * st2.nv.toNat :=
    shl_sext1_toNat hnv_63
  have hnv_shl1 : ((st2.nv <<< BitVec.signExtend 64 1#32) ||| 1#64).toNat = 2 * st2.nv.toNat + 1 :=
    shl_sext1_or1_toNat hnv_63
  have hnv_v0 : 2 * st2.nv.toNat < st2.mid.valsL.length := by rw [st2.mid.hvals, hL.values]; omega
  have hnv_v1 : 2 * st2.nv.toNat + 1 < st2.mid.valsL.length := by
    rw [st2.mid.hvals, hL.values]; omega
  have hnv_lv : st2.nv.toNat < st2.mid.levelL.length := by
    rw [st2.mid.hlevel]; have := hL.level; omega
  have hnv_rs : st2.nv.toNat < st2.mid.reasonL.length := by
    rw [st2.mid.hreason]; have := hL.reason; omega
  have hnv_ph : st2.nv.toNat < st2.mid.phL.length := by rw [st2.mid.hph]; have := hL.phases; omega
  have hnv_pt : st2.nv.toNat < st2.mid.ptL.length := by
    rw [st2.mid.hpt]; have := hL.phases_target; omega
  have hnv_pb : st2.nv.toNat < st2.mid.pbL.length := by
    rw [st2.mid.hpb]; have := hL.phases_best; omega
  have hnv_wb : st2.nv.toNat < st2.mid.wbL.length := by
    rw [st2.mid.hwb]; have := hL.walk_best; omega
  have hnv_sc : st2.nv.toNat < st2.mid.scL.length := by rw [st2.mid.hsc]; have := hL.score; omega
  have hnv_qs : st2.nv.toNat < st2.mid.qsL.length := by rw [st2.mid.hqs]; have := hL.q_stamp; omega
  have hnv_qp : st2.nv.toNat < st2.mid.qpL.length := by rw [st2.mid.hqp]; have := hL.q_prev; omega
  have hnv_qn : st2.nv.toNat < st2.mid.qnL.length := by rw [st2.mid.hqn]; have := hL.q_next; omega
  have hnv_ps : st2.nv.toNat < st2.mid.posL.length := by rw [st2.mid.hpos]; have := hL.pos; omega
  have hm0 : ((array (t := i32) h.pos st2.mid.posL ⋆ array (t := i32) h.q_next st2.mid.qnL ⋆
      array (t := i32) h.q_prev st2.mid.qpL ⋆ array (t := i32) h.q_stamp st2.mid.qsL ⋆
      array64 h.score st2.mid.scL ⋆ array (t := i8) h.walk_best st2.mid.wbL ⋆
      array (t := i8) h.phases_best st2.mid.pbL ⋆ array (t := i8) h.phases_target st2.mid.ptL ⋆
      array (t := i8) h.phases st2.mid.phL ⋆ array (t := i32) h.reason st2.mid.reasonL ⋆
      array (t := i32) h.level st2.mid.levelL ⋆ array (t := i8) h.values st2.mid.valsL) ⋆
      (array (t := i32) h.flags fl1 ⋆ R_hdr)) m_fl := by fperm hm_fl
  unfold varsLoop2MfSub
  c0_hfast_nogrp_nobound
  refine wp_st8 (sep_peel_r hm0) hnv_shl hnv_v0 fun m0 hm0 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8 hm0 hnv_shl1 (by rw [List.length_set]; exact hnv_v1) fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_st32_s (sep_push_r hm1) rfl hnv_lv fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm2 rfl hnv_rs fun m3 hm3 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm3 rfl hnv_ph fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm4 rfl hnv_pt fun m5 hm5 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm5 rfl hnv_pb fun m6 hm6 => ?_; c0_hfast_nogrp_nobound
  refine wp_st8_s hm6 rfl hnv_wb fun m7 hm7 => ?_; c0_hfast_nogrp_nobound
  refine wp_st64_s hm7 rfl hnv_sc fun m8 hm8 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm8 rfl hnv_qs fun m9 hm9 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm9 rfl hnv_qp fun m10 hm10 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_s hm10 rfl hnv_qn fun m11 hm11 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32 hm11 rfl hnv_ps fun m12 hm12 => ?_; c0_hfast_nogrp_nobound
  have hov_is_ov0 : vs.work_stk2[st2.nv.toNat]'hnv_wk = ov0 := by
    have htmp := hov0_wk
    rwa [← hnv_eq_mf, List.getElem?_eq_getElem hnv_wk, Option.some.injEq] at htmp
  have hfl1_eq : fl1 = st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov0.toNat]?.getD 0#32) := by
    have hov0_fl : ov0.toNat < st2.mid.flagsL.length := hov_is_ov0 ▸ hov_fl
    rw [hfl1, List.getElem?_eq_getElem hov0_fl, Option.getD_some]
    apply congrArg (st2.mid.flagsL.set st2.nv.toNat)
    congr 1; exact congrArg BitVec.toNat hov_is_ov0
  let vL0 := st2.mid.valsL.set (2 * st2.nv.toNat) stMF.mf_val
  let vL1 := vL0.set (2 * st2.nv.toNat + 1) (BitVec.setWidth 8 (-BitVec.signExtend 32 stMF.mf_val))
  let stB := vars_loop2_mf_body (vL0 := vL0) (vL1 := vL1)
    (qpL := st2.mid.qpL.set st2.nv.toNat 0xFFFFFFFF#32)
    (qnL := st2.mid.qnL.set st2.nv.toNat 0xFFFFFFFF#32)
    (psL := st2.mid.posL.set st2.nv.toNat 0xFFFFFFFF#32)
    st2 (by rw [hnv_eq_mf]; exact hov0_wk) hov0_lv hov0_v hov0_ne
    rfl (by dsimp only [vL1]; rw [vars_neg_sext_trunc]) hfl1_eq rfl rfl rfl rfl rfl rfl rfl rfl
    (List.length_set ..) (List.length_set ..) hlen_fl1 (List.length_set ..) (List.length_set ..)
    (List.length_set ..) (List.length_set ..) (List.length_set ..) (List.length_set ..)
    (List.length_set ..) (List.length_set ..) (List.length_set ..) (List.length_set ..)
    (List.length_set ..) hnv_v0 (by rw [List.length_set]; exact hnv_v1) hnv_lv hnv_rs
  exact hJ_b stB m12 (by fperm [Mid13Mem] hm12)

private theorem vars_loop2_wp (Γ : Env) (Q : Post []) (X : XPost)
    (old_cv ncv : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (stMF : VarsMfSt vs ncv.toNat old_cv.toNat)
    (R_hdr : Mem 64 → Prop) (m : Mem 64)
    (k_exit : Tup Val [i64, i64, i64, i64] → Expr Val Cont [])
    (_hmax_bd' : h.max_vars.toNat < 2 ^ 60) (hold_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hm_box : (Mid13Mem h (mkMid0 vs) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_hdr) m)
    (hExit : ∀ (st2 : VarsLoop2St vs ncv.toNat old_cv.toNat) (m2 : Mem 64),
      st2.nv.toNat = ncv.toNat →
      (Mid13Mem h st2.mid ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_hdr) m2 →
      wp Γ Q X (k_exit (st2.nv, st2.tgt_asg, st2.bst_asg, st2.n_unass, ())) m2) :
    wp Γ Q X
      (varsLoop2SliceSub old_cv ncv h.values h.flags h.level h.reason h.phases h.phases_target
        h.phases_best h.walk_best h.score h.q_stamp h.q_prev h.q_next h.pos h.work_stk1
        h.work_stk2 stMF.mf_nv stMF.mf_val k_exit) m := by
  unfold varsLoop2SliceSub
  refine wp_while_state (ts := [i64, i64, i64, i64])
    (fun p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × PUnit => p)
    (fun p => ncv.toNat - p.1.toNat)
    (fun ⟨nv, tgt_asg, bst_asg, n_unass, ⟨⟩⟩ m2 =>
      ∃ st2 : VarsLoop2St vs ncv.toNat old_cv.toNat,
        st2.nv = nv ∧ st2.tgt_asg = tgt_asg ∧ st2.bst_asg = bst_asg ∧ st2.n_unass = n_unass ∧
        (Mid13Mem h st2.mid ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_hdr) m2)
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, 0#64, 0#64, 0#64, ()) m ⟨⟨0#64, 0#64, 0#64, 0#64, mkMid0 vs, Nat.zero_le _,
        fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _),
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
        rfl, rfl, rfl, rfl, hm_box⟩)
    (fun _ ⟨nv, tgt_asg, bst_asg, n_unass, ⟨⟩⟩ m2 ⟨st2, h1, h2, h3, h4, hm2⟩ hRec => ?_)
  subst h1 h2 h3 h4; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hnv_lt : st2.nv.toNat < ncv.toNat := hc
    have hnv_wk : st2.nv.toNat < vs.work_stk2.length := by have := hL.work_stk2; omega
    let ov := vs.work_stk2[st2.nv.toNat]'hnv_wk
    have hnv_le_ov : st2.nv.toNat ≤ ov.toNat := by
      have htmp := (hstk_lt st2.nv.toNat hnv_lt).1
      rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
    have hov_lt_ov : ov.toNat < old_cv.toNat := by
      have htmp := (hstk_lt st2.nv.toNat hnv_lt).2
      rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
    have hnv_fl : st2.nv.toNat < st2.mid.flagsL.length := by
      rw [st2.mid.hflags]; have := hL.flags; omega
    have hov_fl : ov.toNat < st2.mid.flagsL.length := by
      rw [st2.mid.hflags]; have := hL.flags; omega
    refine wp_ld32 (by fperm hm2) rfl hnv_wk ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm [Mid13Mem] hm2) (bv32_setWidth64_toNat ov) hov_fl ?_
    refine wp_st32 (by fperm [Mid13Mem] hm2) rfl hnv_fl fun m_fl hm_fl => ?_
    c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64, i64, i64])
      (fun ⟨tgt', bst', n_un', ⟨⟩⟩ mB =>
        ∃ stB : VarsLoop2BodySt vs st2.nv.toNat old_cv.toNat,
          stB.tgt_asg = tgt' ∧ stB.bst_asg = bst' ∧ stB.n_unass = n_un' ∧
          (Mid13Mem h stB.mid ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
            array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R_hdr) mB)
      (fun _ ⟨tgt', bst', n_un', ⟨⟩⟩ mB ⟨stB, ht1, ht2, ht3, hmB⟩ => by
        subst ht1 ht2 ht3; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        have hnv1 : (st2.nv + 1#64).toNat = st2.nv.toNat + 1 := Common.bv64_add1_toNat (by omega)
        exact hRec (st2.nv + 1#64, stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) mB
          (by dsimp only; rw [hnv1]; omega)
          ⟨⟨stB.tgt_asg, stB.bst_asg, stB.n_unass, st2.nv + 1#64, stB.mid,
            by rw [hnv1]; omega, by rw [hnv1]; exact stB.hvl,
            by rw [hnv1]; exact stB.hrsn, by rw [hnv1]; exact stB.htail_vals,
            by rw [hnv1]; exact stB.htail_lvl, by rw [hnv1]; exact stB.htail_rsn,
            by rw [hnv1]; exact stB.htail_fl, by rw [hnv1]; exact stB.htail_ph,
            by rw [hnv1]; exact stB.htail_pt, by rw [hnv1]; exact stB.htail_pb,
            by rw [hnv1]; exact stB.htail_wb, by rw [hnv1]; exact stB.htail_sc,
            by rw [hnv1]; exact stB.htail_qs⟩, rfl, rfl, rfl, rfl, hmB⟩)
      (fun J_b hJ_b => ?_)
    c0_hfast_nogrp_nobound
    · exact vars_loop2_mf_wp Γ Q X h vs stMF st2 _ _ m_fl J_b _hmax_bd' hold_le hncv_le hL
        hnv_lt (by assumption) hnv_wk hov_fl rfl (List.length_set ..) (by fperm hm_fl)
        fun stB m' hm' => hJ_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m'
          ⟨stB, rfl, rfl, rfl, by fperm hm'⟩
    · have hfl1_eq : st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]'hov_fl) =
          st2.mid.flagsL.set st2.nv.toNat (st2.mid.flagsL[ov.toNat]?.getD 0#32) := by
        rw [List.getElem?_eq_getElem hov_fl, Option.getD_some]
      exact vars_loop2_reg_wp Γ Q X h vs st2 _ ov _ m_fl J_b _hmax_bd' hold_le hL hnv_lt hncv_le
        (List.getElem?_eq_getElem hnv_wk) hnv_le_ov hov_lt_ov hfl1_eq (List.length_set ..)
        (by fperm hm_fl) fun stB m' hm' => hJ_b (stB.tgt_asg, stB.bst_asg, stB.n_unass, ()) m'
          ⟨stB, rfl, rfl, rfl, by fperm hm'⟩
  · exact hExit st2 m2 (by have := st2.hnv; omega) hm2

private theorem vars_after_qsi_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp old_cv ncv qsi' : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64)
    (hmax_bd32 : h.max_vars.toNat < 2 ^ 31) (hmax_bd' : h.max_vars.toNat < 2 ^ 60)
    (hold_le : old_cv.toNat ≤ h.max_vars.toNat) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (htrl_le : h.trail_end.toNat ≤ h.max_vars.toNat)
    (hlvl_le : h.cur_level.toNat ≤ h.max_vars.toNat)
    (hlens : ArrLensOk h compactVarsArrs vs) (hL : VarsArrLens h vs)
    (hstk_lt : ∀ k < ncv.toNat, k ≤ (vs.work_stk2[k]?.getD 0#32).toNat ∧
      (vs.work_stk2[k]?.getD 0#32).toNat < old_cv.toNat)
    (hpos_pre : 0 < h.cur_level.toNat →
      (∀ i < h.trail_end.toNat,
        let v := (vs.trail[i]?.getD 0#32).toNat / 2
        v < old_cv.toNat ∧ (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∧
      ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
        let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
        dv < old_cv.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)
    (hm_ws : (Eq (h.toBytes.At hp) ⋆ CompactArrsMem h (mkMid0 vs) vs.trail vs.trail_pos
      vs.frame_trail vs.frame_dec vs.glue_used ⋆ swpSchedRegion h ⋆ R) m)
    (hQ : ∀ (tgt_asg bst_asg n_unass : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi'
      ArrLensOk h' compactVarsArrs vs' →
      vs'.frame_trail = vs.frame_trail.set 0 0#32 →
      (h.cur_level = 0#64 → vs'.frame_dec = vs.frame_dec.set 0 0xFFFFFFFF#32) →
      FrameDecOk h' vs'.frame_dec →
      VarsValLvlOk ncv.toNat vs.work_stk2 vs.values vs.level vs'.values vs'.level →
      VarsRsnOk ncv.toNat old_cv.toNat vs.work_stk2 vs.work_stk1 vs.values vs.level
        vs.reason vs'.reason →
      (0 < h.cur_level.toNat →
        (∀ i < h.trail_end.toNat,
          let tl := (vs.trail[i]?.getD 0#32).toNat
          let mv := (vs.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
          ((∀ j, i < j → j < h.trail_end.toNat →
            (vs.work_stk1[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ mv) →
            (vs'.trail_pos[mv]?.getD 0#32).toNat = i)) ∧
        ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
          let dl := (vs.frame_dec[L]?.getD 0#32).toNat
          let mv := (vs.work_stk1[dl / 2]?.getD 0xFFFFFFFF#32).toNat
          vs'.frame_dec[L]? = some (BitVec.ofNat 32 (2 * mv + dl % 2))) →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      (vs'.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' compactVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (varsAfterQsiSub hp old_cv ncv h.values h.flags h.level h.reason h.frame_trail
      h.frame_dec h.phases h.phases_target h.phases_best h.walk_best h.score h.q_stamp
      h.q_prev h.q_next h.pos h.work_stk1 h.work_stk2 qsi') m := by
  let R_box : Mem 64 → Prop :=
    Eq (h.toBytes.At hp) ⋆ Tail5Mem h vs.trail vs.trail_pos vs.frame_trail vs.frame_dec
      vs.glue_used ⋆ swpSchedRegion h ⋆ R
  unfold varsAfterQsiSub
  c0_hfast_nogrp_nobound
  refine wp_join_group (ts := [i64, i8, i64])
    (fun ⟨mf_nv, mf_val, nv_exit, ⟨⟩⟩ m1 => m = m1 ∧
      ∃ stMF : VarsMfSt vs ncv.toNat old_cv.toNat,
        stMF.mf_nv = mf_nv ∧ stMF.mf_val = mf_val ∧ stMF.nv_exit = nv_exit) ?_ ?_
  · rintro _ ⟨mf_nv, mf_val, nv_exit, ⟨⟩⟩ m1 ⟨rfl, stMF, hmf1, hmf2, _⟩
    subst hmf1 hmf2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine vars_loop2_wp Γ Q X old_cv ncv h vs stMF R_box m
      (fun p => varsAfterLoop2Sub hp old_cv ncv h.values h.flags h.level h.reason
        h.frame_trail h.frame_dec h.phases h.phases_target h.phases_best h.walk_best
        h.score h.q_stamp h.q_prev h.q_next h.pos h.work_stk1 qsi'
        p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst)
      hmax_bd' hold_le hncv_le hL hstk_lt (by fperm [CompactArrsMem, R_box] hm_ws)
      fun st2 m2 hncv_eq hm2 => ?_
    have hvl2 := hncv_eq ▸ st2.hvl
    have hrsn2 := hncv_eq ▸ st2.hrsn
    refine vars_loop3_wp Γ Q X h vs st2.mid ncv old_cv
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        R_box)
      m2 _ hmax_bd' hold_le hncv_le hL hvl2 hrsn2 (by fperm hm2) fun st3 m3 _ hm3 => ?_
    exact vars_after_loop3_wp Γ Q X hp qsi' old_cv ncv st2.tgt_asg st2.bst_asg st2.n_unass
      h vs st3 R m3 hmax_bd32 hmax_bd' hold_le hncv_le htrl_le hlvl_le hlens hL hpos_pre
      (by fperm [CompactArrsMem, R_box] hm3) (hQ st2.tgt_asg st2.bst_asg st2.n_unass)
  · intro J_mf hJ_mf
    refine vars_mf_loop_wp Γ Q X h vs old_cv ncv _ m J_mf hmax_bd' hold_le hncv_le hL hstk_lt
      (by dsimp only [CompactArrsMem, Mid13Mem, mkMid0] at hm_ws; fperm hm_ws)
      fun stMF => hJ_mf (stMF.mf_nv, stMF.mf_val, stMF.nv_exit, ()) m ⟨rfl, stMF, rfl, rfl, rfl⟩

/-! ## 3. Top-Level WP Theorem (`kissat_compact_variables_wp`) -/

private theorem vars_entry_wp (Γ : Env) (Q : Post []) (X : XPost)
    (hp : BitVec 64) (h : FullHdr) (R_ws : Mem 64 → Prop) (m : Mem 64)
    (k_body : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Expr Val Cont [])
    (hm : (Eq (h.toBytes.At hp) ⋆ R_ws) m)
    (hk : wp Γ Q X (k_body h.values h.flags h.level h.reason h.frame_trail h.frame_dec
      h.phases h.phases_target h.phases_best h.walk_best h.score h.q_stamp h.q_prev
      h.q_next h.pos h.work_stk1 h.work_stk2) m) :
    wp Γ Q X (varsEntrySliceSub hp k_body) m := by
  have ld := fun {off val k} h1 h2 =>
    wp_let_ld_hdr64 (Γ := Γ) (Q := Q) (X := X) (off := off) (val := val) (k := k) h1 h2 hm
  unfold varsEntrySliceSub
  exact ld (by decide) (FullHdr.slice_values h) <| ld (by decide) (FullHdr.slice_flags h) <|
    ld (by decide) (FullHdr.slice_level h) <| ld (by decide) (FullHdr.slice_reason h) <|
    ld (by decide) (FullHdr.slice_frame_trail h) <| ld (by decide) (FullHdr.slice_frame_dec h) <|
    ld (by decide) (FullHdr.slice_phases h) <| ld (by decide) (FullHdr.slice_phases_target h) <|
    ld (by decide) (FullHdr.slice_phases_best h) <| ld (by decide) (FullHdr.slice_walk_best h) <|
    ld (by decide) (FullHdr.slice_score h) <| ld (by decide) (FullHdr.slice_q_stamp h) <|
    ld (by decide) (FullHdr.slice_q_prev h) <| ld (by decide) (FullHdr.slice_q_next h) <|
    ld (by decide) (FullHdr.slice_pos h) <| ld (by decide) (FullHdr.slice_work_stk1 h) <|
    ld (by decide) (FullHdr.slice_work_stk2 h) hk

public theorem kissat_compact_variables_wp (Γ : Env) :
    ∀ a m Q X, compactVarsSpec a m Q X → Func.wp Γ kissat_compact_variables_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmax_bd, _hcur_eq, hold_le, hncv_le, htrl_le, hlvl_le, hlens, hstk_lt, hpos_pre,
      hm, hQ⟩
  have hmax_bd32 : h.max_vars.toNat < 2 ^ 31 := by
    have := hmax_bd; unfold Ref.dimacsBound at this; omega
  have hmax_bd' : h.max_vars.toNat < 2 ^ 60 := by omega
  have hL := vars_arrLens_of_ok hlens
  have hm_c : (Eq (h.toBytes.At hp) ⋆ CompactArrsMem h (mkMid0 vs) vs.trail vs.trail_pos
      vs.frame_trail vs.frame_dec vs.glue_used ⋆ swpSchedRegion h ⋆ R) m := by
    rw [← mid0_apply_eq vs, arrSet_eq_compactArrsMem] at hm; exact hm
  unfold Func.wp
  rw [varsEntrySliceSub_eq]
  refine vars_entry_wp Γ Q X hp h _ m _ (by fperm hm_c) ?_
  refine wp_join_group (ts := [i64]) (fun _ m1 => m = m1)
    (fun _ ⟨qsi', ⟨⟩⟩ m1 hm1 => by
      subst hm1; rw [Blocks.get_here]
      exact vars_after_qsi_wp Γ Q X hp old_cv ncv qsi' h vs R m hmax_bd32 hmax_bd'
        hold_le hncv_le htrl_le hlvl_le hlens hL hstk_lt hpos_pre hm_c
        (fun tgt bst nun => hQ tgt bst nun qsi'))
    (fun Jq hJq => vars_qsi_wp Γ Q X hp old_cv h vs
      (array (t := i32) h.pos vs.pos ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
        array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i8) h.walk_best vs.walk_best ⋆
        array (t := i8) h.phases_best vs.phases_best ⋆
        array (t := i8) h.phases_target vs.phases_target ⋆ array (t := i8) h.phases vs.phases ⋆
        array64 h.score vs.score ⋆ array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i8) h.values vs.values ⋆
        Tail5Mem h vs.trail vs.trail_pos vs.frame_trail vs.frame_dec vs.glue_used ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆ swpSchedRegion h ⋆ R) m Jq hmax_bd' hold_le hL
      (by dsimp only [CompactArrsMem, Mid13Mem, mkMid0] at hm_c; fperm hm_c)
      fun qsi_new => hJq (qsi_new, ()) m rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
