/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.CheckBytesPost`: Post-CS, Unseen-`X`, & OBBT Pack WPs (`<= std3`)

Lower-half WP helpers for `bwen_pwq_l0_check_bytes`:
1. Low-level 64-bit load/store & output-header write combinators (`wp_cb_wr_u64_grp`,
   `wp_cb_wr_f64_grp`, `wp_cb_err_ret0`, `wp_st_i64`, `wp_st_f64`, `wp_st_i64_38`).
2. `has_obbt` upper-bound copy loop (`pwq_cb_obbt_copy_loop_wp`) and bidirectional work/prob
   packing (`pwq_cb_obbt_mk_pack_yes`, `pwq_cb_obbt_mk_pack_no`).
3. Post-CS chain (`pwq_cb_after_cs_wp`): `col_norm_ok` zeroing, `pwq1_replay_stream`, inline
   unseen-`X` `iv_norm2_sq_f64` certification loop, `decodePwqProbWords` witness reconstruction,
   and final 8-word output header writes producing `BwenPwqL0CheckerBytesWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesPost

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_set_getD_eq)
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Low-Level Load/Store & Output-Header Helpers -/

public section

theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_f64_cell64 h

theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

theorem wp_cb_wr_u64_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val) (hi : i < ws.length)
    (hm : (array64 wPtr ws ⋆ R) m)
    (hk : ∀ m', (array64 wPtr (ws.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p =>
      .store (t := i64) v (.var p.1) (.jump Js.1 ())) m :=
  wp_join_group (fun _ m' => (array64 wPtr (ws.set i val) ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact head_wp_store (v := v) (a := .var _) (val := val)
        (addr := wPtr + BitVec.ofNat 64 (8 * i)) hv rfl (store_array64 val hi hm)
        fun m' hm' => head_wp_jump rfl rfl (hJ () m' hm'))

theorem wp_cb_wr_f64_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Val f64} {hbc : f64.size = i64.size} (hi : i < ws.length)
    (hm : (array64 wPtr ws ⋆ R) m)
    (hk : ∀ m', (array64 wPtr (ws.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ ⟨.bitcast f64 i64 hbc, (.var v, ())⟩ fun p =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.1 ()) .nil) fun Js2 =>
      .let_ ⟨.add i64, (.var wPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p2 =>
      .store (t := i64) (.var p.1) (.var p2.1) (.jump Js2.1 ())) m :=
  wp_join_group (fun _ m' => (array64 wPtr (ws.set i v) ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => by
      c0_hfast_nogrp_nobound
      exact wp_cb_wr_u64_grp i rfl hi hm fun m' hm' => head_wp_jump rfl rfl (hJ () m' hm'))

theorem wp_cb_err_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val) (h4 : 4 < ws.length)
    (hm : (array64 wPtr ws ⋆ R) m)
    (hQ : ∀ m', (array64 wPtr (ws.set 4 val) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm 32, ())⟩ fun p =>
      .store (t := i64) v (.var p.1) (.jump Js.1 ())) m :=
  wp_cb_wr_u64_grp 4 hv h4 hm fun m' hm' => head_wp_ret rfl (hQ m' hm')

theorem wp_cb_st_err_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr stPtr err : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    (h4 : 4 < ws.length)
    (hm : (array64 wPtr ws ⋆ (cell64 (stPtr + 32#64) err ⋆ R)) m)
    (hQ : ∀ m', (array64 wPtr (ws.set 4 err) ⋆ (cell64 (stPtr + 32#64) err ⋆ R)) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun p =>
      .load i64 (.var p.1) fun ld =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm 32, ())⟩ fun p2 =>
      .store (t := i64) (.var ld) (.var p2.1) (.jump Js.1 ())) m := by
  c0_hfast_nogrp_nobound
  have hmCell : (cell64 (stPtr + 32#64) err ⋆ (array64 wPtr ws ⋆ R)) m := sep_cast hm (by fperm)
  exact head_wp_load rfl (loadVal_cell64 hmCell) (wp_cb_err_ret0 rfl h4 hm hQ)

theorem wp_st_i64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val) (hi : i < xs.length)
    (hm : (array64 stPtr xs ⋆ R) m)
    (hk : ∀ m', (array64 stPtr (xs.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  c0_hfast_nogrp_nobound
  exact head_wp_store (v := v) (a := .var _) (val := val)
    (addr := stPtr + BitVec.ofNat 64 (8 * i)) hv rfl (store_array64 val hi hm) hk

theorem wp_st_f64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Arg Val f64} {val : BitVec 64} (hv : v.val = val) (hi : i < xs.length)
    (hm : (array64 stPtr xs ⋆ R) m)
    (hk : ∀ m', (array64 stPtr (xs.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p =>
      .store (t := f64) v (.var p.1) k) m := by
  c0_hfast_nogrp_nobound
  exact head_wp_store (v := v) (a := .var _) (val := val)
    (addr := stPtr + BitVec.ofNat 64 (8 * i)) hv rfl (store_f64_array64 val hi hm) hk

theorem wp_st_i64_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val) (hi : 0 < xs.length)
    (hm : (array64 stPtr xs ⋆ R) m)
    (hk : ∀ m', (array64 stPtr (xs.set 0 val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var stPtr) k) m :=
  head_wp_store (v := v) (a := .var _) (val := val) (addr := stPtr + 0#64) hv
    (BitVec.add_zero stPtr).symm (store_array64 val hi hm) hk

theorem len38_set {xs : List (BitVec 64)} (h : xs.length = 38) (i : Nat) (v : BitVec 64) :
    (xs.set i v).length = 38 := by rw [List.length_set, h]

theorem wp_st_i64_38 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v addr : Arg Val i64} (ha : addr.val = stPtr + BitVec.ofNat 64 (8 * i))
    (hL : xs.length = 38) (hi : i < 38) (hm : (array64 stPtr xs ⋆ R) m)
    (hk : ∀ m', (xs.set i v.val).length = 38 → (array64 stPtr (xs.set i v.val) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v addr k) m :=
  head_wp_store rfl ha (store_array64 v.val (hL ▸ hi) hm)
    fun m' hm' => hk m' (by rw [List.length_set, hL]) hm'

/-! ## 2. Subexpression Anchors & Shield Definitions -/

end

private c0_subexpr! cbLowerHalfP from bwen_pwq_l0_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   after_call "pwq1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "pwq1_parse_prob_bytes", to_jnz 1, jnzT,
   to_group 1, body 0,
   after_call "pwq1_validate_prob", to_jnz 1, jnzT]

private c0_subexpr! cbScalarsP from cbLowerHalfP at
  [to_group 1, body 0,
   after_call "f64_mul_hi", after_call "f64_sub_lo", to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   after_call "f64_div_hi", after_call "f64_mul_hi", after_call "f64_div_hi",
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT]

public section

c0_subexpr! pwqCbAfterCsSub from cbScalarsP at [to_loop 1]

c0_subexpr! pwqCbAfterUnseenSub from pwqCbAfterCsSub at
  [body 0, to_jnz 1, jnzF,
   after_call "pwq1_replay_stream", to_jnz 1, jnzT,
   to_loop 1, body 0, to_jnz 1, jnzF]

end

private c0_subexpr_slice! pwqCbAfterCsSlice from pwqCbAfterCsSub at []
  cut [k_out at [body 0, to_jnz 1, jnzF,
    after_call "pwq1_replay_stream", to_jnz 1, jnzT,
    to_loop 1, body 0, to_jnz 1, jnzF]]

public section

@[expose] def pwqCbWorkRest (workPtr : BitVec 64)
    (o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : Nat)
    (stW0 effHi0 : List (BitVec 64)) (sb0 : PwqBufs) (tailBs : List UInt8) : Mem 64 → Prop :=
  Shield (array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o9) sb0.clGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.mpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.mpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.dhpWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tmpBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) effHi0 ⋆
    bytes (workPtr + BitVec.ofNat 64 o16) tailBs)

@[expose] def pwqCbBufsInitSh (probPtr certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : Nat)
    (pb : List UInt8) (psP : BwenPwqProbStruct) (cws effHi0 : List (BitVec 64))
    (sb0 : PwqBufs) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o9) sb0.clGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.mpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.mpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.dhpWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tmpBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) effHi0 ⋆
    bytes (workPtr + BitVec.ofNat 64 o16) tailBs ⋆ R)

@[expose] def pwqCbBufsEffSh (certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 : Nat)
    (psEff : BwenPwqProbStruct) (pbP : PwqProbBufs) (cws : List (BitVec 64))
    (sb0 : PwqBufs) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (PwqProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o9) sb0.clGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.mpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.mpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.dhpWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tmpBetaWs ⋆ Rtail)

@[expose] def pwqCbOutEffSh (certPtr workPtr : BitVec 64) (o2 : Nat)
    (psEff : BwenPwqProbStruct) (pbR : PwqProbBufs)
    (stR : BwenPwqStateStruct) (sbR : PwqBufs)
    (cws : List (BitVec 64)) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (PwqProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array64 stR.pClG sbR.clGWs ⋆ array64 stR.pMpMax sbR.mpMaxWs ⋆
    array64 stR.pMpCnt sbR.mpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pDhpBuf sbR.dhpWs ⋆ array64 stR.pTmpBeta sbR.tmpBetaWs ⋆
    array64 certPtr cws ⋆ Rtail)

abbrev PwqCbPackPred (probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64)
    (pb cb wb : List UInt8) (cws : List (BitVec 64)) (psEff : BwenPwqProbStruct)
    (pbP : PwqProbBufs) (R Rtail : Mem 64 → Prop) : Prop :=
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  ∀ (ows : List (BitVec 64)) (pbR : PwqProbBufs) (stR : BwenPwqStateStruct)
    (sbR : PwqBufs) (mF : Mem 64),
    ows.length = 8 →
    stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
    stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
    stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
    stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
    stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
    stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
    stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
    stR.pClG = workPtr + BitVec.ofNat 64 L.o9 →
    stR.pMpMax = workPtr + BitVec.ofNat 64 L.o10 →
    stR.pMpCnt = workPtr + BitVec.ofNat 64 L.o11 →
    stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o12 →
    stR.pDhpBuf = workPtr + BitVec.ofNat 64 L.o13 →
    stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o14 →
    pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs →
    pbR.wPosWs = pbP.wPosWs → pbR.wNegWs = pbP.wNegWs →
    pbR.dLoWs = pbP.dLoWs → pbR.dHiWs = pbP.dHiWs →
    pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
    pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
    (pwq1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
    PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sbR →
    (PwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
      PwqStateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
      array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
    ∃ wb' : List UInt8, wb'.length = wb.length ∧
      bytes64 ows = wb'.take 64 ∧
      bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
      bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
        (pwq1PoolM flagsBit * ph3.toNat)) ∧
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF

/-! ## 3. Separation-Algebra Shuffles & OBBT Pack Helpers -/

theorem pwq_cb_move3_front {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 :
    Mem 64 → Prop} :
    (A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16) =
    (A2 ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16)) := by fperm

theorem pwq_cb_move4_front {H A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 :
    Mem 64 → Prop} :
    (H ⋆ A2 ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16)) =
    (H ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16) := by fperm

theorem pwq_cb_pack_init {P0 P1 C H A0 A1 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 R :
    Mem 64 → Prop} :
    (P0 ⋆ P1 ⋆ C ⋆ H ⋆ (A0 ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16) ⋆ R) =
    (A3 ⋆ H ⋆ A6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ R)) := by fperm

theorem pwq_cb_obbt_unpack {S H C6 P0 P1 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 R :
    Mem 64 → Prop} :
    (S ⋆ (H ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ R))) =
    ((P0 ⋆ P1) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ R)) := by fperm

theorem pwq_cb_obbt_to_loop0 {P2 PX PY PWP PWN PDL PDH PLP PLN PRH PLO PHI P8 S H C6 C A0 A1 A4 A5
    A7 A8 A9 A10 A11 A12 A13 A14 EHI A16 R : Mem 64 → Prop} :
    (((P2 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ P8) ⋆
      (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ EHI ⋆
        A16 ⋆ R)) =
    (S ⋆ P2 ⋆ PHI ⋆ EHI ⋆ (H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆
      C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A16 ⋆ R)) := by fperm

theorem pwq_cb_obbt_unp_copy {S P2 PHI EHI H C6 P8 PX PY PWP PWN PDL PDH PLP PLN PRH PLO C A0 A1
    A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A16 R : Mem 64 → Prop} :
    (S ⋆ P2 ⋆ PHI ⋆ EHI ⋆ (H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆
      C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A16 ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆
      A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ (PHI ⋆ P8 ⋆ A16 ⋆ R)))) := by
  fperm

theorem pwq_cb_obbt_repack_no {Pr P8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 R :
    Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      (A15 ⋆ P8 ⋆ A16 ⋆ R)))) := by fperm

private theorem pwq_cb_obbt_pack_err_yes {H S C6 P2 PX PY PWP PWN PDL PDH PLP PLN PRH PLO EHI C A0
    A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 PHI P8 A16 R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆
      A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ (PHI ⋆ P8 ⋆ A16 ⋆ R))) =
    ((P8 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ EHI ⋆
        A16) ⋆ R) := by fperm

private theorem pwq_cb_obbt_pack_cb_yes {P2 PX PY PWP PWN PDL PDH PLP PLN PRH PLO EHI S A0 A1 A4 A5
    A6 A7 A8 A9 A10 A11 A12 A13 A14 C H PHI P8 A16 R : Mem 64 → Prop} :
    ((P2 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆
      (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      C ⋆ H ⋆ (PHI ⋆ P8 ⋆ A16 ⋆ R)) =
    ((P8 ⋆ PX ⋆ PY ⋆ PWP ⋆ PWN ⋆ PDL ⋆ PDH ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ EHI ⋆
        A16) ⋆ R) := by fperm

private theorem pwq_cb_obbt_pack_err_no {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    P8 A16 R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      (A15 ⋆ P8 ⋆ A16 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ R)) := by fperm

private theorem pwq_cb_obbt_pack_cb_no {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 C H A15
    P8 A16 R : Mem 64 → Prop} :
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      C ⋆ H ⋆ (A15 ⋆ P8 ⋆ A16 ⋆ R)) =
    ((Pr ⋆ P8) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      C ⋆ H ⋆ A15 ⋆ A16 ⋆ R)) := by fperm

private theorem pwq_cb_pack_out_no {P0 P1 S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 C H A15 A16
    R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      C ⋆ H ⋆ A15 ⋆ A16 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16) ⋆ R) := by fperm

private theorem pwq_cb_err_out_no {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16) ⋆ R) := by fperm

private theorem pwq_cb_cs_rep_eff {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 Rt :
    Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      (C ⋆ (H ⋆ Rt))) := by fperm

private theorem pwq_cb_out_eff_pack {H S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 P C Rt :
    Mem 64 → Prop} :
    (H ⋆ S ⋆ A0 ⋆ (P ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ C ⋆ Rt)) =
    (P ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      C ⋆ H ⋆ Rt) := by fperm

private theorem pwq_cb_out_eff_unpack {P S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 C H Rt :
    Mem 64 → Prop} :
    (P ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14) ⋆
      (C ⋆ (H ⋆ Rt))) =
    (H ⋆ S ⋆ A0 ⋆ (P ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ C ⋆ Rt)) :=
  by fperm

private theorem pwqProbMem_congr_bufs {p : BitVec 64} {ps : BwenPwqProbStruct}
    {pbR pbP : PwqProbBufs} (hx : pbR.xWs = pbP.xWs) (hy : pbR.yWs = pbP.yWs)
    (hwp : pbR.wPosWs = pbP.wPosWs) (hwn : pbR.wNegWs = pbP.wNegWs)
    (hdl : pbR.dLoWs = pbP.dLoWs) (hdh : pbR.dHiWs = pbP.dHiWs)
    (hlp : pbR.lpWs = pbP.lpWs) (hln : pbR.lnWs = pbP.lnWs)
    (hrho : pbR.rhoWs = pbP.rhoWs) (hlo : pbR.loWs = pbP.loWs) :
    PwqProbMem p ps pbR =
      (array64 p ps.toWords ⋆ array64 ps.pX pbP.xWs ⋆ array64 ps.pY pbP.yWs ⋆
        array64 ps.pWPos pbP.wPosWs ⋆ array64 ps.pWNeg pbP.wNegWs ⋆
        array64 ps.pDLo pbP.dLoWs ⋆ array64 ps.pDHi pbP.dHiWs ⋆
        array64 ps.pLamPos pbP.lpWs ⋆ array64 ps.pLamNeg pbP.lnWs ⋆
        array64 ps.pRho pbP.rhoWs ⋆ array64 ps.pLo pbP.loWs ⋆ array64 ps.pHi pbR.hiWs) := by
  unfold PwqProbMem BwenPwqProbMem; rw [hx, hy, hwp, hwn, hdl, hdh, hlp, hln, hrho, hlo]

private theorem pwqStateMem_congr_ptrs {p : BitVec 64} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {a0 a1 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : BitVec 64}
    (h0 : st.pPoolPHi = a0) (h1 : st.pPoolBeta = a1) (h4 : st.pWork2n = a4)
    (h5 : st.pColNormHi = a5) (h6 : st.pColNormOk = a6) (h7 : st.pStackAssign = a7)
    (h8 : st.pStackMm = a8) (h9 : st.pClG = a9) (h10 : st.pMpMax = a10)
    (h11 : st.pMpCnt = a11) (h12 : st.pCjBuf = a12) (h13 : st.pDhpBuf = a13)
    (h14 : st.pTmpBeta = a14) :
    PwqStateMem p st sb =
      (array64 p (pwqStList st) ⋆ array64 a0 sb.poolPHiWs ⋆ array64 a1 sb.poolBetaWs ⋆
        array64 a4 sb.w2nWs ⋆ array64 a5 sb.colNormHiWs ⋆ array (t := i8) a6 sb.colNormOkBs ⋆
        array (t := i8) a7 sb.stackAssignBs ⋆ array64 a8 sb.stackMmWs ⋆
        array64 a9 sb.clGWs ⋆ array64 a10 sb.mpMaxWs ⋆ array64 a11 sb.mpCntWs ⋆
        array64 a12 sb.cjWs ⋆ array64 a13 sb.dhpWs ⋆ array64 a14 sb.tmpBetaWs) := by
  subst h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14; rfl

private theorem sep4_congr {A A' B B' C C' D : Mem 64 → Prop} {m : Mem 64}
    (hA : A = A') (hB : B = B') (hC : C = C') (hm : (A ⋆ B ⋆ C ⋆ D) m) :
    (A' ⋆ B' ⋆ C' ⋆ D) m := hA ▸ hB ▸ hC ▸ hm

private theorem sep_congr_left {A A' B : Mem 64 → Prop} {m : Mem 64}
    (hA : A = A') (hm : (A ⋆ B) m) : (A' ⋆ B) m := hA ▸ hm

theorem pwq_cb_obbt_mk_pack_yes {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenPwqProbStruct} {pbP : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {sb0 : PwqBufs} {R : Mem 64 → Prop}
    (hPp : P.p = ph3.toNat)
    (hLayout : ParsedPwqProbLayout probPtr pws psP pbP)
    (hValP : ValidatedPwqProb psP pbP P ch)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hsb0Wf : PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW effHi' : List (BitVec 64)) (sb : PwqBufs)
      (tailBs' : List UInt8), hdrW.length = 8 → probW.length = 13 → stW.length = 38 →
      effHi'.length = ph3.toNat →
      PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
          (pwq1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o9) sb.clGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb.mpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.mpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.dhpWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tmpBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) effHi' ⋆
         bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs') = bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    let psEff : BwenPwqProbStruct := { psP with pHi := workPtr + BitVec.ofNat 64 L.o15 }
    let Rtail : Mem 64 → Prop :=
      array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 38 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    PwqCbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail := by
  intro L psEff Rtail
  have hProbBytes := (parsedPwqProb_bytes_eq hLayout).2.2.2.2.2.2.2.2.2.2.2
  have hhiLP : pbP.hiWs.length = ph3.toNat := by rw [← hPp]; exact hValP.hhiL
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    exact (hWorkRejoin ows psEff.toWords stW' pbP.hiWs sb0 tailBs how rfl hstL' hhiLP hsb0Wf
      rfl).elim fun wb' hwb => by
      refine hQ 0#64 wb' m' hwb.1 (Or.inl rfl) ?_ (fun h => nomatch h)
      unfold pwqCbBufsEffSh Shield PwqProbMem BwenPwqProbMem at hm'
      dsimp only [Rtail] at hm'
      exact sep4_congr (hProbBytes.symm.trans (congrArg (bytes probPtr) hpwsB)) hCertArr.symm
        hwb.2.2.2.2 (pwq_cb_obbt_pack_err_yes ▸ hm')
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR hhiRL _ hWfR0 hmF
    exact (hWorkRejoin ows psEff.toWords (pwqStList stR) pbR.hiWs sbR tailBs how rfl rfl hhiRL
      hWfR0 rfl).elim fun wb' hwb => by
      refine ⟨wb', hwb.1, hwb.2.1, hwb.2.2.1, hwb.2.2.2.1, ?_⟩
      rw [pwqProbMem_congr_bufs hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR,
        pwqStateMem_congr_ptrs h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14] at hmF
      dsimp only [Rtail] at hmF
      exact sep4_congr (hProbBytes.symm.trans (congrArg (bytes probPtr) hpwsB)) hCertArr.symm
        hwb.2.2.2.2 (pwq_cb_obbt_pack_cb_yes ▸ hmF)

theorem pwq_cb_obbt_mk_pack_no {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws effHi0 : List (BitVec 64)}
    {psP : BwenPwqProbStruct} {pbP : PwqProbBufs}
    {sb0 : PwqBufs} {R : Mem 64 → Prop}
    (hobF : pwq1HasObbt flagsBit = false) (heffL : effHi0.length = ph3.toNat)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSpEq :
      (bytes probPtr (bytes64 pws) ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 (64 +
        pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit * ph3.toNat * 8)) psP) =
      (PwqProbMem (workPtr + BitVec.ofNat 64 (64 + pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit *
        ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hsb0Wf : PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW effHi' : List (BitVec 64)) (sb : PwqBufs)
      (tailBs' : List UInt8), hdrW.length = 8 → probW.length = 13 → stW.length = 38 →
      effHi'.length = ph3.toNat →
      PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
          (pwq1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o9) sb.clGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb.mpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.mpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.dhpWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tmpBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) effHi' ⋆
         bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs') = bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    let Rtail : Mem 64 → Prop :=
      array64 (workPtr + BitVec.ofNat 64 L.o15) effHi0 ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 L.o16) tailBs ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 38 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 psP pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    PwqCbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psP pbP R Rtail := by
  intro L Rtail
  have ho2Def : L.o2 = 64 + pwq1PoolM flagsBit * 8 + pwq1PoolM flagsBit * ph3.toNat * 8 := rfl
  have hProb : (PwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psP pbP ⋆
      array64 probPtr (pws.take 8)) =
      (bytes probPtr pb ⋆ BwenPwqProbMem (workPtr + BitVec.ofNat 64 L.o2) psP) := by
    rw [ho2Def, ← hProbSpEq, hpwsB, ← ho2Def]
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    exact (hWorkRejoin ows psP.toWords stW' effHi0 sb0 tailBs how rfl hstL' heffL hsb0Wf rfl).elim
      fun wb' hwb => by
      refine hQ 0#64 wb' m' hwb.1 (Or.inl rfl) ?_ (fun h => nomatch h)
      unfold pwqCbBufsEffSh Shield at hm'; dsimp only [Rtail] at hm'
      have h1 := sep_congr_left hProb (pwq_cb_obbt_pack_err_no ▸ hm')
      unfold BwenPwqProbMem at h1
      exact sep4_congr rfl hCertArr.symm hwb.2.2.2.2 (pwq_cb_err_out_no ▸ h1)
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR _ hnoOb hWfR0 hmF
    have hpbEq : pbR = pbP := by
      cases pbR; cases pbP; dsimp only at hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR
      have hhiEq := hnoOb hobF; dsimp only at hhiEq
      subst hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR hhiEq; rfl
    subst hpbEq
    exact (hWorkRejoin ows psP.toWords (pwqStList stR) effHi0 sbR tailBs how rfl rfl heffL hWfR0
      rfl).elim fun wb' hwb => by
      refine ⟨wb', hwb.1, hwb.2.1, hwb.2.2.1, hwb.2.2.2.1, ?_⟩
      rw [pwqStateMem_congr_ptrs h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14] at hmF
      dsimp only [Rtail] at hmF
      have h1 := sep_congr_left hProb (pwq_cb_obbt_pack_cb_no ▸ hmF)
      unfold BwenPwqProbMem at h1
      exact sep4_congr rfl hCertArr.symm hwb.2.2.2.2 (pwq_cb_pack_out_no ▸ h1)

/-! ## 4. Inline `has_obbt` Upper-Bound Copy Loop WP -/

theorem pwq_cb_obbt_copy_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr probPtr effPtr pBV : BitVec 64} {psP : BwenPwqProbStruct}
    {stW1 hiWs effHi0 : List (BitVec 64)} {Rcopy : Mem 64 → Prop} {m1 : Mem 64}
    {hCmp : Ty.bool = i64.mask} {Jobbt : Cont []}
    (hpM : pBV.toNat ≤ pwq1MaxP) (hst20 : 20 < stW1.length)
    (hst20Val : stW1[20]'hst20 = effPtr)
    (hhiL : hiWs.length = pBV.toNat) (heffL : effHi0.length = pBV.toNat)
    (hmLoop0 : (array64 stPtr stW1 ⋆ array64 probPtr psP.toWords ⋆
      array64 psP.pHi hiWs ⋆ array64 effPtr effHi0 ⋆ Rcopy) m1)
    (hJobbt : ∀ m',
      (array64 stPtr stW1 ⋆ array64 probPtr ({ psP with pHi := effPtr }).toWords ⋆
        array64 psP.pHi hiWs ⋆ array64 effPtr hiWs ⋆ Rcopy) m' →
      wp Γ Q X (Expr.jump Jobbt PUnit.unit) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool hCmp,
                      args := (.var p.fst, .var pBV, ()) } fun p1 =>
          Expr.jnz (.var p1.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (.var stPtr, .imm 160, ()) } fun p2 =>
            Expr.load i64 (.var p2.fst) fun ld1 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (.var p.fst, .imm 8, ()) } fun p3 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var ld1, .var p3.fst, ()) } fun p4 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var probPtr, .imm 96, ()) } fun p5 =>
            Expr.load i64 (.var p5.fst) fun ld2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (.var p.fst, .imm 8, ()) } fun p6 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var ld2, .var p6.fst, ()) } fun p7 =>
            Expr.load f64 (.var p7.fst) fun ld3 =>
            Expr.store (.var ld3) (.var p4.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (.var p.fst, .imm 1, ()) } fun p8 =>
              Expr.jump Js.fst (.var p8.fst, ())))
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (.var stPtr, .imm 160, ()) } fun p9 =>
            Expr.load i64 (.var p9.fst) fun ld4 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var probPtr, .imm 96, ()) } fun p10 =>
            Expr.store (t := i64) (.var ld4) (.var p10.fst) (Expr.jump Jobbt ())))
          Blocks.nil)
        fun Js => Expr.jump Js.fst (.imm 0, ())) m1 := by
  let probHead : List (BitVec 64) :=
    [psP.n, psP.p, psP.pX, psP.pY, psP.pWPos, psP.pWNeg, psP.pDLo, psP.pDHi,
     psP.pLamPos, psP.pLamNeg, psP.pRho, psP.pLo]
  have hProbSplit : ∀ x : BitVec 64,
      array64 probPtr ({ psP with pHi := x }).toWords =
        (array64 probPtr probHead ⋆ cell64 (probPtr + 96#64) x) := fun x => by
    change array64 probPtr (probHead ++ [x]) = _
    rw [array64_append, array64_one]; rfl
  let R0 : Mem 64 → Prop := array64 probPtr probHead ⋆ Rcopy
  have hm0 : (array64 stPtr stW1 ⋆ cell64 (probPtr + 96#64) psP.pHi ⋆
      array64 psP.pHi hiWs ⋆ array64 effPtr effHi0 ⋆ R0) m1 := by
    have h0 := hProbSplit psP.pHi
    rw [show ({ psP with pHi := psP.pHi } : BwenPwqProbStruct) = psP from rfl] at h0
    rw [h0] at hmLoop0; exact sep_cast hmLoop0 (by dsimp only [R0]; fperm)
  refine wp_loop_inv (ts := [i64])
    (fun (jjBV, ()) mL =>
      ∃ effHi : List (BitVec 64),
        (array64 stPtr stW1 ⋆ cell64 (probPtr + 96#64) psP.pHi ⋆
          array64 psP.pHi hiWs ⋆ array64 effPtr effHi ⋆ R0) mL ∧
        effHi.length = pBV.toNat ∧ jjBV.toNat ≤ pBV.toNat ∧
        ∀ k < jjBV.toNat, effHi.getD k 0#64 = hiWs.getD k 0#64)
    (fun (jjBV, ()) _ => pBV.toNat - jjBV.toNat)
    (fun _ hJcp =>
      head_wp_jump rfl rfl (hJcp (0#64, ()) m1 ⟨effHi0, hm0, heffL, Nat.zero_le _,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun _ (jjBV, ()) mL ⟨effHi, hmL, heffCurL, _hjjLe, hjjEq⟩ ihcp => ?_)
  c0_hsplit_nobound
  · have hjjLt : jjBV.toNat < pBV.toNat := hc
    have hjj1 := FC.Ext.bv64_add1_toNat (x := jjBV)
      (Nat.lt_of_le_of_lt hjjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have h8jj : jjBV * 8#64 = BitVec.ofNat 64 (8 * jjBV.toNat) := by
      have hjj30 : jjBV.toNat < 2 ^ 30 :=
        Nat.lt_of_lt_of_le hjjLt (Nat.le_trans hpM (by decide))
      rw [bv64_mul_ofNat_right (by decide) hjj30, Nat.mul_comm]
    c0_hfast_nogrp_nobound
    refine head_wp_load (addr := stPtr + BitVec.ofNat 64 (8 * 20)) rfl
      (loadVal_array64 hst20 (sep_cast hmL (by fperm))) ?_
    rw [hst20Val]
    c0_hfast_nogrp_nobound
    have hmPhiCell : (cell64 (probPtr + 96#64) psP.pHi ⋆
        (array64 stPtr stW1 ⋆ array64 psP.pHi hiWs ⋆ array64 effPtr effHi ⋆ R0)) mL :=
      sep_cast hmL (by fperm)
    refine head_wp_load rfl (loadVal_cell64 hmPhiCell) ?_
    c0_hfast_nogrp_nobound
    have hmHi : (array64 psP.pHi hiWs ⋆
        (array64 stPtr stW1 ⋆ cell64 (probPtr + 96#64) psP.pHi ⋆ array64 effPtr effHi ⋆ R0)) mL :=
      sep_cast hmL (by fperm)
    refine head_wp_load (addr := psP.pHi + BitVec.ofNat 64 (8 * jjBV.toNat))
      (congrArg (psP.pHi + ·) h8jj) (loadVal_f64_array64 (hhiL ▸ hjjLt) hmHi) ?_
    have hmEff : (array64 effPtr effHi ⋆
        (array64 stPtr stW1 ⋆ cell64 (probPtr + 96#64) psP.pHi ⋆ array64 psP.pHi hiWs ⋆ R0)) mL :=
      sep_cast hmL (by fperm)
    refine head_wp_store (v := .var _) (a := .var _) (val := hiWs[jjBV.toNat]'(hhiL ▸ hjjLt))
      (addr := effPtr + BitVec.ofNat 64 (8 * jjBV.toNat)) rfl (congrArg (effPtr + ·) h8jj)
      (store_f64_array64 _ (heffCurL ▸ hjjLt) hmEff) fun mPost hmPost => ?_
    c0_hfast_nogrp_nobound
    refine ihcp (jjBV + 1#64, ()) mPost
      (by dsimp only; rw [hjj1]; exact Nat.sub_lt_sub_left hjjLt (Nat.lt_succ_self _))
      ⟨effHi.set jjBV.toNat (hiWs[jjBV.toNat]'(hhiL ▸ hjjLt)),
       sep_cast hmPost (by fperm), by rw [List.length_set, heffCurL],
       by rw [hjj1]; exact hjjLt, fun k hk => ?_⟩
    rw [hjj1] at hk
    rw [L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ (heffCurL ▸ hjjLt)]
    by_cases hkj : k = jjBV.toNat
    · rw [ite_eq_left hkj, hkj]; exact getElem_eq_getD hiWs 0#64 (hhiL ▸ hjjLt) rfl
    · rw [ite_eq_right hkj]; exact hjjEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  · have hjjDone : pBV.toNat ≤ jjBV.toNat := Nat.le_of_not_lt hc
    have heffEq : effHi = hiWs := by
      apply List.ext_getElem (heffCurL.trans hhiL.symm)
      intro k hk1 hk2
      rw [getElem_eq_getD effHi 0#64 hk1 rfl, getElem_eq_getD hiWs 0#64 hk2 rfl]
      exact hjjEq k (Nat.lt_of_lt_of_le (heffCurL ▸ hk1) hjjDone)
    rw [heffEq] at hmL
    c0_hfast_nogrp_nobound
    refine head_wp_load (addr := stPtr + BitVec.ofNat 64 (8 * 20)) rfl
      (loadVal_array64 hst20 (sep_cast hmL (by fperm))) ?_
    rw [hst20Val]
    c0_hfast_nogrp_nobound
    have hmPhiCell : (cell64 (probPtr + 96#64) psP.pHi ⋆
        (array64 stPtr stW1 ⋆ array64 psP.pHi hiWs ⋆ array64 effPtr hiWs ⋆ R0)) mL :=
      sep_cast hmL (by fperm)
    refine head_wp_store (t := i64) (val := effPtr) (addr := probPtr + 96#64)
      rfl rfl (store_cell64 effPtr hmPhiCell) fun m' hm' => ?_
    refine hJobbt m' ?_
    rw [hProbSplit]; exact sep_cast hm' (by dsimp only [R0]; fperm)

/-! ## 5. Post-Unseen-X Gap Check, Output Writes, & Full `pwq_cb_after_cs_wp` -/

private theorem wp_cb_cnOk_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {stPtr pCnOk ph3 : BitVec 64} {cnOk0 : List (BitVec 8)} {R : Mem 64 → Prop}
    {hCmp : Ty.bool = i64.mask} {kAfter : Expr Val Cont [i64]}
    (hpM : ph3.toNat ≤ pwq1MaxP) (hlen0 : cnOk0.length = bwenAlign8 ph3.toNat)
    (hm0 : (cell64 (stPtr + 88#64) pCnOk ⋆ (array (t := i8) pCnOk cnOk0 ⋆ R)) m0)
    (hk : ∀ (cnOk : List (BitVec 8)) (m' : Mem 64),
      (cell64 (stPtr + 88#64) pCnOk ⋆ (array (t := i8) pCnOk cnOk ⋆ R)) m' →
      cnOk.length = bwenAlign8 ph3.toNat → (∀ k < ph3.toNat, cnOk.getD k 0#8 = 0#8) →
      wp Γ Q X kAfter m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i64 .bool hCmp, (.var p.1, .var ph3, ())⟩ fun p1 =>
        .jnz (.var p1.1)
          (.let_ ⟨.add i64, (.var stPtr, .imm 88, ())⟩ fun p2 =>
           .load i64 (.var p2.1) fun ld =>
           .let_ ⟨.add i64, (.var ld, .var p.1, ())⟩ fun p3 =>
           .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p4 =>
           .store (.var p4.1) (.var p3.1)
             (.let_ ⟨.add i64, (.var p.1, .imm 1, ())⟩ fun p5 =>
              .jump Js.1 (.var p5.1, ())))
          kAfter) .nil)
        fun Js => .jump Js.1 (.imm 0, ())) m0 := by
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mC =>
      ∃ cnOk : List (BitVec 8),
        (cell64 (stPtr + 88#64) pCnOk ⋆ (array (t := i8) pCnOk cnOk ⋆ R)) mC ∧
        cnOk.length = bwenAlign8 ph3.toNat ∧ jBV.toNat ≤ ph3.toNat ∧
        ∀ k < jBV.toNat, cnOk.getD k 0#8 = 0#8)
    (fun (jBV, ()) _ => ph3.toNat - jBV.toNat)
    (fun _ hJc => head_wp_jump rfl rfl (hJc (0#64, ()) m0 ⟨cnOk0, hm0, hlen0, Nat.zero_le _,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun _ (jBV, ()) mC ⟨cnOk, hmC, hcnOkL, _hjLe, hcnZero⟩ ihc => ?_)
  c0_hsplit_nobound
  · have hjLt : jBV.toNat < ph3.toNat := hc
    have hj1 := FC.Ext.bv64_add1_toNat (x := jBV)
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have hjLtLen : jBV.toNat < cnOk.length :=
      hcnOkL ▸ Nat.lt_of_lt_of_le hjLt (n_le_align8 ph3.toNat)
    c0_hfast_nogrp_nobound
    refine head_wp_load rfl (loadVal_cell64 hmC) ?_
    c0_hfast_nogrp_nobound
    have hmArr : (array (t := i8) pCnOk cnOk ⋆ (cell64 (stPtr + 88#64) pCnOk ⋆ R)) mC :=
      sep_cast hmC (by fperm)
    have hAddr : pCnOk + jBV = pCnOk + BitVec.ofNat 64 (i8.bytes * jBV.toNat) := by
      change pCnOk + jBV = pCnOk + BitVec.ofNat 64 (1 * jBV.toNat)
      rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine head_wp_store (t := i8) (val := 0#8)
      (addr := pCnOk + BitVec.ofNat 64 (i8.bytes * jBV.toNat)) rfl hAddr
      (store_array (t := i8) 0#8 (by decide) hjLtLen hmArr) fun m' hm' => ?_
    c0_hfast_nogrp_nobound
    refine ihc (jBV + 1#64, ()) m'
      (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
      ⟨cnOk.set jBV.toNat 0#8, sep_cast hm' (by fperm),
       by rw [List.length_set, hcnOkL], by rw [hj1]; exact hjLt, fun k hk => ?_⟩
    rw [hj1] at hk; rw [L0Card.MathHelpers.Kit.list_set_getD_eq _ _ _ _ _ hjLtLen]
    by_cases hkj : k = jBV.toNat
    · rw [ite_eq_left hkj]
    · rw [ite_eq_right hkj]; exact hcnZero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  · exact hk cnOk mC hmC hcnOkL fun k hk =>
      hcnZero k (Nat.lt_of_lt_of_le hk (Nat.le_of_not_lt hc))

private theorem wp_cb_unseen_x_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hNorm2 : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {workPtr probPtr stPtr pX pCnOk ph2 ph3 lo0 hi0 : BitVec 64}
    {P : UnifiedProb} {pbR : PwqProbBufs} {colNormHiWs : List (BitVec 64)}
    {cnOkBs : List (BitVec 8)} {Rloop : Mem 64 → Prop} {mR : Mem 64}
    {hCmp : Ty.bool = i64.mask} {hCmp32 : Ty.bool = i32.mask} {kOut : Expr Val Cont [i64]}
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hnM : P.n ≤ pwq1MaxDim) (hpM : P.p ≤ pwq1MaxP)
    (hxL : pbR.xWs.length = P.n * P.p) (hcnL : cnOkBs.length = bwenAlign8 P.p)
    (hCnR : PwqColNormCacheOk P pbR colNormHiWs cnOkBs)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
      cell64 (stPtr + 40#64) lo0 ⋆ cell64 (stPtr + 48#64) hi0 ⋆
      cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop) mR)
    (hFail : ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64] ⋆
        cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
        cell64 (stPtr + 40#64) lo' ⋆ cell64 (stPtr + 48#64) hi' ⋆
        cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
      (∀ (i : Fin P.n) (j : Fin P.p),
        f64IsFinite (pbR.xWs.getD (j.val * P.n + i.val) 0#64) = true) →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
        cell64 (stPtr + 40#64) lo' ⋆ cell64 (stPtr + 48#64) hi' ⋆
        cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop) m' →
      wp Γ Q X kOut m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i64 .bool hCmp, (.var p.1, .var ph3, ())⟩ fun p1 =>
        .jnz (.var p1.1)
          (.group (sig := [[]]) (fun _ => .cons (fun _ =>
            .let_ ⟨.add i64, (.var p.1, .imm 1, ())⟩ fun pNext =>
            .jump Js.1 (.var pNext.1, ())) .nil) fun Jj =>
           .let_ ⟨.add i64, (.var stPtr, .imm 88, ())⟩ fun p2 =>
           .load i64 (.var p2.1) fun ldCn =>
           .let_ ⟨.add i64, (.var ldCn, .var p.1, ())⟩ fun p3 =>
           .load i8 (.var p3.1) fun ldB =>
           .let_ ⟨.zext 8 32, (.var ldB, ())⟩ fun p4z =>
           .let_ ⟨.cmp .eq i32 .bool hCmp32, (.var p4z.1, .imm 0, ())⟩ fun p4 =>
           .jnz (.var p4.1)
             (.let_ ⟨.add i64, (.var probPtr, .imm 16, ())⟩ fun p5 =>
              .load i64 (.var p5.1) fun ldX =>
              .let_ ⟨.mul i64, (.var p.1, .var ph2, ())⟩ fun p6 =>
              .let_ ⟨.mul i64, (.var p6.1, .imm 8, ())⟩ fun p7 =>
              .let_ ⟨.add i64, (.var ldX, .var p7.1, ())⟩ fun p8 =>
              .let_ ⟨.add i64, (.var stPtr, .imm 40, ())⟩ fun p9 =>
              .let_ ⟨.add i64, (.var stPtr, .imm 48, ())⟩ fun p10 =>
              .call (as := [i64, i64, i64, i64]) (bs := [.bool]) "iv_norm2_sq_f64"
                (.var p8.1, .var ph2, .var p9.1, .var p10.1, ()) fun okN =>
              .jnz (.var okN.1) (.jump Jj.1 ())
                (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Je =>
                  .let_ ⟨.add i64, (.var workPtr, .imm 32, ())⟩ fun pE =>
                  .store (t := i64) (.imm 1) (.var pE.1) (.jump Je.1 ())))
             (.jump Jj.1 ()))
          kOut) .nil)
        fun Js => .jump Js.1 (.imm 0, ())) mR := by
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mC =>
      ∃ loC hiC : BitVec 64,
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
          cell64 (stPtr + 40#64) loC ⋆ cell64 (stPtr + 48#64) hiC ⋆
          cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop) mC ∧
        jBV.toNat ≤ P.p ∧
        ∀ (k : Fin P.p), k.val < jBV.toNat → ∀ i : Fin P.n,
          f64IsFinite (pbR.xWs.getD (k.val * P.n + i.val) 0#64) = true)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun _ hJc => head_wp_jump rfl rfl (hJc (0#64, ()) mR ⟨lo0, hi0, hm0, Nat.zero_le _,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun _ (jBV, ()) mC ⟨loC, hiC, hmC, _hjLe, hFinSoFar⟩ ihc => ?_)
  c0_hsplit_nobound
  · have hjLt : jBV.toNat < P.p := hPp ▸ hc
    have hj1 := FC.Ext.bv64_add1_toNat (x := jBV)
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    refine wp_join_group
      (fun () mN =>
        ∃ loN hiN : BitVec 64,
          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
            cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
            cell64 (stPtr + 40#64) loN ⋆ cell64 (stPtr + 48#64) hiN ⋆
            cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop) mN ∧
          ∀ i : Fin P.n, f64IsFinite (pbR.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true)
      (fun _ () mN ⟨loN, hiN, hmN, hColFin⟩ => by
        c0_hfast_nogrp_nobound
        refine ihc (jBV + 1#64, ()) mN
          (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
          ⟨loN, hiN, hmN, by rw [hj1]; exact hjLt, fun k hk => ?_⟩
        rw [hj1] at hk
        by_cases hkj : k.val = jBV.toNat
        · rw [hkj]; exact hColFin
        · exact hFinSoFar k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj))
      (fun _ hJj => ?_)
    have hjLtCn : jBV.toNat < cnOkBs.length := hcnL ▸ Nat.lt_of_lt_of_le hjLt (n_le_align8 P.p)
    c0_hfast_nogrp_nobound
    have hmCnPtr : (cell64 (stPtr + 88#64) pCnOk ⋆
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
          cell64 (stPtr + 40#64) loC ⋆ cell64 (stPtr + 48#64) hiC ⋆
          array (t := i8) pCnOk cnOkBs ⋆ Rloop)) mC := sep_cast hmC (by fperm)
    refine head_wp_load rfl (loadVal_cell64 hmCnPtr) ?_
    c0_hfast_nogrp_nobound
    have hmCnArr : (array (t := i8) pCnOk cnOkBs ⋆
        (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
          cell64 (stPtr + 40#64) loC ⋆ cell64 (stPtr + 48#64) hiC ⋆
          cell64 (stPtr + 88#64) pCnOk ⋆ Rloop)) mC := sep_cast hmC (by fperm)
    have hAddr : pCnOk + jBV = pCnOk + BitVec.ofNat 64 (i8.bytes * jBV.toNat) := by
      change pCnOk + jBV = pCnOk + BitVec.ofNat 64 (1 * jBV.toNat)
      rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine head_wp_load (t := i8) (addr := pCnOk + BitVec.ofNat 64 (i8.bytes * jBV.toNat))
      hAddr (loadVal_array (t := i8) (by decide) hjLtCn hmCnArr) ?_
    refine head_wp_zext rfl (by decide) ?_
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      have hmXPtr : (cell64 (probPtr + 16#64) pX ⋆
          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
            array64 pX pbR.xWs ⋆ cell64 (stPtr + 40#64) loC ⋆ cell64 (stPtr + 48#64) hiC ⋆
            cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop)) mC :=
        sep_cast hmC (by fperm)
      refine head_wp_load rfl (loadVal_cell64 hmXPtr) ?_
      c0_hfast_nogrp_nobound
      let colWs := (pbR.xWs.drop (jBV.toNat * P.n)).take P.n
      let Rnorm : Mem 64 → Prop :=
        array64 pX (pbR.xWs.take (jBV.toNat * P.n)) ⋆
        array64 (pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
          (pbR.xWs.drop (jBV.toNat * P.n + P.n)) ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        cell64 (probPtr + 16#64) pX ⋆
        cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop
      have hColSp := array64_col_split_pwq (base := pX) (xs := pbR.xWs) (jBV := jBV) (nBV := ph2)
        hxL hjLt hPn.symm hnM hpM
      have hmCall : (cell64 (stPtr + 40#64) loC ⋆ cell64 (stPtr + 48#64) hiC ⋆
          array64 (pX + jBV * ph2 * 8#64) colWs ⋆ Rnorm) mC := by
        rw [hColSp] at hmC; dsimp only [colWs, Rnorm]; exact sep_cast hmC (by fperm)
      refine head_wp_call
        (vs := (pX + jBV * ph2 * 8#64, ph2, stPtr + 40#64, stPtr + 48#64, ())) rfl
        (hNorm2 _ mC _ X
          ⟨colWs, loC, hiC, Rnorm, hmCall,
            hPn ▸ pwq_col_take_len hxL hjLt,
            Nat.lt_of_le_of_lt (hPn ▸ hnM) (by decide),
            fun okN lo' hi' mN hmN hPostN => ?_⟩)
      have hmN' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
          0#64] ⋆ cell64 (probPtr + 16#64) pX ⋆ array64 pX pbR.xWs ⋆
          cell64 (stPtr + 40#64) lo' ⋆ cell64 (stPtr + 48#64) hi' ⋆
          cell64 (stPtr + 88#64) pCnOk ⋆ array (t := i8) pCnOk cnOkBs ⋆ Rloop) mN := by
        rw [hColSp]; dsimp only [colWs, Rnorm] at hmN; exact sep_cast hmN (by fperm)
      cases okN
      · refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ => ?_
        refine wp_cb_err_ret0
          (ws := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64])
          (val := 1#64) rfl (by decide) (sep_cast hmN' (by fperm)) fun mF hmF =>
            hFail lo' hi' mF (sep_cast hmF (by fperm))
      · refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
        have hColFin : ∀ i : Fin P.n, f64IsFinite (pbR.xWs.getD (jBV.toNat * P.n + i.val) 0#64) =
            true := fun i => by
          have h1 := (hPostN rfl).2.2.2.1 ⟨i.val, hPn ▸ i.isLt⟩
          rwa [pwq_col_take_getD i.isLt] at h1
        exact head_wp_jump rfl rfl (hJj () mN ⟨lo', hi', hmN', hColFin⟩)
    · have hne0 : cnOkBs.getD jBV.toNat 0#8 ≠ 0#8 := fun h0 => hc (by
        rw [← getElem_eq_getD cnOkBs 0#8 hjLtCn rfl] at h0; rw [h0]; rfl)
      exact head_wp_jump rfl rfl (hJj () mC ⟨loC, hiC, hmC, (hCnR ⟨jBV.toNat, hjLt⟩ hne0).2.2.1⟩)
  · have hjDone : P.p ≤ jBV.toNat := hPp ▸ Nat.le_of_not_lt hc
    exact hOk loC hiC mC (fun i j => hFinSoFar j (Nat.lt_of_lt_of_le j.isLt hjDone) i) hmC

private theorem wp_cb_after_unseen_exec {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {workPtr poolMBV stPtr : BitVec 64} {stU : BwenPwqStateStruct}
    {pHiWs : List (BitVec 64)} {RoutSh : Mem 64 → Prop} {mU : Mem 64}
    (h0LtM : 0 < pHiWs.length)
    (hm : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      (cell64 (stPtr + 56#64) stU.pPoolPHi ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
        cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
        pwqStOut4Rest stPtr stU) ⋆
      array64 stU.pPoolPHi pHiWs ⋆ RoutSh) mU)
    (hErr : ∀ m', (array64 workPtr
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] ⋆
      (cell64 (stPtr + 56#64) stU.pPoolPHi ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
        cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
        pwqStOut4Rest stPtr stU) ⋆
      array64 stU.pPoolPHi pHiWs ⋆ RoutSh) m' → Q (0#64, ()) m')
    (hOk : ∀ (gapOut : BitVec 64) (m' : Mem 64),
      f64IsFinite (pHiWs[0]'h0LtM) = true → f64IsFinite gapOut = true →
      (array64 workPtr [1#64, stU.minDLo, pHiWs[0]'h0LtM, gapOut, 0#64,
        stU.leavesChecked, stU.poolLen, poolMBV] ⋆
      (cell64 (stPtr + 56#64) stU.pPoolPHi ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
        cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
        pwqStOut4Rest stPtr stU) ⋆
      array64 stU.pPoolPHi pHiWs ⋆ RoutSh) m' → Q (1#64, ()) m') :
    wp Γ Q X (pwqCbAfterUnseenSub workPtr poolMBV stPtr) mU := by
  let S : Mem 64 → Prop :=
    (cell64 (stPtr + 56#64) stU.pPoolPHi ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
      cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
      pwqStOut4Rest stPtr stU) ⋆ array64 stU.pPoolPHi pHiWs ⋆ RoutSh
  have hToS : ∀ ws' m', (array64 workPtr ws' ⋆
      (cell64 (stPtr + 56#64) stU.pPoolPHi ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
        cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
        pwqStOut4Rest stPtr stU) ⋆
      array64 stU.pPoolPHi pHiWs ⋆ RoutSh) m' ↔ (array64 workPtr ws' ⋆ S) m' :=
    fun _ _ => Iff.of_eq (congrArg (fun P : Mem 64 → Prop => P _) (by dsimp only [S]; fperm))
  have hLdPhi : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' i64 (stPtr + 56#64) = some stU.pPoolPHi := fun _ _ h =>
    loadVal_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
      cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
      pwqStOut4Rest stPtr stU ⋆ array64 stU.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdBest : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' f64 (stU.pPoolPHi + 0#64) = some (pHiWs[0]'h0LtM) := fun _ _ h =>
    loadVal_f64_array64 h0LtM (R := array64 workPtr _ ⋆
      (cell64 (stPtr + 56#64) stU.pPoolPHi ⋆ cell64 (stPtr + 224#64) stU.poolLen ⋆
        cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
        pwqStOut4Rest stPtr stU) ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdMinD : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' f64 (stPtr + 280#64) = some stU.minDLo := fun _ _ h =>
    loadVal_f64_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 56#64) stU.pPoolPHi ⋆
      cell64 (stPtr + 224#64) stU.poolLen ⋆ cell64 (stPtr + 248#64) stU.leavesChecked ⋆
      pwqStOut4Rest stPtr stU ⋆ array64 stU.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdLc : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' i64 (stPtr + 248#64) = some stU.leavesChecked := fun _ _ h =>
    loadVal_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 56#64) stU.pPoolPHi ⋆
      cell64 (stPtr + 224#64) stU.poolLen ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
      pwqStOut4Rest stPtr stU ⋆ array64 stU.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdPl : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' i64 (stPtr + 224#64) = some stU.poolLen := fun _ _ h =>
    loadVal_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 56#64) stU.pPoolPHi ⋆
      cell64 (stPtr + 248#64) stU.leavesChecked ⋆ cell64 (stPtr + 280#64) stU.minDLo ⋆
      pwqStOut4Rest stPtr stU ⋆ array64 stU.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      S) mU := (hToS _ _).mp hm
  unfold pwqCbAfterUnseenSub
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (hLdPhi _ _ hm0) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (hLdBest _ _ hm0) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (hLdMinD _ _ hm0) ?_
  refine head_wp_call (vs := (pHiWs[0]'h0LtM, stU.minDLo, ())) rfl
    (hSubHi _ mU _ X fun gapHi _ => ?_)
  refine wp_join_group (fun _ m' => m' = mU)
    (fun _ _ _ hEq => hEq ▸ wp_cb_err_ret0 (val := 5#64) rfl (by decide) hm0
      fun m' hm' => hErr m' ((hToS _ _).mpr hm'))
    (fun _ hJ => ?_)
  c0_hsplit_nobound
  · have hBestPF : f64IsFinite (pHiWs[0]'h0LtM) = true := (f64IsFinite_iff_expMask _).mpr hc
    c0_hsplit_nobound
    · have hGapF : f64IsFinite gapHi = true := (f64IsFinite_iff_expMask _).mpr hc
      refine wp_join_same_eb (ts := [f64]) (fun (g, ()) => f64IsFinite g = true)
        (fun _ hJg => by
          c0_hsplit_nobound
          · exact head_wp_jump rfl rfl (hJg (0#64, ()) f64IsFinite_zero)
          · exact head_wp_jump rfl rfl (hJg (gapHi, ()) hGapF))
        (fun _ (gapOut, ()) hGapOutF => ?_)
      refine wp_cb_wr_u64_grp 0 (val := 1#64) rfl (by decide) hm0 fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine head_wp_load rfl (hLdMinD _ _ hm1) ?_
      refine wp_cb_wr_f64_grp 1 (by decide) hm1 fun m2 hm2 => ?_
      refine wp_cb_wr_f64_grp 2 (by simp) hm2 fun m3 hm3 => ?_
      refine wp_cb_wr_f64_grp 3 (by simp) hm3 fun m4 hm4 => ?_
      refine wp_cb_wr_u64_grp 4 (val := 0#64) rfl (by simp) hm4 fun m5 hm5 => ?_
      c0_hfast_nogrp_nobound
      refine head_wp_load rfl (hLdLc _ _ hm5) ?_
      refine wp_cb_wr_u64_grp 5 (val := stU.leavesChecked) rfl (by simp) hm5 fun m6 hm6 => ?_
      c0_hfast_nogrp_nobound
      refine head_wp_load rfl (hLdPl _ _ hm6) ?_
      refine wp_cb_wr_u64_grp 6 (val := stU.poolLen) rfl (by simp) hm6 fun m7 hm7 => ?_
      refine wp_cb_wr_u64_grp 7 (val := poolMBV) rfl (by simp) hm7 fun m8 hm8 => ?_
      exact head_wp_ret rfl (hOk gapOut m8 hBestPF hGapOutF ((hToS _ _).mpr hm8))
    · exact head_wp_jump rfl rfl (hJ () mU rfl)
  · exact head_wp_jump rfl rfl (hJ () mU rfl)

theorem pwq_cb_after_unseen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr certPtr workPtr stPtr poolMBV ph3 flagsBit kBit dminBit : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {P : UnifiedProb} {ch : PwqChannels P.n} {hChV : PwqValidChannels ch}
    {stU : BwenPwqStateStruct} {sbR : PwqBufs}
    {R RoutSh : Mem 64 → Prop} {mU : Mem 64}
    (hDecP : decodePwqProbWords pws = some ⟨P, ch, hChV⟩)
    (hValidP : PwqValidProb P ch
      (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit (cws.getD 6 0#64).toNat
      (fun j => if pwq1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hcwsGe8 : 8 ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = pwc1Magic) (hVer : cws.getD 1 0#64 = pwq1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64)
    (hM1 : 1 ≤ pwq1PoolM flagsBit) (hMM : pwq1PoolM flagsBit ≤ pwq1MaxM)
    (hd1 : 1 ≤ pwq1MaxDepth flagsBit) (hdM : pwq1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hDminOk : if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hkLeP : kBit.toNat ≤ ph3.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = pwq1PoolM flagsBit)
    (hCertSp : ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (pwq1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (pwq1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64))
    (hWfR : PwqBufsWf P.n P.p poolMBV.toNat (pwq1MaxDepth flagsBit) sbR)
    (hplPos : 1 ≤ stU.poolLen.toNat) (hplLeM : stU.poolLen.toNat ≤ poolMBV.toNat)
    (hlcPos : 0 < stU.leavesChecked.toNat) (hmdFin : f64IsFinite stU.minDLo = true)
    (hPoolFinR : PoolWordsFinite P.p stU.poolLen.toNat sbR.poolPHiWs sbR.poolBetaWs)
    (hInvR : PwqPoolInv P ch (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit kBit.toNat (f64ValRat dminBit)
      (fun j => if pwq1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0)
      poolMBV.toNat (decodePool P.p sbR.poolPHiWs sbR.poolBetaWs stU.poolLen.toNat)
      (f64ValRat (cws.getD 2 0#64)) [])
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64)
    (hmUUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 stPtr (pwqStList stU) ⋆ array64 stU.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mU)
    (hPackOut : ∀ (ows : List (BitVec 64)) (mF : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 stPtr (pwqStList stU) ⋆
        array64 stU.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
          (pwq1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (pwqCbAfterUnseenSub workPtr poolMBV stPtr) mU := by
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hpHiL : sbR.poolPHiWs.length = pwq1PoolM flagsBit := by
    have h := hWfR.1; rwa [hPoolMEq] at h
  have h0LtM : 0 < sbR.poolPHiWs.length := hpHiL ▸ hM1
  rw [pwqStMem_split_out4] at hmUUnp hPackOut
  refine wp_cb_after_unseen_exec hSubHi h0LtM hmUUnp
    (fun m' hm' =>
      (hPackOut [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] m' rfl hm').elim
        fun wb' hwb =>
        hQ 0#64 wb' m' hwb.1 (Or.inl rfl) hwb.2.2.2.2 (fun h => nomatch h))
    (fun gapOut m' hBestP0 hGapOutF hm' => ?_)
  have hBestPF : f64IsFinite (sbR.poolPHiWs.getD 0 0#64) = true := by
    rwa [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
  let owsFin : List (BitVec 64) :=
    [1#64, stU.minDLo, sbR.poolPHiWs.getD 0 0#64, gapOut, 0#64,
     stU.leavesChecked, stU.poolLen, poolMBV]
  refine (hPackOut owsFin m' rfl ?_).elim fun wb' hwb =>
    hQ 1#64 wb' m' hwb.1 (Or.inr rfl) hwb.2.2.2.2 fun _ => ?_
  · dsimp only [owsFin]; rwa [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
  · refine ⟨pws, cws, owsFin, sbR.poolPHiWs, sbR.poolBetaWs,
      cws.getD 2 0#64, flagsBit, kBit, dminBit, cws.getD 6 0#64, cws.getD 7 0#64,
      stU.poolLen.toNat, pwq1PoolM flagsBit, pwq1MaxDepth flagsBit,
      hpwsB, hcwsB, hwb.2.1, hcwsGe8, hMagic, hVer, rfl, hFlagsEq.symm, hKEq.symm,
      hDminEq.symm, rfl, rfl, hTolF, hTolNN,
      ⟨hFlagsMask, ⟨P, ch, hChV⟩, hDecP⟩, rfl, hM1, hMM, rfl, hd1, hDminOk,
      rfl, rfl, hmdFin, hBestPF, hGapOutF, rfl, hlcPos,
      by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; simp,
      by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; change poolMBV.toNat =
        (BitVec.ofNat 64 (pwq1PoolM flagsBit)).toNat; rw [hPoolMEq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMM (by decide))],
      hplPos, by rw [← hPoolMEq]; exact hplLeM, fun D hDec => ?_⟩
    have hDEq : D = ⟨P, ch, hChV⟩ := Option.some.inj (hDec.symm.trans hDecP)
    subst hDEq
    have hlamEq : (fun j : Fin P.p =>
        f64ValRat (cws.getD (pwc1HdrWords + j.val) 0#64)) =
          (fun j : Fin P.p => f64ValRat (lam0Ws.getD j.val 0#64)) := funext fun j => by
      dsimp only [lam0Ws]; unfold pwc1HdrWords
      rw [hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]
    have hcompEq : (fun j : Fin P.p => if pwq1HasCompDist flagsBit then (cws.getD
      (pwc1HdrWords + P.p + j.val) 0#64).toNat else 0) =
        (fun j : Fin P.p => if pwq1HasCompDist flagsBit then (compWs.getD j.val
          0#64).toNat else 0) := funext fun j => by
      by_cases hcd : pwq1HasCompDist flagsBit = true
      · rw [ite_eq_left hcd, ite_eq_left hcd]; dsimp only [compWs]; unfold pwc1HdrWords
        rw [hCertSp.2.2.2 hcd j.val (by rw [← hPp]; exact j.isLt)]
        exact congrArg (fun k => (cws.getD k 0#64).toNat)
          (congrArg (fun x => 8 + x + j.val) hPp)
      · rw [ite_eq_right hcd, ite_eq_right hcd]
    refine ⟨hwb.2.2.1, by rw [hPp]; exact hwb.2.2.2.1, hpHiL,
      by have h := hWfR.2.1; rwa [hPoolMEq] at h,
      by rw [hPp]; exact hkLeP, by rw [hPp]; exact hdM, hPoolFinR,
      by rw [hlamEq, hcompEq]; exact hValidP,
      fun j => by
        unfold pwc1HdrWords
        rw [← hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]; exact hLam0Fin j,
      by rw [hlamEq, hcompEq, ← hPoolMEq]; exact hInvR⟩

private theorem pwq_prob_split_x (probPtr : BitVec 64) (ps : BwenPwqProbStruct) :
    array64 probPtr ps.toWords =
      (cell64 (probPtr + 16#64) ps.pX ⋆
        (array64 probPtr [ps.n, ps.p] ⋆
         array64 (probPtr + 24#64) [ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
           ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi])) := by
  unfold BwenPwqProbStruct.toWords
  have h1 := array64_split_at probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo,
    ps.pDHi, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] 2 (show 2 ≤ 13 from by decide)
  have h2 := array64_split_at (probPtr + 16#64) [ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo,
    ps.pDHi, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] 1 (show 1 ≤ 11 from by decide)
  rw [h1, show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]
  change (array64 probPtr [ps.n, ps.p] ⋆
    array64 (probPtr + 16#64) [ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi]) = _
  rw [h2, bv64_add_ofNat_assoc probPtr 16 8 (by decide),
    show BitVec.ofNat 64 (16 + 8) = 24#64 from rfl]
  change (array64 probPtr [ps.n, ps.p] ⋆ (array64 (probPtr + 16#64) [ps.pX] ⋆ _)) = _
  rw [array64_one]; ac_rfl

theorem pwq_cb_after_cs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hNorm2 : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hReplay : Γ.Has "pwq1_replay_stream" pwq1ReplayStreamSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV
      ph2 ph3 compPtrV : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP psEff : BwenPwqProbStruct} {pbP : PwqProbBufs}
    {P : UnifiedProb} {ch : PwqChannels P.n}
    {stInit : BwenPwqStateStruct} {sb0 : PwqBufs}
    {R Rtail : Mem 64 → Prop} {mCs : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if pwq1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = pwc1Magic) (hVer : cws.getD 1 0#64 = pwq1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000F0#64) = 0#64)
    (hDminOk : if pwq1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hpM : ph3.toNat ≤ pwq1MaxP)
    (hM1 : 1 ≤ pwq1PoolM flagsBit) (hMM : pwq1PoolM flagsBit ≤ pwq1MaxM)
    (hd1 : 1 ≤ pwq1MaxDepth flagsBit) (hdM : pwq1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = pwq1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = pwq1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if pwq1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedPwqProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (pwq1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (pwq1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64))
    (hValP : ValidatedPwqProb psP pbP P ch) (hValEff : ValidatedPwqProb psEff pbP P ch)
    (hObbtHyp : pwq1HasObbt flagsBit = true →
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      psEff.pHi = workPtr + BitVec.ofNat 64 L.o15)
    (hValidP : PwqValidProb P ch
      (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if pwq1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hsb0Wf : PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sb0)
    (hStFields :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      stInit.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 ∧
      stInit.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 ∧
      stInit.pWork2n = workPtr + BitVec.ofNat 64 L.o4 ∧
      stInit.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 ∧
      stInit.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 ∧
      stInit.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 ∧
      stInit.pStackMm = workPtr + BitVec.ofNat 64 L.o8 ∧
      stInit.pClG = workPtr + BitVec.ofNat 64 L.o9 ∧
      stInit.pMpMax = workPtr + BitVec.ofNat 64 L.o10 ∧
      stInit.pMpCnt = workPtr + BitVec.ofNat 64 L.o11 ∧
      stInit.pCjBuf = workPtr + BitVec.ofNat 64 L.o12 ∧
      stInit.pDhpBuf = workPtr + BitVec.ofNat 64 L.o13 ∧
      stInit.pTmpBeta = workPtr + BitVec.ofNat 64 L.o14 ∧
      stInit.pEffHi = workPtr + BitVec.ofNat 64 L.o15 ∧
      stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
      stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
      stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
      stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
      stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧
      stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
        if pwq1HasCompDist flagsBit then ph3.toNat else 0) ∧
      stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧ stInit.minDLo = ivPInfBits)
    (hCsOk : PwqCsConstsOk P.n stInit.nCoeffHi stInit.etaN)
    (hPackCb : PwqCbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R
      Rtail)
    (hmCs :
      let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
      (cell64 (workPtr + BitVec.ofNat 64 L.o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          pwqStCnOkRest (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆
          pwqCbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 psEff pbP cws sb0 Rtail)) mCs)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenPwqL0CheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
    wp Γ Q X (pwqCbAfterCsSub certPtr workPtr clenW poolMBV ph2 ph3
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV
      (workPtr + BitVec.ofNat 64 L.o3)) mCs := by
  let L := mkPwqCbOffs ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3; let o4 := L.o4; let o5 := L.o5
  let o6 := L.o6; let o7 := L.o7; let o8 := L.o8; let o9 := L.o9; let o10 := L.o10
  let o11 := L.o11; let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  change wp Γ Q X (pwqCbAfterCsSub certPtr workPtr clenW poolMBV ph2 ph3
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) mCs
  rw [pwqCbAfterCsSlice_eq]
  rcases hStFields with ⟨hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14,
    hF15, hFfl, hFk, hFm, hFd, hFnc, hFne, hFstr, hFpl, _hFsp, hFcp, hFlc, hFdm, _hFmd⟩
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hcws58 : cws.length < 2 ^ 58 := by
    have h8c : 8 * cws.length = cb.length := by rw [← hcwsB, bytes64_length]
    exact Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_trans (h8c.symm ▸ hcb60) (by decide))
  let RbufsEff : Mem 64 → Prop :=
    pwqCbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14
      psEff pbP cws sb0 Rtail
  let RcnLoopSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      pwqStCnOkRest (workPtr + BitVec.ofNat 64 o3) stInit ⋆ RbufsEff)
  have hmCs' : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
      (array (t := i8) stInit.pColNormOk sb0.colNormOkBs ⋆ RcnLoopSh)) mCs := by
    have h1 : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RcnLoopSh) mCs := hmCs
    rw [← hF6] at h1; exact sep_cast h1 (by fperm)
  clear hmCs
  unfold pwqCbAfterCsSlice
  refine wp_cb_cnOk_zero_loop hpM hsb0Wf.2.2.2.2.1 hmCs' fun cnOk mC hmC hcnOkL hcnZero => ?_
  let sbInit : PwqBufs := { sb0 with colNormOkBs := cnOk }
  have hsbInitWf : PwqBufsWf P.n P.p stInit.poolM.toNat stInit.maxDepth.toNat sbInit := by
    rw [hPn, hPp, hFm, hFd, hPoolMEq, hMaxDEq]
    exact ⟨hsb0Wf.1, hsb0Wf.2.1, hsb0Wf.2.2.1, hsb0Wf.2.2.2.1, hcnOkL,
      hsb0Wf.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hCnInit : PwqColNormCacheOk P pbP sbInit.colNormHiWs sbInit.colNormOkBs := fun j hnz =>
    absurd (hcnZero j.val (hPp ▸ j.isLt)) hnz
  let Rrep : Mem 64 → Prop :=
    array64 certPtr cws ⋆
    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆ Rtail)
  have hmRep : (PwqProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
      PwqStateMem (workPtr + BitVec.ofNat 64 o3) stInit sbInit ⋆ Rrep) mC := by
    have hmC' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆ BwenPwqStateMem (workPtr + BitVec.ofNat 64 o3) stInit ⋆
        array (t := i8) stInit.pColNormOk cnOk ⋆ RbufsEff) mC := by
      rw [pwqStMem_split_cnOk]; dsimp only [RcnLoopSh] at hmC; unfold Shield at hmC
      exact sep_cast hmC (by fperm)
    rw [hF6] at hmC'
    dsimp only [RbufsEff] at hmC'; unfold pwqCbBufsEffSh Shield at hmC'
    rw [pwqStateMem_congr_ptrs hF0 hF1 hF4 hF5 hF6 hF7 hF8 hF9 hF10 hF11 hF12 hF13 hF14]
    dsimp only [sbInit, Rrep]; unfold BwenPwqStateMem at hmC'; rw [pwqStList_eq] at hmC'
    exact pwq_cb_cs_rep_eff ▸ hmC'
  have hCertRoRep : PwqCertRo stInit.flags (certPtr + 64#64) compPtrV certPtr
      lam0Ws compWs cws Rrep := by
    rw [hFfl, hCompPtrEq]; dsimp only [lam0Ws, compWs, Rrep]
    exact array64_cert_to_pwqCertRo hpM hcwsTail
  have hTailLt64 :
      8 + ph3.toNat + (if pwq1HasCompDist flagsBit then ph3.toNat else 0) < 2 ^ 64 := by
    have h1 : (if pwq1HasCompDist flagsBit then ph3.toNat else 0) ≤ ph3.toNat := by
      by_cases h : pwq1HasCompDist flagsBit = true <;> simp [h]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hpM 8) (Nat.le_trans h1 hpM))
      (by decide)
  have hAlignLt64 : bwenAlign8 ph3.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (nat_bwenAlign8_ub hpM) (by decide)
  refine head_wp_call
    (vs := (workPtr + BitVec.ofNat 64 o2, certPtr + 64#64, compPtrV, certPtr, clenW,
      workPtr + BitVec.ofNat 64 o3, ())) rfl
    (hReplay _ mC _ X
      ⟨psEff, pbP, P, ch, lam0Ws, compWs, cws, stInit, sbInit, Rrep, hmRep,
        hCertRoRep, hValEff, by rw [hPp]; exact hCertSp.1,
        fun hcd => by rw [hFfl] at hcd; rw [hPp]; exact hCertSp.2.1 hcd,
        hclenDiv, hcwsGe8, hcws58, by rw [hFfl, hFlagsEq], by rw [hFne, hNeEq],
        by rw [hFcp, hFfl, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64]; rfl,
        by rw [hFcp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64, hclenDiv]; exact hcwsTail,
        hTolF, hTolNN, hsbInitWf,
        by rw [hFstr, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlignLt64],
        by rw [hFk, hPp]; exact hkLeP,
        by rw [hFm, hPoolMEq]; exact hM1, by rw [hFm, hPoolMEq]; exact hMM,
        by rw [hFd, hMaxDEq]; exact hd1, by rw [hFd, hMaxDEq, hPp]; exact hdM,
        hFpl, hFlc, hCsOk, hCnInit,
        fun hob => by rw [hFfl] at hob; rw [hF15]; exact hObbtHyp hob,
        fun hme => by rw [hFfl] at hme; rw [ite_eq_left hme] at hDminOk; rw [hFdm]; exact hDminOk,
        ⟨by rw [hFfl, hFnc]; exact hValidP, hLam0Fin⟩,
        fun okR pbR stR sbR mR hPtR hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR hhiRL
          hnoObR hWfR hmR hRepPost => ?_⟩)
  have hWfR0 : PwqBufsWf ph2.toNat ph3.toNat (pwq1PoolM flagsBit) (pwq1MaxDepth flagsBit) sbR := by
    rw [← hPn, ← hPp, ← hPoolMEq, ← hMaxDEq, ← hFm, ← hFd]; exact hWfR
  have hPackSt : ∀ (stF : BwenPwqStateStruct), PwqPtEq stF stInit →
      ∀ (ows : List (BitVec 64)) (mF' : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 o3) (pwqStList stF) ⋆
        array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        pwqCbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * pwq1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * pwq1PoolM flagsBit)).take (8 *
          (pwq1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF' := by
    intro stF hPtF ows mF' howL hmF'
    refine hPackCb ows pbR stF sbR mF' howL
      (hPtF.1.trans hF0) (hPtF.2.1.trans hF1) (hPtF.2.2.1.trans hF4)
      (hPtF.2.2.2.1.trans hF5) (hPtF.2.2.2.2.1.trans hF6) (hPtF.2.2.2.2.2.1.trans hF7)
      (hPtF.2.2.2.2.2.2.1.trans hF8) (hPtF.2.2.2.2.2.2.2.1.trans hF9)
      (hPtF.2.2.2.2.2.2.2.2.1.trans hF10) (hPtF.2.2.2.2.2.2.2.2.2.1.trans hF11)
      (hPtF.2.2.2.2.2.2.2.2.2.2.1.trans hF12) (hPtF.2.2.2.2.2.2.2.2.2.2.2.1.trans hF13)
      (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF14)
      hxR hyR hwpR hwnR hdlR hdhR hlpR hlnR hrhoR hloR (by rw [← hPp]; exact hhiRL)
      (fun hno => hnoObR (by rw [hFfl]; exact hno)) hWfR0 ?_
    unfold PwqStateMem BwenPwqStateMem; rw [pwqStList_eq]
    unfold pwqCbOutEffSh Shield at hmF'; exact pwq_cb_out_eff_pack ▸ hmF'
  have hUnpMem : ∀ (stF : BwenPwqStateStruct) (mF : Mem 64),
      (PwqProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
        PwqStateMem (workPtr + BitVec.ofNat 64 o3) stF sbR ⋆ Rrep) mF →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 (workPtr + BitVec.ofNat 64 o3) (pwqStList stF) ⋆
        array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        pwqCbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF := by
    intro stF mF hmF
    unfold PwqStateMem BwenPwqStateMem at hmF; rw [pwqStList_eq] at hmF
    dsimp only [Rrep] at hmF; unfold pwqCbOutEffSh Shield; exact pwq_cb_out_eff_unpack ▸ hmF
  cases okR
  · refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ => ?_
    have hmErr := hUnpMem stR mR hmR
    rw [pwqStMem_split_err] at hmErr
    refine wp_cb_st_err_ret0
      (ws := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64])
      (by decide) (sep_cast hmErr (by fperm)) fun m' hm' => ?_
    have hm'' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stR.cert.err_code,
        0#64, 0#64, 0#64] ⋆ array64 (workPtr + BitVec.ofNat 64 o3) (pwqStList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆
        pwqCbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws Rtail) m' := by
      rw [pwqStMem_split_err]; exact sep_cast hm' (by fperm)
    exact (hPackSt stR hPtR _ m' rfl hm'').elim fun wb' hwb =>
      hQ 0#64 wb' m' hwb.1 (Or.inl rfl) hwb.2.2.2.2 (fun h => nomatch h)
  · refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
    obtain ⟨hplPos, hplLeM, hlcPos, hmdFin, hCnR, hPoolFinR, _, hInvR⟩ := hRepPost rfl
    let Rloop : Mem 64 → Prop :=
      Shield (array64 (workPtr + BitVec.ofNat 64 o2) [psEff.n, psEff.p] ⋆
        array64 (workPtr + BitVec.ofNat 64 o2 + 24#64) [psEff.pY, psEff.pWPos, psEff.pWNeg,
          psEff.pDLo, psEff.pDHi, psEff.pLamPos, psEff.pLamNeg, psEff.pRho, psEff.pLo, psEff.pHi] ⋆
        array64 psEff.pY pbR.yWs ⋆ array64 psEff.pWPos pbR.wPosWs ⋆
        array64 psEff.pWNeg pbR.wNegWs ⋆ array64 psEff.pDLo pbR.dLoWs ⋆
        array64 psEff.pDHi pbR.dHiWs ⋆ array64 psEff.pLamPos pbR.lpWs ⋆
        array64 psEff.pLamNeg pbR.lnWs ⋆ array64 psEff.pRho pbR.rhoWs ⋆
        array64 psEff.pLo pbR.loWs ⋆ array64 psEff.pHi pbR.hiWs ⋆
        pwqStUnseenRest (workPtr + BitVec.ofNat 64 o3) stR ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ array64 stR.pPoolBeta sbR.poolBetaWs ⋆
        array64 stR.pWork2n sbR.w2nWs ⋆ array64 stR.pColNormHi sbR.colNormHiWs ⋆
        array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
        array64 stR.pClG sbR.clGWs ⋆ array64 stR.pMpMax sbR.mpMaxWs ⋆
        array64 stR.pMpCnt sbR.mpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
        array64 stR.pDhpBuf sbR.dhpWs ⋆ array64 stR.pTmpBeta sbR.tmpBetaWs ⋆
        array64 certPtr cws ⋆ Rtail)
    have hUnpackLoop : ∀ (ws : List (BitVec 64)) (lo' hi' : BitVec 64) (m' : Mem 64),
        (array64 workPtr ws ⋆
          cell64 (workPtr + BitVec.ofNat 64 o2 + 16#64) psEff.pX ⋆ array64 psEff.pX pbR.xWs ⋆
          cell64 (workPtr + BitVec.ofNat 64 o3 + 40#64) lo' ⋆
          cell64 (workPtr + BitVec.ofNat 64 o3 + 48#64) hi' ⋆
          cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stR.pColNormOk ⋆
          array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆ Rloop) m' →
        (array64 workPtr ws ⋆
          array64 (workPtr + BitVec.ofNat 64 o3)
            (pwqStList { stR with cert := { stR.cert with tmp_lo := lo', tmp_hi := hi' } }) ⋆
          array64 stR.pPoolPHi sbR.poolPHiWs ⋆
          pwqCbOutEffSh certPtr workPtr o2 psEff pbR
            { stR with cert := { stR.cert with tmp_lo := lo', tmp_hi := hi' } } sbR cws Rtail)
          m' := fun ws lo' hi' m' hm' => by
      dsimp only [Rloop] at hm'; unfold Shield at hm'
      rw [← pwqStMem_join_unseen]
      unfold pwqCbOutEffSh Shield PwqProbMem BwenPwqProbMem
      rw [pwq_prob_split_x]
      exact sep_cast hm' (by fperm)
    have hmLoop0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆ cell64 (workPtr + BitVec.ofNat 64 o2 + 16#64) psEff.pX ⋆ array64 psEff.pX pbR.xWs ⋆
        cell64 (workPtr + BitVec.ofNat 64 o3 + 40#64) stR.cert.tmp_lo ⋆
        cell64 (workPtr + BitVec.ofNat 64 o3 + 48#64) stR.cert.tmp_hi ⋆
        cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stR.pColNormOk ⋆
        array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆ Rloop) mR := by
      have h0 := hUnpMem stR mR hmR
      rw [pwqStMem_split_unseen] at h0
      unfold pwqCbOutEffSh Shield PwqProbMem BwenPwqProbMem at h0
      rw [pwq_prob_split_x] at h0
      dsimp only [Rloop]; unfold Shield; exact sep_cast h0 (by fperm)
    refine wp_cb_unseen_x_loop hNorm2 hPn hPp hValP.hnM hValP.hpM (hxR ▸ hValP.hxL)
      (by rw [hPp]; exact hWfR0.2.2.2.2.1) hCnR hmLoop0
      (fun lo' hi' mF hmF => by
        let stU : BwenPwqStateStruct :=
          { stR with cert := { stR.cert with tmp_lo := lo', tmp_hi := hi' } }
        exact (hPackSt stU hPtR _ mF rfl (hUnpackLoop _ lo' hi' mF hmF)).elim fun wb' hwb =>
          hQ 0#64 wb' mF hwb.1 (Or.inl rfl) hwb.2.2.2.2 (fun h => nomatch h))
      (fun lo' hi' mU hXFinR hmU => ?_)
    let stU : BwenPwqStateStruct :=
      { stR with cert := { stR.cert with tmp_lo := lo', tmp_hi := hi' } }
    have hXFinP : ∀ (i : Fin P.n) (j : Fin P.p),
        f64IsFinite (pbP.xWs.getD (j.val * P.n + i.val) 0#64) = true := by
      rwa [hxR] at hXFinR
    have hDecP := exists_decodePwqProbWords_of_validated_allXFin hLayout hValP hXFinP
    rw [hFfl, hFk, hFdm, hFm] at hInvR
    exact pwq_cb_after_unseen_wp (X := X) (stU := stU) hSubHi hDecP
      (by rw [← hNcEq]; exact hValidP) hLam0Fin hpwsB hcwsB
      hcwsGe8 hMagic hVer hTolF hTolNN hFlagsMask hM1 hMM hd1 hdM hDminOk hkLeP hPp hPoolMEq
      hCertSp (by rw [hFm, hFd, hMaxDEq] at hWfR; exact hWfR)
      hplPos (hFm ▸ hplLeM) hlcPos hmdFin hPoolFinR hInvR hFlagsEq hKEq hDminEq
      (hUnpackLoop _ lo' hi' mU hmU) (hPackSt stU hPtR) hQ

end

#assert_std3 pwq_cb_obbt_mk_pack_yes
#assert_std3 pwq_cb_obbt_mk_pack_no
#assert_std3 pwq_cb_obbt_copy_loop_wp
#assert_std3 pwq_cb_after_unseen_wp
#assert_std3 pwq_cb_after_cs_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.CheckBytesPost
