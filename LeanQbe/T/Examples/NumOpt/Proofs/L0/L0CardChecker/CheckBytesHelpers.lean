/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.CheckBytesHelpersBase
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.CheckBytesHelpers`: WP Proof for `bwen_l0_card_check_bytes` (`<=
std3`)

Verifies Function 19 (`bwen_l0_card_check_bytes`, `bwen_l0_card_checker.h:1225-1338`),
carving the caller-supplied byte buffer `work` into `pool_pHi`, `pool_beta`, `BwenL0C1Prob`,
`BwenL0C1State`, and all 14 scratch arrays, chaining `l0c1_work_bytes`, `l0c1_parse_prob_bytes`,
`l0c1_validate_prob`, and `l0c1_replay_stream`, and producing `BwenL0CardCheckerBytesWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

open CheckBytesHelpersBase

private c0_subexpr_slice! cbAfterCsSlice from cbAfterCsSub at []
  cut [k_rep at [body 0, to_jnz 1, jnzF,
    after_call "l0c1_replay_stream", to_jnz 1, jnzT,
    after_call "l0c1_certify_unseen_x", to_jnz 1, jnzT]]

private theorem bv64_add_ofNat_small {a b c : Nat} (hab : a + b = c)
    (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  subst hab
  have ha64 := nat_lt_pow64_of_pow60 ha; have hb64 := nat_lt_pow64_of_pow60 hb
  have hab64 : a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hab64]

private theorem bv64_mul_ofNat_left {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    BitVec.ofNat 64 c * x = BitVec.ofNat 64 (c * x.toNat) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : c * x.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hx)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

private theorem bv64_mul_ofNat_right {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat * c) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : x.toNat * c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hc)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

private theorem bv64_c_mul_x_mul8 {x : BitVec 64} {c : Nat}
    (hc : c ≤ 16) (hx : x.toNat ≤ 1048576) :
    BitVec.ofNat 64 c * x * 8#64 = BitVec.ofNat 64 (c * x.toNat * 8) := by
  have hc30 : c < 2 ^ 30 := Nat.lt_of_le_of_lt hc (by decide)
  have hx30 : x.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hx (by decide)
  have hcx30 : c * x.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.mul_le_mul hc hx) (by decide)
  have hcx64 : c * x.toNat < 2 ^ 64 := Nat.lt_trans hcx30 (by decide)
  have hcx' : (BitVec.ofNat 64 (c * x.toNat)).toNat < 2 ^ 30 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcx64]; exact hcx30
  rw [bv64_mul_ofNat_left hc30 hx30, bv64_mul_ofNat_right (by decide) hcx',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcx64]

public theorem cb_st_offs {ph2 ph3 maxDBV : BitVec 64}
  {maxD o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat}
    (hnM : ph2.toNat ≤ bwenMaxDim) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hdM : maxD ≤ ph3.toNat + 2) (hMaxDEq : maxDBV.toNat = maxD)
    (ho3 : o3 < 2 ^ 50)
    (ho4 : o3 + 312 = o4) (ho5 : o4 + 2 * ph2.toNat * 8 = o5) (ho6 : o5 + ph3.toNat * 8 = o6)
    (ho7 : o6 + bwenAlign8 ph3.toNat = o7) (ho8 : o7 + maxD * bwenAlign8 ph3.toNat = o8)
    (ho9 : o8 + maxD * 8 = o9) (ho10 : o9 + 16 * bwenAlign8 ph3.toNat = o10)
    (ho11 : o10 + 16 * ph2.toNat * 8 = o11) (ho12 : o11 + 1024 = o12) (ho13 : o12 + 256 = o13)
    (ho14 : o13 + 16 * ph3.toNat * 8 = o14) (ho15 : o14 + 8192 = o15) (ho16 : o15 + 8192 = o16)
    (ho17 : o16 + ph3.toNat * 8 = o17) :
    BitVec.ofNat 64 o3 + (319#64 &&& ~~~7#64) = BitVec.ofNat 64 o4 ∧
    BitVec.ofNat 64 o4 + 2#64 * ph2 * 8#64 = BitVec.ofNat 64 o5 ∧
    BitVec.ofNat 64 o5 + ph3 * 8#64 = BitVec.ofNat 64 o6 ∧
    BitVec.ofNat 64 o6 + BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o7 ∧
    BitVec.ofNat 64 o7 + maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o8 ∧
    BitVec.ofNat 64 o8 + maxDBV * 8#64 = BitVec.ofNat 64 o9 ∧
    BitVec.ofNat 64 o9 + 16#64 * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o10 ∧
    BitVec.ofNat 64 o10 + 16#64 * ph2 * 8#64 = BitVec.ofNat 64 o11 ∧
    BitVec.ofNat 64 o11 + 1024#64 = BitVec.ofNat 64 o12 ∧
    BitVec.ofNat 64 o12 + 256#64 = BitVec.ofNat 64 o13 ∧
    BitVec.ofNat 64 o13 + 16#64 * ph3 * 8#64 = BitVec.ofNat 64 o14 ∧
    BitVec.ofNat 64 o14 + 8192#64 = BitVec.ofNat 64 o15 ∧
    BitVec.ofNat 64 o15 + 8192#64 = BitVec.ofNat 64 o16 ∧
    BitVec.ofNat 64 o16 + ph3 * 8#64 = BitVec.ofNat 64 o17 := by
  have hn1M : ph2.toNat ≤ 1048576 := hnM; have hp16k : ph3.toNat ≤ 16384 := hpM
  have hp1M : ph3.toNat ≤ 1048576 := Nat.le_trans hp16k (by decide)
  have hd16k : maxD ≤ 16386 := Nat.le_trans hdM (Nat.add_le_add_right hp16k 2)
  have hStr : bwenAlign8 ph3.toNat ≤ 16391 := nat_bwenAlign8_ub hp16k
  have hStr30 : bwenAlign8 ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hStr (by decide)
  have hStr64 : bwenAlign8 ph3.toNat < 2 ^ 64 := Nat.lt_trans hStr30 (by decide)
  have hd30 : maxDBV.toNat < 2 ^ 30 := hMaxDEq ▸ Nat.lt_of_le_of_lt hd16k (by decide)
  have hp30 : ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hp16k (by decide)
  have hb4 : 312 < 2 ^ 40 := by decide
  have hb5 : 2 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn1M)) (by decide)
  have hb6 : ph3.toNat * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
  have hb7 : bwenAlign8 ph3.toNat < 2 ^ 40 := Nat.lt_of_le_of_lt hStr (by decide)
  have hb8 : maxD * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hd16k hStr) (by decide)
  have hb9 : maxD * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hd16k) (by decide)
  have hb10 : 16 * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 hStr) (by decide)
  have hb11 : 16 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 16 hn1M)) (by decide)
  have hb12 : 1024 < 2 ^ 40 := by decide
  have hb13 : 256 < 2 ^ 40 := by decide
  have hb14 : 16 * ph3.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 16 hp16k)) (by decide)
  have hb15 : 8192 < 2 ^ 40 := by decide
  have hBump : ∀ {x y z k : Nat}, x + y = z → x < 2 ^ 50 + k * 2 ^ 40 → y < 2 ^ 40 →
      z < 2 ^ 50 + (k + 1) * 2 ^ 40 := fun {x y z k} hxy hx hy => by
    have h1 : x + y < 2 ^ 50 + k * 2 ^ 40 + 2 ^ 40 := Nat.add_lt_add hx hy
    rw [hxy, Nat.add_assoc, ← Nat.succ_mul] at h1; exact h1
  have hLt60 : ∀ {x k : Nat}, k ≤ 14 → x < 2 ^ 50 + k * 2 ^ 40 → x < 2 ^ 60 := fun hk hx =>
    Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
      (by decide))
  have ho3' : o3 < 2 ^ 50 + 0 * 2 ^ 40 := ho3; have ho4' := hBump ho4 ho3' hb4
  have ho5' := hBump ho5 ho4' hb5; have ho6' := hBump ho6 ho5' hb6
  have ho7' := hBump ho7 ho6' hb7; have ho8' := hBump ho8 ho7' hb8
  have ho9' := hBump ho9 ho8' hb9; have ho10' := hBump ho10 ho9' hb10
  have ho11' := hBump ho11 ho10' hb11; have ho12' := hBump ho12 ho11' hb12
  have ho13' := hBump ho13 ho12' hb13; have ho14' := hBump ho14 ho13' hb14
  have ho15' := hBump ho15 ho14' hb15; have ho16' := hBump ho16 ho15' hb15
  have h40_60 : ∀ {b : Nat}, b < 2 ^ 40 → b < 2 ^ 60 := fun h => Nat.lt_trans h (by decide)
  have h312 : (319#64 &&& ~~~7#64 : BitVec 64) = 312#64 := by decide
  have h2n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 2) (by decide) hn1M
  have hp8 := bv64_mul_ofNat_right (x := ph3) (c := 8) (by decide) hp30
  have hdsV : maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (maxD * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_right hStr30 hd30, hMaxDEq]
  have hd8V : maxDBV * 8#64 = BitVec.ofNat 64 (maxD * 8) := by
    rw [bv64_mul_ofNat_right (by decide) hd30, hMaxDEq]
  have h16s : 16#64 * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (16 * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_left (by decide)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr64]; exact hStr30),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr64]
  have h16n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 16) (by decide) hn1M
  have h16p8 := bv64_c_mul_x_mul8 (x := ph3) (c := 16) (by decide) hp1M
  refine ⟨by rw [h312]; exact bv64_add_ofNat_small ho4 (hLt60 (by decide) ho3') (h40_60 hb4),
    by rw [h2n8]; exact bv64_add_ofNat_small ho5 (hLt60 (by decide) ho4') (h40_60 hb5),
    by rw [hp8]; exact bv64_add_ofNat_small ho6 (hLt60 (by decide) ho5') (h40_60 hb6),
    bv64_add_ofNat_small ho7 (hLt60 (by decide) ho6') (h40_60 hb7),
    by rw [hdsV]; exact bv64_add_ofNat_small ho8 (hLt60 (by decide) ho7') (h40_60 hb8),
    by rw [hd8V]; exact bv64_add_ofNat_small ho9 (hLt60 (by decide) ho8') (h40_60 hb9),
    by rw [h16s]; exact bv64_add_ofNat_small ho10 (hLt60 (by decide) ho9') (h40_60 hb10),
    by rw [h16n8]; exact bv64_add_ofNat_small ho11 (hLt60 (by decide) ho10') (h40_60 hb11),
    bv64_add_ofNat_small ho12 (hLt60 (by decide) ho11') (h40_60 hb12),
    bv64_add_ofNat_small ho13 (hLt60 (by decide) ho12') (h40_60 hb13),
    by rw [h16p8]; exact bv64_add_ofNat_small ho14 (hLt60 (by decide) ho13') (h40_60 hb14),
    bv64_add_ofNat_small ho15 (hLt60 (by decide) ho14') (h40_60 hb15),
    bv64_add_ofNat_small ho16 (hLt60 (by decide) ho15') (h40_60 hb15),
    by rw [hp8]; exact bv64_add_ofNat_small ho17 (hLt60 (by decide) ho16') (h40_60 hb6)⟩

public theorem l0c1StMem_split_cnOk (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      (cell64 (stPtr + 88#64) st.pColNormOk ⋆ l0c1StCnOkRest stPtr st) := by
  unfold BwenL0C1StateMem l0c1StCnOkRest; rw [l0c1StList_eq]
  have h1 := array64_split_at stPtr (l0c1StList st) 11 (show 11 ≤ 39 from by decide)
  have h2 := array64_split_at (stPtr + 88#64) ((l0c1StList st).drop 11) 1
    (show 1 ≤ 28 from by decide)
  rw [h1, show BitVec.ofNat 64 (8 * 11) = 88#64 from rfl, h2, List.drop_drop,
    bv64_add_ofNat_assoc stPtr 88 8 (by decide), show BitVec.ofNat 64 (88 + 8) = 96#64 from rfl]
  have he11 : ((l0c1StList st).drop 11).take 1 = [st.pColNormOk] := rfl
  rw [he11, array64_one, ← sep_assoc, sep_comm (array64 stPtr _), sep_assoc]

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_f64_cell64 h

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem wp_cb_wr_u64_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

private theorem wp_cb_wr_f64_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

private theorem wp_cb_err_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val) (h4 : 4 < ws.length)
    (hm : (array64 wPtr ws ⋆ R) m)
    (hQ : ∀ m', (array64 wPtr (ws.set 4 val) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm 32, ())⟩ fun p =>
      .store (t := i64) v (.var p.1) (.jump Js.1 ())) m :=
  wp_cb_wr_u64_grp 4 hv h4 hm fun m' hm' => head_wp_ret rfl (hQ m' hm')

private theorem wp_cb_st_err_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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
  have hmCell : (cell64 (stPtr + 32#64) err ⋆ (array64 wPtr ws ⋆ R)) m :=
    sep_cast hm (by fperm)
  exact head_wp_load rfl (loadVal_cell64 hmCell) (wp_cb_err_ret0 rfl h4 hm hQ)

private theorem wp_cb_after_replay_exec {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {workPtr poolMBV stPtr : BitVec 64} {stR : BwenL0C1StateStruct}
    {pHiWs : List (BitVec 64)} {RoutSh : Mem 64 → Prop} {mR : Mem 64}
    (h0LtM : 0 < pHiWs.length)
    (hm : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      (cell64 (stPtr + 56#64) stR.pPoolPHi ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
        cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
        l0c1StOut4Rest stPtr stR) ⋆
      array64 stR.pPoolPHi pHiWs ⋆ RoutSh) mR)
    (hErr : ∀ m', (array64 workPtr
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] ⋆
      (cell64 (stPtr + 56#64) stR.pPoolPHi ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
        cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
        l0c1StOut4Rest stPtr stR) ⋆
      array64 stR.pPoolPHi pHiWs ⋆ RoutSh) m' → Q (0#64, ()) m')
    (hOk : ∀ (gapOut : BitVec 64) (m' : Mem 64),
      f64IsFinite (pHiWs[0]'h0LtM) = true → f64IsFinite gapOut = true →
      (array64 workPtr [1#64, stR.minDLo, pHiWs[0]'h0LtM, gapOut, 0#64,
        stR.leavesChecked, stR.poolLen, poolMBV] ⋆
      (cell64 (stPtr + 56#64) stR.pPoolPHi ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
        cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
        l0c1StOut4Rest stPtr stR) ⋆
      array64 stR.pPoolPHi pHiWs ⋆ RoutSh) m' → Q (1#64, ()) m') :
    wp Γ Q X (cbAfterReplaySub workPtr poolMBV stPtr) mR := by
  let S : Mem 64 → Prop :=
    (cell64 (stPtr + 56#64) stR.pPoolPHi ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
      cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
      l0c1StOut4Rest stPtr stR) ⋆ array64 stR.pPoolPHi pHiWs ⋆ RoutSh
  have hToS : ∀ ws' m', (array64 workPtr ws' ⋆
      (cell64 (stPtr + 56#64) stR.pPoolPHi ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
        cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
        l0c1StOut4Rest stPtr stR) ⋆
      array64 stR.pPoolPHi pHiWs ⋆ RoutSh) m' ↔ (array64 workPtr ws' ⋆ S) m' :=
    fun ws' m' => Iff.of_eq (congrArg (fun P : Mem 64 → Prop => P m') (by dsimp only [S]; fperm))
  have hLdPhi : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' i64 (stPtr + 56#64) = some stR.pPoolPHi := fun _ _ h =>
    loadVal_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
      cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
      l0c1StOut4Rest stPtr stR ⋆ array64 stR.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdBest : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' f64 (stR.pPoolPHi + 0#64) = some (pHiWs[0]'h0LtM) := fun _ _ h =>
    loadVal_f64_array64 h0LtM (R := array64 workPtr _ ⋆
      (cell64 (stPtr + 56#64) stR.pPoolPHi ⋆ cell64 (stPtr + 240#64) stR.poolLen ⋆
        cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
        l0c1StOut4Rest stPtr stR) ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdMinD : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' f64 (stPtr + 304#64) = some stR.minDLo := fun _ _ h =>
    loadVal_f64_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 56#64) stR.pPoolPHi ⋆
      cell64 (stPtr + 240#64) stR.poolLen ⋆ cell64 (stPtr + 272#64) stR.leavesChecked ⋆
      l0c1StOut4Rest stPtr stR ⋆ array64 stR.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdLc : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' i64 (stPtr + 272#64) = some stR.leavesChecked := fun _ _ h =>
    loadVal_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 56#64) stR.pPoolPHi ⋆
      cell64 (stPtr + 240#64) stR.poolLen ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
      l0c1StOut4Rest stPtr stR ⋆ array64 stR.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdPl : ∀ m' ws', (array64 workPtr ws' ⋆ S) m' →
      loadVal m' i64 (stPtr + 240#64) = some stR.poolLen := fun _ _ h =>
    loadVal_cell64 (R := array64 workPtr _ ⋆ cell64 (stPtr + 56#64) stR.pPoolPHi ⋆
      cell64 (stPtr + 272#64) stR.leavesChecked ⋆ cell64 (stPtr + 304#64) stR.minDLo ⋆
      l0c1StOut4Rest stPtr stR ⋆ array64 stR.pPoolPHi pHiWs ⋆ RoutSh)
      (sep_cast h (by dsimp only [S]; fperm))
  have hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      S) mR := (hToS _ _).mp hm
  unfold cbAfterReplaySub
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (hLdPhi _ _ hm0) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (hLdBest _ _ hm0) ?_
  c0_hfast_nogrp_nobound
  refine head_wp_load rfl (hLdMinD _ _ hm0) ?_
  refine head_wp_call (vs := (pHiWs[0]'h0LtM, stR.minDLo, ())) rfl
    (hSubHi _ mR _ X fun gapHi _ => ?_)
  refine wp_join_group (fun _ m' => m' = mR)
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
      refine wp_cb_wr_u64_grp 5 (val := stR.leavesChecked) rfl
        (by simp) hm5 fun m6 hm6 => ?_
      c0_hfast_nogrp_nobound
      refine head_wp_load rfl (hLdPl _ _ hm6) ?_
      refine wp_cb_wr_u64_grp 6 (val := stR.poolLen) rfl
        (by simp) hm6 fun m7 hm7 => ?_
      refine wp_cb_wr_u64_grp 7 (val := poolMBV) rfl
        (by simp) hm7 fun m8 hm8 => ?_
      exact head_wp_ret rfl (hOk gapOut m8 hBestPF hGapOutF ((hToS _ _).mpr hm8))
    · exact head_wp_jump rfl rfl (hJ () mR rfl)
  · exact head_wp_jump rfl rfl (hJ () mR rfl)

public theorem cb_after_replay_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr certPtr workPtr stPtr poolMBV ph3 flagsBit kBit dminBit : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stR : BwenL0C1StateStruct} {sbR : L0C1Bufs}
    {R RoutSh : Mem 64 → Prop} {mR : Mem 64}
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hDecP : decodeProbWords pws = some P)
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit (cws.getD 6 0#64).toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hcwsGe8 : 8 ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit)
    (hCertSp : ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      True)
    (hWfR : L0C1BufsWf P.n P.p poolMBV.toNat (l0c1MaxDepth flagsBit) sbR)
    (hplPos : 1 ≤ stR.poolLen.toNat) (hplLeM : stR.poolLen.toNat ≤ poolMBV.toNat)
    (hlcPos : l0c1IsSharded flagsBit = false → 0 < stR.leavesChecked.toNat)
    (hmdFin : f64IsFinite stR.minDLo = true)
    (hPoolFinR : PoolWordsFinite P.p stR.poolLen.toNat sbR.poolPHiWs sbR.poolBetaWs)
    (hInvR : L0C1PoolInv P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit kBit.toNat (f64ValRat dminBit)
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0)
      poolMBV.toNat (decodePool P.p sbR.poolPHiWs sbR.poolBetaWs stR.poolLen.toNat)
      (f64ValRat (cws.getD 2 0#64)) [] [] (l0c1FrontierExtra P.n P.p cws))
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64) (hDminEq : dminBit =
      cws.getD 5 0#64)
    (hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mR)
    (hPackOut : ∀ (ows : List (BitVec 64)) (mF : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterReplaySub workPtr poolMBV stPtr) mR := by
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hpHiL : sbR.poolPHiWs.length = l0c1PoolM flagsBit := by
    have h := hWfR.1; rwa [hPoolMEq] at h
  have h0LtM : 0 < sbR.poolPHiWs.length := hpHiL ▸ hM1
  rw [l0c1StMem_split_out4] at hmRUnp hPackOut
  refine wp_cb_after_replay_exec hSubHi h0LtM hmRUnp
    (fun m' hm' =>
      (hPackOut [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] m' rfl hm').elim
        fun wb' hwb =>
        hQ 0#64 wb' m' hwb.1 (Or.inl rfl) hwb.2.2.2.2 (fun h => nomatch h))
    (fun gapOut m' hBestP0 hGapOutF hm' => ?_)
  have hBestPF : f64IsFinite (sbR.poolPHiWs.getD 0 0#64) = true := by
    rwa [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
  let owsFin : List (BitVec 64) :=
    [1#64, stR.minDLo, sbR.poolPHiWs.getD 0 0#64, gapOut, 0#64,
     stR.leavesChecked, stR.poolLen, poolMBV]
  refine (hPackOut owsFin m' rfl ?_).elim fun wb' hwb =>
    hQ 1#64 wb' m' hwb.1 (Or.inr rfl) hwb.2.2.2.2 fun _ => ?_
  · dsimp only [owsFin]
    rwa [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
  · refine ⟨pws, cws, owsFin, sbR.poolPHiWs, sbR.poolBetaWs,
      cws.getD 2 0#64, flagsBit, kBit, dminBit, cws.getD 6 0#64, cws.getD 7 0#64,
      stR.poolLen.toNat, l0c1PoolM flagsBit, l0c1MaxDepth flagsBit,
      hpwsB, hcwsB, hwb.2.1, hcwsGe8, hMagic, hVer, rfl, hFlagsEq.symm, hKEq.symm,
      hDminEq.symm, rfl, rfl, hTolF, hTolNN,
      ⟨hFlagsMask, P, hDecP⟩, rfl, hM1, hMM, rfl, hd1, hDminOk,
      rfl, rfl, hmdFin, hBestPF, hGapOutF, rfl, hlcPos,
      by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; simp,
      by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; change poolMBV.toNat =
        (BitVec.ofNat 64 (l0c1PoolM flagsBit)).toNat; rw [hPoolMEq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMM (by decide))],
      hplPos, by rw [← hPoolMEq]; exact hplLeM, fun P2 hDec => ?_⟩
    have hPEq : P = P2 := validatedL0C1Prob_eq_decodeProbWords hLayout hValP hDec
    subst hPEq
    have hlamEq : (fun j : Fin P.p =>
        f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)) =
          (fun j : Fin P.p => f64ValRat (lam0Ws.getD j.val 0#64)) := funext fun j => by
      dsimp only [lam0Ws]; unfold l0c1HdrWords
      rw [hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]
    have hcompEq : (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (cws.getD
      (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) =
        (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (compWs.getD j.val
          0#64).toNat else 0) := funext fun j => by
      by_cases hcd : l0c1HasCompDist flagsBit = true
      · rw [ite_eq_left hcd, ite_eq_left hcd]; dsimp only [compWs]; unfold l0c1HdrWords
        rw [hCertSp.2.2.2.1 hcd j.val (by rw [← hPp]; exact j.isLt)]
        exact congrArg (fun k => (cws.getD k 0#64).toNat)
          (congrArg (fun x => 8 + x + j.val) hPp)
      · rw [ite_eq_right hcd, ite_eq_right hcd]
    refine ⟨hwb.2.2.1, by rw [hPp]; exact hwb.2.2.2.1, hpHiL,
      by have h := hWfR.2.1; rwa [hPoolMEq] at h,
      by rw [hPp]; exact hkLeP, by rw [hPp]; exact hdM, hPoolFinR,
      by rw [hlamEq, hcompEq]; exact hValidP,
      fun j => by
        unfold l0c1HdrWords
        rw [← hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]; exact hLam0Fin j,
      by rw [hlamEq, hcompEq, ← hPoolMEq]; exact hInvR⟩

@[expose] public def cbBufsEffSh (certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat)
    (psEff : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs) (cws : List (BitVec 64))
    (sb0 : L0C1Bufs) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆ Rtail)

@[expose] public def cbOutEffSh (certPtr workPtr : BitVec 64) (o2 : Nat)
    (psEff : BwenL0C1ProbStruct) (pbR : L0C1ProbBufs)
    (stR : BwenL0C1StateStruct) (sbR : L0C1Bufs)
    (cws : List (BitVec 64)) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array (t := i8) stR.pTileAssign sbR.tileAssignBs ⋆ array64 stR.pTileTheta sbR.tileThetaWs ⋆
    array64 stR.pTileF64 sbR.tileF64Ws ⋆ array64 stR.pTileU64 sbR.tileU64Ws ⋆
    array64 stR.pTileClG sbR.tileClGWs ⋆ array64 stR.pTileMpMax sbR.tileMpMaxWs ⋆
    array64 stR.pTileMpCnt sbR.tileMpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pTmpBeta sbR.tmpBetaWs ⋆ array64 certPtr cws ⋆ Rtail)

@[expose] public def cbBufsInitSh (probPtr certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat)
    (pb : List UInt8) (psP : BwenL0C1ProbStruct) (cws : List (BitVec 64))
    (sb0 : L0C1Bufs) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
    bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)

@[expose] public def cbOutSh (probPtr certPtr workPtr : BitVec 64) (o2 o18 : Nat)
    (psP : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs)
    (stR : BwenL0C1StateStruct) (sbR : L0C1Bufs)
    (pws cws : List (BitVec 64)) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array (t := i8) stR.pTileAssign sbR.tileAssignBs ⋆ array64 stR.pTileTheta sbR.tileThetaWs ⋆
    array64 stR.pTileF64 sbR.tileF64Ws ⋆ array64 stR.pTileU64 sbR.tileU64Ws ⋆
    array64 stR.pTileClG sbR.tileClGWs ⋆ array64 stR.pTileMpMax sbR.tileMpMaxWs ⋆
    array64 stR.pTileMpCnt sbR.tileMpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pTmpBeta sbR.tmpBetaWs ⋆ array64 certPtr cws ⋆
    array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)

@[expose] public def cbWorkRest (workPtr : BitVec 64)
    (o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat)
    (stW0 : List (BitVec 64)) (sb0 : L0C1Bufs) (tailBs : List UInt8) : Mem 64 → Prop :=
  Shield (array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
    bytes (workPtr + BitVec.ofNat 64 o18) tailBs)

public theorem cb_unpack_err {H A3 A6 P0 A2 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
  A18 R : Mem 64 → Prop} :
    (H ⋆ A3 ⋆ A6 ⋆ (P0 ⋆ A2 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by fperm

public theorem with_j_sep {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {e : Expr Val Cont ts} {J : Cont []} {P : List (BitVec 64) → Mem 64 → Prop} {R : Mem 64 → Prop}
    {xs : List (BitVec 64)} {m : Mem 64}
    (h : (P xs ⋆ R) m) (hlen : xs.length = 39)
    (hmk : ∀ (xs' : List (BitVec 64)) (m' : Mem 64), xs'.length = 39 → (P xs' ⋆ R) m' → J () m')
    (k : J () m → wp Γ Q X e m) : wp Γ Q X e m := k (hmk xs m hlen h)

public theorem cb_cs_rep1 {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 R
  : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by fperm

public theorem cb_cs_rep2 {Pr P8 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 R
  : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ (C ⋆ (P8 ⋆ H ⋆ A18 ⋆ R))) := by fperm

public theorem cb_cs_pack_out {P0 P1 S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
  A18 R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17) ⋆ C ⋆ H ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by fperm

public theorem cb_cs_rep_eff {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 Rt
    : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ (C ⋆ (H ⋆ Rt))) := by fperm

public theorem cb_cs_pack_eff {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    Rt : Mem 64 → Prop} :
    (H ⋆ S ⋆ A6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ C ⋆ H ⋆ Rt) := by fperm

private theorem cb_out_eff_pack {H S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 P C
    Rt : Mem 64 → Prop} :
    (H ⋆ S ⋆ A0 ⋆ (P ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17 ⋆ C ⋆ Rt)) =
    (P ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17)
      ⋆ C ⋆ H ⋆ Rt) := by fperm

private theorem cb_out_eff_unpack {P S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    Rt : Mem 64 → Prop} :
    (P ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17)
      ⋆ (C ⋆ (H ⋆ Rt))) =
    (H ⋆ S ⋆ A0 ⋆ (P ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17 ⋆ C ⋆ Rt)) := by fperm

private theorem wp_cb_cnOk_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {stPtr pCnOk ph3 : BitVec 64} {cnOk0 : List (BitVec 8)} {R : Mem 64 → Prop}
    {hCmp : Ty.bool = i64.mask} {kAfter : Expr Val Cont [i64]}
    (hpM : ph3.toNat ≤ l0c1MaxP) (hlen0 : cnOk0.length = bwenAlign8 ph3.toNat)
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
    (fun _ (jBV, ()) mC ⟨cnOk, hmC, hcnOkL, hjLe, hcnZero⟩ ihc => ?_)
  c0_hsplit_nobound
  · have hjLt : jBV.toNat < ph3.toNat := hc
    have hj1 := FC.Ext.bv64_add1_toNat (x := jBV)
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have hjLtLen : jBV.toNat < cnOk.length :=
      hcnOkL ▸ Nat.lt_of_lt_of_le hjLt (nat_bwenAlign8_le ph3.toNat)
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
    rw [hj1] at hk; rw [FrameHelpers.list_set_getD_eq _ _ _ _ _ hjLtLen]
    by_cases hkj : k = jBV.toNat
    · rw [ite_eq_left hkj]
    · rw [ite_eq_right hkj]; exact hcnZero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  · exact hk cnOk mC hmC hcnOkL fun k hk =>
      hcnZero k (Nat.lt_of_lt_of_le hk (Nat.le_of_not_lt hc))

private theorem l0c1StateMem_congr_ptrs {p : BitVec 64} {st : BwenL0C1StateStruct} {sb : L0C1Bufs}
    {a0 a1 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : BitVec 64}
    (h0 : st.pPoolPHi = a0) (h1 : st.pPoolBeta = a1) (h4 : st.pWork2n = a4)
    (h5 : st.pColNormHi = a5) (h6 : st.pColNormOk = a6) (h7 : st.pStackAssign = a7)
    (h8 : st.pStackMm = a8) (h9 : st.pTileAssign = a9) (h10 : st.pTileTheta = a10)
    (h11 : st.pTileF64 = a11) (h12 : st.pTileU64 = a12) (h13 : st.pTileClG = a13)
    (h14 : st.pTileMpMax = a14) (h15 : st.pTileMpCnt = a15) (h16 : st.pCjBuf = a16)
    (h17 : st.pTmpBeta = a17) :
    L0C1StateMem p st sb =
      (array64 p (l0c1StList st) ⋆ array64 a0 sb.poolPHiWs ⋆ array64 a1 sb.poolBetaWs ⋆
        array64 a4 sb.w2nWs ⋆ array64 a5 sb.colNormHiWs ⋆ array (t := i8) a6 sb.colNormOkBs ⋆
        array (t := i8) a7 sb.stackAssignBs ⋆ array64 a8 sb.stackMmWs ⋆
        array (t := i8) a9 sb.tileAssignBs ⋆ array64 a10 sb.tileThetaWs ⋆
        array64 a11 sb.tileF64Ws ⋆ array64 a12 sb.tileU64Ws ⋆ array64 a13 sb.tileClGWs ⋆
        array64 a14 sb.tileMpMaxWs ⋆ array64 a15 sb.tileMpCntWs ⋆
        array64 a16 sb.cjWs ⋆ array64 a17 sb.tmpBetaWs) := by
  subst h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; rfl

private def CbErrExit (Q : Post [i64]) (workPtr pSt : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (err : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
    4 < ws.length ∧
    (array64 workPtr ws ⋆ (cell64 (pSt + 32#64) err ⋆ R)) m ∧
    ∀ m', (array64 workPtr (ws.set 4 err) ⋆ (cell64 (pSt + 32#64) err ⋆ R)) m' → Q (0#64, ()) m'

private theorem wp_cb_after_cs_exec {Γ : Env} {Q : Post [i64]} {X : XPost}
    {certPtr workPtr clenW ph3 pProb pLam0 compPtrV pSt pCnOk : BitVec 64}
    {kRep : Expr Val Cont [i64]} {cnOk0 : List (BitVec 8)} {R : Mem 64 → Prop} {mCs : Mem 64}
    (hpM : ph3.toNat ≤ l0c1MaxP) (hlen0 : cnOk0.length = bwenAlign8 ph3.toNat)
    (hmCs : (cell64 (pSt + 88#64) pCnOk ⋆ (array (t := i8) pCnOk cnOk0 ⋆ R)) mCs)
    (hCont : ∀ (cnOk : List (BitVec 8)) (mC : Mem 64),
      (cell64 (pSt + 88#64) pCnOk ⋆ (array (t := i8) pCnOk cnOk ⋆ R)) mC →
      cnOk.length = bwenAlign8 ph3.toNat → (∀ k < ph3.toNat, cnOk.getD k 0#8 = 0#8) →
      ∀ (Qr : Post [Ty.bool]),
        (∀ (okR : Bool) (mR : Mem 64),
          (if okR then
            ∀ (Qu : Post [Ty.bool]),
              (∀ (okU : Bool) (mU : Mem 64),
                (if okU then wp Γ Q X kRep mU else CbErrExit Q workPtr pSt mU) →
                Qu (okU, ()) mU) →
              Γ "l0c1_certify_unseen_x" [i64, i64] [Ty.bool] (pProb, pSt, ()) mR Qu X
          else CbErrExit Q workPtr pSt mR) → Qr (okR, ()) mR) →
        Γ "l0c1_replay_stream" [i64, i64, i64, i64, i64, i64] [Ty.bool]
          (pProb, pLam0, compPtrV, certPtr, clenW, pSt, ()) mC Qr X) :
    wp Γ Q X (cbAfterCsSlice certPtr workPtr clenW ph3 pProb pLam0 compPtrV pSt kRep) mCs := by
  unfold cbAfterCsSlice
  refine wp_cb_cnOk_zero_loop hpM hlen0 hmCs fun cnOk mC hmC hcnOkL hcnZero => ?_
  refine head_wp_call (vs := (pProb, pLam0, compPtrV, certPtr, clenW, pSt, ())) rfl
    (hCont cnOk mC hmC hcnOkL hcnZero _ fun okR mR hR => ?_)
  cases okR
  · refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ => ?_
    exact hR.elim fun err h1 => h1.elim fun ws h2 => h2.elim fun R' h3 =>
      wp_cb_st_err_ret0 h3.1 h3.2.1 h3.2.2
  · refine head_wp_jnz (vc := true) rfl (fun _ => ?_) (fun h => nomatch h)
    refine head_wp_call (vs := (pProb, pSt, ())) rfl (hR _ fun okU mU hU => ?_)
    cases okU
    · refine head_wp_jnz (vc := false) rfl (fun h => nomatch h) fun _ => ?_
      exact hU.elim fun err h1 => h1.elim fun ws h2 => h2.elim fun R' h3 =>
        wp_cb_st_err_ret0 h3.1 h3.2.1 h3.2.2
    · exact head_wp_jnz (vc := true) rfl (fun _ => hU) (fun h => nomatch h)

public theorem with_wp_st_mem {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {e : Expr Val Cont ts} {P : Mem 64 → Prop} {m : Mem 64}
    (h : P m) (k : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m := k m h

public theorem cb_after_cs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stInit : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {R Rtail : Mem 64 → Prop} {mCs : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hStFields :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stInit.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 ∧
      stInit.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 ∧
      stInit.pWork2n = workPtr + BitVec.ofNat 64 L.o4 ∧
      stInit.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 ∧
      stInit.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 ∧
      stInit.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 ∧
      stInit.pStackMm = workPtr + BitVec.ofNat 64 L.o8 ∧
      stInit.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 ∧
      stInit.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 ∧
      stInit.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stInit.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stInit.pTileClG = workPtr + BitVec.ofNat 64 L.o13 ∧
      stInit.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 ∧
      stInit.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 ∧
      stInit.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 ∧
      stInit.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 ∧
      stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
      stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
      stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
      stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
      stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧ stInit.tileCnt = 0#64 ∧
      stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
        if l0c1HasCompDist flagsBit then ph3.toNat else 0) ∧
      stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧ stInit.minDLo = ivPInfBits)
    (hCsOk : CsConstsOk P.n stInit.nCoeffHi stInit.etaN)
    (hPackCb : ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
      (sbR : L0C1Bufs) (mF : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 →
      stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
      stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
      stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
      stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
      stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
      stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
      stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
      stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
      stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
      stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
      stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
      stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
      stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
      stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
      stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
      stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
      pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
      pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
      (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
        array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hmCs :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (cell64 (workPtr + BitVec.ofNat 64 L.o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          l0c1StCnOkRest (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 Rtail)) mCs)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV (workPtr +
        BitVec.ofNat 64 L.o3)) mCs := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  change wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) mCs
  rw [cbAfterCsSlice_eq]
  let hF0 := hStFields.1
  let hF1 := hStFields.2.1
  let hF4 := hStFields.2.2.1
  let hF5 := hStFields.2.2.2.1
  let hF6 := hStFields.2.2.2.2.1
  let hF7 := hStFields.2.2.2.2.2.1
  let hF8 := hStFields.2.2.2.2.2.2.1
  let hF9 := hStFields.2.2.2.2.2.2.2.1
  let hF10 := hStFields.2.2.2.2.2.2.2.2.1
  let hF11 := hStFields.2.2.2.2.2.2.2.2.2.1
  let hF12 := hStFields.2.2.2.2.2.2.2.2.2.2.1
  let hF13 := hStFields.2.2.2.2.2.2.2.2.2.2.2.1
  let hF14 := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hF15 := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hF16 := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hF17 := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFfl := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFk := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFm := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFd := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFnc := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFne := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFstr := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFpl := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFcp := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFlc := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let hFdm := hStFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hcws58 : cws.length < 2 ^ 58 := by
    have h8c : 8 * cws.length = cb.length := by rw [← hcwsB, bytes64_length]
    exact Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_trans (h8c.symm ▸ hcb60) (by decide))
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 Rtail
  let RcnLoopSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      l0c1StCnOkRest (workPtr + BitVec.ofNat 64 o3) stInit ⋆ RbufsEff)
  have hmCs' : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
      (array (t := i8) stInit.pColNormOk sb0.colNormOkBs ⋆ RcnLoopSh)) mCs := by
    have h1 : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RcnLoopSh) mCs := hmCs
    rw [← hF6] at h1; exact sep_cast h1 (by fperm)
  clear hmCs
  refine wp_cb_after_cs_exec hpM hsb0Wf.2.2.2.2.1 hmCs'
    fun cnOk mC hmC hcnOkL hcnZero Qr hQr => ?_
  let sbInit : L0C1Bufs := { sb0 with colNormOkBs := cnOk }
  have hsbInitWf : L0C1BufsWf P.n P.p stInit.poolM.toNat stInit.maxDepth.toNat sbInit := by
    rw [hPn, hPp, hFm, hFd, hPoolMEq, hMaxDEq]
    exact ⟨hsb0Wf.1, hsb0Wf.2.1, hsb0Wf.2.2.1, hsb0Wf.2.2.2.1, hcnOkL,
      hsb0Wf.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hCnInit : ColNormCacheOk P pbP sbInit.colNormHiWs sbInit.colNormOkBs := fun j hnz =>
    absurd (hcnZero j.val (hPp ▸ j.isLt)) hnz
  let Rrep : Mem 64 → Prop :=
    array64 certPtr cws ⋆
    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆ Rtail)
  have hmRep : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
      L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit sbInit ⋆ Rrep) mC := by
    have hmC' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆ BwenL0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit ⋆
        array (t := i8) stInit.pColNormOk cnOk ⋆ RbufsEff) mC := by
      rw [l0c1StMem_split_cnOk]; dsimp only [RcnLoopSh] at hmC; unfold Shield at hmC
      exact sep_cast hmC (by fperm)
    rw [hF6] at hmC'
    dsimp only [RbufsEff] at hmC'; unfold cbBufsEffSh Shield at hmC'
    rw [l0c1StateMem_congr_ptrs hF0 hF1 hF4 hF5 hF6 hF7 hF8 hF9 hF10 hF11 hF12 hF13 hF14 hF15
      hF16 hF17]
    dsimp only [sbInit, Rrep]; unfold BwenL0C1StateMem at hmC'; rw [l0c1StList_eq] at hmC'
    exact cb_cs_rep_eff ▸ hmC'
  have hCertRoRep : L0C1CertRo stInit.flags (certPtr +
    64#64) compPtrV certPtr lam0Ws compWs cws Rrep := by
    rw [hFfl, hCompPtrEq]; dsimp only [lam0Ws, compWs, Rrep]
    exact array64_cert_to_certRo hpM hcwsTail
  have hTailLt64 :
      8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) < 2 ^ 64 := by
    have h1 : (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ ph3.toNat := by
      by_cases h : l0c1HasCompDist flagsBit = true <;> simp [h]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hpM 8) (Nat.le_trans h1 hpM))
      (by decide)
  have hAlignLt64 : bwenAlign8 ph3.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (nat_bwenAlign8_ub hpM) (by decide)
  refine hReplay _ mC Qr X
    ⟨psEff, pbP, P, lam0Ws, compWs, cws, stInit, sbInit, Rrep, hmRep,
      hCertRoRep, hValEff, by rw [hPp]; exact hCertSp.1,
      fun hcd => by rw [hFfl] at hcd; rw [hPp]; exact hCertSp.2.1 hcd,
      hclenDiv, hcwsGe8, hcws58,
      by rw [hFfl, hFlagsEq], by rw [hFne, hNeEq],
      by rw [hFcp, hFfl, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64]; rfl,
      by rw [hFcp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64, hclenDiv]; exact hcwsTail,
      hTolF, hTolNN, hsbInitWf,
      by rw [hFstr, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlignLt64],
      by rw [hFk, hPp]; exact hkLeP,
      by rw [hFm, hPoolMEq]; exact hM1, by rw [hFm, hPoolMEq]; exact hMM,
      by rw [hFd, hMaxDEq]; exact hd1, by rw [hFd, hMaxDEq, hPp]; exact hdM,
      hFpl, hFlc, hCsOk, hCnInit,
      fun hob => by rw [hFfl] at hob; rw [hF17]; exact hObbtHyp hob,
      fun hme => by rw [hFfl] at hme; rw [ite_eq_left hme] at hDminOk; rw [hFdm]; exact hDminOk,
      ⟨by rw [hFfl, hFnc]; exact hValidP, hLam0Fin⟩,
      fun okR pbR stR sbR mR hPtR hxR hyR hlpR hlnR hrhoR hloR hhiRL hnoObR hWfR hmR
        hRepPost => hQr okR mR ?_⟩
  have hWfR0 : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR := by
    rw [← hPn, ← hPp, ← hPoolMEq, ← hMaxDEq, ← hFm, ← hFd]; exact hWfR
  have hFailPack : ∀ (stF : BwenL0C1StateStruct) (mF : Mem 64), L0C1PtEq stF stInit →
      ∀ (ows : List (BitVec 64)) (mF' : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
        array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF' →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF' := by
    intro stF _ hPtF ows mF' howL hmF'
    refine hPackCb ows pbR stF sbR mF' howL
      (hPtF.1.trans hF0) (hPtF.2.1.trans hF1) (hPtF.2.2.1.trans hF4)
      (hPtF.2.2.2.1.trans hF5) (hPtF.2.2.2.2.1.trans hF6) (hPtF.2.2.2.2.2.1.trans hF7)
      (hPtF.2.2.2.2.2.2.1.trans hF8) (hPtF.2.2.2.2.2.2.2.1.trans hF9)
      (hPtF.2.2.2.2.2.2.2.2.1.trans hF10) (hPtF.2.2.2.2.2.2.2.2.2.1.trans hF11)
      (hPtF.2.2.2.2.2.2.2.2.2.2.1.trans hF12) (hPtF.2.2.2.2.2.2.2.2.2.2.2.1.trans hF13)
      (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF14)
      (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF15)
      (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF16)
      (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF17)
      hxR hyR hlpR hlnR hrhoR hloR (by rw [← hPp]; exact hhiRL)
      (fun hno => hnoObR (by rw [hFfl]; exact hno)) hWfR0 ?_
    unfold L0C1StateMem BwenL0C1StateMem; rw [l0c1StList_eq]
    unfold cbOutEffSh Shield at hmF'; exact cb_out_eff_pack ▸ hmF'
  have hUnpMem : ∀ (stF : BwenL0C1StateStruct) (mF : Mem 64),
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stF sbR ⋆ Rrep) mF →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
        array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF := by
    intro stF mF hmF
    unfold L0C1StateMem BwenL0C1StateMem at hmF; rw [l0c1StList_eq] at hmF
    dsimp only [Rrep] at hmF; unfold cbOutEffSh Shield; exact cb_out_eff_unpack ▸ hmF
  have hErrExit : ∀ (stF : BwenL0C1StateStruct) (mF : Mem 64), L0C1PtEq stF stInit →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
        array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF →
      CbErrExit Q workPtr (workPtr + BitVec.ofNat 64 o3) mF := by
    intro stF mF hPtF hmF
    rw [l0c1StMem_split_err] at hmF
    refine ⟨stF.cert.err_code, [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64],
      l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stF ⋆ array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail,
      by decide, sep_cast hmF (by fperm), fun m' hm' => ?_⟩
    have hm'' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stF.cert.err_code,
        0#64, 0#64, 0#64] ⋆ array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
        array64 stF.pPoolPHi sbR.poolPHiWs ⋆
        cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) m' := by
      rw [l0c1StMem_split_err]; exact sep_cast hm' (by fperm)
    exact (hFailPack stF mF hPtF _ m' rfl hm'').elim fun wb' hwb =>
      hQ 0#64 wb' m' hwb.1 (Or.inl rfl) hwb.2.2.2.2 (fun h => nomatch h)
  cases okR
  · exact hErrExit stR mR hPtR (hUnpMem stR mR hmR)
  intro Qu hQu
  let hRp := hRepPost rfl
  refine hRp.2.2.2.2.2.2.1.elim fun hiR hhi => ?_
  have hplLeM : stR.poolLen.toNat ≤ poolMBV.toNat := by rw [← hFm]; exact hRp.2.1
  have hlcPos : l0c1IsSharded flagsBit = false → 0 < stR.leavesChecked.toNat := by
    rw [← hFfl]; exact hRp.2.2.1
  have hInvR := hRp.2.2.2.2.2.2.2
  rw [hFfl, hFk, hFdm, hFm] at hInvR
  refine hCertUnseenX _ mR Qu X
    ⟨psEff, pbR, unifiedProbWithHi P hiR hhi.1, stR, sbR, Rrep, hmR, hhi.2,
      by rw [hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hWfR,
      hRp.2.2.2.2.1, fun okU stU mU hPtU hplU _ _ _ hlcU hmdU hmU hPostU => hQu okU mU ?_⟩
  have hPtUR := l0c1PtEq_trans hPtU hPtR
  have hmUUnp := hUnpMem stU mU hmU
  cases okU
  · exact hErrExit stU mU hPtUR hmUUnp
  have hXFinP : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pbP.xWs.getD (j.val * P.n + i.val) 0#64) = true := by
    have h := hPostU rfl; rw [hxR] at h; exact h
  have hDecP : decodeProbWords pws = some P :=
    exists_decodeProbWords_of_validated_allXFin hLayout hValP hXFinP
  exact cb_after_replay_wp (X := X) hSubHi hLayout hValP hDecP
    (by rw [← hNcEq]; exact hValidP) hLam0Fin hpwsB hcwsB
    hcwsGe8 hMagic hVer hTolF hTolNN hFlagsMask hM1 hMM hd1 hdM hDminOk hkLeP
    hPp hPoolMEq ⟨hCertSp.1, hCertSp.2.1, hCertSp.2.2.1, hCertSp.2.2.2.1, trivial⟩
    (by rw [hFm, hFd, hMaxDEq] at hWfR; exact hWfR)
    (hplU ▸ hRp.1) (hplU ▸ hplLeM) (hlcU ▸ hlcPos) (hmdU ▸ hRp.2.2.2.1)
    (hplU ▸ hRp.2.2.2.2.2.1) (hplU ▸ hInvR)
    hFlagsEq hKEq hDminEq hmUUnp (hFailPack stU mU hPtUR) hQ

/-! ## 9. OBBT Branch Separation-Algebra & Packing Helpers -/

public theorem cb_obbt_pack_err_yes {H S C6 P2 A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
    PX PY PLP PLN PRH PLO PHI P8 EHI TR C R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆
      A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R))) =
    ((P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR)) ⋆ R) := by fperm

public theorem cb_obbt_pack_cb_yes {P2 PX PY PLP PLN PRH PLO EHI S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11
    A12 A13 A14 A15 A16 A17 C H PHI P8 TR R : Mem 64 → Prop} :
    ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆
      (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17) ⋆
      C ⋆ H ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R)) =
    ((P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR)) ⋆ R) := by fperm

public theorem cb_obbt_unp_copy {P2 PX PY PLP PLN PRH PLO PHI P8 EHI TR H S C6 C A0 A1 A4 A5 A7
    A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 R : Mem 64 → Prop} :
    (P2 ⋆ PHI ⋆ EHI ⋆ (S ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆
      A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆
      A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R)))) := by fperm

public theorem cb_obbt_unpack_nonneg {S H C6 P0 P1 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    (S ⋆ (H ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) =
    ((P0 ⋆ P1) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by fperm

public theorem cb_obbt_repack_nn_fail {H S C6 Pr P8 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    (H ⋆ ((Pr ⋆ P8) ⋆ (S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by fperm

public theorem cb_obbt_repack_no {Pr P8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 A18 R : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ (P8 ⋆ A18 ⋆ R)))) := by fperm

public theorem cb_obbt_pack_err_no {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 P8 A18 R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ (P8 ⋆ A18 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by fperm

public theorem cb_obbt_pack_cb_no {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    P8 A18 R : Mem 64 → Prop} :
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ C ⋆ H ⋆ (P8 ⋆ A18 ⋆ R)) =
    ((Pr ⋆ P8) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17) ⋆ C ⋆ H ⋆ A18 ⋆ R)) := by fperm

public theorem cb_obbt_nn_pre {Pr P8 Rest : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ Rest) = (Pr ⋆ (P8 ⋆ Rest)) := sep_assoc Pr P8 Rest

public theorem cb_obbt_nn_fail_sh {PrP8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 A18 R : Mem 64 → Prop} :
    (PrP8 ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (H ⋆ (PrP8 ⋆ (S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) := by fperm

public theorem cb_obbt_nn_fail_out {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by fperm

public theorem cb_obbt_to_copy0 {P2 PX PY PLP PLN PRH PLO PHI P8 S H C6 C A0 A1 A4 A5 A7 A8 A9
    A10 A11 A12 A13 A14 A15 A16 A17 EHI TR R : Mem 64 → Prop} :
    (((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ P8) ⋆
      (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR) ⋆ R)) =
    (S ⋆ (P2 ⋆ PHI ⋆ EHI ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) := by fperm

public theorem cb_obbt_to_loop0 {S P2 PHI EHI H C6 P8 PX PY PLP PLN PRH PLO C A0 A1 A4 A5 A7 A8
    A9 A10 A11 A12 A13 A14 A15 A16 A17 TR R : Mem 64 → Prop} :
    (S ⋆ (P2 ⋆ PHI ⋆ EHI ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) =
    (P2 ⋆ PHI ⋆ EHI ⋆ (S ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) := by fperm

public abbrev CbPackPred (probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64)
    (pb cb wb : List UInt8) (cws : List (BitVec 64)) (psEff : BwenL0C1ProbStruct)
    (pbP : L0C1ProbBufs) (R Rtail : Mem 64 → Prop) : Prop :=
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
    (sbR : L0C1Bufs) (mF : Mem 64),
    ows.length = 8 →
    stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
    stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
    stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
    stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
    stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
    stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
    stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
    stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
    stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
    stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
    stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
    stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
    stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
    stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
    stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
    stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
    pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
    pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
    (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
    L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
    (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
      L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
      array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
    ∃ wb' : List UInt8, wb'.length = wb.length ∧
      bytes64 ows = wb'.take 64 ∧
      bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
      bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
        (l0c1PoolM flagsBit * ph3.toNat)) ∧
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF

private theorem l0c1ProbMem_congr_bufs {p : BitVec 64} {ps : BwenL0C1ProbStruct}
    {pbR pbP : L0C1ProbBufs} (hx : pbR.xWs = pbP.xWs) (hy : pbR.yWs = pbP.yWs)
    (hlp : pbR.lpWs = pbP.lpWs) (hln : pbR.lnWs = pbP.lnWs) (hrho : pbR.rhoWs = pbP.rhoWs)
    (hlo : pbR.loWs = pbP.loWs) :
    L0C1ProbMem p ps pbR =
      (array64 p ps.toWords ⋆ array64 ps.pX pbP.xWs ⋆ array64 ps.pY pbP.yWs ⋆
        array64 ps.pLamPos pbP.lpWs ⋆ array64 ps.pLamNeg pbP.lnWs ⋆
        array64 ps.pRho pbP.rhoWs ⋆ array64 ps.pLo pbP.loWs ⋆ array64 ps.pHi pbR.hiWs) := by
  unfold L0C1ProbMem BwenL0C1ProbMem; rw [hx, hy, hlp, hln, hrho, hlo]

private theorem sep4_congr {A A' B B' C C' D : Mem 64 → Prop} {m : Mem 64}
    (hA : A = A') (hB : B = B') (hC : C = C') (hm : (A ⋆ B ⋆ C ⋆ D) m) :
    (A' ⋆ B' ⋆ C' ⋆ D) m := hA ▸ hB ▸ hC ▸ hm

private theorem sep_congr_left {A A' B : Mem 64 → Prop} {m : Mem 64}
    (hA : A = A') (hm : (A ⋆ B) m) : (A' ⋆ B) m := hA ▸ hm

public theorem cb_obbt_mk_pack_yes {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    (hwb60 : wb.length < 2 ^ 60)
    (htailLen : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 +
      tailBs.length = wb.length)
    (htailGe : 8 * ph3.toNat ≤ tailBs.length)
    (hPp : P.p = ph3.toNat)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let psEff : BwenL0C1ProbStruct := { psP with pHi := workPtr + BitVec.ofNat 64 L.o18 }
    let Rtail : Mem 64 → Prop :=
      array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 L.o18 + BitVec.ofNat 64 (8 * ph3.toNat))
        (tailBs.drop (8 * ph3.toNat)) ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail := by
  intro L psEff Rtail
  have hProbBytes := (parsedL0C1Prob_bytes_eq hLayout).2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    let tailBs' := bytes64 pbP.hiWs ++ tailBs.drop (8 * ph3.toNat)
    have hhiLP : pbP.hiWs.length = ph3.toNat := by rw [← hPp]; exact hValP.hhiL
    have ht'L : tailBs'.length = tailBs.length := by
      dsimp only [tailBs']
      rw [List.length_append, bytes64_length, hhiLP, List.length_drop, Nat.add_sub_of_le htailGe]
    have htail60 : tailBs.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (htailLen ▸ Nat.le_add_left _ _) hwb60
    have hJTail := join_u64_region (a := workPtr + BitVec.ofNat 64 L.o18)
      (ws := pbP.hiWs) (rest := tailBs.drop (8 * ph3.toNat)) hhiLP
      (by rw [List.length_drop, Nat.add_sub_of_le htailGe]; exact htail60)
    exact (hWorkRejoin ows psEff.toWords stW' sb0 tailBs' how rfl hstL' hsb0Wf ht'L).elim
      fun wb' hwb => by
      refine hQ 0#64 wb' m' hwb.1 (Or.inl rfl) ?_ (fun h => nomatch h)
      unfold cbBufsEffSh Shield L0C1ProbMem BwenL0C1ProbMem at hm'
      dsimp only [Rtail] at hm'
      have h1 := cb_obbt_pack_err_yes ▸ hm'
      exact sep4_congr (hProbBytes.symm.trans (congrArg (bytes probPtr) hpwsB)) hCertArr.symm
        ((congrArg (fun X => array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0)
          sb0.poolPHiWs ⋆ array64 (workPtr + BitVec.ofNat 64 L.o1) sb0.poolBetaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o2) psEff.toWords ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o4) sb0.w2nWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o5) sb0.colNormHiWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb0.stackAssignBs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o8) sb0.stackMmWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb0.tileAssignBs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o10) sb0.tileThetaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o11) sb0.tileF64Ws ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o12) sb0.tileU64Ws ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o13) sb0.tileClGWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o14) sb0.tileMpMaxWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o15) sb0.tileMpCntWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o16) sb0.cjWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o17) sb0.tmpBetaWs ⋆ X) hJTail).trans
          hwb.2.2.2.2) h1
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hxR hyR hlpR hlnR hrhoR hloR hhiRL _ hWfR0 hmF
    let tailBs' := bytes64 pbR.hiWs ++ tailBs.drop (8 * ph3.toNat)
    have ht'L : tailBs'.length = tailBs.length := by
      dsimp only [tailBs']
      rw [List.length_append, bytes64_length, hhiRL, List.length_drop, Nat.add_sub_of_le htailGe]
    have htail60 : tailBs.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (htailLen ▸ Nat.le_add_left _ _) hwb60
    have hJTail := join_u64_region (a := workPtr + BitVec.ofNat 64 L.o18)
      (ws := pbR.hiWs) (rest := tailBs.drop (8 * ph3.toNat)) hhiRL
      (by rw [List.length_drop, Nat.add_sub_of_le htailGe]; exact htail60)
    exact (hWorkRejoin ows psEff.toWords (l0c1StList stR) sbR tailBs' how rfl rfl hWfR0 ht'L).elim
      fun wb' hwb => by
      refine ⟨wb', hwb.1, hwb.2.1, hwb.2.2.1, hwb.2.2.2.1, ?_⟩
      rw [l0c1ProbMem_congr_bufs hxR hyR hlpR hlnR hrhoR hloR,
        l0c1StateMem_congr_ptrs h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17] at hmF
      dsimp only [Rtail] at hmF
      have hm1' := cb_obbt_pack_cb_yes ▸ hmF
      exact sep4_congr (hProbBytes.symm.trans (congrArg (bytes probPtr) hpwsB)) hCertArr.symm
        ((congrArg (fun X => array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0)
          sbR.poolPHiWs ⋆ array64 (workPtr + BitVec.ofNat 64 L.o1) sbR.poolBetaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o2) psEff.toWords ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o3) (l0c1StList stR) ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o4) sbR.w2nWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o5) sbR.colNormHiWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sbR.colNormOkBs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sbR.stackAssignBs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o8) sbR.stackMmWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sbR.tileAssignBs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o10) sbR.tileThetaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o11) sbR.tileF64Ws ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o12) sbR.tileU64Ws ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o13) sbR.tileClGWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o14) sbR.tileMpMaxWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o15) sbR.tileMpCntWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o16) sbR.cjWs ⋆
          array64 (workPtr + BitVec.ofNat 64 L.o17) sbR.tmpBetaWs ⋆ X) hJTail).trans
          hwb.2.2.2.2) hm1'

public theorem cb_obbt_mk_pack_no {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    (hobF : l0c1HasObbt flagsBit = false)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSpEq :
      (bytes probPtr (bytes64 pws) ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 (64 +
        l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8)) psP) =
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 (64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit *
        ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let Rtail : Mem 64 → Prop :=
      array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psP pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psP pbP R Rtail := by
  intro L Rtail
  have ho2Def : L.o2 = 64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8 := rfl
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    exact (hWorkRejoin ows psP.toWords stW' sb0 tailBs how rfl hstL' hsb0Wf rfl).elim
      fun wb' hwb => by
      refine hQ 0#64 wb' m' hwb.1 (Or.inl rfl) ?_ (fun h => nomatch h)
      unfold cbBufsEffSh Shield at hm'; dsimp only [Rtail] at hm'
      have hProb : (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psP pbP ⋆
          array64 probPtr (pws.take 8)) =
          (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psP) := by
        rw [ho2Def, ← hProbSpEq, hpwsB, ← ho2Def]
      have h1 := sep_congr_left hProb (cb_obbt_pack_err_no ▸ hm')
      unfold BwenL0C1ProbMem at h1
      exact sep4_congr rfl hCertArr.symm hwb.2.2.2.2 (cb_obbt_nn_fail_out ▸ h1)
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hxR hyR hlpR hlnR hrhoR hloR _ hhiNo hWfR0 hmF
    have hpbEq : pbR = pbP := by
      cases pbR; cases pbP
      simp only [L0C1ProbBufs.mk.injEq] at hxR hyR hlpR hlnR hrhoR hloR ⊢
      exact ⟨hxR, hyR, hlpR, hlnR, hrhoR, hloR, hhiNo hobF⟩
    rw [hpbEq] at hmF
    exact (hWorkRejoin ows psP.toWords (l0c1StList stR) sbR tailBs how rfl rfl hWfR0 rfl).elim
      fun wb' hwb => by
      refine ⟨wb', hwb.1, hwb.2.1, hwb.2.2.1, hwb.2.2.2.1, ?_⟩
      rw [l0c1StateMem_congr_ptrs h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17] at hmF
      dsimp only [Rtail] at hmF
      have hProb : (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psP pbP ⋆
          array64 probPtr (pws.take 8)) =
          (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psP) := by
        rw [ho2Def, ← hProbSpEq, hpwsB, ← ho2Def]
      have hm1' := sep_congr_left hProb (cb_obbt_pack_cb_no ▸ hmF)
      unfold BwenL0C1ProbMem at hm1'
      exact sep4_congr rfl hCertArr.symm hwb.2.2.2.2 (cb_cs_pack_out ▸ hm1')

public theorem cb_obbt_copy_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr effPtr pBV : BitVec 64} {psP : BwenL0C1ProbStruct}
    {hiWs effHi0 : List (BitVec 64)} {Rcopy : Mem 64 → Prop} {m1 : Mem 64}
    {Jobbt : Cont []} {hCmp}
    (hpM : pBV.toNat ≤ l0c1MaxP) (hhiL : hiWs.length = pBV.toNat)
    (heffL : effHi0.length = pBV.toNat)
    (hmLoop0 : (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
        psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi] ⋆
      array64 psP.pHi hiWs ⋆ array64 effPtr effHi0 ⋆ Rcopy) m1)
    (hJobbt : ∀ m',
      (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
          psP.pRho, psP.pLo, effPtr] ⋆
        array64 psP.pHi hiWs ⋆ array64 effPtr hiWs ⋆ Rcopy) m' →
      wp Γ Q X (Expr.jump Jobbt PUnit.unit) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ {
              sig := [Ty.bits 64, Ty.bits 64],
              code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool hCmp,
              args := (Arg.var p.fst, Arg.var pBV, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                         args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun p_2 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var effPtr, Arg.var p_2.fst, PUnit.unit) } fun p_3 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var probPtr, Arg.imm 72, PUnit.unit) } fun p_4 =>
            Expr.load (Ty.bits 64) (Arg.var p_4.fst) fun ld =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                        args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun p_5 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var ld, Arg.var p_5.fst, PUnit.unit) } fun p_6 =>
            Expr.load (Ty.float Fmt.d) (Arg.var p_6.fst) fun ld =>
            Expr.store (Arg.var ld) (Arg.var p_3.fst)
              (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                           args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
            (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                         args := (Arg.var probPtr, Arg.imm 72, PUnit.unit) } fun p =>
            Expr.store (t := i64) (Arg.var effPtr) (Arg.var p.fst)
              (Expr.jump Jobbt PUnit.unit)))
          Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
      m1 := by
  let probHead : List (BitVec 64) :=
    [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg, psP.pRho, psP.pLo]
  have hProbSplit : ∀ x : BitVec 64,
      array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
        psP.pRho, psP.pLo, x] = (array64 probPtr probHead ⋆ cell64 (probPtr + 72#64) x) :=
    fun x => by
      change array64 probPtr (probHead ++ [x]) = _
      rw [array64_append, array64_one]; rfl
  let R0 : Mem 64 → Prop := array64 probPtr probHead ⋆ Rcopy
  have hm0 : (cell64 (probPtr + 72#64) psP.pHi ⋆
      (array64 psP.pHi hiWs ⋆ array64 effPtr effHi0 ⋆ R0)) m1 := by
    rw [hProbSplit] at hmLoop0
    exact sep_cast hmLoop0 (by dsimp only [R0]; fperm)
  refine wp_loop_inv (ts := [i64])
    (fun (jjBV, ()) mL =>
      ∃ effHi : List (BitVec 64),
        (cell64 (probPtr + 72#64) psP.pHi ⋆
          (array64 psP.pHi hiWs ⋆ array64 effPtr effHi ⋆ R0)) mL ∧
        effHi.length = pBV.toNat ∧ jjBV.toNat ≤ pBV.toNat ∧
        ∀ k < jjBV.toNat, effHi.getD k 0#64 = hiWs.getD k 0#64)
    (fun (jjBV, ()) _ => pBV.toNat - jjBV.toNat)
    (fun _ hJcp =>
      head_wp_jump rfl rfl (hJcp (0#64, ()) m1 ⟨effHi0, hm0, heffL, Nat.zero_le _,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun _ (jjBV, ()) mL ⟨effHi, hmL, heffCurL, hjjLe, hjjEq⟩ ihcp => ?_)
  c0_hsplit_nobound
  · have hjjLt : jjBV.toNat < pBV.toNat := hc
    have hjj1 := FC.Ext.bv64_add1_toNat (x := jjBV)
      (Nat.lt_of_le_of_lt hjjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have h8jj : jjBV * 8#64 = BitVec.ofNat 64 (8 * jjBV.toNat) := by
      have hjj30 : jjBV.toNat < 2 ^ 30 :=
        Nat.lt_of_lt_of_le hjjLt (Nat.le_trans hpM (by decide))
      rw [bv64_mul_ofNat_right (by decide) hjj30, Nat.mul_comm]
    c0_hfast_nogrp_nobound
    refine head_wp_load rfl (loadVal_cell64 hmL) ?_
    c0_hfast_nogrp_nobound
    have hmHi : (array64 psP.pHi hiWs ⋆
        (cell64 (probPtr + 72#64) psP.pHi ⋆ array64 effPtr effHi ⋆ R0)) mL :=
      sep_cast hmL (by fperm)
    refine head_wp_load (addr := psP.pHi + BitVec.ofNat 64 (8 * jjBV.toNat))
      (congrArg (psP.pHi + ·) h8jj) (loadVal_f64_array64 (hhiL ▸ hjjLt) hmHi) ?_
    have hmEff : (array64 effPtr effHi ⋆
        (cell64 (probPtr + 72#64) psP.pHi ⋆ array64 psP.pHi hiWs ⋆ R0)) mL :=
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
    rw [FrameHelpers.list_set_getD_eq _ _ _ _ _ (heffCurL ▸ hjjLt)]
    by_cases hkj : k = jjBV.toNat
    · rw [ite_eq_left hkj, hkj]; exact getElem_eq_getD hiWs 0#64 (hhiL ▸ hjjLt) rfl
    · rw [ite_eq_right hkj]
      exact hjjEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  · have hjjDone : pBV.toNat ≤ jjBV.toNat := Nat.le_of_not_lt hc
    have heffEq : effHi = hiWs := by
      apply List.ext_getElem (heffCurL.trans hhiL.symm)
      intro k hk1 hk2
      rw [getElem_eq_getD effHi 0#64 hk1 rfl, getElem_eq_getD hiWs 0#64 hk2 rfl]
      exact hjjEq k (Nat.lt_of_lt_of_le (heffCurL ▸ hk1) hjjDone)
    rw [heffEq] at hmL
    c0_hfast_nogrp_nobound
    refine head_wp_store (t := i64) (val := effPtr) (addr := probPtr + 72#64)
      rfl rfl (store_cell64 effPtr hmL) fun m' hm' => ?_
    refine hJobbt m' ?_
    rw [hProbSplit]; exact sep_cast hm' (by dsimp only [R0]; fperm)

public theorem validatedL0C1Prob_with_pHi {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {P : UnifiedProb} (hValP : ValidatedL0C1Prob psP pbP P) (pHi' : BitVec 64) :
    ValidatedL0C1Prob { psP with pHi := pHi' } pbP P :=
  { hn := hValP.hn, hp := hValP.hp, hng := hValP.hng, hPng := hValP.hPng,
    hPkind := hValP.hPkind, hPgWeight := hValP.hPgWeight,
    hn1 := hValP.hn1, hnM := hValP.hnM, hp1 := hValP.hp1, hpM := hValP.hpM,
    hpXNe := hValP.hpXNe, hpYNe := hValP.hpYNe, hpLpNe := hValP.hpLpNe,
    hpLnNe := hValP.hpLnNe, hpRhoNe := hValP.hpRhoNe, hpLoNe := hValP.hpLoNe,
    hxL := hValP.hxL, hyL := hValP.hyL, hlpL := hValP.hlpL,
    hlnL := hValP.hlnL, hrhoL := hValP.hrhoL, hloL := hValP.hloL,
    hhiL := hValP.hhiL, hxVal := hValP.hxVal, hyFin := hValP.hyFin,
    hlpFin := hValP.hlpFin, hlnFin := hValP.hlnFin, hrhoFin := hValP.hrhoFin,
    hloDec := hValP.hloDec, hhiDec := hValP.hhiDec, hzero := hValP.hzero }

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers
