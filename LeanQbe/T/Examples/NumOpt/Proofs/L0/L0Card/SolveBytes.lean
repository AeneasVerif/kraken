/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.SolveBytes`: Byte-Level `bwen_l0_card_solve_bytes` WP Proof (`<= std3`)

Verifies `bwen_l0_card_solve_bytes` against `bwenL0CardSolveBytesSpec` (Extension 1 `M = 1` and
Extension 3 Top-`M` Rashomon diverse pool with optional untrusted Stage-1 warm-pool seed).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_cons_of_len list_len24_elim
  list_len8_elim nat_le_pow64_of_pow60 nat_lt_pow64_of_pow60)

/-! ## 1. 5-Stage Chained Opaque-`k` Slices & `O(1)` Memory / State Combinators -/

private theorem list_take1_drop_eq {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    (xs.drop k).take 1 = [xs.getD k d] := by
  have hk1 : 1 ≤ (xs.drop k).length := by rw [List.length_drop]; exact Nat.sub_pos_of_lt hk
  apply List.ext_getElem (by rw [List.length_take_of_le hk1]; rfl)
  intro i hi1 hi2
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi2)
  subst hi0
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private c0_subexpr_slice! sPrefix from bwen_l0_card_solve_arena_body at []
  cut [k at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_jnz 3, jnzF,
    to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr! rBeforeWork from bwen_l0_card_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 3, jnzF,
   to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr_slice! sWorkSlab from rBeforeWork at []
  cut [k at [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1]]

private c0_subexpr! rParse2 from rBeforeWork at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1]

private c0_subexpr_slice! sParseInit from rParse2 at []
  cut [k at [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT, to_group 1]]

private c0_subexpr! rWarm from rParse2 at
  [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT, to_group 1]

private c0_subexpr_slice! sWarm from rWarm at []
  cut [k at [body 0]]

private c0_subexpr! sDfsEp from rWarm at [body 0]

private theorem decomp_1 (probPtr plen cfgPtr clen workPtr wlen : Val i64) :
    bwen_l0_card_solve_arena_body Val Cont (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) =
      sPrefix probPtr plen cfgPtr clen workPtr wlen
        (fun a104 a192 nBV pBV tol flags kBV poolMBV hasWarm exactCard maxNodes =>
          rBeforeWork probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV
            poolMBV hasWarm exactCard maxNodes) := rfl

private theorem decomp_2 (probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV : Val i64)
    (tol : Val f64) (flags kBV poolMBV : Val i64) (hasWarm exactCard : Val Ty.bool)
    (maxNodes : Val i64) :
    rBeforeWork probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV poolMBV
        hasWarm exactCard maxNodes =
      sWorkSlab cfgPtr clen workPtr wlen a104 a192 nBV pBV poolMBV hasWarm
        (fun warmCntBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk =>
          rParse2 probPtr plen cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard
            maxNodes warmCntBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk) := rfl

private theorem decomp_3 (probPtr plen cfgPtr workPtr pBV : Val i64) (tol : Val f64)
    (flags kBV poolMBV : Val i64) (hasWarm exactCard : Val Ty.bool)
    (maxNodes warmCntBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk : Val i64) :
    rParse2 probPtr plen cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard
        maxNodes warmCntBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk =
      sParseInit probPtr plen workPtr kBV poolMBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC
        cj g cur stk
        (rWarm cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard maxNodes warmCntBV
          lam0Ptr probPtrW stPtr) := rfl

private theorem decomp_4 (cfgPtr workPtr pBV : Val i64) (tol : Val f64)
    (flags kBV poolMBV : Val i64) (hasWarm exactCard : Val Ty.bool)
    (maxNodes warmCntBV lam0Ptr probPtrW stPtr : Val i64) :
    rWarm cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard maxNodes warmCntBV
        lam0Ptr probPtrW stPtr =
      sWarm cfgPtr pBV kBV poolMBV hasWarm exactCard warmCntBV lam0Ptr probPtrW stPtr
        (sDfsEp workPtr tol flags poolMBV maxNodes lam0Ptr probPtrW stPtr) := rfl

private theorem wp_p12_congr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
     b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Val i64}
    (h : a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧
         a7 = b7 ∧ a8 = b8 ∧ a9 = b9 ∧ a10 = b10 ∧ a11 = b11 ∧ a12 = b12)
    (hwp : wp Γ Q X (f b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) m) :
    wp Γ Q X (f a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) m := by
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact hwp

private theorem bv64_mul8_ofNat (i : BitVec 64) :
    BitVec.ofNat 64 (8 * i.toNat) = i * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] := by
  rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_f64_cell64 h

private theorem loadVal_f64_array64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [← bv64_mul8_ofNat i]; exact loadVal_f64_array64 hi h

private theorem store_f64_array64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨h1, by rwa [array64_set a xs hi, sep_assoc]⟩

private theorem store_f64_array64_0 {a : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (h0 : 0 < xs.length) :
    storeOk m f64 a ∧ (array64 a (xs.set 0 v) ⋆ R) (storeMem m f64 a v) := by
  simpa using store_f64_array64 (i := 0) v h0 h

private theorem loadVal_array64_0 {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (h0 : 0 < xs.length) :
    loadVal m i64 a = some xs[0] := by
  simpa using loadVal_array64 (i := 0) h0 h

private theorem loadVal_u64_arr {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (h : (array64 a xs ⋆ R) m) (hi : i < xs.length) :
    loadVal m i64 (a + BitVec.ofNat 64 (8 * i)) = some xs[i] :=
  loadVal_array64 hi h

private theorem loadVal_rd_u64_arr {a : BitVec 64} {xs : List (BitVec 64)} (i : Nat)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i < xs.length) :
    loadVal m i64 (a + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64) = some xs[i] := by
  simpa using loadVal_array64 hi h

private theorem loadVal_rd_u64_cell {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m i64 (a + 0#64 * 8#64) = some v := by
  simpa using loadVal_cell64 h

private theorem store_wr_u64_arr {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64) ∧
      (array64 a (xs.set i v) ⋆ R)
        (storeMem m i64 (a + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64) v) := by
  simpa using store_array64 v hi h

private theorem wp_wr_u64_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Arg Val i64} {val : BitVec 64} (hv : v.val = val)
    (hm : (array64 wPtr ws ⋆ R) m) (hi : i < ws.length)
    (hk : ∀ m', (array64 wPtr (ws.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p.1, .var p0.1, ())⟩ fun p2 =>
      .store (t := i64) v (.var p2.1) (.jump Js.1 ())) m :=
  wp_join_group (fun _ m' => (array64 wPtr (ws.set i val) ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => by
      fsteps_straight
      exact head_wp_store (v := v) (val := val)
        (addr := wPtr + BitVec.ofNat 64 (8 * i) + 0#64 * 8#64) hv rfl
        (store_wr_u64_arr val hi hm) fun m' hm' => head_wp_jump rfl rfl (hJ () m' hm'))

private theorem wp_wr_f64_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (i : Nat) {v : Val f64} {hbc : f64.size = i64.size}
    (hm : (array64 wPtr ws ⋆ R) m) (hi : i < ws.length)
    (hk : ∀ m', (array64 wPtr (ws.set i v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
      .let_ ⟨.bitcast f64 i64 hbc, (.var v, ())⟩ fun pv =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.1 ()) .nil) fun Js2 =>
      .let_ ⟨.add i64, (.var wPtr, .imm (BitVec.ofNat 64 (8 * i)), ())⟩ fun p =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p.1, .var p0.1, ())⟩ fun p2 =>
      .store (t := i64) (.var pv.1) (.var p2.1) (.jump Js2.1 ())) m :=
  wp_join_group (fun _ m' => (array64 wPtr (ws.set i v) ⋆ R) m')
    (fun _ _ m' hm' => hk m' hm')
    (fun _ hJ => by
      fsteps_straight
      exact wp_wr_u64_grp i rfl hm hi fun m' hm' => head_wp_jump rfl rfl (hJ () m' hm'))

private theorem wp_wr_err1_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wPtr w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} {R : Mem 64 → Prop}
    (hm : (array64 wPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m)
    (hQ : ∀ m', (array64 wPtr [w0, w1, w2, w3, 1#64, w5, w6, w7] ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm 0, ())) .nil) fun Js =>
      .let_ ⟨.add i64, (.var wPtr, .imm 32, ())⟩ fun p =>
      .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var p.1, .var p0.1, ())⟩ fun p2 =>
      .store (t := i64) (.imm 1) (.var p2.1) (.jump Js.1 ())) m :=
  wp_wr_u64_grp 4 (val := 1#64) rfl hm (show 4 < 8 from by decide) fun m' hm' =>
    head_wp_ret rfl (hQ m' hm')

private theorem wp_hdr8_init_k {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hm : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ R) m)
    (hk : ∀ m', (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
      bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ =>
      .let_ ⟨.bitcast i64 f64 (by decide), (.imm 18442240474082181120, ())⟩ fun p1 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .let_ ⟨.bitcast i64 f64 (by decide), (.imm 9218868437227405312, ())⟩ fun p2 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .let_ ⟨.bitcast i64 f64 (by decide), (.imm 9218868437227405312, ())⟩ fun p3 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun J7 =>
        .let_ ⟨.add i64, (.var workPtr, .imm 56, ())⟩ fun a7 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z7 =>
        .let_ ⟨.add i64, (.var a7.1, .var z7.1, ())⟩ fun b7 =>
        .store (t := i64) (.imm 0) (.var b7.1) (.jump J7.1 ())) .nil) fun J6 =>
        .let_ ⟨.add i64, (.var workPtr, .imm 48, ())⟩ fun a6 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z6 =>
        .let_ ⟨.add i64, (.var a6.1, .var z6.1, ())⟩ fun b6 =>
        .store (t := i64) (.imm 0) (.var b6.1) (.jump J6.1 ())) .nil) fun J5 =>
        .let_ ⟨.add i64, (.var workPtr, .imm 40, ())⟩ fun a5 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z5 =>
        .let_ ⟨.add i64, (.var a5.1, .var z5.1, ())⟩ fun b5 =>
        .store (t := i64) (.imm 0) (.var b5.1) (.jump J5.1 ())) .nil) fun J4 =>
        .let_ ⟨.add i64, (.var workPtr, .imm 32, ())⟩ fun a4 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z4 =>
        .let_ ⟨.add i64, (.var a4.1, .var z4.1, ())⟩ fun b4 =>
        .store (t := i64) (.imm 7) (.var b4.1) (.jump J4.1 ())) .nil) fun J3 =>
        .let_ ⟨.bitcast f64 i64 (by decide), (.var p3.1, ())⟩ fun q3 =>
        .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J3.1 ()) .nil) fun J3b =>
        .let_ ⟨.add i64, (.var workPtr, .imm 24, ())⟩ fun a3 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z3 =>
        .let_ ⟨.add i64, (.var a3.1, .var z3.1, ())⟩ fun b3 =>
        .store (t := i64) (.var q3.1) (.var b3.1) (.jump J3b.1 ())) .nil) fun J2 =>
        .let_ ⟨.bitcast f64 i64 (by decide), (.var p2.1, ())⟩ fun q2 =>
        .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J2.1 ()) .nil) fun J2b =>
        .let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun a2 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z2 =>
        .let_ ⟨.add i64, (.var a2.1, .var z2.1, ())⟩ fun b2 =>
        .store (t := i64) (.var q2.1) (.var b2.1) (.jump J2b.1 ())) .nil) fun J1 =>
        .let_ ⟨.bitcast f64 i64 (by decide), (.var p1.1, ())⟩ fun q1 =>
        .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J1.1 ()) .nil) fun J1b =>
        .let_ ⟨.add i64, (.var workPtr, .imm 8, ())⟩ fun a1 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z1 =>
        .let_ ⟨.add i64, (.var a1.1, .var z1.1, ())⟩ fun b1 =>
        .store (t := i64) (.var q1.1) (.var b1.1) (.jump J1b.1 ())) .nil) fun J0 =>
        .let_ ⟨.add i64, (.var workPtr, .imm 0, ())⟩ fun a0 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z0 =>
        .let_ ⟨.add i64, (.var a0.1, .var z0.1, ())⟩ fun b0 =>
        .store (t := i64) (.imm 0) (.var b0.1) (.jump J0.1 ())) m := by
  refine wp_wr_u64_grp 0 (val := 0#64) rfl hm (show 0 < 8 from by decide) fun m1 hm1 => ?_
  fsteps_straight
  refine wp_wr_f64_grp 1 hm1 (show 1 < 8 from by decide) fun m2 hm2 => ?_
  fsteps_straight
  refine wp_wr_f64_grp 2 hm2 (show 2 < 8 from by decide) fun m3 hm3 => ?_
  fsteps_straight
  refine wp_wr_f64_grp 3 hm3 (show 3 < 8 from by decide) fun m4 hm4 => ?_
  refine wp_wr_u64_grp 4 (val := bwenErrBadBuf) rfl hm4 (show 4 < 8 from by decide) fun m5 hm5 => ?_
  refine wp_wr_u64_grp 5 (val := 0#64) rfl hm5 (show 5 < 8 from by decide) fun m6 hm6 => ?_
  refine wp_wr_u64_grp 6 (val := 0#64) rfl hm6 (show 6 < 8 from by decide) fun m7 hm7 => ?_
  refine wp_wr_u64_grp 7 (val := 0#64) rfl hm7 (show 7 < 8 from by decide) fun m8 hm8 =>
    hk m8 hm8

private theorem cardSt_toWords_len (st : BwenL0CardStateStruct) : st.toWords.length = 24 := rfl

private theorem cardSt_ld_u64 {stPtr : BitVec 64} {st : BwenL0CardStateStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 24)
    (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) :
    loadVal m i64 (stPtr + BitVec.ofNat 64 (8 * k)) =
      some (st.toWords[k]'(cardSt_toWords_len st ▸ hk)) :=
  loadVal_array64 (i := k) (cardSt_toWords_len st ▸ hk) hm

private theorem cardSt_ld_f64 {stPtr : BitVec 64} {st : BwenL0CardStateStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 24)
    (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) :
    loadVal m f64 (stPtr + BitVec.ofNat 64 (8 * k)) =
      some (st.toWords[k]'(cardSt_toWords_len st ▸ hk)) :=
  loadVal_f64_array64 (i := k) (cardSt_toWords_len st ▸ hk) hm

private theorem cardSt_st_u64 {stPtr v : BitVec 64} {st : BwenL0CardStateStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 24)
    (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) :
    storeOk m i64 (stPtr + BitVec.ofNat 64 (8 * k)) ∧
      (array64 stPtr (st.toWords.set k v) ⋆ R)
        (storeMem m i64 (stPtr + BitVec.ofNat 64 (8 * k)) v) :=
  store_array64 v (cardSt_toWords_len st ▸ hk) hm

private theorem cardSt_st_f64 {stPtr v : BitVec 64} {st : BwenL0CardStateStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 24)
    (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) :
    storeOk m f64 (stPtr + BitVec.ofNat 64 (8 * k)) ∧
      (array64 stPtr (st.toWords.set k v) ⋆ R)
        (storeMem m f64 (stPtr + BitVec.ofNat 64 (8 * k)) v) :=
  store_f64_array64 v (cardSt_toWords_len st ▸ hk) hm

private theorem cardSt_st_f64_0 {stPtr v : BitVec 64} {st : BwenL0CardStateStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) :
    storeOk m f64 stPtr ∧
      (BwenL0CardStateMem stPtr { st with cert := { st.cert with D_lo := v } } ⋆ R)
        (storeMem m f64 stPtr v) :=
  store_f64_array64_0 v hm (cardSt_toWords_len st ▸ by decide)

private theorem wp_st_cardSt_u64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st : BwenL0CardStateStruct} (st' : BwenL0CardStateStruct)
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {v : Arg Val i64} {pa : Arg Val i64} {val : BitVec 64}
    (i : Nat) (hi : i < 24) (hv : v.val = val) (ha : pa.val = stPtr + BitVec.ofNat 64 (8 * i))
    (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) (hEq : st.toWords.set i val = st'.toWords)
    (hk : ∀ m', (BwenL0CardStateMem stPtr st' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v pa k) m :=
  head_wp_store hv ha (cardSt_st_u64 i hi hm) fun m' hm' =>
    hk m' (by unfold BwenL0CardStateMem; rwa [← hEq])

private theorem wp_st_cardSt_f64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st : BwenL0CardStateStruct} (st' : BwenL0CardStateStruct)
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {v : Arg Val f64} {pa : Arg Val i64} {val : BitVec 64}
    (i : Nat) (hi : i < 24) (hv : v.val = val) (ha : pa.val = stPtr + BitVec.ofNat 64 (8 * i))
    (hm : (BwenL0CardStateMem stPtr st ⋆ R) m) (hEq : st.toWords.set i val = st'.toWords)
    (hk : ∀ m', (BwenL0CardStateMem stPtr st' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := f64) v pa k) m :=
  head_wp_store hv ha (cardSt_st_f64 i hi hm) fun m' hm' =>
    hk m' (by unfold BwenL0CardStateMem; rwa [← hEq])

private theorem slab_split_to_parse2
    {Pprob Al0 Awarm Acfg4 Awc Ahdr ApHi ApB Apr Ast Aw2 Abc Atc Arc Acj Ag Acur Astk Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ (Al0 ⋆ Awarm ⋆ (Acfg4 ⋆ Awc)) ⋆
      (Ahdr ⋆ ApHi ⋆ ApB ⋆ Apr ⋆ Ast ⋆ Aw2 ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Atail) ⋆
      R) m) :
    (Pprob ⋆ Apr ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆
      OpaqueFrame (ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Awarm ⋆
        OpaqueFrame (Acfg4 ⋆ Awc ⋆ Atail ⋆ R))) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem slab_parse2_to_out
    {Pprob Al0 Awarm Acfg4 Awc Ahdr ApHi ApB Apr Ast Aw2 Abc Atc Arc Acj Ag Acur Astk Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ Apr ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆
      OpaqueFrame (ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Awarm ⋆
        OpaqueFrame (Acfg4 ⋆ Awc ⋆ Atail ⋆ R))) m) :
    (Pprob ⋆ (Al0 ⋆ Awarm ⋆ (Acfg4 ⋆ Awc)) ⋆
      (Ahdr ⋆ ApHi ⋆ ApB ⋆ Apr ⋆ Ast ⋆ Aw2 ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Atail) ⋆
      R) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem slab_init_to_warm
    {Pprob Al0 Ahdr Ast Rtail ApHi ApB Abc Atc Arc Aw2 Acj Ag Acur Astk Awarm RcfgTail :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆ Rtail ⋆
      OpaqueFrame (ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Awarm ⋆
        OpaqueFrame RcfgTail)) m) :
    (Pprob ⋆ Al0 ⋆ Ahdr ⋆
      (Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk) ⋆
      Awarm ⋆ OpaqueFrame (Rtail ⋆ OpaqueFrame RcfgTail)) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem slab_ep_to_uncarve
    {Ahdr Pprob Al0 Ast ApHi ApB Abc Atc Arc Aw2 Acj Ag Acur Astk Awarm Rtail Acfg4 Awc Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Ahdr ⋆ Pprob ⋆ Al0 ⋆
      (Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk) ⋆
      OpaqueFrame (Awarm ⋆ OpaqueFrame (Rtail ⋆ OpaqueFrame (Acfg4 ⋆ Awc ⋆ Atail ⋆ R)))) m) :
    (Pprob ⋆ Rtail ⋆ (Al0 ⋆ Ahdr ⋆ Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆
      Acur ⋆ Astk ⋆ Awarm ⋆ Acfg4 ⋆ Awc ⋆ Atail ⋆ R)) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem slab_uncarved_to_out
    {Pb Apr Al0 Ahdr Ast ApHi ApB Abc Atc Arc Aw2 Acj Ag Acur Astk Awarm Acfg4 Awc Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Apr ⋆ (Al0 ⋆ Ahdr ⋆ Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆
      Acur ⋆ Astk ⋆ Awarm ⋆ Acfg4 ⋆ Awc ⋆ Atail ⋆ R)) m) :
    (Pb ⋆ (Al0 ⋆ Awarm ⋆ (Acfg4 ⋆ Awc)) ⋆
      (Ahdr ⋆ ApHi ⋆ ApB ⋆ Apr ⋆ Ast ⋆ Aw2 ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Atail) ⋆
      R) m :=
  sep_cast h (by fperm)

private theorem solve_warm_rejoin_mem {workPtr lam0Ptr probPtrW stPtr warmBase wi pBV
    hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb}
    {lam0Ws warmBetaWs pHiX pBetaX : List (BitVec 64)}
    {st1 stX : BwenL0CardStateStruct} {sb1 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {mX : Mem 64}
    (hPtX : L0CardPtEq stX st1)
    (hWarmSplit :
      array64 warmBase warmBetaWs =
        (array64 (warmBase + wi * pBV * 8#64) ((warmBetaWs.drop (wi.toNat * P.p)).take P.p) ⋆
          (array64 warmBase (warmBetaWs.take (wi.toNat * P.p)) ⋆
           array64 (warmBase + BitVec.ofNat 64 (8 * (wi.toNat * P.p + P.p)))
             (warmBetaWs.drop (wi.toNat * P.p + P.p)))))
    (hmX :
      (BwenL0CardStateMem stPtr stX ⋆
        array64 st1.pPoolPHi pHiX ⋆ array64 st1.pPoolBeta pBetaX ⋆
        array64 (warmBase + wi * pBV * 8#64) ((warmBetaWs.drop (wi.toNat * P.p)).take P.p) ⋆
        (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 st1.pBetaCand sb1.betaCandWs ⋆ array64 st1.pThetaCand sb1.thetaCandWs ⋆
          array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
          array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
          array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
          array (t := i8) st1.pStackBuf sb1.stackBs ⋆
          OpaqueFrame (array64 warmBase (warmBetaWs.take (wi.toNat * P.p)) ⋆
            array64 (warmBase + BitVec.ofNat 64 (8 * (wi.toNat * P.p + P.p)))
              (warmBetaWs.drop (wi.toNat * P.p + P.p)) ⋆ OpaqueFrame Rrest))) mX) :
    (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr stX { sb1 with poolPHiWs := pHiX, poolBetaWs := pBetaX } ⋆
      OpaqueFrame ((if true then array64 warmBase warmBetaWs else emp) ⋆
        OpaqueFrame Rrest)) mX := by
  unfold OpaqueFrame at hmX ⊢; simp only [↓reduceIte]; rw [hWarmSplit]; unfold L0CardStateMem
  rw [hPtX.1, hPtX.2.1, hPtX.2.2.1, hPtX.2.2.2.1, hPtX.2.2.2.2.1,
    hPtX.2.2.2.2.2.1, hPtX.2.2.2.2.2.2.1, hPtX.2.2.2.2.2.2.2.1,
    hPtX.2.2.2.2.2.2.2.2.1, hPtX.2.2.2.2.2.2.2.2.2.1]
  exact sep_cast hmX (by fperm)

/-! ## 2. 5 Opaque-`k` Stage WP Lemmas -/

private theorem solve_dfs_ep_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr tol flags poolMBV maxNodes lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hStM : st0.poolM = poolMBV) (hKLe : st0.cardK.toNat ≤ P.p)
    (hPlenLe : st0.poolLen.toNat ≤ poolMBV.toNat)
    (hWf0 : L0CardBufsWf P.n P.p poolMBV.toNat sb0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFin0 : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid0 : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) poolMBV.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat))
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆ OpaqueFrame Rrest) m0)
    (hQ : ∀ (okD : Bool) (stF : BwenL0CardStateStruct) (sbF : L0CardBufs)
      (bestP worstP : BitVec 64) (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, bestP, worstP, stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
      L0CardBufsWf P.n P.p poolMBV.toNat sbF → L0CardPtEq stF st0 →
      stF.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs →
      (1 ≤ stF.poolLen.toNat →
        bestP = sbF.poolPHiWs.getD 0 0#64 ∧
        worstP = sbF.poolPHiWs.getD (stF.poolLen.toNat - 1) 0#64) →
      (okD = true → 1 ≤ stF.poolLen.toNat ∧ f64IsFinite stF.minDLo = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) poolMBV.toNat
          (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat) (f64ValRat tol) []) →
      (array64 workPtr hdrOut ⋆ ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stF sbF ⋆ OpaqueFrame Rrest) m' →
      Q (rc, ()) m') :
    wp Γ Q X (sDfsEp workPtr tol flags poolMBV maxNodes lam0Ptr probPtrW stPtr) m0 := by
  unfold sDfsEp
  refine head_wp_call (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ())) rfl
    (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ()) m0 _ X
      ⟨ps2, pb2, P, lam0, lam0Ws, st0, sb0, poolMBV.toNat,
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rrest,
        sep_cast hm0 (by fperm), hValP, hL0P, hM1, hMM, by rw [hStM], hKLe, hPlenLe, hWf0,
        hlam0L, hlamVal, htolF, htolNN, hFin0, hValid0,
        fun okD stF sbF mF hWfF hPtF hPlenF hFinF hmF hokD => ?_⟩)
  let Rfin : Mem 64 → Prop :=
    ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 stF.pPoolBeta sbF.poolBetaWs ⋆ array64 stF.pBetaCand sbF.betaCandWs ⋆
      array64 stF.pThetaCand sbF.thetaCandWs ⋆ array64 stF.pRCand sbF.rCandWs ⋆
      array64 stF.pWork2n sbF.w2nWs ⋆ array64 stF.pCjBuf sbF.cjWs ⋆
      array64 stF.pGBuf sbF.gWs ⋆ array (t := i8) stF.pCurAssign sbF.curAssignBs ⋆
      array (t := i8) stF.pStackBuf sbF.stackBs ⋆ OpaqueFrame Rrest
  let S : Mem 64 → Prop :=
    BwenL0CardStateMem stPtr stF ⋆ array64 stF.pPoolPHi sbF.poolPHiWs ⋆ OpaqueFrame Rfin
  have hmS : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ S) mF := by
    unfold L0CardStateMem at hmF; dsimp only [S, Rfin]; exact sep_cast hmF (by fperm [OpaqueFrame])
  have hLdSt : ∀ k (hk : k < 24) ws m', (array64 workPtr ws ⋆ S) m' →
      loadVal m' i64 (stPtr + BitVec.ofNat 64 (8 * k)) =
        some (stF.toWords[k]'(cardSt_toWords_len stF ▸ hk)) := fun k hk ws _ h =>
    cardSt_ld_u64 k hk
      (R := array64 workPtr ws ⋆ array64 stF.pPoolPHi sbF.poolPHiWs ⋆ OpaqueFrame Rfin)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdStF : ∀ k (hk : k < 24) ws m', (array64 workPtr ws ⋆ S) m' →
      loadVal m' f64 (stPtr + BitVec.ofNat 64 (8 * k)) =
        some (stF.toWords[k]'(cardSt_toWords_len stF ▸ hk)) := fun k hk ws _ h =>
    cardSt_ld_f64 k hk
      (R := array64 workPtr ws ⋆ array64 stF.pPoolPHi sbF.poolPHiWs ⋆ OpaqueFrame Rfin)
      (sep_cast h (by dsimp only [S]; fperm))
  have hLdPHi : ∀ (i : BitVec 64) (hi : i.toNat < sbF.poolPHiWs.length) ws m',
      (array64 workPtr ws ⋆ S) m' →
      loadVal m' f64 (stF.pPoolPHi + i * 8#64) = some (sbF.poolPHiWs[i.toNat]'hi) :=
    fun i hi ws _ h =>
      loadVal_f64_array64_bv hi
        (R := array64 workPtr ws ⋆ BwenL0CardStateMem stPtr stF ⋆ OpaqueFrame Rfin)
        (sep_cast h (by dsimp only [S]; fperm))
  fsteps_straight
  refine head_wp_load rfl (hLdSt 21 (by decide) _ _ hmS) ?_
  refine wp_join_same (ts := [f64])
    (fun bp => 1 ≤ stF.poolLen.toNat → bp.1 = sbF.poolPHiWs.getD 0 0#64)
    (fun _ bp hBest => ?_) (fun J hJ => ?_)
  · refine wp_join_same (ts := [f64])
      (fun wp_ => 1 ≤ stF.poolLen.toNat →
        wp_.1 = sbF.poolPHiWs.getD (stF.poolLen.toNat - 1) 0#64)
      (fun _ wp_ hWorst => ?_) (fun J2 hJ2 => ?_)
    · let rc : BitVec 64 := if okD then 1#64 else 0#64
      refine wp_join_same (ts := [i64]) (fun r => r.1 = rc) (fun _ r hrc => ?_)
        (fun Jr hJr => by
          cases okD
          · c0_hsplit_nobound
            · exact absurd hc Bool.false_ne_true
            · exact head_wp_jump rfl rfl (hJr (0#64, ()) rfl)
          · c0_hsplit_nobound
            · exact head_wp_jump rfl rfl (hJr (1#64, ()) rfl)
            · exact absurd hc Bool.false_ne_true.symm)
      rcases r with ⟨rcV, ⟨⟩⟩; dsimp only at hrc; subst hrc
      refine wp_wr_u64_grp 0 (val := rc) rfl hmS (show 0 < 8 from by decide) fun m1 hm1 => ?_
      fsteps_straight
      refine head_wp_load rfl (hLdStF 22 (by decide) _ _ hm1) ?_
      refine wp_wr_f64_grp 1 hm1 (show 1 < 8 from by decide) fun m2 hm2 => ?_
      refine wp_wr_f64_grp 2 hm2 (show 2 < 8 from by decide) fun m3 hm3 => ?_
      refine wp_wr_f64_grp 3 hm3 (show 3 < 8 from by decide) fun m4 hm4 => ?_
      fsteps_straight
      refine head_wp_load rfl (hLdSt 8 (by decide) _ _ hm4) ?_
      refine wp_wr_u64_grp 4 (val := stF.cert.errCode) rfl hm4
        (show 4 < 8 from by decide) fun m5 hm5 => ?_
      fsteps_straight
      refine head_wp_load rfl (hLdSt 23 (by decide) _ _ hm5) ?_
      refine wp_wr_u64_grp 5 (val := stF.nodesExplored) rfl hm5
        (show 5 < 8 from by decide) fun m6 hm6 => ?_
      refine wp_wr_u64_grp 6 (val := stF.poolLen) rfl hm6
        (show 6 < 8 from by decide) fun m7 hm7 => ?_
      refine wp_wr_u64_grp 7 (val := poolMBV) rfl hm7
        (show 7 < 8 from by decide) fun m8 hm8 => ?_
      refine wp_join_same (ts := [i64]) (fun r2 => r2.1 = rc) (fun _ r2 hrc2 => ?_)
        (fun Jr2 hJr2 => by
          cases okD
          · c0_hsplit_nobound
            · exact absurd hc Bool.false_ne_true
            · exact head_wp_jump rfl rfl (hJr2 (0#64, ()) rfl)
          · c0_hsplit_nobound
            · exact head_wp_jump rfl rfl (hJr2 (1#64, ()) rfl)
            · exact absurd hc Bool.false_ne_true.symm)
      rcases r2 with ⟨rc2, ⟨⟩⟩; dsimp only at hrc2; subst hrc2
      refine head_wp_ret rfl (hQ okD stF sbF bp.1 wp_.1 m8 hWfF hPtF hPlenF hFinF
        (fun h1 => ⟨hBest h1, hWorst h1⟩) hokD ?_)
      have hm8' : (array64 workPtr [rc, stF.minDLo, bp.1, wp_.1, stF.cert.errCode,
        stF.nodesExplored, stF.poolLen, poolMBV] ⋆ S) m8 := hm8
      dsimp only [S, Rfin] at hm8'; unfold L0CardStateMem
      exact sep_cast hm8' (by fperm [OpaqueFrame])
    · c0_hsplit_nobound
      · have h1 : 1 ≤ stF.poolLen.toNat := hc
        have hSub1 : (stF.poolLen - 1#64).toNat = stF.poolLen.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (show (1#64 : BitVec 64).toNat ≤ stF.poolLen.toNat from h1)]
          rfl
        have hlt : (stF.poolLen - 1#64).toNat < sbF.poolPHiWs.length :=
          hSub1 ▸ hWfF.1 ▸ Nat.lt_of_lt_of_le (Nat.sub_lt h1 (by decide)) hPlenF
        fsteps_straight
        refine head_wp_load rfl (hLdSt 9 (by decide) _ _ hmS) ?_
        fsteps_straight
        refine head_wp_load rfl (hLdPHi (stF.poolLen - 1#64) hlt _ _ hmS) ?_
        exact head_wp_jump rfl rfl (hJ2 (sbF.poolPHiWs[(stF.poolLen - 1#64).toNat]'hlt, ()) fun _ =>
          getElem_eq_getD sbF.poolPHiWs 0#64 hlt hSub1)
      · fsteps_straight
        exact hJ2 (ivPInfBits, ()) fun h1 => absurd h1 hc
  · c0_hsplit_nobound
    · have h1 : 1 ≤ stF.poolLen.toNat := hc
      have hlt : (0#64 : BitVec 64).toNat < sbF.poolPHiWs.length :=
        hWfF.1 ▸ Nat.lt_of_lt_of_le h1 hPlenF
      fsteps_straight
      refine head_wp_load rfl (hLdSt 9 (by decide) _ _ hmS) ?_
      fsteps_straight
      refine head_wp_load rfl (hLdPHi 0#64 hlt _ _ hmS) ?_
      exact head_wp_jump rfl rfl (hJ (sbF.poolPHiWs[0]'hlt, ()) fun _ =>
        getElem_eq_getD sbF.poolPHiWs 0#64 hlt rfl)
    · fsteps_straight
      exact hJ (ivPInfBits, ()) fun h1 => absurd h1 hc

private theorem solve_warm_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfgPtr workPtr pBV flags kBV poolMBV warmCntBV lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {hasWarm exactCard : Bool}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws warmBetaWs : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64} {k : Expr Val Cont [i64]}
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hpBV : pBV.toNat = P.p) (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hPlen0 : st0.poolLen = 0#64) (hWf0 : L0CardBufsWf P.n P.p poolMBV.toNat sb0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ poolMBV.toNat ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) m0)
    (hk : ∀ (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p poolMBV.toNat sb1 → L0CardPtEq st1 st0 →
      st1.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs →
      UnifiedTopMPoolValid P lam0 (decodeCardMode flags kBV.toNat) poolMBV.toNat
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat) →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        L0CardStateMem stPtr st1 sb1 ⋆
        OpaqueFrame ((if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs
          else emp) ⋆ OpaqueFrame Rrest)) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (sWarm cfgPtr pBV kBV poolMBV hasWarm exactCard warmCntBV lam0Ptr probPtrW stPtr
      k) m0 := by
  let mode := decodeCardMode flags kBV.toNat
  let warmBase := cfgPtr + 32#64 + pBV * 8#64 + 8#64
  let RwarmTail : Mem 64 → Prop :=
    (if hasWarm then array64 warmBase warmBetaWs else emp) ⋆ OpaqueFrame Rrest
  let PostWarmPred : Mem 64 → Prop := fun m1 =>
    ∃ (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs),
      L0CardBufsWf P.n P.p poolMBV.toNat sb1 ∧ L0CardPtEq st1 st0 ∧
      st1.poolLen.toNat ≤ poolMBV.toNat ∧
      PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs ∧
      UnifiedTopMPoolValid P lam0 mode poolMBV.toNat
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat) ∧
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ OpaqueFrame RwarmTail) m1
  unfold sWarm
  refine wp_join0 PostWarmPred
    (fun _ m1 h1 => by
      rcases h1 with ⟨st1, sb1, hWf1, hPt1, hPlen1, hFin1, hValid1, hm1'⟩
      exact hk st1 sb1 m1 hWf1 hPt1 hPlen1 hFin1 hValid1 hm1')
    (fun J hJ => ?_)
  have hInitPost : PostWarmPred m0 := by
    refine ⟨st0, sb0, hWf0, l0CardPtEq_refl st0, by rw [hPlen0]; exact Nat.zero_le _,
      fun a ha => by rw [hPlen0] at ha; exact absurd ha (Nat.not_lt_zero _), ?_, ?_⟩
    · rw [hPlen0]; exact unifiedL0_topm_empty_valid P lam0 mode poolMBV.toNat
    · unfold OpaqueFrame; dsimp only [RwarmTail, warmBase]; exact sep_cast hm0 (by fperm)
  cases hasWarm
  · c0_hsplit_nobound
    · exact absurd hc Bool.false_ne_true
    · exact head_wp_jump rfl rfl (hJ m0 hInitPost)
  · obtain ⟨hWcntLe, hWbetaLen⟩ := hWarmCfg rfl
    have hWcntMaxP : warmCntBV.toNat ≤ l0CardMaxP :=
      Nat.le_trans hWcntLe (Nat.le_trans hMM (by decide))
    have hP1 : 1 ≤ P.p := P.hp.1; have hPMax : P.p ≤ l0CardMaxP := hL0P.2.2.1
    c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun x mL => x.1.toNat ≤ warmCntBV.toNat ∧ PostWarmPred mL)
      (fun x => warmCntBV.toNat - x.1.toNat)
      (fun Jw hJw => head_wp_jump rfl rfl (hJw (0#64, ()) m0 ⟨Nat.zero_le _, hInitPost⟩))
      (fun Jw x mL hInv ihW => ?_)
    rcases x with ⟨wi, ⟨⟩⟩
    rcases hInv with ⟨hwiLe, stC, sbC, hWfC, hPtC, hPlenC, hFinC, hValidC, hmC⟩
    c0_hsplit_nobound
    rotate_left
    · exact head_wp_jump rfl rfl (hJ mL ⟨stC, sbC, hWfC, hPtC, hPlenC, hFinC, hValidC, hmC⟩)
    have hwiLt : wi.toNat < warmCntBV.toNat := hc
    have hwi1 : (wi + 1#64).toNat = wi.toNat + 1 :=
      bv64_add1_toNat wi (Nat.lt_of_le_of_lt hwiLt (Nat.lt_of_le_of_lt hWcntMaxP (by decide)))
    refine wp_join0 PostWarmPred
      (fun _ mN hmN => by
        fsteps_straight
        exact ihW (wi + 1#64, ()) mN
          (by dsimp only; rw [hwi1]; exact Nat.sub_lt_sub_left hwiLt (Nat.lt_succ_self _))
          ⟨by rw [hwi1]; exact hwiLt, hmN⟩)
      (fun Jnext hJnext => ?_)
    let wbWs := (warmBetaWs.drop (wi.toNat * P.p)).take P.p
    have hwbLen : wbWs.length = P.p := row_take_len hWbetaLen hwiLt
    have hWarmSplit := array64_row_split_eq (base := warmBase) (ws := warmBetaWs)
      (aBV := wi) (pBV := pBV) hWbetaLen hwiLt hpBV hWcntMaxP hPMax
    let RwbOut : Mem 64 → Prop :=
      array64 warmBase (warmBetaWs.take (wi.toNat * P.p)) ⋆
      array64 (warmBase + BitVec.ofNat 64 (8 * (wi.toNat * P.p + P.p)))
        (warmBetaWs.drop (wi.toNat * P.p + P.p)) ⋆ OpaqueFrame Rrest
    let RstTail : Mem 64 → Prop :=
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
      array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pThetaCand sbC.thetaCandWs ⋆
      array64 stC.pRCand sbC.rCandWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
      array64 stC.pGBuf sbC.gWs ⋆ array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
      array (t := i8) stC.pStackBuf sbC.stackBs ⋆ OpaqueFrame RwbOut
    have hmStC : (BwenL0CardStateMem stPtr stC ⋆
        (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
         array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
         array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
         array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pThetaCand sbC.thetaCandWs ⋆
         array64 stC.pRCand sbC.rCandWs ⋆ array64 stC.pWork2n sbC.w2nWs ⋆
         array64 stC.pCjBuf sbC.cjWs ⋆ array64 stC.pGBuf sbC.gWs ⋆
         array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
         array (t := i8) stC.pStackBuf sbC.stackBs ⋆ OpaqueFrame RwarmTail)) mL := by
      unfold L0CardStateMem at hmC; exact sep_cast hmC (by fperm)
    have hmSplit :
        (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 (warmBase + wi * pBV * 8#64) wbWs ⋆
          array64 stC.pWork2n sbC.w2nWs ⋆ BwenCertOutMem stPtr stC.cert ⋆
          (array64 (stPtr + 72#64)
            [stC.pPoolPHi, stC.pPoolBeta, stC.pBetaCand, stC.pThetaCand, stC.pRCand,
             stC.pWork2n, stC.pCjBuf, stC.pGBuf, stC.pCurAssign, stC.pStackBuf,
             stC.cardK, stC.poolM, stC.poolLen, stC.minDLo, stC.nodesExplored] ⋆
           OpaqueFrame RstTail)) mL := by
      dsimp only [RwarmTail, RstTail, RwbOut, wbWs] at hmC ⊢
      unfold OpaqueFrame at hmC ⊢; simp only [↓reduceIte] at hmC
      rw [hWarmSplit] at hmC; unfold L0CardStateMem at hmC
      rw [cardStateMem_split_cert stPtr stC] at hmC; exact sep_cast hmC (by fperm)
    fsteps_straight
    refine head_wp_load rfl (cardSt_ld_u64 14 (by decide) hmStC) ?_
    fsteps_straight
    refine head_wp_call
      (vs := (probPtrW, lam0Ptr, warmBase + wi * pBV * 8#64, stC.pWork2n, stPtr, ())) rfl
      (hPrimal (probPtrW, lam0Ptr, warmBase + wi * pBV * 8#64, stC.pWork2n, stPtr, ()) mL _ X
        ⟨ps2, pb2, P, lam0, lam0Ws, wbWs, sbC.w2nWs, stC.cert,
          array64 (stPtr + 72#64)
            [stC.pPoolPHi, stC.pPoolBeta, stC.pBetaCand, stC.pThetaCand, stC.pRCand,
             stC.pWork2n, stC.pCjBuf, stC.pGBuf, stC.pCurAssign, stC.pStackBuf,
             stC.cardK, stC.poolM, stC.poolLen, stC.minDLo, stC.nodesExplored] ⋆
          OpaqueFrame RstTail,
          hmSplit, hValP, hL0P, hlam0L, hwbLen, hWfC.2.2.2.2.2.1, hlamVal,
          fun okP w2n' out' m1 hw2nL' hm1 hokP => ?_⟩)
    let st1 : BwenL0CardStateStruct := { stC with cert := out' }
    let sb1 : L0CardBufs := { sbC with w2nWs := w2n' }
    let R12 : Mem 64 → Prop :=
      ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        array64 st1.pBetaCand sb1.betaCandWs ⋆ array64 st1.pThetaCand sb1.thetaCandWs ⋆
        array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
        array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
        array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
        array (t := i8) st1.pStackBuf sb1.stackBs ⋆ OpaqueFrame RwbOut
    have hWf1 : L0CardBufsWf P.n P.p poolMBV.toNat sb1 :=
      ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hw2nL',
       hWfC.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.1,
       hWfC.2.2.2.2.2.2.2.2.2⟩
    have hRejoin1 : ∀ (mX : Mem 64) (stX : BwenL0CardStateStruct)
        (pHiX pBetaX : List (BitVec 64)),
        L0CardPtEq stX st1 → pHiX.length = poolMBV.toNat → pBetaX.length = poolMBV.toNat * P.p →
        stX.poolLen.toNat ≤ poolMBV.toNat → PoolWordsFinite P.p stX.poolLen.toNat pHiX pBetaX →
        UnifiedTopMPoolValid P lam0 mode poolMBV.toNat
          (decodePool P.p pHiX pBetaX stX.poolLen.toNat) →
        (BwenL0CardStateMem stPtr stX ⋆ array64 st1.pPoolPHi pHiX ⋆ array64 st1.pPoolBeta pBetaX ⋆
          array64 (warmBase + wi * pBV * 8#64) wbWs ⋆ R12) mX → PostWarmPred mX :=
      fun mX stX pHiX pBetaX hPtX hpH hpB hPl hF hV hmX =>
        ⟨stX, { sb1 with poolPHiWs := pHiX, poolBetaWs := pBetaX },
          ⟨hpH, hpB, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1, hWf1.2.2.2.2.2.1,
           hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.1,
           hWf1.2.2.2.2.2.2.2.2.2⟩,
          l0CardPtEq_trans hPtX hPtC, hPl, hF, hV, solve_warm_rejoin_mem hPtX hWarmSplit hmX⟩
    have hm1Pack : (BwenL0CardStateMem stPtr st1 ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
        array64 st1.pPoolBeta sb1.poolBetaWs ⋆
        array64 (warmBase + wi * pBV * 8#64) wbWs ⋆ R12) m1 := by
      rw [cardStateMem_split_cert stPtr st1]
      unfold OpaqueFrame at hm1; dsimp only [RstTail] at hm1
      dsimp only [R12, st1, sb1]; exact sep_cast hm1 (by fperm)
    have hPost1 : PostWarmPred m1 :=
      hRejoin1 m1 st1 sb1.poolPHiWs sb1.poolBetaWs (l0CardPtEq_refl st1)
        hWf1.1 hWf1.2.1 hPlenC hFinC hValidC hm1Pack
    cases okP
    · c0_hsplit_nobound
      · exact absurd hc Bool.false_ne_true
      · exact head_wp_jump rfl rfl (hJnext m1 hPost1)
    · obtain ⟨hPHiF, hWbFin, hBox, hObj⟩ := hokP rfl
      let β : RVec P.p := fun j => f64ValRat (wbWs.getD j.val 0#64)
      let Rsupp : Mem 64 → Prop :=
        BwenL0CardStateMem stPtr st1 ⋆ array64 st1.pPoolPHi sb1.poolPHiWs ⋆
          array64 st1.pPoolBeta sb1.poolBetaWs ⋆ R12
      have hm1Supp : (array64 (warmBase + wi * pBV * 8#64) wbWs ⋆ OpaqueFrame Rsupp) m1 := by
        unfold OpaqueFrame; dsimp only [Rsupp]; exact sep_cast hm1Pack (by fperm)
      c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
      refine wp_loop_inv_same (ts := [i64, i64])
        (fun x => x.2.1.toNat ≤ P.p ∧ x.1.toNat ≤ x.2.1.toNat ∧
          x.1.toNat = finCount (fun k : Fin P.p =>
            (decide (k.val < x.2.1.toNat)) && (if β k = 0 then false else true)))
        (fun x => P.p - x.2.1.toNat)
        (fun Js hJs => head_wp_jump rfl rfl (hJs (0#64, 0#64, ())
          ⟨Nat.zero_le _, Nat.le_refl _, (finCount_range_zero _).symm⟩))
        (fun Js x hS ihS => ?_)
      rcases x with ⟨supp, j, ⟨⟩⟩; rcases hS with ⟨hjLe, hsuppLe, hsuppEq⟩
      c0_hsplit_nobound
      · have hjLt : j.toNat < P.p := hpBV ▸ hc
        have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
          bv64_add1_toNat j (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hPMax (by decide)))
        have hs1 : (supp + 1#64).toNat = supp.toNat + 1 :=
          bv64_add1_toNat supp (Nat.lt_of_le_of_lt (Nat.lt_of_le_of_lt hsuppLe hjLt)
            (Nat.lt_of_le_of_lt hPMax (by decide)))
        have hjWb : j.toNat < wbWs.length := hwbLen ▸ hjLt
        have hwbE : wbWs[j.toNat]'hjWb = wbWs.getD j.toNat 0#64 :=
          getElem_eq_getD wbWs 0#64 hjWb rfl
        have hbf : f64IsFinite (wbWs[j.toNat]'hjWb) = true := hwbE ▸ hWbFin ⟨j.toNat, hjLt⟩
        refine wp_join_same (ts := [i64])
          (fun sp => sp.1.toNat ≤ j.toNat + 1 ∧
            sp.1.toNat = finCount (fun k : Fin P.p =>
              (decide (k.val < j.toNat + 1)) && (if β k = 0 then false else true)))
          (fun _ sp hsp => by
            fsteps_straight
            exact ihS (sp.1, j + 1#64, ())
              (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
              ⟨by rw [hj1]; exact hjLt, by rw [hj1]; exact hsp.1, by rw [hj1]; exact hsp.2⟩)
          (fun Jinc hJinc => ?_)
        fsteps_straight
        refine head_wp_load rfl (loadVal_f64_array64_bv hjWb hm1Supp) ?_
        c0_hsplit_nobound
        · fsteps_straight
          refine hJinc (supp + 1#64, ())
            ⟨by rw [hs1]; exact Nat.add_le_add_right hsuppLe 1, ?_⟩
          have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 := by
            dsimp only [β]; rw [← hwbE]; exact (fcmpLeaf_ne_zero_iff hbf).mp hc
          rw [hs1, hsuppEq, finCount_range_step _ hjLt]; simp [hnz]
        · refine head_wp_jump rfl rfl (hJinc (supp, ()) ⟨Nat.le_succ_of_le hsuppLe, ?_⟩)
          have hz : β ⟨j.toNat, hjLt⟩ = 0 := by
            dsimp only [β]; rw [← hwbE]
            by_cases h0 : f64ValRat (wbWs[j.toNat]'hjWb) = 0
            · exact h0
            · exfalso; exact Bool.false_ne_true (hc.symm.trans ((fcmpLeaf_ne_zero_iff hbf).mpr h0))
          rw [hsuppEq, finCount_range_step _ hjLt]; simp [hz]
      · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hpBV ▸ Nat.not_lt.mp hc)
        have hSuppFinal : supp.toNat = supportCount β := by
          rw [hsuppEq, hjEq]; exact finCount_range_full _
        refine wp_join_same (ts := [i32]) (fun co => co.1 ≠ 0#32 → CardFeas mode β)
          (fun _ co hCardImp => ?_) (fun Jc hJc => ?_)
        · refine wp_join0 PostWarmPred
            (fun _ m2 hm2 => head_wp_jump rfl rfl (hJnext m2 hm2))
            (fun Jins hJins => ?_)
          c0_hsplit_nobound
          · have hCardFeas : CardFeas mode β := hCardImp (bne_iff_ne.mp hc)
            have hm1Ins : (BwenL0CardStateMem stPtr st1 ⋆
                (array64 st1.pPoolPHi sb1.poolPHiWs ⋆ array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                 array64 (warmBase + wi * pBV * 8#64) wbWs ⋆ OpaqueFrame R12)) m1 := by
              unfold OpaqueFrame; exact sep_cast hm1Pack (by fperm)
            fsteps_straight
            refine head_wp_load rfl (cardSt_ld_f64 1 (by decide) hm1Ins) ?_
            refine head_wp_call
              (vs := (stPtr, warmBase + wi * pBV * 8#64, out'.P_hi, pBV, poolMBV, ())) rfl
              (hPoolIns (stPtr, warmBase + wi * pBV * 8#64, out'.P_hi, pBV, poolMBV, ()) m1 _ X
                ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, wbWs, OpaqueFrame R12,
                  sep_cast hm1Ins (by fperm),
                  hpBV.symm ▸ hP1, hpBV.symm ▸ hPMax, hM1, hMM, hPlenC, hWf1.1,
                  by rw [hpBV]; exact hWf1.2.1, by rw [hpBV]; exact hwbLen,
                  by rw [hpBV]; exact hFinC, hPHiF, fun j => hWbFin ⟨j.val, hpBV ▸ j.isLt⟩,
                  fun retLen pHi' pBeta' m2 hpHi' hpBeta' _ hRetLe hFin' hm2 hPoolCase => ?_⟩)
            have hpBeta'' : pBeta'.length = poolMBV.toNat * P.p := by rwa [hpBV] at hpBeta'
            have hFin'' : PoolWordsFinite P.p retLen.toNat pHi' pBeta' := by rwa [hpBV] at hFin'
            have hValid' := pool_valid_of_insert_case hpBV hValidC hBox hCardFeas hObj hPoolCase
            refine head_wp_jump rfl rfl (hJins m2 (hRejoin1 m2 { st1 with poolLen := retLen }
              pHi' pBeta' (l0CardPtEq_refl st1) hpHi' hpBeta'' hRetLe hFin'' hValid' ?_))
            unfold OpaqueFrame at hm2; exact sep_cast hm2 (by fperm)
          · exact head_wp_jump rfl rfl (hJins m1 hPost1)
        · cases exactCard
          · c0_hsplit_nobound
            · exact absurd hc Bool.false_ne_true
            · fsteps_straight
              refine hJc _ fun hne => ?_
              have hle : supp.toNat ≤ kBV.toNat := by
                cases hule : supp.ule kBV
                · rw [hule] at hne; exact absurd rfl hne
                · simpa [BitVec.ule] using hule
              dsimp only [mode, decodeCardMode]
              rw [hExactEq.symm]; simp only [Bool.false_eq_true, ↓reduceIte]
              unfold CardFeas; exact hSuppFinal ▸ hle
          · c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
            fsteps_straight
            refine hJc _ fun hne => ?_
            have heq : supp = kBV := by
              cases hbe : (supp == kBV)
              · rw [hbe] at hne; exact absurd rfl hne
              · exact beq_iff_eq.mp hbe
            dsimp only [mode, decodeCardMode]
            rw [hExactEq.symm]; simp only [↓reduceIte]
            unfold CardFeas; rw [← hSuppFinal, heq]

private theorem solve_parse_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen workPtr kBV poolMBV lam0Ptr poolPHiPtr poolBetaPtr probPtrW stPtr
      w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {n p : Nat} {pBs : List UInt8} {pws1 lam0Ws probW stW : List (BitVec 64)}
    {Rbufs : Mem 64 → Prop} {m0 : Mem 64} {k : Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : (pws1.getD 2 0#64).toNat = n) (hpEq1 : (pws1.getD 3 0#64).toNat = p)
    (hlam0L : lam0Ws.length = p) (hpL : probW.length = 13) (hstL : stW.length = 24)
    (hm0 : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr stW ⋆ OpaqueFrame Rbufs) m0)
    (hErr : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64), prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆
        array64 stPtr stW ⋆ OpaqueFrame Rbufs) m1 →
      Q (0#64, ()) m1)
    (hk : ∀ (ps2 : BwenProbStruct) (pb2 : ProbBufs) (pws2 : List (BitVec 64))
      (P : UnifiedProb) (lam0 : RVec P.p) (Rtail : Mem 64 → Prop)
      (stInit : BwenL0CardStateStruct) (mInit : Mem 64),
      bytes64 pws2 = pBs → ParsedProbLayout probPtr pws2 ps2 pb2 →
      ValidatedProb ps2 pb2 P → L0CardValidProb P lam0 → P.n = n → P.p = p →
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
      (∀ {Rf : Mem 64 → Prop} {m : Mem 64},
        (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
        (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m) →
      stInit.pPoolPHi = poolPHiPtr → stInit.pPoolBeta = poolBetaPtr →
      stInit.pBetaCand = bCandPtr → stInit.pThetaCand = tCandPtr →
      stInit.pRCand = rCandPtr → stInit.pWork2n = w2nPtr →
      stInit.pCjBuf = cjPtr → stInit.pGBuf = gPtr →
      stInit.pCurAssign = curAssignPtr → stInit.pStackBuf = stackBufPtr →
      stInit.cardK = kBV → stInit.poolM = poolMBV → stInit.poolLen = 0#64 →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        BwenL0CardStateMem stPtr stInit ⋆ Rtail ⋆ OpaqueFrame Rbufs) mInit →
      wp Γ Q X k mInit) :
    wp Γ Q X (sParseInit probPtr plen workPtr kBV poolMBV lam0Ptr poolPHiPtr poolBetaPtr probPtrW
      stPtr w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr k) m0 := by
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let Rother : Mem 64 → Prop := array64 stPtr stW ⋆ OpaqueFrame Rbufs
  let Rslab : Mem 64 → Prop := array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rother
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    dsimp only [Rslab, Rother, hdrW]; exact sep_cast hm0 (by fperm [OpaqueFrame])
  unfold sParseInit
  refine wp_join_group (fun _ m1 => ∃ prob' : List (BitVec 64),
      prob'.length = 13 ∧ (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rslab) m1)
    (fun _ _ m1 h1 => by
      rcases h1 with ⟨prob', hp', hm1⟩
      unfold OpaqueFrame at hm1; dsimp only [Rslab] at hm1
      let Rjb : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rother
      have hm1Pack : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          OpaqueFrame Rjb) m1 := by
        unfold OpaqueFrame; dsimp only [Rjb, hdrW] at *; exact sep_cast hm1 (by fperm)
      exact wp_wr_err1_ret0 hm1Pack fun m2 hm2 => by
        refine hErr prob' m2 hp' ?_
        dsimp only [Rjb, Rother] at hm2; exact sep_cast hm2 (by fperm [OpaqueFrame]))
    (fun _ hJbad => ?_)
  refine head_wp_call (vs := (probPtr, plen, probPtrW, ())) rfl
    (hParse (probPtr, plen, probPtrW, ()) m0 _ X
      ⟨pBs, bwenProbStruct_ofWords probW, OpaqueFrame Rslab,
        by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords probW hpL]; exact hmSlab,
        hpLen.symm, hp60, fun okP2 ps2 m2 hm2 _ hokP2 => ?_⟩)
  cases okP2
  · c0_hsplit_nobound
    · exact absurd hc Bool.false_ne_true
    · exact head_wp_jump rfl rfl (hJbad () m2 ⟨ps2.toWords, rfl, hm2⟩)
  obtain ⟨_, pws2, pb2, _, hPws2, hLay2, _, _⟩ := hokP2 rfl
  have hpwsEq : pws2 = pws1 := bytes64_inj (hPws2.trans hPws1.symm)
  have hn2Eq : ps2.n.toNat = n := by rw [hLay2.2.2.2.2.1, hpwsEq, hnEq1]
  have hp2Eq : ps2.p.toNat = p := by rw [hLay2.2.2.2.2.2.1, hpwsEq, hpEq1]
  obtain ⟨Rtail, hCarve0, hUnCarve0⟩ := bwn1_probBuf_split (R := emp) hLay2
  have hCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
      (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m →
      (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m := by
    intro Rf m hm; rw [← hPws2] at hm
    have hm' : ((bytes probPtr (bytes64 pws2) ⋆ BwenProbMem probPtrW ps2 ⋆ emp) ⋆ Rf) m := by
      rw [sep_emp]; exact sep_cast hm (by fperm)
    exact sep_cast (sep_mono hCarve0 hm') (by fperm)
  have hUnCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
      (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
      (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m := by
    intro Rf m hm
    have hm' : ((ProbMem probPtrW ps2 pb2 ⋆ Rtail) ⋆ Rf) m := sep_cast hm (by fperm)
    have hm'' := sep_mono hUnCarve0 hm'; rw [sep_emp, hPws2] at hm''
    exact sep_cast hm'' (by fperm)
  have hm2Carved := hCarveAny hm2
  have hps2Lens : ps2.n.toNat ≤ bwenMaxDim → ps2.p.toNat ≤ bwenMaxDim →
      pb2.xWs.length = ps2.n.toNat * ps2.p.toNat ∧ pb2.yWs.length = ps2.n.toNat ∧
      pb2.lpWs.length = ps2.p.toNat ∧ pb2.lnWs.length = ps2.p.toNat ∧
      pb2.rhoWs.length = ps2.p.toNat ∧ pb2.loWs.length = ps2.p.toNat ∧
      pb2.hiWs.length = ps2.p.toNat ∧ lam0Ws.length = ps2.p.toNat ∧
      (ps2.nGroups.toNat > 0 → ps2.nGroups.toNat ≤ ps2.p.toNat →
        pb2.gPtrWs.length = ps2.nGroups.toNat + 1 ∧
        pb2.gKindWs.length = ps2.nGroups.toNat ∧ pb2.gWws.length = ps2.nGroups.toNat) := by
    intro _ _
    have hL := parsedProbLayout_lens hLay2
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
      hL.2.2.2.2.2.2.1, by rw [hp2Eq]; exact hlam0L, hL.2.2.2.2.2.2.2⟩
  let RvalRest : Mem 64 → Prop := Rtail ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rother
  c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
  refine head_wp_call (vs := (probPtrW, lam0Ptr, ())) rfl
    (hVal (probPtrW, lam0Ptr, ()) m2 _ X
      ⟨ps2, pb2, lam0Ws, OpaqueFrame RvalRest,
        by unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, RvalRest] at hm2Carved ⊢
           exact sep_cast hm2Carved (by fperm),
        hps2Lens, fun okV hokV => ?_⟩)
  cases okV
  · c0_hsplit_nobound
    · exact absurd hc Bool.false_ne_true
    · exact head_wp_jump rfl rfl (hJbad () m2 ⟨ps2.toWords, rfl, hUnCarveAny hm2Carved⟩)
  obtain ⟨P, lam0, hValP, hL0P, hlamVal⟩ := hokV rfl
  have hPnEq : P.n = n := by rw [← hValP.1, hn2Eq]
  have hPpEq : P.p = p := by rw [← hValP.2.1, hp2Eq]
  c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
  obtain ⟨sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13, sw14, sw15,
    sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23, rfl⟩ := list_len24_elim stW hstL
  let Rst : Mem 64 → Prop :=
    ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆
      Rtail ⋆ OpaqueFrame Rbufs
  let st0 : BwenL0CardStateStruct :=
    { cert := { D_lo := sw0, P_hi := sw1, gap_hi := sw2, rad_hi := sw3, tmp_lo := sw4,
                tmp_hi := sw5, certified := sw6, screenedCount := sw7, errCode := sw8 }
      pPoolPHi := sw9, pPoolBeta := sw10, pBetaCand := sw11, pThetaCand := sw12,
      pRCand := sw13, pWork2n := sw14, pCjBuf := sw15, pGBuf := sw16, pCurAssign := sw17,
      pStackBuf := sw18, cardK := sw19, poolM := sw20, poolLen := sw21, minDLo := sw22,
      nodesExplored := sw23 }
  let c1 : BwenCertOutStruct := { st0.cert with D_lo := ivNInfBits }
  let c2 : BwenCertOutStruct := { c1 with P_hi := ivPInfBits }
  let c3 : BwenCertOutStruct := { c2 with gap_hi := ivPInfBits }
  let c4 : BwenCertOutStruct := { c3 with rad_hi := ivPInfBits }
  let c5 : BwenCertOutStruct := { c4 with certified := 0#64 }
  let c6 : BwenCertOutStruct := { c5 with screenedCount := 0#64 }
  let c7 : BwenCertOutStruct := { c6 with errCode := 0#64 }
  let st7 : BwenL0CardStateStruct := { st0 with cert := c7 }
  let st8 : BwenL0CardStateStruct := { st7 with pPoolPHi := poolPHiPtr }
  let st9 : BwenL0CardStateStruct := { st8 with pPoolBeta := poolBetaPtr }
  let st10 : BwenL0CardStateStruct := { st9 with pBetaCand := bCandPtr }
  let st11 : BwenL0CardStateStruct := { st10 with pThetaCand := tCandPtr }
  let st12 : BwenL0CardStateStruct := { st11 with pRCand := rCandPtr }
  let st13 : BwenL0CardStateStruct := { st12 with pWork2n := w2nPtr }
  let st14 : BwenL0CardStateStruct := { st13 with pCjBuf := cjPtr }
  let st15 : BwenL0CardStateStruct := { st14 with pGBuf := gPtr }
  let st16 : BwenL0CardStateStruct := { st15 with pCurAssign := curAssignPtr }
  let st17 : BwenL0CardStateStruct := { st16 with pStackBuf := stackBufPtr }
  let st18 : BwenL0CardStateStruct := { st17 with cardK := kBV }
  let st19 : BwenL0CardStateStruct := { st18 with poolM := poolMBV }
  let st20 : BwenL0CardStateStruct := { st19 with poolLen := 0#64 }
  let st21 : BwenL0CardStateStruct := { st20 with minDLo := ivPInfBits }
  let st22 : BwenL0CardStateStruct := { st21 with nodesExplored := 0#64 }
  have h0 : (BwenL0CardStateMem stPtr st0 ⋆ OpaqueFrame Rst) m2 := by
    unfold BwenL0CardStateMem; dsimp only [Rslab, Rother, Rst] at hm2Carved ⊢
    exact sep_cast hm2Carved (by fperm [OpaqueFrame])
  fsteps_straight
  refine head_wp_store (val := ivNInfBits) (addr := stPtr) rfl rfl
    (cardSt_st_f64_0 h0) fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_f64 { st0 with cert := c2 } 1 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_f64 { st0 with cert := c3 } 2 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_f64 { st0 with cert := c4 } 3 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 { st0 with cert := c5 } 6 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 { st0 with cert := c6 } 7 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st7 8 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st8 9 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st9 10 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st10 11 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st11 12 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st12 13 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st13 14 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st14 15 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st15 16 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st16 17 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st17 18 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st18 19 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st19 20 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st20 21 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_f64 st21 22 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st22 23 (by decide) rfl rfl h rfl fun mInit hmInit => ?_
  refine hk ps2 pb2 pws2 P lam0 Rtail st22 mInit hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal
    hUnCarveAny rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [Rst, hdrW] at hmInit; exact sep_cast hmInit (by fperm [OpaqueFrame])

private theorem solve_work_slab_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr clen workPtr wlen nBV pBV poolMBV : BitVec 64}
    {hasWarm : Bool} {pBs cBs wBs : List UInt8} {cws tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hcLen : cBs.length = clen.toNat) (hwLen : wBs.length = wlen.toNat)
    (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hcwsB : bytes64 cws = cBs) (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
      array64 (workPtr + 64#64) tmpP ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : ∀ (warmCntBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64)
      (pHiW pBetaW probW stW w2nW bcW tcW rcW cjW gW : List (BitVec 64))
      (curB stkB : List (BitVec 8)) (tailB : List UInt8),
      let n := nBV.toNat; let p := pBV.toNat; let M := poolMBV.toNat
      let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
      let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
      let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
      let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
      let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
      let oG := oCj + p * 8; let oCur := oG + p * 8
      let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
      let lam0Ws := (cws.drop 4).take p; let warmBetaWs := cws.drop (5 + p)
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64]
           else emp) ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
      (if hasWarm then
        cws.getD (4 + p) 0#64 = warmCntBV ∧ warmCntBV.toNat ≤ M ∧
        cws.length = 5 + p + warmCntBV.toNat * p
      else cws.length = 4 + p) →
      lam0Ws.length = p →
      (hasWarm = true → warmCntBV.toNat ≤ M ∧ warmBetaWs.length = warmCntBV.toNat * p) →
      pHiW.length = M → pBetaW.length = M * p → probW.length = 13 → stW.length = 24 →
      w2nW.length = 2 * n → bcW.length = p → tcW.length = n → rcW.length = n →
      cjW.length = p → gW.length = p → curB.length = stride → stkB.length = (p + 2) * stride →
      bytes cfgPtr cBs =
        (array64 (cfgPtr + 32#64) lam0Ws ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          (array64 cfgPtr (cws.take 4) ⋆
            (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64]
             else emp))) →
      (∀ (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
        (cur' stk' : List (BitVec 8)),
        hdr'.length = 8 → pHi'.length = M → pBeta'.length = M * p → prob'.length = 13 →
        st'.length = 24 → w2n'.length = 2 * n → bc'.length = p → tc'.length = n →
        rc'.length = n → cj'.length = p → g'.length = p → cur'.length = stride →
        stk'.length = (p + 2) * stride →
        ∃ wBs' : List UInt8, wBs'.length = wBs.length ∧
          wBs'.take bwenOutHdrBytes = bytes64 hdr' ∧
          (wBs'.drop bwenOutHdrBytes).take (8 * M) = bytes64 pHi' ∧
          (wBs'.drop (bwenOutHdrBytes + 8 * M)).take (8 * (M * p)) = bytes64 pBeta' ∧
          bytes workPtr wBs' =
            (array64 workPtr hdr' ⋆ array64 (workPtr + BitVec.ofNat 64 oPHi) pHi' ⋆
              array64 (workPtr + BitVec.ofNat 64 oPBeta) pBeta' ⋆
              array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
              array64 (workPtr + BitVec.ofNat 64 oSt) st' ⋆
              array64 (workPtr + BitVec.ofNat 64 oW2n) w2n' ⋆
              array64 (workPtr + BitVec.ofNat 64 oBCand) bc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oTCand) tc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oRCand) rc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oCj) cj' ⋆
              array64 (workPtr + BitVec.ofNat 64 oG) g' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oCur) cur' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stk' ⋆
              bytes (workPtr + BitVec.ofNat 64 oEnd) tailB)) →
      (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        array64 (workPtr + BitVec.ofNat 64 oSt) stW ⋆
        OpaqueFrame (array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) cjW ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) gW ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          OpaqueFrame RcfgTail)) m1 →
      wp Γ Q X (k warmCntBV (cfgPtr + 32#64) (workPtr + BitVec.ofNat 64 oPHi)
        (workPtr + BitVec.ofNat 64 oPBeta) (workPtr + BitVec.ofNat 64 oProb)
        (workPtr + BitVec.ofNat 64 oSt) (workPtr + BitVec.ofNat 64 oW2n)
        (workPtr + BitVec.ofNat 64 oBCand) (workPtr + BitVec.ofNat 64 oTCand)
        (workPtr + BitVec.ofNat 64 oRCand) (workPtr + BitVec.ofNat 64 oCj)
        (workPtr + BitVec.ofNat 64 oG) (workPtr + BitVec.ofNat 64 oCur)
        (workPtr + BitVec.ofNat 64 oStk)) m1) :
    wp Γ Q X (sWorkSlab cfgPtr clen workPtr wlen 104#64 192#64 nBV pBV poolMBV hasWarm k) m1 := by
  let hdrCur : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hRet0 : Q (0#64, ()) m1 := by
    obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      (hdr := hdrCur) rfl htmpL hwGe168 hw60
    refine hQ 0#64 _ m1 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; dsimp only [hdrCur]; exact sep_cast hm1 (by fperm)
  unfold sWorkSlab
  refine head_wp_call (vs := (nBV, pBV, poolMBV, 0#64, ())) rfl
    (hWork (nBV, pBV, poolMBV, 0#64, ()) m1 _ X ?_)
  dsimp only [bwenL0CardWorkBytesSpec]
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0
  have hNeedNe0 : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≠ 0 := by
    intro h0; rw [h0] at hc; exact hc rfl
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0
  have hn1 : 1 ≤ nBV.toNat := Nat.pos_of_ne_zero fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inl h))
  have hp1 : 1 ≤ pBV.toNat := Nat.pos_of_ne_zero fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h)))
  have hnM : nBV.toNat ≤ bwenMaxDim := Nat.le_of_not_lt fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpM : pBV.toNat ≤ l0CardMaxP := Nat.le_of_not_lt fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hNeedLt64 : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 < 2 ^ 64 :=
    Nat.lt_trans (bwenL0CardWorkBytes_lt hnM hpM (Nat.le_trans hMM (by decide))) (by decide)
  have hwLeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBs.length := by
    have h1 := Nat.not_lt.mp hc
    rw [show (0 : Nat) % 2 ^ 64 = 0 from rfl, Nat.mod_eq_of_lt hNeedLt64, ← hwLen] at h1
    exact h1
  let Rerr : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
  have hm0Err : (array64 workPtr hdrCur ⋆ OpaqueFrame Rerr) m1 := by
    unfold OpaqueFrame; dsimp only [Rerr, hdrCur]; exact sep_cast hm1 (by fperm)
  have hRetErr : ∀ m2, (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64,
      0#64, 0#64, 0#64] ⋆ OpaqueFrame Rerr) m2 → Q (0#64, ()) m2 := fun m2 hm2 => by
    unfold OpaqueFrame at hm2; dsimp only [Rerr] at hm2
    obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      (hdr := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64])
      (tmpP := tmpP) rfl htmpL hwGe168 hw60
    refine hQ 0#64 _ m2 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; exact sep_cast hm2 (by fperm)
  have hcwsLen8 : 8 * cws.length = clen.toNat := by
    have h1 := congrArg List.length hcwsB; rw [bytes64_length_eq, hcLen] at h1; exact h1
  have hp16k : pBV.toNat ≤ 16384 := hpM; have hM64 : poolMBV.toNat ≤ 64 := hMM
  have hp8Lt : pBV.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
  have h32p8Lt : 32 + pBV.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) (by decide)
  have h8_4p : 8 * (4 + pBV.toNat) = 32 + pBV.toNat * 8 := by
    rw [Nat.mul_add 8 4 pBV.toNat, Nat.mul_comm 8 pBV.toNat]
  refine wp_join_same (ts := [i64])
    (fun wc =>
      if hasWarm then
        cws.getD (4 + pBV.toNat) 0#64 = wc.1 ∧ wc.1.toNat ≤ poolMBV.toNat ∧
        cws.length = 5 + pBV.toNat + wc.1.toNat * pBV.toNat
      else cws.length = 4 + pBV.toNat)
    (fun _ wc hcwsShape => ?_) (fun J hJ => ?_)
  · rcases wc with ⟨warmCntBV, ⟨⟩⟩; dsimp only at hcwsShape
    obtain ⟨hwCurL, _, hEqW⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      (hdr := hdrCur) (tmpP := tmpP) rfl htmpL hwGe168 hw60
    let wBsCur := bytes64 hdrCur ++ bytes64 tmpP ++ wBs.drop 168
    have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m1 := by
      rw [hEqW]; dsimp only [hdrCur]; exact sep_cast hm1 (by fperm)
    let n := nBV.toNat; let p := pBV.toNat; let M := poolMBV.toNat
    have hcwsGe4p : 4 + p ≤ cws.length := by
      cases hasWarm
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape; exact Nat.le_of_eq hcwsShape.symm
      · simp only [↓reduceIte] at hcwsShape
        exact hcwsShape.2.2 ▸ Nat.le_trans (Nat.add_le_add_right (by decide : 4 ≤ 5) p)
          (Nat.le_add_right _ _)
    have hcwsGe4 : 4 ≤ cws.length := Nat.le_trans (Nat.le_add_right 4 p) hcwsGe4p
    have hcwsLt64 : 8 * cws.length ≤ 2 ^ 64 := by
      cases hasWarm
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape; rw [hcwsShape]
        exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp16k 4)) (by decide)
      · simp only [↓reduceIte] at hcwsShape; rw [hcwsShape.2.2]
        have hmul : warmCntBV.toNat * p ≤ 64 * 16384 :=
          Nat.mul_le_mul (Nat.le_trans hcwsShape.2.1 hM64) hp16k
        exact Nat.le_trans (Nat.mul_le_mul_left 8
          (Nat.add_le_add (Nat.add_le_add_left hp16k 5) hmul)) (by decide)
    let lam0Ws := (cws.drop 4).take p; let warmBetaWs := cws.drop (5 + p)
    have hpD4 : p ≤ (cws.drop 4).length := by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' hcwsGe4p
    have hlam0L : lam0Ws.length = p := List.length_take_of_le hpD4
    have hWarmCfg : hasWarm = true →
        warmCntBV.toNat ≤ M ∧ warmBetaWs.length = warmCntBV.toNat * p := by
      intro hw; simp only [hw, ↓reduceIte] at hcwsShape
      refine ⟨hcwsShape.2.1, ?_⟩
      dsimp only [warmBetaWs, p]; rw [List.length_drop, hcwsShape.2.2, Nat.add_sub_cancel_left]
    have hCfgSplit : bytes cfgPtr cBs =
        (array64 (cfgPtr + 32#64) lam0Ws ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          (array64 cfgPtr (cws.take 4) ⋆
            (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64]
             else emp))) := by
      rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcwsLt64,
        array64_split_at cfgPtr cws 4 hcwsGe4]
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
        array64_split_at (cfgPtr + 32#64) (cws.drop 4) p hpD4, List.drop_drop]
      have hp8Addr : cfgPtr + 32#64 + BitVec.ofNat 64 (8 * p) = cfgPtr + 32#64 + pBV * 8#64 := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mul_comm 8 p, Nat.mod_eq_of_lt hp8Lt]
      rw [hp8Addr]
      cases hasWarm
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape ⊢
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq hcwsShape), array64_nil, sep_emp, sep_emp]; fperm
      · simp only [↓reduceIte] at hcwsShape ⊢
        have h4pLt : 4 + p < cws.length := by
          rw [hcwsShape.2.2]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 4 < 5) p)
            (Nat.le_add_right _ _)
        have h1D : 1 ≤ (cws.drop (4 + p)).length := by
          rw [List.length_drop]; exact Nat.sub_pos_of_lt h4pLt
        rw [array64_split_at (cfgPtr + 32#64 + pBV * 8#64) (cws.drop (4 + p)) 1 h1D, List.drop_drop]
        rw [list_take1_drop_eq cws 0#64 h4pLt, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
          show 4 + p + 1 = 5 + p from by rw [Nat.add_right_comm]]
        dsimp only [lam0Ws, warmBetaWs]; fperm
    obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
      hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, _,
      hSlabSplit, hSlabRejoin⟩ :=
      l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 0)
        hn1 hnM hp1 hpM hM1 (Or.inl ⟨rfl, hMM⟩) (hwCurL.symm ▸ hwLeNeed)
        (hwCurL.symm ▸ hw60) (hwCurL.symm ▸ hwMod8)
    obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, rfl⟩ := list_len8_elim hdrW hhL
    fsteps_straight
    have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (slotsBV := poolMBV) hnM hpM
      (Nat.le_trans hMM (by decide))
    let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
    let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
    let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
    let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
    let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
    let oG := oCj + p * 8; let oCur := oG + p * 8
    let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
    let RcfgTail : Mem 64 → Prop :=
      array64 cfgPtr (cws.take 4) ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64] else emp) ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
    have hm0Pack : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        array64 (workPtr + BitVec.ofNat 64 oSt) stW ⋆
        OpaqueFrame (array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) cjW ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) gW ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          OpaqueFrame RcfgTail)) m1 := by
      dsimp only [RcfgTail]; rw [hSlabSplit, hCfgSplit] at hmCur
      exact slab_split_to_parse2 hmCur
    refine wp_p12_congr (f := k warmCntBV (cfgPtr + 32#64)) hOffEqs ?_
    exact hk warmCntBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      pHiW pBetaW probW stW w2nW bcW tcW rcW cjW gW curB stkB tailB
      hcwsShape hlam0L hWarmCfg hpHiL hpBetaL hpL hstL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
      hCfgSplit
      (fun hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
        obtain ⟨wBs', hL', hA, hB, hC, hD⟩ :=
          hSlabRejoin hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        exact ⟨wBs', hL'.trans hwCurL, hA, hB, hC, hD⟩)
      hm0Pack
  · cases hasWarm
    · c0_hsplit_nobound
      · exact absurd hc Bool.false_ne_true
      c0_hsplit_nobound
      · exact wp_wr_err1_ret0 hm0Err hRetErr
      refine hJ (0#64, ()) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_mul,
        show (32 : BitVec 64).toNat = 32 from rfl,
        show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, ← hcwsLen8, ← h8_4p] at h2
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h2
    · c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
      c0_hsplit_nobound; · exact wp_wr_err1_ret0 hm0Err hRetErr
      have h40p8Lt : 32 + pBV.toNat * 8 + 8 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) 8) (by decide)
      have h8_5p : 8 * (5 + pBV.toNat) = 32 + pBV.toNat * 8 + 8 := by
        rw [Nat.mul_add 8 5 pBV.toNat, Nat.mul_comm 8 pBV.toNat, Nat.add_right_comm]
      have hGe : 8 * (5 + pBV.toNat) ≤ 8 * cws.length := by
        have h1 : (32 + pBV.toNat * 8 + 8) % 2 ^ 64 ≤ clen.toNat := by
          simpa [Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt] using Nat.not_lt.mp hc
        rw [Nat.mod_eq_of_lt h40p8Lt, ← h8_5p, ← hcwsLen8] at h1; exact h1
      have hcwsGe5p : 5 + pBV.toNat ≤ cws.length :=
        Nat.le_of_mul_le_mul_left hGe (by decide : 0 < 8)
      have h4pLt : 4 + pBV.toNat < cws.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 4 < 5) pBV.toNat) hcwsGe5p
      have h1D : 1 ≤ (cws.drop (4 + pBV.toNat)).length := by
        rw [List.length_drop]; exact Nat.sub_pos_of_lt h4pLt
      have hcws8Le : 8 * cws.length ≤ 2 ^ 64 := by
        rw [hcwsLen8, ← hcLen]; exact nat_le_pow64_of_pow60 hc60
      have hCfgCell : bytes cfgPtr cBs =
          (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + pBV.toNat) 0#64) ⋆
            (array64 cfgPtr (cws.take (4 + pBV.toNat)) ⋆
             array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)))
               (cws.drop (5 + pBV.toNat)))) := by
        rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcws8Le,
          array64_split_at cfgPtr cws (4 + pBV.toNat) (Nat.le_of_lt h4pLt),
          array64_split_at (cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)))
            (cws.drop (4 + pBV.toNat)) 1 h1D, List.drop_drop]
        have hA1 : cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)) =
            cfgPtr + (32#64 + pBV * 8#64) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (32#64 : BitVec 64).toNat = 32 from rfl,
            show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt hp8Lt, h8_4p, Nat.mod_eq_of_lt h32p8Lt]
        have hA2 : cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)) +
            BitVec.ofNat 64 (8 * 1) = cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            h8_4p, h8_5p, Nat.mod_eq_of_lt h32p8Lt,
            Nat.mod_eq_of_lt (by decide : 8 * 1 < 2 ^ 64), Nat.mod_eq_of_lt h40p8Lt]
        rw [list_take1_drop_eq cws 0#64 h4pLt, hA2, hA1,
          show 4 + pBV.toNat + 1 = 5 + pBV.toNat from by rw [Nat.add_right_comm],
          array64_cons, array64_nil, sep_emp]; fperm
      let Rcell : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ array64 cfgPtr (cws.take (4 + pBV.toNat)) ⋆
          array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat))) (cws.drop (5 + pBV.toNat)) ⋆
          array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
      have hmCell : (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + pBV.toNat) 0#64) ⋆
          OpaqueFrame Rcell) m1 := by
        unfold OpaqueFrame; dsimp only [Rcell, hdrCur]; rw [hCfgCell] at hm1
        exact sep_cast hm1 (by fperm)
      fsteps_straight
      refine head_wp_load (addr := cfgPtr + (32#64 + pBV * 8#64) + 0#64 * 8#64) rfl
        (loadVal_rd_u64_cell hmCell) ?_
      refine wp_join_group (fun _ m2 => m2 = m1)
        (fun _ _ _ hEq => hEq ▸ wp_wr_err1_ret0 hm0Err hRetErr)
        (fun _ hJbadW => ?_)
      c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadW () m1 rfl)
      have hwLeM : (cws.getD (4 + pBV.toNat) 0#64).toNat ≤ poolMBV.toNat := Nat.not_lt.mp hc
      c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadW () m1 rfl)
      refine head_wp_jump rfl rfl (hJ (cws.getD (4 + pBV.toNat) 0#64, ()) ?_)
      let wc := cws.getD (4 + pBV.toNat) 0#64
      have h2 := congrArg BitVec.toNat hc
      have hmul : wc.toNat * pBV.toNat ≤ 64 * 16384 :=
        Nat.mul_le_mul (Nat.le_trans hwLeM hM64) hp16k
      have hmulLt : wc.toNat * pBV.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul (by decide)
      have hmul8Lt : wc.toNat * pBV.toNat * 8 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hmul) (by decide)
      have hTotLt : 32 + pBV.toNat * 8 + 8 + wc.toNat * pBV.toNat * 8 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) 8)
          (Nat.mul_le_mul_right 8 hmul)) (by decide)
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_mul, BitVec.toNat_mul,
        show (32 : BitVec 64).toNat = 32 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, Nat.mod_eq_of_lt h40p8Lt,
        Nat.mod_eq_of_lt hmulLt, Nat.mod_eq_of_lt hmul8Lt, Nat.mod_eq_of_lt hTotLt] at h2
      have h8eq : 8 * cws.length = 8 * (5 + pBV.toNat + wc.toNat * pBV.toNat) := by
        rw [hcwsLen8, h2, Nat.mul_add, h8_5p, Nat.mul_comm 8 (wc.toNat * pBV.toNat)]
      simp only [↓reduceIte]
      exact ⟨trivial, hwLeM, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h8eq⟩

private theorem solve_prefix_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val f64 → Val i64 → Val i64 → Val i64 →
      Val Ty.bool → Val Ty.bool → Val i64 → Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : ∀ (ps1 : BwenProbStruct) (pws1 cws : List (BitVec 64)) (maxNodes : BitVec 64)
      (m1 : Mem 64),
      let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let kBV := cws.getD 3 0#64
      let poolMBV := (flags >>> 8) &&& 255#64
      wBs.length % 8 = 0 → 168 ≤ wBs.length →
      bytes64 pws1 = pBs → ps1.n = pws1.getD 2 0#64 → ps1.p = pws1.getD 3 0#64 →
      (flags &&& 8#64) = 0#64 → 1 ≤ poolMBV.toNat → poolMBV.toNat ≤ l0CardMaxM →
      kBV.toNat ≤ ps1.p.toNat → bytes64 cws = cBs →
      f64IsFinite tol = true → 0 ≤ f64ValRat tol →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
          0#64, 0#64, 0#64] ⋆
        array64 (workPtr + 64#64) ps1.toWords ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 →
      wp Γ Q X (k 104#64 192#64 ps1.n ps1.p tol flags kBV poolMBV
        ((flags &&& 4#64) != 0#64) ((flags &&& 1#64) != 0#64) maxNodes) m1) :
    wp Γ Q X (sPrefix probPtr plen cfgPtr clen workPtr wlen k) mem := by
  have hRet0Same : Q (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  unfold sPrefix
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  have hwGe64 : 64 ≤ wBs.length := hwLen ▸ Nat.not_lt.mp hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  have hwMod8 : wBs.length % 8 = 0 := hwLen ▸ toNat_mod8_of_and7 wlen hc
  obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by fperm)
  refine wp_hdr8_init_k hmH0 fun m0 hm0 => ?_
  have hRet0 : Q (0#64, ()) m0 := by
    obtain ⟨hL, hEq⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
      (hdr := initHdr) rfl hwGe64 hw60
    refine hQ 0#64 _ m0 hL (Or.inl rfl) ?_ (fun h => by cases h)
    unfold OpaqueFrame at hm0; dsimp only [Rh0, initHdr] at hm0 ⊢
    rw [hEq]; exact sep_cast hm0 (by fperm)
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0
  have hcGe32 : 32 ≤ cBs.length := hcLen ▸ Nat.not_lt.mp hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0
  have hcMod8 : cBs.length % 8 = 0 := hcLen ▸ toNat_mod8_of_and7 clen hc
  c0_hfast_nobound; · exact hRet0
  have hwGe168 : 168 ≤ wBs.length := hwLen ▸ Nat.not_lt.mp hc
  obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ := split_work_tmp_prob (workPtr := workPtr) hwGe168 hw60
  obtain ⟨cws, _, _, hcwsB, hCfgHdr⟩ := split_cfg_hdr4 (cfgPtr := cfgPtr) hcGe32 hcMod8 hc60
  have hmParse1 :
      (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
        (array64 workPtr initHdr ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
    unfold OpaqueFrame at hm0; dsimp only [Rh0, initHdr] at hm0 ⊢
    rw [hTmpSplit] at hm0; exact sep_cast hm0 (by fperm)
  fsteps_straight
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
      ⟨pBs, bwenProbStruct_ofWords tmpProb0, _,
        by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords tmpProb0 htmpL]; exact hmParse1,
        hpLen, hp60, fun okP1 ps1 m1 hm1 _ hokP1 => ?_⟩)
  unfold BwenProbMem at hm1
  let Rtp : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
  let Rtp1 : Mem 64 → Prop := array64 (workPtr + 64#64) ps1.toWords ⋆ OpaqueFrame Rtp
  have hm1W : (array64 workPtr initHdr ⋆ OpaqueFrame Rtp1) m1 := by
    dsimp only [Rtp1, Rtp, initHdr] at *; unfold OpaqueFrame at *; exact sep_cast hm1 (by fperm)
  have hErr1 : ∀ m2, (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64,
      0#64, 0#64, 0#64] ⋆ OpaqueFrame Rtp1) m2 → Q (0#64, ()) m2 := fun m2 hm2 => by
    obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      (hdr := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64])
      (tmpP := ps1.toWords) rfl rfl hwGe168 hw60
    refine hQ 0#64 _ m2 hL (Or.inl rfl) ?_ (fun h => by cases h)
    dsimp only [Rtp1, Rtp] at hm2; unfold OpaqueFrame at hm2
    rw [hEq]; exact sep_cast hm2 (by fperm)
  cases okP1
  · c0_hsplit_nobound
    · exact absurd hc Bool.false_ne_true
    · exact wp_wr_err1_ret0 hm1W hErr1
  obtain ⟨_, pws1, _, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
  c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
  have hm1Prob : (array64 (workPtr + 64#64) ps1.toWords ⋆
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ array64 workPtr initHdr ⋆
       bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m1 := sep_cast hm1 (by fperm)
  have hm1Cfg : (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64,
      cws.getD 3 0#64] ⋆
      (bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
       array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
       bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m1 := by
    rw [hCfgHdr] at hm1; exact sep_cast hm1 (by fperm)
  fsteps_straight
  refine head_wp_load rfl (loadVal_array64_0 hm1Prob (show 0 < 13 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_u64_arr 1 hm1Prob (show 1 < 13 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 0 hm1Cfg (show 0 < 4 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 1 hm1Cfg (show 1 < 4 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 2 hm1Cfg (show 2 < 4 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 3 hm1Cfg (show 3 < 4 from by decide)) ?_
  fsteps_straight
  refine wp_join_group (fun _ m2 => m2 = m1)
    (fun _ _ _ hEq => hEq ▸ wp_wr_err1_ret0 hm1W hErr1)
    (fun _ hJbadCfg => ?_)
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJbadCfg () m1 rfl)
  have htolF : f64IsFinite (cws.getD 0 0#64) = true := (f64IsFinite_iff_expMask _).mpr hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJbadCfg () m1 rfl)
  have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) := (fcmpLeaf_ge_zero_iff htolF).mp hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () m1 rfl)
  have hFlagsPath0 : (cws.getD 2 0#64 &&& 8#64) = 0#64 := hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () m1 rfl)
  let poolMBV : BitVec 64 := (cws.getD 2 0#64 >>> 8) &&& 255#64
  have hM1 : 1 ≤ poolMBV.toNat := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () m1 rfl)
  have hMM : poolMBV.toNat ≤ l0CardMaxM := Nat.not_lt.mp hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () m1 rfl)
  have hKLe : (cws.getD 3 0#64).toNat ≤ ps1.p.toNat := Nat.not_lt.mp hc
  have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 := sep_cast hm1 (by fperm)
  refine wp_join_same (ts := [i64]) (fun _ => True)
    (fun _ mn _ =>
      hk ps1 pws1 cws mn.1 m1 hwMod8 hwGe168 hPws1 hLay1.2.2.2.2.1 hLay1.2.2.2.2.2.1
        hFlagsPath0 hM1 hMM hKLe hcwsB htolF htolNN hmAfter)
    (fun _ hJmax => by
      c0_hsplit_nobound
      · exact head_wp_jump rfl rfl (hJmax _ trivial)
      · exact head_wp_jump rfl rfl (hJmax _ trivial))

/-! ## 3. Public Entrypoint WP Proofs (`<= std3`) -/

/-- Arena `BWN1` parser WP proof for `bwen_l0_card_parse_prob_arena` (`<= std3`), reusing
`Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp` directly via definitional body equality! -/
public theorem bwen_l0_card_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0CardParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_card_parse_prob_arena_body xs m Q X :=
  Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp Γ hSz

public theorem bwen_l0_card_solve_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp
  rw [decomp_1]
  refine solve_prefix_wp hParse hpLen hcLen hwLen hp60 hc60 hw60 hm hQ
    fun ps1 pws1 cws maxNodes m1 hwMod8 hwGe168 hPws1 hnEq1 hpEq1 hFlagsPath0 hM1 hMM hKLe
      hcwsB htolF htolNN hm1 => ?_
  let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let kBV := cws.getD 3 0#64
  let poolMBV := (flags >>> 8) &&& 255#64
  let hasWarm := (flags &&& 4#64) != 0#64; let exactCard := (flags &&& 1#64) != 0#64
  rw [decomp_2]
  refine solve_work_slab_wp hWork hcLen.symm hwLen.symm hc60 hw60 hwMod8 hwGe168 hM1 hMM hcwsB rfl
    hm1 hQ fun warmCntBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      pHiW pBetaW probW stW w2nW bcW tcW rcW cjW gW curB stkB tailB
      hcwsShape hlam0L hWarmCfg hpHiL hpBetaL hpL hstL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
      hCfgSplit hSlabRejoin hm0Pack => ?_
  let n := ps1.n.toNat; let p := ps1.p.toNat; let M := poolMBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  let lam0Ws := (cws.drop 4).take p; let warmBetaWs := cws.drop (5 + p)
  let RcfgTail : Mem 64 → Prop :=
    array64 cfgPtr (cws.take 4) ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64) [cws.getD (4 + p) 0#64] else emp) ⋆
      bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
  let Rbufs : Mem 64 → Prop :=
    array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
      array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
      array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
      array64 (workPtr + BitVec.ofNat 64 oCj) cjW ⋆
      array64 (workPtr + BitVec.ofNat 64 oG) gW ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame RcfgTail
  have hErrP2 : ∀ (prob' : List (BitVec 64)) (mErr : Mem 64), prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆
        array64 (workPtr + BitVec.ofNat 64 oSt) stW ⋆ OpaqueFrame Rbufs) mErr →
      Q (0#64, ()) mErr := fun prob' mErr hp' hmErr => by
    obtain ⟨wBs', hL', _, _, _, hEq'⟩ :=
      hSlabRejoin [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] pHiW pBetaW prob' stW w2nW bcW
        tcW rcW cjW gW curB stkB rfl hpHiL hpBetaL hp' hstL hw2L hbcL htcL hrcL hcjL hgL
        hcurL hstkL
    refine hQ 0#64 wBs' mErr hL' (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq', hCfgSplit]; exact slab_parse2_to_out hmErr
  rw [decomp_3]
  refine solve_parse_init_wp hParse hVal hpLen.symm hp60 hPws1 (by rw [← hnEq1]) (by rw [← hpEq1])
    hlam0L hpL hstL hm0Pack hErrP2
    fun ps2 pb2 pws2 P lam0 Rtail stInit mInit hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal
      hUnCarveAny hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 hP9 hP10 hStK hStM hPlen0 hmInit => ?_
  let sbInit : L0CardBufs :=
    { poolPHiWs := pHiW, poolBetaWs := pBetaW, betaCandWs := bcW, thetaCandWs := tcW,
      rCandWs := rcW, w2nWs := w2nW, cjWs := cjW, gWs := gW,
      curAssignBs := curB, stackBs := stkB }
  let Rrest : Mem 64 → Prop := Rtail ⋆ OpaqueFrame RcfgTail
  have hmWarm0 : (ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆
      array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem (workPtr + BitVec.ofNat 64 oSt) stInit sbInit ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) mInit := by
    unfold L0CardStateMem; dsimp only [sbInit, Rrest, Rbufs] at hmInit ⊢
    rw [hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10]
    exact slab_init_to_warm hmInit
  rw [decomp_4]
  refine solve_warm_wp (flags := flags) hPrimal hPoolIns (by rw [hPpEq]) rfl hValP hL0P hM1 hMM
    hPlen0 ⟨hpHiL, by rw [hPpEq]; exact hpBetaL, by rw [hPpEq]; exact hbcL,
      by rw [hPnEq]; exact htcL, by rw [hPnEq]; exact hrcL, by rw [hPnEq]; exact hw2L,
      by rw [hPpEq]; exact hcjL, by rw [hPpEq]; exact hgL, by rw [hPpEq]; exact hcurL,
      by rw [hPpEq]; exact hstkL⟩
    (by rw [hPpEq]; exact hlam0L) hlamVal (fun hw => by rw [hPpEq]; exact hWarmCfg hw) hmWarm0
    fun st1 sb1 mW hWf1 hPt1 hPlen1 hFin1 hValid1 hmW => ?_
  have hSt1K : st1.cardK = kBV := hPt1.2.2.2.2.2.2.2.2.2.2.1.trans hStK
  have hSt1M : st1.poolM = poolMBV := hPt1.2.2.2.2.2.2.2.2.2.2.2.trans hStM
  refine solve_dfs_ep_wp hDfs hValP hL0P hM1 hMM hSt1M (by rw [hSt1K, hPpEq]; exact hKLe) hPlen1
    hWf1 (by rw [hPpEq]; exact hlam0L) hlamVal htolF htolNN hFin1 (by rw [hSt1K]; exact hValid1) hmW
    fun okD stF sbF bestP worstP m' hWfF hPtF hPlenF hFinF hBW hokD hm' => ?_
  have hPtAll := l0CardPtEq_trans hPtF hPt1
  let hdrOut : List (BitVec 64) :=
    [if okD then 1#64 else 0#64, stF.minDLo, bestP, worstP,
     stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
  obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
    hSlabRejoin hdrOut sbF.poolPHiWs sbF.poolBetaWs ps2.toWords stF.toWords
      sbF.w2nWs sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs
      sbF.curAssignBs sbF.stackBs rfl hWfF.1 (by rw [← hPpEq]; exact hWfF.2.1) rfl rfl
      (by rw [← hPnEq]; exact hWfF.2.2.2.2.2.1) (by rw [← hPpEq]; exact hWfF.2.2.1)
      (by rw [← hPnEq]; exact hWfF.2.2.2.1) (by rw [← hPnEq]; exact hWfF.2.2.2.2.1)
      (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.1) (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.1)
      (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.1)
      (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.2)
  have hmOut : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' := by
    unfold L0CardStateMem at hm'
    rw [hPtAll.1, hPtAll.2.1, hPtAll.2.2.1, hPtAll.2.2.2.1, hPtAll.2.2.2.2.1,
      hPtAll.2.2.2.2.2.1, hPtAll.2.2.2.2.2.2.1, hPtAll.2.2.2.2.2.2.2.1,
      hPtAll.2.2.2.2.2.2.2.2.1, hPtAll.2.2.2.2.2.2.2.2.2.1,
      hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10] at hm'
    have h2 := hUnCarveAny (slab_ep_to_uncarve hm')
    unfold BwenProbMem BwenL0CardStateMem at h2
    rw [hEq', hCfgSplit]; exact slab_uncarved_to_out h2
  cases okD
  · exact hQ 0#64 wBs' m' hL' (Or.inl rfl) hmOut (fun h => by cases h)
  · refine hQ 1#64 wBs' m' hL' (Or.inr rfl) hmOut fun _ => ?_
    have hDec : decodeProbWords pws2 = some P := by
      obtain ⟨P', hn', hp', hng', hdec, hX, hy, hc, hgp, hgk⟩ :=
        decodeProbWords_of_parsed_validated hLay2 hValP
      rw [unifiedProb_eq_of_fields hn' hp' hng' hX hy hc hgp hgk] at hdec; exact hdec
    obtain ⟨hLen1, hMinDF, hInv⟩ := hokD rfl
    rw [hSt1K] at hInv
    obtain ⟨hB, hW⟩ := hBW hLen1
    have hBestF : f64IsFinite bestP = true := hB ▸ (hFinF 0 hLen1).1
    have hWorstF : f64IsFinite worstP = true :=
      hW ▸ (hFinF (stF.poolLen.toNat - 1) (Nat.sub_lt hLen1 (by decide))).1
    have hHdr6 : hdrOut.getD 6 0#64 = BitVec.ofNat 64 stF.poolLen.toNat := by
      apply BitVec.eq_of_toNat_eq; dsimp only [hdrOut]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt stF.poolLen.isLt]; rfl
    have hHdr7 : hdrOut.getD 7 0#64 = BitVec.ofNat 64 M := by
      apply BitVec.eq_of_toNat_eq; dsimp only [hdrOut, M]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt poolMBV.isLt]; rfl
    refine ⟨pws2, cws, hdrOut, sbF.poolPHiWs, sbF.poolBetaWs, P, lam0, tol, cws.getD 1 0#64,
      flags, kBV, stF.poolLen.toNat, M, hPws2, hcwsB, hTakeH.symm, hTakePHi.symm,
      by rw [hPpEq]; exact hTakePBeta.symm, hDec, hL0P, rfl, rfl, rfl, rfl,
      htolF, htolNN, hFlagsPath0, rfl, hM1, hMM, hPpEq.symm ▸ hKLe, ?_, ?_, rfl, rfl,
      hMinDF, hBestF, hWorstF, hHdr6, hHdr7, hWfF.1, hWfF.2.1, hLen1, hPlenF, hFinF, hInv⟩
    · cases hw : (flags &&& 4#64) != 0#64
      · have hf0 : ((flags &&& 4#64) == 0#64) = true := by simpa [bne] using hw
        simp only [hf0, ↓reduceIte]
        have hsh := hcwsShape; rw [hw] at hsh; simp only [Bool.false_eq_true, ↓reduceIte] at hsh
        exact hPpEq.symm ▸ hsh
      · have hf1 : ((flags &&& 4#64) == 0#64) = false := by simpa [bne] using hw
        simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        have hsh := hcwsShape; rw [hw] at hsh; simp only [↓reduceIte] at hsh
        refine ⟨warmCntBV.toNat, ?_, hsh.2.1, by rw [hPpEq]; exact hsh.2.2⟩
        rw [hPpEq, hsh.1]; simp
    · intro j
      have hj : j.val < p := by dsimp only [p]; rw [← hPpEq]; exact j.isLt
      have hget : cws.getD (4 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
        simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_take,
          List.getElem?_drop, hj, ↓reduceIte]
      rw [hget]; exact hlamVal j

/-- Thin C/ABI wrapper `bwen_l0_card_solve_bytes` WP proof (`<= std3`), delegating to
`bwen_l0_card_solve_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_l0_card_solve_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp bwen_l0_card_solve_bytes_body
  have hRet0Same : Q (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  have hwGe64 : 64 ≤ wBs.length := hwLen ▸ Nat.not_lt.mp hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  refine wp_join_group (fun _ m' => m' = mem)
    (fun _ _ m' hEq => by
      subst m'
      obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
      let Rh0 : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
      have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
        unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by fperm)
      exact wp_hdr8_init_k hmH0 fun m1 hm1 => head_wp_ret rfl (by
        obtain ⟨hL, hEq'⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
          (hdr := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64])
          rfl hwGe64 hw60
        refine hQ 0#64 _ m1 hL (Or.inl rfl) ?_ (fun h => by cases h)
        unfold OpaqueFrame at hm1; dsimp only [Rh0] at hm1
        rw [hEq']; exact sep_cast hm1 (by fperm)))
    (fun _ hJbad => ?_)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbad () mem rfl)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbad () mem rfl)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbad () mem rfl)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbad () mem rfl)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbad () mem rfl)
  exact head_wp_call_ret (vs := (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())) rfl rfl
    (hArena (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) mem _ X
      ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩)

#assert_std3 bwen_l0_card_parse_prob_arena_wp
#assert_std3 bwen_l0_card_solve_arena_wp
#assert_std3 bwen_l0_card_solve_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
