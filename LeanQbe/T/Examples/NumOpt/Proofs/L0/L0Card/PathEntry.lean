/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveBytes
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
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
# `NumOpt.Proofs.L0Card.PathEntry`: Byte-Level Entrypoint WP Proofs (`<= std3`)

Verifies BOTH canonical 6-arg `buf2Out` byte entrypoints of `bwen_l0_card_solver.h`:
1. `bwen_l0_card_solve_bytes_wp` (proved in `Proofs/L0Card/SolveBytes.lean`, re-exported here).
2. `bwen_l0_card_path_bytes_wp` against `bwenL0CardPathBytesSpec` (Extension 2 exact
   cardinality path `q = 1..Q` with warm-start continuation and `tol`-monotonicity).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry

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
  list_len8_elim nat_le_pow64_of_pow60)

/-! ## 1. `bwen_l0_card_parse_prob_arena_wp` & `solve_*_wp` (Re-exported from `SolveBytes`) -/

public theorem bwen_l0_card_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0CardParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_card_parse_prob_arena_body xs m Q X :=
  SolveBytes.bwen_l0_card_parse_prob_arena_wp Γ hSz

public theorem bwen_l0_card_solve_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X :=
  SolveBytes.bwen_l0_card_solve_arena_wp Γ hParse hWork hVal hPrimal hPoolIns hDfs

public theorem bwen_l0_card_solve_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_bytes_body xs m Q X :=
  SolveBytes.bwen_l0_card_solve_bytes_wp Γ hArena

/-! ## 2. 4-Stage Chained Opaque-`k` Slices & `O(1)` Memory / State Combinators -/

private theorem bv64_sub1_toNat {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (show (1 : BitVec 64).toNat ≤ x.toNat from hx)]; rfl

private theorem bv64_mul8_ofNat (i : BitVec 64) :
    BitVec.ofNat 64 (8 * i.toNat) = i * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem list_eq_of_getD_eq {xs ys : List (BitVec 64)} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n)
    (heq : ∀ k : Nat, k < n → xs.getD k 0#64 = ys.getD k 0#64) : xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro k hk1 hk2
  have h1 := heq k (hx ▸ hk1)
  rw [← getElem_eq_getD xs 0#64 hk1 rfl, ← getElem_eq_getD ys 0#64 hk2 rfl] at h1
  exact h1

private c0_subexpr_slice! pPrefix from bwen_l0_card_path_arena_body at []
  cut [k at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_jnz 3, jnzF, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, body 0, to_group 1, body 0,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr! rPathBeforeWork from bwen_l0_card_path_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 3, jnzF, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr_slice! pWorkSlab from rPathBeforeWork at []
  cut [k at [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF, to_group 1]]

private c0_subexpr! rPathParse2 from rPathBeforeWork at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF, to_group 1]

private c0_subexpr_slice! pParseInit from rPathParse2 at []
  cut [k at [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT, to_group 1]]

private c0_subexpr! pLoop from rPathParse2 at
  [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT, to_group 1]

private theorem pdecomp_1 (probPtr plen cfgPtr clen workPtr wlen : Val i64) :
    bwen_l0_card_path_arena_body Val Cont (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) =
      pPrefix probPtr plen cfgPtr clen workPtr wlen
        (fun a104 a192 nBV pBV tol flags qBV maxNodes =>
          rPathBeforeWork probPtr plen cfgPtr workPtr wlen a104 a192 nBV pBV tol flags qBV
            maxNodes) := rfl

private theorem pdecomp_2 (probPtr plen cfgPtr workPtr wlen a104 a192 nBV pBV : Val i64)
    (tol : Val f64) (flags qBV maxNodes : Val i64) :
    rPathBeforeWork probPtr plen cfgPtr workPtr wlen a104 a192 nBV pBV tol flags qBV maxNodes =
      pWorkSlab cfgPtr workPtr wlen a104 a192 nBV pBV qBV
        (fun lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk =>
          rPathParse2 probPtr plen workPtr pBV tol flags qBV maxNodes lam0Ptr pPHi pPBeta probPtrW
            stPtr w2n bC tC rC cj g cur stk) := rfl

private theorem pdecomp_3 (probPtr plen workPtr pBV : Val i64) (tol : Val f64)
    (flags qBV maxNodes lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk : Val i64) :
    rPathParse2 probPtr plen workPtr pBV tol flags qBV maxNodes lam0Ptr pPHi pPBeta probPtrW
        stPtr w2n bC tC rC cj g cur stk =
      pParseInit probPtr plen workPtr flags lam0Ptr probPtrW stPtr w2n bC tC rC cj g cur stk
        (fun dfsFlags =>
          pLoop workPtr pBV tol qBV maxNodes lam0Ptr pPHi pPBeta probPtrW stPtr dfsFlags) := rfl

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

private theorem store_f64_array64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + i * 8#64) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m f64 (a + i * 8#64) v) := by
  rw [← bv64_mul8_ofNat i]; exact store_f64_array64 v hi h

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

private theorem wp_path_hdr8_init_k {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hm : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ R) m)
    (hk : ∀ m', (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits,
      bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ =>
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
        .let_ ⟨.add i64, (.var workPtr, .imm 8, ())⟩ fun a1 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z1 =>
        .let_ ⟨.add i64, (.var a1.1, .var z1.1, ())⟩ fun b1 =>
        .store (t := i64) (.imm 0) (.var b1.1) (.jump J1.1 ())) .nil) fun J0 =>
        .let_ ⟨.add i64, (.var workPtr, .imm 0, ())⟩ fun a0 =>
        .let_ ⟨.mul i64, (.imm 0, .imm 8, ())⟩ fun z0 =>
        .let_ ⟨.add i64, (.var a0.1, .var z0.1, ())⟩ fun b0 =>
        .store (t := i64) (.imm 0) (.var b0.1) (.jump J0.1 ())) m := by
  refine wp_wr_u64_grp 0 (val := 0#64) rfl hm (show 0 < 8 from by decide) fun m1 hm1 => ?_
  refine wp_wr_u64_grp 1 (val := 0#64) rfl hm1 (show 1 < 8 from by decide) fun m2 hm2 => ?_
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

private theorem path_slab_split_to_parse2
    {Pprob Acfg4 Al0 Ahdr ApHi ApB Apr Ast Aw2 Abc Atc Arc Acj Ag Acur Astk Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ (Acfg4 ⋆ Al0) ⋆
      (Ahdr ⋆ ApHi ⋆ ApB ⋆ Apr ⋆ Ast ⋆ Aw2 ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Atail) ⋆
      R) m) :
    (Pprob ⋆ Apr ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆
      OpaqueFrame (ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆
        OpaqueFrame (Acfg4 ⋆ Atail ⋆ R))) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem path_slab_parse2_to_out
    {Pprob Acfg4 Al0 Ahdr ApHi ApB Apr Ast Aw2 Abc Atc Arc Acj Ag Acur Astk Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ Apr ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆
      OpaqueFrame (ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆
        OpaqueFrame (Acfg4 ⋆ Atail ⋆ R))) m) :
    (Pprob ⋆ (Acfg4 ⋆ Al0) ⋆
      (Ahdr ⋆ ApHi ⋆ ApB ⋆ Apr ⋆ Ast ⋆ Aw2 ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Atail) ⋆
      R) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem path_slab_init_to_loop
    {Pprob Al0 Ahdr Ast Rtail ApHi ApB Abc Atc Arc Aw2 Acj Ag Acur Astk RcfgTail :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆ Rtail ⋆
      OpaqueFrame (ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆
        OpaqueFrame RcfgTail)) m) :
    (Pprob ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆
      OpaqueFrame (Rtail ⋆ OpaqueFrame RcfgTail)) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem path_slab_loop_to_uncarve
    {Pprob Al0 Ahdr Ast ApHi ApB Abc Atc Arc Aw2 Acj Ag Acur Astk Rtail Acfg4 Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pprob ⋆ Al0 ⋆ Ahdr ⋆ Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆
      OpaqueFrame (Rtail ⋆ OpaqueFrame (Acfg4 ⋆ Atail ⋆ R))) m) :
    (Pprob ⋆ Rtail ⋆ (Al0 ⋆ Ahdr ⋆ Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆
      Acur ⋆ Astk ⋆ Acfg4 ⋆ Atail ⋆ R)) m :=
  sep_cast h (by fperm [OpaqueFrame])

private theorem path_slab_uncarved_to_out
    {Pb Apr Al0 Ahdr Ast ApHi ApB Abc Atc Arc Aw2 Acj Ag Acur Astk Acfg4 Atail R :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Apr ⋆ (Al0 ⋆ Ahdr ⋆ Ast ⋆ ApHi ⋆ ApB ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Aw2 ⋆ Acj ⋆ Ag ⋆
      Acur ⋆ Astk ⋆ Acfg4 ⋆ Atail ⋆ R)) m) :
    (Pb ⋆ (Acfg4 ⋆ Al0) ⋆
      (Ahdr ⋆ ApHi ⋆ ApB ⋆ Apr ⋆ Ast ⋆ Aw2 ⋆ Abc ⋆ Atc ⋆ Arc ⋆ Acj ⋆ Ag ⋆ Acur ⋆ Astk ⋆ Atail) ⋆
      R) m :=
  sep_cast h (by fperm)

private theorem path_step_rejoin_mem {workPtr lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
    idxBV pBV pHiNew hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb}
    {lam0Ws pHiC pBetaC : List (BitVec 64)}
    {stInit stF : BwenL0CardStateStruct} {sbF : L0CardBufs}
    {Rrest : Mem 64 → Prop} {mF : Mem 64}
    (hsp : sbF.poolPHiWs = [pHiNew])
    (hPtPHi : stF.pPoolPHi = pathPHiPtr + idxBV * 8)
    (hPtPBeta : stF.pPoolBeta = pathBetaPtr + idxBV * pBV * 8)
    (hPtBC : stF.pBetaCand = stInit.pBetaCand) (hPtTC : stF.pThetaCand = stInit.pThetaCand)
    (hPtRC : stF.pRCand = stInit.pRCand) (hPtW2 : stF.pWork2n = stInit.pWork2n)
    (hPtCj : stF.pCjBuf = stInit.pCjBuf) (hPtG : stF.pGBuf = stInit.pGBuf)
    (hPtCur : stF.pCurAssign = stInit.pCurAssign) (hPtStk : stF.pStackBuf = stInit.pStackBuf)
    (hPHiRejoin :
      (array64 (pathPHiPtr + idxBV * 8#64) [pHiNew] ⋆
        (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
         array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
           (pHiC.drop (idxBV.toNat + 1)))) =
      array64 pathPHiPtr (pHiC.set idxBV.toNat pHiNew))
    (hPBetaRejoin :
      (array64 (pathBetaPtr + idxBV * pBV * 8#64) sbF.poolBetaWs ⋆
        (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
         array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
           (pBetaC.drop (idxBV.toNat * P.p + P.p)))) =
      array64 pathBetaPtr
        (pBetaC.take (idxBV.toNat * P.p) ++ sbF.poolBetaWs ++
          pBetaC.drop (idxBV.toNat * P.p + P.p)))
    (hmF :
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr stF sbF ⋆
        OpaqueFrame (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
           array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
             (pHiC.drop (idxBV.toNat + 1))) ⋆
          (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
           array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
             (pBetaC.drop (idxBV.toNat * P.p + P.p))) ⋆
          OpaqueFrame Rrest)) mF) :
    (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem stPtr stF ⋆
      OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 pathPHiPtr (pHiC.set idxBV.toNat pHiNew) ⋆
        array64 pathBetaPtr
          (pBetaC.take (idxBV.toNat * P.p) ++ sbF.poolBetaWs ++
            pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
        array64 stInit.pBetaCand sbF.betaCandWs ⋆ array64 stInit.pThetaCand sbF.thetaCandWs ⋆
        array64 stInit.pRCand sbF.rCandWs ⋆ array64 stInit.pWork2n sbF.w2nWs ⋆
        array64 stInit.pCjBuf sbF.cjWs ⋆ array64 stInit.pGBuf sbF.gWs ⋆
        array (t := i8) stInit.pCurAssign sbF.curAssignBs ⋆
        array (t := i8) stInit.pStackBuf sbF.stackBs ⋆ OpaqueFrame Rrest)) mF := by
  unfold L0CardStateMem at hmF
  rw [hPtPHi, hPtPBeta, hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk, hsp] at hmF
  unfold OpaqueFrame at hmF ⊢; rw [← hPHiRejoin, ← hPBetaRejoin]; exact sep_cast hmF (by fperm)

private theorem path_warm_rejoin_mem {workPtr lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
    idxBV pBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {Q : Nat}
    {lam0Ws pHiC pBetaC w2nC bcC tcC rcC cjC gC : List (BitVec 64)}
    {curC stkC : List (BitVec 8)} {stInit stMid : BwenL0CardStateStruct}
    {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    (hpHiL : pHiC.length = Q) (hpBetaL : pBetaC.length = Q * P.p)
    (hidxPos : 0 < idxBV.toNat) (hidxLtQ : idxBV.toNat < Q)
    (hpBV : pBV.toNat = P.p) (hQMax : Q ≤ l0CardMaxP) (hPMax : P.p ≤ l0CardMaxP)
    (hPtPHi : stMid.pPoolPHi = pathPHiPtr + idxBV * 8)
    (hPtPBeta : stMid.pPoolBeta = pathBetaPtr + idxBV * pBV * 8)
    (hPtBC : stMid.pBetaCand = stInit.pBetaCand) (hPtTC : stMid.pThetaCand = stInit.pThetaCand)
    (hPtRC : stMid.pRCand = stInit.pRCand) (hPtW2 : stMid.pWork2n = stInit.pWork2n)
    (hPtCj : stMid.pCjBuf = stInit.pCjBuf) (hPtG : stMid.pGBuf = stInit.pGBuf)
    (hPtCur : stMid.pCurAssign = stInit.pCurAssign) (hPtStk : stMid.pStackBuf = stInit.pStackBuf)
    (hmSt1 :
      let pHiPrev := pHiC.getD (idxBV.toNat - 1) 0#64
      let prevRow := (pBetaC.drop ((idxBV.toNat - 1) * P.p)).take P.p
      (BwenL0CardStateMem stPtr { stMid with poolLen := 1#64 } ⋆
        OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 pathPHiPtr (pHiC.set idxBV.toNat pHiPrev) ⋆
          array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
          array64 (pathBetaPtr + idxBV * pBV * 8#64) prevRow ⋆
          array64 pathBetaPtr (pBetaC.take ((idxBV.toNat - 1) * P.p)) ⋆
          array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
            (pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
          array64 stInit.pBetaCand bcC ⋆ array64 stInit.pThetaCand tcC ⋆
          array64 stInit.pRCand rcC ⋆ array64 stInit.pWork2n w2nC ⋆
          array64 stInit.pCjBuf cjC ⋆ array64 stInit.pGBuf gC ⋆
          array (t := i8) stInit.pCurAssign curC ⋆
          array (t := i8) stInit.pStackBuf stkC ⋆ OpaqueFrame Rrest)) m1) :
    let pHiPrev := pHiC.getD (idxBV.toNat - 1) 0#64
    let prevRow := (pBetaC.drop ((idxBV.toNat - 1) * P.p)).take P.p
    let sbD : L0CardBufs :=
      { poolPHiWs := [pHiPrev], poolBetaWs := prevRow, betaCandWs := bcC,
        thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC, cjWs := cjC, gWs := gC,
        curAssignBs := curC, stackBs := stkC }
    (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr { stMid with poolLen := 1#64 } sbD ⋆
      OpaqueFrame (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
         array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
           (pHiC.drop (idxBV.toNat + 1))) ⋆
        (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
         array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
           (pBetaC.drop (idxBV.toNat * P.p + P.p))) ⋆
        OpaqueFrame Rrest)) m1 := by
  dsimp only at hmSt1 ⊢; unfold OpaqueFrame at hmSt1 ⊢
  have hPHi1 := array64_slot_rejoin (base := pathPHiPtr) (ws := pHiC) (aBV := idxBV)
    (v := pHiC.getD (idxBV.toNat - 1) 0#64) hpHiL hidxLtQ hQMax
  rw [← hPHi1.2.2] at hmSt1
  have hMerge := array64_take_adj_merge (base := pathBetaPtr) (ws := pBetaC) (idxBV := idxBV)
    (pBV := pBV) hpBetaL hidxPos hidxLtQ hpBV hQMax hPMax
  unfold L0CardStateMem; dsimp only
  rw [hPtPHi, hPtPBeta, hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk] at hmSt1 ⊢
  rw [← hMerge]; exact sep_cast hmSt1 (by fperm)

private theorem path_q1_init_mem {workPtr lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
    idxBV pBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {Q : Nat}
    {lam0Ws pHiC pBetaC w2nC bcC tcC rcC cjC gC : List (BitVec 64)}
    {curC stkC : List (BitVec 8)} {stInit stMid : BwenL0CardStateStruct}
    {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    (hpHiL : pHiC.length = Q) (hpBetaL : pBetaC.length = Q * P.p)
    (hidxLtQ : idxBV.toNat < Q) (hpBV : pBV.toNat = P.p)
    (hQMax : Q ≤ l0CardMaxP) (hPMax : P.p ≤ l0CardMaxP)
    (hPtPHi : stMid.pPoolPHi = pathPHiPtr + idxBV * 8)
    (hPtPBeta : stMid.pPoolBeta = pathBetaPtr + idxBV * pBV * 8)
    (hPtBC : stMid.pBetaCand = stInit.pBetaCand) (hPtTC : stMid.pThetaCand = stInit.pThetaCand)
    (hPtRC : stMid.pRCand = stInit.pRCand) (hPtW2 : stMid.pWork2n = stInit.pWork2n)
    (hPtCj : stMid.pCjBuf = stInit.pCjBuf) (hPtG : stMid.pGBuf = stInit.pGBuf)
    (hPtCur : stMid.pCurAssign = stInit.pCurAssign) (hPtStk : stMid.pStackBuf = stInit.pStackBuf)
    (hmSt0 :
      (BwenL0CardStateMem stPtr { stMid with poolLen := 0#64 } ⋆
        OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 pathPHiPtr pHiC ⋆ array64 pathBetaPtr pBetaC ⋆
          array64 stInit.pBetaCand bcC ⋆ array64 stInit.pThetaCand tcC ⋆
          array64 stInit.pRCand rcC ⋆ array64 stInit.pWork2n w2nC ⋆
          array64 stInit.pCjBuf cjC ⋆ array64 stInit.pGBuf gC ⋆
          array (t := i8) stInit.pCurAssign curC ⋆ array (t := i8) stInit.pStackBuf stkC ⋆
          OpaqueFrame Rrest)) m1) :
    let sbD : L0CardBufs :=
      { poolPHiWs := [pHiC.getD idxBV.toNat 0#64],
        poolBetaWs := (pBetaC.drop (idxBV.toNat * P.p)).take P.p,
        betaCandWs := bcC, thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC,
        cjWs := cjC, gWs := gC, curAssignBs := curC, stackBs := stkC }
    (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr { stMid with poolLen := 0#64 } sbD ⋆
      OpaqueFrame (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
         array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
           (pHiC.drop (idxBV.toNat + 1))) ⋆
        (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
         array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
           (pBetaC.drop (idxBV.toNat * P.p + P.p))) ⋆
        OpaqueFrame Rrest)) m1 := by
  dsimp only; unfold OpaqueFrame at hmSt0 ⊢
  rw [array64_slot_split_eq (aBV := idxBV) hpHiL hidxLtQ hQMax,
    array64_row_split_eq (aBV := idxBV) (pBV := pBV) hpBetaL hidxLtQ hpBV hQMax hPMax] at hmSt0
  unfold L0CardStateMem; dsimp only
  rw [hPtPHi, hPtPBeta, hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk] at hmSt0 ⊢
  exact sep_cast hmSt0 (by fperm)

/-! ## 3. 4 Opaque-`k` Stage WP Lemmas for `bwen_l0_card_path_arena` -/

private def copyF64LoopExpr (prevPtr curPtr pBV : Val i64)
    (kAfter : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p.fst, Arg.var pBV, ())⟩
            fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p2 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var curPtr, Arg.var p2.fst, ())⟩ fun p3 =>
             Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p4 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var prevPtr, Arg.var p4.fst, ())⟩ fun p5 =>
             Expr.load f64 (Arg.var p5.fst) fun ld =>
             Expr.store (Arg.var ld) (Arg.var p3.fst)
               (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p6 =>
                Expr.jump Js.fst (Arg.var p6.fst, ())))
            kAfter)
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

private theorem path_copy_f64_loop_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {prevPtr curPtr pBV : BitVec 64} {prevRow curRow0 : List (BitVec 64)}
    {RcopyLoop : Mem 64 → Prop} {kAfter : Expr Val Cont [i64]} {m0 : Mem 64}
    (hpMax : pBV.toNat ≤ l0CardMaxP)
    (hPrevL : prevRow.length = pBV.toNat) (hCur0L : curRow0.length = pBV.toNat)
    (hm0 : (array64 prevPtr prevRow ⋆ array64 curPtr curRow0 ⋆ OpaqueFrame RcopyLoop) m0)
    (hk : ∀ mC : Mem 64,
      (array64 prevPtr prevRow ⋆ array64 curPtr prevRow ⋆ OpaqueFrame RcopyLoop) mC →
      wp Γ Qpost X kAfter mC) :
    wp Γ Qpost X (copyF64LoopExpr prevPtr curPtr pBV kAfter) m0 := by
  unfold copyF64LoopExpr
  refine wp_loop_inv_mu (ts := [i64])
    (fun x mC =>
      x.1.toNat ≤ pBV.toNat ∧
      ∃ curRow : List (BitVec 64), curRow.length = pBV.toNat ∧
        (∀ k : Nat, k < x.1.toNat → curRow.getD k 0#64 = prevRow.getD k 0#64) ∧
        (array64 prevPtr prevRow ⋆ array64 curPtr curRow ⋆ OpaqueFrame RcopyLoop) mC)
    (fun x => pBV.toNat - x.1.toNat)
    (fun Jc hJc => head_wp_jump rfl rfl (hJc (0#64, ()) m0
      ⟨Nat.zero_le _, curRow0, hCur0L, fun _ hk => absurd hk (Nat.not_lt_zero _), hm0⟩))
    (fun Jc x mC hInvC ihC => ?_)
  rcases x with ⟨j, ⟨⟩⟩; rcases hInvC with ⟨hjLe, curRow, hCurL, hCurEq, hmC⟩
  c0_hsplit_nobound
  · have hjLt : j.toNat < pBV.toNat := hc
    have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
      bv64_add1_toNat j (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpMax (by decide)))
    have hPrevHi : j.toNat < prevRow.length := hPrevL.symm ▸ hjLt
    have hCurHi : j.toNat < curRow.length := hCurL.symm ▸ hjLt
    fsteps_straight
    refine head_wp_load rfl (loadVal_f64_array64_bv hPrevHi
      (R := array64 curPtr curRow ⋆ OpaqueFrame RcopyLoop) (sep_cast hmC (by fperm))) ?_
    have hmCur : (array64 curPtr curRow ⋆
        (array64 prevPtr prevRow ⋆ OpaqueFrame RcopyLoop)) mC := sep_cast hmC (by fperm)
    refine head_wp_store (val := prevRow[j.toNat]'hPrevHi) (addr := curPtr + j * 8#64) rfl rfl
      (store_f64_array64_bv (prevRow[j.toNat]'hPrevHi) hCurHi hmCur) fun m' hm' => ?_
    fsteps_straight
    refine ihC (j + 1#64, ()) m'
      (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
      ⟨by rw [hj1]; exact hjLt,
        curRow.set j.toNat (prevRow[j.toNat]'hPrevHi),
        by rw [List.length_set, hCurL], fun k hk => ?_, sep_cast hm' (by fperm)⟩
    rw [hj1] at hk
    rw [list_set_getD_eq curRow 0#64 j.toNat k _ hCurHi]
    by_cases hkj : k = j.toNat
    · subst hkj; simp only [↓reduceIte]; exact getElem_eq_getD prevRow 0#64 hPrevHi rfl
    · simp only [hkj, ↓reduceIte]
      exact hCurEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
  · have hjGe : pBV.toNat ≤ j.toNat := Nat.not_lt.mp hc
    have hCurIsPrev : curRow = prevRow :=
      list_eq_of_getD_eq hCurL hPrevL (fun k hk => hCurEq k (Nat.lt_of_lt_of_le hk hjGe))
    subst hCurIsPrev; exact hk mC hmC

private theorem path_loop_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {workPtr pBV tol qBV maxNodes lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
      stepFlags hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws pHiW pBetaW w2nW bcW tcW rcW cjW gW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {stInit : BwenL0CardStateStruct}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpBV : pBV.toNat = P.p)
    (hStepMode : ∀ q : Nat, decodeCardMode stepFlags q = .atMost q)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hQ1 : 1 ≤ qBV.toNat) (hQP : qBV.toNat ≤ P.p)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpHiL : pHiW.length = qBV.toNat) (hpBetaL : pBetaW.length = qBV.toNat * P.p)
    (hw2L : w2nW.length = 2 * P.n) (hbcL : bcW.length = P.p) (htcL : tcW.length = P.n)
    (hrcL : rcW.length = P.n) (hcjL : cjW.length = P.p) (hgL : gW.length = P.p)
    (hcurL : curB.length = bwenAlign8 P.p) (hstkL : stkB.length = (P.p + 2) * bwenAlign8 P.p)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem stPtr stInit ⋆
      array64 pathPHiPtr pHiW ⋆ array64 pathBetaPtr pBetaW ⋆
      array64 stInit.pBetaCand bcW ⋆ array64 stInit.pThetaCand tcW ⋆
      array64 stInit.pRCand rcW ⋆ array64 stInit.pWork2n w2nW ⋆
      array64 stInit.pCjBuf cjW ⋆ array64 stInit.pGBuf gW ⋆
      array (t := i8) stInit.pCurAssign curB ⋆ array (t := i8) stInit.pStackBuf stkB ⋆
      OpaqueFrame Rrest) m0)
    (hQ : ∀ (rc : BitVec 64)
      (hdr' pHi' pBeta' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      hdr'.length = 8 → pHi'.length = qBV.toNat → pBeta'.length = qBV.toNat * P.p →
      st'.length = 24 → w2n'.length = 2 * P.n → bc'.length = P.p →
      tc'.length = P.n → rc'.length = P.n → cj'.length = P.p → g'.length = P.p →
      cur'.length = bwenAlign8 P.p → stk'.length = (P.p + 2) * bwenAlign8 P.p →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdr' ⋆ array64 stPtr st' ⋆
        array64 pathPHiPtr pHi' ⋆ array64 pathBetaPtr pBeta' ⋆
        array64 stInit.pBetaCand bc' ⋆ array64 stInit.pThetaCand tc' ⋆
        array64 stInit.pRCand rc' ⋆ array64 stInit.pWork2n w2n' ⋆
        array64 stInit.pCjBuf cj' ⋆ array64 stInit.pGBuf g' ⋆
        array (t := i8) stInit.pCurAssign cur' ⋆ array (t := i8) stInit.pStackBuf stk' ⋆
        OpaqueFrame Rrest) m' →
      (rc = 1#64 →
        hdr'.getD 0 0#64 = 1#64 ∧ hdr'.getD 1 0#64 = qBV ∧
        hdr'.getD 6 0#64 = hw6 ∧ hdr'.getD 7 0#64 = hw7 ∧
        PoolWordsFinite P.p qBV.toNat pHi' pBeta' ∧
        UnifiedL0CardPathCertified P lam0 qBV.toNat (f64ValRat tol)
          (fun q => f64ValRat (pHi'.getD (q - 1) 0#64))
          (fun q j => f64ValRat (pBeta'.getD ((q - 1) * P.p + j.val) 0#64))) →
      Qpost (rc, ()) m') :
    wp Γ Qpost X (pLoop workPtr pBV tol qBV maxNodes lam0Ptr pathPHiPtr pathBetaPtr
      probPtrW stPtr stepFlags) m0 := by
  have hPMax : P.p ≤ l0CardMaxP := hL0P.2.2.1
  have hQMax : qBV.toNat ≤ l0CardMaxP := Nat.le_trans hQP hPMax
  let Rbufs8 (w2n bc tc rc cj g : List (BitVec 64)) (cur stk : List (BitVec 8)) : Mem 64 → Prop :=
    array64 stInit.pBetaCand bc ⋆ array64 stInit.pThetaCand tc ⋆ array64 stInit.pRCand rc ⋆
      array64 stInit.pWork2n w2n ⋆ array64 stInit.pCjBuf cj ⋆ array64 stInit.pGBuf g ⋆
      array (t := i8) stInit.pCurAssign cur ⋆ array (t := i8) stInit.pStackBuf stk ⋆
      OpaqueFrame Rrest
  let LoopInv : Tup Val [i64, i64] → Mem 64 → Prop := fun x mL =>
    1 ≤ x.2.1.toNat ∧ x.2.1.toNat ≤ qBV.toNat + 1 ∧
    ∃ (pHiC pBetaC w2nC bcC tcC rcC cjC gC : List (BitVec 64))
      (curC stkC : List (BitVec 8)) (stC : BwenL0CardStateStruct),
      pHiC.length = qBV.toNat ∧ pBetaC.length = qBV.toNat * P.p ∧
      w2nC.length = 2 * P.n ∧ bcC.length = P.p ∧ tcC.length = P.n ∧ rcC.length = P.n ∧
      cjC.length = P.p ∧ gC.length = P.p ∧
      curC.length = bwenAlign8 P.p ∧ stkC.length = (P.p + 2) * bwenAlign8 P.p ∧
      stC.pBetaCand = stInit.pBetaCand ∧ stC.pThetaCand = stInit.pThetaCand ∧
      stC.pRCand = stInit.pRCand ∧ stC.pWork2n = stInit.pWork2n ∧
      stC.pCjBuf = stInit.pCjBuf ∧ stC.pGBuf = stInit.pGBuf ∧
      stC.pCurAssign = stInit.pCurAssign ∧ stC.pStackBuf = stInit.pStackBuf ∧
      PoolWordsFinite P.p (x.2.1.toNat - 1) pHiC pBetaC ∧
      UnifiedL0CardPathCertified P lam0 (x.2.1.toNat - 1) (f64ValRat tol)
        (fun k => f64ValRat (pHiC.getD (k - 1) 0#64))
        (fun k j => f64ValRat (pBetaC.getD ((k - 1) * P.p + j.val) 0#64)) ∧
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        BwenL0CardStateMem stPtr stC ⋆ array64 pathPHiPtr pHiC ⋆ array64 pathBetaPtr pBetaC ⋆
        Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC) mL
  unfold pLoop
  refine wp_loop_inv_mu (ts := [i64, i64]) LoopInv (fun x => qBV.toNat + 1 - x.2.1.toNat)
    (fun Jl hJl => head_wp_jump rfl rfl (hJl (0#64, 1#64, ()) m0 (by
      dsimp only [LoopInv]
      have h1BV : (1#64 : BitVec 64).toNat = 1 := rfl
      refine ⟨by decide, by rw [h1BV]; exact Nat.le_succ_of_le hQ1, pHiW, pBetaW, w2nW, bcW, tcW,
        rcW, cjW, gW, curB, stkB, stInit, hpHiL, hpBetaL, hw2L, hbcL, htcL, hrcL, hcjL, hgL,
        hcurL, hstkL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun a ha => by rw [h1BV] at ha; exact absurd ha (Nat.not_lt_zero _),
        fun k hk1 hk2 => by rw [h1BV] at hk2; exact absurd (Nat.le_trans hk1 hk2) (by decide),
        by dsimp only [Rbufs8]; exact sep_cast hm0 (by fperm)⟩)))
    (fun Jl x mL hInv ihL => ?_)
  rcases x with ⟨totalNodes, q, ⟨⟩⟩
  rcases hInv with ⟨hq1, hqLe, pHiC, pBetaC, w2nC, bcC, tcC, rcC, cjC, gC, curC, stkC, stC,
    hpHiL', hpBetaL', hw2L', hbcL', htcL', hrcL', hcjL', hgL', hcurL', hstkL',
    hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk, hFinPrev, hCertPrev, hmL⟩
  c0_hsplit_nobound
  · have hqLeQ : q.toNat ≤ qBV.toNat := hc
    let idxBV : BitVec 64 := q - 1#64
    have hidxNat : idxBV.toNat = q.toNat - 1 := bv64_sub1_toNat hq1
    have hidxLtQ : idxBV.toNat < qBV.toNat :=
      hidxNat ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hq1 (by decide)) hqLeQ
    have hq1Nat : (q + 1#64).toNat = q.toNat + 1 :=
      bv64_add1_toNat q (Nat.lt_of_le_of_lt (Nat.add_le_add_right hqLeQ 1)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right hQMax 1) (by decide)))
    let RstOut : Mem 64 → Prop :=
      ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        array64 pathPHiPtr pHiC ⋆ array64 pathBetaPtr pBetaC ⋆
        Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
    have hmLSt : (BwenL0CardStateMem stPtr stC ⋆ OpaqueFrame RstOut) mL := by
      unfold OpaqueFrame; dsimp only [RstOut]; exact sep_cast hmL (by fperm)
    let stA : BwenL0CardStateStruct := { stC with pPoolPHi := pathPHiPtr + idxBV * 8#64 }
    let stB : BwenL0CardStateStruct := { stA with pPoolBeta := pathBetaPtr + idxBV * pBV * 8#64 }
    let stC1 : BwenL0CardStateStruct := { stB with cardK := q }
    let stMid : BwenL0CardStateStruct := { stC1 with poolM := 1#64 }
    fsteps_straight
    refine wp_st_cardSt_u64 stA 9 (by decide) rfl rfl hmLSt rfl fun _ h => ?_
    fsteps_straight
    refine wp_st_cardSt_u64 stB 10 (by decide) rfl rfl h rfl fun _ h => ?_
    fsteps_straight
    refine wp_st_cardSt_u64 stC1 19 (by decide) rfl rfl h rfl fun _ h => ?_
    fsteps_straight
    refine wp_st_cardSt_u64 stMid 20 (by decide) rfl rfl h rfl fun mMid hmMid => ?_
    let RslotPHi : Mem 64 → Prop :=
      array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
      array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
        (pHiC.drop (idxBV.toNat + 1))
    let RslotBeta : Mem 64 → Prop :=
      array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
      array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
        (pBetaC.drop (idxBV.toNat * P.p + P.p))
    let RstepFrame : Mem 64 → Prop :=
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      RslotPHi ⋆ RslotBeta ⋆ OpaqueFrame Rrest
    let PreDfsPred : Mem 64 → Prop := fun mD =>
      ∃ (poolLenBit pHiSlot : BitVec 64) (rowSlot : List (BitVec 64)),
        let stD : BwenL0CardStateStruct := { stMid with poolLen := poolLenBit }
        let sbD : L0CardBufs :=
          { poolPHiWs := [pHiSlot], poolBetaWs := rowSlot, betaCandWs := bcC,
            thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC, cjWs := cjC, gWs := gC,
            curAssignBs := curC, stackBs := stkC }
        poolLenBit.toNat ≤ 1 ∧ rowSlot.length = P.p ∧
        PoolWordsFinite P.p poolLenBit.toNat [pHiSlot] rowSlot ∧
        UnifiedTopMPoolValid P lam0 (decodeCardMode stepFlags q.toNat) 1
          (decodePool P.p [pHiSlot] rowSlot poolLenBit.toNat) ∧
        (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          L0CardStateMem stPtr stD sbD ⋆ OpaqueFrame RstepFrame) mD
    refine wp_join0 PreDfsPred (fun _ mD hmD => ?_) (fun Jd hJd => ?_)
    · rcases hmD with ⟨poolLenBit, pHiSlot, rowSlot, hPlenD, hRowL, hFinD, hValD, hmD'⟩
      let stD : BwenL0CardStateStruct := { stMid with poolLen := poolLenBit }
      let sbD : L0CardBufs :=
        { poolPHiWs := [pHiSlot], poolBetaWs := rowSlot, betaCandWs := bcC,
          thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC, cjWs := cjC, gWs := gC,
          curAssignBs := curC, stackBs := stkC }
      refine head_wp_call
        (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, stepFlags, ())) rfl
        (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, stepFlags, ()) mD _ X
          ⟨ps2, pb2, P, lam0, lam0Ws, stD, sbD, 1, OpaqueFrame RstepFrame, hmD',
            hValP, hL0P, by decide, by unfold l0CardMaxM; decide, rfl,
            Nat.le_trans hqLeQ hQP, hPlenD,
            ⟨rfl, by simp [sbD, hRowL], hbcL', htcL', hrcL', hw2L', hcjL', hgL',
              hcurL', hstkL'⟩,
            hlam0L, hlamVal, htolF, htolNN, hFinD, hValD,
            fun stepOk stF sbF mF hWfF hPtF hPlenF hFinF hmF hStepOk => ?_⟩)
      have hpHi1 : sbF.poolPHiWs.length = 1 := hWfF.1
      rcases hsp : sbF.poolPHiWs with _ | ⟨pHiNew, _ | ⟨_, _⟩⟩ <;> simp [hsp] at hpHi1
      have hpBetaRowL : sbF.poolBetaWs.length = P.p := by
        have := hWfF.2.1; simp at this; exact this
      obtain ⟨hpHiC'L, hpHiC'Get, hPHiRejoin⟩ :=
        array64_slot_rejoin (base := pathPHiPtr) (ws := pHiC) (aBV := idxBV)
          (v := pHiNew) hpHiL' hidxLtQ hQMax
      obtain ⟨hpBetaC'L, hpBetaC'Get, hPBetaRejoin⟩ :=
        array64_row_rejoin (base := pathBetaPtr) (ws := pBetaC) (rowNew := sbF.poolBetaWs)
          (aBV := idxBV) (pBV := pBV) hpBetaL' hpBetaRowL hidxLtQ hpBV hQMax hPMax
      let pHiC' := pHiC.set idxBV.toNat pHiNew
      let pBetaC' := pBetaC.take (idxBV.toNat * P.p) ++ sbF.poolBetaWs ++
        pBetaC.drop (idxBV.toNat * P.p + P.p)
      have hPtBC' : stF.pBetaCand = stInit.pBetaCand := hPtF.2.2.1.trans hPtBC
      have hPtTC' : stF.pThetaCand = stInit.pThetaCand := hPtF.2.2.2.1.trans hPtTC
      have hPtRC' : stF.pRCand = stInit.pRCand := hPtF.2.2.2.2.1.trans hPtRC
      have hPtW2' : stF.pWork2n = stInit.pWork2n := hPtF.2.2.2.2.2.1.trans hPtW2
      have hPtCj' : stF.pCjBuf = stInit.pCjBuf := hPtF.2.2.2.2.2.2.1.trans hPtCj
      have hPtG' : stF.pGBuf = stInit.pGBuf := hPtF.2.2.2.2.2.2.2.1.trans hPtG
      have hPtCur' : stF.pCurAssign = stInit.pCurAssign := hPtF.2.2.2.2.2.2.2.2.1.trans hPtCur
      have hPtStk' : stF.pStackBuf = stInit.pStackBuf := hPtF.2.2.2.2.2.2.2.2.2.1.trans hPtStk
      let RafterStep : Mem 64 → Prop :=
        ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 pathPHiPtr pHiC' ⋆ array64 pathBetaPtr pBetaC' ⋆
          Rbufs8 sbF.w2nWs sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs
            sbF.cjWs sbF.gWs sbF.curAssignBs sbF.stackBs
      have hmFPack : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          BwenL0CardStateMem stPtr stF ⋆ OpaqueFrame RafterStep) mF := by
        have h1 := path_step_rejoin_mem hsp hPtF.1 hPtF.2.1 hPtBC' hPtTC' hPtRC' hPtW2'
          hPtCj' hPtG' hPtCur' hPtStk' hPHiRejoin hPBetaRejoin hmF
        dsimp only [RafterStep, Rbufs8, pHiC', pBetaC']
        exact sep_cast h1 (by fperm [OpaqueFrame])
      have hmFSt : (BwenL0CardStateMem stPtr stF ⋆
          (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame RafterStep)) mF :=
        sep_cast hmFPack (by fperm)
      fsteps_straight
      refine head_wp_load rfl (cardSt_ld_u64 23 (by decide) hmFSt) ?_
      fsteps_straight
      refine wp_join_group (fun _ m1 => m1 = mF)
        (fun _ _ m1 hEq => by
          subst m1
          let Sfail : Mem 64 → Prop := BwenL0CardStateMem stPtr stF ⋆ OpaqueFrame RafterStep
          have hmFail0 : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ Sfail) mF :=
            sep_cast hmFPack (by dsimp only [Sfail]; fperm)
          refine wp_wr_u64_grp 0 (val := 0#64) rfl hmFail0
            (show 0 < 8 from by decide) fun m1 hm1 => ?_
          refine wp_wr_u64_grp 1 (val := idxBV) rfl hm1 (show 1 < 8 from by decide) fun m2 hm2 => ?_
          fsteps_straight
          have hm2St : (BwenL0CardStateMem stPtr stF ⋆
              (array64 workPtr ([0#64, idxBV, hw2, hw3, hw4, hw5, hw6, hw7]) ⋆
                OpaqueFrame RafterStep)) m2 :=
            sep_cast hm2 (by dsimp only [Sfail]; fperm)
          refine head_wp_load rfl (cardSt_ld_u64 8 (by decide) hm2St) ?_
          refine wp_wr_u64_grp 4 (val := stF.cert.errCode) rfl hm2
            (show 4 < 8 from by decide) fun m3 hm3 => ?_
          refine wp_wr_u64_grp 5 (val := totalNodes + stF.nodesExplored) rfl hm3
            (show 5 < 8 from by decide) fun m4 hm4 => ?_
          refine head_wp_ret rfl ?_
          let hdrFail : List (BitVec 64) :=
            [0#64, idxBV, hw2, hw3, stF.cert.errCode, totalNodes + stF.nodesExplored, hw6, hw7]
          have hm4' : (array64 workPtr hdrFail ⋆ Sfail) m4 := hm4
          refine hQ 0#64 hdrFail pHiC' pBetaC' stF.toWords sbF.w2nWs sbF.betaCandWs
            sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs sbF.curAssignBs sbF.stackBs m4
            (Or.inl rfl) rfl hpHiC'L hpBetaC'L rfl
            hWfF.2.2.2.2.2.1 hWfF.2.2.1 hWfF.2.2.2.1 hWfF.2.2.2.2.1
            hWfF.2.2.2.2.2.2.1 hWfF.2.2.2.2.2.2.2.1 hWfF.2.2.2.2.2.2.2.2.1
            hWfF.2.2.2.2.2.2.2.2.2 ?_ (fun h => by cases h)
          dsimp only [Sfail, RafterStep, Rbufs8] at hm4'; unfold BwenL0CardStateMem at hm4'
          exact sep_cast hm4' (by fperm [OpaqueFrame]))
        (fun _ hJfail => ?_)
      cases stepOk
      · c0_hsplit_nobound
        · exact absurd hc Bool.false_ne_true
        · exact head_wp_jump rfl rfl (hJfail () mF rfl)
      · c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
        fsteps_straight
        refine head_wp_load rfl (cardSt_ld_u64 21 (by decide) hmFSt) ?_
        c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJfail () mF rfl)
        have hPlen1 : stF.poolLen = 1#64 := hc
        have hInv1 := (hStepOk rfl).2.2
        rw [hStepMode q.toNat, hsp, hPlen1] at hInv1
        have hFin1 : PoolWordsFinite P.p 1 [pHiNew] sbF.poolBetaWs := by
          rw [hsp, hPlen1] at hFinF; exact hFinF
        obtain ⟨hFinNext, hCertNext⟩ := path_step_preserve_certified
          (pHiC' := pHiC') (pBetaC' := pBetaC') hq1 hqLeQ
          (by dsimp only [pHiC']; rw [hidxNat] at hpHiC'Get ⊢; exact hpHiC'Get)
          (by dsimp only [pBetaC']; rw [hidxNat] at hpBetaC'Get ⊢; exact hpBetaC'Get)
          hFinPrev hCertPrev hFin1 hInv1
        fsteps_straight
        refine ihL (totalNodes + stF.nodesExplored, q + 1#64, ()) mF
          (by dsimp only; rw [hq1Nat]
              exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hqLeQ) (Nat.lt_succ_self _))
          ⟨by rw [hq1Nat]; exact Nat.le_add_left 1 q.toNat,
            by rw [hq1Nat]; exact Nat.add_le_add_right hqLeQ 1,
            pHiC', pBetaC', sbF.w2nWs, sbF.betaCandWs, sbF.thetaCandWs,
            sbF.rCandWs, sbF.cjWs, sbF.gWs, sbF.curAssignBs, sbF.stackBs, stF,
            hpHiC'L, hpBetaC'L, hWfF.2.2.2.2.2.1, hWfF.2.2.1, hWfF.2.2.2.1,
            hWfF.2.2.2.2.1, hWfF.2.2.2.2.2.2.1, hWfF.2.2.2.2.2.2.2.1,
            hWfF.2.2.2.2.2.2.2.2.1, hWfF.2.2.2.2.2.2.2.2.2,
            hPtBC', hPtTC', hPtRC', hPtW2', hPtCj', hPtG', hPtCur', hPtStk',
            by rw [hq1Nat, Nat.add_sub_cancel]; exact hFinNext,
            by rw [hq1Nat, Nat.add_sub_cancel]; exact hCertNext, ?_⟩
        unfold OpaqueFrame at hmFPack; dsimp only [RafterStep] at hmFPack
        exact sep_cast hmFPack (by fperm)
    · c0_hsplit_nobound
      · fsteps_straight
        refine wp_st_cardSt_u64 { stMid with poolLen := 0#64 } 21 (by decide) rfl rfl hmMid rfl
          fun m1 hm1 => head_wp_jump rfl rfl (hJd m1 ?_)
        refine ⟨0#64, pHiC.getD idxBV.toNat 0#64, (pBetaC.drop (idxBV.toNat * P.p)).take P.p,
          by decide, row_take_len hpBetaL' hidxLtQ, fun _ ha => absurd ha (Nat.not_lt_zero _),
          by rw [hStepMode q.toNat]
             exact unifiedL0_topm_empty_valid P lam0 (.atMost q.toNat) 1,
          path_q1_init_mem hpHiL' hpBetaL' hidxLtQ hpBV hQMax hPMax rfl rfl
            hPtBC hPtTC hPtRC hPtW2 hPtCj hPtG hPtCur hPtStk
            (by dsimp only [RstOut, Rbufs8] at hm1
                exact sep_cast hm1 (by fperm [OpaqueFrame]))⟩
      · have hqNe1 : q ≠ 1#64 := hc
        have hqGe2 : 2 ≤ q.toNat :=
          Nat.lt_of_le_of_ne hq1 (Ne.symm fun h1 => hqNe1 (BitVec.eq_of_toNat_eq h1))
        have hidxPos : 0 < idxBV.toNat := hidxNat ▸ Nat.sub_pos_of_lt hqGe2
        have hidxM1Nat : (idxBV - 1#64).toNat = idxBV.toNat - 1 := bv64_sub1_toNat hidxPos
        have hidxM1LtQ : idxBV.toNat - 1 < qBV.toNat :=
          Nat.lt_trans (Nat.sub_lt hidxPos (by decide)) hidxLtQ
        have hidxM1Hi : (idxBV - 1#64).toNat < pHiC.length :=
          hpHiL'.symm ▸ (hidxM1Nat.symm ▸ hidxM1LtQ)
        have hidxHi : idxBV.toNat < pHiC.length := hpHiL'.symm ▸ hidxLtQ
        let prevRow := (pBetaC.drop ((idxBV.toNat - 1) * P.p)).take P.p
        let curRow0 := (pBetaC.drop (idxBV.toNat * P.p)).take P.p
        have hPrevRowL : prevRow.length = P.p := row_take_len hpBetaL' hidxM1LtQ
        have hCurRow0L : curRow0.length = P.p := row_take_len hpBetaL' hidxLtQ
        have hAdjSplit := array64_adj_rows_split_eq (base := pathBetaPtr) (ws := pBetaC)
          (posBV := idxBV) (pBV := pBV) hpBetaL' hidxPos hidxLtQ hpBV hQMax hPMax
        let RcopyRest : Mem 64 → Prop :=
          ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
            BwenL0CardStateMem stPtr stMid ⋆
            array64 pathBetaPtr (pBetaC.take ((idxBV.toNat - 1) * P.p)) ⋆
            array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
              (pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
            Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
        have hmPreCopy : (array64 pathPHiPtr pHiC ⋆
            (array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
              array64 (pathBetaPtr + idxBV * pBV * 8#64) curRow0 ⋆
              OpaqueFrame RcopyRest)) mMid := by
          dsimp only [RstOut, RcopyRest, prevRow, curRow0] at hmMid ⊢
          unfold OpaqueFrame at hmMid ⊢; rw [hAdjSplit] at hmMid; exact sep_cast hmMid (by fperm)
        fsteps_straight
        refine head_wp_load rfl (loadVal_f64_array64_bv hidxM1Hi hmPreCopy) ?_
        let pHiPrev := pHiC.getD (idxBV.toNat - 1) 0#64
        let pHiC1 := pHiC.set idxBV.toNat pHiPrev
        have hElemEq : pHiC[(idxBV - 1#64).toNat]'hidxM1Hi = pHiPrev :=
          getElem_eq_getD pHiC 0#64 hidxM1Hi hidxM1Nat
        refine head_wp_store (val := pHiPrev) (addr := pathPHiPtr + idxBV * 8#64)
          (by exact hElemEq) rfl (store_f64_array64_bv pHiPrev hidxHi hmPreCopy)
          fun mCp0 hmCp0 => ?_
        let RcopyLoop : Mem 64 → Prop := array64 pathPHiPtr pHiC1 ⋆ OpaqueFrame RcopyRest
        have hmCopy0 : (array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
            array64 (pathBetaPtr + idxBV * pBV * 8#64) curRow0 ⋆
            OpaqueFrame RcopyLoop) mCp0 := by
          dsimp only [RcopyLoop, pHiC1]; exact sep_cast hmCp0 (by fperm [OpaqueFrame])
        fsteps_straight
        refine path_copy_f64_loop_wp (hpBV.symm ▸ hPMax)
          (hPrevRowL.trans hpBV.symm) (hCurRow0L.trans hpBV.symm) hmCopy0 fun mC hmC => ?_
        let Rst1 : Mem 64 → Prop :=
          ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
            array64 pathPHiPtr pHiC1 ⋆
            array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
            array64 (pathBetaPtr + idxBV * pBV * 8#64) prevRow ⋆
            array64 pathBetaPtr (pBetaC.take ((idxBV.toNat - 1) * P.p)) ⋆
            array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
              (pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
            Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
        have hmForLen1 : (BwenL0CardStateMem stPtr stMid ⋆ OpaqueFrame Rst1) mC := by
          dsimp only [RcopyLoop, RcopyRest, Rst1, idxBV] at hmC ⊢
          exact sep_cast hmC (by fperm [OpaqueFrame])
        fsteps_straight
        refine wp_st_cardSt_u64 { stMid with poolLen := 1#64 } 21 (by decide) rfl rfl hmForLen1 rfl
          fun m1 hm1 => head_wp_jump rfl rfl (hJd m1 ?_)
        obtain ⟨hFinW, hValW⟩ := path_warm_prev_valid (q := q.toNat) hqGe2 hFinPrev hCertPrev
        refine ⟨1#64, pHiPrev, prevRow, by decide, hPrevRowL,
          by simpa [pHiPrev, prevRow, hidxNat] using hFinW,
          by rw [hStepMode q.toNat]; simpa [pHiPrev, prevRow, hidxNat] using hValW,
          path_warm_rejoin_mem hpHiL' hpBetaL' hidxPos hidxLtQ hpBV hQMax hPMax rfl rfl
            hPtBC hPtTC hPtRC hPtW2 hPtCj hPtG hPtCur hPtStk
            (by dsimp only [Rst1, Rbufs8, pHiC1, pHiPrev, prevRow] at hm1
                exact sep_cast hm1 (by fperm [OpaqueFrame]))⟩
  · have hqGtQ : qBV.toNat < q.toNat := Nat.lt_of_not_ge hc
    have hqEq : q.toNat = qBV.toNat + 1 := Nat.le_antisymm hqLe hqGtQ
    have hqM1 : q.toNat - 1 = qBV.toNat := by rw [hqEq, Nat.add_sub_cancel]
    rw [hqM1] at hFinPrev hCertPrev
    have hQm1 : (qBV - 1#64).toNat = qBV.toNat - 1 := bv64_sub1_toNat hQ1
    have h0Hi : (0#64 : BitVec 64).toNat < pHiC.length := hpHiL'.symm ▸ hQ1
    have hQm1Hi : (qBV - 1#64).toNat < pHiC.length :=
      hQm1 ▸ hpHiL'.symm ▸ Nat.sub_lt hQ1 (by decide)
    let Rexit : Mem 64 → Prop :=
      ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        BwenL0CardStateMem stPtr stC ⋆ array64 pathBetaPtr pBetaC ⋆
        Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
    let Sexit : Mem 64 → Prop := array64 pathPHiPtr pHiC ⋆ OpaqueFrame Rexit
    have hmExit0 : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ Sexit) mL := by
      dsimp only [Sexit, Rexit]; exact sep_cast hmL (by fperm [OpaqueFrame])
    have hLdPHi : ∀ (i : BitVec 64) (hi : i.toNat < pHiC.length) ws m',
        (array64 workPtr ws ⋆ Sexit) m' →
        loadVal m' f64 (pathPHiPtr + i * 8#64) = some (pHiC[i.toNat]'hi) := fun i hi ws _ h =>
      loadVal_f64_array64_bv hi (R := array64 workPtr ws ⋆ OpaqueFrame Rexit)
        (sep_cast h (by dsimp only [Sexit]; fperm))
    refine wp_wr_u64_grp 0 (val := 1#64) rfl hmExit0 (show 0 < 8 from by decide) fun m1 hm1 => ?_
    refine wp_wr_u64_grp 1 (val := qBV) rfl hm1 (show 1 < 8 from by decide) fun m2 hm2 => ?_
    fsteps_straight
    refine head_wp_load rfl (hLdPHi 0#64 h0Hi _ _ hm2) ?_
    refine wp_wr_f64_grp 2 hm2 (show 2 < 8 from by decide) fun m3 hm3 => ?_
    fsteps_straight
    refine head_wp_load rfl (hLdPHi (qBV - 1#64) hQm1Hi _ _ hm3) ?_
    refine wp_wr_f64_grp 3 hm3 (show 3 < 8 from by decide) fun m4 hm4 => ?_
    refine wp_wr_u64_grp 4 (val := 0#64) rfl hm4 (show 4 < 8 from by decide) fun m5 hm5 => ?_
    refine wp_wr_u64_grp 5 (val := totalNodes) rfl hm5 (show 5 < 8 from by decide) fun m6 hm6 => ?_
    refine head_wp_ret rfl ?_
    let hdrOk : List (BitVec 64) :=
      [1#64, qBV, pHiC[0]'h0Hi, pHiC[(qBV - 1#64).toNat]'hQm1Hi, 0#64, totalNodes, hw6, hw7]
    have hm6' : (array64 workPtr hdrOk ⋆ Sexit) m6 := hm6
    refine hQ 1#64 hdrOk pHiC pBetaC stC.toWords w2nC bcC tcC rcC cjC gC curC stkC m6
      (Or.inr rfl) rfl hpHiL' hpBetaL' rfl hw2L' hbcL' htcL' hrcL' hcjL' hgL' hcurL' hstkL' ?_
      (fun _ => ⟨rfl, rfl, rfl, rfl, hFinPrev, hCertPrev⟩)
    dsimp only [Sexit, Rexit, Rbufs8] at hm6'; unfold BwenL0CardStateMem at hm6'
    exact sep_cast hm6' (by fperm [OpaqueFrame])

private theorem path_parse_init_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr plen workPtr flags lam0Ptr probPtrW stPtr
      w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {n p : Nat} {pBs : List UInt8} {pws1 lam0Ws probW stW : List (BitVec 64)}
    {Rbufs : Mem 64 → Prop} {m0 : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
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
      Qpost (0#64, ()) m1)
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
      stInit.pBetaCand = bCandPtr → stInit.pThetaCand = tCandPtr →
      stInit.pRCand = rCandPtr → stInit.pWork2n = w2nPtr →
      stInit.pCjBuf = cjPtr → stInit.pGBuf = gPtr →
      stInit.pCurAssign = curAssignPtr → stInit.pStackBuf = stackBufPtr →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        BwenL0CardStateMem stPtr stInit ⋆ Rtail ⋆ OpaqueFrame Rbufs) mInit →
      wp Γ Qpost X (k (flags &&& ~~~8#64)) mInit) :
    wp Γ Qpost X (pParseInit probPtr plen workPtr flags lam0Ptr probPtrW stPtr
      w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr k) m0 := by
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let Rother : Mem 64 → Prop := array64 stPtr stW ⋆ OpaqueFrame Rbufs
  let Rslab : Mem 64 → Prop := array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rother
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    dsimp only [Rslab, Rother, hdrW]; exact sep_cast hm0 (by fperm [OpaqueFrame])
  unfold pParseInit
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
  let st8 : BwenL0CardStateStruct := { st7 with pBetaCand := bCandPtr }
  let st9 : BwenL0CardStateStruct := { st8 with pThetaCand := tCandPtr }
  let st10 : BwenL0CardStateStruct := { st9 with pRCand := rCandPtr }
  let st11 : BwenL0CardStateStruct := { st10 with pWork2n := w2nPtr }
  let st12 : BwenL0CardStateStruct := { st11 with pCjBuf := cjPtr }
  let st13 : BwenL0CardStateStruct := { st12 with pGBuf := gPtr }
  let st14 : BwenL0CardStateStruct := { st13 with pCurAssign := curAssignPtr }
  let st15 : BwenL0CardStateStruct := { st14 with pStackBuf := stackBufPtr }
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
  refine wp_st_cardSt_u64 st8 11 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st9 12 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st10 13 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st11 14 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st12 15 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st13 16 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st14 17 (by decide) rfl rfl h rfl fun _ h => ?_
  fsteps_straight
  refine wp_st_cardSt_u64 st15 18 (by decide) rfl rfl h rfl fun mInit hmInit => ?_
  fsteps_straight
  refine hk ps2 pb2 pws2 P lam0 Rtail st15 mInit hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal
    hUnCarveAny rfl rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [Rst, hdrW] at hmInit; exact sep_cast hmInit (by fperm [OpaqueFrame])

private theorem path_work_slab_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen nBV pBV qBV : BitVec 64}
    {pBs cBs wBs : List UInt8} {cws tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hwLen : wBs.length = wlen.toNat) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hQ1 : 1 ≤ qBV.toNat) (hQP : qBV.toNat ≤ pBV.toNat)
    (hcwsB : bytes64 cws = cBs) (hcLenEq : BitVec.ofNat 64 cBs.length = 32#64 + pBV * 8#64)
    (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBV, pBV] ⋆
      array64 (workPtr + 64#64) tmpP ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wOut) →
      Qpost (rc, ()) m')
    (hk : ∀ (hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64)
      (pHiW pBetaW probW stW w2nW bcW tcW rcW cjW gW : List (BitVec 64))
      (curB stkB : List (BitVec 8)) (tailB : List UInt8),
      let n := nBV.toNat; let p := pBV.toNat; let Q := qBV.toNat
      let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
      let oPBeta := oPHi + Q * 8; let oProb := oPBeta + Q * p * 8
      let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
      let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
      let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
      let oG := oCj + p * 8; let oCur := oG + p * 8
      let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
      let lam0Ws := cws.drop 4
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
      hw6 = nBV → hw7 = pBV → cws.length = 4 + p → lam0Ws.length = p →
      pHiW.length = Q → pBetaW.length = Q * p → probW.length = 13 → stW.length = 24 →
      w2nW.length = 2 * n → bcW.length = p → tcW.length = n → rcW.length = n →
      cjW.length = p → gW.length = p → curB.length = stride → stkB.length = (p + 2) * stride →
      bytes cfgPtr cBs = (array64 cfgPtr (cws.take 4) ⋆ array64 (cfgPtr + 32#64) lam0Ws) →
      (∀ (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
        (cur' stk' : List (BitVec 8)),
        hdr'.length = 8 → pHi'.length = Q → pBeta'.length = Q * p → prob'.length = 13 →
        st'.length = 24 → w2n'.length = 2 * n → bc'.length = p → tc'.length = n →
        rc'.length = n → cj'.length = p → g'.length = p → cur'.length = stride →
        stk'.length = (p + 2) * stride →
        ∃ wBs' : List UInt8, wBs'.length = wBs.length ∧
          wBs'.take bwenOutHdrBytes = bytes64 hdr' ∧
          (wBs'.drop bwenOutHdrBytes).take (8 * Q) = bytes64 pHi' ∧
          (wBs'.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * p)) = bytes64 pBeta' ∧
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
          OpaqueFrame RcfgTail)) m1 →
      wp Γ Qpost X (k (cfgPtr + 32#64) (workPtr + BitVec.ofNat 64 oPHi)
        (workPtr + BitVec.ofNat 64 oPBeta) (workPtr + BitVec.ofNat 64 oProb)
        (workPtr + BitVec.ofNat 64 oSt) (workPtr + BitVec.ofNat 64 oW2n)
        (workPtr + BitVec.ofNat 64 oBCand) (workPtr + BitVec.ofNat 64 oTCand)
        (workPtr + BitVec.ofNat 64 oRCand) (workPtr + BitVec.ofNat 64 oCj)
        (workPtr + BitVec.ofNat 64 oG) (workPtr + BitVec.ofNat 64 oCur)
        (workPtr + BitVec.ofNat 64 oStk)) m1) :
    wp Γ Qpost X (pWorkSlab cfgPtr workPtr wlen 104#64 192#64 nBV pBV qBV k) m1 := by
  let hdrNP : List (BitVec 64) :=
    [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBV, pBV]
  obtain ⟨hwCurL, hTakeHdr, hEqW⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
    (hdr := hdrNP) rfl htmpL hwGe168 hw60
  let wBsCur : List UInt8 := bytes64 hdrNP ++ bytes64 tmpP ++ wBs.drop 168
  have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m1 := by
    rw [hEqW]; dsimp only [hdrNP]; exact sep_cast hm1 (by fperm)
  have hRet0 : Qpost (0#64, ()) m1 :=
    hQ 0#64 wBsCur m1 hwCurL (Or.inl rfl) hmCur (fun h => by cases h)
  unfold pWorkSlab
  refine head_wp_call (vs := (nBV, pBV, qBV, 8#64, ())) rfl
    (hWork (nBV, pBV, qBV, 8#64, ()) m1 _ X ?_)
  dsimp only [bwenL0CardWorkBytesSpec]
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0
  have hNeedNe0 : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 ≠ 0 := by
    intro h0; rw [show (8 : Nat) % 2 ^ 64 = 8 from rfl, h0] at hc; exact hc rfl
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0
  have hn1 : 1 ≤ nBV.toNat := Nat.pos_of_ne_zero fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inl h))
  have hp1 : 1 ≤ pBV.toNat := Nat.pos_of_ne_zero fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h)))
  have hnM : nBV.toNat ≤ bwenMaxDim := Nat.le_of_not_lt fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hpM : pBV.toNat ≤ l0CardMaxP := Nat.le_of_not_lt fun h =>
    hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hNeedLt64 : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 < 2 ^ 64 :=
    Nat.lt_trans (bwenL0CardWorkBytes_lt hnM hpM (Nat.le_trans hQP hpM)) (by decide)
  have hwLeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 ≤ wBs.length := by
    have h1 := Nat.not_lt.mp hc
    rw [show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt hNeedLt64, ← hwLen] at h1
    exact h1
  let n := nBV.toNat; let p := pBV.toNat; let Q := qBV.toNat
  have hp16k : p ≤ 16384 := hpM
  have hcwsL : cws.length = 4 + p := by
    have hc8 : cBs.length = 8 * cws.length := by rw [← hcwsB, bytes64_length_eq]
    have h2 := congrArg BitVec.toNat hcLenEq
    have hp8Lt : p * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
    have h32p8Lt : 32 + p * 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) (by decide)
    have h8_4p : 8 * (4 + p) = 32 + p * 8 := by rw [Nat.mul_add 8 4 p, Nat.mul_comm 8 p]
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
      show (32#64 : BitVec 64).toNat = 32 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hc60 (by decide)),
      Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, hc8, ← h8_4p] at h2
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h2
  have hcws8Le : 8 * cws.length ≤ 2 ^ 64 := by
    rw [hcwsL]; exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp16k 4)) (by decide)
  have hcwsGe4 : 4 ≤ cws.length := hcwsL.symm ▸ Nat.le_add_right 4 p
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 cfgPtr (cws.take 4) ⋆ array64 (cfgPtr + 32#64) (cws.drop 4)) := by
    rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcws8Le,
      array64_split_at cfgPtr cws 4 hcwsGe4]
  let lam0Ws := cws.drop 4
  have hlam0L : lam0Ws.length = p := by
    dsimp only [lam0Ws, p]; rw [List.length_drop, hcwsL, Nat.add_sub_cancel_left]
  obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
    hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, hHdrB,
    hSlabSplit, hSlabRejoin⟩ :=
    l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 8)
      hn1 hnM hp1 hpM hQ1 (Or.inr ⟨by decide, hQP⟩) (hwCurL.symm ▸ hwLeNeed)
      (hwCurL.symm ▸ hw60) (hwCurL.symm ▸ hwMod8)
  have hHdrEqNP : hdrW = hdrNP := bytes64_inj (hHdrB.trans hTakeHdr)
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, rfl⟩ := list_len8_elim hdrW hhL
  have hw6Eq : hw6 = nBV := congrArg (fun l => l.getD 6 0#64) hHdrEqNP
  have hw7Eq : hw7 = pBV := congrArg (fun l => l.getD 7 0#64) hHdrEqNP
  fsteps_straight
  have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (slotsBV := qBV) hnM hpM
    (Nat.le_trans hQP hpM)
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + Q * 8; let oProb := oPBeta + Q * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  let RcfgTail : Mem 64 → Prop :=
    array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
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
        OpaqueFrame RcfgTail)) m1 := by
    dsimp only [RcfgTail]; rw [hSlabSplit, hCfgSplit] at hmCur
    exact path_slab_split_to_parse2 hmCur
  refine wp_p12_congr (f := k (cfgPtr + 32#64)) hOffEqs ?_
  exact hk hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
    pHiW pBetaW probW stW w2nW bcW tcW rcW cjW gW curB stkB tailB
    hw6Eq hw7Eq hcwsL hlam0L hpHiL hpBetaL hpL hstL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
    hCfgSplit
    (fun hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
      obtain ⟨wBs', hL', hA, hB, hC, hD⟩ :=
        hSlabRejoin hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      exact ⟨wBs', hL'.trans hwCurL, hA, hB, hC, hD⟩)
    hm0Pack

private theorem path_prefix_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val f64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wOut) →
      Qpost (rc, ()) m')
    (hk : ∀ (ps1 : BwenProbStruct) (pws1 cws : List (BitVec 64)) (maxNodes : BitVec 64)
      (mNP : Mem 64),
      let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let qBV := cws.getD 3 0#64
      wBs.length % 8 = 0 → 168 ≤ wBs.length →
      bytes64 pws1 = pBs → ps1.n = pws1.getD 2 0#64 → ps1.p = pws1.getD 3 0#64 →
      (flags &&& 13#64) = 8#64 → ((flags >>> 8) &&& 255#64) = 1#64 →
      1 ≤ qBV.toNat → qBV.toNat ≤ ps1.p.toNat →
      BitVec.ofNat 64 cBs.length = 32#64 + ps1.p * 8#64 → bytes64 cws = cBs →
      f64IsFinite tol = true → 0 ≤ f64ValRat tol →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
        array64 (workPtr + 64#64) ps1.toWords ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) mNP →
      wp Γ Qpost X (k 104#64 192#64 ps1.n ps1.p tol flags qBV maxNodes) mNP) :
    wp Γ Qpost X (pPrefix probPtr plen cfgPtr clen workPtr wlen k) mem := by
  have hRet0Same : Qpost (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  unfold pPrefix
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  have hwGe64 : 64 ≤ wBs.length := hwLen ▸ Nat.not_lt.mp hc
  c0_hsplit_nobound; · exact head_wp_ret rfl hRet0Same
  have hwMod8 : wBs.length % 8 = 0 := hwLen ▸ toNat_mod8_of_and7 wlen hc
  obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by fperm)
  refine wp_path_hdr8_init_k hmH0 fun m0 hm0 => ?_
  have hRet0 : Qpost (0#64, ()) m0 := by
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
  cases okP1
  · c0_hsplit_nobound
    · exact absurd hc Bool.false_ne_true
    · exact wp_wr_err1_ret0 hm1W fun m2 hm2 => by
        obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
          (hdr := [0#64, 0#64, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64])
          (tmpP := ps1.toWords) rfl rfl hwGe168 hw60
        refine hQ 0#64 _ m2 hL (Or.inl rfl) ?_ (fun h => by cases h)
        dsimp only [Rtp1, Rtp] at hm2; unfold OpaqueFrame at hm2
        rw [hEq]; exact sep_cast hm2 (by fperm)
  obtain ⟨_, pws1, _, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
  c0_hsplit_nobound; rotate_left; · exact absurd hc Bool.false_ne_true.symm
  have hm1Prob : (array64 (workPtr + 64#64) ps1.toWords ⋆
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ array64 workPtr initHdr ⋆
       bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m1 := sep_cast hm1 (by fperm)
  fsteps_straight
  refine head_wp_load rfl (loadVal_array64_0 hm1Prob (show 0 < 13 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_u64_arr 1 hm1Prob (show 1 < 13 from by decide)) ?_
  refine wp_wr_u64_grp 6 (val := ps1.n) rfl hm1W (show 6 < 8 from by decide) fun mN hmN => ?_
  refine wp_wr_u64_grp 7 (val := ps1.p) rfl hmN (show 7 < 8 from by decide) fun mNP hmNP => ?_
  let hdrNP : List (BitVec 64) :=
    [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  have hmNPW : (array64 workPtr hdrNP ⋆ OpaqueFrame Rtp1) mNP := hmNP
  have hmNPCfg : (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64,
      cws.getD 3 0#64] ⋆
      (bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
       array64 workPtr hdrNP ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
       bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) mNP := by
    dsimp only [Rtp1, Rtp] at hmNPW; unfold OpaqueFrame at hmNPW; rw [hCfgHdr] at hmNPW
    exact sep_cast hmNPW (by fperm)
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 0 hmNPCfg (show 0 < 4 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 1 hmNPCfg (show 1 < 4 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 2 hmNPCfg (show 2 < 4 from by decide)) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_rd_u64_arr 3 hmNPCfg (show 3 < 4 from by decide)) ?_
  fsteps_straight
  refine wp_join_group (fun _ m2 => m2 = mNP)
    (fun _ _ m2 hEq => by
      subst m2
      exact wp_wr_err1_ret0 hmNPW fun m3 hm3 => by
        obtain ⟨hL, _, hEq'⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
          (hdr := [0#64, 0#64, ivPInfBits, ivPInfBits, 1#64, 0#64, ps1.n, ps1.p])
          (tmpP := ps1.toWords) rfl rfl hwGe168 hw60
        refine hQ 0#64 _ m3 hL (Or.inl rfl) ?_ (fun h => by cases h)
        dsimp only [Rtp1, Rtp] at hm3; unfold OpaqueFrame at hm3
        rw [hEq']; exact sep_cast hm3 (by fperm))
    (fun _ hJbadCfg => ?_)
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have htolF : f64IsFinite (cws.getD 0 0#64) = true := (f64IsFinite_iff_expMask _).mpr hc
  c0_hsplit_nobound; rotate_left; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) := (fcmpLeaf_ge_zero_iff htolF).mp hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have hFlags13 : (cws.getD 2 0#64 &&& 13#64) = 8#64 := hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have hPoolM1 : ((cws.getD 2 0#64 >>> 8) &&& 255#64) = 1#64 := hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have hQ1 : 1 ≤ (cws.getD 3 0#64).toNat :=
    Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have hQP : (cws.getD 3 0#64).toNat ≤ ps1.p.toNat := Nat.not_lt.mp hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJbadCfg () mNP rfl)
  have hClenEq : BitVec.ofNat 64 cBs.length = 32#64 + ps1.p * 8#64 := by
    rw [← hcLen, BitVec.ofNat_toNat]; exact hc
  have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrNP ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) mNP := by
    dsimp only [Rtp1, Rtp] at hmNPW; unfold OpaqueFrame at hmNPW; exact sep_cast hmNPW (by fperm)
  refine wp_join_same (ts := [i64]) (fun _ => True)
    (fun _ mn _ =>
      hk ps1 pws1 cws mn.1 mNP hwMod8 hwGe168 hPws1 hLay1.2.2.2.2.1 hLay1.2.2.2.2.2.1
        hFlags13 hPoolM1 hQ1 hQP hClenEq hcwsB htolF htolNN hmAfter)
    (fun _ hJmax => by
      c0_hsplit_nobound
      · exact head_wp_jump rfl rfl (hJmax _ trivial)
      · exact head_wp_jump rfl rfl (hJmax _ trivial))

/-! ## 4. Public Path Entrypoint WP Proofs (`<= std3`) -/

public theorem bwen_l0_card_path_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec) :
    ∀ xs m Q X, bwenL0CardPathBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_path_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Qpost X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp
  rw [pdecomp_1]
  refine path_prefix_wp hParse hpLen hcLen hwLen hp60 hc60 hw60 hm hQ
    fun ps1 pws1 cws maxNodes mNP hwMod8 hwGe168 hPws1 hnW hpW hFlags13 hPoolM1 hQ1 hQP
      hClenEq hcwsB htolF htolNN hmAfter => ?_
  let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let qBV := cws.getD 3 0#64
  rw [pdecomp_2]
  refine path_work_slab_wp hWork hwLen.symm hc60 hw60 hwMod8 hwGe168 hQ1 hQP hcwsB hClenEq rfl
    hmAfter hQ fun hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      pHiW pBetaW probW stW w2nW bcW tcW rcW cjW gW curB stkB tailB
      hw6Eq hw7Eq hcwsL hlam0L hpHiL hpBetaL hpL hstL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
      hCfgSplit hSlabRejoin hm0Pack => ?_
  let n := ps1.n.toNat; let p := ps1.p.toNat; let Q := qBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + Q * 8; let oProb := oPBeta + Q * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  let lam0Ws := cws.drop 4
  let RcfgTail : Mem 64 → Prop :=
    array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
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
      array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆ OpaqueFrame RcfgTail
  have hErrP2 : ∀ (prob' : List (BitVec 64)) (mErr : Mem 64), prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆
        array64 (workPtr + BitVec.ofNat 64 oSt) stW ⋆ OpaqueFrame Rbufs) mErr →
      Qpost (0#64, ()) mErr := fun prob' mErr hp' hmErr => by
    obtain ⟨wBs', hL', _, _, _, hEq'⟩ :=
      hSlabRejoin [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] pHiW pBetaW prob' stW w2nW bcW
        tcW rcW cjW gW curB stkB rfl hpHiL hpBetaL hp' hstL hw2L hbcL htcL hrcL hcjL hgL
        hcurL hstkL
    refine hQ 0#64 wBs' mErr hL' (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq', hCfgSplit]; exact path_slab_parse2_to_out hmErr
  rw [pdecomp_3]
  refine path_parse_init_wp hParse hVal hpLen.symm hp60 hPws1 (by rw [← hnW]) (by rw [← hpW])
    hlam0L hpL hstL hm0Pack hErrP2
    fun ps2 pb2 pws2 P lam0 Rtail stInit mInit hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal
      hUnCarveAny hP3 hP4 hP5 hP6 hP7 hP8 hP9 hP10 hmInit => ?_
  let Rrest : Mem 64 → Prop := Rtail ⋆ OpaqueFrame RcfgTail
  have hmLoop0 : (ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆
      array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem (workPtr + BitVec.ofNat 64 oSt) stInit ⋆
      array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
      array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
      array64 stInit.pBetaCand bcW ⋆ array64 stInit.pThetaCand tcW ⋆
      array64 stInit.pRCand rcW ⋆ array64 stInit.pWork2n w2nW ⋆
      array64 stInit.pCjBuf cjW ⋆ array64 stInit.pGBuf gW ⋆
      array (t := i8) stInit.pCurAssign curB ⋆ array (t := i8) stInit.pStackBuf stkB ⋆
      OpaqueFrame Rrest) mInit := by
    rw [hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10]
    exact path_slab_init_to_loop hmInit
  refine path_loop_wp hDfs (by rw [hPpEq]) (decodeCardMode_path_step hFlags13) hValP hL0P hQ1
    (by rw [hPpEq]; exact hQP) (by rw [hPpEq]; exact hlam0L) hlamVal htolF htolNN hpHiL
    (by rw [hPpEq]; exact hpBetaL) (by rw [hPnEq]; exact hw2L) (by rw [hPpEq]; exact hbcL)
    (by rw [hPnEq]; exact htcL) (by rw [hPnEq]; exact hrcL) (by rw [hPpEq]; exact hcjL)
    (by rw [hPpEq]; exact hgL) (by rw [hPpEq]; exact hcurL) (by rw [hPpEq]; exact hstkL) hmLoop0
    fun rc hdr' pHi' pBeta' st' w2n' bc' tc' rc' cj' g' cur' stk' m'
      hrc hh' hpHi' hpBeta' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk' hm' hWit => ?_
  obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
    hSlabRejoin hdr' pHi' pBeta' ps2.toWords st' w2n' bc' tc' rc' cj' g' cur' stk'
      hh' hpHi' (by rw [← hPpEq]; exact hpBeta') rfl hst' (by rw [← hPnEq]; exact hw2')
      (by rw [← hPpEq]; exact hbc') (by rw [← hPnEq]; exact htc') (by rw [← hPnEq]; exact hrc')
      (by rw [← hPpEq]; exact hcj') (by rw [← hPpEq]; exact hg') (by rw [← hPpEq]; exact hcur')
      (by rw [← hPpEq]; exact hstk')
  refine hQ rc wBs' m' hL' hrc ?_ fun h1 => ?_
  · rw [hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10] at hm'
    have h2 := hUnCarveAny (path_slab_loop_to_uncarve hm')
    unfold BwenProbMem at h2
    rw [hEq', hCfgSplit]; exact path_slab_uncarved_to_out h2
  · obtain ⟨h0, h1q, h6, h7, hFin, hCert⟩ := hWit h1
    have hDec : decodeProbWords pws2 = some P := by
      obtain ⟨P', hn', hp', hng', hdec, hX, hy, hc, hgp, hgk⟩ :=
        decodeProbWords_of_parsed_validated hLay2 hValP
      rw [unifiedProb_eq_of_fields hn' hp' hng' hX hy hc hgp hgk] at hdec; exact hdec
    have hHdr6 : hdr'.getD 6 0#64 = BitVec.ofNat 64 P.n := by
      rw [h6, hw6Eq, hPnEq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ps1.n.isLt]
    have hHdr7 : hdr'.getD 7 0#64 = BitVec.ofNat 64 P.p := by
      rw [h7, hw7Eq, hPpEq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ps1.p.isLt]
    refine ⟨pws2, cws, hdr', pHi', pBeta', P, lam0, tol, cws.getD 1 0#64, flags, qBV, Q,
      hPws2, hcwsB, hTakeH.symm, hTakePHi.symm, by rw [hPpEq]; exact hTakePBeta.symm,
      hDec, hL0P, hPpEq.symm ▸ hcwsL, rfl, rfl, rfl, rfl, htolF, htolNN, hFlags13,
      hPoolM1, rfl, hQ1, hPpEq.symm ▸ hQP, ?_, hh', h0, h1q, hHdr6, hHdr7, hpHi',
      hpBeta', hFin, hCert,
      fun q₁ q₂ hq1 hq12 hq2 => unifiedL0_card_path_monotone hCert hq1 hq12 hq2⟩
    intro j
    have hget : cws.getD (4 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
      simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hget]; exact hlamVal j

/-- Thin C/ABI wrapper `bwen_l0_card_path_bytes` WP proof (`<= std3`), delegating to
`bwen_l0_card_path_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_l0_card_path_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_card_path_arena" bwenL0CardPathBytesSpec) :
    ∀ xs m Q X, bwenL0CardPathBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_path_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp bwen_l0_card_path_bytes_body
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
      exact wp_path_hdr8_init_k hmH0 fun m1 hm1 => head_wp_ret rfl (by
        obtain ⟨hL, hEq'⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
          (hdr := [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64])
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
#assert_std3 bwen_l0_card_path_arena_wp
#assert_std3 bwen_l0_card_path_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry
