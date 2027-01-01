/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveArenaTailComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveBytes
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.SolveArenaComp`: Arena Completeness WP (`bwen_l0_card_solve_arena_comp_wp`)

Proves `bwen_l0_card_solve_arena_comp_wp` against `bwenL0CardSolveArenaCompSpec` (`M = 1`, BOTH
`.atMost K` & `.exact K`, unconditional `rc = 1#64` + `BwenL0CardBytesWitness` under
`BwenL0CardCompletePre`, `<= std3`, zero `sorry`, zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_len24_elim list_len8_elim
  nat_le_pow64_of_pow60)

/-! ## 0. Zero-Bloat Local Arithmetic, Separation, & 2-Slice Helpers -/

private theorem list_take1_drop_eq {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    (xs.drop k).take 1 = [xs.getD k d] := by
  have hk1 : 1 ≤ (xs.drop k).length := by rw [List.length_drop]; exact Nat.sub_pos_of_lt hk
  apply List.ext_getElem (by rw [List.length_take_of_le hk1]; rfl)
  intro i hi1 hi2
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi2)
  subst hi0
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem toNat_mod8_of_and7 (b : BitVec 64) (h : (b &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have h1 : b.toNat &&& 7 = 0 := by
    have := congrArg BitVec.toNat h; rw [BitVec.toNat_and] at this; exact this
  rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.and_two_pow_sub_one_eq_mod]; exact h1

private theorem and7_eq_zero_of_mod8_nat {x : BitVec 64} (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; exact h

private theorem ult_false_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) : a.ult b = false := by
  rw [BitVec.ult_eq_decide]; exact decide_eq_false (Nat.not_lt.mpr h)

private theorem bv64_bne_false_of_eq {a b : BitVec 64} (h : a = b) : (a != b) = false := by
  rw [h]; simp only [bne, beq_self_eq_true, Bool.not_true]

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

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

private theorem sep_slab_cfg_pack
    (Ppb Plam Pwarm PcfgH Phdr Pphi Ppbeta Pprob Pst Pw2n Pbc Ptc Prc Pcj Pg Pcur Pstk Ptail R :
      Mem 64 → Prop) :
    (Ppb ⋆ (Plam ⋆ Pwarm ⋆ PcfgH) ⋆
      (Phdr ⋆ Pphi ⋆ Ppbeta ⋆ Pprob ⋆ Pst ⋆ Pw2n ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pcj ⋆ Pg ⋆ Pcur ⋆ Pstk ⋆
        Ptail) ⋆ R) =
    (Ppb ⋆ Pprob ⋆ Plam ⋆ Phdr ⋆ Pst ⋆ Pphi ⋆ Ppbeta ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pw2n ⋆ Pcj ⋆ Pg ⋆
      Pcur ⋆ Pstk ⋆ Pwarm ⋆ (PcfgH ⋆ Ptail ⋆ R)) := by fperm

private theorem sep_slab_cfg_unpack
    (Ppb Plam Phdr Pphi Ppbeta Pprob Pst Pw2n Pbc Ptc Prc Pcj Pg Pcur Pstk Pwarm PcfgH Ptail R :
      Mem 64 → Prop) :
    (Ppb ⋆ Plam ⋆ Phdr ⋆ Pphi ⋆ Ppbeta ⋆ Pprob ⋆ Pst ⋆ Pw2n ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pcj ⋆ Pg ⋆
      Pcur ⋆ Pstk ⋆ Pwarm ⋆ (PcfgH ⋆ Ptail ⋆ R)) =
    (Ppb ⋆ (Plam ⋆ Pwarm ⋆ PcfgH) ⋆
      (Phdr ⋆ Pphi ⋆ Ppbeta ⋆ Pprob ⋆ Pst ⋆ Pw2n ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pcj ⋆ Pg ⋆ Pcur ⋆ Pstk ⋆
        Ptail) ⋆ R) := by fperm

private theorem sep_sa_hdr0 {P C H W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ (H ⋆ W) ⋆ R) m) : (H ⋆ (P ⋆ C ⋆ W ⋆ R)) m :=
  (by fperm : (P ⋆ C ⋆ (H ⋆ W) ⋆ R) = (H ⋆ (P ⋆ C ⋆ W ⋆ R))) ▸ h

private theorem sep_sa_parse1 {H P C T W R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (P ⋆ C ⋆ (T ⋆ W) ⋆ R)) m) : (P ⋆ T ⋆ (H ⋆ C ⋆ W ⋆ R)) m :=
  (by fperm : (H ⋆ (P ⋆ C ⋆ (T ⋆ W) ⋆ R)) = (P ⋆ T ⋆ (H ⋆ C ⋆ W ⋆ R))) ▸ h

private theorem sep_sa_m1_prob {P S H C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ S ⋆ (H ⋆ C ⋆ W ⋆ R)) m) : (S ⋆ (P ⋆ C ⋆ H ⋆ W ⋆ R)) m :=
  (by fperm : (P ⋆ S ⋆ (H ⋆ C ⋆ W ⋆ R)) = (S ⋆ (P ⋆ C ⋆ H ⋆ W ⋆ R))) ▸ h

private theorem sep_sa_m1_cfg {P S H C0 C1 W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ S ⋆ (H ⋆ (C0 ⋆ C1) ⋆ W ⋆ R)) m) : (C0 ⋆ (P ⋆ C1 ⋆ H ⋆ S ⋆ W ⋆ R)) m :=
  (by fperm : (P ⋆ S ⋆ (H ⋆ (C0 ⋆ C1) ⋆ W ⋆ R)) = (C0 ⋆ (P ⋆ C1 ⋆ H ⋆ S ⋆ W ⋆ R))) ▸ h

private theorem sep_sa_m1_after {P S H C W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ S ⋆ (H ⋆ C ⋆ W ⋆ R)) m) : (P ⋆ C ⋆ H ⋆ S ⋆ W ⋆ R) m :=
  (by fperm : (P ⋆ S ⋆ (H ⋆ C ⋆ W ⋆ R)) = (P ⋆ C ⋆ H ⋆ S ⋆ W ⋆ R)) ▸ h

private theorem sep_sa_rejoin_cur {P C H T W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ C ⋆ H ⋆ T ⋆ W ⋆ R) m) : (P ⋆ C ⋆ (H ⋆ T ⋆ W) ⋆ R) m :=
  (by fperm : (P ⋆ C ⋆ H ⋆ T ⋆ W ⋆ R) = (P ⋆ C ⋆ (H ⋆ T ⋆ W) ⋆ R)) ▸ h

private theorem sep_sa_cfg_cell {P C0 C1 C2 H T W R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (C0 ⋆ (C1 ⋆ C2)) ⋆ H ⋆ T ⋆ W ⋆ R) m) :
    (C0 ⋆ (P ⋆ C1 ⋆ C2 ⋆ H ⋆ T ⋆ W ⋆ R)) m :=
  (by fperm : (P ⋆ (C0 ⋆ (C1 ⋆ C2)) ⋆ H ⋆ T ⋆ W ⋆ R) = (C0 ⋆ (P ⋆ C1 ⋆ C2 ⋆ H ⋆ T ⋆ W ⋆ R))) ▸ h

private theorem sep_sa_cfg3 {A B C D : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ D))) = (B ⋆ D ⋆ (A ⋆ C)) := by fperm

private theorem sep_sa_cell3 {A B C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by fperm

private c0_subexpr_slice! saPrefixSlice from bwen_l0_card_solve_arena_body at []
  cut [k at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_jnz 3, jnzF,
    to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr_slice! saWorkSlabSlice from saBeforeWorkSub at []
  cut [k at [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1]]

private theorem sa_decomp_1 (probPtr plen cfgPtr clen workPtr wlen : Val i64) :
    bwen_l0_card_solve_arena_body Val Cont (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) =
      saPrefixSlice probPtr plen cfgPtr clen workPtr wlen
        (fun a104 a192 nBV pBV tol flags kBV poolMBV hasWarm exactCard maxNodes =>
          saBeforeWorkSub probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV
            poolMBV hasWarm exactCard maxNodes) := rfl

private theorem sa_decomp_2 (probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV : Val i64)
    (tol : Val f64) (flags kBV poolMBV : Val i64) (hasWarm exactCard : Val Ty.bool)
    (maxNodes : Val i64) :
    saBeforeWorkSub probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV poolMBV
        hasWarm exactCard maxNodes =
      saWorkSlabSlice cfgPtr clen workPtr wlen a104 a192 nBV pBV poolMBV hasWarm
        (fun warmCntBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk =>
          saParse2Sub probPtr plen cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard
            maxNodes warmCntBV lam0Ptr pPHi pPBeta probPtrW stPtr w2n bC tC rC cj g cur stk) := rfl

/-- Generic byte-level arena completeness precondition parameterized by `DfsCoreCallOk`,
shared verbatim between S3-B strong-convexity completeness and CR-3 relaxed completeness! -/
@[expose] public def BwenL0CardArenaGenPre (Γ : Env) (probBytes cfgBytes : List UInt8)
    (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p),
    bytes64 pws = probBytes ∧ bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧ L0CardValidProb P lam0 ∧
    let tolBit := cws.getD 0 0#64
    let maxNodesBit := cws.getD 1 0#64
    let flagsBit := cws.getD 2 0#64
    let kBit := cws.getD 3 0#64
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧ ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then cws.length = 4 + P.p
     else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
       warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    bwenL0CardWorkBytes P.n P.p 1 0 ≤ workLen ∧ workLen % 8 = 0 ∧
    (∀ maxNodes : BitVec 64, maxNodes.toNat = l0CardEffMaxNodes maxNodesBit →
      DfsCoreCallOk Γ tolBit maxNodes flagsBit kBit P lam0)

private theorem genPre_buf_bounds {Γ : Env} {pBs cBs : List UInt8} {wLen : Nat}
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wLen) :
    168 ≤ wLen ∧ wLen % 8 = 0 ∧ 32 ≤ cBs.length ∧ cBs.length % 8 = 0 := by
  rcases hPre with ⟨pws, cws, P, lam0, _, hcwsB, _, hL0P,
    _, _, _, _, _, hPreShape, _, hwGeNeed, hwMod8, _⟩
  have hw168 : 168 ≤ wLen :=
    Nat.le_trans (work_bytes_ge_168 P.hn.1 P.hn.2 P.hp.1 hL0P.2.2.1) hwGeNeed
  have hc4 : 4 ≤ cws.length := by
    cases h : ((cws.getD 2 0#64 &&& 4#64) == 0#64)
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hPreShape
      obtain ⟨_, _, _, hl⟩ := hPreShape
      rw [hl]; exact Nat.le_trans (by decide : 4 ≤ 5) (Nat.le_trans (Nat.le_add_right 5 P.p)
        (Nat.le_add_right _ _))
    · simp only [h, ↓reduceIte] at hPreShape
      rw [hPreShape]; exact Nat.le_add_right 4 P.p
  have hc8 : cBs.length = 8 * cws.length := by rw [← hcwsB, bytes64_length_eq]
  exact ⟨hw168, hwMod8, by rw [hc8]; exact Nat.mul_le_mul_left 8 hc4,
    by rw [hc8]; exact Nat.mul_mod_right 8 cws.length⟩

private theorem genPre_hdr_facts {Γ : Env} {pBs cBs : List UInt8} {wLen : Nat}
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wLen) :
    ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb),
      bytes64 pws = pBs ∧ bytes64 cws = cBs ∧ decodeProbWords pws = some P ∧
      f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
      (cws.getD 2 0#64 &&& 8#64) = 0#64 ∧
      ((cws.getD 2 0#64 >>> 8) &&& 255#64) = 1#64 ∧
      (cws.getD 3 0#64).toNat ≤ P.p := by
  rcases hPre with ⟨pws, cws, P, _, hPws, hcwsB, hdecP, _,
    htolF, htolNN, hFlagsPath0, hPoolM1Nat, hKLe, _, _, _, _, _⟩
  exact ⟨pws, cws, P, hPws, hcwsB, hdecP, htolF, htolNN, hFlagsPath0,
    BitVec.eq_of_toNat_eq hPoolM1Nat, hKLe⟩

/-! ## 1. Slice 2: `sa_work_slab_comp_wp` (Work-Bytes, Warm Config, & Slab Split) -/

private theorem sa_work_slab_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV poolMBV maxNodes :
      BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBs : List UInt8} {pws cws hdrCur tmpP : List (BitVec 64)}
    {P : UnifiedProb} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hPws : bytes64 pws = pBs) (hcwsB : bytes64 cws = cBs) (hdecP : decodeProbWords pws = some P)
    (hnBV : nBV.toNat = P.n) (hpBV : pBV.toNat = P.p)
    (hPoolM1 : poolMBV = 1#64)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hcwsGet0 : cws.getD 0 0#64 = tol) (hcwsGet2 : cws.getD 2 0#64 = flags)
    (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (hmnEq : maxNodes.toNat = l0CardEffMaxNodes (cws.getD 1 0#64))
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length)
    (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saBeforeWorkSub probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags
      kBV poolMBV hasWarm exactCard maxNodes) m1 := by
  subst ha104 ha192 hPoolM1
  rcases hPre with ⟨pws', cws2, P', lam0, hPws', hcwsB', hdecP', hL0P,
    htolF', htolNN', hFlagsPath0', hPoolM1Nat', hKLe', hPreShape, hlamVal, hwGeNeed, _, hDfsAll⟩
  have hpEq : pws = pws' := bytes64_inj (hPws.trans hPws'.symm); rcases hpEq with rfl
  have hPEq : P = P' := Option.some.inj (hdecP.symm.trans hdecP'); rcases hPEq with rfl
  have hcEq : cws = cws2 := bytes64_inj (hcwsB.trans hcwsB'.symm); rcases hcEq with rfl
  rw [hcwsGet0] at htolF' htolNN'
  rw [hcwsGet2] at hFlagsPath0' hPoolM1Nat' hPreShape
  rw [hcwsGet3] at hKLe'
  have hPoolM1Bv : ((flags >>> 8) &&& 255#64) = 1#64 := BitVec.eq_of_toNat_eq hPoolM1Nat'
  have hn1 : 1 ≤ P.n := P.hn.1; have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hp1 : 1 ≤ P.p := P.hp.1; have hpM : P.p ≤ l0CardMaxP := hL0P.2.2.1
  have hNeedPos : 0 < bwenL0CardWorkBytes P.n P.p 1 0 :=
    Nat.lt_of_lt_of_le (by decide) (work_bytes_ge_168 hn1 hnM hp1 hpM)
  have hNeedLt64 : bwenL0CardWorkBytes P.n P.p 1 0 < 2 ^ 64 :=
    Nat.lt_trans (bwenL0CardWorkBytes_lt hnM hpM (by unfold l0CardMaxP; decide)) (by decide)
  have hNeedToNat :
      (BitVec.ofNat 64 (bwenL0CardWorkBytes nBV.toNat pBV.toNat (1#64).toNat (0#64).toNat)).toNat =
      bwenL0CardWorkBytes P.n P.p 1 0 := by
    rw [hnBV, hpBV, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt64]
  have hNeedNe0 : BitVec.ofNat 64
      (bwenL0CardWorkBytes nBV.toNat pBV.toNat (1#64).toNat (0#64).toNat) ≠ 0#64 := fun h0 => by
    have h1 := congrArg BitVec.toNat h0; rw [hNeedToNat] at h1
    exact Nat.ne_of_gt hNeedPos h1
  have hNeedLeW : (BitVec.ofNat 64
      (bwenL0CardWorkBytes nBV.toNat pBV.toNat (1#64).toNat (0#64).toNat)).toNat ≤ wlen.toNat := by
    rw [hNeedToNat, ← hwLen]; exact hwGeNeed
  have hDfsOk : DfsCoreCallOk Γ tol maxNodes flags kBV P lam0 := by
    rw [← hcwsGet0, ← hcwsGet2, ← hcwsGet3]; exact hDfsAll maxNodes hmnEq
  have hcwsLen8 : 8 * cws.length = clen.toNat := by
    have := congrArg List.length hcwsB; rw [bytes64_length_eq] at this; exact this.trans hcLen
  have hp8Lt : P.p * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpM) (by decide)
  have h32p8Lt : 32 + P.p * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 32) (by decide)
  have h8_4p : 8 * (4 + P.p) = 32 + P.p * 8 := by rw [Nat.mul_add 8 4 P.p, Nat.mul_comm 8 P.p]
  have hp8Addr : cfgPtr + 32#64 + BitVec.ofNat 64 (8 * P.p) = cfgPtr + 32#64 + pBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hpBV, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mul_comm 8 P.p, Nat.mod_eq_of_lt hp8Lt]
  rw [sa_decomp_2]
  unfold saWorkSlabSlice
  refine head_wp_call (vs := (nBV, pBV, 1#64, 0#64, ())) rfl
    (hWork (nBV, pBV, 1#64, 0#64, ()) m1 _ X ?_)
  unfold bwenL0CardWorkBytesSpec; dsimp only
  fsteps_straight
  refine wp_jnz_f (beq_false_of_ne hNeedNe0) ?_
  fsteps_straight
  refine wp_jnz_f (ult_false_of_le hNeedLeW) ?_
  fsteps_straight
  refine wp_join_same (ts := [i64])
    (fun (warmCntBV, ()) =>
      if hasWarm then
        cws.getD (4 + P.p) 0#64 = warmCntBV ∧ warmCntBV.toNat ≤ 1 ∧
        cws.length = 5 + P.p + warmCntBV.toNat * P.p
      else cws.length = 4 + P.p)
    (fun _ (warmCntBV, ()) hcwsShape => ?_) (fun J hJ => ?_)
  · let wBsCur := bytes64 hdrCur ++ bytes64 tmpP ++ wBs.drop 168
    obtain ⟨hwCurL, _, hEqW⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      hhdrL htmpL hwGe168 hw60
    have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m1 := by
      dsimp only [wBsCur]; rw [hEqW]; exact sep_sa_rejoin_cur hm1
    have hwNoWrapCur : workPtr.toNat + wBsCur.length < 2 ^ 64 := hwCurL.symm ▸ hwNoWrap
    have hwGeNeedCur : bwenL0CardWorkBytes P.n P.p 1 0 ≤ wBsCur.length := hwCurL.symm ▸ hwGeNeed
    have hwMod8Cur : wBsCur.length % 8 = 0 := hwCurL.symm ▸ hwMod8
    have hw60Cur : wBsCur.length < 2 ^ 60 := hwCurL.symm ▸ hw60
    let stride := bwenAlign8 P.p
    let oPHi := bwenOutHdrBytes; let oPBeta := oPHi + 8; let oProb := oPBeta + P.p * 8
    let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
    let oBCand := oW2n + 2 * P.n * 8; let oTCand := oBCand + P.p * 8
    let oRCand := oTCand + P.n * 8; let oCj := oRCand + P.n * 8
    let oG := oCj + P.p * 8; let oCur := oG + P.p * 8
    let oStk := oCur + stride; let oEnd := oStk + (P.p + 2) * stride
    have hcwsGe4p : 4 + P.p ≤ cws.length := by
      cases hasWarm
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape; exact Nat.le_of_eq hcwsShape.symm
      · simp only [↓reduceIte] at hcwsShape
        rw [hcwsShape.2.2]
        exact Nat.le_trans (Nat.add_le_add_right (by decide : 4 ≤ 5) P.p) (Nat.le_add_right _ _)
    have hcwsLt64 : 8 * cws.length ≤ 2 ^ 64 := by
      rw [hcwsLen8, ← hcLen]; exact nat_le_pow64_of_pow60 hc60
    have hcBsLen : cBs.length = 8 * cws.length := by rw [← hcwsB, bytes64_length_eq]
    have hLamPtrNe0 : cfgPtr + 32#64 ≠ 0#64 :=
      bv64_add_ne_zero_of_no_wrap (off := 32) (len := cBs.length) (by decide)
        (by
          rw [hcBsLen]
          exact Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_right 4 P.p) hcwsGe4p))
        hcNoWrap
    have hProbPtrNe0 : workPtr + BitVec.ofNat 64 oProb ≠ 0#64 :=
      bv64_add_ne_zero_of_no_wrap (off := oProb)
        (Nat.lt_of_lt_of_le (by decide : 0 < bwenOutHdrBytes)
          (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_add_right _ _)))
        (Nat.le_trans (work_bytes_gt_oProb hn1 hnM hp1 hpM) hwGeNeedCur) hwNoWrapCur
    let lam0Ws := (cws.drop 4).take P.p
    let warmBetaWs := cws.drop (5 + P.p)
    have h4LeC : 4 ≤ cws.length := Nat.le_trans (Nat.le_add_right 4 P.p) hcwsGe4p
    have hpLeDrop4 : P.p ≤ (cws.drop 4).length := by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le' hcwsGe4p
    have hlam0L : lam0Ws.length = P.p := List.length_take_of_le hpLeDrop4
    have hlam0Val : ∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j :=
      fun j => by
        have hget : lam0Ws.getD j.val 0#64 = cws.getD (4 + j.val) 0#64 := by
          simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
            j.isLt, ↓reduceIte]
        rw [hget]; exact hlamVal j
    have hWarmCfg : hasWarm = true →
        warmCntBV.toNat ≤ 1 ∧ warmBetaWs.length = warmCntBV.toNat * P.p := fun hw => by
      simp only [hw, ↓reduceIte] at hcwsShape
      exact ⟨hcwsShape.2.1, by
        dsimp only [warmBetaWs]; rw [List.length_drop, hcwsShape.2.2, Nat.add_sub_cancel_left]⟩
    have hCfgSplit : bytes cfgPtr cBs =
        (array64 (cfgPtr + 32#64) lam0Ws ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          (array64 cfgPtr (cws.take 4) ⋆
            (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + P.p) 0#64]
             else emp))) := by
      rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcwsLt64,
        array64_split_at cfgPtr cws 4 h4LeC]
      have h32 : BitVec.ofNat 64 (8 * 4) = 32#64 := rfl
      rw [h32, array64_split_at (cfgPtr + 32#64) (cws.drop 4) P.p hpLeDrop4,
        List.drop_drop, hp8Addr]
      cases hasWarm
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape ⊢
        have hNil : cws.drop (4 + P.p) = [] := by
          apply List.eq_nil_of_length_eq_zero; rw [List.length_drop, hcwsShape, Nat.sub_self]
        rw [hNil, array64_nil, sep_emp, sep_emp, sep_comm]
      · simp only [↓reduceIte] at hcwsShape ⊢
        have h4pLt : 4 + P.p < cws.length := by
          rw [hcwsShape.2.2]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 4 < 5) P.p)
            (Nat.le_add_right _ _)
        have h1D : 1 ≤ (cws.drop (4 + P.p)).length := by
          rw [List.length_drop]; exact Nat.sub_pos_of_lt h4pLt
        rw [array64_split_at (cfgPtr + 32#64 + pBV * 8#64) (cws.drop (4 + P.p)) 1 h1D,
          List.drop_drop, list_take1_drop_eq cws 0#64 h4pLt,
          show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
          show 4 + P.p + 1 = 5 + P.p from Nat.add_right_comm 4 P.p 1]
        exact sep_sa_cfg3
    obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
      hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, _,
      hSlabSplit, hSlabRejoin⟩ :=
      l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 0)
        hn1 hnM hp1 hpM (by decide) (Or.inl ⟨rfl, by unfold l0CardMaxM; decide⟩)
        hwGeNeedCur hw60Cur hwMod8Cur
    obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, rfl⟩ := list_len8_elim hdrW hhL
    obtain ⟨sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13, sw14,
      sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23, rfl⟩ := list_len24_elim stW hstL
    fsteps_straight
    have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (nBV := nBV) (pBV := pBV)
      (slotsBV := 1#64) (by rw [hnBV]; exact hnM) (by rw [hpBV]; exact hpM)
      (by unfold l0CardMaxP; decide)
    rw [hnBV, hpBV, show (1#64 : BitVec 64).toNat = 1 from rfl] at hOffEqs
    simp only [Nat.one_mul] at hOffEqs
    let RcfgTail : Mem 64 → Prop :=
      array64 cfgPtr (cws.take 4) ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + P.p) 0#64]
         else emp) ⋆
        bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
    have hm0Pack : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        array64 (workPtr + BitVec.ofNat 64 oSt) [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8,
          sw9, sw10, sw11, sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22,
          sw23] ⋆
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
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame RcfgTail) m1 := by
      unfold OpaqueFrame; dsimp only [RcfgTail]
      rw [hSlabSplit, hCfgSplit] at hmCur
      dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
        oEnd, stride] at hmCur ⊢
      simp only [Nat.one_mul] at hmCur
      exact sep_slab_cfg_pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ▸ hmCur
    have hCallP2 := sa_parse2_comp_wp (X := X) (maxNodes := maxNodes) (warmCntBV := warmCntBV)
      hParse hValC hPrimal hPoolIns hDfsOk hpLen hp60 hpNoWrap hProbPtrNe0 hLamPtrNe0 hPws hdecP
      hL0P hpBV hExactEq hKLe' hlam0L hlam0Val htolF' htolNN' hWarmCfg hpHiL hpBetaL hpL hw2L hbcL
      htcL hrcL hcjL hgL hcurL hstkL hm0Pack
      (fun hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk' m2
          hh' hpHi' hpBeta' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk' hm2
          h0 h1F h2F h3F h6 h7 hFin hInv => by
        obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
          hSlabRejoin hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
            hh' hpHi' hpBeta' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk'
        refine hQ wBs' m2 (hL'.trans hwCurL) ?_ ?_
        · unfold OpaqueFrame at hm2; dsimp only [RcfgTail] at hm2
          rw [hEq', hCfgSplit]
          dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur,
            oStk, oEnd, stride] at hm2 ⊢
          simp only [Nat.one_mul]
          exact sep_slab_cfg_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ▸ hm2
        · refine ⟨pws, cws, hdr', pHi', pBeta', P, lam0, tol, cws.getD 1 0#64, flags, kBV,
            1, 1, hPws, hcwsB, hTakeH.symm, hTakePHi.symm, hTakePBeta.symm, hdecP, hL0P,
            hcwsGet0, rfl, hcwsGet2, hcwsGet3, htolF', htolNN', hFlagsPath0',
            by rw [hPoolM1Bv]; rfl, by decide, by unfold l0CardMaxM; decide, hKLe', ?_, hlamVal,
            hh', h0, h1F, h2F, h3F, h6, h7, hpHi', hpBeta', by decide, by decide, hFin, hInv⟩
          cases hasWarm
          · have hf0 : ((flags &&& 4#64) == 0#64) = true := by
              have : ((flags &&& 4#64) != 0#64) = false := hHasWarmEq.symm
              simpa [bne] using this
            simp only [hf0, ↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape
            exact hcwsShape
          · have hf1 : ((flags &&& 4#64) == 0#64) = false := by
              have : ((flags &&& 4#64) != 0#64) = true := hHasWarmEq.symm
              simpa [bne] using this
            simp only [hf1, Bool.false_eq_true, ↓reduceIte]
            simp only [↓reduceIte] at hcwsShape
            exact ⟨warmCntBV.toNat, by rw [hcwsShape.1]; simp, hcwsShape.2.1, hcwsShape.2.2⟩)
    refine wp_p12_congr
      (f := saParse2Sub probPtr plen cfgPtr workPtr pBV tol flags kBV 1#64 hasWarm exactCard
        maxNodes warmCntBV (cfgPtr + 32#64)) hOffEqs hCallP2
  · cases hasWarm
    · have hf0 : ((flags &&& 4#64) == 0#64) = true := by
        have : ((flags &&& 4#64) != 0#64) = false := hHasWarmEq.symm; simpa [bne] using this
      simp only [hf0, ↓reduceIte] at hPreShape
      have hclEq : clen = 32#64 + pBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
          show (8#64 : BitVec 64).toNat = 8 from rfl, hpBV, Nat.mod_eq_of_lt hp8Lt,
          Nat.mod_eq_of_lt h32p8Lt, ← h8_4p, ← hPreShape, hcwsLen8]
      fsteps_straight
      refine wp_jnz_f rfl ?_
      fsteps_straight
      refine wp_jnz_f (bv64_bne_false_of_eq hclEq) ?_
      fsteps_straight
      exact hJ (0#64, ()) (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hPreShape)
    · have hf1 : ((flags &&& 4#64) == 0#64) = false := by
        have : ((flags &&& 4#64) != 0#64) = true := hHasWarmEq.symm; simpa [bne] using this
      simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hPreShape
      obtain ⟨warmCnt, hwcGet, hwcLe1, hwcLen⟩ := hPreShape
      have h40p8Lt : 32 + P.p * 8 + 8 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 32) 8) (by decide)
      have h8_5p : 8 * (5 + P.p) = 32 + P.p * 8 + 8 := by
        rw [Nat.mul_add 8 5 P.p, Nat.mul_comm 8 P.p, Nat.add_right_comm]
      have hcwsGe5p : 5 + P.p ≤ cws.length := by rw [hwcLen]; exact Nat.le_add_right _ _
      have h4pLt : 4 + P.p < cws.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 4 < 5) P.p) hcwsGe5p
      have h1D : 1 ≤ (cws.drop (4 + P.p)).length := by
        rw [List.length_drop]; exact Nat.sub_pos_of_lt h4pLt
      have hGe40 : (32#64 + pBV * 8#64 + 8#64).toNat ≤ clen.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
          show (32#64 : BitVec 64).toNat = 32 from rfl,
          show (8#64 : BitVec 64).toNat = 8 from rfl, hpBV,
          Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, Nat.mod_eq_of_lt h40p8Lt,
          ← h8_5p, ← hcwsLen8]
        exact Nat.mul_le_mul_left 8 hcwsGe5p
      have hcws8Le : 8 * cws.length ≤ 2 ^ 64 := by
        rw [hcwsLen8, ← hcLen]; exact nat_le_pow64_of_pow60 hc60
      have hCfgCell : bytes cfgPtr cBs =
          (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + P.p) 0#64) ⋆
            (array64 cfgPtr (cws.take (4 + P.p)) ⋆
             array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + P.p))) (cws.drop (5 + P.p)))) := by
        rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcws8Le,
          array64_split_at cfgPtr cws (4 + P.p) (Nat.le_of_lt h4pLt),
          array64_split_at (cfgPtr + BitVec.ofNat 64 (8 * (4 + P.p)))
            (cws.drop (4 + P.p)) 1 h1D, List.drop_drop]
        have hA1 : cfgPtr + BitVec.ofNat 64 (8 * (4 + P.p)) =
            cfgPtr + (32#64 + pBV * 8#64) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (32#64 : BitVec 64).toNat = 32 from rfl,
            show (8#64 : BitVec 64).toNat = 8 from rfl, hpBV,
            Nat.mod_eq_of_lt hp8Lt, h8_4p, Nat.mod_eq_of_lt h32p8Lt]
        have hA2 : cfgPtr + BitVec.ofNat 64 (8 * (4 + P.p)) + BitVec.ofNat 64 (8 * 1) =
            cfgPtr + BitVec.ofNat 64 (8 * (5 + P.p)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            h8_4p, h8_5p, Nat.mod_eq_of_lt h32p8Lt,
            Nat.mod_eq_of_lt (by decide : 8 * 1 < 2 ^ 64), Nat.mod_eq_of_lt h40p8Lt]
        rw [list_take1_drop_eq cws 0#64 h4pLt, hA2, hA1,
          show 4 + P.p + 1 = 5 + P.p from Nat.add_right_comm 4 P.p 1,
          array64_cons, array64_nil, sep_emp]
        exact sep_sa_cell3
      have hmCell : (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + P.p) 0#64) ⋆
          (bytes probPtr pBs ⋆ array64 cfgPtr (cws.take (4 + P.p)) ⋆
            array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + P.p))) (cws.drop (5 + P.p)) ⋆
            array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
            bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m1 := by
        rw [hCfgCell] at hm1; exact sep_sa_cfg_cell hm1
      have hwcToNat : (cws.getD (4 + P.p) 0#64).toNat = warmCnt := by
        rw [hwcGet, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hwcLe1 (by decide))]
      have hclEq : clen = 32#64 + pBV * 8#64 + 8#64 +
          cws.getD (4 + P.p) 0#64 * pBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq
        have hmul : warmCnt * P.p ≤ 1 * l0CardMaxP := Nat.mul_le_mul hwcLe1 hpM
        have hmulLt : warmCnt * P.p < 2 ^ 64 :=
          Nat.lt_of_le_of_lt hmul (by unfold l0CardMaxP; decide)
        have hmul8Lt : warmCnt * P.p * 8 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hmul) (by unfold l0CardMaxP; decide)
        have hTotLt : 32 + P.p * 8 + 8 + warmCnt * P.p * 8 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add
            (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 32) 8)
            (Nat.mul_le_mul_right 8 hmul)) (by unfold l0CardMaxP; decide)
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
          BitVec.toNat_mul, BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
          show (8#64 : BitVec 64).toNat = 8 from rfl, hpBV, hwcToNat,
          Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, Nat.mod_eq_of_lt h40p8Lt,
          Nat.mod_eq_of_lt hmulLt, Nat.mod_eq_of_lt hmul8Lt, Nat.mod_eq_of_lt hTotLt,
          ← h8_5p, Nat.mul_comm (warmCnt * P.p) 8, ← Nat.mul_add, ← hwcLen, hcwsLen8]
      fsteps_straight
      refine wp_jnz_t rfl ?_
      fsteps_straight
      refine wp_jnz_f (ult_false_of_le hGe40) ?_
      fsteps_straight
      refine head_wp_load (addr := cfgPtr + (32#64 + pBV * 8#64) + 0#64 * 8#64) rfl
        (loadVal_rd_u64_cell hmCell) ?_
      fsteps_straight
      refine wp_join0_same False (fun _ h => False.elim h) (fun _ _ => ?_)
      fsteps_straight
      refine wp_jnz_f (ult_false_of_le (hwcToNat.symm ▸ hwcLe1)) ?_
      fsteps_straight
      refine wp_jnz_f (bv64_bne_false_of_eq hclEq) ?_
      fsteps_straight
      exact hJ (cws.getD (4 + P.p) 0#64, ())
        (by simp only [↓reduceIte]; exact ⟨trivial, hwcToNat.symm ▸ hwcLe1, hwcToNat.symm ▸ hwcLen⟩)

/-! ## 2. Slice 1: `sa_prefix_comp_wp` (Header Init, Temp Parse, & Config Guards) -/

private theorem sa_prefix_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val f64 → Val i64 → Val i64 → Val i64 →
      Val Ty.bool → Val Ty.bool → Val i64 → Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length)
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hk : ∀ (ps1 : BwenProbStruct) (pws cws : List (BitVec 64)) (P : UnifiedProb)
      (maxNodes : BitVec 64) (m1 : Mem 64),
      let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let kBV := cws.getD 3 0#64
      wBs.length % 8 = 0 → 168 ≤ wBs.length →
      bytes64 pws = pBs → bytes64 cws = cBs → decodeProbWords pws = some P →
      ps1.n.toNat = P.n → ps1.p.toNat = P.p →
      ((flags >>> 8) &&& 255#64) = 1#64 →
      maxNodes.toNat = l0CardEffMaxNodes (cws.getD 1 0#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
          0#64, 0#64, 0#64] ⋆
        array64 (workPtr + 64#64) ps1.toWords ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 →
      wp Γ Q X (k 104#64 192#64 ps1.n ps1.p tol flags kBV 1#64
        ((flags &&& 4#64) != 0#64) ((flags &&& 1#64) != 0#64) maxNodes) m1) :
    wp Γ Q X (saPrefixSlice probPtr plen cfgPtr clen workPtr wlen k) mem := by
  obtain ⟨hwGe168, hwMod8, hcGe32, hcMod8⟩ := genPre_buf_bounds hPre
  obtain ⟨pws, cws, P, hPws, hcwsB, hdecP, htolF, htolNN, hFlagsPath0, hPoolM1, hKLe⟩ :=
    genPre_hdr_facts hPre
  have hwGe64 : 64 ≤ wBs.length := Nat.le_trans (by decide : 64 ≤ 168) hwGe168
  have hwAnd7 : (wlen &&& 7#64) = 0#64 := and7_eq_zero_of_mod8_nat (hwLen.symm ▸ hwMod8)
  have hcAnd7 : (clen &&& 7#64) = 0#64 := and7_eq_zero_of_mod8_nat (hcLen.symm ▸ hcMod8)
  have hpMod8 : (plen &&& 7#64) = 0#64 := by
    have hL : pBs.length = 8 * pws.length := by rw [← hPws, bytes64_length_eq]
    exact and7_eq_zero_of_mod8_nat (by rw [hpLen, hL]; exact Nat.mul_mod_right 8 pws.length)
  have hTmpNe0 : workPtr + 64#64 ≠ 0#64 :=
    bv64_add_ne_zero_of_no_wrap (off := 64) (by decide) hwGe64 hwNoWrap
  unfold saPrefixSlice
  fsteps_straight
  refine wp_jnz_f (ult_false_of_le (hwLen.symm ▸ hwGe64)) ?_
  fsteps_straight
  refine wp_jnz_f (bv64_bne_false_of_eq hwAnd7) ?_
  fsteps_straight
  obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ Rh0) mem := by
    dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_sa_hdr0 hm
  refine wp_hdr8_init_k hmH0 fun m0 hm0 => ?_
  fsteps_straight
  refine wp_jnz_f (ult_false_of_le (hcLen.symm ▸ hcGe32)) ?_
  fsteps_straight
  refine wp_jnz_f (bv64_bne_false_of_eq hcAnd7) ?_
  fsteps_straight
  have h168 : (64#64 + ((104#64 + 7#64) &&& ~~~7#64) : BitVec 64) = 168#64 := by decide
  refine wp_jnz_f (by
    change wlen.ult (64#64 + ((104#64 + 7#64) &&& ~~~7#64)) = false
    rw [h168]; exact ult_false_of_le (hwLen.symm ▸ hwGe168)) ?_
  fsteps_straight
  obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ := split_work_tmp_prob (workPtr := workPtr) hwGe168 hw60
  obtain ⟨cws', _, _, hcwsB', hCfgHdr⟩ := split_cfg_hdr4 (cfgPtr := cfgPtr) hcGe32 hcMod8 hc60
  have hcwsEq : cws' = cws := bytes64_inj (hcwsB'.trans hcwsB.symm)
  rw [hcwsEq] at hCfgHdr
  have hmParse1 :
      (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
        (array64 workPtr initHdr ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
    dsimp only [Rh0, initHdr] at hm0 ⊢; rw [hTmpSplit] at hm0; exact sep_sa_parse1 hm0
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
      ⟨pBs, bwenProbStruct_ofWords tmpProb0, _,
        by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords tmpProb0 htmpL]; exact hmParse1,
        hpLen, hp60, fun okP1 ps1 m1 hm1 hokP1Comp hokP1 => ?_⟩)
  have hokP1T : okP1 = true := hokP1Comp hTmpNe0 hpMod8 ⟨pws, P, hPws, hdecP⟩
  subst hokP1T
  unfold BwenProbMem at hm1
  obtain ⟨_, pws1, pb1, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
  have hpws1Eq : pws1 = pws := bytes64_inj (hPws1.trans hPws.symm)
  subst hpws1Eq
  have hVal1 : ValidatedProb ps1 pb1 P :=
    Solver.SolveEntry.validatedProb_of_parsed_decode hLay1 hdecP (by rw [hPws1]; exact hpNoWrap)
  have hn1Eq : ps1.n.toNat = P.n := hVal1.1
  have hp1Eq : ps1.p.toNat = P.p := hVal1.2.1
  have hm1Prob : (array64 (workPtr + 64#64) ps1.toWords ⋆
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ array64 workPtr initHdr ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m1 := sep_sa_m1_prob hm1
  have hm1Cfg : (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64,
      cws.getD 3 0#64] ⋆
      (bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
        array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m1 := by
    rw [hCfgHdr] at hm1; exact sep_sa_m1_cfg hm1
  fsteps_straight
  refine wp_jnz_t rfl ?_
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
  refine wp_join0_same False (fun _ h => False.elim h) (fun _ _ => ?_)
  fsteps_straight
  refine wp_jnz_t (bne_iff_ne.mpr ((f64IsFinite_iff_expMask _).mp htolF)) ?_
  fsteps_straight
  refine wp_jnz_t ((fcmpLeaf_ge_zero_iff htolF).mpr htolNN) ?_
  fsteps_straight
  refine wp_jnz_f (bv64_bne_false_of_eq hFlagsPath0) ?_
  fsteps_straight
  refine wp_jnz_f (by
    change (((cws.getD 2 0#64 >>> 8) &&& 255#64) == 0#64) = false
    rw [hPoolM1]; decide) ?_
  fsteps_straight
  refine wp_jnz_f (by
    change (64#64 : BitVec 64).ult ((cws.getD 2 0#64 >>> 8) &&& 255#64) = false
    rw [hPoolM1]; decide) ?_
  fsteps_straight
  refine wp_jnz_f (ult_false_of_le (hp1Eq.symm ▸ hKLe)) ?_
  fsteps_straight
  have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 := sep_sa_m1_after hm1
  refine wp_join_same (ts := [i64])
    (fun (mn, ()) => mn.toNat = l0CardEffMaxNodes (cws.getD 1 0#64))
    (fun _ (mn, ()) hmnEq => by
      change wp Γ Q X (k ((104#64 + 7#64) &&& ~~~7#64) ((192#64 + 7#64) &&& ~~~7#64) ps1.n ps1.p
        (cws.getD 0 0#64) (cws.getD 2 0#64) (cws.getD 3 0#64)
        ((cws.getD 2 0#64 >>> 8) &&& 255#64)
        ((cws.getD 2 0#64 &&& 4#64) != 0#64) ((cws.getD 2 0#64 &&& 1#64) != 0#64) mn) m1
      have h104 : ((104#64 + 7#64) &&& ~~~7#64 : BitVec 64) = 104#64 := by decide
      have h192 : ((192#64 + 7#64) &&& ~~~7#64 : BitVec 64) = 192#64 := by decide
      rw [h104, h192, hPoolM1]
      exact hk ps1 pws1 cws P mn m1 hwMod8 hwGe168 hPws1 hcwsB hdecP hn1Eq hp1Eq
        hPoolM1 hmnEq hmAfter)
    (fun J hJ => by
      fsteps_straight
      refine wp_jnz_split (fun h0B => ?_) (fun hneB => ?_)
      · fsteps_straight
        have h0 : cws.getD 1 0#64 = 0#64 := beq_iff_eq.mp h0B
        exact hJ (65536#64, ())
          (by simp only [l0CardEffMaxNodes, l0CardDefNodes, h0, ↓reduceIte]; rfl)
      · fsteps_straight
        have hne : cws.getD 1 0#64 ≠ 0#64 := beq_eq_false_iff_ne.mp hneB
        exact hJ (cws.getD 1 0#64, ()) (by simp only [l0CardEffMaxNodes, hne, ↓reduceIte]))

/-! ## 3. Generic Arena Completeness WP (`bwen_l0_card_solve_arena_gen_wp`) & S3-B Wrapper -/

/-- **Generic Arena Completeness WP (`bwen_l0_card_solve_arena_gen_wp`, `<= std3`):**
Proves BOTH soundness (`rc = 1#64 → BwenL0CardBytesWitness`) AND guaranteed completeness
(`BwenL0CardArenaGenPre Γ pBs cBs wBs.length → rc = 1#64`), shared verbatim by S3-B & CR-3! -/
public theorem bwen_l0_card_solve_arena_gen_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
      wBs'.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wBs') →
      (BwenL0CardArenaGenPre Γ pBs cBs wBs.length → rc = 1#64) →
      Q (rc, ()) m') :
    Func.wp Γ bwen_l0_card_solve_arena_body (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())
      mem Q X := by
  by_cases hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length
  · unfold Func.wp
    rw [sa_decomp_1]
    refine sa_prefix_comp_wp hParse hpLen hcLen hwLen hp60 hc60 hw60 hpNoWrap hwNoWrap hPre hm
      fun ps1 pws cws P maxNodes m1 hwMod8 hwGe168 hPws hcwsB hdecP hn1Eq hp1Eq
        _ hmnEq hm1 => ?_
    exact sa_work_slab_comp_wp hParse hWork hValC hPrimal hPoolIns rfl rfl
      hpLen.symm hcLen.symm hwLen.symm hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap
      hwMod8 hwGe168 hPws hcwsB hdecP hn1Eq hp1Eq rfl rfl rfl rfl rfl rfl hmnEq hPre rfl rfl hm1
      fun wOut m' hL' hm' hWit =>
        hQ 1#64 wOut m' hL' (Or.inr rfl) hm' (fun _ => hWit) (fun _ => rfl)
  · exact bwen_l0_card_solve_arena_wp Γ hParse hWork hVal hPrimal hPoolIns hDfs
      (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) mem Q X
      ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
        fun rc wBs' m' hL h01 hm' hWit => hQ rc wBs' m' hL h01 hm' hWit (fun h => absurd h hPre)⟩

/-- **Master Arena Completeness WP (`bwen_l0_card_solve_arena_comp_wp`, `<= std3`):**
Proves BOTH soundness (`rc = 1#64 → BwenL0CardBytesWitness`) AND guaranteed completeness
(`BwenL0CardCompletePre pBs cBs wBs.length → rc = 1#64`) for `bwen_l0_card_solve_arena`! -/
public theorem bwen_l0_card_solve_arena_comp_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hDfsC : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreCompSpec) :
    ∀ xs m Q X, bwenL0CardSolveArenaCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
      hpNoWrap, hcNoWrap, hwNoWrap, hQ⟩
  refine bwen_l0_card_solve_arena_gen_wp Γ hParse hWork hVal hValC hPrimal hPoolIns hDfs
    hm hpLen hcLen hwLen hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap
    fun rc wBs' m' hL h01 hm' hWit hGen =>
      hQ rc wBs' m' hL h01 hm' hWit fun hComp => hGen ?_
  rcases hComp with ⟨pws, cws, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
    hPws, hcwsB, hdecP, hL0P, hReg, htolF, htolNN, hFlagsPath0, hPoolM1Nat, hKLe,
    hPreShape, hlamVal, hwGeNeed, hwMod8, hTreeBd, hFloor, hEffIt, hFeasBox, hFeasCard⟩
  exact ⟨pws, cws, P, lam0, hPws, hcwsB, hdecP, hL0P, htolF, htolNN, hFlagsPath0, hPoolM1Nat,
    hKLe, hPreShape, hlamVal, hwGeNeed, hwMod8, fun maxNodes hmnEq =>
      fun probPtrW lam0Ptr stPtr ps2 pb2 lam0Ws st0 sb0 R' m0 Q' X' hm0 hValP hL0P' hStM hStK
          hKLe' hPlenLe hWf0 hlam0L hlamVal' htolF' htolNN' hFin0 hValid0 hPost =>
        hDfsC (probPtrW, lam0Ptr, stPtr, cws.getD 0 0#64, maxNodes, cws.getD 2 0#64, ()) m0 Q' X'
          ⟨ps2, pb2, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
            lam0Ws, st0, sb0, R', hm0, hValP, hL0P', hReg, hStM, hKLe', hPlenLe, hWf0,
            hlam0L, hlamVal', htolF', htolNN', hFin0, hValid0,
            by rw [hStK, hmnEq]; exact hTreeBd, hFloor, hEffIt, hFeasBox,
            by rw [hStK]; exact hFeasCard, hPost⟩⟩

#assert_std3 bwen_l0_card_solve_arena_gen_wp
#assert_std3 bwen_l0_card_solve_arena_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaComp
