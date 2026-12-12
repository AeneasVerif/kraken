/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Tactics

/-!
# WP Soundness Proof for `kissat_init_header` (`Proofs.Internal.kissat_init_header`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Internal
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

private c0_subexpr_slice! initHdrS1 from kissat_init_header_body at []
  cut [cont at [to_store 23, storeSkip]]
private c0_subexpr! initHdrRest1 from kissat_init_header_body at [to_store 23, storeSkip]
private c0_subexpr_slice! initHdrS2 from initHdrRest1 at []
  cut [cont at [to_store 23, storeSkip]]
private c0_subexpr! initHdrRest2 from initHdrRest1 at [to_store 23, storeSkip]
private c0_subexpr_slice! initHdrS3 from initHdrRest2 at []
  cut [cont at [to_store 23, storeSkip]]
private c0_subexpr! initHdrS4 from initHdrRest2 at [to_store 23, storeSkip]

private def HdrAt140 (hp : BitVec 64) (R : Mem 64 → Prop)
    (ws : List (BitVec 64)) (m : Mem 64) : Prop :=
  ws.length = 140 ∧ (array64 (hp + 32) ws ⋆ R) m

private theorem hdr_store_var_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {R : Mem 64 → Prop} {ws : List (BitVec 64)} {m : Mem 64}
    (idx : Nat) {off val : BitVec 64} {cont : Expr Val Cont []}
    (hm : HdrAt140 hp R ws m)
    (hcont : ∀ m', HdrAt140 hp R (ws.set idx val) m' → wp Γ Q X cont m')
    (hoff : off = BitVec.ofNat 64 (32 + 8 * idx) := by rfl)
    (hidx : decide (idx < 140) = true := by rfl) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm off, ())⟩
        fun p => Expr.store (t := i64) (Arg.var val) (Arg.var p.fst) cont) m := by
  rcases hm with ⟨hlen, hm⟩
  have hlt : idx < 140 := of_decide_eq_true hidx
  have h2k : 2000 < 2 ^ 64 := by decide
  have hibv : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (by omega : idx < 2000) h2k)]
  have h8lt : idx * 8 < 2 ^ 64 := Nat.lt_trans (by omega : idx * 8 < 2000) h2k
  have h32lt : 32 + 8 * idx < 2 ^ 64 := Nat.lt_trans (by omega : 32 + 8 * idx < 2000) h2k
  have h32lt' : 32 + idx * 8 < 2 ^ 64 := Nat.lt_trans (by omega : 32 + idx * 8 < 2000) h2k
  have hmul8 : ((BitVec.ofNat 64 idx) * 8#64).toNat / 8 = idx := by
    rw [BitVec.toNat_mul, hibv]
    change (idx * 8) % 2 ^ 64 / 8 = idx
    rw [Nat.mod_eq_of_lt h8lt]; omega
  have haddr : hp + off = (hp + 32) + (BitVec.ofNat 64 idx) * 8#64 := by
    have ho : off = 32 + (BitVec.ofNat 64 idx) * 8#64 := by
      subst hoff; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, hibv]
      change (32 + 8 * idx) % 2 ^ 64 = (32 + (idx * 8) % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt h32lt, Nat.mod_eq_of_lt h8lt, Nat.mod_eq_of_lt h32lt']; omega
    rw [ho, ← BitVec.add_assoc]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
  change wp Γ Q X (Expr.store (Arg.var (t := i64) val) (Arg.var (t := i64) (hp + off)) cont) m
  rw [haddr]
  have hibv_lt : (BitVec.ofNat 64 idx).toNat < ws.length := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' ws' hws' _ hm'
      rw [hmul8] at hws'
      rw [hws'] at hm'
      exact hcont m' ⟨List.length_set.trans hlen, hm'⟩

private theorem hdr_store_imm_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {R : Mem 64 → Prop} {ws : List (BitVec 64)} {m : Mem 64}
    (idx : Nat) {off val : BitVec 64} {cont : Expr Val Cont []}
    (hm : HdrAt140 hp R ws m)
    (hcont : ∀ m', HdrAt140 hp R (ws.set idx val) m' → wp Γ Q X cont m')
    (hoff : off = BitVec.ofNat 64 (32 + 8 * idx) := by rfl)
    (hidx : decide (idx < 140) = true := by rfl) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm off, ())⟩
        fun p => Expr.store (t := i64) (Arg.imm val) (Arg.var p.fst) cont) m :=
  hdr_store_var_wp idx hm hcont hoff hidx

private def initHdrF1 (mv max_v fuel : BitVec 64) (ws : List (BitVec 64)) : List (BitVec 64) :=
  (((((((((((((((((((((((ws.set 92 max_v).set 93 mv).set 94 (max_v - mv)).set 95 0).set
    53 0).set 2 0).set 3 1).set 54 0).set 55 0).set 56 4294967295).set
    57 0).set 58 0).set 59 0).set 60 0).set 61 0).set 14 0).set 15 0).set
    16 0).set 17 fuel).set 18 4294967295).set 62 0).set 63 0).set 64 0)

private def initHdrF2 (ws : List (BitVec 64)) : List (BitVec 64) :=
  (((((((((((((((((((((((ws.set 19 0).set 20 0).set 27 0).set
    28 4607182418800017408).set 30 0).set 31 0).set 32 1024).set
    33 1048576).set 34 1024).set 35 1).set 36 1).set 37 0).set 38 0).set
    39 0).set 40 0).set 65 0).set 66 0).set 67 0).set 68 1000).set
    69 0).set 70 0).set 71 0).set 72 4294967295)

private def initHdrF3 (mv : BitVec 64) (ws : List (BitVec 64)) : List (BitVec 64) :=
  (((((((((((((((((((((((ws.set 73 4294967295).set 74 4294967295).set 75 0).set
    76 0).set 77 0).set 78 0).set 79 1000).set 80 0).set 81 1000).set
    82 0).set 83 2).set 84 6).set 85 0).set 86 1).set 87 0).set
    88 4607182418800017408).set 89 0).set 90 4607182418800017408).set 91 0).set 110 0).set
    114 (11400714819323198485 ^^^ (mv + 1))).set 115 100).set 116 0)

private def initHdrF4 (ws : List (BitVec 64)) : List (BitVec 64) :=
  (((((((((((((((((((((((ws.set 117 0).set 118 2000).set 119 0).set 120 5000).set
    121 0).set 122 0).set 123 0).set 124 0).set 125 0).set 126 0).set
    127 0).set 128 0).set 129 0).set 130 0).set 131 0).set 132 0).set
    133 0).set 134 0).set 135 0).set 136 0).set 137 0).set 138 0).set 139 0)

local macro "hsi " "[" ns:num,* "]" : tactic => do
  let hmId := Lean.mkIdent `hm
  let mId := Lean.mkIdent `m
  let mut tacs : Array (Lean.TSyntax `tactic) := #[]
  for n in ns.getElems do
    tacs := tacs.push (← `(tactic| refine hdr_store_imm_wp $n $hmId fun $mId $hmId => ?_))
  `(tactic| ($[$tacs]*))

local macro "hsv " n:num : tactic => do
  let hmId := Lean.mkIdent `hm
  let mId := Lean.mkIdent `m
  `(tactic| refine hdr_store_var_wp $n $hmId fun $mId $hmId => ?_)

private theorem initHdr_s1_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp mv max_v fuel : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont []} (hm : HdrAt140 hp R ws m)
    (hcont : ∀ ws1 m1, ws1 = initHdrF1 mv max_v fuel ws →
      HdrAt140 hp R ws1 m1 → wp Γ Q X cont m1) :
    wp Γ Q X (initHdrS1 hp mv max_v fuel cont) m := by
  unfold initHdrS1
  hsv 92; hsv 93
  sym => fstep; ftactic => (
    hsv 94
    hsi [95, 53, 2, 3, 54, 55, 56, 57, 58, 59, 60, 61, 14, 15, 16]
    hsv 17
    hsi [18, 62, 63, 64]
    exact hcont _ m rfl hm)

private theorem initHdr_s2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont []} (hm : HdrAt140 hp R ws m)
    (hcont : ∀ ws2 m2, ws2 = initHdrF2 ws →
      HdrAt140 hp R ws2 m2 → wp Γ Q X cont m2) :
    wp Γ Q X (initHdrS2 hp cont) m := by
  unfold initHdrS2
  hsi [19, 20, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 65, 66, 67, 68, 69, 70, 71, 72]
  exact hcont _ m rfl hm

private theorem hdr_xor_store_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {R : Mem 64 → Prop} {ws : List (BitVec 64)} {m : Mem 64}
    (idx : Nat) {off mv c1 c2 : BitVec 64} {cont : Expr Val Cont []}
    (hm : HdrAt140 hp R ws m)
    (hcont : ∀ m', HdrAt140 hp R (ws.set idx (c2 ^^^ (mv + c1))) m' → wp Γ Q X cont m')
    (hoff : off = BitVec.ofNat 64 (32 + 8 * idx) := by rfl)
    (hidx : decide (idx < 140) = true := by rfl) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var mv, Arg.imm c1, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.xor i64, (Arg.imm c2, Arg.var p.fst, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm off, ())⟩ fun p_1 =>
            Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst) cont) m := by
  sym =>
    fstep; fstep
    ftactic => exact hdr_store_var_wp idx hm hcont hoff hidx

private theorem initHdr_s3_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp mv : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont []} (hm : HdrAt140 hp R ws m)
    (hcont : ∀ ws3 m3, ws3 = initHdrF3 mv ws →
      HdrAt140 hp R ws3 m3 → wp Γ Q X cont m3) :
    wp Γ Q X (initHdrS3 hp mv cont) m := by
  unfold initHdrS3
  hsi [73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 110]
  refine hdr_xor_store_wp 114 hm fun m hm => ?_
  hsi [115, 116]
  exact hcont _ m rfl hm

private theorem initHdr_s4_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HdrAt140 hp R ws m)
    (hcont : ∀ ws4 m4, ws4 = initHdrF4 ws → HdrAt140 hp R ws4 m4 → Q () m4) :
    wp Γ Q X (initHdrS4 hp) m := by
  unfold initHdrS4
  hsi [117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
       129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]
  rw [wp_ret]; exact hcont _ m rfl hm

/-- Tail-array WP soundness proof for `kissat_init_header` (owns only `hp + 32 .. hp + 1152`). -/
private theorem kissat_init_header_wp_gen (Γ : Env) (hd0 : FullHdr)
    (hp mv max_v fuel : BitVec 64) (m : Mem 64) (R : Mem 64 → Prop)
    (Q : Post []) (X : XPost)
    (hm : (array64 (hp + 32) (hdrWords140 hd0) ⋆ R) m)
    (hQ : ∀ m', (array64 (hp + 32) (hdrWords140 (initHeaderUpd hd0 mv max_v fuel)) ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_init_header_body (hp, mv, max_v, fuel, ()) m Q X := by
  obtain ⟨ws0, hws0⟩ : ∃ ws0, ws0 = hdrWords140 hd0 := ⟨_, rfl⟩
  have hm0 : HdrAt140 hp R ws0 m := ⟨by rw [hws0, hdrWords140_len], hws0 ▸ hm⟩
  unfold Func.wp
  rw [initHdrS1_eq]
  refine initHdr_s1_wp hm0 fun ws1 m1 hws1 hm1 => ?_
  refine wp_congr_expr (e₂ := initHdrRest1 hp mv) (by unfold initHdrRest1; c0_ast_rfl) ?_
  rw [initHdrS2_eq]
  refine initHdr_s2_wp hm1 fun ws2 m2 hws2 hm2 => ?_
  refine wp_congr_expr (e₂ := initHdrRest2 hp mv) (by unfold initHdrRest2; c0_ast_rfl) ?_
  rw [initHdrS3_eq]
  refine initHdr_s3_wp hm2 fun ws3 m3 hws3 hm3 => ?_
  refine wp_congr_expr (e₂ := initHdrS4 hp) (by unfold initHdrS4; c0_ast_rfl) ?_
  refine initHdr_s4_wp hm3 fun ws4 m4 hws4 hm4 => ?_
  refine hQ m4 ((?_ : ws4 = hdrWords140 (initHeaderUpd hd0 mv max_v fuel)) ▸ hm4.2)
  rw [hws4, hws3, hws2, hws1, hws0]
  dsimp [initHdrF4, initHdrF3, initHdrF2, initHdrF1,
    hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, initHeaderUpd]

/-- WP soundness proof for `kissat_init_header`. -/
public theorem kissat_init_header_wp (Γ : Env) :
    ∀ a m Q X, kissatInitHeaderSpec a m Q X →
      Func.wp Γ kissat_init_header_body a m Q X := by
  rintro ⟨hp, mv, max_v, fuel, ⟨⟩⟩ m Q X ⟨hd, R, hm, hQ⟩
  rw [hdrAt_eq_dimacs_array64] at hm
  refine kissat_init_header_wp_gen Γ hd hp mv max_v fuel m (Eq (hd.d.At hp) ⋆ R) Q X
    (by framecalc) fun m' hm' => hQ m' ?_
  have hd'd : (initHeaderUpd hd mv max_v fuel).d = hd.d := rfl
  rw [hdrAt_eq_dimacs_array64, hd'd]
  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal
