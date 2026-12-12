/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Tactics

/-!
# WP Soundness Proof for `kissat_init_ptrs` (`Proofs.Internal.kissat_init_ptrs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Internal

private c0_subexpr_slice! initPtrsPrologue from kissat_init_ptrs_body at []
  cut [cont at [to_group, body 0]]
private c0_subexpr! initPtrsStores from kissat_init_ptrs_body at [to_group, body 0]
private c0_subexpr_slice! initPtrsS1 from initPtrsStores at []
  cut [cont at [to_store 12, storeSkip]]
private c0_subexpr! initPtrsRest1 from initPtrsStores at [to_store 12, storeSkip]
private c0_subexpr_slice! initPtrsS2 from initPtrsRest1 at []
  cut [cont at [to_store 12, storeSkip]]
private c0_subexpr! initPtrsS3 from initPtrsRest1 at [to_store 12, storeSkip]

private def PtrsAt140 (hp : BitVec 64) (R : Mem 64 → Prop)
    (ws : List (BitVec 64)) (m : Mem 64) : Prop :=
  ws.length = 140 ∧ (array64 (hp + 32) ws ⋆ R) m

private theorem ptrs_store_var_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {R : Mem 64 → Prop} {ws : List (BitVec 64)} {m : Mem 64}
    (idx : Nat) {off val : BitVec 64} {cont : Expr Val Cont []}
    (hm : PtrsAt140 hp R ws m)
    (hcont : ∀ m', PtrsAt140 hp R (ws.set idx val) m' → wp Γ Q X cont m')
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

private theorem ptrs_let_add_var {Γ : Env} {Q : Post []} {X : XPost}
    {a b : BitVec 64} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.add i64, (Arg.var a, Arg.var b, ())⟩ k) m := by
  sym => fstep; ftactic => exact hk

private theorem ptrs_let_add_imm {Γ : Env} {Q : Post []} {X : XPost}
    {a b : BitVec 64} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ ⟨OpCode.add i64, (Arg.var a, Arg.imm b, ())⟩ k) m :=
  ptrs_let_add_var hk

private theorem ptrs_let_shl3 {Γ : Env} {Q : Post []} {X : XPost}
    {cur x : BitVec 64} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (cur + (x <<< (3 : Nat)), ())) m) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 3, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.shl i64, (Arg.var x, Arg.var p.fst, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var cur, Arg.var p.fst, ())⟩ k) m := by
  sym => fstep; fstep; fstep; ftactic => exact hk

local macro "pav " "[" ns:num,* "]" : tactic => do
  let hmId := Lean.mkIdent `hm
  let mId := Lean.mkIdent `m
  let mut tacs : Array (Lean.TSyntax `tactic) := #[]
  for n in ns.getElems do
    tacs := tacs.push (← `(tactic| refine ptrs_let_add_var ?_))
    tacs := tacs.push (← `(tactic| refine ptrs_store_var_wp $n $hmId fun $mId $hmId => ?_))
  `(tactic| ($[$tacs]*))

private def initPtrsCur1 (hdr_addr vb mb ub : BitVec 64) : BitVec 64 :=
  let c0 := hdr_addr + 1152
  let c3 := c0 + vb + vb + vb
  let c8 := c3 + mb + mb + mb + mb + mb
  c8 + ub + ub + ub

private def initPtrsF1 (hdr_addr vb mb ub : BitVec 64)
    (ws : List (BitVec 64)) : List (BitVec 64) :=
  let c0 := hdr_addr + 1152
  let c1 := c0 + vb; let c2 := c1 + vb; let c3 := c2 + vb
  let c4 := c3 + mb; let c5 := c4 + mb; let c6 := c5 + mb; let c7 := c6 + mb; let c8 := c7 + mb
  let c9 := c8 + ub; let c10 := c9 + ub; let c11 := c10 + ub
  ((((((((((((ws.set 4 c0).set 106 c1).set 97 c2).set 5 c3).set 24 c4).set 45 c5).set
    46 c6).set 107 c7).set 96 c8).set 6 c9).set 7 c10).set 8 c11)

private def initPtrsCur2 (cur1 ub : BitVec 64) : BitVec 64 :=
  cur1 + ub + ub + ub + ub + ub + ub + ub + ub + ub + ub + ub + ub

private def initPtrsF2 (cur1 ub : BitVec 64) (ws : List (BitVec 64)) : List (BitVec 64) :=
  let d1 := cur1 + ub; let d2 := d1 + ub; let d3 := d2 + ub; let d4 := d3 + ub
  let d5 := d4 + ub; let d6 := d5 + ub; let d7 := d6 + ub; let d8 := d7 + ub
  let d9 := d8 + ub; let d10 := d9 + ub; let d11 := d10 + ub; let d12 := d11 + ub
  ((((((((((((ws.set 41 d1).set 13 d2).set 21 d3).set 22 d4).set 26 d5).set 48 d6).set
    42 d7).set 43 d8).set 44 d9).set 100 d10).set 101 d11).set 9 d12)

private def initPtrsF3 (a1 a2 a3 a4 cur2 : BitVec 64)
    (ws : List (BitVec 64)) : List (BitVec 64) :=
  let e0 := cur2 + (a1 <<< (3 : Nat))
  let e1 := e0 + a3; let e2 := e1 + a3; let e3 := e2 + a3; let e4 := e3 + a3
  let e5 := e4 + a3; let e6 := e5 + a3; let e7 := e6 + a3; let e8 := e7 + a3
  let e9 := e8 + (a4 <<< (3 : Nat))
  let e10 := e9 + 256
  let e11 := e10 + 64 + a2
  (((((((((((((ws.set 98 e0).set 47 e1).set 102 e2).set 103 e3).set 104 e4).set 105 e5).set
    23 e6).set 99 e7).set 25 e8).set 50 e9).set 113 e10).set 10 e11).set 29 a4)

private theorem initPtrs_s1_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp hdr_addr vb mb ub : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Expr Val Cont []}
    (hm : PtrsAt140 hp R ws m)
    (hcont : ∀ ws1 m1, ws1 = initPtrsF1 hdr_addr vb mb ub ws →
      PtrsAt140 hp R ws1 m1 → wp Γ Q X (cont (initPtrsCur1 hdr_addr vb mb ub)) m1) :
    wp Γ Q X (initPtrsS1 hp hdr_addr vb mb ub cont) m := by
  unfold initPtrsS1
  refine ptrs_let_add_imm ?_
  refine ptrs_store_var_wp 4 hm fun m hm => ?_
  pav [106, 97, 5, 24, 45, 46, 107, 96, 6, 7, 8]
  exact hcont _ m rfl hm

private theorem initPtrs_s2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp ub cur1 : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Expr Val Cont []}
    (hm : PtrsAt140 hp R ws m)
    (hcont : ∀ ws2 m2, ws2 = initPtrsF2 cur1 ub ws →
      PtrsAt140 hp R ws2 m2 → wp Γ Q X (cont (initPtrsCur2 cur1 ub)) m2) :
    wp Γ Q X (initPtrsS2 hp ub cur1 cont) m := by
  unfold initPtrsS2
  pav [41, 13, 21, 22, 26, 48, 42, 43, 44, 100, 101, 9]
  exact hcont _ m rfl hm

private theorem initPtrs_s3_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp a1 a2 a3 a4 cur2 : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PtrsAt140 hp R ws m)
    (hcont : ∀ ws3 m3, ws3 = initPtrsF3 a1 a2 a3 a4 cur2 ws →
      PtrsAt140 hp R ws3 m3 → Q () m3) :
    wp Γ Q X (initPtrsS3 hp a1 a2 a3 a4 cur2) m := by
  unfold initPtrsS3
  refine ptrs_let_shl3 ?_
  refine ptrs_store_var_wp 98 hm fun m hm => ?_
  pav [47, 102, 103, 104, 105, 23, 99, 25]
  refine ptrs_let_shl3 ?_
  refine ptrs_store_var_wp 50 hm fun m hm => ?_
  refine ptrs_let_add_imm ?_
  refine ptrs_store_var_wp 113 hm fun m hm => ?_
  refine ptrs_let_add_imm ?_
  refine ptrs_let_add_var ?_
  refine ptrs_store_var_wp 10 hm fun m hm => ?_
  refine ptrs_store_var_wp 29 hm fun m hm => ?_
  rw [wp_ret]; exact hcont _ m rfl hm

private theorem initPtrs_stores_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp hdr_addr a1 vb mb ub a5 a6 : BitVec 64}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PtrsAt140 hp R ws m)
    (hcont : ∀ ws1 ws2 ws3 m3,
      ws1 = initPtrsF1 hdr_addr vb mb ub ws →
      ws2 = initPtrsF2 (initPtrsCur1 hdr_addr vb mb ub) ub ws1 →
      ws3 = initPtrsF3 a1 ub a5 a6
        (initPtrsCur2 (initPtrsCur1 hdr_addr vb mb ub) ub) ws2 →
      (array64 (hp + 32) ws3 ⋆ R) m3 → Q () m3) :
    wp Γ Q X (initPtrsStores hp hdr_addr a1 vb mb ub a5 a6) m := by
  rw [initPtrsS1_eq]
  refine initPtrs_s1_wp hm fun ws1 m1 hws1 hm1 => ?_
  refine wp_congr_expr
    (e₂ := initPtrsRest1 hp a1 ub a5 a6 (initPtrsCur1 hdr_addr vb mb ub))
    (by unfold initPtrsRest1; c0_ast_rfl) ?_
  rw [initPtrsS2_eq]
  refine initPtrs_s2_wp hm1 fun ws2 m2 hws2 hm2 => ?_
  refine wp_congr_expr
    (e₂ := initPtrsS3 hp a1 ub a5 a6
      (initPtrsCur2 (initPtrsCur1 hdr_addr vb mb ub) ub))
    (by unfold initPtrsS3; c0_ast_rfl) ?_
  exact initPtrs_s3_wp hm2 fun ws3 m3 hws3 hm3 =>
    hcont ws1 ws2 ws3 m3 hws1 hws2 hws3 hm3.2

private theorem initPtrs_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {max_v : BitVec 64} {m : Mem 64}
    {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont []}
    (hmax : max_v.toNat < 2 * dimacsBound)
    (hcont : wp Γ Q X
      (cont (max_v <<< (1 : Nat))
        (BitVec.ofNat 64 (valsBytes max_v.toNat))
        (BitVec.ofNat 64 (markBytes max_v.toNat))
        (BitVec.ofNat 64 (u32FullBytes max_v.toNat))
        (BitVec.ofNat 64 (8 * max_v.toNat))
        (BitVec.ofNat 64 (fullMinDepthOf max_v.toNat))) m) :
    wp Γ Q X (initPtrsPrologue max_v cont) m := by
  have hmx : max_v.toNat < 2 * dimacsBound := hmax; unfold dimacsBound at hmx
  have hshl1 : (max_v <<< (1 : Nat)) = BitVec.ofNat 64 (2 * max_v.toNat) :=
    bv64_shl_eq 1 (by omega)
  have hvb : (max_v <<< OfNat.ofNat 1 + 7 &&& ~~~7 : BitVec 64) =
      BitVec.ofNat 64 (valsBytes max_v.toNat) := by
    change (max_v <<< (1 : Nat) + 7#64) &&& ~~~7#64 = _
    rw [hshl1]; exact bv64_align8_ofNat (by omega)
  have hmb : (max_v + 7 &&& ~~~7 : BitVec 64) = BitVec.ofNat 64 (markBytes max_v.toNat) :=
    bv64_align8_add7 (by omega)
  have hm1_eq : max_v + 1 = BitVec.ofNat 64 (max_v.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq; wnf_omega
  have hm1_shl2 : ((max_v + 1) <<< (2 : Nat)) = BitVec.ofNat 64 (4 * (max_v.toNat + 1)) := by
    rw [hm1_eq]
    have htn : (BitVec.ofNat 64 (max_v.toNat + 1)).toNat = max_v.toNat + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa only [htn] using bv64_shl_eq 2 (x := BitVec.ofNat 64 (max_v.toNat + 1))
      (by rw [htn]; omega)
  have hub : ((max_v + 1) <<< OfNat.ofNat 2 + 7 &&& ~~~7 : BitVec 64) =
      BitVec.ofNat 64 (u32FullBytes max_v.toNat) := by
    change ((max_v + 1) <<< (2 : Nat) + 7#64) &&& ~~~7#64 = _
    rw [hm1_shl2]; exact bv64_align8_ofNat (by omega)
  have hu64b : (max_v <<< OfNat.ofNat 3 : BitVec 64) = BitVec.ofNat 64 (8 * max_v.toNat) :=
    bv64_shl_eq 3 (by omega)
  unfold initPtrsPrologue
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (md, ()) m0 => m0 = m ∧ md = BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)) ?_ ?_
      · rintro _ ⟨md, ⟨⟩⟩ m0 ⟨rfl, rfl⟩
        rw [Blocks.get_here]; dsimp only; rw [hvb, hmb, hub, hu64b]
        exact hcont
      · intro _ hJ
        sym =>
          fsteps
          all_goals ftactic =>
            refine ⟨rfl, ?_⟩
            unfold fullMinDepthOf; split <;> (apply BitVec.eq_of_toNat_eq; wnf_omega)

/-- Tail-array WP soundness proof for `kissat_init_ptrs` (owns only `hp + 32 .. hp + 1152`). -/
private theorem kissat_init_ptrs_wp_gen (Γ : Env) (hd0 : FullHdr)
    (hp hdr_addr max_v : BitVec 64) (m : Mem 64) (R : Mem 64 → Prop)
    (Q : Post []) (X : XPost)
    (hmax : max_v.toNat < 2 * dimacsBound)
    (hm : (array64 (hp + 32) (hdrWords140 hd0) ⋆ R) m)
    (hQ : ∀ m', (array64 (hp + 32) (hdrWords140 (initPtrsUpd hd0 hdr_addr max_v.toNat)) ⋆ R) m' →
      Q () m') :
    Func.wp Γ kissat_init_ptrs_body (hp, hdr_addr, max_v, ()) m Q X := by
  have hmx : max_v.toNat < 2 * dimacsBound := hmax; unfold dimacsBound at hmx
  obtain ⟨ws, hws⟩ : ∃ ws, ws = hdrWords140 hd0 := ⟨_, rfl⟩
  have hm0 : PtrsAt140 hp R ws m := ⟨by rw [hws, hdrWords140_len], hws ▸ hm⟩
  have hshl1 : (max_v <<< (1 : Nat)) = BitVec.ofNat 64 (2 * max_v.toNat) :=
    bv64_shl_eq 1 (by omega)
  have hnl3' : max_v <<< (1 : Nat) <<< (3 : Nat) = BitVec.ofNat 64 (16 * max_v.toNat) := by
    rw [hshl1]
    have htn : (BitVec.ofNat 64 (2 * max_v.toNat)).toNat = 2 * max_v.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hs := bv64_shl_eq 3 (x := BitVec.ofNat 64 (2 * max_v.toNat)) (by rw [htn]; omega)
    rw [htn, show 2 ^ 3 * (2 * max_v.toNat) = 16 * max_v.toNat by omega] at hs
    exact hs
  have hmdl := fullMinDepthOf_le max_v.toNat
  have hmd3' : BitVec.ofNat 64 (fullMinDepthOf max_v.toNat) <<< (3 : Nat) =
      BitVec.ofNat 64 (8 * fullMinDepthOf max_v.toNat) := by
    have htn : (BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)).toNat =
        fullMinDepthOf max_v.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simpa only [htn] using
      bv64_shl_eq 3 (x := BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)) (by rw [htn]; omega)
  unfold Func.wp
  rw [initPtrsPrologue_eq]
  refine initPtrs_prologue_wp hmax ?_
  refine wp_congr_expr
    (e₂ := initPtrsStores hp hdr_addr (max_v <<< (1 : Nat))
      (BitVec.ofNat 64 (valsBytes max_v.toNat))
      (BitVec.ofNat 64 (markBytes max_v.toNat))
      (BitVec.ofNat 64 (u32FullBytes max_v.toNat))
      (BitVec.ofNat 64 (8 * max_v.toNat))
      (BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)))
    (by unfold initPtrsStores; c0_ast_rfl) ?_
  refine initPtrs_stores_wp hm0 fun ws1 ws2 ws3 m3 hws1 hws2 hws3 hm3 => ?_
  refine hQ m3 ((?_ : ws3 = hdrWords140 (initPtrsUpd hd0 hdr_addr max_v.toNat)) ▸ hm3)
  rw [hws3, hws2, hws1, hws]
  dsimp only [initPtrsF3, initPtrsF2, initPtrsF1, initPtrsCur2, initPtrsCur1]
  rw [hnl3', hmd3']
  dsimp [hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, initPtrsUpd]

/-- WP soundness proof for `kissat_init_ptrs`. -/
public theorem kissat_init_ptrs_wp (Γ : Env) :
    ∀ a m Q X, kissatInitPtrsSpec a m Q X → Func.wp Γ kissat_init_ptrs_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, ⟨⟩⟩ m Q X ⟨hd, R, hmax, hm, hQ⟩
  rw [hdrAt_eq_dimacs_array64] at hm
  refine kissat_init_ptrs_wp_gen Γ hd hp hdr_addr max_v m (Eq (hd.d.At hp) ⋆ R) Q X hmax
    (by framecalc) fun m' hm' => hQ m' ?_
  have hd'd : (initPtrsUpd hd hdr_addr max_v.toNat).d = hd.d := by
    unfold initPtrsUpd; dsimp only
  rw [hdrAt_eq_dimacs_array64, hd'd]
  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal
