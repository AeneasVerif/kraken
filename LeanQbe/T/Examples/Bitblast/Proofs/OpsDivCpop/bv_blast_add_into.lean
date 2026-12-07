/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_add_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_add_into` (`Proofs.OpsDivCpop.bv_blast_add_into`)

Proves `bv_blast_add_into_wp` (`bvBlastAddIntoSpec.Le (Func.wp Γ bv_blast_add_into_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

attribute [local framecalc] bvHdrMem_eq_bytes

section

private theorem ofNat_1_32 : (1 : BitVec 32) = 1#32 := rfl

private theorem bv_add_oom_ret_false_wp {Γ : Env} {h : Val i64} {a_off b_off out_off w : Val i32}
    {Q : Post [Ty.bool]} {X : XPost} {hdr hdr_prev hdr' : BVHdrState} {g g_prev g' : Aig}
    {aw' : List (BitVec 64)} {ht' lp1 litsPool : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {j stepGates : Nat}
    (ho : hdr.oom = 0#32)
    (hf_prev : hdr.AigFrame hdr_prev)
    (hg_prev : g ≤ g_prev)
    (hsz_prev : g_prev.nodes.size + stepGates ≤ g.nodes.size + 9 * w.toNat)
    (hf' : hdr.AigFrame hdr')
    (hg' : g ≤ g')
    (hsz' : g'.nodes.size ≤ g.nodes.size + 9 * w.toNat)
    (hinv' : AigInv hdr' g' aw' ht')
    (hlen1 : lp1.length = litsPool.length)
    (hagree1 : ∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p →
      lp1.getD p 0#32 = litsPool.getD p 0#32)
    (hjw : j ≤ w.toNat)
    (hoom' : hdr'.oom ≠ 0#32)
    (hnofit : g_prev.A + 1 + g_prev.nodes.size + stepGates ≤ hdr_prev.aig_cap.toNat →
      g_prev.nodes.size + stepGates ≤ bvMaxGates → False)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp1 ⋆ R) m')
    (hpost : ∀ ret hdr'' g'' aw'' ht'' lp'' m'',
      hdr.AigFrame hdr'' → g ≤ g'' → g''.nodes.size ≤ g.nodes.size + 9 * w.toNat →
      AigInv hdr'' g'' aw'' ht'' → lp''.length = litsPool.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        lp''.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 → hdr''.oom ≠ 0#32) → (ret = true ↔ hdr''.oom = 0#32) →
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr''.oom = 0#32) →
      (ret = true →
        SliceLitsWf hdr'' lp'' out_off.toNat w.toNat ∧
        ∀ ρ, sliceVal g'' ρ lp'' out_off.toNat w.toNat =
          sliceVal g ρ litsPool a_off.toNat w.toNat +
            sliceVal g ρ litsPool b_off.toNat w.toNat) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aw'' ⋆
        array (t := i32) hdr''.ht_ptr ht'' ⋆ array (t := i32) hdr''.lits_ptr lp'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'') :
    wp Γ Q X (Expr.ret (Arg.imm (t := Ty.bool) false, ())) m' := by
  c0_hfast_nogrp
  exact hpost false hdr' g' aw' ht' lp1 m' hf' hg' hsz' hinv' hlen1
    (fun p hp => hagree1 p (by
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (by omega)))
    (fun hne => absurd ho hne)
    ⟨fun htf => absurd htf (by decide), fun hz => absurd hz hoom'⟩
    (fun _ _ _ _ _ _ ha hb => by
      exfalso
      apply hnofit
      · have hA : g.A = g_prev.A := hg_prev.1
        rw [hf_prev.aig_cap, ← hA]; omega
      · omega)
    (fun htf => absurd htf (by decide)) hm'

private abbrev addCarryStepExpr (h : Val i64) (w a_lit b_lit s0_lit carry_lit j_bv : Val i32)
    (loopJ : Cont [i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun Js_1 => Blocks.cons
      (fun p : Tup Val [i32] =>
        Expr.let_ (op2 (OpCode.add i32) (Arg.var j_bv) (Arg.imm 1#32)) fun p_27 =>
        Expr.jump loopJ (Arg.var p.fst, Arg.var p_27.fst, ()))
      Blocks.nil)
    (fun Js_1 =>
      Expr.let_ (op2 (OpCode.add i32) (Arg.var j_bv) (Arg.imm 1#32)) fun p_27 =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
        (Arg.var p_27.fst) (Arg.var w)) fun p_28 =>
      Expr.jnz (Arg.var p_28.fst)
        (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "bv_mk_and"
          (Arg.var h, Arg.var s0_lit, Arg.var carry_lit, ()) fun p_29 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p_30 =>
          Expr.load i32 (Arg.var p_30.fst) fun ld =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
            (Arg.var ld) (Arg.imm 0#32)) fun p_31 =>
          Expr.jnz (Arg.var p_31.fst) (Expr.ret (Arg.imm (t := Ty.bool) false, ()))
            (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "bv_mk_and"
              (Arg.var h, Arg.var a_lit, Arg.var b_lit, ()) fun p_32 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p_33 =>
              Expr.load i32 (Arg.var p_33.fst) fun ld =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                (Arg.var ld) (Arg.imm 0#32)) fun p_34 =>
              Expr.jnz (Arg.var p_34.fst) (Expr.ret (Arg.imm (t := Ty.bool) false, ()))
                (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "bv_aig_or"
                  (Arg.var h, Arg.var p_29.fst, Arg.var p_32.fst, ()) fun p_35 =>
                  Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p =>
                  Expr.load i32 (Arg.var p.fst) fun ld =>
                  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                    (Arg.var ld) (Arg.imm 0#32)) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm (t := Ty.bool) false, ()))
                    (Expr.jump Js_1.fst (Arg.var p_35.fst, ())))))
        (Expr.jump Js_1.fst (Arg.var carry_lit, ())))

private abbrev addLoopExpr (h : Val i64) (a_off b_off out_off w : Val i32) (ld : Val i64) :
    Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun Js => Blocks.cons
      (fun p_7 : Tup Val [i32, i32] =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ult i32 Ty.bool (by decide))
          (Arg.var p_7.snd.fst) (Arg.var w)) fun p_8 =>
        Expr.jnz (Arg.var p_8.fst)
          (Expr.let_ (op2 (OpCode.add i32) (Arg.var a_off) (Arg.var p_7.snd.fst)) fun p_9 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_9.fst)) fun p_10 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_10.fst) (Arg.imm 4#64)) fun p_11 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p_11.fst)) fun p_12 =>
          Expr.load i32 (Arg.var p_12.fst) fun ld_1 =>
          Expr.let_ (op2 (OpCode.add i32) (Arg.var b_off) (Arg.var p_7.snd.fst)) fun p_13 =>
          Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_13.fst)) fun p_14 =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_14.fst) (Arg.imm 4#64)) fun p_15 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p_15.fst)) fun p_16 =>
          Expr.load i32 (Arg.var p_16.fst) fun ld_2 =>
          Expr.call (as := [i64, i32, i32]) (bs := [i32]) "bv_aig_xor"
            (Arg.var h, Arg.var ld_1, Arg.var ld_2, ()) fun p_17 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p_18 =>
          Expr.load i32 (Arg.var p_18.fst) fun ld_3 =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
            (Arg.var ld_3) (Arg.imm 0#32)) fun p_19 =>
          Expr.jnz (Arg.var p_19.fst) (Expr.ret (Arg.imm (t := Ty.bool) false, ()))
            (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "bv_aig_xor"
              (Arg.var h, Arg.var p_17.fst, Arg.var p_7.fst, ()) fun p_20 =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var h) (Arg.imm 120#64)) fun p_21 =>
            Expr.load i32 (Arg.var p_21.fst) fun ld_4 =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
              (Arg.var ld_4) (Arg.imm 0#32)) fun p_22 =>
            Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm (t := Ty.bool) false, ()))
              (Expr.let_ (op2 (OpCode.add i32) (Arg.var out_off) (Arg.var p_7.snd.fst)) fun p_23 =>
              Expr.let_ (op1 (OpCode.zext 32 64) (Arg.var p_23.fst)) fun p_24 =>
              Expr.let_ (op2 (OpCode.mul i64) (Arg.var p_24.fst) (Arg.imm 4#64)) fun p_25 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p_25.fst)) fun p_26 =>
              Expr.store (Arg.var p_20.fst) (Arg.var p_26.fst)
                (addCarryStepExpr h w ld_1 ld_2 p_17.fst p_7.fst p_7.snd.fst Js.fst))))
          (Expr.ret (Arg.imm (t := Ty.bool) true, ())))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0#32, Arg.imm 0#32, ()))

private theorem bv_add_carry_step_wp (Γ : Env)
    (hΓ_and : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hΓ_or : Γ.Has "bv_aig_or" bvAigOrSpec)
    {h : Val i64} {a_off b_off out_off w a_lit b_lit s0 carry : BitVec 32} {j : Nat}
    {hdr hdr3 : BVHdrState} {g g3 : Aig}
    {aw3 : List (BitVec 64)} {ht3 lp2 litsPool : List (BitVec 32)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [Ty.bool]} {X : XPost}
    {loopJ : Cont [i32, i32]}
    (ho : hdr.oom = 0#32)
    (hjlt : j < w.toNat) (_hw32 : w.toNat < 2 ^ 32)
    (hf3 : hdr.AigFrame hdr3) (hg3 : g ≤ g3) (hsz3 : g3.nodes.size ≤ g.nodes.size + 9 * j + 6)
    (hinv3 : AigInv hdr3 g3 aw3 ht3) (ho3 : hdr3.oom = 0#32)
    (hlen2 : lp2.length = litsPool.length)
    (hagree2 : ∀ p, p < out_off.toNat ∨ out_off.toNat + (j + 1) ≤ p →
      lp2.getD p 0#32 = litsPool.getD p 0#32)
    (ha_wf3 : (a_lit >>> 1).toNat < hdr3.aig_len.toNat)
    (hb_wf3 : (b_lit >>> 1).toNat < hdr3.aig_len.toNat)
    (hs0_wf3 : (s0 >>> 1).toNat < hdr3.aig_len.toNat)
    (hc_wf3 : (carry >>> 1).toNat < hdr3.aig_len.toNat)
    (ha_eval : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec a_lit) =
      (sliceVal g ρ litsPool a_off.toNat w.toNat).getLsbD j)
    (hb_eval : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec b_lit) =
      (sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD j)
    (hs0_eval : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec s0) =
      ((sliceVal g ρ litsPool a_off.toNat w.toNat).getLsbD j ^^
        (sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD j))
    (hc_eval : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec carry) =
      BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
        (sliceVal g ρ litsPool b_off.toNat w.toNat) false)
    (hm3 : (bvHdrMem h hdr3 ⋆ array64 hdr3.aig_ptr aw3 ⋆
      array (t := i32) hdr3.ht_ptr ht3 ⋆ array (t := i32) hdr3.lits_ptr lp2 ⋆ R) m3)
    (hpost : ∀ ret hdr'' g'' aw'' ht'' lp'' m'',
      hdr.AigFrame hdr'' → g ≤ g'' → g''.nodes.size ≤ g.nodes.size + 9 * w.toNat →
      AigInv hdr'' g'' aw'' ht'' → lp''.length = litsPool.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        lp''.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 → hdr''.oom ≠ 0#32) → (ret = true ↔ hdr''.oom = 0#32) →
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr''.oom = 0#32) →
      (ret = true →
        SliceLitsWf hdr'' lp'' out_off.toNat w.toNat ∧
        ∀ ρ, sliceVal g'' ρ lp'' out_off.toNat w.toNat =
          sliceVal g ρ litsPool a_off.toNat w.toNat +
            sliceVal g ρ litsPool b_off.toNat w.toNat) →
      (bvHdrMem h hdr'' ⋆ array64 hdr''.aig_ptr aw'' ⋆
        array (t := i32) hdr''.ht_ptr ht'' ⋆ array (t := i32) hdr''.lits_ptr lp'' ⋆ R) m'' →
      Q (ret, ⟨⟩) m'')
    (hnext : ∀ (nextCarry : Val i32) hdr' g' aw' ht' m',
      hdr.AigFrame hdr' → g3 ≤ g' → g'.nodes.size ≤ g.nodes.size + 9 * (j + 1) →
      AigInv hdr' g' aw' ht' → hdr'.oom = 0#32 →
      (j + 1 < w.toNat → (nextCarry >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ, g'.evalLit ρ (UInt32.ofBitVec nextCarry) =
          BitVec.carry (j + 1) (sliceVal g ρ litsPool a_off.toNat w.toNat)
            (sliceVal g ρ litsPool b_off.toNat w.toNat) false) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp2 ⋆ R) m' →
      loopJ (nextCarry, BitVec.ofNat 32 (j + 1), ()) m') :
    wp Γ Q X (addCarryStepExpr h w a_lit b_lit s0 carry (BitVec.ofNat 32 j) loopJ) m3 := by
  let InvN : BitVec 32 → Mem 64 → Prop := fun nc ml =>
    ∃ hdr' g' aw' ht', hdr.AigFrame hdr' ∧ g3 ≤ g' ∧ g'.nodes.size ≤ g.nodes.size + 9 * (j + 1) ∧
      AigInv hdr' g' aw' ht' ∧ hdr'.oom = 0#32 ∧
      (j + 1 < w.toNat → (nc >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ, g'.evalLit ρ (UInt32.ofBitVec nc) =
          BitVec.carry (j + 1) (sliceVal g ρ litsPool a_off.toNat w.toNat)
            (sliceVal g ρ litsPool b_off.toNat w.toNat) false) ∧
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp2 ⋆ R) ml
  dsimp only [addCarryStepExpr]
  have hjn : (BitVec.ofNat 32 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj1 : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hjn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj1n : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply wp_join_state1 (fun st : BitVec 32 => st) InvN
  · intro _ st ml ⟨hdr', g', aw', ht', hf', hg', hsz', hinv', ho', hnc', hml⟩
    c0_hfast_nogrp
    rw [hj1]
    exact hnext st hdr' g' aw' ht' ml hf' hg' hsz' hinv' ho' hnc' hml
  · intro J1 hJ1
    by_cases hlt1 : j + 1 < w.toNat
    · c0_hfast_nogrp
      · refine aigBinOom_wp Γ hΓ_and hinv3 ho3 hs0_wf3 hc_wf3 hm3 ?_ ?_
        · intro hdr4 g4 aw4 ht4 m4 hf34 hg34 hsz34 hinv4 hoom4 hnofit hm4
          exact bv_add_oom_ret_false_wp ho hf3 hg3 (by omega) (hf3.trans hf34)
            (Aig.extends_trans hg3 hg34) (by omega) hinv4 hlen2 hagree2 (by omega)
            hoom4 hnofit hm4 hpost
        · intro cs hdr4 g4 aw4 ht4 m4 hf34 hg34 hsz34 hinv4 ho4 hcs_wf hcs_eval hm4
          have hf4 := hf3.trans hf34
          have hg4 := Aig.extends_trans hg3 hg34
          have haig34 : hdr3.aig_len.toNat ≤ hdr4.aig_len.toNat := by
            have hA := hg34.1; have hs := hg34.2.1; rw [hinv3.aig_len_eq, hinv4.aig_len_eq, hA]
            omega
          refine aigBinOom_wp Γ hΓ_and hinv4 ho4 (Nat.lt_of_lt_of_le ha_wf3 haig34)
            (Nat.lt_of_lt_of_le hb_wf3 haig34) hm4 ?_ ?_
          · intro hdr5 g5 aw5 ht5 m5 hf45 hg45 hsz45 hinv5 hoom5 hnofit hm5
            exact bv_add_oom_ret_false_wp ho hf4 hg4 (by omega) (hf4.trans hf45)
              (Aig.extends_trans hg4 hg45) (by omega) hinv5 hlen2 hagree2 (by omega)
              hoom5 hnofit hm5 hpost
          · intro ab hdr5 g5 aw5 ht5 m5 hf45 hg45 hsz45 hinv5 ho5 hab_wf hab_eval hm5
            have hf5 := hf4.trans hf45
            have hg5 := Aig.extends_trans hg4 hg45
            have haig45 : hdr4.aig_len.toNat ≤ hdr5.aig_len.toNat := by
              have hA := hg45.1; have hs := hg45.2.1; rw [hinv4.aig_len_eq, hinv5.aig_len_eq, hA]
              omega
            refine aigBinOom_wp Γ hΓ_or hinv5 ho5 (Nat.lt_of_lt_of_le hcs_wf haig45) hab_wf hm5
              ?_ ?_
            · intro hdr6 g6 aw6 ht6 m6 hf56 hg56 hsz56 hinv6 hoom6 hnofit hm6
              exact bv_add_oom_ret_false_wp ho hf5 hg5 (by omega) (hf5.trans hf56)
                (Aig.extends_trans hg5 hg56) (by omega) hinv6 hlen2 hagree2 (by omega)
                hoom6 hnofit hm6 hpost
            · intro carry' hdr6 g6 aw6 ht6 m6 hf56 hg56 hsz56 hinv6 ho6 hc'_wf hc'_eval hm6
              c0_hfast_nogrp
              apply hJ1 carry' m6 ⟨hdr6, g6, aw6, ht6, hf5.trans hf56,
                Aig.extends_trans hg34 (Aig.extends_trans hg45 hg56),
                by omega, hinv6, ho6, fun _ => ⟨hc'_wf, ?_⟩, hm6⟩
              intro ρ
              have hg34_lt : ∀ {v : BitVec 32}, (v >>> 1).toNat < hdr3.aig_len.toNat →
                  (UInt32.ofBitVec v).toNat < 2 * (g3.A + 1 + g3.nodes.size) := fun hv => by
                rw [hinv3.aig_len_eq] at hv; exact lit_toNat_lt_of_shift hv
              have hcs_lt4 : (UInt32.ofBitVec cs).toNat < 2 * (g4.A + 1 + g4.nodes.size) := by
                rw [hinv4.aig_len_eq] at hcs_wf; exact lit_toNat_lt_of_shift hcs_wf
              rw [hc'_eval ρ, Aig.evalLit_extend hg45 hcs_lt4, hcs_eval ρ, hab_eval ρ,
                Aig.evalLit_extend hg34 (hg34_lt ha_wf3),
                Aig.evalLit_extend hg34 (hg34_lt hb_wf3),
                hs0_eval ρ, hc_eval ρ, ha_eval ρ, hb_eval ρ, BitVec.carry_succ]
              cases (sliceVal g ρ litsPool a_off.toNat w.toNat).getLsbD j <;>
                cases (sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD j <;>
                cases BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
                  (sliceVal g ρ litsPool b_off.toNat w.toNat) false <;> rfl
      · exfalso; omega
    · c0_hfast_nogrp
      · exfalso; omega
      · apply hJ1 carry m3 ⟨hdr3, g3, aw3, ht3, hf3, Aig.extends_rfl g3, by omega, hinv3, ho3,
          fun hbad => False.elim (hlt1 hbad), hm3⟩

private theorem bv_add_loop_wp (Γ : Env)
    (hΓ_xor : Γ.Has "bv_aig_xor" bvAigXorSpec)
    (hΓ_and : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hΓ_or : Γ.Has "bv_aig_or" bvAigOrSpec)
    {h : Val i64} {a_off b_off out_off w : Val i32} {ld : Val i64}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [Ty.bool]} {X : XPost}
    (hinv : AigInv hdr g aigWords htSlots) (hld : ld = hdr.lits_ptr)
    (hlcap : hdr.lits_cap.toNat ≤ litsPool.length) (ho : hdr.oom = 0#32)
    (hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (haw : a_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (hbw : b_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat)
    (ha_wf : SliceLitsWf hdr litsPool a_off.toNat w.toNat)
    (hb_wf : SliceLitsWf hdr litsPool b_off.toNat w.toNat)
    (hdisj_a : DisjointSlice out_off.toNat w.toNat a_off.toNat w.toNat)
    (hdisj_b : DisjointSlice out_off.toNat w.toNat b_off.toNat w.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) m)
    (hpost : ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 9 * w.toNat →
      AigInv hdr' g' aigWords' htSlots' → litsPool'.length = litsPool.length →
      (∀ p, p < out_off.toNat ∨ out_off.toNat + w.toNat ≤ p →
        litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
      (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) → (ret = true ↔ hdr'.oom = 0#32) →
      (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
        (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
        a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        b_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        out_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
        g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat →
        g.nodes.size + 9 * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
      (ret = true → SliceLitsWf hdr' litsPool' out_off.toNat w.toNat ∧
        ∀ ρ, sliceVal g' ρ litsPool' out_off.toNat w.toNat =
          sliceVal g ρ litsPool a_off.toNat w.toNat +
            sliceVal g ρ litsPool b_off.toNat w.toNat) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
        array (t := i32) hdr'.ht_ptr htSlots' ⋆
        array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    wp Γ Q X (addLoopExpr h a_off b_off out_off w ld) m := by
  subst hld
  have hw32 : w.toNat < 2 ^ 32 := w.isLt
  have hcap32 : hdr.lits_cap.toNat < 2 ^ 32 := hdr.lits_cap.isLt
  let Inv : (Nat × Val i32 × BVHdrState × Aig × List (BitVec 64) ×
      List (BitVec 32) × List (BitVec 32)) → Mem 64 → Prop := fun st m1 =>
    let (j, carry, hdr1, g1, aw1, ht1, lp1) := st
    hdr.AigFrame hdr1 ∧ g ≤ g1 ∧ g1.nodes.size ≤ g.nodes.size + 9 * j ∧
    AigInv hdr1 g1 aw1 ht1 ∧ lp1.length = litsPool.length ∧ j ≤ w.toNat ∧ hdr1.oom = 0#32 ∧
    (j < w.toNat → (carry >>> 1).toNat < hdr1.aig_len.toNat ∧
      ∀ ρ, g1.evalLit ρ (UInt32.ofBitVec carry) =
        BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
          (sliceVal g ρ litsPool b_off.toNat w.toNat) false) ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + j ≤ p → lp1.getD p 0#32 = litsPool.getD p 0#32) ∧
    (∀ k, k < j → ((lp1.getD (out_off.toNat + k) 0#32) >>> 1).toNat < hdr1.aig_len.toNat) ∧
    (∀ k, k < j → ∀ ρ,
      g1.evalLit ρ (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)) =
        (sliceVal g ρ litsPool a_off.toNat w.toNat +
          sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD k) ∧
    (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
      array (t := i32) hdr1.ht_ptr ht1 ⋆ array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1
  dsimp only [addLoopExpr]
  refine ProofKit.c0_while_state
    (fun st : Nat × Val i32 × BVHdrState × Aig × List (BitVec 64) ×
        List (BitVec 32) × List (BitVec 32) => (st.2.1, BitVec.ofNat 32 st.1, ()))
    (fun st => w.toNat - st.1) Inv ?_ ?_
  · intro J hJ
    refine hJ (0, 0#32, hdr, g, aigWords, htSlots, litsPool) m
      ⟨Modifies.refl _ _, Aig.extends_rfl g, by dsimp; omega, hinv, rfl,
        Nat.zero_le _, ho,
        fun _ => ⟨by rw [hinv.aig_len_eq]; simp; omega,
          fun ρ => by rw [evalLit_zero, BitVec.carry_zero]⟩,
        fun _ _ => rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hm⟩
  · intro J st m1
      ⟨hf1, hg1, hsz1, hinv1, hlen1, hjle, ho1, hc1, hagree1, hwf1, heval1, hm1⟩ hjind
    rcases st with ⟨j, carry, hdr1, g1, aw1, ht1, lp1⟩
    dsimp only at *
    have hjn : (BitVec.ofNat 32 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    c0_hsplit
    · have hjlt : j < w.toNat := by rw [← hjn]; exact hc
      obtain ⟨hcarry_wf1, hcarry_eval1⟩ := hc1 hjlt
      have ha_idx : (a_off + BitVec.ofNat 32 j).toNat = a_off.toNat + j := by
        rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt (by omega)]
      have hb_idx : (b_off + BitVec.ofNat 32 j).toNat = b_off.toNat + j := by
        rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt (by omega)]
      have ho_idx : (out_off + BitVec.ofNat 32 j).toNat = out_off.toNat + j := by
        rw [BitVec.toNat_add, hjn, Nat.mod_eq_of_lt (by omega)]
      have hm1' : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aw1 ⋆
          array (t := i32) hdr1.ht_ptr ht1 ⋆ array (t := i32) hdr1.lits_ptr lp1 ⋆ R) m1 :=
        hm1
      c0_hstraight
      apply wp_load_lits hm1' (idx := a_off + BitVec.ofNat 32 j)
        (by dsimp [Arg.val]; rw [hf1.lits_ptr]) (by omega)
      c0_hstraight
      apply wp_load_lits hm1' (idx := b_off + BitVec.ofNat 32 j)
        (by dsimp [Arg.val]; rw [hf1.lits_ptr]) (by omega)
      have ha_get : lp1.getD (a_off + BitVec.ofNat 32 j).toNat 0#32 =
          litsPool.getD (a_off.toNat + j) 0#32 := by
        rw [ha_idx]; apply hagree1; unfold DisjointSlice at hdisj_a; omega
      have hb_get : lp1.getD (b_off + BitVec.ofNat 32 j).toNat 0#32 =
          litsPool.getD (b_off.toNat + j) 0#32 := by
        rw [hb_idx]; apply hagree1; unfold DisjointSlice at hdisj_b; omega
      have haig01 : hdr.aig_len.toNat ≤ hdr1.aig_len.toNat := by
        have hA := hg1.1; have hs := hg1.2.1; rw [hinv.aig_len_eq, hinv1.aig_len_eq, hA]; omega
      have ha_lt1 : (lp1.getD (a_off + BitVec.ofNat 32 j).toNat 0#32 >>> 1).toNat <
          hdr1.aig_len.toNat := by
        rw [ha_get]; exact Nat.lt_of_lt_of_le (ha_wf.2 j hjlt) haig01
      have hb_lt1 : (lp1.getD (b_off + BitVec.ofNat 32 j).toNat 0#32 >>> 1).toNat <
          hdr1.aig_len.toNat := by
        rw [hb_get]; exact Nat.lt_of_lt_of_le (hb_wf.2 j hjlt) haig01
      refine aigBinOom_wp Γ hΓ_xor hinv1 ho1 ha_lt1 hb_lt1 hm1' ?_ ?_
      · intro hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 hoom2 hnofit hm2
        exact bv_add_oom_ret_false_wp ho hf1 hg1 (by omega) (hf1.trans hf12)
          (Aig.extends_trans hg1 hg12) (by omega) hinv2 hlen1 hagree1 (by omega)
          hoom2 hnofit hm2 hpost
      · intro s0 hdr2 g2 aw2 ht2 m2 hf12 hg12 hsz12 hinv2 ho2 hs0_wf hs0_eval hm2
        have haig12 : hdr1.aig_len.toNat ≤ hdr2.aig_len.toNat := by
          have hA := hg12.1; have hs := hg12.2.1; rw [hinv1.aig_len_eq, hinv2.aig_len_eq, hA]; omega
        have hc_wf2 : (carry >>> 1).toNat < hdr2.aig_len.toNat :=
          Nat.lt_of_lt_of_le hcarry_wf1 haig12
        have hf2 := hf1.trans hf12
        have hg2 := Aig.extends_trans hg1 hg12
        refine aigBinOom_wp Γ hΓ_xor hinv2 ho2 hs0_wf hc_wf2 hm2 ?_ ?_
        · intro hdr3 g3 aw3 ht3 m3 hf23 hg23 hsz23 hinv3 hoom3 hnofit hm3
          exact bv_add_oom_ret_false_wp ho hf2 hg2 (by omega) (hf2.trans hf23)
            (Aig.extends_trans hg2 hg23) (by omega) hinv3 hlen1 hagree1 (by omega)
            hoom3 hnofit hm3 hpost
        · intro sum hdr3 g3 aw3 ht3 m3 hf23 hg23 hsz23 hinv3 ho3 hsum_wf hsum_eval hm3
          have hf3 := hf2.trans hf23
          have hg3 := Aig.extends_trans hg2 hg23
          c0_hstraight
          apply wp_store_lits hm3 (idx := out_off + BitVec.ofNat 32 j)
            (v := Arg.var sum) (by dsimp [Arg.val]; rw [hf3.lits_ptr]) (by omega)
          intro m3' hm3'
          rw [ho_idx] at hm3'
          let lp2 := lp1.set (out_off.toNat + j) sum
          have hlen2 : lp2.length = litsPool.length := by simp [lp2, hlen1]
          have hagree2 : ∀ p, p < out_off.toNat ∨ out_off.toNat + (j + 1) ≤ p →
              lp2.getD p 0#32 = litsPool.getD p 0#32 := fun p hp => by
            have hne : p ≠ out_off.toNat + j := by omega
            dsimp only [lp2]; rw [list_getD_set_ne hne.symm]
            exact hagree1 p (by
              rcases hp with hp | hp
              · exact Or.inl hp
              · exact Or.inr (by omega))
          have haig23 : hdr2.aig_len.toNat ≤ hdr3.aig_len.toNat := by
            have hA := hg23.1; have hs := hg23.2.1
            rw [hinv2.aig_len_eq, hinv3.aig_len_eq, hA]; omega
          have haig13 : hdr1.aig_len.toNat ≤ hdr3.aig_len.toNat := Nat.le_trans haig12 haig23
          have hg13 : g1 ≤ g3 := Aig.extends_trans hg12 hg23
          have hg03 : g ≤ g3 := Aig.extends_trans hg1 hg13
          have ha_lt_g : (UInt32.ofBitVec (litsPool.getD (a_off.toNat + j) 0#32)).toNat <
              2 * (g.A + 1 + g.nodes.size) := by
            have hlt := ha_wf.2 j hjlt; rw [hinv.aig_len_eq] at hlt
            exact lit_toNat_lt_of_shift hlt
          have hb_lt_g : (UInt32.ofBitVec (litsPool.getD (b_off.toNat + j) 0#32)).toNat <
              2 * (g.A + 1 + g.nodes.size) := by
            have hlt := hb_wf.2 j hjlt; rw [hinv.aig_len_eq] at hlt
            exact lit_toNat_lt_of_shift hlt
          have ha_eval3 : ∀ ρ, g3.evalLit ρ
              (UInt32.ofBitVec (lp1.getD (a_off + BitVec.ofNat 32 j).toNat 0#32)) =
              (sliceVal g ρ litsPool a_off.toNat w.toNat).getLsbD j := fun ρ => by
            rw [ha_get, Aig.evalLit_extend hg03 ha_lt_g, sliceVal_getLsbD hjlt]
          have hb_eval3 : ∀ ρ, g3.evalLit ρ
              (UInt32.ofBitVec (lp1.getD (b_off + BitVec.ofNat 32 j).toNat 0#32)) =
              (sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD j := fun ρ => by
            rw [hb_get, Aig.evalLit_extend hg03 hb_lt_g, sliceVal_getLsbD hjlt]
          have hs0_eval3 : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec s0) =
              ((sliceVal g ρ litsPool a_off.toNat w.toNat).getLsbD j ^^
                (sliceVal g ρ litsPool b_off.toNat w.toNat).getLsbD j) := fun ρ => by
            have hs0_lt2 : (UInt32.ofBitVec s0).toNat < 2 * (g2.A + 1 + g2.nodes.size) := by
              have hlt := hs0_wf; rw [hinv2.aig_len_eq] at hlt
              exact lit_toNat_lt_of_shift hlt
            rw [Aig.evalLit_extend hg23 hs0_lt2, hs0_eval ρ,
              ha_get, hb_get, Aig.evalLit_extend hg1 ha_lt_g,
              Aig.evalLit_extend hg1 hb_lt_g, sliceVal_getLsbD hjlt, sliceVal_getLsbD hjlt]
          have hc_eval3 : ∀ ρ, g3.evalLit ρ (UInt32.ofBitVec carry) =
              BitVec.carry j (sliceVal g ρ litsPool a_off.toNat w.toNat)
                (sliceVal g ρ litsPool b_off.toNat w.toNat) false := fun ρ => by
            have hc_lt1 : (UInt32.ofBitVec carry).toNat < 2 * (g1.A + 1 + g1.nodes.size) := by
              have hlt := hcarry_wf1; rw [hinv1.aig_len_eq] at hlt
              exact lit_toNat_lt_of_shift hlt
            rw [Aig.evalLit_extend hg13 hc_lt1, hcarry_eval1 ρ]
          have hs0_wf3 : (s0 >>> 1).toNat < hdr3.aig_len.toNat :=
            Nat.lt_of_lt_of_le hs0_wf haig23
          have hc_wf3 : (carry >>> 1).toNat < hdr3.aig_len.toNat :=
            Nat.lt_of_lt_of_le hc_wf2 haig23
          refine bv_add_carry_step_wp Γ hΓ_and hΓ_or ho hjlt hw32 hf3 hg3 (by omega) hinv3 ho3
            hlen2 hagree2 (Nat.lt_of_lt_of_le ha_lt1 haig13) (Nat.lt_of_lt_of_le hb_lt1 haig13)
            hs0_wf3 hc_wf3 ha_eval3 hb_eval3 hs0_eval3 hc_eval3 hm3' hpost ?_
          intro nextCarry hdr' g' aw' ht' m' hf' hg3' hsz' hinv' ho' hc' hm'
          have haig3' : hdr3.aig_len.toNat ≤ hdr'.aig_len.toNat := by
            have hA := hg3'.1; have hs := hg3'.2.1; rw [hinv3.aig_len_eq, hinv'.aig_len_eq, hA]
            omega
          have haig1' : hdr1.aig_len.toNat ≤ hdr'.aig_len.toNat := Nat.le_trans haig13 haig3'
          have hg2' : g2 ≤ g' := Aig.extends_trans hg23 hg3'
          have hg1' : g1 ≤ g' := Aig.extends_trans hg12 hg2'
          refine hjind (j + 1, nextCarry, hdr', g', aw', ht', lp2) m' (by omega)
            ⟨hf', Aig.extends_trans hg1 hg1', by omega, hinv', hlen2, by omega,
              ho', hc', hagree2, ?_, ?_, hm'⟩
          · intro k hk
            by_cases hkj : k = j
            · subst hkj; dsimp only [lp2]
              rw [list_getD_set_self lp1 0#32 sum (by omega)]
              exact Nat.lt_of_lt_of_le hsum_wf haig3'
            · have hklt : k < j := by omega
              have hne : out_off.toNat + k ≠ out_off.toNat + j := by omega
              dsimp only [lp2]
              rw [list_getD_set_ne hne.symm]
              exact Nat.lt_of_lt_of_le (hwf1 k hklt) haig1'
          · intro k hk ρ
            by_cases hkj : k = j
            · subst hkj; dsimp only [lp2]
              rw [list_getD_set_self lp1 0#32 sum (by omega)]
              have hsum_lt2 : (UInt32.ofBitVec sum).toNat < 2 * (g3.A + 1 + g3.nodes.size) := by
                have hlt := hsum_wf; rw [hinv3.aig_len_eq] at hlt; exact lit_toNat_lt_of_shift hlt
              have hc_lt1 :
                  (UInt32.ofBitVec carry).toNat < 2 * (g1.A + 1 + g1.nodes.size) := by
                have hlt := hcarry_wf1
                rw [hinv1.aig_len_eq] at hlt; exact lit_toNat_lt_of_shift hlt
              rw [Aig.evalLit_extend hg3' hsum_lt2, hsum_eval ρ]
              dsimp only
              rw [hs0_eval ρ, ha_get, hb_get, Aig.evalLit_extend hg1 ha_lt_g,
                Aig.evalLit_extend hg1 hb_lt_g, Aig.evalLit_extend hg12 hc_lt1,
                hcarry_eval1 ρ, bv_add_sum_getLsbD _ _ hjlt, sliceVal_getLsbD hjlt,
                sliceVal_getLsbD hjlt]
            · have hklt : k < j := by omega
              have hne : out_off.toNat + k ≠ out_off.toNat + j := by omega
              dsimp only [lp2]
              rw [list_getD_set_ne hne.symm]
              have hlit1 : (UInt32.ofBitVec (lp1.getD (out_off.toNat + k) 0#32)).toNat <
                  2 * (g1.A + 1 + g1.nodes.size) := by
                have hlt := hwf1 k hklt; rw [hinv1.aig_len_eq] at hlt
                exact lit_toNat_lt_of_shift hlt
              rw [Aig.evalLit_extend hg1' hlit1]
              exact heval1 k hklt ρ
    · have hjge : j = w.toNat := by omega
      subst hjge
      c0_hfast_nogrp
      refine hpost true hdr1 g1 aw1 ht1 lp1 m1 hf1 hg1 hsz1 hinv1 hlen1
        hagree1 (fun hne => absurd ho hne) ⟨fun _ => ho1, fun _ => rfl⟩
        (fun _ _ _ _ _ _ _ _ => ho1) (fun _ => ?_) hm1
      refine ⟨⟨by rw [hf1.lits_len]; exact how, hwf1⟩, fun ρ => ?_⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [sliceVal_getLsbD hi, heval1 i hi ρ]

/-- WP soundness proof for `bv_blast_add_into` against `bvBlastAddIntoSpec`. -/
public theorem bv_blast_add_into_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_xor : Γ.Has "bv_aig_xor" bvAigXorSpec)
    (hΓ_and : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hΓ_or : Γ.Has "bv_aig_or" bvAigOrSpec) :
    bvBlastAddIntoSpec.Le (Func.wp Γ bv_blast_add_into_body) := by
  intro (h, a_off, b_off, out_off, w, ()) m Q X
  rintro ⟨hdr, g, aw, ht, litsPool, R, hinv, hlcap, hwf, hm, hpost⟩
  dsimp only [Func.wp, bv_blast_add_into_body]
  let FailP : Unit → Mem 64 → Prop := fun _ ml =>
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr litsPool ⋆ R) ml ∧
    (hdr.oom ≠ 0#32 ∨ ¬ (hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) ∧
      a_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      b_off.toNat + w.toNat ≤ hdr.lits_len.toNat ∧
      out_off.toNat + w.toNat ≤ hdr.lits_len.toNat))
  apply wp_join_state0 FailP
  · intro _ _ ml ⟨hml, hbad⟩
    clear hm
    sym =>
      fsteps_nogrp
      ftactic =>
        let hdr' : BVHdrState := { hdr with oom := 1#32 }
        have hoom' : hdr'.oom ≠ 0#32 := by dsimp [hdr']; decide
        refine hpost false hdr' g aw ht litsPool _ hdr_with_oom_aigFrame
          (Aig.extends_rfl g) (by omega) (aigInv_with_lits_len_oom hinv hdr.lits_len 1#32) rfl
          (fun _ _ => rfl) (fun _ => hoom')
          ⟨fun h => absurd h (by decide), fun hz => absurd hz hoom'⟩
          (fun ho hl hc ha hb ho' _ _ => by
            exfalso
            rcases hbad with hne | hnot
            · exact hne ho
            · exact hnot ⟨hl, hc, ha, hb, ho'⟩)
          (fun h => absurd h (by decide)) (by framecalc)
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : hdr.oom ≠ 0#32 := by bv_omega
          c0_hfast_nogrp
          exact hJ () m ⟨hm, Or.inl hne⟩
      · ftactic =>
          have ho : hdr.oom = 0#32 := by bv_omega
          c0_hcall hΓ_ok
          refine ⟨hdr, _, by framecalc, ?_⟩
          dsimp only
          c0_hsplit
          · have hok_a := hc; clear hc
            c0_hcall hΓ_ok
            refine ⟨hdr, _, by framecalc, ?_⟩
            dsimp only
            c0_hsplit
            · have hok_b := hc; clear hc
              c0_hcall hΓ_ok
              refine ⟨hdr, _, by framecalc, ?_⟩
              dsimp only
              c0_hsplit
              · have hok_o := hc; clear hc
                have hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := hok_a.1
                have hptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64 := hok_a.2.1
                have haw : a_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                have hbw : b_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                have how : out_off.toNat + w.toNat ≤ hdr.lits_len.toNat := by omega
                obtain ⟨hwf_a, hwf_b, hdisj_a, hdisj_b⟩ := hwf ho hlencap hptr haw hbw how
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact bv_add_loop_wp Γ hΓ_xor hΓ_and hΓ_or hinv rfl hlcap ho hlencap
                      haw hbw how hwf_a hwf_b hdisj_a hdisj_b hm hpost
              · have hno := hc; clear hc
                c0_hfast_nogrp
                exact hJ () m ⟨hm, Or.inr (fun ⟨_, _, _, _, h⟩ =>
                  hno ⟨hok_a.1, hok_a.2.1, by omega⟩)⟩
            · have hno := hc; clear hc
              c0_hfast_nogrp
              exact hJ () m ⟨hm, Or.inr (fun ⟨_, _, _, h, _⟩ =>
                hno ⟨hok_a.1, hok_a.2.1, by omega⟩)⟩
          · have hno := hc; clear hc
            c0_hfast_nogrp
            exact hJ () m ⟨hm, Or.inr (fun ⟨h1, h2, h3, _, _⟩ => hno ⟨h1, h2, by omega⟩)⟩

end

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
