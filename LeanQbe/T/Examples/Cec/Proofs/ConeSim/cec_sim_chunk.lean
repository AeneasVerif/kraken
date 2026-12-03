/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_chunk
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_cut_word
public import LeanQbe.T.Examples.Cec.Src.ConeSim
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_sim_chunk` (`Cec.Proofs.ConeSim.cec_sim_chunk`)

Proves `cec_sim_chunk_wp` against `cecSimChunkSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem evalSimNode_input {ng : Aig} {n2l l2n : List (BitVec 32)}
    {nCut assign u : Nat} (hu : u < nCut) :
    evalSimNode ng n2l l2n nCut assign (1 + u) =
      (((assign >>> u) % 2) == 1) := by
  rw [Nat.add_comm 1 u, evalSimNode.eq_2]
  simp only [hu, ↓reduceIte, Nat.testBit]
  rw [Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (assign >>> u) with h | h <;> simp [h]

private theorem evalSimNode_gate_step {ng : Aig} {n2l l2n : List (BitVec 32)}
    {nCut nCone assign i : Nat} {nd : BitVec 32} {gate : UInt32 × UInt32} {v0 v1 : BitVec 32}
    (_hi : i < nCone)
    (hl2n : l2n[1 + nCut + i]? = some nd)
    (hgate : ng.nodes[nd.toNat - (ng.A + 1)]? = some gate)
    (hv0 : n2l[(gate.1 >>> 1).toNat]? = some v0) (hv0_lt : v0.toNat < 1 + nCut + i)
    (hv1 : n2l[(gate.2 >>> 1).toNat]? = some v1) (hv1_lt : v1.toNat < 1 + nCut + i) :
    evalSimNode ng n2l l2n nCut assign (1 + nCut + i) =
      (xor (evalSimNode ng n2l l2n nCut assign v0.toNat) ((gate.1 &&& 1) != 0) &&
       xor (evalSimNode ng n2l l2n nCut assign v1.toNat) ((gate.2 &&& 1) != 0)) := by
  have h1 : 1 + nCut + i = (nCut + i) + 1 := by omega
  have hnlt : ¬ nCut + i < nCut := by omega
  rw [h1, evalSimNode.eq_2]
  simp only [hnlt, ↓reduceIte]
  have hnd : (l2n[(nCut + i) + 1]?.getD 0#32).toNat = nd.toNat := by
    rw [show (nCut + i) + 1 = 1 + nCut + i by omega, hl2n, Option.getD_some]
  have hgd : ng.nodes.getD (nd.toNat - (ng.A + 1)) (0, 0) = gate := by
    rw [Array.getD_eq_getD_getElem?, hgate, Option.getD_some]
  have hv0d : (n2l[(gate.1 >>> 1).toNat]?.getD 0#32).toNat = v0.toNat := by
    rw [hv0, Option.getD_some]
  have hv1d : (n2l[(gate.2 >>> 1).toNat]?.getD 0#32).toNat = v1.toNat := by
    rw [hv1, Option.getD_some]
  rw [hnd, hgd, hv0d, hv1d]
  have h0' : v0.toNat < nCut + i + 1 := by omega
  have h1' : v1.toNat < nCut + i + 1 := by omega
  simp only [h0', h1', ↓reduceDIte]

private theorem wp_sim_mask64 {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (lit : BitVec 32) (m : Mem 64) (k : Tup Val [i64] → Expr Val Cont [.bool])
    (hk : wp Γ Q X
      (k (if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var lit, Arg.imm (t := i32) 1, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
          (Arg.var p.1, Arg.imm (t := i32) 0, ())⟩ fun p =>
        Expr.jnz (Arg.var (t := .bool) p.1)
          (Expr.jump Js.1 (Arg.imm (t := i64) 18446744073709551615, ()))
          (Expr.jump Js.1 (Arg.imm (t := i64) 0, ()))) m := by
  refine wp_join_group (ts := [i64])
    (fun (mv, ()) m' =>
      mv = (if (lit &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64) ∧ m' = m)
    (fun _ (mv, ()) _ ⟨hmv, hmeq⟩ => by
      subst hmeq; subst hmv
      simp only [Blocks.get]
      exact hk)
    (fun Js hJs => by
      sym =>
        fsteps
        · tactic =>
            refine ⟨?_, rfl⟩
            have hc : ¬(lit &&& 1#32) = 0#32 := ‹_›
            simp [hc]
        · tactic =>
            refine ⟨?_, rfl⟩
            have hc : (lit &&& 1#32) = 0#32 := ‹_›
            simp [hc])

private theorem wp_sim_chunk_gates {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (cxPtr : BitVec 64) (lhs rhs nCut nCone chunk : BitVec 32)
    (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
    (vals0 : List (BitVec 64)) (tailBs dimBs : List UInt8) (ng : Aig)
    (R : Mem 64 → Prop) (m0 : Mem 64)
    (_hcut : nCut.toNat ≤ cecSimMaxCutNat)
    (hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat)
    (hdimFit : dimBs.length ≤ 2 ^ 64)
    (_hlhsLt : (lhs >>> 1).toNat < s.new_len.toNat)
    (_hrhsLt : (rhs >>> 1).toNat < s.new_len.toNat)
    (haig : NewAigInv s newW ng)
    (hconeInv : SimCutConeInv s ng nCut.toNat nCone.toNat
      (1 + nCut.toNat + nCone.toNat) n2l l2n cone)
    (hvl : ∃ vl, n2l[(lhs >>> 1).toNat]? = some vl ∧ vl ≠ cecNone32)
    (hvr : ∃ vr, n2l[(rhs >>> 1).toNat]? = some vr ∧ vr ≠ cecNone32)
    (hvals0Len : vals0.length = 1 + nCut.toNat + nCone.toNat)
    (htailLen : tailBs.length = dimBs.length - 8 * (1 + nCut.toNat + nCone.toNat))
    (hdimNeed : 8 * (1 + nCut.toNat + nCone.toNat) ≤ dimBs.length)
    (hbase : ∀ v, v < 1 + nCut.toNat → ∀ b, b < 64 →
      (vals0[v]?.getD 0#64).getLsbD b =
        evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) v)
    (hm0 : (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.cone_buf cone ⋆ array64 s.dimacs_buf vals0 ⋆
      bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat))) tailBs ⋆
      R) m0)
    (hQ : ∀ (ok : Bool) (dimBs' : List UInt8) m',
      dimBs'.length = dimBs.length →
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
      (ok = true → ∀ b, b < 64 →
        evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec lhs) =
          evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec rhs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js => Blocks.cons
          (fun p_10 =>
            Expr.let_ ⟨OpCode.cmp .ult i32 .bool rfl, (Arg.var p_10.1, Arg.var nCone, ())⟩
              fun p_11 =>
            Expr.jnz (Arg.var (t := .bool) p_11.1)
              (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_10.1, ())⟩ fun p_12 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p_12.1, Arg.imm (t := i64) 4, ())⟩ fun p_13 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var s.cone_buf, Arg.var p_13.1, ())⟩ fun p_14 =>
                Expr.load i32 (Arg.var p_14.1) fun ld_4 =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_4, ())⟩ fun p_15 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p_15.1, Arg.imm (t := i64) 8, ())⟩ fun p_16 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var s.new_aig, Arg.var p_16.1, ())⟩ fun p_17 =>
                Expr.load i64 (Arg.var p_17.1) fun ld_5 =>
                Expr.let_ ⟨OpCode.and i64,
                  (Arg.var ld_5, Arg.imm (t := i64) 4294967295, ())⟩ fun p_18 =>
                Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_18.1, ())⟩ fun p_19 =>
                Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm (t := i32) 32, ())⟩ fun p_20 =>
                Expr.let_ ⟨OpCode.lshr i64, (Arg.var ld_5, Arg.var p_20.1, ())⟩ fun p_21 =>
                Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_21.1, ())⟩ fun p_22 =>
                Expr.group (sig := [[i64]])
                  (fun _Js_1 => Blocks.cons
                    (fun p_23 =>
                      Expr.group (sig := [[i64]])
                        (fun _Js_2 => Blocks.cons
                          (fun p_24 =>
                            Expr.let_ ⟨OpCode.add i32, (Arg.imm (t := i32) 1, Arg.var nCut, ())⟩
                              fun p =>
                            Expr.let_ ⟨OpCode.add i32, (Arg.var p.1, Arg.var p_10.1, ())⟩ fun p =>
                            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.1, ())⟩ fun p =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 8, ())⟩
                              fun p =>
                            Expr.let_ ⟨OpCode.add i64, (Arg.var s.dimacs_buf, Arg.var p.1, ())⟩
                              fun p =>
                            Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_19.1, Arg.imm (t := i32) 1, ())⟩
                              fun p_25 =>
                            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_25.1, ())⟩ fun p_26 =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_26.1, Arg.imm (t := i64) 4, ())⟩
                              fun p_27 =>
                            Expr.let_ ⟨OpCode.add i64,
                              (Arg.var s.node_to_local, Arg.var p_27.1, ())⟩ fun p_28 =>
                            Expr.load i32 (Arg.var p_28.1) fun ld_6 =>
                            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_6, ())⟩ fun p_29 =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_29.1, Arg.imm (t := i64) 8, ())⟩
                              fun p_30 =>
                            Expr.let_ ⟨OpCode.add i64, (Arg.var s.dimacs_buf, Arg.var p_30.1, ())⟩
                              fun p_31 =>
                            Expr.load i64 (Arg.var p_31.1) fun ld_7 =>
                            Expr.let_ ⟨OpCode.xor i64, (Arg.var ld_7, Arg.var p_23.1, ())⟩
                              fun p_32 =>
                            Expr.let_ ⟨OpCode.lshr i32, (Arg.var p_22.1, Arg.imm (t := i32) 1, ())⟩
                              fun p_33 =>
                            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_33.1, ())⟩ fun p_34 =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_34.1, Arg.imm (t := i64) 4, ())⟩
                              fun p_35 =>
                            Expr.let_ ⟨OpCode.add i64,
                              (Arg.var s.node_to_local, Arg.var p_35.1, ())⟩ fun p_36 =>
                            Expr.load i32 (Arg.var p_36.1) fun ld_8 =>
                            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_8, ())⟩ fun p_37 =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var p_37.1, Arg.imm (t := i64) 8, ())⟩
                              fun p_38 =>
                            Expr.let_ ⟨OpCode.add i64, (Arg.var s.dimacs_buf, Arg.var p_38.1, ())⟩
                              fun p_39 =>
                            Expr.load i64 (Arg.var p_39.1) fun ld_9 =>
                            Expr.let_ ⟨OpCode.xor i64, (Arg.var ld_9, Arg.var p_24.1, ())⟩
                              fun p_40 =>
                            Expr.let_ ⟨OpCode.and i64, (Arg.var p_32.1, Arg.var p_40.1, ())⟩
                              fun p_41 =>
                            Expr.store (t := i64) (Arg.var p_41.1) (Arg.var p.1)
                              (Expr.let_ ⟨OpCode.add i32,
                                (Arg.var p_10.1, Arg.imm (t := i32) 1, ())⟩ fun p =>
                                Expr.jump Js.1 (Arg.var p.1, ())))
                          Blocks.nil)
                        fun Js_2 =>
                          Expr.let_ ⟨OpCode.and i32, (Arg.var p_22.1, Arg.imm (t := i32) 1, ())⟩
                            fun p =>
                          Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
                            (Arg.var p.1, Arg.imm (t := i32) 0, ())⟩ fun p =>
                          Expr.jnz (Arg.var (t := .bool) p.1)
                            (Expr.jump Js_2.1 (Arg.imm (t := i64) 18446744073709551615, ()))
                            (Expr.jump Js_2.1 (Arg.imm (t := i64) 0, ())))
                    Blocks.nil)
                  fun Js_1 =>
                    Expr.let_ ⟨OpCode.and i32, (Arg.var p_19.1, Arg.imm (t := i32) 1, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
                      (Arg.var p.1, Arg.imm (t := i32) 0, ())⟩ fun p =>
                    Expr.jnz (Arg.var (t := .bool) p.1)
                      (Expr.jump Js_1.1 (Arg.imm (t := i64) 18446744073709551615, ()))
                      (Expr.jump Js_1.1 (Arg.imm (t := i64) 0, ())))
              (Expr.group (sig := [[i64]])
                (fun _Js_l => Blocks.cons
                  (fun p_12 =>
                    Expr.group (sig := [[i64]])
                      (fun _Js_r => Blocks.cons
                        (fun p_13 =>
                          Expr.let_ ⟨OpCode.lshr i32, (Arg.var lhs, Arg.imm (t := i32) 1, ())⟩
                            fun p_14 =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_14.1, ())⟩ fun p_15 =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_15.1, Arg.imm (t := i64) 4, ())⟩
                            fun p_16 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var s.node_to_local, Arg.var p_16.1, ())⟩
                            fun p_17 =>
                          Expr.load i32 (Arg.var p_17.1) fun ld_10 =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_10, ())⟩ fun p_18 =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_18.1, Arg.imm (t := i64) 8, ())⟩
                            fun p_19 =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var s.dimacs_buf, Arg.var p_19.1, ())⟩
                            fun p_20 =>
                          Expr.load i64 (Arg.var p_20.1) fun ld_11 =>
                          Expr.let_ ⟨OpCode.xor i64, (Arg.var ld_11, Arg.var p_12.1, ())⟩
                            fun p_21 =>
                          Expr.let_ ⟨OpCode.lshr i32, (Arg.var rhs, Arg.imm (t := i32) 1, ())⟩
                            fun p =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.1, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩
                            fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var s.node_to_local, Arg.var p.1, ())⟩
                            fun p =>
                          Expr.load i32 (Arg.var p.1) fun ld_12 =>
                          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_12, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 8, ())⟩
                            fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var s.dimacs_buf, Arg.var p.1, ())⟩
                            fun p =>
                          Expr.load i64 (Arg.var p.1) fun ld_13 =>
                          Expr.let_ ⟨OpCode.xor i64, (Arg.var ld_13, Arg.var p_13.1, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.cmp .eq i64 .bool rfl,
                            (Arg.var p_21.1, Arg.var p.1, ())⟩ fun p =>
                          Expr.ret (Arg.var (t := .bool) p.1, ()))
                        Blocks.nil)
                      fun Js_r =>
                        Expr.let_ ⟨OpCode.and i32, (Arg.var rhs, Arg.imm (t := i32) 1, ())⟩ fun p =>
                        Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
                          (Arg.var p.1, Arg.imm (t := i32) 0, ())⟩ fun p =>
                        Expr.jnz (Arg.var (t := .bool) p.1)
                          (Expr.jump Js_r.1 (Arg.imm (t := i64) 18446744073709551615, ()))
                          (Expr.jump Js_r.1 (Arg.imm (t := i64) 0, ())))
                  Blocks.nil)
                fun Js_l =>
                  Expr.let_ ⟨OpCode.and i32, (Arg.var lhs, Arg.imm (t := i32) 1, ())⟩ fun p =>
                  Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
                    (Arg.var p.1, Arg.imm (t := i32) 0, ())⟩ fun p =>
                  Expr.jnz (Arg.var (t := .bool) p.1)
                    (Expr.jump Js_l.1 (Arg.imm (t := i64) 18446744073709551615, ()))
                    (Expr.jump Js_l.1 (Arg.imm (t := i64) 0, ()))))
          Blocks.nil)
        fun Js => Expr.jump Js.1 (Arg.imm (t := i32) 0, ())) m0 := by
  have hpm := hconeInv.2.1
  have hcbv := hconeInv.2.2.2.2.1
  have hsim := hconeInv.2.2.2.2.2
  have hcapLt := s.new_cap.isLt
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (i, ()) ml =>
          ∃ valsL : List (BitVec 64),
            i.toNat ≤ nCone.toNat ∧
            valsL.length = 1 + nCut.toNat + nCone.toNat ∧
            (∀ v, v < 1 + nCut.toNat + i.toNat → ∀ b, b < 64 →
              (valsL[v]?.getD 0#64).getLsbD b =
                evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) v) ∧
            (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
              array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.cone_buf cone ⋆
              array64 s.dimacs_buf valsL ⋆
              bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat)))
                tailBs ⋆ R) ml)
        (fun (i, ()) _ => nCone.toNat - i.toNat)
        (fun J_1 _ => by
          sym =>
            fsteps
            tactic =>
              exact ⟨vals0, Nat.zero_le _, hvals0Len, fun v hv => hbase v (by bv_omega), hm0⟩)
        (fun J_1 (i, ()) ml ⟨valsL, hiLe, hvalsLen, hvalsOk, hml⟩ ih => by
          simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            · tactic =>
                have hiLt : i.toNat < nCone.toNat := by bv_omega
                obtain ⟨nd, gate, v0, v1, hconeI, hndA, hndLen, hlk, hngGate, hv0, hv0Lt, hv1,
                  hv1Lt⟩ := hsim.gates_ok i.toNat hiLt
                have hndConeLen : i.toNat < cone.length :=
                  (List.getElem?_eq_some_iff.mp hconeI).1
                have hndNewLen : nd.toNat < s.new_len.toNat := by
                  have := haig.2.2.1; omega
                obtain ⟨g, hg, hnewW, _⟩ := haig.2.2.2.2.2.2 nd.toNat hndA hndNewLen
                rw [show nd.toNat - (ng.A + 1) = nd.toNat - (ng.A + 1) from rfl, hngGate] at hg
                have hgEq : g = gate := Option.some.inj hg.symm
                rw [hgEq] at hnewW
                have hl0Eq : UInt32.ofBitVec
                    (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64)) = gate.1 := by
                  rw [hnewW, Option.getD_some]
                  exact (Prod.ext_iff.mp (decodeGate64_encodeGate64 gate.1 gate.2)).1
                have hl1Eq : UInt32.ofBitVec
                    (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64 >>> 32)) = gate.2 := by
                  rw [hnewW, Option.getD_some]
                  exact (Prod.ext_iff.mp (decodeGate64_encodeGate64 gate.1 gate.2)).2
                have hconeAt : cone[i.toNat]'hndConeLen = nd :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem hndConeLen, hconeI])
                have hndNewW : nd.toNat < newW.length := (List.getElem?_eq_some_iff.mp hnewW).1
                have hconeNewW : (cone[i.toNat]'hndConeLen).toNat < newW.length := by
                  simpa only [hconeAt] using hndNewW
                dsimp only
                sym =>
                  fsteps_nogrp
                  tactic =>
                    apply wp_sim_mask64
                    dsimp only
                    apply wp_sim_mask64
                    dsimp only
                    have hnewAt : newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW =
                        encodeGate64 gate.1 gate.2 := by
                      simp only [hconeAt]
                      exact Option.some.inj (by rw [← List.getElem?_eq_getElem hndNewW, hnewW])
                    have hl0Val : BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&& 4294967295#64) =
                        gate.1.toBitVec := by
                      have hmask : ∀ k < 32, (4294967295#64 : BitVec 64).getLsbD k = true :=
                        fun k hk =>
                          (by decide : ∀ j : Fin 32,
                            (4294967295#64 : BitVec 64).getLsbD j.1 = true) ⟨k, hk⟩
                      have h1 : BitVec.setWidth 32
                            (encodeGate64 gate.1 gate.2 &&& 4294967295#64) =
                          (encodeGate64 gate.1 gate.2).truncate 32 := by
                        apply BitVec.eq_of_getLsbD_eq; intro k hk
                        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
                          BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
                        simp [hk, hmask k hk]
                      have h2 := congrArg (UInt32.toBitVec ∘ Prod.fst)
                        (decodeGate64_encodeGate64 gate.1 gate.2)
                      rw [hnewAt, h1]; exact h2
                    have hl1Val : BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                          (BitVec.signExtend 64 32#32).toNat) = gate.2.toBitVec := by
                      have h2 := congrArg (UInt32.toBitVec ∘ Prod.snd)
                        (decodeGate64_encodeGate64 gate.1 gate.2)
                      rw [hnewAt, show (BitVec.signExtend 64 32#32).toNat = 32 from rfl]
                      exact h2
                    have hl0Div : (gate.1 >>> 1).toNat < n2l.length :=
                      (List.getElem?_eq_some_iff.mp hv0).1
                    have hl1Div : (gate.2 >>> 1).toNat < n2l.length :=
                      (List.getElem?_eq_some_iff.mp hv1).1
                    have hl0N2l :
                        ((BitVec.setWidth 32
                          (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&&
                            4294967295#64)) >>> 1).toNat < n2l.length := by
                      rw [hl0Val]; exact hl0Div
                    have hl1N2l :
                        ((BitVec.setWidth 32
                          (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                            (BitVec.signExtend 64 32#32).toNat)) >>> 1).toNat < n2l.length := by
                      rw [hl1Val]; exact hl1Div
                    have hv0Val : (n2l[((BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&& 4294967295#64)) >>>
                        1).toNat]'hl0N2l).toNat < valsL.length := by
                      simp only [hl0Val]
                      have h : n2l[(gate.1 >>> 1).toNat]'hl0Div = v0 :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem hl0Div, hv0])
                      change n2l[(gate.1 >>> 1).toNat].toNat < valsL.length
                      rw [h]; omega
                    have hv1Val : (n2l[((BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                          (BitVec.signExtend 64 32#32).toNat)) >>> 1).toNat]'hl1N2l).toNat <
                        valsL.length := by
                      simp only [hl1Val]
                      have h : n2l[(gate.2 >>> 1).toNat]'hl1Div = v1 :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem hl1Div, hv1])
                      change n2l[(gate.2 >>> 1).toNat].toNat < valsL.length
                      rw [h]; omega
                    have hdstIdx : (1 + nCut + i).toNat = 1 + nCut.toNat + i.toNat := by bv_omega
                    have hdstLt : (1 + nCut + i).toNat < valsL.length := by omega
                    sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                          let l0Bv := BitVec.setWidth 32
                            (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW &&& 4294967295#64)
                          let l1Bv := BitVec.setWidth 32
                            (newW[(cone[i.toNat]'hndConeLen).toNat]'hconeNewW >>>
                              (BitVec.signExtend 64 32#32).toNat)
                          let wNew : BitVec 64 :=
                            (valsL[(n2l[(l0Bv >>> 1).toNat]'hl0N2l).toNat]'hv0Val ^^^
                              if (l0Bv &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64) &&&
                            (valsL[(n2l[(l1Bv >>> 1).toNat]'hl1N2l).toNat]'hv1Val ^^^
                              if (l1Bv &&& 1#32) ≠ 0#32 then 0xFFFFFFFFFFFFFFFF#64 else 0#64)
                          refine ⟨valsL.set (1 + nCut.toNat + i.toNat) wNew, by rw [hi1]; omega,
                            by simp [hvalsLen], ?_, ?_⟩
                          · intro v hv b hb
                            by_cases hvi : v = 1 + nCut.toNat + i.toNat
                            · subst hvi
                              rw [List.getElem?_set_self (by omega), Option.getD_some]
                              rw [evalSimNode_gate_step hiLt hlk hngGate hv0 hv0Lt hv1 hv1Lt]
                              have h0ValEq :
                                  valsL[(n2l[(l0Bv >>> 1).toNat]'hl0N2l).toNat]'hv0Val =
                                    valsL[v0.toNat]?.getD 0#64 := by
                                have hi : (n2l[(l0Bv >>> 1).toNat]'hl0N2l).toNat = v0.toNat := by
                                  have hidx : (l0Bv >>> 1).toNat = (gate.1 >>> 1).toNat := by
                                    have hbv : l0Bv = gate.1.toBitVec := hl0Val
                                    rw [hbv]; rfl
                                  have h : n2l[(l0Bv >>> 1).toNat]'hl0N2l = v0 := by
                                    apply Option.some.inj
                                    rw [← List.getElem?_eq_getElem hl0N2l, hidx, hv0]
                                  rw [h]
                                have hget : ∀ k (hk : k < valsL.length),
                                    valsL[k]'hk = valsL[k]?.getD 0#64 := fun k hk => by
                                  rw [List.getElem?_eq_getElem hk, Option.getD_some]
                                rw [hget _ hv0Val, hi]
                              have h1ValEq :
                                  valsL[(n2l[(l1Bv >>> 1).toNat]'hl1N2l).toNat]'hv1Val =
                                    valsL[v1.toNat]?.getD 0#64 := by
                                have hi : (n2l[(l1Bv >>> 1).toNat]'hl1N2l).toNat = v1.toNat := by
                                  have hidx : (l1Bv >>> 1).toNat = (gate.2 >>> 1).toNat := by
                                    have hbv : l1Bv = gate.2.toBitVec := hl1Val
                                    rw [hbv]; rfl
                                  have h : n2l[(l1Bv >>> 1).toNat]'hl1N2l = v1 := by
                                    apply Option.some.inj
                                    rw [← List.getElem?_eq_getElem hl1N2l, hidx, hv1]
                                  rw [h]
                                have hget : ∀ k (hk : k < valsL.length),
                                    valsL[k]'hk = valsL[k]?.getD 0#64 := fun k hk => by
                                  rw [List.getElem?_eq_getElem hk, Option.getD_some]
                                rw [hget _ hv1Val, hi]
                              dsimp only [wNew]
                              rw [h0ValEq, h1ValEq]
                              simp only [l0Bv, l1Bv, hl0Val, hl1Val]
                              rw [BitVec.getLsbD_and]
                              have h0m := bv64_word_xor_mask_getLsbD (valsL[v0.toNat]?.getD 0#64)
                                gate.1 hb
                              have h1m := bv64_word_xor_mask_getLsbD (valsL[v1.toNat]?.getD 0#64)
                                gate.2 hb
                              have h0v := hvalsOk v0.toNat hv0Lt b hb
                              have h1v := hvalsOk v1.toNat hv1Lt b hb
                              rw [h0m, h1m, h0v, h1v]
                            · rw [List.getElem?_set_ne (Ne.symm hvi)]
                              exact hvalsOk v (by omega) b hb
                          · rw [← hdstIdx]; framecalc
            · tactic =>
                have hiEq : i.toNat = nCone.toNat := by bv_omega
                rw [hiEq] at hvalsOk
                rcases hvl with ⟨vl, hvlEq, hvlNe⟩
                rcases hvr with ⟨vr, hvrEq, hvrNe⟩
                have hlhsN2l : (lhs >>> 1).toNat < n2l.length :=
                  (List.getElem?_eq_some_iff.mp hvlEq).1
                have hrhsN2l : (rhs >>> 1).toNat < n2l.length :=
                  (List.getElem?_eq_some_iff.mp hvrEq).1
                have hvlLt : vl.toNat < 1 + nCut.toNat + nCone.toNat :=
                  conePartialMap_lookup_v_lt hpm hcapLt (by rw [← hpm.1]; exact hlhsN2l)
                    hvlEq hvlNe
                have hvrLt : vr.toNat < 1 + nCut.toNat + nCone.toNat :=
                  conePartialMap_lookup_v_lt hpm hcapLt (by rw [← hpm.1]; exact hrhsN2l)
                    hvrEq hvrNe
                have hlhsIdx : (n2l[(lhs >>> 1).toNat]'hlhsN2l).toNat < valsL.length := by
                  have h : n2l[(lhs >>> 1).toNat]'hlhsN2l = vl :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hlhsN2l, hvlEq])
                  rw [h]; omega
                have hrhsIdx : (n2l[(rhs >>> 1).toNat]'hrhsN2l).toNat < valsL.length := by
                  have h : n2l[(rhs >>> 1).toNat]'hrhsN2l = vr :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hrhsN2l, hvrEq])
                  rw [h]; omega
                apply wp_sim_mask64
                dsimp only
                apply wp_sim_mask64
                dsimp only
                sym =>
                  fsteps
                  tactic =>
                    have hm_arr : (array64 s.dimacs_buf valsL ⋆
                        bytesMem (s.dimacs_buf +
                          BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat)))
                          tailBs ⋆
                        (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
                          array (t := i32) s.node_to_local n2l ⋆
                          array (t := i32) s.cone_buf cone ⋆ R)) ml := by
                      framecalc using hml
                    obtain ⟨dimBs', hdimLen', hmJoined⟩ :=
                      dimBs_join_sim hvalsLen htailLen hdimNeed hm_arr
                    refine hQ _ dimBs' _ hdimLen' (by framecalc using hmJoined) ?_
                    intro hok b hb
                    have hbeq :
                        ((valsL[(n2l[(lhs >>> 1).toNat]'hlhsN2l).toNat]'(hlhsIdx)) ^^^ _) =
                          ((valsL[(n2l[(rhs >>> 1).toNat]'hrhsN2l).toNat]'(hrhsIdx)) ^^^ _) :=
                      eq_of_beq hok
                    have hbit := congrArg (fun w : BitVec 64 => w.getLsbD b) hbeq
                    have hl_m := bv64_word_xor_mask_getLsbD (valsL[vl.toNat]?.getD 0#64)
                      (UInt32.ofBitVec lhs) hb
                    have hr_m := bv64_word_xor_mask_getLsbD (valsL[vr.toNat]?.getD 0#64)
                      (UInt32.ofBitVec rhs) hb
                    have hlv := hvalsOk vl.toNat hvlLt b hb
                    have hrv := hvalsOk vr.toNat hvrLt b hb
                    unfold evalSimLit
                    have hlNat : ((UInt32.ofBitVec lhs) >>> 1).toNat = (lhs >>> 1).toNat := rfl
                    have hrNat : ((UInt32.ofBitVec rhs) >>> 1).toNat = (rhs >>> 1).toNat := rfl
                    have hlGet : n2l[(lhs >>> 1).toNat]'hlhsN2l = vl :=
                      Option.some.inj (by rw [← List.getElem?_eq_getElem hlhsN2l, hvlEq])
                    have hrGet : n2l[(rhs >>> 1).toNat]'hrhsN2l = vr :=
                      Option.some.inj (by rw [← List.getElem?_eq_getElem hrhsN2l, hvrEq])
                    have hget64 : ∀ (k : Nat) (hk : k < valsL.length),
                        valsL[k]'hk = valsL[k]?.getD 0#64 := fun k hk => by
                      rw [List.getElem?_eq_getElem hk, Option.getD_some]
                    rw [hget64 _ hlhsIdx, hget64 _ hrhsIdx, hlGet, hrGet] at hbit
                    have hlNat' : (UInt32.ofBitVec lhs >>> 1).toNat = (lhs >>> 1).toNat := rfl
                    have hrNat' : (UInt32.ofBitVec rhs >>> 1).toNat = (rhs >>> 1).toNat := rfl
                    change (evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b)
                        (n2l[(UInt32.ofBitVec lhs >>> 1).toNat]?.getD 0#32).toNat ^^
                        ((UInt32.ofBitVec lhs &&& 1) != 0)) =
                      (evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b)
                        (n2l[(UInt32.ofBitVec rhs >>> 1).toNat]?.getD 0#32).toNat ^^
                        ((UInt32.ofBitVec rhs &&& 1) != 0))
                    rw [hlNat', hrNat', hvlEq, hvrEq, Option.getD_some, Option.getD_some]
                    rw [← hlv, ← hrv, ← hl_m, ← hr_m]
                    exact hbit)

/-- WP soundness proof for `cec_sim_chunk` against `cecSimChunkSpec`. -/
public theorem cec_sim_chunk_wp (Γ : Env)
    (hCutWord : Γ.Has "cec_sim_cut_word" cecSimCutWordSpec) :
    ∀ xs m Q X, cecSimChunkSpec xs m Q X →
      Func.wp Γ cec_sim_chunk_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCut, nCone, chunk, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, dimBs, ng, R,
      hcut, hnvBound, hdimNeed, hdimFit, hdimWrap, hlhsLt, hrhsLt,
      haig, hconeInv, hvl, hvr, hm, hQ⟩
  have hmDim : (bytesMem s.dimacs_buf dimBs ⋆
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.cone_buf cone ⋆ R)) m := by
    framecalc using hm
  obtain ⟨vals, tailBs, hvalsLen, htailLen, hmSplit⟩ :=
    dimBs_split_sim hdimNeed hdimFit hmDim
  rw [cecCtxMem_eq_At] at hmSplit
  have hsim := hconeInv.2.2.2.2.2
  unfold Func.wp cec_sim_chunk_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (j, ()) ml =>
          ∃ valsL : List (BitVec 64),
            j.toNat ≤ nCut.toNat ∧
            valsL.length = 1 + nCut.toNat + nCone.toNat ∧
            valsL[0]? = some 0#64 ∧
            (∀ u, u < j.toNat → ∀ b, b < 64 →
              (valsL[1 + u]?.getD 0#64).getLsbD b =
                evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (1 + u)) ∧
            (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
              array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.cone_buf cone ⋆
              array64 s.dimacs_buf valsL ⋆
              bytesMem (s.dimacs_buf + BitVec.ofNat 64 (8 * (1 + nCut.toNat + nCone.toNat)))
                tailBs ⋆ R) ml)
        (fun (j, ()) _ => nCut.toNat - j.toNat)
        (fun J _ => by
          sym =>
            fsteps
            tactic =>
              exact ⟨vals.set 0 0#64, Nat.zero_le _, by simp [hvalsLen],
                List.getElem?_set_self (by omega), fun u hu => by bv_omega,
                by rw [cecCtxMem_eq_At]; framecalc⟩)
        (fun J (j, ()) ml ⟨valsL, hjLe, hvalsL, hv0Eq, hcuts, hml⟩ ih => by
          dsimp only [Blocks.get, Member.here]
          sym =>
            fsteps
            · tactic =>
                have hjLt : j.toNat < nCut.toNat := by bv_omega
                c0_call hCutWord
                dsimp only [T.vals, Arg.val]
                refine ⟨Nat.lt_of_lt_of_le hjLt hcut, ?_⟩
                intro w hw
                have h1j : (1 + j).toNat = 1 + j.toNat := by bv_omega
                have h1jLt : (1 + j).toNat < valsL.length := by omega
                sym =>
                  fsteps
                  · tactic => bv_omega
                  · tactic =>
                      have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                      refine ⟨valsL.set (1 + j.toNat) w, by rw [hj1]; omega,
                        by simp [hvalsL],
                        by rw [List.getElem?_set_ne (by omega)]; exact hv0Eq,
                        ?_, ?_⟩
                      · intro u hu b hb
                        by_cases huj : u = j.toNat
                        · subst huj
                          rw [List.getElem?_set_self (by omega), Option.getD_some,
                            evalSimNode_input hjLt]
                          exact hw b hb
                        · rw [List.getElem?_set_ne (by omega)]
                          exact hcuts u (by omega) b hb
                      · rw [← h1j]; framecalc
            · tactic =>
                have hjEq : j.toNat = nCut.toNat := by bv_omega
                rw [hjEq] at hcuts
                have hbase : ∀ v, v < 1 + nCut.toNat → ∀ b, b < 64 →
                    (valsL[v]?.getD 0#64).getLsbD b =
                      evalSimNode ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) v := by
                  intro v hv b hb
                  cases v with
                  | zero =>
                    rw [hv0Eq, Option.getD_some, BitVec.getLsbD_zero, evalSimNode.eq_1]
                  | succ u =>
                    rw [Nat.add_comm u 1]
                    exact hcuts u (by omega) b hb
                exact wp_sim_chunk_gates cxPtr lhs rhs nCut nCone chunk s newW n2l l2n cone
                  valsL tailBs dimBs ng R ml hcut hnvBound hdimFit hlhsLt hrhsLt haig hconeInv
                  hvl hvr hvalsL htailLen hdimNeed hbase hml hQ)

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
