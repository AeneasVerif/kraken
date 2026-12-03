/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_map_cut_cone
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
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
# WP Soundness Proof for `cec_sim_map_cut_cone` (`Cec.Proofs.ConeSim.cec_sim_map_cut_cone`)

Proves `cec_sim_map_cut_cone_wp` against `cecSimMapCutConeSpec`.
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

private theorem wp_sim_clear_fail {Γ : Env} {Q : Post [.bool, i32]} {X : XPost}
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (cxPtr : BitVec 64) (s sE : CecCtxState) (newW : List (BitVec 64))
    (n2lE l2nE coneE : List (BitVec 32)) (hintsBs : List UInt8) (R : Mem 64 → Prop)
    (nv : BitVec 32) (mE : Mem 64)
    (hsE : sE = { s with hints_pos := sE.hints_pos })
    (hstrE : StreamReadable sE.hints_ptr sE.hints_pos sE.hints_end hintsBs)
    (hpmE : ConePartialMap sE.new_len.toNat sE.new_cap.toNat nv.toNat n2lE l2nE)
    (hmE : (Eq ((toCecCtx sE).toBytes.At cxPtr) ⋆
      array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2lE ⋆
      array (t := i32) s.local_to_node l2nE ⋆ array (t := i32) s.cone_buf coneE ⋆
      bytesMem s.hints_ptr hintsBs ⋆ R) mE)
    (hQ : ∀ (ok : Bool) (nv' : BitVec 32) (s' : CecCtxState)
      (n2l' l2n' cone' : List (BitVec 32)) m',
      s' = { s with hints_pos := s'.hints_pos } →
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      l2n'.length = s.new_cap.toNat →
      cone'.length = s.new_cap.toNat →
      (ok = true → False) →
      (ok = false → LocalClearInv s.new_cap.toNat n2l') →
      (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l' ⋆
        array (t := i32) s.local_to_node l2n' ⋆ array (t := i32) s.cone_buf cone' ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m' →
      Q (ok, nv', ()) m')
    (hconeLen : coneE.length = s.new_cap.toNat) :
    wp Γ Q X
      (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
        "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) fun _ =>
        Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0#32, ())) mE := by
  c0_call hClear
  have hncE : sE.new_cap = s.new_cap := by rw [hsE]
  have hn2lE : sE.node_to_local = s.node_to_local := by rw [hsE]
  have hl2nE : sE.local_to_node = s.local_to_node := by rw [hsE]
  refine ⟨sE, n2lE, l2nE,
    array64 s.new_aig newW ⋆ array (t := i32) s.cone_buf coneE ⋆
      bytesMem s.hints_ptr hintsBs ⋆ R,
    hpmE, ?_, ?_⟩
  · rw [cecCtxMem_eq_At, hn2lE, hl2nE]
    framecalc using hmE
  · intro n2l' m' hclr' hm'
    sym =>
      fsteps
      tactic =>
        refine hQ false 0#32 sE n2l' l2nE coneE m' hsE hstrE
          (by rw [← hncE]; exact hpmE.2.1) hconeLen (fun h => by cases h)
          (fun _ => by rwa [← hncE]) ?_
        rw [hn2lE, hl2nE] at hm'
        framecalc using hm'

private theorem wp_sim_cone_loop {Γ : Env} {Q : Post [.bool, i32]} {X : XPost}
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (cxPtr : BitVec 64) (nCut nCone nv initNd : BitVec 32)
    (s s1 : CecCtxState) (newW : List (BitVec 64))
    (n2l1 l2n1 cone1 : List (BitVec 32)) (hintsBs : List UInt8) (ng : Aig)
    (R : Mem 64 → Prop) (m1 : Mem 64)
    (hnew1 : 1 ≤ s.new_len.toNat)
    (hnewLe : s.new_len.toNat ≤ s.new_cap.toNat)
    (hnvBound : 1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat)
    (haig : NewAigInv s newW ng)
    (hconeLen : cone1.length = s.new_cap.toNat)
    (hs1Eq : s1 = { s with hints_pos := s1.hints_pos })
    (hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs)
    (hcm : SimCutMapInv s.new_len.toNat s.new_cap.toNat nCut.toNat nv.toNat n2l1 l2n1)
    (hm1 : (Eq ((toCecCtx s1).toBytes.At cxPtr) ⋆
      array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l1 ⋆
      array (t := i32) s.local_to_node l2n1 ⋆ array (t := i32) s.cone_buf cone1 ⋆
      bytesMem s.hints_ptr hintsBs ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (nv' : BitVec 32) (s' : CecCtxState)
      (n2l' l2n' cone' : List (BitVec 32)) m',
      s' = { s with hints_pos := s'.hints_pos } →
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      l2n'.length = s.new_cap.toNat →
      cone'.length = s.new_cap.toNat →
      (ok = true → SimCutConeInv s ng nCut.toNat nCone.toNat nv'.toNat n2l' l2n' cone') →
      (ok = false → LocalClearInv s.new_cap.toNat n2l') →
      (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l' ⋆
        array (t := i32) s.local_to_node l2n' ⋆ array (t := i32) s.cone_buf cone' ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m' →
      Q (ok, nv', ()) m') :
    wp Γ Q X
      (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [.bool])
        "cec_read_cone" (Arg.var cxPtr, Arg.var nCone, ()) fun p_3 =>
        Expr.jnz (Arg.var (t := .bool) p_3.1)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var cxPtr, Arg.imm (t := i64) 72, ())⟩ fun p_5 =>
            Expr.load i64 (Arg.var p_5.1) fun ld_3 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var cxPtr, Arg.imm (t := i64) 120, ())⟩ fun p_6 =>
            Expr.load i64 (Arg.var p_6.1) fun ld_4 =>
            Expr.group (sig := [[i32, i32, i32]])
              (fun Js => Blocks.cons
                (fun q =>
                  Expr.let_ ⟨OpCode.cmp .ult i32 .bool rfl,
                    (Arg.var q.2.1, Arg.var nCone, ())⟩ fun p_10 =>
                  Expr.jnz (Arg.var (t := .bool) p_10.1)
                    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var q.2.1, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.add i64, (Arg.var ld_4, Arg.var p.1, ())⟩ fun p =>
                      Expr.load i32 (Arg.var p.1) fun ld_5 =>
                      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩ fun p =>
                      Expr.let_ ⟨OpCode.add i64,
                        (Arg.var s.node_to_local, Arg.var p.1, ())⟩ fun p =>
                      Expr.load i32 (Arg.var p.1) fun ld_6 =>
                      Expr.let_ ⟨OpCode.cmp .ne i32 .bool rfl,
                        (Arg.var ld_6, Arg.imm (t := i32) 4294967295, ())⟩ fun p_11 =>
                      Expr.jnz (Arg.var (t := .bool) p_11.1)
                        (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
                          "cec_clear_local" (Arg.var cxPtr, Arg.var q.1, ()) fun _ =>
                          Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0, ()))
                        (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 8, ())⟩
                            fun p =>
                          Expr.let_ ⟨OpCode.add i64, (Arg.var ld_3, Arg.var p.1, ())⟩ fun p =>
                          Expr.load i64 (Arg.var p.1) fun ld_7 =>
                          Expr.let_ ⟨OpCode.and i64,
                            (Arg.var ld_7, Arg.imm (t := i64) 4294967295, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.1, ())⟩ fun p_12 =>
                          Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm (t := i32) 32, ())⟩ fun p_sh =>
                          Expr.let_ ⟨OpCode.lshr i64, (Arg.var ld_7, Arg.var p_sh.1, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.1, ())⟩ fun p_13 =>
                          Expr.group (sig := [[]])
                            (fun _ => Blocks.cons
                              (fun _ =>
                                Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
                                  "cec_clear_local" (Arg.var cxPtr, Arg.var q.1, ()) fun _ =>
                                  Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0, ()))
                              Blocks.nil)
                            fun Js_1 =>
                            Expr.let_ ⟨OpCode.lshr i32,
                              (Arg.var p_12.1, Arg.imm (t := i32) 1, ())⟩ fun p =>
                            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.1, ())⟩ fun p =>
                            Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩
                              fun p =>
                            Expr.let_ ⟨OpCode.add i64,
                              (Arg.var s.node_to_local, Arg.var p.1, ())⟩ fun p =>
                            Expr.load i32 (Arg.var p.1) fun ld_8 =>
                            Expr.let_ ⟨OpCode.cmp .eq i32 .bool rfl,
                              (Arg.var ld_8, Arg.imm (t := i32) 4294967295, ())⟩ fun p_14 =>
                            Expr.jnz (Arg.var (t := .bool) p_14.1)
                              (Expr.jump Js_1.1 ())
                              (Expr.let_ ⟨OpCode.lshr i32,
                                (Arg.var p_13.1, Arg.imm (t := i32) 1, ())⟩ fun p =>
                              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.1, ())⟩ fun p =>
                              Expr.let_ ⟨OpCode.mul i64, (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩
                                fun p =>
                              Expr.let_ ⟨OpCode.add i64,
                                (Arg.var s.node_to_local, Arg.var p.1, ())⟩ fun p =>
                              Expr.load i32 (Arg.var p.1) fun ld_9 =>
                              Expr.let_ ⟨OpCode.cmp .eq i32 .bool rfl,
                                (Arg.var ld_9, Arg.imm (t := i32) 4294967295, ())⟩ fun p_15 =>
                              Expr.jnz (Arg.var (t := .bool) p_15.1)
                                (Expr.jump Js_1.1 ())
                                (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p =>
                                  Expr.let_ ⟨OpCode.mul i64,
                                    (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩ fun p =>
                                  Expr.let_ ⟨OpCode.add i64,
                                    (Arg.var s.node_to_local, Arg.var p.1, ())⟩ fun p =>
                                  Expr.store (t := i32) (Arg.var q.1) (Arg.var p.1)
                                    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var q.1, ())⟩ fun p =>
                                      Expr.let_ ⟨OpCode.mul i64,
                                        (Arg.var p.1, Arg.imm (t := i64) 4, ())⟩ fun p =>
                                      Expr.let_ ⟨OpCode.add i64,
                                        (Arg.var s.local_to_node, Arg.var p.1, ())⟩ fun p =>
                                      Expr.store (t := i32) (Arg.var ld_5) (Arg.var p.1)
                                        (Expr.let_ ⟨OpCode.add i32,
                                          (Arg.var q.1, Arg.imm (t := i32) 1, ())⟩ fun p_16 =>
                                          Expr.let_ ⟨OpCode.add i32,
                                            (Arg.var q.2.1, Arg.imm (t := i32) 1, ())⟩ fun p_17 =>
                                          Expr.jump Js.1
                                            (Arg.var p_16.1, Arg.var p_17.1, Arg.var ld_5, ())))))))
                    (Expr.ret (Arg.imm (t := .bool) true, Arg.var q.1, ())))
                Blocks.nil)
              fun Js => Expr.jump Js.1
                (Arg.var nv, Arg.imm (t := i32) 0, Arg.var initNd, ()))
          (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
            "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) fun _ =>
            Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0, ()))) m1 := by
  have hrcPre : (cecCtxMem cxPtr s1 ⋆ array (t := i32) s1.cone_buf cone1 ⋆
      bytesMem s1.hints_ptr hintsBs ⋆
      (array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l1 ⋆
        array (t := i32) s.local_to_node l2n1 ⋆ R)) m1 := by
    rw [cecCtxMem_eq_At]
    rw [show s1.cone_buf = s.cone_buf by rw [hs1Eq],
      show s1.hints_ptr = s.hints_ptr by rw [hs1Eq]]
    framecalc using hm1
  c0_call hReadCone
  have hcone1Le : s1.new_len.toNat ≤ cone1.length := by
    rw [show s1.new_len = s.new_len by rw [hs1Eq], hconeLen]; exact hnewLe
  refine ⟨s1, hintsBs, cone1, _, hstr1, hcone1Le, hrcPre, ?_⟩
  intro okRc s2 cone2 m2 hm2 hcone2Len hrcOk hrcFail
  sym =>
    fsteps
    · tactic =>
        obtain ⟨hpos2, hs2Eq, hread2⟩ := hrcOk ‹okRc = true›
        have hs1_nl : s1.new_len = s.new_len := by rw [hs1Eq]
        have hs1_np : s1.n_pi = s.n_pi := by rw [hs1Eq]
        have hs1_cb : s1.cone_buf = s.cone_buf := by rw [hs1Eq]
        have hs1_hp : s1.hints_ptr = s.hints_ptr := by rw [hs1Eq]
        have hs2Eq' : s2 = { s with hints_pos := s2.hints_pos } := by rw [← hs2Eq, hs1Eq]
        have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs := by
          rw [← hs2Eq]; dsimp only
          have h4 : (4 * nCone.toNat) < 2 ^ 64 := by have := hread2.2.1; omega
          have hposTo : s2.hints_pos.toNat = s1.hints_pos.toNat + 4 * nCone.toNat := by
            rw [hpos2, BitVec.toNat_add, BitVec.toNat_ofNat]
            have := hread2.1; have := hread2.2.1
            have := hstr1.1; have := hstr1.2.1; have := hstr1.2.2; have := s1.hints_end.isLt
            rw [Nat.mod_eq_of_lt (by omega : 4 * nCone.toNat < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega)
          refine ⟨by have := hstr1.1; omega, ?_, hstr1.2.2⟩
          have := hread2.1; have := hread2.2.1
          have := hstr1.1; have := hstr1.2.1; have := hstr1.2.2; rw [hposTo]; omega
        have hcbv : ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone2 := by
          rw [← hs1_np, ← hs1_nl]
          exact hread2.2.2.1
        have hcone2Len' : cone2.length = s.new_cap.toNat := hcone2Len.trans hconeLen
        have hs2_nl : s2.new_len = s.new_len := by rw [hs2Eq']
        have hs2_nc : s2.new_cap = s.new_cap := by rw [hs2Eq']
        have hs2_na : s2.new_aig = s.new_aig := by rw [hs2Eq']
        have hs2_n2l : s2.node_to_local = s.node_to_local := by rw [hs2Eq']
        have hs2_l2n : s2.local_to_node = s.local_to_node := by rw [hs2Eq']
        have hs2_cb : s2.cone_buf = s.cone_buf := by rw [hs2Eq']
        have hs2_hp : s2.hints_ptr = s.hints_ptr := by rw [hs2Eq']
        have hm2_at : (Eq ((toCecCtx s2).toBytes.At cxPtr) ⋆
            array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l1 ⋆
            array (t := i32) s.local_to_node l2n1 ⋆ array (t := i32) s.cone_buf cone2 ⋆
            bytesMem s.hints_ptr hintsBs ⋆ R) m2 := by
          rw [cecCtxMem_eq_At] at hm2
          rw [hs1_cb, hs1_hp] at hm2
          framecalc using hm2
        sym =>
          fsteps_nogrp
          tactic =>
            refine wp_loop_inv (ts := [i32, i32, i32])
              (fun (nvL, i, _nd, ()) ml =>
                ∃ (n2lL l2nL : List (BitVec 32)),
                  i.toNat ≤ nCone.toNat ∧
                  nvL.toNat = 1 + nCut.toNat + i.toNat ∧
                  ConePartialMap s.new_len.toNat s.new_cap.toNat nvL.toNat n2lL l2nL ∧
                  SimCutOk ng n2lL l2nL cone2 nCut.toNat i.toNat ∧
                  (Eq ((toCecCtx s2).toBytes.At cxPtr) ⋆
                    array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2lL ⋆
                    array (t := i32) s.local_to_node l2nL ⋆ array (t := i32) s.cone_buf cone2 ⋆
                    bytesMem s.hints_ptr hintsBs ⋆ R) ml)
              (fun (_nvL, i, _, ()) _ => nCone.toNat - i.toNat)
              (fun J_1 _ => by
                sym =>
                  fsteps
                  tactic =>
                    exact ⟨n2l1, l2n1, Nat.zero_le _, hcm.1, hcm.2.1,
                      simCutOk_base haig hcm, hm2_at⟩)
              (fun J_1 (nvL, i, _nd, ()) ml ⟨n2lL, l2nL, hiLe, hnvEq, hpmL, hsimL, hml⟩ ih => by
                have hclearCone : ∀ mE,
                    (Eq ((toCecCtx s2).toBytes.At cxPtr) ⋆
                      array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2lL ⋆
                      array (t := i32) s.local_to_node l2nL ⋆
                      array (t := i32) s.cone_buf cone2 ⋆
                      bytesMem s.hints_ptr hintsBs ⋆ R) mE →
                    wp Γ Q X
                      (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
                        "cec_clear_local" (Arg.var cxPtr, Arg.var nvL, ()) fun _ =>
                        Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0#32, ())) mE :=
                  fun mE hmE => wp_sim_clear_fail hClear cxPtr s s2 newW n2lL l2nL cone2 hintsBs
                    R nvL mE hs2Eq' hstr2 (by rw [hs2_nl, hs2_nc]; exact hpmL) hmE
                    (fun ok nv' s' n2l' l2n' cone' m' hs' hstr' hl2n' hcone' hOkF hFail =>
                      hQ ok nv' s' n2l' l2n' cone' m' hs' hstr' hl2n' hcone'
                        (fun ht => False.elim (hOkF ht)) hFail) hcone2Len'
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hiLt : i.toNat < nCone.toNat := by bv_omega
                      obtain ⟨nd, hconeI, hndPi, hndLen⟩ := hcbv.2.2.1 i.toNat hiLt
                      have hconeLt : i.toNat < cone2.length :=
                        (List.getElem?_eq_some_iff.mp hconeI).1
                      have hconeAt : cone2[i.toNat]'hconeLt = nd :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem hconeLt, hconeI])
                      have hndN2l : nd.toNat < n2lL.length := by
                        rw [hpmL.1]; have := hpmL.2.2.2.1; omega
                      have hngA : ng.A = s.n_pi.toNat := haig.2.1.symm
                      have hngSz : ng.A + 1 + ng.nodes.size = s.new_len.toNat := haig.2.2.1.symm
                      obtain ⟨gate, hngGate, hnewWGate, _⟩ :=
                        haig.2.2.2.2.2.2 nd.toNat (by omega) hndLen
                      have hndNewW : nd.toNat < newW.length :=
                        (List.getElem?_eq_some_iff.mp hnewWGate).1
                      have hidx : nd.toNat - (ng.A + 1) < ng.nodes.size := by omega
                      have hwfGate := haig.1 (nd.toNat - (ng.A + 1)) hidx
                      have hgAt : ng.nodes[nd.toNat - (ng.A + 1)]'hidx = gate :=
                        Option.some.inj (by rw [← Array.getElem?_eq_getElem hidx, hngGate])
                      rw [hgAt] at hwfGate
                      have hl0Lt : (gate.1 >>> 1).toNat < s.new_len.toNat := by omega
                      have hl1Lt : (gate.2 >>> 1).toNat < s.new_len.toNat := by omega
                      have hl0N2l : (gate.1 >>> 1).toNat < n2lL.length := by
                        rw [hpmL.1]; have := hpmL.2.2.2.1; omega
                      have hl1N2l : (gate.2 >>> 1).toNat < n2lL.length := by
                        rw [hpmL.1]; have := hpmL.2.2.2.1; omega
                      have hdec : decodeGate64 (newW[nd.toNat]?.getD 0#64) = gate := by
                        rw [hnewWGate, Option.getD_some, decodeGate64_encodeGate64]
                      sym =>
                        fsteps
                        · tactic => exact hclearCone _ hml
                        · tactic =>
                            have hndNone : n2lL[nd.toNat]? = some cecNone32 := by
                              have hndConeIdx : (cone2[i.toNat]'hconeLt).toNat < n2lL.length := by
                                simpa only [hconeAt] using hndN2l
                              have h : n2lL[(cone2[i.toNat]'hconeLt).toNat]'hndConeIdx =
                                  4294967295#32 := ‹_›
                              have hget : n2lL[nd.toNat]'hndN2l = 4294967295#32 := by
                                simpa only [hconeAt] using h
                              rw [List.getElem?_eq_getElem hndN2l, hget]; rfl
                            have hnvLt : nvL.toNat < s.new_len.toNat := by omega
                            have hnvL2n : nvL.toNat < l2nL.length := by
                              rw [hpmL.2.1]; have := hpmL.2.2.2.1; omega
                            have hndConeLt : (cone2[i.toNat]'hconeLt).toNat < newW.length := by
                              simpa only [hconeAt] using hndNewW
                            have hnewConeAt :
                                newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt =
                                  encodeGate64 gate.1 gate.2 := by
                              simp only [hconeAt]
                              exact Option.some.inj
                                (by rw [← List.getElem?_eq_getElem hndNewW, hnewWGate])
                            have hl0Val :
                                BitVec.setWidth 32
                                    (newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt &&&
                                      4294967295#64) =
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
                              rw [hnewConeAt, h1]; exact h2
                            have hl1Val :
                                BitVec.setWidth 32
                                    (newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt >>> 32) =
                                  gate.2.toBitVec := by
                              have h2 := congrArg (UInt32.toBitVec ∘ Prod.snd)
                                (decodeGate64_encodeGate64 gate.1 gate.2)
                              rw [hnewConeAt]; exact h2
                            have hl0Nat :
                                (newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt &&&
                                    4294967295#64).toNat % 2 ^ 32 / 2 ^ 1 =
                                  (gate.1 >>> 1).toNat := by
                              have h := congrArg (fun v : BitVec 32 => v.toNat / 2) hl0Val
                              rw [BitVec.toNat_setWidth, BitVec.toNat_and] at h
                              simpa [Nat.shiftRight_eq_div_pow, UInt32.toNat_shiftRight] using h
                            have hl1Nat :
                                (newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt).toNat / 2 ^ 32 %
                                    2 ^ 32 / 2 ^ 1 =
                                  (gate.2 >>> 1).toNat := by
                              have h := congrArg (fun v : BitVec 32 => v.toNat / 2) hl1Val
                              simpa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                                Nat.shiftRight_eq_div_pow, UInt32.toNat_shiftRight] using h
                            have hl0Idx :
                                (BitVec.setWidth 32
                                    (newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt &&&
                                      4294967295#64) >>> 1).toNat < n2lL.length := by
                              rw [hl0Val]; exact hl0N2l
                            have hl1Idx :
                                (BitVec.setWidth 32
                                    (newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt >>> 32) >>>
                                    1).toNat < n2lL.length := by
                              rw [hl1Val]; exact hl1N2l
                            have hndIdx : (cone2[i.toNat]'hconeLt).toNat < n2lL.length := by
                              simpa only [hconeAt] using hndN2l
                            sym =>
                              fsteps
                              · tactic => exact hclearCone _ hml
                              · tactic => exact hclearCone _ hml
                              · tactic => bv_omega
                              · tactic =>
                                  have hne0' : ¬n2lL[(newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt
                                      &&& 4294967295#64).toNat % 2 ^ 32 / 2 ^ 1]'(by
                                        rw [hl0Nat]; exact hl0N2l) = 4294967295#32 := ‹_›
                                  have hne1' : ¬n2lL[(newW[(cone2[i.toNat]'hconeLt).toNat]'hndConeLt
                                      ).toNat / 2 ^ 32 % 2 ^ 32 / 2 ^ 1]'(by
                                        rw [hl1Nat]; exact hl1N2l) = 4294967295#32 := ‹_›
                                  have hne0 : n2lL[(gate.1 >>> 1).toNat]'hl0N2l ≠
                                      4294967295#32 := by
                                    simpa only [hl0Nat] using hne0'
                                  have hne1 : n2lL[(gate.2 >>> 1).toNat]'hl1N2l ≠
                                      4294967295#32 := by
                                    simpa only [hl1Nat] using hne1'
                                  have hv0Ne : n2lL[(gate.1 >>> 1).toNat]? ≠ some cecNone32 := by
                                    intro heq
                                    rw [List.getElem?_eq_getElem hl0N2l] at heq
                                    exact hne0 (Option.some.inj heq)
                                  have hv1Ne : n2lL[(gate.2 >>> 1).toNat]? ≠ some cecNone32 := by
                                    intro heq
                                    rw [List.getElem?_eq_getElem hl1N2l] at heq
                                    exact hne1 (Option.some.inj heq)
                                  have hv0 : ∃ v0, n2lL[(gate.1 >>> 1).toNat]? = some v0 ∧
                                      v0 ≠ cecNone32 :=
                                    ⟨n2lL[(gate.1 >>> 1).toNat]'hl0N2l,
                                      List.getElem?_eq_getElem hl0N2l, fun h => hv0Ne (by
                                        rw [List.getElem?_eq_getElem hl0N2l, h])⟩
                                  have hv1 : ∃ v1, n2lL[(gate.2 >>> 1).toNat]? = some v1 ∧
                                      v1 ≠ cecNone32 :=
                                    ⟨n2lL[(gate.2 >>> 1).toNat]'hl1N2l,
                                      List.getElem?_eq_getElem hl1N2l, fun h => hv1Ne (by
                                        rw [List.getElem?_eq_getElem hl1N2l, h])⟩
                                  rcases hv0 with ⟨v0, hv0Eq, hv0Ne'⟩
                                  rcases hv1 with ⟨v1, hv1Eq, hv1Ne'⟩
                                  have hstep := simCutOk_step haig hnvEq hnvLt hpmL hsimL hconeI
                                    hndPi hndLen hndNone hngGate hv0Eq hv0Ne' hv1Eq hv1Ne'
                                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                  have hnv1 : (nvL + 1).toNat = nvL.toNat + 1 := by
                                    have := s.new_len.isLt; bv_omega
                                  have hnvOf : BitVec.ofNat 32 nvL.toNat = nvL :=
                                    BitVec.eq_of_toNat_eq
                                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nvL.isLt])
                                  refine ⟨n2lL.set nd.toNat nvL, l2nL.set nvL.toNat nd,
                                    by rw [hi1]; omega, by rw [hnv1, hi1]; omega,
                                    by rw [hnv1]; simpa only [hnvOf] using hstep.1,
                                    by rw [hi1]; simpa only [hnvOf] using hstep.2, ?_⟩
                                  rw [← hconeAt, ← hnvOf]
                                  framecalc
                  · tactic =>
                      have hiEq : i.toNat = nCone.toNat := by bv_omega
                      refine hQ true nvL s2 n2lL l2nL cone2 ml hs2Eq' hstr2
                        hpmL.2.1 hcone2Len'
                        (fun _ => ⟨by omega, hpmL, hsimL.zero_l2n, hsimL.zero_n2l, hcbv,
                          by rwa [← hiEq]⟩)
                        (fun h => by cases h)
                        (by rw [cecCtxMem_eq_At]
                            framecalc using hml))
    · tactic =>
        obtain ⟨hs2Eq, hlo, hhi⟩ := hrcFail ‹okRc = false›
        have hs1_cb : s1.cone_buf = s.cone_buf := by rw [hs1Eq]
        have hs1_hp : s1.hints_ptr = s.hints_ptr := by rw [hs1Eq]
        have hs2Eq' : s2 = { s with hints_pos := s2.hints_pos } := by rw [← hs2Eq, hs1Eq]
        have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs := by
          rw [← hs2Eq]; exact ⟨hlo, hhi, hstr1.2.2⟩
        have hcone2Len' : cone2.length = s.new_cap.toNat := hcone2Len.trans hconeLen
        have hm2_at : (Eq ((toCecCtx s2).toBytes.At cxPtr) ⋆
            array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l1 ⋆
            array (t := i32) s.local_to_node l2n1 ⋆ array (t := i32) s.cone_buf cone2 ⋆
            bytesMem s.hints_ptr hintsBs ⋆ R) m2 := by
          rw [cecCtxMem_eq_At] at hm2
          rw [hs1_cb, hs1_hp] at hm2
          framecalc using hm2
        exact wp_sim_clear_fail hClear cxPtr s s2 newW n2l1 l2n1 cone2 hintsBs R nv m2
          hs2Eq' hstr2 (by rw [show s2.new_len = s.new_len by rw [hs2Eq'],
            show s2.new_cap = s.new_cap by rw [hs2Eq']]; exact hcm.2.1)
          hm2_at
          (fun ok nv' s' n2l' l2n' cone' m' hs' hstr' hl2n' hcone' hOkF hFail =>
            hQ ok nv' s' n2l' l2n' cone' m' hs' hstr' hl2n' hcone'
              (fun ht => False.elim (hOkF ht)) hFail) hcone2Len'

/-- WP soundness proof for `cec_sim_map_cut_cone` against `cecSimMapCutConeSpec`. -/
public theorem cec_sim_map_cut_cone_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec) :
    ∀ xs m Q X, cecSimMapCutConeSpec xs m Q X →
      Func.wp Γ cec_sim_map_cut_cone_body xs m Q X := by
  rintro ⟨cxPtr, nCut, nCone, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, hintsBs, ng, R,
      hnew1, hnewLe, hnvBound, haig, hclr, hl2nLen, hconeLen, hstr, hm, hQ⟩
  have hcapLt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hn2lLen : n2l.length = s.new_cap.toNat := hclr.1
  have h0n2l : (0 : Nat) < n2l.length := by omega
  have h0l2n : (0 : Nat) < l2n.length := by omega
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_sim_map_cut_cone_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32, i32, .bool, i32])
        (fun (nv, k, _ok, _nd, ()) ml =>
          ∃ (sL : CecCtxState) (n2lL l2nL : List (BitVec 32)),
            k.toNat ≤ nCut.toNat ∧
            sL = { s with hints_pos := sL.hints_pos } ∧
            StreamReadable sL.hints_ptr sL.hints_pos sL.hints_end hintsBs ∧
            SimCutMapInv s.new_len.toNat s.new_cap.toNat k.toNat nv.toNat n2lL l2nL ∧
            (Eq ((toCecCtx sL).toBytes.At cxPtr) ⋆
              array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2lL ⋆
              array (t := i32) s.local_to_node l2nL ⋆ array (t := i32) s.cone_buf cone ⋆
              bytesMem s.hints_ptr hintsBs ⋆ R) ml)
        (fun (_nv, k, _ok, _nd, ()) _ => nCut.toNat - k.toNat)
        (fun J _ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨s, n2l.set 0 0#32, l2n.set 0 0#32, Nat.zero_le _, rfl, hstr,
                simCutMapInv_init_zero hnew1 hnewLe hcapLt hclr hl2nLen, ?_⟩
              framecalc)
        (fun J (nv, k, _ok, _nd, ()) ml ⟨sL, n2lL, l2nL, hkLe, hsEq, hstrL, hcmL, hml⟩ ih => by
          have hclearExit : ∀ (sE : CecCtxState) (mE : Mem 64),
              sE = { s with hints_pos := sE.hints_pos } →
              StreamReadable sE.hints_ptr sE.hints_pos sE.hints_end hintsBs →
              (Eq ((toCecCtx sE).toBytes.At cxPtr) ⋆
                array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2lL ⋆
                array (t := i32) s.local_to_node l2nL ⋆ array (t := i32) s.cone_buf cone ⋆
                bytesMem s.hints_ptr hintsBs ⋆ R) mE →
              wp Γ Q X
                (Expr.call (rs := [.bool, i32]) (as := [i64, i32]) (bs := [])
                  "cec_clear_local" (Arg.var cxPtr, Arg.var nv, ()) fun _ =>
                  Expr.ret (Arg.imm (t := .bool) false, Arg.imm (t := i32) 0#32, ())) mE :=
            fun sE mE hsE hstrE hmE =>
              wp_sim_clear_fail hClear cxPtr s sE newW n2lL l2nL cone hintsBs R nv mE
                hsE hstrE (by rw [show sE.new_len = s.new_len by rw [hsE],
                  show sE.new_cap = s.new_cap by rw [hsE]]; exact hcmL.2.1)
                hmE
                (fun ok nv' s' n2l' l2n' cone' m' hs' hstr' hl2n' hcone' hOkF hFail =>
                  hQ ok nv' s' n2l' l2n' cone' m' hs' hstr' hl2n' hcone'
                    (fun ht => False.elim (hOkF ht)) hFail) hconeLen
          sym =>
            fsteps
            · tactic =>
                have hkLt : k.toNat < nCut.toNat := by bv_omega
                c0_call hHint
                dsimp only [vals, Arg.val]
                have hptrEq : sL.hints_ptr = s.hints_ptr := by rw [hsEq]
                refine ⟨sL, hintsBs,
                  array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2lL ⋆
                    array (t := i32) s.local_to_node l2nL ⋆ array (t := i32) s.cone_buf cone ⋆ R,
                  hstrL.1, hstrL.2.2, ?_, ?_⟩
                · rw [cecCtxMem_eq_At, hptrEq]; framecalc using hml
                · by_cases hrem : sL.hints_pos.toNat ≤ sL.hints_end.toNat ∧
                      4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat
                  · simp only [hrem]
                    intro m1 hm1
                    generalize hndDef :
                      (rd32At hintsBs (sL.hints_pos.toNat - sL.hints_ptr.toNat)).toBitVec = nd
                    let s1 : CecCtxState := { sL with hints_pos := sL.hints_pos + 4#64 }
                    have hs1Eq : s1 = { s with hints_pos := s1.hints_pos } := by
                      dsimp only [s1]; rw [hsEq]
                    have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs :=
                      streamReadable_advance hstrL hrem.2
                    rw [cecCtxMem_eq_At, hptrEq] at hm1
                    sym =>
                      fsteps
                      · tactic => exact hclearExit s1 m1 hs1Eq hstr1 (by framecalc using hm1)
                      · tactic => exact hclearExit s1 m1 hs1Eq hstr1 (by framecalc using hm1)
                      · tactic =>
                          have hndPos : 0 < nd.toNat := by bv_omega
                          have hndLt : nd.toNat < s.new_len.toNat := by
                            have h1 : sL.new_len = s.new_len := by rw [hsEq]
                            rw [← h1]; bv_omega
                          have hndN2l : nd.toNat < n2lL.length := by rw [hcmL.2.1.1]; omega
                          have hnvLt : nv.toNat < s.new_len.toNat := by
                            have := hcmL.1; omega
                          have hnvL2n : nv.toNat < l2nL.length := by rw [hcmL.2.1.2.1]; omega
                          sym =>
                            fsteps
                            · tactic => exact hclearExit s1 m1 hs1Eq hstr1 (by framecalc using hm1)
                            · tactic => bv_omega
                            · tactic =>
                                have hk1 : (k + 1).toNat = k.toNat + 1 := by
                                  have := s.new_len.isLt; bv_omega
                                have hnv1 : (nv + 1).toNat = nv.toNat + 1 := by
                                  have := s.new_len.isLt; bv_omega
                                have hndNone : n2lL[nd.toNat]? = some cecNone32 := by
                                  have heq : n2lL[nd.toNat]'hndN2l = 4294967295#32 := by bv_omega
                                  rw [List.getElem?_eq_getElem hndN2l, heq]; rfl
                                have hnvOf : BitVec.ofNat 32 nv.toNat = nv :=
                                  BitVec.eq_of_toNat_eq
                                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nv.isLt])
                                have hcmNext :
                                    SimCutMapInv s.new_len.toNat s.new_cap.toNat
                                      (k + 1).toNat (nv + 1).toNat
                                      (n2lL.set nd.toNat nv) (l2nL.set nv.toNat nd) := by
                                  rw [hk1, hnv1]
                                  simpa only [hnvOf] using
                                    simCutMapInv_insert hcmL hnvLt hcapLt hndPos hndLt hndNone
                                refine ⟨s1, n2lL.set nd.toNat nv, l2nL.set nv.toNat nd,
                                  by rw [hk1]; omega, hs1Eq, hstr1, hcmNext, ?_⟩
                                framecalc
                  · simp only [hrem, ↓reduceIte]
                    sym =>
                      fsteps
                      tactic => exact hclearExit sL ml hsEq hstrL (by framecalc using hml)
            · tactic =>
                have hkEq : k.toNat = nCut.toNat := by bv_omega
                rw [hkEq] at hcmL
                dsimp only
                exact wp_sim_cone_loop hReadCone hClear cxPtr nCut nCone nv _nd s sL newW
                  n2lL l2nL cone hintsBs ng R ml hnew1 hnewLe hnvBound haig hconeLen
                  hsEq hstrL hcmL hml hQ)

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
