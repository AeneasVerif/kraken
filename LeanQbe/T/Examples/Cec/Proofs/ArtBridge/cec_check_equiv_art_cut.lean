/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_olit
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_targets
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_commit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
import LeanQbe.T.Examples.Cec.Proofs.ArtBridge.Basic
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP Proof of `cec_check_equiv_art_cut` (`Proofs.ArtBridge.cec_check_equiv_art_cut`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Src.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Driver

private theorem cut_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem cut_work_unpack
    {Ctx A1 A2 A3 A4 A5 D0 D1 D2 D3 D4 D5 B1 B2 B3 B4 B5 H0 H1 H2 H3 H4 H5 H6 H7 C :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆
      B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆ C) m) :
    (Ctx ⋆ D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5 ⋆ H2 ⋆ H3 ⋆
      ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C) ⋆
        H0 ⋆ H1 ⋆ H4 ⋆ H5 ⋆ H6 ⋆ H7)) m := by
  have h1 : (Ctx ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C)) m :=
    cut_sep_of_eq h (by ac_rfl)
  exact cut_sep_of_eq h1 (by ac_rfl)

private theorem cut_work_repack
    {Ctx A1 A2 A3 A4 A5 D0 D1 D2 D3 D4 D5 B1 B2 B3 B4 B5 H0 H1 H2 H3 H4 H5 H6 H7 C :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5 ⋆ H2 ⋆ H3 ⋆
      ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C) ⋆
        H0 ⋆ H1 ⋆ H4 ⋆ H5 ⋆ H6 ⋆ H7)) m) :
    (Ctx ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆
      B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆ C) m := by
  have h1 : (Ctx ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C)) m :=
    cut_sep_of_eq h (by ac_rfl)
  exact cut_sep_of_eq h1 (by ac_rfl)

private theorem wp_cut_cmp_ne20_jnz {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {ret : BitVec 64} {k : Expr Val Cont [.bool]} {m : Mem 64}
    (hNe : ret ≠ 20#64 → Q (false, ()) m)
    (hEq : ret = 20#64 → wp Γ Q X k m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
          args := (Arg.var ret, Arg.imm 20#64, ()) }
        fun p => Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm false, ())) k) m := by
  change ((ret != 20#64) = true → Q (false, ()) m) ∧ ((ret != 20#64) = false → wp Γ Q X k m)
  exact ⟨fun h => hNe (by simpa using h), fun h => hEq (by simpa using h)⟩

private theorem wp_cut_fill_desc {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {cxPtr hdPtr descPtr aigPtr olitPtr aigP0 olitP0 arWorkPtr arWorkCap : BitVec 64}
    {nCut nCone w M0 I0 A0 O0 : BitVec 32} {sCur : CecCtxState}
    {RdescO : Mem 64 → Prop} {m : Mem 64}
    {K : Tup Val [i64] → Expr Val Cont [.bool]}
    (hm : (Eq ((toCecCtx sCur).toBytes.At cxPtr) ⋆
        cell64 descPtr aigP0 ⋆ cell64 (descPtr + 8#64) olitP0 ⋆
        cell (t := i32) (descPtr + 16#64) M0 ⋆
        cell (t := i32) (descPtr + 20#64) I0 ⋆
        cell (t := i32) (descPtr + 24#64) A0 ⋆
        cell (t := i32) (descPtr + 28#64) O0 ⋆
        cell64 (hdPtr + 16#64) arWorkPtr ⋆
        cell64 (hdPtr + 24#64) arWorkCap ⋆ RdescO) m)
    (hCont : ∀ m',
      (Eq ((toCecCtx sCur).toBytes.At cxPtr) ⋆
        cell64 descPtr aigPtr ⋆ cell64 (descPtr + 8#64) olitPtr ⋆
        cell (t := i32) (descPtr + 16#64) (nCut + nCone) ⋆
        cell (t := i32) (descPtr + 20#64) nCut ⋆
        cell (t := i32) (descPtr + 24#64) nCone ⋆
        cell (t := i32) (descPtr + 28#64) (2#32 * w) ⋆
        cell64 (hdPtr + 16#64) arWorkPtr ⋆
        cell64 (hdPtr + 24#64) arWorkCap ⋆ RdescO) m' →
      wp Γ Q X
        (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
          "arisca_full_solve_and_check_aig"
          (Arg.var descPtr, Arg.imm 2#64, Arg.var sCur.vm_ctx, Arg.var sCur.wasm_fuel,
            Arg.var arWorkPtr, Arg.var arWorkCap, ()) K) m') :
    wp Γ Q X
      (Expr.store (Arg.var (t := i64) aigPtr) (Arg.var descPtr)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var descPtr, Arg.imm 8#64, ()) } fun p =>
          Expr.store (Arg.var (t := i64) olitPtr) (Arg.var p.1)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var nCut, Arg.var nCone, ()) } fun pM =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var descPtr, Arg.imm 16#64, ()) } fun p16 =>
                Expr.store (Arg.var (t := i32) pM.1) (Arg.var p16.1)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var descPtr, Arg.imm 20#64, ()) } fun p20 =>
                    Expr.store (Arg.var (t := i32) nCut) (Arg.var p20.1)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var descPtr, Arg.imm 24#64, ()) } fun p24 =>
                        Expr.store (Arg.var (t := i32) nCone) (Arg.var p24.1)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.mul i32,
                              args := (Arg.imm 2#32, Arg.var w, ()) } fun pO =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var descPtr, Arg.imm 28#64, ()) } fun p28 =>
                              Expr.store (Arg.var (t := i32) pO.1) (Arg.var p28.1)
                                (Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var cxPtr, Arg.imm 160#64, ()) } fun pVm =>
                                  Expr.load i64 (Arg.var pVm.1) fun ld =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var cxPtr, Arg.imm 168#64, ()) } fun pFl =>
                                      Expr.load i64 (Arg.var pFl.1) fun ld1 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var hdPtr, Arg.imm 16#64, ()) } fun pWp =>
                                          Expr.load i64 (Arg.var pWp.1) fun ld2 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var hdPtr, Arg.imm 24#64, ()) }
                                              fun pWc =>
                                              Expr.load i64 (Arg.var pWc.1) fun ld3 =>
                                                Expr.call (rs := [.bool])
                                                  (as := [i64, i64, i64, i64, i64, i64])
                                                  (bs := [i64])
                                                  "arisca_full_solve_and_check_aig"
                                                  (Arg.var descPtr, Arg.imm 2#64,
                                                    Arg.var ld, Arg.var ld1,
                                                    Arg.var ld2, Arg.var ld3, ()) K))))))) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hCont _ (cut_sep_of_eq (by assumption) (by ac_rfl))

private theorem wp_art_map_olit_step {Γ : Env}
    (hMapOlit : Γ.Has "cec_art_map_olit" cecArtMapOlitSpec)
    {cxPtr pairsArg olitArg : BitVec 64} {w : BitVec 32} {nAig : Nat}
    {s s6 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit0 tgts : List (BitVec 32)}
    {aig : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs60 : s6 = { s with hints_pos := s6.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hoArg : olitArg = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat))
    (hw128 : w.toNat ≤ 128) (hpL : pairs.length = 2 * w.toNat) (ho0L : olit0.length = 2 * w.toNat)
    (hn2lL : n2l.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hpairsBd : ∀ j, j < 2 * w.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat)
    (hn2lBd : ∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
      v.toNat < s.new_len.toNat)
    (hm : artGenWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit0 tgts aig tgtsPad dimTail w.toNat w.toNat nAig R m)
    (hCont : ∀ okOl olit1 m8,
      olit1.length = 2 * w.toNat →
      (okOl = true → CutOlitMapped n2l pairs olit1 (2 * w.toNat)) →
      artGenWorkMem s s6 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit1 tgts aig tgtsPad dimTail w.toNat w.toNat nAig R m8 →
      wp Γ Q X (K (okOl, ())) m8) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32]) (bs := [.bool])
        "cec_art_map_olit" (Arg.var cxPtr, Arg.var pairsArg, Arg.var olitArg, Arg.var w, ()) K)
      m := by
  have hnl6 : s6.new_len = s.new_len := by rw [hs60]
  have hnc6 : s6.new_cap = s.new_cap := by rw [hs60]
  apply wp_call_of_spec; apply hMapOlit; simp only [vals, Arg.val]
  refine ⟨s6, n2l, pairs, olit0,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat)) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * w.toNat) +
          BitVec.ofNat 64 (8 * w.toNat) + BitVec.ofNat 64 (((w.toNat + 1) / 2) * 8)) aig ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail w.toNat w.toNat nAig R,
    hw128, hpL, ho0L, by rw [hnc6]; exact hn2lL, by rw [hnl6, hnc6]; exact hnewLeCap,
    by rw [hnc6]; exact hnewCapBd, by rw [hnl6]; exact hpairsBd,
    by rw [hnl6, hnc6]; exact hn2lBd, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show s6.node_to_local = s.node_to_local by rw [hs60], hpArg, hoArg]
    exact cut_sep_of_eq hm (by ac_rfl)
  · intro okOl olit1 m8 ho1L hokOl hm8
    refine hCont okOl olit1 m8 ho1L hokOl ?_
    unfold artGenWorkMem
    rw [hcx, show s6.node_to_local = s.node_to_local by rw [hs60], hpArg, hoArg] at hm8
    exact cut_sep_of_eq hm8 (by ac_rfl)

/-- WP soundness proof for `cec_check_equiv_art_cut` against `cecCheckEquivArtCutSpec`. -/
public theorem cec_check_equiv_art_cut_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    (hMapOlit : Γ.Has "cec_art_map_olit" cecArtMapOlitSpec)
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, cecCheckEquivArtCutSpec xs m Q X →
      Func.wp Γ cec_check_equiv_art_cut_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, opLen, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hne, hm, hQ⟩
  have hmAt : ∃ R0 : Mem 64 → Prop, (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R0) m := by
    have hm' := hm
    unfold cecFullMem cecArenaMem at hm'
    rw [← hcx, cecCtxMem_eq_At] at hm'
    simp only [sep_assoc] at hm'
    exact ⟨_, hm'⟩
  obtain ⟨R0, hmAt⟩ := hmAt
  unfold Func.wp cec_check_equiv_art_cut_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic =>
      clear hmAt
      apply wp_hint_u32_art_gen hHint _ hcx hne hex hm
      · intro hmF
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s b m hex rfl hmF)) (fun h => by cases h)
      intro w s1 m1 hs1 hex1 hm1; clear hm
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hcx1 : cxPtr = s1.work_base := by rw [← hs1]; exact hcx
      apply wp_hint_u32_art_gen hHint _ hcx1 hne hex1 hm1
      · intro hmF1
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s1 b m1 hex1 hs1.symm hmF1))
          (fun h => by cases h)
      intro nCut s2 m2 hs2 hex2 hm2; clear hm1
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs20 : { s with hints_pos := s2.hints_pos } = s2 := by rw [← hs2, ← hs1]
      have hcx2 : cxPtr = s2.work_base := by rw [← hs20]; exact hcx
      apply wp_hint_u32_art_gen hHint _ hcx2 hne hex2 hm2
      · intro hmF2
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s2 b m2 hex2 hs20.symm hmF2))
          (fun h => by cases h)
      intro nCone s3 m3 hs3 hex3 hm3; clear hm2
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs30 : s3 = { s with hints_pos := s3.hints_pos } := by rw [← hs3, ← hs20]
      have hcx3 : cxPtr = s3.work_base := by rw [hs30]; exact hcx
      have hm3At : ∃ R3 : Mem 64 → Prop, (Eq ((toCecCtx s3).toBytes.At cxPtr) ⋆ R3) m3 := by
        have hm' := hm3
        unfold cecFullMem cecArenaMem at hm'
        rw [← hcx3, cecCtxMem_eq_At] at hm'
        simp only [sep_assoc] at hm'
        exact ⟨_, hm'⟩
      obtain ⟨R3, hm3At⟩ := hm3At
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic => exact hQ false s3 b m3 hex3 hs30 hm3
        · ftactic =>
          clear hm3At
          have hw128 : w.toNat ≤ 128 := by
            have h : ¬ (128#32 : BitVec 32).toNat < w.toNat := by assumption
            exact Nat.le_of_not_lt h
          have hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat :=
            hex.1.2.2.1.2.2.2.2.1
          have hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat := hex.1.2.2.1.2.2.2.1
          have hnew1 : 1 ≤ s.new_len.toNat := by have := hex.1.2.2.1.2.2.1; omega
          have hcutConeLt : nCut.toNat + nCone.toNat < s.new_len.toNat := by
            have hnl3 : s3.new_len = s.new_len := by rw [hs30]
            have h' : ¬ s3.new_len.toNat % 2 ^ 64 ≤ (nCut.toNat + nCone.toNat) % 2 ^ 64 := by
              assumption
            rw [Nat.mod_eq_of_lt (Nat.lt_trans s3.new_len.isLt (by decide)),
              Nat.mod_eq_of_lt ((fun a b (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) => by omega)
                nCut.toNat nCone.toNat nCut.isLt nCone.isLt), hnl3] at h'
            exact Nat.lt_of_not_ge h'
          have hdimCapEq : s3.dimacs_cap = s.dimacs_cap := by rw [hs30]
          have hdimBufEq : s3.dimacs_buf = s.dimacs_buf := by rw [hs30]
          have hneedLe :
              32 + 8 * w.toNat + 8 * w.toNat + ((w.toNat + 1) / 2) * 8 +
                8 * (1 + nCut.toNat + nCone.toNat) ≤ s.dimacs_cap.toNat := by
            have hcapBd : s.new_cap.toNat ≤ 71303168 := by
              unfold cecMaxNodesNat cecMaxOutNat at hnewCapBd; omega
            have hneedRaw := hc
            rw [hdimCapEq] at hneedRaw
            have hw64 : w.toNat < 2 ^ 64 := Nat.lt_trans w.isLt (by decide)
            have hdc64 : s.dimacs_cap.toNat < 2 ^ 64 := Nat.lt_trans s.dimacs_cap.isLt (by decide)
            simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
              Nat.mod_eq_of_lt hw64, Nat.mod_eq_of_lt hdc64,
              show (32 : BitVec 64).toNat = 32 from rfl,
              show (16 : BitVec 64).toNat = 16 from rfl,
              show (8 : BitVec 64).toNat = 8 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : w.toNat + 1 < 2 ^ 64)] at hneedRaw
            rw [Nat.mod_eq_of_lt (by omega : 1 + nCut.toNat + nCone.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega :
                32 + 16 * w.toNat + (w.toNat + 1) / 2 * 8 +
                  8 * (1 + nCut.toNat + nCone.toNat) < 2 ^ 64)] at hneedRaw
            omega
          have hdimLen3 : b.dimBs.length = s.dimacs_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hlayL2n : b.l2n.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hlayCone : b.cone.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad,
            aig0, dimTail, hp0L, ho0L, ht0L, hpadL, ha0L, htailL, hmS⟩ :=
            cecFullMem_split_art_gen (wPairs := w.toNat) (wOlit := w.toNat)
              (nAig := 1 + nCut.toNat + nCone.toNat) hs30 hdimLen3 hneedLe hm3
          have hstr3 : StreamReadable s3.hints_ptr s3.hints_pos s3.hints_end hintsBs := by
            have := hex3.2.2.2.2.1; simp only [hne, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          clear hm3 hex1 hex2 hex3 hs1 hs2 hs3 hs20 hcx1 hcx2 hcx3 hdimCapEq
          -- Step 1: cec_art_read_pairs
          apply wp_art_gen_read_pairs_step hReadPairs hcx hs30 (bv64_pairs_ptr_eq hdimBufEq) hstr3
            hp0L hmS
          intro okP _cnt s4 pairs1 m4 hs40 hstr4 hp1L hokP hm4; clear hmS
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_gen_exit_clean false hex hs40
              (by rw [hs40]; exact hex.1.2.2.2.2.1) (by rw [hs40]; exact hex.2.1)
              hex.1.2.2.2.2.2.2 hlayL2n hlayCone hstr4 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm4 hQ)
          intro hokPt
          have hpairsBd := hokP hokPt
          -- Step 2: cec_art_map_cut
          apply wp_art_gen_map_cut_step hMapCut hcx hs40 hnew1 hnewLeCap
            hex.1.2.2.2.2.2.2 hlayL2n hstr4 hm4
          intro okM nv1 s5 n2l1 l2n1 m5 hs50 hstr5 hl2n1L hokM hfailM hm5; clear hm4
          apply wp_jnz_bool
          · intro hokMf
            exact wp_ret_imm (art_gen_exit_clean false hex hs50
              (by rw [hs50]; exact hex.1.2.2.2.2.1) (by rw [hs50]; exact hex.2.1)
              (hfailM hokMf) hl2n1L hlayCone hstr5 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm5 hQ)
          intro hokMt
          have hcm1 := hokM hokMt
          -- Step 3: cec_read_cone
          apply wp_art_gen_read_cone_step hReadCone hcx hs50 hstr5 hlayCone hnewLeCap hm5
          intro okR s6 cone1 m6 hs60 hstr6 hcone1L hokR hm6; clear hm5
          apply wp_jnz_bool
          · intro _
            apply wp_art_gen_clear_local_step hClear hcx hs60 hcm1.2.1 hm6
            intro n2lC m7 hclrC hm7
            exact wp_ret_imm (art_gen_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              hclrC hl2n1L hcone1L hstr6 hne hp1L ho0L ht0L hpadL ha0L htailL
              hneedLe hm7 hQ)
          intro hokRt
          have hrcOk := hokR hokRt
          -- Step 4: cec_art_build_cone
          apply wp_art_gen_build_cone_step (nAux := 0) hBuildCone hcx hs60
            (bv64_gen_aig_ptr_eq hdimBufEq hw128 hw128 rfl) hex.1.2.2.1 hrcOk hcm1 ha0L hm6
          intro okB nv2 n2l2 l2n2 aig1 m7 hl2n2L haig1L hokB hfailB hm7; clear hm6
          apply wp_jnz_bool
          · intro hokBf
            exact wp_ret_imm (art_gen_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              (hfailB hokBf) hl2n2L hcone1L hstr6 hne hp1L ho0L ht0L
              hpadL haig1L htailL hneedLe hm7 hQ)
          intro hokBt
          have hconeInv : CutConeInv s ng nCut.toNat nCone.toNat nv2.toNat n2l2 l2n2 aig1 := by
            have h := hokB hokBt
            rwa [List.take_of_length_le (by omega)] at h
          have hn2l2Bd : ∀ nd v, nd < s.new_cap.toNat → n2l2[nd]? = some v →
              v ≠ cecNone32 → v.toNat < s.new_len.toNat := by
            intro nd v hnd hv hneV
            have hlt := conePartialMap_lookup_v_lt hconeInv.2.2.1 s.new_cap.isLt hnd hv hneV
            have := hconeInv.2.2.1.2.2.1; omega
          -- Step 5: cec_art_map_olit
          apply wp_art_map_olit_step hMapOlit hcx hs60
            (bv64_pairs_ptr_eq hdimBufEq) (bv64_olit_ptr_eq hdimBufEq hw128)
            hw128 hp1L ho0L hconeInv.2.2.1.1 hnewLeCap hnewCapBd hpairsBd hn2l2Bd hm7
          intro okOl olit1 m8 ho1L hokOl hm8; clear hm7
          -- Step 6: cec_clear_local
          apply wp_art_gen_clear_local_step hClear hcx hs60 hconeInv.2.2.1 hm8
          intro n2l3 m9 hclr3 hm9; clear hm8
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_gen_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr6 hne hp1L ho1L ht0L hpadL haig1L htailL
              hneedLe hm9 hQ)
          intro hokOlt
          have holitMap := hokOl hokOlt
          -- Step 7: cec_art_read_targets
          apply wp_art_gen_read_targets_step hReadTgts hcx hs60
            (bv64_pairs_ptr_eq hdimBufEq) (bv64_gen_tgts_ptr_eq hdimBufEq hw128 hw128 rfl)
            hw128 hex.1.2.2.2.2.1 hstr6 hp1L ht0L hm9
          intro okT s7 tgts1 m10 hs70 hstr7 ht1L hokT hm10; clear hm9
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_gen_exit_clean false hex hs70
              (by rw [hs70]; exact hex.1.2.2.2.2.1) (by rw [hs70]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr7 hne hp1L ho1L ht1L hpadL haig1L
              htailL hneedLe hm10 hQ)
          intro hokTt
          have htgtsOk := hokT hokTt
          unfold artGenWorkMem arAigDescMem cecHybExtraMem cecHybDescMem at hm10
          rw [← hcx, cecCtxMem_eq_At,
            show (toCecCtx s7).At cxPtr = (toCecCtx s7).toBytes.At cxPtr from rfl,
            ← hdimBufEq] at hm10
          have hm10Unf := cut_work_unpack hm10
          clear hm10
          refine wp_cut_fill_desc
            (aigPtr := s3.dimacs_buf + 32#64 + 8#64 * w.setWidth 64 +
              8#64 * w.setWidth 64 + ((w.setWidth 64 + 1#64) >>> 1) * 8#64)
            (olitPtr := s3.dimacs_buf + 32#64 + 8#64 * w.setWidth 64)
            hm10Unf fun m10F hmF => ?_
          -- Step 8: arisca_full_solve_and_check_aig
          refine wp_art_gen_arisca_step (nAnds := nCone.toNat)
            (b := b) (probBs := probBs) (hintsBs := hintsBs)
            (hdPtr := hdPtr) (memBase := memBase) (memCap := memCap)
            (sub := b.sub) (n2l := n2l3) (l2n := l2n2) (cone := cone1)
            (pairs := pairs1) (olit := olit1) (tgts := tgts1) (aig := aig1)
            (tgtsPad := tgtsPad) (dimTail := dimTail)
            (wPairs := w.toNat) (wOlit := w.toNat)
            (nAig := 1 + nCut.toNat + nCone.toNat) (R := R)
            (M_bv := nCut + nCone) (nCut := nCut) (A_bv := nCone) (O_bv := 2#32 * w)
            (aigVal := s3.dimacs_buf + 32#64 + 8#64 * w.setWidth 64 +
              8#64 * w.setWidth 64 + ((w.setWidth 64 + 1#64) >>> 1) * 8#64)
            (olitVal := s3.dimacs_buf + 32#64 + 8#64 * w.setWidth 64)
            hArisca ?_ hdimBufEq rfl (by rw [hs70]) rfl rfl rfl
            (bv64_gen_aig_ptr_eq hdimBufEq hw128 hw128 rfl)
            (bv64_olit_ptr_eq hdimBufEq hw128)
            haig1L ho1L
            (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hcutConeLt s.new_len.isLt)])
            rfl
            (by
              rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]) ?_
          · unfold artGenWorkMem arAigDescMem cecHybExtraMem cecHybDescMem
            rw [← hcx, cecCtxMem_eq_At,
              show (toCecCtx s7).At cxPtr = (toCecCtx s7).toBytes.At cxPtr from rfl,
              ← hdimBufEq]
            exact cut_work_repack hmF
          intro ret m11 hret hm11
          refine wp_cut_cmp_ne20_jnz
            (fun _ => art_gen_exit_clean false hex hs70
              (by rw [hs70]; exact hex.1.2.2.2.2.1) (by rw [hs70]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr7 hne hp1L ho1L ht1L hpadL
              haig1L htailL hneedLe hm11 hQ)
            (fun hretEq => ?_)
          have hmiter := cut_miter_sound hconeInv holitMap (hret hretEq)
          have hequiv : ∀ j, j < w.toNat → ∃ l r,
              pairs1[j]? = some l ∧ pairs1[w.toNat + j]? = some r ∧
              r.toNat / 2 < s.new_len.toNat ∧
              ∀ ρ : Nat → Bool,
                ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r) := by
            intro j hj
            obtain ⟨l, r, hpl, hpr, hev⟩ := hmiter j hj
            obtain ⟨r', hpr', hrBd⟩ := hpairsBd (w.toNat + j) (by omega)
            rw [Option.some.inj (hpr'.symm.trans hpr)] at hrBd
            exact ⟨l, r, hpl, hpr, hrBd, hev⟩
          -- Step 9: cec_art_commit
          apply wp_art_gen_commit_step hCommit hcx hs70
            (bv64_pairs_ptr_eq hdimBufEq) (bv64_gen_tgts_ptr_eq hdimBufEq hw128 hw128 rfl)
            hw128 hex.1.2.2.1.2.2.1 hex.1.2.2.2.2.1 hex.2.1 htgtsOk hp1L hequiv hm11
          intro sub1 m12 hsub1 hsok1 hm12
          exact wp_ret_imm (art_gen_exit_clean true hex hs70 hsub1 hsok1
            hclr3 hl2n2L hcone1L hstr7 hne hp1L ho1L ht1L
            hpadL haig1L htailL hneedLe hm12 hQ)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
