/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_equiv_art_cut_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_pairs
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_map_cut
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_build_cone
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_art_read_aux_olits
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
# FrameCalc WP Proof of `cec_check_equiv_art_cut_aux`
(`Proofs.ArtBridge.cec_check_equiv_art_cut_aux`)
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

private theorem aux_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem aux_work_unpack
    {Ctx A1 A2 A3 A4 A5 D0 D1 D2 D3 D4 D5 B1 B2 B3 B4 B5 H0 H1 H2 H3 H4 H5 H6 H7 C :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆
      B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆ C) m) :
    (Ctx ⋆ D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5 ⋆ H2 ⋆ H3 ⋆
      ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C) ⋆
        H0 ⋆ H1 ⋆ H4 ⋆ H5 ⋆ H6 ⋆ H7)) m := by
  have h1 : (Ctx ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C)) m :=
    aux_sep_of_eq h (by ac_rfl)
  exact aux_sep_of_eq h1 (by ac_rfl)

private theorem aux_work_repack
    {Ctx A1 A2 A3 A4 A5 D0 D1 D2 D3 D4 D5 B1 B2 B3 B4 B5 H0 H1 H2 H3 H4 H5 H6 H7 C :
      Mem 64 → Prop} {m : Mem 64}
    (h : (Ctx ⋆ D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5 ⋆ H2 ⋆ H3 ⋆
      ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C) ⋆
        H0 ⋆ H1 ⋆ H4 ⋆ H5 ⋆ H6 ⋆ H7)) m) :
    (Ctx ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆
      B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆ C) m := by
  have h1 : (Ctx ⋆ (D0 ⋆ D1 ⋆ D2 ⋆ D3 ⋆ D4 ⋆ D5) ⋆ ((H0 ⋆ H1 ⋆ H2 ⋆ H3 ⋆ H4 ⋆ H5) ⋆ H6 ⋆ H7) ⋆
      (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ C)) m :=
    aux_sep_of_eq h (by ac_rfl)
  exact aux_sep_of_eq h1 (by ac_rfl)

private theorem wp_aux_cmp_ne20_jnz {Γ : Env} {Q : Post [.bool]} {X : XPost}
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

private theorem wp_aux_fill_desc {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {cxPtr hdPtr descPtr aigPtr olitPtr aigP0 olitP0 arWorkPtr arWorkCap : BitVec 64}
    {nCut nCone nAux wTot M0 I0 A0 O0 : BitVec 32} {sCur : CecCtxState}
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
        cell (t := i32) (descPtr + 16#64) (nCut + nCone + nAux) ⋆
        cell (t := i32) (descPtr + 20#64) nCut ⋆
        cell (t := i32) (descPtr + 24#64) (nCone + nAux) ⋆
        cell (t := i32) (descPtr + 28#64) (2#32 * wTot) ⋆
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
                args := (Arg.var nCut, Arg.var nCone, ()) } fun pM0 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var pM0.1, Arg.var nAux, ()) } fun pM =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var descPtr, Arg.imm 16#64, ()) } fun p16 =>
                  Expr.store (Arg.var (t := i32) pM.1) (Arg.var p16.1)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var descPtr, Arg.imm 20#64, ()) } fun p20 =>
                      Expr.store (Arg.var (t := i32) nCut) (Arg.var p20.1)
                        (Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var nCone, Arg.var nAux, ()) } fun pA =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var descPtr, Arg.imm 24#64, ()) } fun p24 =>
                            Expr.store (Arg.var (t := i32) pA.1) (Arg.var p24.1)
                              (Expr.let_
                                { sig := [i32, i32], code := OpCode.mul i32,
                                  args := (Arg.imm 2#32, Arg.var wTot, ()) } fun pO =>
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
                                            args := (Arg.var cxPtr, Arg.imm 168#64, ()) }
                                          fun pFl =>
                                          Expr.load i64 (Arg.var pFl.1) fun ld1 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var hdPtr, Arg.imm 16#64, ()) }
                                              fun pWp =>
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
                                                        Arg.var ld2, Arg.var ld3, ())
                                                      K))))))) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hCont _ (aux_sep_of_eq (by assumption) (by ac_rfl))

private theorem aux_add3_lt32 {a b c : Nat} (h : 1 + a + b + c < 2 ^ 31) :
    a + b < 2 ^ 32 ∧ a + b + c < 2 ^ 32 ∧ b + c < 2 ^ 32 ∧ 1 + a + (b + c) = 1 + a + b + c := by
  omega

private theorem aux_dim_aig_lt31 {wHi wLo nCut nCone nAux dimCap : Nat}
    (hneed : 32 + 8 * wHi + 8 * (wLo + wHi) + ((wHi + 1) / 2) * 8 +
      8 * (1 + nCut + nCone + nAux) ≤ dimCap)
    (hdim : dimCap < 2 ^ 32) :
    1 + nCut + nCone + nAux < 2 ^ 31 := by omega

private theorem aux_mul2_lt32 {w : Nat} (hw : w ≤ 128) : 2 * w < 2 ^ 32 := by omega

private theorem wp_aux_read_aux_step {Γ : Env}
    (hReadAux : Γ.Has "cec_art_read_aux" cecArtReadAuxSpec)
    {cxPtr aigArg : BitVec 64} {nAux nv2 : BitVec 32} {wLo wHi nCut nCone : Nat}
    {s s8 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit tgts : List (BitVec 32)}
    {aig1 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs80 : s8 = { s with hints_pos := s8.hints_pos })
    (haigArg : aigArg =
      s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
        BitVec.ofNat 64 (8 * (wLo + wHi)) + BitVec.ofNat 64 (((wHi + 1) / 2) * 8))
    (hstr8 : StreamReadable s8.hints_ptr s8.hints_pos s8.hints_end hintsBs)
    (_hnv2 : nv2.toNat = 1 + nCut + nCone)
    (ha1L : aig1.length = nv2.toNat + nAux.toNat)
    (hbd31 : nv2.toNat + nAux.toNat < 2 ^ 31)
    (hm : artGenWorkMem s s8 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit tgts aig1 tgtsPad dimTail
      wHi (wLo + wHi) (1 + nCut + nCone + nAux.toNat) R m)
    (hCont : ∀ okA nvTot s9 aig2 m10,
      s9 = { s with hints_pos := s9.hints_pos } →
      StreamReadable s9.hints_ptr s9.hints_pos s9.hints_end hintsBs →
      aig2.length = nv2.toNat + nAux.toNat →
      (okA = true →
        nvTot.toNat = nv2.toNat + nAux.toNat ∧
        aig2.take nv2.toNat = aig1.take nv2.toNat ∧
        ∀ j, j < nAux.toNat →
          let g := decodeGate64 (aig2[nv2.toNat + j]?.getD 0#64)
          (g.1 >>> 1).toNat < nv2.toNat + j ∧
          (g.2 >>> 1).toNat < nv2.toNat + j) →
      artGenWorkMem s s9 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit tgts aig2 tgtsPad dimTail
        wHi (wLo + wHi) (1 + nCut + nCone + nAux.toNat) R m10 →
      wp Γ Q X (K (okA, nvTot, ())) m10) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i32, i32]) (bs := [.bool, i32])
        "cec_art_read_aux" (Arg.var cxPtr, Arg.var aigArg, Arg.var nAux, Arg.var nv2, ()) K)
      m := by
  apply wp_call_of_spec; apply hReadAux; simp only [vals, Arg.val]
  refine ⟨s8, aig1, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
      array (t := i32) s.cone_buf cone ⋆ arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32) (s.dimacs_buf + 32#64) pairs ⋆
      array (t := i32) (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi)) olit ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi) +
          BitVec.ofNat 64 (8 * (wLo + wHi))) tgts ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wHi (wLo + wHi)
        (1 + nCut + nCone + nAux.toNat) R,
    hstr8, ha1L, hbd31, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show s8.hints_ptr = s.hints_ptr by rw [hs80], haigArg]
    exact aux_sep_of_eq hm (by ac_rfl)
  · intro okA nvTot s9 aig2 m10 hs9 hstr9 ha2L hokA hm10
    have hs90 : s9 = { s with hints_pos := s9.hints_pos } := by rw [hs9, hs80]
    refine hCont okA nvTot s9 aig2 m10 hs90 hstr9 (ha2L.trans ha1L) hokA ?_
    unfold artGenWorkMem
    rw [hcx, show s8.hints_ptr = s.hints_ptr by rw [hs80], haigArg] at hm10
    exact aux_sep_of_eq hm10 (by ac_rfl)

private theorem wp_aux_read_aux_olits_step {Γ : Env}
    (hReadOlits : Γ.Has "cec_art_read_aux_olits" cecArtReadAuxOlitsSpec)
    {cxPtr pairsArg olitArg : BitVec 64} {wLo wHi nvTot : BitVec 32} {nAig : Nat}
    {s s9 : CecCtxState} {b : CecBufs} {d : CecHybDescState}
    {probBs hintsBs : List UInt8} {hdPtr memBase memCap aigP olitP : BitVec 64}
    {M I A O : BitVec 32} {sub n2l l2n cone pairs olit0 tgts : List (BitVec 32)}
    {aig2 : List (BitVec 64)} {tgtsPad dimTail : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {K : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hcx : cxPtr = s.work_base) (hs90 : s9 = { s with hints_pos := s9.hints_pos })
    (hpArg : pairsArg = s.dimacs_buf + 32#64)
    (hoArg : olitArg = s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat))
    (hwTot : wLo.toNat + wHi.toNat ≤ 128) (hwHi1 : 1 ≤ wHi.toNat)
    (hpL : pairs.length = 2 * wHi.toNat)
    (ho0L : olit0.length = 2 * (wLo.toNat + wHi.toNat))
    (hn2lL : n2l.length = s.new_cap.toNat) (hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat)
    (hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hpairsBd : ∀ j, j < 2 * wHi.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat)
    (hn2lBd : ∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
      v.toNat < s.new_len.toNat)
    (hstr9 : StreamReadable s9.hints_ptr s9.hints_pos s9.hints_end hintsBs)
    (hm : artGenWorkMem s s9 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
      sub n2l l2n cone pairs olit0 tgts aig2 tgtsPad dimTail
      wHi.toNat (wLo.toNat + wHi.toNat) nAig R m)
    (hCont : ∀ okOl s10 olit1 m11,
      s10 = { s with hints_pos := s10.hints_pos } →
      StreamReadable s10.hints_ptr s10.hints_pos s10.hints_end hintsBs →
      olit1.length = 2 * (wLo.toNat + wHi.toNat) →
      (okOl = true →
        (∀ j, j < wHi.toNat →
          ∃ l ol, pairs[j]? = some l ∧ olit1[wLo.toNat + j]? = some ol ∧
            CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) ∧
        (∀ j, j < wHi.toNat →
          ∃ r ol, pairs[wHi.toNat + j]? = some r ∧
            olit1[2 * wLo.toNat + wHi.toNat + j]? = some ol ∧
            CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol))) →
      artGenWorkMem s s10 b d probBs hintsBs hdPtr memBase memCap aigP olitP M I A O
        sub n2l l2n cone pairs olit1 tgts aig2 tgtsPad dimTail
        wHi.toNat (wLo.toNat + wHi.toNat) nAig R m11 →
      wp Γ Q X (K (okOl, ())) m11) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64, i64, i64, i32, i32, i32]) (bs := [.bool])
        "cec_art_read_aux_olits"
        (Arg.var cxPtr, Arg.var pairsArg, Arg.var olitArg,
          Arg.var wLo, Arg.var wHi, Arg.var nvTot, ()) K)
      m := by
  have hnl9 : s9.new_len = s.new_len := by rw [hs90]
  have hnc9 : s9.new_cap = s.new_cap := by rw [hs90]
  apply wp_call_of_spec; apply hReadOlits; simp only [vals, Arg.val]
  refine ⟨s9, n2l, pairs, olit0, hintsBs,
    array64 s.new_aig b.newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      arAigDescMem s.dimacs_buf aigP olitP M I A O ⋆
      array (t := i32)
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat))) tgts ⋆
      array64
        (s.dimacs_buf + 32#64 + BitVec.ofNat 64 (8 * wHi.toNat) +
          BitVec.ofNat 64 (8 * (wLo.toNat + wHi.toNat)) +
          BitVec.ofNat 64 (((wHi.toNat + 1) / 2) * 8)) aig2 ⋆
      cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆
      artGenConstMem s b probBs tgtsPad dimTail wHi.toNat (wLo.toNat + wHi.toNat) nAig R,
    hwTot, hwHi1, hpL, ho0L, by rw [hnc9]; exact hn2lL,
    by rw [hnl9, hnc9]; exact hnewLeCap, by rw [hnc9]; exact hnewCapBd,
    by rw [hnl9]; exact hpairsBd, by rw [hnl9, hnc9]; exact hn2lBd, hstr9, ?_, ?_⟩
  · unfold artGenWorkMem at hm
    rw [hcx, show s9.node_to_local = s.node_to_local by rw [hs90],
      show s9.hints_ptr = s.hints_ptr by rw [hs90], hpArg, hoArg]
    exact aux_sep_of_eq hm (by ac_rfl)
  · intro okOl s10 olit1 m11 hs10 hstr10 ho1L hokOl hm11
    have hs100 : s10 = { s with hints_pos := s10.hints_pos } := by rw [hs10, hs90]
    refine hCont okOl s10 olit1 m11 hs100 hstr10 ho1L hokOl ?_
    unfold artGenWorkMem
    rw [hcx, show s9.node_to_local = s.node_to_local by rw [hs90],
      show s9.hints_ptr = s.hints_ptr by rw [hs90], hpArg, hoArg] at hm11
    exact aux_sep_of_eq hm11 (by ac_rfl)

private theorem aux_unpack_bounds
    {wLo wHi nCut nCone nAux : BitVec 32} {newLen newCap dimCap : Nat}
    (hnewCapBd : newCap ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hnewLeCap : newLen ≤ newCap)
    (hnew1 : 1 ≤ newLen)
    (h0 : ¬ wHi = 0#32)
    (h1 : ¬ (128#32).toNat < wLo.toNat)
    (h2 : ¬ (128#32).toNat < wHi.toNat)
    (h3 : ¬ (128#32).toNat < (wLo.toNat + wHi.toNat) % 2 ^ 32)
    (h4 : ¬ newLen ≤ (nCut.toNat + nCone.toNat) % 2 ^ 64)
    (h5 : ¬ dimCap <
      ((32#64).toNat + (8#64).toNat * wHi.toNat +
        (8#64).toNat * ((wLo.toNat + wHi.toNat) % 2 ^ 32) +
        (wHi.toNat + (1#64).toNat) % 2 ^ 64 / 2 ^ (1 : Nat) * (8#64).toNat +
        (8#64).toNat * (((1#64).toNat + nCut.toNat + nCone.toNat + nAux.toNat) % 2 ^ 64)) %
        2 ^ 64) :
    1 ≤ wHi.toNat ∧ wLo.toNat ≤ 128 ∧ wHi.toNat ≤ 128 ∧ wLo.toNat + wHi.toNat ≤ 128 ∧
    nCut.toNat + nCone.toNat < newLen ∧
    32 + 8 * wHi.toNat + 8 * (wLo.toNat + wHi.toNat) + ((wHi.toNat + 1) / 2) * 8 +
      8 * (1 + nCut.toNat + nCone.toNat + nAux.toNat) ≤ dimCap := by
  have hwHi1 : 1 ≤ wHi.toNat := Nat.pos_of_ne_zero (fun hz => h0 (BitVec.eq_of_toNat_eq hz))
  have hwLo128 : wLo.toNat ≤ 128 := by simp only [BitVec.toNat_ofNat] at h1; omega
  have hwHi128 : wHi.toNat ≤ 128 := by simp only [BitVec.toNat_ofNat] at h2; omega
  have hwTot128 : wLo.toNat + wHi.toNat ≤ 128 := by
    simp only [BitVec.toNat_ofNat] at h3
    rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
  have hcutConeLt : nCut.toNat + nCone.toNat < newLen := by
    have := nCut.isLt; have := nCone.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h4; omega
  have h1nc : 1 + nCut.toNat + nCone.toNat + nAux.toNat < 2 ^ 64 := by
    have := nAux.isLt
    unfold cecMaxNodesNat cecMaxOutNat at hnewCapBd; omega
  have htot64 :
      32 + 8 * wHi.toNat + 8 * (wLo.toNat + wHi.toNat) + ((wHi.toNat + 1) / 2) * 8 +
        8 * (1 + nCut.toNat + nCone.toNat + nAux.toNat) < 2 ^ 64 := by
    have := nAux.isLt; omega
  simp only [BitVec.toNat_ofNat] at h5
  rw [Nat.mod_eq_of_lt (by omega : wLo.toNat + wHi.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : wHi.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt h1nc, Nat.mod_eq_of_lt htot64] at h5
  exact ⟨hwHi1, hwLo128, hwHi128, hwTot128, hcutConeLt, by omega⟩

/-- WP soundness proof for `cec_check_equiv_art_cut_aux` against `cecCheckEquivArtCutAuxSpec`. -/
public theorem cec_check_equiv_art_cut_aux_wp (Γ : Env)
    (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hClear : Γ.Has "cec_clear_local" cecClearLocalSpec)
    (hReadPairs : Γ.Has "cec_art_read_pairs" cecArtReadPairsSpec)
    (hMapCut : Γ.Has "cec_art_map_cut" cecArtMapCutSpec)
    (hBuildCone : Γ.Has "cec_art_build_cone" cecArtBuildConeSpec)
    (hReadAux : Γ.Has "cec_art_read_aux" cecArtReadAuxSpec)
    (hReadOlits : Γ.Has "cec_art_read_aux_olits" cecArtReadAuxOlitsSpec)
    (hReadTgts : Γ.Has "cec_art_read_targets" cecArtReadTargetsSpec)
    (hCommit : Γ.Has "cec_art_commit" cecArtCommitSpec)
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, cecCheckEquivArtCutAuxSpec xs m Q X →
      Func.wp Γ cec_check_equiv_art_cut_aux_body xs m Q X := by
  rintro ⟨cxPtr, hdPtr, opLen, ⟨⟩⟩ m Q X
    ⟨s, b, d, probBs, hintsBs, orig, ng, outs, memBase, memCap, R, hcx, hex, hne, hm, hQ⟩
  have hmAt : ∃ R0 : Mem 64 → Prop, (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R0) m := by
    have hm' := hm
    unfold cecFullMem cecArenaMem at hm'
    rw [← hcx, cecCtxMem_eq_At] at hm'
    simp only [sep_assoc] at hm'
    exact ⟨_, hm'⟩
  obtain ⟨R0, hmAt⟩ := hmAt
  unfold Func.wp cec_check_equiv_art_cut_aux_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic => exact hQ false s b m hex rfl hm
    · ftactic =>
      clear hmAt
      apply wp_hint_u32_art_gen hHint _ hcx hne hex hm
      · intro hmF
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s b m hex rfl hmF)) (fun h => by cases h)
      intro wLo s1 m1 hs1 hex1 hm1; clear hm
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hcx1 : cxPtr = s1.work_base := by rw [← hs1]; exact hcx
      apply wp_hint_u32_art_gen hHint _ hcx1 hne hex1 hm1
      · intro hmF1
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s1 b m1 hex1 hs1.symm hmF1))
          (fun h => by cases h)
      intro wHi s2 m2 hs2 hex2 hm2; clear hm1
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs20 : { s with hints_pos := s2.hints_pos } = s2 := by rw [← hs2, ← hs1]
      have hcx2 : cxPtr = s2.work_base := by rw [← hs20]; exact hcx
      apply wp_hint_u32_art_gen hHint _ hcx2 hne hex2 hm2
      · intro hmF2
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s2 b m2 hex2 hs20.symm hmF2))
          (fun h => by cases h)
      intro nCut s3 m3 hs3 hex3 hm3; clear hm2
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs30 : { s with hints_pos := s3.hints_pos } = s3 := by rw [← hs3, ← hs20]
      have hcx3 : cxPtr = s3.work_base := by rw [← hs30]; exact hcx
      apply wp_hint_u32_art_gen hHint _ hcx3 hne hex3 hm3
      · intro hmF3
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s3 b m3 hex3 hs30.symm hmF3))
          (fun h => by cases h)
      intro nCone s4 m4 hs4 hex4 hm4; clear hm3
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs40 : { s with hints_pos := s4.hints_pos } = s4 := by rw [← hs4, ← hs30]
      have hcx4 : cxPtr = s4.work_base := by rw [← hs40]; exact hcx
      apply wp_hint_u32_art_gen hHint _ hcx4 hne hex4 hm4
      · intro hmF4
        exact wp_jnz_bool (fun _ => wp_ret_imm (hQ false s4 b m4 hex4 hs40.symm hmF4))
          (fun h => by cases h)
      intro nAux s5 m5 hs5 hex5 hm5; clear hm4
      apply wp_jnz_bool (fun h => by cases h); intro _
      have hs50 : s5 = { s with hints_pos := s5.hints_pos } := by rw [← hs5, ← hs40]
      have hcx5 : cxPtr = s5.work_base := by rw [hs50]; exact hcx
      have hm5At : ∃ R5 : Mem 64 → Prop, (Eq ((toCecCtx s5).toBytes.At cxPtr) ⋆ R5) m5 := by
        have hm' := hm5
        unfold cecFullMem cecArenaMem at hm'
        rw [← hcx5, cecCtxMem_eq_At] at hm'
        simp only [sep_assoc] at hm'
        exact ⟨_, hm'⟩
      obtain ⟨R5, hm5At⟩ := hm5At
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic => exact hQ false s5 b m5 hex5 hs50 hm5
        · ftactic =>
          clear hm5At
          have hnewCapBd : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat :=
            hex.1.2.2.1.2.2.2.2.1
          have hnewLeCap : s.new_len.toNat ≤ s.new_cap.toNat := hex.1.2.2.1.2.2.2.1
          have hnew1 : 1 ≤ s.new_len.toNat := by
            rw [hex.1.2.2.1.2.2.1]; exact Nat.le_add_right_of_le (Nat.le_add_left 1 _)
          have hnl5 : s5.new_len = s.new_len := by rw [hs50]
          have hdimCapEq : s5.dimacs_cap = s.dimacs_cap := by rw [hs50]
          have hdimBufEq : s5.dimacs_buf = s.dimacs_buf := by rw [hs50]
          have h5raw : ¬ s.dimacs_cap.toNat <
              ((32#64).toNat + (8#64).toNat * wHi.toNat +
                (8#64).toNat * ((wLo.toNat + wHi.toNat) % 2 ^ 32) +
                (wHi.toNat + (1#64).toNat) % 2 ^ 64 / 2 ^ (1 : Nat) * (8#64).toNat +
                (8#64).toNat *
                  (((1#64).toNat + nCut.toNat + nCone.toNat + nAux.toNat) % 2 ^ 64)) % 2 ^ 64 := by
            have h := hc
            rw [hdimCapEq] at h
            have h32_64 : ∀ x : BitVec 32, x.toNat < 2 ^ 64 :=
              fun x => Nat.lt_trans x.isLt (by decide)
            have hsum64 : (wLo.toNat + wHi.toNat) % 2 ^ 32 < 2 ^ 64 :=
              Nat.lt_trans (Nat.mod_lt (wLo.toNat + wHi.toNat) (by decide)) (by decide)
            have hsh : ((BitVec.setWidth 64 wHi + 1#64) >>> (1 : Nat)).toNat =
                (wHi.toNat + (1#64).toNat) % 2 ^ 64 / 2 ^ (1 : Nat) := by
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth,
                Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (h32_64 wHi)]
            rw [Nat.mod_eq_of_lt (h32_64 s.dimacs_cap), Nat.mod_eq_of_lt (h32_64 wHi),
              Nat.mod_eq_of_lt hsum64, show ((BitVec.setWidth 64 wHi + 1) >>> OfNat.ofNat 1).toNat =
                ((BitVec.setWidth 64 wHi + 1#64) >>> (1 : Nat)).toNat from rfl, hsh] at h
            exact h
          have h4raw : ¬ s.new_len.toNat ≤ (nCut.toNat + nCone.toNat) % 2 ^ 64 := by
            have h' : ¬ s5.new_len.toNat % 2 ^ 64 ≤ (nCut.toNat + nCone.toNat) % 2 ^ 64 := by
              assumption
            rw [Nat.mod_eq_of_lt (Nat.lt_trans s5.new_len.isLt (by decide)), hnl5] at h'
            exact h'
          obtain ⟨hwHi1, hwLo128, hwHi128, hwTot128, hcutConeLt, hneedLe⟩ :=
            aux_unpack_bounds (wLo := wLo) (wHi := wHi) (nCut := nCut) (nCone := nCone)
              (nAux := nAux) hnewCapBd hnewLeCap hnew1 (by assumption) (by assumption)
              (by assumption) (by assumption) h4raw h5raw
          have hwSumEq : (wLo + wHi).toNat = wLo.toNat + wHi.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hwTot128 (by decide))]
          have haigTotBd : 1 + nCut.toNat + nCone.toNat + nAux.toNat < 2 ^ 31 :=
            aux_dim_aig_lt31 hneedLe s.dimacs_cap.isLt
          have hdimLen5 : b.dimBs.length = s.dimacs_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hlayL2n : b.l2n.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hlayCone : b.cone.length = s.new_cap.toNat :=
            hex.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          obtain ⟨aigP0, olitP0, M0, I0, A0, O0, pairs0, olit0, tgts0, tgtsPad,
            aig0, dimTail, hp0L, ho0L, ht0L, hpadL, ha0L, htailL, hmS⟩ :=
            cecFullMem_split_art_gen (wPairs := wHi.toNat) (wOlit := wLo.toNat + wHi.toNat)
              (nAig := 1 + nCut.toNat + nCone.toNat + nAux.toNat) hs50 hdimLen5 hneedLe hm5
          have hstr5 : StreamReadable s5.hints_ptr s5.hints_pos s5.hints_end hintsBs := by
            have := hex5.2.2.2.2.1; simp only [hne, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          clear hm5 hex1 hex2 hex3 hex4 hex5
            hs1 hs2 hs3 hs4 hs5 hs20 hs30 hs40 hcx1 hcx2 hcx3 hcx4 hcx5 hdimCapEq
          -- Step 1: cec_art_read_pairs
          apply wp_art_gen_read_pairs_step hReadPairs hcx hs50 (bv64_pairs_ptr_eq hdimBufEq) hstr5
            hp0L hmS
          intro okP _cnt s6 pairs1 m6 hs60 hstr6 hp1L hokP hm6; clear hmS
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_gen_exit_clean false hex hs60
              (by rw [hs60]; exact hex.1.2.2.2.2.1) (by rw [hs60]; exact hex.2.1)
              hex.1.2.2.2.2.2.2 hlayL2n hlayCone hstr6 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm6 hQ)
          intro hokPt
          have hpairsBd := hokP hokPt
          -- Step 2: cec_art_map_cut
          apply wp_art_gen_map_cut_step hMapCut hcx hs60 hnew1 hnewLeCap
            hex.1.2.2.2.2.2.2 hlayL2n hstr6 hm6
          intro okM nv1 s7 n2l1 l2n1 m7 hs70 hstr7 hl2n1L hokM hfailM hm7; clear hm6
          apply wp_jnz_bool
          · intro hokMf
            exact wp_ret_imm (art_gen_exit_clean false hex hs70
              (by rw [hs70]; exact hex.1.2.2.2.2.1) (by rw [hs70]; exact hex.2.1)
              (hfailM hokMf) hl2n1L hlayCone hstr7 hne hp1L ho0L ht0L hpadL
              ha0L htailL hneedLe hm7 hQ)
          intro hokMt
          have hcm1 := hokM hokMt
          -- Step 3: cec_read_cone
          apply wp_art_gen_read_cone_step hReadCone hcx hs70 hstr7 hlayCone hnewLeCap hm7
          intro okR s8 cone1 m8 hs80 hstr8 hcone1L hokR hm8; clear hm7
          apply wp_jnz_bool
          · intro _
            apply wp_art_gen_clear_local_step hClear hcx hs80 hcm1.2.1 hm8
            intro n2lC m9 hclrC hm9
            exact wp_ret_imm (art_gen_exit_clean false hex hs80
              (by rw [hs80]; exact hex.1.2.2.2.2.1) (by rw [hs80]; exact hex.2.1)
              hclrC hl2n1L hcone1L hstr8 hne hp1L ho0L ht0L hpadL ha0L htailL
              hneedLe hm9 hQ)
          intro hokRt
          have hrcOk := hokR hokRt
          -- Step 4: cec_art_build_cone
          apply wp_art_gen_build_cone_step (nAux := nAux.toNat) hBuildCone hcx hs80
            (bv64_gen_aig_ptr_eq hdimBufEq hwHi128 hwTot128 hwSumEq) hex.1.2.2.1 hrcOk hcm1
            ha0L hm8
          intro okB nv2 n2l2 l2n2 aig1 m9 hl2n2L haig1L hokB hfailB hm9; clear hm8
          apply wp_jnz_bool
          · intro hokBf
            exact wp_ret_imm (art_gen_exit_clean false hex hs80
              (by rw [hs80]; exact hex.1.2.2.2.2.1) (by rw [hs80]; exact hex.2.1)
              (hfailB hokBf) hl2n2L hcone1L hstr8 hne hp1L ho0L ht0L
              hpadL haig1L htailL hneedLe hm9 hQ)
          intro hokBt
          have hconeInv := hokB hokBt
          have hnv2Eq : nv2.toNat = 1 + nCut.toNat + nCone.toNat := hconeInv.1
          have hn2l2Bd : ∀ nd v, nd < s.new_cap.toNat → n2l2[nd]? = some v →
              v ≠ cecNone32 → v.toNat < s.new_len.toNat := by
            intro nd v hnd hv hneV
            have hlt := conePartialMap_lookup_v_lt hconeInv.2.2.1 s.new_cap.isLt hnd hv hneV
            exact Nat.lt_of_lt_of_le hlt hconeInv.2.2.1.2.2.1
          -- Step 5: cec_art_read_aux
          apply wp_aux_read_aux_step hReadAux hcx hs80
            (bv64_gen_aig_ptr_eq hdimBufEq hwHi128 hwTot128 hwSumEq) hstr8 hnv2Eq
            (by rw [haig1L, hnv2Eq]) (hnv2Eq.symm ▸ haigTotBd) hm9
          intro okA nvTot s9 aig2 m10 hs90 hstr9 haig2L hokA hm10; clear hm9
          apply wp_jnz_bool
          · intro _
            apply wp_art_gen_clear_local_step hClear hcx hs90 hconeInv.2.2.1 hm10
            intro n2lC m11 hclrC hm11
            exact wp_ret_imm (art_gen_exit_clean false hex hs90
              (by rw [hs90]; exact hex.1.2.2.2.2.1) (by rw [hs90]; exact hex.2.1)
              hclrC hl2n2L hcone1L hstr9 hne hp1L ho0L ht0L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm11 hQ)
          intro hokAt
          have hauxOk := hokA hokAt
          -- Step 6: cec_art_read_aux_olits
          apply wp_aux_read_aux_olits_step hReadOlits hcx hs90
            (bv64_pairs_ptr_eq hdimBufEq) (bv64_olit_ptr_eq hdimBufEq hwHi128)
            hwTot128 hwHi1 hp1L ho0L hconeInv.2.2.1.1 hnewLeCap hnewCapBd hpairsBd hn2l2Bd
            hstr9 hm10
          intro okOl s10 olit1 m11 hs100 hstr10 ho1L hokOl hm11; clear hm10
          -- Step 7: cec_clear_local
          apply wp_art_gen_clear_local_step hClear hcx hs100 hconeInv.2.2.1 hm11
          intro n2l3 m12 hclr3 hm12; clear hm11
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_gen_exit_clean false hex hs100
              (by rw [hs100]; exact hex.1.2.2.2.2.1) (by rw [hs100]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr10 hne hp1L ho1L ht0L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm12 hQ)
          intro hokOlt
          have holitMap := hokOl hokOlt
          -- Step 8: cec_art_read_targets
          apply wp_art_gen_read_targets_step hReadTgts hcx hs100
            (bv64_pairs_ptr_eq hdimBufEq)
            (bv64_gen_tgts_ptr_eq hdimBufEq hwHi128 hwTot128 hwSumEq)
            hwHi128 hex.1.2.2.2.2.1 hstr10 hp1L ht0L hm12
          intro okT s11 tgts1 m13 hs110 hstr11 ht1L hokT hm13; clear hm12
          apply wp_jnz_bool
          · intro _
            exact wp_ret_imm (art_gen_exit_clean false hex hs110
              (by rw [hs110]; exact hex.1.2.2.2.2.1) (by rw [hs110]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr11 hne hp1L ho1L ht1L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm13 hQ)
          intro hokTt
          have htgtsOk := hokT hokTt
          unfold artGenWorkMem arAigDescMem cecHybExtraMem cecHybDescMem at hm13
          rw [← hcx, cecCtxMem_eq_At,
            show (toCecCtx s11).At cxPtr = (toCecCtx s11).toBytes.At cxPtr from rfl,
            ← hdimBufEq] at hm13
          have hm13Unf := aux_work_unpack hm13
          clear hm13
          refine wp_aux_fill_desc
            (aigPtr := s5.dimacs_buf + 32#64 + 8#64 * wHi.setWidth 64 +
              8#64 * (wLo + wHi).setWidth 64 +
              ((wHi.setWidth 64 + 1#64) >>> 1) * 8#64)
            (olitPtr := s5.dimacs_buf + 32#64 + 8#64 * wHi.setWidth 64)
            hm13Unf fun m13F hmF => ?_
          have ⟨hcc32, hcca32, hca32, haigAssoc⟩ := aux_add3_lt32 haigTotBd
          -- Step 9: arisca_full_solve_and_check_aig
          refine wp_art_gen_arisca_step (nAnds := nCone.toNat + nAux.toNat)
            (b := b) (probBs := probBs) (hintsBs := hintsBs)
            (hdPtr := hdPtr) (memBase := memBase) (memCap := memCap)
            (sub := b.sub) (n2l := n2l3) (l2n := l2n2) (cone := cone1)
            (pairs := pairs1) (olit := olit1) (tgts := tgts1) (aig := aig2)
            (tgtsPad := tgtsPad) (dimTail := dimTail)
            (wPairs := wHi.toNat) (wOlit := wLo.toNat + wHi.toNat)
            (nAig := 1 + nCut.toNat + nCone.toNat + nAux.toNat) (R := R)
            (M_bv := nCut + nCone + nAux) (nCut := nCut)
            (A_bv := nCone + nAux) (O_bv := 2#32 * (wLo + wHi))
            (aigVal := s5.dimacs_buf + 32#64 + 8#64 * wHi.setWidth 64 +
              8#64 * (wLo + wHi).setWidth 64 +
              ((wHi.setWidth 64 + 1#64) >>> 1) * 8#64)
            (olitVal := s5.dimacs_buf + 32#64 + 8#64 * wHi.setWidth 64)
            hArisca ?_ hdimBufEq rfl (by rw [hs110]) rfl rfl rfl
            (bv64_gen_aig_ptr_eq hdimBufEq hwHi128 hwTot128 hwSumEq)
            (bv64_olit_ptr_eq hdimBufEq hwHi128)
            (by rw [haig2L, hnv2Eq, haigAssoc]) ho1L
            (by
              rw [BitVec.toNat_add, BitVec.toNat_add,
                Nat.mod_eq_of_lt hcc32, Nat.mod_eq_of_lt hcca32, Nat.add_assoc])
            (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hca32])
            (by
              rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, hwSumEq,
                Nat.mod_eq_of_lt (aux_mul2_lt32 hwTot128)]) ?_
          · unfold artGenWorkMem arAigDescMem cecHybExtraMem cecHybDescMem
            rw [← hcx, cecCtxMem_eq_At,
              show (toCecCtx s11).At cxPtr = (toCecCtx s11).toBytes.At cxPtr from rfl,
              ← hdimBufEq]
            exact aux_work_repack hmF
          intro ret m14 hret hm14
          refine wp_aux_cmp_ne20_jnz
            (fun _ => art_gen_exit_clean false hex hs110
              (by rw [hs110]; exact hex.1.2.2.2.2.1) (by rw [hs110]; exact hex.2.1)
              hclr3 hl2n2L hcone1L hstr11 hne hp1L ho1L ht1L hpadL
              (by rw [haig2L, hnv2Eq]) htailL hneedLe hm14 hQ)
            (fun hretEq => ?_)
          have haig2Pre :
              aig2.take (1 + nCut.toNat + nCone.toNat) =
                (aig1.take (1 + nCut.toNat + nCone.toNat)).take
                  (1 + nCut.toNat + nCone.toNat) := by
            have h1 := hauxOk.2.1; rw [hnv2Eq] at h1
            rw [h1, List.take_take, Nat.min_self]
          have hauxGates : ∀ j, j < nAux.toNat →
              let g := decodeGate64 (aig2[1 + nCut.toNat + nCone.toNat + j]?.getD 0#64)
              (g.1 >>> 1).toNat < 1 + nCut.toNat + nCone.toNat + j ∧
              (g.2 >>> 1).toNat < 1 + nCut.toNat + nCone.toNat + j := by
            intro j hj; have h1 := hauxOk.2.2 j hj; rwa [hnv2Eq] at h1
          have hmiter := cut_aux_miter_sound hconeInv (by rw [haig2L, hnv2Eq])
            haig2Pre hauxGates hp1L ho1L holitMap.1 holitMap.2 (hret hretEq)
          have hequiv : ∀ j, j < wHi.toNat → ∃ l r,
              pairs1[j]? = some l ∧ pairs1[wHi.toNat + j]? = some r ∧
              r.toNat / 2 < s.new_len.toNat ∧
              ∀ ρ : Nat → Bool,
                ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r) := by
            intro j hj
            obtain ⟨l, r, hpl, hpr, hev⟩ := hmiter j hj
            obtain ⟨r', hpr', hrBd⟩ := hpairsBd (wHi.toNat + j) (by omega)
            rw [Option.some.inj (hpr'.symm.trans hpr)] at hrBd
            exact ⟨l, r, hpl, hpr, hrBd, hev⟩
          -- Step 10: cec_art_commit
          apply wp_art_gen_commit_step hCommit hcx hs110
            (bv64_pairs_ptr_eq hdimBufEq)
            (bv64_gen_tgts_ptr_eq hdimBufEq hwHi128 hwTot128 hwSumEq) hwHi128
            hex.1.2.2.1.2.2.1 hex.1.2.2.2.2.1 hex.2.1 htgtsOk hp1L hequiv hm14
          intro sub1 m15 hsub1 hsok1 hm15
          exact wp_ret_imm (art_gen_exit_clean true hex hs110 hsub1 hsok1
            hclr3 hl2n2L hcone1L hstr11 hne hp1L ho1L ht1L
            hpadL (by rw [haig2L, hnv2Eq]) htailL hneedLe hm15 hQ)

end LeanQbe.T.Examples.Cec.Proofs.ArtBridge
