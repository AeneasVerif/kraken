/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.BvpPoly
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega
/-!
# Shared BV Polynomial (`StepOp.subBvp` `0x0085`) WP Proofs Part 2 (`Cpc.CheckCore.Proofs.Sub.Bvp2`)
Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for the remaining 5 BvPoly C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`:
`cpc_bv_lit_matches_hyp_wp`, `cpc_bv_justify_hyp_wp`, `cpc_bv_match_goal_lit_bdd_wp`,
`cpc_bv_justify_goal_wp`, `cpc_check_sub_bvp_wp`.
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

private theorem bvp2_mem_st {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
  rw [bvp_workAt_eq] at hm; exact sep_cast hm (by ac_rfl)

private theorem bvp2_mem_st_scr {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (bytes workPtr ws.state.toBytes ⋆
      (region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark) ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
  rw [bvp_workAt_eq] at hm; exact sep_cast hm (by ac_rfl)

private theorem bvp2_mem_cert {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem bvp2_mem_dag {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem bvp2_mem_bufs {in0Ptr certPtr workPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m := by
  unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)

private theorem bvp2_mem_bpArr {in0Ptr certPtr workPtr bpPtr : BitVec 64} {in0 cert : List UInt8}
    {wl : WorkLayout} {remScr : Nat} {ws : CpcWork} {bpWs : List (BitVec 64)}
    {RcertBp F : Mem 64 → Prop} {m : Mem 64}
    (hcertArr : bytes certPtr cert = (array (t := i64) bpPtr bpWs ⋆ RcertBp))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m) :
    (array (t := i64) bpPtr bpWs ⋆ (RcertBp ⋆ bytes in0Ptr in0 ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F)) m := by
  have h := bvp2_mem_cert hm; rw [hcertArr] at h; exact sep_cast h (by ac_rfl)

private theorem bvp2_mem_cb_pre {in0Ptr certPtr workPtr bpPtrV bcPtrV scr : BitVec 64}
    {in0 cert bpBytes bcBytes : List UInt8} {remScr sw : Nat}
    {ws : CpcWork} {Fbc Rws F : Mem 64 → Prop} {m : Mem 64}
    (hswFit : sw ≤ 2 ^ 64)
    (hspSw : region scr remScr = (region scr sw ⋆ region (scr + BitVec.ofNat 64 sw) (remScr - sw)))
    (hsplitBc : bytes certPtr cert = (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc))
    (hunp : (bytes workPtr ws.state.toBytes ⋆ (region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m) :
    ∃ wb : List UInt8, wb.length = sw ∧
      (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ bytes scr wb ⋆
        (Fbc ⋆ region (scr + BitVec.ofNat 64 sw) (remScr - sw) ⋆
          bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) m := by
  rw [hspSw, hsplitBc] at hunp
  have hmReg : (region scr sw ⋆ (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc ⋆
      region (scr + BitVec.ofNat 64 sw) (remScr - sw) ⋆
      bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) m :=
    sep_cast hunp (by ac_rfl)
  obtain ⟨wb, hwbL, hmWb0⟩ := region_to_byteArr_frame hswFit hmReg
  exact ⟨wb, hwbL, sep_cast (byteArr_to_bytes_frame (by omega) hmWb0) (by ac_rfl)⟩

private theorem bvp2_mem_cb_post {in0Ptr certPtr workPtr bpPtrV bcPtrV scr : BitVec 64}
    {in0 cert bpBytes bcBytes wb' : List UInt8} {wl : WorkLayout} {remScr sw : Nat}
    {ws : CpcWork} {Fbc F : Mem 64 → Prop} {m : Mem 64}
    (hswFit : sw ≤ 2 ^ 64) (hwb' : wb'.length = sw)
    (hscr : scr = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (hspSw : region scr remScr = (region scr sw ⋆ region (scr + BitVec.ofNat 64 sw) (remScr - sw)))
    (hsplitBc : bytes certPtr cert = (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc))
    (hmF : (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ bytes scr wb' ⋆
      (Fbc ⋆ region (scr + BitVec.ofNat 64 sw) (remScr - sw) ⋆ bytes workPtr ws.state.toBytes ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark) ⋆
        bytes in0Ptr in0 ⋆ F)) m) :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m := by
  have hmF' : (bytes scr wb' ⋆ (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc ⋆
      region (scr + BitVec.ofNat 64 sw) (remScr - sw) ⋆ bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark) ⋆
      bytes in0Ptr in0 ⋆ F)) m := sep_cast hmF (by ac_rfl)
  have hreg := byteArr_to_region_frame (by omega) (bytes_to_byteArr_frame (by omega) hmF')
  rw [hwb'] at hreg
  have h1 : (bytes workPtr ws.state.toBytes ⋆
      ((region scr sw ⋆ region (scr + BitVec.ofNat 64 sw) (remScr - sw)) ⋆
       (bytes bpPtrV bpBytes ⋆ bytes bcPtrV bcBytes ⋆ Fbc) ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark) ⋆
       bytes in0Ptr in0 ⋆ F)) m := sep_cast hreg (by ac_rfl)
  rw [← hspSw, ← hsplitBc, hscr] at h1
  rw [bvp_workAt_eq]; exact sep_cast h1 (by ac_rfl)
private def mkAtomExpr (p : Tup Val [i64, i32, i32, i64, i64, i64]) (tail : Val i32 → Val i32 → Expr
  Val Cont [i64]) : Expr Val Cont [i64] := .load i64 (Arg.var p.fst) fun ld => .let_ (Op.mk (.add
  i64) (Arg.var p.fst, Arg.imm 16, ())) fun p1 => .load i64 (Arg.var p1.fst) fun ld1 => .let_ (Op.mk
  (.lshr i64) (Arg.var p.snd.snd.snd.snd.fst, Arg.imm 8, ())) fun p2 => .let_ (Op.mk (.and i64)
  (Arg.var p2.fst, Arg.imm 255, ())) fun p3 => .group (sig := [[i32, i32]]) (fun Jhdr => Blocks.cons
  (fun p4 => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr" (Arg.var ld, Arg.var ld1,
  Arg.var p4.fst, ()) fun p5 => .let_ (Op.mk (.add i64) (Arg.var p5.fst, Arg.imm 8, ())) fun p6 =>
  .load i32 (Arg.var p6.fst) fun ld2 => .let_ (Op.mk (.shl i32) (Arg.imm 2, Arg.imm 16, ())) fun p7
  => .let_ (Op.mk (.or i32) (Arg.var p4.snd.fst, Arg.var p7.fst, ())) fun p8 => .let_ (Op.mk (.cmp
  .ne i32 .bool (by decide) ) (Arg.var ld2, Arg.var p8.fst, ())) fun p9 => .jnz (Arg.var p9.fst)
  (.ret (Arg.imm 0, ())) (.load i32 (Arg.var p5.fst) fun ld3 => .let_ (Op.mk (.add i64) (Arg.var
  p5.fst, Arg.imm 4, ())) fun p10 => .load i32 (Arg.var p10.fst) fun ld4 => .let_ (Op.mk (.shl i64)
  (Arg.imm 3, Arg.imm 32, ())) fun p11 => .let_ (Op.mk (.or i64) (Arg.var p11.fst, Arg.var p3.fst,
  ())) fun p12 => .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (Arg.var ld, Arg.var
  ld1, Arg.var ld3, ()) fun p13 => .let_ (Op.mk (.cmp .ne i64 .bool (by decide) ) (Arg.var p13.fst,
  Arg.var p12.fst, ())) fun p14 => .jnz (Arg.var p14.fst) (.ret (Arg.imm 0, ())) (tail ld3 ld4)))
  Blocks.nil) (fun Jhdr => .let_ (Op.mk (.cmp .eq i32 .bool (by decide) ) (Arg.var p.snd.snd.fst,
  Arg.imm 1, ())) fun c1 => .jnz (Arg.var c1.fst) (.call (as := [i64, i64, i32]) (bs := [i32])
  "cpc_unwrap_not" (Arg.var ld, Arg.var ld1, Arg.var p.snd.fst, ()) fun un => .group (sig := [[i32,
  i32]]) (fun _ => Blocks.cons (fun q => .jump Jhdr.fst (Arg.var q.fst, Arg.var q.snd.fst, ()))
  Blocks.nil) fun J2 => .let_ (Op.mk (.cmp .ne i32 .bool (by decide) ) (Arg.var un.fst, Arg.imm
  4294967295, ())) fun c2 => .jnz (Arg.var c2.fst) (.jump J2.fst (Arg.var un.fst, Arg.imm 13, ()))
  (.jump J2.fst (Arg.var p.snd.fst, Arg.imm 14, ()))) (.jump Jhdr.fst (Arg.var p.snd.fst, Arg.imm
  13, ())))
private theorem wp_bv_atom_prefix (Γ : Env) (tail : Val i32 → Val i32 → Expr Val Cont [i64]) (hAddr
    : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr
    certLen workPtr workLen : BitVec 64} {tid flagBv : BitVec 32} {vmapPtr nvAndW payPtr : BitVec
    64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {ws : CpcWork} {F : Mem 64
    → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} (hctx : RawDagCtx wfMode in0Ptr certPtr in0
    cert p rom c allSorts allSyms allNodes) (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len
    certPtr certLen workPtr workLen p c ws.state.cur_depth) (hw : ValidWidth ((nvAndW >>> 8) &&&
    0xFF#64).toNat) (htidLt : tid.toNat < (⟨p, c⟩ : DagView).nNodes) (hm : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hret0M : Q (0#64, ()) m) (hTail : ∀ (eqTid : Nat) (wantOp : UInt16) (nr : NodeRec), (((flagBv
    == 1#32) = false ∧ eqTid = tid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨ ((flagBv == 1#32) = true ∧
    ((∃ inner, subUnwrapNot? ⟨p, c⟩ tid.toNat = some inner ∧ inner ≠ noneId ∧ eqTid = inner.toNat ∧
    wantOp = NodeOp.eq.toUInt16) ∨ (subUnwrapNot? ⟨p, c⟩ tid.toNat = none ∧ eqTid = tid.toNat ∧
    wantOp = NodeOp.distinct.toUInt16)))) → eqTid < (⟨p, c⟩ : DagView).nNodes → (⟨p, c⟩ :
    DagView).nodeRec? eqTid = some nr → nr.ar = .inline2 → nr.op = wantOp → nr.a0.toNat < (⟨p, c⟩ :
    DagView).nNodes → nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes → (⟨p, c⟩ : DagView).nodeSortExt
    nr.a0.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat → (⟨p, c⟩ : DagView).nodeSortExt
    nr.a1.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat → certPtr.toNat + cert.length < 2 ^ 64 → wp
    Γ Q X (tail nr.a0.toBitVec nr.a1.toBitVec) m) : wp Γ Q X (mkAtomExpr (workPtr, tid, flagBv,
    vmapPtr, nvAndW, payPtr, ()) tail) m := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _,
    _, _, _, _, _, haNodesSz, _, hnodePack⟩
  change allNodes.size = d.nNodes at haNodesSz
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC; have hcertFit := hdagC.2.1
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp [d, DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := bvp2_mem_st hm
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    bvp2_mem_dag hm
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    bvp2_mem_bufs hm
  unfold mkAtomExpr; (try c0_hstraight)
  refine wp_load_state_0 hmSt rfl ?_; (try c0_hstraight); rw [hstIn0]
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  (try c0_hstraight); rw [hstCert]; c0_hstraight
  refine wp_join_state (fun q : BitVec 32 × BitVec 32 => (q.1, q.2, ()))
    (fun (eqBv, wantBv) m' => m' = m ∧ eqBv.toNat < d.nNodes ∧
      ∃ wantOp : UInt16, wantBv = BitVec.ofNat 32 wantOp.toNat ∧
        (wantOp = NodeOp.eq.toUInt16 ∨ wantOp = NodeOp.distinct.toUInt16) ∧
        (((flagBv == 1#32) = false ∧ eqBv.toNat = tid.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
         ((flagBv == 1#32) = true ∧
           ((∃ inner, subUnwrapNot? d tid.toNat = some inner ∧ inner ≠ noneId ∧
               eqBv.toNat = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
            (subUnwrapNot? d tid.toNat = none ∧
               eqBv.toNat = tid.toNat ∧ wantOp = NodeOp.distinct.toUInt16)))))
    (fun _ (eqBv, wantBv) m' ⟨hm', heqLt, wantOp, hwantBv, hwantCases, hhdr⟩ => ?_)
    (fun Jhdr hJhdr => ?_)
  · subst m'; (try dsimp only [Blocks.get]); obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt heqLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx heqLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact heqLt, hmBufs, ?_⟩
    obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact heqLt) hmBufs
    let raw := rawNodeRec in0 cert eqBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert eqBv.toNat) raw.toBytes ⋆ Rnode) m at hmNode
    dsimp only; (try c0_hstraight)
    refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hopArB => ?_)
    have hopArEq : raw.op_ar = (wantBv ||| 0x20000#32) :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopArB; exact hopArB)
    obtain ⟨har2, hopW⟩ := bvp_decode_op_ar_inline2 hopEq harEq hwantBv hopArEq
    rcases bvp_children_sorts_eq hctx heqLt hnr har2 (by rw [hopW]; exact hwantCases) with
      ⟨ha0LtEq, ha1LtEq, hsort10⟩
    have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans ha0LtEq heqLt
    have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans ha1LtEq heqLt
    (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNode rfl
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_
    rw [ha0Eq]; (try c0_hstraight)
    refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
    rw [ha1Eq]; (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact ha0Lt,
      (hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)).1, hmBufs, ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0M) (fun hspEqB => ?_)
    have hspRaw : rawNodeSpack in0 cert nr.a0.toNat = ((3#64 <<< 32) ||| BitVec.ofNat 64 w) := by
      have hwB : ((nvAndW >>> 8) &&& 0xFF#64) = BitVec.ofNat 64 w := by
        dsimp only [w]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspEqB; exact hspEqB)
      change rawNodeSpack in0 cert nr.a0.toNat = ((3#64 <<< (OfNat.ofNat 32 : Nat)) |||
        ((nvAndW >>> 8) &&& 0xFF#64)) at h
      rw [hwB] at h; exact h
    have ha0Sort : d.nodeSortExt nr.a0.toNat = .bv w :=
      (((hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)).2.2.2.2.2.1 w
        (Nat.lt_of_le_of_lt (validWidth_le64 hw) (by decide))).mp hspRaw).2.2
    exact hTail eqBv.toNat wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort
      (hsort10.trans ha0Sort) hcertFit
  · refine wp_jnz_split' (fun his1B => ?_) (fun hisNe1B => by
      c0_hfast_nogrp_nobound
      have his0 : (flagBv == 1#32) = false :=
        beq_eq_false_iff_ne.mpr (of_decide_eq_false (by dsimp [Arg.val] at hisNe1B; exact hisNe1B))
      exact hJhdr (tid, BitVec.ofNat 32 NodeOp.eq.toUInt16.toNat) m
        ⟨rfl, htidLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl, Or.inl ⟨his0, rfl, rfl⟩⟩)
    have his1 : (flagBv == 1#32) = true :=
      beq_iff_eq.mpr (of_decide_eq_true (by dsimp [Arg.val] at his1B; exact his1B))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, htidLt, hmDag, ?_⟩
    dsimp only; c0_hstep_nobound; c0_hstraight; refine wp_jnz_split'
      (fun hneNoneB => by
        cases hun : dagUnwrapNot? ⟨p, c⟩ tid.toNat with
        | none => dsimp [Arg.val] at hneNoneB; rw [hun] at hneNoneB; simp at hneNoneB
        | some inner =>
          have hunS : subUnwrapNot? d tid.toNat = some inner := hun
          obtain ⟨hinLt, hinNe⟩ := bvp_subUnwrapNot?_lt_of_rawDagCtx hctx htidLt hunS
          c0_hfast_nobound
          exact hJhdr (inner.toBitVec, BitVec.ofNat 32 NodeOp.eq.toUInt16.toNat) m
            ⟨rfl, hinLt, NodeOp.eq.toUInt16, rfl, Or.inl rfl,
              Or.inr ⟨his1, Or.inl ⟨inner, hunS, hinNe, rfl, rfl⟩⟩⟩)
      (fun heqNoneB => by
        cases hun : dagUnwrapNot? ⟨p, c⟩ tid.toNat with
        | none =>
          have hunS : subUnwrapNot? d tid.toNat = none := hun; c0_hfast_nobound
          exact hJhdr (tid, BitVec.ofNat 32 NodeOp.distinct.toUInt16.toNat) m
            ⟨rfl, htidLt, NodeOp.distinct.toUInt16, rfl, Or.inr rfl,
              Or.inr ⟨his1, Or.inr ⟨hunS, rfl, rfl⟩⟩⟩
        | some inner =>
          have hunS : subUnwrapNot? d tid.toNat = some inner := hun
          obtain ⟨_, hinNe⟩ := bvp_subUnwrapNot?_lt_of_rawDagCtx hctx htidLt hunS
          have heq : inner.toBitVec = 0xFFFFFFFF#32 := bne_eq_false_iff_eq.mp
            (by dsimp [Arg.val] at heqNoneB; rw [hun] at heqNoneB; exact heqNoneB)
          exact absurd (UInt32.eq_of_toBitVec_eq heq) hinNe)
public theorem cpc_bv_lit_matches_hyp_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hUnwrap : Γ.Has "cpc_unwrap_not"
    cpcUnwrapNotSpec) (hDiff : Γ.Has "cpc_bv_check_diff_eq" cpcBvCheckDiffEqSpec) : ∀ xs m Q X,
    cpcBvLitMatchesHypSpec xs m Q X → Func.wp Γ cpc_bv_lit_matches_hyp_body xs m Q X := by
  rintro ⟨workPtr, tid, isNegBv, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
     hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htidLt, _his01,
     hpolyPtr, hpolyBnd, hbo, hparse, hm, hQ⟩
  unfold Func.wp cpc_bv_lit_matches_hyp_body
  refine wp_bv_atom_prefix Γ _ hAddr hSpack hUnwrap hctx hstEq hw htidLt hm
    (hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide)))
    fun eqTid wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort _ => ?_
  have hp12 := bvp_pack_pair32_parts nr.a0.toBitVec nr.a1.toBitVec
  have hp21 := bvp_pack_pair32_parts nr.a1.toBitVec nr.a0.toBitVec
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDiff
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
    hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk,
    by rw [hp12.1]; exact ha0Lt, by rw [hp12.2]; exact ha1Lt,
    by rw [hp12.1]; exact ha0Sort, by rw [hp12.2]; exact ha1Sort,
    hpolyPtr, hpolyBnd, hbo, hparse, hm, ?_⟩
  intro rc1 m1 _ hm1 hok1; dsimp only; c0_hstraight; refine wp_jnz_split'
    (fun hrc1B => by
      c0_hfast_nogrp_nobound
      have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
      refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ =>
        ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
          Or.inl fun val hHom => ?_⟩
      have h := hok1 hrc1 val hHom; rwa [hp12.1, hp12.2] at h)
    (fun _ => ?_)
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDiff
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
    hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk,
    by rw [hp21.1]; exact ha1Lt, by rw [hp21.2]; exact ha0Lt,
    by rw [hp21.1]; exact ha1Sort, by rw [hp21.2]; exact ha0Sort,
    hpolyPtr, hpolyBnd, hbo, hparse, hm1, ?_⟩
  intro rc2 m2 h01_2 hm2 hok2; dsimp only; c0_hfast_nogrp_nobound
  refine hQ rc2 m2 h01_2 hm2 fun hrc2 =>
    ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort, Or.inr fun val hHom => ?_⟩
  have h := hok2 hrc2 val hHom; rwa [hp21.1, hp21.2] at h
private theorem bv_step_active_props {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr
    workLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts
    : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {stepIdx
    pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} (hact : RawStepRuleActiveCtx
    wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p rom c allSorts allSyms allNodes
    stepIdx pos ws s premTerms) :
    let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos)
    RawDagFramed true in0Ptr in0 certPtr cert ∧ c.header = (certHdrAt cert).toWire ∧ RawCertFramed
    cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧ d.nNodes < 2 ^ 32 ∧ s.header.concl.toNat <
    d.nNodes ∧ stepIdx ≤ ws.fact.length ∧ wl.scratchOff ≤ workLen.toNat ∧ (workPtr + BitVec.ofNat 64
    wl.scratchOff).toNat + (workLen.toNat - wl.scratchOff) < 2 ^ 64 ∧ c.header.layout.auxOff +
    c.header.auxBytes.toNat ≤ cert.length ∧ s.prems.size = s.header.nPrem.toNat ∧ s.args.size =
    s.header.nArg.toNat ∧ c.header.layout.stepOff % 4 = 0 ∧ c.header.layout.stepOff + 4 *
    c.header.stepWords.toNat ≤ cert.length ∧ pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤
    c.header.stepWords.toNat ∧ (sh.opc_flags >>> 16 = 0#32 ↔ s.header.flags = stepFlagNone) ∧
    s.header.concl = UInt32.ofBitVec sh.concl ∧ s.header.nPrem = UInt32.ofBitVec sh.n_prem ∧
    s.header.nArg = UInt32.ofBitVec sh.n_arg ∧ (∀ j (hj : j < s.prems.size), s.prems[j]'hj =
    UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos + 4 + j))) ∧ (∀ k (hk : k <
    s.args.size), s.args[k]'hk = UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos +
    4 + s.header.nPrem.toNat + k))) ∧ rawNodeBound true in0 cert = d.nNodes ∧ (certHdrAt
    cert).aux_bytes = c.header.auxBytes.toBitVec ∧ ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr =
    certPtr ∧ ws.state.work_len = workLen ∧ ws.state.fact_off = BitVec.ofNat 64 wl.factOff ∧
    ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧ ws.state.total_nodes = BitVec.ofNat 32
    d.nNodes := by
  dsimp only
  rcases hact with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt, hposEnc,
    _, hconclLtTot, _⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _,
    _, _, _, _, _, _, _, _⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdc : decodeCert cert = some c := hctx.2.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have htotND32 : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 := by
    dsimp [DagView.nNodes]; rw [hnP, hnC]; exact htotN32
  have hconclLt : s.header.concl.toNat < (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hnP, hnC]; exact hconclLtTot
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hnStepsLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hscrLeWl : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrFit : (workPtr + BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat +
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  rcases cert_aux_eq_drop_take hdc with ⟨_, hauxEndBnd, _⟩
  have hstepLtA : stepIdx < c.steps.size := by
    have := (cert_all_section_drops hdc).1; unfold Cert.WellFramed Cert.wellFramedB at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this; omega
  have hdropSteps : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hsGet : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hsGet, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdropSteps] at hposEnc
  rcases cert_step_at_pos_of_decodeCert hdc hdropSteps hposEnc with
    ⟨_, _, hpremSz, hargSz, hstep4, hstepBnd, hposWords, hhdrMatch, hpremsAt, hargsAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, hflZeroIff, hconclEq, hnpEq, hnaEq⟩
  exact ⟨hdag, hcHdr, hcf, hcertFit, htotND32, hconclLt, hnStepsLeFact, hscrLeWl, hscrFit,
    hauxEndBnd, hpremSz, hargSz, hstep4, hstepBnd, hposWords, hflZeroIff, hconclEq, hnpEq, hnaEq,
    hpremsAt, hargsAt,
    by unfold rawNodeBound; dsimp [DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC],
    congrArg (UInt32.toBitVec ∘ CertHeader.auxBytes) hcHdr.symm,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; dsimp [mkExpectedCpcState, DagView.nNodes]; rw [hnP, hnC]⟩
private def mkJustifyFunc (fn : String) (pf cf : Val i32) : Func [i64, i64, i64, i64, i64] [i64] :=
  fun _ _ p0 => .load i64 (Arg.var p0.fst) fun in0Ld => .let_ (Op.mk (.add i64) (Arg.var p0.fst,
  Arg.imm 16, ())) fun p1 => .load i64 (Arg.var p1.fst) fun certLd => .let_ (Op.mk (.add i64)
  (Arg.var p0.snd.fst, Arg.imm 4, ())) fun p2 => .load i32 (Arg.var p2.fst) fun conclLd => .let_
  (Op.mk (.add i64) (Arg.var p0.snd.fst, Arg.imm 8, ())) fun p3 => .load i32 (Arg.var p3.fst) fun
  npLd => .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.imm 48, ())) fun p4 => .load i64 (Arg.var
  p4.fst) fun foLd => .let_ (Op.mk (.add i64) (Arg.var p0.fst, Arg.var foLd, ())) fun p5 => .group
  (sig := [[i32]]) (fun Jp => Blocks.cons (fun p6 => .let_ (Op.mk (.cmp .ult i32 .bool (by decide) )
  (Arg.var p6.fst, Arg.var npLd, ())) fun p7 => .jnz (Arg.var p7.fst) (.let_ (Op.mk (.zext 32 64)
  (Arg.var p6.fst, ())) fun p8 => .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var p8.fst, ())) fun p9 =>
  .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var p0.snd.fst, Arg.var p9.fst, ()) fun
  p10 => .let_ (Op.mk (.zext 32 64) (Arg.var p10.fst, ())) fun p11 => .let_ (Op.mk (.mul i64)
  (Arg.var p11.fst, Arg.imm 4, ())) fun p12 => .let_ (Op.mk (.add i64) (Arg.var p5.fst, Arg.var
  p12.fst, ())) fun p13 => .load i32 (Arg.var p13.fst) fun ftLd => .group (sig := [[]]) (fun _ =>
  Blocks.cons (fun _ => .let_ (Op.mk (.add i32) (Arg.var p6.fst, Arg.imm 1, ())) fun pn => .jump
  Jp.fst (Arg.var pn.fst, ())) Blocks.nil) fun Jnext => .let_ (Op.mk (.add i64) (Arg.var p0.fst,
  Arg.imm 108, ())) fun p14 => .load i32 (Arg.var p14.fst) fun totLd => .let_ (Op.mk (.cmp .ult i32
  .bool (by decide) ) (Arg.var ftLd, Arg.var totLd, ())) fun p15 => .jnz (Arg.var p15.fst) (.call
  (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var ftLd, Arg.imm pf,
  Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst, ()) fun rP =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var rP.fst, Arg.imm 1, ())) fun cP => .jnz
  (Arg.var cP.fst) (.ret (Arg.imm 1, ())) (.jump Jnext.fst ())) (.jump Jnext.fst ())) (.let_ (Op.mk
  (.add i64) (Arg.var p0.fst, Arg.imm 108, ())) fun p8 => .load i32 (Arg.var p8.fst) fun totLd2 =>
  .let_ (Op.mk (.zext 32 64) (Arg.var totLd2, ())) fun p9 => .let_ (Op.mk (.add i64) (Arg.var
  p9.fst, Arg.imm 1, ())) fun p10 => .group (sig := [[i32, i64]]) (fun Jc => Blocks.cons (fun p11 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool (by decide) ) (Arg.var p11.snd.fst, Arg.imm 0, ())) fun p12 =>
  .jnz (Arg.var p12.fst) (.let_ (Op.mk (.sub i64) (Arg.var p11.snd.fst, Arg.imm 1, ())) fun p13 =>
  .call (as := [i64, i32, i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var p11.fst,
  Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst,
  ()) fun p14 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var p14.fst, Arg.imm 1, ()))
  fun p15 => .jnz (Arg.var p15.fst) (.ret (Arg.imm 1, ())) (.call (as := [i64, i64, i32]) (bs :=
  [i64]) "cpc_node_addr" (Arg.var in0Ld, Arg.var certLd, Arg.var p11.fst, ()) fun p16 => .let_
  (Op.mk (.add i64) (Arg.var p16.fst, Arg.imm 8, ())) fun p17 => .load i32 (Arg.var p17.fst) fun ld6
  => .let_ (Op.mk (.and i32) (Arg.var ld6, Arg.imm 65535, ())) fun p18 => .let_ (Op.mk (.add i64)
  (Arg.var p16.fst, Arg.imm 8, ())) fun p19 => .load i32 (Arg.var p19.fst) fun ld7 => .let_ (Op.mk
  (.lshr i32) (Arg.var ld7, Arg.imm 16, ())) fun p20 => .let_ (Op.mk (.cmp .ne i32 .bool (by decide)
  ) (Arg.var p18.fst, Arg.imm 10, ())) fun p21 => .jnz (Arg.var p21.fst) (.ret (Arg.imm 0, ()))
  (.let_ (Op.mk (.cmp .eq i32 .bool (by decide) ) (Arg.var p20.fst, Arg.imm 2, ())) fun p22 => .jnz
  (Arg.var p22.fst) (.load i32 (Arg.var p16.fst) fun a0Ld => .call (as := [i64, i32, i32, i64, i64,
  i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var a0Ld, Arg.imm cf, Arg.var p0.snd.snd.fst, Arg.var
  p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst, ()) fun rL => .let_ (Op.mk (.cmp .eq i64 .bool
  (by decide) ) (Arg.var rL.fst, Arg.imm 1, ())) fun cL => .jnz (Arg.var cL.fst) (.ret (Arg.imm 1,
  ())) (.let_ (Op.mk (.add i64) (Arg.var p16.fst, Arg.imm 4, ())) fun pa1 => .load i32 (Arg.var
  pa1.fst) fun a1Ld => .jump Jc.fst (Arg.var a1Ld, Arg.var p13.fst, ()))) (.let_ (Op.mk (.cmp .eq
  i32 .bool (by decide) ) (Arg.var p20.fst, Arg.imm 3, ())) fun p23 => .jnz (Arg.var p23.fst) (.call
  (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_pool_base" (Arg.var in0Ld, Arg.var certLd, Arg.var
  p11.fst, ()) fun p24 => .group (sig := [[i32]]) (fun Jk => Blocks.cons (fun p25 => .let_ (Op.mk
  (.add i64) (Arg.var p16.fst, Arg.imm 4, ())) fun p26 => .load i32 (Arg.var p26.fst) fun a1PLd =>
  .let_ (Op.mk (.cmp .ult i32 .bool (by decide) ) (Arg.var p25.fst, Arg.var a1PLd, ())) fun p27 =>
  .jnz (Arg.var p27.fst) (.load i32 (Arg.var p16.fst) fun a0PLd => .let_ (Op.mk (.zext 32 64)
  (Arg.var a0PLd, ())) fun p28 => .let_ (Op.mk (.zext 32 64) (Arg.var p25.fst, ())) fun p29 => .let_
  (Op.mk (.add i64) (Arg.var p28.fst, Arg.var p29.fst, ())) fun p30 => .call (as := [i64, i64]) (bs
  := [i32]) "cpc_rd_u32" (Arg.var p24.fst, Arg.var p30.fst, ()) fun p31 => .call (as := [i64, i32,
  i32, i64, i64, i64]) (bs := [i64]) fn (Arg.var p0.fst, Arg.var p31.fst, Arg.imm cf, Arg.var
  p0.snd.snd.fst, Arg.var p0.snd.snd.snd.fst, Arg.var p0.snd.snd.snd.snd.fst, ()) fun rK => .let_
  (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var rK.fst, Arg.imm 1, ())) fun cK => .jnz (Arg.var
  cK.fst) (.ret (Arg.imm 1, ())) (.let_ (Op.mk (.add i32) (Arg.var p25.fst, Arg.imm 1, ())) fun kn
  => .jump Jk.fst (Arg.var kn.fst, ()))) (.ret (Arg.imm 0, ()))) Blocks.nil) (fun Jk => .jump Jk.fst
  (Arg.imm 0, ()))) (.ret (Arg.imm 0, ())))))) (.ret (Arg.imm 0, ()))) Blocks.nil) (fun Jc => .jump
  Jc.fst (Arg.var conclLd, Arg.var p10.fst, ())))) Blocks.nil) (fun Jp => .jump Jp.fst (Arg.imm 0,
  ()))
private theorem wp_bv_justify_gen (Γ : Env) (fn : String) (pf cf : Val i32) (litSpec : Spec [i64,
    i32, i32, i64, i64, i64] [i64]) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr : Γ.Has
    "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hLit
    : Γ.Has fn litSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr :
    BitVec 64} {vmapPtr nvAndW payPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
    UInt8} {c : Cert} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes :
    Array ValidNodeInfo} {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {matchPrem matchConcl : Nat → Prop} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X :
    XPost} (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p rom
    c allSorts allSyms allNodes stepIdx pos ws s premTerms) (hm : (bytes in0Ptr in0 ⋆ bytes certPtr
    cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header) (workLen.toNat -
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m) (hCallP : ∀ (tidBv :
    BitVec 32) (mx : Mem 64) (Q' : Post [i64]) (X' : XPost), tidBv.toNat < (⟨p, c⟩ : DagView).nNodes
    → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout
    p.header.nNodes.toNat c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat
    c.header).scratchOff) ws ⋆ F) mx → (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout
    p.header.nNodes.toNat c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat
    c.header).scratchOff) ws ⋆ F) m' → (r = 1#64 → matchPrem tidBv.toNat) → Q' (r, ()) m') → litSpec
    (workPtr, tidBv, pf, vmapPtr, nvAndW, payPtr, ()) mx Q' X') (hCallC : ∀ (tidBv : BitVec 32) (mx
    : Mem 64) (Q' : Post [i64]) (X' : XPost), tidBv.toNat < (⟨p, c⟩ : DagView).nNodes → (bytes
    in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat
    c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
    F) mx → (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' → (r
    = 1#64 → matchConcl tidBv.toNat) → Q' (r, ()) m') → litSpec (workPtr, tidBv, cf, vmapPtr,
    nvAndW, payPtr, ()) mx Q' X') (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout
    p.header.nNodes.toNat c.header) (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat
    c.header).scratchOff) ws ⋆ F) m' → (r = 1#64 → DagClauseJustifies ⟨p, c⟩ premTerms
    s.header.concl matchPrem matchConcl) → Q (r, ()) m') : Func.wp Γ (mkJustifyFunc fn pf cf)
    (workPtr, stepPtr, vmapPtr, nvAndW, payPtr, ()) m Q X := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let stepOff := c.header.layout.stepOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases bv_step_active_props hact with ⟨hdag, _, _, hcertFit, htotND32, hconclLt, hnStepsLeFact,
    _, _, _, hpremSz, _, hstep4, hstepBnd, hposWords, _, hconclEq, hnpEq, _, hpremsAt, _,
    hnodeBoundEq, _, hstIn0, hstCert, _, hstFactOff, _, hstTotN⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, _, _, _, _, _, hresPrems⟩
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 2; omega
  have hmSt : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
        bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mx := fun hmx => bvp2_mem_st hmx
  have hmCert : ∀ {mx}, InvMem mx →
      (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => bvp2_mem_cert hmx
  have hmDag : ∀ {mx}, InvMem mx →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => bvp2_mem_dag hmx
  have hmBufs : ∀ {mx}, InvMem mx →
      (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => bvp2_mem_bufs hmx
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) (hmCert hm)
  unfold Func.wp mkJustifyFunc; (try c0_hstraight)
  refine wp_load_state_0 (hmSt hm) rfl ?_; (try c0_hstraight); rw [hstIn0]
  refine wp_load_state_u64 16 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_cert_ptr ?_; (try c0_hstraight); rw [hstCert]
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight); refine wp_load_state_u64 48 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_fact_off ?_; rw [hstFactOff]; c0_hstraight
  let factPtr := workPtr + BitVec.ofNat 64 wl.factOff; refine wp_loop_inv (ts := [i32])
    (fun (pBv, ()) mp => pBv.toNat ≤ s.header.nPrem.toNat ∧ InvMem mp)
    (fun (pBv, ()) _ => s.header.nPrem.toNat - pBv.toNat)
    (fun Jp hJp => by c0_hfast_nogrp_nobound; exact hJp (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
    (fun Jp (pBv, ()) mp ⟨hpLe, hmP⟩ ihP => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
  · have hpLt : pBv.toNat < s.header.nPrem.toNat := by
      have h : pBv.ult sh.n_prem = true := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hpLtB; exact hpLtB
      rw [BitVec.ult, decide_eq_true_eq] at h; rw [hnpEq]; exact h
    have hpLtSz : pBv.toNat < s.prems.size := by rw [hpremSz]; exact hpLt
    have h4p : ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat = 4 + pBv.toNat := by
      have hp32 := pBv.isLt; rw [bv64_add_toNat (by
          rw [show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
        show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit,
      by rw [h4p]; omega, hmCert hmP, ?_⟩
    dsimp only
    have hpidEq : BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat)) =
        (s.prems[pBv.toNat]'hpLtSz).toBitVec := by
      rw [h4p, show stepOff / 4 + pos + (4 + pBv.toNat) = stepOff / 4 + pos + 4 + pBv.toNat
        by omega, hpremsAt pBv.toNat hpLtSz]; rfl
    rw [hpidEq]; rcases bvp_rawResolvePrems?_getElem hresPrems hnStepsLeFact (pIdx := pBv.toNat)
      (by simpa using hpLtSz) with ⟨hpidFw, _, _, hftidMem⟩
    simp only [Array.getElem_toList] at hpidFw hftidMem; let pid := s.prems[pBv.toNat]'hpLtSz
    have hmFactP : (array (t := i32) factPtr ws.fact ⋆ (bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆
          bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mp := sep_cast (hmSt hmP) (by ac_rfl)
    have hpidMul4 : (BitVec.setWidth 64 pid.toBitVec) * 4#64 = BitVec.ofNat 64 (4 * pid.toNat) := by
      have hp32 := pid.toNat_lt; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv32_setWidth64_toNat, show (4#64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by change pid.toNat * 4 < 2 ^ 64; omega),
        bv64_ofNat_toNat_of_lt (by change 4 * pid.toNat < 2 ^ 64; omega)]
      change pid.toNat * 4 = _; omega
    (try c0_hstraight); refine bvp_wp_load_array_u32_loc factPtr pid.toNat hpidFw hmFactP
      (by dsimp [Arg.val, pid, factPtr]; rw [hpidMul4]) ?_
    let ftidBv := ws.fact[pid.toNat]'hpidFw
    have hp1 : (pBv + 1#32).toNat = pBv.toNat + 1 := by
      have := s.header.nPrem.toNat_lt
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0_hstep_nobound; (try c0_hstraight)
    refine wp_load_state_u32 108 (hmSt hmP) (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_; rw [hstTotN]; c0_hstraight
    refine wp_jnz_split' (fun hftLtB => ?_) (fun _ => by
      c0_hfast_nobound
      exact ihP (pBv + 1#32, ()) mp (by dsimp only; rw [hp1]; omega) ⟨by omega, hmP⟩)
    have hftLt : ftidBv.toNat < d.nNodes := by
      have h : ftidBv.toNat < (BitVec.ofNat 32 d.nNodes).toNat := by
        dsimp [Arg.val] at hftLtB; simpa [BitVec.ult] using hftLtB
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotND32] at h
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
    refine hCallP ftidBv mp _ X hftLt hmP ?_; intro rcP mp1 _ hmp1 hokP; dsimp only; c0_hstraight
    refine wp_jnz_split'
      (fun hrc1B => by
        c0_hfast_nobound
        have hrc1 : rcP = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
        exact hQ 1#64 mp1 (Or.inr rfl) hmp1 fun _ =>
          Or.inl ⟨UInt32.ofBitVec ftidBv, hftidMem, hftLt, hokP hrc1⟩)
      (fun _ => by
        c0_hfast_nobound
        exact ihP (pBv + 1#32, ()) mp1 (by dsimp only; rw [hp1]; omega) ⟨by omega, hmp1⟩)
  · (try c0_hstraight); refine wp_load_state_u32 108 (hmSt hmP) (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_; rw [hstTotN]; c0_hstraight
    have hconclBvEq : sh.concl = s.header.concl.toBitVec := by rw [hconclEq]
    refine wp_loop_inv (ts := [i32, i64]) (fun (curBv, _, ()) mc =>
        curBv.toNat < d.nNodes ∧ InvMem mc ∧
        (DagOrHasDisjunct d matchConcl curBv.toNat →
         DagOrHasDisjunct d matchConcl s.header.concl.toNat))
      (fun (_, budBv, ()) _ => budBv.toNat)
      (fun Jc hJc => by
        c0_hfast_nogrp_nobound; exact hJc (sh.concl, _, ()) mp
          ⟨by rw [hconclBvEq]; exact hconclLt, hmP, by rw [hconclBvEq]; exact id⟩)
      (fun Jc (curBv, budBv, ()) mc ⟨hcurLt, hmC, hcont⟩ ihC => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mc hmC)
    have hbudPos : 0 < budBv.toNat := by
      dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB
      simpa [BitVec.ult] using hbudPosB
    have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1#64).toNat = 1 from rfl]; omega)), show (1#64).toNat = 1 from rfl]; omega
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
    refine hCallC curBv mc _ X hcurLt hmC ?_; intro rc0 mc1 _ hmc1 hok0; dsimp only; c0_hstraight
    refine wp_jnz_split'
      (fun hrc0B => by
        c0_hfast_nogrp_nobound
        have hrc0 : rc0 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc0B; exact hrc0B)
        exact hQ 1#64 mc1 (Or.inr rfl) hmc1 fun _ =>
          Or.inr (hcont (.here hcurLt (hok0 hrc0))))
      (fun _ => ?_)
    obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt hcurLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hcurLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hInl2B, hPoolB, _, _, _⟩
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact hcurLt, hmBufs hmc1, ?_⟩
    obtain ⟨Rnode, hmNode1⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
      (hmBufs hmc1)
    let raw := rawNodeRec in0 cert curBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ Rnode) mc1
      at hmNode1
    dsimp only; (try c0_hstraight)
    refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    c0_hstraight; refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mc1 hmc1)
      (fun hopOrB => ?_)
    have hopOr : nr.op = NodeOp.or.toUInt16 := by
      have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopOrB; exact hopOrB)
      exact bvp_u16_of_bv32 (hopEq.symm.trans h) (by decide)
    c0_hstep_nobound; c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
    · have har2 : nr.ar = .inline2 := by
        have h := of_decide_eq_true (by
          dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
        exact bvp_ar_of_bv32 (harEq.symm.trans h) (by decide)
      have ⟨ha0LtCur, ha1LtCur⟩ : nr.a0.toNat < curBv.toNat ∧ nr.a1.toNat < curBv.toNat := by
        rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
        · rw [hopOr] at hdt; exact absurd hdt (by decide)
        · exact ⟨h0, h1⟩
      have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans ha0LtCur hcurLt
      have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans ha1LtCur hcurLt
      (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNode1 rfl
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_
      rw [ha0Eq]; (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
      refine hCallC nr.a0.toBitVec mc1 _ X ha0Lt hmc1 ?_
      intro rcL mc2 _ hmc2 hokL; dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrcLB => by
          c0_hfast_nobound
          have hrcL : rcL = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrcLB; exact hrcLB)
          exact hQ 1#64 mc2 (Or.inr rfl) hmc2 fun _ =>
            Or.inr (hcont (.inline2Left hcurLt hnr hopOr har2 ha0Lt (hokL hrcL))))
        (fun _ => ?_)
      obtain ⟨_, hmNode2⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt)
        (hmBufs hmc2)
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ _) mc2
        at hmNode2
      (try c0_hstraight); refine wp_load_bytes_off 4 rfl (by decide) hmNode2 (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
      rw [ha1Eq]; c0_hfast_nobound; exact ihC (nr.a1.toBitVec, budBv - 1#64, ()) mc2 hbud1
        ⟨ha1Lt, hmc2, fun htail => hcont (.inline2Right hcurLt hnr hopOr har2 htail)⟩
    · c0_hstraight
      refine wp_jnz_split' (fun har3B => ?_) (fun _ => by c0_hfast_nobound; exact hret0 mc1 hmc1)
      have har3 : nr.ar = .pooled := by
        have h := of_decide_eq_true (by
          dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har3B; exact har3B)
        exact bvp_ar_of_bv32 (harEq.symm.trans h) (by decide)
      rcases hPoolB har3 with ⟨hpoolFit, hpoolCases⟩
      change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode curBv.toNat).size at hpoolFit
      have hpoolCh : ∀ j (_hj : j < nr.a1.toNat)
          (h : nr.a0.toNat + j < (d.poolForNode curBv.toNat).size),
          ((d.poolForNode curBv.toNat)[nr.a0.toNat + j]'h).toNat < curBv.toNat := by
        rcases hpoolCases with ⟨hdt, _, _, _⟩ | ⟨_, _, hch⟩
        · rw [hopOr] at hdt; exact absurd hdt (by decide)
        · exact hch
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPool
      refine ⟨in0, cert, _, hdag, hmDag hmc1, ?_⟩; dsimp only; c0_hstraight
      refine wp_loop_inv (ts := [i32]) (fun (kBv, ()) mk => kBv.toNat ≤ nr.a1.toNat ∧ InvMem mk)
        (fun (kBv, ()) _ => nr.a1.toNat - kBv.toNat)
        (fun Jk hJk => by c0_hfast_nogrp_nobound; exact hJk (0#32, ()) mc1 ⟨Nat.zero_le _, hmc1⟩)
        (fun Jk (kBv, ()) mk ⟨hkLe, hmK⟩ ihK => ?_)
      obtain ⟨_, hmNodeK⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt) (hmBufs hmK)
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) raw.toBytes ⋆ _) mk at hmNodeK
      (try c0_hstraight); refine wp_load_bytes_off 4 rfl (by decide) hmNodeK (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
      rw [ha1Eq]; c0_hstraight
      refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by c0_hfast_nobound; exact hret0 mk hmK)
      have hkLt : kBv.toNat < nr.a1.toNat := by
        dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
      (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmNodeK rfl
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_
      rw [ha0Eq]; (try c0_hstraight)
      have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode curBv.toNat).size := by omega
      have hidxVal : (BitVec.setWidth 64 nr.a0.toBitVec + BitVec.setWidth 64 kBv).toNat =
          nr.a0.toNat + kBv.toNat := by
        have h1 := nr.a0.toNat_lt; have h2 := kBv.isLt
        rw [bv64_add_toNat (by
              rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
              change nr.a0.toNat + kBv.toNat < 2 ^ 64; omega),
          bv32_setWidth64_toNat, bv32_setWidth64_toNat]; rfl
      refine bvp_wp_call_pool_elem hRd32 hctx hcurLt hidxLt (hmDag hmK) rfl hidxVal ?_
      let lk := (d.poolForNode curBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
      have hlkLt : lk.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) hcurLt
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
      refine hCallC lk.toBitVec mk _ X hlkLt hmK ?_
      intro rcK mk1 _ hmk1 hokK; dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrcKB => by
          c0_hfast_nobound
          have hrcK : rcK = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrcKB; exact hrcKB)
          exact hQ 1#64 mk1 (Or.inr rfl) hmk1 fun _ =>
            Or.inr (hcont (.pooled hcurLt hnr hopOr har3 hkLt
              (Array.getElem?_eq_getElem hidxLt) hlkLt (hokK hrcK))))
        (fun _ => by
          c0_hfast_nobound
          have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := by
            have := nr.a1.toNat_lt
            rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          exact ihK (kBv + 1#32, ()) mk1 (by dsimp only; rw [hk1]; omega) ⟨by omega, hmk1⟩)
public theorem cpc_bv_justify_hyp_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLit : Γ.Has "cpc_bv_lit_matches_hyp" cpcBvLitMatchesHypSpec) : ∀ xs m Q X, cpcBvJustifyHypSpec
    xs m Q X → Func.wp Γ cpc_bv_justify_hyp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndW, polyPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, polyOff, polyWs, poly, F,
     hstepPtr, hact, hw, hvmapPtr, hvmapOk, hpolyPtr, hpolyBnd, hbo, hparse, hm, hQ⟩
  rcases hact with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL,
    hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt, hresP⟩
  change Func.wp Γ (mkJustifyFunc "cpc_bv_lit_matches_hyp" 0 1) _ m Q X
  exact wp_bv_justify_gen Γ "cpc_bv_lit_matches_hyp" 0 1 cpcBvLitMatchesHypSpec
    hRd32 hAddr hPool hLit hstepPtr
    ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL, hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt,
      hresP⟩ hm
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, Or.inl rfl,
        hpolyPtr, hpolyBnd, hbo, hparse, hmx, hk⟩)
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, polyOff, polyWs, poly, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, Or.inr rfl,
        hpolyPtr, hpolyBnd, hbo, hparse, hmx, hk⟩) hQ
public theorem cpc_bv_match_goal_lit_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr"
    cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hUnwrap : Γ.Has
    "cpc_unwrap_not" cpcUnwrapNotSpec) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) (hSop : Γ.Has
    "cpc_bv_check_sop" cpcBvCheckSopSpec) : ∀ xs m Q X, cpcBvMatchGoalLitSpec xs m Q X → Func.wp
    Γ cpc_bv_match_goal_lit_body xs m Q X := by
  rintro ⟨workPtr, tid, isPremBv, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
     hctx, hwFit, hwlLe, hstEq, hw, _hbpW, hvmapPtr, hvmapOk, htidLt, _his01,
     hbpPtr, hbpBnd, hws32, hbo, hparse, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    bvp2_mem_cert hm
  unfold Func.wp cpc_bv_match_goal_lit_body
  refine wp_bv_atom_prefix Γ _ hAddr hSpack hUnwrap hctx hstEq hw htidLt hm (hret0 m hm)
    fun eqTid wantOp nr hhdr heqLt hnr har2 hopW ha0Lt ha1Lt ha0Sort ha1Sort hcertFit => ?_
  obtain ⟨hws6, _, _, pos1Nat, pos2Nat, hlhsP, hrhsP, _⟩ := bvp_parseProbWords_elim hparse
  have hbL := bvp_parsePairsAt_bounds hlhsP; have hbR := bvp_parsePairsAt_bounds hrhsP
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit,
    by change bpOff + 24 + 8 ≤ cert.length; omega, hmCert, ?_⟩
  dsimp only; (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit,
    by change bpOff + 32 + 8 ≤ cert.length; omega, hmCert, ?_⟩
  dsimp only; let nlhsBv := auxRd64 cert (bpOff + 24); let nrhsBv := auxRd64 cert (bpOff + 32)
  have hnlhsE : nlhsBv = bpWs.getD 3 0#64 := bvp_rd64_cert_bo (k := 3) hbo (by omega)
  have hnrhsE : nrhsBv = bpWs.getD 4 0#64 := bvp_rd64_cert_bo (k := 4) hbo (by omega)
  have hpos1Le : pos1Nat ≤ bpWs.length := by
    cases Nat.eq_zero_or_pos (bpWs.getD 3 0#64).toNat with
    | inl hz => rw [hz] at hlhsP; obtain ⟨_, rfl⟩ := bvp_pairs0_el hlhsP; omega
    | inr hp => exact hbL.2 hp
  have hnlhs32 : nlhsBv.toNat < 2 ^ 32 := by rw [hnlhsE]; omega
  have hnrhs32 : nrhsBv.toNat < 2 ^ 32 := by
    rw [hnrhsE]
    cases Nat.eq_zero_or_pos (bpWs.getD 4 0#64).toNat with
    | inl hz => omega
    | inr hp => have := hbR.2 hp; omega
  c0_hstraight; refine wp_loop_inv (ts := [i64, i64])
    (fun (posBv, jBv, ()) ml => ml = m ∧ jBv.toNat ≤ nlhsBv.toNat ∧
      ∃ rest, parsePairsAt bpWs (nlhsBv.toNat - jBv.toNat) posBv.toNat = some (rest, pos1Nat))
    (fun (_, jBv, ()) _ => nlhsBv.toNat - jBv.toNat)
    (fun Jl hJl => by
      c0_hfast_nogrp_nobound; refine hJl (6#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, bp.lhsProds, ?_⟩
      change parsePairsAt bpWs (nlhsBv.toNat - 0) 6 = _
      rw [Nat.sub_zero, hnlhsE]; exact hlhsP)
    (fun Jl (posBv, jBv, ()) ml ⟨hmlEq, hjLe, rest, hremP⟩ ihL => ?_)
  subst ml; c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : jBv.toNat < nlhsBv.toNat := by
      dsimp [Arg.val] at hjLtB; simpa [BitVec.ult, nlhsBv] using hjLtB
    rw [show nlhsBv.toNat - jBv.toNat = (nlhsBv.toNat - jBv.toNat - 1) + 1 by omega] at hremP
    obtain ⟨_, _, p2Nat, p3Nat, rest', haP, hbP, hrP, _⟩ := bvp_pairsS_el hremP
    obtain ⟨hp1Lt, _, hp2Def, hp2Le, _⟩ := bvp_poly_pos_el haP
    obtain ⟨hp2Lt, _, hp3Def, hp3Le, _⟩ := bvp_poly_pos_el hbP
    have hsh1 := bvp_shl3_nat (x := posBv) (by omega)
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit, by rw [hsh1]; omega, hmCert, ?_⟩; dsimp only
    let n1Bv := auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
      dsimp only [n1Bv]; rw [hsh1]; exact bvp_rd64_cert_bo hbo hp1Lt
    let p2Bv := posBv + (1 : Val i64) + (3 : Val i64) * n1Bv
    have hp2Eq : p2Bv.toNat = p2Nat := by
      dsimp only [p2Bv]; rw [bvp_pos_step (by rw [hn1Eq]; omega), hn1Eq]; omega
    have hsh2 : (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * p2Nat := by
      rw [bvp_shl3_nat (by rw [hp2Eq]; omega), hp2Eq]
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    refine ⟨certPtr, cert, bpOff, _, hbpPtr, hcertFit, by rw [hsh2]; omega, hmCert, ?_⟩; dsimp only
    let n2Bv := auxRd64 cert (bpOff + (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn2Eq : n2Bv = bpWs.getD p2Nat 0#64 := by
      dsimp only [n2Bv]; rw [hsh2]; exact bvp_rd64_cert_bo hbo hp2Lt
    c0_hfast_nogrp_nobound; let p3Bv := p2Bv + (1 : Val i64) + (3 : Val i64) * n2Bv
    have hp3Eq : p3Bv.toNat = p3Nat := by
      dsimp only [p3Bv]; rw [bvp_pos_step (by rw [hp2Eq, hn2Eq]; omega), hp2Eq, hn2Eq]; omega
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 :=
      bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
    exact ihL (p3Bv, jBv + 1#64, ()) m (by dsimp only; rw [hj1]; omega)
      ⟨rfl, by rw [hj1]; omega, rest', by
        rw [hj1, hp3Eq, show nlhsBv.toNat - (jBv.toNat + 1) = nlhsBv.toNat - jBv.toNat - 1
          by omega]; exact hrP⟩
  · have hjEq : nlhsBv.toNat = jBv.toNat := by
      have h : ¬ jBv.toNat < nlhsBv.toNat := by
        dsimp [Arg.val] at hjGeB; simpa [BitVec.ult, nlhsBv] using hjGeB
      omega
    rw [hjEq, Nat.sub_self] at hremP; obtain ⟨_, hpos1Eq⟩ := bvp_pairs0_el hremP
    have hpkL := bvp_pk_nv_cap (lo := (6 : Val i64)) (hi := nlhsBv) (by decide) hnlhs32
    have hpkR := bvp_pk_nv_cap (lo := posBv) (hi := nrhsBv) (by omega) hnrhs32
    have callSop : ∀ (tBv : BitVec 32) (pc : BitVec 64)
        (prods : List (List BvTerm × List BvTerm)) (ePos : Nat) {mx : Mem 64}
        {k : Tup Val [i64] → Expr Val Cont [i64]},
        tBv.toNat < d.nNodes → d.nodeSortExt tBv.toNat = .bv w →
        parsePairsAt bpWs (pc >>> 32).toNat (pc &&& 0xFFFFFFFF#64).toNat = some (prods, ePos) →
        InvMem mx →
        (∀ rc mx', (rc = 0#64 ∨ rc = 1#64) → InvMem mx' →
          (rc = 1#64 → ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tBv.toNat = evalSop (fun v => val
              ((auxVmapTids (cert.drop vmapOff) 0 (nvAndW &&& 0xFF#64).toNat).getD v 0).toNat)
              prods) →
          wp Γ Q X (k (rc, ())) mx') →
        wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_check_sop"
          (Arg.var workPtr, Arg.var tBv, Arg.var vmapPtr, Arg.var nvAndW, Arg.var bpPtr,
           Arg.var pc, ()) k) mx := by
      intro tBv pc prods ePos mx k htLt htSort hpP hmx hk
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSop
      exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, ePos, bpWs, prods, F,
        hctx, hwFit, hwlLe, hstEq, hw, hvmapPtr, hvmapOk, htLt, htSort,
        hbpPtr, hbpBnd, hbo, hpP, hmx, hk⟩
    have hpL : parsePairsAt bpWs (((6 : Val i64) ||| (nlhsBv <<< (OfNat.ofNat 32 : Nat))) >>>
        32).toNat (((6 : Val i64) ||| (nlhsBv <<< (OfNat.ofNat 32 : Nat))) &&&
        0xFFFFFFFF#64).toNat = some (bp.lhsProds, pos1Nat) := by
      rw [hpkL.1, hpkL.2, hnlhsE]; exact hlhsP
    have hpR : parsePairsAt bpWs ((posBv ||| (nrhsBv <<< (OfNat.ofNat 32 : Nat))) >>> 32).toNat
        ((posBv ||| (nrhsBv <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat =
        some (bp.rhsProds, pos2Nat) := by
      rw [hpkR.1, hpkR.2, ← hpos1Eq, hnrhsE]; exact hrhsP
    c0_hstraight
    refine wp_join_state (fun _ : Unit => ()) (fun _ mA => InvMem mA) (fun _ _ mA hmA => ?_)
      (fun Jtry2 hJtry2 => ?_)
    · (try dsimp only [Blocks.get]); c0_hstep_nobound; (try c0_hstraight)
      refine callSop nr.a1.toBitVec _ bp.lhsProds pos1Nat ha1Lt ha1Sort hpL hmA
        fun rc3 m3 _ hm3 hok3 => ?_
      dsimp only; c0_hstraight
      refine wp_jnz_split' (fun hrc3B => ?_) (fun _ => by c0_hfast_nobound; exact hret0 m3 hm3)
      have hrc3 : rc3 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc3B; exact hrc3B)
      (try c0_hstraight); refine callSop nr.a0.toBitVec _ bp.rhsProds pos2Nat ha0Lt ha0Sort hpR hm3
        fun rc4 m4 _ hm4 hok4 => ?_
      dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrc4B => by
          c0_hfast_nobound
          have hrc4 : rc4 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc4B; exact hrc4B)
          exact hQ 1#64 m4 (Or.inr rfl) hm4 fun _ =>
            ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
              Or.inr fun val hHom => ⟨hok3 hrc3 val hHom, hok4 hrc4 val hHom⟩⟩)
        (fun _ => by c0_hfast_nobound; exact hret0 m4 hm4)
    · (try c0_hstraight); refine callSop nr.a0.toBitVec _ bp.lhsProds pos1Nat ha0Lt ha0Sort hpL hm
        fun rc1 m1 _ hm1 hok1 => ?_
      dsimp only; c0_hstraight; refine wp_jnz_split' (fun hrc1B => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJtry2 () m1 hm1)
      have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
      (try c0_hstraight); refine callSop nr.a1.toBitVec _ bp.rhsProds pos2Nat ha1Lt ha1Sort hpR hm1
        fun rc2 m2 _ hm2 hok2 => ?_
      dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun hrc2B => by
          c0_hfast_nogrp_nobound
          have hrc2 : rc2 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc2B; exact hrc2B)
          exact hQ 1#64 m2 (Or.inr rfl) hm2 fun _ =>
            ⟨eqTid, wantOp, nr, hhdr, heqLt, hnr, har2, hopW, ha0Sort, ha1Sort,
              Or.inl fun val hHom => ⟨hok1 hrc1 val hHom, hok2 hrc2 val hHom⟩⟩)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJtry2 () m2 hm2)
public theorem cpc_bv_justify_goal_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hLit : Γ.Has "cpc_bv_match_goal_lit" cpcBvMatchGoalLitSpec) : ∀ xs m Q X, cpcBvJustifyGoalSpec
    xs m Q X → Func.wp Γ cpc_bv_justify_goal_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndW, bpPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, bpOff, bpWs, bp, F,
     hstepPtr, hact, hw, hbpW, hvmapPtr, hvmapOk, hbpPtr, hbpBnd, hbpWs32, hbo, hparse, hm, hQ⟩
  rcases hact with ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL,
    hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt, hresP⟩
  change Func.wp Γ (mkJustifyFunc "cpc_bv_match_goal_lit" 1 0) _ m Q X
  exact wp_bv_justify_gen Γ "cpc_bv_match_goal_lit" 1 0 cpcBvMatchGoalLitSpec
    hRd32 hAddr hPool hLit hstepPtr
    ⟨hctx, hwFit, hwlLe, hstEq, hfactLen, hscL, hmkL, hfB, hstepLt, hsAt, hposEnc, hwlk, hcLt,
      hresP⟩ hm
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
        hctx, hwFit, hwlLe, hstEq, hw, hbpW, hvmapPtr, hvmapOk, htLt, Or.inr rfl,
        hbpPtr, hbpBnd, hbpWs32, hbo, hparse, hmx, hk⟩)
    (fun tidBv mx Q' X' htLt hmx hk =>
      ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws, vmapOff, bpOff, bpWs, bp, F,
        hctx, hwFit, hwlLe, hstEq, hw, hbpW, hvmapPtr, hvmapOk, htLt, Or.inl rfl,
        hbpPtr, hbpBnd, hbpWs32, hbo, hparse, hmx, hk⟩) hQ
private theorem wp_bvp_loop4_mode0_final {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} (hPE :
    Γ.Has "bvpoly_poly_end" polyEndSpec) (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec) (hJH :
    Γ.Has "cpc_bv_justify_hyp" cpcBvJustifyHypSpec) (hJG : Γ.Has "cpc_bv_justify_goal"
    cpcBvJustifyGoalSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr :
    BitVec 64} {bpPtrV pwordsV vmapPtrV nvAndWV bpLenV bcPtrV bcLenV nhypsV modeV hypsStartV :
    BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array
    SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {stepIdx pos
    vmapOffC : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {a0 a1 a2 a3 : UInt32}
    {bpWs : List (BitVec 64)} {bp : BvPolyProb} {RcertBp F : Mem 64 → Prop} (hstepPtr : stepPtr =
    certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos)) (hact : RawStepRuleActiveCtx
    wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p rom c allSorts allSyms allNodes
    stepIdx pos ws s premTerms) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hauxEndBnd :
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length) (hbpLenLe : a0.toNat + a1.toNat
    ≤ c.header.auxBytes.toNat) (hbcLenLe : a2.toNat + a3.toNat ≤ c.header.auxBytes.toNat) (hdisjAb :
    a0.toNat + a1.toNat ≤ a2.toNat ∨ a2.toNat + a3.toNat ≤ a0.toNat) (hsubArgs : s.subBvpArgs? =
    some ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩) (hbpPtr : bpPtrV = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + a0.toNat)) (hbcPtr : bcPtrV = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + a2.toNat)) (hbpLenV : bpLenV.toNat = a1.toNat) (hbcLenV : bcLenV.toNat
    = a3.toNat) (hbpWs30 : bpWs.length < 2 ^ 30) (hpwE : pwordsV.toNat = bpWs.length) (hbpBnd :
    (c.header.layout.auxOff + a0.toNat) + 8 * bpWs.length ≤ cert.length) (hbpBo : bytesOf (t := i64)
    bpWs = sliceBytes cert (c.header.layout.auxOff + a0.toNat) a1.toNat) (hbpBo' : bytesOf (t :=
    i64) bpWs = (cert.drop (c.header.layout.auxOff + a0.toNat)).take (8 * bpWs.length)) (hcertArr :
    bytes certPtr cert = (array (t := i64) bpPtrV bpWs ⋆ RcertBp)) (hparseBp : parseProbWords bpWs =
    some bp) (haccH : parsePolysAt bpWs nhypsV.toNat hypsStartV.toNat = some (bp.hyps, bpWs.length))
    (hbpW : bp.width = ((nvAndWV >>> 8) &&& 0xFF#64).toNat) (hbpM : bp.mode = modeV.toNat) (hmodeLe
    : modeV.toNat ≤ 1) (hwValid : ValidWidth ((nvAndWV >>> 8) &&& 0xFF#64).toNat) (hvmapPtr :
    vmapPtrV = certPtr + BitVec.ofNat 64 vmapOffC) (hvmapOk : RawBvpVmapOk ⟨p, c⟩ cert vmapOffC
    (nvAndWV &&& 0xFF#64).toNat ((nvAndWV >>> 8) &&& 0xFF#64).toNat) (hm : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
    (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m) (hQ :
    ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes certPtr cert
    ⋆ CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header) (workLen.toNat -
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' → (r = 1#64 →
    RawSubBvpStepOk p c s premTerms) → Q (r, ()) m') : wp Γ Q X (.group (sig := [[i64, i64]]) (fun
    Js => Blocks.cons (fun p1 => .let_ (Op.mk (.cmp .ult i64 .bool (by decide) ) (Arg.var
    p1.snd.fst, Arg.var nhypsV, ())) fun p2 => .jnz (Arg.var p2.fst) (.let_ (Op.mk (.shl i64)
    (Arg.var p1.fst, Arg.imm 3, ())) fun p3 => .let_ (Op.mk (.add i64) (Arg.var bpPtrV, Arg.var
    p3.fst, ())) fun p4 => .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    "cpc_bv_justify_hyp" (Arg.var workPtr, Arg.var stepPtr, Arg.var vmapPtrV, Arg.var nvAndWV,
    Arg.var p4.fst, ()) fun p5 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var p5.fst,
    Arg.imm 0, ())) fun p6 => .jnz (Arg.var p6.fst) (.ret (Arg.imm 0, ())) (.call (as := [i64, i64,
    i64]) (bs := [i64]) "bvpoly_poly_end" (Arg.var bpPtrV, Arg.var pwordsV, Arg.var p1.fst, ()) fun
    pe => .let_ (Op.mk (.cmp .eq i64 .bool (by decide) ) (Arg.var pe.fst, Arg.imm
    18446744073709551615, ())) fun p7 => .jnz (Arg.var p7.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk
    (.add i64) (Arg.var p1.snd.fst, Arg.imm 1, ())) fun p8 => .jump Js.fst (Arg.var pe.fst, Arg.var
    p8.fst, ())))) (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add i64)
    (Arg.var workPtr, Arg.imm 40, ())) fun q4 => .load i64 (Arg.var q4.fst) fun ld0 => .let_ (Op.mk
    (.add i64) (Arg.var workPtr, Arg.imm 72, ())) fun q5 => .load i64 (Arg.var q5.fst) fun ld1 =>
    .let_ (Op.mk (.sub i64) (Arg.var ld0, Arg.var ld1, ())) fun q6 => .let_ (Op.mk (.lshr i64)
    (Arg.var q6.fst, Arg.imm 3, ())) fun q7 => .let_ (Op.mk (.shl i64) (Arg.var q7.fst, Arg.imm 3,
    ())) fun q8 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun q9 => .let_ (Op.mk (.add i64)
    (Arg.var workPtr, Arg.imm 72, ())) fun q10 => .load i64 (Arg.var q10.fst) fun ld2 => .let_
    (Op.mk (.add i64) (Arg.var workPtr, Arg.var ld2, ())) fun q11 => .call (as := [i64, i64, i64,
    i64, i64, i64]) (bs := [i64]) "bvpoly_check_bytes" (Arg.var bpPtrV, Arg.var bpLenV, Arg.var
    bcPtrV, Arg.var bcLenV, Arg.var q11.fst, Arg.var q9.fst, ()) fun rT => .ret (Arg.var rT.fst,
    ())) Blocks.nil) fun Jsw => .let_ (Op.mk (.cmp .ugt i64 .bool (by decide) ) (Arg.var q8.fst,
    Arg.imm 1073741824, ())) fun cSw => .jnz (Arg.var cSw.fst) (.jump Jsw.fst (Arg.imm 1073741824,
    ())) (.jump Jsw.fst (Arg.var q8.fst, ()))) Blocks.nil) fun Jg => .let_ (Op.mk (.cmp .eq i64
    .bool (by decide) ) (Arg.var modeV, Arg.imm 0, ())) fun q3 => .jnz (Arg.var q3.fst) (.call (as
    := [i64, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_justify_goal" (Arg.var workPtr, Arg.var
    stepPtr, Arg.var vmapPtrV, Arg.var nvAndWV, Arg.var bpPtrV, ()) fun rG => .let_ (Op.mk (.cmp .eq
    i64 .bool (by decide) ) (Arg.var rG.fst, Arg.imm 0, ())) fun cG => .jnz (Arg.var cG.fst) (.ret
    (Arg.imm 0, ())) (.jump Jg.fst ())) (.jump Jg.fst ()))) Blocks.nil) (fun Js => .jump Js.fst
    (Arg.var hypsStartV, Arg.imm 0, ()))) m := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let scr := workPtr + BitVec.ofNat 64 wl.scratchOff
  let auxOff := c.header.layout.auxOff
  let nVars := (nvAndWV &&& 0xFF#64).toNat; let w := ((nvAndWV >>> 8) &&& 0xFF#64).toNat
  let vmapTids := auxVmapTids (cert.drop vmapOffC) 0 nVars
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hact' := hact; have hwFit := hact.2.1
  rcases bv_step_active_props hact with ⟨_, _, _, _, _, _, _, hscrLeWl, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hstWorkLen, _, hstScrOff, _⟩
  let Rws : Mem 64 → Prop := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmSt : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆ (region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mx :=
    fun hmx => bvp2_mem_st_scr hmx
  have hmBpArr : ∀ {mx}, InvMem mx → (array (t := i64) bpPtrV bpWs ⋆
        (RcertBp ⋆ bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) mx :=
    fun hmx => bvp2_mem_bpArr hcertArr hmx
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos3Bv, i3Bv, ()) ml => i3Bv.toNat ≤ nhypsV.toNat ∧ InvMem ml ∧
      ∃ doneH restH, bp.hyps = doneH ++ restH ∧
        parsePolysAt bpWs (nhypsV.toNat - i3Bv.toNat) pos3Bv.toNat = some (restH, bpWs.length) ∧
        ∀ poly ∈ doneH, DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesBvpHyp d w vmapTids false ft poly)
            (fun ct => DagAtomImpliesBvpHyp d w vmapTids true ct poly))
    (fun (_, i3Bv, ()) _ => nhypsV.toNat - i3Bv.toNat)
    (fun J4 hJ4 => by
      c0_hfast_nogrp_nobound
      exact hJ4 (hypsStartV, 0#64, ()) m ⟨Nat.zero_le _, hm, [], bp.hyps, rfl,
          by rw [show (0#64).toNat = 0 from rfl, Nat.sub_zero]; exact haccH,
          fun _ h => absurd h List.not_mem_nil⟩)
    (fun J4 (pos3Bv, i3Bv, ()) ml ⟨hi3Le, hmL4, doneH, restH, hhEq, hremH, hdoneOk⟩ ih4 => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hi3LtB => ?_) (fun hi3GeB => ?_)
  · have hi3Lt : i3Bv.toNat < nhypsV.toNat := by
      dsimp [Arg.val] at hi3LtB; simpa [BitVec.ult] using hi3LtB
    rw [show nhypsV.toNat - i3Bv.toNat = (nhypsV.toNat - i3Bv.toNat - 1) + 1 by omega] at hremH
    obtain ⟨hPol, nextPos, restH', hhPol, hremH', hrestHEq⟩ := bvp_parsePolysAt_succ_elim hremH
    obtain ⟨_, _, _, hnextLe, hhS⟩ := bvp_poly_pos_el hhPol
    obtain ⟨hsubL, hboSub⟩ := bvp_cert_bo_sub hbpBo' (lo := pos3Bv.toNat) (hi := nextPos)
      (by omega) hnextLe
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJH
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      vmapOffC, (auxOff + a0.toNat) + 8 * pos3Bv.toNat,
      (bpWs.drop pos3Bv.toNat).take (nextPos - pos3Bv.toNat), hPol, F,
      hstepPtr, hact', hwValid, hvmapPtr, hvmapOk,
      by rw [hbpPtr, bvp_shl3_ofNat (by omega), BitVec.add_assoc, ← BitVec.ofNat_add],
      by rw [hsubL]; omega, hboSub, hhS, hmL4, ?_⟩
    intro rcH mH h01H hmH hokH; dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mH hmH)
      (fun hrcHNeB => ?_)
    have hrcH1 : rcH = 1#64 :=
      h01H.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrcHNeB; exact hrcHNeB))
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPE
    refine ⟨bpWs, _, hmBpArr hmH, hpwE, hbpWs30, fun nextBv hnextOk => ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mH hmH)
      (fun hnextNeB => ?_)
    obtain ⟨_, _, _, _, hhPol'⟩ :=
      hnextOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hnextNeB; exact hnextNeB))
    have hnextEq : nextBv.toNat = nextPos :=
      (Prod.mk.inj (Option.some.inj (hhPol.symm.trans hhPol'))).2.symm
    c0_hfast_nogrp_nobound
    have hi3_1 : (i3Bv + 1#64).toNat = i3Bv.toNat + 1 :=
      bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
    refine ih4 (nextBv, i3Bv + 1#64, ()) mH (by dsimp only; rw [hi3_1]; omega)
      ⟨by rw [hi3_1]; omega, hmH, doneH ++ [hPol], restH',
        by rw [hhEq, hrestHEq, List.append_assoc]; rfl,
        by rw [hi3_1, hnextEq, show nhypsV.toNat - (i3Bv.toNat + 1) =
          nhypsV.toNat - i3Bv.toNat - 1 by omega]; exact hremH',
        fun poly hmem => ?_⟩
    rw [List.mem_append, List.mem_singleton] at hmem; rcases hmem with hp | rfl
    · exact hdoneOk poly hp
    · exact hokH hrcH1
  · have hi3Eq : nhypsV.toNat = i3Bv.toNat := by
      have h : ¬ i3Bv.toNat < nhypsV.toNat := by
        dsimp [Arg.val] at hi3GeB; simpa [BitVec.ult] using hi3GeB
      omega
    rw [hi3Eq, Nat.sub_self] at hremH; obtain ⟨rfl, _⟩ := bvp_parsePolysAt_zero_elim hremH
    rw [List.append_nil] at hhEq; subst hhEq; c0_hstraight
    refine wp_join_state (fun _ : Unit => ()) (fun _ mG => InvMem mG ∧ (bp.mode = 1 ∨ (bp.mode = 0 ∧
            DagClauseJustifies d premTerms s.header.concl
              (fun ft => DagAtomMatchesBvpGoal d bp.width vmapTids true ft bp)
              (fun ct => DagAtomMatchesBvpGoal d bp.width vmapTids false ct bp))))
      (fun _ _ mG ⟨hmG, hgoalOk⟩ => ?_)
      (fun Jg hJg => ?_)
    · (try dsimp only [Blocks.get]); (try c0_hstraight)
      refine wp_load_state_u64 40 (hmSt hmG) (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_work_len ?_; rw [hstWorkLen]; (try c0_hstraight)
      refine wp_load_state_u64 72 (hmSt hmG) (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_scratch_off ?_; rw [hstScrOff]; c0_hstraight
      have hrawSw : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (OfNat.ofNat 3 : Nat)) <<<
          (OfNat.ofNat 3 : Nat)).toNat = (remScr / 8) * 8 := bvp_rawSw_nat hscrLeWl
      refine wp_join_state (fun sw : BitVec 64 => (sw, ()))
        (fun sw m' => m' = mG ∧ sw.toNat ≤ remScr ∧ sw.toNat ≤ 0x40000000)
        (fun _ swBv m' ⟨hm', hswLeRem, hsw32⟩ => ?_)
        (fun Jsw hJsw => by
          refine wp_jnz_split'
            (fun hgtB => by
              c0_hfast_nogrp_nobound
              have h : (0x40000000#64 : BitVec 64).ult
                  (((workLen - BitVec.ofNat 64 wl.scratchOff) >>>
                    (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = true := by
                dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB; exact hgtB
              rw [BitVec.ult, decide_eq_true_eq, hrawSw] at h
              exact hJsw 0x40000000#64 mG ⟨rfl, by dsimp [remScr] at h ⊢; omega, Nat.le_refl _⟩)
            (fun hleB => by
              c0_hfast_nogrp_nobound
              have h : (0x40000000#64 : BitVec 64).ult
                  (((workLen - BitVec.ofNat 64 wl.scratchOff) >>>
                    (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = false := by
                dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB; exact hleB
              rw [BitVec.ult, decide_eq_false_iff_not, hrawSw] at h
              exact hJsw _ mG ⟨rfl, by rw [hrawSw]; omega,
                by rw [hrawSw]; exact Nat.le_of_not_lt h⟩))
      subst m'; (try dsimp only [Blocks.get]); (try c0_hstraight)
      refine wp_load_state_u64 72 (hmSt hmG) (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_scratch_off ?_; rw [hstScrOff]
      let bpBytes := sliceBytes cert (auxOff + a0.toNat) a1.toNat
      let bcBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
      have hbpBLen : bpBytes.length = a1.toNat := by
        dsimp only [bpBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
      have hbcBLen : bcBytes.length = a3.toNat := by
        dsimp only [bcBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
      have ha1Lt32 := a1.toNat_lt; have ha3Lt32 := a3.toNat_lt
      obtain ⟨Fbc, hsplitBc⟩ := bvp_bytes_split_two_disjoint certPtr cert
        (auxOff + a0.toNat) a1.toNat (auxOff + a2.toNat) a3.toNat
        (by omega) (by omega)
        (by rcases hdisjAb with h | h <;> first | (left; omega) | (right; omega)) (by omega)
      rw [← hbpPtr, ← hbcPtr] at hsplitBc
      have hspSw := region_split_eq (a := scr) (n1 := swBv.toNat) (n2 := remScr - swBv.toNat)
        (n := remScr) (by omega) (by omega)
      obtain ⟨wb, hwbL, hmCB⟩ :=
        bvp2_mem_cb_pre (by omega) hspSw hsplitBc (bvp2_mem_st_scr hmG)
      (try c0_hstraight); apply wp_call_of_spec
      dsimp (config := { zeta := false }) only [vals, Arg.val]; apply hCB
      refine ⟨bpBytes, bcBytes, wb, _, hmCB,
        by rw [hbpLenV, hbpBLen], by rw [hbcLenV, hbcBLen], hwbL.symm,
        by omega, by omega, by omega, ?_⟩
      intro rc wb' mF hwb'L h01F hmF hcbOk
      dsimp (config := { zeta := false }) only; c0_hfast_nogrp_nobound
      have hmFinal : InvMem mF :=
        bvp2_mem_cb_post (by omega) (hwb'L.trans hwbL) rfl hspSw hsplitBc hmF
      refine hQ rc mF h01F hmFinal fun hrc1 => ?_
      obtain ⟨ps, p', hpsBo, hpsParse, hpValid⟩ := hcbOk hrc1
      obtain rfl : ps = bpWs := bvp_bytesOf64_inj (hpsBo.trans hbpBo.symm)
      have hpEq : p' = bp := Option.some.inj (hpsParse.symm.trans hparseBp); subst p'
      rcases hvmapOk with ⟨hnv16, _, hvmapTidsOk⟩; rw [← hbpW] at hvmapTidsOk
      have hdoneOk' : ∀ poly ∈ bp.hyps, DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesBvpHyp d bp.width vmapTids false ft poly)
            (fun ct => DagAtomImpliesBvpHyp d bp.width vmapTids true ct poly) := by
        rw [hbpW]; exact hdoneOk
      exact ⟨⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩, bp, vmapTids, hsubArgs, hpValid,
        by dsimp only [vmapTids, auxVmapTids, nVars];
           rw [List.length_map, List.length_range]; exact hnv16,
        hvmapTidsOk, hdoneOk', hgoalOk⟩
    · refine wp_jnz_split' (fun hm0B => ?_)
        (fun hmNe0B => by
          c0_hfast_nogrp_nobound
          have hne0 : modeV.toNat ≠ 0 := fun hz =>
            of_decide_eq_false (by dsimp [Arg.val] at hmNe0B; exact hmNe0B)
              (BitVec.eq_of_toNat_eq hz)
          exact hJg () ml ⟨hmL4, Or.inl (by omega)⟩)
      have hm0 : bp.mode = 0 := by
        have h : modeV = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hm0B; exact hm0B)
        rw [hbpM, h]; rfl
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJG
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
        vmapOffC, auxOff + a0.toNat, bpWs, bp, F,
        hstepPtr, hact', hwValid, hbpW, hvmapPtr, hvmapOk, hbpPtr, hbpBnd,
        Nat.lt_trans hbpWs30 (by decide), hbpBo', hparseBp,
        hmL4, ?_⟩
      intro rcG mG h01G hmG hokG; dsimp only; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mG hmG)
        (fun hrcGNeB => ?_)
      have hrcG1 : rcG = 1#64 :=
        h01G.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrcGNeB; exact hrcGNeB))
      c0_hfast_nogrp_nobound; refine hJg () mG ⟨hmG, Or.inr ⟨hm0, ?_⟩⟩; rw [hbpW]; exact hokG hrcG1
private theorem bv_sub_bvp_arg_bounds {a0 a1 a2 a3 auxB : UInt32} (hbpOffB : (BitVec.setWidth 64
    auxB.toBitVec).ult (BitVec.setWidth 64 a0.toBitVec) = false) (hbpLenB : ((BitVec.setWidth 64
    auxB.toBitVec - BitVec.setWidth 64 a0.toBitVec).ult (BitVec.setWidth 64 a1.toBitVec)) = false)
    (hbcOffB : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a2.toBitVec) = false)
    (hbcLenB : ((BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a2.toBitVec).ult
    (BitVec.setWidth 64 a3.toBitVec)) = false) (hbpModB : ((BitVec.setWidth 64 a1.toBitVec &&& 7#64)
    != 0#64) = false) (hbpGe48B : (BitVec.setWidth 64 a1.toBitVec).ult 48#64 = false) : a0.toNat ≤
    auxB.toNat ∧ a2.toNat ≤ auxB.toNat ∧ a0.toNat + a1.toNat ≤ auxB.toNat ∧ a2.toNat + a3.toNat ≤
    auxB.toNat ∧ a1.toNat % 8 = 0 ∧ 48 ≤ a1.toNat := by
  have u32Le : ∀ {x y : UInt32},
      (BitVec.setWidth 64 y.toBitVec).ult (BitVec.setWidth 64 x.toBitVec) = false →
      x.toNat ≤ y.toNat := fun h => by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    exact Nat.le_of_not_lt h
  have h0 := u32Le hbpOffB; have h2 := u32Le hbcOffB
  have hSub : ∀ {x l : UInt32}, x.toNat ≤ auxB.toNat →
      ((BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 x.toBitVec).ult
        (BitVec.setWidth 64 l.toBitVec)) = false → x.toNat + l.toNat ≤ auxB.toNat := by
    intro x l hle h
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hle)),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    change ¬ auxB.toNat - x.toNat < l.toNat at h; omega
  have hmod : a1.toNat % 8 = 0 := by
    have hm := bv64_mod8_zero_of_and7 (bne_eq_false_iff_eq.mp hbpModB)
    rwa [bv32_setWidth64_toNat] at hm
  have h48 : 48 ≤ a1.toNat := by
    have h : ¬ a1.toNat < 48 := by simpa [BitVec.ult, bv32_setWidth64_toNat] using hbpGe48B
    omega
  exact ⟨h0, h2, hSub h0 hbpLenB, hSub h2 hbcLenB, hmod, h48⟩
private theorem bv_sub_bvp_vmap_hdr_bounds {auxB : UInt32} {vmapOffBv : BitVec 64} {auxOff certLen :
    Nat} (hauxEnd : auxOff + auxB.toNat ≤ certLen) (hvoLeB : (BitVec.setWidth 64 auxB.toBitVec).ult
    vmapOffBv = false) (h4LeB : ((BitVec.setWidth 64 auxB.toBitVec - vmapOffBv).ult 4#64) = false) :
    vmapOffBv.toNat ≤ auxB.toNat ∧ (auxOff + vmapOffBv.toNat) + 0 + 4 ≤ certLen := by
  have hvoLe : vmapOffBv.toNat ≤ auxB.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat] at hvoLeB
    exact Nat.le_of_not_lt hvoLeB
  have h4 := h4LeB
  rw [BitVec.ult, decide_eq_false_iff_not,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv32_setWidth64_toNat]; exact hvoLe)),
    bv32_setWidth64_toNat, show (4#64).toNat = 4 from rfl] at h4
  change ¬ auxB.toNat - vmapOffBv.toNat < 4 at h4; exact ⟨hvoLe, by omega⟩
private theorem bv_sub_bvp_vmap_rem_bounds {auxB : UInt32} {vmapOffBv nVarsBv : BitVec 64} {auxOff
    certLen : Nat} (hauxEnd : auxOff + auxB.toNat ≤ certLen) (hvoLe : vmapOffBv.toNat ≤ auxB.toNat)
    (hnv16B : (16#64 : BitVec 64).ult nVarsBv = false) (hvmRemB : ((BitVec.setWidth 64 auxB.toBitVec
    - vmapOffBv).ult (((1 : Val i64) + nVarsBv) <<< (OfNat.ofNat 2 : Nat))) = false) : nVarsBv.toNat
    ≤ 16 ∧ (auxOff + vmapOffBv.toNat) + 4 * (1 + nVarsBv.toNat) ≤ certLen := by
  have hnv16 : nVarsBv.toNat ≤ 16 := by
    have h := hnv16B
    rw [BitVec.ult, decide_eq_false_iff_not, show (16#64).toNat = 16 from rfl] at h; omega
  have hsh : (((1 : Val i64) + nVarsBv) <<< (OfNat.ofNat 2 : Nat)).toNat =
      4 * (1 + nVarsBv.toNat) := by
    have h1 : ((1 : Val i64) + nVarsBv).toNat = 1 + nVarsBv.toNat :=
      bv64_add_toNat (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    change (1 + nVarsBv.toNat) * 4 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h := hvmRemB
  rw [BitVec.ult, decide_eq_false_iff_not, hsh,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bv32_setWidth64_toNat]; exact hvoLe)),
    bv32_setWidth64_toNat] at h
  change ¬ auxB.toNat - vmapOffBv.toNat < 4 * (1 + nVarsBv.toNat) at h; exact ⟨hnv16, by omega⟩
private theorem bv_sub_bvp_aidx_val {npBv : BitVec 32} {nPrem : Nat} (hnp : npBv.toNat = nPrem)
    {k : Nat} (hk : k < 4) :
    ((4#64 + BitVec.setWidth 64 npBv) + BitVec.ofNat 64 k).toNat = 4 + nPrem + k := by
  have hnpLt := npBv.isLt
  have h1 : (4#64 + BitVec.setWidth 64 npBv).toNat = 4 + nPrem := by
    rw [bv64_add_toNat (by rw [show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
      show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat, hnp]
  rw [bv64_add_toNat (by rw [h1, bv64_ofNat_toNat_of_lt (by omega)]; omega),
    h1, bv64_ofNat_toNat_of_lt (by omega)]
private theorem bv_sub_bvp_disj_le {a b c : UInt32} (ha : a.toNat + b.toNat < 2 ^ 64)
    (h : ((BitVec.setWidth 64 a.toBitVec + BitVec.setWidth 64 b.toBitVec).ule
      (BitVec.setWidth 64 c.toBitVec)) = true) : a.toNat + b.toNat ≤ c.toNat := by
  rw [BitVec.ule, decide_eq_true_eq,
    bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact ha),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h; exact h
private theorem wp_bvp_call_poly_end {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec) {bpPtr posBv pwordsBv : BitVec 64}
    {bpWs : List (BitVec 64)} {R : Mem 64 → Prop} (hmBp : (array (t := i64) bpPtr bpWs ⋆ R) m)
    (hpwE : pwordsBv.toNat = bpWs.length) (hbp30 : bpWs.length < 2 ^ 30)
    (hret0 : Q (0#64, ()) m) (cont : Tup Val [i64] → Expr Val Cont [i64])
    (hk : ∀ pNBv : BitVec 64, pNBv.toNat ≤ bpWs.length → ∀ poly,
      parsePolyAt bpWs posBv.toNat = some (poly, pNBv.toNat) → wp Γ Q X (cont (pNBv, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_poly_end"
      (Arg.var bpPtr, Arg.var pwordsBv, Arg.var posBv, ()) fun pe =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
        (Arg.var pe.fst, Arg.imm 18446744073709551615, ())) fun p7 =>
      .jnz (Arg.var p7.fst) (.ret (Arg.imm 0, ())) (cont pe)) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPE
  refine ⟨bpWs, _, hmBp, hpwE, hbp30, fun pBv hpOk => ?_⟩; dsimp only; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0fg; exact hret0) (fun hpNeB => ?_)
  obtain ⟨_, hpLe, _, poly, hpoly⟩ := hpOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hpNeB; exact hpNeB))
  exact hk pBv hpLe poly hpoly
private theorem bv_sub_bvp_vmap_ok {d : DagView} {cert : List UInt8} {vmapOffC w : Nat}
    {nVarsBv : BitVec 64} (hnv16 : nVarsBv.toNat ≤ 16)
    (hvmRem : vmapOffC + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hvOk : ∀ k < nVarsBv.toNat, let vt := (auxRd32 (cert.drop vmapOffC) (4 * (1 + k))).toNat
      vt < d.nNodes ∧ d.nodeSortExt vt = .bv w) :
    RawBvpVmapOk d cert vmapOffC nVarsBv.toNat w := by
  refine ⟨hnv16, hvmRem, fun vt hvt => ?_⟩; dsimp only [auxVmapTids] at hvt
  rw [List.mem_map] at hvt; rcases hvt with ⟨k, hk, rfl⟩; rw [List.mem_range] at hk
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _), Nat.add_zero]; exact hvOk k hk
private theorem bv_sub_bvp_vmap_step {d : DagView} {cert : List UInt8} {vmapOffC w : Nat}
    {vBv nVarsBv vtid : BitVec 64} (hvLt : vBv.toNat < nVarsBv.toNat)
    (hvtid : vtid = auxRd32 cert (vmapOffC + 4 * (1 + vBv.toNat)))
    (hvtLt : vtid.toNat < d.nNodes) (hvtSort : d.nodeSortExt vtid.toNat = .bv w)
    (hvOk : ∀ k < vBv.toNat, let vt := (auxRd32 (cert.drop vmapOffC) (4 * (1 + k))).toNat
      vt < d.nNodes ∧ d.nodeSortExt vt = .bv w) :
    ∀ k < (vBv + 1#64).toNat, let vt := (auxRd32 (cert.drop vmapOffC) (4 * (1 + k))).toNat
      vt < d.nNodes ∧ d.nodeSortExt vt = .bv w := by
  have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := bv64_add_toNat
    (by rw [show (1#64).toNat = 1 from rfl]; omega)
  intro k hk; rw [hv1] at hk; by_cases hlt : k < vBv.toNat
  · exact hvOk k hlt
  · obtain rfl : k = vBv.toNat := by omega
    dsimp only; rw [auxRd32_drop, ← hvtid]; exact ⟨hvtLt, hvtSort⟩
private theorem bv_sub_bvp_vtid_lt {n : Nat} {vtid : BitVec 64} (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).ule vtid = false) : vtid.toNat < n := by
  rw [BitVec.ule, decide_eq_false_iff_not, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn] at h; omega
private theorem bv_sub_bvp_spack_sort {d : DagView} {in0 cert : List UInt8}
    {wBv vtid : BitVec 64} (hw : ValidWidth wBv.toNat)
    (hsw : (BitVec.setWidth 32 vtid).toNat = vtid.toNat)
    (h : rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat =
      ((3#64 <<< (OfNat.ofNat 32 : Nat)) ||| wBv))
    (hp : ∀ w < 2 ^ 32, rawNodeSpack in0 cert vtid.toNat =
      ((3#64 <<< (OfNat.ofNat 32 : Nat)) ||| BitVec.ofNat 64 w) ↔
      (1 ≤ w ∧ w < maxBvWidth ∧ d.nodeSortExt vtid.toNat = .bv w)) :
    d.nodeSortExt vtid.toNat = .bv wBv.toNat := by
  have hwB : wBv = BitVec.ofNat 64 wBv.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hsw, hwB] at h
  exact ((hp wBv.toNat (Nat.lt_of_le_of_lt (validWidth_le64 hw) (by decide))).mp h).2.2

public theorem cpc_check_sub_bvp_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec) (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec) (hJH : Γ.Has "cpc_bv_justify_hyp"
    cpcBvJustifyHypSpec) (hJG : Γ.Has "cpc_bv_justify_goal" cpcBvJustifyGoalSpec) : ∀ xs m Q X,
    cpcCheckSubBvpSpec xs m Q X → Func.wp Γ cpc_check_sub_bvp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0,
    cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact,
    hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let scr := workPtr + BitVec.ofNat 64 wl.scratchOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hret0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M := hret0 m hm; have hact' := hact
  let auxOff := c.header.layout.auxOff; let stepOff := c.header.layout.stepOff
  let ch := certHdrAt cert; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases bv_step_active_props hact with ⟨hdag, hcHdr, hcf, hcertFit, htotND32, _, _, _, _,
    hauxEndBnd, _, hargSz, hstep4, hstepBnd, _, hflZeroIff, _, hnpEq, hnaEq, _, hargsAt,
    hnodeBoundEq, hchAuxB, hstIn0, hstCert, _, _, _, hstTotN⟩
  have hinv := rawDagCtx_inv hact.1
  have haNodesSz : allNodes.size = d.nNodes := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let Rws : Mem 64 → Prop := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmSt : ∀ {mx}, InvMem mx → (bytes workPtr ws.state.toBytes ⋆ (region scr remScr ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) mx := fun hmx => bvp2_mem_st_scr hmx
  have hmCert : ∀ {mx}, InvMem mx → (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl
      remScr ws ⋆ F)) mx := fun hmx => bvp2_mem_cert hmx
  have hmBufs : ∀ {mx}, InvMem mx → (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl
      remScr ws ⋆ F)) mx := fun hmx => bvp2_mem_bufs hmx
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) (hmCert hm)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) (hmCert hm)
  have hshL : sh.toBytes.length = 16 := sh.toBytes_length
  unfold Func.wp cpc_check_sub_bvp_body; (try c0_hstraight)
  refine wp_load_state_0 (hmSt hm) rfl ?_; (try c0_hstraight); rw [hstIn0]
  refine wp_load_state_u64 16 (hmSt hm) (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_cert_ptr ?_; (try c0_hstraight); rw [hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert hm, ?_⟩; dsimp only; rw [← hcHdr]; (try c0_hstraight)
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl)
    (CpcCertHdr.toBytes_length ch) (by decide) (CpcCertHdr.slice_aux_bytes ch) ?_; rw [hchAuxB]
  (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [hshL]; decide) (by rw [hshL]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [hshL]; decide) (by rw [hshL]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [hshL]; decide) (by rw [hshL]; decide) sh.slice_n_prem ?_
  (try c0_hstraight); refine wp_load_bytes_off 12 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [hshL]; decide) (by rw [hshL]; decide) sh.slice_n_arg ?_
  c0_hstraight; jzr_ hret0M; c0_hstraight; jzr hret0M, hflEqB; c0_hstraight; jzr hret0M, hnaEqB
  have hsFlags0 : s.header.flags = stepFlagNone :=
    hflZeroIff.mp (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hflEqB; exact hflEqB))
  have hna4 : sh.n_arg = 4#32 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnaEqB; exact hnaEqB)
  have hsNa4 : s.args.size = 4 := by rw [hargSz, hnaEq, hna4]; rfl
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 2; omega
  have haidxVal : ∀ k < 4, ((4#64 + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
      4 + s.header.nPrem.toNat + k := fun k hk => bv_sub_bvp_aidx_val (by rw [hnpEq]; rfl) hk
  have readArg : ∀ (k : Nat) (_hk : k < 4) {aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val
      Cont [i64]}, aIdx.val.toNat = 4 + s.header.nPrem.toNat + k → wp Γ Q X (cont ((s.args[k]'(by
      omega)).toBitVec, ())) m → wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
      (Arg.var stepPtr, aIdx, ()) cont) m := fun k hk aIdx cont haIdx hcont => by
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have hna : s.header.nArg.toNat = 4 := by rw [hnaEq, hna4]; rfl
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, by rw [haIdx]; omega,
      hmCert hm, ?_⟩; dsimp only
    have heq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + aIdx.val.toNat)) =
        (s.args[k]'(by omega)).toBitVec := by
      rw [hargsAt k (by omega), haIdx, show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) =
          stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k by omega]; rfl
    rwa [heq]
  (try c0_hstraight); refine readArg 0 (by decide) (by simpa using haidxVal 0 (by decide)) ?_
  (try c0_hstraight); refine readArg 1 (by decide) (haidxVal 1 (by decide)) ?_
  (try c0_hstraight); refine readArg 2 (by decide) (haidxVal 2 (by decide)) ?_
  (try c0_hstraight); refine readArg 3 (by decide) (haidxVal 3 (by decide)) ?_; c0_hstraight
  let a0 := s.args[0]'(by omega); let a1 := s.args[1]'(by omega)
  let a2 := s.args[2]'(by omega); let a3 := s.args[3]'(by omega)
  let args : SubBvpArgs := ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat⟩
  have hsubArgs : s.subBvpArgs? = some args := by
    unfold StepRec.subBvpArgs?; simp [hsNa4, hsFlags0, stepFlagNone, args, a0, a1, a2, a3]
  jzr_ hret0M; c0_hstraight; jzr_ hret0M; c0_hstraight; jzr hret0M, hbpOffB
  c0_hstraight; jzr hret0M, hbpLenB; c0_hstraight; jzr hret0M, hbcOffB
  c0_hstraight; jzr hret0M, hbcLenB; c0_hstraight; jzr hret0M, hbpModB
  c0_hstraight; jzr_ hret0M; c0_hstraight; jzr hret0M, hbpGe48B
  obtain ⟨hbpOffLe, hbcOffLe, hbpLenLe, hbcLenLe, hbpMod8, hbpGe48⟩ := bv_sub_bvp_arg_bounds
    (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (by cmpVal hbpOffB) (by cmpVal hbpLenB)
    (by cmpVal hbcOffB) (by cmpVal hbcLenB) (by dsimp [Arg.val] at hbpModB; exact hbpModB)
    (by cmpVal hbpGe48B)
  have ha1Lt32 := a1.toNat_lt; have ha3Lt32 := a3.toNat_lt
  have hauxB32 := c.header.auxBytes.toNat_lt
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ (a0.toNat +
      a1.toNat ≤ a2.toNat ∨ a2.toNat + a3.toNat ≤ a0.toNat)) (fun _ _ m' ⟨hm', hdisjAb⟩ => ?_)
    (fun Jdisj hJdisj => wp_jnz_split' (fun hd1B => by
        c0fg; exact hJdisj () m ⟨rfl, Or.inl (bv_sub_bvp_disj_le (by omega)
          (by dsimp [Arg.val] at hd1B; exact hd1B))⟩)
      (fun _ => by c0_hstraight; exact wp_jnz_split' (fun hd2B => by
          c0fg; exact hJdisj () m ⟨rfl, Or.inr (bv_sub_bvp_disj_le (by omega)
            (by dsimp [Arg.val] at hd2B; exact hd2B))⟩) (fun _ => by c0fg; exact hret0M)))
  subst m'; (try dsimp only [Blocks.get])
  let bpPtr := certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 a0.toBitVec
  let bcPtr := certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 a2.toBitVec
  have hbpPtr : bpPtr = certPtr + BitVec.ofNat 64 (auxOff + a0.toNat) := by
    dsimp only [bpPtr]; rw [bvp_bv32_zext64_eq_ofNat, ptr_add_ofNat_assoc]; rfl
  have hbcPtr : bcPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) := by
    dsimp only [bcPtr]; rw [bvp_bv32_zext64_eq_ofNat, ptr_add_ofNat_assoc]; rfl
  let bpBytes := sliceBytes cert (auxOff + a0.toNat) a1.toNat
  have hbpBLen : bpBytes.length = a1.toNat := by
    dsimp only [bpBytes, sliceBytes]; rw [List.length_take, List.length_drop]; omega
  obtain ⟨bpWs, hbpWsL, hbpBo⟩ := bvp_exists_words64 (a1.toNat / 8) bpBytes (by omega)
  have hbpWs6 : 6 ≤ bpWs.length := (by omega); have hbpWs30 : bpWs.length < 2 ^ 30 := by omega
  have hbpBnd : (auxOff + a0.toNat) + 8 * bpWs.length ≤ cert.length := by omega
  have hbpBo' : bytesOf (t := i64) bpWs = (cert.drop (auxOff + a0.toNat)).take (8 * bpWs.length) :=
    by rw [hbpBo, show 8 * bpWs.length = a1.toNat by omega]; rfl
  obtain ⟨RcertBp, hcertArr⟩ := bvp_cert_bp_arr hcertFit hbpPtr hbpBnd hbpBo'
  have rdBp64 : ∀ (k : Nat) (_hk : k < 6) {aOff : Arg Val i64} {cont : Tup Val [i64] → Expr Val
      Cont [i64]}, aOff.val.toNat = 8 * k → wp Γ Q X (cont (bpWs.getD k 0#64, ())) m → wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (Arg.var bpPtr, aOff, ()) cont) m :=
      fun k hk aOff cont haOff hcont => by
    apply wp_call_of_spec; dsimp only [vals]; apply hAux64
    refine ⟨certPtr, cert, auxOff + a0.toNat, _, hbpPtr, hcertFit, by rw [haOff]; omega,
      hmCert hm, ?_⟩; dsimp only; rw [haOff, bvp_rd64_cert_bo hbpBo' (by omega)]; exact hcont
  (try c0_hstraight); refine rdBp64 0 (by decide) rfl ?_; c0_hstraight; jzr hret0M, hmagB
  have hmagWs : bpWs.getD 0 0#64 = bvPolyMagic :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hmagB; exact hmagB)
  (try c0_hstraight); refine rdBp64 1 (by decide) rfl ?_; (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMask; intro maskBv hmaskOk; dsimp only
  c0_hstraight; jzr hret0M, hmaskNeB; let wBv := bpWs.getD 1 0#64
  have hwValid : ValidWidth wBv.toNat :=
    (hmaskOk (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hmaskNeB; exact hmaskNeB))).1
  (try c0_hstraight); refine rdBp64 2 (by decide) rfl ?_; (try c0_hstraight)
  refine rdBp64 3 (by decide) rfl ?_; (try c0_hstraight); refine rdBp64 4 (by decide) rfl ?_
  (try c0_hstraight); refine rdBp64 5 (by decide) rfl ?_; c0_hstraight
  let modeBv := bpWs.getD 2 0#64; let nlhsBv := bpWs.getD 3 0#64
  let nrhsBv := bpWs.getD 4 0#64; let nhypsBv := bpWs.getD 5 0#64; jzr hret0M, hmodeLeB
  have hmodeLe : modeBv.toNat ≤ 1 := by
    have h : ((1#64 : BitVec 64).ult modeBv) = false := by cmpVal hmodeLeB
    rw [BitVec.ult, decide_eq_false_iff_not, show (1#64).toNat = 1 from rfl] at h; omega
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ (modeBv.toNat = 1 →
      nlhsBv.toNat = 0 ∧ nrhsBv.toNat = 0)) (fun _ _ m' ⟨hm', hmode1⟩ => ?_)
    (fun Jm1 hJm1 => wp_jnz_split' (fun hm1B => by
        c0_hstraight; jzr hret0M, hnl0B; c0_hstraight; jzr hret0M, hnr0B; c0fg
        have h1 : nlhsBv = 0#64 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnl0B; exact hnl0B)
        have h2 : nrhsBv = 0#64 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnr0B; exact hnr0B)
        exact hJm1 () m ⟨rfl, fun _ => ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩⟩)
      (fun hmNe1B => by
        c0fg; have hne : modeBv ≠ 1#64 :=
          of_decide_eq_false (by dsimp [Arg.val] at hmNe1B; exact hmNe1B)
        exact hJm1 () m ⟨rfl, fun h => absurd (BitVec.eq_of_toNat_eq h) hne⟩))
  subst m'; (try dsimp only [Blocks.get]); c0_hstraight
  jzr hret0M, hnlLeB; c0_hstraight; jzr hret0M, hnrLeB; c0_hstraight; jzr hret0M, hnhLeB
  let pwordsBv := (BitVec.setWidth 64 a1.toBitVec) >>> (OfNat.ofNat 3 : Nat)
  have hpwE : pwordsBv.toNat = bpWs.length := by
    dsimp only [pwordsBv]; rw [BitVec.toNat_ushiftRight, bv32_setWidth64_toNat,
      Nat.shiftRight_eq_div_pow]; exact hbpWsL.symm
  have lePw : ∀ {x : BitVec 64}, pwordsBv.ult x = false → x.toNat ≤ bpWs.length := fun {x} h => by
    rw [BitVec.ult, decide_eq_false_iff_not, hpwE] at h; omega
  have hnlLe : nlhsBv.toNat ≤ bpWs.length := lePw (by cmpVal hnlLeB)
  have hnrLe : nrhsBv.toNat ≤ bpWs.length := lePw (by cmpVal hnrLeB)
  have hlrSum : (nlhsBv + nrhsBv).toNat = nlhsBv.toNat + nrhsBv.toNat := bv64_add_toNat (by omega)
  have hmBpArr : ∀ {mx}, InvMem mx → (array (t := i64) bpPtr bpWs ⋆ (RcertBp ⋆ bytes in0Ptr in0 ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F)) mx := fun {mx} hmx => bvp2_mem_bpArr hcertArr hmx
  c0_hstraight; refine wp_loop_inv (ts := [i64, i64]) (fun (posBv, iBv, ()) ml => ml = m ∧
      iBv.toNat ≤ nlhsBv.toNat + nrhsBv.toNat ∧ posBv.toNat ≤ bpWs.length ∧ ∃ pairs, parsePairsAt
      bpWs iBv.toNat 6 = some (pairs, posBv.toNat)) (fun (_, iBv, ()) _ => nlhsBv.toNat +
      nrhsBv.toNat - iBv.toNat) (fun Jl hJl => by
      c0fg; refine hJl (6#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, ?_, [], rfl⟩
      rw [show (6#64).toNat = 6 from rfl]; exact hbpWs6)
    (fun Jl (posBv, iBv, ()) ml ⟨hml, hiLe, hposLe, accPairs, haccP⟩ ihL => ?_)
  subst ml; c0_hstraight; refine wp_jnz_split' (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : iBv.toNat < nlhsBv.toNat + nrhsBv.toNat := by
      have h : iBv.ult (nlhsBv + nrhsBv) = true := by dsimp [Arg.val] at hiLtB; exact hiLtB
      rwa [BitVec.ult, decide_eq_true_eq, hlrSum] at h
    (try c0_hstraight)
    refine wp_bvp_call_poly_end hPE (hmBpArr hm) hpwE hbpWs30 hret0M _ fun p1Bv hp1Le poly1 hpoly1
      => ?_
    (try dsimp only); (try c0_hstraight)
    refine wp_bvp_call_poly_end hPE (hmBpArr hm) hpwE hbpWs30 hret0M _ fun p2Bv hp2Le poly2 hpoly2
      => ?_; c0fg
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 :=
      bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
    exact ihL (p2Bv, iBv + 1#64, ()) m (by dsimp only; rw [hi1]; omega)
      ⟨rfl, by rw [hi1]; omega, hp2Le, accPairs ++ [(poly1, poly2)], by
        rw [hi1]; exact bvp_parsePairsAt_snoc haccP hpoly1 hpoly2⟩
  · have hiEq : iBv.toNat = nlhsBv.toNat + nrhsBv.toNat := by
      have h : iBv.ult (nlhsBv + nrhsBv) = false := by dsimp [Arg.val] at hiGeB; exact hiGeB
      rw [BitVec.ult, decide_eq_false_iff_not, hlrSum] at h; omega
    rw [hiEq] at haccP; obtain ⟨pos1Nat, lhsProds, rhsProds, hlhsP, hrhsP, _⟩ :=
      bvp_parsePairsAt_split nlhsBv.toNat nrhsBv.toNat 6 haccP
    let hypsStartBv := posBv; c0_hstraight; refine wp_loop_inv (ts := [i64, i64]) (fun (pos2Bv,
        i2Bv, ()) ml => ml = m ∧ i2Bv.toNat ≤ nhypsBv.toNat ∧ pos2Bv.toNat ≤ bpWs.length ∧ ∃ hyps,
        parsePolysAt bpWs i2Bv.toNat hypsStartBv.toNat = some (hyps, pos2Bv.toNat))
      (fun (_, i2Bv, ()) _ => nhypsBv.toNat - i2Bv.toNat) (fun Jh hJh => by
        c0fg; exact hJh (hypsStartBv, 0#64, ()) m ⟨rfl, Nat.zero_le _, hposLe, [], rfl⟩)
      (fun Jh (pos2Bv, i2Bv, ()) ml ⟨hml2, hi2Le, hpos2Le, accHyps, haccH⟩ ihH => ?_)
    subst ml; c0_hstraight; refine wp_jnz_split' (fun hi2LtB => ?_) (fun hi2GeB => ?_)
    · have hi2Lt : i2Bv.toNat < nhypsBv.toNat :=
        by dsimp [Arg.val] at hi2LtB; simpa [BitVec.ult, nhypsBv] using hi2LtB
      (try c0_hstraight)
      refine wp_bvp_call_poly_end hPE (hmBpArr hm) hpwE hbpWs30 hret0M _ fun pNBv hpNLe polyH hpolyH
        => ?_; c0fg
      have hi2_1 : (i2Bv + 1#64).toNat = i2Bv.toNat + 1 :=
        bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)
      exact ihH (pNBv, i2Bv + 1#64, ()) m (by dsimp only; rw [hi2_1]; omega)
        ⟨rfl, by rw [hi2_1]; omega, hpNLe, accHyps ++ [polyH], by
          rw [hi2_1]; exact bvp_parsePolysAt_snoc haccH hpolyH⟩
    · have hi2Eq : i2Bv.toNat = nhypsBv.toNat := by
        have h : ¬ i2Bv.toNat < nhypsBv.toNat :=
          by dsimp [Arg.val] at hi2GeB; simpa [BitVec.ult, nhypsBv] using hi2GeB
        omega
      rw [hi2Eq] at haccH; c0_hstraight; jzr hret0M, hposEndB
      have hpos2End : pos2Bv.toNat = bpWs.length := by
        have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hposEndB; exact hposEndB); rw [h]
        exact hpwE
      rw [hpos2End] at haccH; let bp : BvPolyProb := ⟨wBv.toNat, modeBv.toNat, lhsProds, rhsProds,
        accHyps⟩
      have hparseBp : parseProbWords bpWs = some bp := bvp_parseProbWords_of_parts (by omega) hmagWs
        rfl hwValid rfl hmodeLe hmode1 hlhsP hrhsP haccH
      c0_hstraight; refine wp_join_state (fun e : BitVec 64 => (e, ())) (fun _ m' => m' = m)
        (fun _ endAbBv m' hm' => ?_) (fun Je hJe => wp_jnz_split'
          (fun _ => by c0fg; exact hJe _ m rfl) (fun _ => by c0fg; exact hJe _ m rfl))
      subst m'; (try dsimp only [Blocks.get]); c0_hstraight; jzr hret0M, hvoLeB
      c0_hstraight; jzr hret0M, h4LeB
      let vmapOffBv := (endAbBv + (7 : Val i64)) &&& (18446744073709551608 : Val i64)
      obtain ⟨hvoLe, hvo4Bnd⟩ := bv_sub_bvp_vmap_hdr_bounds hauxEndBnd (by cmpVal hvoLeB)
        (by cmpVal h4LeB)
      let vmapPtr := certPtr + BitVec.ofNat 64 auxOff + vmapOffBv; let vmapOffC := auxOff +
        vmapOffBv.toNat
      have hvmapPtr : vmapPtr = certPtr + BitVec.ofNat 64 vmapOffC := by
        dsimp only [vmapPtr, vmapOffC]
        have hvEqB : vmapOffBv = BitVec.ofNat 64 vmapOffBv.toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        (conv => lhs; rhs; rw [hvEqB]); exact ptr_add_ofNat_assoc certPtr auxOff vmapOffBv.toNat
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
      refine ⟨certPtr, cert, vmapOffC, _, hvmapPtr, hcertFit, hvo4Bnd, hmCert hm, ?_⟩; dsimp only
      c0_hstraight; jzr hret0M, hnv16B; c0_hstraight; jzr hret0M, hvmRemB
      let nVarsBv := auxRd32 cert (vmapOffC + (0 : Val i64).toNat)
      obtain ⟨hnv16, hvmRem⟩ := bv_sub_bvp_vmap_rem_bounds (auxOff := auxOff)
        (vmapOffBv := vmapOffBv) (nVarsBv := nVarsBv) hauxEndBnd hvoLe (by cmpVal hnv16B)
        (by cmpVal hvmRemB)
      change vmapOffC + 4 * (1 + nVarsBv.toNat) ≤ cert.length at hvmRem
      c0_hstraight; refine wp_loop_inv (ts := [i64]) (fun (vBv, ()) ml => ml = m ∧ vBv.toNat ≤
          nVarsBv.toNat ∧ ∀ k < vBv.toNat, let vt := (auxRd32 (cert.drop vmapOffC) (4 * (1 +
          k))).toNat; vt < d.nNodes ∧ d.nodeSortExt vt = .bv wBv.toNat)
        (fun (vBv, ()) _ => nVarsBv.toNat - vBv.toNat) (fun Jv hJv => by
          c0fg; exact hJv (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero
            _)⟩) (fun Jv (vBv, ()) ml ⟨hmlV, hvLe, hvOk⟩ ihV => ?_)
      subst ml; c0_hstraight; refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
      · have hvLt : vBv.toNat < nVarsBv.toNat :=
          by dsimp [Arg.val] at hvLtB; simpa [BitVec.ult, nVarsBv] using hvLtB
        have hvo := bvp_vm_off4 (vC := vBv) (by omega)
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
        refine ⟨certPtr, cert, vmapOffC, _, hvmapPtr, hcertFit, by rw [hvo]; omega, hmCert hm, ?_⟩
        dsimp only; (try c0_hstraight); refine wp_load_state_u32 108 (hmSt hm) (congrArg (_ + ·)
          rfl) (by decide) ws.state.slice_total_nodes ?_; rw [hstTotN]; c0_hstraight
        jzr hret0M, hvtLtB
        let vtid :=
          auxRd32 cert (vmapOffC + (((1 : Val i64) + vBv) <<< (OfNat.ofNat 2 : Nat)).toNat)
        have hvtLt : vtid.toNat < d.nNodes := bv_sub_bvp_vtid_lt htotND32
          (by dsimp [Arg.val] at hvtLtB; exact hvtLtB)
        have hvtSw : (BitVec.setWidth 32 vtid).toNat = vtid.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
        refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq, hvtSw]; exact hvtLt,
          by rw [hvtSw]; exact (hnodePack vtid.toNat (by rw [haNodesSz]; exact hvtLt)).1,
          hmBufs hm, ?_⟩; dsimp only; c0_hstraight; jzr hret0M, hspB
        have hvtSort := bv_sub_bvp_spack_sort hwValid hvtSw
          (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspB; exact hspB))
          (hnodePack vtid.toNat (by rw [haNodesSz]; exact hvtLt)).2.2.2.2.2.1
        c0fg; have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := bv64_add_toNat
          (by rw [show (1#64).toNat = 1 from rfl]; omega)
        exact ihV (vBv + 1#64, ()) m (by dsimp only; rw [hv1]; omega) ⟨rfl, by rw [hv1]; omega,
          bv_sub_bvp_vmap_step hvLt (by dsimp only [vtid]; rw [hvo]) hvtLt hvtSort hvOk⟩
      · have hvEq : vBv.toNat = nVarsBv.toNat := by
          have h : ¬ vBv.toNat < nVarsBv.toNat := by
            dsimp [Arg.val] at hvGeB; simpa [BitVec.ult, nVarsBv] using hvGeB
          omega
        have hvmapOk := bv_sub_bvp_vmap_ok hnv16 hvmRem (fun k hk => hvOk k (by omega))
        have hpk8 := bvp_pack8_nv_w (lo := nVarsBv) (hi := wBv) (by omega)
          (by have := validWidth_le64 hwValid; omega)
        let nvAndW := nVarsBv ||| (wBv <<< (OfNat.ofNat 8 : Nat)); c0_hstraight
        exact wp_bvp_loop4_mode0_final hPE hCB hJH hJG hstepPtr hact' hcertFit hauxEndBnd hbpLenLe
          hbcLenLe hdisjAb hsubArgs hbpPtr hbcPtr (bv32_setWidth64_toNat _)
          (bv32_setWidth64_toNat _) hbpWs30 hpwE hbpBnd hbpBo hbpBo' hcertArr hparseBp haccH
          hpk8.2.symm rfl hmodeLe (by rw [hpk8.2]; exact hwValid) hvmapPtr
          (by rw [hpk8.1, hpk8.2]; exact hvmapOk) hm hQ
#assert_std3 cpc_bv_lit_matches_hyp_wp
#assert_std3 cpc_bv_justify_hyp_wp
#assert_std3 cpc_bv_match_goal_lit_wp
#assert_std3 cpc_bv_justify_goal_wp
#assert_std3 cpc_check_sub_bvp_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
