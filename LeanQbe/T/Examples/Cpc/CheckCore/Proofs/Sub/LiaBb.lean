/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofs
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
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# LIA Branch-and-Bound (`subLia`, `flags = 0`) WP Proofs (`Cpc.CheckCore.Proofs.Sub.LiaBb`)

FrameCalc WP proofs (`<= std3`, `set_option framecalc.check true`) for `cpc_match_bb_path_bound`,
`cpc_check_bb_leaf`, and `cpc_check_sub_lia_bb`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
/-! ## 1. `CPC_MAX_SUB_COUNT`-Aligned Helper Contracts (`0x04000000`) -/
/-- `cpcMatchBbPathBoundSpec` with `nVars.toNat ≤ 0x04000000` (`CPC_MAX_SUB_COUNT`). -/
@[expose] public def cpcMatchBbPathBoundCapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pathPtr, depth, vmapPtr, nVars, hypPtr, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (vmapOff hypOff : Nat)
      (hypBs : List UInt8) (h : Linarith.LinHyp)
      (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool)) (F : Mem 64 → Prop),
      certPtr.toNat + cert.length < 2 ^ 64 ∧ pathPtr.toNat + 8 * pathWs.length < 2 ^ 64 ∧
      depth.toNat ≤ 32 ∧ 3 * depth.toNat ≤ pathWs.length ∧
      0 < nVars.toNat ∧ nVars.toNat ≤ 67108864 ∧ vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧ hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      hypOff + hypBs.length ≤ cert.length ∧ hypBs = (cert.drop hypOff).take hypBs.length ∧
      decodeOneLfkHyp? hypBs = some h ∧ path = ((List.range depth.toNat).map fun i =>
        ((pathWs.getD (3 * i) 0#64).toNat,
         (pathWs.getD (3 * i + 1) 0#64).toInt,
         (pathWs.getD (3 * i + 2) 0#64) != 0#64)) ∧
      (∀ d < depth.toNat,
        pathWs.getD (3 * d + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * d + 2) 0#64 = 1#64) ∧
      (bytes certPtr cert ⋆ array (t := i64) pathPtr pathWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 (nVars.toNat - 1)
          bbPathBoundMatchesHyp vmapTids path h) →
        Q (r, ()) m

/-- `cpcValidateVmapSpec` with `nVars.toNat ≤ 67108865` (`CPC_MAX_SUB_COUNT + 1`). -/
@[expose] public def cpcValidateVmapCapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, vmapPtr, nVars, startIdx, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState) (vmapOff : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      startIdx.toNat ≤ nVars.toNat ∧ nVars.toNat ≤ 67108865 ∧ arithSort.toNat ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) startIdx.toNat
              (nVars.toNat - startIdx.toNat),
            vt.toNat < d.nNodes ∧
            (if arithSort = 0#64 then d.nodeSortExt vt.toNat = .int
             else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real)) →
        Q (r, ()) m

/-- `cpcJustifyLfkHypSpec` with `nVars ≤ 67108865` (`CPC_MAX_SUB_COUNT + 1`). -/
@[expose] public def cpcJustifyLfkHypCapSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (scrLen : Nat) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat; let arithSort := (nvAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 67108865 ∧ arithSort ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧ decodeOneLfkHyp? hypBs = some h ∧
      8 * nVars + 64 ≤ scrLen ∧ scratchPtr.toNat ≥ workPtr.toNat + wl.scratchOff ∧
      scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧ hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        R_hyp ⋆ region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagLinHypJustified d premTerms s.header.concl arithSort vmapTids h) →
        Q (r, ()) m'

/-! ## 2. Shared Arithmetic, Bit-Packing & C0 Stepper Helpers -/

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := bne_eq_false_iff_eq.mp h
private theorem lt_of_bv_ult_true {n : Nat} {a b : BitVec n} (h : a.ult b = true) :
    a.toNat < b.toNat := by simpa [BitVec.ult] using h
private theorem le_of_bv_ult_false {n : Nat} {a b : BitVec n} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
private theorem le_of_bv_ule_true {n : Nat} {a b : BitVec n} (h : a.ule b = true) :
    a.toNat ≤ b.toNat := by simpa [BitVec.ule] using h
private theorem gen_bv64_of_ult_false {x c : BitVec 64} (h : c.ult x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat ≤ c.toNat := ⟨x, rfl, le_of_bv_ult_false h⟩
private theorem lt_of_bv_ule_false {n : Nat} {a b : BitVec n} (h : b.ule a = false) :
    a.toNat < b.toNat := by
  simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at h; exact h
private theorem gen_bv64_of_ule_false {x c : BitVec 64} (h : c.ule x = false) :
    ∃ y : BitVec 64, x = y ∧ y.toNat < c.toNat := ⟨x, rfl, lt_of_bv_ule_false h⟩
private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
private theorem bv64_sub_le_of_ult_false {a b c : BitVec 64}
    (hcb : c.toNat ≤ b.toNat) (h : (b - c).ult a = false) : a.toNat ≤ b.toNat - c.toNat := by
  have h1 := le_of_bv_ult_false h; rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcb)] at h1
private theorem wp_call_aux_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd32 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hAux
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]
private theorem wp_call_aux_rd64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseByte offN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 baseByte) (hoff : a1.val.toNat = offN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : baseByte + offN + 8 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (auxRd64 bs (baseByte + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hAux
  refine ⟨base, bs, baseByte, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]
private theorem wp_call_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {baseWord wN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 (4 * baseWord)) (hoff : a1.val.toNat = wN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : 4 * (baseWord + wN) + 4 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs (baseWord + wN)), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd
  refine ⟨base, bs, baseWord, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]
private theorem wp_call_rd_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {byteOff qN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 byteOff) (hoff : a1.val.toNat = qN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : byteOff + 8 * qN + 8 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (u64AtByteOff bs byteOff qN, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_rd_u64" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd
  refine ⟨base, bs, byteOff, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]
local macro "guard_ret0" herr:ident h:ident : tactic =>
  `(tactic|
    first
    | c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_)
    | refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr) (fun $h => ?_))
local macro "srefine " e:term : tactic => `(tactic| ((try c0_hstraight); refine $e))
local macro "sapply " e:term : tactic => `(tactic| ((try c0_hstraight); apply $e))
local macro "step_st_bb" hm:term : tactic =>
  `(tactic| first
    | refine wp_load_state_0 $hm rfl ?_
    | refine wp_load_state_u64 16 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_cert_ptr _) ?_
    | refine wp_load_state_u64 40 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_work_len _) ?_
    | refine wp_load_state_u64 72 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_scratch_off _) ?_
    | refine wp_load_state_u32 108 $hm (congrArg (_ + ·) rfl) (by decide)
        (CpcState.slice_total_nodes _) ?_)
local macro "step_ch_bb" ch:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_sorts_x $ch) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_syms_x $ch) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_nodes_x $ch) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_pool_x $ch) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_n_lit_x $ch) ?_
    | refine wp_load_hdr64_u32 44 $hm (congrArg (_ + ·) rfl)
        (CpcCertHdr.toBytes_length $ch) (by decide) (CpcCertHdr.slice_aux_bytes $ch) ?_)
local macro "step_ph_bb" ph:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_sorts $ph) ?_
    | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_syms $ph) ?_
    | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_nodes $ph) ?_
    | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_pool $ph) ?_
    | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl)
        (CpcProbHdr.toBytes_length $ph) (by decide) (CpcProbHdr.slice_n_lit $ph) ?_)
local macro "step_sh_bb" sh:ident hm:term : tactic =>
  `(tactic| first
    | refine wp_load_bytes_zero rfl (by decide) $hm rfl
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_opc_flags $sh) ?_
    | refine wp_load_bytes_off 4 rfl (by decide) $hm (congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_concl $sh) ?_
    | refine wp_load_bytes_off 8 rfl (by decide) $hm (congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_n_prem $sh) ?_
    | refine wp_load_bytes_off 12 rfl (by decide) $hm (congrArg (_ + ·) rfl)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (by rw [CpcStepHdr.toBytes_length $sh]; decide)
        (CpcStepHdr.slice_n_arg $sh) ?_)

/-! ## 3. `cpc_match_bb_path_bound_wp` (`11`) -/

private theorem bv64_toInt_gt_neg53 {x : BitVec 64}
    (h : BitVec.sle x (-9007199254740992#64) = false) : -0x20000000000000 < x.toInt := by
  have hlt := BitVec.sle_iff_toInt_le (x := x) (y := -9007199254740992#64)
  rw [show (-9007199254740992#64).toInt = -9007199254740992 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)
private theorem bv64_toInt_lt_pos53 {x : BitVec 64}
    (h : BitVec.sle 9007199254740992#64 x = false) : x.toInt < 0x20000000000000 := by
  have hlt := BitVec.sle_iff_toInt_le (x := 9007199254740992#64) (y := x)
  rw [show (9007199254740992#64).toInt = 9007199254740992 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)
private theorem bv64_neg_toInt_of_small {x : BitVec 64}
    (hlo : -0x20000000000000 < x.toInt) (hhi : x.toInt < 0x20000000000000) :
    (-x).toInt = -(x.toInt) := by
  rw [BitVec.toInt_neg]; exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
private theorem decodeOneLfkHyp_ge8 {hypBs : List UInt8} {h : Linarith.LinHyp}
    (hdec : decodeOneLfkHyp? hypBs = some h) : 8 ≤ hypBs.length := by
  unfold decodeOneLfkHyp? at hdec; by_cases hlt : hypBs.length < 8
  · simp [hlt] at hdec
  · omega
private theorem decodeOneLfkHyp_le2 {cert hypBs : List UInt8} {hypOff : Nat}
    {h : Linarith.LinHyp}
    (hslice : hypBs = (cert.drop hypOff).take hypBs.length)
    (hdec : decodeOneLfkHyp? hypBs = some h) (hkind : (auxRd64 cert hypOff).toNat % 256 = 0)
    (hnt : (auxRd64 cert hypOff).toNat / 256 = 2) :
    40 ≤ hypBs.length ∧ h = ⟨.le,
      [⟨(auxRd64 cert (hypOff + 8)).toNat, (auxRd64 cert (hypOff + 16)).toInt⟩,
       ⟨(auxRd64 cert (hypOff + 24)).toNat, (auxRd64 cert (hypOff + 32)).toInt⟩]⟩ := by
  have h8 : 8 ≤ hypBs.length := decodeOneLfkHyp_ge8 hdec
  have hrd : ∀ off, off + 8 ≤ hypBs.length → auxRd64 hypBs off = auxRd64 cert (hypOff + off) := by
    intro off hoff
    conv => lhs; rw [hslice]
    rw [auxRd64_take hoff, auxRd64_drop]
  have hrd0 : auxRd64 hypBs 0 = auxRd64 cert hypOff := by
    simpa only [Nat.add_zero] using hrd 0 (by omega)
  unfold decodeOneLfkHyp? at hdec; have hnot8 : ¬ hypBs.length < 8 := by omega
  simp only [hnot8, ↓reduceIte, hrd0, hkind, Linarith.decodeKind, hnt] at hdec
  by_cases h40 : 8 * (1 + 2 * 2) ≤ hypBs.length
  · simp only [h40, ↓reduceIte, Option.some.injEq] at hdec
    refine ⟨by omega, ?_⟩; rw [← hdec]
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons,
      List.nil_append]
    rw [hrd (8 * (1 + 2 * 0)) (by omega), hrd (8 * (2 + 2 * 0)) (by omega),
      hrd (8 * (1 + 2 * 1)) (by omega), hrd (8 * (2 + 2 * 1)) (by omega)]
    rfl
  · simp [h40] at hdec
private theorem auxVmapTids_getD_toNat (cert : List UInt8) (vmapOff nVars vIdx : Nat)
    (hv1 : 1 ≤ vIdx) (hvLt : vIdx < nVars) :
    ((auxVmapTids (cert.drop vmapOff) 1 (nVars - 1)).getD (vIdx - 1) 0).toNat =
      (auxRd32 cert (vmapOff + 4 * (1 + vIdx))).toNat := by
  have hk : vIdx - 1 < nVars - 1 := by omega
  unfold auxVmapTids
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, auxRd32_drop, show 1 + 1 + (vIdx - 1) = 1 + vIdx by omega]
  change (auxRd32 cert (vmapOff + 4 * (1 + vIdx))).toNat % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (auxRd32_lt _ _)
private theorem auxVmapTids_length (bs : List UInt8) (startIdx count : Nat) :
    (auxVmapTids bs startIdx count).length = count := by
  simp [auxVmapTids]
private theorem pathWs_getElem_eq_getD {ws : List (BitVec 64)} {i j : Nat}
    (hi : i < ws.length) (hij : i = j) : ws[i] = ws.getD j 0#64 := by
  subst hij; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
private theorem bb_path_match_close {cert : List UInt8} {pathWs : List (BitVec 64)}
    {path : List (Nat × Int × Bool)} {vmapOff nVars depth d : Nat}
    {varIdx varC cstC : BitVec 64} {h : Linarith.LinHyp}
    (hv1 : 1 ≤ varIdx.toNat) (hvLt : varIdx.toNat < nVars) (hdLt : d < depth)
    (hpath : path = ((List.range depth).map fun i =>
      ((pathWs.getD (3 * i) 0#64).toNat,
       (pathWs.getD (3 * i + 1) 0#64).toInt,
       (pathWs.getD (3 * i + 2) 0#64) != 0#64)))
    (hh : h = ⟨.le, [⟨varIdx.toNat, varC.toInt⟩, ⟨0, cstC.toInt⟩]⟩ ∨
      h = ⟨.le, [⟨0, cstC.toInt⟩, ⟨varIdx.toNat, varC.toInt⟩]⟩)
    (hpv : (pathWs.getD (3 * d) 0#64).toNat =
      (auxRd32 cert (vmapOff + 4 * (1 + varIdx.toNat))).toNat)
    (hpkLo : -0x20000000000000 < (pathWs.getD (3 * d + 1) 0#64).toInt)
    (hpkHi : (pathWs.getD (3 * d + 1) 0#64).toInt < 0x20000000000000)
    (hdir :
      (pathWs.getD (3 * d + 2) 0#64 = 0#64 ∧ varC = 1#64 ∧
        cstC = -(pathWs.getD (3 * d + 1) 0#64)) ∨
      (pathWs.getD (3 * d + 2) 0#64 = 1#64 ∧ varC = -1#64 ∧
        cstC = pathWs.getD (3 * d + 1) 0#64)) :
    bbPathBoundMatchesHyp (auxVmapTids (cert.drop vmapOff) 1 (nVars - 1)) path h := by
  refine ⟨varIdx.toNat, varC.toInt, cstC.toInt, hv1,
    by rw [auxVmapTids_length]; omega, hh, ?_⟩
  dsimp only; rw [auxVmapTids_getD_toNat cert vmapOff nVars varIdx.toNat hv1 hvLt]
  rcases hdir with ⟨hd0, hvc, hcc⟩ | ⟨hd1, hvc, hcc⟩
  · left
    refine ⟨by rw [hvc]; rfl, ?_⟩
    rw [hpath]; apply List.mem_map.mpr; refine ⟨d, List.mem_range.mpr hdLt, ?_⟩
    have hneg : -(cstC.toInt) = (pathWs.getD (3 * d + 1) 0#64).toInt := by
      rw [hcc, bv64_neg_toInt_of_small hpkLo hpkHi]; omega
    rw [hpv, hd0, ← hneg]; rfl
  · right
    refine ⟨by rw [hvc]; rfl, ?_⟩
    rw [hpath]; apply List.mem_map.mpr
    refine ⟨d, List.mem_range.mpr hdLt, ?_⟩; rw [hpv, hd1, ← hcc]; rfl
public theorem cpc_match_bb_path_bound_cap_wp (Γ : Env)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAuxRd64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) :
    ∀ xs m Q X, cpcMatchBbPathBoundCapSpec xs m Q X →
      Func.wp Γ cpc_match_bb_path_bound_body xs m Q X := by
  rintro ⟨pathPtr, depthBv, vmapPtr, nVarsBv, hypPtr, ⟨⟩⟩ m Q X
    ⟨certPtr, cert, vmapOff, hypOff, hypBs, h, pathWs, path, F,
     hcertFit, hpathFit, hdepLe, h3dLe, hnvPos, hnvLe, hvmapPtr, hvmapEnd,
     hhypPtr, hhypEnd, hhypSlice, hdec, hpathEq, _hdir01, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun hc => absurd hc (by decide))
  obtain ⟨Rcert, hmCert⟩ : ∃ Rcert, (bytes certPtr cert ⋆ Rcert) m := ⟨_, by framecalc using hm⟩
  have h8 : 8 ≤ hypBs.length := decodeOneLfkHyp_ge8 hdec
  unfold Func.wp cpc_match_bb_path_bound_body
  srefine wp_call_aux_rd64 hAuxRd64 hhypPtr (offN := 0) rfl hcertFit (by omega) hmCert ?_
  rw [Nat.add_zero]; generalize hhhDef : auxRd64 cert hypOff = hhdrBv
  guard_ret0 herr0 hkindB; guard_ret0 herr0 hntB
  have hkind0 : (auxRd64 cert hypOff).toNat % 256 = 0 := by
    have h1 := congrArg BitVec.toNat (eq_of_bne_false hkindB)
    rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, ← hhhDef] at h1; exact h1
  have hnt2 : (auxRd64 cert hypOff).toNat / 256 = 2 := by
    have h1 := congrArg BitVec.toNat (eq_of_bne_false hntB)
    change (hhdrBv >>> (8 : Nat)).toNat = 2 at h1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hhhDef] at h1; exact h1
  rcases decodeOneLfkHyp_le2 hhypSlice hdec hkind0 hnt2 with ⟨h40, hhEq⟩
  srefine wp_call_aux_rd64 hAuxRd64 hhypPtr (offN := 8) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd64 hAuxRd64 hhypPtr (offN := 16) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd64 hAuxRd64 hhypPtr (offN := 24) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd64 hAuxRd64 hhypPtr (offN := 32) rfl hcertFit (by omega) hmCert ?_
  generalize hv0Def : auxRd64 cert (hypOff + 8) = v0Bv at hhEq ⊢
  generalize hc0Def : auxRd64 cert (hypOff + 16) = c0Bv at hhEq ⊢
  generalize hv1Def : auxRd64 cert (hypOff + 24) = v1Bv at hhEq ⊢
  generalize hc1Def : auxRd64 cert (hypOff + 32) = c1Bv at hhEq ⊢
  c0_hstraight; refine wp_join_same (ts := [i64, i64, i64])
    (fun (varIdx, varC, cstC, ()) =>
      1 ≤ varIdx.toNat ∧ varIdx.toNat < nVarsBv.toNat ∧
      (h = ⟨.le, [⟨varIdx.toNat, varC.toInt⟩, ⟨0, cstC.toInt⟩]⟩ ∨
       h = ⟨.le, [⟨0, cstC.toInt⟩, ⟨varIdx.toNat, varC.toInt⟩]⟩))
    (fun _ (varIdx, varC, cstC, ()) ⟨hvi1, hviLt, hhCase⟩ => ?_) (fun _ hJv => ?_)
  · (try dsimp only [Blocks.get])
    have hvo : (((1 : Val i64) + varIdx) <<< (2 : Val i64)).toNat = 4 * (1 + varIdx.toNat) := by
      change ((1#64 + varIdx) <<< (2 : Nat)).toNat = _
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    srefine wp_call_aux_rd32 hAuxRd32 hvmapPtr hvo hcertFit (by omega) hmCert ?_
    generalize hvtDef : auxRd32 cert (vmapOff + 4 * (1 + varIdx.toNat)) = varTidBv
    c0_hstraight; refine wp_loop_inv_same (ts := [i64])
      (fun (dBv, ()) => dBv.toNat ≤ depthBv.toNat) (fun (dBv, ()) => depthBv.toNat - dBv.toNat)
      (fun _ hJl => by c0_hfast_nogrp_nobound; exact hJl (0#64, ()) (Nat.zero_le _))
      (fun _ (dBv, ()) hdLe ihL => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun hdLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hdLt : dBv.toNat < depthBv.toNat := lt_of_bv_ult_true hdLtB
    have hd30 : (dBv * (3 : BitVec 64) * 8#64).toNat / 8 = 3 * dBv.toNat := by
      simp only [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
        show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
    have hd31 : ((dBv * (3 : BitVec 64) + (1 : BitVec 64)) * 8#64).toNat / 8 =
        3 * dBv.toNat + 1 := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, show (3 : BitVec 64).toNat = 3 from rfl,
        show (1 : BitVec 64).toNat = 1 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
    have hd32 : ((dBv * (3 : BitVec 64) + (2 : BitVec 64)) * 8#64).toNat / 8 =
        3 * dBv.toNat + 2 := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, show (3 : BitVec 64).toNat = 3 from rfl,
        show (2 : BitVec 64).toNat = 2 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
    have hd31' : (dBv.toNat * (3 % 2 ^ 64) + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
        3 * dBv.toNat + 1 := by omega
    sym =>
      fsteps_nogrp
      all_goals ftactic => try exact herr0
      ftactic =>
        have hpkLo := bv64_toInt_gt_neg53 (by assumption)
        have hpkHi := bv64_toInt_lt_pos53 (by assumption)
        rw [pathWs_getElem_eq_getD (by omega) hd31'] at hpkLo hpkHi
        refine wp_join0_same True (fun _ _ => ?_) (fun _ hJnext => ?_)
      · ftactic =>
          (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
          have hdn : (dBv + 1#64).toNat = dBv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact ihL (dBv + 1#64, ()) (by dsimp only; rw [hdn]; omega)
            (by dsimp only; rw [hdn]; omega)
      · ftactic =>
          c0_hstraight; refine wp_jnz_split' (fun hpvEqB => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJnext trivial)
          have hpvEq : pathWs.getD (3 * dBv.toNat) 0#64 = varTidBv := by
            rw [← pathWs_getElem_eq_getD (by omega) hd30]; exact of_decide_eq_true hpvEqB
          refine wp_join0_same True (fun _ _ => ?_) (fun _ hJp1 => ?_)
        · ftactic =>
            (try dsimp only [Blocks.get]); c0_hstraight; refine wp_jnz_split' (fun hd1B => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJnext trivial)
            c0_hstraight; refine wp_jnz_split' (fun hvcB => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJnext trivial)
            c0_hstraight; refine wp_jnz_split' (fun hccB => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJnext trivial)
            c0_hfast_nogrp_nobound
            have hd1 : pathWs.getD (3 * dBv.toNat + 2) 0#64 = 1#64 := by
              rw [← pathWs_getElem_eq_getD (by omega) hd32]; exact of_decide_eq_true hd1B
            have hcc : cstC = pathWs.getD (3 * dBv.toNat + 1) 0#64 := by
              rw [← pathWs_getElem_eq_getD (by omega) hd31]; exact of_decide_eq_true hccB
            exact hQ 1#64 (Or.inr rfl) fun _ =>
              bb_path_match_close hvi1 hviLt hdLt hpathEq hhCase
                (by rw [hpvEq, ← hvtDef]) hpkLo hpkHi
                (Or.inr ⟨hd1, of_decide_eq_true hvcB, hcc⟩)
        · ftactic =>
            c0_hstraight; refine wp_jnz_split' (fun hd0B => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJp1 trivial)
            c0_hstraight; refine wp_jnz_split' (fun hvcB => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJp1 trivial)
            c0_hstraight; refine wp_jnz_split' (fun hccB => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJp1 trivial)
            c0_hfast_nogrp_nobound
            have hd0 : pathWs.getD (3 * dBv.toNat + 2) 0#64 = 0#64 := by
              rw [← pathWs_getElem_eq_getD (by omega) hd32]; exact of_decide_eq_true hd0B
            have hcc : cstC = -(pathWs.getD (3 * dBv.toNat + 1) 0#64) := by
              rw [← pathWs_getElem_eq_getD (by omega) hd31]; exact of_decide_eq_true hccB
            exact hQ 1#64 (Or.inr rfl) fun _ =>
              bb_path_match_close hvi1 hviLt hdLt hpathEq hhCase
                (by rw [hpvEq, ← hvtDef]) hpkLo hpkHi
                (Or.inl ⟨hd0, of_decide_eq_true hvcB, hcc⟩)
  · refine wp_join0_same True (fun _ _ => ?_) (fun _ hJe => ?_)
    · (try dsimp only [Blocks.get]); c0_hstraight
      refine wp_jnz_split' (fun hv1GeB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
      c0_hstraight
      refine wp_jnz_split' (fun hv1LtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
      c0_hstraight
      refine wp_jnz_split' (fun hv0EqB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
      c0_hfast_nogrp_nobound; apply hJv
      exact ⟨le_of_bv_ule_true hv1GeB,
        lt_of_bv_ult_true hv1LtB, Or.inr (by rw [hhEq, of_decide_eq_true hv0EqB]; rfl)⟩
    · c0_hstraight
      refine wp_jnz_split' (fun hv0GeB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJe trivial)
      c0_hstraight; refine wp_jnz_split' (fun hv0LtB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJe trivial)
      c0_hstraight; refine wp_jnz_split' (fun hv1EqB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJe trivial)
      c0_hfast_nogrp_nobound; apply hJv
      exact ⟨le_of_bv_ule_true hv0GeB,
        lt_of_bv_ult_true hv0LtB, Or.inl (by rw [hhEq, of_decide_eq_true hv1EqB]; rfl)⟩
public theorem cpc_match_bb_path_bound_wp (Γ : Env)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAuxRd64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) :
    ∀ xs m Q X, cpcMatchBbPathBoundSpec xs m Q X →
      Func.wp Γ cpc_match_bb_path_bound_body xs m Q X := by
  rintro xs m Q X ⟨certPtr, cert, vmapOff, hypOff, hypBs, h, pathWs, path, F,
    hc, hp, hd, h3, h0, hle, hvp, hve, hhp, hhe, hhs, hdec, hpe, hdir, hm, hQ⟩
  exact cpc_match_bb_path_bound_cap_wp Γ hAuxRd32 hAuxRd64 xs m Q X
    ⟨certPtr, cert, vmapOff, hypOff, hypBs, h, pathWs, path, F,
     hc, hp, hd, h3, h0, Nat.le_trans hle (by decide), hvp, hve, hhp, hhe, hhs, hdec,
     hpe, hdir, hm, hQ⟩

/-! ## 4. `cpc_check_bb_leaf_wp` (`12`) -/

private theorem bv64_or_shl32_toNat {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have hand : (a &&& (b <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; by_cases h32 : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [h32]
    · have hb0 : a.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h32)))
      rw [hb0, Bool.false_and]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
private theorem auxRd64_len8_eq_littleEndian (bs : List UInt8) (h8 : bs.length = 8) :
    (auxRd64 bs 0).toNat = littleEndian bs := by
  rcases bs with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h8
  unfold auxRd64 auxRd32
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  simp only [littleEndian, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  rw [bv64_or_shl32_toNat
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega
private theorem bytes64_getD_auxRd64 :
    ∀ (ws : List (BitVec 64)) (k : Nat), k < ws.length →
      auxRd64 (bytes64 ws) (8 * k) = ws.getD k 0#64
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    have hwLen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytes64 rest) 0 = w
    rw [← auxRd64_take (n := 8) (by decide), List.take_left' hwLen]; apply BitVec.eq_of_toNat_eq
    rw [auxRd64_len8_eq_littleEndian _ hwLen]; have hle := Common.littleEndian_bytes64_eq [w]
    have hb1 : bytes64 [w] = Int.toBytes 8 w.toInt := List.append_nil _
    rw [hb1] at hle; simpa [Common.streamOf] using hle
  | w :: rest, k + 1, hk => by
    have hwLen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytes64 rest) (8 * (k + 1)) = rest.getD k 0#64
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← auxRd64_drop, List.drop_left' hwLen]
    exact bytes64_getD_auxRd64 rest k (Nat.lt_of_succ_lt_succ hk)
private theorem bytes_split_two_ordered (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1))
    (o2 - (o1 + l1)) l2 (by simp only [List.length_drop]; omega)
    (by simp only [List.length_drop]; omega)
  have hp2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      a + BitVec.ofNat 64 o2 := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hd2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = (bs.drop o2).take l2 := by
    rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hp2, hd2] at hs2; refine ⟨bytes a (bs.take o1) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ⋆
    bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2))
      ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
private theorem bytes_split_two_disjoint (a : BitVec 64) (bs : List UInt8)
    (o1 l1 o2 l2 : Nat) (he1 : o1 + l1 ≤ bs.length) (he2 : o2 + l2 ≤ bs.length)
    (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes a bs =
        (bytes (a + BitVec.ofNat 64 o1) ((bs.drop o1).take l1) ⋆
         bytes (a + BitVec.ofNat 64 o2) ((bs.drop o2).take l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact bytes_split_two_ordered a bs o1 l1 o2 l2 h12 he2 hfit
  · rcases bytes_split_two_ordered a bs o2 l2 o1 l1 h21 he1 hfit with ⟨F, hF⟩
    refine ⟨F, ?_⟩; rw [hF]; funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
private theorem bb_leaf_lfk_mem_pack {in0Ptr certPtr workPtr pathPtr leafWork : BitVec 64}
    {in0 cert : List UInt8} {stBs : List UInt8} {factWs : List (BitVec 32)}
    {pathWs : List (BitVec 64)} {factOff auxOff lpOff lpLen lcOff lcLen leafWlen leafRem : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hremFit : leafWork.toNat + leafRem < 2 ^ 64) (hwLe : leafWlen ≤ leafRem)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafRem ⋆ F) m) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let cb := (cert.drop (auxOff + lcOff)).take lcLen
    ∃ (wb : List UInt8) (Flfk : Mem 64 → Prop),
      pb.length = lpLen ∧ cb.length = lcLen ∧ wb.length = leafWlen ∧
      (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
        bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
        bytes leafWork wb ⋆ Flfk) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
          bytes leafWork wb' ⋆ Flfk) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
          array (t := i64) pathPtr pathWs ⋆ region leafWork leafRem ⋆ F) m' := by
  dsimp only
  rcases bytes_split_two_disjoint certPtr cert (auxOff + lpOff) lpLen (auxOff + lcOff) lcLen
    hlpEnd hlcEnd (by omega) (by omega) with ⟨Fc0, hcert2⟩
  have hregSp := region_split_eq (a := leafWork) (n1 := leafWlen) (n2 := leafRem - leafWlen)
    (n := leafRem) (by omega) (by omega)
  have hm1 : (region leafWork leafWlen ⋆
      (region (leafWork + BitVec.ofNat 64 leafWlen) (leafRem - leafWlen) ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
       array (t := i64) pathPtr pathWs ⋆ F)) m := by
    rw [hregSp] at hm; framecalc using hm
  obtain ⟨wb, hwbLen, hmWb⟩ := region_sep_elim hm1; change (bytes leafWork wb ⋆ _) m at hmWb
  have hpbL : ((cert.drop (auxOff + lpOff)).take lpLen).length = lpLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hcbL : ((cert.drop (auxOff + lcOff)).take lcLen).length = lcLen :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  let Flfk : Mem 64 → Prop :=
    Fc0 ⋆ region (leafWork + BitVec.ofNat 64 leafWlen) (leafRem - leafWlen) ⋆
    bytes in0Ptr in0 ⋆ bytes workPtr stBs ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
    array (t := i64) pathPtr pathWs ⋆ F
  refine ⟨wb, Flfk, hpbL, hcbL, hwbLen, ?_, fun wb' m' hwb'L hm' => ?_⟩
  · rw [hcert2] at hmWb; dsimp only [Flfk]; framecalc using hmWb
  · have hmWb' : (bytes leafWork wb' ⋆
        (region (leafWork + BitVec.ofNat 64 leafWlen) (leafRem - leafWlen) ⋆
         (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
            ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff))
            ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) ⋆
         bytes in0Ptr in0 ⋆ bytes workPtr stBs ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
         array (t := i64) pathPtr pathWs ⋆ F)) m' := by
      dsimp only [Flfk] at hm'; framecalc using hm'
    have hmReg' := sep_mono (P := bytes leafWork wb') (P' := region leafWork leafWlen)
      (fun _ hb => (hwb'L.trans hwbLen) ▸ bytes_to_region hb) hmWb'
    have hmM : ((region leafWork leafWlen ⋆
         region (leafWork + BitVec.ofNat 64 leafWlen) (leafRem - leafWlen)) ⋆
        ((bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
            ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff))
            ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) ⋆
         bytes in0Ptr in0 ⋆ bytes workPtr stBs ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
         array (t := i64) pathPtr pathWs ⋆ F)) m' := by framecalc using hmReg'
    rw [← hregSp, ← hcert2] at hmM; framecalc using hmM
private def bbLeafStart (hs : List (Nat × Nat)) (posW : Nat) : Prop :=
  match hs with | [] => posW = 2 | (p, _) :: _ => p = 2
private def bbLeafHeadEq (hs : List (Nat × Nat)) (off : Nat) : Prop :=
  match hs with | [] => True | (p, _) :: _ => p = off
private theorem decodeKind_of_le2 {k : Nat} (hk : k ≤ 2) :
    ∃ kd, Linarith.decodeKind k = some kd := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact ⟨.le, rfl⟩
  · exact ⟨.lt, rfl⟩
  · exact ⟨.eq, rfl⟩
private theorem decodeOneLfkHyp_of_slice {cert : List UInt8} {baseOff posW plenW : Nat}
    (hfitCert : baseOff + 8 * plenW ≤ cert.length)
    (hkindLe : (auxRd64 cert (baseOff + 8 * posW)).toNat % 256 ≤ 2)
    (hposFit : posW + 1 + 2 * ((auxRd64 cert (baseOff + 8 * posW)).toNat / 256) ≤ plenW) :
    let nt := (auxRd64 cert (baseOff + 8 * posW)).toNat / 256
    let hypBs := (cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))
    ∃ h : Linarith.LinHyp,
      hypBs.length = 8 * (1 + 2 * nt) ∧ decodeOneLfkHyp? hypBs = some h := by
  dsimp only; generalize hntDef : (auxRd64 cert (baseOff + 8 * posW)).toNat / 256 = nt at hposFit ⊢
  have hhLen : ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length =
      8 * (1 + 2 * nt) := List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))) 0 =
      auxRd64 cert (baseOff + 8 * posW) := by
    rw [auxRd64_take (by omega), auxRd64_drop, Nat.add_zero]
  rcases decodeKind_of_le2 hkindLe with ⟨kd, hkd⟩; refine ⟨⟨kd, (List.range nt).map fun j =>
      { var := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (2 + 2 * j))).toInt }⟩, hhLen, ?_⟩
  unfold decodeOneLfkHyp?
  have hnot8 : ¬ ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length < 8 := by
    rw [hhLen]; omega
  have hfitH : 8 * (1 + 2 * nt) ≤
      ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length := by
    rw [hhLen]; exact Nat.le_refl _
  simp only [hnot8, ↓reduceIte, hrd0, hkd, hntDef, hfitH]
private theorem bb_decodeTerms_eq_aux {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) {off : Nat} :
    ∀ (nt j : Nat), off + 1 + 2 * (j + nt) ≤ pws.length →
      Linarith.decodeTerms pws (off + 1 + 2 * j) nt =
        ((List.range nt).map fun i =>
          let hypBs := (cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + nt)))
          { var := (auxRd64 hypBs (8 * (1 + 2 * (j + i)))).toNat
            coeff := (auxRd64 hypBs (8 * (2 + 2 * (j + i)))).toInt })
  | 0, _, _ => rfl
  | nt + 1, j, hle => by
    have hpwsLen : 8 * pws.length = lpLen := by
      have h1 := congrArg List.length hbo
      rw [Common.bytes64_length_eq, List.length_take_of_le (by simp; omega)] at h1; exact h1
    have hwEq : ∀ w < pws.length, pws.getD w 0#64 = auxRd64 cert (baseOff + 8 * w) := by
      intro w hw; rw [← bytes64_getD_auxRd64 pws w hw, hbo, auxRd64_take (by omega), auxRd64_drop]
    unfold Linarith.decodeTerms; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hvar : (pws.getD (off + 1 + 2 * j) 0#64).toNat =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (1 + 2 * (j + 0)))).toNat := by
      simp only [Nat.add_zero]
      rw [auxRd64_take (by omega), auxRd64_drop,
        show baseOff + 8 * off + 8 * (1 + 2 * j) = baseOff + 8 * (off + 1 + 2 * j) by omega,
        hwEq _ (by omega)]
    have hcoef : (pws.getD (off + 1 + 2 * j + 1) 0#64).toInt =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (2 + 2 * (j + 0)))).toInt := by
      simp only [Nat.add_zero]
      rw [auxRd64_take (by omega), auxRd64_drop,
        show baseOff + 8 * off + 8 * (2 + 2 * j) = baseOff + 8 * (off + 1 + 2 * j + 1) by omega,
        hwEq _ (by omega)]
    dsimp only; rw [List.cons.injEq]; refine ⟨by simp only [hvar, hcoef], ?_⟩
    have ih := bb_decodeTerms_eq_aux hfit hbo (off := off) nt (j + 1) (by omega)
    rw [show j + 1 + nt = j + (nt + 1) by omega] at ih
    rw [show off + 1 + 2 * j + 2 = off + 1 + 2 * (j + 1) by omega, ih]
    apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
    rw [show j + 1 + i = j + (i + 1) by omega]
private theorem bb_decodeHyps_of_loop {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) (hs : List (Nat × Nat)) :
    ∀ (off : Nat),
      (∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
        p < pws.length ∧ nt < 2 ^ 24 ∧ nt = (pws.getD p 0#64).toNat / 256 ∧
        p + 1 + 2 * nt ≤ pws.length ∧
        ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k) →
      bbLeafHeadEq hs off →
      (∀ idx, idx + 1 < hs.length →
        match hs[idx]?, hs[idx + 1]? with
        | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
        | _, _ => True) →
      let endOff := match hs.getLast? with | none => off | some (p, nt) => p + 1 + 2 * nt
      ∃ (hyps : List Linarith.LinHyp),
        Linarith.decodeHyps pws hs.length off = some (hyps, endOff) ∧ hyps.length = hs.length ∧
        ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
          hs[idx]? = some (p, nt) → hyps[idx]? = some h →
          decodeOneLfkHyp? ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) = some h := by
  have hpwsLen : 8 * pws.length = lpLen := by
    have h1 := congrArg List.length hbo
    rw [Common.bytes64_length_eq, List.length_take_of_le (by simp; omega)] at h1; exact h1
  induction hs with
  | nil => intro off _ _ _; exact ⟨[], rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    intro off hall hhd hchain; rcases hd with ⟨p, nt⟩; dsimp only [bbLeafHeadEq] at hhd; subst hhd
    obtain ⟨hpLt, hntLt, hntEq, hfitP, hk, hkDec⟩ := hall 0 p nt rfl
    have hntMod : ((pws.getD p 0#64).toNat / 256) % 2 ^ 24 = nt := by
      rw [← hntEq, Nat.mod_eq_of_lt hntLt]
    have htlHd : bbLeafHeadEq tl (p + 1 + 2 * nt) := by
      cases tl with | nil => trivial | cons _ _ => exact hchain 0 (by simp)
    obtain ⟨rest, hdecR, hlenR, hmemR⟩ := ih (p + 1 + 2 * nt)
      (fun idx p' nt' hg => hall (idx + 1) p' nt' hg) htlHd
      (fun idx hi => hchain (idx + 1) (by simp at hi ⊢; omega))
    have hdec : Linarith.decodeHyps pws (tl.length + 1) p =
        some (⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest,
          match tl.getLast? with
          | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by
      unfold Linarith.decodeHyps; dsimp only
      simp only [hpLt, ↓reduceIte, hkDec, hntMod, hfitP, hdecR]
    have hend : (match ((p, nt) :: tl).getLast? with
        | none => p | some (p', nt') => p' + 1 + 2 * nt') =
        (match tl.getLast? with
        | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by cases tl <;> rfl
    rw [hend]
    refine ⟨⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest, hdec, by simp [hlenR], ?_⟩
    intro idx p' nt' h' hget1 hget2
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget1 hget2
      obtain ⟨rfl, rfl⟩ := hget1; subst hget2
      have htkLen : ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length =
          8 * (1 + 2 * nt) :=
        List.length_take_of_le (by simp only [List.length_drop]; omega)
      have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) 0 =
          pws.getD p 0#64 := by
        rw [auxRd64_take (by omega), auxRd64_drop, Nat.add_zero,
          ← bytes64_getD_auxRd64 pws p hpLt, hbo, auxRd64_take (by omega), auxRd64_drop]
      unfold decodeOneLfkHyp?
      have hnot8 : ¬ ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length < 8 := by
        rw [htkLen]; omega
      have hleTk : 8 * (1 + 2 * nt) ≤
          ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length := by
        rw [htkLen]; exact Nat.le_refl _
      simp only [hnot8, ↓reduceIte, hrd0, hkDec, ← hntEq, hleTk, Option.some.injEq]; congr 1
      have hdt := bb_decodeTerms_eq_aux hfit hbo (off := p) nt 0 (by omega)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hdt.symm
    | succ idx' => exact hmemR idx' p' nt' h' hget1 hget2
private theorem bb_hyp_list_snoc {hs : List (Nat × Nat)} {posW nt : Nat}
    (hstart : bbLeafStart hs posW)
    (hend : match hs.getLast? with | none => posW = 2 | some (pl, ntl) => posW = pl + 1 + 2 * ntl)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) :
    bbLeafStart (hs ++ [(posW, nt)]) (posW + 1 + 2 * nt) ∧
    (match (hs ++ [(posW, nt)]).getLast? with
      | none => posW + 1 + 2 * nt = 2
      | some (pl, ntl) => posW + 1 + 2 * nt = pl + 1 + 2 * ntl) ∧
    (∀ i, i + 1 < (hs ++ [(posW, nt)]).length →
      match (hs ++ [(posW, nt)])[i]?, (hs ++ [(posW, nt)])[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs with
    | nil => dsimp only [bbLeafStart] at hstart ⊢; exact hstart
    | cons hd tl => dsimp only [bbLeafStart, List.cons_append] at hstart ⊢; exact hstart
  · rw [List.getLast?_eq_getElem?, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi; by_cases h1 : i + 1 < hs.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left h1]
      exact hchain i h1
    · have hiEq : i + 1 = hs.length := by omega
      have hiLt : i < hs.length := by omega
      have hlast : hs.getLast? = hs[i]? := by
        rw [List.getLast?_eq_getElem?, show hs.length - 1 = i by omega]
      rw [hlast, List.getElem?_eq_getElem hiLt] at hend
      rw [List.getElem?_append_left hiLt, List.getElem?_append_right (by omega),
        hiEq, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hiLt]
      rcases hsi : hs[i] with ⟨pl, ntl⟩; rw [hsi] at hend; exact hend
private theorem bb_leaf_close_witness {d : DagView} {premTerms : List TermId} {concl : TermId}
    {cert : List UInt8} {path : List (Nat × Int × Bool)} {pws : List (BitVec 64)}
    {auxOff lpOff lpLen vmapOff nVars : Nat} {hs : List (Nat × Nat)}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length) (hlpGe16 : 16 ≤ lpLen)
    (hbo : bytes64 pws = (cert.drop (auxOff + lpOff)).take lpLen)
    (hwit : Linarith.LfkUnsatWitness pws) (hnvPos : 1 ≤ nVars)
    (hnvHdr : (auxRd64 cert (auxOff + lpOff) >>> 32).toNat = nVars)
    (hnhHdr : hs.length = (auxRd64 cert (auxOff + lpOff + 8) &&& 0xFFFFFFFF#64).toNat)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1),
      vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int)
    (hstart : bbLeafStart hs (lpLen / 8)) (hnhPos : 0 < hs.length)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hall : ∀ (i p nt : Nat), hs[i]? = some (p, nt) →
      p < lpLen / 8 ∧ nt < 2 ^ 24 ∧ nt = (auxRd64 cert (auxOff + lpOff + 8 * p)).toNat / 256 ∧
      (auxRd64 cert (auxOff + lpOff + 8 * p)).toNat % 256 ≤ 2 ∧ p + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, decodeOneLfkHyp? ((cert.drop (auxOff + lpOff + 8 * p)).take (8 * (1 + 2 * nt))) =
          some h ∧
        (DagLinHypJustified d premTerms concl 0
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) h ∨
         bbPathBoundMatchesHyp
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) path h)) :
    RawBbSubtreeOk d premTerms concl path := by
  have hpwsLen8 : 8 * pws.length = lpLen := by
    have h1 := congrArg List.length hbo
    rw [Common.bytes64_length_eq, List.length_take_of_le (by simp; omega)] at h1; exact h1
  have hwEq : ∀ w < pws.length, pws.getD w 0#64 = auxRd64 cert (auxOff + lpOff + 8 * w) := by
    intro w hw; rw [← bytes64_getD_auxRd64 pws w hw, hbo, auxRd64_take (by omega), auxRd64_drop]
  have hhd2 : bbLeafHeadEq hs 2 := by
    cases hs with
    | nil => simp at hnhPos
    | cons _ _ => exact hstart
  obtain ⟨hyps, hdecH, hlenH, hlink⟩ := bb_decodeHyps_of_loop hlpEnd hbo hs 2
    (fun i p nt hg => by
      obtain ⟨hp, hnt, hntE, hkLe, hfi, _⟩ := hall i p nt hg
      have hpPws : p < pws.length := by omega
      rw [← hwEq p hpPws] at hntE hkLe; exact ⟨hpPws, hnt, hntE, by omega, decodeKind_of_le2 hkLe⟩)
    hhd2 hchain
  have hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    rw [hnhHdr, hwEq 1 (by omega), show auxOff + lpOff + 8 * 1 = auxOff + lpOff + 8 by omega,
      BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
  have hnvEq : (pws.getD 0 0#64 >>> 32).toNat = 1 + vmapTids.length := by
    rw [hwEq 0 (by omega), Nat.mul_zero, Nat.add_zero, hnvHdr, auxVmapTids_length]; omega
  refine RawBbSubtreeOk.leaf path vmapTids pws hyps _ hvmapOk hwit hnvEq
    (by rwa [← hnhEq]) fun h hhMem => ?_
  rcases List.mem_iff_getElem.mp hhMem with ⟨i, hiLt, rfl⟩
  have hiHs : i < hs.length := by omega
  have hhyGet : hyps[i]? = some (hyps[i]'hiLt) := List.getElem?_eq_getElem hiLt
  obtain ⟨⟨p, nt⟩, hhsGet⟩ : ∃ pr, hs[i]? = some pr := ⟨hs[i]'hiHs, List.getElem?_eq_getElem hiHs⟩
  obtain ⟨_, _, _, _, _, h', hh'Dec, hh'Ok⟩ := hall i p nt hhsGet
  have hEq : h' = hyps[i]'hiLt := Option.some.inj (hh'Dec.symm.trans (hlink i p nt _ hhsGet hhyGet))
  rwa [← hEq]
private abbrev BbLeafMem (in0Ptr certPtr workPtr pathPtr leafWork : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff : Nat) (factWs : List (BitVec 32))
    (pathWs : List (BitVec 64)) (leafRem : Nat) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
  array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
  array (t := i64) pathPtr pathWs ⋆ region leafWork leafRem ⋆ F
private theorem sep_leaf_cert {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m) : ∃ R, (P2 ⋆ R) m :=
  ⟨P1 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7, by framecalc using h⟩
private theorem sep_leaf_st {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m) : ∃ R, (P3 ⋆ R) m :=
  ⟨P1 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7, by framecalc using h⟩
private theorem sep_leaf_vmap {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m) : ∃ R, (P1 ⋆ P2 ⋆ P3 ⋆ R) m :=
  ⟨P4 ⋆ P5 ⋆ P6 ⋆ P7, by framecalc using h⟩
private theorem sep_leaf_path {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m) : ∃ R, (P2 ⋆ P5 ⋆ R) m :=
  ⟨P1 ⋆ P3 ⋆ P4 ⋆ P6 ⋆ P7, by framecalc using h⟩
private theorem sep_leaf_just {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {m : Mem 64} :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ emp ⋆ P6 ⋆ (P5 ⋆ P7)) m ↔
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m :=
  ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
public theorem cpc_check_bb_leaf_wp (Γ : Env)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAuxRd64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapCapSpec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypCapSpec)
    (hPath : Γ.Has "cpc_match_bb_path_bound" cpcMatchBbPathBoundCapSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec) :
    ∀ xs m Q X, cpcCheckBbLeafSpec xs m Q X →
      Func.wp Γ cpc_check_bb_leaf_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, nodePtr, pathPtr, depthBv, leafWork, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, nodeOff, pathWs, path, leafRem, F,
     hstepPtr, hact, hnodePtr, hnodeEnd, hdepLe, hpwLen, hpathLe, hlwGe, hlwSum,
     hpathEq, hdir01, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  have herr0 : ∀ m', BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert
      ws.state.toBytes wl.factOff ws.fact pathWs leafRem F m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm; have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, _hwlLe, hstEq, _, _, _, _, _, _, _, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  have hcHdr := hinv.2.2.2.1; have hdagCopy := hctx.1
  unfold RawDagFramed at hdagCopy; dsimp only at hdagCopy; simp only [↓reduceIte] at hdagCopy
  rcases hdagCopy with ⟨_, _, hcf, hcertFit, _, _, _⟩
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hcHdr] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length := by dsimp only [auxOff, auxBytes]; omega
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  obtain ⟨Rcert, hmCert⟩ := sep_leaf_cert hm; obtain ⟨Rst, hmSt⟩ := sep_leaf_st hm
  let ch := certHdrAt cert
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWorkLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hauxBytesBvN : (BitVec.setWidth 64 ch.aux_bytes).toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hcHdr]
  unfold Func.wp cpc_check_bb_leaf_body; (try c0_hstraight); step_st_bb hmSt; rw [hstCert]
  sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; rw [← hcHdr]; (try c0_hstraight); step_ch_bb ch hmCh
  srefine wp_call_aux_rd32 hAuxRd32 hnodePtr (offN := 4) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd32 hAuxRd32 hnodePtr (offN := 8) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd32 hAuxRd32 hnodePtr (offN := 12) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd32 hAuxRd32 hnodePtr (offN := 16) rfl hcertFit (by omega) hmCert ?_
  generalize hlpODef : auxRd32 cert (nodeOff + 4) = lpOffBv
  generalize hlpLDef : auxRd32 cert (nodeOff + 8) = lpLenBv
  generalize hlcODef : auxRd32 cert (nodeOff + 12) = lcOffBv
  generalize hlcLDef : auxRd32 cert (nodeOff + 16) = lcLenBv
  guard_ret0 herr0M _hlpO8; guard_ret0 herr0M _hlcO8
  guard_ret0 herr0M hlpOLeB; guard_ret0 herr0M hlpLLeB
  guard_ret0 herr0M hlcOLeB; guard_ret0 herr0M hlcLLeB
  guard_ret0 herr0M hlpL8B; guard_ret0 herr0M hlpGe16B
  guard_ret0 herr0M hlcL8B; guard_ret0 herr0M hlcGe16B
  have hlpOLe : lpOffBv.toNat ≤ auxBytes := by
    have h1 := le_of_bv_ult_false hlpOLeB; rwa [hauxBytesBvN] at h1
  have hlpLLe : lpLenBv.toNat ≤ auxBytes - lpOffBv.toNat := by
    have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hlpOLe) hlpLLeB
    rwa [hauxBytesBvN] at h1
  have hlcOLe : lcOffBv.toNat ≤ auxBytes := by
    have h1 := le_of_bv_ult_false hlcOLeB; rwa [hauxBytesBvN] at h1
  have hlcLLe : lcLenBv.toNat ≤ auxBytes - lcOffBv.toNat := by
    have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hlcOLe) hlcLLeB
    rwa [hauxBytesBvN] at h1
  have hlpMod8 : lpLenBv.toNat % 8 = 0 := bv64_mod8_zero_of_and7 (eq_of_bne_false hlpL8B)
  have hlpGe16 : 16 ≤ lpLenBv.toNat := le_of_bv_ult_false hlpGe16B
  have hlcGe16 : 16 ≤ lcLenBv.toNat := le_of_bv_ult_false hlcGe16B
  have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hlcAddN : (lcOffBv + lcLenBv).toNat = lcOffBv.toNat + lcLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine wp_join0_same
    (lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨
     lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (fun _ hdisj => ?_)
    (fun _ hJDisj => by
      c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound; apply hJDisj; left
        have h1 : (lpOffBv + lpLenBv).ule lcOffBv = true := h1B
        simp only [BitVec.ule, decide_eq_true_eq, hlpAddN] at h1; exact h1
      · c0_hstraight
        refine wp_jnz_split' (fun h2B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0M)
        c0_hfast_nogrp_nobound; apply hJDisj; right
        have h2 : (lcOffBv + lcLenBv).ule lpOffBv = true := h2B
        simp only [BitVec.ule, decide_eq_true_eq, hlcAddN] at h2; exact h2)
  (try dsimp only [Blocks.get])
  have hlpPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lpOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + lpOffBv.toNat) := by
    conv => lhs; rw [bv64_eq_ofNat_toNat lpOffBv]
    exact ptr_add_ofNat_assoc certPtr auxOff lpOffBv.toNat
  have hlcPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lcOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + lcOffBv.toNat) := by
    conv => lhs; rw [bv64_eq_ofNat_toNat lcOffBv]
    exact ptr_add_ofNat_assoc certPtr auxOff lcOffBv.toNat
  srefine wp_call_aux_rd64 hAuxRd64 hlpPtrEq (offN := 0) rfl hcertFit (by omega) hmCert ?_
  srefine wp_call_aux_rd64 hAuxRd64 hlpPtrEq (offN := 8) rfl hcertFit (by omega) hmCert ?_
  rw [Nat.add_zero]; generalize hh0Def : auxRd64 cert (auxOff + lpOffBv.toNat) = h0Bv
  generalize hh1Def : auxRd64 cert (auxOff + lpOffBv.toNat + 8) = h1Bv; guard_ret0 herr0M _hmagicB
  guard_ret0 herr0M hnvNzB; guard_ret0 herr0M hnvMaxB; guard_ret0 herr0M hnhNzB
  rcases gen_bv64_of_ult_false hnvMaxB with ⟨nVarsBv, hnvDef, hnvMax⟩
  change nVarsBv.toNat ≤ 0x04000000 at hnvMax; rw [hnvDef] at hnvNzB ⊢
  generalize hnhDef : h1Bv &&& 0xFFFFFFFF#64 = nHypsBv at hnhNzB ⊢
  have hnvPos : 1 ≤ nVarsBv.toNat := by
    have hne : nVarsBv ≠ 0#64 := of_decide_eq_false hnvNzB
    have : nVarsBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by change _ = 0; exact hz))
    omega
  have hnhPos : 1 ≤ nHypsBv.toNat := by
    have hne : nHypsBv ≠ 0#64 := of_decide_eq_false hnhNzB
    have : nHypsBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
  have hnh32 : nHypsBv.toNat < 2 ^ 32 := by
    rw [← hnhDef, BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  c0_hstraight; refine wp_join_same (ts := [i64])
    (fun (endAb, ()) => endAb.toNat ≤ auxBytes) (fun _ (endAb, ()) hendLe => ?_)
    (fun _ hJEnd => by
      refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound; apply hJEnd; dsimp only; rw [hlpAddN]; omega
      · c0_hfast_nogrp_nobound; apply hJEnd; dsimp only; rw [hlcAddN]; omega)
  (try dsimp only [Blocks.get]); c0_hstraight
  have hvmapAlign : ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) =
      BitVec.ofNat 64 (Wire.align8 endAb.toNat) := by
    have hnot7 : (~~~(7 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
    change (endAb + 7#64) &&& ~~~(7 : BitVec 64) = _; rw [hnot7, bv64_align8_eq (by omega)]
  generalize hvoDef : ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) = vmapOffBv
    at hvmapAlign ⊢
  have hvmapOffN : vmapOffBv.toNat = Wire.align8 endAb.toNat := by
    rw [hvmapAlign, bv64_ofNat_toNat_of_lt (by unfold Wire.align8; omega)]
  guard_ret0 herr0M hvmapOLeB; guard_ret0 herr0M hvmapLLeB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by
    have h1 := le_of_bv_ult_false hvmapOLeB; rwa [hauxBytesBvN] at h1
  have hvmapLLe : 4 * (1 + nVarsBv.toNat) ≤ auxBytes - vmapOffBv.toNat := by
    have h1 := bv64_sub_le_of_ult_false (by rw [hauxBytesBvN]; exact hvmapOLe) hvmapLLeB
    have hsh : ((nVarsBv + 1#64) <<< (2 : Nat)).toNat = 4 * (1 + nVarsBv.toNat) := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    change ((nVarsBv + 1#64) <<< (2 : Nat)).toNat ≤ _ at h1; rw [hsh, hauxBytesBvN] at h1; exact h1
  have hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + vmapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    conv => lhs; rw [bv64_eq_ofNat_toNat vmapOffBv]
    exact ptr_add_ofNat_assoc certPtr auxOff vmapOffBv.toNat
  srefine wp_call_aux_rd32 hAuxRd32 hvmapPtrEq (offN := 0) rfl hcertFit (by omega) hmCert ?_
  guard_ret0 herr0M _has0B; obtain ⟨Rvmap, hmVmap⟩ := sep_leaf_vmap hm
  sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hVmap; refine ⟨wfMode, in0Ptr, in0Len,
    certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms, allNodes, ws.state,
    vmapOffBv.toNat, Rvmap, hctx, hstEq, by show 1 ≤ nVarsBv.toNat; exact hnvPos,
    Nat.le_trans hnvMax (by decide), by decide, hvmapPtrEq,
    by dsimp only [auxOff, auxBytes] at *; omega, hmVmap, fun rVm hrVm01 hrVmOk => ?_⟩
  guard_ret0 herr0M hrVmNe0
  have hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1),
      vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int := by
    have h1 := hrVmOk (hrVm01.resolve_left (of_decide_eq_false hrVmNe0)); simpa using h1
  (try c0_hstraight); step_st_bb hmSt; rw [hstWorkLen]
  guard_ret0 herr0M _hlwLeEndB; c0_hstraight; have hrawLwLe :
      ((((workPtr + workLen) - leafWork) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
        leafRem := by
    have hweN : (workPtr + workLen).toNat = workPtr.toNat + workLen.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hworkFit]
    have hsubN : ((workPtr + workLen) - leafWork).toNat = leafRem := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hweN]; omega
    change ((((workPtr + workLen) - leafWork) >>> (3 : Nat)) <<< (3 : Nat)).toNat ≤ _
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_join_same (ts := [i64])
    (fun (lwBv, ()) => lwBv.toNat ≤ leafRem ∧ lwBv.toNat ≤ 0x40000000)
    (fun _ (lwBv, ()) ⟨hlwLeRem, hlwCap⟩ => ?_)
    (fun _ hJLw => by
      refine wp_jnz_split' (fun hgtB => ?_) (fun hleB => ?_)
      · c0_hfast_nogrp_nobound; apply hJLw
        have hgt := lt_of_bv_ult_true hgtB; change 0x40000000 <
          ((((workPtr + workLen) - leafWork) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)).toNat at hgt
        exact ⟨by change 0x40000000 ≤ _; omega, Nat.le_refl _⟩
      · c0_hfast_nogrp_nobound; apply hJLw; exact ⟨hrawLwLe, le_of_bv_ult_false hleB⟩)
  (try dsimp only [Blocks.get]); guard_ret0 herr0M hlwMinB
  have hscrGe : 8 * nVarsBv.toNat + 64 ≤ leafRem := by
    have h1 := le_of_bv_ult_false hlwMinB
    have hsh : ((nVarsBv <<< (3 : Nat)) + 64#64).toNat = 8 * nVarsBv.toNat + 64 := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
    change ((nVarsBv <<< (3 : Nat)) + 64#64).toNat ≤ _ at h1; rw [hsh] at h1; omega
  c0_hstraight; let plenWBv := lpLenBv >>> (3 : Nat)
  have hplenWN : plenWBv.toNat = lpLenBv.toNat / 8 := by
    dsimp only [plenWBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnv32 : nVarsBv.toNat < 2 ^ 32 := Nat.lt_trans (Nat.le_refl _) (by omega)
  have hnvLo : (nVarsBv &&& 0xFFFFFFFF#64).toNat = nVarsBv.toNat := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hnv32]
  have hnvHi : (nVarsBv >>> 32).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hnv32]
  refine wp_loop_inv (ts := [i64, i64])
    (fun (posW, hi, ()) ml =>
      hi.toNat ≤ nHypsBv.toNat ∧ posW.toNat ≤ plenWBv.toNat ∧
      BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert
        ws.state.toBytes wl.factOff ws.fact pathWs leafRem F ml ∧
      ∃ hs : List (Nat × Nat), hs.length = hi.toNat ∧
        bbLeafStart hs posW.toNat ∧
        (match hs.getLast? with
          | none => posW.toNat = 2 | some (pl, ntl) => posW.toNat = pl + 1 + 2 * ntl) ∧
        (∀ idx, idx + 1 < hs.length →
          match hs[idx]?, hs[idx + 1]? with
          | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
          | _, _ => True) ∧
        (∀ (idx pIdx nt : Nat), hs[idx]? = some (pIdx, nt) →
          pIdx < lpLenBv.toNat / 8 ∧ nt < 2 ^ 24 ∧
          nt = (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * pIdx)).toNat / 256 ∧
          (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * pIdx)).toNat % 256 ≤ 2 ∧
          pIdx + 1 + 2 * nt ≤ lpLenBv.toNat / 8 ∧ ∃ h, decodeOneLfkHyp?
              ((cert.drop (auxOff + lpOffBv.toNat + 8 * pIdx)).take (8 * (1 + 2 * nt))) = some h ∧
            (DagLinHypJustified d premTerms s.header.concl 0
              (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) h ∨
             bbPathBoundMatchesHyp
              (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) path h)))
    (fun (_, hi, ()) _ => nHypsBv.toNat - hi.toNat)
    (fun _ hJh => by
      c0_hfast_nogrp_nobound
      exact hJh (2#64, 0#64, ()) m ⟨Nat.zero_le _,
        by rw [hplenWN]; change 2 ≤ _; omega, hm,
        [], rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ _ h => by cases h⟩)
    (fun _ (posW, hi, ()) ml ⟨hhiLe, hposLe, hmL, hs, hhsLen, hhsStart, hhsEnd,
      hhsChain, hhsAll⟩ ihH => ?_)
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hhiLtB => ?_) (fun hhiGeB => ?_)
  · have hhiLt : hi.toNat < nHypsBv.toNat := lt_of_bv_ult_true hhiLtB
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL; guard_ret0 herr0L hposLtB
    have hposLt : posW.toNat < lpLenBv.toNat / 8 := by
      have h1 := lt_of_bv_ule_false hposLtB; change posW.toNat < plenWBv.toNat at h1
      rwa [hplenWN] at h1
    obtain ⟨RcertL, hmCertL⟩ := sep_leaf_cert hmL
    have hp8 : (posW <<< (3 : BitVec 64)).toNat = 8 * posW.toNat := by
      change (posW <<< (3 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    srefine wp_call_aux_rd64 hAuxRd64 hlpPtrEq hp8 hcertFit (by omega) hmCertL ?_
    generalize hhhDef : auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat) = hhdrBv
    guard_ret0 herr0L hkindB; guard_ret0 herr0L hnt24B
    guard_ret0 herr0L hntPlenB; guard_ret0 herr0L hfitPlenB
    rcases gen_bv64_of_ule_false hnt24B with ⟨ntBv, hntDef, hntLt24⟩
    change ntBv.toNat < 0x1000000 at hntLt24; rw [hntDef] at hntPlenB hfitPlenB ⊢
    have hntEq : ntBv.toNat =
        (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat / 256 := by
      have h1 : ntBv = hhdrBv >>> (8 : Nat) := hntDef.symm
      rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhhDef]
    have hkindLe : (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat % 256 ≤ 2 := by
      have h1 := le_of_bv_ult_false hkindB
      rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, ← hhhDef] at h1; exact h1
    have hposNext : ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat =
        posW.toNat + 1 + 2 * ntBv.toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    have hfitPlen : posW.toNat + 1 + 2 * ntBv.toNat ≤ lpLenBv.toNat / 8 := by
      have h1 := le_of_bv_ult_false hfitPlenB
      change ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat at h1
      rwa [hposNext, hplenWN] at h1
    rcases decodeOneLfkHyp_of_slice (cert := cert) (baseOff := auxOff + lpOffBv.toNat)
      (posW := posW.toNat) (plenW := lpLenBv.toNat / 8) (by omega) hkindLe
      (by rw [← hntEq]; exact hfitPlen) with ⟨hyp, hhypLen, hhypDec⟩
    rw [← hntEq] at hhypLen hhypDec
    have hhypPtrEq : (certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lpOffBv) +
        (posW <<< (3 : BitVec 64)) =
        certPtr + BitVec.ofNat 64 (auxOff + (lpOffBv.toNat + 8 * posW.toNat)) := by
      rw [hlpPtrEq, show (posW <<< (3 : BitVec 64)) = BitVec.ofNat 64 (8 * posW.toNat) by
        apply BitVec.eq_of_toNat_eq; rw [hp8, bv64_ofNat_toNat_of_lt (by omega)]]
      rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
    c0_hstraight; refine wp_join_same (ts := [i64])
      (fun (hypOk, ()) => (hypOk = 0#64 ∨ hypOk = 1#64) ∧
        (hypOk = 1#64 → bbPathBoundMatchesHyp
          (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) path hyp))
      (fun _ (hypOk, ()) ⟨hhyp01, hhypMatch⟩ => ?_)
      (fun _ hJhyp => by
        refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
        · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
          · obtain ⟨Rpath, hmPath⟩ := sep_leaf_path hmL
            sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPath; refine ⟨certPtr, cert,
              auxOff + vmapOffBv.toNat, auxOff + (lpOffBv.toNat + 8 * posW.toNat),
              (cert.drop (auxOff + lpOffBv.toNat + 8 * posW.toNat)).take
                (8 * (1 + 2 * ntBv.toNat)),
              hyp, pathWs, path, Rpath, hcertFit, by rw [hpwLen]; omega, hdepLe,
              by rw [hpwLen]; omega, hnvPos, hnvMax, hvmapPtrEq, by omega, hhypPtrEq,
              by rw [hhypLen]; omega, by rw [hhypLen, ← Nat.add_assoc], hhypDec, hpathEq,
              hdir01, hmPath, fun rP hrP01 hrPOk => ?_⟩
            c0_hfast_nogrp_nobound; exact hJhyp (rP, ()) ⟨hrP01, hrPOk⟩
          · c0_hfast_nogrp_nobound
            exact hJhyp (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
        · c0_hfast_nogrp_nobound
          exact hJhyp (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
    (try dsimp only [Blocks.get]); c0_hstraight; refine wp_join0
      (fun mlJ => BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert
          ws.state.toBytes wl.factOff ws.fact pathWs leafRem F mlJ ∧
        (DagLinHypJustified d premTerms s.header.concl 0
          (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) hyp ∨
         bbPathBoundMatchesHyp
          (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) path hyp))
      (fun _ mlJ ⟨hmJ, hhypOk⟩ => ?_) (fun _ hJk => ?_)
    · (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
      have hhi1 : (hi + (1 : BitVec 64)).toNat = hi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨hs1, hs2, hs3⟩ := bb_hyp_list_snoc (nt := ntBv.toNat) hhsStart hhsEnd hhsChain
      refine ihH _ mlJ (by dsimp only; rw [hhi1]; omega)
        ⟨by rw [hhi1]; omega,
         by show ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat
            rw [hposNext, hplenWN]; exact hfitPlen, hmJ,
         hs ++ [(posW.toNat, ntBv.toNat)], by rw [List.length_append, hhsLen, hhi1]; rfl,
         by show bbLeafStart _ ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat
            rw [hposNext]; exact hs1,
         by show (match (hs ++ [(posW.toNat, ntBv.toNat)]).getLast? with
              | none => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = 2
              | some (pl, ntl) => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = pl + 1 + 2 * ntl)
            rw [hposNext]; exact hs2,
         hs3, fun i p' nt' hget => ?_⟩
      by_cases hilt : i < hs.length
      · rw [List.getElem?_append_left hilt] at hget; exact hhsAll i p' nt' hget
      · have hiEq : i = hs.length := by
          cases Nat.lt_or_ge i (hs ++ [(posW.toNat, ntBv.toNat)]).length with
          | inl hlt2 => simp at hlt2; omega
          | inr hge2 => rw [List.getElem?_eq_none hge2] at hget; cases hget
        rw [List.getElem?_append_right (by omega), hiEq, Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        exact ⟨hposLt, hntLt24, hntEq, hkindLe, hfitPlen, hyp, hhypDec, hhypOk⟩
    · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hhoNeB => ?_)
      · sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hJust
        refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, vmapOffBv.toNat,
          (cert.drop (auxOff + lpOffBv.toNat + 8 * posW.toNat)).take
            (8 * (1 + 2 * ntBv.toNat)),
          hyp, leafRem, emp, array (t := i64) pathPtr pathWs ⋆ F, hstepPtr, hactCopy,
          by rw [hnvLo]; exact hnvPos, by rw [hnvLo]; exact Nat.le_trans hnvMax (by decide),
          by rw [hnvHi]; decide, hvmapPtrEq, by rw [hnvLo]; omega, hhypDec,
          by rw [hnvLo]; exact hscrGe, hlwGe, hlwSum,
          Or.inr ⟨lpOffBv.toNat + 8 * posW.toNat, rfl, hhypPtrEq, by rw [hhypLen]; omega,
            by rw [hhypLen, ← Nat.add_assoc]⟩, sep_leaf_just.mpr hmL,
          fun rJ mlJ hrJ01 hmJ' hrJOk => ?_⟩
        have hmJ : BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert
            ws.state.toBytes wl.factOff ws.fact pathWs leafRem F mlJ := sep_leaf_just.mp hmJ'
        c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hrJNe0B => ?_)
        · c0_hfast_nogrp_nobound; exact herr0 mlJ hmJ
        · c0_hfast_nogrp_nobound
          have hrJ1 : rJ = 1#64 := hrJ01.resolve_left (of_decide_eq_false hrJNe0B)
          have hj := hrJOk hrJ1; dsimp only at hj; rw [hnvLo, hnvHi] at hj
          exact hJk mlJ ⟨hmJ, Or.inl hj⟩
      · c0_hfast_nogrp_nobound
        have hho1 : hypOk = 1#64 := hhyp01.resolve_left (of_decide_eq_false hhoNeB)
        exact hJk ml ⟨hmL, Or.inr (hhypMatch hho1)⟩
  · have hhiEq : hi.toNat = nHypsBv.toNat := by have h1 := le_of_bv_ult_false hhiGeB; omega
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL; guard_ret0 herr0L hposEqB
    have hposEq : posW.toNat = lpLenBv.toNat / 8 := by
      have h1 : posW = plenWBv := eq_of_bne_false hposEqB; rw [h1, hplenWN]
    rcases bb_leaf_lfk_mem_pack (auxOff := auxOff) (lpOff := lpOffBv.toNat)
      (lpLen := lpLenBv.toNat) (lcOff := lcOffBv.toNat) (lcLen := lcLenBv.toNat)
      (leafWlen := lwBv.toNat) (by dsimp only [auxOff, auxBytes] at *; omega)
      (by dsimp only [auxOff, auxBytes] at *; omega) hdisj hcertFit (by omega) hlwLeRem hmL
      with ⟨wb, Flfk, hpbL, hcbL, hwbL, hmLfk, hUnfLfk⟩
    sapply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hlpPtrEq, hlcPtrEq]; apply hLfk
    refine ⟨_, _, wb, Flfk, hmLfk, hpbL.symm, hcbL.symm, hwbL.symm, by rw [hpbL]; omega,
      by rw [hcbL]; omega, by rw [hwbL]; omega, fun lr wb' mlF hwb'L hmF hlrOk => ?_⟩
    have hmF' := hUnfLfk wb' mlF hwb'L hmF; c0_hstraight; refine wp_join_same (ts := [i64])
      (fun (retV, ()) => (retV = 0#64 ∨ retV = 1#64) ∧ (retV = 1#64 → lr = 1#64))
      (fun _ (retV, ()) ⟨hr01, hrImp⟩ => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        refine hQ retV mlF hr01 hmF' fun hr1 => ?_; rcases hlrOk (hrImp hr1) with ⟨pws, hbo, hwit⟩
        have hnvHdrEq : (auxRd64 cert (auxOff + lpOffBv.toNat) >>> 32).toNat = nVarsBv.toNat :=
          congrArg BitVec.toNat (by rw [hh0Def, ← hnvDef])
        exact bb_leaf_close_witness (by dsimp only [auxOff, auxBytes] at *; omega)
          hlpGe16 hbo hwit hnvPos hnvHdrEq (by rw [hhsLen, hhiEq, hh1Def, hnhDef]) hvmapOk
          (by rwa [← hposEq]) (by rw [hhsLen, hhiEq]; omega) hhsChain hhsAll)
      (fun _ hJRet => by
        refine wp_jnz_split' (fun hlr1B => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => of_decide_eq_true hlr1B⟩
        · c0_hfast_nogrp_nobound
          exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
/-! ## 5. `cpc_check_sub_lia_bb_wp` (`13`) -/
private def bbPath (pathWs : List (BitVec 64)) (d : Nat) : List (Nat × Int × Bool) :=
  (List.range d).map fun i => ((pathWs.getD (3 * i) 0#64).toNat,
    (pathWs.getD (3 * i + 1) 0#64).toInt, (pathWs.getD (3 * i + 2) 0#64) != 0#64)
private theorem bbPath_zero (pathWs : List (BitVec 64)) : bbPath pathWs 0 = [] := rfl
private theorem bbPath_succ (pathWs : List (BitVec 64)) (d : Nat) :
    bbPath pathWs (d + 1) =
      bbPath pathWs d ++
        [((pathWs.getD (3 * d) 0#64).toNat,
          (pathWs.getD (3 * d + 1) 0#64).toInt,
          (pathWs.getD (3 * d + 2) 0#64) != 0#64)] := by
  unfold bbPath; rw [List.range_succ, List.map_append, List.map_singleton]
private theorem bbPath_congr {p1 p2 : List (BitVec 64)} {d : Nat}
    (h : ∀ k < d,
      p1.getD (3 * k) 0#64 = p2.getD (3 * k) 0#64 ∧
      p1.getD (3 * k + 1) 0#64 = p2.getD (3 * k + 1) 0#64 ∧
      p1.getD (3 * k + 2) 0#64 = p2.getD (3 * k + 2) 0#64) :
    bbPath p1 d = bbPath p2 d := by
  unfold bbPath; apply List.map_congr_left; intro k hk
  rcases h k (List.mem_range.mp hk) with ⟨h0, h1, h2⟩; rw [h0, h1, h2]
private theorem list_getD_set_eq {α : Type _} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]
private theorem list_getD_set_ne {α : Type _} (xs : List α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
private def bbNodeVarTid (cert : List UInt8) (treeBase idx : Nat) : Nat :=
  (auxRd32 cert (treeBase + 24 * idx + 4)).toNat
private def bbNodeKval (in0 cert : List UInt8) (p : Prob) (c : Cert)
    (treeBase idx : Nat) : Int :=
  let flit := (auxRd32 cert (treeBase + 24 * idx + 8)).toNat
  let sgn := auxRd32 cert (treeBase + 24 * idx + 12)
  let mag :=
    if flit < p.header.nLit.toNat then
      u64AtByteOff in0 p.header.layout.litOff flit
    else
      u64AtByteOff cert c.header.layout.litXOff (flit - p.header.nLit.toNat)
  if sgn = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
private def BbSynDfsInv (d : DagView) (in0 cert : List UInt8)
    (treeBase nNodes rootIdx : Nat) (premTerms : List TermId) (concl : TermId)
    (dfsIdx dfsSt pathWs : List (BitVec 64)) (sp depth : Nat) : Prop :=
  sp ≤ 32 ∧ depth ≤ 32 ∧
  (∀ k < depth, pathWs.getD (3 * k + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * k + 2) 0#64 = 1#64) ∧
  (sp = 0 → depth = 0 ∧ RawBbSubtreeOk d premTerms concl []) ∧
  (0 < sp →
    (dfsIdx.getD 0 0#64).toNat = rootIdx ∧
    (∀ j < sp, (dfsIdx.getD j 0#64).toNat < nNodes ∧ (dfsSt.getD j 0#64).toNat ≤ 2) ∧
    (∀ j, j + 1 < sp →
      let idx := (dfsIdx.getD j 0#64).toNat; let vt := bbNodeVarTid cert treeBase idx
      let kv := bbNodeKval in0 cert d.prob d.cert treeBase idx
      auxRd32 cert (treeBase + 24 * idx) ≠ 0#64 ∧ vt < d.nNodes ∧ d.nodeSortExt vt = .int ∧
      (((dfsSt.getD j 0#64).toNat = 1 ∧
        (pathWs.getD (3 * j) 0#64).toNat = vt ∧
        (pathWs.getD (3 * j + 1) 0#64).toInt = kv ∧ pathWs.getD (3 * j + 2) 0#64 = 0#64) ∨
       ((dfsSt.getD j 0#64).toNat = 2 ∧
        (pathWs.getD (3 * j) 0#64).toNat = vt ∧
        (pathWs.getD (3 * j + 1) 0#64).toInt = kv + 1 ∧ pathWs.getD (3 * j + 2) 0#64 = 1#64 ∧
        RawBbSubtreeOk d premTerms concl (bbPath pathWs j ++ [(vt, kv, false)])))) ∧
    (let topIdx := (dfsIdx.getD (sp - 1) 0#64).toNat
     let topVt := bbNodeVarTid cert treeBase topIdx
     let topKv := bbNodeKval in0 cert d.prob d.cert treeBase topIdx
     ((dfsSt.getD (sp - 1) 0#64).toNat = 0 ∧ depth = sp - 1) ∨
     ((dfsSt.getD (sp - 1) 0#64).toNat = 1 ∧ depth = sp ∧
       auxRd32 cert (treeBase + 24 * topIdx) ≠ 0#64 ∧
       RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1) ++ [(topVt, topKv, false)])) ∨
     ((dfsSt.getD (sp - 1) 0#64).toNat = 2 ∧ depth = sp ∧
       auxRd32 cert (treeBase + 24 * topIdx) ≠ 0#64 ∧
       RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1)))))
private theorem bbSynDfsInv_init {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)}
    (hrootLt : rootIdx < nNodes) (h0i : (dfsIdx.getD 0 0#64).toNat = rootIdx)
    (h0s : (dfsSt.getD 0 0#64).toNat = 0) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl dfsIdx dfsSt pathWs 1 0 := by
  refine ⟨by decide, by decide, fun _ hk => absurd hk (Nat.not_lt_zero _),
    fun h => absurd h (by decide), fun _ => ⟨h0i, ?_, fun _ hj => by omega, Or.inl ⟨h0s, rfl⟩⟩⟩
  intro j hj; have : j = 0 := by omega
  subst this; exact ⟨by omega, by omega⟩
private theorem bbSynDfsInv_pop {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hdepGe : sp - 1 ≤ depth)
    (htopOk : RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1))) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs (sp - 1) (sp - 1) := by
  obtain ⟨hspLe, _, hdir01, _, hpos⟩ := hinv; obtain ⟨hroot0, hbounds, hchain, _⟩ := hpos hspPos
  refine ⟨by omega, by omega, fun k hk => hdir01 k (by omega), ?_, ?_⟩
  · intro hsp0
    have hsp1 : sp = 1 := by omega
    subst hsp1; exact ⟨rfl, by simpa only [Nat.sub_self, bbPath_zero] using htopOk⟩
  · intro hsp'Pos
    refine ⟨hroot0, fun j hj => hbounds j (by omega), fun j hj => hchain j (by omega), ?_⟩
    have hsp2 : sp - 1 - 1 = sp - 2 := by omega
    obtain ⟨htagNe, hvtLt, hvtInt, hstCase⟩ := hchain (sp - 2) (by omega)
    dsimp only; rw [hsp2]; have hpathStep : bbPath pathWs (sp - 1) =
        bbPath pathWs (sp - 2) ++
          [((pathWs.getD (3 * (sp - 2)) 0#64).toNat,
            (pathWs.getD (3 * (sp - 2) + 1) 0#64).toInt,
            (pathWs.getD (3 * (sp - 2) + 2) 0#64) != 0#64)] := by
      rw [show sp - 1 = (sp - 2) + 1 by omega, bbPath_succ]
    rcases hstCase with ⟨hs1, hp0, hp1, hp2⟩ | ⟨hs2, hp0, hp1, hp2, hLeft⟩
    · right; left
      rw [hpathStep, hp0, hp1, hp2] at htopOk; exact ⟨hs1, rfl, htagNe, htopOk⟩
    · right; right
      rw [hpathStep, hp0, hp1, hp2] at htopOk
      exact ⟨hs2, rfl, htagNe, RawBbSubtreeOk.split _ _ _ hvtLt hvtInt hLeft htopOk⟩
private theorem bbSynDfsInv_push_left {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    {varTidBv kval lidxBv : BitVec 64}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hspLt : sp < 32)
    (hdiL : dfsIdx.length = 32) (hdsL : dfsSt.length = 32) (hpwL : pathWs.length = 96)
    (hph0 : (dfsSt.getD (sp - 1) 0#64).toNat = 0)
    (htagNe : auxRd32 cert (treeBase + 24 * (dfsIdx.getD (sp - 1) 0#64).toNat) ≠ 0#64)
    (hvtEq : varTidBv.toNat = bbNodeVarTid cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hkvEq : kval.toInt =
      bbNodeKval in0 cert d.prob d.cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hlidxLt : lidxBv.toNat < nNodes)
    (hvtLt : varTidBv.toNat < d.nNodes) (hvtInt : d.nodeSortExt varTidBv.toNat = .int) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      (dfsIdx.set sp lidxBv)
      ((dfsSt.set (sp - 1) 1#64).set sp 0#64)
      (((pathWs.set (3 * depth) varTidBv).set (3 * depth + 1) kval).set (3 * depth + 2) 0#64)
      (sp + 1) (depth + 1) := by
  obtain ⟨_, _, hdir01, _, hpos⟩ := hinv; obtain ⟨hroot0, hbounds, hchain, htop⟩ := hpos hspPos
  have hdepEq : depth = sp - 1 := by
    rcases htop with ⟨_, h⟩ | ⟨h1, _, _, _⟩ | ⟨h2, _, _, _⟩ <;> omega
  let di' := dfsIdx.set sp lidxBv; let ds' := (dfsSt.set (sp - 1) 1#64).set sp 0#64
  let pw' := ((pathWs.set (3 * depth) varTidBv).set (3 * depth + 1) kval).set (3 * depth + 2) 0#64
  have hpSame : ∀ k < sp - 1,
      pw'.getD (3 * k) 0#64 = pathWs.getD (3 * k) 0#64 ∧
      pw'.getD (3 * k + 1) 0#64 = pathWs.getD (3 * k + 1) 0#64 ∧
      pw'.getD (3 * k + 2) 0#64 = pathWs.getD (3 * k + 2) 0#64 := by
    intro k hk; (try dsimp only [pw']); refine ⟨?_, ?_, ?_⟩ <;>
      (rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_ne _ _ _ _ _ (by omega)])
  refine ⟨by omega, by omega, ?_, fun h => by omega, fun _ => ⟨?_, ?_, ?_, Or.inl ⟨?_, by omega⟩⟩⟩
  · intro k hk
    by_cases hke : k = depth
    · subst hke; left; (try dsimp only [pw'])
      exact list_getD_set_eq _ _ _ _ (by simp [hpwL]; omega)
    · rw [(hpSame k (by omega)).2.2]; exact hdir01 k (by omega)
  · (try dsimp only [di']); rw [list_getD_set_ne _ _ _ _ _ (by omega)]; exact hroot0
  · intro j hj
    by_cases hje : j = sp
    · subst hje; (try dsimp only [di', ds'])
      rw [list_getD_set_eq _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp [hdsL]; omega)]
      exact ⟨hlidxLt, by decide⟩
    · (try dsimp only [di', ds'])
      rw [list_getD_set_ne _ _ _ _ _ hje, list_getD_set_ne _ _ _ _ _ hje]
      by_cases hjt : j = sp - 1
      · subst hjt; rw [list_getD_set_eq _ _ _ _ (by omega)]
        exact ⟨(hbounds (sp - 1) (by omega)).1, by decide⟩
      · rw [list_getD_set_ne _ _ _ _ _ hjt]; exact hbounds j (by omega)
  · intro j hj
    by_cases hje : j = sp - 1
    · subst hje; (try dsimp only [di', ds', pw'])
      rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_eq _ _ _ _ (by omega)]
      refine ⟨htagNe, by rwa [← hvtEq], by rwa [← hvtEq], Or.inl ⟨rfl, ?_, ?_, ?_⟩⟩
      · conv => lhs; rw [← hdepEq]
        rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by omega)]
        exact hvtEq
      · conv => lhs; rw [← hdepEq]
        rw [list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by simp [hpwL]; omega)]
        exact hkvEq
      · conv => lhs; rw [← hdepEq]
        exact list_getD_set_eq _ _ _ _ (by simp [hpwL]; omega)
    · have hjLt : j + 1 < sp := by omega
      have hch := hchain j hjLt; dsimp only at hch ⊢
      have hdiJ : di'.getD j 0#64 = dfsIdx.getD j 0#64 := list_getD_set_ne _ _ _ _ _ (by omega)
      have hdsJ : ds'.getD j 0#64 = dfsSt.getD j 0#64 := by
        (try dsimp only [ds'])
        rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
      rcases hpSame j (by omega) with ⟨hp0, hp1, hp2⟩
      rw [hdiJ, hdsJ, hp0, hp1, hp2, bbPath_congr (fun k hk => hpSame k (by omega))]; exact hch
  · (try dsimp only [ds']); rw [show sp + 1 - 1 = sp by omega,
      list_getD_set_eq _ _ _ _ (by simp [hdsL]; omega)]; rfl
private theorem bbSynDfsInv_push_right {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    {varTidBv kval1 ridxBv : BitVec 64}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hspLt : sp < 32)
    (hdiL : dfsIdx.length = 32) (hdsL : dfsSt.length = 32) (hpwL : pathWs.length = 96)
    (hph1 : (dfsSt.getD (sp - 1) 0#64).toNat = 1)
    (htagNe : auxRd32 cert (treeBase + 24 * (dfsIdx.getD (sp - 1) 0#64).toNat) ≠ 0#64)
    (hvtEq : varTidBv.toNat = bbNodeVarTid cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hkv1Eq : kval1.toInt =
      bbNodeKval in0 cert d.prob d.cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat + 1)
    (hridxLt : ridxBv.toNat < nNodes)
    (hvtLt : varTidBv.toNat < d.nNodes) (hvtInt : d.nodeSortExt varTidBv.toNat = .int) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      (dfsIdx.set sp ridxBv)
      ((dfsSt.set (sp - 1) 2#64).set sp 0#64)
      (((pathWs.set (3 * (depth - 1)) varTidBv).set (3 * (depth - 1) + 1) kval1).set
        (3 * (depth - 1) + 2) 1#64)
      (sp + 1) depth := by
  obtain ⟨_, _, hdir01, _, hpos⟩ := hinv; obtain ⟨hroot0, hbounds, hchain, htop⟩ := hpos hspPos
  have ⟨hdepEq, hLeft⟩ : depth = sp ∧
      RawBbSubtreeOk d premTerms concl
        (bbPath pathWs (sp - 1) ++
          [(bbNodeVarTid cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat,
            bbNodeKval in0 cert d.prob d.cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat,
            false)]) := by
    rcases htop with ⟨h0, _⟩ | ⟨_, hd, _, hL⟩ | ⟨h2, _, _, _⟩
    · omega
    · exact ⟨hd, hL⟩
    · omega
  let di' := dfsIdx.set sp ridxBv; let ds' := (dfsSt.set (sp - 1) 2#64).set sp 0#64
  let pw' := ((pathWs.set (3 * (depth - 1)) varTidBv).set (3 * (depth - 1) + 1) kval1).set
    (3 * (depth - 1) + 2) 1#64
  have hpSame : ∀ k < sp - 1,
      pw'.getD (3 * k) 0#64 = pathWs.getD (3 * k) 0#64 ∧
      pw'.getD (3 * k + 1) 0#64 = pathWs.getD (3 * k + 1) 0#64 ∧
      pw'.getD (3 * k + 2) 0#64 = pathWs.getD (3 * k + 2) 0#64 := by
    intro k hk; (try dsimp only [pw']); refine ⟨?_, ?_, ?_⟩ <;>
      (rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_ne _ _ _ _ _ (by omega)])
  refine ⟨by omega, by omega, ?_, fun h => by omega, fun _ => ⟨?_, ?_, ?_, Or.inl ⟨?_, by omega⟩⟩⟩
  · intro k hk
    by_cases hke : k = depth - 1
    · subst hke; right; (try dsimp only [pw'])
      exact list_getD_set_eq _ _ _ _ (by simp [hpwL]; omega)
    · rw [(hpSame k (by omega)).2.2]; exact hdir01 k (by omega)
  · (try dsimp only [di']); rw [list_getD_set_ne _ _ _ _ _ (by omega)]; exact hroot0
  · intro j hj
    by_cases hje : j = sp
    · subst hje; (try dsimp only [di', ds'])
      rw [list_getD_set_eq _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp [hdsL]; omega)]
      exact ⟨hridxLt, by decide⟩
    · (try dsimp only [di', ds'])
      rw [list_getD_set_ne _ _ _ _ _ hje, list_getD_set_ne _ _ _ _ _ hje]
      by_cases hjt : j = sp - 1
      · subst hjt; rw [list_getD_set_eq _ _ _ _ (by omega)]
        exact ⟨(hbounds (sp - 1) (by omega)).1, by decide⟩
      · rw [list_getD_set_ne _ _ _ _ _ hjt]; exact hbounds j (by omega)
  · intro j hj
    by_cases hje : j = sp - 1
    · subst hje; (try dsimp only [di', ds', pw'])
      rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_eq _ _ _ _ (by omega), hdepEq]
      refine ⟨htagNe, by rwa [← hvtEq], by rwa [← hvtEq], Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
      · rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by omega)]; exact hvtEq
      · rw [list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by simp [hpwL]; omega)]; exact hkv1Eq
      · exact list_getD_set_eq _ _ _ _ (by simp [hpwL]; omega)
      · have hpwEq : (((pathWs.set (3 * (sp - 1)) varTidBv).set (3 * (sp - 1) + 1) kval1).set
            (3 * (sp - 1) + 2) 1#64) = pw' := by (try dsimp only [pw']); rw [hdepEq]
        rw [hpwEq, bbPath_congr (fun k hk => hpSame k (by omega))]; exact hLeft
    · have hjLt : j + 1 < sp := by omega
      have hch := hchain j hjLt; dsimp only at hch ⊢
      have hdiJ : di'.getD j 0#64 = dfsIdx.getD j 0#64 := list_getD_set_ne _ _ _ _ _ (by omega)
      have hdsJ : ds'.getD j 0#64 = dfsSt.getD j 0#64 := by
        (try dsimp only [ds'])
        rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
      rcases hpSame j (by omega) with ⟨hp0, hp1, hp2⟩
      rw [hdiJ, hdsJ, hp0, hp1, hp2, bbPath_congr (fun k hk => hpSame k (by omega))]; exact hch
  · (try dsimp only [ds']); rw [show sp + 1 - 1 = sp by omega,
      list_getD_set_eq _ _ _ _ (by simp [hdsL]; omega)]; rfl
private theorem bb_kval_props {in0 cert : List UInt8} {p : Prob} {c : Cert}
    {treeBase idx : Nat} {mag sgn kval : BitVec 64}
    (hmagLt : mag.toNat < 0x10000000000000)
    (hmagEq : mag =
      if (auxRd32 cert (treeBase + 24 * idx + 8)).toNat < p.header.nLit.toNat then
        u64AtByteOff in0 p.header.layout.litOff (auxRd32 cert (treeBase + 24 * idx + 8)).toNat
      else
        u64AtByteOff cert c.header.layout.litXOff
          ((auxRd32 cert (treeBase + 24 * idx + 8)).toNat - p.header.nLit.toNat))
    (hsgnEq : sgn = auxRd32 cert (treeBase + 24 * idx + 12))
    (hkval : kval = if sgn = 0#64 then mag else -mag) :
    kval.toInt = bbNodeKval in0 cert p c treeBase idx ∧
    (kval + (1 : BitVec 64)).toInt = bbNodeKval in0 cert p c treeBase idx + 1 := by
  have hmagInt : mag.toInt = (mag.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hnegInt : (-mag).toInt = -(mag.toNat : Int) := by
    rw [BitVec.toInt_neg, hmagInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hkeq : kval.toInt = bbNodeKval in0 cert p c treeBase idx := by
    unfold bbNodeKval; dsimp only; rw [← hmagEq, ← hsgnEq, hkval]
    by_cases h0 : sgn = 0#64 <;> simp [h0, hmagInt, hnegInt]
  refine ⟨hkeq, ?_⟩
  have hbnd : -0x10000000000000 ≤ kval.toInt ∧ kval.toInt < 0x10000000000000 := by
    by_cases h0 : sgn = 0#64 <;> simp only [h0, ↓reduceIte] at hkval <;> rw [hkval]
    · rw [hmagInt]; omega
    · rw [hnegInt]; omega
  change (kval + 1#64).toInt = _
  rw [BitVec.toInt_add, show (1#64 : BitVec 64).toInt = 1 from rfl, hkeq]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
private theorem bv64_align8_add_shl2_bb {off : Nat} (n : BitVec 32) (hoff : off < 2 ^ 44) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
      ~~~(7 : BitVec 64) = BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  have hn := n.isLt
  have hsh : BitVec.setWidth 64 n <<< (2 : BitVec 64) = BitVec.ofNat 64 (4 * n.toNat) :=
    bv32_sw64_shl2_eq n
  rw [hsh]
  have hsum : (BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * n.toNat)).toNat = off + 4 * n.toNat := by
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnot7 : (~~~(7 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
  change ((BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * n.toNat)) + 7#64) &&& ~~~(7 : BitVec 64) = _
  rw [hnot7, bv64_align8_eq (by rw [hsum]; omega), hsum]
private theorem bb_lit_bases_eq {in0 cert : List UInt8}
    (hpf : RawProbFramed in0) (hcf : RawCertFramed cert) :
    let ph := probHdrAt in0; let ch := certHdrAt cert
    let pPool : BitVec 64 :=
      (64 : BitVec 64) + (((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms) +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : BitVec 64))
    let cPool : BitVec 64 :=
      (64 : BitVec 64) + (((BitVec.setWidth 64 ch.n_sorts_x + BitVec.setWidth 64 ch.n_syms_x) +
        BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : BitVec 64))
    (((pPool + (BitVec.setWidth 64 ph.n_pool <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
      ~~~(7 : BitVec 64)) = BitVec.ofNat 64 ph.toWire.layout.litOff ∧
    (((cPool + (BitVec.setWidth 64 ch.n_pool_x <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
      ~~~(7 : BitVec 64)) = BitVec.ofNat 64 ch.toWire.layout.litXOff := by
  dsimp only; have hpb := probLayout_bounds hpf; dsimp only at hpb
  have hcb := certLayout_bounds hcf; dsimp only at hcb; have h1 : (64 : BitVec 64) +
      (((BitVec.setWidth 64 (probHdrAt in0).n_sorts + BitVec.setWidth 64 (probHdrAt in0).n_syms) +
        BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<< (4 : BitVec 64)) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff := by
    rw [hpb.2.2.2.1]; exact bv64_hdr_off3_eq _ _ _
  have h2 : (64 : BitVec 64) +
      (((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
         BitVec.setWidth 64 (certHdrAt cert).n_syms_x) +
        BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<< (4 : BitVec 64)) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff := by
    rw [hcb.2.2.2.1]; exact bv64_hdr_off3_eq _ _ _
  have hpBnd : (probHdrAt in0).toWire.layout.poolOff < 2 ^ 38 := by
    have : (probHdrAt in0).toWire.nSorts.toNat < 2 ^ 32 := (probHdrAt in0).n_sorts.isLt
    have : (probHdrAt in0).toWire.nSyms.toNat < 2 ^ 32 := (probHdrAt in0).n_syms.isLt
    have : (probHdrAt in0).toWire.nNodes.toNat < 2 ^ 32 := (probHdrAt in0).n_nodes.isLt; omega
  have hcBnd : (certHdrAt cert).toWire.layout.poolXOff < 2 ^ 38 := by
    have : (certHdrAt cert).toWire.nSortsX.toNat < 2 ^ 32 := (certHdrAt cert).n_sorts_x.isLt
    have : (certHdrAt cert).toWire.nSymsX.toNat < 2 ^ 32 := (certHdrAt cert).n_syms_x.isLt
    have : (certHdrAt cert).toWire.nNodesX.toNat < 2 ^ 32 := (certHdrAt cert).n_nodes_x.isLt; omega
  rw [h1, h2, bv64_align8_add_shl2_bb _ (by omega), bv64_align8_add_shl2_bb _ (by omega),
    hpb.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.1]
  exact ⟨rfl, rfl⟩
private abbrev BbDfsLoopMem (in0Ptr certPtr workPtr baseW : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff remScr : Nat) (factWs : List (BitVec 32))
    (Fbb : Mem 64 → Prop) (di ds pw : List (BitVec 64)) (ml : Mem 64) : Prop :=
  di.length = 32 ∧ ds.length = 32 ∧ pw.length = 96 ∧
  (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
    array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
    array (t := i64) (baseW + 512#64) pw ⋆
    region (baseW + 1280#64) (remScr - 1280) ⋆ Fbb) ml
private theorem bb_subwork_carve {in0Ptr certPtr workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (_hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hge2048 : 2048 ≤ workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        ws ⋆ F) m) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let remScr := workLen.toNat - wl.scratchOff
    let baseW := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (di ds pw : List (BitVec 64)) (Fbb : Mem 64 → Prop),
      BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
        wl.factOff remScr ws.fact Fbb di ds pw m ∧
      ∀ (di' ds' pw' : List (BitVec 64)) (m' : Mem 64),
        BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
          wl.factOff remScr ws.fact Fbb di' ds' pw' m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m' := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; have hrem2048 : 2048 ≤ remScr := hge2048
  have hrem64 : remScr ≤ 2 ^ 64 := by dsimp only [remScr]; omega
  let baseW := workPtr + BitVec.ofNat 64 wl.scratchOff; have hmU := hm
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hmU
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hmU
  rw [sep_emp] at hmU; let Fbb : Mem 64 → Prop :=
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F
  have h1 : (region baseW remScr ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m := by
    dsimp only [baseW, remScr, wl, Fbb]; framecalc using hmU
  obtain ⟨di, hdiL, h2⟩ := region_carve_array64_frame (cnt := 32) (by omega) (by omega) h1
  rw [array64_eq_array] at h2; have h2' : (region (baseW + 256#64) (remScr - 256) ⋆
      (array (t := i64) baseW di ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
       bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m := by
    framecalc using h2
  obtain ⟨ds, hdsL, h3⟩ := region_carve_array64_frame (cnt := 32) (by omega) (by omega) h2'
  have hp512 : baseW + 256#64 + BitVec.ofNat 64 (8 * 32) = baseW + 512#64 :=
    ptr_add_ofNat_assoc baseW 256 256
  rw [hp512, show remScr - 256 - 8 * 32 = remScr - 512 by omega, array64_eq_array] at h3
  have h3' : (region (baseW + 512#64) (remScr - 512) ⋆
      (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m := by
    framecalc using h3
  obtain ⟨pw, hpwL, h4⟩ := region_carve_array64_frame (cnt := 96) (by omega) (by omega) h3'
  have hp1280 : baseW + 512#64 + BitVec.ofNat 64 (8 * 96) = baseW + 1280#64 :=
    ptr_add_ofNat_assoc baseW 512 768
  rw [hp1280, show remScr - 512 - 8 * 96 = remScr - 1280 by omega, array64_eq_array] at h4
  refine ⟨di, ds, pw, Fbb, ⟨hdiL, hdsL, hpwL, by framecalc using h4⟩,
    fun di' ds' pw' m' ⟨hdi'L, hds'L, hpw'L, hm'⟩ => ?_⟩
  have ha : (array64 baseW di' ⋆ (array64 (baseW + 256#64) ds' ⋆ (array64 (baseW + 512#64) pw' ⋆
      (region (baseW + 1280#64) (remScr - 1280) ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
       bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)))) m' := by
    simp only [array64_eq_array]; framecalc using hm'
  have hb := sep_mono (fun _ h => array64_to_region_len hdi'L (by decide) h) ha
  change (region baseW 256 ⋆ _) m' at hb
  have hc : (array64 (baseW + 256#64) ds' ⋆ (region baseW 256 ⋆
      (array64 (baseW + 512#64) pw' ⋆ (region (baseW + 1280#64) (remScr - 1280) ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)))) m' := by
    framecalc using hb
  have hd := sep_mono (fun _ h => array64_to_region_len hds'L (by decide) h) hc
  change (region (baseW + 256#64) 256 ⋆ _) m' at hd
  have he : (array64 (baseW + 512#64) pw' ⋆ (region baseW 256 ⋆ region (baseW + 256#64) 256 ⋆
      region (baseW + 1280#64) (remScr - 1280) ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m' := by
    framecalc using hd
  have hf := sep_mono (fun _ h => array64_to_region_len hpw'L (by decide) h) he
  change (region (baseW + 512#64) 768 ⋆ _) m' at hf
  have hg : (((region baseW 256 ⋆ region (baseW + 256#64) 256) ⋆ region (baseW + 512#64) 768) ⋆
      region (baseW + 1280#64) (remScr - 1280) ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb) m' := by
    framecalc using hf
  rw [region_merge_of_sum rfl (show 256 + 256 = 512 from rfl) (by decide),
    region_merge_of_sum rfl (show 512 + 768 = 1280 from rfl) (by decide)] at hg
  have hh : ((region baseW 1280 ⋆ region (baseW + 1280#64) (remScr - 1280)) ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m' := by
    framecalc using hg
  rw [region_merge_of_sum rfl (by omega : 1280 + (remScr - 1280) = remScr) (by omega)] at hh
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL]
  rw [sep_emp]; dsimp only [Fbb, baseW, remScr] at hh; framecalc using hh
private theorem sep_pick_ic4 {P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4) m) : ∃ R, (P1 ⋆ P2 ⋆ R) m := ⟨P3 ⋆ P4, by framecalc using h⟩
private theorem sep_pick_cert3 {P1 P2 P3 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3) m) : ∃ R, (P2 ⋆ R) m := ⟨P1 ⋆ P3, by framecalc using h⟩
private theorem sep_pick_in03 {P1 P2 P3 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3) m) : ∃ R, (P1 ⋆ R) m := ⟨P2 ⋆ P3, by framecalc using h⟩
private theorem sep_pick_mid4 {P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ (P3 ⋆ P4) ⋆ P5) m) : ∃ R, (P3 ⋆ R) m :=
  ⟨P4 ⋆ P5 ⋆ P1 ⋆ P2, by framecalc using h⟩
private theorem sep_dfs_arr3 {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    (P5 ⋆ P6 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P8 ⋆ P9)) m := by framecalc using h
private theorem sep_dfs_arr3_back {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P5 ⋆ P6 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P8 ⋆ P9)) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m := by framecalc using h
private theorem sep_dfs_leaf {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ (P5 ⋆ P6 ⋆ P9)) m := by framecalc using h
private theorem sep_dfs_leaf_back {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ (P5 ⋆ P6 ⋆ P9)) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m := by framecalc using h
private theorem sep_dfs_cert {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) : ∃ R, (P2 ⋆ R) m :=
  ⟨P1 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9, by framecalc using h⟩
private theorem sep_dfs_in0 {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) : ∃ R, (P1 ⋆ R) m :=
  ⟨P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9, by framecalc using h⟩
private theorem sep_dfs_st {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) : ∃ R, (P3 ⋆ R) m :=
  ⟨P1 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9, by framecalc using h⟩
private theorem sep_dfs_bufs {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {m : Mem 64}
    (h1 : P1 = bytes in0Ptr in0) (h2 : P2 = bytes certPtr cert)
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    ∃ R, (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
  subst h1 h2; unfold cpcBufs; simp only [↓reduceIte]
  exact ⟨P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9, by framecalc using h⟩
private theorem wp_load_arr64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {ptr : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m)
    (hi : idx < xs.length) (_hfit : 8 * xs.length ≤ 2 ^ 64)
    (hptr : ptr.val = base + BitVec.ofNat 64 (8 * idx)) (hk : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (.load i64 ptr k) m := by
  have hm1 := hm; rw [← array64_eq_array, array64_split base xs (Nat.le_of_lt hi)] at hm1
  cases hdrop : xs.drop idx with
  | nil =>
    have : (xs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at this; omega
  | cons v tail =>
    have hget : xs.getD idx 0#64 = v := by
      have h0 : (xs.drop idx)[0]? = some v := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0; rw [List.getD_eq_getElem?_getD, h0]; rfl
    rw [hdrop, array64_cons] at hm1
    have hmCell : (bytes (base + BitVec.ofNat 64 (8 * idx)) (Int.toBytes 8 v.toInt) ⋆
        (array64 base (xs.take idx) ⋆ array64 (base + BitVec.ofNat 64 (8 * idx) + 8#64) tail ⋆ R))
        m := by framecalc using hm1
    refine wp_load_bytes_zero rfl (by decide) hmCell hptr
      (by rw [Int.toBytes_length]; decide) (by rw [Int.toBytes_length]; decide)
      (List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl 8)) ?_
    rwa [← hget]
private theorem list_set_eq_take_cons_tail :
    ∀ (xs : List (BitVec 64)) (idx : Nat) (v0 v : BitVec 64) (tail : List (BitVec 64)),
      xs.drop idx = v0 :: tail → xs.set idx v = xs.take idx ++ v :: tail
  | [], _, _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _, h => by simp at h; rw [← h.2]; rfl
  | x :: xs, i + 1, v0, v, tail, h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_eq_take_cons_tail xs i v0 v tail h)
private theorem wp_store_arr64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val : Arg Val i64} {ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m) (hi : idx < xs.length)
    (hval : val.val = w) (hptr : ptr.val = base + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) base (xs.set idx w) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m := by
  have hm1 := hm; rw [← array64_eq_array, array64_split base xs (Nat.le_of_lt hi)] at hm1
  cases hdrop : xs.drop idx with
  | nil =>
    have : (xs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at this; omega
  | cons v tail =>
    rw [hdrop, array64_cons] at hm1
    have hmCell : (bytes (base + BitVec.ofNat 64 (8 * idx)) (Int.toBytes 8 v.toInt) ⋆
        (array64 base (xs.take idx) ⋆ array64 (base + BitVec.ofNat 64 (8 * idx) + 8#64) tail ⋆ R))
        m := by framecalc using hm1
    refine wp_store_bytes_zero rfl rfl (by decide) hmCell hptr
      (by rw [Int.toBytes_length]; decide) (by rw [Int.toBytes_length]; decide)
      (by rw [List.drop_eq_nil_of_le (by rw [Int.toBytes_length]; exact Nat.le_refl 8),
        List.append_nil]) fun m' hm' => hcont m' ?_
    have htkL : (xs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hi)
    rw [← array64_eq_array, list_set_eq_take_cons_tail xs idx v w tail hdrop,
      array64_append, htkL, array64_cons, ← hval]; framecalc using hm'
private theorem cpc_bb_active_ctx_props
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
    let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
    let ph := probHdrAt in0; let ch := certHdrAt cert
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    RawProbFramed in0 ∧ in0Ptr.toNat + in0.length < 2 ^ 64 ∧
    RawCertFramed cert ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
    p.header = ph.toWire ∧ c.header = ch.toWire ∧ totNodes < 2 ^ 32 ∧ d.nNodes = totNodes ∧
    p.header.layout.litOff + 8 * p.header.nLit.toNat ≤ in0.length ∧
    c.header.layout.litXOff + 8 * c.header.nLitX.toNat ≤ cert.length ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    stepOff % 4 = 0 ∧ stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    s.header.opc = UInt16.ofNat (sh.opc_flags &&& 0xFFFF#32).toNat ∧
    ((sh.opc_flags >>> 16) = 0#32 ↔ s.header.flags = 0) ∧
    sh.n_prem = s.header.nPrem.toBitVec ∧ sh.n_arg = s.header.nArg.toBitVec ∧
    stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧
    ws.state.work_len = workLen ∧ ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff ∧
    ws.state.total_nodes = BitVec.ofNat 32 totNodes ∧
    (BitVec.setWidth 64 ch.aux_bytes).toNat = c.header.auxBytes.toNat ∧
    (∀ nid, nid < totNodes →
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      (rawNodeSpack in0 cert nid = 0x0000000100000000#64 → d.nodeSortExt nid = .int)) := by
  dsimp only
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, hcStepsSz,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdagCopy := hctx.1
  unfold RawDagFramed at hdagCopy; dsimp only at hdagCopy; simp only [↓reduceIte] at hdagCopy
  rcases hdagCopy with ⟨hpf, hin0Fit, hcf, hcertFit, _, _, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotNBnd
  have hpb := probLayout_bounds hpf; dsimp only at hpb; rw [← hpHdr] at hpb
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hcHdr] at hcb
  have hstepLtA : stepIdx < c.steps.size := by omega
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hget : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hget, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdrop] at hposEnc; rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEnc with
    ⟨_, _, _, _, hstep4, hstepBnd, hnextLe, hhdrMatch, _, _, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨hopcEq, _, hflIff, _, hshNPrem, hshNArg⟩
  have hdN : ({ prob := p, cert := c } : DagView).nNodes =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    unfold DagView.nNodes; dsimp only; omega
  refine ⟨hctx, hpf, hin0Fit, hcf, hcertFit, hworkFit, hwlLe, hpHdr, hcHdr,
    Nat.lt_trans htotNBnd (by decide), hdN,
    by omega, by omega, by omega, hstep4, hstepBnd, hnextLe, hopcEq, hflIff,
    by rw [hshNPrem], by rw [hshNArg],
    by rw [hstepPtr]; congr 1; congr 1; omega,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    by have : (certHdrAt cert).toWire.auxBytes.toNat = (certHdrAt cert).aux_bytes.toNat := rfl
       rw [bv32_setWidth64_toNat, ← this, ← hcHdr],
    fun nid hnid => ?_⟩
  have hnidSz : nid < allNodes.size := by rw [haNodesSz, hdN]; exact hnid
  rcases hnodePack nid hnidSz with ⟨hsidBnd, _, hspM⟩; exact ⟨hsidBnd, hspM.2.1.mp⟩
private theorem sep_arr3_di {P1 P2 P3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ R) m) : (P1 ⋆ (P2 ⋆ P3 ⋆ R)) m := by framecalc using h
private theorem sep_arr3_di_back {P1 P2 P3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ (P2 ⋆ P3 ⋆ R)) m) : (P1 ⋆ P2 ⋆ P3 ⋆ R) m := by framecalc using h
private theorem sep_arr3_ds {P1 P2 P3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ R) m) : (P2 ⋆ (P1 ⋆ P3 ⋆ R)) m := by framecalc using h
private theorem sep_arr3_ds_back {P1 P2 P3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ (P1 ⋆ P3 ⋆ R)) m) : (P1 ⋆ P2 ⋆ P3 ⋆ R) m := by framecalc using h
private theorem sep_arr3_pw {P1 P2 P3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ R) m) : (P3 ⋆ (P1 ⋆ P2 ⋆ R)) m := by framecalc using h
private theorem sep_arr3_pw_back {P1 P2 P3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P3 ⋆ (P1 ⋆ P2 ⋆ R)) m) : (P1 ⋆ P2 ⋆ P3 ⋆ R) m := by framecalc using h
private theorem wp_store_di {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {baseW : BitVec 64} {di ds pw : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m)
    (hi : idx < di.length) (hval : val.val = w)
    (hptr : ptr.val = baseW + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) baseW (di.set idx w) ⋆
      array (t := i64) (baseW + 256#64) ds ⋆ array (t := i64) (baseW + 512#64) pw ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m :=
  wp_store_arr64_at (sep_arr3_di hm) hi hval hptr fun m' hm' => hcont m' (sep_arr3_di_back hm')
private theorem wp_store_ds {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {baseW : BitVec 64} {di ds pw : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m)
    (hi : idx < ds.length) (hval : val.val = w)
    (hptr : ptr.val = (baseW + 256#64) + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) baseW di ⋆
      array (t := i64) (baseW + 256#64) (ds.set idx w) ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m :=
  wp_store_arr64_at (sep_arr3_ds hm) hi hval hptr fun m' hm' => hcont m' (sep_arr3_ds_back hm')
private theorem wp_store_pw {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {baseW : BitVec 64} {di ds pw : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m)
    (hi : idx < pw.length) (hval : val.val = w)
    (hptr : ptr.val = (baseW + 512#64) + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) (pw.set idx w) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m :=
  wp_store_arr64_at (sep_arr3_pw hm) hi hval hptr fun m' hm' => hcont m' (sep_arr3_pw_back hm')
private theorem bb_slot_mul8_eqs (baseW spBv dBv : BitVec 64)
    (hspPos : 0 < spBv.toNat) (hspLt : spBv.toNat < 32) (_hdLt : dBv.toNat < 32) :
    (baseW + 256#64) + (spBv - (1 : Val i64)) * (8 : Val i64) =
      (baseW + 256#64) + BitVec.ofNat 64 (8 * (spBv.toNat - 1)) ∧
    baseW + spBv * (8 : Val i64) = baseW + BitVec.ofNat 64 (8 * spBv.toNat) ∧
    (baseW + 256#64) + spBv * (8 : Val i64) =
      (baseW + 256#64) + BitVec.ofNat 64 (8 * spBv.toNat) ∧
    (baseW + 512#64) + (dBv * (3 : Val i64)) * (8 : Val i64) =
      (baseW + 512#64) + BitVec.ofNat 64 (8 * (3 * dBv.toNat)) ∧
    (baseW + 512#64) + (dBv * (3 : Val i64) + (1 : Val i64)) * (8 : Val i64) =
      (baseW + 512#64) + BitVec.ofNat 64 (8 * (3 * dBv.toNat + 1)) ∧
    (baseW + 512#64) + (dBv * (3 : Val i64) + (2 : Val i64)) * (8 : Val i64) =
      (baseW + 512#64) + BitVec.ofNat 64 (8 * (3 * dBv.toNat + 2)) := by
  have hs1 : (spBv - (1 : Val i64)).toNat = spBv.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ spBv.toNat; omega))]; rfl
  refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, hs1, BitVec.toNat_ofNat,
      show (8 : Val i64).toNat = 8 from rfl, show (3 : Val i64).toNat = 3 from rfl,
      show (1 : Val i64).toNat = 1 from rfl, show (2 : Val i64).toNat = 2 from rfl]
    omega
private theorem cpc_bb_lit_and_scratch_props {in0Ptr certPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert}
    (hpf : RawProbFramed in0) (hcf : RawCertFramed cert)
    (hpHdr : p.header = (probHdrAt in0).toWire) (hcHdr : c.header = (certHdrAt cert).toWire)
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hsw2048B :
      ((((workLen - BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) >>> (3 : BitVec 64)) <<<
        (3 : BitVec 64))).ult (2048 : BitVec 64) = false) :
    let ph := probHdrAt in0; let ch := certHdrAt cert
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    2048 ≤ workLen.toNat - wl.scratchOff ∧ in0Ptr +
      (((((64 : BitVec 64) + (((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms) +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : BitVec 64))) +
        (BitVec.setWidth 64 ph.n_pool <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
        ~~~(7 : BitVec 64)) = in0Ptr + BitVec.ofNat 64 p.header.layout.litOff ∧
    certPtr +
      (((((64 : BitVec 64) + (((BitVec.setWidth 64 ch.n_sorts_x + BitVec.setWidth 64 ch.n_syms_x) +
        BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : BitVec 64))) +
        (BitVec.setWidth 64 ch.n_pool_x <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
        ~~~(7 : BitVec 64)) = certPtr + BitVec.ofNat 64 c.header.layout.litXOff ∧
    (BitVec.setWidth 64 ph.n_lit).toNat = p.header.nLit.toNat ∧
    (BitVec.setWidth 64 ph.n_lit + BitVec.setWidth 64 ch.n_lit_x).toNat =
      p.header.nLit.toNat + c.header.nLitX.toNat := by
  dsimp only; have h1 := le_of_bv_ult_false hsw2048B
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrLe := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrLt64 : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hscrLe workLen.isLt
  have hsubN : (workLen - BitVec.ofNat 64
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff).toNat =
      workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLe)), bv64_ofNat_toNat_of_lt hscrLt64]
  change 2048 ≤ (((workLen - BitVec.ofNat 64 _) >>> (3 : Nat)) <<< (3 : Nat)).toNat at h1
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at h1
  rcases bb_lit_bases_eq hpf hcf with ⟨hpLitBv, hcLitBv⟩
  have hpNL : (BitVec.setWidth 64 (probHdrAt in0).n_lit).toNat = p.header.nLit.toNat := by
    have : (probHdrAt in0).toWire.nLit.toNat = (probHdrAt in0).n_lit.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hpHdr]
  have hcNL : (BitVec.setWidth 64 (certHdrAt cert).n_lit_x).toNat = c.header.nLitX.toNat := by
    have : (certHdrAt cert).toWire.nLitX.toNat = (certHdrAt cert).n_lit_x.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hcHdr]
  have : p.header.nLit.toNat < 2 ^ 32 := p.header.nLit.toBitVec.isLt
  have : c.header.nLitX.toNat < 2 ^ 32 := c.header.nLitX.toBitVec.isLt
  exact ⟨by omega, by rw [hpLitBv, ← hpHdr], by rw [hcLitBv, ← hcHdr], hpNL,
    by rw [BitVec.toNat_add, hpNL, hcNL, Nat.mod_eq_of_lt (by omega)]⟩
private theorem cpc_bb_tree_bounds {certPtr : BitVec 64} {cert : List UInt8}
    {auxOff auxBytes treeOffN nNodesN rootIdxN : Nat} {auxBytesBv : BitVec 64}
    (_hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (_hauxFit : auxOff + auxBytes ≤ cert.length) (hauxBv : auxBytesBv.toNat = auxBytes)
    (hto32 : treeOffN < 2 ^ 32) (hnn32 : nNodesN < 2 ^ 32) (hri32 : rootIdxN < 2 ^ 32)
    (hnnMaxB : (0x04000000 : BitVec 64).ult (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)) = false)
    (hriLtB : (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)).ule
      (BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)) = false)
    (htoLeB : auxBytesBv.ult (BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)) = false)
    (htreeLenB : (auxBytesBv - BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)).ult
      (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN) * (24 : BitVec 64)) = false) :
    let toBv := BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)
    let nnBv := BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)
    let riBv := BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)
    toBv.toNat = treeOffN ∧ nnBv.toNat = nNodesN ∧ riBv.toNat = rootIdxN ∧
    nNodesN ≤ 0x04000000 ∧ rootIdxN < nNodesN ∧
    treeOffN ≤ auxBytes ∧ 24 * nNodesN ≤ auxBytes - treeOffN ∧
    certPtr + BitVec.ofNat 64 auxOff + toBv = certPtr + BitVec.ofNat 64 (auxOff + treeOffN) := by
  dsimp only
  have h1 : (BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)).toNat = treeOffN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hto32]
  have h2 : (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)).toNat = nNodesN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnn32]
  have h3 : (BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)).toNat = rootIdxN := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hri32]
  have hnM : nNodesN ≤ 0x04000000 := by
    have h := le_of_bv_ult_false hnnMaxB; change _ ≤ 0x04000000 at h; rwa [h2] at h
  have hri : rootIdxN < nNodesN := by
    have h := lt_of_bv_ule_false hriLtB; rwa [h3, h2] at h
  have hto : treeOffN ≤ auxBytes := by
    have h := le_of_bv_ult_false htoLeB; rwa [hauxBv, h1] at h
  have htL : 24 * nNodesN ≤ auxBytes - treeOffN := by
    have h := bv64_sub_le_of_ult_false (by rw [h1, hauxBv]; exact hto) htreeLenB
    have hm24 : (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN) * (24 : BitVec 64)).toNat =
        24 * nNodesN := by
      rw [BitVec.toNat_mul, h2, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rwa [hm24, hauxBv, h1] at h
  refine ⟨h1, h2, h3, hnM, hri, hto, htL, ?_⟩
  rw [show BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN) = BitVec.ofNat 64 treeOffN by
    apply BitVec.eq_of_toNat_eq; rw [h1, bv64_ofNat_toNat_of_lt (by omega)]]
  exact ptr_add_ofNat_assoc certPtr auxOff treeOffN
public theorem cpc_check_sub_lia_bb_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hLeaf : Γ.Has "cpc_check_bb_leaf" cpcCheckBbLeafSpec) :
    ∀ xs m Q X, cpcCheckSubLiaBbSpec xs m Q X →
      Func.wp Γ cpc_check_sub_lia_bb_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
     in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
     ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ph := probHdrAt in0; let ch := certHdrAt cert
  have herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)
      m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  rcases cpc_bb_active_ctx_props hstepPtr hact with
    ⟨hctx, hpf, hin0Fit, hcf, hcertFit, hworkFit, hwlLe, hpHdr, hcHdr,
     htotN32, hdNodesEq, hpLitEnd, hcLitEnd, hauxFit, hstep4, hstepBnd, hnextLe,
     hopcEq, hflIff, hshNPremBv, hshNArgBv, hstepPtrW,
     hstIn0, hstCert, hstWorkLen, hstScrOff, hstTotN, hauxBytesBvN, hnodeInt⟩
  obtain ⟨Ric, hmIC⟩ := sep_pick_ic4 hm; obtain ⟨Rcert, hmCert⟩ := sep_pick_cert3 hmIC
  obtain ⟨Rin0, hmIn0⟩ := sep_pick_in03 hmIC
  have hmPh := bytes_focus_probHdr hpf.1 (by omega) hmIn0
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos)
    (by (try dsimp only [stepOff] at *); omega) (by (try dsimp only [stepOff] at *); omega) hmCert
  rw [← hstepPtr] at hmSh0
  obtain ⟨Rst, hmSt⟩ : ∃ Rst, (bytes workPtr ws.state.toBytes ⋆ Rst) m := by
    have hmWs := hm; focus_slice .state at hmWs; (try dsimp only [Ws.Store.get] at hmWs)
    exact sep_pick_mid4 hmWs
  unfold Func.wp cpc_check_sub_lia_bb_body
  (try c0_hstraight); step_st_bb hmSt; (try c0_hstraight); step_st_bb hmSt; rw [hstIn0, hstCert]
  sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; rw [← hcHdr]
  (try c0_hstraight); step_ch_bb ch hmCh; iterate 4 ((try c0_hstraight); step_sh_bb sh hmSh0)
  rw [hshNPremBv, hshNArgBv]
  guard_ret0 herr0M hopcB; guard_ret0 herr0M hflB; guard_ret0 herr0M hnaB
  have hopcOk : s.header.opc = StepOp.subLia.toUInt16 := by
    have h1 : (sh.opc_flags &&& 0xFFFF#32) = 0x0087#32 := eq_of_bne_false hopcB
    dsimp only [sh, stepOff] at hopcEq h1; rw [hopcEq, h1]; rfl
  have hflOk : s.header.flags = 0 := hflIff.mp (eq_of_bne_false hflB)
  have hnaEq3 : s.header.nArg.toNat = 3 := congrArg BitVec.toNat (eq_of_bne_false hnaB)
  have haidx0 : ((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat =
      4 + s.header.nPrem.toNat := by
    have : s.header.nPrem.toBitVec.toNat < 2 ^ 32 := s.header.nPrem.toBitVec.isLt
    change (4#64 + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have haidxK : ∀ (j : Nat) (jv : Val i64), jv.toNat = j → j ≤ 2 →
      (((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec) + jv).toNat =
        4 + s.header.nPrem.toNat + j := fun j jv hjv _ => by
    have : s.header.nPrem.toBitVec.toNat < 2 ^ 32 := s.header.nPrem.toBitVec.isLt
    rw [BitVec.toNat_add, haidx0, hjv, Nat.mod_eq_of_lt (by omega)]
  srefine wp_call_rd_u32 hRd32 hstepPtrW haidx0 hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  srefine wp_call_rd_u32 hRd32 hstepPtrW (haidxK 1 _ rfl (by decide)) hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  srefine wp_call_rd_u32 hRd32 hstepPtrW (haidxK 2 _ rfl (by decide)) hcertFit
    (by (try dsimp only [stepOff] at *); omega) hmCert ?_
  let baseArgW := stepOff / 4 + pos + 4 + s.header.nPrem.toNat
  generalize htoDef : u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat)) = treeOffN
  generalize hnnDef : u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)) = nNodesN
  generalize hriDef :
    u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)) = rootIdxN
  guard_ret0 herr0M _hnnNzB; guard_ret0 herr0M hnnMaxB; guard_ret0 herr0M hriLtB
  guard_ret0 herr0M htoLeB; guard_ret0 herr0M htreeLenB
  rcases cpc_bb_tree_bounds hcertFit hauxFit hauxBytesBvN
    (htoDef ▸ u32AtBytes_lt _ _) (hnnDef ▸ u32AtBytes_lt _ _) (hriDef ▸ u32AtBytes_lt _ _)
    hnnMaxB hriLtB htoLeB htreeLenB with
    ⟨htoBvN, hnnBvN, hriBvN, hnnMax, hriLt, htoLe, htreeLen, htreePtrEq⟩
  c0_hstraight; refine wp_loop_inv_same (ts := [i64])
    (fun (iBv, ()) => iBv.toNat ≤ nNodesN) (fun (iBv, ()) => nNodesN - iBv.toNat)
    (fun _ hJI => by c0_hfast_nogrp_nobound; exact hJI (0#64, ()) (Nat.zero_le _))
    (fun _ (iBv, ()) hiLe ihI => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hiLtB => ?_) (fun _hiGeB => ?_)
  · have hiLt : iBv.toNat < nNodesN := by have h1 := lt_of_bv_ult_true hiLtB; rwa [hnnBvN] at h1
    have hi24 : (iBv * (24 : BitVec 64)).toNat = 24 * iBv.toNat := by
      rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    srefine wp_call_aux_rd32 hAuxRd32 htreePtrEq hi24 hcertFit (by omega) hmCert ?_
    guard_ret0 herr0M _htgLe1B; c0_hfast_nogrp_nobound
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact ihI (iBv + 1#64, ()) (by dsimp only; rw [hi1]; omega) (by dsimp only; rw [hi1]; omega)
  · (try c0_hstraight); step_st_bb hmSt; (try c0_hstraight); step_st_bb hmSt
    rw [hstWorkLen, hstScrOff]; guard_ret0 herr0M hsw2048B
    iterate 4 ((try c0_hstraight); step_ph_bb ph hmPh)
    iterate 4 ((try c0_hstraight); step_ch_bb ch hmCh)
    (try c0_hstraight); step_ph_bb ph hmPh; (try c0_hstraight); step_ch_bb ch hmCh
    (try c0_hstraight); step_st_bb hmSt; rw [hstScrOff]
    rcases cpc_bb_lit_and_scratch_props (in0Ptr := in0Ptr) (certPtr := certPtr)
      hpf hcf hpHdr hcHdr htotN32 hwlLe hsw2048B with
      ⟨hremGe2048, hpLitEq, hcLitEq, hphNLit, htotLitsN⟩
    rcases bb_subwork_carve hworkFit hremGe2048 hm with ⟨di0, ds0, pw0, Fbb, hmCarv0, hUnCarv⟩
    let baseW := workPtr + BitVec.ofNat 64 wl.scratchOff; let treeBase := auxOff + treeOffN
    let rootBv := BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)
    have hinitArr := sep_dfs_arr3 hmCarv0.2.2.2
    have hdi0L := hmCarv0.1; have hds0L := hmCarv0.2.1; have hpw0L := hmCarv0.2.2.1
    srefine wp_store_di hinitArr (idx := 0) (w := rootBv) (by omega) rfl rfl fun m0a hm0a => ?_
    srefine wp_store_ds hm0a (idx := 0) (w := 0#64) (by omega) rfl rfl fun m0 hm0b => ?_
    have hm0 : BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
        wl.factOff remScr ws.fact Fbb (di0.set 0 rootBv) (ds0.set 0 0#64) pw0 m0 :=
      ⟨by simp [hdi0L], by simp [hds0L], hpw0L, sep_dfs_arr3_back hm0b⟩
    c0_hstraight; refine wp_loop_inv (ts := [i64, i64, i64])
      (fun (spBv, depBv, _budBv, ()) ml =>
        ∃ di ds pw,
          BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
            wl.factOff remScr ws.fact Fbb di ds pw ml ∧
          BbSynDfsInv d in0 cert treeBase nNodesN rootIdxN premTerms s.header.concl
            di ds pw spBv.toNat depBv.toNat)
      (fun (_, _, budBv, ()) _ => budBv.toNat)
      (fun _ hJd => by
        c0_hfast_nogrp_nobound
        have h0i : ((di0.set 0 rootBv).getD 0 0#64).toNat = rootIdxN := by
          rw [list_getD_set_eq _ _ _ _ (by omega)]; exact hriBvN
        have h0s : ((ds0.set 0 0#64).getD 0 0#64).toNat = 0 := by
          rw [list_getD_set_eq _ _ _ _ (by omega)]; rfl
        exact hJd (1#64, 0#64, _, ()) m0 ⟨_, _, _, hm0, bbSynDfsInv_init hriLt h0i h0s⟩)
      (fun _ (spBv, depBv, budBv, ()) ml ⟨di, ds, pw, hmL, hInv⟩ ihD => ?_)
    (try dsimp only [Blocks.get])
    have herr0L : Q (0#64, ()) ml := herr0 ml (hUnCarv di ds pw ml hmL)
    refine wp_join0_same (spBv = 0#64 ∨ budBv = 0#64)
      (fun _ _ => by
        (try dsimp only [Blocks.get]); c0_hstraight; refine wp_join_same (ts := [i64])
          (fun (retV, ()) => (retV = 0#64 ∨ retV = 1#64) ∧ (retV = 1#64 → spBv = 0#64))
          (fun _ (retV, ()) ⟨hr01, hrImp⟩ => by
            (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
            refine hQ retV ml hr01 (hUnCarv di ds pw ml hmL) fun hr1 => ?_
            have hsp0 : spBv.toNat = 0 := by rw [hrImp hr1]; rfl
            exact ⟨hopcOk, hflOk, (hInv.2.2.2.1 hsp0).2⟩)
          (fun _ hJRet => by
            refine wp_jnz_split' (fun hsp0B => ?_) (fun _ => ?_)
            · c0_hfast_nogrp_nobound
              exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => of_decide_eq_true hsp0B⟩
            · c0_hfast_nogrp_nobound
              exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩))
      (fun _ hJExit => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun hspPosB => ?_) (fun hsp0B => by
      c0_hfast_nogrp_nobound; apply hJExit; left
      have h1 := le_of_bv_ult_false hsp0B; change spBv.toNat ≤ 0 at h1
      exact BitVec.eq_of_toNat_eq (by change spBv.toNat = 0; omega))
    c0_hstraight
    refine wp_jnz_split' (fun hbudPosB => ?_) (fun hbud0B => by
      c0_hfast_nogrp_nobound; apply hJExit; right
      have h1 := le_of_bv_ult_false hbud0B; change budBv.toNat ≤ 0 at h1
      exact BitVec.eq_of_toNat_eq (by change budBv.toNat = 0; omega))
    have hspPos : 0 < spBv.toNat := lt_of_bv_ult_true hspPosB
    have hbudPos : 0 < budBv.toNat := lt_of_bv_ult_true hbudPosB
    have hspLe : spBv.toNat ≤ 32 := hInv.1; have hdepLe : depBv.toNat ≤ 32 := hInv.2.1
    have hdiL := hmL.1; have hdsL := hmL.2.1; have hpwL := hmL.2.2.1
    have hbudSub : (budBv - (1 : BitVec 64)).toNat < budBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
        show (1 : BitVec 64).toNat = 1 from rfl]; omega
    have hsp1Off : ((spBv - (1 : BitVec 64)) * (8 : BitVec 64)) =
        BitVec.ofNat 64 (8 * (spBv.toNat - 1)) := by
      apply BitVec.eq_of_toNat_eq
      have hs1 : (spBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]
        rfl
      rw [BitVec.toNat_mul, hs1, show (8 : BitVec 64).toNat = 8 from rfl,
        bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hmArrL := sep_dfs_arr3 hmL.2.2.2; have hmDi : (array (t := i64) baseW di ⋆
        (array (t := i64) (baseW + 256#64) ds ⋆ array (t := i64) (baseW + 512#64) pw ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          region (baseW + 1280#64) (remScr - 1280) ⋆ Fbb))) ml := by framecalc using hmArrL
    have hmDs : (array (t := i64) (baseW + 256#64) ds ⋆
        (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 512#64) pw ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          region (baseW + 1280#64) (remScr - 1280) ⋆ Fbb))) ml := by framecalc using hmArrL
    srefine wp_load_arr64_at hmDi (idx := spBv.toNat - 1) (by omega) (by rw [hdiL]; decide)
      (by dsimp only [Arg.val]; rw [hsp1Off]) ?_
    srefine wp_load_arr64_at hmDs (idx := spBv.toNat - 1) (by omega) (by rw [hdsL]; decide)
      (by dsimp only [Arg.val]; exact congrArg ((baseW + 256#64) + ·) hsp1Off) ?_
    let idxBv := di.getD (spBv.toNat - 1) 0#64; let phaseBv := ds.getD (spBv.toNat - 1) 0#64
    have hidxLt : idxBv.toNat < nNodesN := ((hInv.2.2.2.2 hspPos).2.1 (spBv.toNat - 1) (by omega)).1
    have hnptrEq : (certPtr + BitVec.ofNat 64 c.header.layout.auxOff +
        BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)) + (idxBv * (24 : BitVec 64)) =
        certPtr + BitVec.ofNat 64 (treeBase + 24 * idxBv.toNat) := by
      rw [htreePtrEq, show idxBv * (24 : BitVec 64) = BitVec.ofNat 64 (24 * idxBv.toNat) by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl,
          bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
      exact ptr_add_ofNat_assoc certPtr treeBase (24 * idxBv.toNat)
    obtain ⟨RcertL, hmCertL⟩ := sep_dfs_cert hmL.2.2.2
    srefine wp_call_aux_rd32 hAuxRd32 hnptrEq (offN := 0) rfl hcertFit
      (by dsimp only [treeBase]; omega) hmCertL ?_
    rw [Nat.add_zero]; generalize htagDef : auxRd32 cert (treeBase + 24 * idxBv.toNat) = tagBv
    c0_hstraight; refine LeanQbe.T.wp_join_group
      (fun (sp', dep', ()) ml' =>
        ∃ di' ds' pw',
          BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
            wl.factOff remScr ws.fact Fbb di' ds' pw' ml' ∧
          BbSynDfsInv d in0 cert treeBase nNodesN rootIdxN premTerms s.header.concl
            di' ds' pw' sp'.toNat dep'.toNat)
      (fun _ (sp', dep', ()) ml' hP => by
        (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound
        exact ihD (sp', dep', budBv - (1 : BitVec 64), ()) ml' hbudSub hP)
      (fun Js hJs => ?_)
    refine wp_jnz_split' (fun htag0B => ?_) (fun htagNe0B => ?_)
    · have htag0 : auxRd32 cert (treeBase + 24 * idxBv.toNat) = 0#64 :=
        htagDef.trans (of_decide_eq_true htag0B)
      have hdepSp1 : depBv.toNat = spBv.toNat - 1 := by
        rcases (hInv.2.2.2.2 hspPos).2.2.2 with ⟨_, hd⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, hne, _⟩
        · exact hd
        · exact absurd htag0 hne
        · exact absurd htag0 hne
      have hmLeaf := sep_dfs_leaf hmL.2.2.2
      have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
      have hscrLe : wl.scratchOff ≤ workLen.toNat :=
        Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
      have hfitScr : workPtr.toNat + wl.scratchOff + 2048 ≤ workPtr.toNat + workLen.toNat := by
        dsimp only [wl] at hscrLe ⊢; omega
      have hbaseWN : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat =
          workPtr.toNat + wl.scratchOff := by
        rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hp512N : (workPtr + BitVec.ofNat 64 wl.scratchOff + (512 : Val i64)).toNat =
          workPtr.toNat + wl.scratchOff + 512 := by
        rw [BitVec.toNat_add, hbaseWN, show (512 : Val i64).toNat = 512 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hp1280N : (workPtr + BitVec.ofNat 64 wl.scratchOff + (1280 : Val i64)).toNat =
          workPtr.toNat + wl.scratchOff + 1280 := by
        rw [BitVec.toNat_add, hbaseWN, show (1280 : Val i64).toNat = 1280 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLeaf
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
        in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
        ws, s, premTerms, treeBase + 24 * idxBv.toNat, pw, bbPath pw depBv.toNat,
        remScr - 1280, array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆ Fbb,
        hstepPtr, hact, hnptrEq, by dsimp only [treeBase]; omega, hdepLe, hpwL,
        by rw [hp512N, hp1280N]; omega, by rw [hp1280N]; dsimp only [wl]; omega,
        by rw [hp1280N]; dsimp only [remScr, wl] at hscrLe ⊢; omega, rfl, hInv.2.2.1, hmLeaf,
        fun rL mlL hrL01 hmL' hrLOk => ?_⟩
      have hmL'' : BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
          wl.factOff remScr ws.fact Fbb di ds pw mlL :=
        ⟨hdiL, hdsL, hpwL, sep_dfs_leaf_back hmL'⟩
      have herr0Ll : Q (0#64, ()) mlL := herr0 mlL (hUnCarv di ds pw mlL hmL'')
      guard_ret0 herr0Ll hrLNe0; c0_hfast_nogrp_nobound
      have hleafOk := hrLOk (hrL01.resolve_left (of_decide_eq_false hrLNe0))
      rw [hdepSp1] at hleafOk
      have hspSubN : (spBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]; rfl
      refine hJs (spBv - (1 : BitVec 64), depBv, ()) mlL ⟨di, ds, pw, hmL'', ?_⟩
      rw [hspSubN, hdepSp1]; exact bbSynDfsInv_pop hInv hspPos (by omega) hleafOk
    · have htagNe : auxRd32 cert (treeBase + 24 * idxBv.toNat) ≠ 0#64 :=
        htagDef ▸ of_decide_eq_false htagNe0B
      srefine wp_call_aux_rd32 hAuxRd32 hnptrEq (offN := 4) rfl hcertFit
        (by dsimp only [treeBase]; omega) hmCertL ?_
      srefine wp_call_aux_rd32 hAuxRd32 hnptrEq (offN := 8) rfl hcertFit
        (by dsimp only [treeBase]; omega) hmCertL ?_
      srefine wp_call_aux_rd32 hAuxRd32 hnptrEq (offN := 12) rfl hcertFit
        (by dsimp only [treeBase]; omega) hmCertL ?_
      srefine wp_call_aux_rd32 hAuxRd32 hnptrEq (offN := 16) rfl hcertFit
        (by dsimp only [treeBase]; omega) hmCertL ?_
      srefine wp_call_aux_rd32 hAuxRd32 hnptrEq (offN := 20) rfl hcertFit
        (by dsimp only [treeBase]; omega) hmCertL ?_
      generalize hvtDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 4) = varTidBv
      generalize hflDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 8) = flitBv
      generalize hsgnDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 12) = sgnBv
      generalize hlidxDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 16) = lidxBv
      generalize hridxDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 20) = ridxBv
      obtain ⟨RstL, hmStL⟩ := sep_dfs_st hmL.2.2.2
      guard_ret0 herr0L hlidxLtB; guard_ret0 herr0L hridxLtB
      (try c0_hstraight); step_st_bb hmStL; rw [hstTotN]; guard_ret0 herr0L hvtLtB
      have hlidxLt : lidxBv.toNat < idxBv.toNat := lt_of_bv_ule_false hlidxLtB
      have hridxLt : ridxBv.toNat < idxBv.toNat := lt_of_bv_ule_false hridxLtB
      have hvtLt : varTidBv.toNat < totNodes := by
        have h1 := lt_of_bv_ule_false hvtLtB
        rwa [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32] at h1
      have hvt32N : (BitVec.setWidth 32 varTidBv).toNat = varTidBv.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hvtLt htotN32)]
      have hvtBnd : (BitVec.setWidth 32 varTidBv).toNat < rawNodeBound true in0 cert := by
        unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, hvt32N]; exact hvtLt
      obtain ⟨RbufsL, hmBufsL⟩ := sep_dfs_bufs rfl rfl hmL.2.2.2
      sapply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
      refine ⟨true, in0, cert, RbufsL, hctx.1, hvtBnd,
        by rw [hvt32N]; exact (hnodeInt _ hvtLt).1, hmBufsL, ?_⟩
      rw [hvt32N]; guard_ret0 herr0L hspIntB; have hvtInt : d.nodeSortExt varTidBv.toNat = .int :=
        (hnodeInt _ hvtLt).2 (eq_of_bne_false hspIntB)
      guard_ret0 herr0L hflLtB; guard_ret0 herr0L _hsgnLe1B
      have hflLt : flitBv.toNat < p.header.nLit.toNat + c.header.nLitX.toNat := by
        have h1 := lt_of_bv_ule_false hflLtB; rwa [htotLitsN] at h1
      obtain ⟨Rin0L, hmIn0L⟩ := sep_dfs_in0 hmL.2.2.2
      c0_hstraight; refine wp_join_same (ts := [i64])
        (fun (magBv, ()) =>
          magBv =
            if flitBv.toNat < p.header.nLit.toNat then
              u64AtByteOff in0 p.header.layout.litOff flitBv.toNat
            else
              u64AtByteOff cert c.header.layout.litXOff (flitBv.toNat - p.header.nLit.toNat))
        (fun _ (magBv, ()) hmagEq => ?_) (fun _ hJMag => ?_)
      · (try dsimp only [Blocks.get])
        guard_ret0 herr0L hmagLtB
        have hmagLt : magBv.toNat < 0x10000000000000 := lt_of_bv_ule_false hmagLtB
        c0_hstraight; refine wp_join_same (ts := [i64])
          (fun (kval, ()) => kval = if sgnBv = 0#64 then magBv else -magBv)
          (fun _ (kval, ()) hkvalEq => ?_)
          (fun _ hJKv => by
            refine wp_jnz_split' (fun hs0B => ?_) (fun hsNe0B => ?_)
            · c0_hfast_nogrp_nobound; apply hJKv; dsimp only
              have hs0 : sgnBv = 0#64 := of_decide_eq_true hs0B; simp only [hs0, ↓reduceIte]
            · c0_hfast_nogrp_nobound; apply hJKv; dsimp only
              have hsNe : sgnBv ≠ 0#64 := of_decide_eq_false hsNe0B; simp only [hsNe, ↓reduceIte])
        (try dsimp only [Blocks.get])
        rcases bb_kval_props hmagLt (by rw [hflDef]; exact hmagEq) hsgnDef.symm hkvalEq
          with ⟨hkv0Eq, hkv1Eq⟩
        have hvtNodeEq : varTidBv.toNat = bbNodeVarTid cert treeBase idxBv.toNat := by
          unfold bbNodeVarTid; rw [hvtDef]
        c0_hstraight; refine LeanQbe.T.wp_join_group
          (fun (sp', dep', ()) m1 => Js (sp', dep', ()) m1)
          (fun _ (sp', dep', ()) m1 h1 => by
            (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact h1)
          (fun Js1 hJs1 => ?_)
        refine wp_jnz_split' (fun hph0B => ?_) (fun hphNe0B => ?_)
        · have hph0 : phaseBv.toNat = 0 := by
            have h1 : phaseBv = 0#64 := of_decide_eq_true hph0B; rw [h1]; rfl
          guard_ret0 herr0L hspLt32B; guard_ret0 herr0L hdepLt32B
          have hspLt32 : spBv.toNat < 32 := lt_of_bv_ule_false hspLt32B
          have hdepLt32 : depBv.toNat < 32 := lt_of_bv_ule_false hdepLt32B
          rcases bb_slot_mul8_eqs baseW spBv depBv hspPos hspLt32 hdepLt32
            with ⟨hpSt1, hpDiS, hpDsS, hpPw0, hpPw1, hpPw2⟩
          srefine wp_store_ds hmArrL (idx := spBv.toNat - 1) (w := 1#64) (by omega) rfl hpSt1
            fun m1 hm1 => ?_
          srefine wp_store_pw hm1 (idx := 3 * depBv.toNat) (w := varTidBv) (by omega) rfl hpPw0
            fun m2 hm2 => ?_
          srefine wp_store_pw hm2 (idx := 3 * depBv.toNat + 1) (w := kval)
            (by simp [hpwL]; omega) rfl hpPw1 fun m3 hm3 => ?_
          srefine wp_store_pw hm3 (idx := 3 * depBv.toNat + 2) (w := 0#64)
            (by simp [hpwL]; omega) rfl hpPw2 fun m4 hm4 => ?_
          srefine wp_store_di hm4 (idx := spBv.toNat) (w := lidxBv) (by omega) rfl hpDiS
            fun m5 hm5 => ?_
          srefine wp_store_ds hm5 (idx := spBv.toNat) (w := 0#64) (by simp [hdsL]; omega) rfl hpDsS
            fun m6 hm6 => ?_
          c0_hfast_nogrp_nobound; apply hJs1; apply hJs
          have hsp1N : (spBv + (1 : Val i64)).toNat = spBv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdep1N : (depBv + (1 : Val i64)).toNat = depBv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine ⟨_, _, _, ⟨by simp [hdiL], by simp [hdsL], by simp [hpwL],
            sep_dfs_arr3_back hm6⟩, ?_⟩
          rw [hsp1N, hdep1N]
          exact bbSynDfsInv_push_left hInv hspPos hspLt32 hdiL hdsL hpwL hph0 htagNe
            hvtNodeEq hkv0Eq (Nat.lt_trans hlidxLt hidxLt) (by rw [hdNodesEq]; exact hvtLt) hvtInt
        · c0_hstraight; refine LeanQbe.T.wp_join_group
            (fun (sp', dep', ()) m1 => Js1 (sp', dep', ()) m1)
            (fun _ (sp', dep', ()) m1 h1 => by
              (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; exact h1)
            (fun Js2 hJs2 => ?_)
          refine wp_jnz_split' (fun hph1B => ?_) (fun hphNe1B => ?_)
          · have hph1 : phaseBv.toNat = 1 := by
              have h1 : phaseBv = 1#64 := of_decide_eq_true hph1B; rw [h1]; rfl
            guard_ret0 herr0L hspLt32B; guard_ret0 herr0L hdepNzB
            have hspLt32 : spBv.toNat < 32 := lt_of_bv_ule_false hspLt32B
            have hdepPos : 0 < depBv.toNat := by
              have hne : depBv ≠ 0#64 := of_decide_eq_false hdepNzB
              have : depBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz); omega
            have hd1N : (depBv - (1 : Val i64)).toNat = depBv.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]; rfl
            rcases bb_slot_mul8_eqs baseW spBv (depBv - (1 : Val i64)) hspPos hspLt32
              (by rw [hd1N]; omega) with ⟨hpSt1, hpDiS, hpDsS, hpPw0, hpPw1, hpPw2⟩
            rw [hd1N] at hpPw0 hpPw1 hpPw2
            srefine wp_store_ds hmArrL (idx := spBv.toNat - 1) (w := 2#64) (by omega) rfl hpSt1
              fun m1 hm1 => ?_
            srefine wp_store_pw hm1 (idx := 3 * (depBv.toNat - 1)) (w := varTidBv) (by omega) rfl
              hpPw0 fun m2 hm2 => ?_
            srefine wp_store_pw hm2 (idx := 3 * (depBv.toNat - 1) + 1)
              (w := kval + (1 : BitVec 64)) (by simp [hpwL]; omega) rfl hpPw1 fun m3 hm3 => ?_
            srefine wp_store_pw hm3 (idx := 3 * (depBv.toNat - 1) + 2) (w := 1#64)
              (by simp [hpwL]; omega) rfl hpPw2 fun m4 hm4 => ?_
            srefine wp_store_di hm4 (idx := spBv.toNat) (w := ridxBv) (by omega) rfl hpDiS
              fun m5 hm5 => ?_
            srefine wp_store_ds hm5 (idx := spBv.toNat) (w := 0#64) (by simp [hdsL]; omega) rfl
              hpDsS fun m6 hm6 => ?_
            c0_hfast_nogrp_nobound; apply hJs2; apply hJs1; apply hJs
            have hsp1N : (spBv + (1 : Val i64)).toNat = spBv.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine ⟨_, _, _, ⟨by simp [hdiL], by simp [hdsL], by simp [hpwL],
              sep_dfs_arr3_back hm6⟩, ?_⟩
            rw [hsp1N]; exact bbSynDfsInv_push_right hInv hspPos hspLt32 hdiL hdsL hpwL hph1 htagNe
              hvtNodeEq hkv1Eq (Nat.lt_trans hridxLt hidxLt)
              (by rw [hdNodesEq]; exact hvtLt) hvtInt
          · guard_ret0 herr0L hdepNzB
            c0_hfast_nogrp_nobound; have hphNe0 : phaseBv.toNat ≠ 0 := fun hz =>
              (of_decide_eq_false hphNe0B) (BitVec.eq_of_toNat_eq hz)
            have hphNe1 : phaseBv.toNat ≠ 1 := fun h1 =>
              (of_decide_eq_false hphNe1B) (BitVec.eq_of_toNat_eq h1)
            have ⟨hdepSp, htopOk⟩ : depBv.toNat = spBv.toNat ∧
                RawBbSubtreeOk d premTerms s.header.concl (bbPath pw (spBv.toNat - 1)) := by
              rcases (hInv.2.2.2.2 hspPos).2.2.2 with ⟨h0, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, hd, _, hok⟩
              · exact absurd h0 hphNe0
              · exact absurd h1 hphNe1
              · exact ⟨hd, hok⟩
            have hspSubN : (spBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]; rfl
            have hdepSubN : (depBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]
              change depBv.toNat - 1 = _; omega
            apply hJs2; apply hJs1; apply hJs; refine ⟨di, ds, pw, hmL, ?_⟩
            rw [hspSubN, hdepSubN]; exact bbSynDfsInv_pop hInv hspPos (by omega) htopOk
      · have hmPhL := bytes_focus_probHdr hpf.1 (by omega) hmIn0L
        (try c0_hstraight); step_ph_bb ph hmPhL; c0_hstraight
        refine wp_jnz_split' (fun hflPB => ?_) (fun hflCB => ?_)
        · have hflP : flitBv.toNat < p.header.nLit.toNat := by
            have h1 := lt_of_bv_ult_true hflPB; rwa [hphNLit] at h1
          srefine wp_call_rd_u64 hRd64 hpLitEq (qN := flitBv.toNat) rfl hin0Fit (by omega)
            hmIn0L ?_
          c0_hfast_nogrp_nobound; exact hJMag _ (by simp [hflP])
        · have hflC : p.header.nLit.toNat ≤ flitBv.toNat := by
            have h1 := le_of_bv_ult_false hflCB; rwa [hphNLit] at h1
          have hsubFl : (flitBv - BitVec.setWidth 64 ph.n_lit).toNat =
              flitBv.toNat - p.header.nLit.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hphNLit]; exact hflC)), hphNLit]
          (try c0_hstraight); step_ph_bb ph hmPhL
          srefine wp_call_rd_u64 hRd64 hcLitEq hsubFl hcertFit (by omega) hmCertL ?_
          c0_hfast_nogrp_nobound; have hnotLt : ¬ flitBv.toNat < p.header.nLit.toNat :=
            Nat.not_lt.mpr hflC; exact hJMag _ (by simp [hnotLt])
/-! ## 6. Compile-Time `#assert_std3` Kernel Axiom Audits -/
#assert_std3 cpc_match_bb_path_bound_cap_wp
#assert_std3 cpc_match_bb_path_bound_wp
#assert_std3 cpc_check_bb_leaf_wp
#assert_std3 cpc_check_sub_lia_bb_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
