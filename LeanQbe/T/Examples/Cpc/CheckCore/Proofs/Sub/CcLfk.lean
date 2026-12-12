/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Cc
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk1
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LfkScale
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk3
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk4
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LiaBb
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.FlatLemmas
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
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit

/-!
# Shared `CC01`, `LFK1`/`ORD1`, & `LIA B&B` Segment Implementation (`Sub.CcLfk`)

Assembles `cpc_lin_accum_expr_wp`, `cpc_match_lfk_atom_wp`, and all 24 verified C0 sub-checker
functions in `cpc_sub_cc_lfk_fns` (`cpc_check_sub_cc` `0x0082`, `cpc_check_sub_lfk` `0x0084`
`flags = 0/1`, and `cpc_check_sub_lia_bb` `0x0087` `flags = 0`) into the unified segment
certificate `cpcSubCcLfk_tableImpl` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

private theorem cpc_lin_accum_unify {pW : Val i64} {rT : Val i32} {scale vmP nvS fscr : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSpec : cpcLinAccumExprSpec (pW, rT, scale, vmP, nvS, fscr, ()) m Q X) :
    let nVars := (nvS &&& 0xFFFFFFFF#64).toNat
    let aS := ((nvS >>> 32) &&& 1#64).toNat
    let fmBv := (nvS >>> 33) &&& 1#64
    ∃ (wfMode : WfMode) (p0 in0Len pC certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (aSr : Array SmtSort) (aSy : Array (SymKind × FunSig)) (aNd : Array ValidNodeInfo)
      (st : CpcState) (vmO rB : Nat) (pS : BitVec 64) (aW0 : List (BitVec 64))
      (fMode : Option (BitVec 64 × Nat × List (BitVec 32))) (htMask : BitVec 64)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd ∧
      pW.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState p0 in0Len pC certLen pW workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ aS ≤ 1 ∧ rT.toNat < d.nNodes ∧
      (if aS = 0 then d.nodeSortExt rT.toNat = .int
       else d.nodeSortExt rT.toNat = .int ∨ d.nodeSortExt rT.toNat = .real) ∧
      vmP = pC + BitVec.ofNat 64 (auxOff + vmO) ∧
      auxOff + vmO + 4 * (1 + nVars) ≤ cert.length ∧
      aW0.length = nVars ∧
      (∀ w ∈ aW0, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
      pS.toNat + 8 * nVars + rB = pW.toNat + workLen.toNat ∧
      (fmBv = 0#64 → fMode = none ∧ pS = fscr ∧ htMask = 0#64) ∧
      (fmBv ≠ 0#64 → ∃ htCap htWs, fMode = some (fscr, htCap, htWs) ∧
        16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
        htMask = BitVec.ofNat 64 (htCap - 1) ∧
        pS = fscr + BitVec.ofNat 64 (1056 + 4 * htCap) ∧
        ∃ nd0 ovf0 dirty0, (array (t := i64) fscr
          [BitVec.ofNat 64 nd0, BitVec.ofNat 64 ovf0,
           BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
          (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
           array (t := i32) (fscr + 32#64) dirty0 ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
           array (t := i64) pS aW0 ⋆ region (pS + BitVec.ofNat 64 (8 * nVars)) rB ⋆ F)) m) ∧
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
        array (t := i64) pS aW0 ⋆ region (pS + BitVec.ofNat 64 (8 * nVars)) rB ⋆
        LFastF fMode aW0 F) m ∧
      (∀ (r : BitVec 64) (aW' : List (BitVec 64)) (m1 : Mem 64),
        (r = 0#64 ∨ r = 1#64) → aW'.length = nVars →
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW' ⋆
          region (pS + BitVec.ofNat 64 (8 * nVars)) rB ⋆ LFastF fMode aW' F) m1 →
        (r = 1#64 →
          (∀ w ∈ aW', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
          let vmT := auxVmapTids (cert.drop (auxOff + vmO)) 1 (nVars - 1)
          (if aS = 0 then ∀ ival, IsIntHom d ival →
              linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat) (aW'.map BitVec.toInt) =
              linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) +
                scale.toInt * ival rT.toNat
           else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
              IsRealHom d ival rval →
              let nval (t : Nat) : R := if d.nodeSortExt t == .int then RealField.ofInt (ival t)
                else rval t
              linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW'.map BitVec.toInt) =
              linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) +
                RealField.ofInt scale.toInt * nval rT.toNat)) →
        Q (r, ()) m1) := by
  dsimp only; unfold cpcLinAccumExprSpec at hSpec
  by_cases hfm : ((nvS >>> 33) &&& 1#64) = 0#64
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c,
      aSr, aSy, aNd, st, vmO, aW0, rB, F, hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe,
      hrootLt, hrootSort, hvmPtr, hvmBnd, ha0L, ha0B, _, hscrEnd, hm, hQ⟩
    exact ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c, aSr, aSy, aNd, st,
      vmO, rB, fscr, aW0, none, 0#64, F, hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe,
      hrootLt, hrootSort, hvmPtr, hvmBnd, ha0L, ha0B, hscrEnd,
      fun _ => ⟨rfl, rfl, rfl⟩, fun hne => absurd hfm hne, hm, hQ⟩
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c,
      aSr, aSy, aNd, st, vmO, htCap, nd0, ovf0, rB, dirty0, htWs, aW0, F,
      hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe, hrootLt, hrootSort, hvmPtr, hvmBnd,
      ⟨hhtLo, hhtHi, hnd0, hovf0, hd0L, hhtL, ha0L, hfscrGe, hfscrEnd⟩, hcov0, ha0B, hm, hQ⟩
    let accOff := 1056 + 4 * htCap
    let pS := fscr + BitVec.ofNat 64 accOff
    have hpSN : pS.toNat = fscr.toNat + accOff := by
      dsimp only [pS]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hregP : fscr + BitVec.ofNat 64 (accOff + 8 * (nvS &&& 0xFFFFFFFF#64).toNat) =
        pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat) := by
      dsimp only [pS]; rw [ptr_add_ofNat_assoc]
    unfold LfkFastScrAt at hm; dsimp only at hm; rw [hregP] at hm
    refine ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c, aSr, aSy, aNd, st,
      vmO, rB, pS, aW0, some (fscr, htCap, htWs), BitVec.ofNat 64 (htCap - 1), F,
      hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe, hrootLt, hrootSort, hvmPtr, hvmBnd, ha0L, ha0B,
      by rw [hpSN]; omega, fun h0 => absurd h0 hfm,
      fun _ => ⟨htCap, htWs, rfl, hhtLo, hhtHi, hhtL, rfl, rfl, nd0, ovf0, dirty0,
        by framecalc using hm⟩, ?_, ?_⟩
    · have hmF : (LFastF (some (fscr, htCap, htWs)) aW0 F ⋆
          (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
           array (t := i64) pS aW0 ⋆
           region (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)) rB)) m :=
        sep_lfast_intro hnd0 hovf0 hd0L hcov0 (by framecalc using hm)
      framecalc using hmF
    · intro r aW' m1 hr01 ha'L hm1 hrOk
      have hm1' : (LFastF (some (fscr, htCap, htWs)) aW' F ⋆
          (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
           array (t := i64) pS aW' ⋆
           region (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)) rB)) m1 := by
        framecalc using hm1
      rcases sep_lfast_elim hm1' with ⟨nd', ovf', dirty', hnd', hovf', hd'L, hcov', hm1'⟩
      refine hQ r nd' ovf' dirty' aW' m1 hr01 hnd' hovf' hd'L ha'L hcov' ?_ hrOk
      unfold LfkFastScrAt; dsimp only; rw [hregP]; framecalc using hm1'

private theorem lfk_bv64_succ_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem lfk_bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := cpc_bv64_sub1_toNat hx

private theorem lfk_bv64_ofNat_lt {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem lfk_bv64_ult_true {x y : BitVec 64}
    (h : (Arg.var (t := .bool) (x.ult y, ()).fst).val = true) : x.toNat < y.toNat := by
  dsimp only [Arg.val] at h; rw [BitVec.ult, decide_eq_true_eq] at h; exact h

private theorem lfk_bv64_ult_false {x y : BitVec 64}
    (h : (Arg.var (t := .bool) (x.ult y, ()).fst).val = false) : y.toNat ≤ x.toNat := by
  dsimp only [Arg.val] at h; rw [BitVec.ult, decide_eq_false_iff_not] at h; omega

private theorem lfk_norm_op_eq {in0 cert : List UInt8} {tid : Nat} {nr : NodeRec}
    (hf : ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = nr.op.toNat)
    (opR : NodeOp) {k : BitVec 32}
    (hb : (((rawNodeRec in0 cert tid).op_ar &&& 65535) == k) = true)
    (hk : k.toNat = opR.toUInt16.toNat) : nr.op = opR.toUInt16 := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hb)
  change ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = _ at h1
  rw [hf, hk] at h1; exact UInt16.toNat_inj.mp h1

private theorem lfk_eff_neg_false {negBv : BitVec 64} (h0 : negBv = 0#64) :
    (negBv != 0#64) = false := by subst h0; rfl

private theorem lfk_eff_neg_true {negBv : BitVec 64} (h01 : negBv = 0#64 ∨ negBv = 1#64)
    (hne : negBv ≠ 0#64) : (negBv != 0#64) = true := by
  rcases h01 with rfl | rfl; exact absurd rfl hne; rfl

local macro "step_lin_accum_norm_op" aS:ident "," ml:ident "," d:ident "," in0:ident ","
    cert:ident "," tid:ident "," nr:ident "," hJnorm:ident "," hnodePack:ident ","
    haNodesSz:ident "," htL:ident "," hSpack:ident "," hstIn0:ident "," hstCert:ident ","
    hmDL:ident "," hnbEq:ident "," htS:ident "," hfNr:ident "," hret0_L:ident : tactic =>
  `(tactic| (
    c0_hstraight; refine wp_jnz_split' (fun hasNeB => ?_) (fun has0B => ?_)
    · have hasNe : $aS ≠ 0 := fun hz => (bne_iff_ne.mp hasNeB) (BitVec.eq_of_toNat_eq hz)
      refine wp_fwd_P1 (fun o m' => m' = $ml ∧ NormOpOk $d $in0 $cert $aS ($tid).toNat $nr o)
        (fun x _ ⟨hm', hx⟩ => hm' ▸ $hJnorm (x, ()) hx) fun _ hJsp => ?_
      have hnp := $hnodePack ($tid).toNat (by rw [$haNodesSz:ident]; exact $htL)
      refine wp_spack $hSpack (by dsimp only [Arg.val]; rwa [$hstIn0:ident, $hstCert:ident])
        (by dsimp only [Arg.val]; rw [$hstIn0:ident, $hstCert:ident]; exact $hmDL)
        (by dsimp only [Arg.val]; rw [$hnbEq:ident]; exact $htL)
        (by dsimp only [Arg.val]; exact hnp.1) ?_
      have hspMatch : SortPackMatches (($d).nodeSortExt ($tid).toNat)
          (rawNodeSpack $in0 $cert ($tid).toNat) := hnp.2.2
      c0_hstraight; refine wp_jnz_split' (fun hspNeB => ?_) (fun hspIB => ?_)
      · have hneI : ($d).nodeSortExt ($tid).toNat ≠ .int :=
          fun hI => (bne_iff_ne.mp hspNeB) (hspMatch.2.1.mpr hI)
        have htIR : ($d).nodeSortExt ($tid).toNat = .int ∨
            ($d).nodeSortExt ($tid).toNat = .real := by
          have h1 := ($htS).2; simp only [hasNe, ↓reduceIte] at h1; exact h1
        have htR : ($d).nodeSortExt ($tid).toNat = .real := htIR.resolve_left hneI
        refine wp_fwd_P1 _ hJsp fun _ hJr1 => ?_
        c0_hstraight; refine wp_jnz_split' (fun hRA => ?_) (fun _ => ?_)
        · c0_hstraight; exact hJr1 _ _
            ⟨rfl, Or.inr ⟨hasNe, htR, Or.inr (Or.inl ⟨lfk_norm_op_eq ($hfNr).2.2.1 _ hRA rfl,
              rfl⟩)⟩⟩
        · refine wp_fwd_P1 _ hJr1 fun _ hJr2 => ?_
          c0_hstraight; refine wp_jnz_split' (fun hRS => ?_) (fun _ => ?_)
          · c0_hstraight; exact hJr2 _ _
              ⟨rfl, Or.inr ⟨hasNe, htR, Or.inr (Or.inr (Or.inl
                ⟨lfk_norm_op_eq ($hfNr).2.2.1 _ hRS rfl, rfl⟩))⟩⟩
          · refine wp_fwd_P1 _ hJr2 fun _ hJr3 => ?_
            c0_hstraight; refine wp_jnz_split' (fun hRM => ?_) (fun _ => ?_)
            · c0_hstraight; exact hJr3 _ _
                ⟨rfl, Or.inr ⟨hasNe, htR, Or.inr (Or.inr (Or.inr
                  ⟨lfk_norm_op_eq ($hfNr).2.2.1 _ hRM rfl, rfl⟩))⟩⟩
            · c0_hstraight; refine wp_jnz_split' (fun hRN => ?_) (fun _ => $hret0_L)
              c0_hstraight; exact hJr3 _ _
                ⟨rfl, Or.inr ⟨hasNe, htR, Or.inl ⟨lfk_norm_op_eq ($hfNr).2.2.1 _ hRN rfl,
                  rfl⟩⟩⟩
      · have hspI : rawNodeSpack $in0 $cert ($tid).toNat = 0x0000000100000000#64 :=
          bne_eq_false_iff_eq.mp hspIB
        c0_hstraight; exact hJsp _ _ ⟨rfl, Or.inl ⟨hspMatch.2.1.mp hspI, rfl⟩⟩
    · have has0 : $aS = 0 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp has0B)
      have htI : ($d).nodeSortExt ($tid).toNat = .int := by
        have h1 := ($htS).2; simp only [has0, ↓reduceIte] at h1; exact h1
      c0_hstraight; exact $hJnorm _ (Or.inl ⟨htI, rfl⟩)
  ))

private theorem cpc_lin_accum_expr_wp (Γ : Env) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack"
    cpcNodeSpackSpec) (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hScaleC : Γ.Has "cpc_lin_scale_const" cpcLinScaleConstSpec) : ∀ xs
    m Q X, cpcLinAccumExprSpec xs m Q X → Func.wp Γ cpc_lin_accum_expr_body xs m Q X := by
  rintro ⟨pW, rT, scale, vmP, nvS, fscr, ⟨⟩⟩ m Q X hSpec
  let nVars := (nvS &&& 0xFFFFFFFF#64).toNat
  let aS := ((nvS >>> 32) &&& 1#64).toNat
  let fmBv := (nvS >>> 33) &&& 1#64
  rcases cpc_lin_accum_unify hSpec with ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p,
    rom, c, aSr, aSy, aNd, st, vmO, rB, pS, aW0, fMode, htMask, F,
    hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe, hrootLt, hrootSort, hvmPtr, hvmBnd,
    ha0L, ha0B, hscrEnd, hSlowInfo, hFastInfo, hm, hQ⟩
  have hnvLe : (nvS &&& 0xFFFFFFFF#64).toNat ≤ 0x04000001 := Nat.le_trans hnvLe0 (by decide)
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
  let vmT := auxVmapTids (cert.drop (auxOff + vmO)) 1 (nVars - 1)
  have hret0_init : Q (0#64, ()) m := hQ 0#64 aW0 m (Or.inl rfl) ha0L hm (fun h => absurd h
    (by decide))
  rcases rawDagCtx_bounds hctx with ⟨htotN_lt, hcertFit, hnbEq, haNodesSz, hnodePack⟩
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  have hstIn0 : st.in0_ptr = p0 := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = pC := by rw [hstEq]; rfl
  have hstWlen : st.work_len = workLen := by rw [hstEq]; rfl
  have hmSt : (bytes pW st.toBytes ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆
        region sB rB ⋆ LFastF fMode aW0 F)) m := by framecalc using hm
  unfold Func.wp cpc_lin_accum_expr_body; refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0_hstraight; refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide)
    st.slice_work_len ?_; c0_hstraight
  refine wp_join_grp_mem_l1 (fun (accB, htMB, ()) => accB = pS ∧ htMB = htMask)
    (fun ⟨accB, htMB, ⟨⟩⟩ ⟨haccEq, hhtMEq⟩ => ?_) (fun _ hJfm => ?_)
  · subst accB; subst htMB; c0_hstraight
    refine wp_jnz_split' (fun _ => hret0_init) (fun _ => ?_)
    c0_hstraight; refine wp_jnz_split' (fun _ => hret0_init) (fun hcapGe4B => ?_)
    let rsP : Val i64 := pS + (nvS &&& 4294967295) <<< OfNat.ofNat 3
    rcases l_cap (pW := pW) (wlen := st.work_len) (pS := pS) (nvS := nvS) hnvLe (hstWlen ▸ hwFit)
      (hstWlen ▸ hscrEnd) with ⟨hsPE, hsBF, hcVE⟩
    have hcapGe4 : 4 ≤ sCp := by
      have h1 : ¬ (((pW + st.work_len) -
        (pS + ((nvS &&& 4294967295) <<< OfNat.ofNat 3))) >>> OfNat.ofNat 4).toNat < 4 :=
        of_decide_eq_false hcapGe4B
      rw [hcVE] at h1; change 4 ≤ rB / 16; omega
    obtain ⟨stkWs0, hs0L, hmCarved⟩ := carve_stk (m := m) hsBF (by framecalc using hm)
    clear hmSt hm
    have hret0_state : ∀ {spS : Nat} {mS : Mem 64}, LState d p0 pC pW pS in0 cert st vmT rT.toNat
      scale.toInt nVars aS rB aW0 fMode F spS mS → Q (0#64, ()) mS := by
      rintro spS mS ⟨_, accS, stkS, haccSLen, hstkSLen, hmS, _, _, _⟩; unfold LMem at hmS
      have hr := uncarve_stk (m := mS) hsBF hstkSLen (by framecalc using hmS)
      exact hQ 0#64 accS mS (Or.inl rfl) haccSLen (by framecalc using hr) (fun h => absurd h
        (by decide))
    have hmStk0 : (array (t := i64) sB stkWs0 ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      array (t := i64) pS aW0 ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆
      LFastF fMode aW0 F)) m := by framecalc using hmCarved
    clear hmCarved; c0_hstraight; refine wp_st_u64 sB 0 (by omega) hmStk0
      (by dsimp only [Arg.val, rsP]; rw [hsPE]; rfl) fun m1 hmStk1 => ?_
    clear hmStk0; dsimp only [Arg.val] at hmStk1; c0_hstraight
    refine wp_st_u64 sB 1 (by rw [List.length_set]; omega) hmStk1
      (by dsimp only [Arg.val, rsP]; rw [hsPE]; rfl) fun m2 hmStk2 => ?_
    clear hmStk1; dsimp only [Arg.val] at hmStk2
    have hmSt2 : (bytes pW st.toBytes ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆
      array (t := i64) sB ((stkWs0.set 0 (BitVec.setWidth 64 rT)).set 1 scale) ⋆ region (sB +
      BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ LFastF fMode aW0 F)) m2 := by
      framecalc using hmStk2
    clear hmStk2; c0_hstraight; refine wp_load_state_u32 108 hmSt2 (congrArg (_ + ·) rfl)
      (by decide) st.slice_total_nodes ?_; c0_hstraight
    refine wp_loop_inv (ts := [i64, i64]) (fun (sp, _budget, ()) ml => LState d p0 pC pW pS in0 cert
      st vmT rT.toNat scale.toInt nVars aS rB aW0 fMode F sp.toNat ml) (fun (_, budget, ()) _ =>
      budget.toNat) (fun Jw hJw => ?_) (fun _ ⟨sp, budget, ⟨⟩⟩ ml hState ih => ?_)
    · c0_hstraight; exact hJw _ m2 (lstate_init hcapGe4 ha0L hs0L hmSt2 ha0B ⟨hrootLt, hrootSort⟩)
    · try dsimp only [Blocks.get]
      refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => ?_) (fun _ hJexit => ?_)
      · refine wp_join_grp_mem_l1 (fun (retV, ()) => retV = if sp = 0#64 then 1#64 else 0#64)
          (fun ⟨retV, ⟨⟩⟩ hretEq => by
            c0_hfast_nobound; subst hretEq; exact lstate_exit hsBF hState hQ)
          (fun _ hJr => ?_)
        c0_hstraight; refine wp_jnz_split' (fun h0 => ?_) (fun hne => ?_)
        · have h1 : sp = 0#64 := of_decide_eq_true h0; c0_hstraight; exact hJr _ (by simp [h1])
        · have h1 : sp ≠ 0#64 := of_decide_eq_false hne; c0_hstraight; exact hJr _ (by simp [h1])
      · c0_hstraight; refine wp_jnz_split' (fun hspPosB => ?_) (fun _ => hJexit () trivial)
        c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => hJexit () trivial)
        have hspPos : 0 < sp.toNat := by
          dsimp only [Arg.val] at hspPosB; simpa [BitVec.ult] using hspPosB
        have hbudPos : 0 < budget.toNat := by
          dsimp only [Arg.val] at hbudPosB; simpa [BitVec.ult] using hbudPosB
        have hret0_L : Q (0#64, ()) ml := hret0_state hState
        rcases hState with ⟨hspLe, aW, sW, haL, hsL, hmL, haccB, hstkK, hcons⟩
        rcases rot_views hmL with ⟨hmStkL, hmAccL, _, hmDL⟩
        let budget1 : Val i64 := budget - 1; let sp1 : Val i64 := sp - 1
        have hspSub1 : (sp - 1).toNat = sp1.toNat := rfl; have hstkCapDef : sCp = rB / 16 := rfl
        have hbud1 : budget1.toNat = budget.toNat - 1 := lfk_bv64_sub1_toNat hbudPos
        have hsp1 : sp1.toNat = sp.toNat - 1 := lfk_bv64_sub1_toNat hspPos
        have hsp1OffOk : 16 * (sp - 1).toNat + 8 < 2 ^ 64 := by
          change 16 * sp1.toNat + 8 < 2 ^ 64; omega
        c0_hstraight; refine wp_ld_u64 sB (2 * sp1.toNat) (by omega) hmStkL (stk_addr_even hsPE
          (by omega)) ?_; c0_hstraight
        refine wp_ld_u64 sB (2 * sp1.toNat + 1) (by omega) hmStkL (stk_addr_odd hsPE hsp1OffOk) ?_
        c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hscBdB => ?_)
        let tid64 := sW.getD (2 * sp1.toNat) 0#64; let tid := BitVec.setWidth 32 tid64
        let sc := sW.getD (2 * sp1.toNat + 1) 0#64
        have ⟨hscLo, hscHi⟩ := bv64_bounds52_of_ugt_false (x := sc)
          (by dsimp only [Arg.val] at hscBdB; exact hscBdB)
        have htidK0 := hstkK sp1.toNat (by omega); have htid32 : tid.toNat = tid64.toNat := by
          dsimp only [tid]; rw [BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (Nat.lt_trans htidK0.1 (Nat.lt_trans htotN_lt (by decide)))
        have htL : tid.toNat < d.nNodes := by rw [htid32]; exact htidK0.1
        have htS : LSort d aS tid.toNat := by rwa [htid32]
        have hstkK1 : LStk d sW aS sp1.toNat := fun i hi => hstkK i (by omega)
        have hpop := lpop_of_cons (by omega) htid32 hcons; c0_hstraight
        refine wp_join_grp_l1 (ts := [i32])
          (fun (mv, ()) mlV => (mv = 0#32 ∧ ml = mlV) ∨
            (mv = 1#32 ∧ LState d p0 pC pW pS in0 cert st vmT rT.toNat scale.toInt nVars aS rB
              aW0 fMode F sp1.toNat mlV))
          (fun ⟨mv, ⟨⟩⟩ mlV hmvCase => ?_) (fun _ hJm => ?_)
        · refine wp_join_grp_l1 (fun (sp', ()) m' => LState d p0 pC pW pS in0 cert st vmT rT.toNat
            scale.toInt nVars aS rB aW0 fMode F sp'.toNat m') (fun ⟨sp', ⟨⟩⟩ m' hS =>
            ih (sp', budget1, ()) m' (by dsimp only; rw [hbud1]; omega) hS) fun _ hJc => ?_
          c0_hstraight; refine wp_jnz_split' (fun hmv0B => ?_) (fun hmvNeB => ?_)
          · cases hmvCase with
            | inr hR =>
              exact absurd ((of_decide_eq_true hmv0B : mv = 0#32).symm.trans hR.1) (by decide)
            | inl hL =>
            rcases hL with ⟨_, rfl⟩
            refine wp_scale_const hScaleC hctx hmDL hstIn0 hstCert htL
              (by dsimp only [Arg.val]; exact hasLe) fun penc hpencOk => ?_
            refine wp_fwd_P1
              (fun (sp' : Val i64) (m' : Mem 64) => LState d p0 pC pW pS in0 cert st vmT rT.toNat
                scale.toInt nVars aS rB aW0 fMode F sp'.toNat m')
              (fun sp' m' h => hJc (sp', ()) m' h) fun _ hJc1 => ?_
            c0_hstraight; refine wp_jnz_split' (fun hp1B => ?_) (fun _ => ?_)
            · rcases hpencOk (of_decide_eq_true hp1B) with ⟨hpLo, hpHi, hpshLt, hpvVal⟩
              c0_hstraight
              refine wp_ld_u64 pS 0 (by omega) hmAccL (by dsimp only [Arg.val]; rfl) ?_
              c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hnvBdB => ?_)
              have ⟨hnvLo, hnvHi⟩ := bv64_bounds52_of_ugt_false
                (x := aW.getD 0 0#64 +
                  ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)))
                (by dsimp only [Arg.val] at hnvBdB; exact hnvBdB)
              c0_hstraight; refine wp_st_u64 pS 0 (by omega) hmAccL (by dsimp only [Arg.val]; rfl)
                fun mZ hmAccZ => ?_
              dsimp only [Arg.val] at hmAccZ hpvVal; c0_hstraight; apply hJc1
              exact lstate_const hnvPos (by omega) rfl haL hsL hpshLt hpLo hpHi hnvLo
                hnvHi (rot_acc_mem hmAccZ) haccB hstkK1 hpop hpvVal
            · obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htL
              have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr
              have htNr := dag_arith_typ hctx htL hnr; have hfNr := raw_opar_nat hctx htL hnr
              have hnegSc : (-sc).toInt = -sc.toInt := neg_i64_exact (by omega) (by omega)
              have hsp1_1 : ((sp - 1) + (1 : Val i64)).toNat = sp1.toNat + 1 := by
                change (sp1 + 1#64).toNat = _; bv_omega
              have hsp1_2 : ((sp - 1) + (2 : Val i64)).toNat = sp1.toNat + 2 := by
                change (sp1 + 2#64).toNat = _; bv_omega
              refine wp_naddr hAddr hdag hmDL hstIn0 hstCert
                (by dsimp only [Arg.val]; rw [hnbEq]; exact htL) ?_
              refine wp_load_nr_op_ar_l1 hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
                (congrArg (_ + ·) rfl) ?_
              c0_hstraight
              refine wp_load_nr_op_ar_l1 hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
                (congrArg (_ + ·) rfl) ?_
              c0_hstraight; refine wp_fwd_P1 _ hJc1 fun _ hJs => ?_
              refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => ?_) fun _ hJtrF => ?_
              · refine wp_join_grp_mem_l1
                  (fun (normOp, ()) => NormOpOk d in0 cert aS tid.toNat nr normOp)
                  (fun ⟨normOp, ⟨⟩⟩ hnorm => ?_) (fun _ hJnorm => ?_)
                · refine wp_fwd_P1 _ hJs fun _ hJs1 => ?_
                  refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => ?_) fun _ hJe1 => ?_
                  · refine wp_fwd_P1 _ hJs1 fun _ hJs2 => ?_
                    refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => ?_) fun _ hJe2 => ?_
                    · refine wp_fwd_P1 _ hJs2 fun _ hJs3 => ?_
                      refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => ?_) fun _ hJe3 => ?_
                      · refine wp_fwd_P1 _ hJs3 fun _ hJs4 => ?_
                        refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => ?_) fun _ hJe4 => ?_
                        · c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => hret0_L)
                          c0_hstraight; refine wp_jnz_split' (fun hopMB => ?_) (fun _ => hret0_L)
                          c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hspLtB => ?_)
                          have har2 : nr.ar = .inline2 := (arity_of_op_ar hfNr.2.2.2 har2B
                            (by decide)).2.1 rfl
                          have hopMul := norm_op_cases hfNr.2.2.1 hnorm hopMB rfl
                            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
                          have hsp1Lt : sp1.toNat < sCp := by
                            dsimp only [Arg.val] at hspLtB
                            rw [BitVec.ule, decide_eq_false_iff_not, hcVE] at hspLtB; omega
                          have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
                            rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
                            · rcases hopMul with ⟨_, ho⟩ | ⟨_, _, ho⟩ <;>
                                rw [ho] at hbad <;> exact absurd hbad (by decide)
                            · exact ⟨Nat.lt_trans h0 htL, Nat.lt_trans h1 htL⟩
                          refine wp_load_nr_a0_l1 hdag hmDL (nid := tid.toNat)
                            (by rw [hnbEq]; exact htL) rfl ?_
                          refine wp_scale_const hScaleC hctx hmDL hstIn0 hstCert
                            (by dsimp only [Arg.val]; rw [hfNr.1]; exact hchLt.1)
                            (by dsimp only [Arg.val]; exact hasLe) fun n0 hn0Ok => ?_
                          c0_hstraight; refine wp_join_grp_mem_l1
                            (fun (nenc, child, ()) => ∃ isC1 : Bool,
                              (nenc >>> 1).toNat < 0x20000000000000 ∧
                              child = (if isC1 then (rawNodeRec in0 cert tid.toNat).a0 else
                                (rawNodeRec in0 cert tid.toNat).a1) ∧
                              let ch := if isC1 then nr.a1.toNat else nr.a0.toNat
                              let pv : Int := ((nenc >>> 1).toNat : Int) - 0x10000000000000
                              if ((nvS >>> OfNat.ofNat 32) &&& 1#64) = 0#64 then
                                d.nodeSortExt ch = .int ∧
                                  ∀ ival, IsIntHom d ival → sc.toInt * ival ch = pv
                              else
                                (d.nodeSortExt ch = .int ∧
                                  ∀ ival, IsIntHom d ival → sc.toInt * ival ch = pv) ∨
                                (d.nodeSortExt ch = .real ∧ ∀ (R : Type) [RealField R]
                                  (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
                                  RealField.ofInt sc.toInt * rval ch = RealField.ofInt pv))
                            (fun ⟨nenc, child, ⟨⟩⟩ ⟨isC1, hnSh, hchEq, hnV⟩ => ?_)
                            (fun _ hJm => ?_)
                          · c0_hstraight; refine wp_st_u64 sB (2 * sp1.toNat) (by omega) hmStkL
                              (stk_addr_even hsPE (by omega)) fun mM1 hmM1 => ?_
                            dsimp only [Arg.val] at hmM1; c0_hstraight
                            refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega)
                              hmM1 (stk_addr_odd hsPE hsp1OffOk) fun mM2 hmM2 => ?_
                            dsimp only [Arg.val] at hmM2; rw [hchEq] at hmM2
                            c0_hstraight; apply hJs4; rw [hsp1_1]
                            exact lstate_mul isC1 hctx htL hnr har2 rfl hopMul hchLt
                              hnSh (by dsimp only [Arg.val] at hnV; exact hnV)
                              hsp1Lt haL hsL (rot_stk_mem hmM2) haccB hstkK1 hpop
                          · c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun _ => ?_)
                            · rcases hn0Ok (of_decide_eq_true hn0B) with ⟨_, _, hn0Sh, hn0V⟩
                              c0_hstraight
                              refine wp_load_nr_a1_l1 hdag hmDL (nid := tid.toNat)
                                (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                              c0_hstraight
                              dsimp only [Arg.val] at hn0V
                              rw [hfNr.1, UInt32.toNat_toBitVec] at hn0V
                              exact hJm _ ⟨false, hn0Sh, rfl, hn0V⟩
                            · c0_hstraight
                              refine wp_load_nr_a1_l1 hdag hmDL (nid := tid.toNat)
                                (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                              refine wp_scale_const hScaleC hctx hmDL hstIn0 hstCert
                                (by dsimp only [Arg.val]; rw [hfNr.2.1]; exact hchLt.2)
                                (by dsimp only [Arg.val]; exact hasLe) fun n1 hn1Ok => ?_
                              c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hn1B => ?_)
                              rcases hn1Ok (and1_ne0 (of_decide_eq_false hn1B)) with ⟨_, _, hn1Sh,
                                hn1V⟩
                              refine wp_load_nr_a0_l1 hdag hmDL (nid := tid.toNat)
                                (by rw [hnbEq]; exact htL) rfl ?_
                              c0_hstraight
                              dsimp only [Arg.val] at hn1V
                              rw [hfNr.2.1, UInt32.toNat_toBitVec] at hn1V
                              exact hJm _ ⟨true, hn1Sh, rfl, hn1V⟩
                        · c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => hJe4 ()
                            trivial)
                          c0_hstraight; refine wp_jnz_split' (fun hopSB => ?_) (fun _ => hJe4 ()
                            trivial)
                          c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp2B => ?_)
                          have har2 : nr.ar = .inline2 := (arity_of_op_ar hfNr.2.2.2 har2B
                            (by decide)).2.1 rfl
                          have hopSub := norm_op_cases hfNr.2.2.1 hnorm hopSB rfl
                            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
                          have hsp2Le : sp1.toNat + 2 ≤ sCp := by
                            dsimp only [Arg.val] at hsp2B
                            rw [BitVec.ult, decide_eq_false_iff_not, hcVE, hsp1_2] at hsp2B; omega
                          refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl
                            hsPE (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL
                            fun addr1 mS1 haddr1 hmS1 => ?_
                          refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega)
                            hmS1 haddr1 fun mS2 hmS2 => ?_
                          dsimp only [Arg.val] at hmS2; c0_hstraight
                          refine wp_load_nr_a1_l1 hdag (by framecalc using hmS2) (nid := tid.toNat)
                            (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                          c0_hstraight; refine wp_st_u64 sB (2 * (sp1.toNat + 1))
                            (by simp only [List.length_set]; omega) hmS2
                            (by dsimp only [Arg.val]; rw [← hsp1_1]
                                exact stk_addr_even hsPE (by rw [hsp1_1]; omega))
                            fun mS3 hmS3 => ?_
                          dsimp only [Arg.val] at hmS3; c0_hstraight
                          refine wp_st_u64 sB (2 * (sp1.toNat + 1) + 1)
                            (by simp only [List.length_set]; omega) hmS3
                            (by dsimp only [Arg.val]; rw [← hsp1_1]
                                exact stk_addr_odd hsPE (by rw [hsp1_1]; omega))
                            fun mS4 hmS4 => ?_
                          dsimp only [Arg.val] at hmS4; c0_hstraight; apply hJs4; rw [hsp1_2]
                          exact lstate_bin true hctx htL hnr har2 hopSub hnegSc hsp2Le haL hsL
                            (rot_stk_mem hmS4) haccB hstkK1 hpop
                      · c0_hstraight
                        refine wp_jnz_split' (fun har3B => ?_) (fun _ => hJe3 () trivial)
                        c0_hstraight
                        refine wp_jnz_split' (fun hopPB => ?_) (fun _ => hJe3 () trivial)
                        c0_hstraight; refine wp_load_nr_a1_l1 hdag hmDL (nid := tid.toNat)
                          (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                        c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hspPB => ?_)
                        have harP : nr.ar = .pooled := (arity_of_op_ar hfNr.2.2.2 har3B
                          (by decide)).2.2 rfl
                        have hopPAdd := norm_op_cases hfNr.2.2.1 hnorm hopPB rfl
                          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                        have hbP := hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harP
                        rcases hbP.2 with ⟨hbad, _⟩ | ⟨_, ha1Ge2, hpoolChLt⟩
                        · rcases hopPAdd with ⟨_, ho⟩ | ⟨_, _, ho⟩ <;>
                            rw [ho] at hbad <;> exact absurd hbad (by decide)
                        have hspPLe : sp1.toNat + nr.a1.toNat ≤ sCp := by
                          dsimp only [Arg.val] at hspPB
                          rw [BitVec.ult, decide_eq_false_iff_not, hcVE, hfNr.2.1] at hspPB
                          have := nr.a1.toNat_lt
                          have hA : ((sp - 1) + BitVec.setWidth 64 nr.a1.toBitVec).toNat =
                              sp1.toNat + nr.a1.toNat := by
                            change (sp1 + BitVec.setWidth 64 nr.a1.toBitVec).toNat = _
                            rw [BitVec.toNat_add, BitVec.toNat_setWidth, UInt32.toNat_toBitVec,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          rw [hA] at hspPB; omega
                        refine wp_pool_base hPoolBase
                          (by dsimp only [Arg.val]; rwa [hstIn0, hstCert])
                          (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; exact hmDL) ?_
                        exact wp_ploop hRd32 hctx htL hnr hnbEq rfl
                          (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; rfl) hsPE hsBF
                          harP ha1Ge2 hbP.1 hpoolChLt hspPLe haL hsL hmL haccB hstkK1 hpop
                          ⟨fun has0 => hopPAdd.elim (fun h => h.2) (fun h => absurd has0 h.1),
                           fun _ => hopPAdd.elim Or.inl (fun h => Or.inr h.2)⟩ hJs3
                    · c0_hstraight
                      refine wp_jnz_split' (fun har2B => ?_) (fun _ => hJe2 () trivial)
                      c0_hstraight
                      refine wp_jnz_split' (fun hopAB => ?_) (fun _ => hJe2 () trivial)
                      c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp2B => ?_)
                      have har2 : nr.ar = .inline2 :=
                        (arity_of_op_ar hfNr.2.2.2 har2B (by decide)).2.1 rfl
                      have hopAdd := norm_op_cases hfNr.2.2.1 hnorm hopAB rfl
                        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                      have hsp2Le : sp1.toNat + 2 ≤ sCp := by
                        dsimp only [Arg.val] at hsp2B
                        rw [BitVec.ult, decide_eq_false_iff_not, hcVE, hsp1_2] at hsp2B; omega
                      refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                        (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1 mA1
                        haddr1 hmA1 => ?_
                      refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega) hmA1
                        haddr1 fun mA2 hmA2 => ?_
                      dsimp only [Arg.val] at hmA2; c0_hstraight
                      refine wp_load_nr_a1_l1 hdag (by framecalc using hmA2) (nid := tid.toNat)
                        (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                      c0_hstraight; refine wp_st_u64 sB (2 * (sp1.toNat + 1))
                        (by simp only [List.length_set]; omega) hmA2
                        (by dsimp only [Arg.val]; rw [← hsp1_1]
                            exact stk_addr_even hsPE (by rw [hsp1_1]; omega))
                        fun mA3 hmA3 => ?_
                      dsimp only [Arg.val] at hmA3; c0_hstraight
                      refine wp_st_u64 sB (2 * (sp1.toNat + 1) + 1)
                        (by simp only [List.length_set]; omega) hmA3
                        (by dsimp only [Arg.val]; rw [← hsp1_1]
                            exact stk_addr_odd hsPE (by rw [hsp1_1]; omega))
                        fun mA4 hmA4 => ?_
                      dsimp only [Arg.val] at hmA4; c0_hstraight; apply hJs2; rw [hsp1_2]
                      exact lstate_bin false hctx htL hnr har2 hopAdd rfl hsp2Le haL hsL
                        (rot_stk_mem hmA4) haccB hstkK1 hpop
                  · c0_hstraight; refine wp_jnz_split' (fun har1B => ?_) (fun _ => hJe1 () trivial)
                    c0_hstraight; refine wp_jnz_split' (fun hopNB => ?_) (fun _ => hJe1 () trivial)
                    c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp1LtB => ?_)
                    have har1 : nr.ar = .inline1 :=
                      (arity_of_op_ar hfNr.2.2.2 har1B (by decide)).1 rfl
                    have hopNeg := norm_op_cases hfNr.2.2.1 hnorm hopNB rfl (Or.inl ⟨rfl, rfl, rfl⟩)
                    have hsp1Lt : sp1.toNat < sCp := by
                      dsimp only [Arg.val] at hsp1LtB
                      rw [BitVec.ule, decide_eq_false_iff_not, hcVE] at hsp1LtB; omega
                    refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                      (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1 mN1
                      haddr1 hmN1 => ?_
                    c0_hstraight; refine wp_st_u64 sB (2 * sp1.toNat + 1)
                      (by rw [List.length_set]; omega) hmN1 haddr1 fun mN2 hmN2 => ?_
                    dsimp only [Arg.val] at hmN2; c0_hstraight; apply hJs1; rw [hsp1_1]
                    exact lstate_unary false hctx htL hnr har1 hsp1Lt haL hsL (rot_stk_mem hmN2)
                      haccB hstkK1 hpop ⟨hnegSc, hopNeg⟩
                · step_lin_accum_norm_op aS, ml, d, in0, cert, tid, nr, hJnorm, hnodePack,
                    haNodesSz, htL, hSpack, hstIn0, hstCert, hmDL, hnbEq, htS, hfNr, hret0_L
              · c0_hstraight; refine wp_jnz_split' (fun hasNeB => ?_) (fun _ => hJtrF () trivial)
                c0_hstraight; refine wp_jnz_split' (fun har1B => ?_) (fun _ => hJtrF () trivial)
                c0_hstraight; refine wp_jnz_split' (fun hopTRB => ?_) (fun _ => hJtrF () trivial)
                c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp1LtB => ?_)
                have hasNe : aS ≠ 0 := fun hz => (bne_iff_ne.mp hasNeB) (BitVec.eq_of_toNat_eq hz)
                have har1 : nr.ar = .inline1 := (arity_of_op_ar hfNr.2.2.2 har1B (by decide)).1 rfl
                have hopTR : nr.op = NodeOp.toReal.toUInt16 := by
                  have h1 := congrArg BitVec.toNat (of_decide_eq_true hopTRB)
                  change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat = _ at h1
                  rw [hfNr.2.2.1] at h1; exact UInt16.toNat_inj.mp h1
                have hsp1Lt : sp1.toNat < sCp := by
                  dsimp only [Arg.val] at hsp1LtB
                  rw [BitVec.ule, decide_eq_false_iff_not, hcVE] at hsp1LtB; omega
                refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                  (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1 mT1
                  haddr1 hmT1 => ?_
                refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega) hmT1 haddr1
                  fun mT2 hmT2 => ?_
                dsimp only [Arg.val] at hmT2; c0_hstraight; apply hJs; rw [hsp1_1]
                exact lstate_unary true hctx htL hnr har1 hsp1Lt haL hsL (rot_stk_mem hmT2) haccB
                  hstkK1 hpop ⟨hasNe, hopTR, rfl⟩
          · rcases hmvCase with ⟨rfl, _⟩ | ⟨_, hS⟩
            · exact absurd rfl (of_decide_eq_false hmvNeB)
            · c0_hstraight; exact hJc (sp1, ()) mlV hS
        · c0_hstraight; refine wp_jnz_split' (fun hfmNeB => ?_) (fun hfm0B => ?_)
          · have hfmNe : fmBv ≠ 0#64 := bne_iff_ne.mp hfmNeB
            rcases hFastInfo hfmNe with ⟨htCap, htWs, rfl, hhtLo, hhtHi, hhtL, hhtM, _, _⟩
            exact wp_vloop_fast hAux32 hnvPos rfl hnvLe hhtLo hhtHi hhtL hhtM haL hsL (by omega)
              hcertFit hvmPtr hvmBnd rfl (by omega) hscLo hscHi hmL haccB hstkK1 hpop hret0_L
              (fun mv mlV h => hJm (mv, ()) mlV h)
          · have hfm0 : fmBv = 0#64 := bne_eq_false_iff_eq.mp hfm0B
            rcases hSlowInfo hfm0 with ⟨rfl, _, _⟩
            exact wp_vloop_slow hAux32 hnvPos rfl haL hsL (by omega) hcertFit hvmPtr hvmBnd rfl
              (by omega) hscLo hscHi hmL haccB hstkK1 hpop hret0_L
              (fun mv mlV h => hJm (mv, ()) mlV h)
  · c0_hstraight; refine wp_jnz_split' (fun hfmNeB => ?_) (fun hfm0B => ?_)
    · have hfmNe : fmBv ≠ 0#64 := bne_iff_ne.mp hfmNeB
      rcases hFastInfo hfmNe with ⟨htCap, htWs, _, _, _, _, hhtM, hpSEq, nd0, ovf0, dirty0, hmHdr⟩
      c0_hstraight
      refine wp_ld_u64 fscr 2 (by simp) hmHdr (by dsimp only [Arg.val]; rfl) ?_
      c0_hstraight
      refine wp_ld_u64 fscr 3 (by simp) hmHdr (by dsimp only [Arg.val]; rfl) ?_
      c0_hfast_nogrp_nobound
      exact hJfm _ ⟨hpSEq.symm, hhtM.symm⟩
    · have hfm0 : fmBv = 0#64 := bne_eq_false_iff_eq.mp hfm0B
      rcases hSlowInfo hfm0 with ⟨_, hpSEq, hhtM⟩
      c0_hfast_nogrp_nobound
      exact hJfm _ ⟨hpSEq.symm, hhtM.symm⟩
#assert_std3 cpc_lin_accum_expr_wp

local macro "step_match_lfk_zero_init" in0Ptr:ident "," certPtr:ident "," workPtr:ident ","
    scratchPtr:ident "," in0:ident "," cert:ident "," st:ident "," nVars:ident ","
    scrLen:ident "," R_hyp:ident "," F:ident "," hscrMin:ident "," hscrFit:ident ","
    hmS:ident "," mS:ident "," accZ:ident "," haZL:ident "," hmZ:ident "," hzZ:ident ","
    mlZ:ident : tactic =>
  `(tactic| (
    obtain ⟨accWs0, ha0L, hmAcc0⟩ := match_mem_of_reg $hscrMin $hscrFit $hmS
    refine wp_loop_inv (ts := [i64])
      (fun (v, ()) ml => v.toNat ≤ $nVars ∧ ∃ accZ : List (BitVec 64),
        accZ.length = $nVars ∧
        MatchAtomAccMem $in0Ptr $certPtr $workPtr $scratchPtr $in0 $cert $st $nVars
          ($scrLen - 8 * $nVars) accZ $R_hyp none $F ml ∧ ∀ i < v.toNat, accZ.getD i 0#64 = 0#64)
      (fun (v, ()) _ => $nVars - v.toNat)
      (fun _ hJv0 => by
        c0_hfast_nogrp_nobound
        exact hJv0 (0#64, ()) $mS ⟨Nat.zero_le _, accWs0, ha0L, hmAcc0,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun _ ⟨v, ⟨⟩⟩ $mlZ ⟨hvLe, $accZ, $haZL, $hmZ, $hzZ⟩ ihZ => ?_)
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
    · have hvLt : v.toNat < $nVars := lfk_bv64_ult_true hvLtB
      c0_hstraight
      refine wp_store_acc64 $scratchPtr v.toNat (by omega) (match_mem_focus_arr.mp $hmZ)
        (by dsimp only [Arg.val]; rw [bv64_mul8_idx (by omega)]) fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1
      change (array (t := i64) $scratchPtr (($accZ).set v.toNat 0#64) ⋆ _) m1 at hm1
      c0_hfast_nogrp_nobound
      have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := lfk_bv64_succ_toNat (by omega)
      refine ihZ (v + (1 : Val i64), ()) m1 (by dsimp only; rw [hv1]; omega)
        ⟨by rw [hv1]; omega, ($accZ).set v.toNat 0#64, by rw [List.length_set]; exact $haZL,
         match_mem_focus_arr.mpr hm1, fun i hi => ?_⟩
      rw [hv1] at hi; by_cases hie : i = v.toNat
      · subst hie; exact gd_eq_m2 _ _ _ _ (by omega)
      · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact $hzZ i (by omega)
    have hvEq : v.toNat = $nVars := by
      have hge := lfk_bv64_ult_false hvGeB; change $nVars ≤ v.toNat at hge; omega
    rw [hvEq] at $hzZ:ident))

local macro "step_match_lfk_tight" hypBs:ident "," hkDec:ident "," h:ident ","
    relBv:ident "," isIntAtom:ident "," hJtight:ident "," hret0_m:ident : tactic =>
  `(tactic| (
    have hkindNat : (auxRd64 $hypBs 0 &&& (255 : Val i64)).toNat =
        (auxRd64 $hypBs 0).toNat % 256 := by
      change (auxRd64 $hypBs 0 &&& 0xFF#64).toNat = _
      rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    c0_hstraight; refine wp_jnz_split' (fun hk0B => ?_) (fun _ => ?_)
    · have hkLe : ($h).kind = .le := by
        have h0 : (auxRd64 $hypBs 0).toNat % 256 = 0 := by
          rw [← hkindNat]; exact congrArg BitVec.toNat (of_decide_eq_true hk0B)
        rw [h0] at $hkDec:ident; exact (Option.some.inj $hkDec).symm
      refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact $hJtight xs h') fun _ hJt0 => ?_
      c0_hstraight; refine wp_jnz_split' (fun hr1B => ?_) (fun _ => ?_)
      · refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact hJt0 xs h') fun _ hJt1 => ?_
        c0_hstraight; refine wp_jnz_split' (fun hii1B => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          have hr1 : ($relBv).toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hr1B)
          have hii1 : $isIntAtom = true := beq_iff_eq.mpr (of_decide_eq_true hii1B)
          exact hJt1 (1#32, ()) ⟨Or.inr rfl, Or.inr ⟨rfl, hii1⟩, Or.inl ⟨hkLe, Or.inl ⟨hr1, rfl⟩⟩⟩
        · c0_hfast_nogrp_nobound
          have hr1 : ($relBv).toNat = 1 := congrArg BitVec.toNat (of_decide_eq_true hr1B)
          exact hJt1 (0#32, ()) ⟨Or.inl rfl, Or.inl rfl,
            Or.inl ⟨hkLe, Or.inr ⟨Or.inr (Or.inl hr1), rfl⟩⟩⟩
      · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hr0B => ?_)
        · c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $hret0_m)
            (fun hr2B => by
              c0_hfast_nogrp_nobound
              have hr2 : ($relBv).toNat = 2 :=
                congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr2B)
              exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl rfl,
                Or.inl ⟨hkLe, Or.inr ⟨Or.inr (Or.inr hr2), rfl⟩⟩⟩)
        · c0_hfast_nogrp_nobound
          have hr0 : ($relBv).toNat = 0 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr0B)
          exact hJt0 (0#32, ()) ⟨Or.inl rfl, Or.inl rfl,
            Or.inl ⟨hkLe, Or.inr ⟨Or.inl hr0, rfl⟩⟩⟩
    · refine wp_join_grp_mem
        (fun _ => (($h).kind = .lt ∧ ($relBv).toNat = 1) ∨ (($h).kind = .eq ∧ ($relBv).toNat = 2))
        (fun _ h' => by
          c0_hfast_nobound
          exact $hJtight (0#32, ()) ⟨Or.inl rfl, Or.inl rfl, h'.elim
            (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨h1, h2, rfl⟩))
            (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨h1, h2, rfl⟩))⟩)
        fun _ hJt2 => ?_
      c0_hstraight; refine wp_jnz_split' (fun hk1B => ?_) (fun _ => ?_)
      · have hkLt : ($h).kind = .lt := by
          have h1 : (auxRd64 $hypBs 0).toNat % 256 = 1 := by
            rw [← hkindNat]; exact congrArg BitVec.toNat (of_decide_eq_true hk1B)
          rw [h1] at $hkDec:ident; exact (Option.some.inj $hkDec).symm
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $hret0_m) (fun hr1B => ?_)
        c0_hfast_nogrp_nobound
        have hr1 : ($relBv).toNat = 1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr1B)
        exact hJt2 () (Or.inl ⟨hkLt, hr1⟩)
      · c0_hstraight
        refine wp_jnz_split' (fun hk2B => ?_) (fun _ => by c0_hfast_nobound; exact $hret0_m)
        have hkEq : ($h).kind = .eq := by
          have h2 : (auxRd64 $hypBs 0).toNat % 256 = 2 := by
            rw [← hkindNat]; exact congrArg BitVec.toNat (of_decide_eq_true hk2B)
          rw [h2] at $hkDec:ident; exact (Option.some.inj $hkDec).symm
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $hret0_m) (fun hr2B => ?_)
        c0_hfast_nogrp_nobound
        have hr2 : ($relBv).toNat = 2 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hr2B)
        exact hJt2 () (Or.inr ⟨hkEq, hr2⟩)))

local macro "step_match_lfk_rel" in0:ident "," cert:ident "," curBv:ident ","
    nr:ident "," hbNr:ident "," hneg01:term "," hctx:ident "," hcurLt:ident ","
    hnr:ident "," har2:ident "," ha0S:term "," hopRaw:term "," d:ident ","
    isIntAtom:ident "," hJrel:ident "," hret0_m:ident : tactic =>
  `(tactic| (
    have huA0 : UInt32.ofBitVec (rawNodeRec $in0 $cert ($curBv).toNat).a0 = ($nr).a0 := by
      rw [($hbNr).2.2.2.2.1, UInt32.ofBitVec_toBitVec]
    have huA1 : UInt32.ofBitVec (rawNodeRec $in0 $cert ($curBv).toNat).a1 = ($nr).a1 := by
      rw [($hbNr).2.2.2.2.2.1, UInt32.ofBitVec_toBitVec]
    c0_hstraight; refine wp_jnz_split' (fun hopLeB => ?_) (fun _ => ?_)
    · rcases cmp_op_and_rhs_sort $hctx $hcurLt $hnr $har2 $ha0S $hopRaw
        (opI := .intLe) (opR := .realLe) rfl rfl (Or.inl rfl)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hopLeB with ⟨ho, ha1S⟩
      refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact $hJrel xs h') fun _ hJb => ?_
      c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
      · c0_hfast_nogrp_nobound
        exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, ha1S,
          Or.inl ⟨ho, Or.inl ⟨lfk_eff_neg_false (of_decide_eq_true hn0B), rfl, huA0, huA1⟩⟩⟩
      · c0_hfast_nogrp_nobound
        exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, ha1S,
          Or.inl ⟨ho, Or.inr ⟨lfk_eff_neg_true $hneg01 (of_decide_eq_false hneB), rfl,
            huA1, huA0⟩⟩⟩
    · refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact $hJrel xs h') fun _ hJr1 => ?_
      c0_hstraight; refine wp_jnz_split' (fun hopLtB => ?_) (fun _ => ?_)
      · rcases cmp_op_and_rhs_sort $hctx $hcurLt $hnr $har2 $ha0S $hopRaw
          (opI := .intLt) (opR := .realLt) rfl rfl (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hopLtB with ⟨ho, ha1S⟩
        refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact hJr1 xs h') fun _ hJb => ?_
        c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
        · c0_hfast_nogrp_nobound
          exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, ha1S,
            Or.inr (Or.inl ⟨ho, Or.inl ⟨lfk_eff_neg_false (of_decide_eq_true hn0B), rfl,
              huA0, huA1⟩⟩)⟩
        · c0_hfast_nogrp_nobound
          exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, ha1S,
            Or.inr (Or.inl ⟨ho, Or.inr ⟨lfk_eff_neg_true $hneg01 (of_decide_eq_false hneB), rfl,
              huA1, huA0⟩⟩)⟩
      · refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact hJr1 xs h') fun _ hJr2 => ?_
        c0_hstraight; refine wp_jnz_split' (fun hopGeB => ?_) (fun _ => ?_)
        · rcases cmp_op_and_rhs_sort $hctx $hcurLt $hnr $har2 $ha0S $hopRaw
            (opI := .intGe) (opR := .realGe) rfl rfl (Or.inr (Or.inr (Or.inl rfl)))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hopGeB with
            ⟨ho, ha1S⟩
          refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact hJr2 xs h') fun _ hJb => ?_
          c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
          · c0_hfast_nogrp_nobound
            exact hJb (0#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, ha1S,
              Or.inr (Or.inr (Or.inl ⟨ho,
                Or.inl ⟨lfk_eff_neg_false (of_decide_eq_true hn0B), rfl, huA1, huA0⟩⟩))⟩
          · c0_hfast_nogrp_nobound
            exact hJb (1#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, ha1S,
              Or.inr (Or.inr (Or.inl ⟨ho,
                Or.inr ⟨lfk_eff_neg_true $hneg01 (of_decide_eq_false hneB), rfl,
                  huA0, huA1⟩⟩))⟩
        · refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact hJr2 xs h') fun _ hJr3 => ?_
          c0_hstraight; refine wp_jnz_split' (fun hopGtB => ?_) (fun _ => ?_)
          · rcases cmp_op_and_rhs_sort $hctx $hcurLt $hnr $har2 $ha0S $hopRaw
              (opI := .intGt) (opR := .realGt) rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hopGtB
              with ⟨ho, ha1S⟩
            refine wp_fwd_grp_P (fun xs h' => by c0_hfast_nobound; exact hJr3 xs h')
              fun _ hJb => ?_
            c0_hstraight; refine wp_jnz_split' (fun hn0B => ?_) (fun hneB => ?_)
            · c0_hfast_nogrp_nobound
              exact hJb (1#32, _, _, ()) ⟨Or.inr huA1, Or.inl huA0, ha1S,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨ho,
                  Or.inl ⟨lfk_eff_neg_false (of_decide_eq_true hn0B), rfl, huA1, huA0⟩⟩)))⟩
            · c0_hfast_nogrp_nobound
              exact hJb (0#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, ha1S,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨ho,
                  Or.inr ⟨lfk_eff_neg_true $hneg01 (of_decide_eq_false hneB), rfl,
                    huA0, huA1⟩⟩)))⟩
          · c0_hstraight
            refine wp_jnz_split' (fun hopEqB => ?_)
              (fun _ => by c0_hfast_nobound; exact $hret0_m)
            c0_hstraight
            refine wp_jnz_split' (fun hn0B => ?_) (fun _ => by c0_hfast_nobound; exact $hret0_m)
            have ho : ($nr).op = NodeOp.eq.toUInt16 := by
              have h1 := congrArg BitVec.toNat (of_decide_eq_true hopEqB); rw [($hopRaw)] at h1
              exact UInt16.toNat_inj.mp h1
            have ha1S : ($d).nodeSortExt ($nr).a1.toNat =
                if $isIntAtom then .int else .real := by
              rw [cmp_rhs_sort_of_rawDagCtx $hctx $hcurLt $hnr $har2 ho
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))),
                ($ha0S)]
            c0_hfast_nogrp_nobound
            exact hJr3 (2#32, _, _, ()) ⟨Or.inl huA0, Or.inr huA1, ha1S,
              Or.inr (Or.inr (Or.inr (Or.inr
                ⟨ho, lfk_eff_neg_false (of_decide_eq_true hn0B), rfl, huA0, huA1⟩)))⟩))

private theorem wp_match_lfk_fast_cleanup {Γ : Env} {Q : Post [i64]} {X : XPost} {mIn : Mem 64}
    {fscr accB nvBv okIn : Val i64} {htCap nd ovf remB : Nat}
    {dirty htWs : List (BitVec 32)} {accIn : List (BitVec 64)} {R_fr : Mem 64 → Prop}
    {h1 h2 h3 h4 h5 h6 h7 : _}
    (hnvPos : 0 < nvBv.toNat) (hnvLe : nvBv.toNat ≤ 0x04000001)
    (hndLe : nd ≤ 256) (hovfLe : ovf ≤ 1) (hdL : dirty.length = 256)
    (haInL : accIn.length = nvBv.toNat)
    (haccB : accB = fscr + BitVec.ofNat 64 (1056 + 4 * htCap))
    (hokIn01 : okIn = 0#64 ∨ okIn = 1#64) (hcov : LfkDirtyCovers accIn dirty nd ovf)
    (hmIn : (array (t := i64) fscr [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
        BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
      array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
      array (t := i64) accB accIn ⋆
      region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr) mIn)
    (hOut : ∀ (okOut : BitVec 64) (mOut : Mem 64), (okOut = 0#64 ∨ okOut = 1#64) →
      (LfkFastReady fscr nvBv.toNat htCap remB htWs ⋆ R_fr) mOut →
      (okOut = 1#64 → okIn = 1#64 ∧ ∀ i < nvBv.toNat, accIn.getD i 0#64 = 0#64) →
      Q (okOut, ()) mOut) :
    wp Γ Q X
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z0 =>
       .let_ (Op.mk (.mul i64) (Arg.var z0.1, Arg.imm 8, ())) fun o0 =>
       .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o0.1, ())) fun p0 =>
       .load i64 (Arg.var p0.1) fun ndBv =>
       .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun z1 =>
       .let_ (Op.mk (.mul i64) (Arg.var z1.1, Arg.imm 8, ())) fun o1 =>
       .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o1.1, ())) fun p1 =>
       .load i64 (Arg.var p1.1) fun ovfBv =>
       .group (sig := [[i64]])
         (fun _ => .cons (fun q0 =>
           .group (sig := [[i64]])
             (fun _ => .cons (fun q1 =>
               .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun s0 =>
               .let_ (Op.mk (.mul i64) (Arg.var s0.1, Arg.imm 8, ())) fun so0 =>
               .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var so0.1, ())) fun sp0 =>
               .store (Arg.imm (t := i64) 0) (Arg.var sp0.1)
                 (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun s1 =>
                  .let_ (Op.mk (.mul i64) (Arg.var s1.1, Arg.imm 8, ())) fun so1 =>
                  .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var so1.1, ())) fun sp1 =>
                  .store (Arg.imm (t := i64) 0) (Arg.var sp1.1) (.ret (Arg.var q1.1, ())))) .nil)
             fun Jcl =>
               .let_ (Op.mk (.cmp .eq i64 .bool h1) (Arg.var ovfBv, Arg.imm 0, ())) fun covf =>
               .jnz (Arg.var covf.1)
                 (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.imm 32, ())) fun dBase =>
                  .group (sig := [[i64, i64]])
                    (fun Jd => .cons (fun qd =>
                      .let_ (Op.mk (.cmp .ult i64 .bool h2) (Arg.var qd.2.1, Arg.var ndBv, ()))
                        fun cdi =>
                      .jnz (Arg.var cdi.1)
                        (.let_ (Op.mk (.mul i64) (Arg.var qd.2.1, Arg.imm 4, ())) fun doff =>
                         .let_ (Op.mk (.add i64) (Arg.var dBase.1, Arg.var doff.1, ())) fun dptr =>
                         .load i32 (Arg.var dptr.1) fun dv32 =>
                         .let_ (Op.mk (.zext 32 64) (Arg.var dv32, ())) fun dv =>
                         .group (sig := [[i64]])
                           (fun _ => .cons (fun qn =>
                             .let_ (Op.mk (.add i64) (Arg.var qd.2.1, Arg.imm 1, ())) fun di1 =>
                             .jump Jd.1 (Arg.var qn.1, Arg.var di1.1, ())) .nil)
                           fun Jdi =>
                             .let_ (Op.mk (.cmp .ult i64 .bool h3)
                               (Arg.var dv.1, Arg.var nvBv, ())) fun cdv =>
                             .jnz (Arg.var cdv.1)
                               (.let_ (Op.mk (.mul i64) (Arg.var dv.1, Arg.imm 8, ())) fun ao =>
                                .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var ao.1, ())) fun ap =>
                                .load i64 (Arg.var ap.1) fun av =>
                                .let_ (Op.mk (.cmp .ne i64 .bool h4) (Arg.var av, Arg.imm 0, ()))
                                  fun cav =>
                                .jnz (Arg.var cav.1)
                                  (.let_ (Op.mk (.mul i64) (Arg.var dv.1, Arg.imm 8, ())) fun ao2 =>
                                   .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var ao2.1, ()))
                                     fun ap2 =>
                                   .store (Arg.imm (t := i64) 0) (Arg.var ap2.1)
                                     (.jump Jdi.1 (Arg.imm 0, ())))
                                  (.jump Jdi.1 (Arg.var qd.1, ())))
                               (.jump Jdi.1 (Arg.var qd.1, ())))
                        (.jump Jcl.1 (Arg.var qd.1, ()))) .nil)
                    (fun Jd => .jump Jd.1 (Arg.var q0.1, Arg.imm 0, ())))
                 (.group (sig := [[i64, i64]])
                   (fun Jv => .cons (fun qv =>
                     .let_ (Op.mk (.cmp .ult i64 .bool h5) (Arg.var qv.2.1, Arg.var nvBv, ()))
                       fun cv =>
                     .jnz (Arg.var cv.1)
                       (.group (sig := [[i64]])
                         (fun _ => .cons (fun qn =>
                           .let_ (Op.mk (.add i64) (Arg.var qv.2.1, Arg.imm 1, ())) fun v1 =>
                           .jump Jv.1 (Arg.var qn.1, Arg.var v1.1, ())) .nil)
                         fun Jvs =>
                           .let_ (Op.mk (.mul i64) (Arg.var qv.2.1, Arg.imm 8, ())) fun ao =>
                           .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var ao.1, ())) fun ap =>
                           .load i64 (Arg.var ap.1) fun av =>
                           .let_ (Op.mk (.cmp .ne i64 .bool h6) (Arg.var av, Arg.imm 0, ()))
                             fun cav =>
                           .jnz (Arg.var cav.1)
                             (.let_ (Op.mk (.mul i64) (Arg.var qv.2.1, Arg.imm 8, ())) fun ao2 =>
                              .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var ao2.1, ())) fun ap2 =>
                              .store (Arg.imm (t := i64) 0) (Arg.var ap2.1)
                                (.jump Jvs.1 (Arg.imm 0, ())))
                             (.jump Jvs.1 (Arg.var qv.1, ())))
                       (.jump Jcl.1 (Arg.var qv.1, ()))) .nil)
                   (fun Jv => .jump Jv.1 (Arg.var q0.1, Arg.imm 1, ())))) .nil)
         fun J0 =>
           .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun a0z =>
           .let_ (Op.mk (.mul i64) (Arg.var a0z.1, Arg.imm 8, ())) fun a0o =>
           .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var a0o.1, ())) fun a0p =>
           .load i64 (Arg.var a0p.1) fun av0 =>
           .let_ (Op.mk (.cmp .ne i64 .bool h7) (Arg.var av0, Arg.imm 0, ())) fun ca0 =>
           .jnz (Arg.var ca0.1)
             (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun a0z2 =>
              .let_ (Op.mk (.mul i64) (Arg.var a0z2.1, Arg.imm 8, ())) fun a0o2 =>
              .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var a0o2.1, ())) fun a0p2 =>
              .store (Arg.imm (t := i64) 0) (Arg.var a0p2.1) (.jump J0.1 (Arg.imm 0, ())))
             (.jump J0.1 (Arg.var okIn, ()))) mIn := by
  let accOff := 1056 + 4 * htCap
  let hdr0 : List (BitVec 64) :=
    [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf, BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 accOff]
  let Frest : Mem 64 → Prop :=
    array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty ⋆
    array (t := i32) (fscr + 1056#64) htWs ⋆
    region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr
  have hndNat : (BitVec.ofNat 64 nd).toNat = nd := lfk_bv64_ofNat_lt (by omega)
  have hmFh0 : (array (t := i64) fscr hdr0 ⋆
      (array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
       array (t := i64) accB accIn ⋆ region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆
       R_fr)) mIn := by dsimp only [hdr0, accOff]; exact sep_cast hmIn (by ac_rfl)
  have hmAcc0 : (array (t := i64) accB accIn ⋆ Frest) mIn := by
    dsimp only [Frest, hdr0, accOff]; exact sep_cast hmIn (by ac_rfl)
  c0_hstraight
  refine wp_load_acc64 fscr 0 (by simp [hdr0]) hmFh0
    (by dsimp only [Arg.val]; simp) ?_
  c0_hstraight
  refine wp_load_acc64 fscr 1 (by simp [hdr0]) hmFh0 (by dsimp only [Arg.val]; rfl) ?_
  refine wp_join_grp_m2 (ts := [i64])
    (fun (ok1, ()) m1 => (ok1 = 0#64 ∨ ok1 = 1#64) ∧ ∃ acc1 : List (BitVec 64),
      acc1.length = nvBv.toNat ∧ (array (t := i64) accB acc1 ⋆ Frest) m1 ∧
      acc1.getD 0 0#64 = 0#64 ∧
      (∀ v < nvBv.toNat, 1 ≤ v → acc1.getD v 0#64 = accIn.getD v 0#64) ∧
      (ok1 = 1#64 → okIn = 1#64 ∧ accIn.getD 0 0#64 = 0#64))
    (fun ⟨ok1, ⟨⟩⟩ m1 ⟨hok1_01, acc1, ha1L, hm1, hz1_0, hrest1, hok1⟩ => ?_)
    (fun _ hJ0 => ?_)
  · refine wp_join_grp_m2 (ts := [i64])
      (fun (ok2, ()) m2 => (ok2 = 0#64 ∨ ok2 = 1#64) ∧ ∃ acc2 : List (BitVec 64),
        acc2.length = nvBv.toNat ∧ (array (t := i64) accB acc2 ⋆ Frest) m2 ∧
        (∀ v < nvBv.toNat, acc2.getD v 0#64 = 0#64) ∧
        (ok2 = 1#64 → okIn = 1#64 ∧ ∀ v < nvBv.toNat, accIn.getD v 0#64 = 0#64))
      (fun ⟨ok2, ⟨⟩⟩ m2 ⟨hok2_01, acc2, ha2L, hm2, hz2All, hok2⟩ => ?_)
      (fun _ hJcl => ?_)
    · have hmFh2 : (array (t := i64) fscr hdr0 ⋆
          (array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
           array (t := i64) accB acc2 ⋆ region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆
           R_fr)) m2 := by dsimp only [Frest] at hm2; exact sep_cast hm2 (by ac_rfl)
      c0_hstraight
      refine wp_store_acc64 fscr 0 (by simp [hdr0]) hmFh2
        (by dsimp only [Arg.val]; simp) fun m3 hm3 => ?_
      dsimp only [Arg.val] at hm3; c0_hstraight
      refine wp_store_acc64 fscr 1 (by simp [hdr0]) hm3
        (by dsimp only [Arg.val]; rfl) fun m4 hm4 => ?_
      dsimp only [Arg.val] at hm4; c0_hfast_nobound
      have hregP : accB + BitVec.ofNat 64 (8 * nvBv.toNat) =
          fscr + BitVec.ofNat 64 (accOff + 8 * nvBv.toNat) := by
        rw [haccB]; exact ptr_add_ofNat_assoc ..
      have hset01 : (hdr0.set 0 (0 : Val i64)).set 1 (0 : Val i64) =
          [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 (htCap - 1),
           BitVec.ofNat 64 accOff] := rfl
      rw [hset01, hregP] at hm4
      have hmR : (LfkFastScrAt fscr nvBv.toNat htCap 0 0 remB dirty htWs acc2 ⋆ R_fr) m4 := by
        unfold LfkFastScrAt; dsimp only; rw [← haccB]; dsimp only [accOff] at hm4
        exact sep_cast hm4 (by ac_rfl)
      exact hOut ok2 m4 hok2_01 (sep_lfast_ready_intro hdL ha2L hz2All hmR) hok2
    · c0_hstraight; refine wp_jnz_split' (fun hovf0B => ?_) (fun _ => ?_)
      · have hovf0 : ovf = 0 := by
          have h1 := congrArg BitVec.toNat (of_decide_eq_true hovf0B)
          change (BitVec.ofNat 64 ovf).toNat = 0 at h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
        subst hovf0; c0_hstraight
        refine wp_loop_inv (ts := [i64, i64])
          (fun (okL, di, ()) ml => (okL = 0#64 ∨ okL = 1#64) ∧ di.toNat ≤ nd ∧
            ∃ accL : List (BitVec 64), accL.length = nvBv.toNat ∧
              (array (t := i64) accB accL ⋆ Frest) ml ∧ accL.getD 0 0#64 = 0#64 ∧
              (∀ i < di.toNat, (dirty.getD i 0#32).toNat < nvBv.toNat →
                accL.getD (dirty.getD i 0#32).toNat 0#64 = 0#64) ∧
              (∀ v < nvBv.toNat, accL.getD v 0#64 = 0#64 ∨ accL.getD v 0#64 = accIn.getD v 0#64) ∧
              (okL = 1#64 → okIn = 1#64 ∧ ∀ v < nvBv.toNat, accL.getD v 0#64 = accIn.getD v 0#64))
          (fun (_, di, ()) _ => nd - di.toNat)
          (fun _ hJd0 => by
            c0_hfast_nogrp_nobound
            refine hJd0 (ok1, 0#64, ()) m1 ⟨hok1_01, Nat.zero_le _, acc1, ha1L, hm1, hz1_0,
              fun _ hi => absurd hi (Nat.not_lt_zero _), fun v hv => ?_, fun h1 => ?_⟩
            · by_cases hv0 : v = 0
              · subst hv0; exact Or.inl hz1_0
              · exact Or.inr (hrest1 v hv (by omega))
            · refine ⟨(hok1 h1).1, fun v hv => ?_⟩
              by_cases hv0 : v = 0
              · subst hv0; rw [hz1_0, (hok1 h1).2]
              · exact hrest1 v hv (by omega))
          (fun _ ⟨okL, di, ⟨⟩⟩ ml ⟨hokL01, hdiLe, accL, haLL, hmL, hzL0, hdzL, hsubL, hokL⟩ ihD =>
            ?_)
        (try dsimp only [Blocks.get]); c0_hstraight
        refine wp_jnz_split' (fun hdiLtB => ?_) (fun hdiGeB => ?_)
        · have hdiLt : di.toNat < nd := by
            have h1 := lfk_bv64_ult_true hdiLtB
            change di.toNat < (BitVec.ofNat 64 nd).toNat at h1; rwa [hndNat] at h1
          have hmDirtyL : (array (t := i32) (fscr + 32#64) dirty ⋆
              (array (t := i64) accB accL ⋆ array (t := i64) fscr hdr0 ⋆
               array (t := i32) (fscr + 1056#64) htWs ⋆
               region (accB + BitVec.ofNat 64 (8 * nvBv.toNat)) remB ⋆ R_fr)) ml := by
            dsimp only [Frest] at hmL; exact sep_cast hmL (by ac_rfl)
          c0_hstraight
          refine wp_load_u32_m2 (fscr + 32#64) di.toNat (by omega) hmDirtyL
            (by dsimp only [Arg.val]; rw [bv64_mul4_idx_m2 (by omega)]; rfl) ?_
          c0_hstraight
          let dvBv : BitVec 64 := BitVec.setWidth 64 (dirty.getD di.toNat 0#32)
          have hdvNat : dvBv.toNat = (dirty.getD di.toNat 0#32).toNat := by
            dsimp only [dvBv]; rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (Nat.lt_trans (dirty.getD di.toNat 0#32).isLt (by decide))
          have hdi1 : (di + (1 : Val i64)).toNat = di.toNat + 1 :=
            lfk_bv64_succ_toNat (by omega)
          refine wp_join_grp_m2 (ts := [i64])
            (fun (okN, ()) mN => (okN = 0#64 ∨ okN = 1#64) ∧ ∃ accN : List (BitVec 64),
              accN.length = nvBv.toNat ∧ (array (t := i64) accB accN ⋆ Frest) mN ∧
              accN.getD 0 0#64 = 0#64 ∧
              (∀ i < di.toNat + 1, (dirty.getD i 0#32).toNat < nvBv.toNat →
                accN.getD (dirty.getD i 0#32).toNat 0#64 = 0#64) ∧
              (∀ v < nvBv.toNat, accN.getD v 0#64 = 0#64 ∨ accN.getD v 0#64 = accIn.getD v 0#64) ∧
              (okN = 1#64 → okIn = 1#64 ∧ ∀ v < nvBv.toNat, accN.getD v 0#64 = accIn.getD v 0#64))
            (fun ⟨okN, ⟨⟩⟩ mN ⟨hokN01, accN, haNL, hmN, hzN0, hdzN, hsubN, hokN⟩ => by
              c0_hfast_nogrp_nobound
              exact ihD (okN, di + (1 : Val i64), ()) mN (by dsimp only; rw [hdi1]; omega)
                ⟨hokN01, by rw [hdi1]; omega, accN, haNL, hmN, hzN0, by rw [hdi1]; exact hdzN,
                 hsubN, hokN⟩)
            (fun _ hJdi => ?_)
          c0_hstraight; refine wp_jnz_split' (fun hdvLtB => ?_) (fun hdvGeB => ?_)
          · have hdvLt : (dirty.getD di.toNat 0#32).toNat < nvBv.toNat := by
              have h1 := lfk_bv64_ult_true hdvLtB; rwa [← hdvNat]
            c0_hstraight
            refine wp_load_acc64 accB (dirty.getD di.toNat 0#32).toNat (by omega) hmL
              (by dsimp only [Arg.val]; rw [bv64_mul8_idx (by rw [hdvNat]; omega), hdvNat]) ?_
            c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hdv0B => ?_)
            · c0_hstraight
              refine wp_store_acc64 accB (dirty.getD di.toNat 0#32).toNat (by omega) hmL
                (by dsimp only [Arg.val]; rw [bv64_mul8_idx (by rw [hdvNat]; omega), hdvNat])
                fun mN hmN => ?_
              dsimp only [Arg.val] at hmN; c0_hfast_nogrp_nobound
              refine hJdi (0#64, ()) mN ⟨Or.inl rfl, accL.set (dirty.getD di.toNat 0#32).toNat
                0#64, by rw [List.length_set]; exact haLL, hmN, ?_, ?_, ?_,
                fun h => absurd h (by decide)⟩
              · by_cases h0 : (dirty.getD di.toNat 0#32).toNat = 0
                · rw [h0]; exact gd_eq_m2 _ _ _ _ (by omega)
                · rw [gd_ne_m2 _ _ _ _ _ h0]; exact hzL0
              · intro i hi hlt
                by_cases hie : (dirty.getD i 0#32).toNat = (dirty.getD di.toNat 0#32).toNat
                · rw [hie]; exact gd_eq_m2 _ _ _ _ (by omega)
                · have hil : i < di.toNat := by
                    by_cases he : i = di.toNat
                    · subst he; exact absurd rfl hie
                    · omega
                  rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact hdzL i hil hlt
              · intro v hv
                by_cases hve : v = (dirty.getD di.toNat 0#32).toNat
                · subst hve; exact Or.inl (gd_eq_m2 _ _ _ _ (by omega))
                · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hve)]; exact hsubL v hv
            · have hdv0 : accL.getD (dirty.getD di.toNat 0#32).toNat 0#64 = 0#64 :=
                bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hdv0B; exact hdv0B)
              c0_hfast_nogrp_nobound
              refine hJdi (okL, ()) ml ⟨hokL01, accL, haLL, hmL, hzL0, fun i hi hlt => ?_,
                hsubL, hokL⟩
              by_cases hil : i < di.toNat
              · exact hdzL i hil hlt
              · have hie : i = di.toNat := by omega
                subst hie; exact hdv0
          · have hdvGe : nvBv.toNat ≤ (dirty.getD di.toNat 0#32).toNat := by
              have h1 := lfk_bv64_ult_false hdvGeB
              change nvBv.toNat ≤ dvBv.toNat at h1; omega
            c0_hfast_nogrp_nobound
            refine hJdi (okL, ()) ml ⟨hokL01, accL, haLL, hmL, hzL0, fun i hi hlt => ?_,
              hsubL, hokL⟩
            by_cases hil : i < di.toNat
            · exact hdzL i hil hlt
            · have hie : i = di.toNat := by omega
              subst hie; omega
        · have hdiEq : di.toNat = nd := by
            have h1 := lfk_bv64_ult_false hdiGeB
            change (BitVec.ofNat 64 nd).toNat ≤ di.toNat at h1; rw [hndNat] at h1; omega
          rw [hdiEq] at hdzL
          rcases fast_cleanup_dirty_done haInL hcov hzL0 hdzL hsubL hokL with ⟨hAllZ, hOkOrig⟩
          c0_hfast_nogrp_nobound
          exact hJcl (okL, ()) ml ⟨hokL01, accL, haLL, hmL, hAllZ, hOkOrig⟩
      · refine wp_loop_inv (ts := [i64, i64])
          (fun (okL, v, ()) ml => (okL = 0#64 ∨ okL = 1#64) ∧ 1 ≤ v.toNat ∧ v.toNat ≤ nvBv.toNat ∧
            ∃ accL : List (BitVec 64), accL.length = nvBv.toNat ∧
              (array (t := i64) accB accL ⋆ Frest) ml ∧
              (∀ i < v.toNat, accL.getD i 0#64 = 0#64) ∧
              (∀ i < nvBv.toNat, v.toNat ≤ i → accL.getD i 0#64 = accIn.getD i 0#64) ∧
              (okL = 1#64 → okIn = 1#64 ∧ ∀ i < v.toNat, accIn.getD i 0#64 = 0#64))
          (fun (_, v, ()) _ => nvBv.toNat - v.toNat)
          (fun _ hJv0 => by
            c0_hfast_nogrp_nobound
            have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
            refine hJv0 (ok1, 1#64, ()) m1 ⟨hok1_01, by decide, hnvPos, acc1, ha1L, hm1,
              fun i hi => by have hi0 : i = 0 := by omega
                             subst hi0; exact hz1_0,
              hrest1, fun h1 => ⟨(hok1 h1).1, fun i hi => by
                have hi0 : i = 0 := by omega
                subst hi0; exact (hok1 h1).2⟩⟩)
          (fun _ ⟨okL, v, ⟨⟩⟩ ml ⟨hokL01, hv1Ge, hvLe, accL, haLL, hmL, hzL, hrestL, hokL⟩ ihV =>
            ?_)
        (try dsimp only [Blocks.get]); c0_hstraight
        refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
        · have hvLt : v.toNat < nvBv.toNat := lfk_bv64_ult_true hvLtB
          have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := lfk_bv64_succ_toNat (by omega)
          refine wp_join_grp_m2 (ts := [i64])
            (fun (okN, ()) mN => (okN = 0#64 ∨ okN = 1#64) ∧ ∃ accN : List (BitVec 64),
              accN.length = nvBv.toNat ∧ (array (t := i64) accB accN ⋆ Frest) mN ∧
              (∀ i < v.toNat + 1, accN.getD i 0#64 = 0#64) ∧
              (∀ i < nvBv.toNat, v.toNat + 1 ≤ i → accN.getD i 0#64 = accIn.getD i 0#64) ∧
              (okN = 1#64 → okIn = 1#64 ∧ ∀ i < v.toNat + 1, accIn.getD i 0#64 = 0#64))
            (fun ⟨okN, ⟨⟩⟩ mN ⟨hokN01, accN, haNL, hmN, hzN, hrestN, hokN⟩ => by
              c0_hfast_nogrp_nobound
              exact ihV (okN, v + (1 : Val i64), ()) mN (by dsimp only; rw [hv1]; omega)
                ⟨hokN01, by rw [hv1]; omega, by rw [hv1]; omega, accN, haNL, hmN,
                 by rw [hv1]; exact hzN, by rw [hv1]; exact hrestN, by rw [hv1]; exact hokN⟩)
            (fun _ hJv => ?_)
          c0_hstraight
          refine wp_load_acc64 accB v.toNat (by omega) hmL
            (by dsimp only [Arg.val]; rw [bv64_mul8_idx (by omega)]) ?_
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hv0B => ?_)
          · c0_hstraight
            refine wp_store_acc64 accB v.toNat (by omega) hmL
              (by dsimp only [Arg.val]; rw [bv64_mul8_idx (by omega)]) fun mN hmN => ?_
            dsimp only [Arg.val] at hmN; c0_hfast_nogrp_nobound
            refine hJv (0#64, ()) mN ⟨Or.inl rfl, accL.set v.toNat 0#64,
              by rw [List.length_set]; exact haLL, hmN,
              fun i hi => ?_, fun i hi1 hi2 => ?_, fun h => absurd h (by decide)⟩
            · by_cases hie : i = v.toNat
              · subst hie; exact gd_eq_m2 _ _ _ _ (by omega)
              · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact hzL i (by omega)
            · rw [gd_ne_m2 _ _ _ _ _ (by omega)]; exact hrestL i hi1 (by omega)
          · have hv0 : accIn.getD v.toNat 0#64 = 0#64 := by
              have h1 : accL.getD v.toNat 0#64 = 0#64 :=
                bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hv0B; exact hv0B)
              rwa [hrestL v.toNat hvLt (Nat.le_refl _)] at h1
            c0_hfast_nogrp_nobound
            refine hJv (okL, ()) ml ⟨hokL01, accL, haLL, hmL, fun i hi => ?_,
              fun i hi1 hi2 => hrestL i hi1 (by omega), fun h1 => ⟨(hokL h1).1, fun i hi => ?_⟩⟩
            · by_cases hie : i = v.toNat
              · subst hie; rw [hrestL v.toNat hvLt (Nat.le_refl _)]; exact hv0
              · exact hzL i (by omega)
            · by_cases hie : i = v.toNat
              · subst hie; exact hv0
              · exact (hokL h1).2 i (by omega)
        · have hvEq : v.toNat = nvBv.toNat := by
            have h1 := lfk_bv64_ult_false hvGeB; omega
          rw [hvEq] at hzL hokL; c0_hfast_nogrp_nobound
          exact hJcl (okL, ()) ml ⟨hokL01, accL, haLL, hmL, hzL, hokL⟩
  · c0_hstraight
    refine wp_load_acc64 accB 0 (by omega) hmAcc0 (by dsimp only [Arg.val]; simp) ?_
    c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun ha0B => ?_)
    · c0_hstraight
      refine wp_store_acc64 accB 0 (by omega) hmAcc0 (by dsimp only [Arg.val]; simp)
        fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1; c0_hfast_nogrp_nobound
      exact hJ0 (0#64, ()) m1 ⟨Or.inl rfl, accIn.set 0 0#64,
        by rw [List.length_set]; exact haInL, hm1,
        gd_eq_m2 _ 0 _ _ (by omega), fun v hv hv1 => gd_ne_m2 _ 0 v _ _ (by omega),
        fun h => absurd h (by decide)⟩
    · have ha0 : accIn.getD 0 0#64 = 0#64 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at ha0B; exact ha0B)
      c0_hfast_nogrp_nobound
      exact hJ0 (okIn, ()) mIn ⟨hokIn01, accIn, haInL, hmAcc0, ha0, fun _ _ _ => rfl,
        fun h1 => ⟨h1, ha0⟩⟩

private theorem wp_match_lfk_hyp_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m3' : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {pC hypPtr fscr accB nvBv fmBv ok2 ntBv : Val i64} {d : DagView}
    {cert hypBs : List UInt8} {h : Linarith.LinHyp} {vmapTids : List UInt32}
    {auxOff arithSort tight : Nat} {scale g : Int} {aTid bTid : UInt32}
    {acc3' : List (BitVec 64)} {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {R_hyp F_rest : Mem 64 → Prop} {Jhyp : Cont [i64]}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 : _}
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hhypCase : (hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
      (∃ hypOff : Nat, R_hyp = emp ∧ hypPtr = pC + BitVec.ofNat 64 (auxOff + hypOff) ∧
        auxOff + hypOff + hypBs.length ≤ cert.length ∧
        hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length))
    (hhLenNt : 8 * (1 + 2 * h.terms.length) ≤ hypBs.length)
    (hhypFitLen : hypBs.length < 2 ^ 64)
    (htermsEq : h.terms = (List.range h.terms.length).map fun j =>
      { var := (auxRd64 hypBs (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 hypBs (8 * (2 + 2 * j))).toInt })
    (hntNat : ntBv.toNat = h.terms.length)
    (hnvLe : nvBv.toNat ≤ 0x04000001) (hvmapLen : vmapTids.length = nvBv.toNat - 1)
    (hfm0 : fmBv = 0#64 → fMode = none)
    (hfm1 : fmBv ≠ 0#64 → ∃ htCap htWs, fMode = some (fscr, htCap, htWs) ∧
      16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
      accB = fscr + BitVec.ofNat 64 (1056 + 4 * htCap))
    (hok2_01 : ok2 = 0#64 ∨ ok2 = 1#64) (ha3'L : acc3'.length = nvBv.toNat)
    (hm3' : (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB acc3' ⋆
      MatchFastF fMode acc3' F_rest) m3')
    (hok3' : ok2 = 1#64 → LfkAccBnd acc3' nvBv.toNat ∧
      MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid acc3' (h.terms.take 0))
    (hJhyp : ∀ (ok3 : BitVec 64) (mlF : Mem 64), (ok3 = 0#64 ∨ ok3 = 1#64) →
      (∃ accF : List (BitVec 64), accF.length = nvBv.toNat ∧
        (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accF ⋆
          MatchFastF fMode accF F_rest) mlF ∧
        (ok3 = 1#64 → (∀ k (hk : k < h.terms.length), (h.terms[k]'hk).var < nvBv.toNat) ∧
          MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid accF h.terms)) →
      Jhyp (ok3, ()) mlF) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i64 .bool h1) (Arg.var ok2, Arg.imm 1, ())) fun cok =>
       .jnz (Arg.var cok.1)
         (.group (sig := [[i64, i64]])
           (fun Jj => .cons (fun q =>
             .let_ (Op.mk (.cmp .ult i64 .bool h2) (Arg.var q.2.1, Arg.var ntBv, ())) fun cj =>
             .jnz (Arg.var cj.1)
               (.let_ (Op.mk (.cmp .eq i64 .bool h3) (Arg.var q.1, Arg.imm 1, ())) fun co =>
                .jnz (Arg.var co.1)
                  (.let_ (Op.mk (.shl i64) (Arg.var q.2.1, Arg.imm 1, ())) fun j2a =>
                   .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var j2a.1, ())) fun o1a =>
                   .let_ (Op.mk (.shl i64) (Arg.var o1a.1, Arg.imm 3, ())) fun o1b =>
                   .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
                     (Arg.var hypPtr, Arg.var o1b.1, ()) fun tv =>
                   .let_ (Op.mk (.shl i64) (Arg.var q.2.1, Arg.imm 1, ())) fun j2b =>
                   .let_ (Op.mk (.add i64) (Arg.imm 2, Arg.var j2b.1, ())) fun o2a =>
                   .let_ (Op.mk (.shl i64) (Arg.var o2a.1, Arg.imm 3, ())) fun o2b =>
                   .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
                     (Arg.var hypPtr, Arg.var o2b.1, ()) fun tc =>
                   .group (sig := [[i64]])
                     (fun _ => .cons (fun qn =>
                       .let_ (Op.mk (.add i64) (Arg.var q.2.1, Arg.imm 1, ())) fun j1 =>
                       .jump Jj.1 (Arg.var qn.1, Arg.var j1.1, ())) .nil)
                     fun Jst =>
                       .let_ (Op.mk (.cmp .uge i64 .bool h4)
                         (Arg.var tv.1, Arg.var nvBv, ())) fun ctv =>
                       .jnz (Arg.var ctv.1) (.jump Jst.1 (Arg.imm 0, ()))
                         (.let_ (Op.mk (.add i64) (Arg.var tc.1, Arg.imm 4503599627370495, ()))
                           fun tcS =>
                          .let_ (Op.mk (.cmp .ugt i64 .bool h5)
                            (Arg.var tcS.1, Arg.imm 9007199254740990, ())) fun ctc =>
                          .jnz (Arg.var ctc.1) (.jump Jst.1 (Arg.imm 0, ()))
                            (.let_ (Op.mk (.mul i64) (Arg.var tv.1, Arg.imm 8, ())) fun ao =>
                             .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var ao.1, ())) fun ap =>
                             .load i64 (Arg.var ap.1) fun av =>
                             .let_ (Op.mk (.sub i64) (Arg.var av, Arg.var tc.1, ())) fun nv =>
                             .group (sig := [[i64]])
                               (fun _ => .cons (fun qn2 => .jump Jst.1 (Arg.var qn2.1, ())) .nil)
                               fun Jst2 =>
                                 .let_ (Op.mk (.add i64)
                                   (Arg.var nv.1, Arg.imm 4503599627370495, ())) fun nvS =>
                                 .let_ (Op.mk (.cmp .ugt i64 .bool h6)
                                   (Arg.var nvS.1, Arg.imm 9007199254740990, ())) fun cnv =>
                                 .jnz (Arg.var cnv.1) (.jump Jst2.1 (Arg.imm 0, ()))
                                   (.let_ (Op.mk (.mul i64) (Arg.var tv.1, Arg.imm 8, ()))
                                      fun ao2 =>
                                    .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var ao2.1, ()))
                                      fun ap2 =>
                                    .store (Arg.var nv.1) (Arg.var ap2.1)
                                      (.group (sig := [[]])
                                        (fun _ => .cons (fun _ => .jump Jst2.1 (Arg.var q.1, ()))
                                          .nil)
                                        fun Jd =>
                                          .let_ (Op.mk (.cmp .ne i64 .bool h7)
                                            (Arg.var fmBv, Arg.imm 0, ())) fun cfm =>
                                          .jnz (Arg.var cfm.1)
                                            (.let_ (Op.mk (.cmp .ne i64 .bool h8)
                                              (Arg.var tv.1, Arg.imm 0, ())) fun ctv0 =>
                                             .jnz (Arg.var ctv0.1)
                                               (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ()))
                                                  fun z0 =>
                                                .let_ (Op.mk (.mul i64)
                                                  (Arg.var z0.1, Arg.imm 8, ())) fun o0 =>
                                                .let_ (Op.mk (.add i64)
                                                  (Arg.var fscr, Arg.var o0.1, ())) fun p0a =>
                                                .load i64 (Arg.var p0a.1) fun nd =>
                                                .group (sig := [[]])
                                                  (fun _ => .cons (fun _ => .jump Jd.1 ()) .nil)
                                                  fun Jnd =>
                                                    .let_ (Op.mk (.cmp .ult i64 .bool h9)
                                                      (Arg.var nd, Arg.imm 256, ())) fun cnd =>
                                                    .jnz (Arg.var cnd.1)
                                                      (.let_ (Op.mk (.add i64)
                                                        (Arg.var fscr, Arg.imm 32, ())) fun pD =>
                                                       .let_ (Op.mk (.mul i64)
                                                         (Arg.var nd, Arg.imm 4, ())) fun dOff =>
                                                       .let_ (Op.mk (.add i64)
                                                         (Arg.var pD.1, Arg.var dOff.1, ()))
                                                         fun dAd =>
                                                       .let_ (Op.mk (.trunc 64 32)
                                                         (Arg.var tv.1, ())) fun tvT =>
                                                       .store (Arg.var tvT.1) (Arg.var dAd.1)
                                                         (.let_ (Op.mk (.sext 32 64)
                                                            (Arg.imm 0, ())) fun z1 =>
                                                          .let_ (Op.mk (.mul i64)
                                                            (Arg.var z1.1, Arg.imm 8, ())) fun o1 =>
                                                          .let_ (Op.mk (.add i64)
                                                            (Arg.var fscr, Arg.var o1.1, ()))
                                                            fun p0b =>
                                                          .let_ (Op.mk (.add i64)
                                                            (Arg.var nd, Arg.imm 1, ())) fun nd1 =>
                                                          .store (Arg.var nd1.1) (Arg.var p0b.1)
                                                            (.jump Jnd.1 ())))
                                                      (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ()))
                                                        fun z2 =>
                                                       .let_ (Op.mk (.mul i64)
                                                         (Arg.var z2.1, Arg.imm 8, ())) fun o2 =>
                                                       .let_ (Op.mk (.add i64)
                                                         (Arg.var fscr, Arg.var o2.1, ())) fun pO =>
                                                       .store (Arg.imm (t := i64) 1) (Arg.var pO.1)
                                                         (.jump Jnd.1 ())))
                                               (.jump Jd.1 ()))
                                            (.jump Jd.1 ()))))))
                  (.jump Jhyp (Arg.var q.1, ())))
               (.jump Jhyp (Arg.var q.1, ()))) .nil)
           (fun Jj => .jump Jj.1 (Arg.var ok2, Arg.imm 0, ())))
         (.jump Jhyp (Arg.var ok2, ()))) m3' := by
  c0_hstraight
  refine wp_jnz_split' (fun hok2B => ?_) (fun hok2NB => ?_)
  · have hok2_1 : ok2 = 1#64 := of_decide_eq_true hok2B
    rcases hok3' hok2_1 with ⟨hacc3'B, hsum0'⟩
    refine wp_loop_inv (ts := [i64, i64])
      (fun (okL, j, ()) mlJ => (okL = 0#64 ∨ okL = 1#64) ∧
        ∃ (hjLe : j.toNat ≤ h.terms.length),
          ∃ accJ : List (BitVec 64), accJ.length = nvBv.toNat ∧
            (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ ⋆
              MatchFastF fMode accJ F_rest) mlJ ∧
            (okL = 1#64 →
              (∀ k (hk : k < j.toNat),
                (h.terms[k]'(Nat.lt_of_lt_of_le hk hjLe)).var < nvBv.toNat) ∧
              LfkAccBnd accJ nvBv.toNat ∧
              MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid
                accJ (h.terms.take j.toNat)))
      (fun (_, j, ()) _ => h.terms.length - j.toNat)
      (fun _ hJj => by
        c0_hfast_nogrp_nobound
        exact hJj (ok2, 0#64, ()) m3' ⟨hok2_01, Nat.zero_le _, acc3', ha3'L, hm3', fun _ =>
          ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), hacc3'B, hsum0'⟩⟩)
      (fun _ ⟨okL, j, ⟨⟩⟩ mlJ ⟨hokL01, hjLe, accJ, haJL, hmJ, hokLOk⟩ ihJ => ?_)
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : j.toNat < h.terms.length := by
        dsimp only [Arg.val] at hjLtB; rw [BitVec.ult, decide_eq_true_eq] at hjLtB
        exact Nat.lt_of_lt_of_eq hjLtB hntNat
      c0_hstraight; refine wp_jnz_split' (fun hok1B => ?_) (fun hokNB => ?_)
      · have hokL1 : okL = 1#64 := of_decide_eq_true hok1B
        rcases hokLOk hokL1 with ⟨hvarsJ, haccJB, hsumJ⟩
        rcases bv64_hyp_off1 (j := j) (by omega) with ⟨hoff1, hoff2⟩
        have hmJHyp : (bytes pC cert ⋆ R_hyp ⋆
            (array (t := i64) accB accJ ⋆ MatchFastF fMode accJ F_rest)) mlJ :=
          sep_cast hmJ (by ac_rfl)
        c0_hstraight
        refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmJHyp
          (by dsimp only [Arg.val]; rw [hoff1]; omega) ?_; c0_hstraight
        refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmJHyp
          (by dsimp only [Arg.val]; rw [hoff2]; omega) ?_
        let tvBv := auxRd64 hypBs (((1 : Val i64) + (j <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat
        let tcBv := auxRd64 hypBs (((2 : Val i64) + (j <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat
        have hj1 : (j + (1 : Val i64)).toNat = j.toNat + 1 :=
          lfk_bv64_succ_toNat (by have := ntBv.isLt; omega)
        have htermJ : h.terms[j.toNat]'hjLt = ⟨tvBv.toNat, tcBv.toInt⟩ := by
          have hget := congrArg (·[j.toNat]?) htermsEq
          rw [List.getElem?_eq_getElem hjLt, List.getElem?_map, List.getElem?_range hjLt] at hget
          have h1 := Option.some.inj hget
          dsimp only [tvBv, tcBv]; rw [hoff1, hoff2]; exact h1
        refine wp_join_grp_m2 (ts := [i64])
          (fun (okN, ()) mN => (okN = 0#64 ∨ okN = 1#64) ∧ ∃ accN : List (BitVec 64),
            accN.length = nvBv.toNat ∧
            (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accN ⋆
              MatchFastF fMode accN F_rest) mN ∧
            (okN = 1#64 →
              (∀ k (hk : k < j.toNat + 1), (h.terms[k]'(by omega)).var < nvBv.toNat) ∧
              LfkAccBnd accN nvBv.toNat ∧
              MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid
                accN (h.terms.take (j.toNat + 1))))
          (fun ⟨okN, ⟨⟩⟩ mN ⟨hokN01, accN, haNL, hmN, hokNOk⟩ => by
            c0_hfast_nogrp_nobound
            exact ihJ (okN, j + (1 : Val i64), ()) mN (by dsimp only; rw [hj1]; omega)
              ⟨hokN01, by rw [hj1]; omega, accN, haNL, hmN, fun h1 =>
                ⟨fun k hk => (hokNOk h1).1 k (by rw [← hj1]; exact hk), (hokNOk h1).2.1,
                 by rw [hj1]; exact (hokNOk h1).2.2⟩⟩)
          (fun _ hJst => ?_)
        c0_hstraight
        refine wp_jnz_split'
          (fun _ => by
            c0_hfast_nogrp_nobound
            exact hJst (0#64, ()) mlJ ⟨Or.inl rfl, accJ, haJL, hmJ, fun h => absurd h (by decide)⟩)
          fun htvLtB => ?_; c0_hstraight
        refine wp_jnz_split'
          (fun _ => by
            c0_hfast_nogrp_nobound
            exact hJst (0#64, ()) mlJ ⟨Or.inl rfl, accJ, haJL, hmJ, fun h => absurd h (by decide)⟩)
          fun htcBndB => ?_
        have htvLt : tvBv.toNat < nvBv.toNat := by
          dsimp only [Arg.val] at htvLtB; rw [BitVec.ule, decide_eq_false_iff_not] at htvLtB
          change ¬ nvBv.toNat ≤ tvBv.toNat at htvLtB; omega
        have htvFit : 8 * tvBv.toNat < 2 ^ 64 := by
          have : tvBv.toNat < 0x04000001 := Nat.lt_of_lt_of_le htvLt hnvLe; omega
        rcases bv64_bounds52_of_ugt_false (x := tcBv) htcBndB with ⟨htcLo, htcHi⟩
        have hmJA : (array (t := i64) accB accJ ⋆
            (bytes pC cert ⋆ R_hyp ⋆ MatchFastF fMode accJ F_rest)) mlJ :=
          sep_cast hmJ (by ac_rfl)
        c0_hstraight
        refine wp_load_acc64 accB tvBv.toNat (by omega) hmJA
          (by dsimp only [Arg.val]; rw [bv64_mul8_idx htvFit]) ?_
        c0_hstraight
        refine wp_join_grp_m2 (ts := [i64])
          (fun (okN, ()) mN => (okN = 0#64 ∨ okN = 1#64) ∧ ∃ accN : List (BitVec 64),
            accN.length = nvBv.toNat ∧
            (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accN ⋆
              MatchFastF fMode accN F_rest) mN ∧
            (okN = 1#64 →
              (∀ k (hk : k < j.toNat + 1), (h.terms[k]'(by omega)).var < nvBv.toNat) ∧
              LfkAccBnd accN nvBv.toNat ∧
              MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid
                accN (h.terms.take (j.toNat + 1))))
          (fun xs mN hN => by c0_hfast_nogrp_nobound; exact hJst xs mN hN)
          (fun _ hJst2 => ?_)
        c0_hstraight
        refine wp_jnz_split'
          (fun _ => by
            c0_hfast_nogrp_nobound
            exact hJst2 (0#64, ()) mlJ ⟨Or.inl rfl, accJ, haJL, hmJ, fun h => absurd h (by decide)⟩)
          fun hnvBndB => ?_
        rcases bv64_bounds52_of_ugt_false (x := accJ.getD tvBv.toNat 0#64 - tcBv) hnvBndB with
          ⟨hnvLo, hnvHi⟩
        have hcurB := haccJB tvBv.toNat htvLt
        have hsubExact := bv64_sub_toInt_exact (a := accJ.getD tvBv.toNat 0#64) (b := tcBv)
          (by omega) (by omega)
        c0_hstraight
        refine wp_store_acc64 accB tvBv.toNat (by omega) hmJA
          (by dsimp only [Arg.val]; rw [bv64_mul8_idx htvFit]) fun mlJ1 hmJ1 => ?_
        dsimp only [Arg.val] at hmJ1
        let accJ1 := accJ.set tvBv.toNat (accJ.getD tvBv.toNat 0#64 - tcBv)
        have hpost1 : (∀ k (hk : k < j.toNat + 1), (h.terms[k]'(by omega)).var < nvBv.toNat) ∧
            LfkAccBnd accJ1 nvBv.toNat ∧
            MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid
              accJ1 (h.terms.take (j.toNat + 1)) := by
          refine ⟨fun k hk => ?_, fun i hi => ?_,
            match_sub_step_eval hvmapLen haJL hjLt htvLt htermJ hsubExact hsumJ⟩
          · by_cases hkj : k < j.toNat
            · exact hvarsJ k hkj
            · have hkEq : k = j.toNat := by omega
              subst hkEq; rw [htermJ]; exact htvLt
          · by_cases hie : i = tvBv.toNat
            · subst hie; rw [gd_eq_m2 _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
            · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact haccJB i hi
        refine wp_join_grp_m2 (ts := [])
          (fun _ mlJ2 => (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1 ⋆
            MatchFastF fMode accJ1 F_rest) mlJ2)
          (fun _ mlJ2 hmJ2 => by
            c0_hfast_nogrp_nobound
            exact hJst2 (okL, ()) mlJ2
              ⟨hokL01, accJ1, by rw [List.length_set]; exact haJL, hmJ2, fun _ => hpost1⟩)
          (fun _ hJd => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hfmNeB => ?_) (fun hfmZB => ?_)
        · have hfmNe : fmBv ≠ 0#64 :=
            bne_iff_ne.mp (by dsimp only [Arg.val] at hfmNeB; exact hfmNeB)
          c0_hstraight; refine wp_jnz_split' (fun htvNeB => ?_) (fun htv0B => ?_)
          · have htvNe : tvBv.toNat ≠ 0 := fun h0 =>
              (bne_iff_ne.mp (by dsimp only [Arg.val] at htvNeB; exact htvNeB))
                (BitVec.eq_of_toNat_eq h0)
            rcases hfm1 hfmNe with ⟨htCap, htWs, rfl, hhtLo, hhtHi, hhtL, haccBEq⟩
            have hmF1 : (MatchFastF (some (fscr, htCap, htWs)) accJ F_rest ⋆
                (array (t := i64) accB accJ1 ⋆ bytes pC cert ⋆ R_hyp)) mlJ1 :=
              sep_cast hmJ1 (by ac_rfl)
            rcases sep_mfast_elim hmF1 with ⟨nd, ovf, dirty, hndLe, hovfLe, hdL, hcov, hmF2⟩
            let hdr0 : List (BitVec 64) :=
              [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf, BitVec.ofNat 64 (htCap - 1),
               BitVec.ofNat 64 (1056 + 4 * htCap)]
            have hmFh0 : (array (t := i64) fscr hdr0 ⋆
                (array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
                 F_rest ⋆ array (t := i64) accB accJ1 ⋆ bytes pC cert ⋆ R_hyp)) mlJ1 := by
              dsimp only [hdr0]; exact sep_cast hmF2 (by ac_rfl)
            c0_hstraight
            refine wp_load_acc64 fscr 0 (by simp [hdr0]) hmFh0
              (by dsimp only [Arg.val]; simp) ?_
            have hndNat : (BitVec.ofNat 64 nd).toNat = nd := lfk_bv64_ofNat_lt (by omega)
            refine wp_join_grp_m2 (ts := [])
              (fun _ mlJ2 => (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1 ⋆
                MatchFastF (some (fscr, htCap, htWs)) accJ1 F_rest) mlJ2)
              (fun _ mlJ2 hmJ2 => by c0_hfast_nogrp_nobound; exact hJd () mlJ2 hmJ2)
              (fun _ hJnd => ?_)
            c0_hstraight; refine wp_jnz_split' (fun hndLtB => ?_) (fun _ => ?_)
            · have hndLt : nd < 256 := by
                dsimp only [Arg.val] at hndLtB
                rw [BitVec.ult, decide_eq_true_eq] at hndLtB
                change (BitVec.ofNat 64 nd).toNat < 256 at hndLtB; rwa [hndNat] at hndLtB
              have hmDirty : (array (t := i32) (fscr + 32#64) dirty ⋆
                  (array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
                   F_rest ⋆ array (t := i64) accB accJ1 ⋆ bytes pC cert ⋆ R_hyp)) mlJ1 :=
                sep_cast hmF2 (by dsimp only [hdr0]; ac_rfl)
              c0_hstraight
              refine wp_store_u32_m2 (fscr + 32#64) nd (by omega) hmDirty
                (by dsimp only [Arg.val]
                    change (fscr + 32#64) + (BitVec.ofNat 64 nd) * (4 : Val i64) = _
                    rw [bv64_mul4_idx_m2 (by rw [hndNat]; omega), hndNat])
                fun mD1 hmD1 => ?_
              dsimp only [Arg.val] at hmD1; c0_hstraight
              have hmFhD : (array (t := i64) fscr hdr0 ⋆
                  (array (t := i32) (fscr + 32#64) (dirty.set nd (BitVec.setWidth 32 tvBv)) ⋆
                   array (t := i32) (fscr + 1056#64) htWs ⋆ F_rest ⋆
                   array (t := i64) accB accJ1 ⋆ bytes pC cert ⋆ R_hyp)) mD1 :=
                sep_cast hmD1 (by ac_rfl)
              refine wp_store_acc64 fscr 0 (by simp [hdr0]) hmFhD
                (by dsimp only [Arg.val]; simp) fun mD2 hmD2 => ?_
              dsimp only [Arg.val] at hmD2; c0_hfast_nogrp_nobound
              have hset0 : hdr0.set 0 (hdr0.getD 0 0#64 + (1 : Val i64)) =
                  [BitVec.ofNat 64 (nd + 1), BitVec.ofNat 64 ovf, BitVec.ofNat 64 (htCap - 1),
                   BitVec.ofNat 64 (1056 + 4 * htCap)] := by simp [hdr0, List.set, BitVec.ofNat_add]
              have htvT : BitVec.setWidth 32 tvBv = BitVec.ofNat 32 tvBv.toNat := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              rw [hset0, htvT] at hmD2
              have hcov1 : LfkDirtyCovers accJ1 (dirty.set nd (BitVec.ofNat 32 tvBv.toNat))
                  (nd + 1) ovf :=
                lfkDirtyCovers_set_push (by omega)
                  (Nat.lt_of_lt_of_le htvLt (Nat.le_trans hnvLe (by decide))) hcov
              have hmOut := sep_mfast_intro (by omega) hovfLe (by rw [List.length_set]; exact hdL)
                hcov1 (sep_cast hmD2 (by ac_rfl) :
                  (array (t := i64) fscr [BitVec.ofNat 64 (nd + 1), BitVec.ofNat 64 ovf,
                     BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
                   array (t := i32) (fscr + 32#64) (dirty.set nd (BitVec.ofNat 32 tvBv.toNat)) ⋆
                   array (t := i32) (fscr + 1056#64) htWs ⋆ F_rest ⋆
                   (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1)) mD2)
              exact hJnd () mD2 (sep_cast hmOut (by ac_rfl))
            · c0_hstraight
              refine wp_store_acc64 fscr 1 (by simp [hdr0]) hmFh0
                (by dsimp only [Arg.val]; rfl) fun mO1 hmO1 => ?_
              dsimp only [Arg.val] at hmO1; c0_hfast_nogrp_nobound
              have hset1 : hdr0.set 1 (1 : Val i64) =
                  [BitVec.ofNat 64 nd, BitVec.ofNat 64 1, BitVec.ofNat 64 (htCap - 1),
                   BitVec.ofNat 64 (1056 + 4 * htCap)] := rfl
              rw [hset1] at hmO1
              have hmOut := sep_mfast_intro hndLe (Nat.le_refl 1) hdL
                (lfkDirtyCovers_set_ovf (accWs := accJ) (v := tvBv.toNat)
                  (nv := accJ.getD tvBv.toNat 0#64 - tcBv))
                (sep_cast hmO1 (by ac_rfl) :
                  (array (t := i64) fscr [BitVec.ofNat 64 nd, BitVec.ofNat 64 1,
                     BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
                   array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
                   F_rest ⋆ (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1)) mO1)
              exact hJnd () mO1 (sep_cast hmOut (by ac_rfl))
          · have htv0 : tvBv.toNat = 0 := congrArg BitVec.toNat
              (bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at htv0B; exact htv0B))
            c0_hfast_nogrp_nobound
            have hmJ1' : (MatchFastF fMode accJ1 F_rest ⋆
                (bytes pC cert ⋆ R_hyp ⋆ array (t := i64) accB accJ1)) mlJ1 := by
              dsimp only [accJ1]; rw [htv0] at hmJ1 ⊢
              exact mfast_set0 (sep_cast hmJ1 (by dsimp only [tcBv]; ac_rfl))
            exact hJd () mlJ1 (sep_cast hmJ1' (by ac_rfl))
        · have hfmZ : fmBv = 0#64 := bne_eq_false_iff_eq.mp
            (by dsimp only [Arg.val] at hfmZB; exact hfmZB)
          rcases hfm0 hfmZ with rfl; c0_hfast_nogrp_nobound
          exact hJd () mlJ1 (sep_cast hmJ1 (by dsimp only [MatchFastF]; ac_rfl))
      · have hokL0 : okL = 0#64 := hokL01.resolve_right (of_decide_eq_false hokNB)
        c0_hfast_nogrp_nobound
        exact hJhyp okL mlJ hokL01 ⟨accJ, haJL, hmJ, fun h1 =>
          absurd (hokL0.symm.trans h1) (by decide)⟩
    · have hjEq : j.toNat = h.terms.length := by
        dsimp only [Arg.val] at hjGeB; rw [BitVec.ult, decide_eq_false_iff_not, hntNat] at hjGeB
        omega
      c0_hfast_nogrp_nobound
      refine hJhyp okL mlJ hokL01 ⟨accJ, haJL, hmJ, fun h1 => ?_⟩
      rcases hokLOk h1 with ⟨hvarsJ, _, hsumJ⟩
      exact ⟨fun k hk => hvarsJ k (by omega), by simpa only [hjEq, List.take_length] using hsumJ⟩
  · have hok2_0 : ok2 = 0#64 := hok2_01.resolve_right (of_decide_eq_false hok2NB)
    c0_hfast_nogrp_nobound
    exact hJhyp ok2 m3' hok2_01 ⟨acc3', ha3'L, hm3', fun h1 =>
      absurd (hok2_0.symm.trans h1) (by decide)⟩

private theorem match_mem_to_hyp {in0Ptr certPtr workPtr accB : BitVec 64}
    {in0 cert : List UInt8} {st : CpcState} {nVars remB : Nat} {accWs : List (BitVec 64)}
    {R_hyp : Mem 64 → Prop} {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB accWs R_hyp
      fMode F m) :
    (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs ⋆
      MatchFastF fMode accWs (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
        region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F)) m := by
  let F_rest := bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
    region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F
  have h1 : (MatchFastF fMode accWs F_rest ⋆
      (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs)) m := by
    cases fMode with
    | none => exact sep_cast hm (by dsimp only [MatchAtomAccMem, MatchFastF, F_rest]; ac_rfl)
    | some p =>
      rcases p with ⟨fs, hc, hw⟩
      have hmF : (MatchFastF (some (fs, hc, hw)) accWs F ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
           array (t := i64) accB accWs ⋆
           region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m :=
        sep_cast hm (by dsimp only [MatchAtomAccMem]; ac_rfl)
      rcases sep_mfast_elim hmF with ⟨nd, ovf, dr, hnd, hovf, hdL, hcov, hmA⟩
      exact sep_mfast_intro hnd hovf hdL hcov (sep_cast hmA (by dsimp only [F_rest]; ac_rfl))
  exact sep_cast h1 (by dsimp only [F_rest]; ac_rfl)

private theorem match_mem_of_hyp {in0Ptr certPtr workPtr accB : BitVec 64}
    {in0 cert : List UInt8} {st : CpcState} {nVars remB : Nat} {accWs : List (BitVec 64)}
    {R_hyp : Mem 64 → Prop} {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs ⋆
      MatchFastF fMode accWs (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
        region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F)) m) :
    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB accWs R_hyp fMode F m := by
  let F_rest := bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
    region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F
  cases fMode with
  | none => exact sep_cast hm (by dsimp only [MatchAtomAccMem, MatchFastF, F_rest]; ac_rfl)
  | some p =>
    rcases p with ⟨fs, hc, hw⟩
    have hmF : (MatchFastF (some (fs, hc, hw)) accWs F_rest ⋆
        (bytes certPtr cert ⋆ R_hyp ⋆ array (t := i64) accB accWs)) m :=
      sep_cast hm (by dsimp only [F_rest]; ac_rfl)
    rcases sep_mfast_elim hmF with ⟨nd, ovf, dr, hnd, hovf, hdL, hcov, hmA⟩
    have hmB := sep_mfast_intro hnd hovf hdL hcov
      (sep_cast hmA (by dsimp only [F_rest]; ac_rfl) :
        (array (t := i64) fs [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
           BitVec.ofNat 64 (hc - 1), BitVec.ofNat 64 (1056 + 4 * hc)] ⋆
         array (t := i32) (fs + 32#64) dr ⋆ array (t := i32) (fs + 1056#64) hw ⋆ F ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
          array (t := i64) accB accWs ⋆ region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m)
    exact sep_cast hmB (by dsimp only [MatchAtomAccMem]; ac_rfl)

local macro "step_match_lfk_cleanup" fmBv:ident "," hfm1:ident "," hfm0:ident ","
    fMode:ident "," scratchPtr:ident "," in0Ptr:ident "," certPtr:ident "," workPtr:ident ","
    in0:ident "," cert:ident "," st:ident "," R_hyp:ident "," accB:ident "," nVars:ident ","
    remB:ident "," F:ident "," accF:ident "," haFL:ident "," hmF:ident "," ok3:ident ","
    hok3_01:ident "," hnvPos:ident "," hnvLe:ident "," hQ:ident "," hFinish:ident ","
    lcmScr:ident "," lcmLen:ident "," ScrInit:ident "," F_lcm:ident "," scrLen:ident ","
    hwFit:ident "," hret0_reg:ident "," mlF:ident : tactic =>
  `(tactic| (
    c0_hstraight
    refine wp_jnz_split' (fun hfmNeB => ?_) (fun hfmZB => ?_)
    · have hfmNe : $fmBv ≠ 0#64 := bne_iff_ne.mp (by dsimp only [Arg.val] at hfmNeB; exact hfmNeB)
      rcases $hfm1 hfmNe with ⟨htCap, htWs, hfModeEq, _, _, _, _, haccBEq, _, hScrEq, _, _, _⟩
      subst $fMode; subst hScrEq
      have hmUnf : (MatchFastF (some ($scratchPtr, htCap, htWs)) $accF $F ⋆
          (bytes $in0Ptr $in0 ⋆ bytes $certPtr $cert ⋆ bytes $workPtr ($st).toBytes ⋆
           $R_hyp ⋆ array (t := i64) $accB $accF ⋆
           region ($accB + BitVec.ofNat 64 (8 * $nVars)) $remB)) $mlF :=
        sep_cast $hmF (by dsimp only [MatchAtomAccMem]; ac_rfl)
      rcases sep_mfast_elim hmUnf with ⟨nd, ovf, dirty, hndLe, hovfLe, hdL, hcov, hmF0⟩
      refine wp_match_lfk_fast_cleanup (remB := $remB) (htWs := htWs)
        (R_fr := bytes $in0Ptr $in0 ⋆ bytes $certPtr $cert ⋆
          bytes $workPtr ($st).toBytes ⋆ $R_hyp ⋆ $F)
        $hnvPos $hnvLe hndLe hovfLe hdL $haFL haccBEq $hok3_01 hcov
        (sep_cast hmF0 (by dsimp only [$nVars:ident]; ac_rfl))
        fun okOut mOut hokOut01 hmReady hokOut =>
        $hQ okOut mOut hokOut01 (sep_cast hmReady (by ac_rfl)) fun h1 =>
          $hFinish (hokOut h1).1 (hokOut h1).2
    · have hfmZ : $fmBv = 0#64 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfmZB; exact hfmZB)
      rcases $hfm0 hfmZ with ⟨hfModeEq, haccEq, hlcmEq, hlenEq, hremEq, hscrEq, hflEq, hscrGe,
        hscrMin, hscrEnd, _⟩
      subst $fMode; subst $accB; subst $lcmScr; subst $lcmLen; subst $remB
      subst $ScrInit; subst $F_lcm
      have hscrFit : ($scratchPtr).toNat + $scrLen < 2 ^ 64 := by rw [hscrEnd]; exact $hwFit
      have hret0_sl := $hret0_reg $mlF (match_mem_to_reg hscrMin hscrFit $haFL $hmF)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0_sl) fun hok3Ne => ?_
      have hok3_1 : $ok3 = 1#64 := ($hok3_01).resolve_left (of_decide_eq_false hok3Ne)
      exact wp_match_lfk_zero_check $hnvLe $haFL (match_mem_focus_arr.mp $hmF) hret0_sl fun hzV =>
        $hQ 1#64 $mlF (Or.inr rfl) (match_mem_to_reg hscrMin hscrFit $haFL $hmF)
          (fun _ => $hFinish hok3_1 hzV)
  ))

local macro "step_match_lfk_gcd" ok2:ident "," hok2_01:ident "," hok2Ok:ident "," hGcd64:ident ","
    hnvLe:ident "," hsc1:ident "," hscHi:ident "," ha3L:ident "," hm3:ident "," in0Ptr:ident ","
    certPtr:ident "," workPtr:ident "," accB:ident "," in0:ident "," cert:ident "," st:ident ","
    nVars:ident "," remB:ident "," R_hyp:ident "," fMode:ident "," F:ident "," hJgn:ident ","
    hscInt:ident "," hscAs0:ident "," hnvPos:ident "," acc3:ident "," m3:ident : tactic =>
  `(tactic| (
    c0_hstraight; refine wp_jnz_split' (fun hok2B => ?_) (fun hok2NB => ?_)
    · have hok2_1 : $ok2 = 1#64 := of_decide_eq_true hok2B
      rcases $hok2Ok hok2_1 with ⟨hacc3B, hsum0⟩
      refine wp_match_lfk_gcd_norm $hGcd64 $hnvLe $hsc1 $hscHi $ha3L hacc3B
        (match_mem_focus_arr.mp $hm3) fun m3' ⟨gBv, acc3', hg1, hgHi, hg1If, ha3'L, hm3', hacc3'B,
          hmul⟩ => ?_
      have hm3'' : MatchAtomAccMem $in0Ptr $certPtr $workPtr $accB $in0 $cert $st
          $nVars $remB acc3' $R_hyp $fMode $F m3' := by
        have h1 : (MatchFastF $fMode acc3' $F ⋆
            (bytes $in0Ptr $in0 ⋆ bytes $certPtr $cert ⋆ bytes $workPtr ($st).toBytes ⋆ $R_hyp ⋆
             array (t := i64) $accB acc3' ⋆
             region ($accB + BitVec.ofNat 64 (8 * $nVars)) $remB)) m3' :=
          mfast_div (ha3'L.trans ($ha3L).symm) hg1 (by rw [$ha3L:ident]; exact hmul)
            (sep_cast hm3' (by dsimp only; ac_rfl))
        exact sep_cast h1 (by dsimp only [MatchAtomAccMem]; ac_rfl)
      exact $hJgn () m3' ⟨gBv, acc3', hg1, hgHi, fun hi => hg1If ($hscInt hi),
        fun ha0 => hg1If ($hscAs0 ha0), ha3'L, hm3'', fun _ =>
        ⟨hacc3'B, match_div_eval $hnvPos $ha3L ha3'L (fun ha0 => hg1If ($hscAs0 ha0)) hmul hsum0⟩⟩
    · have hok2_0 : $ok2 = 0#64 := ($hok2_01).resolve_right (of_decide_eq_false hok2NB)
      c0_hfast_nogrp_nobound
      exact $hJgn () $m3 ⟨1#64, $acc3, by decide, by decide, fun _ => rfl, fun _ => rfl, $ha3L,
        $hm3, fun h => absurd (hok2_0.symm.trans h) (by decide)⟩
  ))

local macro "step_match_lfk_accb" fmBv:ident "," hfm1:ident "," hfm0:ident ","
    scratchPtr:ident "," hJab:ident : tactic =>
  `(tactic| (
    c0_hstraight; refine wp_jnz_split' (fun hfmNeB => ?_) (fun hfmZB => ?_)
    · have hfmNe : $fmBv ≠ 0#64 := bne_iff_ne.mp (by dsimp only [Arg.val] at hfmNeB; exact hfmNeB)
      rcases $hfm1 hfmNe with ⟨htCap, htWs, _, _, _, _, _, haccBEq, _, _, _, _, dirty0, acc0, _, _,
        _, hmFh, _⟩
      c0_hstraight
      refine wp_load_acc64 $scratchPtr 3 (by simp) hmFh (by dsimp only [Arg.val]; rfl) ?_
      c0_hfast_nogrp_nobound; exact $hJab (_, ()) (by rw [haccBEq]; rfl)
    · have hfmZ : $fmBv = 0#64 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hfmZB; exact hfmZB)
      rcases $hfm0 hfmZ with ⟨_, haccBEq, _⟩
      c0_hfast_nogrp_nobound; exact $hJab (_, ()) haccBEq.symm
  ))

local macro "step_match_lfk_ii" hsp0:ident "," nr:ident "," arithSort:ident "," d:ident ","
    ha0SortOk:ident "," hJii:ident : tactic =>
  `(tactic| (
    c0_hstraight; refine wp_jnz_split' (fun hspIB => ?_) (fun hspNeIB => ?_)
    · c0_hfast_nogrp_nobound
      exact $hJii (1#32, ()) (Or.inl ⟨rfl, ($hsp0).2.1.mp (of_decide_eq_true hspIB)⟩)
    · c0_hfast_nogrp_nobound
      have hneI : ($d).nodeSortExt ($nr).a0.toNat ≠ .int :=
        fun hI => (of_decide_eq_false hspNeIB) (($hsp0).2.1.mpr hI)
      by_cases has0 : $arithSort = 0
      · simp only [has0, ↓reduceIte] at $ha0SortOk:ident; exact absurd $ha0SortOk hneI
      · simp only [has0, ↓reduceIte] at $ha0SortOk:ident
        exact $hJii (0#32, ()) (Or.inr ⟨rfl, has0, ($ha0SortOk).resolve_left hneI⟩)
  ))

local macro "step_match_lfk_sp" hsp0:ident "," arithSort:ident "," hJsp:ident ","
    hret0_m:ident : tactic =>
  `(tactic| (
    c0_hstraight; refine wp_jnz_split' (fun has0B => ?_) (fun hasNe0B => ?_)
    · have has0 : $arithSort = 0 := congrArg BitVec.toNat (of_decide_eq_true has0B)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $hret0_m) (fun hspEqB => ?_)
      c0_hfast_nogrp_nobound
      exact $hJsp () (by simp [has0, ($hsp0).2.1.mp (bne_eq_false_iff_eq.mp hspEqB)])
    · have hasNe0 : $arithSort ≠ 0 :=
        fun hz => (of_decide_eq_false hasNe0B) (BitVec.eq_of_toNat_eq hz)
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hspIB => ?_)
      · c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $hret0_m) (fun hspRB => ?_)
        c0_hfast_nogrp_nobound
        exact $hJsp () (by simp [hasNe0, ($hsp0).2.2.1.mp (bne_eq_false_iff_eq.mp hspRB)])
      · c0_hfast_nogrp_nobound
        exact $hJsp () (by simp [hasNe0, ($hsp0).2.1.mp (bne_eq_false_iff_eq.mp hspIB)])
  ))

local macro "step_match_lfk_unwrap" negAndSort:ident "," d:ident "," atomTid:ident ","
    hctx:ident "," hatomLt:ident "," hJunw:ident "," neg:ident : tactic =>
  `(tactic| (
    have hneg01_init : ($negAndSort &&& 1#64) = 0#64 ∨ ($negAndSort &&& 1#64) = 1#64 := by
      have hm1 : ($negAndSort &&& 1#64).toNat = ($negAndSort).toNat % 2 := by
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      by_cases h0 : ($negAndSort).toNat % 2 = 0
      · exact Or.inl (BitVec.eq_of_toNat_eq
          (by change ($negAndSort &&& 1#64).toNat = 0; rw [hm1]; exact h0))
      · exact Or.inr (BitVec.eq_of_toNat_eq
          (by change ($negAndSort &&& 1#64).toNat = 1; rw [hm1]; omega))
    c0_hstraight; refine wp_jnz_split' (fun hinNeB => ?_) (fun _ => ?_)
    · c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hinNeB
      change ((match dagUnwrapNot? $d ($atomTid).toNat with
        | some a => a.toBitVec | none => 4294967295#32) != 4294967295) = true at hinNeB
      cases hun : dagUnwrapNot? $d ($atomTid).toNat with
      | none => rw [hun] at hinNeB; exact absurd rfl (bne_iff_ne.mp hinNeB)
      | some inner =>
        rw [hun] at hinNeB
        have hinNe : inner ≠ noneId := fun hEq => (bne_iff_ne.mp hinNeB) (by rw [hEq]; rfl)
        have hinLt : inner.toNat < ($d).nNodes := by
          unfold dagUnwrapNot? at hun
          cases hnrA : ($d).nodeRec? ($atomTid).toNat with
          | none => simp [hnrA] at hun
          | some nrA =>
            simp only [hnrA, Bool.and_eq_true, beq_iff_eq] at hun
            split at hun
            · rename_i harOp
              have ha0Eq : nrA.a0 = inner := Option.some.inj hun
              have harA : nrA.ar = .inline1 := by
                have h1 := harOp.1
                cases hca : nrA.ar <;> first | rfl | (rw [hca] at h1; cases h1)
              have ha0Lt := ((nodeRec_bounds_of_rawDagCtx $hctx $hatomLt
                hnrA).2.2.2.2.2.2.2.2.2.2.2.1 harA).1
              rw [← ha0Eq]; exact Nat.lt_trans ha0Lt $hatomLt
            · cases hun
        refine $hJunw (_, _, ()) ⟨hinLt, ?_, Or.inr ⟨inner, hun, hinNe, rfl, ?_⟩⟩
        · change (1#64 - ($negAndSort &&& 1#64)) = 0#64 ∨ (1#64 - ($negAndSort &&& 1#64)) = 1#64
          exact hneg01_init.elim (fun h0 => Or.inr (by rw [h0]; rfl))
            (fun h1 => Or.inl (by rw [h1]; rfl))
        · dsimp only [$neg:ident]
          change ((1#64 - ($negAndSort &&& 1#64)) != 0#64) = !(($negAndSort &&& 1#64) != 0#64)
          exact hneg01_init.elim (fun h0 => by rw [h0]; rfl) (fun h1 => by rw [h1]; rfl)
    · c0_hfast_nogrp_nobound
      exact $hJunw (_, _, ()) ⟨$hatomLt, hneg01_init, Or.inl ⟨rfl, rfl⟩⟩
  ))

private theorem cpc_match_lfk_atom_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hLcm : Γ.Has "cpc_lin_expr_lcm" cpcLinExprLcmSpec)
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec)
    (hAcc : Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec) :
    ∀ xs m Q X, cpcMatchLfkAtomSpec xs m Q X →
      Func.wp Γ cpc_match_lfk_atom_body xs m Q X := by
  rintro ⟨workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ⟨⟩⟩ m Q X hSpec
  rcases cpc_match_lfk_unify hSpec with
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, st, vmapOff, hypBs, h,
     accB, lcmScr, scrLen, remB, lcmLen, fMode, R_hyp, ScrInit, F, F_lcm,
     hctx, hwFit, hstEq, hnvPos, hnvLe, hatomLt, hvmPtr, hvmBnd, hhDec, hhypCase,
     hLcmScr, hlcmGe, hlcmEnd, hfm0, hfm1, hm, hmLcm, hLcmBack, hQ⟩
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  let neg := (negAndSort &&& 1#64) != 0#64
  let arithSort := ((negAndSort >>> 1) &&& 1#64).toNat; let nVars := (negAndSort >>> 32).toNat
  let fmBv : BitVec 64 := (negAndSort >>> 2) &&& 1#64
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
  have hvmapLen : vmapTids.length = nVars - 1 := by simp [vmapTids, auxVmapTids]
  have hret0_reg : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ ScrInit ⋆ F) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0_m : Q (0#64, ()) m := hret0_reg m hm
  have hret0_lcm : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ region lcmScr lcmLen ⋆ F_lcm) m' → Q (0#64, ()) m' :=
    fun m' hm' => hret0_reg m' (hLcmBack m' hm')
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have h1 := hdag.2.2; simp only [↓reduceIte] at h1; exact h1.2.1
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have hstIn0 : st.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hasLe : arithSort ≤ 1 := by
    dsimp only [arithSort]; rw [BitVec.toNat_and,
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hfmLe : fmBv.toNat ≤ 1 := by
    dsimp only [fmBv]; rw [BitVec.toNat_and,
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rcases decodeOneLfkHyp_unpack hhDec with ⟨hhLen8, hhLenNt, hkDec, htermsLen, htermsEq⟩
  have hhypFitLen : hypBs.length < 2 ^ 64 := by
    rcases hhypCase with ⟨hf, _⟩ | ⟨_, _, _, hf, _⟩ <;> omega
  have hmSt : (bytes workPtr st.toBytes ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R_hyp ⋆ ScrInit ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmIn0Cert : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (bytes workPtr st.toBytes ⋆ R_hyp ⋆ ScrInit ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_match_lfk_atom_body
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, hatomLt, hmIn0Cert,
    ?_⟩
  refine wp_join_grp_mem
    (fun (negBv, curBv, ()) => curBv.toNat < d.nNodes ∧ (negBv = 0#64 ∨ negBv = 1#64) ∧
      ((curBv.toNat = atomTid.toNat ∧ (negBv != 0#64) = neg) ∨
       (∃ inner, subUnwrapNot? d atomTid.toNat = some inner ∧ inner ≠ noneId ∧
         curBv.toNat = inner.toNat ∧ (negBv != 0#64) = !neg)))
    (fun ⟨negBv, curBv, ⟨⟩⟩ ⟨hcurLt, hneg01, hunw⟩ => ?_) (fun _ hJunw => ?_)
  · obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt hcurLt
    have hbNr := nodeRec_bounds_of_rawDagCtx hctx hcurLt hnr
    refine wp_call_node_addr hAddr hdag hmIn0Cert rfl rfl
      (by dsimp only [Arg.val]; rw [hnbEq]; exact hcurLt) ?_; c0_hstraight
    refine wp_load_nr_op_ar hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt)
      (congrArg (_ + ·) rfl) ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0_m) (fun har2B => ?_)
    have har2 : nr.ar = .inline2 := by
      have h1 : (rawNodeRec in0 cert curBv.toNat).op_ar >>> 16 = 2#32 :=
        bne_eq_false_iff_eq.mp har2B
      rw [hbNr.2.2.2.2.2.2.2.2.1] at h1; have h2 := congrArg BitVec.toNat h1
      cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
    c0_hstraight
    refine wp_load_nr_op_ar hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt)
      (congrArg (_ + ·) rfl) ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0_m) (fun hneDtB => ?_)
    have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := by
      intro hdt; apply of_decide_eq_false hneDtB
      change ((rawNodeRec in0 cert curBv.toNat).op_ar &&& 0xFFFF#32) =
        BitVec.ofNat 32 NodeOp.dtTester.toUInt16.toNat
      rw [hbNr.2.2.2.2.2.2.2.1, hdt]
    have ⟨ha0Lt, ha1Lt⟩ : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
      rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
      · exact absurd hbad hneDt
      · exact ⟨Nat.lt_trans h0 hcurLt, Nat.lt_trans h1 hcurLt⟩
    refine wp_load_nr_a0 hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt) rfl ?_
    c0_hstraight
    refine wp_load_nr_a1 hdag hmIn0Cert (nid := curBv.toNat) (by rw [hnbEq]; exact hcurLt)
      (congrArg (_ + ·) rfl) ?_
    have ha0Raw : (rawNodeRec in0 cert curBv.toNat).a0.toNat = nr.a0.toNat := by
      rw [hbNr.2.2.2.2.1]; rfl
    have ha1Raw : (rawNodeRec in0 cert curBv.toNat).a1.toNat = nr.a1.toNat := by
      rw [hbNr.2.2.2.2.2.1]; rfl
    have hnp0 := hnodePack nr.a0.toNat (by rw [haNodesSz]; exact ha0Lt)
    refine wp_call_node_spack hSpack (by dsimp only [Arg.val]; exact hdag)
      (by dsimp only [Arg.val]; exact hmIn0Cert)
      (by dsimp only [Arg.val]; rw [ha0Raw, hnbEq]; exact ha0Lt)
      (by dsimp only [Arg.val]; rw [ha0Raw]; exact hnp0.1) ?_
    have hsp0 : SortPackMatches (d.nodeSortExt nr.a0.toNat)
        (rawNodeSpack in0 cert (rawNodeRec in0 cert curBv.toNat).a0.toNat) := by
      rw [ha0Raw]; exact hnp0.2.2
    refine wp_join_grp_mem
      (fun _ => if arithSort = 0 then d.nodeSortExt nr.a0.toNat = .int
        else d.nodeSortExt nr.a0.toNat = .int ∨ d.nodeSortExt nr.a0.toNat = .real)
      (fun _ ha0SortOk => ?_) (fun _ hJsp => ?_)
    · refine wp_join_grp_mem
        (fun (iiBv, ()) => (iiBv = 1#32 ∧ d.nodeSortExt nr.a0.toNat = .int) ∨
          (iiBv = 0#32 ∧ arithSort ≠ 0 ∧ d.nodeSortExt nr.a0.toNat = .real))
        (fun ⟨iiBv, ⟨⟩⟩ hii => ?_) (fun _ hJii => ?_)
      · have hmHyp : (bytes certPtr cert ⋆ R_hyp ⋆
            (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ ScrInit ⋆ F)) m :=
          sep_cast hm (by ac_rfl)
        refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmHyp
          (by change 0 + 8 ≤ hypBs.length; exact hhLen8) ?_; c0_hstraight
        refine wp_tern_i32 (wp_tern_i32 (wp_tern_i32 (wp_tern_i32 ?_)))
        let isIntAtom : Bool := iiBv == 1#32
        have ha0S : d.nodeSortExt nr.a0.toNat = if isIntAtom then .int else .real := by
          rcases hii with ⟨rfl, hI⟩ | ⟨rfl, _, hR⟩ <;> simp [isIntAtom, *]
        have has0_int : arithSort = 0 → isIntAtom = true := fun ha0 =>
          hii.elim (fun ⟨h, _⟩ => by simp [isIntAtom, h]) (fun ⟨_, hne, _⟩ => absurd ha0 hne)
        have hopRaw : ((rawNodeRec in0 cert curBv.toNat).op_ar &&& 65535).toNat = nr.op.toNat := by
          change ((rawNodeRec in0 cert curBv.toNat).op_ar &&& 0xFFFF#32).toNat = _
          rw [hbNr.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))
        let effNeg : Bool := negBv != 0#64
        refine wp_join_grp_mem
          (fun (relBv, aBv, bBv, ()) =>
            (UInt32.ofBitVec aBv = nr.a0 ∨ UInt32.ofBitVec aBv = nr.a1) ∧
            (UInt32.ofBitVec bBv = nr.a0 ∨ UInt32.ofBitVec bBv = nr.a1) ∧
            d.nodeSortExt nr.a1.toNat = (if isIntAtom then .int else .real) ∧
            let opLe := if isIntAtom then NodeOp.intLe.toUInt16 else NodeOp.realLe.toUInt16
            let opLt := if isIntAtom then NodeOp.intLt.toUInt16 else NodeOp.realLt.toUInt16
            let opGe := if isIntAtom then NodeOp.intGe.toUInt16 else NodeOp.realGe.toUInt16
            let opGt := if isIntAtom then NodeOp.intGt.toUInt16 else NodeOp.realGt.toUInt16
            (nr.op = opLe ∧ ((effNeg = false ∧ relBv.toNat = 0 ∧ UInt32.ofBitVec aBv = nr.a0 ∧
                UInt32.ofBitVec bBv = nr.a1) ∨ (effNeg = true ∧ relBv.toNat = 1 ∧
                UInt32.ofBitVec aBv = nr.a1 ∧ UInt32.ofBitVec bBv = nr.a0))) ∨
            (nr.op = opLt ∧ ((effNeg = false ∧ relBv.toNat = 1 ∧ UInt32.ofBitVec aBv = nr.a0 ∧
                UInt32.ofBitVec bBv = nr.a1) ∨ (effNeg = true ∧ relBv.toNat = 0 ∧
                UInt32.ofBitVec aBv = nr.a1 ∧ UInt32.ofBitVec bBv = nr.a0))) ∨
            (nr.op = opGe ∧ ((effNeg = false ∧ relBv.toNat = 0 ∧ UInt32.ofBitVec aBv = nr.a1 ∧
                UInt32.ofBitVec bBv = nr.a0) ∨ (effNeg = true ∧ relBv.toNat = 1 ∧
                UInt32.ofBitVec aBv = nr.a0 ∧ UInt32.ofBitVec bBv = nr.a1))) ∨
            (nr.op = opGt ∧ ((effNeg = false ∧ relBv.toNat = 1 ∧ UInt32.ofBitVec aBv = nr.a1 ∧
                UInt32.ofBitVec bBv = nr.a0) ∨ (effNeg = true ∧ relBv.toNat = 0 ∧
                UInt32.ofBitVec aBv = nr.a0 ∧ UInt32.ofBitVec bBv = nr.a1))) ∨
            (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ relBv.toNat = 2 ∧
              UInt32.ofBitVec aBv = nr.a0 ∧ UInt32.ofBitVec bBv = nr.a1))
          (fun ⟨relBv, aBv, bBv, ⟨⟩⟩ ⟨haEq, hbEq, ha1S, hcmp⟩ => ?_) (fun _ hJrel => ?_)
        · refine wp_join_grp_mem
            (fun (tightBv, ()) => (tightBv = 0#32 ∨ tightBv = 1#32) ∧
              (tightBv.toNat = 0 ∨ (tightBv.toNat = 1 ∧ isIntAtom = true)) ∧
              ((h.kind = .le ∧ ((relBv.toNat = 1 ∧ tightBv.toNat = 1) ∨
                  ((relBv.toNat = 0 ∨ relBv.toNat = 1 ∨ relBv.toNat = 2) ∧
                    tightBv.toNat = 0))) ∨
               (h.kind = .lt ∧ relBv.toNat = 1 ∧ tightBv.toNat = 0) ∨
               (h.kind = .eq ∧ relBv.toNat = 2 ∧ tightBv.toNat = 0)))
            (fun ⟨tightBv, ⟨⟩⟩ ⟨ht01, htight01, htightOk⟩ => ?_) (fun _ hJtight => ?_)
          · have haLt : aBv.toNat < d.nNodes := by
              rcases haEq with h0 | h1
              · rw [show aBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0Lt
              · rw [show aBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1Lt
            have hbLt : bBv.toNat < d.nNodes := by
              rcases hbEq with h0 | h1
              · rw [show bBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]; exact ha0Lt
              · rw [show bBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]; exact ha1Lt
            refine wp_join_grp_mem (ts := [i64]) (fun (abBv, ()) => abBv = accB)
              (fun ⟨abBv, ⟨⟩⟩ habEq => ?_) (fun _ hJab => ?_)
            · subst abBv
              refine wp_join_grp_m2 (ts := [i64])
                (fun (scaleBv, ()) mS => 1 ≤ scaleBv.toNat ∧ scaleBv.toNat < 0x04000000 ∧
                  (isIntAtom = true → scaleBv = 1#64) ∧ (arithSort = 0 → scaleBv = 1#64) ∧
                  (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
                    region lcmScr lcmLen ⋆ F_lcm) mS)
                (fun ⟨scaleBv, ⟨⟩⟩ mS ⟨hsc1, hscHi, hscInt, hscAs0, hmS⟩ => ?_)
                (fun _ hJsc => ?_)
              · refine wp_join_grp_m2 (ts := [])
                  (fun _ mlZ => ∃ accZ : List (BitVec 64), accZ.length = nVars ∧
                    MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB accZ
                      R_hyp fMode F mlZ ∧ ∀ i < nVars, accZ.getD i 0#64 = 0#64)
                  (fun _ mlZ ⟨accZ, haZL, hmZ, hzZ⟩ => ?_) (fun _ hJzi => ?_)
                · let acc1 := if tightBv = 1#32 then accZ.set 0 1#64 else accZ
                  rcases match_init_tight_eval (d := d) (vmapTids := vmapTids)
                    (arithSort := arithSort) hnvPos haZL hzZ ht01 with ⟨ha1L, hacc1B, hacc1Ev⟩
                  refine wp_join_grp_m2 (ts := [])
                    (fun _ m1 => MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars
                      remB acc1 R_hyp fMode F m1) (fun _ m1 hm1 => ?_) (fun _ hJt1 => ?_)
                  · c0_hstraight
                    have hnv32 : nVars < 2 ^ 32 := Nat.lt_of_le_of_lt hnvLe (by decide)
                    rcases bv64_pack_nv_as_fm (nv := negAndSort >>> (32 : Nat))
                      (asBv := (negAndSort >>> (1 : Nat)) &&& 1#64) (fmBv := fmBv)
                      hnv32 hasLe hfmLe with ⟨hnvsLo, hnvsHi, hnvsFm⟩
                    have hfm0A : ∀ h0 : ((negAndSort >>> (32 : Nat) |||
                        ((negAndSort >>> (1 : Nat)) &&& 1#64) <<< (32 : Nat) |||
                        fmBv <<< (33 : Nat)) >>> 33 &&& 1#64) = 0#64,
                        fMode = none ∧ accB = scratchPtr ∧ scratchPtr.toNat ≥ workPtr.toNat ∧
                        scratchPtr.toNat + 8 * nVars + remB = workPtr.toNat + workLen.toNat := by
                      intro h0; rw [hnvsFm] at h0
                      rcases hfm0 h0 with ⟨h1, h2, _, _, _, _, _, h3, _, _, h4⟩
                      exact ⟨h1, h2, h3, h4⟩
                    have hfm1A : ∀ h1 : ((negAndSort >>> (32 : Nat) |||
                        ((negAndSort >>> (1 : Nat)) &&& 1#64) <<< (32 : Nat) |||
                        fmBv <<< (33 : Nat)) >>> 33 &&& 1#64) ≠ 0#64,
                        ∃ htCap htWs, fMode = some (scratchPtr, htCap, htWs) ∧
                        16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
                        accB = scratchPtr + BitVec.ofNat 64 (1056 + 4 * htCap) ∧
                        scratchPtr.toNat ≥ workPtr.toNat ∧
                        scratchPtr.toNat + (1056 + 4 * htCap + 8 * nVars) + remB =
                          workPtr.toNat + workLen.toNat := by
                      intro h1; rw [hnvsFm] at h1
                      rcases hfm1 h1 with ⟨htC, htW, h2, h3, h4, h5, _, h6, _, _, h7, h8, _⟩
                      exact ⟨htC, htW, h2, h3, h4, h5, h6, h7, h8⟩
                    have mkSortOk : ∀ {xBv : BitVec 32},
                        (UInt32.ofBitVec xBv = nr.a0 ∨ UInt32.ofBitVec xBv = nr.a1) →
                        if arithSort = 0 then d.nodeSortExt xBv.toNat = .int
                        else d.nodeSortExt xBv.toNat = .int ∨ d.nodeSortExt xBv.toNat = .real := by
                      intro xBv hx
                      have hxS : d.nodeSortExt xBv.toNat = if isIntAtom then .int else .real := by
                        rcases hx with h0 | h1
                        · rw [show xBv.toNat = nr.a0.toNat from congrArg UInt32.toNat h0]
                          exact ha0S
                        · rw [show xBv.toNat = nr.a1.toNat from congrArg UInt32.toNat h1]
                          exact ha1S
                      by_cases ha0 : arithSort = 0 <;> simp only [ha0, ↓reduceIte]
                      · rw [hxS, has0_int ha0]; rfl
                      · cases isIntAtom <;> simp [hxS]
                    let nvSortBv : BitVec 64 :=
                      ((negAndSort >>> (32 : Nat)) |||
                        (((negAndSort >>> (1 : Nat)) &&& 1#64) <<< (32 : Nat))) |||
                        (fmBv <<< (33 : Nat))
                    refine wp_join_grp_m2 (ts := [i64])
                      (fun (ok1, ()) m2 => (ok1 = 0#64 ∨ ok1 = 1#64) ∧ ∃ acc2 : List (BitVec 64),
                        acc2.length = nVars ∧
                        MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc2
                          R_hyp fMode F m2 ∧
                        (ok1 = 1#64 → LfkAccBnd acc2 nVars ∧
                          if arithSort = 0 then ∀ ival, IsIntHom d ival →
                            linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                              (acc2.map BitVec.toInt) =
                            linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                              (acc1.map BitVec.toInt) + scaleBv.toInt * ival aBv.toNat
                          else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
                            IsRealHom d ival rval →
                            let nval (tid : Nat) : R := if d.nodeSortExt tid == .int then
                              RealField.ofInt (ival tid) else rval tid
                            linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                              (acc2.map BitVec.toInt) =
                            linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                              (acc1.map BitVec.toInt) +
                              RealField.ofInt scaleBv.toInt * nval aBv.toNat))
                      (fun ⟨ok1, ⟨⟩⟩ m2 ⟨hok1_01, acc2, ha2L, hm2, hok1Ok⟩ => ?_)
                      (fun _ hJok1 => ?_)
                    · refine wp_join_grp_m2 (ts := [i64])
                        (fun (ok2, ()) m3 => (ok2 = 0#64 ∨ ok2 = 1#64) ∧ ∃ acc3 : List (BitVec 64),
                          acc3.length = nVars ∧
                          MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc3
                            R_hyp fMode F m3 ∧
                          (ok2 = 1#64 → LfkAccBnd acc3 nVars ∧
                            MatchAccEvalEq d vmapTids arithSort tightBv.toNat scaleBv.toInt 1
                              (UInt32.ofBitVec aBv) (UInt32.ofBitVec bBv) acc3 (h.terms.take 0)))
                        (fun ⟨ok2, ⟨⟩⟩ m3 ⟨hok2_01, acc3, ha3L, hm3, hok2Ok⟩ => ?_)
                        (fun _ hJok2 => ?_)
                      · refine wp_join_grp_m2 (ts := [])
                          (fun _ m3' => ∃ (gBv : BitVec 64) (acc3' : List (BitVec 64)),
                            1 ≤ gBv.toNat ∧ gBv.toNat < 0x04000000 ∧
                            (isIntAtom = true → gBv = 1#64) ∧ (arithSort = 0 → gBv = 1#64) ∧
                            acc3'.length = nVars ∧
                            MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB
                              acc3' R_hyp fMode F m3' ∧
                            (ok2 = 1#64 → LfkAccBnd acc3' nVars ∧
                              MatchAccEvalEq d vmapTids arithSort tightBv.toNat scaleBv.toInt
                                (gBv.toNat : Int) (UInt32.ofBitVec aBv) (UInt32.ofBitVec bBv)
                                acc3' (h.terms.take 0)))
                          (fun _ m3'
                            ⟨gBv, acc3', hg1, _hgHi, hgInt, _hgAs0, ha3'L, hm3', hok3'⟩ => ?_)
                          (fun _ hJgn => ?_)
                        · have hntNat : (auxRd64 hypBs (0 : Val i64).toNat >>> (8 : Nat)).toNat =
                              h.terms.length := by
                            change (auxRd64 hypBs 0 >>> (8 : Nat)).toNat = _
                            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htermsLen]
                          refine wp_join_grp_m2 (ts := [i64])
                            (fun (ok3, ()) mlF => (ok3 = 0#64 ∨ ok3 = 1#64) ∧
                              ∃ accF : List (BitVec 64), accF.length = nVars ∧
                                MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB
                                  accF R_hyp fMode F mlF ∧
                                (ok3 = 1#64 →
                                  (∀ k (hk : k < h.terms.length), (h.terms[k]'hk).var < nVars) ∧
                                  MatchAccEvalEq d vmapTids arithSort tightBv.toNat scaleBv.toInt
                                    (gBv.toNat : Int) (UInt32.ofBitVec aBv) (UInt32.ofBitVec bBv)
                                    accF h.terms))
                            (fun ⟨ok3, ⟨⟩⟩ mlF ⟨hok3_01, accF, haFL, hmF, hok3Ok⟩ => ?_)
                            (fun _ hJhyp => ?_)
                          · have hscI := bv64_toInt_of_toNat_lt52 (x := scaleBv) (by omega)
                            have hFinish : ok3 = 1#64 →
                                (∀ i < nVars, accF.getD i 0#64 = 0#64) →
                                DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h := by
                              intro h1 hzV
                              rcases hok3Ok h1 with ⟨hvarsAll, hsumAll⟩
                              exact match_atom_finish_holds (by omega) (by omega)
                                (fun hi => ⟨by rw [hscInt hi]; rfl, by rw [hgInt hi]; rfl⟩)
                                hnvPos hvmapLen haFL hzV hvarsAll hunw hcurLt hnr har2 ha0S ha1S
                                has0_int haEq hbEq hcmp htight01 htightOk hsumAll
                            step_match_lfk_cleanup fmBv, hfm1, hfm0, fMode, scratchPtr, in0Ptr,
                              certPtr, workPtr, in0, cert, st, R_hyp, accB, nVars, remB, F, accF,
                              haFL, hmF, ok3, hok3_01, hnvPos, hnvLe, hQ, hFinish, lcmScr, lcmLen,
                              ScrInit, F_lcm, scrLen, hwFit, hret0_reg, mlF
                          · refine wp_match_lfk_hyp_loop
                              (F_rest := bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆
                                region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ F)
                              hAux64 hcertFit hhypCase (by rw [htermsLen]; exact hhLenNt)
                              hhypFitLen (by rw [htermsLen]; exact htermsEq) hntNat hnvLe hvmapLen
                              (fun h0 => (hfm0 h0).1)
                              (fun h1 => by
                                rcases hfm1 h1 with ⟨htC, htW, h2, h3, h4, h5, _, h6, _⟩
                                exact ⟨htC, htW, h2, h3, h4, h5, h6⟩)
                              hok2_01 ha3'L (match_mem_to_hyp hm3') hok3'
                              fun ok3 mlF hok3_01 ⟨accF, haFL, hmF, hok3Ok⟩ =>
                                hJhyp (ok3, ()) mlF
                                  ⟨hok3_01, accF, haFL, match_mem_of_hyp hmF, hok3Ok⟩
                        · step_match_lfk_gcd ok2, hok2_01, hok2Ok, hGcd64, hnvLe, hsc1, hscHi,
                            ha3L, hm3, in0Ptr, certPtr, workPtr, accB, in0, cert, st, nVars, remB,
                            R_hyp, fMode, F, hJgn, hscInt, hscAs0, hnvPos, acc3, m3
                      · c0_hstraight
                        refine wp_jnz_split' (fun hok1B => ?_) (fun hok1NB => ?_)
                        · have hok1_1 : ok1 = 1#64 := of_decide_eq_true hok1B
                          rcases hok1Ok hok1_1 with ⟨hacc2B, hacc2Ev⟩
                          refine wp_join_grp_m2 (ts := [i64])
                            (fun (ok2, ()) m3 => (ok2 = 0#64 ∨ ok2 = 1#64) ∧
                              ∃ acc3 : List (BitVec 64), acc3.length = nVars ∧
                              MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB
                                acc3 R_hyp fMode F m3 ∧
                              (ok2 = 1#64 → LfkAccBnd acc3 nVars ∧
                                MatchAccEvalEq d vmapTids arithSort tightBv.toNat scaleBv.toInt 1
                                  (UInt32.ofBitVec aBv) (UInt32.ofBitVec bBv) acc3
                                  (h.terms.take 0)))
                            (fun xs m3 h3 => by c0_hfast_nogrp_nobound; exact hJok2 xs m3 h3)
                            (fun _ hJok2i => ?_)
                          c0_hstraight
                          refine wp_call_lin_accum hAcc hctx hwFit hstEq (nvS := nvSortBv)
                            rfl rfl (by dsimp only [Arg.val, nvSortBv, fmBv]; rfl) rfl
                            hnvsLo hnvsHi hnvPos hnvLe hasLe hbLt (mkSortOk hbEq) hvmPtr hvmBnd
                            ha2L hacc2B hfm0A hfm1A hm2
                            fun rb acc3 m3 hrb01 ha3L hm3 hrbOk => ?_
                          have hscI := bv64_toInt_of_toNat_lt52 (x := scaleBv) (by omega)
                          c0_hstraight
                          refine wp_jnz_split'
                            (fun _ => by
                              c0_hfast_nogrp_nobound
                              exact hJok2i (0#64, ()) m3 ⟨Or.inl rfl, acc3, ha3L, hm3,
                                fun h => absurd h (by decide)⟩)
                            fun hrbNe => ?_
                          rcases hrbOk (hrb01.resolve_left (of_decide_eq_false hrbNe)) with
                            ⟨hacc3B, hacc3Ev⟩
                          c0_hfast_nogrp_nobound
                          exact hJok2i (ok1, ()) m3 ⟨hok1_01, acc3, ha3L, hm3, fun _ =>
                            ⟨hacc3B, match_accum2_close hscAs0 (by rw [hscI.1, hscI.2])
                              hacc1Ev hacc2Ev hacc3Ev⟩⟩
                        · have hok1_0 : ok1 = 0#64 :=
                            hok1_01.resolve_right (of_decide_eq_false hok1NB)
                          c0_hfast_nogrp_nobound
                          exact hJok2 (ok1, ()) m2 ⟨hok1_01, acc2, ha2L, hm2,
                            fun h => absurd (hok1_0.symm.trans h) (by decide)⟩
                    · refine wp_call_lin_accum hAcc hctx hwFit hstEq (nvS := nvSortBv)
                        rfl rfl (by dsimp only [Arg.val, nvSortBv, fmBv]; rfl) rfl
                        hnvsLo hnvsHi hnvPos hnvLe hasLe haLt (mkSortOk haEq) hvmPtr hvmBnd
                        ha1L hacc1B hfm0A hfm1A hm1
                        fun ra acc2 m2 hra01 ha2L hm2 hraOk => ?_
                      c0_hstraight
                      refine wp_jnz_split'
                        (fun _ => by
                          c0_hfast_nogrp_nobound
                          exact hJok1 (0#64, ()) m2 ⟨Or.inl rfl, acc2, ha2L, hm2,
                            fun h => absurd h (by decide)⟩)
                        fun hraNe => ?_
                      c0_hfast_nogrp_nobound
                      exact hJok1 (1#64, ()) m2 ⟨Or.inr rfl, acc2, ha2L, hm2, fun _ =>
                        hraOk (hra01.resolve_left (of_decide_eq_false hraNe))⟩
                  · c0_hstraight; refine wp_jnz_split' (fun ht1B => ?_) (fun htNe1B => ?_)
                    · have ht1 : tightBv = 1#32 := of_decide_eq_true ht1B
                      c0_hstraight
                      refine wp_store_acc64 accB 0 (by omega) (match_mem_focus_arr.mp hmZ)
                        (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
                      dsimp only [Arg.val] at hm1
                      change (array (t := i64) accB (accZ.set 0 1#64) ⋆ _) m1 at hm1
                      have hm1' : (MatchFastF fMode (accZ.set 0 1#64) F ⋆
                          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
                           R_hyp ⋆ array (t := i64) accB (accZ.set 0 1#64) ⋆
                           region (accB + BitVec.ofNat 64 (8 * nVars)) remB)) m1 :=
                        mfast_set0 (by framecalc using hm1)
                      c0_hfast_nogrp_nobound
                      exact hJt1 () m1 (by dsimp only [acc1]; simp only [ht1, ↓reduceIte]
                                           unfold MatchAtomAccMem; framecalc using hm1')
                    · have htNe1 : tightBv ≠ 1#32 := of_decide_eq_false htNe1B
                      c0_hfast_nogrp_nobound
                      exact hJt1 () mlZ (by dsimp only [acc1]; simp only [htNe1, ↓reduceIte]
                                            exact hmZ)
                · c0_hstraight
                  refine wp_jnz_split' (fun hfmZB => ?_) (fun hfmNeB => ?_)
                  · have hfmZ : fmBv = 0#64 := of_decide_eq_true hfmZB
                    rcases hfm0 hfmZ with ⟨rfl, haccEq, hlcmEq, hlenEq, hremEq, hscrEq, hflEq,
                      hscrGe, hscrMin, hscrEnd, _⟩
                    subst accB; subst lcmScr; subst lcmLen; subst remB; subst ScrInit; subst F_lcm
                    have hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64 := by
                      rw [hscrEnd]; exact hwFit
                    step_match_lfk_zero_init in0Ptr, certPtr, workPtr, scratchPtr, in0, cert, st,
                      nVars, scrLen, R_hyp, F, hscrMin, hscrFit, hmS, mS, accZ, haZL, hmZ, hzZ, mlZ
                    c0_hfast_nogrp_nobound
                    exact hJzi () mlZ ⟨accZ, haZL, hmZ, hzZ⟩
                  · have hfmNe : fmBv ≠ 0#64 := of_decide_eq_false hfmNeB
                    rcases hfm1 hfmNe with ⟨htCap, htWs, rfl, _, _, _, _, haccEq, hlenEq, hscrEq,
                      _, _, dirty0, acc0, _, ha0L, hz0, _, hBack⟩
                    subst accB; subst lcmLen; subst ScrInit
                    c0_hfast_nogrp_nobound
                    exact hJzi () mS ⟨acc0, ha0L, (hBack mS hmS).1, hz0⟩
              · exact wp_match_lfk_scale hLcm hGcd64 hctx hwFit hstEq hnvPos hnvLe haLt hbLt
                  hvmPtr hvmBnd hLcmScr hlcmGe hlcmEnd hmLcm hret0_lcm fun scaleBv mS hsc =>
                  hJsc (scaleBv, ()) mS hsc
            · step_match_lfk_accb fmBv, hfm1, hfm0, scratchPtr, hJab
          · step_match_lfk_tight hypBs, hkDec, h, relBv, isIntAtom, hJtight, hret0_m
        · step_match_lfk_rel in0, cert, curBv, nr, hbNr, hneg01, hctx, hcurLt, hnr, har2,
            ha0S, hopRaw, d, isIntAtom, hJrel, hret0_m
      · step_match_lfk_ii hsp0, nr, arithSort, d, ha0SortOk, hJii
    · step_match_lfk_sp hsp0, arithSort, hJsp, hret0_m
  · step_match_lfk_unwrap negAndSort, d, atomTid, hctx, hatomLt, hJunw, neg


#assert_std3 cpc_match_lfk_atom_wp

/-- All 24 functions of `cpc_sub_cc_lfk_fns` satisfy `subCcLfkSpecs` (`<= std3`). -/
public theorem cpcSubCcLfk_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hExt : Γ.Sat extSpecs) (hV : Γ.Sat specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs) :
    TableImpl Γ cpc_sub_cc_lfk_fns subCcLfkSpecs :=
  ⟨SpecEntry.Impl.of (cpc_aux_rd32_wp Γ (has_cpc_rd_u8 hV)),
   SpecEntry.Impl.of (cpc_aux_rd64_wp Γ (has_cpc_aux_rd32 hC)),
   SpecEntry.Impl.of (cpc_cert_aux_off_wp Γ),
   SpecEntry.Impl.of (cpc_node_lit_base_wp Γ),
   SpecEntry.Impl.of (cpc_node_lit_bound_wp Γ),
   SpecEntry.Impl.of (cpc_sym_addr_wp Γ),
   SpecEntry.Impl.of (cpc_eq_matches_wp Γ (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_lit_justifies_eq_wp Γ (has_cpc_unwrap_not hR) (has_cpc_eq_matches hC)),
   SpecEntry.Impl.of (cpc_justify_eq_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_lit_justifies_eq hC)),
   SpecEntry.Impl.of (cpc_check_sub_cc_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC)
     (has_cpc_sym_addr hC) (has_cpc_justify_eq hC) (has_cc_solve_bytes hAgree)),
   SpecEntry.Impl.of (cpc_lin_mul_i64_wp Γ),
   SpecEntry.Impl.of (cpc_lin_read_const_wp Γ (has_cpc_node_addr hV) (has_cpc_node_lit_base hC)
     (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   SpecEntry.Impl.of (cpc_lin_scale_const_wp Γ (has_cpc_lin_read_const hC)
     (has_cpc_lin_mul_i64 hC) (has_cpc_node_addr hV) (has_cpc_node_lit_base hC)
     (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   SpecEntry.Impl.of (cpc_lin_const_den_wp Γ (has_cpc_lin_read_const hC) (has_cpc_node_addr hV)
     (has_cpc_node_lit_base hC) (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   SpecEntry.Impl.of (cpc_lin_expr_lcm_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_gcd64 hExt)
     (has_cpc_lin_const_den hC) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)
     (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_lin_accum_expr_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)
     (has_cpc_lin_scale_const hC)),
   SpecEntry.Impl.of (cpc_match_lfk_atom_wp Γ (has_cpc_unwrap_not hR) (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_aux_rd64 hC) (has_cpc_lin_expr_lcm hC)
     (has_cpc_gcd64 hExt) (has_cpc_lin_accum_expr hC)),
   SpecEntry.Impl.of (cpc_justify_lfk_hyp_wp Γ (has_cpc_aux_rd64 hC) (has_cpc_rd_u32 hV)
     (has_cpc_match_lfk_atom hC) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)),
   SpecEntry.Impl.of (cpc_validate_vmap_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_node_spack hV)),
   SpecEntry.Impl.of (cpc_check_ord_edges_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)
     (has_cpc_justify_lfk_hyp hC)),
   SpecEntry.Impl.of (cpc_check_sub_lfk_wp Γ hAgree (has_cpc_cert_aux_off hC) (has_cpc_rd_u32 hV)
     (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC) (has_cpc_validate_vmap hC)
     (has_cpc_justify_lfk_hyp hC) (has_cpc_check_ord_edges hC)),
   SpecEntry.Impl.of (cpc_match_bb_path_bound_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)),
   SpecEntry.Impl.of (cpc_check_bb_leaf_wp Γ (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC)
     (has_cpc_aux_rd64 hC) (has_cpc_validate_vmap hC) (has_cpc_justify_lfk_hyp hC)
     (has_cpc_match_bb_path_bound hC) (has_lfk_check_bytes hAgree)),
   SpecEntry.Impl.of (cpc_check_sub_lia_bb_wp Γ (has_cpc_rd_u32 hV) (has_cpc_rd_u64 hV)
     (has_cpc_node_spack hV) (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC)
     (has_cpc_check_bb_leaf hC)),
   trivial⟩

#assert_std3 cpcSubCcLfk_tableImpl
#assert_std3 cpc_check_sub_cc_wp
#assert_std3 cpc_check_sub_lfk_wp
#assert_std3 cpc_check_sub_lia_bb_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
