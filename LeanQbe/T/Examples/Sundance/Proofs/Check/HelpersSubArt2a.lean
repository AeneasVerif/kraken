/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt1d
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Sundance Standalone `StepOp.subArt` — FrameCalc WP Proofs Part 2a (`20..25`)

Zero-`grind` FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry,
`0` warnings, `0` `maxHeartbeats` bumps) for C0 functions `20..25`:
- `sc_bvp_check_sdiv_branch`
- `sc_bvp_check_smod_branch`
- `sc_bvp_check_signed_div_conj`
- `sc_bvp_extract_def_z`
- `sc_bvp_check_def_conj`
- `sc_bvp_justify_conj`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

private structure HideQ2a (P : Prop) : Prop where
  val : P

/-! ## 1. Call Combinators (`20..26`) & State/Array/Tail Helpers -/

theorem wp_bvp_check_sdiv_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_sdiv_branch" scBvpCheckSdivBranchSpec)
    {progPtr br a b z wAndNeg : BitVec 64} {aBr aA aB aZ aWn : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hBr : aBr.val = br) (hA : aA.val = a) (hB : aB.val = b)
    (hZ : aZ.val = z) (hWn : aWn.val = wAndNeg)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (assign : BVExpr.Assignment) (va vb vz : BitVec (wAndNeg.toNat / 2)),
        BvpEvalBv nodes assign a.toNat (wAndNeg.toNat / 2) va →
        BvpEvalBv nodes assign b.toNat (wAndNeg.toNat / 2) vb →
        BvpEvalBv nodes assign z.toNat (wAndNeg.toNat / 2) vz →
        BvpEvalBool nodes assign br.toNat
          (vz = if wAndNeg.toNat % 2 = 1 then -(BitVec.smtUDiv va vb)
                else BitVec.smtUDiv va vb)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_sdiv_branch"
      (Arg.var progPtr, aBr, aA, aB, aZ, aWn, ()) k) m := by
  simp only [wp, vals]; rw [hBr, hA, hB, hZ, hWn]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, br, a, b, z, wAndNeg, ()) m _ X ⟨progBytes, vars, cwords, nodes, prog, R,
      hp, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_smod_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_smod_branch" scBvpCheckSmodBranchSpec)
    {progPtr br u y z wAndSub : BitVec 64} {aBr aU aY aZ aWs : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hBr : aBr.val = br) (hU : aU.val = u) (hY : aY.val = y)
    (hZ : aZ.val = z) (hWs : aWs.val = wAndSub)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (assign : BVExpr.Assignment) (vu vy vz : BitVec (wAndSub.toNat / 2)),
        BvpEvalBv nodes assign u.toNat (wAndSub.toNat / 2) vu →
        BvpEvalBv nodes assign y.toNat (wAndSub.toNat / 2) vy →
        BvpEvalBv nodes assign z.toNat (wAndSub.toNat / 2) vz →
        BvpEvalBool nodes assign br.toNat
          (vz = if vu = 0#(wAndSub.toNat / 2) then vu
                else if wAndSub.toNat % 2 = 1 then vy - vu else vu + vy)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_smod_branch"
      (Arg.var progPtr, aBr, aU, aY, aZ, aWs, ()) k) m := by
  simp only [wp, vals]; rw [hBr, hU, hY, hZ, hWs]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, br, u, y, z, wAndSub, ()) m _ X ⟨progBytes, vars, cwords, nodes, prog, R,
      hp, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_signed_div_conj {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_signed_div_conj" scBvpCheckSignedDivConjSpec)
    {progPtr cj x y z wAndKind : BitVec 64} {aCj aX aY aZ aWk : Arg Val i64}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCj : aCj.val = cj) (hX : aX.val = x) (hY : aY.val = y)
    (hZ : aZ.val = z) (hWk : aWk.val = wAndKind)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → 0 < wAndKind.toNat / 4 ∧
        ∀ (assign : BVExpr.Assignment) (vx vy vz : BitVec (wAndKind.toNat / 4)),
          BvpEvalBv nodes assign x.toNat (wAndKind.toNat / 4) vx →
          BvpEvalBv nodes assign y.toNat (wAndKind.toNat / 4) vy →
          BvpEvalBv nodes assign z.toNat (wAndKind.toNat / 4) vz →
          BvpEvalBool nodes assign cj.toNat
            (vz = if wAndKind.toNat % 4 = 0 then BitVec.smtSDiv vx vy
                  else if wAndKind.toNat % 4 = 1 then BitVec.srem vx vy
                  else BitVec.smod vx vy)) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "sc_bvp_check_signed_div_conj" (Arg.var progPtr, aCj, aX, aY, aZ, aWk, ()) k) m := by
  simp only [wp, vals]; rw [hCj, hX, hY, hZ, hWk]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, cj, x, y, z, wAndKind, ()) m _ X ⟨progBytes, vars, cwords, nodes, prog, R,
      hp, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_extract_def_z {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_extract_def_z" scBvpExtractDefZSpec)
    {progPtr cj : BitVec 64} {aCj : Arg Val i64} {progBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCj : aCj.val = cj) (hv : ValidBVP1 progBytes) (h60 : progBytes.length < 2 ^ 60)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_bvp_extract_def_z"
      (Arg.var progPtr, aCj, ()) k) m := by
  simp only [wp, vals]; rw [hCj]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (progPtr, cj, ()) m _ X ⟨progBytes, R, hv, h60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_check_def_conj {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_check_def_conj" scBvpCheckDefConjSpec)
    {probPtr progPtr tmapPtr vmapPtr cj nTmap : BitVec 64} {aCj aNt : Arg Val i64}
    {prob : SundanceProb} {probBytes progBytes tmapBytes vmapBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {nVars : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCj : aCj.val = cj) (hNt : aNt.val = nTmap)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (hv : ArtVmapValid prob progBytes vmapBytes nVars)
    (hntLe : nTmap.toNat ≤ prob.nodes.size) (htmap : 4 * nTmap.toNat ≤ tmapBytes.length)
    (htmap60 : tmapBytes.length < 2 ^ 60) (hvmap60 : vmapBytes.length < 2 ^ 60)
    (hm : (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        let assign := mkArtAssign prob M ρ vmapBytes nVars
        ArtTmapValid prob M ρ assign nodes tmapBytes nTmap.toNat →
        BvpEvalBool nodes assign cj.toNat True) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_check_def_conj"
      (Arg.var probPtr, Arg.var progPtr, Arg.var tmapPtr, Arg.var vmapPtr, aCj, aNt, ()) k) m := by
  simp only [wp, vals]; rw [hCj, hNt]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, progPtr, tmapPtr, vmapPtr, cj, nTmap, ()) m _ X
      ⟨prob, probBytes, progBytes, tmapBytes, vmapBytes, vars, cwords, nodes, prog, nVars, R,
       hprob, hwf, htyp, hp, h60, hv, hntLe, htmap, htmap60, hvmap60, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bvp_justify_conj {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bvp_justify_conj" scBvpJustifyConjSpec)
    {statePtr soff progPtr tailPtr cj : BitVec 64} {aCj : Arg Val i64}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes progBytes tailBytes : List UInt8}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {nVars nTmap : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCj : aCj.val = cj) (hst : statePtr = st.workPtr)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hcert : decodeCertBytes? certBytes = some cert)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hcertWf : CertDagWf prob cert)
    (hstepLt : stepIdx < cert.steps.size) (hstep : cert.steps[stepIdx]? = some step)
    (hsoff : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hftLen : factTerms.length = cert.steps.size)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (htailLen : tailBytes.length = 16 + 4 * nVars + 4 * nTmap)
    (htail60 : tailBytes.length < 2 ^ 60)
    (hnv : (rd32Bs tailBytes 0).toNat = nVars) (hnt : (rd32Bs tailBytes 4).toNat = nTmap)
    (hv : ArtVmapValid prob progBytes (sliceBytes tailBytes 16 (4 * nVars)) nVars)
    (hntLe : nTmap ≤ prob.nodes.size)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        let vmapBs := sliceBytes tailBytes 16 (4 * nVars)
        let tmapBs := sliceBytes tailBytes (16 + 4 * nVars) (4 * nTmap)
        ∀ (M : Model (probToSig prob)),
          evalProb prob M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          let assign := mkArtAssign prob M (defaultVarEnv M) vmapBs nVars
          ArtTmapValid prob M (defaultVarEnv M) assign nodes tmapBs nTmap →
          BvpEvalBool nodes assign cj.toNat True) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bvp_justify_conj"
      (Arg.var statePtr, Arg.var soff, Arg.var progPtr, Arg.var tailPtr, aCj, ()) k) m := by
  simp only [wp, vals]; rw [hCj]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (statePtr, soff, progPtr, tailPtr, cj, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, progBytes, tailBytes, factTerms, stepIdx, step,
       vars, cwords, nodes, prog, nVars, nTmap, R, hst, hprob, hcert, hwf, htyp, hcertWf,
       hstepLt, hstep, hsoff, hftLen, hp, h60, htailLen, htail60, hnv, hnt, hv, hntLe, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_bv_lower_verify {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_bv_lower_verify" scBvLowerVerifySpec)
    {statePtr soff progPtr tailPtr : BitVec 64}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes progBytes tailBytes : List UInt8}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {nVmap nTmap : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hst : statePtr = st.workPtr)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hcert : decodeCertBytes? certBytes = some cert)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hcertWf : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hstepLt : stepIdx < cert.steps.size) (hstep : cert.steps[stepIdx]? = some step)
    (hsoff : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hftLen : factTerms.length = cert.steps.size)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (h60 : progBytes.length < 2 ^ 60)
    (htailLen : tailBytes.length = 16 + 4 * nVmap + 4 * nTmap)
    (htail60 : tailBytes.length < 2 ^ 60)
    (hnv : (rd32Bs tailBytes 0).toNat = nVmap) (hnt : (rd32Bs tailBytes 4).toNat = nTmap)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R) m)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
        ∀ (M : Model (probToSig prob)),
          evalProb prob M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          prog.eval (mkArtAssign prob M (defaultVarEnv M) vmapBs nVmap) = true) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_bv_lower_verify"
      (Arg.var statePtr, Arg.var soff, Arg.var progPtr, Arg.var tailPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (statePtr, soff, progPtr, tailPtr, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, progBytes, tailBytes, factTerms, stepIdx, step,
       vars, cwords, nodes, prog, nVmap, nTmap, R, hst, hprob, hcert, hwf, htyp, hcertWf,
       hnpn, hstepLt, hstep, hsoff, hftLen, hp, h60, htailLen, htail60, hnv, hnt, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_state_load_field0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {st : SundanceStateView} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont [i64]}
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m)
    (hk : wp Γ Q X (k st.probPtr) m) :
    wp Γ Q X (.load i64 (Arg.var st.workPtr) k) m := by
  have h1 : (cell64 (st.workPtr + 0#64) st.probPtr ⋆
      (array (t := i64) (st.workPtr + 8#64) st.toWords64.tail ⋆ R)) m := by
    rw [BitVec.add_zero, cell64_eq_cell]
    unfold SundanceStateAt SundanceStateView.toWords64 at hm
    simp only [array, SundanceStateView.toWords64, List.tail_cons] at hm ⊢
    framecalc using hm
  have hload := loadVal_cell64 h1
  rw [BitVec.add_zero] at hload
  simp only [wp]; exact ⟨st.probPtr, hload, hk⟩

theorem wp_state_load_field {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {st : SundanceStateView} {R : Mem 64 → Prop} {idx : Nat} {offBv v : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : offBv.toNat = 8 * idx) (hlt : idx < 16)
    (hget : st.toWords64[idx]'(by simp [SundanceStateView.toWords64]; exact hlt) = v)
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64,
                      args := (Arg.var st.workPtr, Arg.imm offBv, ()) } fun p =>
      .load i64 (Arg.var p.fst) k) m := by
  have hlen : st.toWords64.length = 16 := rfl
  have hoffBv : offBv = BitVec.ofNat 64 (8 * idx) :=
    BitVec.eq_of_toNat_eq (by rw [hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hdrop : st.toWords64.drop idx = v :: st.toWords64.drop (idx + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), hget]
  have hsplit : st.toWords64 = st.toWords64.take idx ++ (v :: st.toWords64.drop (idx + 1)) := by
    rw [← hdrop, List.take_append_drop]
  have hcell : (cell64 (st.workPtr + offBv) v ⋆
      (array (t := i64) st.workPtr (st.toWords64.take idx) ⋆
       array (t := i64) (st.workPtr + BitVec.ofNat 64 (8 * idx) + 8#64)
         (st.toWords64.drop (idx + 1)) ⋆ R)) m := by
    unfold SundanceStateAt at hm
    rw [hsplit, array_append] at hm
    have htk : (st.toWords64.take idx).length = idx := List.length_take_of_le (by omega)
    have hsz : i64.bytes = 8 := rfl
    rw [htk, hsz] at hm
    simp only [array] at hm
    rw [cell64_eq_cell, hoffBv]; framecalc using hm
  refine wp_let_add_vi (wp_load_cell64_at hcell hk)

theorem wp_load_fact_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {factPtr pidBv : BitVec 64} {factTerms : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hpid : pidBv.toNat < factTerms.length) (hft32 : factTerms.length < 2 ^ 30)
    (hm : (array (t := i32) factPtr factTerms ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 (factTerms.getD pidBv.toNat 0xFFFFFFFF#32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var pidBv, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var factPtr, Arg.var o.fst, ())) fun p =>
      .load i32 (Arg.var p.fst) fun raw =>
      .let_ (Op.mk (.zext 32 64) (Arg.var raw, ())) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have heq : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hcongr : ∀ a b (ha : a < factTerms.length) (hb : b < factTerms.length),
          a = b → factTerms[a]'ha = factTerms[b]'hb := by rintro a _ _ _ rfl; rfl
      have hget : factTerms[(pidBv * 4#64).toNat / 4]'(by omega) =
          factTerms.getD pidBv.toNat 0xFFFFFFFF#32 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hcongr _ _ _ _ heq
      simpa only [hget] using hk

theorem tail_split_vmap_tmap {tailPtr : BitVec 64} {tailBytes : List UInt8}
    {nVars nTmap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : tailBytes.length = 16 + 4 * nVars + 4 * nTmap)
    (h60 : tailBytes.length < 2 ^ 60)
    (hm : (bytes tailPtr tailBytes ⋆ R) m) :
    (bytes (tailPtr + (16 : BitVec 64)) (sliceBytes tailBytes 16 (4 * nVars)) ⋆
      bytes (tailPtr + (16 : BitVec 64) + BitVec.ofNat 64 nVars * (4 : BitVec 64))
        (sliceBytes tailBytes (16 + 4 * nVars) (4 * nTmap)) ⋆
      (bytes tailPtr (tailBytes.take 16) ⋆ R)) m := by
  have hs1 : tailBytes = tailBytes.take 16 ++ tailBytes.drop 16 := (List.take_append_drop 16 _).symm
  have hs2 : tailBytes.drop 16 =
      sliceBytes tailBytes 16 (4 * nVars) ++ sliceBytes tailBytes (16 + 4 * nVars) (4 * nTmap) := by
    unfold sliceBytes
    have h1 := (List.take_append_drop (4 * nVars) (tailBytes.drop 16)).symm
    rw [List.drop_drop] at h1
    have h2 : (tailBytes.drop (16 + 4 * nVars)).take (4 * nTmap) =
        tailBytes.drop (16 + 4 * nVars) :=
      List.take_of_length_le (by simp [hlen])
    rw [h2]; exact h1
  have htake16 : (tailBytes.take 16).length = 16 := List.length_take_of_le (by omega)
  have hvlen : (sliceBytes tailBytes 16 (4 * nVars)).length = 4 * nVars := by
    unfold sliceBytes; simp [List.length_take, List.length_drop, hlen]; omega
  have htlen : (sliceBytes tailBytes (16 + 4 * nVars) (4 * nTmap)).length = 4 * nTmap := by
    unfold sliceBytes; simp [List.length_take, List.length_drop, hlen]
  have hmul : BitVec.ofNat 64 (4 * nVars) = BitVec.ofNat 64 nVars * (4 : BitVec 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h16 : BitVec.ofNat 64 16 = (16 : BitVec 64) := rfl
  have hba : ∀ (p : BitVec 64) (a b : List UInt8), a.length + b.length ≤ 2 ^ 64 →
      bytes p (a ++ b) = (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b) := fun p a b h =>
    eq_append_At p a b h
  rw [hs1, hba tailPtr _ _ (by simp [hlen]; omega), htake16, h16, hs2,
    hba (tailPtr + (16 : BitVec 64)) _ _ (by rw [hvlen, htlen]; omega), hvlen, hmul] at hm
  framecalc using hm

private theorem bvp_const_cast2a {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid w1 w2 : Nat} {f : (w : Nat) → BitVec w} (hw : w1 = w2)
    (h : BvpEvalBv nodes assign nid w1 (f w1)) : BvpEvalBv nodes assign nid w2 (f w2) := by
  subst hw; exact h

private theorem bvp_sub_eval2a {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {res ny b0 b1 w w' : Nat} {v0 v1 : BitVec w} {assign : BVExpr.Assignment}
    (hw : w' = w) (hRL : res < u32At progBytes 3) (hRO : bvpNodeField progBytes res 0 = opAdd)
    (hRW : bvpNodeField progBytes res 1 = w) (hRA : bvpNodeField progBytes res 2 = b0)
    (hRB : bvpNodeField progBytes res 3 = ny)
    (hb0 : BvpEvalBv nodes assign b0 w v0) (hb1 : BvpEvalBv nodes assign b1 w v1)
    (hneg : ∀ u : BitVec w', BvpEvalBv nodes assign b1 w' u →
      BvpEvalBv nodes assign ny w' (-u)) :
    BvpEvalBv nodes assign res w (v0 - v1) := by
  subst hw
  have hadd := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB hb0 (hneg v1 hb1)).2.2.2.1 rfl
  rwa [← BitVec.sub_eq_add_neg] at hadd

private theorem bvp_w_sub1_2a {w : BitVec 64} {wn : Nat} (hw : w.toNat = wn) (hpos : 0 < wn) :
    (w - (1 : BitVec 64)).toNat = wn - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [hw, show (1 : BitVec 64).toNat = 1 from rfl]; omega)),
    hw, show (1 : BitVec 64).toNat = 1 from rfl]

/-! ## 2. `sc_bvp_check_sdiv_branch_wp` (`20`) -/

theorem sc_bvp_check_sdiv_branch_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hC01 : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec)
    (hCSpec : Γ.Has "sc_bvp_check_const_special" scBvpCheckConstSpecialSpec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec) :
    ∀ xs m Q X, scBvpCheckSdivBranchSpec xs m Q X →
      Func.wp Γ sc_bvp_check_sdiv_branch_body xs m Q X := by
  rintro ⟨progPtr, br, a, b, z, wAndNeg, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hQ_raw⟩
  have hQ := HideQ2a.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_check_sdiv_branch_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let w := wAndNeg.toNat / 2
  have hwBv : (wAndNeg >>> ((1 : BitVec 64).toNat % 64)).toNat = w := by
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hnegBv : (wAndNeg &&& (1 : BitVec 64)).toNat = wAndNeg.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  refine wp_let_shr_vi (wp_let_and_vi (wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun cond hcond => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun bt hbt => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun bf hbf => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
    hp.valid h60 hm fun z0 hz0 => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
    hp.valid h60 hm fun zval hzval => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
    hp.valid h60 hm fun qval hqval => wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inl rfl) hm
    fun rc0 hrc0 hok0 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc0Ne => ?_))))))))
  have hrc0_1 := hrc0.resolve_left hrc0Ne
  refine wp_let_cmp_eq_imm_split (fun hneg0 => wp_bvp_check_const_special hCSpec rfl rfl rfl hp
    h60 (Or.inl rfl) hm fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne =>
    wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
      fun rc2 hrc2 hok2 => by
      have hrc1_1 := hrc1.resolve_left hrc1Ne
      dsimp only [Arg.val] at hneg0
      have hm0 : wAndNeg.toNat % 2 = 0 := by rw [← hnegBv, hneg0]; rfl
      simp only [wp]; refine hQ.val rc2 hrc2 fun h2 assign va vb vz hva hvb hvz => ?_
      obtain ⟨hQL, hQO, hQW, hQA, hQB⟩ := hok2 h2
      rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩
      · exact absurd (hok0 hrc0_1).1 bvp_none_lt_absurd
      rcases hzval with rfl | ⟨hTL, hTO, hTW, hTA, hTB⟩
      · exact absurd (hok1 hrc1_1).1 bvp_none_lt_absurd
      rcases hqval with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩
      · exact absurd hQL bvp_none_lt_absurd
      rcases hcond with rfl | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
      rcases hbt with rfl | ⟨_, _, _, hIB⟩; · exact absurd hTL bvp_none_lt_absurd
      rcases hbf with rfl | ⟨_, _, _, hIC⟩; · exact absurd hFL bvp_none_lt_absurd
      dsimp only [Arg.val] at hQL hQO hQW hQA hQB hCL hCO hCW hCA hCB hTL hTO hTW hTA hTB
      dsimp only [Arg.val] at hFL hFO hFW hFA hFB hIL hIO hIW hIA hIB hIC
      rw [hwBv] at hQW
      have hz0V : BvpEvalBv nodes assign z0.toNat w (0#w) := by
        have h := (hok0 hrc0_1).2.2 assign; dsimp only [Arg.val] at h
        exact bvp_const_cast2a (f := fun n => 0#n) hwBv (by simpa using h)
      have haoV : BvpEvalBv nodes assign zval.toNat w (BitVec.allOnes w) := by
        have h := (hok1 hrc1_1).2.2 assign; dsimp only [Arg.val] at h
        exact bvp_const_cast2a (f := fun n => BitVec.allOnes n) hwBv (by simpa using h)
      have hqV := (bvpEvalBv_bin hp hQL hQO hQW hQA hQB hva hvb).2.2.2.2.2.1 rfl
      have hcE := (bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvb hz0V).1 rfl
      have htE := (bvpEvalBool_pred hp hTL hTO hTW hTA hTB.symm hvz haoV).1 rfl
      have hfE := (bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz hqV).1 rfl
      have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm hcE htE hfE
      refine bvpEvalBool_iff_congr hite ?_
      simp only [hm0, show (0 = 1) = False by decide, ↓reduceIte, Core.smtIte, BitVec.smtUDiv]
      dsimp only [w]
      have h0eq : (0 : BitVec (wAndNeg.toNat / 2)) = 0#(wAndNeg.toNat / 2) := rfl
      rw [h0eq, ← BitVec.udiv_eq]
      split <;> rfl))
    (fun hnegNe0 => wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inr rfl) hm
      fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne =>
      wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun nq _ =>
      wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun qraw _ =>
      wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun rc2 hrc2 hok2 =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hrc2Ne => wp_let_zext32_imm
      (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm fun rc3 hrc3 hok3 => by
        have hrc1_1 := hrc1.resolve_left hrc1Ne; have hrc2_1 := hrc2.resolve_left hrc2Ne
        have hm1 : wAndNeg.toNat % 2 = 1 := by
          have hlt2 : wAndNeg.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
          have hne : wAndNeg.toNat % 2 ≠ 0 := fun h0 =>
            hnegNe0 (BitVec.eq_of_toNat_eq (by rw [hnegBv, h0]; rfl))
          omega
        simp only [wp]; refine hQ.val rc3 hrc3 fun h3 assign va vb vz hva hvb hvz => ?_
        obtain ⟨hQL, hQO, hQW, hQA, hQB⟩ := hok3 h3
        rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩
        · exact absurd (hok0 hrc0_1).1 bvp_none_lt_absurd
        rcases hzval with rfl | ⟨hTL, hTO, hTW, hTA, hTB⟩
        · exact absurd (hok1 hrc1_1).1 bvp_none_lt_absurd
        rcases hqval with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩
        · exact absurd (hok2 hrc2_1).1 bvp_none_lt_absurd
        rcases hcond with rfl | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
        rcases hbt with rfl | ⟨_, _, _, hIB⟩; · exact absurd hTL bvp_none_lt_absurd
        rcases hbf with rfl | ⟨_, _, _, hIC⟩; · exact absurd hFL bvp_none_lt_absurd
        dsimp only [Arg.val] at hQL hQO hQW hQA hQB hCL hCO hCW hCA hCB hTL hTO hTW hTA hTB
        dsimp only [Arg.val] at hFL hFO hFW hFA hFB hIL hIO hIW hIA hIB hIC
        rw [hwBv] at hQW
        have hz0V : BvpEvalBv nodes assign z0.toNat w (0#w) := by
          have h := (hok0 hrc0_1).2.2 assign; dsimp only [Arg.val] at h
          exact bvp_const_cast2a (f := fun n => 0#n) hwBv (by simpa using h)
        have honeV : BvpEvalBv nodes assign zval.toNat w (1#w) := by
          have h := (hok1 hrc1_1).2.2 assign; dsimp only [Arg.val] at h
          exact bvp_const_cast2a (f := fun n => 1#n) hwBv (by simpa using h)
        have hqrV := (bvpEvalBv_bin hp hQL hQO hQW hQA hQB hva hvb).2.2.2.2.2.1 rfl
        have hqV : BvpEvalBv nodes assign qval.toNat w (-(va / vb)) := by
          have hfn : ∀ (a : Nat) (ha : a = w),
              (∀ u : BitVec a, BvpEvalBv nodes assign qraw.toNat a u →
                BvpEvalBv nodes assign qval.toNat a (-u)) →
              BvpEvalBv nodes assign qval.toNat w (-(va / vb)) := by
            rintro _ rfl hn; exact hn _ hqrV
          exact hfn _ hwBv (fun u hu => by
            have h := (hok2 hrc2_1).2 assign u hu; dsimp only [Arg.val] at h; exact h)
        have hcE := (bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvb hz0V).1 rfl
        have htE := (bvpEvalBool_pred hp hTL hTO hTW hTA hTB.symm hvz honeV).1 rfl
        have hfE := (bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz hqV).1 rfl
        have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm hcE htE hfE
        refine bvpEvalBool_iff_congr hite ?_
        simp only [hm1, ↓reduceIte, Core.smtIte, BitVec.smtUDiv]
        dsimp only [w]
        have h0eq : (0 : BitVec (wAndNeg.toNat / 2)) = 0#(wAndNeg.toNat / 2) := rfl
        have hnegAO : -(BitVec.allOnes (wAndNeg.toNat / 2)) = 1#(wAndNeg.toNat / 2) := by
          rw [BitVec.neg_eq_not_add, BitVec.not_allOnes, BitVec.zero_add]
        rw [h0eq, ← BitVec.udiv_eq]
        split <;> simp [hnegAO]))))

/-! ## 3. `sc_bvp_check_smod_branch_wp` (`21`) -/

theorem sc_bvp_check_smod_branch_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hC01 : Γ.Has "sc_bvp_check_const01" scBvpCheckConst01Spec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec) :
    ∀ xs m Q X, scBvpCheckSmodBranchSpec xs m Q X →
      Func.wp Γ sc_bvp_check_smod_branch_body xs m Q X := by
  rintro ⟨progPtr, br, u, y, z, wAndSub, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hQ_raw⟩
  have hQ := HideQ2a.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_check_smod_branch_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let w := wAndSub.toNat / 2
  have hwBv : (wAndSub >>> ((1 : BitVec 64).toNat % 64)).toNat = w := by
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hsubBv : (wAndSub &&& (1 : BitVec 64)).toNat = wAndSub.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  refine wp_let_shr_vi (wp_let_and_vi (wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun cond hcond => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun bt hbt => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun bf hbf => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
    hp.valid h60 hm fun z0 hz0 => wp_bvp_check_const01 hC01 rfl rfl rfl hp h60 (Or.inl rfl) hm
    fun rc0 hrc0 hok0 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc0Ne => wp_let_zext32_imm
    (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm fun rc1 hrc1 hok1 =>
    wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl
    rfl hp.valid h60 hm fun rhs hrhs => ?_))))))))
  have hrc0_1 := hrc0.resolve_left hrc0Ne; have hrc1_1 := hrc1.resolve_left hrc1Ne
  refine wp_let_cmp_eq_imm_split (fun hsub0 => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl
    rfl rfl rfl hp.valid h60 hm fun rc2 hrc2 hok2 => by
      dsimp only [Arg.val] at hsub0
      have hm0 : wAndSub.toNat % 2 = 0 := by rw [← hsubBv, hsub0]; rfl
      simp only [wp]; refine hQ.val rc2 hrc2 fun h2 assign vu vy vz hvu hvy hvz => ?_
      obtain ⟨hTL, hTO, hTW, hTA, hTB⟩ := hok1 hrc1_1
      obtain ⟨hRL, hRO, hRW, hRA, hRB⟩ := hok2 h2
      rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩
      · exact absurd (hok0 hrc0_1).1 bvp_none_lt_absurd
      rcases hrhs with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩
      · exact absurd hRL bvp_none_lt_absurd
      rcases hcond with rfl | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
      rcases hbt with rfl | ⟨_, _, _, hIB⟩; · exact absurd hTL bvp_none_lt_absurd
      rcases hbf with rfl | ⟨_, _, _, hIC⟩; · exact absurd hFL bvp_none_lt_absurd
      dsimp only [Arg.val] at hTL hTO hTW hTA hTB hRL hRO hRW hRA hRB hCL hCO hCW hCA hCB
      dsimp only [Arg.val] at hFL hFO hFW hFA hFB hIL hIO hIW hIA hIB hIC
      rw [hwBv] at hRW
      have hz0V : BvpEvalBv nodes assign z0.toNat w (0#w) := by
        have h := (hok0 hrc0_1).2.2 assign; dsimp only [Arg.val] at h
        exact bvp_const_cast2a (f := fun n => 0#n) hwBv (by simpa using h)
      have haddV := (bvpEvalBv_bin hp hRL hRO hRW hRA hRB hvu hvy).2.2.2.1 rfl
      have hcE := (bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvu hz0V).1 rfl
      have htE := (bvpEvalBool_pred hp hTL hTO hTW hTA hTB hvz hvu).1 rfl
      have hfE := (bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz haddV).1 rfl
      have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm hcE htE hfE
      refine bvpEvalBool_iff_congr hite ?_
      simp only [hm0, show (0 = 1) = False by decide, ↓reduceIte, Core.smtIte]
      dsimp only [w]
      split <;> rfl))
    (fun hsubNe0 => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hm
      fun nu hnu => wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun rc2 hrc2 hok2 => by
      have hm1 : wAndSub.toNat % 2 = 1 := by
        have hlt2 : wAndSub.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
        have hne : wAndSub.toNat % 2 ≠ 0 := fun h0 =>
          hsubNe0 (BitVec.eq_of_toNat_eq (by rw [hsubBv, h0]; rfl))
        omega
      simp only [wp]; refine hQ.val rc2 hrc2 fun h2 assign vu vy vz hvu hvy hvz => ?_
      obtain ⟨hTL, hTO, hTW, hTA, hTB⟩ := hok1 hrc1_1
      rcases hz0 with rfl | ⟨hCL, hCO, hCW, hCA, hCB⟩
      · exact absurd (hok0 hrc0_1).1 bvp_none_lt_absurd
      rcases hnu with rfl | ⟨hRL, hRO, hRW, hRA, hRB⟩
      · exact absurd (hok2 h2).1 bvp_none_lt_absurd
      rcases hrhs with rfl | ⟨hFL, hFO, hFW, hFA, hFB⟩
      · exact absurd hRL bvp_none_lt_absurd
      rcases hcond with rfl | ⟨hIL, hIO, hIW, hIA⟩; · exact absurd hCL bvp_none_lt_absurd
      rcases hbt with rfl | ⟨_, _, _, hIB⟩; · exact absurd hTL bvp_none_lt_absurd
      rcases hbf with rfl | ⟨_, _, _, hIC⟩; · exact absurd hFL bvp_none_lt_absurd
      dsimp only [Arg.val] at hTL hTO hTW hTA hTB hRL hRO hRW hRA hRB hCL hCO hCW hCA hCB
      dsimp only [Arg.val] at hFL hFO hFW hFA hFB hIL hIO hIW hIA hIB hIC
      rw [hwBv] at hRW
      have hz0V : BvpEvalBv nodes assign z0.toNat w (0#w) := by
        have h := (hok0 hrc0_1).2.2 assign; dsimp only [Arg.val] at h
        exact bvp_const_cast2a (f := fun n => 0#n) hwBv (by simpa using h)
      have hsubV := bvp_sub_eval2a hp hwBv hRL hRO hRW hRA hRB.symm hvy hvu
        (fun u hu => by have h := (hok2 h2).2 assign u hu; dsimp only [Arg.val] at h; exact h)
      have hcE := (bvpEvalBool_pred hp hCL hCO hCW hCA hCB.symm hvu hz0V).1 rfl
      have htE := (bvpEvalBool_pred hp hTL hTO hTW hTA hTB hvz hvu).1 rfl
      have hfE := (bvpEvalBool_pred hp hFL hFO hFW hFA hFB.symm hvz hsubV).1 rfl
      have hite := bvpEvalBool_ite hp hIL hIO hIW hIA.symm hIB.symm hIC.symm hcE htE hfE
      refine bvpEvalBool_iff_congr hite ?_
      simp only [hm1, ↓reduceIte, Core.smtIte]
      dsimp only [w]
      split <;> rfl))

/-! ## 4. `sc_bvp_check_signed_div_conj_wp` (`22`) -/

private theorem signed_div_4way_ite {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {cj bt bf sx sy1 sy2 btt btf bft bff x y w : Nat}
    {vx vy : BitVec w} {Ptt Ptf Pft Pff : Prop} {assign : BVExpr.Assignment}
    (hvx : BvpEvalBv nodes assign x w vx) (hvy : BvpEvalBv nodes assign y w vy)
    (hCL : cj < u32At progBytes 3) (hCO : bvpNodeField progBytes cj 0 = opIte)
    (hCW : bvpNodeField progBytes cj 1 = 1) (hCA : bvpNodeField progBytes cj 2 = sx)
    (hCB : bvpNodeField progBytes cj 3 = bt) (hCC : bvpNodeField progBytes cj 4 = bf)
    (hTL : bt < u32At progBytes 3) (hTO : bvpNodeField progBytes bt 0 = opIte)
    (hTW : bvpNodeField progBytes bt 1 = 1) (hTA : bvpNodeField progBytes bt 2 = sy1)
    (hTB : bvpNodeField progBytes bt 3 = btt) (hTC : bvpNodeField progBytes bt 4 = btf)
    (hFL : bf < u32At progBytes 3) (hFO : bvpNodeField progBytes bf 0 = opIte)
    (hFW : bvpNodeField progBytes bf 1 = 1) (hFA : bvpNodeField progBytes bf 2 = sy2)
    (hFB : bvpNodeField progBytes bf 3 = bft) (hFC : bvpNodeField progBytes bf 4 = bff)
    (hsxL : sx < u32At progBytes 3) (hsxO : bvpNodeField progBytes sx 0 = opGetLsbD)
    (hsxW : bvpNodeField progBytes sx 1 = 1) (hsxA : bvpNodeField progBytes sx 2 = x)
    (hsxB : bvpNodeField progBytes sx 3 = w - 1)
    (hs1L : sy1 < u32At progBytes 3) (hs1O : bvpNodeField progBytes sy1 0 = opGetLsbD)
    (hs1W : bvpNodeField progBytes sy1 1 = 1) (hs1A : bvpNodeField progBytes sy1 2 = y)
    (hs1B : bvpNodeField progBytes sy1 3 = w - 1)
    (hs2L : sy2 < u32At progBytes 3) (hs2O : bvpNodeField progBytes sy2 0 = opGetLsbD)
    (hs2W : bvpNodeField progBytes sy2 1 = 1) (hs2A : bvpNodeField progBytes sy2 2 = y)
    (hs2B : bvpNodeField progBytes sy2 3 = w - 1)
    (hBtt : BvpEvalBool nodes assign btt Ptt) (hBtf : BvpEvalBool nodes assign btf Ptf)
    (hBft : BvpEvalBool nodes assign bft Pft) (hBff : BvpEvalBool nodes assign bff Pff) :
    BvpEvalBool nodes assign cj
      (Core.smtIte (vx.msb = true)
        (Core.smtIte (vy.msb = true) Ptt Ptf)
        (Core.smtIte (vy.msb = true) Pft Pff)) := by
  have hsxE := bvpEvalBool_getLsbD hp hsxL hsxO hsxW hsxA hsxB hvx
  have hs1E := bvpEvalBool_getLsbD hp hs1L hs1O hs1W hs1A hs1B hvy
  have hs2E := bvpEvalBool_getLsbD hp hs2L hs2O hs2W hs2A hs2B hvy
  simp only [BitVec.msb_eq_getLsbD_last]
  have hbtE := bvpEvalBool_ite hp hTL hTO hTW hTA hTB hTC hs1E hBtt hBtf
  have hbfE := bvpEvalBool_ite hp hFL hFO hFW hFA hFB hFC hs2E hBft hBff
  exact bvpEvalBool_ite hp hCL hCO hCW hCA hCB hCC hsxE hbtE hbfE

private theorem signed_div_neg_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nx x w w' : Nat} {v : BitVec w} (hw : w' = w) (hv : BvpEvalBv nodes assign x w v)
    (hneg : ∀ u : BitVec w', BvpEvalBv nodes assign x w' u → BvpEvalBv nodes assign nx w' (-u)) :
    BvpEvalBv nodes assign nx w (-v) := by
  subst hw; exact hneg v hv

theorem sc_bvp_check_signed_div_conj_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hML : Γ.Has "sc_bvp_match_l" scBvpMatchLSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hNeg : Γ.Has "sc_bvp_check_neg" scBvpCheckNegSpec)
    (hSdiv : Γ.Has "sc_bvp_check_sdiv_branch" scBvpCheckSdivBranchSpec)
    (hSmod : Γ.Has "sc_bvp_check_smod_branch" scBvpCheckSmodBranchSpec) :
    ∀ xs m Q X, scBvpCheckSignedDivConjSpec xs m Q X →
      Func.wp Γ sc_bvp_check_signed_div_conj_body xs m Q X := by
  rintro ⟨progPtr, cj, x, y, z, wAndKind, ⟨⟩⟩ mem Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, h60, hm, hQ_raw⟩
  have hQ := HideQ2a.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_check_signed_div_conj_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let w := wAndKind.toNat / 4
  let kind := wAndKind.toNat % 4
  have hwBv : (wAndKind >>> ((2 : BitVec 64).toNat % 64)).toNat = w := by
    rw [BitVec.toNat_ushiftRight, show (2 : BitVec 64).toNat % 64 = 2 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hkBv : (wAndKind &&& (3 : BitVec 64)).toNat = kind := by
    rw [BitVec.toNat_and, show (3 : BitVec 64).toNat = 3 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  refine wp_let_shr_vi (wp_let_and_vi (wp_let_cmp_eq_imm_ret0 hret0 fun hwNe => ?_))
  have hwPos : 0 < w := by
    have hne : w ≠ 0 := fun h0 => hwNe (BitVec.eq_of_toNat_eq (by rw [hwBv, h0]; rfl))
    omega
  have hwLt62 : w < 2 ^ 62 := by have := wAndKind.isLt; omega
  have hwM1 : ((wAndKind >>> ((2 : BitVec 64).toNat % 64)) - (1 : BitVec 64)).toNat = w - 1 :=
    bvp_w_sub1_2a hwBv hwPos
  refine wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun sx hsx =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun bt hbt =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun bf hbf =>
    wp_let_zext32_imm (wp_let_sub_vi (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
    fun rc0 hrc0 hok0 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc0Ne =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun sy1 hsy1 =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun btt hbtt =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun btf hbtf =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun sy2 hsy2 =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun bft hbft =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun bff hbff =>
    wp_let_zext32_imm (wp_let_sub_vi (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
    fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne =>
    wp_let_zext32_imm (wp_let_sub_vi (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
    fun rc2 hrc2 hok2 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc2Ne => ?_)))))))))))))))
  have hrc0_1 := hrc0.resolve_left hrc0Ne; have hrc1_1 := hrc1.resolve_left hrc1Ne
  have hrc2_1 := hrc2.resolve_left hrc2Ne
  have h4way : ∀ (assign : BVExpr.Assignment) (vx vy : BitVec w) {Ptt Ptf Pft Pff : Prop},
      BvpEvalBv nodes assign x.toNat w vx → BvpEvalBv nodes assign y.toNat w vy →
      BvpEvalBool nodes assign btt.toNat Ptt → BvpEvalBool nodes assign btf.toNat Ptf →
      BvpEvalBool nodes assign bft.toNat Pft → BvpEvalBool nodes assign bff.toNat Pff →
      BvpEvalBool nodes assign cj.toNat
        (Core.smtIte (vx.msb = true) (Core.smtIte (vy.msb = true) Ptt Ptf)
          (Core.smtIte (vy.msb = true) Pft Pff)) := by
    intro assign vx vy Ptt Ptf Pft Pff hvx hvy h1 h2 h3 h4
    obtain ⟨hsxL, hsxO, hsxW, hsxA, hsxB⟩ := hok0 hrc0_1
    obtain ⟨hs1L, hs1O, hs1W, hs1A, hs1B⟩ := hok1 hrc1_1
    obtain ⟨hs2L, hs2O, hs2W, hs2A, hs2B⟩ := hok2 hrc2_1
    rcases hsx with rfl | ⟨hCL, hCO, hCW, hCA⟩; · exact absurd hsxL bvp_none_lt_absurd
    rcases hbt with ⟨_, hNot⟩ | ⟨_, _, _, hCB⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
    rcases hbf with ⟨_, hNot⟩ | ⟨_, _, _, hCC⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
    rcases hsy1 with rfl | ⟨hTL, hTO, hTW, hTA⟩; · exact absurd hs1L bvp_none_lt_absurd
    rcases hbtt with ⟨_, hNot⟩ | ⟨_, _, _, hTB⟩; · exact absurd ⟨hTL, hTO, hTW⟩ hNot
    rcases hbtf with ⟨_, hNot⟩ | ⟨_, _, _, hTC⟩; · exact absurd ⟨hTL, hTO, hTW⟩ hNot
    rcases hsy2 with rfl | ⟨hFL, hFO, hFW, hFA⟩; · exact absurd hs2L bvp_none_lt_absurd
    rcases hbft with ⟨_, hNot⟩ | ⟨_, _, _, hFB⟩; · exact absurd ⟨hFL, hFO, hFW⟩ hNot
    rcases hbff with ⟨_, hNot⟩ | ⟨_, _, _, hFC⟩; · exact absurd ⟨hFL, hFO, hFW⟩ hNot
    dsimp only [Arg.val] at hsxL hsxO hsxW hsxA hsxB hs1L hs1O hs1W hs1A hs1B
    dsimp only [Arg.val] at hs2L hs2O hs2W hs2A hs2B hTL hTO hTW hTA hTB hTC
    dsimp only [Arg.val] at hFL hFO hFW hFA hFB hFC hCL hCO hCW hCA hCB hCC
    rw [hwM1] at hsxB hs1B hs2B
    exact signed_div_4way_ite hp hvx hvy hCL hCO hCW hCA.symm hCB.symm hCC.symm
      hTL hTO hTW hTA.symm hTB.symm hTC.symm hFL hFO hFW hFA.symm hFB.symm hFC.symm
      hsxL hsxO hsxW hsxA hsxB hs1L hs1O hs1W hs1A hs1B hs2L hs2O hs2W hs2A hs2B h1 h2 h3 h4
  have hsh0 : ((wAndKind >>> ((2 : BitVec 64).toNat % 64)) <<<
      ((1 : BitVec 64).toNat % 64)).toNat = 2 * w := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl, hwBv,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hsh1 := bv64_shl1_or_bit (d := wAndKind >>> ((2 : BitVec 64).toNat % 64))
    (isSgn := (1 : BitVec 64)) (bit := 1) hwBv (show (1 : BitVec 64).toNat = 1 from rfl)
    (by omega) hwLt62
  refine wp_let_cmp_eq_imm_split (fun hk0 => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
    hp.valid h60 hm fun ttc _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60
    hm fun ttf _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun ny _ =>
    wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hm fun utt _ =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun nx _ =>
    wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun r1 hr1 ho1 => wp_let_cmp_eq_imm_ret0 hret0
    fun hr1Ne => wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun r2 hr2 ho2 =>
    wp_let_cmp_eq_imm_ret0 hret0 fun hr2Ne => wp_let_shl_vi (wp_bvp_check_sdiv_branch hSdiv rfl
    rfl rfl rfl rfl hp h60 hm fun r3 hr3 ho3 => wp_let_cmp_eq_imm_ret0 hret0 fun hr3Ne =>
    wp_let_shl_vi (wp_let_or_vi (wp_bvp_check_sdiv_branch hSdiv rfl rfl rfl rfl rfl hp h60 hm
    fun r4 hr4 ho4 => wp_let_cmp_eq_imm_ret0 hret0 fun hr4Ne => wp_let_shl_vi (wp_let_or_vi
    (wp_bvp_check_sdiv_branch hSdiv rfl rfl rfl rfl rfl hp h60 hm fun r5 hr5 ho5 =>
    wp_let_cmp_eq_imm_ret0 hret0 fun hr5Ne => wp_let_shl_vi (wp_bvp_check_sdiv_branch hSdiv rfl
    rfl rfl rfl rfl hp h60 hm fun r6 hr6 ho6 => by
      dsimp only [Arg.val] at hk0
      have hkEq0 : wAndKind.toNat % 4 = 0 := by dsimp only [kind] at hkBv; rw [← hkBv, hk0]; rfl
      have ho1' := ho1 (hr1.resolve_left hr1Ne); have ho2' := ho2 (hr2.resolve_left hr2Ne)
      have ho3' := ho3 (hr3.resolve_left hr3Ne); have ho4' := ho4 (hr4.resolve_left hr4Ne)
      have ho5' := ho5 (hr5.resolve_left hr5Ne)
      simp only [wp]; refine hQ.val r6 hr6 fun h6 => ⟨hwPos, fun assign vx vy vz hvx hvy hvz => ?_⟩
      have ho6' := ho6 h6
      have hnxV := signed_div_neg_cast hwBv hvx (fun u hu => by
        have h := ho1'.2 assign u hu; dsimp only [Arg.val] at h; exact h)
      have hnyV := signed_div_neg_cast hwBv hvy (fun u hu => by
        have h := ho2'.2 assign u hu; dsimp only [Arg.val] at h; exact h)
      have hcast0 : ∀ {brN aN bN : Nat} {va vb : BitVec w} {wn : Nat}, wn = 2 * w →
          (∀ va' vb' vz' : BitVec (wn / 2), BvpEvalBv nodes assign aN (wn / 2) va' →
            BvpEvalBv nodes assign bN (wn / 2) vb' → BvpEvalBv nodes assign z.toNat (wn / 2) vz' →
            BvpEvalBool nodes assign brN (vz' = if wn % 2 = 1 then -(BitVec.smtUDiv va' vb')
              else BitVec.smtUDiv va' vb')) →
          BvpEvalBv nodes assign aN w va → BvpEvalBv nodes assign bN w vb →
          BvpEvalBool nodes assign brN (vz = BitVec.smtUDiv va vb) := by
        rintro brN aN bN va vb wn rfl hf ha hb
        have hd : 2 * w / 2 = w := by omega
        have hm' : 2 * w % 2 = 0 := by omega
        generalize 2 * w / 2 = ww at hd hf ⊢; subst hd
        simpa [hm'] using hf va vb vz ha hb hvz
      have hcast1 : ∀ {brN aN bN : Nat} {va vb : BitVec w} {wn : Nat}, wn = 2 * w + 1 →
          (∀ va' vb' vz' : BitVec (wn / 2), BvpEvalBv nodes assign aN (wn / 2) va' →
            BvpEvalBv nodes assign bN (wn / 2) vb' → BvpEvalBv nodes assign z.toNat (wn / 2) vz' →
            BvpEvalBool nodes assign brN (vz' = if wn % 2 = 1 then -(BitVec.smtUDiv va' vb')
              else BitVec.smtUDiv va' vb')) →
          BvpEvalBv nodes assign aN w va → BvpEvalBv nodes assign bN w vb →
          BvpEvalBool nodes assign brN (vz = -(BitVec.smtUDiv va vb)) := by
        rintro brN aN bN va vb wn rfl hf ha hb
        have hd : (2 * w + 1) / 2 = w := by omega
        have hm' : (2 * w + 1) % 2 = 1 := by omega
        generalize (2 * w + 1) / 2 = ww at hd hf ⊢; subst hd
        simpa [hm'] using hf va vb vz ha hb hvz
      have hff := hcast0 hsh0 (by dsimp only [Arg.val] at ho3'; exact ho3' assign) hvx hvy
      have hft := hcast1 hsh1 (by dsimp only [Arg.val] at ho4'; exact ho4' assign) hvx hnyV
      have htf := hcast1 hsh1 (by dsimp only [Arg.val] at ho5'; exact ho5' assign) hnxV hvy
      have htt := hcast0 hsh0 (by dsimp only [Arg.val] at ho6'; exact ho6' assign) hnxV hnyV
      refine bvpEvalBool_iff_congr (h4way assign vx vy hvx hvy htt htf hft hff) ?_
      simp only [hkEq0, ↓reduceIte, Core.smtIte]; rw [bv_smtSDiv_eq_4way]
      cases vx.msb <;> cases vy.msb <;> simp))))))))))))
    (fun hkNe0 => ?_)
  -- `kind == 1` (`srem`) or `kind == 2` (`smod`)
  have hkindNe0 : kind ≠ 0 := fun h0 => hkNe0 (BitVec.eq_of_toNat_eq (by rw [hkBv, h0]; rfl))
  refine wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hm fun nutt hnutt =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun a_utt _ =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun utt _ =>
    wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm fun nx hnx =>
    wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hm fun ny hny =>
    wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun r1 hr1 ho1 => wp_let_cmp_eq_imm_ret0 hret0
    fun hr1Ne => wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm fun r2 hr2 ho2 =>
    wp_let_cmp_eq_imm_ret0 hret0 fun hr2Ne => wp_bvp_check_neg hNeg rfl rfl rfl hp h60 hm
    fun r3 hr3 ho3 => wp_let_cmp_eq_imm_ret0 hret0 fun hr3Ne => wp_let_zext32_imm
    (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid h60 hm fun uff huff => wp_let_zext32_imm
    (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm fun r4 hr4 ho4 =>
    wp_let_cmp_eq_imm_ret0 hret0 fun hr4Ne => ?_)))))))
  have ho1' := ho1 (hr1.resolve_left hr1Ne); have ho2' := ho2 (hr2.resolve_left hr2Ne)
  have ho3' := ho3 (hr3.resolve_left hr3Ne); have ho4' := ho4 (hr4.resolve_left hr4Ne)
  have hCommon : ∀ (assign : BVExpr.Assignment) (vx vy vz : BitVec w),
      BvpEvalBv nodes assign x.toNat w vx → BvpEvalBv nodes assign y.toNat w vy →
      BvpEvalBv nodes assign z.toNat w vz →
      BvpEvalBv nodes assign nx.toNat w (-vx) ∧ BvpEvalBv nodes assign ny.toNat w (-vy) ∧
      BvpEvalBool nodes assign btt.toNat (vz = -((-vx) % (-vy))) ∧
      BvpEvalBool nodes assign bff.toNat (vz = vx % vy) := by
    intro assign vx vy vz hvx hvy hvz
    obtain ⟨hFFL, hFFO, hFFW, hFFA, hFFB⟩ := ho4'
    rcases hnutt with rfl | ⟨hTTL, hTTO, hTTW, hTTA, hTTB⟩
    · exact absurd ho3'.1 bvp_none_lt_absurd
    rcases huff with rfl | ⟨hBFL, hBFO, hBFW, hBFA, hBFB⟩
    · exact absurd hFFL bvp_none_lt_absurd
    rcases hnx with rfl | ⟨hUL, hUO, hUW, hUA⟩
    · exact absurd ho1'.1 bvp_none_lt_absurd
    rcases hny with ⟨_, hNot⟩ | ⟨_, _, _, hUB⟩
    · exact absurd ⟨hUL, hUO, hUW⟩ hNot
    dsimp only [Arg.val] at hFFL hFFO hFFW hFFA hFFB hTTL hTTO hTTW hTTA hTTB
    dsimp only [Arg.val] at hBFL hBFO hBFW hBFA hBFB hUL hUO hUW hUA hUB
    rw [hwBv] at hFFW hUW
    have hnxV := signed_div_neg_cast hwBv hvx (fun u hu => by
      have h := ho1'.2 assign u hu; dsimp only [Arg.val] at h; exact h)
    have hnyV := signed_div_neg_cast hwBv hvy (fun u hu => by
      have h := ho2'.2 assign u hu; dsimp only [Arg.val] at h; exact h)
    have huttV := (bvpEvalBv_bin hp hUL hUO hUW hUA.symm hUB.symm hnxV hnyV).2.2.2.2.2.2.1 rfl
    have hnuttV := signed_div_neg_cast hwBv huttV (fun u hu => by
      have h := ho3'.2 assign u hu; dsimp only [Arg.val] at h; exact h)
    have huffV := (bvpEvalBv_bin hp hFFL hFFO hFFW hFFA hFFB hvx hvy).2.2.2.2.2.2.1 rfl
    exact ⟨hnxV, hnyV,
      (bvpEvalBool_pred hp hTTL hTTO hTTW hTTA hTTB.symm hvz hnuttV).1 rfl,
      (bvpEvalBool_pred hp hBFL hBFO hBFW hBFA hBFB.symm hvz huffV).1 rfl⟩
  refine wp_let_cmp_eq_imm_split (fun hk1 => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl
    hp.valid h60 hm fun uft huft => wp_let_zext32_imm (wp_bvp_match_l hML rfl rfl rfl rfl hp.valid
    h60 hm fun nutf hnutf => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm
    fun a_utf _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm
    fun utf _ => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
    fun r5 hr5 ho5 => wp_let_cmp_eq_imm_ret0 hret0 fun hr5Ne => wp_bvp_check_neg hNeg rfl rfl rfl
    hp h60 hm fun r6 hr6 ho6 => wp_let_cmp_eq_imm_ret0 hret0 fun hr6Ne => wp_let_zext32_imm
    (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm fun r7 hr7 ho7 => by
      dsimp only [Arg.val] at hk1
      have hkEq1 : wAndKind.toNat % 4 = 1 := by dsimp only [kind] at hkBv; rw [← hkBv, hk1]; rfl
      have ho5' := ho5 (hr5.resolve_left hr5Ne); have ho6' := ho6 (hr6.resolve_left hr6Ne)
      simp only [wp]; refine hQ.val r7 hr7 fun h7 => ⟨hwPos, fun assign vx vy vz hvx hvy hvz => ?_⟩
      obtain ⟨hnxV, hnyV, htt, hff⟩ := hCommon assign vx vy vz hvx hvy hvz
      obtain ⟨hFTL, hFTO, hFTW, hFTA, hFTB⟩ := ho5'
      obtain ⟨hTFL, hTFO, hTFW, hTFA, hTFB⟩ := ho7 h7
      rcases huft with rfl | ⟨hB1L, hB1O, hB1W, hB1A, hB1B⟩
      · exact absurd hFTL bvp_none_lt_absurd
      rcases hnutf with rfl | ⟨hB2L, hB2O, hB2W, hB2A, hB2B⟩
      · exact absurd ho6'.1 bvp_none_lt_absurd
      dsimp only [Arg.val] at hFTL hFTO hFTW hFTA hFTB hTFL hTFO hTFW hTFA hTFB
      dsimp only [Arg.val] at hB1L hB1O hB1W hB1A hB1B hB2L hB2O hB2W hB2A hB2B
      rw [hwBv] at hFTW hTFW
      have huftV := (bvpEvalBv_bin hp hFTL hFTO hFTW hFTA hFTB hvx hnyV).2.2.2.2.2.2.1 rfl
      have hutfV := (bvpEvalBv_bin hp hTFL hTFO hTFW hTFA hTFB hnxV hvy).2.2.2.2.2.2.1 rfl
      have hnutfV := signed_div_neg_cast hwBv hutfV (fun u hu => by
        have h := ho6'.2 assign u hu; dsimp only [Arg.val] at h; exact h)
      have hft := (bvpEvalBool_pred hp hB1L hB1O hB1W hB1A hB1B.symm hvz huftV).1 rfl
      have htf := (bvpEvalBool_pred hp hB2L hB2O hB2W hB2A hB2B.symm hvz hnutfV).1 rfl
      refine bvpEvalBool_iff_congr (h4way assign vx vy hvx hvy htt htf hft hff) ?_
      simp only [hkEq1, show (1 = 0) = False by decide, ↓reduceIte, Core.smtIte]
      rw [bv_srem_eq_4way]; cases vx.msb <;> cases vy.msb <;> simp)))))))
    (fun hkNe1 => wp_let_cmp_eq_imm_split (fun hk2 => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl
      rfl rfl hp.valid h60 hm fun cft _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
      hp.valid h60 hm fun uft _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60
      hm fun ctf _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hm
      fun utf _ => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm
      fun r5 hr5 ho5 => wp_let_cmp_eq_imm_ret0 hret0 fun hr5Ne => wp_let_zext32_imm
      (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hm fun r6 hr6 ho6 =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hr6Ne => wp_let_shl_vi (wp_bvp_check_smod_branch hSmod rfl
      rfl rfl rfl rfl hp h60 hm fun r7 hr7 ho7 => wp_let_cmp_eq_imm_ret0 hret0 fun hr7Ne =>
      wp_let_shl_vi (wp_let_or_vi (wp_bvp_check_smod_branch hSmod rfl rfl rfl rfl rfl hp h60 hm
        fun r8 hr8 ho8 => by
        dsimp only [Arg.val] at hk2
        have hkEq2 : wAndKind.toNat % 4 = 2 := by dsimp only [kind] at hkBv; rw [← hkBv, hk2]; rfl
        have ho5' := ho5 (hr5.resolve_left hr5Ne); have ho6' := ho6 (hr6.resolve_left hr6Ne)
        have ho7' := ho7 (hr7.resolve_left hr7Ne)
        simp only [wp]
        refine hQ.val r8 hr8 fun h8 => ⟨hwPos, fun assign vx vy vz hvx hvy hvz => ?_⟩
        have ho8' := ho8 h8
        obtain ⟨hnxV, hnyV, htt, hff⟩ := hCommon assign vx vy vz hvx hvy hvz
        obtain ⟨hFTL, hFTO, hFTW, hFTA, hFTB⟩ := ho5'
        obtain ⟨hTFL, hTFO, hTFW, hTFA, hTFB⟩ := ho6'
        dsimp only [Arg.val] at hFTL hFTO hFTW hFTA hFTB hTFL hTFO hTFW hTFA hTFB
        rw [hwBv] at hFTW hTFW
        have huftV := (bvpEvalBv_bin hp hFTL hFTO hFTW hFTA hFTB hvx hnyV).2.2.2.2.2.2.1 rfl
        have hutfV := (bvpEvalBv_bin hp hTFL hTFO hTFW hTFA hTFB hnxV hvy).2.2.2.2.2.2.1 rfl
        have hsm0 : ∀ {brN uN : Nat} {vu : BitVec w} {wn : Nat}, wn = 2 * w →
            (∀ vu' vy' vz' : BitVec (wn / 2), BvpEvalBv nodes assign uN (wn / 2) vu' →
              BvpEvalBv nodes assign y.toNat (wn / 2) vy' →
              BvpEvalBv nodes assign z.toNat (wn / 2) vz' →
              BvpEvalBool nodes assign brN (vz' = if vu' = 0#(wn / 2) then vu'
                else if wn % 2 = 1 then vy' - vu' else vu' + vy')) →
            BvpEvalBv nodes assign uN w vu →
            BvpEvalBool nodes assign brN (vz = if vu = 0#w then vu else vu + vy) := by
          rintro brN uN vu wn rfl hf hu
          have hd : 2 * w / 2 = w := by omega
          have hm' : 2 * w % 2 = 0 := by omega
          generalize 2 * w / 2 = ww at hd hf ⊢; subst hd
          simpa [hm'] using hf vu vy vz hu hvy hvz
        have hsm1 : ∀ {brN uN : Nat} {vu : BitVec w} {wn : Nat}, wn = 2 * w + 1 →
            (∀ vu' vy' vz' : BitVec (wn / 2), BvpEvalBv nodes assign uN (wn / 2) vu' →
              BvpEvalBv nodes assign y.toNat (wn / 2) vy' →
              BvpEvalBv nodes assign z.toNat (wn / 2) vz' →
              BvpEvalBool nodes assign brN (vz' = if vu' = 0#(wn / 2) then vu'
                else if wn % 2 = 1 then vy' - vu' else vu' + vy')) →
            BvpEvalBv nodes assign uN w vu →
            BvpEvalBool nodes assign brN (vz = if vu = 0#w then vu else vy - vu) := by
          rintro brN uN vu wn rfl hf hu
          have hd : (2 * w + 1) / 2 = w := by omega
          have hm' : (2 * w + 1) % 2 = 1 := by omega
          generalize (2 * w + 1) / 2 = ww at hd hf ⊢; subst hd
          simpa [hm'] using hf vu vy vz hu hvy hvz
        have hft := hsm0 hsh0 (by dsimp only [Arg.val] at ho7'; exact ho7' assign) huftV
        have htf := hsm1 hsh1 (by dsimp only [Arg.val] at ho8'; exact ho8' assign) hutfV
        refine bvpEvalBool_iff_congr (h4way assign vx vy hvx hvy htt htf hft hff) ?_
        simp only [hkEq2, show (2 = 0) = False by decide, show (2 = 1) = False by decide,
          ↓reduceIte, Core.smtIte]
        rw [bv_smod_eq_4way]
        cases vx.msb <;> cases vy.msb <;> simp <;> split <;> rfl))))))))))
      (fun _ => by simp only [wp]; exact hret0))

/-! ## 5. `sc_bvp_extract_def_z_wp` (`23`) -/

theorem sc_bvp_extract_def_z_wp (Γ : Env)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hMR : Γ.Has "sc_bvp_match_r" scBvpMatchRSpec) :
    ∀ xs m Q X, scBvpExtractDefZSpec xs m Q X → Func.wp Γ sc_bvp_extract_def_z_body xs m Q X := by
  rintro ⟨progPtr, cj, ⟨⟩⟩ mem Q X ⟨progBytes, R, hv, h60, hm, hQ_raw⟩
  have hQ := HideQ2a.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_extract_def_z_body
  refine wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun gl _ =>
    wp_let_cmp_ne_imm_split (fun _ => wp_let_zext32_imm (wp_bvp_match_r hMR rfl rfl rfl rfl hv h60
      hm fun r _ => by simp only [wp]; exact hQ.val r))
      (fun _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun bt _ =>
      wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun bf _ =>
      wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun z1 _ =>
      wp_let_cmp_ne_imm_split (fun _ => by simp only [wp]; exact hQ.val z1)
        (fun _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun ff _ =>
        wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun z2 _ =>
        wp_let_cmp_ne_imm_split (fun _ => by simp only [wp]; exact hQ.val z2)
          (fun _ => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun fbt _ =>
          wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hv h60 hm fun z3 _ => by
            simp only [wp]; exact hQ.val z3)))))))))))

/-! ## 6. `sc_bvp_check_def_conj_wp` (`24`) -/

private theorem def_conj_signed_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid nTmap cj bx byN z wn : Nat} {n : NodeRec} {sr : SortRec} {op : NodeOp}
    (hlt : tid < nTmap) (hntLe : nTmap ≤ prob.nodes.size)
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hk : sr.kind = .bv) (har : n.ar = .inline2) (hop : n.op = op.toUInt16)
    (hzE : z = (rd32Bs tmapBytes (4 * tid)).toNat)
    (hzNe : rd32Bs tmapBytes (4 * tid) ≠ 0xFFFFFFFF)
    (hbxE : bx = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hbyE : byN = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hbyNe : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hPair : (op = .bvsdiv ∧ wn = 4 * sr.a.toNat) ∨
      (op = .bvsrem ∧ wn = 4 * sr.a.toNat + 1) ∨
      (op = .bvsmod ∧ wn = 4 * sr.a.toNat + 2))
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes nTmap)
    (hok : ∀ vx vy vz : BitVec (wn / 4),
      BvpEvalBv nodes assign bx (wn / 4) vx → BvpEvalBv nodes assign byN (wn / 4) vy →
      BvpEvalBv nodes assign z (wn / 4) vz →
      BvpEvalBool nodes assign cj
        (vz = if wn % 4 = 0 then BitVec.smtSDiv vx vy
              else if wn % 4 = 1 then BitVec.srem vx vy else BitVec.smod vx vy)) :
    BvpEvalBool nodes assign cj True := by
  have htidSz : tid < prob.nodes.size := by omega
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid htidSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hm⟩ := hbody
  have hsame : c0.sortId = n.sortId ∧ c1.sortId = n.sortId ∧ isIndexedInline2Op op = false := by
    rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      · rw [hop, NodeOp.ofUInt16?_toUInt16] at hm
        exact ⟨hm.2.2, hm.2.1.symm.trans hm.2.2, rfl⟩
  obtain ⟨h0Lt, h1Lt, hev⟩ := evalBvNode_bin_same hwf htyp M ρ htidSz hn hsr hk har hop hsame.2.2
    ⟨c0, c1, hc0, hc1, hsame.1, hsame.2.1⟩
  have hvx := artTmapValid_bv ht (by omega) hbxNe hc0 (by rw [hsame.1]; exact hsr) hk
  have hvy := artTmapValid_bv ht (by omega) hbyNe hc1 (by rw [hsame.2.1]; exact hsr) hk
  have hvz := artTmapValid_bv ht hlt hzNe hn hsr hk
  rw [← hbxE] at hvx; rw [← hbyE] at hvy; rw [← hzE] at hvz
  have hwd : wn / 4 = sr.a.toNat := by rcases hPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  generalize wn / 4 = ww at hwd hok ⊢; subst hwd
  have hcj := hok _ _ _ hvx hvy hvz
  refine bvpEvalBool_iff_congr hcj ?_
  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        BitVec.smtSDiv (evalBvNode prob M ρ sr.a.toNat n.a0.toNat)
          (evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    have hm0 : (4 * sr.a.toNat) % 4 = 0 := by omega
    simp [hm0, h1]
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        BitVec.srem (evalBvNode prob M ρ sr.a.toNat n.a0.toNat)
          (evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    have hm1 : (4 * sr.a.toNat + 1) % 4 = 1 := by omega
    simp [hm1, h1]
  · have h1 : evalBvNode prob M ρ sr.a.toNat tid =
        BitVec.smod (evalBvNode prob M ρ sr.a.toNat n.a0.toNat)
          (evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
      conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
      rfl
    have hm2 : (4 * sr.a.toNat + 2) % 4 = 2 := by omega
    simp [hm2, h1]

private theorem def_conj_udiv_finish {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {tmapBytes : List UInt8} {nodes : BinTree ProgNode}
    {tid nTmap cj bx byN z wn : Nat} {n : NodeRec} {sr : SortRec}
    (hlt : tid < nTmap) (hntLe : nTmap ≤ prob.nodes.size)
    (hn : prob.nodes[tid]? = some n) (hsr : prob.sorts[n.sortId.toNat]? = some sr)
    (hk : sr.kind = .bv) (har : n.ar = .inline2) (hop : n.op = NodeOp.bvudiv.toUInt16)
    (hzE : z = (rd32Bs tmapBytes (4 * tid)).toNat)
    (hzNe : rd32Bs tmapBytes (4 * tid) ≠ 0xFFFFFFFF)
    (hbxE : bx = (rd32Bs tmapBytes (4 * n.a0.toNat)).toNat)
    (hbyE : byN = (rd32Bs tmapBytes (4 * n.a1.toNat)).toNat)
    (hbxNe : rd32Bs tmapBytes (4 * n.a0.toNat) ≠ 0xFFFFFFFF)
    (hbyNe : rd32Bs tmapBytes (4 * n.a1.toNat) ≠ 0xFFFFFFFF)
    (hwn : wn = 2 * sr.a.toNat)
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (ht : ArtTmapValid prob M ρ assign nodes tmapBytes nTmap)
    (hok : ∀ va vb vz : BitVec (wn / 2),
      BvpEvalBv nodes assign bx (wn / 2) va → BvpEvalBv nodes assign byN (wn / 2) vb →
      BvpEvalBv nodes assign z (wn / 2) vz →
      BvpEvalBool nodes assign cj
        (vz = if wn % 2 = 1 then -(BitVec.smtUDiv va vb) else BitVec.smtUDiv va vb)) :
    BvpEvalBool nodes assign cj True := by
  have htidSz : tid < prob.nodes.size := by omega
  obtain ⟨_, hn', _, hsr', hbody⟩ := htyp.2 tid htidSz
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'; rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hm⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hm
  obtain ⟨h0Lt, h1Lt, hev⟩ := evalBvNode_bin_same hwf htyp M ρ htidSz hn hsr hk har hop rfl
    ⟨c0, c1, hc0, hc1, hm.2.2, hm.2.1.symm.trans hm.2.2⟩
  have hvx := artTmapValid_bv ht (by omega) hbxNe hc0 (by rw [hm.2.2]; exact hsr) hk
  have hvy := artTmapValid_bv ht (by omega) hbyNe hc1
    (by rw [← hm.2.1, hm.2.2]; exact hsr) hk
  have hvz := artTmapValid_bv ht hlt hzNe hn hsr hk
  rw [← hbxE] at hvx; rw [← hbyE] at hvy; rw [← hzE] at hvz
  subst hwn
  have hwd : 2 * sr.a.toNat / 2 = sr.a.toNat := by omega
  have hm0 : 2 * sr.a.toNat % 2 = 0 := by omega
  generalize 2 * sr.a.toNat / 2 = ww at hwd hok ⊢; subst hwd
  have hcj := hok _ _ _ hvx hvy hvz
  refine bvpEvalBool_iff_congr hcj ?_
  have h1 : evalBvNode prob M ρ sr.a.toNat tid =
      BitVec.smtUDiv (evalBvNode prob M ρ sr.a.toNat n.a0.toNat)
        (evalBvNode prob M ρ sr.a.toNat n.a1.toNat) := by
    conv => lhs; unfold evalBvNode; rw [hev]; dsimp only [evalBinaryOp]; simp only [↓reduceDIte]
    rfl
  simp [hm0, h1]

theorem sc_bvp_check_def_conj_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hNodeOff : Γ.Has "sc_bvp_node_off" scBvpNodeOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hUn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    (hBin : Γ.Has "sc_bvp_match_bin" scBvpMatchBinSpec)
    (hSdiv : Γ.Has "sc_bvp_check_sdiv_branch" scBvpCheckSdivBranchSpec)
    (hSgn : Γ.Has "sc_bvp_check_signed_div_conj" scBvpCheckSignedDivConjSpec)
    (hExtZ : Γ.Has "sc_bvp_extract_def_z" scBvpExtractDefZSpec) :
    ∀ xs m Q X, scBvpCheckDefConjSpec xs m Q X → Func.wp Γ sc_bvp_check_def_conj_body xs m Q X := by
  rintro ⟨probPtr, progPtr, tmapPtr, vmapPtr, cj, nTmap, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, progBytes, tmapBytes, vmapBytes, vars, cwords, nodes, prog, nVars, R,
     hprob, hwf, htyp, hp, h60, hv, hntLe, htmap, htmap60, hvmap60, hm, hQ_raw⟩
  have hQ := HideQ2a.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_check_def_conj_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have hmProb : (bytes probPtr probBytes ⋆ (bytes progPtr progBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (bytes probPtr probBytes ⋆
      bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmTmap : (bytes tmapPtr tmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ bytes vmapPtr vmapBytes ⋆ R)) mem := by framecalc using hm
  have hmVmap : (bytes vmapPtr vmapBytes ⋆ (bytes probPtr probBytes ⋆
      bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R)) mem := by framecalc using hm
  obtain ⟨h32, htot, _, _, _⟩ := bvp_valid_bounds hp.valid
  refine wp_bvp_extract_def_z hExtZ rfl hp.valid h60 hmProg fun z =>
    wp_rd32_var hRd32 rfl hmProg h60 (show (12 : BitVec 64).toNat = 12 from rfl) (by omega)
    fun nnBv hnnBv => wp_let_cmp_uge_ret0 hret0 fun hzLt => ?_
  have hnnEq : nnBv.toNat = u32At progBytes 3 := by rw [hnnBv, ← u32At_eq_rd32Bs progBytes 3]
  dsimp only [Arg.val] at hzLt; rw [hnnEq] at hzLt
  have hz0Bd := bvp_node_in_bounds hp.valid hzLt (f := 0) (by decide)
  have hz2Bd := bvp_node_in_bounds hp.valid hzLt (f := 2) (by decide)
  refine wp_bvp_node_off hNodeOff hp.valid h60 hzLt hmProg fun zo hzo =>
    wp_rd32_var hRd32 rfl hmProg h60 hzo (by omega) fun zop _ =>
    wp_let_zext32_imm (wp_let_cmp_ne_ret0 hret0 fun _ => wp_let_add_vi ?_)
  have hzo8 : (zo + (8 : BitVec 64)).toNat = bvpNodeByteOff progBytes z.toNat + 8 := by
    dsimp only at hz2Bd hzo
    rw [BitVec.toNat_add, hzo, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine wp_rd32_var hRd32 rfl hmProg h60 hzo8 (by omega)
    fun slot hslotEq => wp_rd32_var hRd32 rfl hmProg h60
    (show (8 : BitVec 64).toNat = 8 from rfl) (by omega) fun nvBv hnvBv =>
    wp_let_cmp_uge_ret0 hret0 fun hslotLt => ?_
  have hnvEq : nvBv.toNat = u32At progBytes 2 := by rw [hnvBv, ← u32At_eq_rd32Bs progBytes 2]
  dsimp only [Arg.val] at hslotLt; rw [hnvEq] at hslotLt
  have hslotN : slot.toNat < nVars := by rw [hv.1]; exact hslotLt
  have hslotOff4 : (slot * (4 : BitVec 64)).toNat = 4 * slot.toNat := by
    have hlen := hv.2.1; rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmVmap hvmap60 hslotOff4 (by have := hv.2.1; omega)
    fun tid htidEq => wp_let_cmp_uge_ret0 hret0 fun htidLt => ?_)
  dsimp only [Arg.val] at htidLt
  refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
    (bv64_tmap_off4 (len := tmapBytes.length) rfl htidLt htmap htmap60) (by dsimp only; omega)
    fun tval htvalEq => wp_let_cmp_ne_ret0 hret0 fun htvalZ => ?_)
  dsimp only [Arg.val] at htvalZ
  have hzE : z.toNat = (rd32Bs tmapBytes (4 * tid.toNat)).toNat := by rw [← htvalZ, htvalEq]
  have hzNe : rd32Bs tmapBytes (4 * tid.toNat) ≠ 0xFFFFFFFF := fun h =>
    bvp_none_lt_absurd (by
      rw [show (0xFFFFFFFF#64).toNat = (0xFFFFFFFF : UInt32).toNat from rfl, ← h, ← hzE]
      exact hzLt)
  have htidSz : tid.toNat < prob.nodes.size := by omega
  have htid32 : tid.toNat < 2 ^ 32 := Nat.lt_trans htidSz pv.nNodes_lt
  obtain ⟨n, hn, ha0E, ha1E, hopE, harE, hsidE⟩ := pv.node_get tid.toNat htidSz
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 _ htidSz n hn).2.1
  obtain ⟨sr, hsr, hkindE, hwE⟩ := pv.sort_get n.sortId.toNat hsidLt
  refine wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.sortOff) rfl
    (by have := pv.sort_bound; omega) fun sortOff hSortOff => wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.nodeOff) rfl (by have := pv.node_bound; omega) fun nodeOff hNodeOff =>
    wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.poolOff) rfl
    (by have := pv.pool_bound; omega) fun poolOff hPoolOff => ?_
  have hrec0 : (nodeOff + tid * (16 : BitVec 64)).toNat =
      prob.hdr.layout.nodeOff + 16 * tid.toNat :=
    bv64_add_mul_lt (by have := pv.len_lt; have := pv.node_bound; omega) htid32 (by omega)
      (by have := pv.node_bound; omega) pv.len_lt _ _ _ hNodeOff rfl rfl
  refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt hrec0
    (by have := pv.node_bound; omega) fun a0 ha0Eq => wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
    pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 4) pv hNodeOff rfl rfl htidSz
      (by decide)) (by have := pv.node_bound; omega) fun a1 ha1Eq => wp_let_add_vi
    (wp_rd32_var hRd32 rfl hmProb pv.len_lt (bv64_nodeField_off (id := tid.toNat) (off := 8) pv
      hNodeOff rfl rfl htidSz (by decide)) (by have := pv.node_bound; omega) fun w2 hw2Eq =>
    wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt (bv64_nodeField_off (id := tid.toNat)
      (off := 12) pv hNodeOff rfl rfl htidSz (by decide)) (by have := pv.node_bound; omega)
      fun sid hsidEq => wp_let_and_vi (wp_let_shr_vi (wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi
      (wp_rd32_var hRd32 rfl hmProb pv.len_lt (bv64_sortField_off (off := 4) pv hSortOff
        (by rw [← hsidE] at hsidEq; exact hsidEq) rfl hsidLt (by decide))
        (by have := pv.sort_bound; omega) fun rkind hrkEq => wp_let_cmp_ne_imm_ret0 hret0
        fun hrkBv => wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb
        pv.len_lt (bv64_sortField_off (off := 8) pv hSortOff
          (by rw [← hsidE] at hsidEq; exact hsidEq) rfl hsidLt (by decide))
        (by have := pv.sort_bound; omega) fun w hwEq => ?_)))))))))))))
  rw [← ha0E] at ha0Eq; rw [← ha1E] at ha1Eq; rw [← hkindE] at hrkEq; rw [← hwE] at hwEq
  have hkind : sr.kind = .bv := by
    have h1 : sr.kind.toUInt32.toNat = 3 := by
      have := congrArg BitVec.toNat hrkBv; rw [hrkEq] at this; exact this
    cases hk : sr.kind <;> simp [hk, SortKind.toUInt32] at h1 ⊢
  have hopEq := bvp_w2_op_eq hw2Eq hopE; have harEq := bvp_w2_ar_eq hw2Eq harE
  have hArPool := bvp_ar_eq (want := .pooled) harEq
  have hArIn2 := bvp_ar_eq (want := .inline2) harEq
  -- Group 1: after `ITE`
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterIte hJafterIte => ?_)
  · refine wp_let_cmp_ne_imm_ret0 hret0 fun har2C => ?_
    have har2 := hArIn2 har2C
    obtain ⟨h0Lt, h1Lt⟩ := prob_child_lt_inline2 hwf htidSz hn har2
    refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
      (bv64_tmap_off4 ha0Eq (by omega) htmap htmap60) (by omega) fun bx hbxEq => wp_let_mul_vi
      (wp_rd32_var hRd32 rfl hmTmap htmap60 (bv64_tmap_off4 ha1Eq (by omega) htmap htmap60)
      (by omega) fun byN hbyEq => wp_let_cmp_eq_imm_ret0 hret0 fun hbxNeBv =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hbyNeBv => ?_))
    have hbxNe := bvp_tmap_ne_none hbxEq hbxNeBv; have hbyNe := bvp_tmap_ne_none hbyEq hbyNeBv
    -- `BV_UDIV`
    refine wp_let_cmp_eq_imm_split (fun hU => wp_let_shl_vi (wp_bvp_check_sdiv_branch hSdiv rfl rfl
      rfl rfl rfl hp h60 hmProg fun rc hrc hok => by
        have hwSh : (w <<< ((1 : BitVec 64).toNat % 64)).toNat = 2 * sr.a.toNat := by
          rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl, hwEq,
            Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := UInt32.toNat_lt sr.a; omega)]; omega
        simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht =>
          def_conj_udiv_finish hwf htyp htidLt hntLe hn hsr hkind har2
            (int_proj_u16_eq hopEq hU) hzE hzNe hbxEq hbyEq hbxNe hbyNe hwSh ht
            (by dsimp only [Arg.val] at hok; exact hok h1 _))) (fun _ => ?_)
    -- `BV_COMP && w == 1`
    refine wp_join_grp_mem (ts := []) (fun () => True)
      (fun ⟨⟩ _ => ?_) (fun JafterComp hJafterComp => wp_let_cmp_eq_imm_split (fun hC =>
        wp_let_cmp_eq_imm_split (fun hw1 => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
          hp.valid h60 hmProg fun gl hgl => wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl
          hp.valid h60 hmProg fun eqN heqN => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl
          rfl rfl hp.valid h60 hmProg fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0
          fun hrc1Ne => wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60
          hmProg fun rc2 hrc2 hok2 => by
            have hrc1_1 := hrc1.resolve_left hrc1Ne
            simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ ht => ?_
            obtain ⟨hGL, hGO, hGW, hGA, hGB⟩ := hok1 hrc1_1
            obtain ⟨hEL, hEO, hEW, hEA, hEB⟩ := hok2 h2
            rcases hgl with rfl | ⟨hBL, hBO, hBW, hBA⟩; · exact absurd hGL bvp_none_lt_absurd
            rcases heqN with rfl | ⟨_, _, _, hBB⟩; · exact absurd hEL bvp_none_lt_absurd
            dsimp only [Arg.val] at hGL hGO hGW hGA hGB hEL hEO hEW hEA hEB hBL hBO hBW hBA hBB
            obtain ⟨_, _, hw1', c0, c1, hc0, hc1, sk0, hsk0, hk0, hcs, hev⟩ :=
              evalBvNode_bvcomp hwf htyp M ρ htidSz hn hsr hkind har2 (int_proj_u16_eq hopEq hC)
            have hbv0 := artTmapValid_bv ht (by omega) hbxNe hc0 hsk0 hk0
            have hbv1 := artTmapValid_bv ht (by omega) hbyNe hc1 (by rw [← hcs]; exact hsk0) hk0
            have hvz := artTmapValid_bv ht htidLt hzNe hn hsr hkind
            rw [← hbxEq] at hbv0; rw [← hbyEq] at hbv1; rw [← hzE] at hvz
            have hvz1 : BvpEvalBv nodes (mkArtAssign prob M ρ vmapBytes nVars) z.toNat 1
                (BitVec.ofBool (evalBvNode prob M ρ sk0.a.toNat n.a0.toNat ==
                                evalBvNode prob M ρ sk0.a.toNat n.a1.toNat)) := by
              generalize sr.a.toNat = ww at hw1' hvz ⊢; subst hw1'; rw [← hev]; exact hvz
            have hgls := bvpEvalBool_getLsbD hp hGL hGO hGW hGA hGB hvz1
            have heq := (bvpEvalBool_pred hp hEL hEO hEW hEA hEB hbv0 hbv1).1 rfl
            have hbeq := (bvpEvalBool_gate hp hBL hBO hBW hBA.symm hBB.symm hgls heq).2.2.2 rfl
            refine bvpEvalBool_iff_congr hbeq ?_; simp)))))
          (fun _ => by simp only [wp]; exact hJafterComp () trivial))
          (fun _ => by simp only [wp]; exact hJafterComp () trivial))
    have hwSh2 : (w <<< ((2 : BitVec 64).toNat % 64)).toNat = 4 * sr.a.toNat := by
      rw [BitVec.toNat_shiftLeft, show (2 : BitVec 64).toNat % 64 = 2 from rfl, hwEq,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := UInt32.toNat_lt sr.a; omega)]; omega
    have hwSh2_or : ∀ (b : BitVec 64) (bn : Nat), b.toNat = bn → bn < 4 →
        ((w <<< ((2 : BitVec 64).toNat % 64)) ||| b).toNat = 4 * sr.a.toNat + bn := by
      intro b bn hb hbn
      have hand : (w <<< ((2 : BitVec 64).toNat % 64) &&& b) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
          show (2 : BitVec 64).toNat % 64 = 2 from rfl]
        by_cases hi2 : i < 2
        · simp [hi2]
        · have hb0 : b.getLsbD i = false := by
            rw [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega)
              (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i)))
          simp [hb0]
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hwSh2, hb,
        Nat.mod_eq_of_lt (by have := UInt32.toNat_lt sr.a; omega)]
    -- `BV_SDIV`, `BV_SREM`, `BV_SMOD`
    refine wp_let_cmp_eq_imm_split (fun hSd => wp_let_shl_vi (wp_bvp_check_signed_div_conj hSgn
      rfl rfl rfl rfl rfl hp h60 hmProg fun rc hrc hok => by
        simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht =>
          def_conj_signed_finish hwf htyp htidLt hntLe hn hsr hkind har2
            (int_proj_u16_eq (want := .bvsdiv) hopEq hSd) hzE hzNe hbxEq hbyEq hbxNe hbyNe
            (Or.inl ⟨rfl, hwSh2⟩) ht (by dsimp only [Arg.val] at hok; exact (hok h1).2 _)))
      (fun _ => wp_let_cmp_eq_imm_split (fun hSr => wp_let_shl_vi (wp_let_or_vi
        (wp_bvp_check_signed_div_conj hSgn rfl rfl rfl rfl rfl hp h60 hmProg fun rc hrc hok => by
          simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht =>
            def_conj_signed_finish hwf htyp htidLt hntLe hn hsr hkind har2
              (int_proj_u16_eq (want := .bvsrem) hopEq hSr) hzE hzNe hbxEq hbyEq hbxNe hbyNe
              (Or.inr (Or.inl ⟨rfl, hwSh2_or (1 : BitVec 64) 1 rfl (by decide)⟩)) ht
              (by dsimp only [Arg.val] at hok; exact (hok h1).2 _))))
        (fun _ => wp_let_cmp_eq_imm_split (fun hSm => wp_let_shl_vi (wp_let_or_vi
          (wp_bvp_check_signed_div_conj hSgn rfl rfl rfl rfl rfl hp h60 hmProg fun rc hrc hok => by
            simp only [wp]; refine hQ.val rc hrc fun h1 M ρ ht =>
              def_conj_signed_finish hwf htyp htidLt hntLe hn hsr hkind har2
                (int_proj_u16_eq (want := .bvsmod) hopEq hSm) hzE hzNe hbxEq hbyEq hbxNe hbyNe
                (Or.inr (Or.inr ⟨rfl, hwSh2_or (2 : BitVec 64) 2 rfl (by decide)⟩)) ht
                (by dsimp only [Arg.val] at hok; exact (hok h1).2 _))))
          (fun _ => by simp only [wp]; exact hret0)))
  · -- `if (ar == SC_AR_POOLED && op == SC_OP_ITE && a1 == 3)`
    refine wp_let_cmp_eq_imm_split (fun harPC => wp_let_cmp_eq_imm_split (fun hopIC =>
      wp_let_cmp_eq_imm_split (fun ha13C => ?_)
      (fun _ => by simp only [wp]; exact hJafterIte () trivial))
      (fun _ => by simp only [wp]; exact hJafterIte () trivial))
      (fun _ => by simp only [wp]; exact hJafterIte () trivial)
    have harP := hArPool harPC; have hopI := int_proj_u16_eq (want := .ite) hopEq hopIC
    have ha13N : n.a1.toNat = 3 := by
      have := congrArg BitVec.toNat ha13C; rw [ha1Eq] at this; exact this
    have hpoolLe : n.a0.toNat + 3 ≤ prob.pool.size := by
      obtain ⟨_, hn', _, _, hbody⟩ := htyp.2 tid.toNat htidSz
      rw [hn, Option.some.injEq] at hn'; subst hn'; rw [harP] at hbody; have := hbody.1; omega
    have hp0 := pv.pool_get n.a0.toNat (by omega)
    have hp1 := pv.pool_get (n.a0.toNat + 1) (by omega)
    have hp2 := pv.pool_get (n.a0.toNat + 2) (by omega)
    have hp0Lt := prob_child_lt_pooled (k := 0) hwf htidSz hn harP (by omega) (by omega)
      (by simpa using hp0)
    have hp1Lt := prob_child_lt_pooled (k := 1) hwf htidSz hn harP (by omega) (by omega) hp1
    have hp2Lt := prob_child_lt_pooled (k := 2) hwf htidSz hn harP (by omega) (by omega) hp2
    have ha01 : (a0 + (1 : BitVec 64)).toNat = n.a0.toNat + 1 := by
      rw [BitVec.toNat_add, ha0Eq, show (1 : BitVec 64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt n.a0; omega)
    have ha02 : (a0 + (2 : BitVec 64)).toNat = n.a0.toNat + 2 := by
      rw [BitVec.toNat_add, ha0Eq, show (2 : BitVec 64).toNat = 2 from rfl]
      exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt n.a0; omega)
    refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
      (bv64_pool_off pv hPoolOff ha0Eq (by omega)) (by have := pv.pool_bound; omega)
      fun p0Bv hp0Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
      (bv64_tmap_off4 hp0Eq (by omega) htmap htmap60) (by omega) fun bc hbcEq =>
      wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
      (bv64_pool_off pv hPoolOff ha01 (by omega)) (by have := pv.pool_bound; omega)
      fun p1Bv hp1Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
      (bv64_tmap_off4 hp1Eq (by omega) htmap htmap60) (by omega) fun bt hbtEq =>
      wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt
      (bv64_pool_off pv hPoolOff ha02 (by omega)) (by have := pv.pool_bound; omega)
      fun p2Bv hp2Eq => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap htmap60
      (bv64_tmap_off4 hp2Eq (by omega) htmap htmap60) (by omega) fun be hbeEq =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hbcNeBv => wp_let_cmp_eq_imm_ret0 hret0 fun hbtNeBv =>
      wp_let_cmp_eq_imm_ret0 hret0 fun hbeNeBv => wp_let_zext32_imm (wp_bvp_match_un hUn rfl rfl
      rfl rfl hp.valid h60 hmProg fun rc0 hrc0 hok0 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc0Ne =>
      wp_let_zext32_imm (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hmProg fun b1 hb1 =>
      wp_let_zext32_imm (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
      fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_ret0 hret0 fun hrc1Ne => wp_let_zext32_imm
      (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hmProg fun b2 hb2 => wp_let_zext32_imm
      (wp_bvp_match_bin hBin rfl rfl rfl rfl rfl hp.valid h60 hmProg
        fun rc2 hrc2 hok2 => ?_))))))))))))))))
    have hbcNe := bvp_tmap_ne_none hbcEq hbcNeBv; have hbtNe := bvp_tmap_ne_none hbtEq hbtNeBv
    have hbeNe := bvp_tmap_ne_none hbeEq hbeNeBv
    have hrc0_1 := hrc0.resolve_left hrc0Ne; have hrc1_1 := hrc1.resolve_left hrc1Ne
    simp only [wp]; refine hQ.val rc2 hrc2 fun h2 M ρ ht => ?_
    obtain ⟨hIL, hIO, hIW, hIA⟩ := hok0 hrc0_1
    obtain ⟨h1L, h1O, h1W, h1A, h1B⟩ := hok1 hrc1_1
    obtain ⟨h2L, h2O, h2W, h2A, h2B⟩ := hok2 h2
    rcases hb1 with ⟨_, hNot⟩ | ⟨_, _, _, hIB⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    rcases hb2 with ⟨_, hNot⟩ | ⟨_, _, _, hIC⟩; · exact absurd ⟨hIL, hIO, hIW⟩ hNot
    dsimp only [Arg.val] at hIL hIO hIW hIA hIB hIC h1L h1O h1W h1A h1B h2L h2O h2W h2A h2B
    obtain ⟨_, _, p0', p1', p2', hp0', hp1', hp2', _, _, _, c0, c1, c2, hc0, hc1, hc2,
      sk0, hsk0, hk0, hs1, hs2, hev⟩ := evalBvNode_ite hwf htyp M ρ htidSz hn hsr hkind harP hopI
    rw [hp0, Option.some.injEq] at hp0'; subst hp0'
    rw [hp1, Option.some.injEq] at hp1'; subst hp1'
    rw [hp2, Option.some.injEq] at hp2'; subst hp2'
    have hvc := artTmapValid_bool ht (by omega) hbcNe hc0 hsk0 hk0
    have hvt := artTmapValid_bv ht (by omega) hbtNe hc1 (by rw [hs1]; exact hsr) hkind
    have hve := artTmapValid_bv ht (by omega) hbeNe hc2 (by rw [hs2]; exact hsr) hkind
    have hvz := artTmapValid_bv ht htidLt hzNe hn hsr hkind
    rw [← hbcEq, UInt32.ofNat_toNat] at hvc; rw [← hbtEq] at hvt; rw [← hbeEq] at hve
    rw [← hzE] at hvz
    have htE := (bvpEvalBool_pred hp h1L h1O h1W h1A h1B hvz hvt).1 rfl
    have hfE := (bvpEvalBool_pred hp h2L h2O h2W h2A h2B hvz hve).1 rfl
    have hite := bvpEvalBool_ite hp hIL hIO hIW hIA hIB.symm hIC.symm hvc htE hfE
    refine bvpEvalBool_iff_congr hite ?_
    rw [hev]; unfold Core.smtIte; split <;> simp

/-! ## 7. `sc_bvp_justify_conj_wp` (`25`) -/

private theorem bvpNodeMatches_bool_of_evalBool {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {nodes : BinTree ProgNode} {tid bvpNid : Nat}
    {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hlt : tid < prob.nodes.size) (htid32 : tid < 2 ^ 32)
    (hm : BvpNodeMatches prob M ρ assign nodes tid bvpNid)
    (htrue : evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid)) :
    BvpEvalBool nodes assign bvpNid True := by
  obtain ⟨n, hn, sr, hsr, _⟩ := htyp.2 tid hlt
  have hu : (UInt32.ofNat tid).toNat = tid := UInt32.toNat_ofNat_of_lt htid32
  have hkind : sr.kind = .bool := by
    obtain ⟨n', σ, _, hn', hσ, hev⟩ := evalDagNode_of_probTyped hwf htyp M ρ tid hlt
    rw [hn, Option.some.injEq] at hn'; subst hn'
    unfold evalBoolNode at htrue; rw [hu, hev] at htrue
    cases σ with
    | bool =>
      unfold resolveSort at hσ; rw [hsr] at hσ; dsimp only at hσ
      cases hk : sr.kind with
      | bool => rfl
      | int | real | usort | char | reglan | dt => rw [hk] at hσ; cases hσ
      | bv => rw [hk] at hσ; dsimp only at hσ; split at hσ <;> cases hσ
      | array =>
        rw [hk] at hσ; dsimp only at hσ
        split at hσ
        · split at hσ
          · simp only [Bind.bind, Option.bind_eq_some_iff] at hσ
            rcases hσ with ⟨_, _, _, _, h⟩; cases h
          · cases hσ
        · cases hσ
      | seq =>
        rw [hk] at hσ; dsimp only at hσ
        split at hσ
        · simp only [Option.map_eq_some_iff] at hσ; rcases hσ with ⟨_, _, h⟩; cases h
        · cases hσ
    | _ => exact htrue.elim
  obtain ⟨n', hn', sr', hsr', hbody⟩ := hm
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [hsr, Option.some.injEq] at hsr'; subst hsr'
  rcases hbody with ⟨hkb, _⟩ | ⟨_, hbb⟩
  · rw [hkind] at hkb; cases hkb
  · exact bvpEvalBool_iff_congr hbb ⟨fun _ => trivial, fun _ => htrue⟩

private theorem bvpNodeMatches_bnot_true {prob : SundanceProb}
    {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {tid bc cj : Nat} {M : Model (probToSig prob)} {ρ : VarEnv M} {assign : BVExpr.Assignment}
    (hm : BvpNodeMatches prob M ρ assign nodes tid bc)
    (hL : cj < u32At progBytes 3) (hO : bvpNodeField progBytes cj 0 = opBNot)
    (hW : bvpNodeField progBytes cj 1 = 1) (hA : bvpNodeField progBytes cj 2 = bc)
    (hfalse : ¬ evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid)) :
    BvpEvalBool nodes assign cj True := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step cj hL
  change decodeNode vars cwords nodes (bvpNodeField progBytes cj 0) (bvpNodeField progBytes cj 1)
    (bvpNodeField progBytes cj 2) (bvpNodeField progBytes cj 3) (bvpNodeField progBytes cj 4) =
    some nd at hdec
  rw [hO, hW, hA] at hdec; unfold decodeNode at hdec
  simp only [opBNot, Nat.blt, Nat.beq] at hdec
  cases hg : nodes.get? bc with
  | none => simp [hg] at hdec
  | some pnd =>
    cases pnd with
    | bv _ _ => simp [hg] at hdec
    | bool e =>
      obtain ⟨_, _, _, _, hbody⟩ := hm
      rcases hbody with ⟨_, ⟨_, hgetBv, _⟩⟩ | ⟨_, hbb⟩
      · rw [hg] at hgetBv; cases hgetBv
      · have hnb := bvpEvalBool_bnot hp hL hO hW hA hbb
        exact bvpEvalBool_iff_congr hnb ⟨fun _ => trivial, fun _ => hfalse⟩

theorem sc_bvp_justify_conj_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUn : Γ.Has "sc_bvp_match_un" scBvpMatchUnSpec)
    (hDef : Γ.Has "sc_bvp_check_def_conj" scBvpCheckDefConjSpec) :
    ∀ xs m Q X, scBvpJustifyConjSpec xs m Q X → Func.wp Γ sc_bvp_justify_conj_body xs m Q X := by
  rintro ⟨statePtr, soff, progPtr, tailPtr, cj, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, progBytes, tailBytes, factTerms, stepIdx, step,
     vars, cwords, nodes, prog, nVars, nTmap, R,
     hst, hprob, hcert, hwf, htyp, hcertWf, hstepLt, hstep, hsoff, hftLen, hp, h60,
     htailLen, htail60, hnv, hnt, hv, hntLe, hm, hQ_raw⟩
  subst hst
  have hQ := HideQ2a.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bvp_justify_conj_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  have cv := CertWireView.of_decode hcert
  let certPref := certBytes.take cert.hdr.layout.auxOff
  have hcpLen : certPref.length = cert.hdr.layout.auxOff :=
    List.length_take_of_le (by have := cv.aux_bound; omega)
  have hcp60 : certPref.length < 2 ^ 60 := by have := cv.len_lt; have := cv.aux_bound; omega
  have hrdPref : ∀ off, off + 4 ≤ cert.hdr.layout.auxOff →
      rd32Bs certPref off = rd32Bs certBytes off := by
    intro off hoff
    unfold rd32Bs certPref
    have h1 : ∀ r < 4, (certBytes.take cert.hdr.layout.auxOff).getD (off + r) 0 =
        certBytes.getD (off + r) 0 := by
      intro r hr
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : off + r < cert.hdr.layout.auxOff)]
    have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
    rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
  have hmSt : (SundanceStateAt st.workPtr st ⋆ (bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmProb : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmCert : (bytes st.certPtr certPref ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmTail : (bytes tailPtr tailBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ R)) mem := by framecalc using hm
  have hmFacts : (array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ bytes progPtr progBytes ⋆
      bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmSplit := tail_split_vmap_tmap htailLen htail60 hmTail
  let vmapBs := sliceBytes tailBytes 16 (4 * nVars)
  let tmapBs := sliceBytes tailBytes (16 + 4 * nVars) (4 * nTmap)
  have hvLen : vmapBs.length = 4 * nVars := by
    unfold vmapBs sliceBytes; simp [List.length_take, List.length_drop, htailLen]; omega
  have htLen : tmapBs.length = 4 * nTmap := by
    unfold tmapBs sliceBytes; simp [List.length_take, List.length_drop, htailLen]
  have hntLen : 4 * nTmap ≤ tmapBs.length := by rw [htLen]; exact Nat.le_refl _
  have ht60 : tmapBs.length < 2 ^ 60 := by rw [htLen]; omega
  have hstepWire := decodeCertBytes?_stepWordOff hcert hstepLt
  obtain ⟨st', hst', hswLe, _, _, hconclE, hnpE, _, _, _, hpremsE, _, _⟩ := hstepWire
  rw [hstep, Option.some.injEq] at hst'; subst hst'
  refine wp_state_load_field0 hmSt (wp_state_load_field (idx := 2) rfl (by decide) rfl hmSt
    (wp_let_cmp_eq_imm_ret0 hret0 fun hcjNe => wp_let_zext32_imm (wp_bvp_match_un hUn rfl rfl rfl
    rfl hp.valid h60 hmProg fun rc0 hrc0 hok0 => wp_let_cmp_eq_imm_split (fun hrc0_1 => by
      simp only [wp]; refine hQ.val 1#64 (Or.inr rfl) fun _ M _ _ _ _ => ?_
      obtain ⟨hL, hO, hW, hA⟩ := hok0 hrc0_1; dsimp only [Arg.val] at hL hO hW hA
      exact (bvpEvalBool_bconst hp hL hO hW hA _).1 rfl) (fun _ => ?_))))
  refine wp_rd32_var hRd32 rfl hmTail htail60 (show (0 : BitVec 64).toNat = 0 from rfl)
    (by omega) fun nvBv hnvBv => wp_rd32_var hRd32 rfl hmTail htail60
    (show (4 : BitVec 64).toNat = 4 from rfl) (by omega) fun ntBv hntBv =>
    wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv ?_))
  rw [hnv] at hnvBv; rw [hnt] at hntBv
  have hnvEqBv : nvBv = BitVec.ofNat 64 nVars :=
    BitVec.eq_of_toNat_eq (by rw [hnvBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hmTmap : (bytes (tailPtr + (16 : BitVec 64) + nvBv * (4 : BitVec 64)) tmapBs ⋆
      (bytes (tailPtr + (16 : BitVec 64)) vmapBs ⋆ bytes tailPtr (tailBytes.take 16) ⋆
      SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ R)) mem := by rw [hnvEqBv]; framecalc using hmSplit
  have hmDef : (bytes st.probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      bytes (tailPtr + (16 : BitVec 64) + nvBv * (4 : BitVec 64)) tmapBs ⋆
      bytes (tailPtr + (16 : BitVec 64)) vmapBs ⋆
      (bytes tailPtr (tailBytes.take 16) ⋆ SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R))
      mem := by rw [hnvEqBv]; framecalc using hmSplit
  have hsoff4 : (soff + (4 : BitVec 64)).toNat =
      cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 1) * 4 := by
    rw [BitVec.toNat_add, hsoff, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]; omega
  refine wp_let_add_vi (wp_rd32_var hRd32 rfl hmCert hcp60 hsoff4
    (by have := cv.step_le_aux; omega) fun concl hconclEq => ?_)
  rw [hrdPref _ (by have := cv.step_le_aux; omega), ← hconclE] at hconclEq
  -- Group 1: after `concl < n_tmap` check
  refine wp_join_grp_mem (ts := []) (fun () => True)
    (fun ⟨⟩ _ => ?_) (fun JafterConcl hJafterConcl => wp_let_cmp_ult_split (fun hclLt => by
      dsimp only [Arg.val] at hclLt; rw [hconclEq, hntBv] at hclLt
      refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap ht60
        (bv64_tmap_off4 (len := tmapBs.length) hconclEq hclLt hntLen ht60)
        (by omega) fun bc hbcEq =>
        wp_let_cmp_ne_imm_split (fun hbcNeBv => wp_let_zext32_imm (wp_bvp_match_un hUn rfl rfl rfl
        rfl hp.valid h60 hmProg fun rc1 hrc1 hok1 => wp_let_cmp_eq_imm_split (fun hrc1_1 => by
          simp only [wp]; refine hQ.val 1#64 (Or.inr rfl) fun _ M _ _ hnc ht => ?_
          obtain ⟨hL, hO, hW, hA⟩ := hok1 hrc1_1; dsimp only [Arg.val] at hL hO hW hA
          have hbcNe := bvp_tmap_ne_none hbcEq hbcNeBv
          have hm1 := ht.2.2 step.hdr.concl.toNat hclLt hbcNe
          rw [← hbcEq] at hm1
          exact bvpNodeMatches_bnot_true hp hm1 hL hO hW hA (by simpa using hnc))
        (fun _ => by simp only [wp]; exact hJafterConcl () trivial)))
        (fun _ => by simp only [wp]; exact hJafterConcl () trivial)))
      (fun _ => by simp only [wp]; exact hJafterConcl () trivial))
  -- Asserts loop
  refine wp_rd32_var hRd32 rfl hmProb pv.len_lt (show (28 : BitVec 64).toNat = 28 from rfl)
    (by have := pv.len_64; omega) fun nAss hnAssEq => wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.assertOff) rfl (by have := pv.assert_bound; omega)
    fun assOff hAssOff => ?_
  rw [pv.nAsserts_eq] at hnAssEq
  refine wp_loop_inv (ts := [i64]) (fun (aBv, ()) ml => ml = mem ∧ aBv.toNat ≤ prob.asserts.size)
    (fun (aBv, ()) _ => prob.asserts.size - aBv.toNat)
    (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) mem ⟨rfl, Nat.zero_le _⟩) ?_
  rintro Ji ⟨aBv, ⟨⟩⟩ ml ⟨hml, haLe⟩ ihA; subst hml
  refine wp_let_cmp_ult_split (fun haLt => ?_) (fun _ => ?_)
  · dsimp only at haLt; rw [hnAssEq] at haLt
    have ha32 : aBv.toNat < 2 ^ 32 := by
      have := pv.nAsserts_eq; have := UInt32.toNat_lt (rd32Bs probBytes 28); omega
    have haOff : (assOff + aBv * (4 : BitVec 64)).toNat =
        prob.hdr.layout.assertOff + 4 * aBv.toNat :=
      bv64_add_mul_lt (by have := pv.len_lt; have := pv.assert_bound; omega) ha32 (by omega)
        (by have := pv.assert_bound; omega) pv.len_lt _ _ _ hAssOff rfl rfl
    refine wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmProb pv.len_lt haOff
      (by have := pv.assert_bound; omega) fun atid hatidEq => ?_))
    have hatidGet := pv.assert_get aBv.toNat haLt
    refine wp_join_grp_mem (ts := []) (fun () => True) (fun ⟨⟩ _ => wp_let_add_vi (by
      have ha1 : (aBv + (1 : BitVec 64)).toNat = aBv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [wp]; exact ihA (aBv + (1 : BitVec 64), ()) ml (by dsimp only; rw [ha1]; omega)
        ⟨rfl, by rw [ha1]; omega⟩))
      (fun Jnext hJnext => ?_)
    refine wp_let_cmp_ult_split (fun haTLt => ?_)
      (fun _ => by simp only [wp]; exact hJnext () trivial)
    dsimp only [Arg.val] at haTLt; rw [hntBv] at haTLt
    refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap ht60
      (bv64_tmap_off4 (len := tmapBs.length) rfl haTLt hntLen ht60)
      (by dsimp only; omega) fun bAt hbAtEq =>
      wp_let_cmp_eq_split (fun hEqCj => ?_)
        (fun _ => by simp only [wp]; exact hJnext () trivial))
    simp only [wp]; refine hQ.val 1#64 (Or.inr rfl) fun _ M hprobM _ _ ht => ?_
    dsimp only [Arg.val] at hEqCj
    have hne : rd32Bs tmapBs (4 * atid.toNat) ≠ 0xFFFFFFFF := fun h => by
      have hc : cj = 0xFFFFFFFF#64 := BitVec.eq_of_toNat_eq (by rw [← hEqCj, hbAtEq, h]; rfl)
      exact absurd hc hcjNe
    have hm1 := ht.2.2 atid.toNat haTLt hne
    rw [← hbAtEq, hEqCj] at hm1
    have hmem : rd32Bs probBytes (prob.hdr.layout.assertOff + 4 * aBv.toNat) ∈
        prob.asserts.toList := by
      rw [Array.mem_toList_iff, Array.mem_iff_getElem]
      exact ⟨aBv.toNat, haLt, (by
        rw [Array.getElem?_eq_getElem haLt, Option.some.injEq] at hatidGet; exact hatidGet)⟩
    have htr : evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat atid.toNat) := by
      have h1 := hprobM.2 _ hmem
      have he : UInt32.ofNat atid.toNat =
          rd32Bs probBytes (prob.hdr.layout.assertOff + 4 * aBv.toNat) :=
        u32_eq_of_toNat (by simp [hatidEq])
      rw [he]; exact h1
    exact bvpNodeMatches_bool_of_evalBool hwf htyp (by omega)
      (Nat.lt_trans (by omega) pv.nNodes_lt) hm1 htr
  · -- Premises / facts loop
    have hsoff8 : (soff + (8 : BitVec 64)).toNat =
        cert.hdr.layout.stepOff +
          (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 2) * 4 := by
      rw [BitVec.toNat_add, hsoff, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]; omega
    refine wp_let_add_vi (wp_rd32_var hRd32 rfl hmCert hcp60 hsoff8
      (by have := cv.step_le_aux; omega) fun np hnpEq => wp_state_load_field (idx := 4) rfl
      (by decide) rfl hmSt (wp_state_load_field (idx := 10) rfl (by decide) rfl hmSt
      (wp_let_add_vv ?_)))
    rw [hrdPref _ (by have := cv.step_le_aux; omega), ← hnpE] at hnpEq
    refine wp_loop_inv (ts := [i64])
      (fun (pBv, ()) ml' => ml' = ml ∧ pBv.toNat ≤ step.hdr.nPrem.toNat)
      (fun (pBv, ()) _ => step.hdr.nPrem.toNat - pBv.toNat)
      (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) ml ⟨rfl, Nat.zero_le _⟩) ?_
    rintro Ji ⟨pBv, ⟨⟩⟩ ml' ⟨hml', hpLe⟩ ihP; subst hml'
    refine wp_let_cmp_ult_split (fun hpLt => ?_) (fun _ => ?_)
    · dsimp only at hpLt; rw [hnpEq] at hpLt
      have hpoff : (soff + ((4 : BitVec 64) + pBv) * (4 : BitVec 64)).toNat =
          cert.hdr.layout.stepOff +
            (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + pBv.toNat) * 4 := by
        have h4p : ((4 : BitVec 64) + pBv).toNat = 4 + pBv.toNat := by
          rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl]
          exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt step.hdr.nPrem; omega)
        have hm4 : (((4 : BitVec 64) + pBv) * (4 : BitVec 64)).toNat = (4 + pBv.toNat) * 4 := by
          rw [BitVec.toNat_mul, h4p, show (4 : BitVec 64).toNat = 4 from rfl]
          exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt step.hdr.nPrem; omega)
        rw [BitVec.toNat_add, hsoff, hm4,
          Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]; omega
      refine wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmCert hcp60
        hpoff (by have := cv.step_le_aux; omega) fun pid hpidEq => ?_)))
      rw [hrdPref _ (by have := cv.step_le_aux; omega)] at hpidEq
      have hpremP := hpremsE pBv.toNat hpLt
      have hpidLtStep : pid.toNat < stepIdx := by
        have hmem : rd32Bs certBytes (cert.hdr.layout.stepOff +
            (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + pBv.toNat) * 4) ∈
            step.prems.toList := by
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          have hps : pBv.toNat < step.prems.size := by omega
          exact ⟨pBv.toNat, hps, (by
            rw [Array.getElem?_eq_getElem hps, Option.some.injEq] at hpremP; exact hpremP)⟩
        have := (hcertWf.2.2.1 stepIdx hstepLt step hstep).2.2 _ hmem
        rw [← hpidEq] at this; exact this
      refine wp_load_fact_u32 (by dsimp only; omega) (by rw [hftLen]; exact cv.steps_size_lt)
        hmFacts ?_
      dsimp only
      let rawF := factTerms.getD pid.toNat 0xFFFFFFFF#32
      have hftidEq : (BitVec.zeroExtend 64 rawF).toNat = rawF.toNat := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
          have := rawF.isLt; omega)]
      refine wp_join_grp_mem (ts := []) (fun () => True) (fun ⟨⟩ _ => wp_let_add_vi (by
        have hp1 : (pBv + (1 : BitVec 64)).toNat = pBv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt step.hdr.nPrem; omega)
        simp only [wp]; exact ihP (pBv + (1 : BitVec 64), ()) ml' (by dsimp only; rw [hp1]; omega)
          ⟨rfl, by rw [hp1]; omega⟩))
        (fun Jnext hJnext => ?_)
      refine wp_let_cmp_ne_imm_split (fun hfNeNone => ?_)
        (fun _ => by simp only [wp]; exact hJnext () trivial)
      refine wp_let_cmp_ult_split (fun hfLt => ?_)
        (fun _ => by simp only [wp]; exact hJnext () trivial)
      rw [hftidEq, hntBv] at hfLt
      refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap ht60
        (bv64_tmap_off4 (len := tmapBs.length) hftidEq hfLt hntLen ht60)
        (by omega) fun bF hbFEq =>
        wp_let_cmp_eq_split (fun hEqCj => ?_)
          (fun _ => by simp only [wp]; exact hJnext () trivial))
      simp only [wp]; refine hQ.val 1#64 (Or.inr rfl) fun _ M _ hfacts _ ht => ?_
      dsimp only [Arg.val] at hEqCj
      have hne : rd32Bs tmapBs (4 * rawF.toNat) ≠ 0xFFFFFFFF := fun h => by
        have hc : cj = 0xFFFFFFFF#64 := BitVec.eq_of_toNat_eq (by rw [← hEqCj, hbFEq, h]; rfl)
        exact absurd hc hcjNe
      have hrawNe : rawF ≠ 0xFFFFFFFF#32 := fun h =>
        hfNeNone (BitVec.eq_of_toNat_eq (by rw [hftidEq, h]; rfl))
      have htr := hfacts pid.toNat hpidLtStep hrawNe (Nat.lt_of_lt_of_le hfLt hntLe)
      have hm1 := ht.2.2 rawF.toNat hfLt hne
      rw [← hbFEq, hEqCj] at hm1
      have huEq : UInt32.ofNat rawF.toNat = UInt32.ofBitVec rawF :=
        u32_eq_of_toNat (by simp)
      exact bvpNodeMatches_bool_of_evalBool hwf htyp (by omega) rawF.isLt hm1
        (by rw [huEq]; exact htr)
    · -- Fallback: `sc_bvp_check_def_conj`
      refine wp_bvp_check_def_conj hDef rfl rfl hprob hwf htyp hp h60 hv
        (by dsimp only [Arg.val]; rw [hntBv]; exact hntLe)
        (by dsimp only [Arg.val]; rw [hntBv, htLen]; omega)
        (by rw [htLen]; omega) (by rw [hvLen]; omega) hmDef fun rc hrc hok => by
        simp only [wp]; refine hQ.val rc hrc fun h1 M _ _ _ ht => ?_
        have h := hok h1 M (defaultVarEnv M) (by dsimp only [Arg.val]; rw [hntBv]; exact ht)
        exact h

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
