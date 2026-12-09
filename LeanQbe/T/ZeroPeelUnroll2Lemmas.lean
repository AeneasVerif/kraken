module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeelUnroll2Lemmas0
public import LeanQbe.T.ZeroPeelUnroll2Lemmas1
public import LeanQbe.T.ZeroPeelUnroll2Lemmas2
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem

/-!
# Soundness Proofs for `LeanQbe.T.ZeroPeelUnroll2` (Part 2B: `PrefixSum4` & Top-Level WP)

Proves:
1. `matchPrefixSum4Body_step`, `mkPrefixSum4Wrapper_wp`, and `unrollPrefixSum4Single_wp`.
2. Top-level `unrollCounted2Single_wp` dispatching `unrollScan4Single_wp`,
   `unrollPrefixSum4Single_wp`, and `mkUnrollWrapper2_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace ZeroPeelUnroll2

/-! ## Section 1: `matchPrefixSum4Body` Spec & `checkTrueArm2` -/

private theorem matchPrefixSum4Tail_fields {ivIsSecond isLt : Bool} {bnd : Arg K i64} :
    ∀ {rs : List Ty} (u : TFlat rs) (env : Array Sym2)
      (la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))) (hs : Bool)
      {sp : PrefixSum4Spec},
      matchPrefixSum4Tail ivIsSecond env la? hs isLt bnd u = some sp →
      sp.isLt = isLt ∧ sp.bound = bnd
  | _, .let_ op k, _, la?, hs, _, h => by
    rw [matchPrefixSum4Tail_let] at h
    cases hp : isTotalPureOp op.code <;> rw [hp] at h
    case false => cases h
    case true => rw [ite_eq_left rfl] at h; exact matchPrefixSum4Tail_fields k _ la? hs h
  | _, .load _ _ k, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, h'⟩ := matchPrefixSum4Tail_load_elim h
    exact matchPrefixSum4Tail_fields k _ _ false h'
  | _, .store _ _ k, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := matchPrefixSum4Tail_store_elim h
    exact matchPrefixSum4Tail_fields k _ _ true h'
  | _, .jump 0 _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := matchPrefixSum4Tail_jump0_elim h; exact ⟨rfl, rfl⟩
  | _, .call _ _ _ _, _, _, _, _, h | _, .jnz _ _ _, _, _, _, _, h
  | _, .jump (_ + 1) _, _, _, _, _, h | _, .ret _, _, _, _, _, h
  | _, .exit _ _, _, _, _, _, h | _, .hlt, _, _, _, _, h
  | _, .group _ _, _, _, _, _, h => by cases h

private theorem matchPrefixSum4Tail_checkTrueArm {ivIsSecond isLt : Bool} {bnd : Arg K i64} :
    ∀ {rs : List Ty} (u : TFlat rs) (e1 e2 : Array Sym2)
      (la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))) (hs : Bool)
      {sp : PrefixSum4Spec},
      EnvIvSub e1 e2 →
      matchPrefixSum4Tail ivIsSecond e1 la? hs isLt bnd u = some sp →
      checkTrueArm2 false ivIsSecond i32 e2 u = true
  | _, .let_ op k, _, _, la?, hs, _, hSub, h => by
    rw [matchPrefixSum4Tail_let] at h
    cases hp : isTotalPureOp op.code <;> rw [hp] at h
    case false => cases h
    case true =>
      rw [ite_eq_left rfl] at h; rw [checkTrueArm2_let, hp, Bool.true_and]
      exact matchPrefixSum4Tail_checkTrueArm k _ _ la? hs (evalSym2Op_ivSub hSub op) h
  | _, .load _ _ k, _, _, _, _, _, hSub, h => by
    obtain ⟨_, _, _, b, d, o, _, h'⟩ := matchPrefixSum4Tail_load_elim h
    rw [checkTrueArm2_load]
    exact matchPrefixSum4Tail_checkTrueArm k _ _ (some (b, d, o)) false
      (envIvSub_push_other hSub (.loadedU32 b d o) trivial) h'
  | _, .store _ _ k, e1, e2, _, _, _, hSub, h => by
    obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := matchPrefixSum4Tail_store_elim h
    rw [checkTrueArm2_store]; exact matchPrefixSum4Tail_checkTrueArm k e1 e2 _ true hSub h'
  | _, .jump 0 _, _, e2, _, _, _, hSub, h => by
    obtain ⟨_, rfl, _, _, _, _, hInc, _, _⟩ := matchPrefixSum4Tail_jump0_elim h
    rw [checkTrueArm2_jump0]; change (if _ : pairSig 64 i32 ivIsSecond =
      pairSig 64 i32 ivIsSecond then _ else false) = true
    rw [dite_eq_left rfl]; exact matchInc1Sym2_of_sub (argToSym2_ivSub hSub _).1 hInc
  | _, .call _ _ _ _, _, _, _, _, _, _, h | _, .jnz _ _ _, _, _, _, _, _, _, h
  | _, .jump (_ + 1) _, _, _, _, _, _, _, h | _, .ret _, _, _, _, _, _, _, h
  | _, .exit _ _, _, _, _, _, _, _, h | _, .hlt, _, _, _, _, _, _, h
  | _, .group _ _, _, _, _, _, _, _, h => by cases h

private theorem matchPrefixSum4Body_checkTrueArm {ivIsSecond : Bool} :
    ∀ {rs : List Ty} (body : TFlat rs) (e1 e2 : Array Sym2) {sp : PrefixSum4Spec},
      EnvIvSub e1 e2 →
      matchPrefixSum4Body ivIsSecond e1 body = some sp →
      checkTrueArm2 false ivIsSecond i32 e2 (stripJnzTrue body) = true
  | _, .let_ op k, _, _, _, hSub, h => by
    rw [matchPrefixSum4Body_let] at h
    cases hp : isTotalPureOp op.code <;> rw [hp] at h
    case false => cases h
    case true =>
      rw [ite_eq_left rfl] at h; rw [stripJnzTrue_let, checkTrueArm2_let, hp, Bool.true_and]
      exact matchPrefixSum4Body_checkTrueArm k _ _ (evalSym2Op_ivSub hSub op) h
  | _, .jnz _ t _, e1, e2, _, hSub, h => by
    obtain ⟨_, _, _, hm'⟩ := matchPrefixSum4Body_jnz_elim h
    rw [stripJnzTrue_jnz]; exact matchPrefixSum4Tail_checkTrueArm t e1 e2 none false hSub hm'
  | _, .load _ _ _, _, _, _, _, h | _, .store _ _ _, _, _, _, _, h
  | _, .call _ _ _ _, _, _, _, _, h | _, .jump _ _, _, _, _, _, h
  | _, .ret _, _, _, _, _, h | _, .exit _ _, _, _, _, _, h
  | _, .hlt, _, _, _, _, h | _, .group _ _, _, _, _, _, h => by cases h

private theorem matchPrefixSum4Tail_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond isLt : Bool} {bnd : Arg K i64}
    {iVal : BitVec 64} {accVal : BitVec 32} {JLoop : Cont (pairSig 64 i32 ivIsSecond)} :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    {la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))} → {hasStored : Bool} →
    {mCur : Mem 64} → {sp : PrefixSum4Spec} →
    Sym2EnvMatch vsOuter m0 false i32 iVal accVal vsLocal env →
    (hasStored = false → mCur = m0) →
    (hasStored = true → ∃ bArg disp o? bA oVal,
      la? = some (bArg, disp, o?) ∧
      denoteArg vsOuter bArg = some bA ∧ offVal2 vsOuter o? = some oVal ∧
      storeOk m0 i32 (scanElemAddr bA.val disp oVal iVal) ∧
      mCur = storeMem m0 i32 (scanElemAddr bA.val disp oVal iVal) accVal) →
    matchPrefixSum4Tail ivIsSecond env la? hasStored isLt bnd tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) mCur →
    ∃ (bA : Arg Val i64) (oVal : BitVec 64) (v : BitVec 32),
      denoteArg vsOuter sp.baseArg = some bA ∧
      offVal2 vsOuter sp.off? = some oVal ∧
      loadVal m0 i32 (scanElemAddr bA.val sp.baseDisp oVal iVal) = some v ∧
      storeOk m0 i32 (scanElemAddr bA.val sp.baseDisp oVal iVal) ∧
      JLoop (mkPairVal 64 i32 ivIsSecond (iVal + 1#64) (accVal + v))
        (storeMem m0 i32 (scanElemAddr bA.val sp.baseDisp oVal iVal) accVal)
  | .let_ op k, _, _, _, _, _, _, hEnv, hM0, hMS, hm, hwp => by
    rw [matchPrefixSum4Tail_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        exact matchPrefixSum4Tail_spec k hm' hM0 hMS hm hP
  | .load _ a k, _, _, _, _, _, _, hEnv, hM0, _, hm, hwp => by
    obtain ⟨_, hHSF, rfl, bArg, disp, o?, hAddr, hm'⟩ := matchPrefixSum4Tail_load_elim hm
    have hmEq := hM0 hHSF; subst hmEq; rw [denote_load_eq] at hwp
    cases hda : denoteArg _ a <;> rw [hda] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some =>
      dsimp only [wp] at hwp; obtain ⟨v, hlv, hk⟩ := hwp
      obtain ⟨bA, oVal, hdb, hdo, hAddrEq⟩ :=
        matchAddrU32_correct (argToSym2_correct hEnv a hda) hAddr
      exact matchPrefixSum4Tail_spec k (sym2EnvMatch_push1 hEnv
        (s := .loadedU32 bArg disp o?) ⟨bA, oVal, v, hdb, hdo, hAddrEq ▸ hlv, rfl⟩)
        (fun _ => rfl) (fun h => by cases h) hm' hk
  | .store v a k, _, _, _, _, _, _, hEnv, hM0, _, hm, hwp => by
    obtain ⟨hHSF, rfl, bArg, disp, o?, rfl, hvS, hAddr, hm'⟩ := matchPrefixSum4Tail_store_elim hm
    have hmEq := hM0 hHSF; subst hmEq; rw [denote_store_eq] at hwp
    cases hdv : denoteArg _ v <;> rw [hdv] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some vA =>
      cases hda : denoteArg _ a <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some aA =>
        dsimp only [wp] at hwp
        have hvRel := argToSym2_correct hEnv v hdv; rw [hvS] at hvRel
        obtain ⟨bA, oVal, hdb, hdo, hAddrEq⟩ :=
          matchAddrU32_correct (argToSym2_correct hEnv a hda) hAddr
        have hSw : iVal.setWidth 64 = iVal := rfl
        rw [hSw] at hAddrEq; rw [← hAddrEq, sigma_val_eq hvRel] at hwp
        exact matchPrefixSum4Tail_spec k hEnv (fun h => by cases h)
          (fun _ => ⟨bArg, disp, o?, bA, oVal, rfl, hdb, hdo, hwp.1, rfl⟩) hm' hwp.2
  | .jump 0 args, _, _, _, _, _, _, hEnv, _, hMS, hm, hwp => by
    obtain ⟨hHST, rfl, b0, d0, o0, hLa, hInc, hSym, rfl⟩ := matchPrefixSum4Tail_jump0_elim hm
    obtain ⟨bArgS, dispS, o?S, bAS, oValS, hLaEq, hdbS, hdoS, hStOk, hmCurEq⟩ := hMS hHST
    rw [hLa] at hLaEq; obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hLaEq
    rw [denote_jump_eq, lookupL_0] at hwp
    cases hda : denoteArgs _ args <;> rw [hda] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some vArgs =>
      dsimp only at hwp; rw [wp_jump] at hwp
      obtain ⟨ivA, hdIv, hIvEq⟩ := denoteArg_getPairIv_val 64 i32 ivIsSecond hda
      have hStep := matchInc1Sym2_correct (argToSym2_correct hEnv _ hdIv) hInc
      rw [hIvEq] at hStep
      obtain ⟨accA, hdaAcc, hAccEq⟩ := denoteArg_getPairAcc_val 64 i32 ivIsSecond hda
      have hAccRel := argToSym2_correct hEnv _ hdaAcc; rw [hSym] at hAccRel
      obtain ⟨acc32, bA1, oVal1, v, hAcc32, hdb1, hdo1, hld1, hvEq⟩ := hAccRel
      rw [hdbS] at hdb1; cases hdb1; rw [hdoS] at hdo1; cases hdo1
      have hValEq : accA.val = accVal + v := by rw [sigma_val_eq hAcc32]; exact sigma_val_eq hvEq
      have hSw : iVal.setWidth 64 = iVal := rfl
      rw [hSw] at hld1
      refine ⟨bAS, oValS, v, hdbS, hdoS, hld1, hStOk, ?_⟩
      rw [← mkPairVal_eta 64 i32 ivIsSecond (vals vArgs), hStep, ← hAccEq, hValEq, hmCurEq] at hwp
      exact hwp
  | .call _ _ _ _, _, _, _, _, _, _, _, _, _, hm, _ | .jnz _ _ _, _, _, _, _, _, _, _, _, _, hm, _
  | .jump (_ + 1) _, _, _, _, _, _, _, _, _, _, hm, _ | .ret _, _, _, _, _, _, _, _, _, _, hm, _
  | .exit _ _, _, _, _, _, _, _, _, _, _, hm, _ | .hlt, _, _, _, _, _, _, _, _, _, hm, _
  | .group _ _, _, _, _, _, _, _, _, _, _, hm, _ => by cases hm

private theorem matchPrefixSum4Body_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond : Bool} {sp : PrefixSum4Spec}
    {bndA : Arg Val i64} {iVal : BitVec 64} {accVal : BitVec 32}
    {JLoop : Cont (pairSig 64 i32 ivIsSecond)}
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hCmp : cmpBoundOk2 64 sp.isLt iVal bndA.val) :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    Sym2EnvMatch vsOuter m0 false i32 iVal accVal vsLocal env →
    matchPrefixSum4Body ivIsSecond env tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    ∃ (bA : Arg Val i64) (oVal : BitVec 64) (v : BitVec 32),
      denoteArg vsOuter sp.baseArg = some bA ∧
      offVal2 vsOuter sp.off? = some oVal ∧
      loadVal m0 i32 (scanElemAddr bA.val sp.baseDisp oVal iVal) = some v ∧
      storeOk m0 i32 (scanElemAddr bA.val sp.baseDisp oVal iVal) ∧
      JLoop (mkPairVal 64 i32 ivIsSecond (iVal + 1#64) (accVal + v))
        (storeMem m0 i32 (scanElemAddr bA.val sp.baseDisp oVal iVal) accVal)
  | .let_ op k, _, _, hEnv, hm, hwp => by
    rw [matchPrefixSum4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        exact matchPrefixSum4Body_step hBnd hCmp k hm' hm hP
  | .jnz c t _, env, _, hEnv, hm, hwp => by
    obtain ⟨_, _, hc, hm'⟩ := matchPrefixSum4Body_jnz_elim hm
    obtain ⟨hLtEq, hBndEq⟩ := matchPrefixSum4Tail_fields t env none false hm'
    rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cV =>
      dsimp only [wp] at hwp
      have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
      obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
      rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
      have hcTrue : cV.val = true := by
        have hC := sigma_val_eq hEqC; change cV.val = _ at hC; rw [hC, ← hLtEq]; exact hCmp
      exact matchPrefixSum4Tail_spec t hEnv (fun _ => rfl) (fun h => by cases h) hm' (hwp.1 hcTrue)
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by cases hm

private theorem stripJnzTrue_of_matchPrefixSum4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond : Bool} {sp : PrefixSum4Spec}
    {bndA : Arg Val i64} {iVal : BitVec 64} {accVal : BitVec 32}
    {JLoop : Cont (pairSig 64 i32 ivIsSecond)}
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hCmp : cmpBoundOk2 64 sp.isLt iVal bndA.val) :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    Sym2EnvMatch vsOuter m0 false i32 iVal accVal vsLocal env →
    matchPrefixSum4Body ivIsSecond env tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    wp Γ Q X (denote Val Cont (stripJnzTrue tf)
      (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0
  | .let_ op k, _, _, hEnv, hm, hwp => by
    rw [matchPrefixSum4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzTrue_let, denote_let_eq]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_; rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_of_matchPrefixSum4 hBnd hCmp k hm' hm hP
  | .jnz c t _, env, _, hEnv, hm, hwp => by
    obtain ⟨_, _, hc, hm'⟩ := matchPrefixSum4Body_jnz_elim hm
    obtain ⟨hLtEq, hBndEq⟩ := matchPrefixSum4Tail_fields t env none false hm'
    rw [stripJnzTrue_jnz]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cV =>
      dsimp only [wp] at hwp
      have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
      obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
      rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
      exact hwp.1 (by
        have hC := sigma_val_eq hEqC; change cV.val = _ at hC; rw [hC, ← hLtEq]; exact hCmp)
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by cases hm

private theorem stripJnzFalse_of_matchPrefixSum4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond : Bool} {sp : PrefixSum4Spec}
    {bndA : Arg Val i64} {iVal : BitVec 64} {accVal : BitVec 32}
    {JLoop : Cont (pairSig 64 i32 ivIsSecond)}
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hNotCmp : ¬ cmpBoundOk2 64 sp.isLt iVal bndA.val) :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    Sym2EnvMatch vsOuter m0 false i32 iVal accVal vsLocal env →
    matchPrefixSum4Body ivIsSecond env tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    wp Γ Q X (denote Val Cont (stripJnzFalse tf)
      (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0
  | .let_ op k, _, _, hEnv, hm, hwp => by
    rw [matchPrefixSum4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzFalse_let, denote_let_eq]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_; rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_of_matchPrefixSum4 hBnd hNotCmp k hm' hm hP
  | .jnz c t _, env, _, hEnv, hm, hwp => by
    obtain ⟨_, _, hc, hm'⟩ := matchPrefixSum4Body_jnz_elim hm
    obtain ⟨hLtEq, hBndEq⟩ := matchPrefixSum4Tail_fields t env none false hm'
    rw [stripJnzFalse_jnz]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cV =>
      dsimp only [wp] at hwp
      have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
      obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
      rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
      exact hwp.2 (Bool.eq_false_iff.mpr
        (by have hC := sigma_val_eq hEqC; change cV.val = _ at hC; rw [hC, ← hLtEq]; exact hNotCmp))
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by cases hm

/-! ## Section 2: Factored `PrefixSum4` Core & Wrapper WP -/

private def mkPrefixSum4Core {rs : List Ty} (ivIsSecond : Bool) (d2 : Nat) : TFlat rs :=
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  .load i32 (.var 0)
    (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
      (.load i32 (.var 0)
        (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
          (.load i32 (.var 0)
            (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
              (.load i32 (.var 0)
                (.let_ (op2 (.add i32) (.var (d2 + 7 + accIdx0)) (.var 6))
                  (.let_ (op2 (.add i32) (.var 0) (.var 5))
                    (.let_ (op2 (.add i32) (.var 0) (.var 4))
                      (.let_ (op2 (.add i32) (.var 0) (.var 3))
                        (.store (t := i32) (.var (d2 + 11 + accIdx0)) (.var 11)
                          (.store (t := i32) (.var 3) (.var 9)
                            (.store (t := i32) (.var 2) (.var 7)
                              (.store (t := i32) (.var 1) (.var 5)
                                (.let_ (op2 (.add i64) (.var (d2 + 11 + ivIdx0)) (.imm 4#64))
                                  (.jump (ts := pairSig 64 i32 ivIsSecond) 0
                                    (mkPairTup 64 i32 ivIsSecond (.var 0) (.var 1))))))))))))))))))

private theorem mkPrefixSum4Core_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsAll vsCore : List ((t : Ty) × Val t)} {ls2 : List ((ts : List Ty) × Cont ts)}
    {ivIsSecond : Bool} {iv : BitVec 64} {acc : BitVec 32} {ptr0 : BitVec 64}
    {v0 v1 v2 v3 : BitVec 32} {m' : Mem 64} {d2 : Nat}
    {JWide : Cont (pairSig 64 i32 ivIsSecond)}
    (hLenC : vsCore.length = d2)
    (hHeadC : listGet? vsCore 0 = some ⟨i64, ptr0⟩)
    (hld0 : loadVal m' i32 ptr0 = some v0)
    (hld1 : loadVal m' i32 (ptr0 + 4#64) = some v1)
    (hld2 : loadVal m' i32 (ptr0 + 8#64) = some v2)
    (hld3 : loadVal m' i32 (ptr0 + 12#64) = some v3)
    (hst0 : storeOk m' i32 ptr0)
    (hst1 : storeOk (storeMem m' i32 ptr0 acc) i32 (ptr0 + 4#64))
    (hst2 : storeOk (storeMem (storeMem m' i32 ptr0 acc) i32 (ptr0 + 4#64) (acc + v0))
      i32 (ptr0 + 8#64))
    (hst3 : storeOk (storeMem (storeMem (storeMem m' i32 ptr0 acc) i32 (ptr0 + 4#64) (acc + v0))
      i32 (ptr0 + 8#64) (acc + v0 + v1)) i32 (ptr0 + 12#64))
    (hDone : JWide (mkPairVal 64 i32 ivIsSecond (iv + 4#64) (acc + v0 + v1 + v2 + v3))
      (storeMem (storeMem (storeMem (storeMem m' i32 ptr0 acc) i32 (ptr0 + 4#64) (acc + v0))
        i32 (ptr0 + 8#64) (acc + v0 + v1)) i32 (ptr0 + 12#64) (acc + v0 + v1 + v2))) :
    wp Γ Q X (denote Val Cont (mkPrefixSum4Core ivIsSecond d2)
      (vsCore ++ pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vsAll)
      (⟨pairSig 64 i32 ivIsSecond, JWide⟩ :: ls2)) m' := by
  let sig := pairSig 64 i32 ivIsSecond
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  let vsW := pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vsAll
  let acc1 := acc + v0; let acc2 := acc1 + v1; let acc3 := acc2 + v2; let acc4 := acc3 + v3
  have hGet : ∀ {vs : List ((t : Ty) × Val t)} {idx : Nat} {t : Ty} {v : Val t},
      listGet? vs idx = some ⟨t, v⟩ → denoteArg vs (.var idx) = some (.var v) := by
    intro vs idx t v h; delta denoteArg lookupV; dsimp only; rw [h]; dsimp only; rw [castTy_self]
  have hPtrVar : ∀ (vsPre : List ((t : Ty) × Val t)),
      denoteArg (vsPre ++ (vsCore ++ vsW)) (.var vsPre.length) = some (.var (t := i64) ptr0) :=
    fun vsPre => by
      simpa using denoteArg_var_append (vsPre := vsPre) (vsMid := vsCore) (vsRest := vsW) hHeadC
  delta mkPrefixSum4Core; dsimp only
  have hdP0 : denoteArg (vsCore ++ vsW) (.var 0) = some (.var (t := i64) ptr0) := by
    simpa using hPtrVar []
  have hdP1 : denoteArg (⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 1) = some (.var (t := i64) ptr0) := by
    simpa using hPtrVar [⟨i32, v0⟩]
  have hdP3 : denoteArg (⟨i32, v1⟩ :: ⟨i64, ptr0 + 4#64⟩ :: ⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 3) =
      some (.var (t := i64) ptr0) := by
    simpa using hPtrVar [⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]
  have hdP5 : denoteArg (⟨i32, v2⟩ :: ⟨i64, ptr0 + 8#64⟩ :: ⟨i32, v1⟩ :: ⟨i64, ptr0 + 4#64⟩ ::
      ⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 5) = some (.var (t := i64) ptr0) := by
    simpa using hPtrVar [⟨i32, v2⟩, ⟨i64, ptr0 + 8#64⟩, ⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]
  rw [denote_load_eq, hdP0]; dsimp only [wp]; refine ⟨v0, hld0, ?_⟩
  rw [wp_let_op2, hdP1]; change (OpCode.add i64).wp (ptr0, 4#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v1, hld1, ?_⟩
  rw [wp_let_op2, hdP3]; change (OpCode.add i64).wp (ptr0, 8#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v2, hld2, ?_⟩
  rw [wp_let_op2, hdP5]; change (OpCode.add i64).wp (ptr0, 12#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v3, hld3, ?_⟩
  let vs7 : List ((t : Ty) × Val t) :=
    [⟨i32, v3⟩, ⟨i64, ptr0 + 12#64⟩, ⟨i32, v2⟩, ⟨i64, ptr0 + 8#64⟩,
     ⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]
  have hdAcc7 : denoteArg (vs7 ++ (vsCore ++ vsW)) (.var (d2 + 7 + accIdx0)) =
      some (.var (t := i32) acc) := by
    have hBase := denoteArg_pairAccIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
      (vs7 ++ vsCore) vsAll iv acc
    have hLen : (vs7 ++ vsCore).length = d2 + 7 := by simp [vs7, hLenC]
    have hIdx : pairAccIdx (vs7 ++ vsCore).length ivIsSecond = d2 + 7 + accIdx0 := by
      cases ivIsSecond <;> simp [pairAccIdx, accIdx0, hLen]
    rw [hIdx] at hBase; simpa [vs7, vsW, List.append_assoc] using hBase
  change wp Γ Q X (denote Val Cont (.let_ (op2 (.add i32) (.var (d2 + 7 + accIdx0)) (.var 6)) _)
    (vs7 ++ (vsCore ++ vsW)) _) m'
  rw [wp_let_op2, hdAcc7, hGet rfl]; change (OpCode.add i32).wp (acc, v0, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32), wp_let_op2, denoteArg_var0, hGet rfl]
  change (OpCode.add i32).wp (acc1, v1, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32), wp_let_op2, denoteArg_var0, hGet rfl]
  change (OpCode.add i32).wp (acc2, v2, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32), wp_let_op2, denoteArg_var0, hGet rfl]
  change (OpCode.add i32).wp (acc3, v3, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32)]
  let vs11 : List ((t : Ty) × Val t) := [⟨i32, acc4⟩, ⟨i32, acc3⟩, ⟨i32, acc2⟩, ⟨i32, acc1⟩] ++ vs7
  have hdAcc11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var (d2 + 11 + accIdx0)) =
      some (.var (t := i32) acc) := by
    have hBase := denoteArg_pairAccIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
      (vs11 ++ vsCore) vsAll iv acc
    have hLen : (vs11 ++ vsCore).length = d2 + 11 := by simp [vs11, vs7, hLenC]
    have hIdx : pairAccIdx (vs11 ++ vsCore).length ivIsSecond = d2 + 11 + accIdx0 := by
      cases ivIsSecond <;> simp [pairAccIdx, accIdx0, hLen]
    rw [hIdx] at hBase; simpa [vs11, vs7, vsW, List.append_assoc] using hBase
  have hdPtr0_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 11) =
      some (.var (t := i64) ptr0) := by simpa [vs11, vs7] using hPtrVar vs11
  change wp Γ Q X (denote Val Cont
    (.store (t := i32) (.var (d2 + 11 + accIdx0)) (.var 11)
      (.store (t := i32) (.var 3) (.var 9)
        (.store (t := i32) (.var 2) (.var 7)
          (.store (t := i32) (.var 1) (.var 5)
            (.let_ (op2 (.add i64) (.var (d2 + 11 + ivIdx0)) (.imm 4#64))
              (.jump (ts := sig) 0
                (mkPairTup 64 i32 ivIsSecond (.var 0) (.var 1))))))))
    (vs11 ++ (vsCore ++ vsW)) (⟨sig, JWide⟩ :: ls2)) m'
  rw [denote_store_eq, hdAcc11, hdPtr0_11]; dsimp only [wp]; refine ⟨hst0, ?_⟩
  rw [denote_store_eq, hGet rfl, hGet rfl]; dsimp only [wp]; refine ⟨hst1, ?_⟩
  rw [denote_store_eq, hGet rfl, hGet rfl]; dsimp only [wp]; refine ⟨hst2, ?_⟩
  rw [denote_store_eq, hGet rfl, hGet rfl]; dsimp only [wp]; refine ⟨hst3, ?_⟩
  have hdIv11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var (d2 + 11 + ivIdx0)) =
      some (.var (t := i64) iv) := by
    have hBase := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
      (vs11 ++ vsCore) vsAll iv acc
    have hLen : (vs11 ++ vsCore).length = d2 + 11 := by simp [vs11, vs7, hLenC]
    have hIdx : pairIvIdx (vs11 ++ vsCore).length ivIsSecond = d2 + 11 + ivIdx0 := by
      cases ivIsSecond <;> simp [pairIvIdx, ivIdx0, hLen]
    rw [hIdx] at hBase; simpa [vs11, vs7, vsW, List.append_assoc] using hBase
  rw [wp_let_op2, hdIv11]; change (OpCode.add i64).wp (iv, 4#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64), denote_jump_eq, lookupL_0]
  obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 64 i32 ivIsSecond (denoteArg_var0 _ _)
    (hGet (vs := ⟨i64, iv + 4#64⟩ :: (vs11 ++ (vsCore ++ vsW))) (idx := 1) rfl)
  rw [hda]; dsimp only; rw [wp_jump, hvEq]; exact hDone

public theorem mkPrefixSum4Wrapper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ivIsSecond : Bool}
    {initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond)}
    {initA : Tup (Arg Val) (pairSig 64 i32 ivIsSecond)}
    {sp : PrefixSum4Spec} {bndA : Arg Val i64} {bA : Arg Val i64} {oVal : BitVec 64}
    {body : TFlat rs} {m : Mem 64}
    (hInit : denoteArgs vs initArgs = some initA)
    (hBnd : denoteArg vs sp.bound = some bndA)
    (hBase : denoteArg vs sp.baseArg = some bA)
    (hOff : offVal2 vs sp.off? = some oVal)
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hm : matchPrefixSum4Body ivIsSecond #[] body = some sp)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [pairSig 64 i32 ivIsSecond]) (.cons body .nil)
        (.jump (ts := pairSig 64 i32 ivIsSecond) 0 initArgs)) vs ls) m) :
    wp Γ Q X (denote Val Cont (mkPrefixSum4Wrapper ivIsSecond initArgs sp body) vs ls) m := by
  let sig := pairSig 64 i32 ivIsSecond
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  delta mkPrefixSum4Wrapper; dsimp only
  refine hoistBaseWideLoop4_wp (is32 := false) hInit hBnd hBase hFlsJ0
    (matchPrefixSum4Body_checkTrueArm body #[] #[] envIvSub_empty hm)
    (fun _ _ _ m' hc h => stripJnzTrue_of_matchPrefixSum4 (m0 := m') hBnd hc body sym2EnvMatch_empty
      hm h)
    (fun _ _ _ m' hnc h => stripJnzFalse_of_matchPrefixSum4 (m0 := m') hBnd hnc body
      sym2EnvMatch_empty hm h)
    hwp ?_
  intro (JLoop : Cont sig) (JWide : Cont sig) (JDoWhile : Cont sig) (JExit : Cont sig) vs4
    (iv : BitVec 64) (acc : BitVec 32) cCan4 m' hVs4Len hSum hJL hLoopStep _ hWideNext
  let basePtr : BitVec 64 := bA.val + sp.baseDisp
  let vs5 : List ((t : Ty) × Val t) := ⟨i64, basePtr⟩ :: vs4
  have hVs5Len : vs5.length = 5 := by simp [vs5, hVs4Len]
  let vsW := pushTup (mkPairVal 64 i32 ivIsSecond iv acc) (vs5 ++ vs)
  let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
  change wp Γ Q X (denote Val Cont _ (⟨.bool, cCan4⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m'
  have hBndLt : bndA.val.toNat < 2 ^ 64 := bndA.val.isLt
  let ptr0 : BitVec 64 := scanElemAddr bA.val sp.baseDisp oVal iv
  have hStepK : ∀ (k : Nat) (accK : BitVec 32) (mK : Mem 64), k < 4 →
      JLoop (mkPairVal 64 i32 ivIsSecond (iv + BitVec.ofNat 64 k) accK) mK →
      ∃ v : BitVec 32,
        loadVal mK i32 (ptr0 + BitVec.ofNat 64 (4 * k)) = some v ∧
        storeOk mK i32 (ptr0 + BitVec.ofNat 64 (4 * k)) ∧
        JLoop (mkPairVal 64 i32 ivIsSecond (iv + BitVec.ofNat 64 (k + 1)) (accK + v))
          (storeMem mK i32 (ptr0 + BitVec.ofNat 64 (4 * k)) accK) := by
    intro k accK mK hk hJK
    have hkNat : (iv + BitVec.ofNat 64 k).toNat = iv.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hCmpK : cmpBoundOk2 64 sp.isLt (iv + BitVec.ofNat 64 k) bndA.val := by
      dsimp only [cmpBoundOk2]
      cases sp.isLt <;> simp [BitVec.lt_def, BitVec.le_def] <;> omega
    obtain ⟨bA', oVal', v, hdb', hdo', hld', hst', hJN⟩ :=
      matchPrefixSum4Body_step hBnd hCmpK body sym2EnvMatch_empty hm (hLoopStep _ mK hJK)
    rw [hBase] at hdb'; cases hdb'; rw [hOff] at hdo'; cases hdo'
    have hAddrK := scanElemAddr_step64 bA.val sp.baseDisp oVal iv k hk
    have hSw1 : (iv + BitVec.ofNat 64 k).setWidth 64 = iv + BitVec.ofNat 64 k := rfl
    have hSw2 : iv.setWidth 64 = iv := rfl
    rw [hSw1, hSw2] at hAddrK; rw [hAddrK] at hld' hst' hJN
    have hAdd1 : iv + BitVec.ofNat 64 k + 1#64 = iv + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAdd1] at hJN; exact ⟨v, hld', hst', hJN⟩
  have hJL0 : JLoop (mkPairVal 64 i32 ivIsSecond (iv + BitVec.ofNat 64 0) acc) m' := by
    simpa [BitVec.add_zero] using hJL
  obtain ⟨v0, hld0, hst0, hJL1⟩ := hStepK 0 acc m' (by omega) hJL0
  let m1 := storeMem m' i32 (ptr0 + BitVec.ofNat 64 (4 * 0)) acc
  let acc1 := acc + v0
  obtain ⟨v1, hld1, hst1, hJL2⟩ := hStepK 1 acc1 m1 (by omega) hJL1
  let m2 := storeMem m1 i32 (ptr0 + BitVec.ofNat 64 (4 * 1)) acc1
  let acc2 := acc1 + v1
  obtain ⟨v2, hld2, hst2, hJL3⟩ := hStepK 2 acc2 m2 (by omega) hJL2
  let m3 := storeMem m2 i32 (ptr0 + BitVec.ofNat 64 (4 * 2)) acc2
  let acc3 := acc2 + v2
  obtain ⟨v3, hld3, hst3, hJL4⟩ := hStepK 3 acc3 m3 (by omega) hJL3
  let m4 := storeMem m3 i32 (ptr0 + BitVec.ofNat 64 (4 * 3)) acc3
  let acc4 := acc3 + v3
  have hld0' : loadVal m' i32 ptr0 = some v0 := by simpa [BitVec.add_zero] using hld0
  have hld1' : loadVal m' i32 (ptr0 + 4#64) = some v1 := by
    rwa [← loadVal_storeMem_u32_disjoint m' ptr0 (d1 := 1) (d2 := 0) (by omega) (by omega)
      (by omega) acc]
  have hld2' : loadVal m' i32 (ptr0 + 8#64) = some v2 := by
    rwa [← loadVal_storeMem_u32_disjoint m' ptr0 (d1 := 2) (d2 := 0) (by omega) (by omega)
      (by omega) acc,
      ← loadVal_storeMem_u32_disjoint m1 ptr0 (d1 := 2) (d2 := 1) (by omega) (by omega)
        (by omega) acc1]
  have hld3' : loadVal m' i32 (ptr0 + 12#64) = some v3 := by
    rwa [← loadVal_storeMem_u32_disjoint m' ptr0 (d1 := 3) (d2 := 0) (by omega) (by omega)
      (by omega) acc,
      ← loadVal_storeMem_u32_disjoint m1 ptr0 (d1 := 3) (d2 := 1) (by omega) (by omega)
        (by omega) acc1,
      ← loadVal_storeMem_u32_disjoint m2 ptr0 (d1 := 3) (d2 := 2) (by omega) (by omega)
        (by omega) acc2]
  have hst0' : storeOk m' i32 ptr0 := by simpa [BitVec.add_zero] using hst0
  have hm1Eq : storeMem m' i32 ptr0 acc = m1 := by simp [m1, BitVec.add_zero]
  have hIv4Nat : (iv + 4#64).toNat = iv.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
    .let_ (op2 (.shl i64) idxVar (.imm 2#64))
      (.let_ (op2 (.add i64) (.var (d1 + 3)) (.var 0))
        (mkPrefixSum4Core ivIsSecond (d1 + 2)))
  have hWithIdx : ∀ (d1 : Nat) (idxVar : Arg K i64) (vsIdx : List ((t : Ty) × Val t)),
      vsIdx.length = d1 → denoteArg (vsIdx ++ vsW) idxVar = some (.var (t := i64) (iv + oVal)) →
      wp Γ Q X (denote Val Cont (withIdx d1 idxVar) (vsIdx ++ vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
    intro d1 idxVar vsIdx hLenI hdIdx
    dsimp only [withIdx]; rw [wp_let_op2, hdIdx]
    change (OpCode.shl i64).wp (iv + oVal, 2#64, ()) _
    dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pushTup_singleton (t := i64)]
    have hShMod : (2#64).toNat % 64 = 2 := rfl
    rw [hShMod, wp_let_op2]
    have hdBP : denoteArg (⟨i64, (iv + oVal) <<< 2⟩ :: (vsIdx ++ vsW)) (.var (d1 + 3)) =
        some (.var (t := i64) basePtr) := by
      have hB : listGet? vsW 2 = some ⟨i64, basePtr⟩ := by cases ivIsSecond <;> rfl
      have hLen : (⟨i64, (iv + oVal) <<< 2⟩ :: vsIdx).length = d1 + 1 := by simp [hLenI]
      have h := denoteArg_var_append
        (vsPre := ⟨i64, (iv + oVal) <<< 2⟩ :: vsIdx) (vsMid := vsW) (vsRest := []) hB
      rw [hLen] at h; simpa [Nat.add_assoc, List.append_assoc] using h
    rw [hdBP, denoteArg_var0]; change (OpCode.add i64).wp (basePtr, (iv + oVal) <<< 2, ()) _
    dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pushTup_singleton (t := i64)]
    have hPtrEq : basePtr + ((iv + oVal) <<< 2) = ptr0 := rfl
    rw [hPtrEq]
    let vsC := ⟨i64, ptr0⟩ :: ⟨i64, (iv + oVal) <<< 2⟩ :: vsIdx
    refine mkPrefixSum4Core_wp (vsCore := vsC) (by simp [vsC, hLenI]) rfl
      hld0' hld1' hld2' hld3' hst0' (hm1Eq ▸ hst1) (hm1Eq ▸ hst2) (hm1Eq ▸ hst3) ?_
    rw [hm1Eq]; exact hWideNext (iv + 4#64) acc4 m4 (by omega) (by omega) hJL4
  have hIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
      some (.var (t := i64) iv) := by
    have hBase1 := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
      [⟨.bool, cCan4⟩] (vs5 ++ vs) iv acc
    cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase1
  cases hOffEq : sp.off? with
  | none =>
    rw [hOffEq] at hOff; cases hOff
    exact hWithIdx 1 (.var (ivIdx0 + 1)) [⟨.bool, cCan4⟩] rfl
      (by simpa [BitVec.add_zero] using hIv1)
  | some off =>
    rw [hOffEq] at hOff; change (denoteArg vs off).map Arg.val = some oVal at hOff
    cases hdOff : denoteArg vs off <;> rw [hdOff] at hOff
    case none => cases hOff
    case some offA =>
      cases hOff
      have hdOff8 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (tArgShift 8 off) = some offA := by
        let vPre8 := ⟨.bool, cCan4⟩ :: pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vs5
        have hP : ⟨.bool, cCan4⟩ :: vsW = vPre8 ++ vs := by cases ivIsSecond <;> rfl
        have hL : vPre8.length = 8 := by
          dsimp only [vPre8]; rw [List.length_cons, pushTup_length, hVs5Len]
          cases ivIsSecond <;> rfl
        rw [hP, ← hL]; simpa [hdOff] using denoteArg_shiftArgAbove [] vPre8 vs off
      rw [wp_let_op2, hIv1, hdOff8]; change (OpCode.add i64).wp (iv, offA.val, ()) _
      dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pushTup_singleton (t := i64)]
      exact hWithIdx 2 (.var 0) [⟨i64, iv + offA.val⟩, ⟨.bool, cCan4⟩] rfl (denoteArg_var0 _ _)

public theorem unrollPrefixSum4Single_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes G vs)
    {unrollN flsJ0 : Nat} {ts0 : List Ty} {body k out : TFlat rs} {m : Mem 64}
    (hBodyWf : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hKWf : k.wfCheck G (ts0 :: D) = true)
    (hFls : zpJumps 0 (stripJnzFalse body) = flsJ0)
    (hu : unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont out vs ls) m := by
  obtain ⟨_, _, hFls0, ivIsSecond, initArgs, sp, rfl, rfl, hm, rfl⟩ :=
    unrollPrefixSum4Single_elim hu
  rw [hFls0] at hFls; rw [wfCheck_jump_eq, Bool.and_eq_true] at hKWf
  obtain ⟨initA, hInit⟩ := Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hKWf.2)
  have hSpWf := matchPrefixSum4Body_wf body (sym2EnvWf_empty G) hBodyWf hm
  obtain ⟨bndA, hBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.1)
  obtain ⟨bA, hBase⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.2.1)
  obtain ⟨oVal, hOff⟩ : ∃ oVal, offVal2 vs sp.off? = some oVal := by
    cases hO : sp.off? with
    | none => exact ⟨0#64, rfl⟩
    | some off =>
      obtain ⟨oA, hdo⟩ := Option.isSome_iff_exists.mp
        (denoteArg_isSome_of_checkArg hCtxV (hSpWf.2.2 off hO))
      exact ⟨oA.val, by change (denoteArg vs off).map Arg.val = _; rw [hdo]; rfl⟩
  exact mkPrefixSum4Wrapper_wp hInit hBnd hBase hOff hFls hm hwp

/-! ## Section 3: Top-Level `unrollCounted2Single_wp` -/

private theorem tryUnroll2Arms_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes G vs)
    {t0 t1 : Ty} {initArgs : Tup (Arg K) [t0, t1]} {body out : TFlat rs} {u : Nat} {m : Mem 64}
    (hu2 : 2 ≤ u) (hu4 : u ≤ 4)
    (hBodyWf : body.wfCheck (pushTypes [t0, t1] G) ([t0, t1] :: D) = true)
    (hKWf : (TFlat.jump (rs := rs) (ts := [t0, t1]) 0 initArgs).wfCheck G ([t0, t1] :: D) = true)
    (hFls0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hu : tryUnroll2Arms t0 t1 initArgs body u = some out)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[t0, t1]]) (.cons body .nil) (.jump (ts := [t0, t1]) 0 initArgs)) vs ls) m) :
    wp Γ Q X (denote Val Cont out vs ls) m := by
  have hGoPair : ∀ (is32 ivIsSecond isLt : Bool) (tAcc : Ty)
      (args : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
      (bnd : Arg K (.bits (if is32 then 32 else 64))),
      body.wfCheck (pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) G)
        (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: D) = true →
      (TFlat.jump (rs := rs) (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond)
        0 args).wfCheck G (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: D) = true →
      matchCountedBody2 is32 ivIsSecond tAcc #[] body = some (mkBound2 is32 isLt bnd) →
      wp Γ Q X (denote Val Cont
        (.group (sig := [pairSig (if is32 then 32 else 64) tAcc ivIsSecond]) (.cons body .nil)
          (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 0 args)) vs ls) m →
      wp Γ Q X (denote Val Cont
        (mkUnrollWrapper2 (if is32 then 32 else 64) tAcc ivIsSecond isLt args bnd body u) vs ls)
          m := by
    intro is32 ivIsSecond isLt tAcc args bnd hBw' hKw' hm hwp'
    rw [wfCheck_jump_eq, Bool.and_eq_true] at hKw'
    obtain ⟨initA, hInit⟩ :=
      Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hKw'.2)
    have hBndWf := matchCountedBody2_wf body (sym2EnvWf_empty G) hBw' hm
    have hBndCheck : checkArg G (.bits (if is32 then 32 else 64)) bnd = true := by
      cases is32 <;> exact hBndWf.2
    obtain ⟨bndA, hBnd⟩ :=
      Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndCheck)
    exact mkUnrollWrapper2_wp hu2 hu4 hInit hBnd hFls0 hm hwp'
  exact tryUnroll2Arms_elim hu
    (fun args isLt bnd ht hEq hm h => by
      subst ht; cases hEq; exact h ▸ hGoPair true false isLt t1 args bnd hBodyWf hKWf hm hwp)
    (fun args isLt bnd ht hEq hm h => by
      subst ht; cases hEq; exact h ▸ hGoPair false false isLt t1 args bnd hBodyWf hKWf hm hwp)
    (fun args isLt bnd ht hEq hm h => by
      subst ht; cases hEq; exact h ▸ hGoPair true true isLt t0 args bnd hBodyWf hKWf hm hwp)
    (fun args isLt bnd ht hEq hm h => by
      subst ht; cases hEq; exact h ▸ hGoPair false true isLt t0 args bnd hBodyWf hKWf hm hwp)

public theorem unrollCounted2Single_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes G vs)
    {unrollN sz loops jnz flsJ0 : Nat} {hasSt hasInd : Bool}
    {ts0 : List Ty} {body k out : TFlat rs} {m : Mem 64}
    (hBodyWf : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hKWf : k.wfCheck G (ts0 :: D) = true)
    (hFls : zpJumps 0 (stripJnzFalse body) = flsJ0)
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some out)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont out vs ls) m := by
  rcases unrollCounted2Single_elim hu with
    ⟨_, hs⟩ | ⟨_, hp⟩ | ⟨hFls0, hu2, t0, t1, initArgs, rfl, rfl, _, hTry⟩
  · exact unrollScan4Single_wp hCtxV hBodyWf hKWf hFls hs hwp
  · exact unrollPrefixSum4Single_wp hCtxV hBodyWf hKWf hFls hp hwp
  · rw [hFls0] at hFls
    exact tryUnroll2Arms_wp hCtxV hu2 (Nat.min_le_right _ _) hBodyWf hKWf hFls hTry hwp

end ZeroPeelUnroll2
end LeanQbe.T
