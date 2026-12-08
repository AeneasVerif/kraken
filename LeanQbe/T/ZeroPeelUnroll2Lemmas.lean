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
1. `matchPrefixSum4Body_spec`, `mkPrefixSum4Wrapper_wp`, and `unrollPrefixSum4Single_wp`.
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
  | _, .let_ op k, env, la?, hs, _, h => by
    dsimp only [matchPrefixSum4Tail] at h
    split at h
    · exact matchPrefixSum4Tail_fields k _ la? hs h
    · cases h
  | _, .load _ _ k, env, la?, hs, _, h => by
    dsimp only [matchPrefixSum4Tail] at h
    split at h
    · cases h
    · split at h
      · exact matchPrefixSum4Tail_fields k _ (some _) false h
      · cases h
  | _, .store _ _ k, env, la?, hs, _, h => by
    dsimp only [matchPrefixSum4Tail] at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact matchPrefixSum4Tail_fields k _ (some _) true h
        · cases h
      · cases h
  | _, .jump 0 _, _, _, _, _, h => by
    simp only [matchPrefixSum4Tail] at h
    split at h
    · cases h
    · split at h <;> try cases h
      split at h <;> try cases h
      split at h <;> try cases h
      split at h <;> try cases h
      exact ⟨rfl, rfl⟩
  | _, .call _ _ _ _, _, _, _, _, h | _, .jnz _ _ _, _, _, _, _, h
  | _, .jump (_ + 1) _, _, _, _, _, h | _, .ret _, _, _, _, _, h
  | _, .exit _ _, _, _, _, _, h | _, .hlt, _, _, _, _, h
  | _, .group _ _, _, _, _, _, h => by simp [matchPrefixSum4Tail] at h

private theorem matchPrefixSum4Tail_checkTrueArm {ivIsSecond isLt : Bool} {bnd : Arg K i64} :
    ∀ {rs : List Ty} (u : TFlat rs) (e1 e2 : Array Sym2)
      (la? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))) (hs : Bool)
      {sp : PrefixSum4Spec},
      EnvIvSub e1 e2 →
      matchPrefixSum4Tail ivIsSecond e1 la? hs isLt bnd u = some sp →
      checkTrueArm2 false ivIsSecond i32 e2 u = true
  | _, .let_ op k, e1, e2, la?, hs, _, hSub, h => by
    dsimp only [matchPrefixSum4Tail] at h
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only [checkTrueArm2]; rw [hp, Bool.true_and]
      exact matchPrefixSum4Tail_checkTrueArm k _ _ la? hs (evalSym2Op_ivSub hSub op) h
  | _, .load _ _ k, e1, e2, la?, hs, _, hSub, h => by
    dsimp only [matchPrefixSum4Tail] at h
    split at h
    · cases h
    · split at h
      · next b d o _ =>
        exact matchPrefixSum4Tail_checkTrueArm k _ _ (some (b, d, o)) false
          (envIvSub_push_other hSub (.loadedU32 b d o) trivial) h
      · cases h
  | _, .store _ _ k, e1, e2, la?, hs, _, hSub, h => by
    dsimp only [matchPrefixSum4Tail] at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact matchPrefixSum4Tail_checkTrueArm k e1 e2 (some _) true hSub h
        · cases h
      · cases h
  | _, .jump 0 args, e1, e2, _, _, _, hSub, h => by
    simp only [matchPrefixSum4Tail] at h
    split at h
    · cases h
    · split at h
      · next hTs =>
        subst hTs; simp only [checkTrueArm2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        split at h
        · next hInc => exact matchInc1Sym2_of_sub (argToSym2_ivSub hSub _).1 hInc
        · cases h
      · cases h
  | _, .call _ _ _ _, _, _, _, _, _, _, h | _, .jnz _ _ _, _, _, _, _, _, _, h
  | _, .jump (_ + 1) _, _, _, _, _, _, _, h | _, .ret _, _, _, _, _, _, _, h
  | _, .exit _ _, _, _, _, _, _, _, h | _, .hlt, _, _, _, _, _, _, h
  | _, .group _ _, _, _, _, _, _, _, h => by simp [matchPrefixSum4Tail] at h

private theorem matchPrefixSum4Body_checkTrueArm {ivIsSecond : Bool} :
    ∀ {rs : List Ty} (body : TFlat rs) (e1 e2 : Array Sym2) {sp : PrefixSum4Spec},
      EnvIvSub e1 e2 →
      matchPrefixSum4Body ivIsSecond e1 body = some sp →
      checkTrueArm2 false ivIsSecond i32 e2 (stripJnzTrue body) = true
  | _, .let_ op k, e1, e2, _, hSub, h => by
    dsimp only [matchPrefixSum4Body] at h
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only [stripJnzTrue, checkTrueArm2]; rw [hp, Bool.true_and]
      exact matchPrefixSum4Body_checkTrueArm k _ _ (evalSym2Op_ivSub hSub op) h
  | _, .jnz c t _, e1, e2, _, hSub, h => by
    dsimp only [matchPrefixSum4Body] at h
    split at h
    · dsimp only [stripJnzTrue]
      exact matchPrefixSum4Tail_checkTrueArm t e1 e2 none false hSub h
    · cases h
  | _, .load _ _ _, _, _, _, _, h | _, .store _ _ _, _, _, _, _, h
  | _, .call _ _ _ _, _, _, _, _, h | _, .jump _ _, _, _, _, _, h
  | _, .ret _, _, _, _, _, h | _, .exit _ _, _, _, _, _, h
  | _, .hlt, _, _, _, _, h | _, .group _ _, _, _, _, _, h => by
    simp [matchPrefixSum4Body] at h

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
  | .let_ op k, env, vsLocal, la?, hasStored, mCur, sp, hEnv, hM0, hMS, hm, hwp => by
    dsimp only [matchPrefixSum4Tail] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        exact matchPrefixSum4Tail_spec k hm' hM0 hMS hm hP
  | .load t a k, env, vsLocal, la?, hasStored, mCur, sp, hEnv, hM0, hMS, hm, hwp => by
    dsimp only [matchPrefixSum4Tail] at hm
    cases hBad : (la?.isSome || hasStored || t != i32) with
    | true => rw [hBad] at hm; cases hm
    | false =>
      rw [hBad] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have hParts : la?.isSome = false ∧ hasStored = false ∧ t = i32 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBad
        exact ⟨hBad.1.1, hBad.1.2, hBad.2⟩
      obtain ⟨_, hHSF, htEq⟩ := hParts
      subst htEq
      have hmEq : mCur = m0 := hM0 hHSF
      subst hmEq
      cases hAddr : matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) with
      | none => rw [hAddr] at hm; cases hm
      | some bdo =>
        rcases bdo with ⟨bArg, disp, o?⟩; rw [hAddr] at hm
        rw [denote_load_eq] at hwp
        cases hda : denoteArg _ a with
        | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
        | some addrA =>
          rw [hda] at hwp; dsimp only [wp] at hwp
          obtain ⟨v, hlv, hk⟩ := hwp
          obtain ⟨bA, oVal, hdb, hdo, hAddrEq⟩ :=
            matchAddrU32_correct (argToSym2_correct hEnv a hda) hAddr
          have hRel : Sym2Rel vsOuter mCur false i32 iVal accVal
              (.loadedU32 bArg disp o?) ⟨i32, v⟩ :=
            ⟨bA, oVal, v, hdb, hdo, by rw [hAddrEq]; exact hlv, rfl⟩
          exact matchPrefixSum4Tail_spec k (sym2EnvMatch_push1 hEnv hRel)
            (fun _ => rfl) (fun h => by cases h) hm hk
  | .store (t := t) v a k, env, vsLocal, la?, hasStored, mCur, sp, hEnv, hM0, hMS, hm, hwp => by
    dsimp only [matchPrefixSum4Tail] at hm
    cases hBad : (hasStored || t != i32) with
    | true => rw [hBad] at hm; cases hm
    | false =>
      rw [hBad] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have hParts : hasStored = false ∧ t = i32 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBad; exact hBad
      obtain ⟨hHSF, htEq⟩ := hParts; subst htEq
      have hmEq : mCur = m0 := hM0 hHSF; subst hmEq
      cases la? with
      | none => simp at hm
      | some lAddr =>
        cases hvS : argToSym2 false ivIsSecond i32 env v with
        | acc =>
          cases hAddr : matchAddrU32 false (argToSym2 false ivIsSecond i32 env a) with
          | none => simp [hvS, hAddr] at hm
          | some sAddr =>
            simp only [hvS, hAddr] at hm
            cases hEqA : (sAddr == lAddr) with
            | false => rw [hEqA] at hm; simp at hm
            | true =>
              rw [hEqA] at hm; simp only [↓reduceIte] at hm
              have hsEq : sAddr = lAddr := beq_iff_eq.mp hEqA
              rcases sAddr with ⟨bArg, disp, o?⟩
              subst hsEq
              rw [denote_store_eq] at hwp
              cases hdv : denoteArg _ v with
              | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
              | some vA =>
                cases hda : denoteArg _ a with
                | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
                | some aA =>
                  rw [hdv, hda] at hwp; dsimp only [wp] at hwp
                  have hvRel := argToSym2_correct hEnv v hdv; rw [hvS] at hvRel
                  have hvEq : vA.val = accVal := sigma_val_eq hvRel
                  obtain ⟨bA, oVal, hdb, hdo, hAddrEq⟩ :=
                    matchAddrU32_correct (argToSym2_correct hEnv a hda) hAddr
                  have hSw : iVal.setWidth 64 = iVal := rfl
                  rw [hSw] at hAddrEq
                  rw [← hAddrEq, hvEq] at hwp
                  exact matchPrefixSum4Tail_spec k hEnv (fun h => by cases h)
                    (fun _ => ⟨bArg, disp, o?, bA, oVal, rfl, hdb, hdo, hwp.1, rfl⟩) hm hwp.2
        | _ => simp [hvS] at hm
  | .jump (ts := ts) 0 args, env, vsLocal, la?, hasStored, mCur, sp, hEnv, _, hMS, hm, hwp => by
    simp only [matchPrefixSum4Tail] at hm
    cases hasStored with
    | false => simp at hm
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hTs : ts = pairSig 64 i32 ivIsSecond
      · subst hTs; rw [dite_eq_left rfl] at hm
        cases hInc : matchInc1Sym2 false (argToSym2 false ivIsSecond i32 env
            (getPairIv 64 i32 ivIsSecond args)) with
        | false => rw [hInc] at hm; cases hm
        | true =>
          rw [hInc] at hm; simp only [↓reduceIte] at hm
          rw [denote_jump_eq, lookupL_0] at hwp
          cases hda : denoteArgs _ args with
          | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
          | some vArgs =>
            rw [hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
            obtain ⟨ivA, hdIv, hIvEq⟩ := denoteArg_getPairIv_val 64 i32 ivIsSecond hda
            have hStep := matchInc1Sym2_correct (argToSym2_correct hEnv _ hdIv) hInc
            rw [hIvEq] at hStep
            let accArg : Arg K i32 := match ivIsSecond, args with
              | false, (_, a, ()) => a | true, (a, _, ()) => a
            have hdAcc : ∃ accA : Arg Val i32,
                denoteArg (vsLocal ++ pushTup (mkPairVal 64 i32 ivIsSecond iVal accVal) vsOuter)
                  accArg = some accA ∧
                accA.val = getPairAccVal 64 i32 ivIsSecond (vals vArgs) := by
              cases ivIsSecond with
              | false =>
                rcases args with ⟨a0, a1, u⟩; cases u
                rw [denoteArgs_pair_eq] at hda
                cases h0 : denoteArg _ a0 with
                | none => rw [h0] at hda; cases hda
                | some v0 =>
                  rw [h0] at hda
                  cases h1 : denoteArg _ a1 with
                  | none => rw [h1] at hda; cases hda
                  | some v1 => rw [h1] at hda; cases hda; exact ⟨v1, rfl, rfl⟩
              | true =>
                rcases args with ⟨a0, a1, u⟩; cases u
                rw [denoteArgs_pair_eq] at hda
                cases h0 : denoteArg _ a0 with
                | none => rw [h0] at hda; cases hda
                | some v0 =>
                  rw [h0] at hda
                  cases h1 : denoteArg _ a1 with
                  | none => rw [h1] at hda; cases hda
                  | some v1 => rw [h1] at hda; cases hda; exact ⟨v0, rfl, rfl⟩
            obtain ⟨accA, hdaAcc, hAccEq⟩ := hdAcc
            have hAccRel := argToSym2_correct hEnv accArg hdaAcc
            obtain ⟨bArgS, dispS, o?S, bAS, oValS, hLaEq, hdbS, hdoS, hStOk, hmCurEq⟩ := hMS rfl
            rw [hLaEq] at hm
            have hMatchEq : (match (some (bArgS, dispS,
              o?S) : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))),
                argToSym2 false ivIsSecond i32 env accArg with
                | some (b0, d0, o0), .accAddLoadedU32 b1 d1 o1 =>
                  if ((b0, d0, o0) == (b1, d1, o1)) then
                    some (PrefixSum4Spec.mk isLt bnd b0 d0 o0) else none
                | _, _ => none) = some sp := by
              cases ivIsSecond <;> · (rcases args with ⟨a0, a1, u⟩; cases u; exact hm)
            cases hSym : argToSym2 false ivIsSecond i32 env accArg with
            | accAddLoadedU32 b1 d1 o1 =>
              rw [hSym] at hMatchEq hAccRel; dsimp only at hMatchEq
              cases hEqT : ((bArgS, dispS, o?S) == (b1, d1, o1)) with
              | false => rw [hEqT] at hMatchEq; simp at hMatchEq
              | true =>
                rw [hEqT] at hMatchEq; simp only [↓reduceIte, Option.some.injEq] at hMatchEq
                subst hMatchEq
                have hTupleEq : (bArgS, dispS, o?S) = (b1, d1, o1) := beq_iff_eq.mp hEqT
                obtain ⟨rfl, rfl, rfl⟩ := hTupleEq
                obtain ⟨acc32, bA1, oVal1, v, hAcc32, hdb1, hdo1, hld1, hvEq⟩ := hAccRel
                rw [hdbS] at hdb1; cases hdb1
                rw [hdoS] at hdo1; cases hdo1
                have hA32 : accVal = acc32 := sigma_val_eq hAcc32
                have hValEq : accA.val = accVal + v := by rw [hA32]; exact sigma_val_eq hvEq
                have hSw : iVal.setWidth 64 = iVal := rfl
                rw [hSw] at hld1
                refine ⟨bAS, oValS, v, hdbS, hdoS, hld1, hStOk, ?_⟩
                have hEta := mkPairVal_eta 64 i32 ivIsSecond (vals vArgs)
                rw [← hEta, hStep, ← hAccEq, hValEq, hmCurEq] at hwp
                exact hwp
            | _ => rw [hSym] at hMatchEq; cases hMatchEq
      · rw [dite_eq_right hTs] at hm; cases hm
  | .call _ _ _ _, _, _, _, _, _, _, _, _, _, hm, _ | .jnz _ _ _, _, _, _, _, _, _, _, _, _, hm, _
  | .jump (_ + 1) _, _, _, _, _, _, _, _, _, _, hm, _ | .ret _, _, _, _, _, _, _, _, _, _, hm, _
  | .exit _ _, _, _, _, _, _, _, _, _, _, hm, _ | .hlt, _, _, _, _, _, _, _, _, _, hm, _
  | .group _ _, _, _, _, _, _, _, _, _, _, hm, _ => by
    simp [matchPrefixSum4Tail] at hm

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
  | .let_ op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchPrefixSum4Body] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        exact matchPrefixSum4Body_step hBnd hCmp k hm' hm hP
  | .jnz c t _, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchPrefixSum4Body] at hm
    cases hc : argToSym2 false ivIsSecond i32 env c with
    | cmpU64 isLt bnd =>
      rw [hc] at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchPrefixSum4Tail_fields t env none false hm
      rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cV =>
        rw [hdc] at hwp; dsimp only [wp] at hwp
        have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
        obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
        rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
        have hcTrue : cV.val = true := by
          have hC := sigma_val_eq hEqC
          have hSw : iVal.setWidth 64 = iVal := rfl
          rw [hSw] at hC; rw [hC, ← hLtEq]
          cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt] at hCmp ⊢ <;> exact hCmp
        exact matchPrefixSum4Tail_spec t hEnv (fun _ => rfl) (fun h => by cases h) hm (hwp.1 hcTrue)
    | _ => rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    simp [matchPrefixSum4Body] at hm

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
  | .let_ op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchPrefixSum4Body] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm; dsimp only [stripJnzTrue]
      rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_of_matchPrefixSum4 hBnd hCmp k hm' hm hP
  | .jnz c t _, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchPrefixSum4Body] at hm
    cases hc : argToSym2 false ivIsSecond i32 env c with
    | cmpU64 isLt bnd =>
      rw [hc] at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchPrefixSum4Tail_fields t env none false hm
      dsimp only [stripJnzTrue]; rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cV =>
        rw [hdc] at hwp; dsimp only [wp] at hwp
        have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
        obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
        rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
        have hcTrue : cV.val = true := by
          have hC := sigma_val_eq hEqC
          have hSw : iVal.setWidth 64 = iVal := rfl
          rw [hSw] at hC; rw [hC, ← hLtEq]
          cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt] at hCmp ⊢ <;> exact hCmp
        exact hwp.1 hcTrue
    | _ => rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    simp [matchPrefixSum4Body] at hm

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
  | .let_ op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchPrefixSum4Body] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm; dsimp only [stripJnzFalse]
      rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_of_matchPrefixSum4 hBnd hNotCmp k hm' hm hP
  | .jnz c t _, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchPrefixSum4Body] at hm
    cases hc : argToSym2 false ivIsSecond i32 env c with
    | cmpU64 isLt bnd =>
      rw [hc] at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchPrefixSum4Tail_fields t env none false hm
      dsimp only [stripJnzFalse]; rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cV =>
        rw [hdc] at hwp; dsimp only [wp] at hwp
        have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
        obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
        rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
        have hcFalse : cV.val = false := by
          have hC := sigma_val_eq hEqC
          have hSw : iVal.setWidth 64 = iVal := rfl
          rw [hSw] at hC; rw [hC, ← hLtEq]
          cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt] at hNotCmp ⊢ <;> exact hNotCmp
        exact hwp.2 hcFalse
    | _ => rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    simp [matchPrefixSum4Body] at hm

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
    (hst2 : storeOk (storeMem (storeMem m' i32 ptr0 acc) i32 (ptr0 + 4#64) (acc + v0)) i32 (ptr0 +
      8#64))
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
  let acc1 := acc + v0
  let acc2 := acc1 + v1
  let acc3 := acc2 + v2
  let acc4 := acc3 + v3
  dsimp only [mkPrefixSum4Core]
  rw [denote_load_eq]
  have hdP0 : denoteArg (vsCore ++ vsW) (.var 0) = some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append (vsPre := []) (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0]; dsimp only [wp]; refine ⟨v0, hld0, ?_⟩
  rw [wp_let_op2]
  have hdP0_1 : denoteArg (⟨i32,
    v0⟩ :: (vsCore ++ vsW)) (.var 1) = some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append (vsPre := [⟨i32, v0⟩]) (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0_1]; change (OpCode.add i64).wp (ptr0, 4#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v1, hld1, ?_⟩
  rw [wp_let_op2]
  have hdP0_3 : denoteArg (⟨i32, v1⟩ :: ⟨i64, ptr0 + 4#64⟩ :: ⟨i32, v0⟩ :: (vsCore ++ vsW))
      (.var 3) = some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append
      (vsPre := [⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]) (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0_3]; change (OpCode.add i64).wp (ptr0, 8#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v2, hld2, ?_⟩
  rw [wp_let_op2]
  have hdP0_5 : denoteArg (⟨i32, v2⟩ :: ⟨i64, ptr0 + 8#64⟩ :: ⟨i32, v1⟩ ::
      ⟨i64, ptr0 + 4#64⟩ :: ⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 5) =
      some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append
      (vsPre := [⟨i32, v2⟩, ⟨i64, ptr0 + 8#64⟩, ⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩])
      (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0_5]; change (OpCode.add i64).wp (ptr0, 12#64, ()) _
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
  have hdV0 : denoteArg (vs7 ++ (vsCore ++ vsW)) (.var 6) = some (.var (t := i32) v0) := by
    simp only [vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  change wp Γ Q X (denote Val Cont (.let_ (op2 (.add i32) (.var (d2 + 7 + accIdx0)) (.var 6)) _)
    (vs7 ++ (vsCore ++ vsW)) _) m'
  rw [wp_let_op2, hdAcc7, hdV0]
  change (OpCode.add i32).wp (acc, v0, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32)]
  rw [wp_let_op2, denoteArg_var0]
  have hdV1 : denoteArg (⟨i32, acc1⟩ :: (vs7 ++ (vsCore ++ vsW))) (.var 5) =
      some (.var (t := i32) v1) := by
    simp only [vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  rw [hdV1]; change (OpCode.add i32).wp (acc1, v1, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32)]
  rw [wp_let_op2, denoteArg_var0]
  have hdV2 : denoteArg (⟨i32, acc2⟩ :: ⟨i32, acc1⟩ :: (vs7 ++ (vsCore ++ vsW))) (.var 4) =
      some (.var (t := i32) v2) := by
    simp only [vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  rw [hdV2]; change (OpCode.add i32).wp (acc2, v2, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32)]
  rw [wp_let_op2, denoteArg_var0]
  have hdV3 : denoteArg (⟨i32, acc3⟩ :: ⟨i32, acc2⟩ :: ⟨i32, acc1⟩ :: (vs7 ++ (vsCore ++ vsW)))
      (.var 3) = some (.var (t := i32) v3) := by
    simp only [vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  rw [hdV3]; change (OpCode.add i32).wp (acc3, v3, ()) _
  dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [pushTup_singleton (t := i32)]
  let vs11 : List ((t : Ty) × Val t) :=
    [⟨i32, acc4⟩, ⟨i32, acc3⟩, ⟨i32, acc2⟩, ⟨i32, acc1⟩] ++ vs7
  have hdAcc11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var (d2 + 11 + accIdx0)) =
      some (.var (t := i32) acc) := by
    have hBase := denoteArg_pairAccIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
      (vs11 ++ vsCore) vsAll iv acc
    have hLen : (vs11 ++ vsCore).length = d2 + 11 := by simp [vs11, vs7, hLenC]
    have hIdx : pairAccIdx (vs11 ++ vsCore).length ivIsSecond = d2 + 11 + accIdx0 := by
      cases ivIsSecond <;> simp [pairAccIdx, accIdx0, hLen]
    rw [hIdx] at hBase; simpa [vs11, vs7, vsW, List.append_assoc] using hBase
  have hdPtr0_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 11) =
      some (.var (t := i64) ptr0) := by
    simpa [vs11, vs7, List.append_assoc] using
      denoteArg_var_append (vsPre := vs11) (vsMid := vsCore) (vsRest := vsW) hHeadC
  have hdAcc1_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 3) = some (.var (t := i32) acc1) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  have hdPtr1_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 9) = some (.var (t := i64) (ptr0 +
    4#64)) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  have hdAcc2_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 2) = some (.var (t := i32) acc2) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  have hdPtr2_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 7) = some (.var (t := i64) (ptr0 +
    8#64)) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  have hdAcc3_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 1) = some (.var (t := i32) acc3) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  have hdPtr3_11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var 5) = some (.var (t := i64) (ptr0 +
    12#64)) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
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
  rw [denote_store_eq, hdAcc1_11, hdPtr1_11]; dsimp only [wp]; refine ⟨hst1, ?_⟩
  rw [denote_store_eq, hdAcc2_11, hdPtr2_11]; dsimp only [wp]; refine ⟨hst2, ?_⟩
  rw [denote_store_eq, hdAcc3_11, hdPtr3_11]; dsimp only [wp]; refine ⟨hst3, ?_⟩
  rw [wp_let_op2]
  have hdIv11 : denoteArg (vs11 ++ (vsCore ++ vsW)) (.var (d2 + 11 + ivIdx0)) =
      some (.var (t := i64) iv) := by
    have hBase := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
      (vs11 ++ vsCore) vsAll iv acc
    have hLen : (vs11 ++ vsCore).length = d2 + 11 := by simp [vs11, vs7, hLenC]
    have hIdx : pairIvIdx (vs11 ++ vsCore).length ivIsSecond = d2 + 11 + ivIdx0 := by
      cases ivIsSecond <;> simp [pairIvIdx, ivIdx0, hLen]
    rw [hIdx] at hBase; simpa [vs11, vs7, vsW, List.append_assoc] using hBase
  rw [hdIv11]; change (OpCode.add i64).wp (iv, 4#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_jump_eq, lookupL_0]
  have hdAcc4 : denoteArg (⟨i64, iv + 4#64⟩ :: (vs11 ++ (vsCore ++ vsW))) (.var 1) =
      some (.var (t := i32) acc4) := by
    simp only [vs11, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?];
      rw [castTy_self]
  obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 64 i32 ivIsSecond
    (show denoteArg (⟨i64, iv + 4#64⟩ :: (vs11 ++ (vsCore ++ vsW))) (.var 0) =
      some (.var (t := i64) (iv + 4#64)) from denoteArg_var0 _ _)
    hdAcc4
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
  let hM64 : (Ty.bits 64).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if sp.isLt then .ult else .ule
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  dsimp only [mkPrefixSum4Wrapper]
  refine mkDoWhileTail2_wp (is32 := false) hInit hBnd hFlsJ0
    (matchPrefixSum4Body_checkTrueArm body #[] #[] envIvSub_empty hm)
    (fun J iv acc m' hc h => stripJnzTrue_of_matchPrefixSum4 (m0 :=
      m') hBnd hc body sym2EnvMatch_empty hm h)
    (fun J iv acc m' hnc h => stripJnzFalse_of_matchPrefixSum4 (m0 :=
      m') hBnd hnc body sym2EnvMatch_empty hm h)
    hwp ?_
  intro JLoop JDoWhile JExit hJInit hLoopStep hExitOk hDwOk
  obtain ⟨initIvA, hdInitIv, hInitIvEq⟩ := denoteArg_getPairIv_val 64 i32 ivIsSecond hInit
  have hw64 : (64 : Nat) = 32 ∨ (64 : Nat) = 64 := Or.inr rfl
  have hShiftPre : ∀ (vsPre : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) {aV : Arg Val t},
      denoteArg vs a = some aV → denoteArg (vsPre ++ vs) (tArgShift vsPre.length a) = some aV :=
    fun vsPre _ a _ ha => by simpa [ha] using denoteArg_shiftArgAbove [] vsPre vs a
  have hShiftInit : ∀ (vsPre : List ((t : Ty) × Val t)),
      denoteArgs (vsPre ++ vs) (shiftTupAbove 0 vsPre.length initArgs) = some initA :=
    fun vsPre => by simpa [hInit] using denoteArgs_shiftTupAbove [] vsPre vs initArgs
  rw [wp_let_op2, hdInitIv, hBnd]
  refine liftOp_cmp_args_wp hw64 (o := cmpOp) (a := initIvA) (b := bndA) ?_
  rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
  let cInit : Bool := cmpOp.evalBits initIvA.val bndA.val
  constructor
  · intro hInitTrue
    change cmpOp.evalBits initIvA.val bndA.val = true at hInitTrue
    have hInitOk : cmpBoundOk2 64 sp.isLt initIvA.val bndA.val := by
      dsimp only [cmpOp] at hInitTrue
      cases hLt : sp.isLt <;>
        simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
          BitVec.le_def]
          at hInitTrue ⊢ <;> omega
    have hInitLe : initIvA.val ≤ bndA.val := by
      cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt, BitVec.le_def,
        BitVec.lt_def] at hInitOk ⊢ <;> omega
    have hBnd1 : denoteArg (⟨.bool, cInit⟩ :: vs) (tArgShift 1 sp.bound) = some bndA :=
      hShiftPre [⟨.bool, cInit⟩] sp.bound hBnd
    have hInitIv1 : denoteArg (⟨.bool,
      cInit⟩ :: vs) (tArgShift 1 (getPairIv 64 i32 ivIsSecond initArgs)) =
        some initIvA := hShiftPre [⟨.bool, cInit⟩] _ hdInitIv
    rw [wp_let_op2, hBnd1, hInitIv1]
    refine liftOp_sub_args_wp hw64 (a := bndA) (b := initIvA) ?_
    rw [pushTup_singleton (t := i64), wp_let_op2, denoteArg_var0]
    have hImm4 : denoteArg (⟨i64, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
        (.imm 4#64 : Arg K i64) = some (.imm 4#64) := rfl
    rw [hImm4]
    refine liftOp_cmp_args_wp hw64 (o := .uge)
      (a := (.var (bndA.val - initIvA.val) : Arg Val i64)) (b := (.imm 4#64 : Arg Val i64)) ?_
    rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
    let cGe4 : Bool := CmpOp.uge.evalBits
      (Arg.var (t := i64) (bndA.val - initIvA.val)).val (Arg.imm (t := i64) 4#64).val
    let vs3 : List ((t : Ty) × Val t) := [⟨.bool, cGe4⟩, ⟨i64, bndA.val - initIvA.val⟩, ⟨.bool,
      cInit⟩]
    constructor
    · intro hGe4
      have huW : (4 : Nat) < 2 ^ 64 := by decide
      have hRemGe : 4 ≤ (bndA.val - initIvA.val).toNat := by
        change CmpOp.uge.evalBits (bndA.val - initIvA.val) 4#64 = true at hGe4
        simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at hGe4
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW] at hGe4; exact hGe4
      have hSubNat : (bndA.val - initIvA.val).toNat = bndA.val.toNat - initIvA.val.toNat :=
        BitVec.toNat_sub_of_le hInitLe
      have huBnd : 4 ≤ bndA.val.toNat := by omega
      have hBnd3 : denoteArg (⟨.bool, cGe4⟩ :: ⟨i64, bndA.val - initIvA.val⟩ :: ⟨.bool,
        cInit⟩ :: vs)
          (tArgShift 3 sp.bound) = some bndA := hShiftPre vs3 sp.bound hBnd
      have hImm4' : denoteArg (⟨.bool, cGe4⟩ :: ⟨i64, bndA.val - initIvA.val⟩ :: ⟨.bool,
        cInit⟩ :: vs)
          (.imm 4#64 : Arg K i64) = some (.imm 4#64) := rfl
      rw [wp_let_op2, hBnd3, hImm4']
      refine liftOp_sub_args_wp hw64 (a := bndA) (b := (.imm 4#64 : Arg Val i64)) ?_
      rw [pushTup_singleton (t := i64)]
      let lim : BitVec 64 := bndA.val - (Arg.imm (t := i64) 4#64).val
      let vs4 : List ((t : Ty) × Val t) := ⟨i64, lim⟩ :: vs3
      have hBase4 : denoteArg (⟨i64, lim⟩ :: ⟨.bool, cGe4⟩ :: ⟨i64, bndA.val - initIvA.val⟩ ::
          ⟨.bool, cInit⟩ :: vs) (tArgShift 4 sp.baseArg) = some bA := hShiftPre vs4 sp.baseArg hBase
      have hDisp4 : denoteArg (⟨i64, lim⟩ :: ⟨.bool, cGe4⟩ :: ⟨i64, bndA.val - initIvA.val⟩ ::
          ⟨.bool, cInit⟩ :: vs) (.imm sp.baseDisp : Arg K i64) = some (.imm sp.baseDisp) := rfl
      rw [wp_let_op2, hBase4, hDisp4]
      change (OpCode.add i64).wp (bA.val, sp.baseDisp, ()) _
      dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
      let basePtr : BitVec 64 := bA.val + sp.baseDisp
      let vs5 : List ((t : Ty) × Val t) := ⟨i64, basePtr⟩ :: vs4
      let vsAll := vs5 ++ vs
      let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
      have hG5 := ctx_diagV_of_vs (vs := vsAll); have hD2 := ctx_monoD_of_ls (ls := ls2)
      have hRelV5 := ctxRel_refl_vs (vs := vsAll); have hRelL2 := ctxRel_refl_ls (ls := ls2)
      rw [denote_group_eq]
      let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
        .let_ (op2 (.shl i64) idxVar (.imm 2#64))
          (.let_ (op2 (.add i64) (.var (d1 + 3)) (.var 0))
            (mkPrefixSum4Core ivIsSecond (d1 + 2)))
      let wideBody : TFlat rs :=
        match sp.off? with
        | none => withIdx 1 (.var (ivIdx0 + 1))
        | some off =>
          .let_ (op2 (.add i64) (.var (ivIdx0 + 1)) (tArgShift 8 off))
            (withIdx 2 (.var 0))
      let wb : TFlat rs :=
        .let_ (op2 (.cmp .ule i64 .bool hM64) (.var ivIdx0) (.var 3))
          (.jnz (.var 0) wideBody
            (.let_ (op2 (.cmp cmpOp i64 .bool hM64) (.var (ivIdx0 + 1)) (tArgShift 8 sp.bound))
              (.jnz (.var 0)
                (.jump (ts := sig) 1
                  (mkPairTup 64 i32 ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2))))
                (.jump (ts := sig) 2
                  (mkPairTup 64 i32 ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2)))))))
      let wbBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
        denoteB Val Cont (.cons (ts := sig) wb .nil) vsAll (pushTup Js ls2)
      have hWfWb (Js₁ Js₂ : Tup Cont [sig]) :=
        denoteB_wf (.cons (ts := sig) wb .nil) hRelV5 (ctxRel_pushTup Js₁ Js₂ hRelL2)
      change wp Γ Q X (Expr.group wbBodies (fun Js =>
        denote Val Cont (.jump (ts :=
          sig) 0 (shiftTupAbove 0 5 initArgs)) vsAll (pushTup Js ls2))) m
      rw [wp_group_iff hG5 hD2 hWfWb (fun Js₁ Js₂ =>
        denote_wf (.jump (ts :=
          sig) 0 (shiftTupAbove 0 5 initArgs)) hRelV5 (ctxRel_pushTup Js₁ Js₂ hRelL2))]
      let JWide : Cont sig := (lfp Γ Q X wbBodies).fst
      have hPushW : pushTup (lfp Γ Q X wbBodies) ls2 = ⟨sig, JWide⟩ :: ls2 := by
        cases hEq : lfp Γ Q X wbBodies with
        | mk jw u' => cases u'; dsimp only [JWide]; rw [hEq]; rfl
      have hInit5 : denoteArgs vsAll (shiftTupAbove 0 5 initArgs) = some initA := hShiftInit vs5
      rw [hPushW, denote_jump_eq, lookupL_0, hInit5]; dsimp only; rw [wp_jump]
      have hWideInd : ∀ (remN : Nat) (iv : BitVec 64) (acc : BitVec 32) (m' : Mem 64),
          iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
          JLoop (mkPairVal 64 i32 ivIsSecond iv acc) m' →
          JWide (mkPairVal 64 i32 ivIsSecond iv acc) m' := by
        intro remN
        refine Nat.strongRecOn (motive := fun remN =>
          ∀ (iv : BitVec 64) (acc : BitVec 32) (m' : Mem 64),
            iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
            JLoop (mkPairVal 64 i32 ivIsSecond iv acc) m' →
            JWide (mkPairVal 64 i32 ivIsSecond iv acc) m') remN fun remN ih => by
          intro iv acc m' hLeN hRemEq hJL
          have hClW := (closed_iff Γ Q X (wbBodies (lfp Γ Q X wbBodies)) (lfp Γ Q X wbBodies)).mp
            (lfp_closed hG5 hD2 hWfWb) .here (mkPairVal 64 i32 ivIsSecond iv acc) m'
          apply hClW
          dsimp only [wbBodies]; rw [denoteB_cons_eq, hPushW]
          change wp Γ Q X (denote Val Cont wb (pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vsAll)
            (⟨sig, JWide⟩ :: ls2)) m'
          dsimp only [wb]
          let vsW := pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vsAll
          rw [wp_let_op2]
          have hdIvW : denoteArg vsW (.var ivIdx0) = some (.var (t := i64) iv) :=
            denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond) [] vsAll iv acc
          have hdLimW : denoteArg vsW (.var 3) = some (.var (t := i64) lim) := by
            cases ivIsSecond with
            | false =>
              have hP : vsW = ⟨i32, acc⟩ :: ⟨i64, iv⟩ :: ⟨i64, basePtr⟩ :: ⟨i64,
                lim⟩ :: (vs3 ++ vs) := rfl
              rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            | true =>
              have hP : vsW = ⟨i64, iv⟩ :: ⟨i32, acc⟩ :: ⟨i64, basePtr⟩ :: ⟨i64,
                lim⟩ :: (vs3 ++ vs) := rfl
              rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
          rw [hdIvW, hdLimW]
          refine liftOp_cmp_args_wp hw64 (o := .ule)
            (a := (.var iv : Arg Val i64)) (b := (.var lim : Arg Val i64)) ?_
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
          let cCan4 : Bool := CmpOp.ule.evalBits
            (Arg.var (t := i64) iv).val (Arg.var (t := i64) lim).val
          have hcCan4 : cCan4 = decide (iv.toNat + 4 ≤ bndA.val.toNat) :=
            ule_sub_iff_nat huW huBnd hLeN
          constructor
          · intro hCan4
            have hSum : iv.toNat + 4 ≤ bndA.val.toNat := by
              have h1 : decide (iv.toNat + 4 ≤ bndA.val.toNat) = true := by
                rw [← hcCan4]; exact hCan4
              simpa using h1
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
                cases sp.isLt <;> simp [BitVec.lt_def, BitVec.le_def, hkNat] <;> omega
              obtain ⟨bA', oVal', v, hdb', hdo', hld', hst', hJN⟩ :=
                matchPrefixSum4Body_step hBnd hCmpK body sym2EnvMatch_empty hm (hLoopStep _ mK hJK)
              rw [hBase] at hdb'; cases hdb'
              rw [hOff] at hdo'; cases hdo'
              have hAddrK := scanElemAddr_step64 bA.val sp.baseDisp oVal iv k hk
              have hSw1 : (iv + BitVec.ofNat 64 k).setWidth 64 = iv + BitVec.ofNat 64 k := rfl
              have hSw2 : iv.setWidth 64 = iv := rfl
              rw [hSw1, hSw2] at hAddrK
              rw [hAddrK] at hld' hst' hJN
              have hAdd1 : iv + BitVec.ofNat 64 k + 1#64 = iv + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              rw [hAdd1] at hJN
              exact ⟨v, hld', hst', hJN⟩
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
              have h := loadVal_storeMem_u32_disjoint m' ptr0 (d1 := 1) (d2 :=
                0) (by omega) (by omega) (by omega) acc
              rw [← h]; exact hld1
            have hld2' : loadVal m' i32 (ptr0 + 8#64) = some v2 := by
              have hA := loadVal_storeMem_u32_disjoint m1 ptr0 (d1 := 2) (d2 :=
                1) (by omega) (by omega) (by omega) acc1
              have hB := loadVal_storeMem_u32_disjoint m' ptr0 (d1 := 2) (d2 :=
                0) (by omega) (by omega) (by omega) acc
              rw [← hB, ← hA]; exact hld2
            have hld3' : loadVal m' i32 (ptr0 + 12#64) = some v3 := by
              have hA := loadVal_storeMem_u32_disjoint m2 ptr0 (d1 := 3) (d2 :=
                2) (by omega) (by omega) (by omega) acc2
              have hB := loadVal_storeMem_u32_disjoint m1 ptr0 (d1 := 3) (d2 :=
                1) (by omega) (by omega) (by omega) acc1
              have hC := loadVal_storeMem_u32_disjoint m' ptr0 (d1 := 3) (d2 :=
                0) (by omega) (by omega) (by omega) acc
              rw [← hC, ← hB, ← hA]; exact hld3
            have hst0' : storeOk m' i32 ptr0 := by simpa [BitVec.add_zero] using hst0
            have hm1Eq : storeMem m' i32 ptr0 acc = m1 := by simp [m1, BitVec.add_zero]
            have hIv4Nat : (iv + 4#64).toNat = iv.toNat + 4 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW,
                Nat.mod_eq_of_lt (by omega)]
            have hWithIdx : ∀ (d1 : Nat) (idxVar : Arg K i64) (vsIdx : List ((t : Ty) × Val t)),
                vsIdx.length = d1 →
                denoteArg (vsIdx ++ vsW) idxVar = some (.var (t := i64) (iv + oVal)) →
                wp Γ Q X (denote Val Cont (withIdx d1 idxVar) (vsIdx ++ vsW) (⟨sig,
                  JWide⟩ :: ls2)) m' := by
              intro d1 idxVar vsIdx hLenI hdIdx
              dsimp only [withIdx]
              rw [wp_let_op2, hdIdx]
              change (OpCode.shl i64).wp (iv + oVal, 2#64, ()) _
              dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [pushTup_singleton (t := i64)]
              have hShMod : (2#64).toNat % 64 = 2 := rfl
              rw [hShMod, wp_let_op2]
              have hdBP : denoteArg (⟨i64, (iv + oVal) <<< 2⟩ :: (vsIdx ++ vsW))
                  (.var (d1 + 3)) = some (.var (t := i64) basePtr) := by
                have hB : listGet? vsW 2 = some ⟨i64, basePtr⟩ := by cases ivIsSecond <;> rfl
                have hLen : (⟨i64, (iv + oVal) <<< 2⟩ :: vsIdx).length = d1 + 1 := by simp [hLenI]
                have := denoteArg_var_append
                  (vsPre := ⟨i64, (iv + oVal) <<< 2⟩ :: vsIdx) (vsMid := vsW) (vsRest := []) hB
                rw [hLen] at this; simpa [Nat.add_assoc, List.append_assoc] using this
              rw [hdBP, denoteArg_var0]
              change (OpCode.add i64).wp (basePtr, (iv + oVal) <<< 2, ()) _
              dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [pushTup_singleton (t := i64)]
              have hPtrEq : basePtr + ((iv + oVal) <<< 2) = ptr0 := rfl
              rw [hPtrEq]
              let vsC := ⟨i64, ptr0⟩ :: ⟨i64, (iv + oVal) <<< 2⟩ :: vsIdx
              refine mkPrefixSum4Core_wp (vsCore := vsC) (by simp [vsC, hLenI]) rfl
                hld0' hld1' hld2' hld3' hst0' (by rw [hm1Eq]; exact hst1)
                (by rw [hm1Eq]; exact hst2) (by rw [hm1Eq]; exact hst3) ?_
              rw [hm1Eq]
              exact ih (bndA.val.toNat - (iv + 4#64).toNat) (by omega) (iv + 4#64) acc4 m4
                (by omega) rfl hJL4
            dsimp only [wideBody]
            cases hOffEq : sp.off? with
            | none =>
              rw [hOffEq] at hOff; dsimp only [offVal2] at hOff; cases hOff
              have hIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
                  some (.var (t := i64) (iv + 0#64)) := by
                rw [BitVec.add_zero]
                have hBase := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
                  [⟨.bool, cCan4⟩] vsAll iv acc
                cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
              exact hWithIdx 1 (.var (ivIdx0 + 1)) [⟨.bool, cCan4⟩] rfl hIv1
            | some off =>
              rw [hOffEq] at hOff; dsimp only [offVal2] at hOff
              cases hdOff : denoteArg vs off with
              | none => rw [hdOff] at hOff; cases hOff
              | some offA =>
                rw [hdOff] at hOff; cases hOff
                rw [wp_let_op2]
                have hIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
                    some (.var (t := i64) iv) := by
                  have hBase := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
                    [⟨.bool, cCan4⟩] vsAll iv acc
                  cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
                have hdOff8 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (tArgShift 8 off) = some offA := by
                  have hP : ⟨.bool, cCan4⟩ :: vsW =
                      (⟨.bool,
                        cCan4⟩ :: pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vs5) ++ vs := by
                    cases ivIsSecond <;> rfl
                  have hL : (⟨.bool,
                    cCan4⟩ :: pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vs5).length = 8 := by
                    cases ivIsSecond <;> rfl
                  rw [hP, ← hL]; exact hShiftPre _ off hdOff
                rw [hIv1, hdOff8]
                change (OpCode.add i64).wp (iv, offA.val, ()) _
                dsimp only [OpCode.wp, Ty.hasFloat, lift2]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [pushTup_singleton (t := i64)]
                exact hWithIdx 2 (.var 0) [⟨i64, iv + offA.val⟩, ⟨.bool,
                  cCan4⟩] rfl (denoteArg_var0 _ _)
          · intro _
            have hIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
                some (.var (t := i64) iv) := by
              have hBase := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
                [⟨.bool, cCan4⟩] vsAll iv acc
              cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
            have hBnd8 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (tArgShift 8 sp.bound) = some bndA := by
              have hP : ⟨.bool, cCan4⟩ :: vsW =
                  (⟨.bool, cCan4⟩ :: pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vs5) ++ vs := by
                cases ivIsSecond <;> rfl
              have hL : (⟨.bool,
                cCan4⟩ :: pushTup (mkPairVal 64 i32 ivIsSecond iv acc) vs5).length = 8 := by
                cases ivIsSecond <;> rfl
              rw [hP, ← hL]; exact hShiftPre _ sp.bound hBnd
            rw [wp_let_op2, hIv1, hBnd8]
            refine liftOp_cmp_args_wp hw64 (o := cmpOp) (a := (.var iv : Arg Val i64)) (b :=
              bndA) ?_
            rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
            have hJump2 : ∀ (b : Bool) (J0 : Cont sig) (j : Nat)
                (hLook : lookupL (⟨sig, JWide⟩ :: ls2) sig j = some J0),
                J0 (mkPairVal 64 i32 ivIsSecond iv acc) m' →
                wp Γ Q X (denote Val Cont (.jump (ts := sig) j
                    (mkPairTup 64 i32 ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2))))
                  (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
              intro b J0 j hLook hJ0
              rw [denote_jump_eq, hLook]
              have hdI : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 2)) =
                  some (.var (t := i64) iv) := by
                have hBase := denoteArg_pairIvIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
                  [⟨.bool, b⟩, ⟨.bool, cCan4⟩] vsAll iv acc
                cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
              have hdA : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (.var (accIdx0 + 2)) =
                  some (.var (t := i32) acc) := by
                have hBase := denoteArg_pairAccIdx (tAcc := i32) (ivIsSecond := ivIsSecond)
                  [⟨.bool, b⟩, ⟨.bool, cCan4⟩] vsAll iv acc
                cases ivIsSecond <;> simpa [pairAccIdx, accIdx0] using hBase
              obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 64 i32 ivIsSecond hdI hdA
              rw [hda]; dsimp only; rw [wp_jump, hvEq]; exact hJ0
            constructor
            · intro ht
              change cmpOp.evalBits iv bndA.val = true at ht
              have hc : cmpBoundOk2 64 sp.isLt iv bndA.val := by
                dsimp only [cmpOp] at ht
                cases hLt : sp.isLt <;>
                  simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                    BitVec.le_def]
                    at ht ⊢ <;> omega
              exact hJump2 _ JDoWhile 1 (lookupL_1 _ _ _) (hDwOk iv acc m' hc hJL)
            · intro hf
              change cmpOp.evalBits iv bndA.val = false at hf
              have hnc : ¬ cmpBoundOk2 64 sp.isLt iv bndA.val := by
                dsimp only [cmpOp] at hf
                cases hLt : sp.isLt <;>
                  simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                    BitVec.le_def]
                    at hf ⊢ <;> omega
              exact hJump2 _ JExit 2 (by
                dsimp only [ls2, lookupL, listGet?]; exact castListTy_self _ _)
                (hExitOk iv acc m' hnc hJL)
      have hEtaI := mkPairVal_eta 64 i32 ivIsSecond (vals initA)
      rw [← hEtaI] at hJInit ⊢; rw [← hInitIvEq]
      exact hWideInd (bndA.val.toNat - initIvA.val.toNat) initIvA.val
        (getPairAccVal 64 i32 ivIsSecond (vals initA)) m
        (BitVec.le_def.mp hInitLe) rfl (by rw [hInitIvEq]; exact hJInit)
    · intro _
      have hInit3 : denoteArgs
          (⟨.bool, cGe4⟩ :: ⟨i64, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
          (shiftTupAbove 0 3 initArgs) = some initA := hShiftInit vs3
      have hL0 : lookupL (⟨pairSig (if false = true then 32 else 64) i32 ivIsSecond, JDoWhile⟩ ::
          ⟨pairSig (if false = true then 32 else 64) i32 ivIsSecond, JExit⟩ :: ls) sig 0 =
          some JDoWhile := lookupL_0 _ _
      rw [denote_jump_eq, hL0, hInit3]; dsimp only; rw [wp_jump]
      have hEtaI := mkPairVal_eta 64 i32 ivIsSecond (vals initA)
      rw [← hEtaI] at hJInit ⊢
      exact hDwOk _ _ m (by rw [← hInitIvEq]; exact hInitOk) hJInit
  · intro hInitFalse
    change cmpOp.evalBits initIvA.val bndA.val = false at hInitFalse
    have hInitNot : ¬ cmpBoundOk2 64 sp.isLt initIvA.val bndA.val := by
      dsimp only [cmpOp] at hInitFalse
      cases hLt : sp.isLt <;>
        simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
          BitVec.le_def]
          at hInitFalse ⊢ <;> omega
    have hInit1 : denoteArgs (⟨.bool, cInit⟩ :: vs) (shiftTupAbove 0 1 initArgs) = some initA :=
      hShiftInit [⟨.bool, cInit⟩]
    have hL1 : lookupL (⟨pairSig (if false = true then 32 else 64) i32 ivIsSecond, JDoWhile⟩ ::
        ⟨pairSig (if false = true then 32 else 64) i32 ivIsSecond, JExit⟩ :: ls) sig 1 =
        some JExit := lookupL_1 _ _ _
    rw [denote_jump_eq, hL1, hInit1]; dsimp only; rw [wp_jump]
    have hEtaI := mkPairVal_eta 64 i32 ivIsSecond (vals initA)
    rw [← hEtaI] at hJInit ⊢
    exact hExitOk _ _ m (by rw [← hInitIvEq]; exact hInitNot) hJInit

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
  dsimp only [unrollPrefixSum4Single] at hu
  split at hu
  · cases hu
  · next hCond =>
    have hFls0 : zpJumps 0 (stripJnzFalse body) = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hCond; omega
    have hGo : ∀ (ivIsSecond : Bool) (initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond))
        (sp : PrefixSum4Spec),
        ts0 = pairSig 64 i32 ivIsSecond →
        k = .jump (ts := pairSig 64 i32 ivIsSecond) 0 initArgs →
        matchPrefixSum4Body ivIsSecond #[] body = some sp →
        out = mkPrefixSum4Wrapper ivIsSecond initArgs sp body →
        wp Γ Q X (denote Val Cont out vs ls) m := by
      intro ivIsSecond initArgs sp hTs hK hm hOut
      subst hTs hK hOut
      rw [wfCheck_jump_eq, Bool.and_eq_true] at hKWf
      obtain ⟨initA,
        hInit⟩ := Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hKWf.2)
      have hSpWf := matchPrefixSum4Body_wf body (sym2EnvWf_empty G) hBodyWf hm
      obtain ⟨bndA,
        hBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.1)
      obtain ⟨bA,
        hBase⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.2.1)
      obtain ⟨oVal, hOff⟩ : ∃ oVal, offVal2 vs sp.off? = some oVal := by
        cases hO : sp.off? with
        | none => exact ⟨0#64, rfl⟩
        | some off =>
          have hOw := hSpWf.2.2 off hO
          obtain ⟨oA, hdo⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hOw)
          exact ⟨oA.val, by simp [offVal2, hdo]⟩
      exact mkPrefixSum4Wrapper_wp hInit hBnd hBase hOff hFls0 hm hwp
    split at hu
    · next initArgs =>
      cases hm : matchPrefixSum4Body false #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp => rw [hm] at hu; cases hu; exact hGo false initArgs sp rfl rfl hm rfl
    · next initArgs =>
      cases hm : matchPrefixSum4Body true #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp => rw [hm] at hu; cases hu; exact hGo true initArgs sp rfl rfl hm rfl
    · cases hu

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
  dsimp only [tryUnroll2Arms] at hu
  split at hu
  · next g hArm0 =>
    cases hu
    split at hArm0
    · split at hArm0
      · next isLt bnd hm => cases hArm0; exact hGoPair true false isLt t1 _ bnd hBodyWf hKWf hm hwp
      · cases hArm0
    · split at hArm0
      · next isLt bnd hm => cases hArm0; exact hGoPair false false isLt t1 _ bnd hBodyWf hKWf hm hwp
      · cases hArm0
    · cases hArm0
  · split at hu
    · split at hu
      · next isLt bnd hm => cases hu; exact hGoPair true true isLt t0 _ bnd hBodyWf hKWf hm hwp
      · cases hu
    · split at hu
      · next isLt bnd hm => cases hu; exact hGoPair false true isLt t0 _ bnd hBodyWf hKWf hm hwp
      · cases hu
    · cases hu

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
  dsimp only [unrollCounted2Single] at hu
  split at hu
  · cases hu
  · next hCond =>
    have hFls0 : zpJumps 0 (stripJnzFalse body) = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hCond; omega
    split at hu
    · next g hg =>
      cases hu
      cases hasSt with
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hg
        exact unrollScan4Single_wp hCtxV hBodyWf hKWf hFls hg hwp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
        exact unrollPrefixSum4Single_wp hCtxV hBodyWf hKWf hFls hg hwp
    · split at hu
      · cases hu
      · next huGe =>
        have hu2 : 2 ≤ min unrollN 4 := by omega
        have hu4 : min unrollN 4 ≤ 4 := Nat.min_le_right _ _
        cases ts0 with
        | nil => cases hu
        | cons t0 tsRest =>
          cases tsRest with
          | nil => cases hu
          | cons t1 tsRest2 =>
            cases tsRest2 with
            | cons _ _ => cases hu
            | nil =>
              cases k with
              | jump j initArgs =>
                cases j with
                | succ _ => simp at hu
                | zero =>
                  split at hu
                  · next _ _ t0' t1' initArgs' hKeq hTseq =>
                    cases hTseq; cases hKeq
                    split at hu
                    · next hEq =>
                      obtain ⟨rfl, rfl⟩ := hEq
                      cases hElig : isEligibleSig2 hasSt t0' t1' with
                      | false => rw [hElig] at hu; cases hu
                      | true =>
                        rw [hElig] at hu; simp only [↓reduceIte] at hu
                        exact tryUnroll2Arms_wp hCtxV hu2 hu4 hBodyWf hKWf hFls0 hu hwp
                    · cases hu
                  · cases hu
              | let_ _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | jnz _ _ _ | ret _
              | exit _ _ | hlt | group _ _ => cases hu

end ZeroPeelUnroll2
end LeanQbe.T
