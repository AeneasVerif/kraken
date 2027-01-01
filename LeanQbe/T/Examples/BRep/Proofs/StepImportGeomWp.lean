/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIdxWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Tier C Geometric Primitives (`StepImportGeomWp.lean`)

100% Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for Tier C functions `17..22` of `BRep/Src/StepImport.lean`:
* `brep_stepimp_skip_open_name_wp` (`17`)
* `brep_stepimp_parse_ref_wp` (`18`)
* `brep_stepimp_parse_bool_wp` (`19`)
* `brep_stepimp_find_complex_bspline_wp` (`20`)
* `brep_stepimp_parse_point3_wp` (`21`, EXPORT 3)
* `brep_stepimp_parse_ax2_wp` (`22`, EXPORT 4)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Call Combinators (Tier C: 17..22) -/

public theorem wp_call_stepimp_skip_open_name {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hPos : posBv = stepImpErr ∨ posBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (if posBv = stepImpErr then stepImpErr
        else stepImpOptOffBv (stepImpSkipOpenName raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_skip_open_name" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = (if posBv = stepImpErr then stepImpErr
      else stepImpOptOffBv (stepImpSkipOpenName raw posBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpSkipOpenNameSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, hPos, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_parse_ref {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hPos : posBv = stepImpErr ∨ posBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (if posBv = stepImpErr then 0#64
        else stepImpOptRefBv (stepImpParseRef raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_ref" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = (if posBv = stepImpErr then 0#64
      else stepImpOptRefBv (stepImpParseRef raw posBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpParseRefSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, hPos, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_parse_bool {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_bool" brepStepimpParseBoolSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hPos : posBv = stepImpErr ∨ posBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (if posBv = stepImpErr then 0#64
        else stepImpOptBoolBv (stepImpParseBool raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_bool" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = (if posBv = stepImpErr then 0#64
      else stepImpOptBoolBv (stepImpParseBool raw posBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpParseBoolSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, hPos, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_find_complex_bspline {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aBuf aLen aSt aEn aSurf : Arg Val i64}
    {bufPtr lenBv stBv enBv isSurfBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_find_complex_bspline" brepStepimpFindComplexBSplineSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hBnd : stBv.toNat + 2 ≤ enBv.toNat) (hEn : enBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hS : aSt.val = stBv := by rfl) (hE : aEn.val = enBv := by rfl)
    (hF : aSurf.val = isSurfBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpFindComplexBSpline raw stBv.toNat enBv.toNat
      (isSurfBv ≠ 0#64)), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_find_complex_bspline" (aBuf, aLen, aSt, aEn, aSurf, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = stepImpOptOffBv (stepImpFindComplexBSpline raw stBv.toNat enBv.toNat
        (isSurfBv ≠ 0#64)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpFindComplexBSplineSpec, vals]
  rw [hB, hL, hS, hE, hF]
  exact ⟨raw, hLen, hBuf, hBnd, hEn, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_parse_point3 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aOff aOut : Arg Val i64} {bufPtr lenBv offBv outPtr : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_point3" brepStepimpParsePoint3Spec)
    (hBufNe : bufPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hm : (region outPtr 24 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hO : aOff.val = offBv := by rfl) (hOut : aOut.val = outPtr := by rfl)
    (hkNone : stepImpParsePoint3Pure raw offBv.toNat = none →
      ∀ m', (region outPtr 24 ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m')
    (hkSome : ∀ v, stepImpParsePoint3Pure raw offBv.toNat = some v →
      ∀ m', (StepImpVec3At outPtr v ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_point3" (aBuf, aLen, aOff, aOut, PUnit.unit) k) m := by
  by_cases hOffLt : offBv.toNat < raw.length
  · cases hR : stepImpParsePoint3Pure raw offBv.toNat with
    | none =>
      refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧ (region outPtr 24 ⋆ R) m',
        X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
        fun _ _ _ _ hx => hx⟩
      apply hHas _ m _ X; dsimp only [brepStepimpParsePoint3Spec, vals]; rw [hB, hL, hO, hOut]
      right; refine ⟨raw, R, hBufNe, hOutNe, hLen, hMax, hOffLt, hm, hRo, ?_⟩
      rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
    | some v =>
      refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧ (StepImpVec3At outPtr v ⋆ R) m',
        X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSome v hR m' hm',
        fun _ _ _ _ hx => hx⟩
      apply hHas _ m _ X; dsimp only [brepStepimpParsePoint3Spec, vals]; rw [hB, hL, hO, hOut]
      right; refine ⟨raw, R, hBufNe, hOutNe, hLen, hMax, hOffLt, hm, hRo, ?_⟩
      rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  · have hNone : stepImpParsePoint3Pure raw offBv.toNat = none := by
      unfold stepImpParsePoint3Pure; simp [show offBv.toNat ≥ raw.length by omega]
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧ m' = m, X, ?_,
      fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hkNone hNone m' hm,
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParsePoint3Spec, vals]; rw [hB, hL, hO, hOut]
    left; exact ⟨Or.inr (Or.inr (Or.inr (by omega))), ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_parse_ax2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aEid aOut : Arg Val i64} {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec)
    (hOutNe : outPtr ≠ 0#64) (hOutWrap : outPtr.toNat + 72 < 2 ^ 64)
    (hm : (region outPtr 72 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aEid.val = eidBv := by rfl)
    (h3 : aOut.val = outPtr := by rfl)
    (hkNone : stepImpParseAx2Pure raw ents eidBv.toNat = none →
      ∀ m', (region outPtr 72 ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m')
    (hkSome : ∀ ax, stepImpParseAx2Pure raw ents eidBv.toNat = some ax →
      ∀ m', (StepImpAx2At outPtr ax ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_ax2" (aIdx, aEid, aOut, PUnit.unit) k) m := by
  cases hR : stepImpParseAx2Pure raw ents eidBv.toNat with
  | none =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧ (region outPtr 72 ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseAx2Spec, vals]; rw [h1, h2, h3]
    right; refine ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | some ax =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧ (StepImpAx2At outPtr ax ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSome ax hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseAx2Spec, vals]; rw [h1, h2, h3]
    right; refine ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

/-! ## 2. Shared Bounds Helpers for Tier C -/

public theorem si_skipWs_bounds {raw : List UInt8} {pos q : Nat}
    (hLe : pos ≤ raw.length) (h : stepImpSkipWs raw pos = some q) :
    pos ≤ q ∧ q ≤ raw.length := by
  have aux : ∀ fuel p, p ≤ raw.length → stepImpSkipWsFuel raw fuel p = some q →
      p ≤ q ∧ q ≤ raw.length := by
    intro fuel; induction fuel with
    | zero => intro p _ hE; simp [stepImpSkipWsFuel] at hE; omega
    | succ f ih =>
      intro p hP hE; unfold stepImpSkipWsFuel at hE; dsimp only at hE
      split at hE
      · split at hE
        · have := ih (p + 1) (by omega) hE; omega
        · split at hE
          · cases hC : stepImpSkipCmtFuel raw (raw.length - (p + 2)) (p + 2) with
            | none => rw [hC] at hE; cases hE
            | some pc' =>
              rw [hC] at hE; dsimp only at hE
              have hCmt : ∀ cf pc, stepImpSkipCmtFuel raw cf pc = some pc' →
                  pc + 2 ≤ pc' ∧ pc' ≤ raw.length := by
                intro cf; induction cf with
                | zero => intro _ hc; cases hc
                | succ cf' ihc =>
                  intro pc hc; unfold stepImpSkipCmtFuel at hc
                  split at hc
                  · split at hc
                    · injection hc with hEq; omega
                    · have := ihc (pc + 1) hc; omega
                  · cases hc
              have h1 := hCmt _ _ hC; have h2 := ih pc' h1.2 hE; omega
          · injection hE with hEq; omega
      · injection hE with hEq; omega
  exact aux (raw.length - pos) pos hLe h

public theorem si_skipStr_bounds {raw : List UInt8} {pos q : Nat}
    (h : stepImpSkipStr raw pos = some q) : pos < q ∧ q ≤ raw.length := by
  unfold stepImpSkipStr at h
  split at h
  · rename_i hC
    have aux : ∀ f p, p ≤ raw.length → stepImpSkipStrFuel raw f p = some q →
        p < q ∧ q ≤ raw.length := by
      intro f; induction f with
      | zero => intro _ _ hc; cases hc
      | succ f' ih =>
        intro p hp hc; unfold stepImpSkipStrFuel at hc
        split at hc
        · split at hc
          · split at hc
            · rename_i h2; have := ih (p + 2) (by simp at h2; omega) hc; omega
            · injection hc with hEq; omega
          · have := ih (p + 1) (by omega) hc; omega
        · cases hc
    have := aux (raw.length - (pos + 1)) (pos + 1) (by simp at hC; omega) h; omega
  · cases h

public theorem si_matchChunk_bounds {raw : List UInt8} {pos pk n q : Nat}
    (h : stepImpMatchChunk raw pos pk n = some q) : q = pos + n ∧ q ≤ raw.length := by
  unfold stepImpMatchChunk at h
  split at h
  · injection h with hEq; rename_i hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; omega
  · cases h

public theorem si_kwEnd_bounds {raw : List UInt8} {pos q : Nat}
    (h : stepImpKwEnd raw pos = some q) : pos < q ∧ q ≤ raw.length := by
  unfold stepImpKwEnd at h; dsimp only at h
  split at h
  · split at h
    · injection h with hEq
      have aux : ∀ f p, p ≤ raw.length → p ≤ stepImpKwEndFuel raw f p ∧
          stepImpKwEndFuel raw f p ≤ raw.length := by
        intro f; induction f with
        | zero => intro p hp; exact ⟨Nat.le_refl _, hp⟩
        | succ f' ih =>
          intro p hp; unfold stepImpKwEndFuel; dsimp only
          split
          · split
            · have := ih (p + 1) (by omega); omega
            · exact ⟨Nat.le_refl _, hp⟩
          · exact ⟨Nat.le_refl _, hp⟩
      have := aux (raw.length - (pos + 1)) (pos + 1) (by omega); omega
    · cases h
  · cases h

public theorem si_u64End_bounds {raw : List UInt8} {st en : Nat}
    (hEnd : stepImpU64End raw st = some en) :
    st < en ∧ en ≤ raw.length ∧ en - st ≤ 18 ∧
    (∀ j, st ≤ j → j < en → 48 ≤ stepImpByteAt raw j ∧ stepImpByteAt raw j ≤ 57) := by
  have aux : ∀ fuel pos, st ≤ pos → pos - st + fuel = 19 →
      (∀ j, st ≤ j → j < pos → 48 ≤ stepImpByteAt raw j ∧ stepImpByteAt raw j ≤ 57) →
      stepImpU64EndFuel raw st fuel pos = some en →
      st < en ∧ en ≤ raw.length ∧ en - st ≤ 18 ∧
      (∀ j, st ≤ j → j < en → 48 ≤ stepImpByteAt raw j ∧ stepImpByteAt raw j ≤ 57) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ h; cases h
    | succ f ih =>
      intro pos hGe hSum hDigs h; unfold stepImpU64EndFuel at h
      split at h
      · rename_i hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        split at h
        · cases h
        · exact ih (pos + 1) (by omega) (by omega)
            (fun j hj1 hj2 => if hEq : j = pos then hEq ▸ ⟨hC.1.2, hC.2⟩
              else hDigs j hj1 (by omega)) h
      · split at h
        · cases h
        · rename_i hNe; injection h with hEq; subst hEq
          have hNeN : pos ≠ st := by intro heq; exact hNe (by simp [heq])
          refine ⟨by omega, ?_, by omega, hDigs⟩
          have hD := (hDigs (pos - 1) (by omega) (by omega)).1
          by_cases hLt : pos ≤ raw.length
          · exact hLt
          · exfalso; unfold stepImpByteAt at hD
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hD; simp at hD
  exact aux 19 st (Nat.le_refl _) (by omega) (fun _ h1 h2 => by omega) hEnd

public theorem si_u64Val_lt64 {raw : List UInt8} {st en : Nat}
    (hEnd : stepImpU64End raw st = some en) : stepImpU64Val raw st en < 2 ^ 64 := by
  have hb := si_u64End_bounds hEnd
  have aux : ∀ n i acc, i + n = en → st ≤ i → acc < 10 ^ (i - st) →
      stepImpU64ValAux raw n i acc < 10 ^ (en - st) := by
    intro n; induction n with
    | zero =>
      intro i acc h1 _ hAcc
      have hEq : i = en := by omega
      subst hEq; exact hAcc
    | succ n' ih =>
      intro i acc h1 h2 hAcc; unfold stepImpU64ValAux
      have hDig := hb.2.2.2 i (by omega) (by omega)
      have hNext : acc * 10 + (stepImpByteAt raw i - 48) < 10 ^ (i + 1 - st) := by
        have hPow : 10 ^ (i + 1 - st) = 10 ^ (i - st) * 10 := by
          rw [show i + 1 - st = (i - st) + 1 by omega, Nat.pow_succ]
        omega
      exact ih (i + 1) _ (by omega) (by omega) hNext
  have h1 : stepImpU64Val raw st en < 10 ^ (en - st) :=
    aux (en - st) st 0 (by omega) (Nat.le_refl _) (by simp)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) hb.2.2.1) (by decide))

public theorem si_skipOpenName_bounds {raw : List UInt8} {pos q : Nat}
    (hLe : pos ≤ raw.length) (h : stepImpSkipOpenName raw pos = some q) :
    pos < q ∧ q ≤ raw.length := by
  unfold stepImpSkipOpenName at h
  cases h0 : stepImpSkipWs raw pos with
  | none => simp [h0] at h
  | some p0 =>
    cases h1 : stepImpMatchChunk raw p0 40 1 with
    | none => simp [h0, h1] at h
    | some p1 =>
      cases h2 : stepImpSkipWs raw p1 with
      | none => simp [h0, h1, h2] at h
      | some p2 =>
        cases h3 : stepImpSkipStr raw p2 with
        | none => simp [h0, h1, h2, h3] at h
        | some p3 =>
          cases h4 : stepImpSkipWs raw p3 with
          | none => simp [h0, h1, h2, h3, h4] at h
          | some p4 =>
            cases h5 : stepImpMatchChunk raw p4 44 1 with
            | none => simp [h0, h1, h2, h3, h4, h5] at h
            | some p5 =>
              simp only [h0, h1, h2, h3, h4, h5, bind, Option.bind] at h
              have a := si_skipWs_bounds hLe h0; have b := si_matchChunk_bounds h1
              have c := si_skipWs_bounds b.2 h2; have d := si_skipStr_bounds h3
              have e := si_skipWs_bounds d.2 h4; have f := si_matchChunk_bounds h5
              have g := si_skipWs_bounds f.2 h; omega

public theorem si_parseRef_bounds {raw : List UInt8} {pos id en : Nat}
    (hLe : pos ≤ raw.length) (h : stepImpParseRef raw pos = some (id, en)) :
    1 ≤ id ∧ id < 2 ^ 32 ∧ pos < en ∧ en ≤ raw.length := by
  unfold stepImpParseRef at h
  cases h0 : stepImpSkipWs raw pos with
  | none => simp [h0] at h
  | some p0 =>
    simp only [h0, bind, Option.bind] at h
    split at h
    · cases h
    · cases h1 : stepImpU64End raw (p0 + 1) with
      | none => simp [h1] at h
      | some e =>
        simp only [h1] at h
        split at h
        · cases h
        · rename_i hOk
          injection h with hEq; injection hEq with hId hEn
          have a := si_skipWs_bounds hLe h0; have b := si_u64End_bounds h1
          have hNz : stepImpU64Val raw (p0 + 1) e ≠ 0 := by
            intro hz; apply hOk; simp [hz]
          have hU32 : stepImpU64Val raw (p0 + 1) e ≤ 0xFFFFFFFF := by
            by_cases hgt : stepImpU64Val raw (p0 + 1) e > 0xFFFFFFFF
            · exfalso; apply hOk; simp [hgt]
            · omega
          omega

public theorem si_parseBool_bounds {raw : List UInt8} {pos b en : Nat}
    (hLe : pos ≤ raw.length) (h : stepImpParseBool raw pos = some (b, en)) :
    b ≤ 1 ∧ pos + 3 ≤ en ∧ en ≤ raw.length := by
  unfold stepImpParseBool at h
  cases h0 : stepImpSkipWs raw pos with
  | none => simp [h0] at h
  | some p0 =>
    simp only [h0, bind, Option.bind] at h
    have a := si_skipWs_bounds hLe h0
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · injection h with hE; injection hE with h1 h2; omega
        · split at h
          · injection h with hE; injection hE with h1 h2; omega
          · cases h

public theorem si_findEntity_lt {ents : List StepImpEntModel} {eid i : Nat}
    (h : stepImpFindEntity ents eid = some i) : i < ents.length := by
  have aux : ∀ f lo hi, hi ≤ ents.length → stepImpFindEntityFuel ents eid f lo hi = some i →
      i < ents.length := by
    intro f; induction f with
    | zero => intro _ _ _ hc; cases hc
    | succ f' ih =>
      intro lo hi hHi hc; unfold stepImpFindEntityFuel at hc; dsimp only at hc
      split at hc
      · split at hc
        · injection hc with hEq; omega
        · split at hc
          · exact ih _ hi hHi hc
          · exact ih lo _ (by omega) hc
      · cases hc
  exact aux (ents.length + 1) 0 ents.length (Nat.le_refl _) h

public theorem si_optRef_ne_zero {id en : Nat} (hId : 1 ≤ id) (hU32 : id < 2 ^ 32) :
    ((BitVec.ofNat 64 en <<< (32 : Nat)) ||| BitVec.ofNat 64 id) ≠ 0#64 := by
  intro h0
  have hLo := si_bv64_pack32_lo (en := en) (id := id) hU32
  rw [h0] at hLo; simp at hLo; omega

public theorem si_optBool_ne_zero {b en : Nat} (_hb : b ≤ 1) :
    ((BitVec.ofNat 64 en <<< (2 : Nat)) ||| (if b = 1 then 3#64 else 1#64)) ≠ 0#64 := by
  intro h0
  have hBit := congrArg (fun x : BitVec 64 => x.getLsbD 0) h0
  have h1 : (((BitVec.ofNat 64 en <<< (2 : Nat)) |||
      (if b = 1 then 3#64 else 1#64))).getLsbD 0 = true := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h : b = 1 <;> simp [h]
  rw [h1] at hBit; cases hBit

/-! ## 3. Functions 17, 18, 19 (`skip_open_name`, `parse_ref`, `parse_bool`) -/

/-- 17. `brep_stepimp_skip_open_name_wp` -/
public theorem brep_stepimp_skip_open_name_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hSkipStr : Γ.Has "brep_stepimp_skip_str" brepStepimpSkipStrSpec) :
    ∀ xs m Q X, brepStepimpSkipOpenNameSpec xs m Q X →
      Func.wp Γ brep_stepimp_skip_open_name.body xs m Q X := by
  dsimp [brep_stepimp_skip_open_name]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hPos, hQ⟩
  have hMax := hBuf.1; have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_skip_open_name_body
  have hTailErr : ∀ (hQerr : Q (stepImpErr, ()) m),
      (wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var lenBv, Arg.var stepImpErr, ()) fun r7 =>
        Expr.ret (Arg.var r7.1, ())) m) := by
    intro hQe
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]; exact hQe
  have hSkipStrErr : stepImpSkipStr raw stepImpErr.toNat = none := by
    unfold stepImpSkipStr
    have : ¬ (stepImpErr.toNat < raw.length) := by
      have h1 : stepImpErr.toNat = 0xFFFFFFFFFFFFFFFF := rfl
      unfold stepImpMaxLen at hMax; omega
    simp [this]
  apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf hPos
  dsimp only [Arg.val]
  by_cases hPE : posBv = stepImpErr
  · simp only [hPE, ↓reduceIte] at hQ ⊢
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_skip_str hSkipStr hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; rw [hSkipStrErr]; simp only [stepImpOptOffBv]
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    exact hTailErr hQ
  · simp only [hPE, ↓reduceIte] at hQ ⊢
    have hPLe : posBv.toNat ≤ raw.length := hPos.resolve_left hPE
    unfold stepImpSkipOpenName at hQ
    cases h0 : stepImpSkipWs raw posBv.toNat with
    | none =>
      simp only [stepImpOptOffBv]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_skip_str hSkipStr hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; rw [hSkipStrErr]; simp only [stepImpOptOffBv]
      apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      exact hTailErr (by simpa [h0, stepImpOptOffBv] using hQ)
    | some p0 =>
      simp only [stepImpOptOffBv]
      have h0b := si_skipWs_bounds hPLe h0
      have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
      have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p0)
      dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
      simp only [show (40 : BitVec 64).toNat = 40 from rfl, show (1 : BitVec 64).toNat = 1 from rfl]
      cases h1 : stepImpMatchChunk raw p0 40 1 with
      | none =>
        simp only [stepImpOptOffBv]
        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_skip_str hSkipStr hLen hBuf (posBv := stepImpErr)
        dsimp only [Arg.val]; rw [hSkipStrErr]; simp only [stepImpOptOffBv]
        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        exact hTailErr (by simpa [h0, h1, stepImpOptOffBv] using hQ)
      | some p1 =>
        simp only [stepImpOptOffBv]
        have h1b := si_matchChunk_bounds h1
        have h1ne := si_bv64_ofNat_ne_err h1b.2 hMax
        have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr (by rw [h1nat]; exact h1b.2))
        dsimp only [Arg.val]; simp only [h1ne, ↓reduceIte]; rw [h1nat]
        cases h2 : stepImpSkipWs raw p1 with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_skip_str hSkipStr hLen hBuf (posBv := stepImpErr)
          dsimp only [Arg.val]; rw [hSkipStrErr]; simp only [stepImpOptOffBv]
          apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          exact hTailErr (by simpa [h0, h1, h2, stepImpOptOffBv] using hQ)
        | some p2 =>
          simp only [stepImpOptOffBv]
          have h2b := si_skipWs_bounds h1b.2 h2
          have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
          apply wp_call_stepimp_skip_str hSkipStr hLen hBuf (posBv := BitVec.ofNat 64 p2)
          dsimp only [Arg.val]; rw [h2nat]
          cases h3 : stepImpSkipStr raw p2 with
          | none =>
            simp only [stepImpOptOffBv]
            apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
            dsimp only [Arg.val]; simp only [↓reduceIte]
            apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
            dsimp only [Arg.val]; simp only [↓reduceIte]
            exact hTailErr (by simpa [h0, h1, h2, h3, stepImpOptOffBv] using hQ)
          | some p3 =>
            simp only [stepImpOptOffBv]
            have h3b := si_skipStr_bounds h3
            have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
            have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
            apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr (by rw [h3nat]; exact h3b.2))
            dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
            cases h4 : stepImpSkipWs raw p3 with
            | none =>
              simp only [stepImpOptOffBv]
              apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
              dsimp only [Arg.val]; simp only [↓reduceIte]
              exact hTailErr (by simpa [h0, h1, h2, h3, h4, stepImpOptOffBv] using hQ)
            | some p4 =>
              simp only [stepImpOptOffBv]
              have h4b := si_skipWs_bounds h3b.2 h4
              have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
              have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
              apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p4)
              dsimp only [Arg.val]; simp only [h4ne, ↓reduceIte]; rw [h4nat]
              simp only [show (44 : BitVec 64).toNat = 44 from rfl, show (1 : BitVec 64).toNat =
                1 from rfl]
              cases h5 : stepImpMatchChunk raw p4 44 1 with
              | none =>
                simp only [stepImpOptOffBv]
                exact hTailErr (by simpa [h0, h1, h2, h3, h4, h5, stepImpOptOffBv] using hQ)
              | some p5 =>
                simp only [stepImpOptOffBv]
                have h5b := si_matchChunk_bounds h5
                have h5ne := si_bv64_ofNat_ne_err h5b.2 hMax
                have h5nat := si_bv64_ofNat_toNat (n := p5) (by omega)
                apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf
                  (Or.inr (by rw [h5nat]; exact h5b.2))
                dsimp only [Arg.val]; simp only [h5ne, ↓reduceIte]; rw [h5nat]
                simpa [h0, h1, h2, h3, h4, h5] using hQ

/-- 18. `brep_stepimp_parse_ref_wp` -/
public theorem brep_stepimp_parse_ref_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec) :
    ∀ xs m Q X, brepStepimpParseRefSpec xs m Q X →
      Func.wp Γ brep_stepimp_parse_ref.body xs m Q X := by
  dsimp [brep_stepimp_parse_ref]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hPos, hQ⟩
  have hMax := hBuf.1; have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_parse_ref_body
  apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf hPos
  dsimp only [Arg.val]
  by_cases hPE : posBv = stepImpErr
  · simp only [hPE, ↓reduceIte, stepImpErr] at hQ ⊢
    sym => fsteps_nogrp
  · simp only [hPE, ↓reduceIte] at hQ ⊢
    have hPLe : posBv.toNat ≤ raw.length := hPos.resolve_left hPE
    unfold stepImpParseRef at hQ
    cases h0 : stepImpSkipWs raw posBv.toNat with
    | none =>
      simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      simpa [h0, stepImpOptRefBv] using hQ
    | some p0 =>
      simp only [stepImpOptOffBv]
      have h0b := si_skipWs_bounds hPLe h0
      have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
      have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hGe : p0 ≥ raw.length := by rw [← h0nat]; c0_grind
          simpa [h0, hGe, stepImpOptRefBv] using hQ
        · ftactic =>
          have hLt : p0 < raw.length := by rw [← h0nat]; c0_grind
          apply wp_load_buf_byte hBuf (by rw [h0nat]; exact hLt)
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNe35 : stepImpByteAt raw p0 ≠ 35 := by
                intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 35)
                apply BitVec.eq_of_toNat_eq
                rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]; exact heq
              simpa [h0, show ¬ (p0 ≥ raw.length) by omega, hNe35,
                stepImpOptRefBv] using hQ
            · ftactic =>
              have h35 : stepImpByteAt raw p0 = 35 := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 35)
                rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h; exact h
              have h0p1 : (BitVec.ofNat 64 p0 + 1).toNat = p0 + 1 := by
                rw [si_bv64_add1 (by rw [h0nat]; omega), h0nat]
              apply wp_call_stepimp_u64_end hU64End hLen hBuf (posBv := BitVec.ofNat 64 p0 + 1)
              dsimp only [Arg.val]; rw [h0p1]
              cases hEn : stepImpU64End raw (p0 + 1) with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                simpa [h0, show ¬ (p0 ≥ raw.length) by omega, h35, hEn, stepImpOptRefBv] using hQ
              | some en =>
                simp only [stepImpOptOffBv]
                have hEnb := si_u64End_bounds hEn
                have hEnNe := si_bv64_ofNat_ne_err hEnb.2.1 hMax
                have hEnNat := si_bv64_ofNat_toNat (n := en) (by omega)
                sym => fsteps_nogrp; ftactic =>
                apply wp_call_stepimp_u64_val hU64Val hBuf
                  (stBv := BitVec.ofNat 64 p0 + 1) (enBv := BitVec.ofNat 64 en)
                  (by rw [h0p1, hEnNat]; omega)
                  (by rw [hEnNat]; exact hEnb.2.1) (by rw [h0p1, hEnNat]; exact hEnb.2.2.1)
                  (fun j hj1 hj2 =>
                    (hEnb.2.2.2 j (by rwa [h0p1] at hj1) (by rwa [hEnNat] at hj2)).1)
                dsimp only [Arg.val]; rw [h0p1, hEnNat]
                have hIdLt := si_u64Val_lt64 hEn
                have hIdNat := si_bv64_ofNat_toNat hIdLt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have h0id : stepImpU64Val raw (p0 + 1) en = 0 := by rw [← hIdNat]; c0_grind
                    simpa [h0, show ¬ (p0 ≥ raw.length) by omega, h35, hEn, h0id,
                      stepImpOptRefBv] using hQ
                  · ftactic =>
                    have hBig : stepImpU64Val raw (p0 + 1) en > 0xFFFFFFFF := by
                      rw [← hIdNat]; c0_grind
                    simpa [h0, show ¬ (p0 ≥ raw.length) by omega, h35, hEn, hBig,
                      stepImpOptRefBv] using hQ
                  · ftactic =>
                    have hOk : 1 ≤ stepImpU64Val raw (p0 + 1) en ∧
                        stepImpU64Val raw (p0 + 1) en ≤ 0xFFFFFFFF := by rw [← hIdNat]; c0_grind
                    simpa [h0, show ¬ (p0 ≥ raw.length) by omega, h35, hEn,
                      show stepImpU64Val raw (p0 + 1) en ≠ 0 by omega,
                      show ¬ (stepImpU64Val raw (p0 + 1) en > 0xFFFFFFFF) by omega,
                      stepImpOptRefBv] using hQ

/-- 19. `brep_stepimp_parse_bool_wp` -/
public theorem brep_stepimp_parse_bool_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec) :
    ∀ xs m Q X, brepStepimpParseBoolSpec xs m Q X →
      Func.wp Γ brep_stepimp_parse_bool.body xs m Q X := by
  dsimp [brep_stepimp_parse_bool]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hPos, hQ⟩
  have hMax := hBuf.1; have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_parse_bool_body
  apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf hPos
  dsimp only [Arg.val]
  by_cases hPE : posBv = stepImpErr
  · simp only [hPE, ↓reduceIte, stepImpErr] at hQ ⊢
    sym => fsteps_nogrp
  · simp only [hPE, ↓reduceIte] at hQ ⊢
    have hPLe : posBv.toNat ≤ raw.length := hPos.resolve_left hPE
    unfold stepImpParseBool at hQ
    cases h0 : stepImpSkipWs raw posBv.toNat with
    | none =>
      simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic => simpa [h0, stepImpOptBoolBv] using hQ
    | some p0 =>
      simp only [stepImpOptOffBv]
      have h0b := si_skipWs_bounds hPLe h0
      have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
      have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hBad : p0 + 3 > raw.length := by rw [← h0nat, ← hLen]; c0_grind
          simpa [h0, hBad, stepImpOptBoolBv] using hQ
        · ftactic =>
          have hOk3 : p0 + 3 ≤ raw.length := by rw [← h0nat, ← hLen]; c0_grind
          apply wp_load_buf_byte hBuf (by rw [h0nat]; omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNe46 : stepImpByteAt raw p0 ≠ 46 := by
                intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 46)
                apply BitVec.eq_of_toNat_eq
                rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]; exact heq
              simpa [h0, show ¬ (p0 + 3 > raw.length) by omega,
                hNe46, stepImpOptBoolBv] using hQ
            · ftactic =>
              have h46_0 : stepImpByteAt raw p0 = 46 := by
                have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 46)
                rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h; exact h
              have h0p2 : (BitVec.ofNat 64 p0 + 2).toNat = p0 + 2 := by
                rw [si_bv64_add2 (by rw [h0nat]; omega), h0nat]
              apply wp_load_buf_byte hBuf (by rw [h0p2]; omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hNe46_2 : stepImpByteAt raw (p0 + 2) ≠ 46 := by
                    intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 46)
                    apply BitVec.eq_of_toNat_eq
                    rw [si_bv64_byte_load]
                    have hIdx : (BitVec.ofNat 64 p0 + 2).toNat = p0 + 2 := h0p2
                    simpa [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : p0 + 2 < 2 ^ 64)] using heq
                  simpa [h0, show ¬ (p0 + 3 > raw.length) by omega, h46_0,
                    hNe46_2, stepImpOptBoolBv] using hQ
                · ftactic =>
                  have h46_2 : stepImpByteAt raw (p0 + 2) = 46 := by
                    have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 46)
                    rw [si_bv64_byte_load] at h
                    simpa [Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : p0 + 2 < 2 ^ 64)] using h
                  have h0p1 : (BitVec.ofNat 64 p0 + 1).toNat = p0 + 1 := by
                    rw [si_bv64_add1 (by rw [h0nat]; omega), h0nat]
                  have h0p3 : BitVec.ofNat 64 p0 + 3 = BitVec.ofNat 64 (p0 + 3) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [si_bv64_add3 (by rw [h0nat]; omega), h0nat, si_bv64_ofNat_toNat (by omega)]
                  have h0p3sh : BitVec.ofNat 64 p0 <<< 2 + 12#64 =
                    BitVec.ofNat 64 (p0 + 3) <<< 2 := by
                    rw [← h0p3]; bv_omega
                  apply wp_load_buf_byte hBuf (by rw [h0p1]; omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have h84 : stepImpByteAt raw (p0 + 1) = 84 := by
                        have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 84)
                        rw [si_bv64_byte_load] at h
                        simpa [Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : p0 + 1 < 2 ^ 64)] using h
                      rw [h0p3]
                      simpa [h0, show ¬ (p0 + 3 > raw.length) by omega, h46_0, h46_2, h84,
                        stepImpOptBoolBv] using hQ
                    · ftactic =>
                      have hNe84 : stepImpByteAt raw (p0 + 1) ≠ 84 := by
                        intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 84)
                        apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load]
                        simpa [Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : p0 + 1 < 2 ^ 64)] using heq
                      have h70 : stepImpByteAt raw (p0 + 1) = 70 := by
                        have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 70)
                        rw [si_bv64_byte_load] at h
                        simpa [Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : p0 + 1 < 2 ^ 64)] using h
                      rw [h0p3]
                      simpa [h0, show ¬ (p0 + 3 > raw.length) by omega, h46_0, h46_2,
                        hNe84, h70, stepImpOptBoolBv] using hQ
                    · ftactic =>
                      have hNe84 : stepImpByteAt raw (p0 + 1) ≠ 84 := by
                        intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 84)
                        apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load]
                        simpa [Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : p0 + 1 < 2 ^ 64)] using heq
                      have hNe70 : stepImpByteAt raw (p0 + 1) ≠ 70 := by
                        intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 70)
                        apply BitVec.eq_of_toNat_eq; rw [si_bv64_byte_load]
                        simpa [Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : p0 + 1 < 2 ^ 64)] using heq
                      simpa [h0, show ¬ (p0 + 3 > raw.length) by omega, h46_0, h46_2,
                        hNe84, hNe70, stepImpOptBoolBv] using hQ

/-! ## 4. Function 20 (`find_complex_bspline`) -/

private theorem findComplexBSplineFuel_add {raw : List UInt8} {lim : Nat} {isSurf : Bool}
    (hLimLe : lim ≤ raw.length) :
    ∀ fuel extra pos, lim - pos ≤ fuel →
      stepImpFindComplexBSplineFuel raw lim isSurf (fuel + extra) pos =
        stepImpFindComplexBSplineFuel raw lim isSurf fuel pos
  | 0, extra, pos, hLe =>
    by
    have hGe : ¬ (pos < lim) := by omega
    cases extra with
    | zero => rfl
    | succ e' => unfold stepImpFindComplexBSplineFuel; simp [hGe]
  | fuel + 1, extra, pos, hLe =>
    by
    rw [Nat.succ_add]
    conv => lhs; unfold stepImpFindComplexBSplineFuel
    conv => rhs; unfold stepImpFindComplexBSplineFuel
    dsimp only
    split
    · rename_i hPosLt
      cases hW : stepImpSkipWs raw pos with
      | none => rfl
      | some p =>
        dsimp only; split
        · rfl
        · rename_i hPLt
          cases hKw : stepImpKwEnd raw p with
          | none => rfl
          | some kwEn =>
            dsimp only; split
            · rfl
            · rename_i hKwLe
              cases hW2 : stepImpSkipWs raw kwEn with
              | none => rfl
              | some ap =>
                dsimp only; split
                · rfl
                · split
                  · rfl
                  · split
                    · rfl
                    · cases hP : stepImpSkipParens raw ap with
                      | none => rfl
                      | some apEn =>
                        dsimp only; split
                        · rfl
                        · have h1 := si_skipWs_bounds (by omega) hW
                          have h2 := si_kwEnd_bounds hKw
                          have h3 := si_skipWs_bounds (by omega) hW2
                          have h4 := stepImpSkipParens_bounds hP
                          exact findComplexBSplineFuel_add hLimLe fuel extra apEn (by omega)
    · rfl

/-- 20. `brep_stepimp_find_complex_bspline_wp` -/
public theorem brep_stepimp_find_complex_bspline_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hKwEnd : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec)
    (hPack : Γ.Has "brep_stepimp_pack_kw" brepStepimpPackKwSpec)
    (hSkipPar : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec) :
    ∀ xs m Q X, brepStepimpFindComplexBSplineSpec xs m Q X →
      Func.wp Γ brep_stepimp_find_complex_bspline.body xs m Q X := by
  dsimp [brep_stepimp_find_complex_bspline]
  rintro ⟨bufPtr, lenBv, stBv, enBv, isSurfBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hBnd, hEn, hQ⟩
  have hMax := hBuf.1; have hLt64 := si_maxLen_lt
  have hSt1 := si_bv64_add1 (x := stBv) (by omega)
  have hLim : (enBv - 1).toNat = enBv.toNat - 1 := by c0_grind
  let isSurfB : Bool := decide (isSurfBv ≠ 0#64)
  change Q (stepImpOptOffBv (stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB),
    ()) m at hQ
  unfold Func.wp brep_stepimp_find_complex_bspline_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (p, ()) ml =>
          ml = m ∧ p.toNat ≤ raw.length ∧
          stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB =
            stepImpFindComplexBSplineFuel raw (enBv.toNat - 1) isSurfB
              (enBv.toNat - 1 - p.toNat + 1) p.toNat)
        (μ := fun (p, ()) => enBv.toNat - p.toNat)
      · fjump
        refine ⟨rfl, by rw [hSt1]; omega, ?_⟩
        unfold stepImpFindComplexBSpline; rw [hSt1]
        have hF : enBv.toNat - stBv.toNat = (enBv.toNat - 1 - (stBv.toNat + 1) + 1) + 1 := by omega
        rw [hF]; exact findComplexBSplineFuel_add (by omega) _ 1 _ (by omega)
      · rename_i hM hPLe hEq
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hPLt : p.toNat < enBv.toNat - 1 := by rw [← hLim]; c0_grind
            have hPne := si_bv64_ne_err hPLe hMax
            apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr hPLe)
            dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]
            cases hW : stepImpSkipWs raw p.toNat with
            | none =>
              simp only [stepImpOptOffBv, stepImpErr]
              sym => fsteps; ftactic =>
              have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB = none := by
                rw [hEq]; unfold stepImpFindComplexBSplineFuel; simp [hPLt, hW]
              simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
            | some p1 =>
              simp only [stepImpOptOffBv]
              have h1b := si_skipWs_bounds hPLe hW
              have h1ne := si_bv64_ofNat_ne_err h1b.2 hMax
              have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
              sym =>
                fsteps
                all_goals (ftactic =>
                  first
                  | (exfalso; exact h1ne (by simpa [stepImpErr] using (by assumption)))
                  | (have hGe : p1 ≥ enBv.toNat - 1 := by rw [← hLim, ← h1nat]; c0_grind
                     have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB =
                       none := by
                       rw [hEq]; unfold stepImpFindComplexBSplineFuel; simp [hPLt, hW, hGe]
                     simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
                  | (
                  have h1lt : p1 < enBv.toNat - 1 := by rw [← hLim, ← h1nat]; c0_grind
                  apply wp_call_stepimp_kw_end hKwEnd hLen hBuf (posBv := BitVec.ofNat 64 p1)
                  dsimp only [Arg.val]; rw [h1nat]
                  cases hKw : stepImpKwEnd raw p1 with
                  | none =>
                    simp only [stepImpOptOffBv, stepImpErr]
                    sym => fsteps; ftactic =>
                    have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB =
                      none := by
                      rw [hEq]; unfold stepImpFindComplexBSplineFuel
                      simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw]
                    simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
                  | some kwEn =>
                    simp only [stepImpOptOffBv]
                    have hKwb := si_kwEnd_bounds hKw
                    have hKwNe := si_bv64_ofNat_ne_err hKwb.2 hMax
                    have hKwNat := si_bv64_ofNat_toNat (n := kwEn) (by omega)
                    sym =>
                      fsteps
                      all_goals (ftactic =>
                        first
                        | (exfalso; exact hKwNe (by simpa [stepImpErr] using (by assumption)))
                        | (have hGt : kwEn > enBv.toNat - 1 := by rw [← hLim, ← hKwNat]; c0_grind
                           have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB
                             = none := by
                             rw [hEq]; unfold stepImpFindComplexBSplineFuel
                             simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw, hGt]
                           simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
                        | (
                        have hKwLe : kwEn ≤ enBv.toNat - 1 := by rw [← hLim, ← hKwNat]; c0_grind
                        have hKlNat : (BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1).toNat = kwEn -
                          p1 := by
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                                     (by rw [h1nat, hKwNat]; omega)),
                            h1nat, hKwNat]
                        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf
                          (Or.inr (by rw [hKwNat]; exact hKwb.2))
                        dsimp only [Arg.val]; simp only [hKwNe, ↓reduceIte]; rw [hKwNat]
                        cases hW2 : stepImpSkipWs raw kwEn with
                        | none =>
                          simp only [stepImpOptOffBv, stepImpErr]
                          sym => fsteps; ftactic =>
                          have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB =
                            none := by
                            rw [hEq]; unfold stepImpFindComplexBSplineFuel
                            simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                              show ¬ (kwEn > enBv.toNat - 1) by omega, hW2]
                          simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
                        | some ap =>
                          simp only [stepImpOptOffBv]
                          have hApb := si_skipWs_bounds hKwb.2 hW2
                          have hApNe := si_bv64_ofNat_ne_err hApb.2 hMax
                          have hApNat := si_bv64_ofNat_toNat (n := ap) (by omega)
                          sym =>
                            fsteps
                            all_goals (ftactic =>
                              first
                              | (exfalso; exact hApNe (by simpa [stepImpErr] using (by assumption)))
                              | (have hGe : ap ≥ enBv.toNat -
                                  1 := by rw [← hLim, ← hApNat]; c0_grind
                                 have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat
                                   isSurfB = none := by
                                   rw [hEq]; unfold stepImpFindComplexBSplineFuel
                                   simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                     show ¬ (kwEn > enBv.toNat - 1) by omega, hW2, hGe]
                                 simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
                              | (
                              have hApLt : ap < enBv.toNat - 1 := by rw [← hLim, ← hApNat]; c0_grind
                              apply wp_load_buf_byte hBuf (by rw [hApNat]; omega)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hNe40 : stepImpByteAt raw ap ≠ 40 := by
                                    intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 40)
                                    apply BitVec.eq_of_toNat_eq
                                    rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]; exact heq
                                  have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat
                                    isSurfB = none := by
                                    rw [hEq]; unfold stepImpFindComplexBSplineFuel
                                    simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                      show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                      show ¬ (ap ≥ enBv.toNat - 1) by omega, hNe40]
                                  simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
                                · ftactic =>
                                  have h40 : stepImpByteAt raw ap = 40 := by
                                    have h := congrArg BitVec.toNat
                                      (by assumption : BitVec.setWidth 64 _ = 40)
                                    rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h
                                    exact h
                                  let cond1 : Bool := !isSurfB && (kwEn - p1 == 14) &&
                                    (stepImpPackKw raw p1 (kwEn - p1) 0 == 0x454E494C50535F42) &&
                                    (stepImpPackKw raw p1 (kwEn - p1) 1 == 0x000045565255435F)
                                  let cond2 : Bool := isSurfB && (kwEn - p1 == 16) &&
                                    (stepImpPackKw raw p1 (kwEn - p1) 0 == 0x454E494C50535F42) &&
                                    (stepImpPackKw raw p1 (kwEn - p1) 1 == 0x454341465255535F)
                                  have hAp1 : BitVec.ofNat 64 ap + 1 =
                                    BitVec.ofNat 64 (ap + 1) := by
                                    apply BitVec.eq_of_toNat_eq
                                    rw [si_bv64_add1 (by rw [hApNat]; omega), hApNat,
                                      si_bv64_ofNat_toNat (by omega)]
                                  have hHit : cond1 = true ∨ cond2 = true →
                                      Q (BitVec.ofNat 64 ap + 1, ()) m := by
                                    intro hOr
                                    have hSome : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat
                                      isSurfB =
                                        some (ap + 1) := by
                                      rw [hEq]; unfold stepImpFindComplexBSplineFuel
                                      simp only [hPLt, ↓reduceIte, hW,
                                        show ¬ (p1 ≥ enBv.toNat - 1) by omega,
                                        hKw, show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                        show ¬ (ap ≥ enBv.toNat - 1) by omega, h40,
                                        bne_self_eq_false, Bool.or_false]
                                      change (if cond1 then some (ap + 1)
                                        else if cond2 then some (ap + 1) else _) = some (ap + 1)
                                      rcases hOr with h | h <;> simp [h]
                                    rw [hAp1]; simpa [hSome, stepImpOptOffBv] using hQ
                                  have hBnd1 : p1 + (kwEn - p1) ≤ raw.length := by omega
                                  -- Peel outer `if (is_surf == 0 && kl == 14 && ...)`
                                  apply wp_join_group (ts := [])
                                    (P := fun () ml1 => ml1 = m ∧ cond1 = false)
                                  · rintro _ ⟨⟩ ml1 ⟨hml1, hC1f⟩; rw [hml1]
                                    -- Peel inner `if (is_surf != 0 && kl == 16 && ...)`
                                    apply wp_join_group (ts := [])
                                      (P := fun () ml2 => ml2 = m ∧ cond2 = false)
                                    · rintro _ ⟨⟩ ml2 ⟨hml2, hC2f⟩; rw [hml2]
                                      apply wp_call_stepimp_skip_parens hSkipPar hLen hBuf
                                        (posBv := BitVec.ofNat 64 ap)
                                      dsimp only [Arg.val]; rw [hApNat]
                                      cases hPar : stepImpSkipParens raw ap with
                                      | none =>
                                        simp only [stepImpOptOffBv, stepImpErr]
                                        sym => fsteps; ftactic =>
                                        have hNone : stepImpFindComplexBSpline raw stBv.toNat
                                          enBv.toNat isSurfB = none := by
                                          rw [hEq]; unfold stepImpFindComplexBSplineFuel
                                          simp only [hPLt, ↓reduceIte, hW,
                                            show ¬ (p1 ≥ enBv.toNat - 1) by omega,
                                            hKw, show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                            show ¬ (ap ≥ enBv.toNat - 1) by omega, h40,
                                            bne_self_eq_false, Bool.or_false]
                                          change (if cond1 then some (ap + 1)
                                            else if cond2 then some (ap + 1) else _) = none
                                          simp [hC1f, hC2f, hPar]
                                        simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
                                      | some apEn =>
                                        simp only [stepImpOptOffBv]
                                        have hPb := stepImpSkipParens_bounds hPar
                                        have hPne := si_bv64_ofNat_ne_err hPb.2 hMax
                                        have hPnat := si_bv64_ofNat_toNat (n := apEn) (by omega)
                                        sym =>
                                          fsteps
                                          all_goals (ftactic =>
                                            first
                                            | (exfalso; exact hPne
                                                (by simpa [stepImpErr] using (by assumption)))
                                            | (have hGt : apEn > enBv.toNat -
                                                1 := by rw [← hLim, ← hPnat]; c0_grind
                                               have hNone : stepImpFindComplexBSpline raw stBv.toNat
                                                 enBv.toNat isSurfB = none := by
                                                 rw [hEq]; unfold stepImpFindComplexBSplineFuel
                                                 simp only [hPLt, ↓reduceIte, hW,
                                                   show ¬ (p1 ≥ enBv.toNat - 1) by omega,
                                                   hKw, show ¬ (kwEn > enBv.toNat - 1) by omega,
                                                     hW2,
                                                   show ¬ (ap ≥ enBv.toNat - 1) by omega, h40,
                                                   bne_self_eq_false, Bool.or_false]
                                                 change (if cond1 then some (ap + 1)
                                                   else if cond2 then some (ap + 1) else _) = none
                                                 simp [hC1f, hC2f, hPar, hGt]
                                               simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
                                            | (rw [hPnat]; omega)
                                            | (have hApEnLe : apEn ≤ enBv.toNat -
                                                1 := by rw [← hLim, ← hPnat]; c0_grind
                                               refine ⟨rfl, by rw [hPnat]; exact hPb.2, ?_⟩
                                               rw [hEq]
                                               conv =>
                                                 lhs; unfold stepImpFindComplexBSplineFuel
                                               simp only [hPLt, ↓reduceIte, hW,
                                                 show ¬ (p1 ≥ enBv.toNat - 1) by omega,
                                                 hKw, show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                                 show ¬ (ap ≥ enBv.toNat - 1) by omega, h40,
                                                 bne_self_eq_false, Bool.or_false]
                                               change (if cond1 then some (ap + 1)
                                                 else if cond2 then some (ap + 1) else _) = _
                                               simp only [hC1f, hC2f, Bool.false_eq_true,
                                                 ↓reduceIte, hPar,
                                                 show ¬ (apEn > enBv.toNat - 1) by omega, hPnat]
                                               have hF : enBv.toNat - 1 - p.toNat =
                                                   (enBv.toNat - 1 - apEn + 1) +
                                                     (apEn - p.toNat - 1) := by omega
                                               rw [hF]
                                               exact findComplexBSplineFuel_add (by omega) _ _ _
                                                 (by omega)))
                                    · intro Jc2 hJc2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hSne : isSurfBv ≠ 0#64 := by assumption
                                          have hK16 : kwEn - p1 = 16 := by rw [← hKlNat]; c0_grind
                                          apply wp_call_stepimp_pack_kw
                                            (stBv := BitVec.ofNat 64 p1)
                                            (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                            (wiBv := 0) hPack hBuf
                                            (by rw [h1nat, hKlNat]; exact hBnd1) (by decide)
                                          dsimp only [Arg.val]; rw [h1nat, hKlNat]
                                          simp only [show (0 : BitVec 64).toNat = 0 from rfl]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              have hW0 : stepImpPackKw raw p1 (kwEn - p1) 0 =
                                                0x454E494C50535F42 := by
                                                have := congrArg BitVec.toNat
                                                  (by assumption : BitVec.ofNat 64 _ = _)
                                                rw [si_bv64_ofNat_toNat
                                                  (stepImpPackKw_lt64 raw p1 (kwEn -
                                                    p1) 0)] at this; exact this
                                              apply wp_call_stepimp_pack_kw
                                                (stBv := BitVec.ofNat 64 p1)
                                                (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                                (wiBv := 1) hPack hBuf
                                                (by rw [h1nat, hKlNat]; exact hBnd1) (by decide)
                                              dsimp only [Arg.val]; rw [h1nat, hKlNat]
                                              simp only [show (1 : BitVec 64).toNat = 1 from rfl]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                  have hW1 : stepImpPackKw raw p1 (kwEn - p1) 1 =
                                                    0x454341465255535F := by
                                                    have := congrArg BitVec.toNat
                                                      (by assumption : BitVec.ofNat 64 _ = _)
                                                    rw [si_bv64_ofNat_toNat
                                                      (stepImpPackKw_lt64 raw p1 (kwEn -
                                                        p1) 1)] at this; exact this
                                                  apply hHit; right; dsimp only [cond2, isSurfB]
                                                  rw [decide_eq_true hSne, hW0, hW1, hK16]; rfl
                                                · ftactic =>
                                                  have hW1ne : stepImpPackKw raw p1 (kwEn -
                                                    p1) 1 ≠ 0x454341465255535F := by
                                                    intro h
                                                    apply (by assumption : ¬ BitVec.ofNat 64 _ = _)
                                                    rw [h]; rfl
                                                  refine ⟨rfl, ?_⟩; dsimp only [cond2]
                                                  rw [beq_eq_false_iff_ne.mpr hW1ne]; simp
                                            · ftactic =>
                                              have hW0ne : stepImpPackKw raw p1 (kwEn -
                                                p1) 0 ≠ 0x454E494C50535F42 := by
                                                intro h
                                                apply (by assumption : ¬ BitVec.ofNat 64 _ = _)
                                                rw [h]; rfl
                                              refine ⟨rfl, ?_⟩; dsimp only [cond2]
                                              rw [beq_eq_false_iff_ne.mpr hW0ne]; simp
                                        · ftactic =>
                                          have hKne : kwEn - p1 ≠ 16 := by rw [← hKlNat]; c0_grind
                                          refine ⟨rfl, ?_⟩; dsimp only [cond2]
                                          rw [beq_eq_false_iff_ne.mpr hKne]; simp
                                        · ftactic =>
                                          have hS0 : isSurfBv = 0#64 := by assumption
                                          refine ⟨rfl, ?_⟩; dsimp only [cond2, isSurfB]; simp [hS0]
                                  · intro Jc1 hJc1
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hS0 : isSurfBv = 0#64 := by assumption
                                        have hK14 : kwEn - p1 = 14 := by rw [← hKlNat]; c0_grind
                                        apply wp_call_stepimp_pack_kw
                                          (stBv := BitVec.ofNat 64 p1)
                                          (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                          (wiBv := 0) hPack hBuf
                                          (by rw [h1nat, hKlNat]; exact hBnd1) (by decide)
                                        dsimp only [Arg.val]; rw [h1nat, hKlNat]
                                        simp only [show (0 : BitVec 64).toNat = 0 from rfl]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hW0 : stepImpPackKw raw p1 (kwEn - p1) 0 =
                                              0x454E494C50535F42 := by
                                              have := congrArg BitVec.toNat
                                                (by assumption : BitVec.ofNat 64 _ = _)
                                              rw [si_bv64_ofNat_toNat
                                                (stepImpPackKw_lt64 raw p1 (kwEn - p1) 0)] at this
                                              exact this
                                            apply wp_call_stepimp_pack_kw
                                              (stBv := BitVec.ofNat 64 p1)
                                              (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                              (wiBv := 1) hPack hBuf
                                              (by rw [h1nat, hKlNat]; exact hBnd1) (by decide)
                                            dsimp only [Arg.val]; rw [h1nat, hKlNat]
                                            simp only [show (1 : BitVec 64).toNat = 1 from rfl]
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                have hW1 : stepImpPackKw raw p1 (kwEn - p1) 1 =
                                                  0x000045565255435F := by
                                                  have := congrArg BitVec.toNat
                                                    (by assumption : BitVec.ofNat 64 _ = _)
                                                  rw [si_bv64_ofNat_toNat
                                                    (stepImpPackKw_lt64 raw p1 (kwEn -
                                                      p1) 1)] at this; exact this
                                                apply hHit; left; dsimp only [cond1, isSurfB]
                                                rw [show decide (isSurfBv ≠ 0#64) =
                                                  false by simp [hS0],
                                                  hW0, hW1, hK14]; rfl
                                              · ftactic =>
                                                have hW1ne : stepImpPackKw raw p1 (kwEn -
                                                  p1) 1 ≠ 0x000045565255435F := by
                                                  intro h
                                                  apply (by assumption : ¬ BitVec.ofNat 64 _ = _)
                                                  rw [h]; rfl
                                                refine ⟨rfl, ?_⟩; dsimp only [cond1]
                                                rw [beq_eq_false_iff_ne.mpr hW1ne]; simp
                                          · ftactic =>
                                            have hW0ne : stepImpPackKw raw p1 (kwEn -
                                              p1) 0 ≠ 0x454E494C50535F42 := by
                                              intro h
                                              apply (by assumption : ¬ BitVec.ofNat 64 _ = _)
                                              rw [h]; rfl
                                            refine ⟨rfl, ?_⟩; dsimp only [cond1]
                                            rw [beq_eq_false_iff_ne.mpr hW0ne]; simp
                                      · ftactic =>
                                        have hKne : kwEn - p1 ≠ 14 := by rw [← hKlNat]; c0_grind
                                        refine ⟨rfl, ?_⟩; dsimp only [cond1]
                                        rw [beq_eq_false_iff_ne.mpr hKne]; simp
                                      · ftactic =>
                                        have hSne : isSurfBv ≠ 0#64 := by assumption
                                        refine ⟨rfl, ?_⟩; dsimp only [cond1, isSurfB]
                                        simp [hSne]))))))
          · ftactic =>
            have hNotLt : ¬ (p.toNat < enBv.toNat - 1) := by rw [← hLim]; c0_grind
            have hNone : stepImpFindComplexBSpline raw stBv.toNat enBv.toNat isSurfB = none := by
              rw [hEq]; unfold stepImpFindComplexBSplineFuel; simp [hNotLt]
            simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ

#assert_std3 si_skipWs_bounds
#assert_std3 si_skipStr_bounds
#assert_std3 si_matchChunk_bounds
#assert_std3 si_kwEnd_bounds
#assert_std3 si_u64End_bounds
#assert_std3 si_u64Val_lt64
#assert_std3 si_skipOpenName_bounds
#assert_std3 si_parseRef_bounds
#assert_std3 si_parseBool_bounds
#assert_std3 si_findEntity_lt
#assert_std3 si_optRef_ne_zero
#assert_std3 si_optBool_ne_zero
#assert_std3 wp_call_stepimp_skip_open_name
#assert_std3 wp_call_stepimp_parse_ref
#assert_std3 wp_call_stepimp_parse_bool
#assert_std3 wp_call_stepimp_find_complex_bspline
#assert_std3 wp_call_stepimp_parse_point3
#assert_std3 wp_call_stepimp_parse_ax2
#assert_std3 brep_stepimp_skip_open_name_wp
#assert_std3 brep_stepimp_parse_ref_wp
#assert_std3 brep_stepimp_parse_bool_wp
#assert_std3 brep_stepimp_find_complex_bspline_wp

end LeanQbe.T.Examples.BRep.Proofs
