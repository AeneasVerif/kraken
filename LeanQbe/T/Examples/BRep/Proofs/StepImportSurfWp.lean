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
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGeomWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportPointAxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportAx2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proof — `brep_stepimp_parse_surface` (`StepImportSurfWp.lean`)

100% Tier-1 full functional WP proof (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for function `23` (`brep_stepimp_parse_surface`, EXPORT 5) + `wp_call_stepimp_parse_surface`.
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

/-! ## 1. Reusable Call Combinator & Cell32/Surf Framing Helpers -/

public theorem wp_call_stepimp_parse_surface {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aIdx aEid aOut : Arg Val i64} {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_surface" brepStepimpParseSurfaceSpec)
    (hOutNe : outPtr ≠ 0#64) (hOutWrap : outPtr.toNat + 104 < 2 ^ 64)
    (hm : (region outPtr 104 ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (h1 : aIdx.val = idxPtr := by rfl) (h2 : aEid.val = eidBv := by rfl)
    (h3 : aOut.val = outPtr := by rfl)
    (hkNone : stepImpParseSurfPure raw ents eidBv.toNat = none →
      ∀ m', (region outPtr 104 ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpErrSyntaxRc, PUnit.unit)) m')
    (hkSome : ∀ s, stepImpParseSurfPure raw ents eidBv.toNat = some s →
      ∀ m', (StepImpSurfAt outPtr s ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 stepImpOkRc, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_surface" (aIdx, aEid, aOut, PUnit.unit) k) m := by
  cases hR : stepImpParseSurfPure raw ents eidBv.toNat with
  | none =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpErrSyntaxRc ∧ (region outPtr 104 ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseSurfaceSpec, vals]; rw [h1, h2, h3]
    right; refine ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | some s =>
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 stepImpOkRc ∧ (StepImpSurfAt outPtr s ⋆ R) m',
      X, ?_, fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSome s hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseSurfaceSpec, vals]; rw [h1, h2, h3]
    right; refine ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

public theorem wp_store_cell32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {v : Arg Val i32} {a : Arg Val i64} {p : BitVec 64} {old val : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (stepImpCell32 p old ⋆ R) m)
    (hA : a.val = p := by rfl) (hV : v.val = val := by rfl)
    (hk : ∀ m', (stepImpCell32 p val ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) v a k) m :=
  LeanQbe.T.wp_store_cell (t := i32) (by decide) (by rwa [hA])
    (fun m' hm1 => hk m' (by rwa [hA, hV] at hm1))

public theorem si_bv64_trunc32_ofNat (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod]

public theorem si_bv64_trunc32_u32 (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  rw [si_bv64_trunc32_ofNat]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

public theorem si_findComplex_bounds {raw : List UInt8} {st en q : Nat} {isSurf : Bool}
    (hEn : en ≤ raw.length) (h : stepImpFindComplexBSpline raw st en isSurf = some q) :
    st < q ∧ q ≤ raw.length := by
  have aux : ∀ f pos, st < pos →
      stepImpFindComplexBSplineFuel raw (en - 1) isSurf f pos = some q →
      st < q ∧ q ≤ raw.length := by
    intro f; induction f with
    | zero => intro _ _ hc; simp [stepImpFindComplexBSplineFuel] at hc
    | succ f' ih =>
      intro pos hGt hc; unfold stepImpFindComplexBSplineFuel at hc
      by_cases hLt : pos < en - 1
      · simp only [hLt, ↓reduceIte] at hc
        cases hW : stepImpSkipWs raw pos with
        | none => simp [hW] at hc
        | some p =>
          simp only [hW] at hc
          by_cases hPge : p ≥ en - 1
          · simp [hPge] at hc
          · simp only [hPge, ↓reduceIte] at hc
            cases hKw : stepImpKwEnd raw p with
            | none => simp [hKw] at hc
            | some kwEn =>
              simp only [hKw] at hc
              by_cases hKgt : kwEn > en - 1
              · simp [hKgt] at hc
              · simp only [hKgt, ↓reduceIte] at hc
                cases hW2 : stepImpSkipWs raw kwEn with
                | none => simp [hW2] at hc
                | some ap =>
                  simp only [hW2] at hc
                  by_cases hApBad : (decide (ap ≥ en - 1) || stepImpByteAt raw ap != 40) = true
                  · simp only [hApBad, ↓reduceIte] at hc; cases hc
                  · have hApLt : ap < en - 1 :=
                      Nat.lt_of_not_ge fun hge => hApBad (by simp [hge])
                    have hw1 := si_skipWs_bounds (by omega) hW
                    have hkw := si_kwEnd_bounds hKw
                    have hw2 := si_skipWs_bounds (by omega) hW2
                    simp only [Bool.eq_false_iff.mpr hApBad, Bool.false_eq_true, ↓reduceIte] at hc
                    split at hc
                    · simp only [Option.some.injEq] at hc; omega
                    · split at hc
                      · simp only [Option.some.injEq] at hc; omega
                      · cases hP : stepImpSkipParens raw ap with
                        | none => simp [hP] at hc
                        | some apEn =>
                          simp only [hP] at hc
                          by_cases hAgt : apEn > en - 1
                          · simp [hAgt] at hc
                          · simp only [hAgt, ↓reduceIte] at hc
                            have hp := stepImpSkipParens_bounds hP
                            exact ih apEn (by omega) hc
      · simp [hLt] at hc
  exact aux (en - st) (st + 1) (by omega) h

public theorem sep_cast {P Q : Mem 64 → Prop} {m : Mem 64}
    (hEq : P = Q) (h : P m) : Q m := hEq ▸ h

private theorem si_cell32_def (p : BitVec 64) (v : BitVec 32) :
    stepImpCell32 p v = cell (t := i32) p v := rfl

private theorem si_surf_def (p : BitVec 64) (s : StepImpSurfModel) :
    StepImpSurfAt p s =
      (stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
       stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
       stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
       stepImpCell32 (p + 12#64) 0#32 ⋆
       StepImpAx2At (p + 16#64) s.ax2 ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6)) := rfl

private theorem si_u64End_err {raw : List UInt8} (hMax : raw.length ≤ stepImpMaxLen) :
    stepImpU64End raw stepImpErr.toNat = none := by
  have hGe : ¬ (stepImpErr.toNat < raw.length) := by
    unfold stepImpErr stepImpMaxLen at *; simp; omega
  unfold stepImpU64End stepImpU64EndFuel; simp [hGe]

private theorem si_region104_to_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 104 ⋆ R) m) :
    ∃ (u0 u1 u2 u3 : BitVec 32) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64),
      (stepImpCell32 p u0 ⋆ stepImpCell32 (p + 4#64) u1 ⋆
       stepImpCell32 (p + 8#64) u2 ⋆ stepImpCell32 (p + 12#64) u3 ⋆
       cell64 (p + 16#64) w0 ⋆ cell64 (p + 24#64) w1 ⋆ cell64 (p + 32#64) w2 ⋆
       cell64 (p + 40#64) w3 ⋆ cell64 (p + 48#64) w4 ⋆ cell64 (p + 56#64) w5 ⋆
       cell64 (p + 64#64) w6 ⋆ cell64 (p + 72#64) w7 ⋆ cell64 (p + 80#64) w8 ⋆
       cell64 (p + 88#64) w9 ⋆ cell64 (p + 96#64) w10 ⋆ R) m := by
  rw [region104_split_surf, region16_split_4u32, region72_split_ax2,
    region24_split, region24_split, region24_split] at h
  simp only [BitVec.add_assoc,
    show (16#64 + 8#64 : BitVec 64) = 24#64 from rfl,
    show (16#64 + 16#64 : BitVec 64) = 32#64 from rfl,
    show (16#64 + 24#64 : BitVec 64) = 40#64 from rfl,
    show (40#64 + 8#64 : BitVec 64) = 48#64 from rfl,
    show (40#64 + 16#64 : BitVec 64) = 56#64 from rfl,
    show (16#64 + 48#64 : BitVec 64) = 64#64 from rfl,
    show (64#64 + 8#64 : BitVec 64) = 72#64 from rfl,
    show (64#64 + 16#64 : BitVec 64) = 80#64 from rfl] at h
  have hFlat : (region p 4 ⋆ (region (p + 4#64) 4 ⋆ (region (p + 8#64) 4 ⋆ (region (p + 12#64) 4 ⋆
      (stepImpSlot64 (p + 16#64) ⋆ (stepImpSlot64 (p + 24#64) ⋆ (stepImpSlot64 (p + 32#64) ⋆
       (stepImpSlot64 (p + 40#64) ⋆ (stepImpSlot64 (p + 48#64) ⋆ (stepImpSlot64 (p + 56#64) ⋆
        (stepImpSlot64 (p + 64#64) ⋆ (stepImpSlot64 (p + 72#64) ⋆ (stepImpSlot64 (p + 80#64) ⋆
         (stepImpSlot64 (p + 88#64) ⋆ (stepImpSlot64 (p + 96#64) ⋆ R))))))))))))))) m :=
    sep_cast (by sep_perm!) h
  -- Recursively unpack right-nested list via sep_iff
  obtain ⟨m0, r0, hu0, hd0, h0, hr0⟩ := sep_iff.mp hFlat
  obtain ⟨u0, hu0c⟩ := region_to_cell_bits (b := 4) h0
  obtain ⟨m1, r1, hu1, hd1, h1, hr1⟩ := sep_iff.mp hr0
  obtain ⟨u1, hu1c⟩ := region_to_cell_bits (b := 4) h1
  obtain ⟨m2, r2, hu2, hd2, h2, hr2⟩ := sep_iff.mp hr1
  obtain ⟨u2, hu2c⟩ := region_to_cell_bits (b := 4) h2
  obtain ⟨m3, r3, hu3, hd3, h3, hr3⟩ := sep_iff.mp hr2
  obtain ⟨u3, hu3c⟩ := region_to_cell_bits (b := 4) h3
  obtain ⟨m4, r4, hu4, hd4, ⟨w0, h4⟩, hr4⟩ := sep_iff.mp hr3
  obtain ⟨m5, r5, hu5, hd5, ⟨w1, h5⟩, hr5⟩ := sep_iff.mp hr4
  obtain ⟨m6, r6, hu6, hd6, ⟨w2, h6⟩, hr6⟩ := sep_iff.mp hr5
  obtain ⟨m7, r7, hu7, hd7, ⟨w3, h7⟩, hr7⟩ := sep_iff.mp hr6
  obtain ⟨m8, r8, hu8, hd8, ⟨w4, h8⟩, hr8⟩ := sep_iff.mp hr7
  obtain ⟨m9, r9, hu9, hd9, ⟨w5, h9⟩, hr9⟩ := sep_iff.mp hr8
  obtain ⟨m10, r10, hu10, hd10, ⟨w6, h10⟩, hr10⟩ := sep_iff.mp hr9
  obtain ⟨m11, r11, hu11, hd11, ⟨w7, h11⟩, hr11⟩ := sep_iff.mp hr10
  obtain ⟨m12, r12, hu12, hd12, ⟨w8, h12⟩, hr12⟩ := sep_iff.mp hr11
  obtain ⟨m13, r13, hu13, hd13, ⟨w9, h13⟩, hr13⟩ := sep_iff.mp hr12
  obtain ⟨m14, r14, hu14, hd14, ⟨w10, h14⟩, hr14⟩ := sep_iff.mp hr13
  have hRight : (stepImpCell32 p u0 ⋆ (stepImpCell32 (p + 4#64) u1 ⋆
      (stepImpCell32 (p + 8#64) u2 ⋆ (stepImpCell32 (p + 12#64) u3 ⋆
       (cell64 (p + 16#64) w0 ⋆ (cell64 (p + 24#64) w1 ⋆ (cell64 (p + 32#64) w2 ⋆
        (cell64 (p + 40#64) w3 ⋆ (cell64 (p + 48#64) w4 ⋆ (cell64 (p + 56#64) w5 ⋆
         (cell64 (p + 64#64) w6 ⋆ (cell64 (p + 72#64) w7 ⋆ (cell64 (p + 80#64) w8 ⋆
          (cell64 (p + 88#64) w9 ⋆ (cell64 (p + 96#64) w10 ⋆ R))))))))))))))) m :=
    sep_iff.mpr ⟨m0, r0, hu0, hd0, hu0c,
      sep_iff.mpr ⟨m1, r1, hu1, hd1, hu1c,
        sep_iff.mpr ⟨m2, r2, hu2, hd2, hu2c,
          sep_iff.mpr ⟨m3, r3, hu3, hd3, hu3c,
            sep_iff.mpr ⟨m4, r4, hu4, hd4, h4,
              sep_iff.mpr ⟨m5, r5, hu5, hd5, h5,
                sep_iff.mpr ⟨m6, r6, hu6, hd6, h6,
                  sep_iff.mpr ⟨m7, r7, hu7, hd7, h7,
                    sep_iff.mpr ⟨m8, r8, hu8, hd8, h8,
                      sep_iff.mpr ⟨m9, r9, hu9, hd9, h9,
                        sep_iff.mpr ⟨m10, r10, hu10, hd10, h10,
                          sep_iff.mpr ⟨m11, r11, hu11, hd11, h11,
                            sep_iff.mpr ⟨m12, r12, hu12, hd12, h12,
                              sep_iff.mpr ⟨m13, r13, hu13, hd13, h13,
                                sep_iff.mpr ⟨m14, r14, hu14, hd14, h14, hr14⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨u0, u1, u2, u3, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
    sep_cast (by sep_perm!) hRight⟩

private theorem si_surf_eq_cells (p : BitVec 64) (s : StepImpSurfModel) :
    StepImpSurfAt p s =
      (stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
       stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
       stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
       stepImpCell32 (p + 12#64) 0#32 ⋆
       cell64 (p + 16#64) (BitVec.ofInt 64 s.ax2.orig.xS6) ⋆
       cell64 (p + 24#64) (BitVec.ofInt 64 s.ax2.orig.yS6) ⋆
       cell64 (p + 32#64) (BitVec.ofInt 64 s.ax2.orig.zS6) ⋆
       cell64 (p + 40#64) (BitVec.ofInt 64 s.ax2.ax.xS6) ⋆
       cell64 (p + 48#64) (BitVec.ofInt 64 s.ax2.ax.yS6) ⋆
       cell64 (p + 56#64) (BitVec.ofInt 64 s.ax2.ax.zS6) ⋆
       cell64 (p + 64#64) (BitVec.ofInt 64 s.ax2.refDir.xS6) ⋆
       cell64 (p + 72#64) (BitVec.ofInt 64 s.ax2.refDir.yS6) ⋆
       cell64 (p + 80#64) (BitVec.ofInt 64 s.ax2.refDir.zS6) ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6)) := by
  have hAx : StepImpAx2At (p + 16#64) s.ax2 =
      (cell64 (p + 16#64) (BitVec.ofInt 64 s.ax2.orig.xS6) ⋆
       cell64 (p + 24#64) (BitVec.ofInt 64 s.ax2.orig.yS6) ⋆
       cell64 (p + 32#64) (BitVec.ofInt 64 s.ax2.orig.zS6) ⋆
       cell64 (p + 40#64) (BitVec.ofInt 64 s.ax2.ax.xS6) ⋆
       cell64 (p + 48#64) (BitVec.ofInt 64 s.ax2.ax.yS6) ⋆
       cell64 (p + 56#64) (BitVec.ofInt 64 s.ax2.ax.zS6) ⋆
       cell64 (p + 64#64) (BitVec.ofInt 64 s.ax2.refDir.xS6) ⋆
       cell64 (p + 72#64) (BitVec.ofInt 64 s.ax2.refDir.yS6) ⋆
       cell64 (p + 80#64) (BitVec.ofInt 64 s.ax2.refDir.zS6)) := by
    have hV0 : StepImpVec3At (p + 16#64) s.ax2.orig =
        (cell64 (p + 16#64) (BitVec.ofInt 64 s.ax2.orig.xS6) ⋆
         cell64 (p + 24#64) (BitVec.ofInt 64 s.ax2.orig.yS6) ⋆
         cell64 (p + 32#64) (BitVec.ofInt 64 s.ax2.orig.zS6)) := by
      funext m'; unfold StepImpVec3At; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hV1 : StepImpVec3At (p + 16#64 + 24#64) s.ax2.ax =
        (cell64 (p + 40#64) (BitVec.ofInt 64 s.ax2.ax.xS6) ⋆
         cell64 (p + 48#64) (BitVec.ofInt 64 s.ax2.ax.yS6) ⋆
         cell64 (p + 56#64) (BitVec.ofInt 64 s.ax2.ax.zS6)) := by
      funext m'; unfold StepImpVec3At
      rw [BitVec.add_assoc, show (16#64 + 24#64 : BitVec 64) = 40#64 from rfl,
        BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hV2 : StepImpVec3At (p + 16#64 + 48#64) s.ax2.refDir =
        (cell64 (p + 64#64) (BitVec.ofInt 64 s.ax2.refDir.xS6) ⋆
         cell64 (p + 72#64) (BitVec.ofInt 64 s.ax2.refDir.yS6) ⋆
         cell64 (p + 80#64) (BitVec.ofInt 64 s.ax2.refDir.zS6)) := by
      funext m'; unfold StepImpVec3At
      rw [BitVec.add_assoc, show (16#64 + 48#64 : BitVec 64) = 64#64 from rfl,
        BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hA0 : StepImpAx2At (p + 16#64) s.ax2 =
        (StepImpVec3At (p + 16#64) s.ax2.orig ⋆
         StepImpVec3At (p + 16#64 + 24#64) s.ax2.ax ⋆
         StepImpVec3At (p + 16#64 + 48#64) s.ax2.refDir) := rfl
    rw [hA0, hV0, hV1, hV2]; sep_perm!
  have hS0 : StepImpSurfAt p s =
      (stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
       stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
       stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
       stepImpCell32 (p + 12#64) 0#32 ⋆
       StepImpAx2At (p + 16#64) s.ax2 ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6)) := rfl
  rw [hS0, hAx]; sep_perm!

private theorem si_surf_to_r104 {p : BitVec 64} {s : StepImpSurfModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpSurfAt p s ⋆ R) m) : (region p 104 ⋆ R) m :=
  sep_mono (fun _ hs => surf_to_region104 hs) h

private theorem si_surf_focus_ax2 {p : BitVec 64} {s : StepImpSurfModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpSurfAt p s ⋆ R) m) :
    (region (p + 16#64) 72 ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32) ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) m := by
  have h1 : (StepImpSurfAt p s ⋆ R) =
      (StepImpAx2At (p + 16#64) s.ax2 ⋆
        ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
          stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
          stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
          stepImpCell32 (p + 12#64) 0#32) ⋆
         cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
         cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) := by
    change ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
      stepImpCell32 (p + 12#64) 0#32 ⋆
      StepImpAx2At (p + 16#64) s.ax2 ⋆
      cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
      cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6)) ⋆ R) = _
    sep_perm!
  exact sep_mono (fun _ ha => ax2_to_region72 ha) (h1 ▸ h)

private theorem si_surf_unfocus_ax2 {p : BitVec 64} {k u v : Nat} {r1 r2 : Int}
    {ax : StepImpAx2Model} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (StepImpAx2At (p + 16#64) ax ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 k) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 u) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 v) ⋆
        stepImpCell32 (p + 12#64) 0#32) ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 r1) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 r2) ⋆ R)) m) :
    (StepImpSurfAt p { kind := k, auxU := u, auxV := v, ax2 := ax, r1S6 := r1, r2S6 := r2 } ⋆
      R) m := by
  rw [si_surf_def]
  exact sep_cast (by sep_perm!) h

private theorem si_surf_fail_ax2 {p : BitVec 64} {k u v : Nat} {r1 r2 : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region (p + 16#64) 72 ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 k) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 u) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 v) ⋆
        stepImpCell32 (p + 12#64) 0#32) ⋆
       cell64 (p + 88#64) (BitVec.ofInt 64 r1) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 r2) ⋆ R)) m) :
    (region p 104 ⋆ R) m := by
  have hHead : ∀ m', (stepImpCell32 p (BitVec.ofNat 32 k) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 u) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 v) ⋆
      stepImpCell32 (p + 12#64) 0#32) m' → region p 16 m' := by
    intro m' hm'
    rw [region16_split_4u32]
    exact sep_mono (fun _ h1 => sep_mono (fun _ h2 =>
      sep_mono (fun _ h3 => cell_to_region (b := 4) h3)
        (sep_mono_r (fun _ h4 => cell_to_region (b := 4) h4) h2))
      (sep_mono_r (fun _ h5 => cell_to_region (b := 4) h5) h1))
      (sep_mono_r (fun _ h6 => cell_to_region (b := 4) h6) hm')
  have h0 : ((stepImpCell32 p (BitVec.ofNat 32 k) ⋆
      stepImpCell32 (p + 4#64) (BitVec.ofNat 32 u) ⋆
      stepImpCell32 (p + 8#64) (BitVec.ofNat 32 v) ⋆
      stepImpCell32 (p + 12#64) 0#32) ⋆
      (cell64 (p + 88#64) (BitVec.ofInt 64 r1) ⋆
       (cell64 (p + 96#64) (BitVec.ofInt 64 r2) ⋆
        (region (p + 16#64) 72 ⋆ R)))) m := sep_cast (by sep_perm!) h
  have h1 : (region p 16 ⋆ (stepImpSlot64 (p + 88#64) ⋆
      (stepImpSlot64 (p + 96#64) ⋆ (region (p + 16#64) 72 ⋆ R)))) m :=
    sep_mono hHead (sep_mono_r (fun _ ha =>
      sep_mono (fun _ hb => ⟨_, hb⟩) (sep_mono_r (fun _ hc =>
        sep_mono (fun _ hd => ⟨_, hd⟩) hc) ha)) h0)
  rw [region104_split_surf]
  exact sep_cast (by sep_perm!) h1

private theorem si_surf_focus_r1 {p : BitVec 64} {s : StepImpSurfModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpSurfAt p s ⋆ R) m) :
    (stepImpSlot64 (p + 88#64) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) m := by
  rw [si_surf_def] at h
  have h0 : (cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) m := sep_cast (by sep_perm!) h
  exact sep_mono (fun _ hc => ⟨_, hc⟩) h0

private theorem si_surf_unfocus_r1 {p : BitVec 64} {s : StepImpSurfModel} {r1 : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (p + 88#64) (BitVec.ofInt 64 r1) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) m) :
    (StepImpSurfAt p { s with r1S6 := r1 } ⋆ R) m := by
  rw [si_surf_def]
  exact sep_cast (by sep_perm!) h

private theorem si_surf_fail_r1 {p : BitVec 64} {s : StepImpSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (stepImpSlot64 (p + 88#64) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) m) :
    (region p 104 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv⟩, hm2⟩ := sep_iff.mp h
  have h1 : (cell64 (p + 88#64) (BitVec.ofInt 64 v.toInt) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2) ⋆
       cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆ R)) m := by
    rw [BitVec.ofInt_toInt]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hv, hm2⟩
  exact si_surf_to_r104 (si_surf_unfocus_r1 h1)

private theorem si_surf_focus_r2 {p : BitVec 64} {s : StepImpSurfModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (StepImpSurfAt p s ⋆ R) m) :
    (stepImpSlot64 (p + 96#64) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2 ⋆
        cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6)) ⋆ R)) m := by
  rw [si_surf_def] at h
  have h0 : (cell64 (p + 96#64) (BitVec.ofInt 64 s.r2S6) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2 ⋆
        cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6)) ⋆ R)) m := sep_cast (by sep_perm!) h
  exact sep_mono (fun _ hc => ⟨_, hc⟩) h0

private theorem si_surf_unfocus_r2 {p : BitVec 64} {s : StepImpSurfModel} {r2 : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (p + 96#64) (BitVec.ofInt 64 r2) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2 ⋆
        cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6)) ⋆ R)) m) :
    (StepImpSurfAt p { s with r2S6 := r2 } ⋆ R) m := by
  rw [si_surf_def]
  exact sep_cast (by sep_perm!) h

private theorem si_surf_fail_r2 {p : BitVec 64} {s : StepImpSurfModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (stepImpSlot64 (p + 96#64) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2 ⋆
        cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6)) ⋆ R)) m) :
    (region p 104 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv⟩, hm2⟩ := sep_iff.mp h
  have h1 : (cell64 (p + 96#64) (BitVec.ofInt 64 v.toInt) ⋆
      ((stepImpCell32 p (BitVec.ofNat 32 s.kind) ⋆
        stepImpCell32 (p + 4#64) (BitVec.ofNat 32 s.auxU) ⋆
        stepImpCell32 (p + 8#64) (BitVec.ofNat 32 s.auxV) ⋆
        stepImpCell32 (p + 12#64) 0#32 ⋆
        StepImpAx2At (p + 16#64) s.ax2 ⋆
        cell64 (p + 88#64) (BitVec.ofInt 64 s.r1S6)) ⋆ R)) m := by
    rw [BitVec.ofInt_toInt]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hv, hm2⟩
  exact si_surf_to_r104 (si_surf_unfocus_r2 h1)

/-! ## 2. Modular Pure Helpers & Branch WP Lemmas -/

private noncomputable def siSurfAnalyticPure (raw : List UInt8) (ents : List StepImpEntModel)
    (ent : StepImpEntModel) : Option StepImpSurfModel := do
  let k := ent.kind
  let p0 ← stepImpSkipOpenName raw ent.payloadOff
  let (axId, p1) ← stepImpParseRef raw p0
  let ax2 ← stepImpParseAx2Pure raw ents axId
  let p2 ← stepImpSkipWs raw p1
  if k == stepImpKPlane then
    let _ ← stepImpMatchChunk raw p2 41 1
    some { kind := k, auxU := 0, auxV := 0, ax2 := ax2, r1S6 := 0, r2S6 := 0 }
  else
    let p3 ← stepImpMatchChunk raw p2 44 1
    let p4 ← stepImpSkipWs raw p3
    let (r1, p5) ← stepImpParseFixedS6Core raw p4
    let p6 ← stepImpSkipWs raw p5
    if k == stepImpKConicalSurface || k == stepImpKToroidalSurface then
      let p7 ← stepImpMatchChunk raw p6 44 1
      let p8 ← stepImpSkipWs raw p7
      let (r2, p9) ← stepImpParseFixedS6Core raw p8
      let p10 ← stepImpSkipWs raw p9
      let _ ← stepImpMatchChunk raw p10 41 1
      some { kind := k, auxU := 0, auxV := 0, ax2 := ax2, r1S6 := r1, r2S6 := r2 }
    else
      let _ ← stepImpMatchChunk raw p6 41 1
      some { kind := k, auxU := 0, auxV := 0, ax2 := ax2, r1S6 := r1, r2S6 := 0 }

private noncomputable def siSurfBSplineTail (raw : List UInt8) (k : Nat) (p0 : Nat) :
    Option StepImpSurfModel := do
  let p1 ← stepImpSkipWs raw p0
  let uEn ← stepImpU64End raw p1
  let ud := stepImpU64Val raw p1 uEn
  let p2 ← stepImpSkipWs raw uEn
  let p3 ← stepImpMatchChunk raw p2 44 1
  let p4 ← stepImpSkipWs raw p3
  let vEn ← stepImpU64End raw p4
  let vd := stepImpU64Val raw p4 vEn
  some { kind := k, auxU := ud % 2 ^ 32, auxV := vd % 2 ^ 32,
         ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0 }

private noncomputable def siSurfOtherPure (raw : List UInt8) (ent : StepImpEntModel) :
    Option StepImpSurfModel := do
  let p0 ← stepImpSkipOpenName raw ent.payloadOff
  let (id1, p1) ← stepImpParseRef raw p0
  let p2 ← stepImpSkipWs raw p1
  let p3 ← stepImpMatchChunk raw p2 44 1
  let (id2, _) ← stepImpParseRef raw p3
  some { kind := ent.kind, auxU := id1, auxV := id2,
         ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0 }

private theorem si_parseSurfPure_eq {raw : List UInt8} {ents : List StepImpEntModel} {eid : Nat}
    (hMax : raw.length ≤ stepImpMaxLen) (hEntMax : ents.length ≤ stepImpMaxEnts) :
    stepImpParseSurfPure raw ents eid = (do
      let ei ← stepImpFindEntity ents eid
      let ent := ents.getD ei default
      let k := ent.kind
      if k == stepImpKPlane || k == stepImpKCylindricalSurface ||
         k == stepImpKConicalSurface || k == stepImpKSphericalSurface ||
         k == stepImpKToroidalSurface then
        siSurfAnalyticPure raw ents ent
      else if k == stepImpKBSplineSurface then
        let p0 ←
          match stepImpSkipOpenName raw ent.payloadOff with
          | some p => some p
          | none =>
            if ent.payloadOff + ent.payloadLen ≤ raw.length && ent.payloadLen ≥ 2 then
              stepImpFindComplexBSpline raw ent.payloadOff (ent.payloadOff + ent.payloadLen) true
            else none
        siSurfBSplineTail raw k p0
      else if k == stepImpKSurfaceOther then
        siSurfOtherPure raw ent
      else none) := by
  unfold stepImpParseSurfPure
  simp only [show ¬ (raw.length > stepImpMaxLen) by omega,
    show ¬ (ents.length > stepImpMaxEnts) by omega, decide_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  unfold siSurfAnalyticPure siSurfBSplineTail siSurfOtherPure
  cases stepImpFindEntity ents eid with
  | none => rfl
  | some ei =>
    dsimp only [bind, Option.bind]
    split
    · rfl
    · split
      · cases stepImpSkipOpenName raw (ents.getD ei default).payloadOff <;> rfl
      · rfl

/-- Helper for the `B_SPLINE_SURFACE_WITH_KNOTS` `(u_deg, v_deg)` tail after `p0`. -/
private theorem wp_surf_bspline_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr outPtr p0Bv : BitVec 64} {raw : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {hE1 hE2 : Ty.bool = i64.mask}
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec)
    (hMax : raw.length ≤ stepImpMaxLen)
    (hp0 : p0Bv = stepImpErr ∨ p0Bv.toNat ≤ raw.length)
    (hm : (StepImpSurfAt outPtr
      { kind := k, auxU := 0, auxV := 0, ax2 := stepImpZeroAx2, r1S6 := 0, r2S6 := 0 } ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hPost : match (if p0Bv = stepImpErr then none else siSurfBSplineTail raw k p0Bv.toNat) with
      | none => ∀ m', (region outPtr 104 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some s => ∀ m', (StepImpSurfAt outPtr s ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p0Bv, ()) fun r1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_u64_end"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r1.1, ()) fun rUe =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hE1)
        (Arg.var rUe.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_u64_val"
          (Arg.var bufPtr, Arg.var r1.1, Arg.var rUe.1, ()) fun rUd =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var rUe.1, ()) fun r2 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r2.1,
           Arg.imm 44, Arg.imm 1, ()) fun r3 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r3.1, ()) fun r4 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_u64_end"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r4.1, ()) fun rVe =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hE2)
          (Arg.var rVe.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_u64_val"
            (Arg.var bufPtr, Arg.var r4.1, Arg.var rVe.1, ()) fun rVd =>
          Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var rUd.1, ())) fun tU =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var outPtr, Arg.imm 4, ())) fun pU =>
          Expr.store (t := i32) (Arg.var tU.1) (Arg.var pU.1)
            (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var rVd.1, ())) fun tV =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 8, ())) fun pV =>
            Expr.store (t := i32) (Arg.var tV.1) (Arg.var pV.1)
              (Expr.ret (Arg.imm 1, ())))))) m := by
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hBufM := si_ro_lift_buf hRo m hm
  rcases hp0 with hErr | h0le
  · subst hErr
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := stepImpErr)
    dsimp only [Arg.val]
    rw [si_u64End_err hMax]; simp only [stepImpOptOffBv, stepImpErr]
    sym => fsteps_nogrp; ftactic =>
    exact si_surf_to_r104 hm
  · have h0ne := si_bv64_ne_err h0le hMax
    simp only [h0ne, ↓reduceIte] at hPost
    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (posBv := p0Bv) (Or.inr h0le)
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]
    cases h1 : stepImpSkipWs raw p0Bv.toNat with
    | none =>
      simp only [stepImpOptOffBv]
      apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := stepImpErr)
      dsimp only [Arg.val]
      rw [si_u64End_err hMax]; simp only [stepImpOptOffBv, stepImpErr]
      sym => fsteps_nogrp; ftactic =>
      unfold siSurfBSplineTail at hPost; simp only [h1, bind, Option.bind] at hPost
      exact hPost m (si_surf_to_r104 hm)
    | some p1 =>
      simp only [stepImpOptOffBv]
      have h1b := si_skipWs_bounds h0le h1
      have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
      apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := BitVec.ofNat 64 p1)
      dsimp only [Arg.val]; rw [h1nat]
      cases hUe : stepImpU64End raw p1 with
      | none =>
        simp only [stepImpOptOffBv, stepImpErr]
        sym => fsteps_nogrp; ftactic =>
        unfold siSurfBSplineTail at hPost; simp only [h1, hUe, bind, Option.bind] at hPost
        exact hPost m (si_surf_to_r104 hm)
      | some uEn =>
        simp only [stepImpOptOffBv]
        have hUb := si_u64End_bounds hUe
        have hUNe := si_bv64_ofNat_ne_err hUb.2.1 hMax
        have hUNat := si_bv64_ofNat_toNat (n := uEn) (by omega)
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_stepimp_u64_val hU64Val hBufM
          (stBv := BitVec.ofNat 64 p1) (enBv := BitVec.ofNat 64 uEn)
          (by rw [h1nat, hUNat]; omega) (by rw [hUNat]; exact hUb.2.1)
          (by rw [h1nat, hUNat]; exact hUb.2.2.1)
          (fun j hj1 hj2 => (hUb.2.2.2 j (by rwa [h1nat] at hj1) (by rwa [hUNat] at hj2)).1)
        dsimp only [Arg.val]; rw [h1nat, hUNat]
        apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
          (posBv := BitVec.ofNat 64 uEn) (Or.inr (by rw [hUNat]; exact hUb.2.1))
        dsimp only [Arg.val]; simp only [hUNe, ↓reduceIte]; rw [hUNat]
        cases h2 : stepImpSkipWs raw uEn with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (Or.inl rfl)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := stepImpErr)
          dsimp only [Arg.val]
          rw [si_u64End_err hMax]; simp only [stepImpOptOffBv, stepImpErr]
          sym => fsteps_nogrp; ftactic =>
          unfold siSurfBSplineTail at hPost; simp only [h1, hUe, h2, bind, Option.bind] at hPost
          exact hPost m (si_surf_to_r104 hm)
        | some p2 =>
          simp only [stepImpOptOffBv]
          have h2b := si_skipWs_bounds hUb.2.1 h2
          have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
          have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
          apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := BitVec.ofNat 64 p2)
          dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
          simp only [show (44 : BitVec 64).toNat = 44 from rfl,
            show (1 : BitVec 64).toNat = 1 from rfl]
          cases h3 : stepImpMatchChunk raw p2 44 1 with
          | none =>
            simp only [stepImpOptOffBv]
            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM (Or.inl rfl)
            dsimp only [Arg.val]; simp only [↓reduceIte]
            apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := stepImpErr)
            dsimp only [Arg.val]
            rw [si_u64End_err hMax]; simp only [stepImpOptOffBv, stepImpErr]
            sym => fsteps_nogrp; ftactic =>
            unfold siSurfBSplineTail at hPost
            simp only [h1, hUe, h2, h3, bind, Option.bind] at hPost
            exact hPost m (si_surf_to_r104 hm)
          | some p3 =>
            simp only [stepImpOptOffBv]
            have h3b := si_matchChunk_bounds h3
            have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
            have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
              (posBv := BitVec.ofNat 64 p3) (Or.inr (by rw [h3nat]; exact h3b.2))
            dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
            cases h4 : stepImpSkipWs raw p3 with
            | none =>
              simp only [stepImpOptOffBv]
              apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := stepImpErr)
              dsimp only [Arg.val]
              rw [si_u64End_err hMax]; simp only [stepImpOptOffBv, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold siSurfBSplineTail at hPost
              simp only [h1, hUe, h2, h3, h4, bind, Option.bind] at hPost
              exact hPost m (si_surf_to_r104 hm)
            | some p4 =>
              simp only [stepImpOptOffBv]
              have h4b := si_skipWs_bounds h3b.2 h4
              have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
              apply wp_call_stepimp_u64_end hU64End hLenEq hBufM (posBv := BitVec.ofNat 64 p4)
              dsimp only [Arg.val]; rw [h4nat]
              cases hVe : stepImpU64End raw p4 with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                unfold siSurfBSplineTail at hPost
                simp only [h1, hUe, h2, h3, h4, hVe, bind, Option.bind] at hPost
                exact hPost m (si_surf_to_r104 hm)
              | some vEn =>
                simp only [stepImpOptOffBv]
                have hVb := si_u64End_bounds hVe
                have hVNe := si_bv64_ofNat_ne_err hVb.2.1 hMax
                have hVNat := si_bv64_ofNat_toNat (n := vEn) (by omega)
                sym => fsteps_nogrp; ftactic =>
                apply wp_call_stepimp_u64_val hU64Val hBufM
                  (stBv := BitVec.ofNat 64 p4) (enBv := BitVec.ofNat 64 vEn)
                  (by rw [h4nat, hVNat]; omega) (by rw [hVNat]; exact hVb.2.1)
                  (by rw [h4nat, hVNat]; exact hVb.2.2.1)
                  (fun j hj1 hj2 => (hVb.2.2.2 j (by rwa [h4nat] at hj1) (by rwa [hVNat] at hj2)).1)
                dsimp only [Arg.val]; rw [h4nat, hVNat]
                have hmU : (cell (t := i32) (outPtr + 4#64) 0#32 ⋆
                    (cell (t := i32) (outPtr + 8#64) 0#32 ⋆
                     (stepImpCell32 outPtr (BitVec.ofNat 32 k) ⋆
                      stepImpCell32 (outPtr + 12#64) 0#32 ⋆
                      StepImpAx2At (outPtr + 16#64) stepImpZeroAx2 ⋆
                      cell64 (outPtr + 88#64) 0#64 ⋆
                      cell64 (outPtr + 96#64) 0#64 ⋆ R))) m := by
                  rw [si_surf_def] at hm
                  simp only [si_cell32_def] at hm ⊢
                  exact sep_cast (by sep_perm!) hm
                clear hm
                sym => fsteps_nogrp; ftactic =>
                rename_i mF hmF
                unfold siSurfBSplineTail at hPost
                simp only [h1, hUe, h2, h3, h4, hVe, bind, Option.bind] at hPost
                apply hPost mF
                rw [si_bv64_trunc32_ofNat, si_bv64_trunc32_ofNat] at hmF
                rw [si_surf_def]; simp only [si_cell32_def] at hmF ⊢
                exact sep_cast (by sep_perm!) hmF

/-- Helper for `STEPIMP_K_SURFACE_OTHER` (`SURFACE_OF_REVOLUTION` / `LINEAR_EXTRUSION`). -/
private theorem wp_surf_other {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {bufPtr outPtr poffBv : BitVec 64} {raw : List UInt8} {ent : StepImpEntModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    {hE1 hE2 : Ty.bool = i64.mask}
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hMax : raw.length ≤ stepImpMaxLen)
    (hPoNat : poffBv.toNat = ent.payloadOff) (hPoLe : ent.payloadOff ≤ raw.length)
    (hm : (StepImpSurfAt outPtr
      { kind := ent.kind, auxU := 0, auxV := 0, ax2 := stepImpZeroAx2,
        r1S6 := 0, r2S6 := 0 } ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hPost : match siSurfOtherPure raw ent with
      | none => ∀ m', (region outPtr 104 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some s => ∀ m', (StepImpSurfAt outPtr s ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var poffBv, ()) fun r0 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r0.1, ()) fun rf1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hE1)
        (Arg.var rf1.1, Arg.imm 0, ())) fun c1 =>
      Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
          (Arg.var rf1.1, Arg.imm 32, ())) fun p1 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var p1.1, ()) fun r2 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r2.1,
           Arg.imm 44, Arg.imm 1, ()) fun r3 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 raw.length), Arg.var r3.1, ()) fun rf2 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool hE2)
          (Arg.var rf2.1, Arg.imm 0, ())) fun c2 =>
        Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
            (Arg.var rf1.1, Arg.imm 0xFFFFFFFF#64, ())) fun id1 =>
          Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var id1.1, ())) fun t1 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var outPtr, Arg.imm 4, ())) fun pU =>
          Expr.store (t := i32) (Arg.var t1.1) (Arg.var pU.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
              (Arg.var rf2.1, Arg.imm 0xFFFFFFFF#64, ())) fun id2 =>
            Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var id2.1, ())) fun t2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 8, ())) fun pV =>
            Expr.store (t := i32) (Arg.var t2.1) (Arg.var pV.1)
              (Expr.ret (Arg.imm 1, ())))))) m := by
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hBufM := si_ro_lift_buf hRo m hm
  have hPoNe := si_bv64_ne_err (p := poffBv) (by rw [hPoNat]; exact hPoLe) hMax
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufM (posBv := poffBv)
    (Or.inr (by rw [hPoNat]; exact hPoLe))
  dsimp only [Arg.val]; simp only [hPoNe, ↓reduceIte]; rw [hPoNat]
  cases h0 : stepImpSkipOpenName raw ent.payloadOff with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    unfold siSurfOtherPure at hPost; simp only [h0, bind, Option.bind] at hPost
    exact hPost m (si_surf_to_r104 hm)
  | some p0 =>
    simp only [stepImpOptOffBv]
    have h0b := si_skipOpenName_bounds hPoLe h0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
      (posBv := BitVec.ofNat 64 p0) (Or.inr (by rw [h0nat]; exact h0b.2))
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
    cases hRf1 : stepImpParseRef raw p0 with
    | none =>
      simp only [stepImpOptRefBv]
      sym => fsteps_nogrp; ftactic =>
      unfold siSurfOtherPure at hPost; simp only [h0, hRf1, bind, Option.bind] at hPost
      exact hPost m (si_surf_to_r104 hm)
    | some pr1 =>
      rcases pr1 with ⟨id1, p1⟩
      simp only [stepImpOptRefBv]
      have h1b := si_parseRef_bounds h0b.2 hRf1
      have h1Ne := si_optRef_ne_zero (en := p1) h1b.1 h1b.2.1
      have h1Lo := si_bv64_pack32_lo (en := p1) h1b.2.1
      have h1Hi := si_bv64_pack32_shr (en := p1) (id := id1)
        (by unfold stepImpMaxLen at hMax; omega) h1b.2.1
      sym => fsteps_nogrp; ftactic =>
      have hSh32 : (32 : BitVec 64) = 32#64 := rfl
      have hP1Ne := si_bv64_ne_err
        (p := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) ||| BitVec.ofNat 64 id1) >>> (32 : BitVec 64))
        (by rw [hSh32, h1Hi]; exact h1b.2.2.2) hMax
      apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBufM
        (posBv := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) ||| BitVec.ofNat 64 id1) >>>
          (32 : BitVec 64))
        (Or.inr (by rw [hSh32, h1Hi]; exact h1b.2.2.2))
      dsimp only [Arg.val]; simp only [hP1Ne, ↓reduceIte]; rw [hSh32, h1Hi]
      cases h2 : stepImpSkipWs raw p1 with
      | none =>
        simp only [stepImpOptOffBv]
        apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := stepImpErr)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        sym => fsteps_nogrp; ftactic =>
        unfold siSurfOtherPure at hPost; simp only [h0, hRf1, h2, bind, Option.bind] at hPost
        exact hPost m (si_surf_to_r104 hm)
      | some p2 =>
        simp only [stepImpOptOffBv]
        have h2b := si_skipWs_bounds h1b.2.2.2 h2
        have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
        have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
        apply wp_call_stepimp_match_chunk hMatch hLenEq hBufM (posBv := BitVec.ofNat 64 p2)
        dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
        simp only [show (44 : BitVec 64).toNat = 44 from rfl,
          show (1 : BitVec 64).toNat = 1 from rfl]
        cases h3 : stepImpMatchChunk raw p2 44 1 with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM (Or.inl rfl)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          sym => fsteps_nogrp; ftactic =>
          unfold siSurfOtherPure at hPost; simp only [h0, hRf1, h2, h3, bind, Option.bind] at hPost
          exact hPost m (si_surf_to_r104 hm)
        | some p3 =>
          simp only [stepImpOptOffBv]
          have h3b := si_matchChunk_bounds h3
          have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
          have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
          apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufM
            (posBv := BitVec.ofNat 64 p3) (Or.inr (by rw [h3nat]; exact h3b.2))
          dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
          cases hRf2 : stepImpParseRef raw p3 with
          | none =>
            simp only [stepImpOptRefBv]
            sym => fsteps_nogrp; ftactic =>
            unfold siSurfOtherPure at hPost
            simp only [h0, hRf1, h2, h3, hRf2, bind, Option.bind] at hPost
            exact hPost m (si_surf_to_r104 hm)
          | some pr2 =>
            rcases pr2 with ⟨id2, p4⟩
            simp only [stepImpOptRefBv]
            have h4b := si_parseRef_bounds h3b.2 hRf2
            have h2Ne := si_optRef_ne_zero (en := p4) h4b.1 h4b.2.1
            have h2Lo := si_bv64_pack32_lo (en := p4) h4b.2.1
            have hmU : (cell (t := i32) (outPtr + 4#64) 0#32 ⋆
                (cell (t := i32) (outPtr + 8#64) 0#32 ⋆
                 (stepImpCell32 outPtr (BitVec.ofNat 32 ent.kind) ⋆
                  stepImpCell32 (outPtr + 12#64) 0#32 ⋆
                  StepImpAx2At (outPtr + 16#64) stepImpZeroAx2 ⋆
                  cell64 (outPtr + 88#64) 0#64 ⋆
                  cell64 (outPtr + 96#64) 0#64 ⋆ R))) m := by
              rw [si_surf_def] at hm
              simp only [si_cell32_def] at hm ⊢
              exact sep_cast (by sep_perm!) hm
            clear hm
            sym => fsteps_nogrp; ftactic =>
            rename_i mF hmF
            unfold siSurfOtherPure at hPost
            simp only [h0, hRf1, h2, h3, hRf2, bind, Option.bind] at hPost
            apply hPost mF
            have hTr1 : BitVec.setWidth 32 (((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
                BitVec.ofNat 64 id1) &&& 0xFFFFFFFF#64) = BitVec.ofNat 32 id1 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, h1Lo, BitVec.toNat_ofNat]
            have hTr2 : BitVec.setWidth 32 (((BitVec.ofNat 64 p4 <<< (32 : Nat)) |||
                BitVec.ofNat 64 id2) &&& 0xFFFFFFFF#64) = BitVec.ofNat 32 id2 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, h2Lo, BitVec.toNat_ofNat]
            rw [hTr1, hTr2] at hmF
            rw [si_surf_def]; simp only [si_cell32_def] at hmF ⊢
            exact sep_cast (by sep_perm!) hmF

private abbrev siSurfAnalyticExpr (idxPtr bufPtr outPtr kBv poffBv : BitVec 64)
    (rawLen : Nat) (h1 h2 h3 h4 h5 h6 h7 h8 h9 : Ty.bool = i64.mask) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_open_name"
    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var poffBv, ()) fun r0 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ref"
    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r0.1, ()) fun rf =>
  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
    (Arg.var rf.1, Arg.imm 0, ())) fun c1 =>
  Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ()))
    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.and i64)
      (Arg.var rf.1, Arg.imm 0xFFFFFFFF#64, ())) fun axId =>
    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
      (Arg.var outPtr, Arg.imm 16, ())) fun pAx =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_parse_ax2"
      (Arg.var idxPtr, Arg.var axId.1, Arg.var pAx.1, ()) fun rcAx =>
    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h2)
      (Arg.var rcAx.1, Arg.imm 1, ())) fun c2 =>
    Expr.jnz (Arg.var c2.1) (Expr.ret (Arg.imm 6, ()))
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
        (Arg.var rf.1, Arg.imm 32, ())) fun p1 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
        (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var p1.1, ()) fun r2 =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm 17#32, ())) fun z17 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
        (Arg.var kBv, Arg.var z17.1, ())) fun cPl =>
      Expr.jnz (Arg.var cPl.1)
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
          "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r2.1,
           Arg.imm 41, Arg.imm 1, ()) fun rCl =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
          (Arg.var rCl.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cCl =>
        Expr.jnz (Arg.var cCl.1) (Expr.ret (Arg.imm 6, ())) (Expr.ret (Arg.imm 1, ())))
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
          "brep_stepimp_match_chunk"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r2.1,
           Arg.imm 44, Arg.imm 1, ()) fun r3 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
          (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r3.1, ()) fun r4 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
          (Arg.var r4.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c4 =>
        Expr.jnz (Arg.var c4.1) (Expr.ret (Arg.imm 6, ()))
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var outPtr, Arg.imm 88, ())) fun pR1 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
            "brep_stepimp_parse_fixed_s6_into"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r4.1,
             Arg.var pR1.1, ()) fun r5 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
            (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r5.1, ()) fun r6 =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun pEnd =>
              Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                "brep_stepimp_match_chunk"
                (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var pEnd.1,
                 Arg.imm 41, Arg.imm 1, ()) fun rEnd =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
                (Arg.var rEnd.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun cEnd =>
              Expr.jnz (Arg.var cEnd.1) (Expr.ret (Arg.imm 6, ())) (Expr.ret (Arg.imm 1, ())))
              Blocks.nil)
            fun Jp =>
            Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                  "brep_stepimp_match_chunk"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r6.1,
                   Arg.imm 44, Arg.imm 1, ()) fun r7 =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                  (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r7.1, ()) fun r8 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h7)
                  (Arg.var r8.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun c8 =>
                Expr.jnz (Arg.var c8.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var outPtr, Arg.imm 96, ())) fun pR2 =>
                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                    "brep_stepimp_parse_fixed_s6_into"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r8.1,
                     Arg.var pR2.1, ()) fun r9 =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepimp_skip_ws"
                    (Arg.var bufPtr, Arg.var (BitVec.ofNat 64 rawLen), Arg.var r9.1, ()) fun r10 =>
                  Expr.jump Jp.1 (Arg.var r10.1, ())))
                Blocks.nil)
              fun J2 =>
              Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm 19#32, ())) fun z19 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h8)
                (Arg.var kBv, Arg.var z19.1, ())) fun c19 =>
              Expr.jnz (Arg.var c19.1) (Expr.jump J2.1 ())
                (Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm 21#32, ())) fun z21 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h9)
                  (Arg.var kBv, Arg.var z21.1, ())) fun c21 =>
                Expr.jnz (Arg.var c21.1) (Expr.jump J2.1 ())
                  (Expr.jump Jp.1 (Arg.var r6.1, ())))))))

/-- Helper for the 5 analytic surface kinds (`PLANE`/`CYL`/`CONE`/`SPHERE`/`TORUS`). -/
private theorem wp_surf_analytic {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {idxPtr bufPtr entsPtr outPtr kBv poffBv : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {ent : StepImpEntModel}
    {R : Mem 64 → Prop} {mS : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 : Ty.bool = i64.mask}
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hAx2 : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hOut16Ne : outPtr + 16#64 ≠ 0#64) (hOut16Wrap : (outPtr + 16#64).toNat + 72 < 2 ^ 64)
    (hKNat : kBv.toNat = ent.kind) (hPoNat : poffBv.toNat = ent.payloadOff)
    (hPoLe : ent.payloadOff ≤ raw.length)
    (hmS0 : (StepImpSurfAt outPtr
      { kind := ent.kind, auxU := 0, auxV := 0, ax2 := stepImpZeroAx2,
        r1S6 := 0, r2S6 := 0 } ⋆ R) mS)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hPost : match siSurfAnalyticPure raw ents ent with
      | none => ∀ m', (region outPtr 104 ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
      | some s => ∀ m', (StepImpSurfAt outPtr s ⋆ R) m' →
          Q (BitVec.ofNat 64 stepImpOkRc, ()) m') :
    wp Γ Q X (siSurfAnalyticExpr idxPtr bufPtr outPtr kBv poffBv raw.length
      h1 h2 h3 h4 h5 h6 h7 h8 h9) mS := by
  have hP0 := stepImpIdxRo_props hmS0 hRo
  rcases hP0 with ⟨_, _, _, hMax, _, _, _, _, _, hBufS, _, _⟩
  have hLt64 := si_maxLen_lt
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
  have hPoNe := si_bv64_ne_err (p := poffBv) (by rw [hPoNat]; exact hPoLe) hMax
  apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufS (posBv := poffBv)
    (Or.inr (by rw [hPoNat]; exact hPoLe))
  dsimp only [Arg.val]; simp only [hPoNe, ↓reduceIte]; rw [hPoNat]
  cases h0 : stepImpSkipOpenName raw ent.payloadOff with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufS (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    unfold siSurfAnalyticPure at hPost; simp only [h0, bind, Option.bind] at hPost
    exact hPost mS (si_surf_to_r104 hmS0)
  | some p0 =>
    simp only [stepImpOptOffBv]
    have h0b := si_skipOpenName_bounds hPoLe h0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
    apply wp_call_stepimp_parse_ref hParseRef hLenEq hBufS
      (posBv := BitVec.ofNat 64 p0) (Or.inr (by rw [h0nat]; exact h0b.2))
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
    cases hRf : stepImpParseRef raw p0 with
    | none =>
      simp only [stepImpOptRefBv]
      sym => fsteps_nogrp; ftactic =>
      unfold siSurfAnalyticPure at hPost; simp only [h0, hRf, bind, Option.bind] at hPost
      exact hPost mS (si_surf_to_r104 hmS0)
    | some pr =>
      rcases pr with ⟨axId, p1⟩
      simp only [stepImpOptRefBv]
      have h1b := si_parseRef_bounds h0b.2 hRf
      have hRfNe := si_optRef_ne_zero (en := p1) h1b.1 h1b.2.1
      have hAxLo := si_bv64_pack32_lo (en := p1) h1b.2.1
      have hAxHi := si_bv64_pack32_shr (en := p1) (id := axId)
        (by unfold stepImpMaxLen at hMax; omega) h1b.2.1
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_stepimp_parse_ax2 hAx2 hOut16Ne hOut16Wrap
        (si_surf_focus_ax2 hmS0) (si_ro_lift_idx hRo)
      · intro hAxN m1 hm1
        dsimp only [Arg.val] at hAxN; rw [hAxLo] at hAxN
        dsimp only [stepImpErrSyntaxRc]
        sym => fsteps_nogrp; ftactic =>
        unfold siSurfAnalyticPure at hPost; simp only [h0, hRf, hAxN, bind, Option.bind] at hPost
        exact hPost m1 (si_surf_fail_ax2 hm1)
      · intro ax2 hAxS m1 hm1
        dsimp only [Arg.val] at hAxS; rw [hAxLo] at hAxS
        dsimp only [stepImpOkRc]
        sym => fsteps_nogrp; ftactic =>
        have hm1S := si_surf_unfocus_ax2 hm1
        have hBuf1 := si_ro_lift_buf (si_idx_buf_ro hRo) m1 hm1S
        have hSh32 : (32 : BitVec 64) = 32#64 := rfl
        have hP1Ne := si_bv64_ne_err
          (p := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
            BitVec.ofNat 64 axId) >>> (32 : BitVec 64))
          (by rw [hSh32, hAxHi]; exact h1b.2.2.2) hMax
        apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1
          (posBv := ((BitVec.ofNat 64 p1 <<< (32 : Nat)) |||
            BitVec.ofNat 64 axId) >>> (32 : BitVec 64))
          (Or.inr (by rw [hSh32, hAxHi]; exact h1b.2.2.2))
        dsimp only [Arg.val]; simp only [hP1Ne, ↓reduceIte]; rw [hSh32, hAxHi]
        cases h2 : stepImpSkipWs raw p1 with
        | none =>
          simp only [stepImpOptOffBv]
          sym =>
            fsteps_nogrp
            · ftactic =>
              apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := stepImpErr)
              dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold siSurfAnalyticPure at hPost
              simp only [h0, hRf, hAxS, h2, bind, Option.bind] at hPost
              exact hPost m1 (si_surf_to_r104 hm1S)
            · ftactic =>
              apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := stepImpErr)
              dsimp only [Arg.val]; simp only [↓reduceIte]
              apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1 (Or.inl rfl)
              dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
              sym => fsteps_nogrp; ftactic =>
              unfold siSurfAnalyticPure at hPost
              simp only [h0, hRf, hAxS, h2, bind, Option.bind] at hPost
              exact hPost m1 (si_surf_to_r104 hm1S)
        | some p2 =>
          simp only [stepImpOptOffBv]
          have h2b := si_skipWs_bounds h1b.2.2.2 h2
          have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
          have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hK17 : ent.kind = stepImpKPlane := by
                rw [← hKNat]; unfold stepImpKPlane; c0_grind
              apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := BitVec.ofNat 64 p2)
              dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
              simp only [show (41 : BitVec 64).toNat = 41 from rfl,
                show (1 : BitVec 64).toNat = 1 from rfl]
              cases hCl : stepImpMatchChunk raw p2 41 1 with
              | none =>
                simp only [stepImpOptOffBv, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                unfold siSurfAnalyticPure at hPost
                simp only [h0, hRf, hAxS, h2, hK17, beq_self_eq_true,
                  ↓reduceIte, hCl, bind, Option.bind] at hPost
                exact hPost m1 (si_surf_to_r104 hm1S)
              | some pCl =>
                simp only [stepImpOptOffBv]
                have hClb := si_matchChunk_bounds hCl
                have hClNe := si_bv64_ofNat_ne_err hClb.2 hMax
                sym => fsteps_nogrp; ftactic =>
                unfold siSurfAnalyticPure at hPost
                simp only [h0, hRf, hAxS, h2, hK17, beq_self_eq_true,
                  ↓reduceIte, hCl, bind, Option.bind] at hPost
                exact hPost m1 (by simpa [hK17] using hm1S)
            · ftactic =>
              have hNe17 : ent.kind ≠ stepImpKPlane := by
                intro heq; apply (by assumption : ¬ kBv = 17)
                apply BitVec.eq_of_toNat_eq; rw [hKNat, heq]; rfl
              apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf1 (posBv := BitVec.ofNat 64 p2)
              dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
              simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                show (1 : BitVec 64).toNat = 1 from rfl]
              cases h3 : stepImpMatchChunk raw p2 44 1 with
              | none =>
                simp only [stepImpOptOffBv]
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1 (Or.inl rfl)
                dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                sym => fsteps_nogrp; ftactic =>
                unfold siSurfAnalyticPure at hPost
                simp only [h0, hRf, hAxS, h2, beq_eq_false_iff_ne.mpr hNe17,
                  Bool.false_eq_true, ↓reduceIte, h3, bind, Option.bind] at hPost
                exact hPost m1 (si_surf_to_r104 hm1S)
              | some p3 =>
                simp only [stepImpOptOffBv]
                have h3b := si_matchChunk_bounds h3
                have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
                have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf1
                  (posBv := BitVec.ofNat 64 p3) (Or.inr (by rw [h3nat]; exact h3b.2))
                dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
                cases h4 : stepImpSkipWs raw p3 with
                | none =>
                  simp only [stepImpOptOffBv, stepImpErr]
                  sym => fsteps_nogrp; ftactic =>
                  unfold siSurfAnalyticPure at hPost
                  simp only [h0, hRf, hAxS, h2, beq_eq_false_iff_ne.mpr hNe17,
                    Bool.false_eq_true, ↓reduceIte, h3, h4, bind, Option.bind] at hPost
                  exact hPost m1 (si_surf_to_r104 hm1S)
                | some p4 =>
                  simp only [stepImpOptOffBv]
                  have h4b := si_skipWs_bounds h3b.2 h4
                  have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
                  have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
                  sym => fsteps_nogrp; ftactic =>
                  apply wp_call_stepimp_parse_fixed_s6_into hFixed hLenEq
                    (si_surf_focus_r1 hm1S) (si_ro_lift_buf (si_idx_buf_ro hRo))
                    (posBv := BitVec.ofNat 64 p4)
                  · intro hR1N m2 hm2
                    rw [h4nat] at hR1N
                    have hBuf2 := si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)) m2 hm2
                    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2 (Or.inl rfl)
                    dsimp only [Arg.val]; simp only [↓reduceIte]
                    have hNonePost : siSurfAnalyticPure raw ents ent = none := by
                      unfold siSurfAnalyticPure
                      simp only [h0, hRf, hAxS, h2, beq_eq_false_iff_ne.mpr hNe17,
                        Bool.false_eq_true, ↓reduceIte, h3, h4, hR1N, bind, Option.bind]
                    rw [hNonePost] at hPost
                    apply wp_join_group (ts := [i64])
                      (P := fun (pEnd, ()) m3 => pEnd = stepImpErr ∧ (region outPtr 104 ⋆ R) m3)
                    · rintro _ ⟨pEnd, ⟨⟩⟩ m3 ⟨hE, hm3⟩
                      rw [hE]
                      have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3
                      apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := stepImpErr)
                      dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                      sym => fsteps_nogrp; ftactic =>
                      exact hm3
                    · intro Jp hJp
                      sym =>
                        fsteps
                        all_goals (ftactic =>
                          first
                          | exact ⟨rfl, si_surf_fail_r1 hm2⟩
                          | (apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf2 (posBv :=
                              stepImpErr)
                             dsimp only [Arg.val]; simp only [↓reduceIte]
                             apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2 (Or.inl rfl)
                             dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                             sym => fsteps_nogrp; ftactic =>
                             exact si_surf_fail_r1 hm2))
                  · intro r1 p5 hR1S m2 hm2
                    rw [h4nat] at hR1S
                    have hm2S := si_surf_unfocus_r1 hm2
                    have hBuf2 := si_ro_lift_buf (si_idx_buf_ro hRo) m2 hm2S
                    have h5le := stepImp_parse_fixed_s6_core_end_le hR1S
                    have h5ne := si_bv64_ofNat_ne_err h5le hMax
                    have h5nat := si_bv64_ofNat_toNat (n := p5) (by omega)
                    apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2
                      (posBv := BitVec.ofNat 64 p5) (Or.inr (by rw [h5nat]; exact h5le))
                    dsimp only [Arg.val]; simp only [h5ne, ↓reduceIte]; rw [h5nat]
                    cases h6 : stepImpSkipWs raw p5 with
                    | none =>
                      simp only [stepImpOptOffBv]
                      have hNonePost : siSurfAnalyticPure raw ents ent = none := by
                        unfold siSurfAnalyticPure
                        simp only [h0, hRf, hAxS, h2, beq_eq_false_iff_ne.mpr hNe17,
                          Bool.false_eq_true, ↓reduceIte, h3, h4, hR1S, h6, bind, Option.bind]
                      rw [hNonePost] at hPost
                      apply wp_join_group (ts := [i64])
                        (P := fun (pEnd, ()) m3 => pEnd = stepImpErr ∧ (region outPtr 104 ⋆ R) m3)
                      · rintro _ ⟨pEnd, ⟨⟩⟩ m3 ⟨hE, hm3⟩
                        rw [hE]
                        have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3
                        apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := stepImpErr)
                        dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                        sym => fsteps_nogrp; ftactic =>
                        exact hm3
                      · intro Jp hJp
                        sym =>
                          fsteps
                          all_goals (ftactic =>
                            first
                            | exact ⟨rfl, si_surf_to_r104 hm2S⟩
                            | (apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf2 (posBv :=
                                stepImpErr)
                               dsimp only [Arg.val]; simp only [↓reduceIte]
                               apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2 (Or.inl rfl)
                               dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                               sym => fsteps_nogrp; ftactic =>
                               exact si_surf_to_r104 hm2S))
                    | some p6 =>
                      simp only [stepImpOptOffBv]
                      have h6b := si_skipWs_bounds h5le h6
                      have h6ne := si_bv64_ofNat_ne_err h6b.2 hMax
                      have h6nat := si_bv64_ofNat_toNat (n := p6) (by omega)
                      let twoR : Bool :=
                        ent.kind == stepImpKConicalSurface || ent.kind == stepImpKToroidalSurface
                      let r2Opt : Option (Int × Nat) :=
                        if twoR then do
                          let p7 ← stepImpMatchChunk raw p6 44 1
                          let p8 ← stepImpSkipWs raw p7
                          let (r2, p9) ← stepImpParseFixedS6Core raw p8
                          let p10 ← stepImpSkipWs raw p9
                          some (r2, p10)
                        else some (0, p6)
                      have hAnAtR2 : siSurfAnalyticPure raw ents ent =
                          match r2Opt with
                          | none => none
                          | some (r2, p10) =>
                            (do
                            let _ ← stepImpMatchChunk raw p10 41 1
                            some ({ kind := ent.kind, auxU := 0, auxV := 0,
                                    ax2 := ax2, r1S6 := r1, r2S6 := r2 } : StepImpSurfModel)) := by
                        unfold siSurfAnalyticPure
                        simp only [h0, hRf, hAxS, h2, beq_eq_false_iff_ne.mpr hNe17,
                          Bool.false_eq_true, ↓reduceIte, h3, h4, hR1S, h6,
                          bind, Option.bind]
                        by_cases h2r : (ent.kind == stepImpKConicalSurface ||
                            ent.kind == stepImpKToroidalSurface) = true
                        · simp only [r2Opt, twoR, h2r, ↓reduceIte, bind, Option.bind]
                          cases h7 : stepImpMatchChunk raw p6 44 1 with
                          | none => rfl
                          | some p7 =>
                            dsimp only
                            cases h8 : stepImpSkipWs raw p7 with
                            | none => rfl
                            | some p8 =>
                              dsimp only
                              cases h9 : stepImpParseFixedS6Core raw p8 with
                              | none => rfl
                              | some pr9 =>
                                dsimp only
                                cases h10 : stepImpSkipWs raw pr9.2 <;> rfl
                        · simp only [r2Opt, twoR, Bool.eq_false_iff.mpr h2r,
                            Bool.false_eq_true, ↓reduceIte]
                      apply wp_join_group (ts := [i64])
                        (P := fun (pEnd, ()) m3 =>
                          (pEnd = stepImpErr ∧ r2Opt = none ∧ (region outPtr 104 ⋆ R) m3) ∨
                          (∃ r2, pEnd.toNat ≤ raw.length ∧ r2Opt = some (r2, pEnd.toNat) ∧
                            (StepImpSurfAt outPtr
                              { kind := ent.kind, auxU := 0, auxV := 0,
                                ax2 := ax2, r1S6 := r1, r2S6 := r2 } ⋆ R) m3))
                      · rintro _ ⟨pEnd, ⟨⟩⟩ m3 (⟨hE, hRN, hm3⟩ | ⟨r2, hEle, hRS, hm3⟩)
                        · rw [hE]
                          have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3
                          apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv :=
                            stepImpErr)
                          dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                          sym => fsteps_nogrp; ftactic =>
                          rw [hAnAtR2, hRN] at hPost; exact hPost m3 hm3
                        · have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3
                          have hEne := si_bv64_ne_err hEle hMax
                          apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf3 (posBv := pEnd)
                          dsimp only [Arg.val]; simp only [hEne, ↓reduceIte]
                          simp only [show (41 : BitVec 64).toNat = 41 from rfl,
                            show (1 : BitVec 64).toNat = 1 from rfl]
                          cases hCl : stepImpMatchChunk raw pEnd.toNat 41 1 with
                          | none =>
                            simp only [stepImpOptOffBv, stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hAnAtR2, hRS] at hPost
                            simp only [hCl, bind, Option.bind] at hPost
                            exact hPost m3 (si_surf_to_r104 hm3)
                          | some pCl =>
                            simp only [stepImpOptOffBv]
                            have hClb := si_matchChunk_bounds hCl
                            have hClNe := si_bv64_ofNat_ne_err hClb.2 hMax
                            sym => fsteps_nogrp; ftactic =>
                            rw [hAnAtR2, hRS] at hPost
                            simp only [hCl, bind, Option.bind] at hPost
                            exact hPost m3 hm3
                      · intro Jp hJp
                        apply wp_join_group (ts := [])
                          (P := fun () mB => mB = m2 ∧ twoR = true)
                        · rintro _ ⟨⟩ mB ⟨hmB, h2r⟩
                          rw [hmB]
                          apply wp_call_stepimp_match_chunk hMatch hLenEq hBuf2
                            (posBv := BitVec.ofNat 64 p6)
                          dsimp only [Arg.val]; simp only [h6ne, ↓reduceIte]; rw [h6nat]
                          simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                            show (1 : BitVec 64).toNat = 1 from rfl]
                          cases h7 : stepImpMatchChunk raw p6 44 1 with
                          | none =>
                            simp only [stepImpOptOffBv]
                            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2 (Or.inl rfl)
                            dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                            sym => fsteps_nogrp; ftactic =>
                            rw [hAnAtR2] at hPost
                            simp only [r2Opt, h2r, ↓reduceIte, h7, bind, Option.bind] at hPost
                            exact hPost m2 (si_surf_to_r104 hm2S)
                          | some p7 =>
                            simp only [stepImpOptOffBv]
                            have h7b := si_matchChunk_bounds h7
                            have h7ne := si_bv64_ofNat_ne_err h7b.2 hMax
                            have h7nat := si_bv64_ofNat_toNat (n := p7) (by omega)
                            apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf2
                              (posBv := BitVec.ofNat 64 p7) (Or.inr (by rw [h7nat]; exact h7b.2))
                            dsimp only [Arg.val]; simp only [h7ne, ↓reduceIte]; rw [h7nat]
                            cases h8 : stepImpSkipWs raw p7 with
                            | none =>
                              simp only [stepImpOptOffBv, stepImpErr]
                              sym => fsteps_nogrp; ftactic =>
                              rw [hAnAtR2] at hPost
                              simp only [r2Opt, h2r, ↓reduceIte, h7, h8, bind, Option.bind] at hPost
                              exact hPost m2 (si_surf_to_r104 hm2S)
                            | some p8 =>
                              simp only [stepImpOptOffBv]
                              have h8b := si_skipWs_bounds h7b.2 h8
                              have h8ne := si_bv64_ofNat_ne_err h8b.2 hMax
                              have h8nat := si_bv64_ofNat_toNat (n := p8) (by omega)
                              sym => fsteps_nogrp; ftactic =>
                              apply wp_call_stepimp_parse_fixed_s6_into hFixed hLenEq
                                (si_surf_focus_r2 hm2S) (si_ro_lift_buf (si_idx_buf_ro hRo))
                                (posBv := BitVec.ofNat 64 p8)
                              · intro hR2N m3 hm3
                                rw [h8nat] at hR2N
                                have hBuf3 :=
                                  si_ro_lift_buf (si_ro_lift_buf (si_idx_buf_ro hRo)) m3 hm3
                                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3 (Or.inl rfl)
                                dsimp only [Arg.val]; simp only [↓reduceIte]
                                exact hJp (stepImpErr, ()) m3 (Or.inl ⟨rfl,
                                  by simp [r2Opt, h2r, h7, h8, hR2N], si_surf_fail_r2 hm3⟩)
                              · intro r2 p9 hR2S m3 hm3
                                rw [h8nat] at hR2S
                                have hm3S := si_surf_unfocus_r2 hm3
                                have hBuf3 := si_ro_lift_buf (si_idx_buf_ro hRo) m3 hm3S
                                have h9le := stepImp_parse_fixed_s6_core_end_le hR2S
                                have h9ne := si_bv64_ofNat_ne_err h9le hMax
                                have h9nat := si_bv64_ofNat_toNat (n := p9) (by omega)
                                apply wp_call_stepimp_skip_ws hSkipWs hLenEq hBuf3
                                  (posBv := BitVec.ofNat 64 p9) (Or.inr (by rw [h9nat]; exact h9le))
                                dsimp only [Arg.val]; simp only [h9ne, ↓reduceIte]; rw [h9nat]
                                cases h10 : stepImpSkipWs raw p9 with
                                | none =>
                                  simp only [stepImpOptOffBv]
                                  exact hJp (stepImpErr, ()) m3 (Or.inl ⟨rfl,
                                    by simp [r2Opt, h2r, h7, h8, hR2S, h10], si_surf_to_r104 hm3S⟩)
                                | some p10 =>
                                  simp only [stepImpOptOffBv]
                                  have h10b := si_skipWs_bounds h9le h10
                                  have h10nat := si_bv64_ofNat_toNat (n := p10) (by omega)
                                  exact hJp (BitVec.ofNat 64 p10, ()) m3 (Or.inr ⟨r2,
                                    by rw [h10nat]; exact h10b.2,
                                    by rw [h10nat]; simp [r2Opt, h2r, h7, h8, hR2S, h10],
                                    hm3S⟩)
                        · intro J2 hJ2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have h19 : ent.kind = stepImpKConicalSurface := by
                                rw [← hKNat]; unfold stepImpKConicalSurface; c0_grind
                              exact ⟨rfl, by simp [twoR, h19]⟩
                            · ftactic =>
                              have h21 : ent.kind = stepImpKToroidalSurface := by
                                rw [← hKNat]; unfold stepImpKToroidalSurface; c0_grind
                              exact ⟨rfl, by simp [twoR, h21]⟩
                            · ftactic =>
                              have hNe19 : ent.kind ≠ stepImpKConicalSurface := by
                                intro h; apply (by assumption : ¬ kBv = 19)
                                apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                              have hNe21 : ent.kind ≠ stepImpKToroidalSurface := by
                                intro h; apply (by assumption : ¬ kBv = 21)
                                apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                              exact Or.inr ⟨0, by rw [h6nat]; exact h6b.2,
                                by rw [h6nat]; simp [r2Opt, twoR, hNe19, hNe21], hm2S⟩

/-- Helper initializing all 104 bytes of `BrepStepImpSurf` (`kind = k`, rest zeroed). -/
private theorem wp_surf_init {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {outPtr kBv : BitVec 64} {k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {kCont : Expr Val Cont rs}
    (hKNat : kBv.toNat = k) (hm : (region outPtr 104 ⋆ R) m)
    (hk : ∀ m', (StepImpSurfAt outPtr
        { kind := k, auxU := 0, auxV := 0, ax2 := stepImpZeroAx2,
          r1S6 := 0, r2S6 := 0 } ⋆ R) m' → wp Γ Q X kCont m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var kBv, ())) fun tk =>
      Expr.store (t := i32) (Arg.var tk.1) (Arg.var outPtr)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var outPtr, Arg.imm 4, ())) fun p4 =>
        Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p4.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var outPtr, Arg.imm 8, ())) fun p8 =>
          Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p8.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var outPtr, Arg.imm 12, ())) fun p12 =>
            Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p12.1)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var outPtr, Arg.imm 16, ())) fun p16 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var p16.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var outPtr, Arg.imm 24, ())) fun p24 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p24.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var outPtr, Arg.imm 32, ())) fun p32 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p32.1)
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                      (Arg.var outPtr, Arg.imm 40, ())) fun p40 =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var p40.1)
                      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                        (Arg.var outPtr, Arg.imm 48, ())) fun p48 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var p48.1)
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                          (Arg.var outPtr, Arg.imm 56, ())) fun p56 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var p56.1)
                          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                            (Arg.var outPtr, Arg.imm 64, ())) fun p64 =>
                          Expr.store (t := i64) (Arg.imm 0) (Arg.var p64.1)
                            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                              (Arg.var outPtr, Arg.imm 72, ())) fun p72 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p72.1)
                              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                (Arg.var outPtr, Arg.imm 80, ())) fun p80 =>
                              Expr.store (t := i64) (Arg.imm 0) (Arg.var p80.1)
                                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                  (Arg.var outPtr, Arg.imm 88, ())) fun p88 =>
                                Expr.store (t := i64) (Arg.imm 0) (Arg.var p88.1)
                                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                                    (Arg.var outPtr, Arg.imm 96, ())) fun p96 =>
                                  Expr.store (t := i64) (Arg.imm 0) (Arg.var p96.1)
                                    kCont))))))))))))))) m := by
  rcases si_region104_to_cells hm with
    ⟨u0, u1, u2, u3, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, hmC⟩
  simp only [si_cell32_def] at hmC
  clear hm
  sym => fsteps_nogrp; ftactic =>
  rename_i mS hmS
  apply hk mS
  rw [si_surf_eq_cells]
  have hTrK : BitVec.setWidth 32 kBv = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hKNat, BitVec.toNat_ofNat]
  rw [hTrK] at hmS
  unfold stepImpZeroAx2; dsimp only
  simp only [si_cell32_def, show BitVec.ofInt 64 0 = 0#64 from rfl]
  exact sep_cast (by sep_perm!) hmS

/-! ## 3. Function 23 (`brep_stepimp_parse_surface_wp`, EXPORT 5) -/

/-- 23. [EXPORT 5] `brep_stepimp_parse_surface_wp` -/
public theorem brep_stepimp_parse_surface_wp (Γ : Env)
    (hFind : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hParseRef : Γ.Has "brep_stepimp_parse_ref" brepStepimpParseRefSpec)
    (hAx2 : Γ.Has "brep_stepimp_parse_ax2" brepStepimpParseAx2Spec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hFindBsp : Γ.Has "brep_stepimp_find_complex_bspline" brepStepimpFindComplexBSplineSpec)
    (hU64End : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hU64Val : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec) :
    ∀ xs m Q X, brepStepimpParseSurfaceSpec xs m Q X →
      Func.wp Γ brep_stepimp_parse_surface.body xs m Q X := by
  dsimp [brep_stepimp_parse_surface]
  rintro ⟨idxPtr, eidBv, outPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_parse_surface_body
  rcases hPre with ⟨hBad, hQ⟩ | ⟨bufPtr, entsPtr, raw, ents, R, hOutNe, hOutWrap, hm, hRo, hPost⟩
  · sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | exact hQ
        | (exfalso; rcases hBad with h | h
           · exact (by assumption : idxPtr ≠ 0) h
           · exact (by assumption : outPtr ≠ 0) h))
  · have hP := stepImpIdxRo_props hm hRo
    rcases hP with ⟨hIdxNe, hBufNe, hEntsNe, hMax, hEntMax, hL0, hL8, hL16, hL24, hBufM, hEntsM,
      hSl⟩
    have hLt64 := si_maxLen_lt; have hEntLt64 := si_maxEnts_lt
    have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := si_bv64_ofNat_toNat (by omega)
    have hNEq : (BitVec.ofNat 64 ents.length).toNat = ents.length := si_bv64_ofNat_toNat (by omega)
    have hOut16Ne : outPtr + 16#64 ≠ 0#64 := si_ptr_add_ne_zero (by decide) (by omega)
    have hOut16Wrap : (outPtr + 16#64).toNat + 72 < 2 ^ 64 := by
      rw [BitVec.toNat_add, si_bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt (by omega)]; omega
    have hPureUnf := si_parseSurfPure_eq (eid := eidBv.toNat) hMax hEntMax
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_load_ro64 hL0
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_load_ro64 hL16
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_load_ro64 hL8
                sym =>
                  fsteps_nogrp
                  · ftactic => exfalso; unfold stepImpMaxLen at hMax; rw [hLenEq] at *; c0_grind
                  · ftactic =>
                    apply wp_load_ro64 hL24
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exfalso; unfold stepImpMaxEnts at hEntMax; rw [hNEq] at *; c0_grind
                      · ftactic =>
                   apply wp_load_ro64 hL0
                   apply wp_load_ro64 hL8
                   apply wp_load_ro64 hL16
                   apply wp_load_ro64 hL24
                   apply wp_call_stepimp_find_entity hFind hNEq hEntsM
                   dsimp only [Arg.val]
                   cases hEi : stepImpFindEntity ents eidBv.toNat with
                   | none =>
                     simp only [stepImpOptOffBv, stepImpErr]
                     sym => fsteps_nogrp; ftactic =>
                     rw [hPureUnf] at hPost; simp only [hEi, bind, Option.bind] at hPost
                     exact hPost m hm
                   | some ei =>
                     simp only [stepImpOptOffBv]
                     have hEiLt := si_findEntity_lt hEi
                     have hEiNe := si_bv64_ofNat_ne_err (Nat.le_of_lt hEiLt)
                       (by unfold stepImpMaxEnts stepImpMaxLen at *; omega)
                     have hEiFld := si_ent_load_field hEntsM hEiLt
                     have hEiInfo := hEntsM.2 ei hEiLt
                     have hEiSl := hSl ei hEiLt
                     let ent := ents[ei]'hEiLt
                     have hPoLe : ent.payloadOff ≤ raw.length := by dsimp only [ent]; omega
                     have hKNat : (BitVec.setWidth 64 (BitVec.ofNat 32 ent.kind)).toNat =
                       ent.kind := by
                       rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEiInfo.2.1]
                     have hPoffNat : (BitVec.setWidth 64 (BitVec.ofNat 32 ent.payloadOff)).toNat =
                         ent.payloadOff := by
                       rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEiInfo.2.2.1]
                     have hPlenNat : (BitVec.setWidth 64 (BitVec.ofNat 32 ent.payloadLen)).toNat =
                         ent.payloadLen := by
                       rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat,
                         Nat.mod_eq_of_lt hEiInfo.2.2.2.1]
                     sym =>
                       fsteps_nogrp
                       ftactic =>
                         refine ⟨BitVec.ofNat 32 ent.kind, hEiFld.2.1, ?_⟩
                         refine ⟨BitVec.ofNat 32 ent.payloadOff, hEiFld.2.2.1, ?_⟩
                         refine ⟨BitVec.ofNat 32 ent.payloadLen, hEiFld.2.2.2, ?_⟩
                         revert hm
                         sym =>
                           fsteps_nogrp
                           ftactic =>
                             intro hm
                             apply wp_surf_init hKNat hm; intro mS hmS0
                             have hP0 := stepImpIdxRo_props hmS0 hRo
                             have hBufS := hP0.2.2.2.2.2.2.2.2.2.1
                             let isAnalytic : Bool :=
                               ent.kind == stepImpKPlane ||
                                 ent.kind == stepImpKCylindricalSurface ||
                               ent.kind == stepImpKConicalSurface ||
                                 ent.kind == stepImpKSphericalSurface ||
                               ent.kind == stepImpKToroidalSurface
                             apply wp_join_group (ts := [])
                               (P := fun () mA => mA = mS ∧ isAnalytic = true)
                             · rintro _ ⟨⟩ mA ⟨hmA, hAn⟩
                               rw [hmA]
                               rw [hPureUnf] at hPost
                               have hAnE : ((ents[ei]'hEiLt).kind == stepImpKPlane ||
                                   (ents[ei]'hEiLt).kind == stepImpKCylindricalSurface ||
                                   (ents[ei]'hEiLt).kind == stepImpKConicalSurface ||
                                   (ents[ei]'hEiLt).kind == stepImpKSphericalSurface ||
                                   (ents[ei]'hEiLt).kind == stepImpKToroidalSurface) = true := hAn
                               simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hAnE,
                                 ↓reduceIte] at hPost
                               exact wp_surf_analytic hSkipName hParseRef hAx2 hSkipWs hMatch
                                 hFixed hOut16Ne hOut16Wrap hKNat hPoffNat hPoLe hmS0 hRo hPost
                             · intro JAn hJAn
                               sym =>
                                 fsteps_nogrp
                                 · ftactic =>
                                   have h17 : ent.kind = stepImpKPlane := by
                                     rw [← hKNat]; unfold stepImpKPlane; c0_grind
                                   exact ⟨rfl, by simp [isAnalytic, h17]⟩
                                 · ftactic =>
                                   have h18 : ent.kind = stepImpKCylindricalSurface := by
                                     rw [← hKNat]; unfold stepImpKCylindricalSurface; c0_grind
                                   exact ⟨rfl, by simp [isAnalytic, h18]⟩
                                 · ftactic =>
                                   have h19 : ent.kind = stepImpKConicalSurface := by
                                     rw [← hKNat]; unfold stepImpKConicalSurface; c0_grind
                                   exact ⟨rfl, by simp [isAnalytic, h19]⟩
                                 · ftactic =>
                                   have h20 : ent.kind = stepImpKSphericalSurface := by
                                     rw [← hKNat]; unfold stepImpKSphericalSurface; c0_grind
                                   exact ⟨rfl, by simp [isAnalytic, h20]⟩
                                 · ftactic =>
                                   have h21 : ent.kind = stepImpKToroidalSurface := by
                                     rw [← hKNat]; unfold stepImpKToroidalSurface; c0_grind
                                   exact ⟨rfl, by simp [isAnalytic, h21]⟩
                                 · ftactic =>
                                   -- B_SPLINE_SURFACE_WITH_KNOTS (k == 22)
                                   have hNotAn : isAnalytic = false := by
                                     have h17 : ent.kind ≠ stepImpKPlane := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 17)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                                     have h18 : ent.kind ≠ stepImpKCylindricalSurface := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 18)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                                     have h19 : ent.kind ≠ stepImpKConicalSurface := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 19)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                                     have h20 : ent.kind ≠ stepImpKSphericalSurface := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 20)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                                     have h21 : ent.kind ≠ stepImpKToroidalSurface := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 21)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat, h]; rfl
                                     simp [isAnalytic, h17, h18, h19, h20, h21]
                                   have h22 : ent.kind = stepImpKBSplineSurface := by
                                     rw [← hKNat]; unfold stepImpKBSplineSurface; c0_grind
                                   have h22E : (ents[ei]'hEiLt).kind = stepImpKBSplineSurface := h22
                                   have hNotAnE : ((ents[ei]'hEiLt).kind == stepImpKPlane ||
                                       (ents[ei]'hEiLt).kind == stepImpKCylindricalSurface ||
                                       (ents[ei]'hEiLt).kind == stepImpKConicalSurface ||
                                       (ents[ei]'hEiLt).kind == stepImpKSphericalSurface ||
                                       (ents[ei]'hEiLt).kind == stepImpKToroidalSurface) = false :=
                                         hNotAn
                                   have hPoNe := si_bv64_ne_err (by rw [hPoffNat]; exact hPoLe) hMax
                                   apply wp_call_stepimp_skip_open_name hSkipName hLenEq hBufS
                                     (Or.inr (by rw [hPoffNat]; exact hPoLe))
                                   dsimp only [Arg.val]; simp only [hPoNe, ↓reduceIte]
                                   rw [hPoffNat]
                                   let p0Opt : Option Nat :=
                                     match stepImpSkipOpenName raw ent.payloadOff with
                                     | some p => some p
                                     | none =>
                                       if ent.payloadOff + ent.payloadLen ≤ raw.length &&
                                         ent.payloadLen ≥ 2 then
                                         stepImpFindComplexBSpline raw ent.payloadOff
                                           (ent.payloadOff + ent.payloadLen) true
                                       else none
                                   have hBspEq : stepImpParseSurfPure raw ents eidBv.toNat =
                                       (p0Opt >>= siSurfBSplineTail raw ent.kind) := by
                                     rw [hPureUnf]
                                     simp only [hEi, bind, Option.bind, si_ent_getD hEiLt,
                                       hNotAnE, Bool.false_eq_true, ↓reduceIte]
                                     dsimp only [p0Opt, ent]
                                     simp only [h22E, beq_self_eq_true, ↓reduceIte]
                                     cases hS : stepImpSkipOpenName raw (ents[ei]'hEiLt).payloadOff
                                       with
                                     | some p => rfl
                                     | none =>
                                       by_cases hC : (decide ((ents[ei]'hEiLt).payloadOff +
                                           (ents[ei]'hEiLt).payloadLen ≤ raw.length) &&
                                           decide ((ents[ei]'hEiLt).payloadLen ≥ 2)) = true
                                       · simp only [hC, ↓reduceIte]
                                       · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true,
                                           ↓reduceIte]
                                   rw [hBspEq] at hPost
                                   apply wp_join_group (ts := [i64])
                                     (P := fun (p0Bv, ()) mB => mB = mS ∧
                                       (p0Bv = stepImpErr ∨ p0Bv.toNat ≤ raw.length) ∧
                                       stepImpOptOffBv p0Opt = p0Bv)
                                   · rintro _ ⟨p0Bv, ⟨⟩⟩ mB ⟨hmB, hp0, hEq0⟩
                                     rw [hmB]
                                     have hPost' : match (if p0Bv = stepImpErr then none
                                         else siSurfBSplineTail raw ent.kind p0Bv.toNat) with
                                       | none => ∀ m', (region outPtr 104 ⋆ R) m' →
                                           Q (BitVec.ofNat 64 stepImpErrSyntaxRc, ()) m'
                                       | some s => ∀ m', (StepImpSurfAt outPtr s ⋆ R) m' →
                                           Q (BitVec.ofNat 64 stepImpOkRc, ()) m' := by
                                       cases hO : p0Opt with
                                       | none =>
                                         rw [hO] at hEq0; simp only [stepImpOptOffBv] at hEq0
                                         rw [← hEq0]; simp only [↓reduceIte]
                                         rw [hO] at hPost; exact hPost
                                       | some q =>
                                         rw [hO] at hEq0; simp only [stepImpOptOffBv] at hEq0
                                         have hqLe : q ≤ raw.length := by
                                           dsimp only [p0Opt] at hO
                                           cases hS0 : stepImpSkipOpenName raw ent.payloadOff with
                                           | some p =>
                                             rw [hS0] at hO; cases hO
                                             exact (si_skipOpenName_bounds hPoLe hS0).2
                                           | none =>
                                             rw [hS0] at hO
                                             by_cases hC : (decide (ent.payloadOff +
                                               ent.payloadLen ≤ raw.length) &&
                                                 decide (ent.payloadLen ≥ 2)) = true
                                             · simp only [hC, ↓reduceIte] at hO
                                               exact (si_findComplex_bounds hEiSl hO).2
                                             · simp [hC] at hO
                                         have hqNe := si_bv64_ofNat_ne_err hqLe hMax
                                         have hqNat := si_bv64_ofNat_toNat (n := q) (by omega)
                                         rw [← hEq0]; simp only [hqNe, ↓reduceIte, hqNat]
                                         rw [hO] at hPost; exact hPost
                                     exact wp_surf_bspline_tail hSkipWs hMatch hU64End hU64Val
                                       hMax hp0 hmS0 (si_idx_buf_ro hRo) hPost'
                                   · intro J0 hJ0
                                     cases h0 : stepImpSkipOpenName raw ent.payloadOff with
                                     | some p =>
                                       simp only [stepImpOptOffBv]
                                       have h0b := si_skipOpenName_bounds hPoLe h0
                                       have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
                                       have h0nat := si_bv64_ofNat_toNat (n := p) (by omega)
                                       sym => fsteps_nogrp; ftactic =>
                                       exact ⟨rfl, Or.inr (by rw [h0nat]; exact h0b.2),
                                         by simp [p0Opt, h0, stepImpOptOffBv]⟩
                                     | none =>
                                       simp only [stepImpOptOffBv, stepImpErr]
                                       have hPoLeBv :
                                         (BitVec.setWidth 64 (BitVec.ofNat 32 ent.payloadOff)).toNat
                                           ≤
                                           (BitVec.ofNat 64 raw.length).toNat := by
                                             rw [hPoffNat, hLenEq]; exact hPoLe
                                       have hSubNat : (BitVec.ofNat 64 raw.length -
                                           BitVec.setWidth 64
                                             (BitVec.ofNat 32 ent.payloadOff)).toNat =
                                           raw.length - ent.payloadOff := by
                                         rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hPoLeBv),
                                           hLenEq, hPoffNat]
                                       sym =>
                                         fsteps_nogrp
                                         · ftactic =>
                                           have hGe2 : ent.payloadLen ≥ 2 := by
                                             rw [← hPlenNat]; c0_grind
                                           have hSumNat :
                                             (BitVec.setWidth 64 (BitVec.ofNat 32 ent.payloadOff) +
                                               BitVec.setWidth 64
                                                 (BitVec.ofNat 32 ent.payloadLen)).toNat =
                                               ent.payloadOff + ent.payloadLen := by
                                             rw [BitVec.toNat_add, hPoffNat, hPlenNat,
                                               Nat.mod_eq_of_lt (by dsimp only [ent] at *; omega)]
                                           apply wp_call_stepimp_find_complex_bspline hFindBsp
                                             hLenEq hBufS
                                             (stBv := BitVec.setWidth 64
                                               (BitVec.ofNat 32 ent.payloadOff))
                                             (enBv := BitVec.setWidth 64
                                               (BitVec.ofNat 32 ent.payloadOff) +
                                               BitVec.setWidth 64 (BitVec.ofNat 32 ent.payloadLen))
                                             (isSurfBv := 1#64)
                                             (by rw [hPoffNat, hSumNat]; omega)
                                             (by rw [hSumNat]; exact hEiSl)
                                           dsimp only [Arg.val]; rw [hPoffNat, hSumNat]
                                           have hDec1 : decide ((1#64 : BitVec 64) ≠ 0#64) = true :=
                                             rfl
                                           rw [hDec1]
                                           have hSlE : ent.payloadOff +
                                             ent.payloadLen ≤ raw.length := hEiSl
                                           cases hFc : stepImpFindComplexBSpline raw ent.payloadOff
                                               (ent.payloadOff + ent.payloadLen) true with
                                           | none =>
                                             simp only [stepImpOptOffBv]
                                             exact hJ0 _ _ ⟨rfl, Or.inl rfl, by
                                               simp [p0Opt, h0, hSlE, hGe2, hFc, stepImpOptOffBv]⟩
                                           | some q =>
                                             simp only [stepImpOptOffBv]
                                             have hqb := si_findComplex_bounds hEiSl hFc
                                             have hqnat := si_bv64_ofNat_toNat (n := q) (by omega)
                                             exact hJ0 _ _ ⟨rfl,
                                               Or.inr (by
                  dsimp only [vals, Arg.val]; rw [hqnat]; exact hqb.2), by
                                               simp [p0Opt, h0, hSlE, hGe2, hFc, stepImpOptOffBv]⟩
                                         all_goals (ftactic =>
                                           first
                                           | (exfalso; have hGt : ent.payloadOff > raw.length := by
                                                rw [← hPoffNat, ← hLenEq]; c0_grind
                                              omega)
                                           | (exfalso; have hGt : ent.payloadLen > raw.length -
                                               ent.payloadOff := by
                                                rw [← hPlenNat, ← hSubNat]; c0_grind
                                              dsimp only [ent] at hGt; omega)
                                           | (have hLt2 : ¬ (ent.payloadLen ≥ 2) := by
                                                rw [← hPlenNat]; c0_grind
                                              exact ⟨rfl, Or.inl rfl, by
                                                simp [p0Opt, h0, hLt2, stepImpOptOffBv]; rfl⟩))
                                 · ftactic =>
                                   -- SURFACE_OTHER (k == 23)
                                   have h23 : (ents[ei]'hEiLt).kind = stepImpKSurfaceOther := by
                                     change ent.kind = stepImpKSurfaceOther
                                     rw [← hKNat]; unfold stepImpKSurfaceOther; c0_grind
                                   rw [hPureUnf] at hPost
                                   simp only [hEi, bind, Option.bind, si_ent_getD hEiLt,
                                     h23] at hPost
                                   exact wp_surf_other hSkipName hParseRef hSkipWs hMatch hMax
                                     hPoffNat hPoLe hmS0 (si_idx_buf_ro hRo) hPost
                                 · ftactic =>
                                   -- Unknown surface kind -> ERR_SYNTAX
                                   have hNotAnE : ((ents[ei]'hEiLt).kind == stepImpKPlane ||
                                       (ents[ei]'hEiLt).kind == stepImpKCylindricalSurface ||
                                       (ents[ei]'hEiLt).kind == stepImpKConicalSurface ||
                                       (ents[ei]'hEiLt).kind == stepImpKSphericalSurface ||
                                       (ents[ei]'hEiLt).kind == stepImpKToroidalSurface) =
                                         false := by
                                     have h17 : (ents[ei]'hEiLt).kind ≠ stepImpKPlane := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 17)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                     have h18 : (ents[ei]'hEiLt).kind ≠
                                       stepImpKCylindricalSurface := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 18)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                     have h19 : (ents[ei]'hEiLt).kind ≠ stepImpKConicalSurface := by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 19)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                     have h20 : (ents[ei]'hEiLt).kind ≠ stepImpKSphericalSurface :=
                                       by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 20)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                     have h21 : (ents[ei]'hEiLt).kind ≠ stepImpKToroidalSurface :=
                                       by
                                       intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 21)
                                       apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                     simp [h17, h18, h19, h20, h21]
                                   have hNe22 : (ents[ei]'hEiLt).kind ≠ stepImpKBSplineSurface := by
                                     intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 22)
                                     apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                   have hNe23 : (ents[ei]'hEiLt).kind ≠ stepImpKSurfaceOther := by
                                     intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = 23)
                                     apply BitVec.eq_of_toNat_eq; rw [hKNat]; exact congrArg id h
                                   rw [hPureUnf] at hPost
                                   simp only [hEi, bind, Option.bind, si_ent_getD hEiLt, hNotAnE,
                                     Bool.false_eq_true, ↓reduceIte,
                                     beq_eq_false_iff_ne.mpr hNe22,
                                     beq_eq_false_iff_ne.mpr hNe23] at hPost
                                   exact hPost mS (si_surf_to_r104 hmS0)

#assert_std3 sep_cast
#assert_std3 wp_call_stepimp_parse_surface
#assert_std3 wp_store_cell32
#assert_std3 si_bv64_trunc32_ofNat
#assert_std3 si_bv64_trunc32_u32
#assert_std3 si_findComplex_bounds
#assert_std3 brep_stepimp_parse_surface_wp

end LeanQbe.T.Examples.BRep.Proofs
