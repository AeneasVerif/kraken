/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcdMainHelpers
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proof for FLINT `fmpz_poly_gcd` (`Flint/Proofs/FmpzPolyGcdMain.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `27` (`fmpz_poly_gcd`):
* Base cases (`a = 0`, `b = 0`) + content extraction (`zPolyIsGcd_scale`).
* Aliasing-preserving `fit_length` + 7-chunk arena scratch frame (`alloc7_poly_scratch_wp`).
* Brown modular fast path (`fmpz_poly_gcd_modular`) + primitive PRS fallback (`gcd_prs_loop_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private abbrev gcdModFastExpr (ctx arena res uP vP rP cg savedTop : BitVec 64)
    (jPrs : Cont []) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var vP, Arg.imm 8, ()) } fun pv =>
  .load i64 (Arg.var pv.1) fun ldV =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
          args := (Arg.var ldV, Arg.imm 3, ()) } fun bGe =>
  .jnz (Arg.var bGe.1)
    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_gcd_modular"
       (Arg.var ctx, Arg.var rP, Arg.var uP, Arg.var vP, ()) fun rm =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
             args := (Arg.var rm.1, Arg.imm 0, ()) } fun bm =>
     .jnz (Arg.var bm.1)
       (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_scalar_mul_fmpz"
          (Arg.var ctx, Arg.var res, Arg.var rP, Arg.var cg, ()) fun pok =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
        .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.var pok.1, ())))
       (.jump jPrs ()))
    (.jump jPrs ())

private theorem gcd_mod_fast_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hGcdMod : Γ.Has "fmpz_poly_gcd_modular" fmpzPolyGcdModularSpec)
    (hSmul : Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzCapSpec)
    {ctx pool arena res a b uP vP rP remP cg : BitVec 64}
    {stUV : PoolState} {ar1 arF : ArenaState} {A B U0 V0 : FmpzPoly}
    {ws1Len allocA allocB maxN minN : Nat}
    {dRes1 dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {mUV : Mem 64}
    {jPrs : Cont []}
    (hwfUV : stUV.Wf)
    (hInvF : ArenaFrameInv ar1 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hnormA : zPolyIsNormal A) (hnormB : zPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hU0p : zPolyIsPrimitive U0) (hV0p : zPolyIsPrimitive V0)
    (hV0len : V0.length = minN) (hgeMin : minN ≤ ws1Len)
    (hEqv0 : ∀ G, zPolyIsGcd G U0 V0 → zPolyIsGcd G (zPolyPrimitivePart A) (zPolyPrimitivePart B))
    (hcgDen : BigInt.Denotes stUV cg ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int))
    (hmUV : (FlintPolyCtxPtrs ctx pool arena stUV arF ⋆
      WithDom (FmpzPolyAtCap stUV uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap stUV vP V0 maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
      WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
      FmpzPolyBinCapRest stUV res a b A B allocA allocB dA dB ⋆ R) mUV)
    (hOk : ∀ (stF : PoolState) (G : FmpzPoly) (mF : Mem 64), stF.Wf → stUV.Extends stF →
      zPolyIsGcd G A B →
      (FlintPolyCtxAt ctx stF ar1 ⋆
       FmpzPolyBinCapPost stF res a b A B G ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (1#64, ()) mF)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → stUV.Extends stF →
      (FlintPolyCtxAt ctx stF ar1 ⋆
       FmpzPolyBinCapFail stF res a b A B ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (0#64, ()) mF)
    (hPrs : ∀ (stM : PoolState) (mM : Mem 64), stM.Wf → stUV.Extends stM →
      (FlintPolyCtxPtrs ctx pool arena stM arF ⋆
       WithDom (FmpzPolyAtCap stM uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap stM vP V0 maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
       WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
       FmpzPolyBinCapRest stM res a b A B allocA allocB dA dB ⋆ R) mM → jPrs () mM) :
    wp Γ Q X (gcdModFastExpr ctx arena res uP vP rP cg (BitVec.ofNat 64 ar1.top) jPrs) mUV := by
  let cgZ : Int := ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int)
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLV0, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (by framecalc using hmUV : (WithDom (FmpzPolyAtCap stUV vP V0 maxN) dV ⋆ _) mUV))
  unfold gcdModFastExpr; wp_unfold; refine ⟨BitVec.ofNat 64 V0.length, hldLV0, ?_⟩
  fbranch hVge3 hVlt3
  · refine wp_call_spec hGcdMod ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, stUV, arF, U0, V0, maxN, maxN, maxN, dR, dU, dV, _,
      hwfUV, hInvF.1, hU0p.2.1, hV0p.2.1, hU0p.2.2.1, hV0p.2.2.1, hU0p.2.2.2,
      hV0p.2.2.2, by framecalc using hmUV, ?_⟩
    dsimp only; intro rcM stM mM _ hwfM hExtUVM
    constructor; rotate_left 1
    · intro _ hmM; fbranch hM0 hMNz; · exact absurd rfl hM0
      have hmM' := sep_mono (P' := FmpzPolyBinCapRest stM res a b A B allocA allocB dA dB)
        (fun _ h => FmpzPolyBinCapRest.mono hExtUVM h)
        (by framecalc using hmM : (FmpzPolyBinCapRest stUV res a b A B allocA allocB dA dB ⋆ _) mM)
      exact hPrs stM mM hwfM hExtUVM (by framecalc using hmM')
    · intro _ G0 hG0gcd hG0le hmM; fbranch hM0 hMNz; rotate_left 1
      · exact absurd hMNz (by decide)
      have hmM' := sep_mono (P' := FmpzPolyBinCapRest stM res a b A B allocA allocB dA dB)
        (fun _ h => FmpzPolyBinCapRest.mono hExtUVM h)
        (by framecalc using hmM : (FmpzPolyBinCapRest stUV res a b A B allocA allocB dA dB ⋆ _) mM)
      have hneResR : res ≠ rP := fmpzPolySlotCap_atCap_ne (m := mM) (by framecalc using hmM')
      refine wp_call_spec hSmul ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stM, arF, G0, cgZ, ws1Len, maxN, dRes1, dR, _,
        hwfM, hInvF.1, BigInt.Denotes.mono hExtUVM hcgDen,
        by unfold FmpzPolyUnaryCapPre; simp only [hneResR, ↓reduceIte]; framecalc using hmM', ?_⟩
      dsimp only; intro ok stS arS alS dS mS _ hwfS hExtMS _ _ _ hNoReS
      obtain ⟨hare, hde, hale⟩ := hNoReS (by omega); subst arS dS alS
      have hExtUVS := PoolState.Extends.trans hExtUVM hExtMS
      constructor
      · intro _ hmS
        unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
        simp only [hneResR, ↓reduceIte] at hmS
        have hmS' := sep_mono (P' := FmpzPolyBinCapRest stS res a b A B allocA allocB dA dB)
          (fun _ h => FmpzPolyBinCapRest.mono hExtMS h)
          (by framecalc using hmS : (FmpzPolyBinCapRest stM res a b A B allocA allocB dA dB ⋆ _) mS)
        have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmS' : (WithDom (FmpzPolyAtCap stM uP U0 maxN) dU ⋆ _) mS)
        have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmSU : (WithDom (FmpzPolyAtCap stM vP V0 maxN) dV ⋆ _) mS)
        have hmSR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmSV : (WithDom (FmpzPolyAtCap stS rP G0 maxN) dR ⋆ _) mS)
        obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mS) hInvF (by framecalc using hmSR)
        wp_unfold; exact ⟨hstTop, hOk stS (zPolyScale cgZ G0) _ hwfS hExtUVS
          (zPolyIsGcd_scale (by rwa [← hnormA]) (by rwa [← hnormB]) (hEqv0 G0 hG0gcd))
          (by unfold FmpzPolyBinCapPost
              have hAt := flintPolyCtxPtrs_to_at hmRel; framecalc using hAt)⟩
      · intro _ hmS
        unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmS
        simp only [hneResR, ↓reduceIte] at hmS
        have hmS' := sep_mono (P' := FmpzPolyBinCapRest stS res a b A B allocA allocB dA dB)
          (fun _ h => FmpzPolyBinCapRest.mono hExtMS h)
          (by framecalc using hmS : (FmpzPolyBinCapRest stM res a b A B allocA allocB dA dB ⋆ _) mS)
        have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmS' : (WithDom (FmpzPolyAtCap stM uP U0 maxN) dU ⋆ _) mS)
        have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmSU : (WithDom (FmpzPolyAtCap stM vP V0 maxN) dV ⋆ _) mS)
        have hmSR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmSV : (WithDom (FmpzPolyAtCap stS rP G0 maxN) dR ⋆ _) mS)
        obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mS) hInvF (by framecalc using hmSR)
        wp_unfold; exact ⟨hstTop, hFail stS _ hwfS hExtUVS
          (by unfold FmpzPolyBinCapFail
              have hAt := flintPolyCtxPtrs_to_at hmRel; framecalc using hAt)⟩
  · exact hPrs stUV mUV hwfUV (PoolState.Extends.refl stUV) hmUV

public section

/-- `fmpz_poly_gcd(ctx, res, a, b) -> {0, 1}`: aliasing-safe exact GCD over `Z[x]`. -/
theorem fmpz_poly_gcd_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentCapSpec)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hGcdMod : Γ.Has "fmpz_poly_gcd_modular" fmpzPolyGcdModularSpec)
    (hSmul : Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec) :
    ∀ xs m Q X, fmpzPolyGcdSpec xs m Q X → Func.wp Γ fmpz_poly_gcd.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨allocA, allocB, dA, dB, hcap0⟩ := fmpzPolyBinCapPre_of_binPre
    (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
  have hmCap : (FlintPolyCtxAt ctx st ar ⋆
      FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m := by
    framecalc using hcap0
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack (m := m) (by framecalc using hmCap)
  have ⟨hRdA0, hRdB0⟩ := fmpzPolyBinCapPre_reads (by framecalc using hctx :
    (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA0, _, _⟩
  rcases hRdB0 with ⟨_, _, _, hnormB, _, hBle0, hltB0, _, _, hldLB0, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hctx)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hctx)
  have hFinishOk : ∀ rc st' ar' alloc' dRes' m' G,
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      ((if A = [] then B.length else if B = [] then A.length else min A.length B.length) ≤ alloc →
        ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      rc = 1#64 → zPolyIsGcd G A B →
      (FlintPolyCtxAt ctx st' ar' ⋆
       FmpzPolyBinCapPost st' res a b A B G alloc' allocA allocB dRes' dA dB ⋆ R) m' →
      Q (1#64, ()) m' := by
    intro rc st' ar' alloc' dRes' m' G hrc hwf' hExt har' hExtAr hCons hNoRe h1 hG hm'
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ h => fmpzPolyBinCapRest_to_binRest h)
      (by unfold FmpzPolyBinCapPost at hm'; framecalc using hm' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).1 h1 G hG
      (by unfold FmpzPolyBinPost; framecalc using h2)
  have hFinishFail : ∀ rc st' ar' alloc' dRes' m',
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      ((if A = [] then B.length else if B = [] then A.length else min A.length B.length) ≤ alloc →
        ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      rc = 0#64 →
      (FlintPolyCtxAt ctx st' ar' ⋆
       FmpzPolyBinCapFail st' res a b A B alloc' allocA allocB dRes' dA dB ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe h0 hm'
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ h => fmpzPolyBinCapRest_to_binRest h)
      (by unfold FmpzPolyBinCapFail at hm'; framecalc using hm' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyBinFail; framecalc using h2)
  dsimp only [Func.wp, fmpz_poly_gcd, fmpz_poly_gcd_body]
  wp_unfold; refine ⟨pool, hldPool, arena, hldAr, ?_⟩
  refine wp_join0 (fun m0 => m0 = m ∧ (A ≠ [] ∨ B ≠ [])) ?_ ?_
  · rintro _ m0 ⟨hm0e, hNotBoth0⟩; subst m0; dsimp only [Blocks.get_here]
    wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
    fbranch hA0 hAnz
    · have hAeq : A = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hA0; rwa [hANat] at this)
      have hBne : B ≠ [] := hNotBoth0.resolve_left (by simp [hAeq])
      subst hAeq
      exact gcd_zero_branch_wp hIsNeg hNeg hSet hwf harWf hBne (by framecalc using hctx)
        (fun rc st' ar' al' d' m' G hrc hwf' hExt har' hExtAr hCons hNoRe h1 hG hm' =>
          hFinishOk rc st' ar' al' d' m' G hrc hwf' hExt har' hExtAr hCons hNoRe h1 hG hm')
        (fun rc st' ar' al' d' m' hrc hwf' hExt har' hExtAr hCons hNoRe h0 hm' =>
          hFinishFail rc st' ar' al' d' m' hrc hwf' hExt har' hExtAr hCons hNoRe h0 hm')
    · have hAne : A ≠ [] := fun h => hAnz (by rw [h]; rfl)
      refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩
      fbranch hB0 hBnz
      · have hBeq : B = [] := List.eq_nil_of_length_eq_zero
          (by have := congrArg BitVec.toNat hB0; rwa [hBNat] at this)
        subst hBeq
        have habNe : a ≠ b := fun h => by
          subst h; exact hAne (fmpzPolyBinCapPre_eq_of_alias (by framecalc using hctx :
            (FmpzPolyBinCapPre st res a a A [] alloc allocA allocB dRes dA dB ⋆ _) m))
        have hctxSw := sep_mono
          (P' := FmpzPolyBinCapPre st res b a [] A alloc allocB allocA dRes dB dA)
          (fun _ h => fmpzPolyBinCapPre_swap habNe h)
          (by framecalc using hctx :
            (FmpzPolyBinCapPre st res a b A [] alloc allocA allocB dRes dA dB ⋆ _) m)
        exact gcd_zero_branch_wp hIsNeg hNeg hSet hwf harWf hAne (by framecalc using hctxSw)
          (fun rc st' ar' al' d' m' G hrc hwf' hExt har' hExtAr hCons hNoRe h1 hG hm' =>
            hFinishOk rc st' ar' al' d' m' G hrc hwf' hExt har' hExtAr hCons
              (by simpa [hAne] using hNoRe) h1 (zPolyIsGcd_symm hG) (by
                unfold FmpzPolyBinCapPost at hm' ⊢
                have hsw := sep_mono (P' := FmpzPolyBinCapRest st' res a b A [] allocA allocB dA dB)
                  (fun _ h => fmpzPolyBinCapRest_swap (Ne.symm habNe) h)
                  (by framecalc using hm' :
                    (FmpzPolyBinCapRest st' res b a [] A allocB allocA dB dA ⋆ _) m')
                framecalc using hsw))
          (fun rc st' ar' al' d' m' hrc hwf' hExt har' hExtAr hCons hNoRe h0 hm' =>
            hFinishFail rc st' ar' al' d' m' hrc hwf' hExt har' hExtAr hCons
              (by simpa [hAne] using hNoRe) h0 (by
                unfold FmpzPolyBinCapFail at hm' ⊢
                have hsw := sep_mono (P' := FmpzPolyBinCapRest st' res a b A [] allocA allocB dA dB)
                  (fun _ h => fmpzPolyBinCapRest_swap (Ne.symm habNe) h)
                  (by framecalc using hm' :
                    (FmpzPolyBinCapRest st' res b a [] A allocB allocA dB dA ⋆ _) m')
                framecalc using hsw))
      · have hBne : B ≠ [] := fun h => hBnz (by rw [h]; rfl)
        have hApos : 1 ≤ A.length := by
          cases A with | nil => exact absurd rfl hAne | cons _ _ => simp
        have hBpos : 1 ≤ B.length := by
          cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
        refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
        refine binCapPre_content_a hwf (by framecalc using hctx)
          fun ca st1 m1 hwf1 hExt1 hcaRes hm1 => ?_
        refine wp_call_spec hCont ?_; dsimp only [vals, Arg.val]
        refine binCapPre_content_b hwf1 (by framecalc using hm1)
          fun cb st2 m2 hwf2 hExt12 hcbRes hm2 => ?_
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        have hFail2 : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             FlintArenaAt arena ar ⋆
             FmpzPolyBinCapPre stF res a b A B alloc allocA allocB dRes dA dB ⋆ R) mF →
            Q (0#64, ()) mF := fun stF mF hwfF hExtF hmF => by
          have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
              FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB)
            (fun _ h => fmpzPolyBinCapPre_to_res h)
            (by framecalc using hmF :
              (FmpzPolyBinCapPre stF res a b A B alloc allocA allocB dRes dA dB ⋆ _) mF)
          have hctxF := flintPolyCtx_repack (ctxPtr := ctx) (st := stF) (ar := ar) (m := mF)
            (by framecalc using hmRes)
          exact hFinishFail 0#64 stF ar alloc dRes mF (Or.inl rfl) hwfF hExtF harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
            (fun _ => ⟨rfl, rfl, rfl⟩) rfl (by unfold FmpzPolyBinCapFail; framecalc using hctxF)
        fbranch hca0 hcaNz; · exact hFail2 st2 m2 hwf2 hExt02 (by framecalc using hm2)
        fbranch hcb0 hcbNz; · exact hFail2 st2 m2 hwf2 hExt02 (by framecalc using hm2)
        have hcaDen : BigInt.Denotes st2 ca (zPolyContent A : Int) :=
          BigInt.Denotes.mono hExt12 (hcaRes.resolve_left hcaNz)
        have hcbDen : BigInt.Denotes st2 cb (zPolyContent B : Int) := hcbRes.resolve_left hcbNz
        refine wp_call_spec hGcdOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, (zPolyContent A : Int), (zPolyContent B : Int), _, hwf2, hcaDen, hcbDen,
          by framecalc using hm2, ?_⟩
        dsimp only; intro cg st3 m3 hwf3 hExt23 hcgRes hm3
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        have hm3' := sep_mono
          (P' := FmpzPolyBinCapPre st3 res a b A B alloc allocA allocB dRes dA dB)
          (fun _ h => fmpzPolyBinCapPre_mono hExt23 h)
          (by framecalc using hm3 :
            (FmpzPolyBinCapPre st2 res a b A B alloc allocA allocB dRes dA dB ⋆ _) m3)
        fbranch hcg0 hcgNz; · exact hFail2 st3 m3 hwf3 hExt03 (by framecalc using hm3')
        have hcgDen : BigInt.Denotes st3 cg
            ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int) := by
          simpa [Int.natAbs_natCast] using hcgRes.resolve_left hcgNz
        let cgZ : Int := ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int)
        let maxN := max A.length B.length
        let minN := min A.length B.length
        have hmaxNat : (BitVec.ofNat 64 maxN).toNat = maxN := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hminNat : (BitVec.ofNat 64 minN).toNat = minN := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have ⟨hRdA3, hRdB3⟩ := fmpzPolyBinCapPre_reads hm3'
        rcases hRdA3 with ⟨_, _, _, _, _, _, _, _, _, hldLA3, _, _⟩
        rcases hRdB3 with ⟨_, _, _, _, _, _, _, _, _, hldLB3, _, _⟩
        refine wp_join_vars1 (t1 := i64) (fun maxBv mM => maxBv = BitVec.ofNat 64 maxN ∧ mM = m3)
          ?_ ?_
        · rintro _ maxBv mM ⟨hmaxEq, hmMeq⟩; subst maxBv mM; dsimp only [Blocks.get_here]
          refine wp_join_vars1 (t1 := i64) (fun minBv mN => minBv = BitVec.ofNat 64 minN ∧ mN = m3)
            ?_ ?_
          · rintro _ minBv mN ⟨hminEq, hmNeq⟩; subst minBv mN; dsimp only [Blocks.get_here]
            obtain ⟨n0, ws0, hws0Len, hbuf0, hRebuild⟩ := fmpzPolyBinCapPre_to_buf_and_rebuild hm3'
            refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
            refine ⟨ar, n0, ws0, dRes, _, harWf, by framecalc using hbuf0, ?_⟩
            dsimp only; intro rcF ar1 ws1 dRes1 m4 _ har1 hExtAr1 hCons1 hNoRe1
            constructor; rotate_left 1
            · intro _ har1e hd1e hm4; subst ar1 dRes1
              fbranch hF0 hFNz; rotate_left 1; · exact absurd rfl hFNz
              have hsp := withDom_mono_pred (P := FmpzPolyBufAt res n0 ws0)
                (P' := FmpzPolySlotCap res ws0.length) (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
                (by framecalc using hm4 : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆ _) m4)
              rw [hws0Len] at hsp
              have hctx4 := flintPolyCtx_repack (ctxPtr := ctx) (st := st3) (ar := ar) (m := m4)
                (by framecalc using hsp)
              exact hFinishFail 0#64 st3 ar alloc dRes m4 (Or.inl rfl) hwf3 hExt03 harWf
                (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
                (fun _ => ⟨rfl, rfl, rfl⟩) rfl (by unfold FmpzPolyBinCapFail; framecalc using hctx4)
            · intro _ _ hgeMin htakeEq hm4
              fbranch hF0 hFNz; · exact absurd hF0 (by decide)
              rw [hminNat] at hgeMin
              have hnoR : (if A = [] then B.length else if B = [] then A.length
                  else min A.length B.length) ≤ alloc →
                  ar1 = ar ∧ dRes1 = dRes ∧ ws1.length = alloc := fun h => by
                simp only [hAne, hBne, ↓reduceIte] at h
                obtain ⟨ha, hd, hw⟩ := hNoRe1 (by rw [hminNat, hws0Len]; exact h)
                exact ⟨ha, hd, by rw [hw, hws0Len]⟩
              have hBin4 := hRebuild ws1 dRes1 _ m4 htakeEq (by framecalc using hm4)
              have hldTop4 : loadVal m4 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
                loadVal_cell64 (by unfold FlintArenaAt at hBin4; framecalc using hBin4)
              wp_unfold; refine ⟨BitVec.ofNat 64 ar1.top, hldTop4, ?_⟩
              refine alloc7_poly_scratch_wp (maxN := maxN) hAlloc har1 (by omega) (by omega)
                (by framecalc using hBin4) (fun mF hmF => by
                  have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆
                      FmpzPolyBinCapRest st3 res a b A B allocA allocB dA dB)
                    (fun _ h => fmpzPolyBinCapPre_to_res h)
                    (by framecalc using hmF :
                      (FmpzPolyBinCapPre st3 res a b A B ws1.length allocA allocB
                        dRes1 dA dB ⋆ _) mF)
                  have hctxF := flintPolyCtx_repack (ctxPtr := ctx) (st := st3) (ar := ar1)
                    (m := mF) (by framecalc using hmRes)
                  exact hFinishFail 0#64 st3 ar1 ws1.length dRes1 mF (Or.inl rfl) hwf3 hExt03 har1
                    hExtAr1 hCons1 hnoR rfl (by unfold FmpzPolyBinCapFail; framecalc using hctxF))
                ?_
              intro uP vP rP ubP vbP rbP remP arF m7 dU dV dR _ hInvF hm7
              obtain ⟨mInit, hmInitE, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hmInit⟩ :=
                init3_poly_hdrs_m (maxN := maxN) (m0 := m7) (by omega) (by framecalc using hm7)
              have hctxInit := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := st3) (ar := arF) (m := mInit) (by framecalc using hmInit)
              wp_unfold; refine ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, ?_⟩
              rw [← hmInitE]
              refine wp_join0 (fun mUV => ∃ (stUV : PoolState) (U0 V0 : FmpzPoly),
                stUV.Wf ∧ st.Extends stUV ∧ st3.Extends stUV ∧
                zPolyIsPrimitive U0 ∧ zPolyIsPrimitive V0 ∧
                U0.length = maxN ∧ V0.length = minN ∧
                (∀ G, zPolyIsGcd G U0 V0 →
                  zPolyIsGcd G (zPolyPrimitivePart A) (zPolyPrimitivePart B)) ∧
                (FlintPolyCtxPtrs ctx pool arena stUV arF ⋆
                 WithDom (FmpzPolyAtCap stUV uP U0 maxN) dU ⋆
                 WithDom (FmpzPolyAtCap stUV vP V0 maxN) dV ⋆
                 WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
                 WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆
                 FmpzPolyBinCapRest stUV res a b A B allocA allocB dA dB ⋆ R) mUV) ?_ ?_
              · rintro _ mUV ⟨stUV, U0, V0, hwfUV, hExt0UV, hExt3UV, hU0p, hV0p, hU0len, hV0len,
                  hEqv0, hmUV⟩
                dsimp only [Blocks.get_here]
                refine wp_join0 (fun mPrs => ∃ stP : PoolState,
                  stP.Wf ∧ st.Extends stP ∧ st3.Extends stP ∧
                  (FlintPolyCtxPtrs ctx pool arena stP arF ⋆
                   WithDom (FmpzPolyAtCap stP uP U0 maxN) dU ⋆
                   WithDom (FmpzPolyAtCap stP vP V0 maxN) dV ⋆
                   WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
                   WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆
                   FmpzPolyBinCapRest stP res a b A B allocA allocB dA dB ⋆ R) mPrs) ?_ ?_
                · rintro _ mPrs ⟨stP, hwfP, hExt0P, hExt3P, hmPrs⟩
                  dsimp only [Blocks.get_here]
                  have hldLT : loadVal mPrs i64 (arena + 8#64) =
                      some (BitVec.ofNat 64 arF.top) := by
                    have hcp := flintPolyCtxPtrs_unpack (m := mPrs) (by framecalc using hmPrs)
                    unfold FlintArenaAt at hcp; exact loadVal_cell64 (by framecalc using hcp)
                  wp_unfold; refine ⟨BitVec.ofNat 64 arF.top, hldLT, ?_⟩
                  exact gcd_prs_loop_wp hSet hPrim hSmul hPrem hwfP hInvF hnormA hnormB hAne hBne
                    hU0p hV0p (by omega) (by omega) (by omega) hgeMin (by omega) hEqv0
                    (BigInt.Denotes.mono hExt3P hcgDen) hmPrs
                    (fun stF G mF hwfF hExtPF hG hmF => hFinishOk 1#64 stF ar1 ws1.length dRes1 mF G
                      (Or.inr rfl) hwfF (PoolState.Extends.trans hExt0P hExtPF) har1 hExtAr1 hCons1
                      hnoR rfl hG hmF)
                    (fun stF mF hwfF hExtPF hmF => hFinishFail 0#64 stF ar1 ws1.length dRes1 mF
                      (Or.inl rfl) hwfF (PoolState.Extends.trans hExt0P hExtPF) har1 hExtAr1 hCons1
                      hnoR rfl hmF)
                · intro jPrs hjPrs
                  exact gcd_mod_fast_wp hGcdMod hSmul hwfUV hInvF hnormA hnormB hAne hBne hU0p hV0p
                    hV0len hgeMin hEqv0 (BigInt.Denotes.mono hExt3UV hcgDen) hmUV
                    (fun stF G mF hwfF hExtUF hG hmF => hFinishOk 1#64 stF ar1 ws1.length dRes1 mF G
                      (Or.inr rfl) hwfF (PoolState.Extends.trans hExt0UV hExtUF) har1 hExtAr1 hCons1
                      hnoR rfl hG hmF)
                    (fun stF mF hwfF hExtUF hmF => hFinishFail 0#64 stF ar1 ws1.length dRes1 mF
                      (Or.inl rfl) hwfF (PoolState.Extends.trans hExt0UV hExtUF) har1 hExtAr1 hCons1
                      hnoR rfl hmF)
                    (fun stM mM hwfM hExtUF hmM => hjPrs mM ⟨stM, hwfM,
                      PoolState.Extends.trans hExt0UV hExtUF,
                      PoolState.Extends.trans hExt3UV hExtUF, hmM⟩)
              · intro jUV hjUV
                have ⟨hRdAi, hRdBi⟩ := fmpzPolyBinCapPre_reads (by framecalc using hctxInit :
                  (FmpzPolyBinCapPre st3 res a b A B ws1.length allocA allocB
                    dRes1 dA dB ⋆ _) mInit)
                rcases hRdAi with ⟨_, _, _, _, _, _, _, _, _, hldLAi, _, _⟩
                rcases hRdBi with ⟨_, _, _, _, _, _, _, _, _, hldLBi, _, _⟩
                wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLAi,
                  BitVec.ofNat 64 B.length, hldLBi, ?_⟩
                have hPA := (zPolyPrimitivePart_props (by rwa [← hnormA])).1
                have hPB := (zPolyPrimitivePart_props (by rwa [← hnormB])).1
                have hPAlen : (zPolyPrimitivePart A).length = A.length := by
                  have := zPolyPrimitivePart_length (by rwa [← hnormA]); rwa [← hnormA] at this
                have hPBlen : (zPolyPrimitivePart B).length = B.length := by
                  have := zPolyPrimitivePart_length (by rwa [← hnormB]); rwa [← hnormB] at this
                fbranch hgeLen hltLen
                · rw [hANat, hBNat] at hgeLen
                  exact gcd_prim_pair_wp (A := A) (B := B) (maxN := maxN) (res := res)
                    hPrim hwf3 hInvF (by omega) (by omega) (by framecalc using hctxInit)
                    (fun stF mF hwfF hExt3F hmF => hFinishFail 0#64 stF ar1 ws1.length dRes1 mF
                      (Or.inl rfl) hwfF (PoolState.Extends.trans hExt03 hExt3F) har1 hExtAr1 hCons1
                      hnoR rfl (by
                        have hAt := flintPolyCtxPtrs_to_at (m := mF) (by framecalc using hmF)
                        unfold FmpzPolyBinCapFail; framecalc using hAt))
                    (fun stF mF hwfF hExt3F hmF => hjUV mF ⟨stF, zPolyPrimitivePart A,
                      zPolyPrimitivePart B, hwfF, PoolState.Extends.trans hExt03 hExt3F, hExt3F,
                      hPA, hPB, by omega, by omega, fun _ h => h, hmF⟩)
                · rw [hANat, hBNat] at hltLen
                  have habNe : a ≠ b := fun h => by
                    subst h
                    have hEq := fmpzPolyBinCapPre_eq_of_alias (by framecalc using hctxInit :
                      (FmpzPolyBinCapPre st3 res a a A B ws1.length allocA allocB dRes1 dA dB ⋆ _)
                        mInit)
                    rw [hEq] at hltLen; omega
                  have hctxSw := sep_mono
                    (P' := FmpzPolyBinCapPre st3 res b a B A ws1.length allocB allocA dRes1 dB dA)
                    (fun _ h => fmpzPolyBinCapPre_swap habNe h)
                    (by framecalc using hctxInit :
                      (FmpzPolyBinCapPre st3 res a b A B ws1.length allocA allocB dRes1 dA dB ⋆ _)
                        mInit)
                  exact gcd_prim_pair_wp (A := B) (B := A) (maxN := maxN) (res := res)
                    hPrim hwf3 hInvF (by omega) (by omega) (by framecalc using hctxSw)
                    (fun stF mF hwfF hExt3F hmF => hFinishFail 0#64 stF ar1 ws1.length dRes1 mF
                      (Or.inl rfl) hwfF (PoolState.Extends.trans hExt03 hExt3F) har1 hExtAr1 hCons1
                      hnoR rfl (by
                        unfold FmpzPolyBinCapFail
                        have hsw := sep_mono
                          (P' := FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB)
                          (fun _ h => fmpzPolyBinCapRest_swap (Ne.symm habNe) h)
                          (by framecalc using hmF :
                            (FmpzPolyBinCapRest stF res b a B A allocB allocA dB dA ⋆ _) mF)
                        have hAt := flintPolyCtxPtrs_to_at (m := mF) (by framecalc using hsw)
                        framecalc using hAt))
                    (fun stF mF hwfF hExt3F hmF => hjUV mF ⟨stF, zPolyPrimitivePart B,
                      zPolyPrimitivePart A, hwfF, PoolState.Extends.trans hExt03 hExt3F, hExt3F,
                      hPB, hPA, by omega, by omega, fun _ h => zPolyIsGcd_symm h, by
                        have hsw := sep_mono
                          (P' := FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB)
                          (fun _ h => fmpzPolyBinCapRest_swap (Ne.symm habNe) h)
                          (by framecalc using hmF :
                            (FmpzPolyBinCapRest stF res b a B A allocB allocA dB dA ⋆ _) mF)
                        framecalc using hsw⟩)
          · intro jMin hjMin
            wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA3,
              BitVec.ofNat 64 B.length, hldLB3, ?_⟩
            fbranch hlt hge
            · rw [hANat, hBNat] at hlt
              exact ⟨BitVec.ofNat 64 A.length, hldLA3,
                hjMin (BitVec.ofNat 64 A.length) m3 ⟨by congr 1; omega, rfl⟩⟩
            · rw [hANat, hBNat] at hge
              exact ⟨BitVec.ofNat 64 B.length, hldLB3,
                hjMin (BitVec.ofNat 64 B.length) m3 ⟨by congr 1; omega, rfl⟩⟩
        · intro jMax hjMax
          wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA3,
            BitVec.ofNat 64 B.length, hldLB3, ?_⟩
          fbranch hgt hle
          · rw [hANat, hBNat] at hgt
            exact ⟨BitVec.ofNat 64 A.length, hldLA3,
              hjMax (BitVec.ofNat 64 A.length) m3 ⟨by congr 1; omega, rfl⟩⟩
          · rw [hANat, hBNat] at hle
            exact ⟨BitVec.ofNat 64 B.length, hldLB3,
              hjMax (BitVec.ofNat 64 B.length) m3 ⟨by congr 1; omega, rfl⟩⟩
  · intro jNB hjNB
    wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA0, ?_⟩
    fbranch hA0 hAnz
    · have hAeq : A = [] := List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hA0; rwa [hANat] at this)
      refine ⟨BitVec.ofNat 64 B.length, hldLB0, ?_⟩
      fbranch hB0 hBnz
      · have hBeq : B = [] := List.eq_nil_of_length_eq_zero
          (by have := congrArg BitVec.toNat hB0; rwa [hBNat] at this)
        have hmRes := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
            FmpzPolyBinCapRest st res a b A B allocA allocB dA dB)
          (fun _ h => fmpzPolyBinCapPre_to_res h)
          (by framecalc using hmCap :
            (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
        obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st)
          (by framecalc using hmRes : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
        exact ⟨hst, hFinishOk 1#64 st ar alloc dRes _ [] (Or.inr rfl) hwf
          (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
          (ArenaState.Conserves.refl ar dRes) (fun _ => ⟨rfl, rfl, rfl⟩) rfl
          (by rw [hAeq, hBeq]; exact zPolyIsGcd_zero_zero)
          (by unfold FmpzPolyBinCapPost; framecalc using hm1)⟩
      · exact hjNB m ⟨rfl, Or.inr fun h => hBnz (by rw [h]; rfl)⟩
    · exact hjNB m ⟨rfl, Or.inl fun h => hAnz (by rw [h]; rfl)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
