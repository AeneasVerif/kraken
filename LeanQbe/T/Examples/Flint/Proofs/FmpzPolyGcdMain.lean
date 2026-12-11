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
      (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
       FmpzPolyBinCapPost stF res a b A B G ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (1#64, ()) mF)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → stUV.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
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
              framecalc using hmRel)⟩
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
              framecalc using hmRel)⟩
  · exact hPrs stUV mUV hwfUV (PoolState.Extends.refl stUV) hmUV


private theorem gcd_zero_branch_ptrs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    {ctx pool arena res a b : BitVec 64} {st : PoolState} {ar : ArenaState} {B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hBne : B ≠ [])
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
      FmpzPolyBinCapPre st res a b [] B alloc allocA allocB dRes dA dB ⋆ R) m)
    (hOk : ∀ rc st' ar' al' d' m' G, (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes d' →
      (B.length ≤ alloc → ar' = ar ∧ d' = dRes ∧ al' = alloc) →
      rc = 1#64 → zPolyIsGcd G [] B →
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
       FmpzPolyBinCapPost st' res a b [] B G al' allocA allocB d' dA dB ⋆ R) m' → Q (1#64, ()) m')
    (hFail : ∀ rc st' ar' al' d' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes d' →
      (B.length ≤ alloc → ar' = ar ∧ d' = dRes ∧ al' = alloc) →
      rc = 0#64 →
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
       FmpzPolyBinCapFail st' res a b [] B al' allocA allocB d' dA dB ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (gcdZeroBranchExpr ctx pool arena res b) m := by
  have ⟨_, hRdB⟩ := fmpzPolyBinCapPre_reads
    (by framecalc using hm :
      (FmpzPolyBinCapPre st res a b [] B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdB with ⟨cB, hsB, _, hnormB, hlenB, hBle, hltB, hdenB, hldCB, hldLB, _, hallB⟩
  have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlastB : (BitVec.ofNat 64 B.length - 1#64).toNat = B.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBNat]; change 1 ≤ B.length; omega),
      hBNat]; rfl
  have hldLeadB : loadVal m i64 (cB + (BitVec.ofNat 64 B.length - 1#64) * 8#64) =
      some (hsB[B.length - 1]'(by omega)) := by
    rw [Ext.bv64_ptr_add_mul8, hlastB]; exact hallB (B.length - 1) (by omega)
  have hdLeadB : BigInt.Denotes st (hsB[B.length - 1]'(by omega)) (zPolyLead B) := by
    rw [zPolyLead_eq_getD hnormB hBne, list_getD_lt (by omega)]
    exact BigIntListDenotes.getElem hdenB (B.length - 1) (by omega) (by omega)
  have hleadNz : zPolyLead B ≠ 0 := by
    rw [zPolyLead_eq_getD hnormB hBne]; exact zPolyIsNormal_last_ne_zero hnormB hBne
  have habNe : a ≠ b := fun h => by
    subst h
    exact hBne (fmpzPolyBinCapPre_eq_of_alias (by framecalc using hm :
      (FmpzPolyBinCapPre st res a a [] B alloc allocA allocB dRes dA dB ⋆ _) m)).symm
  unfold gcdZeroBranchExpr
  wp_unfold; refine ⟨cB, hldCB, BitVec.ofNat 64 B.length, hldLB,
    hsB[B.length - 1]'(by omega), hldLeadB, ?_⟩
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zPolyLead B, _, hwf, hdLeadB, by framecalc using hm, ?_⟩
  fbranch hnegB hposB
  · have hltB' : zPolyLead B < 0 := by
      by_cases h : zPolyLead B < 0; exact h; simp [h] at hnegB
    have hGneg := (zPolyIsGcd_zero_left_cases hnormB).2 hltB'
    by_cases hra : res = a
    · subst hra; have hrb : res ≠ b := habNe
      have hUpre : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆ R) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre
        simp only [hrb, ↓reduceIte] at hm ⊢
        have h1 := withDom_mono_pred (P' := FmpzPolySlotCap res alloc)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hm : (WithDom (FmpzPolyAtCap st res [] alloc) dRes ⋆ _) m)
        framecalc using h1
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, B, alloc, allocB, dRes, dB, R, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hm1A := hm1
        exact hOk rc st1 ar1 al1 d1 m1 (zPolyNeg B) hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h1 hGneg
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
      · intro h0 hm1; wp_unfold
        have hm1A := hm1
        exact hFail rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
    · have hba : b ≠ a := Ne.symm habNe
      have hUpre : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆
          (WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ R)) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre
        by_cases hrb : res = b
        · subst hrb; simp only [hba, ↓reduceIte] at hm ⊢; framecalc using hm
        · simp only [hra, hrb, habNe, ↓reduceIte] at hm ⊢; framecalc using hm
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, B, alloc, allocB, dRes, dB, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hm1P := hm1
        have hm1A := withDom_mono_pred (P' := FmpzPolyAtCap st1 a [] allocA)
          (fun _ h => FmpzPolyAtCap.mono hExt1 h)
          (by framecalc using hm1P : (WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ _) m1)
        exact hOk rc st1 ar1 al1 d1 m1 (zPolyNeg B) hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h1 hGneg
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hm1A ⊢; framecalc using hm1A
              · simp only [hra, hrb, habNe, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
      · intro h0 hm1; wp_unfold
        have hm1P := hm1
        have hm1A := withDom_mono_pred (P' := FmpzPolyAtCap st1 a [] allocA)
          (fun _ h => FmpzPolyAtCap.mono hExt1 h)
          (by framecalc using hm1P : (WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ _) m1)
        exact hFail rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hm1A ⊢; framecalc using hm1A
              · simp only [hra, hrb, habNe, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
  · have hgtB : 0 < zPolyLead B := by
      by_cases h : zPolyLead B < 0; simp [h] at hposB; omega
    have hGpos := (zPolyIsGcd_zero_left_cases hnormB).1 hgtB
    by_cases hra : res = a
    · subst hra; have hrb : res ≠ b := habNe
      have hUpre : (FlintArenaAt arena ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FmpzPolyUnaryCapPre
        simp only [hrb, ↓reduceIte] at hm ⊢
        have h1 := withDom_mono_pred (P' := FmpzPolySlotCap res alloc)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hm : (WithDom (FmpzPolyAtCap st res [] alloc) dRes ⋆ _) m)
        framecalc using h1
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, B, alloc, allocB, dRes, dB, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc ar1 al1 d1 m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := st) (ar := ar1) (m := m1) (by framecalc using hm1)
        exact hOk rc st ar1 al1 d1 m1 B hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h1 hGpos
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)
      · intro h0 hm1; wp_unfold
        have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := st) (ar := ar1) (m := m1) (by framecalc using hm1)
        exact hFail rc st ar1 al1 d1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)
    · have hba : b ≠ a := Ne.symm habNe
      have hUpre : (FlintArenaAt arena ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ R)) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FmpzPolyUnaryCapPre
        by_cases hrb : res = b
        · subst hrb; simp only [hba, ↓reduceIte] at hm ⊢; framecalc using hm
        · simp only [hra, hrb, habNe, ↓reduceIte] at hm ⊢; framecalc using hm
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, B, alloc, allocB, dRes, dB, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc ar1 al1 d1 m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := st) (ar := ar1) (m := m1) (by framecalc using hm1)
        exact hOk rc st ar1 al1 d1 m1 B hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h1 hGpos
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1
              · simp only [hra, hrb, habNe, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)
      · intro h0 hm1; wp_unfold
        have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := st) (ar := ar1) (m := m1) (by framecalc using hm1)
        exact hFail rc st ar1 al1 d1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1
              · simp only [hra, hrb, habNe, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)


private theorem gcd_prs_loop_ptrs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hSmul : Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    {ctx pool arena res a b uP vP rP remP cg : BitVec 64}
    {st0 : PoolState} {ar1 arF : ArenaState} {A B U0 V0 : FmpzPoly}
    {ws1Len allocA allocB maxN minN : Nat}
    {dRes1 dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hwf0 : st0.Wf) (hInvF : ArenaFrameInv ar1 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hnormA : zPolyIsNormal A) (hnormB : zPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hU0p : zPolyIsPrimitive U0) (hV0p : zPolyIsPrimitive V0)
    (hU0le : U0.length ≤ maxN) (hV0le : V0.length ≤ minN) (hminMax : minN ≤ maxN)
    (hgeMin : minN ≤ ws1Len) (hmaxLt : maxN < 2 ^ 58)
    (hEqv0 : ∀ G, zPolyIsGcd G U0 V0 → zPolyIsGcd G (zPolyPrimitivePart A) (zPolyPrimitivePart B))
    (hcgDen : BigInt.Denotes st0 cg ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int))
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolyAtCap st0 uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap st0 vP V0 maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
      WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
      FmpzPolyBinCapRest st0 res a b A B allocA allocB dA dB ⋆ R) m0)
    (hOk : ∀ (stF : PoolState) (G : FmpzPoly) (mF : Mem 64), stF.Wf → st0.Extends stF →
      zPolyIsGcd G A B →
      (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
       FmpzPolyBinCapPost stF res a b A B G ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (1#64, ()) mF)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
       FmpzPolyBinCapFail stF res a b A B ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (0#64, ()) mF) :
    wp Γ Q X (gcdPrsLoopExpr ctx arena res uP vP rP cg (BitVec.ofNat 64 ar1.top)
      (BitVec.ofNat 64 arF.top)) m0 := by
  let cgZ : Int := ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int)
  have hRelFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
       WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
       FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
    intro stF mF hwfF hExtF hmF
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mF) hInvF (by framecalc using hmF)
    exact ⟨hstTop, hFail stF _ hwfF hExtF (by
      unfold FmpzPolyBinCapFail
      framecalc using hmRel)⟩
  unfold gcdPrsLoopExpr
  refine wp_join0 (fun mB => ∃ (stB : PoolState) (UB : FmpzPoly),
    stB.Wf ∧ st0.Extends stB ∧
    zPolyIsGcd UB (zPolyPrimitivePart A) (zPolyPrimitivePart B) ∧ UB.length ≤ minN ∧
    (FlintPolyCtxPtrs ctx pool arena stB arF ⋆ WithDom (FmpzPolyAtCap stB uP UB maxN) dU ⋆
     WithDom (FmpzPolySlotCap vP maxN) dV ⋆ WithDom (FmpzPolySlotCap rP maxN) dR ⋆
     region remP 8 ⋆ MemDom ar1.retired ⋆ WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
     FmpzPolyBinCapRest stB res a b A B allocA allocB dA dB ⋆ R) mB) ?_ ?_
  · rintro _ mB ⟨stB, UB, hwfB, hExt0B, hGUB, hUBmin, hmB⟩; dsimp only [Blocks.get_here]
    have hneResU : res ≠ uP := fmpzPolySlotCap_atCap_ne (m := mB) (by framecalc using hmB)
    refine wp_call_spec hSmul ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, stB, arF, UB, cgZ, ws1Len, maxN, dRes1, dU, _,
      hwfB, hInvF.1, BigInt.Denotes.mono hExt0B hcgDen,
      by unfold FmpzPolyUnaryCapPre; simp only [hneResU, ↓reduceIte]; framecalc using hmB, ?_⟩
    dsimp only; intro ok stS arS alS dS mS _ hwfS hExtBS _ _ _ hNoReS
    obtain ⟨hare, hde, hale⟩ := hNoReS (by omega); subst arS dS alS
    have hExt0S := PoolState.Extends.trans hExt0B hExtBS
    constructor
    · intro _ hmS
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
      simp only [hneResU, ↓reduceIte] at hmS
      have hmS' := sep_mono (P' := FmpzPolyBinCapRest stS res a b A B allocA allocB dA dB)
        (fun _ h => FmpzPolyBinCapRest.mono hExtBS h)
        (by framecalc using hmS : (FmpzPolyBinCapRest stB res a b A B allocA allocB dA dB ⋆ _) mS)
      have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmS' : (WithDom (FmpzPolyAtCap stS uP UB maxN) dU ⋆ _) mS)
      obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mS) hInvF (by framecalc using hmSU)
      wp_unfold; exact ⟨hstTop, hOk stS (zPolyScale cgZ UB) _ hwfS hExt0S
        (zPolyIsGcd_scale (by rwa [← hnormA]) (by rwa [← hnormB]) hGUB)
        (by unfold FmpzPolyBinCapPost
            framecalc using hmRel)⟩
    · intro _ hmS
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmS
      simp only [hneResU, ↓reduceIte] at hmS
      have hmS' := sep_mono (P' := FmpzPolyBinCapRest stS res a b A B allocA allocB dA dB)
        (fun _ h => FmpzPolyBinCapRest.mono hExtBS h)
        (by framecalc using hmS : (FmpzPolyBinCapRest stB res a b A B allocA allocB dA dB ⋆ _) mS)
      have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmS' : (WithDom (FmpzPolyAtCap stS uP UB maxN) dU ⋆ _) mS)
      wp_unfold; exact hRelFail stS mS hwfS hExt0S (by framecalc using hmSU)
  · intro jExit hjExit
    refine wp_loop_group (fun k _ mL =>
      ∃ (stL : PoolState) (UL VL : FmpzPoly),
        VL.length = k ∧ stL.Wf ∧ st0.Extends stL ∧
        zPolyIsPrimitive UL ∧ (VL = [] ∨ zPolyIsPrimitive VL) ∧
        UL.length ≤ maxN ∧ VL.length ≤ minN ∧
        (VL ≠ [] → ∀ G, zPolyIsGcd G UL VL →
          zPolyIsGcd G (zPolyPrimitivePart A) (zPolyPrimitivePart B)) ∧
        (VL = [] → zPolyIsGcd UL (zPolyPrimitivePart A) (zPolyPrimitivePart B) ∧
          UL.length ≤ minN) ∧
        (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
         WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
         WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
         WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
         FmpzPolyBinCapRest stL res a b A B allocA allocB dA dB ⋆ R) mL) ?_ ?_
    · rintro _ k ⟨⟩ mL hBack ⟨stL, UL, VL, hkV, hwfL, hExt0L, hULp, hVLp, hULle, hVLle,
        hEqvL, hDoneL, hmL⟩
      dsimp only [Blocks.get_here]
      obtain ⟨_, _, _, _, _, _, _, _, _, hldLVL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
        (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL))
      have hVLNat : (BitVec.ofNat 64 VL.length).toNat = VL.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      wp_unfold; refine ⟨BitVec.ofNat 64 VL.length, hldLVL, ?_⟩
      fbranch hVpos hV0
      · have hVLne : VL ≠ [] := fun h => by
          rw [h, List.length_nil, show (BitVec.ofNat 64 0).toNat = 0 from rfl,
            show (0 : BitVec 64).toNat = 0 from rfl] at hVpos; omega
        have hVLprim : zPolyIsPrimitive VL := hVLp.resolve_left hVLne
        refine ⟨BitVec.ofNat 64 VL.length, hldLVL, ?_⟩
        fbranch hV1 hVge2
        · have hVL1 : VL.length = 1 := by
            have := congrArg BitVec.toNat hV1; rwa [hVLNat] at this
          have hG1 : zPolyIsGcd [1] (zPolyPrimitivePart A) (zPolyPrimitivePart B) :=
            hEqvL hVLne [1] (zPolyIsGcd_of_unit_right hULp hVLprim hVL1)
          obtain ⟨cU, nU, wsU, _, hwsULen, hltU, hdU, hflatU⟩ := fmpzPolySlotCap_withDom_unpack
            (withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ _) mL))
          have hldCU : loadVal mL i64 uP = some cU := loadVal_cell64 (by framecalc using hflatU)
          have hminPos : 1 ≤ minN := by omega
          obtain ⟨hsU1, hmU1⟩ := array64_store_idx (i := 0#64) (v := 3#64)
            (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
            (by framecalc using hflatU : (array64 cU wsU ⋆ _) mL)
          obtain ⟨hsU2, hmU2⟩ := store_cell64 1#64 (by framecalc using hmU1 :
            (cell64 (uP + 8#64) (BitVec.ofNat 64 nU) ⋆ _) (storeMem mL i64 (cU + 0#64 * 8#64) 3#64))
          have hset1 : wsU.set 0 3#64 = [3#64] ++ wsU.drop 1 := by
            cases wsU with | nil => simp at hwsULen; omega | cons _ tl => simp
          have hpackU := fmpzPolyAtCap_withDom_pack (st := stL) (p := uP) (cPtr := cU) (P := [1])
            (hs := [3#64]) (tail := wsU.drop 1) (alloc := maxN) (D := dU)
            (m := storeMem (storeMem mL i64 (cU + 0#64 * 8#64) 3#64) i64 (uP + 8#64) 1#64)
            rfl rfl (by simp [hwsULen]; omega) hltU ⟨BigInt.Denotes.one stL, trivial⟩ hdU
            (by rw [← hset1]; framecalc using hmU2)
          have hpackUV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hpackU : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _)
              (storeMem (storeMem mL i64 (cU + 0#64 * 8#64) 3#64) i64 (uP + 8#64) 1#64))
          refine ⟨cU, hldCU, hsU1, hsU2, ?_⟩
          exact hjExit _ ⟨stL, [1], hwfL, hExt0L, hG1, by simp; omega, by framecalc using hpackUV⟩
        · have hneRU : rP ≠ uP := fmpzPolySlotCap_atCap_ne (m := mL) (by framecalc using hmL)
          have hneRV : rP ≠ vP := fmpzPolySlotCap_atCap_ne (m := mL) (by framecalc using hmL)
          have hneUV : uP ≠ vP := fmpzPolyAtCap_atCap_ne (m := mL) (by framecalc using hmL)
          refine wp_call_spec hPrem ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, stL, arF, UL, VL, maxN, maxN, maxN, dR, dU, dV, _, hwfL, hInvF.1,
            by unfold FmpzPolyBinCapPre; simp only [hneRU, hneRV, hneUV, ↓reduceIte]
               framecalc using hmL, ?_⟩
          dsimp only; intro rcR stR arR alR dRR mR _ hwfR hExtLR _ _ _ hNoReR
          obtain ⟨hare, hde, hale⟩ := hNoReR (by omega); subst arR dRR alR
          have hExt0R := PoolState.Extends.trans hExt0L hExtLR
          have hRestRUV : FmpzPolyBinCapRest stR rP uP vP UL VL maxN maxN dU dV =
              (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆
               WithDom (FmpzPolyAtCap stR vP VL maxN) dV) := by
            funext m'; unfold FmpzPolyBinCapRest; simp only [hneRU, hneRV, hneUV, ↓reduceIte]
          constructor; rotate_left 1
          · intro _ hmF; fbranch hR0 hRNz; rotate_left 1; · exact absurd rfl hRNz
            unfold FmpzPolyBinCapFail at hmF; rw [hRestRUV] at hmF
            have hmF' := sep_mono (P' := FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB)
              (fun _ h => FmpzPolyBinCapRest.mono hExtLR h)
              (by framecalc using hmF :
                (FmpzPolyBinCapRest stL res a b A B allocA allocB dA dB ⋆ _) mR)
            have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmF' : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
            have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mR)
            wp_unfold; exact hRelFail stR mR hwfR hExt0R (by framecalc using hmFV)
          · intro _ RL hPremSpec hmR; fbranch hR0 hRNz; · exact absurd hR0 (by decide)
            unfold FmpzPolyBinCapPost at hmR; rw [hRestRUV] at hmR
            have hmR' := sep_mono (P' := FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB)
              (fun _ h => FmpzPolyBinCapRest.mono hExtLR h)
              (by framecalc using hmR :
                (FmpzPolyBinCapRest stL res a b A B allocA allocB dA dB ⋆ _) mR)
            obtain ⟨_, _, _, _, _, _, _, _, _, hldLRL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
              (by framecalc using hmR' : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mR))
            have hRLle : RL.length ≤ maxN := by
              rcases hPremSpec.2.2.1 with h0 | hlt
              · simp [h0]
              · rw [← hVLprim.1] at hlt; omega
            wp_unfold; refine ⟨BitVec.ofNat 64 RL.length, hldLRL, ?_⟩
            fbranch hRL0 hRLnz
            · have hRLeq : RL = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg BitVec.toNat hRL0
                rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
              rw [hRLeq] at hPremSpec
              have hGV : zPolyIsGcd VL (zPolyPrimitivePart A) (zPolyPrimitivePart B) :=
                hEqvL hVLne VL ((zPolyIsGcd_of_pseudoRem hULp hVLprim hPremSpec).1 rfl)
              have hctxR := flintPolyCtxPtrs_unpack (m := mR) (by framecalc using hmR')
              have hmUS := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                (fun _ h => fmpzPolyAtCap_to_slotCap h)
                (by framecalc using hctxR : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
              refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
              refine ⟨stR, arF, VL, maxN, maxN, dU, dV, _, hwfR, hInvF.1,
                by unfold FmpzPolyUnaryCapPre; simp only [hneUV, ↓reduceIte]; framecalc using hmUS,
                ?_⟩
              dsimp only; intro rcS arS alS dS mS _ _ _ _ hNoReS
              obtain ⟨hare, hde, hale⟩ := hNoReS (by omega); subst arS dS alS
              constructor; rotate_left 1
              · intro _ hmF; fbranch hS0 hSNz; rotate_left 1; · exact absurd rfl hSNz
                unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                simp only [hneUV, ↓reduceIte] at hmF
                have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stR) (ar := arF) (m := mS) (by framecalc using hmF)
                have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxF : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mS)
                have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmFV : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mS)
                wp_unfold; exact hRelFail stR mS hwfR hExt0R (by framecalc using hmFR)
              · intro _ hmS; fbranch hS0 hSNz; · exact absurd hS0 (by decide)
                unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
                simp only [hneUV, ↓reduceIte] at hmS
                have hctxS := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stR) (ar := arF) (m := mS) (by framecalc using hmS)
                have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxS : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mS)
                have hmSR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmSV : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mS)
                exact hjExit mS ⟨stR, VL, hwfR, hExt0R, hGV, hVLle, by framecalc using hmSR⟩
            · have hRLne : RL ≠ [] := fun h => hRLnz (by rw [h]; rfl)
              have hRLlt : RL.length < VL.length := by
                have := hPremSpec.2.2.1.resolve_left hRLne; rwa [← hVLprim.1] at this
              refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stR, arF, RL, maxN, maxN, dR, dR, _, hwfR, hInvF.1,
                by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hmR', ?_⟩
              dsimp only; intro rcP stP2 arP2 alP2 dP2 mP2 _ hwfP2 hExtRP _ _ _ hNoReP
              obtain ⟨hare, hde, hale⟩ := hNoReP (by omega); subst arP2 dP2 alP2
              have hExt0P2 := PoolState.Extends.trans hExt0R hExtRP
              constructor; rotate_left 1
              · intro _ hmF; fbranch hP0 hPNz; rotate_left 1; · exact absurd rfl hPNz
                unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                simp only [↓reduceIte, sep_emp] at hmF
                have hmF' := sep_mono
                  (P' := FmpzPolyBinCapRest stP2 res a b A B allocA allocB dA dB)
                  (fun _ h => FmpzPolyBinCapRest.mono hExtRP h)
                  (by framecalc using hmF :
                    (FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB ⋆ _) mP2)
                have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmF' : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mP2)
                have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mP2)
                wp_unfold; exact hRelFail stP2 mP2 hwfP2 hExt0P2 (by framecalc using hmFV)
              · intro _ hmP2; fbranch hP0 hPNz; · exact absurd hP0 (by decide)
                unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmP2
                simp only [↓reduceIte, sep_emp] at hmP2
                have hmP2' := sep_mono
                  (P' := FmpzPolyBinCapRest stP2 res a b A B allocA allocB dA dB)
                  (fun _ h => FmpzPolyBinCapRest.mono hExtRP h)
                  (by framecalc using hmP2 :
                    (FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB ⋆ _) mP2)
                have hmP2V := withDom_mono_pred (P' := FmpzPolyAtCap stP2 vP VL maxN)
                  (fun _ h => FmpzPolyAtCap.mono hExtRP h)
                  (by framecalc using hmP2' : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mP2)
                have hmP2U := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmP2V : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mP2)
                let Rprim := zPolyPrimitivePart RL
                have hRprim : zPolyIsPrimitive Rprim :=
                  (zPolyPrimitivePart_props (by rw [← hPremSpec.2.1]; exact hRLne)).1
                have hRprimLen : Rprim.length = RL.length := by
                  have := zPolyPrimitivePart_length (by rw [← hPremSpec.2.1]; exact hRLne)
                  rwa [← hPremSpec.2.1] at this
                refine wp_join0 (fun mF =>
                  (FlintPolyCtxPtrs ctx pool arena stP2 arF ⋆
                   WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
                   WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
                   WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
                   FmpzPolyBinCapRest stP2 res a b A B allocA allocB dA dB ⋆ R) mF) ?_ ?_
                · rintro _ mF hmF; dsimp only [Blocks.get_here]; wp_unfold
                  exact hRelFail stP2 mF hwfP2 hExt0P2 hmF
                · intro jSetF hjSetF
                  have hctx2 := flintPolyCtxPtrs_unpack (m := mP2) (by framecalc using hmP2U)
                  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                  refine ⟨stP2, arF, VL, maxN, maxN, dU, dV, _, hwfP2, hInvF.1,
                    by unfold FmpzPolyUnaryCapPre; simp only [hneUV, ↓reduceIte]
                       framecalc using hctx2, ?_⟩
                  dsimp only; intro rcS1 arS1 alS1 dS1 mS1 _ _ _ _ hNoReS1
                  obtain ⟨hare, hde, hale⟩ := hNoReS1 (by omega); subst arS1 dS1 alS1
                  constructor; rotate_left 1
                  · intro _ hmF; fbranch hS10 hS1Nz; rotate_left 1; · exact absurd rfl hS1Nz
                    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                    simp only [hneUV, ↓reduceIte] at hmF
                    have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := stP2) (ar := arF) (m := mS1)
                      (by framecalc using hmF)
                    have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hctxF :
                        (WithDom (FmpzPolyAtCap stP2 vP VL maxN) dV ⋆ _) mS1)
                    have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmFV :
                        (WithDom (FmpzPolyAtCap stP2 rP Rprim maxN) dR ⋆ _) mS1)
                    exact hjSetF mS1 (by framecalc using hmFR)
                  · intro _ hmS1; fbranch hS10 hS1Nz; · exact absurd hS10 (by decide)
                    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS1
                    simp only [hneUV, ↓reduceIte] at hmS1
                    have hmS1V := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmS1 :
                        (WithDom (FmpzPolyAtCap stP2 vP VL maxN) dV ⋆ _) mS1)
                    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                    refine ⟨stP2, arF, Rprim, maxN, maxN, dV, dR, _, hwfP2, hInvF.1,
                      by unfold FmpzPolyUnaryCapPre; simp only [hneRV.symm, ↓reduceIte]
                         framecalc using hmS1V, ?_⟩
                    dsimp only; intro rcS2 arS2 alS2 dS2 mS2 _ _ _ _ hNoReS2
                    obtain ⟨hare, hde, hale⟩ := hNoReS2 (by omega); subst arS2 dS2 alS2
                    constructor; rotate_left 1
                    · intro _ hmF; fbranch hS20 hS2Nz; rotate_left 1; · exact absurd rfl hS2Nz
                      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                      simp only [hneRV.symm, ↓reduceIte] at hmF
                      have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                        (arenaPtr := arena) (st := stP2) (ar := arF) (m := mS2)
                        (by framecalc using hmF)
                      have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hctxF :
                          (WithDom (FmpzPolyAtCap stP2 uP VL maxN) dU ⋆ _) mS2)
                      have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hmFU :
                          (WithDom (FmpzPolyAtCap stP2 rP Rprim maxN) dR ⋆ _) mS2)
                      exact hjSetF mS2 (by framecalc using hmFR)
                    · intro _ hmS2; fbranch hS20 hS2Nz; · exact absurd hS20 (by decide)
                      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS2
                      simp only [hneRV.symm, ↓reduceIte] at hmS2
                      obtain ⟨hstLoop, hmS3⟩ := store_cell64 (BitVec.ofNat 64 arF.top)
                        (by unfold FlintArenaAt at hmS2; framecalc using hmS2 :
                          (cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆ _) mS2)
                      have hctxS3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                        (arenaPtr := arena) (st := stP2) (ar := arF)
                        (m := storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top))
                        (by unfold FlintArenaAt; framecalc using hmS3)
                      have hmRS3 := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hctxS3 :
                          (WithDom (FmpzPolyAtCap stP2 rP Rprim maxN) dR ⋆ _)
                            (storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top)))
                      wp_unfold; refine ⟨hstLoop, ?_⟩
                      exact hBack Rprim.length () _ (by omega)
                        ⟨stP2, VL, Rprim, rfl, hwfP2, hExt0P2, hVLprim, Or.inr hRprim,
                         by omega, by omega,
                         fun _ G hG => hEqvL hVLne G
                           ((zPolyIsGcd_of_pseudoRem hULp hVLprim hPremSpec).2 hRLne G hG),
                         fun h0 => absurd h0 hRprim.2.1, by framecalc using hmRS3⟩
      · have hVL0 : VL = [] := List.eq_nil_of_length_eq_zero (by
          rw [hVLNat, show (0 : BitVec 64).toNat = 0 from rfl] at hV0; omega)
        obtain ⟨hGU, hULmin⟩ := hDoneL hVL0
        have hmLV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL)
        exact hjExit mL ⟨stL, UL, hwfL, hExt0L, hGU, hULmin, by framecalc using hmLV⟩
    · intro jL hjL; wp_unfold
      exact hjL V0.length () m0 ⟨st0, U0, V0, rfl, hwf0, PoolState.Extends.refl st0,
        hU0p, Or.inr hV0p, hU0le, hV0le, fun _ => hEqv0, fun h => absurd h hV0p.2.1, hm0⟩

public section

/-- `fmpz_poly_gcd(ctx, res, a, b) -> {0, 1}`: capacity/domain-preserving exact GCD. -/
theorem fmpz_poly_gcd_cap_wp (Γ : Env)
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
    ∀ xs m Q X,
      ((fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
        ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
          (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
          st.Wf ∧ ar.Wf ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
           FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
          let need :=
            if A = [] then B.length else if B = [] then A.length else min A.length B.length
          ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
            (dRes' : BitVec 64 → Prop) (m' : Mem 64),
            (rc = 0#64 ∨ rc = 1#64) →
            st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
            (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
            (rc = 1#64 →
              ∀ G : FmpzPoly, zPolyIsGcd G A B →
                (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
                 FmpzPolyBinCapPost st' resPtr aPtr bPtr A B G
                   alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
            (rc = 0#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               FmpzPolyBinCapFail st' resPtr aPtr bPtr A B
                 alloc' allocA allocB dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')) :
        Spec [i64, i64, i64, i64] [i64]) xs m Q X →
      Func.wp Γ fmpz_poly_gcd.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf, hmCap, hQ⟩
  have hctx := flintPolyCtxPtrs_unpack (m := m) (by framecalc using hmCap)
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
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
       FmpzPolyBinCapPost st' res a b A B G alloc' allocA allocB dRes' dA dB ⋆ R) m' →
      Q (1#64, ()) m' :=
    fun rc st' ar' alloc' dRes' m' G hrc hwf' hExt har' hExtAr hCons hNoRe h1 hG hm' =>
      (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).1 h1 G hG hm'
  have hFinishFail : ∀ rc st' ar' alloc' dRes' m',
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      ((if A = [] then B.length else if B = [] then A.length else min A.length B.length) ≤ alloc →
        ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
      rc = 0#64 →
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
       FmpzPolyBinCapFail st' res a b A B alloc' allocA allocB dRes' dA dB ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe h0 hm' =>
      (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt har' hExtAr hCons hNoRe).2 h0 hm'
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
      exact gcd_zero_branch_ptrs_wp hIsNeg hNeg hSet hwf harWf hBne (by framecalc using hctx)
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
        exact gcd_zero_branch_ptrs_wp hIsNeg hNeg hSet hwf harWf hAne (by framecalc using hctxSw)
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
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := stF) (ar := ar) (m := mF) (by framecalc using hmRes)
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
              have hctx4 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := st3) (ar := ar) (m := m4) (by framecalc using hsp)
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
                  have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                    (arenaPtr := arena) (st := st3) (ar := ar1) (m := mF)
                    (by framecalc using hmRes)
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
                  exact gcd_prs_loop_ptrs_wp hSet hPrim hSmul hPrem hwfP hInvF hnormA hnormB hAne
                    hBne hU0p hV0p (by omega) (by omega) (by omega) hgeMin (by omega) hEqv0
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
                      hnoR rfl (by unfold FmpzPolyBinCapFail; framecalc using hmF))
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
                        framecalc using hsw))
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
  obtain ⟨allocA, allocB, dA, dB, hcap⟩ := fmpzPolyBinCapPre_of_binPre
    (by framecalc using hm : (FmpzPolyBinPre st res a b A B alloc dRes ⋆ _) m)
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hcap : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  refine fmpz_poly_gcd_cap_wp Γ hIsNeg hNeg hSet hCont hGcdOom hFit hAlloc hPrim hGcdMod hSmul hPrem
    (ctx, res, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, alloc, allocA, allocB, dRes, dA, dB, R, hwf, harWf,
      by framecalc using hptrs, fun rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr
        hCons hNoRe => ⟨fun h1 G hG hm' => ?_, fun h0 hm' => ?_⟩⟩
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapPost at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1 G hG
      (by unfold FmpzPolyBinPost; framecalc using h2)
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have h2 := sep_mono (P' := FmpzPolyBinRest st' res a b A B)
      (fun _ => fmpzPolyBinCapRest_to_binRest)
      (by unfold FmpzPolyBinCapFail at h1'; framecalc using h1' :
        (FmpzPolyBinCapRest st' res a b A B allocA allocB dA dB ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by unfold FmpzPolyBinFail; framecalc using h2)

end

end LeanQbe.T.Examples.Flint.Proofs
