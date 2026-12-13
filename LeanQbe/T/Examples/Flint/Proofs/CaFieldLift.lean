/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Flint.Proofs.CaFieldLiftBody
import LeanQbe.T.Examples.Flint.Proofs.CaFieldLiftNf
import LeanQbe.T.Examples.Flint.Proofs.CaFieldRescale

/-!
# FrameCalc WP Soundness Proof for `ca_lift_to_field` (`Flint/Proofs/CaFieldLift.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fn 22):
* `ca_lift_to_field`: lifting `ℚ → any`, `NF → MPOLY`, `MPOLY → MPOLY`, with in-place `res == x`
  aliasing handled via arena copy.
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps


section

private theorem ca_lift_mpoly_init_fail_retire {L : CaCtxLayout} {ctx resPtr dstFi : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {R1 R : Mem 64 → Prop} {m : Mem 64}
    (har1 : ar1.Wf)
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hm : (CaCtxFullAt L ctx st ar1 cs ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
      cell64 (resPtr + 64#64) 0#64 ⋆ cell64 (resPtr + 72#64) 0#64 ⋆
      cell64 (resPtr + 80#64) 0#64 ⋆ cell64 (resPtr + 88#64) 0#64 ⋆
      cell64 (resPtr + 96#64) 0#64 ⋆ cell64 (resPtr + 104#64) 0#64 ⋆
      cell64 (resPtr + 112#64) 0#64 ⋆ cell64 (resPtr + 120#64) 0#64 ⋆
      cell64 (resPtr + 128#64) 0#64 ⋆ cell64 (resPtr + 136#64) 0#64 ⋆ R1) m) :
    ∃ ar2, ar2.Wf ∧ ar1.Extends ar2 ∧ (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot resPtr ⋆ R) m := by
  have hR16 := sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0) (P' := region (resPtr + 16#64) 16)
    (fun _ => bigRatAtRat_to_region16)
    (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64)) (P' := region (resPtr + 32#64) 32)
    (fun _ => fmpqPolyEmptySlot_to_region32)
    (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m)
  have hR40a := mpolyCells5_to_region40 (p := resPtr + 64#64) (m := m) (by framecalc using hR32)
  have hR40b := mpolyCells5_to_region40 (p := resPtr + 104#64) (m := m) (by framecalc using hR40a)
  have hSl := caFullSlot_of_cells_144 (m := m) (by framecalc using hR40b)
  exact ca_lift_retire_hdr (m := m) har1 hRet (by framecalc using hSl)

private theorem ca_lift_mpoly_rescale_fail_retire {L : CaCtxLayout}
    {ctx resPtr dstFi : BitVec 64} {st1 st2 stR : PoolState} {ar3 : ArenaState}
    {cs : CaCtxState} {FP : PoolState → Mem 64 → Prop} {R1 R : Mem 64 → Prop} {mR : Mem 64}
    (hExt : st2.Extends stR) (har3 : ar3.Wf)
    (hMonoP : ∀ s1 s2 ml, s1.Extends s2 → FP s1 ml → FP s2 ml)
    (hReP : ∀ st' F' m', (BiPool.At L.poolPtr st' ⋆ FP st' ⋆ F') m' →
      (CaCtxFullAt L ctx st' ar3 cs ⋆ F') m')
    (hRet : ∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
      ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
      ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m')
    (hmR : (BiPool.At L.poolPtr stR ⋆ FmpzMpolySlot (resPtr + 64#64) ⋆
      FmpzMpolySlot (resPtr + 64#64 + 40#64) ⋆ FP st2 ⋆ cell64 resPtr dstFi ⋆
      cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆
      FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR) :
    ∃ ar4, ar4.Wf ∧ ar3.Extends ar4 ∧ (CaCtxFullAt L ctx stR ar4 cs ⋆ CaFullSlot resPtr ⋆ R) mR :=
      by
  have hFR := sep_mono (P := FP st2) (P' := FP stR) (fun _ h => hMonoP st2 stR _ hExt h)
    (by framecalc using hmR : (FP st2 ⋆ _) mR)
  have hmC := hReP stR (FmpzMpolySlot (resPtr + 64#64) ⋆ FmpzMpolySlot (resPtr + 64#64 + 40#64) ⋆
    cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆
    FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR (by framecalc using hFR)
  rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hmC
  have hR16 := sep_mono (P := BigRat.AtRat st1 (resPtr + 16#64) 0)
    (P' := region (resPtr + 16#64) 16) (fun _ => bigRatAtRat_to_region16)
    (by framecalc using hmC : (BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ _) mR)
  have hR32 := sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
    (P' := region (resPtr + 32#64) 32) (fun _ => fmpqPolyEmptySlot_to_region32)
    (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) mR)
  have hSl := caFullSlot_of_mpoly_slots_lift (m := mR) (by framecalc using hR32)
  exact ca_lift_retire_hdr (m := mR) har3 hRet (by framecalc using hSl)

private theorem ca_lift_mpoly_canon_ok_den {cs : CaCtxState} {fi D : Nat} {dstFi : BitVec 64}
    {esS esD : List Nat} {idS idD : List FmpzMpoly} {ivS ivD : Bool} {scS scD : Int}
    {vpS vpD : FmpzPoly} {num den num1 den1 num2 den2 : FmpzMpoly} {Xc : FmpzMpolyQ}
    (hsf : cs.fields[fi]? = some (.mpoly esS idS ivS scS vpS))
    (hdf : cs.fields[dstFi.toNat]? = some (.mpoly esD idD ivD scD vpD))
    (hsfWf : (CaFieldEntry.mpoly esS idS ivS scS vpS).Wf cs.exts)
    (hdfWf : (CaFieldEntry.mpoly esD idD ivD scD vpD).Wf cs.exts)
    (hN1Eval : ∀ extEnv : Nat → CComplex,
      evalMpolyC num1 (fun j => match esD[j]? with | some e => extEnv e | none => (0, 0)) =
      evalMpolyC num (fun v => match esS[v]? with | some e => extEnv e | none => (0, 0)))
    (hD1Eval : ∀ extEnv : Nat → CComplex,
      evalMpolyC den1 (fun j => match esD[j]? with | some e => extEnv e | none => (0, 0)) =
      evalMpolyC den (fun v => match esS[v]? with | some e => extEnv e | none => (0, 0)))
    (hRescEv : ∀ α : Nat → CComplex,
      evalMpolyC num2 (fun j => CComplex.cMul (CReal.ofRat (scD : Rat), 0) (α j)) =
        CComplex.cMul (caComplexPow (CReal.ofRat (scD : Rat), 0) D)
          (evalMpolyC num1 (fun j => CComplex.cMul (CReal.ofRat (scS : Rat), 0) (α j))) ∧
      evalMpolyC den2 (fun j => CComplex.cMul (CReal.ofRat (scD : Rat), 0) (α j)) =
        CComplex.cMul (caComplexPow (CReal.ofRat (scD : Rat), 0) D)
          (evalMpolyC den1 (fun j => CComplex.cMul (CReal.ofRat (scS : Rat), 0) (α j))))
    (hCDiv : ∀ e, evalMpolyC den2 e ≠ (0, 0) →
      evalMpolyC Xc.den e ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC Xc.num e) (evalMpolyC Xc.den e) =
        caComplexDiv (evalMpolyC num2 e) (evalMpolyC den2 e))
    (hCPole : ∀ e, evalMpolyC num2 e ≠ (0, 0) → evalMpolyC den2 e = (0, 0) →
      evalMpolyC Xc.num e ≠ (0, 0) ∧ evalMpolyC Xc.den e = (0, 0)) :
    (∀ z : CComplex, caDen cs.toRef (.mpolyQ fi num den) = some z →
      caDen cs.toRef (.mpolyQ dstFi.toNat Xc.num Xc.den) = some z ∧
      caElemFieldIdx (.mpolyQ dstFi.toNat Xc.num Xc.den) = dstFi.toNat) ∧
    (CaIsPole cs (.mpolyQ fi num den) → CaIsPole cs (.mpolyQ dstFi.toNat Xc.num Xc.den)) := by
  let extEnv : Nat → CComplex := fun e =>
    match cs.exts[e]? with | some ent => ent.kind.denote | none => (0, 0)
  let α : Nat → CComplex := fun j =>
    match esD[j]? with | some e => extEnv e | none => (0, 0)
  let extEnvS : Nat → CComplex := fun e =>
    CComplex.cMul (CReal.ofRat (scS : Rat), 0) (extEnv e)
  let envS := ((CaFieldEntry.mpoly esS idS ivS scS vpS).toRef cs.exts).env
  let envD := ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env
  have hEnvSEq : envS = fun v => match esS[v]? with | some e => extEnvS e | none => (0, 0) := by
    rw [show envS = _ from caFieldEntry_mpoly_env_eq_scale hsfWf]
    funext v; cases esS[v]? with
    | none => exact CComplex.cMul_zero _
    | some e => rfl
  have hAlphaS : (fun j => CComplex.cMul (CReal.ofRat (scS : Rat), 0) (α j)) =
      fun j => match esD[j]? with | some e => extEnvS e | none => (0, 0) := by
    funext j; dsimp only [α, extEnvS]; cases esD[j]? with
    | none => exact CComplex.cMul_zero _
    | some e => rfl
  have hEnvDEq : envD = fun j => CComplex.cMul (CReal.ofRat (scD : Rat), 0) (α j) :=
    caFieldEntry_mpoly_env_eq_scale hdfWf
  let g : CComplex := caComplexPow (CReal.ofRat (scD : Rat), 0) D
  have hgNe : g ≠ (0, 0) := caComplexPow_int_pos_ne_zero (caFieldEntry_mpoly_scale_pos hdfWf) D
  obtain ⟨hN2Eq, hD2Eq⟩ := hRescEv α
  rw [← hEnvDEq, hAlphaS, hN1Eval extEnvS, ← hEnvSEq] at hN2Eq
  rw [← hEnvDEq, hAlphaS, hD1Eval extEnvS, ← hEnvSEq] at hD2Eq
  refine ⟨fun z hz => ?_, fun ⟨f', hf', hNumNe, hDen0⟩ => ?_⟩
  · unfold caDen CaCtxState.toRef at hz ⊢
    simp only [List.getElem?_map, hsf, hdf, Option.map_some] at hz ⊢
    have hEqS : evalMpolyC den ((CaFieldEntry.mpoly esS idS ivS scS vpS).toRef cs.exts).env =
        evalMpolyC den envS := rfl
    have hEqNS : evalMpolyC num ((CaFieldEntry.mpoly esS idS ivS scS vpS).toRef cs.exts).env =
        evalMpolyC num envS := rfl
    rw [hEqS, hEqNS] at hz
    by_cases hd0 : evalMpolyC den envS = (0, 0)
    · simp only [hd0, ↓reduceIte] at hz; cases hz
    · simp only [hd0, ↓reduceIte] at hz
      have hd2Ne : evalMpolyC den2 envD ≠ (0, 0) := by
        rw [hD2Eq]; intro h0
        rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
        · exact hgNe h1
        · exact hd0 h2
      obtain ⟨hcdNe, hEqDiv⟩ := hCDiv envD hd2Ne
      have hcdNe' : evalMpolyC Xc.den
          ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env ≠ (0, 0) := hcdNe
      simp only [hcdNe', ↓reduceIte]
      have h1 : evalMpolyC Xc.num envD =
          evalMpolyC Xc.num ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env := rfl
      have h2 : evalMpolyC Xc.den envD =
          evalMpolyC Xc.den ((CaFieldEntry.mpoly esD idD ivD scD vpD).toRef cs.exts).env := rfl
      rw [← h1, ← h2, hEqDiv, hN2Eq, hD2Eq, CComplex.cMul_comm g, CComplex.cMul_comm g,
          cComplex_cDiv_cancel_right hd0 hgNe]
      exact ⟨hz, rfl⟩
  · have hfeq := Option.some.inj (hf'.symm.trans hsf); subst hfeq
    have hN2Ne : evalMpolyC num2 envD ≠ (0, 0) := by
      rw [hN2Eq]; intro h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact hgNe h1
      · exact hNumNe h2
    have hD2Z : evalMpolyC den2 envD = (0, 0) := by
      rw [hD2Eq]; change CComplex.cMul g (evalMpolyC den envS) = (0, 0)
      rw [show evalMpolyC den envS = (0, 0) from hDen0]; exact CComplex.cMul_zero g
    obtain ⟨h1, h2⟩ := hCPole envD hN2Ne hD2Z
    exact ⟨_, hdf, h1, h2⟩

private theorem ca_lift_to_field_wp_mpoly (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hRemap : Γ.Has "ca_mpoly_remap" caMpolyRemapFullSpec)
    (hRescale : Γ.Has "ca_mpoly_q_rescale" caMpolyQRescaleFullSpec)
    (hMqCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dstFi : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {fi : Nat} {num den : FmpzMpoly} {df : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hxWf : CaElemWf cs (.mpolyQ fi num den))
    (hdf : cs.fields[dstFi.toNat]? = some df) (hNeFi : BitVec.ofNat 64 fi ≠ dstFi)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi num den) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        ((∀ tag, CaElemRef.mpolyQ fi num den ≠ .special tag) →
          (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
        (caFieldScale cs (caElemFieldIdx (.mpolyQ fi num den)) = 1 → df.scale = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (∀ z : CComplex, caDen cs.toRef (.mpolyQ fi num den) = some z →
          caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) →
        (CaIsPole cs (.mpolyQ fi num den) → CaIsPole cs x') →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_lift_to_field.body (ctx, resPtr, xPtr, dstFi, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨esS, idS, ivS, scS, vpS, hsf, hNumNv, hDenNv, hQCan, hNumU, hDenU⟩ := hxWf
  have hfiLt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hsf; cases hsf
    · simpa using h
  have hfiElem : cs.fields[fi]'hfiLt = .mpoly esS idS ivS scS vpS :=
    Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hsf)
  have hsfWf := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
  rw [hfiElem] at hsfWf
  have ⟨_, hEsSBnd, hEsSLt24, _, _, _, _, hEsSNodup⟩ := hsfWf
  have hfiLt24 : fi < 2 ^ 24 := by have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstLt : dstFi.toNat < cs.fields.length := by
    cases h : decide (dstFi.toNat < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hdf; cases hdf
    · simpa using h
  have hdstElem : cs.fields[dstFi.toNat]'hdstLt = df :=
    Option.some.inj ((List.getElem?_eq_getElem hdstLt).symm.trans hdf)
  have hdstLt24 : dstFi.toNat < 2 ^ 24 := by
    have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
  have hdstBv : BitVec.ofNat 64 dstFi.toNat = dstFi := by apply BitVec.eq_of_toNat_eq; simp
  have hSfAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 = L.fieldsPtr +
    BitVec.ofNat 64 (96 * fi) := by
    rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hDfAddr : L.fieldsPtr + dstFi * 96#64 = L.fieldsPtr + BitVec.ofNat 64 (96 * dstFi.toNat) :=
    by
    congr 1
    rw [← hdstBv, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul,
      Nat.mul_comm]
    simp [hdstBv]
  have hRd0 := caUnaryPre_caReads hm
  have hldSp0 : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd0
  have hldFi0 : loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) :=
    caReads_load_field_idx (fun _ h => by cases h) hRd0
  have hldPoly0 := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
  have hldArena0 := caCtxFullAt_load_arena (m := m) (by framecalc using hm)
  dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
  wp_unfold
  refine ⟨0#64, hldSp0, ?_⟩
  fbranch hbadSp _hSp; · exact absurd hbadSp (by decide)
  refine ⟨BitVec.ofNat 64 fi, hldFi0, ?_⟩
  fbranch hbadFi _hFi; · exact absurd hbadFi hNeFi
  refine ⟨L.polyPtr, hldPoly0, L.arenaPtr, hldArena0, ?_⟩
  refine wp_join_group
    (fun (xPtr', ()) m1 =>
      ∃ (ar1 : ArenaState) (R1 : Mem 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaHdrSlot resPtr ⋆
          (fun mR => CaReadable L st cs mR xPtr' (.mpolyQ fi num den) ∧ R1 mR)) m1 ∧
        (∀ (st' : PoolState) (ar' : ArenaState) (FR : Mem 64 → Prop) (m' : Mem 64),
          ar'.Wf → (CaCtxFullAt L ctx st' ar' cs ⋆ FR ⋆ R1) m' →
          ∃ ar'', ar''.Wf ∧ ar'.Extends ar'' ∧ (CaCtxFullAt L ctx st' ar'' cs ⋆ FR ⋆ R) m'))
    (fun _ (xPtr', ()) m1 ⟨ar1, R1, har1, hE1, hm1, hRet⟩ => ?_)
    (fun _ hJoin => ?_)
  · -- After `if (res == x)`
    have hldFields1 := caCtxFullAt_load_fields (m := m1) (by framecalc using hm1)
    have hRd1 : CaReads st m1 xPtr' (.mpolyQ fi num den) := caReadable_in_sep hm1
    have hldFi1 : loadVal m1 i64 xPtr' = some (BitVec.ofNat 64 fi) :=
      caReads_load_field_idx (fun _ h => by cases h) hRd1
    wp_unfold
    refine ⟨L.fieldsPtr, hldFields1, BitVec.ofNat 64 fi, hldFi1, L.fieldsPtr, hldFields1, ?_⟩
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆
      (fun mR => CaReadable L st cs mR xPtr' (.mpolyQ fi num den) ∧ R1 mR),
      hst, by framecalc using hm1, fun m2 hm2 => ?_⟩
    unfold CaInitAt at hm2
    obtain ⟨okFi, hm3⟩ := store_cell64 (m := m2) dstFi
      (by framecalc using hm2 : (cell64 resPtr 0#64 ⋆ _) m2)
    have hldSfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64
      (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) =
        some 2#64 := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hfiLt
          (by framecalc using hm3)
      rw [hfiElem] at h; simpa [hSfAddr, caFieldKindBv] using h
    have hldDfKind : loadVal (storeMem m2 i64 resPtr dstFi) i64 (L.fieldsPtr + dstFi * 96#64) =
        some (caFieldKindBv df) := by
      have h :=
        caCtxFullAt_load_field_kind (m := storeMem m2 i64 resPtr dstFi) hdstLt
          (by framecalc using hm3)
      rw [hdstElem] at h; simpa [hDfAddr] using h
    have hDropR1 : ∀ (st' : PoolState) (A : Mem 64 → Prop) (m' : Mem 64),
        (A ⋆ (fun mR => CaReadable L st' cs mR xPtr' (.mpolyQ fi num den) ∧ R1 mR)) m' →
          (A ⋆ R1) m' := by
      intro st' A m' h
      have h' := sep_mono (P := fun mR => CaReadable L st' cs mR xPtr' (.mpolyQ fi num den) ∧ R1 mR)
        (P' := R1) (fun _ hx => hx.2)
        (by framecalc using h :
          ((fun mR => CaReadable L st' cs mR xPtr' (.mpolyQ fi num den) ∧ R1 mR) ⋆ A) m')
      framecalc using h'
    wp_unfold
    refine ⟨okFi, 2#64, hldSfKind, fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun _ m' => m' = storeMem m2 i64 resPtr dstFi)
      (fun _ _ m' hEq => by
        subst hEq; wp_unfold
        refine ⟨2#64, hldSfKind, fun _ => ?_, fun h => absurd rfl h⟩
        refine ⟨caFieldKindBv df, hldDfKind, ?_⟩
        cases df with
        | qq =>
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm3d := hDropR1 st _ (storeMem m2 i64 resPtr dstFi) (by framecalc using hm3)
          obtain ⟨ar2, har2, hE12, hm3'⟩ := ca_lift_mpoly_init_fail_retire
            (m := storeMem m2 i64 resPtr dstFi) har1 hRet (by framecalc using hm3d)
          exact (hQ 0#64 st ar2 (.rat 0) _ (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hE1 hE12⟩).2 rfl hm3'
        | nf _ _ =>
          dsimp only [caFieldKindBv]
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm3d := hDropR1 st _ (storeMem m2 i64 resPtr dstFi) (by framecalc using hm3)
          obtain ⟨ar2, har2, hE12, hm3'⟩ := ca_lift_mpoly_init_fail_retire
            (m := storeMem m2 i64 resPtr dstFi) har1 hRet (by framecalc using hm3d)
          exact (hQ 0#64 st ar2 (.rat 0) _ (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hE1 hE12⟩).2 rfl hm3'
        | mpoly esD idD ivD scD vpD =>
          dsimp only [caFieldKindBv]
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hdfWf := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hdstLt)
          rw [hdstElem] at hdfWf
          have ⟨_, hEsDBnd, hEsDLt24, _, _, _, _, _⟩ := hdfWf
          -- Call `ca_mpoly_remap(ctx, &res->mq.num, &x->mq.num, sf, df)`!
          have hR40n :=
            mpolyCells5_to_region40 (p := resPtr + 64#64) (m := storeMem m2 i64 resPtr dstFi)
            (by framecalc using hm3)
          have hR40d :=
            mpolyCells5_to_region40 (p := resPtr + 104#64) (m := storeMem m2 i64 resPtr dstFi)
            (by framecalc using hR40n)
          obtain ⟨mN0, mRN0, hEqN0, hdN0, hN0Reg, hRN0⟩ := sep_iff.mp
            (by framecalc using hR40d : (region (resPtr + 64#64) 40 ⋆ _)
              (storeMem m2 i64 resPtr dstFi))
          have hNumSlot : (WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) (fun k => k ∈ mN0) ⋆
              (CaCtxCoreAt L ctx st ar1 cs 0 0 ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
               BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
               region (resPtr + 104#64) 40 ⋆
               (fun mR => CaReadable L st cs mR xPtr' (.mpolyQ fi num den) ∧ R1 mR)))
              (storeMem m2 i64 resPtr dstFi) := by
            have h0 : (WithDom (FmpzMpolyInitSlot (resPtr + 64#64)) (fun k => k ∈ mN0) ⋆ _)
                (storeMem m2 i64 resPtr dstFi) :=
              sep_iff.mpr ⟨mN0, mRN0, hEqN0, hdN0, ⟨Or.inr hN0Reg, fun _ => Iff.rfl⟩, hRN0⟩
            rw [caCtxCoreAt_00_eq_full]; framecalc using h0
          have hPreN := ca_lift_mpoly_remap_pre (m := storeMem m2 i64 resPtr dstFi)
            (dstPtr := resPtr + 64#64) (dSlot := fun k => k ∈ mN0) (den := den) (R1 := R1)
            (srcPtr := xPtr' + 64#64) (srcP := num)
            (sfPtr := L.fieldsPtr + BitVec.ofNat 64 fi * 96#64)
            (dfPtr := L.fieldsPtr + dstFi * 96#64)
            (F := cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
              BigRat.AtRat st (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
              region (resPtr + 104#64) 40)
            hsf hdf hSfAddr hDfAddr (Or.inl ⟨rfl, rfl⟩) (by framecalc using hNumSlot)
          refine wp_call_spec hRemap ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar1, cs, 0, num, .mpoly esS idS ivS scS vpS, .mpoly esD idD ivD scD vpD,
            fun k => k ∈ mN0,
            cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
            FmpqPolyEmptySlot (resPtr + 32#64) ⋆ region (resPtr + 104#64) 40 ⋆
            (fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR'),
            hst, har1, hEsSBnd, hEsDBnd, hEsSLt24, hEsDLt24, hEsSNodup, hNumNv, hPreN,
            fun rc1 st1 ar2 dN' num1 m4 _ hStep1 _ =>
              ⟨fun _ hN1v _ hN1Eval hm4 => ?_, fun _ hm4 => ?_⟩⟩
          -- num remap succeeded! Now call `ca_mpoly_remap(ctx, &res->mq.den, &x->mq.den, sf, df)`!
          ·
            wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
            obtain ⟨mN1, mRN1, hEqN1, hdN1, ⟨hNum1At, _⟩, hRN1⟩ := sep_iff.mp
              (by framecalc using hm4 :
                (WithDom (FmpzMpolyAt st1 (resPtr + 64#64) num1) dN' ⋆ _) m4)
            have hm4u := sep_iff.mpr ⟨mN1, mRN1, hEqN1, hdN1, hNum1At, hRN1⟩
            have hm4m :=
              sep_mono (P := BigRat.AtRat st (resPtr + 16#64) 0)
                (P' := BigRat.AtRat st1 (resPtr + 16#64) 0)
              (fun _ h => BigRat.AtRat.mono hStep1.2.1 h)
                (by framecalc using hm4u : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m4)
            have hm4r := sep_mono
              (P := fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR')
              (P' := fun mR' => CaReadable L st1 cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR')
              (fun _ ⟨h1, h2⟩ => ⟨CaReadable.mono hStep1.2.1 (CaCtxState.Extends.refl cs) h1, h2⟩)
              (by framecalc using hm4m :
                ((fun mR' => CaReadable L st cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR') ⋆ _) m4)
            obtain ⟨mD0, mRD0, hEqD0, hdD0, hD0Reg, hRD0⟩ := sep_iff.mp
              (by framecalc using hm4r : (region (resPtr + 104#64) 40 ⋆ _) m4)
            have hDenSlot : (WithDom (FmpzMpolyInitSlot (resPtr + 104#64)) (fun k => k ∈ mD0) ⋆
                (CaCtxCoreAt L ctx st1 ar2 cs 0 0 ⋆ cell64 resPtr dstFi ⋆
                  cell64 (resPtr + 8#64) 0#64 ⋆
                 BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                 FmpzMpolyAt st1 (resPtr + 64#64) num1 ⋆
                 (fun mR' => CaReadable L st1 cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR'))) m4 := by
              have h0 : (WithDom (FmpzMpolyInitSlot (resPtr + 104#64)) (fun k => k ∈ mD0) ⋆ _) m4 :=
                sep_iff.mpr ⟨mD0, mRD0, hEqD0, hdD0, ⟨Or.inr hD0Reg, fun _ => Iff.rfl⟩, hRD0⟩
              framecalc using h0
            have hPreD := ca_lift_mpoly_remap_pre (m := m4)
              (dstPtr := resPtr + 104#64) (dSlot := fun k => k ∈ mD0) (num := num) (R1 := R1)
              (srcPtr := xPtr' + 104#64) (srcP := den)
              (sfPtr := L.fieldsPtr + BitVec.ofNat 64 fi * 96#64)
              (dfPtr := L.fieldsPtr + dstFi * 96#64)
              (F := cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆
                FmpzMpolyAt st1 (resPtr + 64#64) num1)
              hsf hdf hSfAddr hDfAddr (Or.inr ⟨rfl, rfl⟩) (by framecalc using hDenSlot)
            refine wp_call_spec hRemap ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st1, ar2, cs, 0, den, .mpoly esS idS ivS scS vpS, .mpoly esD idD ivD scD vpD,
              fun k => k ∈ mD0,
              cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆
              FmpqPolyEmptySlot (resPtr + 32#64) ⋆ FmpzMpolyAt st1 (resPtr + 64#64) num1 ⋆
              (fun mR' => CaReadable L st1 cs mR' xPtr' (.mpolyQ fi num den) ∧ R1 mR'),
              hStep1.1, hStep1.2.2.1, hEsSBnd, hEsDBnd, hEsSLt24, hEsDLt24, hEsSNodup, hDenNv,
                hPreD,
              fun rc2 st2 ar3 dD' den1 m5 _ hStep2 _ =>
                ⟨fun _ hD1v hD1Ne hD1Eval hm5 => ?_, fun _ hm5 => ?_⟩⟩
            · -- Both remaps succeeded! Call `fmpz_mpoly_q_canonicalise(ctx->poly, &res->mq)`!
              have hStep12 : CaPolyStep st st2 ar1 ar3 :=
                ⟨hStep2.1, PoolState.Extends.trans hStep1.2.1 hStep2.2.1,
                 hStep2.2.2.1, ArenaState.Extends.trans hStep1.2.2.2 hStep2.2.2.2⟩
              obtain ⟨mD1, mRD1, hEqD1, hdD1, ⟨hDen1At, _⟩, hRD1⟩ := sep_iff.mp
                (by framecalc using hm5 :
                  (WithDom (FmpzMpolyAt st2 (resPtr + 104#64) den1) dD' ⋆ _) m5)
              have hm5u := sep_iff.mpr ⟨mD1, mRD1, hEqD1, hdD1, hDen1At, hRD1⟩
              rw [caCtxCoreAt_00_eq_full] at hm5u
              have hm5d := hDropR1 st1 _ m5 (by framecalc using hm5u)
              have hN12 := sep_mono (P := FmpzMpolyAt st1 (resPtr + 64#64) num1)
                (P' := FmpzMpolyAt st2 (resPtr + 64#64) num1)
                (fun _ h => FmpzMpolyAt.mono hStep2.2.1 h)
                (by framecalc using hm5d : (FmpzMpolyAt st1 (resPtr + 64#64) num1 ⋆ _) m5)
              have hldPoly5 := caCtxFullAt_load_poly (m := m5) (by framecalc using hN12)
              have hldPool5 := caCtxFullAt_load_pool (m := m5) (by framecalc using hN12)
              have hScSLoad : ∃ hScS : BitVec 64, BigInt.Denotes st2 hScS scS ∧
                  loadVal m5 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 88#64) =
                    some hScS := by
                obtain ⟨_, hu⟩ := caCtxFullAt_unpack
                  (by framecalc using hN12 : (CaCtxFullAt L ctx st2 ar3 cs ⋆ _) m5)
                obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hfiLt
                  (by framecalc using hu : (CaFieldArrayAt st2 L.fieldsPtr cs.fields ⋆ _) m5)
                rw [hfiElem] at hsp; rw [hSfAddr]
                exact caFieldFullAt_load_vietaScale (by framecalc using hsp)
              have hScDLoad : ∃ hScD : BitVec 64, BigInt.Denotes st2 hScD scD ∧
                  loadVal m5 i64 (L.fieldsPtr + dstFi * 96#64 + 88#64) = some hScD := by
                obtain ⟨_, hu⟩ := caCtxFullAt_unpack
                  (by framecalc using hN12 : (CaCtxFullAt L ctx st2 ar3 cs ⋆ _) m5)
                obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hdstLt
                  (by framecalc using hu : (CaFieldArrayAt st2 L.fieldsPtr cs.fields ⋆ _) m5)
                rw [hdstElem] at hsp; rw [hDfAddr]
                exact caFieldFullAt_load_vietaScale (by framecalc using hsp)
              obtain ⟨hScS, hScSDen, hldScS⟩ := hScSLoad
              obtain ⟨hScD, hScDDen, hldScD⟩ := hScDLoad
              obtain ⟨FP0, hSpPool, hMonoPool, hRePool⟩ := caCtxFullAt_split_pool
                (by framecalc using hN12 : (CaCtxFullAt L ctx st2 ar3 cs ⋆ _) m5)
              wp_unfold; fbranch hbad0 _hNz; · exact absurd hbad0 (by decide)
              refine ⟨L.polyPtr, hldPoly5, L.poolPtr, hldPool5, hScS, hldScS, hScD, hldScD, ?_⟩
              refine wp_call_spec hRescale ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, num1, den1, scS, scD,
                FP0 st2 ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1,
                hStep2.1, by dsimp only [CaFieldEntry.extIdxs] at hN1v; omega,
                by dsimp only [CaFieldEntry.extIdxs] at hN1v hD1v; omega,
                hD1Ne hQCan.2.2.2.1, caFieldEntry_mpoly_scale_pos hsfWf,
                caFieldEntry_mpoly_scale_pos hdfWf, hScSDen, hScDDen,
                by framecalc using hSpPool,
                fun rcR stR num2 den2 D mR _ hStepR =>
                  ⟨fun _ hN2v hD2v hD2Ne hRescEv hmR => ?_, fun _ hmR => ?_⟩⟩
              · -- Rescale succeeded! Now call `fmpz_mpoly_q_canonicalise(ctx->poly, &res->mq)`!
                have hStep12R : CaPolyStep st stR ar1 ar3 :=
                  ⟨hStepR.1, PoolState.Extends.trans hStep12.2.1 hStepR.2,
                   hStep12.2.2.1, hStep12.2.2.2⟩
                wp_unfold; fbranch hbadR _hNzR; · exact absurd hbadR (by decide)
                have hFR := sep_mono (P := FP0 st2) (P' := FP0 stR)
                  (fun _ h => hMonoPool st2 stR _ hStepR.2 h)
                  (by framecalc using hmR : (FP0 st2 ⋆ _) mR)
                have hmRC := hRePool stR (FmpzMpolyAt stR (resPtr + 64#64) num2 ⋆
                  FmpzMpolyAt stR (resPtr + 64#64 + 40#64) den2 ⋆ cell64 resPtr dstFi ⋆
                  cell64 (resPtr + 8#64) 0#64 ⋆ BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆
                  FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1) mR (by framecalc using hFR)
                rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by
                  rw [BitVec.add_assoc]; rfl] at hmRC
                have hldPolyR := caCtxFullAt_load_poly (m := mR) (by framecalc using hmRC)
                obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
                  (by framecalc using hmRC : (CaCtxFullAt L ctx stR ar3 cs ⋆ _) mR)
                have hRaw := ca_lift_mpoly_raw_q (m := mR) (num1 := num2) (den1 := den2)
                  (by omega) hD2Ne (by framecalc using hSpP)
                refine ⟨L.polyPtr, hldPolyR, ?_⟩
                refine wp_call_spec hMqCanon ?_; dsimp only [vals, Arg.val]
                refine ⟨L.poolPtr, L.arenaPtr, stR, ar3, ⟨num2, den2⟩,
                  FP stR ⋆ cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                  BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1,
                  hStepR.1, hStep2.2.2.1, by framecalc using hRaw,
                  fun rcC st3 ar4 Xc m6 _ hStep3 =>
                    ⟨fun _ hCNv hCDv hCDiv hCPole hm6 => ?_, fun _ hm6 => ?_⟩⟩
                · -- Canonicalise succeeded!
                  have hF3 := sep_mono (P := FP stR) (P' := FP st3)
                    (fun _ h => hMonoP stR st3 _ hStep3.2.1 h)
                      (by framecalc using hm6 : (FP stR ⋆ _) m6)
                  have hm6C := hReP st3 ar4 (FmpzMpolyQAt st3 (resPtr + 64#64) Xc ⋆
                    cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                    BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1)
                    m6 (by framecalc using hF3)
                  have hSlQ :=
                    sep_mono (P := BigRat.AtRat st1 (resPtr + 16#64) 0)
                      (P' := BigRat.Slot (resPtr + 16#64))
                    (fun _ => bigRatAtRat_to_slot)
                      (by framecalc using hm6C : (BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ _) m6)
                  have hR32 :=
                    sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
                      (P' := region (resPtr + 32#64) 32)
                    (fun _ => fmpqPolyEmptySlot_to_region32)
                      (by framecalc using hSlQ : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m6)
                  obtain ⟨_, _, _, _, ⟨hXcCan, hMQAt⟩, _⟩ := sep_iff.mp
                    (by framecalc using hm6C : (FmpzMpolyQAt st3 (resPtr + 64#64) Xc ⋆ _) m6)
                  have hXcNumU : mpolyExpsU32 Xc.num.terms := by
                    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hU, _, _, _, _, _⟩, _⟩ :=
                      sep_iff.mp hMQAt
                    exact hU
                  have hXcDenU : mpolyExpsU32 Xc.den.terms := by
                    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, hU, _, _, _, _, _⟩⟩ :=
                      sep_iff.mp hMQAt
                    exact hU
                  have hFull : (CaCtxFullAt L ctx st3 ar4 cs ⋆
                      CaFullAt st3 resPtr (.mpolyQ dstFi.toNat Xc.num Xc.den) ⋆ R1) m6 := by
                    dsimp only [CaFullAt]; rw [hdstBv]; framecalc using hR32
                  obtain ⟨ar5, har5, hE45, hm6'⟩ := hRet st3 ar4
                    (CaFullAt st3 resPtr (.mpolyQ dstFi.toNat Xc.num Xc.den)) m6 hStep3.2.2.1 hFull
                  have ⟨hDenOk, hPoleOk⟩ := ca_lift_mpoly_canon_ok_den hsf hdf hsfWf hdfWf
                    hN1Eval hD1Eval hRescEv hCDiv hCPole
                  exact (hQ 1#64 st3 ar5 (.mpolyQ dstFi.toNat Xc.num Xc.den) m6 (Or.inr rfl)
                    ⟨hStep3.1, PoolState.Extends.trans hStep12R.2.1 hStep3.2.1, har5,
                     ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hStep12R.2.2.2
                       (ArenaState.Extends.trans hStep3.2.2.2 hE45))⟩).1 rfl
                    ⟨esD, idD, ivD, scD, vpD, hdf,
                     by dsimp only [CaFieldEntry.extIdxs] at hN1v hCNv; omega,
                     by dsimp only [CaFieldEntry.extIdxs] at hN1v hD2v hCDv; omega,
                     hXcCan, hXcNumU, hXcDenU⟩
                    (fun _ => ⟨(fun _ h => by cases h), rfl⟩)
                    (fun _ hSc => by simp [caFieldScale, caElemFieldIdx, hdf, hSc])
                    hDenOk hPoleOk (by framecalc using hm6')
                · -- Canonicalise failed!
                  have hF3 := sep_mono (P := FP stR) (P' := FP st3)
                    (fun _ h => hMonoP stR st3 _ hStep3.2.1 h)
                      (by framecalc using hm6 : (FP stR ⋆ _) m6)
                  have hm6C := hReP st3 ar4 (FmpzMpolyQSlot (resPtr + 64#64) ⋆
                    cell64 resPtr dstFi ⋆ cell64 (resPtr + 8#64) 0#64 ⋆
                    BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (resPtr + 32#64) ⋆ R1)
                    m6 (by framecalc using hF3)
                  unfold FmpzMpolyQSlot at hm6C
                  rw [show resPtr + 64#64 + 40#64 = resPtr + 104#64 by
                    rw [BitVec.add_assoc]; rfl] at hm6C
                  have hR16 :=
                    sep_mono (P := BigRat.AtRat st1 (resPtr + 16#64) 0)
                      (P' := region (resPtr + 16#64) 16)
                    (fun _ => bigRatAtRat_to_region16)
                      (by framecalc using hm6C : (BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ _) m6)
                  have hR32 :=
                    sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
                      (P' := region (resPtr + 32#64) 32)
                    (fun _ => fmpqPolyEmptySlot_to_region32)
                      (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m6)
                  have hSl := caFullSlot_of_mpoly_slots_lift (m := m6) (by framecalc using hR32)
                  obtain ⟨ar5, har5, hE45, hm6'⟩ :=
                    ca_lift_retire_hdr (m := m6) hStep3.2.2.1 hRet (by framecalc using hSl)
                  exact (hQ 0#64 st3 ar5 (.rat 0) m6 (Or.inl rfl)
                    ⟨hStep3.1, PoolState.Extends.trans hStep12R.2.1 hStep3.2.1, har5,
                     ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hStep12R.2.2.2
                       (ArenaState.Extends.trans hStep3.2.2.2 hE45))⟩).2 rfl
                    (by framecalc using hm6')
              · -- Rescale failed!
                wp_unfold; fbranch _h0R hbad0R
                · obtain ⟨ar4, har4, hE34, hmR'⟩ := ca_lift_mpoly_rescale_fail_retire (mR := mR)
                    (FP := FP0) hStepR.2 hStep2.2.2.1 hMonoPool hRePool hRet
                    (by framecalc using hmR)
                  exact (hQ 0#64 stR ar4 (.rat 0) mR (Or.inl rfl)
                    ⟨hStepR.1, PoolState.Extends.trans hStep12.2.1 hStepR.2, har4,
                     ArenaState.Extends.trans hE1
                       (ArenaState.Extends.trans hStep12.2.2.2 hE34)⟩).2 rfl hmR'
                · exact absurd rfl hbad0R
            · -- den remap failed!
              have hStep12 : CaPolyStep st st2 ar1 ar3 :=
                ⟨hStep2.1, PoolState.Extends.trans hStep1.2.1 hStep2.2.1,
                 hStep2.2.2.1, ArenaState.Extends.trans hStep1.2.2.2 hStep2.2.2.2⟩
              obtain ⟨mD1, mRD1, hEqD1, hdD1, ⟨hDen1Sl, _⟩, hRD1⟩ := sep_iff.mp
                (by framecalc using hm5 : (WithDom (FmpzMpolySlot (resPtr + 104#64)) dD' ⋆ _) m5)
              have hm5u := sep_iff.mpr ⟨mD1, mRD1, hEqD1, hdD1, hDen1Sl, hRD1⟩
              rw [caCtxCoreAt_00_eq_full] at hm5u
              have hm5d := hDropR1 st1 _ m5 (by framecalc using hm5u)
              have hNSl := sep_mono (P := FmpzMpolyAt st1 (resPtr + 64#64) num1)
                (P' := FmpzMpolySlot (resPtr + 64#64))
                (fun _ h =>
                  fmpzMpolyAt_to_slot_lift h (by dsimp only [CaFieldEntry.extIdxs] at hN1v; omega))
                (by framecalc using hm5d : (FmpzMpolyAt st1 (resPtr + 64#64) num1 ⋆ _) m5)
              have hR16 :=
                sep_mono (P := BigRat.AtRat st1 (resPtr + 16#64) 0)
                  (P' := region (resPtr + 16#64) 16)
                (fun _ => bigRatAtRat_to_region16)
                  (by framecalc using hNSl : (BigRat.AtRat st1 (resPtr + 16#64) 0 ⋆ _) m5)
              have hR32 :=
                sep_mono (P := FmpqPolyEmptySlot (resPtr + 32#64))
                  (P' := region (resPtr + 32#64) 32)
                (fun _ => fmpqPolyEmptySlot_to_region32)
                  (by framecalc using hR16 : (FmpqPolyEmptySlot (resPtr + 32#64) ⋆ _) m5)
              have hSl := caFullSlot_of_mpoly_slots_lift (m := m5) (by framecalc using hR32)
              obtain ⟨ar4, har4, hE34, hm5'⟩ :=
                ca_lift_retire_hdr (m := m5) hStep2.2.2.1 hRet (by framecalc using hSl)
              wp_unfold; fbranch _h0 hbad0
              · exact (hQ 0#64 st2 ar4 (.rat 0) m5 (Or.inl rfl)
                  ⟨hStep12.1, hStep12.2.1, har4,
                   ArenaState.Extends.trans hE1
                     (ArenaState.Extends.trans hStep12.2.2.2 hE34)⟩).2 rfl
                  (by framecalc using hm5')
              · exact absurd rfl hbad0
          · -- num remap failed!
            obtain ⟨mN1, mRN1, hEqN1, hdN1, ⟨hNum1Sl, _⟩, hRN1⟩ := sep_iff.mp
              (by framecalc using hm4 : (WithDom (FmpzMpolySlot (resPtr + 64#64)) dN' ⋆ _) m4)
            have hm4u := sep_iff.mpr ⟨mN1, mRN1, hEqN1, hdN1, hNum1Sl, hRN1⟩
            rw [caCtxCoreAt_00_eq_full] at hm4u
            have hm4d := hDropR1 st _ m4 (by framecalc using hm4u)
            obtain ⟨ar3, har3, hE23, hm4'⟩ := ca_lift_mpoly_slot_reg_retire (m := m4) hStep1.2.2.1
              hRet (by framecalc using hm4d)
            wp_unfold; fbranch _h0 hbad0
            · exact (hQ 0#64 st1 ar3 (.rat 0) m4 (Or.inl rfl)
                ⟨hStep1.1, hStep1.2.1, har3,
                 ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hStep1.2.2.2 hE23)⟩).2 rfl
                (by framecalc using hm4')
            · exact absurd rfl hbad0)
      (fun _ hSkipNf => by
        wp_unfold; exact
                     ⟨2#64, hldSfKind, fun h => absurd h (by decide), fun _ => hSkipNf () _ rfl⟩)
  · exact ca_lift_exec_alias_wp (x := .mpolyQ fi num den) hCopy hAlloc hInit hst har
      ⟨esS, idS, ivS, scS, vpS, hsf, hNumNv, hDenNv, hQCan, hNumU, hDenU⟩ hm
      (fun ar' m' har' hE hm' => (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
        ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm') hJoin

/-! ## 3. Main Theorem: `ca_lift_to_field_wp` (Fn 22) -/

public theorem ca_lift_to_field_wp (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hQZero : Γ.Has "fmpq_poly_zero" CaDeps.fmpqPolyZeroSpec)
    (hQOne : Γ.Has "fmpq_poly_one" CaDeps.fmpqPolyOneSpec)
    (hMOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hMFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hVarPos : Γ.Has "ca_field_var_pos" caFieldVarPosFullSpec)
    (hFromZPoly : Γ.Has "ca_mpoly_from_fmpz_poly_var" caMpolyFromFmpzPolyVarFullSpec)
    (hRescale : Γ.Has "ca_mpoly_q_rescale" caMpolyQRescaleFullSpec)
    (hMqCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec)
    (hRemap : Γ.Has "ca_mpoly_remap" caMpolyRemapFullSpec) :
    ∀ xs m Q X, caLiftToFieldFullSpec xs m Q X →
      Func.wp Γ ca_lift_to_field.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, dstFi, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, df, R, hst, har, hxWf, hdf, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  cases x with
  | special tag =>
    have hRd := caUnaryPre_caReads hm
    have hldSp : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 tag) :=
      caLift_reads_load_special hRd
    have hTagNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxWf.2, h0] at h1
      have := hxWf.1; omega
    dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
    wp_unfold; refine ⟨BitVec.ofNat 64 tag, hldSp, ?_⟩
    fbranch _hNz hbad
    · refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, st, ar, cs, .special tag, R, hst, har, hxWf, hm,
        fun rc ar' m' hrc har' hE => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
      · exact (hQ 1#64 st ar' (.special tag) m' (Or.inr rfl)
          ⟨hst, PoolState.Extends.refl st, har', hE⟩).1 rfl hxWf
          (fun h => absurd rfl (h tag)) (fun h _ => h)
          (fun _ hz => by simp [caDen] at hz) (fun h => h) hm'
      · exact (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
          ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm'
    · exact absurd hbad hTagNz
  | rat q =>
    by_cases hdst0 : dstFi = 0#64
    · subst hdst0
      have hRd := caUnaryPre_caReads hm
      have hldSp : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd
      have hldFi : loadVal m i64 xPtr = some 0#64 :=
        caReads_load_field_idx (fun _ h => by cases h) hRd
      dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
      wp_unfold; refine ⟨0#64, hldSp, ?_⟩
      fbranch hbad _h0; · exact absurd hbad (by decide)
      refine ⟨0#64, hldFi, ?_⟩
      fbranch _hEq hNe
      · refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨L, st, ar, cs, .rat q, R, hst, har, trivial, hm,
          fun rc ar' m' hrc har' hE => ⟨fun _ hm' => ?_, fun _ hm' => ?_⟩⟩
        · exact (hQ 1#64 st ar' (.rat q) m' (Or.inr rfl)
            ⟨hst, PoolState.Extends.refl st, har', hE⟩).1 rfl trivial
            (fun _ => ⟨(fun _ h => by cases h), rfl⟩) (fun h _ => h)
            (fun _ hz => ⟨hz, rfl⟩) (fun h => h) hm'
        · exact (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm'
      · exact absurd rfl hNe
    · exact ca_lift_to_field_wp_qq Γ hCopy hAlloc hInit hQZero hQOne hMOne hMFit
        hst har hdf hdst0 hm hQ
  | nf fi P =>
    by_cases hEqFi : BitVec.ofNat 64 fi = dstFi
    · have hFiEq : fi = dstFi.toNat := by
        have h1 := congrArg BitVec.toNat hEqFi
        have hlt : fi < 2 ^ 64 := by
          have := hxWf.1; have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
      have hRd := caUnaryPre_caReads hm
      have hldSp : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd
      have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) :=
        caReads_load_field_idx (fun _ h => by cases h) hRd
      dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
      wp_unfold; refine ⟨0#64, hldSp, ?_⟩
      fbranch hbad _h0; · exact absurd hbad (by decide)
      refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
      fbranch _hEq hNe
      · refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨L, st, ar, cs, .nf fi P, R, hst, har, hxWf, hm,
          fun rc ar' m' hrc har' hE => ⟨fun _ hm' => ?_, fun _ hm' => ?_⟩⟩
        · exact (hQ 1#64 st ar' (.nf fi P) m' (Or.inr rfl)
            ⟨hst, PoolState.Extends.refl st, har', hE⟩).1 rfl hxWf
            (fun _ => ⟨(fun _ h => by cases h), hFiEq⟩) (fun h _ => h)
            (fun _ hz => ⟨hz, hFiEq⟩) (fun h => h) hm'
        · exact (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm'
      · exact absurd hEqFi hNe
    · exact ca_lift_to_field_wp_nf Γ hCopy hAlloc hInit hVarPos hFromZPoly hMFit hRescale hMqCanon
        hst har hxWf hdf hEqFi hm hQ
  | mpolyQ fi num den =>
    by_cases hEqFi : BitVec.ofNat 64 fi = dstFi
    · have hFiEq : fi = dstFi.toNat := by
        have h1 := congrArg BitVec.toNat hEqFi
        have hfiLt : fi < cs.fields.length := by
          obtain ⟨_, _, _, _, _, hsf, _⟩ := hxWf
          cases h : decide (fi < cs.fields.length)
          · rw [List.getElem?_eq_none (by simp at h; omega)] at hsf; cases hsf
          · simpa using h
        have hlt : fi < 2 ^ 64 := by have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
      have hRd := caUnaryPre_caReads hm
      have hldSp : loadVal m i64 (xPtr + 8#64) = some 0#64 := caLift_reads_load_special hRd
      have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) :=
        caReads_load_field_idx (fun _ h => by cases h) hRd
      dsimp only [Func.wp, ca_lift_to_field, ca_lift_to_field_body]
      wp_unfold; refine ⟨0#64, hldSp, ?_⟩
      fbranch hbad _h0; · exact absurd hbad (by decide)
      refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
      fbranch _hEq hNe
      · refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨L, st, ar, cs, .mpolyQ fi num den, R, hst, har, hxWf, hm,
          fun rc ar' m' hrc har' hE => ⟨fun _ hm' => ?_, fun _ hm' => ?_⟩⟩
        · exact (hQ 1#64 st ar' (.mpolyQ fi num den) m' (Or.inr rfl)
            ⟨hst, PoolState.Extends.refl st, har', hE⟩).1 rfl hxWf
            (fun _ => ⟨(fun _ h => by cases h), hFiEq⟩) (fun h _ => h)
            (fun _ hz => ⟨hz, hFiEq⟩) (fun h => h) hm'
        · exact (hQ 0#64 st ar' (.rat 0) m' (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har', hE⟩).2 rfl hm'
      · exact absurd hEqFi hNe
    · exact ca_lift_to_field_wp_mpoly Γ hCopy hAlloc hInit hRemap hRescale hMqCanon
        hst har hxWf hdf hEqFi hm hQ

#assert_std3 ca_lift_to_field_wp

end

end LeanQbe.T.Examples.Flint.Proofs
