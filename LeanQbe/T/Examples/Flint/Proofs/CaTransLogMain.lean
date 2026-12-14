/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaTransLog
public import LeanQbe.T.Examples.Flint.Proofs.CaTransLogHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proof for `ca_log` (`Flint/Proofs/CaTransLogMain.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fn 50 (`ca_log`) of `Flint/Src/Ca.lean`.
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
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem caLogM_reg144_to_slot {p : BitVec 64} {m : Mem 64} (h : region p 144 m) :
    CaFullSlot p m := caHdrSlot_to_caFullSlot h

private theorem caLogM_bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem caLogM_two_ne_zero : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
  have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind

private theorem caLogM_cMul_pi_i : CComplex.cMul (cPi, 0) (0, 1) = (0, cPi) := by
  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

private theorem caLogM_cMul_half_pi (b : Bool) :
    (0, if b then -cPi else cPi) =
      CComplex.cMul (0, if b then -(CReal.ofRat (1 / 2) * cPi) else CReal.ofRat (1 / 2) * cPi)
        (CReal.ofRat 2, 0) := by
  cases b <;> (apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind)

private theorem caLogM_cNeg_pi : caCNeg (0, cPi) = (0, -cPi) := by
  apply CComplex.ext <;> dsimp only [caCNeg] <;> grind

private theorem caLogM_rat_eq_zero {q : Rat} (h : q.num = 0) : q = 0 := by
  have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  rw [h1, h]; grind

private theorem caLogM_rat_eq_one {q : Rat} (h1 : q.num = 1) (h2 : q.den = 1) : q = 1 := by
  have hq : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  rw [hq, h1, h2]; grind

private theorem caLogM_pm_i_eq {zx : CComplex} (isAdd : Bool)
    (h : (if isAdd then CComplex.cAdd zx (0, 1) else CComplex.cSub zx (0, 1)) = (0, 0)) :
    zx = if isAdd then (0, -1) else (0, 1) := by
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · apply CComplex.ext
    · have := congrArg Prod.fst h; dsimp only [CComplex.cSub] at this; grind
    · have := congrArg Prod.snd h; dsimp only [CComplex.cSub] at this; grind
  · apply CComplex.ext
    · have := congrArg Prod.fst h; dsimp only [CComplex.cAdd] at this; grind
    · have := congrArg Prod.snd h; dsimp only [CComplex.cAdd] at this; grind

private theorem caLogM_cLog_one (hT : CaTransLaws) : cLog (CReal.ofRat 1) = 0 := by
  have h0 := hT.cLog_mul_pos ((cReal_ofRat_lt_iff 0 1).mpr (by decide))
    ((cReal_ofRat_lt_iff 0 1).mpr (by decide))
  rw [← CReal.ofRat_mul, Rat.mul_one] at h0; grind

public section

/-! ## 1. Branch 2 Helper: `x == +i` and `x == -i` Check (`caLog_check_pm_i_wp`) -/

private theorem caLog_pm_i_finish_wp (Γ : Env) (hT : CaTransLaws)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic pic : BitVec 64}
    {st stD : PoolState} {ar arD : ArenaState} {cs cs0 csD : CaCtxState}
    {icE : CaElemRef} {zx : CComplex} {PD R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {mD : Mem 64}
    (isAdd : Bool)
    (hStep0D : CaStep st stD ar arD cs csD) (hcs0Wf : cs0.Wf L)
    (hExt0D : cs0.Extends csD)
    (hwfIc : CaElemWf cs0 icE) (hscIc : caFieldScale cs0 (caElemFieldIdx icE) = 1)
    (hDenIc : caDen cs0.toRef icE = some (0, 1))
    (hzx : zx = if isAdd then (0, -1) else (0, 1))
    (hmD : (CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD ic icE ⋆ CaFullSlot pic ⋆
      CaFullSlot resPtr ⋆ R ⋆ PD) mD)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_pi" (Arg.var ctx, Arg.var pic, ()) fun p19 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p19.1, Arg.imm 0, ()) } fun p20 =>
       .jnz (Arg.var p20.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
            (Arg.var ctx, Arg.var pic, Arg.var pic, Arg.var ic, ()) fun p21 =>
          .let_ { code := .cmp .eq i64 .bool rfl,
                  args := (Arg.var p21.1, Arg.imm 0, ()) } fun p22 =>
          .jnz (Arg.var p22.1) (.ret (Arg.imm 0, ()))
            (if isAdd then
               .call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
                 (Arg.var ctx, Arg.var pic, Arg.var pic, ()) fun p23 =>
               .let_ { code := .cmp .eq i64 .bool rfl,
                       args := (Arg.var p23.1, Arg.imm 0, ()) } fun p24 =>
               .jnz (Arg.var p24.1) (.ret (Arg.imm 0, ()))
                 (.let_ { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun p25 =>
                  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                    (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
                  .ret (Arg.var r.1, ()))
             else
               .let_ { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun p25 =>
               .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                 (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
               .ret (Arg.var r.1, ())))) mD := by
  have h2Int : (2#64 : BitVec 64).toInt = 2 := by decide
  refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stD, arD, csD, _, hStep0D.1, hStep0D.2.2.1, fperm% hmD,
    fun rcP stP arP csP piE mP hrcP hStepP => ?_⟩
  have hStep0P := CaStep.trans hStep0D hStepP
  dsimp only; refine ⟨fun h1P hwfP hscP hDenP hmP => ?_, fun h0P hmP => ?_⟩
  rotate_left
  · subst h0P; fguard; fsteps_straight; exact hFail stP arP csP _ mP hStep0P (fperm% hmP)
  subst h1P; fguard
  have hExt0P := CaCtxState.Extends.trans hExt0D hStepP.2.2.2.2.1
  fsep_apply [CaFullAt.mono (p := ic) hStepP.2.1] at hmP
  have hwfIcP := caElemWf_mono_ctx hExt0P hwfIc
  have hscIcP : caFieldScale csP (caElemFieldIdx icE) = 1 := by
    rw [caFieldScale_elem_mono hcs0Wf hExt0P hwfIc]; exact hscIc
  have hMulPre : (CaCtxFullAt L ctx stP arP csP ⋆ CaBinPre L stP csP pic pic ic piE icE
      (CaFullAt stP ic icE ⋆ CaFullSlot resPtr ⋆ R ⋆ PD)) mP := by
    obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (fperm% hmP :
      (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP pic piE ⋆
        (CaFullAt stP ic icE ⋆ CaFullSlot resPtr ⋆ R ⋆ PD))) mP)
    exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
      caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP) hO
        (fun _ hR => caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ R ⋆ PD) (fperm% hR))⟩
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stP, arP, csP, piE, icE, _, hStep0P.1, hStep0P.2.2.1, hwfP, hwfIcP, hMulPre,
    fun rcM stM arM csM picM mM hrcM hStepM => ?_⟩
  have hStep0M := CaStep.trans hStep0P hStepM
  dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
  rotate_left
  · subst h0M; fguard; fsteps_straight; exact hFail stM arM csM _ mM hStep0M (fperm% hmM)
  subst h1M; fguard
  have hscM' := hscM hscP hscIcP
  have hDenM' : caDen csM.toRef picM = some (0, cPi) := by
    rw [hDenM _ _ hDenP (caDen_mono_ctx hcs0Wf hExt0P hDenIc), caLogM_cMul_pi_i]
  have hDoDiv : ∀ {stX : PoolState} {arX : ArenaState} {csX : CaCtxState} {picX : CaElemRef}
      {mX : Mem 64}, CaStep st stX ar arX cs csX → CaElemWf csX picX →
      caFieldScale csX (caElemFieldIdx picX) = 1 →
      caDen csX.toRef picX = some (0, if isAdd then -cPi else cPi) →
      (CaCtxFullAt L ctx stX arX csX ⋆ CaFullAt stX pic picX ⋆ CaFullAt stP ic icE ⋆
        CaFullSlot resPtr ⋆ R ⋆ PD) mX →
      wp Γ Q X
        (.let_ { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun p25 =>
         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
           (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
         .ret (Arg.var r.1, ())) mX := fun {stX arX csX picX mX} hStepX hwfX hscX hDenX hmX => by
    fsteps_straight
    have hDivPre : (CaCtxFullAt L ctx stX arX csX ⋆ CaUnaryPre L stX csX resPtr pic picX
        (CaFullAt stX pic picX ⋆ CaFullAt stP ic icE ⋆ R ⋆ PD)) mX :=
      caFullSlot_readable_to_unaryPre_ctx (fperm% hmX)
        (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stP ic icE ⋆ R ⋆ PD) (fperm% hR)))
    refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stX, arX, csX, picX, _, hStepX.1, hStepX.2.2.1, hwfX, by rw [h2Int]; decide,
      hDivPre, fun rcV stV arV csV xrV mV hrcV hStepV => ?_⟩
    have hStep0V := CaStep.trans hStepX hStepV
    dsimp only; refine ⟨fun h1V hwfV hscV hDenV _ hmV => ?_, fun h0V hmV => ?_⟩
    · subst h1V; fsteps_straight
      refine hSucc stV arV csV xrV _ mV hStep0V hwfV (hscV hscX) ?_ (fperm% hmV)
      rw [hDenV _ hDenX (fun h => absurd h (by rw [h2Int]; decide)), h2Int,
        show ((2 : Int) : Rat) = 2 from rfl, hzx]
      cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hT.caComplexLog_i]; apply congrArg some; rw [cComplex_cDiv_eq_iff caLogM_two_ne_zero]
        exact caLogM_cMul_half_pi false
      · rw [hT.caComplexLog_neg_i]; apply congrArg some
        rw [cComplex_cDiv_eq_iff caLogM_two_ne_zero]; exact caLogM_cMul_half_pi true
    · subst h0V; fsteps_straight; exact hFail stV arV csV _ mV hStep0V (fperm% hmV)
  cases isAdd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hDoDiv ⊢
    exact hDoDiv hStep0M hwfM hscM' hDenM' (fperm% hmM)
  | true =>
    simp only [↓reduceIte] at hDoDiv ⊢
    have hNegPre : (CaCtxFullAt L ctx stM arM csM ⋆ CaUnaryPre L stM csM pic pic picM
        (CaFullAt stP ic icE ⋆ CaFullSlot resPtr ⋆ R ⋆ PD)) mM := by
      obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (fperm% hmM :
        (CaCtxFullAt L ctx stM arM csM ⋆ (CaFullAt stM pic picM ⋆
          (CaFullAt stP ic icE ⋆ CaFullSlot resPtr ⋆ R ⋆ PD))) mM)
      exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caLog_fullAt_to_unaryPre_self hO⟩
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM, arM, csM, picM, _, hStep0M.1, hStep0M.2.2.1, hwfM, hNegPre,
      fun rcN stN arN csN picN mN hrcN hStepN => ?_⟩
    have hStep0N := CaStep.trans hStep0M hStepN
    dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hmN => ?_, fun h0N hmN => ?_⟩
    rotate_left
    · subst h0N; fguard; fsteps_straight; exact hFail stN arN csN _ mN hStep0N (fperm% hmN)
    subst h1N; fguard
    have hDenN' : caDen csN.toRef picN = some (0, -cPi) := by
      rw [hDenN _ hDenM' trivial, caLogM_cNeg_pi]
    exact hDoDiv hStep0N hwfN (hscN hscM') hDenN' (fperm% hmN)

private theorem caLog_check_pm_i_wp (Γ : Env) (hT : CaTransLaws)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hOp : ∀ isAdd : Bool, Γ.Has (if isAdd then "ca_add" else "ca_sub")
      (if isAdd then caAddFullSpec else caSubFullSpec))
    {L : CaCtxLayout} {ctx resPtr xPtr ic pic diff : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {x icE : CaElemRef} {zx : CComplex} {P0 R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {Jnext : Cont []}
    (isAdd : Bool)
    (hStep0 : CaStep st st0 ar ar0 cs cs0)
    (hwfX0 : CaElemWf cs0 x)
    (hDenX0 : caDen cs0.toRef x = some zx)
    (hwfIc : CaElemWf cs0 icE) (hscIc : caFieldScale cs0 (caElemFieldIdx icE) = 1)
    (hDenIc : caDen cs0.toRef icE = some (0, 1))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullSlot diff ⋆ CaFullAt st0 ic icE ⋆
      CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m')
    (hJnext : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' → cs0.Extends cs' → st0.Extends st' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot diff ⋆ CaFullAt st' ic icE ⋆
       CaFullSlot pic ⋆ CaUnaryPre L st' cs' resPtr xPtr x R ⋆ P) m' → Jnext () m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) (if isAdd then "ca_add" else "ca_sub")
        (Arg.var ctx, Arg.var diff, Arg.var xPtr, Arg.var ic, ()) fun p14 =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var p14.1, Arg.imm 0, ()) } fun p15 =>
       .jnz (Arg.var p15.1)
         (.load i64 (Arg.var diff) fun ld =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld, Arg.imm 0, ()) } fun p16 =>
          .jnz (Arg.var p16.1)
            (.let_ { code := .add i64, args := (Arg.var diff, Arg.imm 16, ()) } fun p17 =>
             .load i64 (Arg.var p17.1) fun ldN =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldN, Arg.imm 1, ()) } fun p18 =>
             .jnz (Arg.var p18.1)
               (.call (as := [i64, i64]) (bs := [i64]) "ca_pi"
                 (Arg.var ctx, Arg.var pic, ()) fun p19 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var p19.1, Arg.imm 0, ()) }
                    fun p20 =>
                .jnz (Arg.var p20.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                    (Arg.var ctx, Arg.var pic, Arg.var pic, Arg.var ic, ()) fun p21 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var p21.1, Arg.imm 0, ()) }
                       fun p22 =>
                   .jnz (Arg.var p22.1) (.ret (Arg.imm 0, ()))
                     (if isAdd then
                        .call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
                          (Arg.var ctx, Arg.var pic, Arg.var pic, ()) fun p23 =>
                        .let_
                          { code := .cmp .eq i64 .bool rfl, args := (Arg.var p23.1, Arg.imm 0, ()) }
                            fun p24 =>
                        .jnz (Arg.var p24.1) (.ret (Arg.imm 0, ()))
                          (.let_
                            { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) }
                              fun p25 =>
                           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                             (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
                           .ret (Arg.var r.1, ()))
                      else
                        .let_
                          { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun p25 =>
                        .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                          (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
                        .ret (Arg.var r.1, ()))))
               (.jump Jnext ()))
            (.jump Jnext ()))
         (.jump Jnext ())) m0 := by
  have hcs0Wf : cs0.Wf L :=
    (caCtxFullAt_unpack (fperm% hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ _) m0)).1
  have hOpPre : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆
      CaBinPre L st0 cs0 diff xPtr ic x icE
        (CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆
         CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) m0 :=
    caFullSlot_readable_to_binPre_ctx (fperm% hm0)
      (fun mR hR => by
        obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp
          (fperm% hR : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mR)
        exact CaReadable.mono_mem (by rw [← huU]; exact memSub_union_left hdU)
          (caLog_unaryPre_to_caReadable hU))
      (fun _ hR => Or.inl (caFullAt_to_caReads
        (R := CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) (fperm% hR)))
  have hAfterOp : ∀ {stD : PoolState} {arD : ArenaState} {csD : CaCtxState} {diffE : CaElemRef}
      {mD : Mem 64}, CaStep st0 stD ar0 arD cs0 csD → CaElemWf csD diffE →
      caDen csD.toRef diffE =
        some (if isAdd then CComplex.cAdd zx (0, 1) else CComplex.cSub zx (0, 1)) →
      (CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD diff diffE ⋆ CaFullAt st0 ic icE ⋆
        CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) mD →
      wp Γ Q X
        (.load i64 (Arg.var diff) fun ld =>
         .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld, Arg.imm 0, ()) } fun p16 =>
         .jnz (Arg.var p16.1)
           (.let_ { code := .add i64, args := (Arg.var diff, Arg.imm 16, ()) } fun p17 =>
            .load i64 (Arg.var p17.1) fun ldN =>
            .let_
              { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldN, Arg.imm 1, ()) } fun p18 =>
            .jnz (Arg.var p18.1)
              (.call (as := [i64, i64]) (bs := [i64]) "ca_pi"
                (Arg.var ctx, Arg.var pic, ()) fun p19 =>
               .let_
                 { code := .cmp .eq i64 .bool rfl, args := (Arg.var p19.1, Arg.imm 0, ()) }
                   fun p20 =>
               .jnz (Arg.var p20.1) (.ret (Arg.imm 0, ()))
                 (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                   (Arg.var ctx, Arg.var pic, Arg.var pic, Arg.var ic, ()) fun p21 =>
                  .let_
                    { code := .cmp .eq i64 .bool rfl, args := (Arg.var p21.1, Arg.imm 0, ()) }
                      fun p22 =>
                  .jnz (Arg.var p22.1) (.ret (Arg.imm 0, ()))
                    (if isAdd then
                       .call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
                         (Arg.var ctx, Arg.var pic, Arg.var pic, ()) fun p23 =>
                       .let_
                         { code := .cmp .eq i64 .bool rfl, args := (Arg.var p23.1, Arg.imm 0, ()) }
                           fun p24 =>
                       .jnz (Arg.var p24.1) (.ret (Arg.imm 0, ()))
                         (.let_
                           { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) }
                             fun p25 =>
                          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                            (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
                          .ret (Arg.var r.1, ()))
                     else
                       .let_
                         { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun p25 =>
                       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                         (Arg.var ctx, Arg.var resPtr, Arg.var pic, Arg.var p25.1, ()) fun r =>
                       .ret (Arg.var r.1, ()))))
              (.jump Jnext ()))
           (.jump Jnext ())) mD := fun {stD arD csD diffE mD} hStepD hwfD hDenD' hmD => by
    have hStep0D := CaStep.trans hStep0 hStepD
    fsep_apply [CaFullAt.mono (p := ic) hStepD.2.1,
      caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1] at hmD
    have hBackD : Jnext () mD := by
      have hmSl := hmD
      fsep_apply [caFullAt_to_caFullSlot (p := diff)] at hmSl
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (fperm% hmSl)
    have hcsDWf : csD.Wf L :=
      (caCtxFullAt_unpack (fperm% hmD : (CaCtxFullAt L ctx stD arD csD ⋆ _) mD)).1
    have hRdD := caFullAt_to_caReads (fperm% hmD : (CaFullAt stD diff diffE ⋆ _) mD)
    cases diffE with
    | special _ => dsimp only [caDen] at hDenD'; cases hDenD'
    | nf fi _ =>
      obtain ⟨hfiLt, ⟨_, _, hGetF⟩, _⟩ := hwfD
      fsteps_straight; refine ⟨BitVec.ofNat 64 fi, hRdD.1, ?_⟩
      fguard_split hbad _
      · exact absurd hbad (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsDWf
          (fun h => by rw [hGetF] at h; cases h) hfiLt)
      · fsteps_straight; exact hBackD
    | mpolyQ fi _ _ =>
      obtain ⟨_, _, _, _, _, hGetF, _⟩ := hwfD
      have hfiLt : fi < csD.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
      fsteps_straight; refine ⟨BitVec.ofNat 64 fi, hRdD.1, ?_⟩
      fguard_split hbad _
      · exact absurd hbad (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsDWf
          (fun h => by rw [hGetF] at h; cases h) hfiLt)
      · fsteps_straight; exact hBackD
    | rat qD =>
      fsteps_straight; refine ⟨0#64, hRdD.1, ?_⟩; fguard
      obtain ⟨mQD, hSubQD, qnHD, _, hQDCells, hDenQND0, _⟩ := hRdD.2.2
      have hDenQND : BigInt.Denotes stD qnHD qD.num := by simpa [BigRat.ofRat] using hDenQND0
      fsteps_straight
      refine ⟨qnHD, loadVal_of_memSub hSubQD (loadVal_cell64 (fperm% hQDCells)), ?_⟩
      fguard_split hqD0 _; rotate_left; · fsteps_straight; exact hBackD
      have hzxEq : zx = if isAdd then (0, -1) else (0, 1) := by
        have hq0 : qD = 0 := caLogM_rat_eq_zero ((bigInt_denotes_eq_one_iff_zero hDenQND).mp hqD0)
        rw [hq0] at hDenD'; dsimp only [caDen] at hDenD'; rw [CReal.ofRat_zero] at hDenD'
        exact caLogM_pm_i_eq isAdd (Option.some.inj hDenD').symm
      fsep_apply [caLog_unaryPre_to_caFullSlot] at hmD
      exact caLog_pm_i_finish_wp Γ hT hPi hMul hDivSi hNeg isAdd hStep0D hcs0Wf hStepD.2.2.2.2.1
        hwfIc hscIc hDenIc hzxEq (PD := CaFullAt stD diff (.rat qD) ⋆ P0) (fperm% hmD) hFail hSucc
  have hOpSpec := hOp isAdd
  cases isAdd with
  | true =>
    simp only [↓reduceIte] at hOpSpec hAfterOp ⊢
    refine wp_call_spec hOpSpec ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st0, ar0, cs0, x, icE, _, hStep0.1, hStep0.2.2.1, hwfX0, hwfIc, hOpPre,
      fun rcD stD arD csD diffE mD hrcD hStepD => ?_⟩
    have hStep0D := CaStep.trans hStep0 hStepD
    dsimp only; refine ⟨fun h1D hwfD _ hDenD _ hmD => ?_, fun h0D hmD => ?_⟩
    rotate_left
    · subst h0D; fguard; fsteps_straight
      fsep_apply [CaFullAt.mono (p := ic) hStepD.2.1,
        caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1] at hmD
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (fperm% hmD)
    subst h1D; fguard
    exact hAfterOp hStepD hwfD (hDenD _ _ hDenX0 hDenIc trivial) (fperm% hmD)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOpSpec hAfterOp ⊢
    refine wp_call_spec hOpSpec ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st0, ar0, cs0, x, icE, _, hStep0.1, hStep0.2.2.1, hwfX0, hwfIc, hOpPre,
      fun rcD stD arD csD diffE mD hrcD hStepD => ?_⟩
    have hStep0D := CaStep.trans hStep0 hStepD
    dsimp only; refine ⟨fun h1D hwfD _ hDenD _ hmD => ?_, fun h0D hmD => ?_⟩
    rotate_left
    · subst h0D; fguard; fsteps_straight
      fsep_apply [CaFullAt.mono (p := ic) hStepD.2.1,
        caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1] at hmD
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (fperm% hmD)
    subst h1D; fguard
    exact hAfterOp hStepD hwfD (hDenD _ _ hDenX0 hDenIc trivial) (fperm% hmD)

/-! ## 1b. Fallback Helpers: Vieta Unscaling & Arb Non-Zero Certification -/

private theorem caLog_bv64_mul_96 (n : Nat) :
    BitVec.ofNat 64 n * (96 : BitVec 64) = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem caLog_acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (h : AcbAt st p v m) : AcbSlot p m := by
  have hArb : ∀ {q : BitVec 64} {u : ArbVal} {m0 : Mem 64}, ArbAt st q u m0 → ArbSlot q m0 := by
    rintro q u m0 ⟨mv, rv, _, hm0⟩
    obtain ⟨m1, m2, rfl, hd, ⟨a, b, c, _, h1⟩, ⟨d, e, _, _, h2⟩⟩ := sep_iff.mp hm0
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨a, b, c, h1⟩, ⟨d, e, h2⟩⟩
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, hArb h1, hArb h2⟩

private theorem caLog_list_set_take {α : Type _} {xs ys : List α} {v : Nat}
    (hv : v < ys.length) (hvX : v < xs.length) (hpref : xs.take v = ys.take v) :
    (xs.set v (ys[v]'hv)).take (v + 1) = ys.take (v + 1) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hvX), Nat.min_eq_left (Nat.succ_le_of_lt hv)]
  · intro j h1 h2
    simp only [List.getElem_take]
    by_cases hje : j = v
    · subst hje; simp [List.getElem_set_self]
    · have hjlt : j < v := by simp only [List.length_take, List.length_set] at h1; omega
      rw [List.getElem_set_ne (Ne.symm hje)]
      have h3 := congrArg (fun l => l[j]?) hpref
      rw [List.getElem?_take_of_lt hjlt, List.getElem?_take_of_lt hjlt,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h3
      exact Option.some.inj h3

private noncomputable abbrev caLogUnscaleExpr (ctx arenaPtr xPtr arg : BitVec 64)
    (Jarg : Cont []) : Expr Val Cont [i64] :=
  .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF1 =>
  .load i64 (Arg.var pF1.1) fun ldF1 =>
  .load i64 (Arg.var xPtr) fun ldFi1 =>
  .let_ { code := .mul i64, args := (Arg.var ldFi1, Arg.imm 96, ()) } fun pOff1 =>
  .let_ { code := .add i64, args := (Arg.var ldF1, Arg.var pOff1.1, ()) } fun pFld1 =>
  .let_ { code := .add i64, args := (Arg.var pFld1.1, Arg.imm 80, ()) } fun pV =>
  .load i64 (Arg.var pV.1) fun ldV =>
  .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var ldV, Arg.imm 0, ()) } fun bV =>
  .jnz (Arg.var bV.1)
    (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF2 =>
     .load i64 (Arg.var pF2.1) fun ldF2 =>
     .load i64 (Arg.var xPtr) fun ldFi2 =>
     .let_ { code := .mul i64, args := (Arg.var ldFi2, Arg.imm 96, ()) } fun pOff2 =>
     .let_ { code := .add i64, args := (Arg.var ldF2, Arg.var pOff2.1, ()) } fun pFld2 =>
     .let_ { code := .add i64, args := (Arg.var pFld2.1, Arg.imm 8, ()) } fun pLen =>
     .load i64 (Arg.var pLen.1) fun ldLen =>
     .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
       (Arg.var arenaPtr, Arg.imm 8, ()) fun rUf =>
     .let_ { code := .mul i64, args := (Arg.var ldLen, Arg.imm 8, ()) } fun pBytes =>
     .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
       (Arg.var arenaPtr, Arg.var pBytes.1, ()) fun rEb =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rUf.1, Arg.imm 0, ()) } fun bUf =>
     .jnz (Arg.var bUf.1) (.ret (Arg.imm 0, ()))
       (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rEb.1, Arg.imm 0, ()) } fun bEb =>
        .jnz (Arg.var bEb.1) (.ret (Arg.imm 0, ()))
          (.group (sig := [[i64]]) (fun Js =>
             Blocks.cons (fun pUi =>
               .let_ { code := .cmp .ult i64 .bool rfl,
                       args := (Arg.var pUi.1, Arg.var ldLen, ()) } fun bUi =>
               .jnz (Arg.var bUi.1)
                 (.let_ { code := .mul i64, args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8a =>
                  .let_ { code := .add i64, args := (Arg.var rEb.1, Arg.var pU8a.1, ()) }
                    fun pDst =>
                  .let_ { code := .add i64, args := (Arg.var pFld2.1, Arg.imm 16, ()) } fun pEx =>
                  .load i64 (Arg.var pEx.1) fun ldEx =>
                  .let_ { code := .mul i64, args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8b =>
                  .let_ { code := .add i64, args := (Arg.var ldEx, Arg.var pU8b.1, ()) } fun pSrc =>
                  .load i64 (Arg.var pSrc.1) fun ldVal =>
                  .store (t := i64) (Arg.var ldVal) (Arg.var pDst.1)
                    (.let_ { code := .add i64, args := (Arg.var pUi.1, Arg.imm 1, ()) } fun pUn =>
                     .jump Js.1 (Arg.var pUn.1, ())))
                 (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_ctx_field_mpoly_from_exts"
                    (Arg.var ctx, Arg.var rUf.1, Arg.var rEb.1, Arg.var ldLen, ()) fun rF =>
                  .let_ { code := .cmp .eq i64 .bool rfl,
                          args := (Arg.var rF.1, Arg.imm 0, ()) } fun bF =>
                  .jnz (Arg.var bF.1) (.ret (Arg.imm 0, ()))
                    (.load i64 (Arg.var rUf.1) fun ldUf =>
                     .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_lift_to_field"
                       (Arg.var ctx, Arg.var arg, Arg.var xPtr, Arg.var ldUf, ()) fun rL =>
                     .let_ { code := .cmp .eq i64 .bool rfl,
                             args := (Arg.var rL.1, Arg.imm 0, ()) } fun bL =>
                     .jnz (Arg.var bL.1) (.ret (Arg.imm 0, ()))
                       (.jump Jarg ()))))
             Blocks.nil) (fun Js => .jump Js.1 (Arg.imm 0, ())))))
    (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
       (Arg.var ctx, Arg.var arg, Arg.var xPtr, ()) fun rCp =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCp.1, Arg.imm 0, ()) } fun bCp =>
     .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ())) (.jump Jarg ()))

private theorem caLog_unscale_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFieldFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr arg : BitVec 64}
    {st stK : PoolState} {ar arK : ArenaState} {cs csK : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {P0 R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} {Jarg : Cont []}
    (hStepK : CaStep st stK ar arK cs csK) (hcsKWf : csK.Wf L)
    (hwfXK : CaElemWf csK x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hDenXK : caDen csK.toRef x = some zx)
    (hmK : (CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot arg ⋆
            CaUnaryPre L stK csK resPtr xPtr x R ⋆ P0) mK)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJarg : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (argE : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' argE → caFieldScale cs' (caElemFieldIdx argE) = 1 →
      caDen cs'.toRef argE = some zx →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' arg argE ⋆ P ⋆ P0 ⋆
       CaUnaryPre L st' cs' resPtr xPtr x R) m' → Jarg () m') :
    wp Γ Q X (caLogUnscaleExpr ctx L.arenaPtr xPtr arg Jarg) mK := by
  dsimp only [caLogUnscaleExpr]
  have hFailU : ∀ {st' stU : PoolState} {ar' : ArenaState} {cs' csU : CaCtxState}
      {P : Mem 64 → Prop} {m' : Mem 64}, CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaUnaryPre L stU csU resPtr xPtr x R ⋆ P) m' →
      Q (0#64, ()) m' := fun hSt' hm' => by
    fsep_apply [caLog_unaryPre_to_caFullSlot] at hm'
    exact hFail _ _ _ _ _ hSt' (fperm% hm')
  have hRdX : CaReads stK mK xPtr x := caLog_unaryPre_to_caReads_full (fperm% hmK :
    (CaCtxFullAt L ctx stK arK csK ⋆ CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mK)
  have hldFi : loadVal mK i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
    cases x with
    | rat _ => exact hRdX.1
    | nf _ _ => exact hRdX.1
    | mpolyQ _ _ _ => exact hRdX.1
    | special tag => exact absurd rfl (hNotSp tag)
  have hDoElse : caFieldScale csK (caElemFieldIdx x) = 1 →
      wp Γ Q X
        (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
           (Arg.var ctx, Arg.var arg, Arg.var xPtr, ()) fun rCp =>
         .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCp.1, Arg.imm 0, ()) } fun bCp =>
         .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ()))
           (.jump Jarg ())) mK := fun hscX => by
    have hCpPre : (CaCtxFullAt L ctx stK arK csK ⋆
        CaUnaryPre L stK csK arg xPtr x (CaUnaryPre L stK csK resPtr xPtr x R ⋆ P0)) mK :=
      caFullSlot_readable_to_unaryPre_ctx (fperm% hmK)
        (fun mR hR => by
          obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp
            (fperm% hR : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mR)
          exact CaReadable.mono_mem (memSub_union_left hdU) (caLog_unaryPre_to_caReadable hU))
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, stK, arK, csK, x, _, hStepK.1, hStepK.2.2.1, hwfXK, hCpPre,
      fun rcC arC mC hrcC harC hEC => ?_⟩
    have hStepC := CaStep.trans hStepK (CaStep.of_arena hStepK.1 harC hEC)
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; fguard; fsteps_straight
      exact hJarg stK arC csK x emp mC hStepC hwfXK hscX hDenXK (fperm% hmC)
    · subst h0C; fguard; fsteps_straight; exact hFailU hStepC (fperm% hmC)
  obtain ⟨_, hUnpK⟩ :=
    caCtxFullAt_unpack (fperm% hmK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mK)
  fsteps_straight; refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (fperm% hmK), ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), hldFi, ?_⟩
  fsteps_straight; rw [caLog_bv64_mul_96]
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    dsimp only [caElemFieldIdx]
    have h0Lt : 0 < csK.fields.length := (List.getElem?_eq_some_iff.mp hcsKWf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caLog_fieldArrayAt_split h0Lt
      (fperm% hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hEq0 : csK.fields[0]'h0Lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsKWf.2.2.2.2.1)
    rw [hEq0] at hF0; dsimp only [CaFieldFullAt] at hF0
    refine ⟨0#64, loadVal_cell64 (fperm% hF0), ?_⟩
    fguard; exact hDoElse (caFieldScale_zero hcsKWf)
  | nf fi poly =>
    dsimp only [caElemFieldIdx]
    obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfXK
    obtain ⟨_, hF⟩ := caLog_fieldArrayAt_split hfiLt
      (fperm% hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hFEq : csK.fields[fi]'hfiLt = .nf extIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF
    have hldV : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) = some 0#64 :=
      loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (fperm% hFCells))
    refine ⟨0#64, hldV, ?_⟩
    fguard; exact hDoElse (by dsimp only [caFieldScale, caElemFieldIdx]; rw [hGetF]; rfl)
  | mpolyQ fi Nx Dx =>
    dsimp only [caElemFieldIdx]
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfXK
    have hfiLt : fi < csK.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hFWf := hcsKWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    obtain ⟨_, hF⟩ := caLog_fieldArrayAt_split hfiLt
      (fperm% hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hFEq : csK.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨extPtr, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
    have hSubF : memSub mF mK := by rw [← huF]; exact memSub_union_left hdF
    have hldV : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) =
        some (if isVieta then 1#64 else 0#64) :=
      loadVal_of_memSub hSubF (loadVal_cell64 (fperm% hFCells))
    refine ⟨if isVieta then 1#64 else 0#64, hldV, ?_⟩
    cases isVieta with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; fguard
      exact hDoElse (by
        dsimp only [caFieldScale, caElemFieldIdx]; rw [hGetF]
        dsimp only [Option.map, Option.getD, CaFieldEntry.scale])
    | true =>
      simp only [↓reduceIte]; fguard
      have hesPos : 0 < es.length := hFWf.2.2.2.2.2.2.1
      have hesLt : es.length < 2 ^ 24 := hFWf.2.2.1
      have hldLen : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
          some (BitVec.ofNat 64 es.length) :=
        loadVal_of_memSub hSubF (loadVal_cell64 (fperm% hFCells))
      fsteps_straight; refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (fperm% hmK), ?_⟩
      fsteps_straight; refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
      fsteps_straight; rw [caLog_bv64_mul_96]
      refine ⟨BitVec.ofNat 64 es.length, hldLen, ?_⟩
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepK.2.2.1 rfl 8#64 rfl (by decide)
        (fperm% hmK) (fun ufslot ar1 m1 har1 hE1 hm1 => ?_)
      have hBytesEq : (BitVec.ofNat 64 es.length * 8#64).toNat = 8 * es.length := by
        rw [BitVec.toNat_mul, caLogM_bv64_ofNat_toNat (by omega),
          show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact Nat.mul_comm _ _
      have hAlEq : ((if (BitVec.ofNat 64 es.length * 8#64).toNat = 0 then 8
          else (BitVec.ofNat 64 es.length * 8#64).toNat) + 7) / 8 * 8 = 8 * es.length := by
        rw [hBytesEq]; simp only [show ¬ (8 * es.length = 0) by omega, ↓reduceIte]; omega
      fsteps_straight
      refine wp_ca_arena_alloc_opt (al := 8 * es.length) hAlloc har1 rfl
        (BitVec.ofNat 64 es.length * 8#64) rfl hAlEq
        (fperm% hm1) (fun ebuf ar2 m2 har2 hE2 hm2 => ?_)
      have hStep02 :=
        CaStep.trans hStepK (CaStep.of_arena hStepK.1 har2 (ArenaState.Extends.trans hE1 hE2))
      have hFail2 : Q (0#64, ()) m2 := hFailU hStep02 (fperm% hm2)
      fguard_ok hFail2 => hufNz
      fguard_ok hFail2 => hebNz
      simp only [show ufslot ≠ 0#64 from hufNz, show ebuf ≠ 0#64 from hebNz, ↓reduceIte] at hm2
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (fperm% hm2 : (region ufslot 8 ⋆ _) m2)
      obtain ⟨wUf, hwUf⟩ := region8_to_cell64 hA
      have hm2U : (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ region ebuf (8 * es.length) ⋆
          CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0) m2 :=
        fperm% (sep_iff.mpr ⟨mA, mB, hu, hd, hwUf, hB⟩)
      obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ :=
        sep_iff.mp (fperm% hm2U : (region ebuf (8 * es.length) ⋆ _) m2)
      obtain ⟨ws0, hws0Len, hws0⟩ := region_to_array64C es.length ebuf (by omega) hA2
      have hm2A : (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ array64 ebuf ws0 ⋆
          CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0) m2 :=
        fperm% (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hws0, hB2⟩)
      let target : List (BitVec 64) := es.map (BitVec.ofNat 64)
      let InvU : Nat × List (BitVec 64) → Prop := fun ⟨ui, cur⟩ =>
        ui ≤ es.length ∧ cur.length = es.length ∧ cur.take ui = target.take ui
      let MemU : Nat × List (BitVec 64) → Mem 64 → Prop := fun ⟨_, cur⟩ =>
        CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ array64 ebuf cur ⋆
        CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0
      refine wp_while_record (α := Nat × List (BitVec 64))
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => es.length - s.1)
        InvU MemU emp
        (fun Ju hJu => by
          fsteps_straight
          exact hJu (0, ws0) m2 ⟨Nat.zero_le _, hws0Len, rfl⟩
            (by dsimp only [MemU]; exact fperm% hm2A))
        (fun Ju ⟨ui, cur⟩ mlU ⟨huiLe, hcurLen, hpref⟩ hmlU ihU => ?_)
      simp only [Blocks.get]; dsimp only [MemU] at hmlU
      have huiNat := caLogM_bv64_ofNat_toNat (n := ui) (by omega)
      have hlenNat := caLogM_bv64_ofNat_toNat (n := es.length) (by omega)
      fguard_split huiLt huiGe
      · have huiLt' : ui < es.length := by rw [huiNat, hlenNat] at huiLt; exact huiLt
        obtain ⟨_, hUnpU⟩ :=
          caCtxFullAt_unpack (fperm% hmlU : (CaCtxFullAt L ctx stK ar2 csK ⋆ _) mlU)
        obtain ⟨_, hFU⟩ := caLog_fieldArrayAt_split hfiLt
          (fperm% hUnpU : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mlU)
        rw [hFEq] at hFU; unfold CaFieldFullAt at hFU
        obtain ⟨mFU, _, huFU, hdFU, ⟨extPtrU, _, _, _, _, _, _, hFCellsU⟩, _⟩ := sep_iff.mp hFU
        have hSubFU : memSub mFU mlU := by rw [← huFU]; exact memSub_union_left hdFU
        have hldExP : loadVal mlU i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
            some extPtrU := loadVal_of_memSub hSubFU (loadVal_cell64 (fperm% hFCellsU))
        have hui8 : BitVec.ofNat 64 ui * (8 : BitVec 64) = BitVec.ofNat 64 (8 * ui) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
          rw [Nat.mod_mul_mod, Nat.mul_comm]
        have hldElem : loadVal mlU i64 (extPtrU + BitVec.ofNat 64 ui * 8) =
            some (target[ui]'(by simp [target, huiLt'])) := by
          have hv := loadVal_of_memSub hSubFU (loadVal_array64 (i := ui) (by simp [target, huiLt'])
            (fperm% hFCellsU : (array64 extPtrU target ⋆ _) mFU))
          rwa [hui8]
        fsteps_straight; refine ⟨extPtrU, hldExP, ?_⟩
        fsteps_straight; refine ⟨target[ui]'(by simp [target, huiLt']), hldElem, ?_⟩
        fsteps_straight; rw [hui8]
        obtain ⟨hsU, hmU1⟩ := store_array64 (a := ebuf) (xs := cur) (i := ui)
          (target[ui]'(by simp [target, huiLt'])) (by omega)
          (fperm% hmlU : (array64 ebuf cur ⋆ _) mlU)
        refine ⟨hsU, ?_⟩; dsimp only [Arg.val]
        generalize storeMem mlU i64 (ebuf + BitVec.ofNat 64 (8 * ui))
          (target[ui]'(by simp [target, huiLt'])) = mU1 at hmU1 ⊢
        fsteps_straight; rw [bv64_ofNat_add_one (by omega)]
        exact ihU (ui + 1, cur.set ui (target[ui]'(by simp [target, huiLt']))) mU1
          (by dsimp only; omega)
          ⟨by omega, by simp [hcurLen],
           caLog_list_set_take (by simp [target, huiLt']) (by omega) hpref⟩
          (by dsimp only [MemU]; exact fperm% hmU1)
      · have huiEq : ui = es.length := by rw [huiNat, hlenNat] at huiGe; omega
        subst huiEq
        have hcurEq : cur = target := by
          have h1 : cur.take es.length = cur := List.take_of_length_le (by omega)
          have h2 : target.take es.length = target := List.take_of_length_le (by simp [target])
          rw [← h1, ← h2]; exact hpref
        subst hcurEq
        have hTargetBnd : ∀ w ∈ target, w.toNat < csK.exts.length := by
          intro w hw
          simp only [target, List.mem_map] at hw
          obtain ⟨ei, heiMem, rfl⟩ := hw
          have heiLt : ei < csK.exts.length := hFWf.2.1 ei heiMem
          have hCap : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
          have hLen : csK.exts.length ≤ L.extCap := hcsKWf.2.1
          rw [caLogM_bv64_ofNat_toNat (by omega)]; exact heiLt
        refine wp_call_spec hFieldFromExts ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stK, ar2, csK, wUf, target, _, hStep02.1, har2,
          by simp [target, hlenNat], hTargetBnd, fperm% hmlU,
          fun rcF st3 ar3 cs3 ufi m3 hrcF hStepF _ => ?_⟩
        have hStep03 := CaStep.trans hStep02 hStepF
        dsimp only; refine ⟨fun h1F ⟨fU, hGetFU, hScaleFU, _⟩ hm3 => ?_, fun h0F _ hCsEq hm3 => ?_⟩
        rotate_left
        · subst h0F; subst hCsEq; fguard; fsteps_straight; exact hFailU hStep03 (fperm% hm3)
        subst h1F; fguard
        fsteps_straight; refine ⟨BitVec.ofNat 64 ufi, loadVal_cell64 (fperm% hm3), ?_⟩
        have hcs3Wf : cs3.Wf L :=
          (caCtxFullAt_unpack (fperm% hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ _) m3)).1
        have hufiLt : ufi < cs3.fields.length := (List.getElem?_eq_some_iff.mp hGetFU).1
        have hufiNat : (BitVec.ofNat 64 ufi).toNat = ufi := by
          have : cs3.fields.length ≤ L.fieldCap := hcs3Wf.2.2.1
          have : L.fieldCap < 2 ^ 24 := hcs3Wf.1.2.2.2.2.2.2.1
          exact caLogM_bv64_ofNat_toNat (by omega)
        fsep_apply [caLog_unaryPre_mono hStepF.2.1 hStepF.2.2.2.2.1] at hm3
        have hLiftPre : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
            CaUnaryPre L st3 cs3 arg xPtr (.mpolyQ fi Nx Dx)
              (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
               cell64 ufslot (BitVec.ofNat 64 ufi) ⋆ array64 ebuf target ⋆ P0)) m3 :=
          caFullSlot_readable_to_unaryPre_ctx (fperm% hm3)
            (fun mR hR => by
              obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp
                (fperm% hR : (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mR)
              exact CaReadable.mono_mem (memSub_union_left hdU) (caLog_unaryPre_to_caReadable hU))
        have hwfX3 := caElemWf_mono_ctx (x := .mpolyQ fi Nx Dx) hStepF.2.2.2.2.1
          ⟨es, ideal, true, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
        refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar3, cs3, .mpolyQ fi Nx Dx, fU, _, hStep03.1, hStep03.2.2.1, hwfX3,
          by rw [hufiNat]; exact hGetFU, hLiftPre, fun rcL st4 ar4 argE m4 hrcL hPL => ?_⟩
        have hStep04 := CaStep.trans hStep03 (CaStep.of_poly hPL)
        dsimp only; refine ⟨fun h1L hwfArg _ _ hDenL _ hm4 => ?_, fun h0L hm4 => ?_⟩
        rotate_left
        · subst h0L; fguard; fsteps_straight; exact hFailU hStep04 (fperm% hm4)
        subst h1L; fguard; fsteps_straight
        fsep_apply [caLog_unaryPre_mono hPL.2.1 (CaCtxState.Extends.refl cs3)] at hm4
        have ⟨hDenArg, hFiArg⟩ := hDenL zx (caDen_mono_ctx hcsKWf hStepF.2.2.2.2.1 hDenXK)
        have hScArg : caFieldScale cs3 (caElemFieldIdx argE) = 1 := by
          rw [hFiArg, hufiNat]; dsimp only [caFieldScale]; rw [hGetFU]
          dsimp only [Option.map, Option.getD]; exact hScaleFU
        exact hJarg st4 ar4 cs3 argE
          (cell64 ufslot (BitVec.ofNat 64 ufi) ⋆ array64 ebuf target) m4
          hStep04 hwfArg hScArg hDenArg (fperm% hm4)

private theorem caLog_fallback_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFieldFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hExtU : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st stF : PoolState} {ar arF : ArenaState} {cs csF : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {PF R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mF : Mem 64}
    (hStepF : CaStep st stF ar arF cs csF) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hDenX : caDen cs.toRef x = some zx)
    (hmF : (CaCtxFullAt L ctx stF arF csF ⋆ PF ⋆ CaUnaryPre L stF csF resPtr xPtr x R) mF)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 144, ()) fun pArg =>
       .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 80, ()) fun pBall =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pArg.1, Arg.imm 0, ()) } fun bA =>
       .jnz (Arg.var bA.1) (.ret (Arg.imm 0, ()))
         (.let_ { code := .cmp .eq i64 .bool rfl,
                  args := (Arg.var pBall.1, Arg.imm 0, ()) } fun bB =>
          .jnz (Arg.var bB.1) (.ret (Arg.imm 0, ()))
            (.group (sig := [[]]) (fun _Jarg =>
               Blocks.cons (fun _ =>
                 .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 96, ()) } fun pPL =>
                 .load i64 (Arg.var pPL.1) fun ldPL =>
                 .group (sig := [[i64]]) (fun _Jlim =>
                   Blocks.cons (fun pLim =>
                     .group (sig := [[i64, i64]]) (fun _Jbrk =>
                       Blocks.cons (fun pBrk =>
                         .let_ { code := .cmp .eq i64 .bool rfl,
                                 args := (Arg.var pBrk.1, Arg.imm 0, ()) } fun bNz0 =>
                         .jnz (Arg.var bNz0.1) (.ret (Arg.imm 0, ()))
                           (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                              (Arg.var L.arenaPtr, Arg.imm 8, ()) fun pEs =>
                            .let_ { code := .cmp .eq i64 .bool rfl,
                                    args := (Arg.var pEs.1, Arg.imm 0, ()) } fun bEs =>
                            .jnz (Arg.var bEs.1) (.ret (Arg.imm 0, ()))
                              (.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                 "ca_ctx_ext_find_or_add_unary"
                                 (Arg.var ctx, Arg.var pEs.1, Arg.imm 4, Arg.var pArg.1, ())
                                 fun rU =>
                               .let_ { code := .cmp .eq i64 .bool rfl,
                                       args := (Arg.var rU.1, Arg.imm 0, ()) } fun bU =>
                               .jnz (Arg.var bU.1) (.ret (Arg.imm 0, ()))
                                 (.load i64 (Arg.var pEs.1) fun ldE =>
                                  .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
                                    (Arg.var ctx, Arg.var resPtr, Arg.var ldE, ()) fun rG =>
                                  .ret (Arg.var rG.1, ())))))
                       Blocks.nil)
                     (fun Jbrk =>
                       .group (sig := [[i64]]) (fun Jp =>
                         Blocks.cons (fun pPrec =>
                           .let_ { code := .cmp .ule i64 .bool rfl,
                                   args := (Arg.var pPrec.1, Arg.var pLim.1, ()) } fun bLe =>
                           .jnz (Arg.var bLe.1)
                             (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                                (Arg.var ctx, Arg.var pBall.1, Arg.var pArg.1, Arg.var pPrec.1, ())
                                fun rEv =>
                              .let_ { code := .cmp .eq i64 .bool rfl,
                                      args := (Arg.var rEv.1, Arg.imm 0, ()) } fun bEv =>
                              .jnz (Arg.var bEv.1)
                                (.jump Jbrk.1 (Arg.imm 0, Arg.var pPrec.1, ()))
                                (.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                                   (Arg.var L.poolPtr, Arg.var pBall.1, ()) fun rCz =>
                                 .let_ { code := .cmp .eq i64 .bool rfl,
                                         args := (Arg.var rCz.1, Arg.imm 0, ()) } fun bCz =>
                                 .jnz (Arg.var bCz.1)
                                   (.jump Jbrk.1 (Arg.imm 1, Arg.var pPrec.1, ()))
                                   (.let_ { code := .shl i64,
                                            args := (Arg.var pPrec.1, Arg.imm 1, ()) } fun pN =>
                                    .jump Jp.1 (Arg.var pN.1, ()))))
                             (.jump Jbrk.1 (Arg.imm 0, Arg.var pPrec.1, ())))
                         Blocks.nil)
                       (fun Jp => .jump Jp.1 (Arg.imm 64, ()))))
                   Blocks.nil)
                 (fun Jlim =>
                   .let_ { code := .cmp .ugt i64 .bool rfl,
                           args := (Arg.var ldPL, Arg.imm 16777216, ()) } fun bGt =>
                   .jnz (Arg.var bGt.1) (.jump Jlim.1 (Arg.imm 16777216, ()))
                     (.jump Jlim.1 (Arg.var ldPL, ()))))
               Blocks.nil)
             (fun Jarg => caLogUnscaleExpr ctx L.arenaPtr xPtr pArg.1 Jarg.1)))) mF := by
  have hcsFWf : csF.Wf L :=
    (caCtxFullAt_unpack (fperm% hmF : (CaCtxFullAt L ctx stF arF csF ⋆ _) mF)).1
  have hFailU : ∀ {st' stU : PoolState} {ar' : ArenaState} {cs' csU : CaCtxState}
      {P : Mem 64 → Prop} {m' : Mem 64}, CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaUnaryPre L stU csU resPtr xPtr x R ⋆ P) m' →
      Q (0#64, ()) m' := fun hSt' hm' => by
    fsep_apply [caLog_unaryPre_to_caFullSlot] at hm'
    exact hFail _ _ _ _ _ hSt' (fperm% hm')
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepF.2.2.1 rfl 144#64 rfl (by decide)
    (fperm% hmF) (fun arg ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
    (fperm% hm1) (fun ball ar2 m2 har2 hE2 hm2 => ?_)
  have hStepF2 := CaStep.trans hStepF
    (CaStep.of_arena hStepF.1 har2 (ArenaState.Extends.trans hE1 hE2))
  have hFail2 : Q (0#64, ()) m2 := hFailU hStepF2 (fperm% hm2)
  fguard_ok hFail2 => hargNz
  fguard_ok hFail2 => hballNz
  simp only [show arg ≠ 0#64 from hargNz, show ball ≠ 0#64 from hballNz, ↓reduceIte] at hm2
  fsep_apply [caLogM_reg144_to_slot, caTail_region80_to_acbSlot] at hm2
  refine wp_join0 (fun mU => ∃ stU arU csU argE PU, CaStep st stU ar arU cs csU ∧
      CaElemWf csU argE ∧ caFieldScale csU (caElemFieldIdx argE) = 1 ∧
      caDen csU.toRef argE = some zx ∧
      (CaCtxFullAt L ctx stU arU csU ⋆ CaFullAt stU arg argE ⋆ AcbSlot ball ⋆ PU ⋆
       CaUnaryPre L stU csU resPtr xPtr x R) mU)
    (fun _ mU ⟨stU, arU, csU, argE, PU, hStepU, hwfArg, hscArg, hDenArg, hmU⟩ => ?_)
    (fun Jarg hJarg =>
      caLog_unscale_wp Γ hAlloc hFieldFromExts hLift hCopy hStepF2 hcsFWf
        (caElemWf_mono_ctx hStepF.2.2.2.2.1 hwfX) hNotSp
        (caDen_mono_ctx hcsWf hStepF.2.2.2.2.1 hDenX) (P0 := AcbSlot ball ⋆ PF) (fperm% hm2) hFail
        (fun stU arU csU argE PU mU hStU hwfA hscA hDenA hmU =>
          hJarg mU ⟨stU, arU, csU, argE, PU ⋆ PF, hStU, hwfA, hscA, hDenA, fperm% hmU⟩))
  simp only [Blocks.get]
  have hcsUWf : csU.Wf L :=
    (caCtxFullAt_unpack (fperm% hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
  fsteps_straight; refine ⟨csU.precLim, caCtxFullAt_load_precLim (fperm% hmU), ?_⟩
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun lim mL => mU = mL ∧ lim.toNat ≤ 16777216)
    (fun _ lim mL ⟨hmL, hLimLe⟩ => ?_)
    (fun Jlim hJlim => by
      fguard_split hGt hLe
      · fsteps_straight; exact hJlim 16777216#64 mU ⟨rfl, by decide⟩
      · fsteps_straight; exact hJlim csU.precLim mU ⟨rfl, hLe⟩)
  cases hmL; simp only [Blocks.get]
  refine wp_join_state (α := BitVec 64 × BitVec 64 × PoolState × CaCtxState)
    (fun s => (s.1, s.2.1, ()))
    (fun ⟨nzOk, _, stB, csB⟩ mB =>
      CaStep st stB ar arU cs csB ∧ csU.Extends csB ∧ stU.Extends stB ∧
      (nzOk ≠ 0#64 → zx ≠ (0, 0)) ∧
      (CaCtxFullAt L ctx stB arU csB ⋆ CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆
       CaUnaryPre L stB csB resPtr xPtr x R) mB)
    (fun _ ⟨nzOk, _, stB, csB⟩ mB ⟨hStepB, hExtUB, _, hNzOk, hmB⟩ => ?_)
    (fun Jbrk hJbrk => ?_)
  rotate_left
  · let InvP : BitVec 64 × PoolState × CaCtxState → Prop := fun ⟨prec, stP, csP⟩ =>
      64 ≤ prec.toNat ∧ prec.toNat ≤ 2 * 16777216 ∧
      CaStep st stP ar arU cs csP ∧ csU.Extends csP ∧ stU.Extends stP
    let MemP : BitVec 64 × PoolState × CaCtxState → Mem 64 → Prop := fun ⟨_, stP, csP⟩ =>
      CaCtxFullAt L ctx stP arU csP ⋆ CaFullAt stP arg argE ⋆ AcbSlot ball ⋆ PU ⋆
      CaUnaryPre L stP csP resPtr xPtr x R
    refine wp_while_record (α := BitVec 64 × PoolState × CaCtxState)
      (proj := fun s => (s.1, ())) (μ := fun s => 2 * 16777216 + 1 - s.1.toNat) InvP MemP emp
      (fun Jp hJp => by
        fsteps_straight
        exact hJp (64#64, stU, csU) mU
          ⟨by decide, by decide, hStepU, CaCtxState.Extends.refl csU, PoolState.Extends.refl stU⟩
          (by dsimp only [MemP]; exact fperm% hmU))
      (fun Jp ⟨prec, stP, csP⟩ mlP ⟨hPGe, hPLeMax, hStepP, hExtUP, hPoolUP⟩ hmlP ihP => ?_)
    simp only [Blocks.get]; dsimp only [MemP] at hmlP
    fguard_split hLeLim hGtLim; rotate_left
    · fsteps_straight
      exact hJbrk (0#64, prec, stP, csP) mlP
        ⟨hStepP, hExtUP, hPoolUP, fun h => absurd rfl h, fperm% hmlP⟩
    have hEvalPre : (CaCtxFullAt L ctx stP arU csP ⋆ AcbSlot ball ⋆
        CaReadPre L stP csP arg argE
          (CaFullAt stP arg argE ⋆ PU ⋆ CaUnaryPre L stP csP resPtr xPtr x R)) mlP := by
      obtain ⟨mC, mB, hu, hd, hC, hB⟩ := sep_iff.mp (fperm% hmlP :
        ((CaCtxFullAt L ctx stP arU csP ⋆ AcbSlot ball) ⋆
         (CaFullAt stP arg argE ⋆ PU ⋆ CaUnaryPre L stP csP resPtr xPtr x R)) mlP)
      have ht : ((CaCtxFullAt L ctx stP arU csP ⋆ AcbSlot ball) ⋆
          CaReadPre L stP csP arg argE
            (CaFullAt stP arg argE ⋆ PU ⋆ CaUnaryPre L stP csP resPtr xPtr x R)) mlP :=
        sep_iff.mpr ⟨mC, mB, hu, hd, hC, ⟨Or.inl (caFullAt_to_caReads (fperm% hB)), hB⟩⟩
      exact fperm% ht
    refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, arU, csP, argE, _, hStepP.1, hStepP.2.2.1,
      caElemWf_mono_ctx hExtUP hwfArg, hEvalPre,
      fun rcE stE csE vBall mE hrcE hStepE => ?_⟩
    have hStep0E := CaStep.trans hStepP hStepE
    have hExtUE := CaCtxState.Extends.trans hExtUP hStepE.2.2.2.2.1
    have hPoolUE := PoolState.Extends.trans hPoolUP hStepE.2.1
    dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
    rotate_left
    · subst h0E; fguard; fsteps_straight
      fsep_apply [CaFullAt.mono (p := arg) hStepE.2.1,
        caLog_unaryPre_mono hStepE.2.1 hStepE.2.2.2.2.1] at hmE
      exact hJbrk (0#64, prec, stE, csE) mE
        ⟨hStep0E, hExtUE, hPoolUE, fun h => absurd rfl h, fperm% hmE⟩
    subst h1E; fguard
    fsep_apply [CaFullAt.mono (p := arg) hStepE.2.1,
      caLog_unaryPre_mono hStepE.2.1 hStepE.2.2.2.2.1] at hmE
    obtain ⟨Fp, hSpP, _, _⟩ :=
      caCtxFullAt_split_pool (fperm% hmE : (CaCtxFullAt L ctx stE arU csE ⋆ _) mE)
    refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
    refine ⟨stE, vBall, _, hStep0E.1, fperm% hSpP, fun rcZ hrcZ hCz0 => ?_⟩
    dsimp only
    fsep_apply [caLog_acbAt_to_slot] at hmE
    fguard_split hCzEq0 hCzNe0
    · have hNotZ : ¬ vBall.contains (0, 0) := hCz0 hCzEq0
      have hContZx : vBall.contains zx := hContE zx (caDen_mono_ctx hcsUWf hExtUE hDenArg)
      have hZxNe : zx ≠ (0, 0) := fun h0 => hNotZ (h0 ▸ hContZx)
      fsteps_straight
      exact hJbrk (1#64, prec, stE, csE) mE ⟨hStep0E, hExtUE, hPoolUE, fun _ => hZxNe, fperm% hmE⟩
    · have hShlNat : (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat := by
        have hEq : prec <<< (1 : BitVec 64) = prec <<< (1 : Nat) := rfl
        rw [hEq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
          Nat.mod_eq_of_lt (by omega)]; omega
      fsteps_straight
      exact ihP (prec <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
        ⟨by omega, by omega, hStep0E, hExtUE, hPoolUE⟩
        (by dsimp only [MemP]; exact fperm% hmE)
  simp only [Blocks.get]
  fguard_ok (hFailU hStepB (fperm% hmB)) => hNzNe0
  have hZxNe : zx ≠ (0, 0) := hNzOk hNzNe0
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepB.2.2.1 rfl 8#64 rfl (by decide)
    (fperm% hmB) (fun eslot arE mE harE hEE hmE => ?_)
  have hStepBE := CaStep.trans hStepB (CaStep.of_arena hStepB.1 harE hEE)
  fguard_ok (hFailU hStepBE (fperm% hmE)) => hesNz
  simp only [show eslot ≠ 0#64 from hesNz, ↓reduceIte] at hmE
  obtain ⟨mA, mB', hu, hd, hA, hB'⟩ := sep_iff.mp (fperm% hmE : (region eslot 8 ⋆ _) mE)
  obtain ⟨wE0, hwE0⟩ := region8_to_cell64 hA
  have hmE1 : (CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0 ⋆ CaFullAt stB arg argE ⋆
      AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R) mE :=
    fperm% (sep_iff.mpr ⟨mA, mB', hu, hd, hwE0, hB'⟩)
  have hExtPre : (CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0 ⋆
      CaReadPre L stB csB arg argE
        (CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE := by
    obtain ⟨mCA, mO, hu2, hd2, hCA, hO⟩ := sep_iff.mp (fperm% hmE1 :
      ((CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0) ⋆
        (CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE)
    have ht : ((CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0) ⋆
        CaReadPre L stB csB arg argE
          (CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE :=
      sep_iff.mpr ⟨mCA, mO, hu2, hd2, hCA, ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), hO⟩⟩
    exact fperm% ht
  refine wp_call_spec hExtU ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stB, arE, csB, wE0, argE, zx, _, hStepBE.1, harE, Or.inr (Or.inl rfl),
    caElemWf_mono_ctx hExtUB hwfArg,
    by rw [caFieldScale_elem_mono hcsUWf hExtUB hwfArg]; exact hscArg,
    caDen_mono_ctx hcsUWf hExtUB hDenArg, hExtPre,
    fun rcU arU' csU' eIdx mU' hrcU harU' hExtAU hExtCU hCQU hLNU => ?_⟩
  have hStepU' : CaStep st stB ar arU' cs csU' :=
    ⟨hStepBE.1, hStepBE.2.1, harU', ArenaState.Extends.trans hStepBE.2.2.2.1 hExtAU,
     CaCtxState.Extends.trans hStepBE.2.2.2.2.1 hExtCU,
     fun hCQ => hCQU (hStepBE.2.2.2.2.2.1 hCQ),
     fun hLN => hLNU (hStepBE.2.2.2.2.2.2 hLN) (fun _ => hZxNe)⟩
  dsimp only; refine ⟨fun h1U ⟨eEnt, hGetE, hKindE⟩ hmU' => ?_, fun h0U hmU' => ?_⟩
  rotate_left
  · subst h0U; fguard; fsteps_straight; exact hFailU hStepU' (fperm% hmU')
  subst h1U; fguard
  fsteps_straight; refine ⟨BitVec.ofNat 64 eIdx, loadVal_cell64 (fperm% hmU'), ?_⟩
  fsep_apply [caLog_unaryPre_to_caFullSlot] at hmU'
  refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stB, arU', csU', _, hStepU'.1, harU', fperm% hmU',
    fun rcG stG arG csG xrG mG hrcG hStepG hExtsG => ?_⟩
  have hStepUG := CaStep.trans hStepU' hStepG
  dsimp only; refine ⟨fun h1G hwfG hscG hDenG hmG => ?_, fun h0G hmG => ?_⟩
  · subst h1G; fsteps_straight
    have hcsU'Wf : csU'.Wf L :=
      (caCtxFullAt_unpack (fperm% hmU' : (CaCtxFullAt L ctx stB arU' csU' ⋆ _) mU')).1
    have heIdxLt : eIdx < csU'.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
    have heIdxNat : (BitVec.ofNat 64 eIdx).toNat = eIdx := by
      have h1 := hcsU'Wf.1.2.2.2.2.1; have h2 := hcsU'Wf.2.1
      exact caLogM_bv64_ofNat_toNat (by omega)
    refine hSucc stG arG csG xrG _ mG hStepUG hwfG hscG ?_ (fperm% hmG)
    rw [hDenG eEnt (by rw [hExtsG, heIdxNat]; exact hGetE), hKindE]
    have heq44 : (4 : BitVec 64) = 4#64 := rfl
    have hne43 : ¬ ((4#64 : BitVec 64) = 3#64) := by decide
    simp only [heq44, hne43, ↓reduceIte, CaExtKind.denote]
  · subst h0G; fsteps_straight; exact hFail stG arG csG _ mG hStepUG (fperm% hmG)

/-! ## 2. Main Theorem: `ca_log_wp` (Fn 50) -/

theorem ca_log_wp (Γ : Env) (hT : CaTransLaws)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hLogPos : Γ.Has "ca_log_add_pos_int" caLogAddPosIntFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hFieldFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hAcbLog : Γ.Has "acb_log" CaDeps.acbLogSpec)
    (hArbSub : Γ.Has "arb_sub" CaDeps.arbSubSpec)
    (hArbPi : Γ.Has "arb_const_pi" CaDeps.arbConstPiSpec)
    (hArbMulSi : Γ.Has "arb_mul_si" arbMulSiSpec)
    (hArbDiv : Γ.Has "arb_div" CaDeps.arbDivSpec)
    (hArbUniq : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzCtxSpec)
    (hExtU : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec) :
    ∀ xs m Q X, caLogFullSpec xs m Q X → Func.wp Γ ca_log.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hPreX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  dsimp only [Func.wp, ca_log, ca_log_body]
  have hRdX0 := caLog_unaryPre_to_caReads_full (m := m) (P := emp) (fperm% hm)
  have hldSpX : ∃ sp : BitVec 64, loadVal m i64 (xPtr + 8#64) = some sp ∧
      (sp = 0#64 ↔ ∀ tag, x ≠ .special tag) := by
    cases x with
    | rat _ => exact ⟨0#64, hRdX0.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
    | nf _ _ => exact ⟨0#64, hRdX0.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
    | mpolyQ _ _ _ => exact ⟨0#64, hRdX0.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
    | special tag =>
      have hNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
        have h1 := congrArg BitVec.toNat h
        have hPos : 0 < tag := hwfX.1
        rw [caLogM_bv64_ofNat_toNat hwfX.2, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
        omega
      exact ⟨BitVec.ofNat 64 tag, hRdX0.2.1, ⟨fun h => absurd h hNz, fun h => absurd rfl (h tag)⟩⟩
  obtain ⟨spX, hldSp, hSpIff⟩ := hldSpX
  fsteps_straight; refine ⟨spX, hldSp, ?_⟩
  fguard_split hSpNz hSp0
  · have hmSl := hm
    fsep_apply [caLog_unaryPre_to_caFullSlot] at hmSl
    obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ :=
      sep_iff.mp (fperm% hmSl : (CaFullSlot resPtr ⋆ _) m)
    have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hst, fperm% hmHdr, fun m1 hm1 => ?_⟩
    dsimp only; fsep_apply [caInitAt_to_rat0] at hm1
    dsimp only [CaFullAt] at hm1
    obtain ⟨hst1, hm2⟩ :=
      store_cell64 (m := m1) 1#64 (fperm% hm1 : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
    fsteps_straight; refine ⟨hst1, ?_⟩; dsimp only [Arg.val]
    generalize storeMem m1 i64 (resPtr + 8#64) 1#64 = m2 at hm2 ⊢
    fsteps_straight
    have hm2Sp :
      (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ CaFullAt st resPtr (.special 1) ⋆ R) m2 := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (fperm% hm2 :
        ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 1#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ region (resPtr + 32#64) 112) ⋆
         (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) m2)
      exact fperm% (sep_iff.mpr ⟨mA, mB, hu, hd, caLog_initAt_to_special hA, hB⟩)
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m2) (P := MemDom DR0) har (fperm% hm2Sp)
    have hIsSp : ∃ tag, x = .special tag := by
      cases x with
      | special tag => exact ⟨tag, rfl⟩
      | rat _ | nf _ _ | mpolyQ _ _ _ => exact absurd (hSpIff.mpr (fun _ h => by cases h)) hSpNz
    obtain ⟨tag, hEqSp⟩ := hIsSp; subst hEqSp
    exact (hQ 1#64 st arF cs (.special 1) m2 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1
      rfl ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf)
      (fun _ h => by dsimp only [caDen] at h; cases h) (fun _ => ⟨1, rfl⟩) (fperm% hmF)
  have hNotSp : ∀ tag, x ≠ .special tag := hSpIff.mp hSp0
  have hldPoly := caCtxFullAt_load_poly (fperm% hm)
  have hldPool := caCtxFullAt_load_pool (fperm% hm)
  have hldArena := caCtxFullAt_load_arena (fperm% hm)
  fsteps_straight; refine ⟨L.polyPtr, hldPoly, ?_⟩
  fsteps_straight; refine ⟨L.poolPtr, hldPool, ?_⟩
  fsteps_straight; refine ⟨L.polyPtr, hldPoly, ?_⟩
  fsteps_straight; refine ⟨L.arenaPtr, hldArena, ?_⟩
  have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
    cases x with
    | rat _ => exact hRdX0.1
    | nf _ _ => exact hRdX0.1
    | mpolyQ _ _ _ => exact hRdX0.1
    | special tag => exact absurd rfl (hNotSp tag)
  fsteps_straight; refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), hldFi, ?_⟩
  fguard_split hFi0 hFiNz
  · cases x with
    | special tag => exact absurd rfl (hNotSp tag)
    | nf fi _ =>
      obtain ⟨hfiLt, ⟨_, _, hGetF⟩, _⟩ := hwfX
      exact absurd hFi0 (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsWf
        (fun h => by dsimp only [caElemFieldIdx] at h; rw [hGetF] at h; cases h) hfiLt)
    | mpolyQ fi _ _ =>
      obtain ⟨_, _, _, _, _, hGetF, _⟩ := hwfX
      have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
      exact absurd hFi0 (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsWf
        (fun h => by dsimp only [caElemFieldIdx] at h; rw [hGetF] at h; cases h) hfiLt)
    | rat q =>
      obtain ⟨mQ0, hSubQ0, qnH, qdH, hQCells0, hDenQN0', hDenQD0'⟩ := hRdX0.2.2
      have hDenQN0 : BigInt.Denotes st qnH q.num := by simpa [BigRat.ofRat] using hDenQN0'
      have hDenQD0 : BigInt.Denotes st qdH (q.den : Int) := by simpa [BigRat.ofRat] using hDenQD0'
      have hldQN0 : loadVal m i64 (xPtr + 16#64) = some qnH :=
        loadVal_of_memSub hSubQ0 (loadVal_cell64 (fperm% hQCells0))
      have hldQD0 : loadVal m i64 (xPtr + 24#64) = some qdH := by
        have hv := loadVal_of_memSub hSubQ0 (loadVal_cell64 (fperm% hQCells0 :
          (cell64 (xPtr + 16#64 + 8#64) qdH ⋆ _) mQ0))
        rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at hv
      fsteps_straight; refine ⟨qnH, hldQN0, ?_⟩
      fguard_split hqn0 hqnNz
      · have hqNum0 : q.num = 0 := (bigInt_denotes_eq_one_iff_zero hDenQN0).mp hqn0
        have hqEq0 : q = 0 := caLogM_rat_eq_zero hqNum0
        have hmSl := hm
        fsep_apply [caLog_unaryPre_to_caFullSlot] at hmSl
        obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ :=
          sep_iff.mp (fperm% hmSl : (CaFullSlot resPtr ⋆ _) m)
        have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨st, _, hst, fperm% hmHdr, fun m1 hm1 => ?_⟩
        dsimp only; fsep_apply [caInitAt_to_rat0] at hm1
        dsimp only [CaFullAt] at hm1
        obtain ⟨hst1, hm2⟩ :=
          store_cell64 (m := m1) 2#64 (fperm% hm1 : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
        fsteps_straight; refine ⟨hst1, ?_⟩; dsimp only [Arg.val]
        generalize storeMem m1 i64 (resPtr + 8#64) 2#64 = m2 at hm2 ⊢
        fsteps_straight
        have hm2Sp :
          (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ CaFullAt st resPtr (.special 2) ⋆ R) m2 := by
          obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (fperm% hm2 :
            ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 2#64 ⋆
              BigRat.AtRat st (resPtr + 16#64) 0 ⋆ region (resPtr + 32#64) 112) ⋆
             (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) m2)
          exact fperm% (sep_iff.mpr ⟨mA, mB, hu, hd, caLog_initAt_to_special hA, hB⟩)
        obtain ⟨arF, harF, hExtF, hmF⟩ :=
          caCtxFullAt_retire_any (m := m2) (P := MemDom DR0) har (fperm% hm2Sp)
        exact (hQ 1#64 st arF cs (.special 2) m2 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1
          rfl ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf)
          (fun z hz hG => by
            rw [hqEq0] at hz; dsimp only [caDen] at hz; rw [CReal.ofRat_zero] at hz
            exact absurd (Option.some.inj hz).symm hG)
          (fun ⟨_, h⟩ => by cases h) (fperm% hmF)
      · have hqNumNz : q.num ≠ 0 := fun h0 =>
          hqnNz ((bigInt_denotes_eq_one_iff_zero hDenQN0).mpr h0)
        refine wp_join0 (fun mR => m = mR)
          (fun _ mR hmR => by
            cases hmR
            exact caLog_rat_wp Γ hT hAlloc hZero hIsNeg hBiNeg hLogPos hI hPi hMul hAdd hCopy
              hst har hqNumNz hm hFail (fun st' ar' cs' xr P m' hSt' hwf' hsc' hDen' hm' => by
                obtain ⟨arF, harF, hExtF, hmF⟩ :=
                  caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
                exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
                  (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1
                  rfl hwf' (fun _ => hsc') (fun z hz _ => by
                    dsimp only [caDen] at hz; rw [← Option.some.inj hz]; exact hDen')
                  (fun ⟨_, h⟩ => by cases h) (fperm% hmF)))
          (fun Jrat hJrat => ?_)
        fsteps_straight; refine ⟨qnH, hldQN0, ?_⟩
        fguard_split hqn1 _; rotate_left; · fsteps_straight; exact hJrat m rfl
        fsteps_straight; refine ⟨qdH, hldQD0, ?_⟩
        fguard_split hqd1 _; rotate_left; · fsteps_straight; exact hJrat m rfl
        have hqEq1 : q = 1 :=
          caLogM_rat_eq_one ((bigInt_denotes_eq_three_iff_one hDenQN0).mp hqn1)
            (by have hd1 := (bigInt_denotes_eq_three_iff_one hDenQD0).mp hqd1; omega)
        have hmSl := hm
        fsep_apply [caLog_unaryPre_to_caFullSlot] at hmSl
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar, cs, _, hst, har, fperm% hmSl, fun ar1 m1 har1 hE1 hm1 => ?_⟩
        dsimp only; fsteps_straight
        exact (hQ 1#64 st ar1 cs (.rat 0) m1 (Or.inr rfl) (CaStep.of_arena hst har1 hE1)).1
          rfl trivial (fun _ => caFieldScale_zero hcsWf)
          (fun z hz _ => by
            rw [hqEq1] at hz; dsimp only [caDen] at hz; rw [CReal.ofRat_one] at hz
            have h1pos : (0 : CReal) < 1 := by
              simpa [CReal.ofRat_one, CReal.ofRat_zero] using (cReal_ofRat_lt_iff 0 1).mpr
                (by decide)
            rw [← Option.some.inj hz, caDen, CReal.ofRat_zero,
              hT.caComplexLog_real_pos h1pos, ← CReal.ofRat_one, caLogM_cLog_one hT])
          (fun ⟨_, h⟩ => by cases h) (fperm% hm1)
  have ⟨zx, hDenX⟩ : ∃ zx : CComplex, caDen cs.toRef x = some zx := by
    rcases hPreX with ⟨z, hz⟩ | ⟨tag, hsp⟩
    · exact ⟨z, hz⟩
    · exact absurd hsp (hNotSp tag)
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwf' hsc' hDen' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1
        rfl hwf' (fun _ => hsc')
        (fun z hz _ => by rw [hDenX] at hz; rw [← Option.some.inj hz]; exact hDen')
        (fun ⟨tag, h⟩ => absurd h (hNotSp tag)) (fperm% hmF)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (fperm% hm) (fun ic ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun pic ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun diff ar3 m3 har3 hE3 hm3 => ?_)
  have hStep03 := CaStep.of_arena (cs := cs) hst har3
    (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3))
  have hFailA : Q (0#64, ()) m3 := by
    have s1 := hm3; fsep_apply [caLog_unaryPre_to_caFullSlot] at s1
    exact hFail st ar3 cs _ m3 hStep03 (fperm% s1)
  fguard_ok hFailA => hicNz
  fguard_ok hFailA => hpicNz
  fguard_ok hFailA => hdiffNz
  simp only [show ic ≠ 0#64 from hicNz, show pic ≠ 0#64 from hpicNz,
    show diff ≠ 0#64 from hdiffNz, ↓reduceIte] at hm3
  fsep_apply! [caLogM_reg144_to_slot] at hm3
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, _, hst, har3, fperm% hm3,
    fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
  have hStep0I := CaStep.trans hStep03 hStepI
  dsimp only; refine ⟨fun h1I hwfIc hscIc hDenIc hmI => ?_, fun h0I hmI => ?_⟩
  rotate_left
  · subst h0I; fguard; fsteps_straight
    fsep_apply [caLog_unaryPre_to_caFullSlot] at hmI
    exact hFail stI arI csI _ mI hStep0I (fperm% hmI)
  subst h1I; fguard
  fsep_apply [caLog_unaryPre_mono hStepI.2.1 hStepI.2.2.2.2.1] at hmI
  have hcsIWf : csI.Wf L :=
    (caCtxFullAt_unpack (fperm% hmI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mI)).1
  let InvMid : Mem 64 → Prop := fun mM =>
    ∃ (stM : PoolState) (arM : ArenaState) (csM : CaCtxState) (P : Mem 64 → Prop),
      CaStep st stM ar arM cs csM ∧ csI.Extends csM ∧ stI.Extends stM ∧
      (CaCtxFullAt L ctx stM arM csM ⋆ CaFullSlot diff ⋆ CaFullAt stM ic icE ⋆ CaFullSlot pic ⋆
       CaUnaryPre L stM csM resPtr xPtr x R ⋆ P) mM
  have hOp : ∀ b : Bool, Γ.Has (if b then "ca_add" else "ca_sub")
      (if b then caAddFullSpec else caSubFullSpec) := fun b => by cases b <;> assumption
  refine wp_join0 InvMid (fun _ mSub ⟨stS, arS, csS, PS, hStepS, hExtIS, hPoolIS, hmS⟩ => ?_)
    (fun Jsub hJsub => ?_)
  · refine wp_join0 InvMid (fun _ mAdd ⟨stA, arA, csA, PA, hStepA, hExtIA, hPoolIA, hmA⟩ => ?_)
      (fun Jadd hJadd => ?_)
    · have hRdXA := caLog_unaryPre_to_caReads_full (fperm% hmA :
        (CaCtxFullAt L ctx stA arA csA ⋆ CaUnaryPre L stA csA resPtr xPtr x R ⋆ _) mAdd)
      have hldFiA : loadVal mAdd i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
        cases x with
        | rat _ => exact hRdXA.1
        | nf _ _ => exact hRdXA.1
        | mpolyQ _ _ _ => exact hRdXA.1
        | special tag => exact absurd rfl (hNotSp tag)
      fsteps_straight; refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (fperm% hmA), ?_⟩
      fsteps_straight; refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), hldFiA, ?_⟩
      fsteps_straight
      refine wp_join0 (fun mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (csF : CaCtxState) (PF : Mem 64 → Prop),
          CaStep st stF ar arF cs csF ∧
          (CaCtxFullAt L ctx stF arF csF ⋆ PF ⋆ CaUnaryPre L stF csF resPtr xPtr x R) mF)
        (fun _ mF ⟨stF, arF, csF, PF, hStepF, hmF⟩ => by
          exact caLog_fallback_wp Γ hAlloc hFieldFromExts hLift hCopy hEvalAcb hAcbZ hExtU hSetGen
            hStepF hcsWf hwfX hNotSp hDenX hmF hFail hSucc)
        (fun Jfb hJfb => ?_)
      have hBr := caLog_exp_branch_wp (X := X) (m0 := mAdd) (Jfb := Jfb) Γ hT hCmp hIsOne hAlloc
        hEvalAcb hAcbLog hArbSub hArbPi hArbMulSi hArbDiv hArbUniq hCopy hPi hMul hMulSi hSetZ hAdd
        hStepA (caElemWf_mono_ctx hStepA.2.2.2.2.1 hwfX)
        (caDen_mono_ctx hcsWf hStepA.2.2.2.2.1 hDenX) hNotSp
        (caElemWf_mono_ctx hExtIA hwfIc)
        (by rw [caFieldScale_elem_mono hcsIWf hExtIA hwfIc]; exact hscIc)
        (caDen_mono_ctx hcsIWf hExtIA hDenIc)
        (P0 := CaFullSlot diff ⋆ PA) (fperm% hmA) hFail hSucc
        (fun st' ar' cs' P' m' hSt' hm' => hJfb m' ⟨st', ar', cs', P', hSt', hm'⟩)
      dsimp only [caLogExpCertExpr, caLogExpFinishExpr] at hBr
      exact Eq.mp (congrArg (fun e => wp Γ Q X e mAdd) (by rfl)) hBr
    · exact caLog_check_pm_i_wp Γ hT hPi hMul hDivSi hNeg hOp true hStepS
        (caElemWf_mono_ctx hStepS.2.2.2.2.1 hwfX)
        (caDen_mono_ctx hcsWf hStepS.2.2.2.2.1 hDenX)
        (caElemWf_mono_ctx hExtIS hwfIc)
        (by rw [caFieldScale_elem_mono hcsIWf hExtIS hwfIc]; exact hscIc)
        (caDen_mono_ctx hcsIWf hExtIS hDenIc) (fperm% hmS) hFail hSucc
        (fun st' ar' cs' P' m' hSt' hExt' hPool' hm' =>
          hJadd m' ⟨st', ar', cs', P', hSt', CaCtxState.Extends.trans hExtIS hExt',
            PoolState.Extends.trans hPoolIS hPool', hm'⟩)
  · exact caLog_check_pm_i_wp Γ hT hPi hMul hDivSi hNeg hOp false hStep0I
      (caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfX)
      (caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hDenX)
      hwfIc hscIc hDenIc (P0 := emp) (fperm% hmI) hFail hSucc
      (fun st' ar' cs' P' m' hSt' hExt' hPool' hm' =>
        hJsub m' ⟨st', ar', cs', P', hSt', hExt', hPool', hm'⟩)

#assert_std3 ca_log_wp

end

end LeanQbe.T.Examples.Flint.Proofs
