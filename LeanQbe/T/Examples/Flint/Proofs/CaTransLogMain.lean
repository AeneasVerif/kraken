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
set_option maxRecDepth 2048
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

public section

/-! ## 1. Branch 2 Helper: `x == +i` and `x == -i` Check (`caLog_check_pm_i_wp`) -/

set_option maxHeartbeats 400000 in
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
    (hwfX0 : CaElemWf cs0 x) (hscX0 : caFieldScale cs0 (caElemFieldIdx x) = 1)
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
    (caCtxFullAt_unpack (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ _) m0)).1
  have hOpPre : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆
      CaBinPre L st0 cs0 diff xPtr ic x icE
        (CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆
         CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) m0 :=
    caFullSlot_readable_to_binPre_ctx (by framecalc using hm0)
      (fun mR hR => by
        obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
          (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mR)
        exact CaReadable.mono_mem (by rw [← huU]; exact memSub_union_left hdU)
          (caLog_unaryPre_to_caReadable hU))
      (fun _ hR => Or.inl (caFullAt_to_caReads
        (R := CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) (by framecalc using hR)))
  have hOpSpec := hOp isAdd
  have h2nz : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind
  have h2Int : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
  cases isAdd with
  | true =>
    simp only [↓reduceIte] at hOpSpec ⊢
    refine wp_call_spec hOpSpec ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st0, ar0, cs0, x, icE, _, hStep0.1, hStep0.2.2.1, hwfX0, hwfIc, hOpPre,
      fun rcD stD arD csD diffE mD hrcD hStepD => ?_⟩
    have hStep0D := CaStep.trans hStep0 hStepD
    dsimp only; refine ⟨fun h1D hwfD _ hDenD _ hmD => ?_, fun h0D hmD => ?_⟩
    rotate_left
    · subst h0D; fbranch hbad _hok; · exact absurd rfl hbad
      have hmD1 := sep_mono (P' := CaFullAt stD ic icE) (fun _ h => CaFullAt.mono hStepD.2.1 h)
        (by framecalc using hmD : (CaFullAt st0 ic icE ⋆ _) mD)
      have hmD2 := sep_mono (P' := CaUnaryPre L stD csD resPtr xPtr x R)
        (fun _ h => caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1 h)
        (by framecalc using hmD1 : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mD)
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (by framecalc using hmD2)
    subst h1D; fbranch _hokD hbadD; rotate_left; · exact absurd hbadD (by decide)
    have hDenD' : caDen csD.toRef diffE = some (CComplex.cAdd zx (0, 1)) :=
      hDenD (caFieldCompatible_of_scale_one hscX0 hscIc) _ _ hDenX0 hDenIc trivial
    have hmD1 := sep_mono (P' := CaFullAt stD ic icE) (fun _ h => CaFullAt.mono hStepD.2.1 h)
      (by framecalc using hmD : (CaFullAt st0 ic icE ⋆ _) mD)
    have hmD2 := sep_mono (P' := CaUnaryPre L stD csD resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1 h)
      (by framecalc using hmD1 : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mD)
    have hBackD : Jnext () mD := by
      have hmSl := sep_mono (P' := CaFullSlot diff) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hmD2 : (CaFullAt stD diff diffE ⋆ _) mD)
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (by framecalc using hmSl)
    have hcsDWf : csD.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmD2 : (CaCtxFullAt L ctx stD arD csD ⋆ _) mD)).1
    have hRdD := caFullAt_to_caReads (by framecalc using hmD2 : (CaFullAt stD diff diffE ⋆ _) mD)
    wp_unfold
    cases diffE with
    | special _ => simp [caDen] at hDenD'
    | nf fi _ =>
      obtain ⟨hfiLt, ⟨_, _, hGetF⟩, _⟩ := hwfD
      refine ⟨BitVec.ofNat 64 fi, hRdD.1, ?_⟩
      fbranch hbad _hok
      · exact absurd hbad (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsDWf
          (fun h => by rw [hGetF] at h; cases h) hfiLt)
      · exact hBackD
    | mpolyQ fi _ _ =>
      obtain ⟨_, _, _, _, _, hGetF, _⟩ := hwfD
      have hfiLt : fi < csD.fields.length := by
        cases hlt : decide (fi < csD.fields.length)
        · exfalso; have hge : csD.fields.length ≤ fi := by simp at hlt; omega
          rw [List.getElem?_eq_none hge] at hGetF; cases hGetF
        · simpa using hlt
      refine ⟨BitVec.ofNat 64 fi, hRdD.1, ?_⟩
      fbranch hbad _hok
      · exact absurd hbad (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsDWf
          (fun h => by rw [hGetF] at h; cases h) hfiLt)
      · exact hBackD
    | rat qD =>
      refine ⟨0#64, hRdD.1, ?_⟩
      fbranch _hok0 hbad0; rotate_left; · exact absurd rfl hbad0
      obtain ⟨mQD, hSubQD, qnHD, _, hQDCells, hDenQND0, _⟩ := hRdD.2.2
      have hDenQND : BigInt.Denotes stD qnHD qD.num := by simpa [BigRat.ofRat] using hDenQND0
      refine ⟨qnHD, loadVal_of_memSub hSubQD (loadVal_cell64 (by framecalc using hQDCells)), ?_⟩
      fbranch hqD0 hqDNz; rotate_left; · exact hBackD
      have hzxNegI : zx = (0, -1) := by
        have hnum0 := (bigInt_denotes_eq_one_iff_zero hDenQND).mp hqD0
        have hq0 : qD = 0 := by
          have h1 : qD = (qD.num : Rat) / (qD.den : Rat) := by
            rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          rw [h1, hnum0]; grind
        rw [hq0] at hDenD'; simp only [caDen, CReal.ofRat_zero] at hDenD'
        have hEq := Option.some.inj hDenD'
        apply CComplex.ext
        · have := congrArg Prod.fst hEq; dsimp only [CComplex.cAdd] at this; grind
        · have := congrArg Prod.snd hEq; dsimp only [CComplex.cAdd] at this; grind
      have hmDSl :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
        (by framecalc using hmD2 : (CaUnaryPre L stD csD resPtr xPtr x R ⋆ _) mD)
      refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, arD, csD, _, hStep0D.1, hStep0D.2.2.1, by framecalc using hmDSl,
        fun rcP stP arP csP piE mP hrcP hStepP => ?_⟩
      have hStep0P := CaStep.trans hStep0D hStepP
      dsimp only; refine ⟨fun h1P hwfP hscP hDenP hmP => ?_, fun h0P hmP => ?_⟩
      rotate_left
      · subst h0P; fbranch _hok hbad
        · wp_unfold; exact hFail stP arP csP _ mP hStep0P (by framecalc using hmP)
        · exact absurd rfl hbad
      subst h1P; fbranch hbadP _hokP; · exact absurd hbadP (by decide)
      have hExt0P := CaCtxState.Extends.trans hStepD.2.2.2.2.1 hStepP.2.2.2.2.1
      have hmPIc := sep_mono (P' := CaFullAt stP ic icE) (fun _ h => CaFullAt.mono hStepP.2.1 h)
        (by framecalc using hmP : (CaFullAt stD ic icE ⋆ _) mP)
      have hwfIcP := caElemWf_mono_ctx hExt0P hwfIc
      have hscIcP : caFieldScale csP (caElemFieldIdx icE) = 1 := by
        rw [caFieldScale_elem_mono hcs0Wf hExt0P hwfIc]; exact hscIc
      have hMulPre : (CaCtxFullAt L ctx stP arP csP ⋆ CaBinPre L stP csP pic pic ic piE icE
          (CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)) mP := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmPIc :
          (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP pic piE ⋆
            (CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0))) mP)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
          caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP) hO
            (fun _ hR => caFullAt_to_caReads
              (R := CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)
                (by framecalc using hR))⟩
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stP, arP, csP, piE, icE, _, hStep0P.1, hStep0P.2.2.1, hwfP, hwfIcP, hMulPre,
        fun rcM stM arM csM picM mM hrcM hStepM => ?_⟩
      have hStep0M := CaStep.trans hStep0P hStepM
      dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ hmM => ?_, fun h0M hmM => ?_⟩
      rotate_left
      · subst h0M; fbranch _hok hbad
        · wp_unfold; exact hFail stM arM csM _ mM hStep0M (by framecalc using hmM)
        · exact absurd rfl hbad
      subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
      have hscM' := hscM hscP hscIcP
      have hDenM' : caDen csM.toRef picM = some (0, cPi) := by
        have h1 := (hDenM (caFieldCompatible_of_scale_one hscP hscIcP)).1 _ _
          hDenP (caDen_mono_ctx hcs0Wf hExt0P hDenIc)
        rw [h1]; apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      have hNegPre : (CaCtxFullAt L ctx stM arM csM ⋆ CaUnaryPre L stM csM pic pic picM
          (CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)) mM := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmM :
          (CaCtxFullAt L ctx stM arM csM ⋆ (CaFullAt stM pic picM ⋆
            (CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0))) mM)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caLog_fullAt_to_unaryPre_self hO⟩
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stM, arM, csM, picM, _, hStep0M.1, hStep0M.2.2.1, hwfM, hNegPre,
        fun rcN stN arN csN picN mN hrcN hStepN => ?_⟩
      have hStep0N := CaStep.trans hStep0M hStepN
      dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hmN => ?_, fun h0N hmN => ?_⟩
      rotate_left
      · subst h0N; fbranch _hok hbad
        · wp_unfold; exact hFail stN arN csN _ mN hStep0N (by framecalc using hmN)
        · exact absurd rfl hbad
      subst h1N; fbranch hbadN _hokN; · exact absurd hbadN (by decide)
      have hscN' := hscN hscM'
      have hDenN' : caDen csN.toRef picN = some (0, -cPi) := by
        rw [hDenN _ hDenM' trivial]; apply congrArg some
        apply CComplex.ext <;> dsimp only [caCNeg] <;> grind
      wp_unfold
      have hDivPre : (CaCtxFullAt L ctx stN arN csN ⋆ CaUnaryPre L stN csN resPtr pic picN
          (CaFullAt stN pic picN ⋆ CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ R ⋆ P0))
            mN :=
        caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmN)
          (fun _ hR => Or.inl (caFullAt_to_caReads
            (R := CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ R ⋆ P0)
              (by framecalc using hR)))
      refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stN, arN, csN, picN, _, hStep0N.1, hStep0N.2.2.1, hwfN, by rw [h2Int]; decide,
        hDivPre, fun rcV stV arV csV xrV mV hrcV hStepV => ?_⟩
      have hStep0V := CaStep.trans hStep0N hStepV
      dsimp only; refine ⟨fun h1V hwfV hscV hDenV _ hmV => ?_, fun h0V hmV => ?_⟩
      · subst h1V; wp_unfold
        refine hSucc stV arV csV xrV _ mV hStep0V hwfV (hscV hscN') ?_ (by framecalc using hmV)
        rw [hDenV _ hDenN' (fun h => absurd h (by rw [h2Int]; decide)), h2Int,
          show ((2 : Int) : Rat) = 2 from rfl, hzxNegI, hT.caComplexLog_neg_i]
        apply congrArg some; rw [cComplex_cDiv_eq_iff h2nz]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      · subst h0V; wp_unfold; exact hFail stV arV csV _ mV hStep0V (by framecalc using hmV)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOpSpec ⊢
    refine wp_call_spec hOpSpec ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st0, ar0, cs0, x, icE, _, hStep0.1, hStep0.2.2.1, hwfX0, hwfIc, hOpPre,
      fun rcD stD arD csD diffE mD hrcD hStepD => ?_⟩
    have hStep0D := CaStep.trans hStep0 hStepD
    dsimp only; refine ⟨fun h1D hwfD _ hDenD _ hmD => ?_, fun h0D hmD => ?_⟩
    rotate_left
    · subst h0D; fbranch hbad _hok; · exact absurd rfl hbad
      have hmD1 := sep_mono (P' := CaFullAt stD ic icE) (fun _ h => CaFullAt.mono hStepD.2.1 h)
        (by framecalc using hmD : (CaFullAt st0 ic icE ⋆ _) mD)
      have hmD2 := sep_mono (P' := CaUnaryPre L stD csD resPtr xPtr x R)
        (fun _ h => caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1 h)
        (by framecalc using hmD1 : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mD)
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (by framecalc using hmD2)
    subst h1D; fbranch _hokD hbadD; rotate_left; · exact absurd hbadD (by decide)
    have hDenD' : caDen csD.toRef diffE = some (CComplex.cSub zx (0, 1)) :=
      hDenD (caFieldCompatible_of_scale_one hscX0 hscIc) _ _ hDenX0 hDenIc trivial
    have hmD1 := sep_mono (P' := CaFullAt stD ic icE) (fun _ h => CaFullAt.mono hStepD.2.1 h)
      (by framecalc using hmD : (CaFullAt st0 ic icE ⋆ _) mD)
    have hmD2 := sep_mono (P' := CaUnaryPre L stD csD resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1 h)
      (by framecalc using hmD1 : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mD)
    have hBackD : Jnext () mD := by
      have hmSl := sep_mono (P' := CaFullSlot diff) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hmD2 : (CaFullAt stD diff diffE ⋆ _) mD)
      exact hJnext stD arD csD P0 mD hStep0D hStepD.2.2.2.2.1 hStepD.2.1 (by framecalc using hmSl)
    have hcsDWf : csD.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmD2 : (CaCtxFullAt L ctx stD arD csD ⋆ _) mD)).1
    have hRdD := caFullAt_to_caReads (by framecalc using hmD2 : (CaFullAt stD diff diffE ⋆ _) mD)
    wp_unfold
    cases diffE with
    | special _ => simp [caDen] at hDenD'
    | nf fi _ =>
      obtain ⟨hfiLt, ⟨_, _, hGetF⟩, _⟩ := hwfD
      refine ⟨BitVec.ofNat 64 fi, hRdD.1, ?_⟩
      fbranch hbad _hok
      · exact absurd hbad (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsDWf
          (fun h => by rw [hGetF] at h; cases h) hfiLt)
      · exact hBackD
    | mpolyQ fi _ _ =>
      obtain ⟨_, _, _, _, _, hGetF, _⟩ := hwfD
      have hfiLt : fi < csD.fields.length := by
        cases hlt : decide (fi < csD.fields.length)
        · exfalso; have hge : csD.fields.length ≤ fi := by simp at hlt; omega
          rw [List.getElem?_eq_none hge] at hGetF; cases hGetF
        · simpa using hlt
      refine ⟨BitVec.ofNat 64 fi, hRdD.1, ?_⟩
      fbranch hbad _hok
      · exact absurd hbad (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsDWf
          (fun h => by rw [hGetF] at h; cases h) hfiLt)
      · exact hBackD
    | rat qD =>
      refine ⟨0#64, hRdD.1, ?_⟩
      fbranch _hok0 hbad0; rotate_left; · exact absurd rfl hbad0
      obtain ⟨mQD, hSubQD, qnHD, _, hQDCells, hDenQND0, _⟩ := hRdD.2.2
      have hDenQND : BigInt.Denotes stD qnHD qD.num := by simpa [BigRat.ofRat] using hDenQND0
      refine ⟨qnHD, loadVal_of_memSub hSubQD (loadVal_cell64 (by framecalc using hQDCells)), ?_⟩
      fbranch hqD0 hqDNz; rotate_left; · exact hBackD
      have hzxPosI : zx = (0, 1) := by
        have hnum0 := (bigInt_denotes_eq_one_iff_zero hDenQND).mp hqD0
        have hq0 : qD = 0 := by
          have h1 : qD = (qD.num : Rat) / (qD.den : Rat) := by
            rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          rw [h1, hnum0]; grind
        rw [hq0] at hDenD'; simp only [caDen, CReal.ofRat_zero] at hDenD'
        have hEq := Option.some.inj hDenD'
        apply CComplex.ext
        · have := congrArg Prod.fst hEq; dsimp only [CComplex.cSub] at this; grind
        · have := congrArg Prod.snd hEq; dsimp only [CComplex.cSub] at this; grind
      have hmDSl :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
        (by framecalc using hmD2 : (CaUnaryPre L stD csD resPtr xPtr x R ⋆ _) mD)
      refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, arD, csD, _, hStep0D.1, hStep0D.2.2.1, by framecalc using hmDSl,
        fun rcP stP arP csP piE mP hrcP hStepP => ?_⟩
      have hStep0P := CaStep.trans hStep0D hStepP
      dsimp only; refine ⟨fun h1P hwfP hscP hDenP hmP => ?_, fun h0P hmP => ?_⟩
      rotate_left
      · subst h0P; fbranch _hok hbad
        · wp_unfold; exact hFail stP arP csP _ mP hStep0P (by framecalc using hmP)
        · exact absurd rfl hbad
      subst h1P; fbranch hbadP _hokP; · exact absurd hbadP (by decide)
      have hExt0P := CaCtxState.Extends.trans hStepD.2.2.2.2.1 hStepP.2.2.2.2.1
      have hmPIc := sep_mono (P' := CaFullAt stP ic icE) (fun _ h => CaFullAt.mono hStepP.2.1 h)
        (by framecalc using hmP : (CaFullAt stD ic icE ⋆ _) mP)
      have hwfIcP := caElemWf_mono_ctx hExt0P hwfIc
      have hscIcP : caFieldScale csP (caElemFieldIdx icE) = 1 := by
        rw [caFieldScale_elem_mono hcs0Wf hExt0P hwfIc]; exact hscIc
      have hMulPre : (CaCtxFullAt L ctx stP arP csP ⋆ CaBinPre L stP csP pic pic ic piE icE
          (CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)) mP := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmPIc :
          (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP pic piE ⋆
            (CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0))) mP)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
          caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP) hO
            (fun _ hR => caFullAt_to_caReads
              (R := CaFullAt stD diff (.rat qD) ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)
                (by framecalc using hR))⟩
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stP, arP, csP, piE, icE, _, hStep0P.1, hStep0P.2.2.1, hwfP, hwfIcP, hMulPre,
        fun rcM stM arM csM picM mM hrcM hStepM => ?_⟩
      have hStep0M := CaStep.trans hStep0P hStepM
      dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ hmM => ?_, fun h0M hmM => ?_⟩
      rotate_left
      · subst h0M; fbranch _hok hbad
        · wp_unfold; exact hFail stM arM csM _ mM hStep0M (by framecalc using hmM)
        · exact absurd rfl hbad
      subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
      have hscM' := hscM hscP hscIcP
      have hDenM' : caDen csM.toRef picM = some (0, cPi) := by
        have h1 := (hDenM (caFieldCompatible_of_scale_one hscP hscIcP)).1 _ _
          hDenP (caDen_mono_ctx hcs0Wf hExt0P hDenIc)
        rw [h1]; apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      wp_unfold
      have hDivPre : (CaCtxFullAt L ctx stM arM csM ⋆ CaUnaryPre L stM csM resPtr pic picM
          (CaFullAt stM pic picM ⋆ CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ R ⋆ P0))
            mM :=
        caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmM)
          (fun _ hR => Or.inl (caFullAt_to_caReads
            (R := CaFullAt stP ic icE ⋆ CaFullAt stD diff (.rat qD) ⋆ R ⋆ P0)
              (by framecalc using hR)))
      refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stM, arM, csM, picM, _, hStep0M.1, hStep0M.2.2.1, hwfM, by rw [h2Int]; decide,
        hDivPre, fun rcV stV arV csV xrV mV hrcV hStepV => ?_⟩
      have hStep0V := CaStep.trans hStep0M hStepV
      dsimp only; refine ⟨fun h1V hwfV hscV hDenV _ hmV => ?_, fun h0V hmV => ?_⟩
      · subst h1V; wp_unfold
        refine hSucc stV arV csV xrV _ mV hStep0V hwfV (hscV hscM') ?_ (by framecalc using hmV)
        rw [hDenV _ hDenM' (fun h => absurd h (by rw [h2Int]; decide)), h2Int,
          show ((2 : Int) : Rat) = 2 from rfl, hzxPosI, hT.caComplexLog_i]
        apply congrArg some; rw [cComplex_cDiv_eq_iff h2nz]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      · subst h0V; wp_unfold; exact hFail stV arV csV _ mV hStep0V (by framecalc using hmV)

/-! ## 2. Main Theorem: `ca_log_wp` (Fn 50) -/

set_option maxHeartbeats 600000 in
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
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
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
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, ⟨hscX, hPreX⟩, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_log, ca_log_body]
  wp_unfold
  have hRdX0 := caLog_unaryPre_to_caReads_full (m := m) (P := emp) (by framecalc using hm)
  -- Branch 0: `if (x->special != CA_SPECIAL_NONE)`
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
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
        omega
      exact ⟨BitVec.ofNat 64 tag, hRdX0.2.1, ⟨fun h => absurd h hNz, fun h => absurd rfl (h tag)⟩⟩
  obtain ⟨spX, hldSp, hSpIff⟩ := hldSpX
  refine ⟨spX, hldSp, ?_⟩
  fbranch hSpNz hSp0
  · have hmSl := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m)
    obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ := sep_iff.mp
      (by framecalc using hmSl : (CaFullSlot resPtr ⋆ _) m)
    have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hst, by framecalc using hmHdr, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    have hm1Rat := sep_mono (P' := CaFullAt st resPtr (.rat 0)) (fun _ h => caInitAt_to_rat0 h)
      (by framecalc using hm1 : (CaInitAt st resPtr ⋆ _) m1)
    dsimp only [CaFullAt] at hm1Rat
    obtain ⟨hst1, hm2⟩ := store_cell64 (m := m1) 1#64
      (by framecalc using hm1Rat : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
    refine ⟨hst1, ?_⟩; generalize storeMem m1 i64 (resPtr + 8#64) 1#64 = m2 at hm2 ⊢
    have hm2Sp :
      (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ CaFullAt st resPtr (.special 1) ⋆ R) m2 := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm2 :
        ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 1#64 ⋆
          BigRat.AtRat st (resPtr + 16#64) 0 ⋆ region (resPtr + 32#64) 112) ⋆
         (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) m2)
      have ht := sep_iff.mpr ⟨mA, mB, hu, hd, caLog_initAt_to_special hA, hB⟩
      framecalc using ht
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m2) (P := MemDom DR0) har (by framecalc using hm2Sp)
    have hIsSp : ∃ tag, x = .special tag := by
      cases x with
      | special tag => exact ⟨tag, rfl⟩
      | rat _ | nf _ _ | mpolyQ _ _ _ => exact absurd (hSpIff.mpr (fun _ h => by cases h)) hSpNz
    obtain ⟨tag, hEqSp⟩ := hIsSp; subst hEqSp
    exact (hQ 1#64 st arF cs (.special 1) m2 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1
      rfl ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf)
      (fun _ h => by simp [caDen] at h) (fun _ => ⟨1, rfl⟩) (by framecalc using hmF)
  have hNotSp : ∀ tag, x ≠ .special tag := hSpIff.mp hSp0
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
    cases x with
    | rat _ => exact hRdX0.1
    | nf _ _ => exact hRdX0.1
    | mpolyQ _ _ _ => exact hRdX0.1
    | special tag => exact absurd rfl (hNotSp tag)
  refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), hldFi, ?_⟩
  fbranch hFi0 hFiNz
  · -- Branch 1: `x = .rat q`
    cases x with
    | special tag => exact absurd rfl (hNotSp tag)
    | nf fi _ =>
      obtain ⟨hfiLt, ⟨_, _, hGetF⟩, _⟩ := hwfX
      exact absurd hFi0 (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsWf
        (fun h => by dsimp only [caElemFieldIdx] at h; rw [hGetF] at h; cases h) hfiLt)
    | mpolyQ fi _ _ =>
      obtain ⟨_, _, _, _, _, hGetF, _⟩ := hwfX
      have hfiLt : fi < cs.fields.length := by
        cases hlt : decide (fi < cs.fields.length)
        · exfalso; have hge : cs.fields.length ≤ fi := by simp at hlt; omega
          rw [List.getElem?_eq_none hge] at hGetF; cases hGetF
        · simpa using hlt
      exact absurd hFi0 (caLog_fieldIdx_ne_zero_of_nf_mpoly hcsWf
        (fun h => by dsimp only [caElemFieldIdx] at h; rw [hGetF] at h; cases h) hfiLt)
    | rat q =>
      obtain ⟨mQ0, hSubQ0, qnH, qdH, hQCells0, hDenQN0', hDenQD0'⟩ := hRdX0.2.2
      have hDenQN0 : BigInt.Denotes st qnH q.num := by simpa [BigRat.ofRat] using hDenQN0'
      have hDenQD0 : BigInt.Denotes st qdH (q.den : Int) := by simpa [BigRat.ofRat] using hDenQD0'
      have hldQN0 : loadVal m i64 (xPtr + 16#64) = some qnH :=
        loadVal_of_memSub hSubQ0 (loadVal_cell64 (by framecalc using hQCells0))
      have hldQD0 : loadVal m i64 (xPtr + 24#64) = some qdH := by
        have hv := loadVal_of_memSub hSubQ0 (loadVal_cell64 (by framecalc using hQCells0 :
          (cell64 (xPtr + 16#64 + 8#64) qdH ⋆ _) mQ0))
        rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at hv
      refine ⟨qnH, hldQN0, ?_⟩
      fbranch hqn0 hqnNz
      · have hqNum0 : q.num = 0 := (bigInt_denotes_eq_one_iff_zero hDenQN0).mp hqn0
        have hqEq0 : q = 0 := by
          have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          rw [h1, hqNum0]; grind
        have hmSl := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caLog_unaryPre_to_caFullSlot h)
          (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) m)
        obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ := sep_iff.mp
          (by framecalc using hmSl : (CaFullSlot resPtr ⋆ _) m)
        have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨st, _, hst, by framecalc using hmHdr, fun m1 hm1 => ?_⟩
        dsimp only; wp_unfold
        have hm1Rat := sep_mono (P' := CaFullAt st resPtr (.rat 0)) (fun _ h => caInitAt_to_rat0 h)
          (by framecalc using hm1 : (CaInitAt st resPtr ⋆ _) m1)
        dsimp only [CaFullAt] at hm1Rat
        obtain ⟨hst1, hm2⟩ := store_cell64 (m := m1) 2#64
          (by framecalc using hm1Rat : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
        refine ⟨hst1, ?_⟩; generalize storeMem m1 i64 (resPtr + 8#64) 2#64 = m2 at hm2 ⊢
        have hm2Sp :
          (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ CaFullAt st resPtr (.special 2) ⋆ R) m2 := by
          obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm2 :
            ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 2#64 ⋆
              BigRat.AtRat st (resPtr + 16#64) 0 ⋆ region (resPtr + 32#64) 112) ⋆
             (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) m2)
          have ht := sep_iff.mpr ⟨mA, mB, hu, hd, caLog_initAt_to_special hA, hB⟩
          framecalc using ht
        obtain ⟨arF, harF, hExtF, hmF⟩ :=
          caCtxFullAt_retire_any (m := m2) (P := MemDom DR0) har (by framecalc using hm2Sp)
        exact (hQ 1#64 st arF cs (.special 2) m2 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1
          rfl ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf)
          (fun z hz hG => by
            rw [hqEq0] at hz; simp only [caDen, CReal.ofRat_zero] at hz
            exact absurd (Option.some.inj hz).symm hG.1)
          (fun ⟨_, h⟩ => by cases h) (by framecalc using hmF)
      · have hqNumNz : q.num ≠ 0 := fun h0 =>
          hqnNz ((bigInt_denotes_eq_one_iff_zero hDenQN0).mpr h0)
        refine wp_join0 (fun mR => m = mR)
          (fun _ mR hmR => by
            cases hmR; wp_unfold
            exact caLog_rat_wp Γ hT hAlloc hZero hIsNeg hBiNeg hLogPos hI hPi hMul hAdd hCopy
              hst har hqNumNz hm hFail (fun st' ar' cs' xr P m' hSt' hwf' hsc' hDen' hm' => by
                obtain ⟨arF, harF, hExtF, hmF⟩ :=
                  caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
                exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
                  (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1
                  rfl hwf' (fun _ => hsc') (fun z hz _ => by
                    simp only [caDen] at hz; rw [← Option.some.inj hz]; exact hDen')
                  (fun ⟨_, h⟩ => by cases h) (by framecalc using hmF)))
          (fun Jrat hJrat => ?_)
        wp_unfold; refine ⟨qnH, hldQN0, ?_⟩
        fbranch hqn1 hqnNe1; rotate_left; · exact hJrat m rfl
        refine ⟨qdH, hldQD0, ?_⟩
        fbranch hqd1 hqdNe1; rotate_left; · exact hJrat m rfl
        have hqEq1 : q = 1 := by
          have hn1 := (bigInt_denotes_eq_three_iff_one hDenQN0).mp hqn1
          have hd1 := (bigInt_denotes_eq_three_iff_one hDenQD0).mp hqd1
          have hd1' : q.den = 1 := by omega
          have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          rw [h1, hn1, hd1']; grind
        have hmSl := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caLog_unaryPre_to_caFullSlot h)
          (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) m)
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar, cs, _, hst, har, by framecalc using hmSl, fun ar1 m1 har1 hE1 hm1 => ?_⟩
        dsimp only; wp_unfold
        exact (hQ 1#64 st ar1 cs (.rat 0) m1 (Or.inr rfl) (CaStep.of_arena hst har1 hE1)).1
          rfl trivial (fun _ => caFieldScale_zero hcsWf)
          (fun z hz _ => by
            rw [hqEq1] at hz; simp only [caDen, CReal.ofRat_one] at hz
            have h1pos : (0 : CReal) < 1 := by
              simpa [CReal.ofRat_one, CReal.ofRat_zero] using (cReal_ofRat_lt_iff 0 1).mpr
                (by decide)
            rw [← Option.some.inj hz, caDen, CReal.ofRat_zero,
              hT.caComplexLog_real_pos h1pos, ← CReal.ofRat_one]
            have h1 : cLog (CReal.ofRat 1) = 0 := by
              have h0 := hT.cLog_mul_pos ((cReal_ofRat_lt_iff 0 1).mpr (by decide))
                ((cReal_ofRat_lt_iff 0 1).mpr (by decide))
              rw [← CReal.ofRat_mul, show (1 : Rat) * 1 = 1 by grind] at h0; grind
            rw [h1])
          (fun ⟨_, h⟩ => by cases h) (by framecalc using hm1)
  -- Non-rational, non-special: extract `zx`, alloc `ic, pic, diff`, `ca_i`, `±i`, `exp(y)`,
  -- fallback!
  have hNotRat : ∀ q, x ≠ .rat q := fun q hq => by subst hq; exact hFiNz rfl
  have ⟨zx, hDenX, hNzX⟩ : ∃ zx : CComplex, caDen cs.toRef x = some zx ∧
      (cs.LogNonzero → zx ≠ (0, 0)) := by
    rcases hPreX with ⟨z, hz, hnz⟩ | ⟨tag, hsp⟩ | hr0
    · exact ⟨z, hz, hnz⟩
    · exact absurd hsp (hNotSp tag)
    · exact absurd hr0 (hNotRat 0)
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwf' hsc' hDen' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1
        rfl hwf' (fun _ => hsc')
        (fun z hz _ => by rw [hDenX] at hz; rw [← Option.some.inj hz]; exact hDen')
        (fun ⟨tag, h⟩ => absurd h (hNotSp tag)) (by framecalc using hmF)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun ic ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun pic ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun diff ar3 m3 har3 hE3 hm3 => ?_)
  have hStep03 := CaStep.of_arena (cs := cs) hst har3
    (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3))
  have hFailA : Q (0#64, ()) m3 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hm3 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m3)
    exact hFail st ar3 cs _ m3 hStep03 (by framecalc using s1)
  wp_unfold
  fbranch hic0 hicNz; · exact hFailA
  fbranch hpic0 hpicNz; · exact hFailA
  fbranch hdiff0 hdiffNz; · exact hFailA
  simp only [show ic ≠ 0#64 from hicNz, show pic ≠ 0#64 from hpicNz,
    show diff ≠ 0#64 from hdiffNz, ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot ic ⋆ CaFullSlot pic ⋆ CaFullSlot diff ⋆
      CaUnaryPre L st cs resPtr xPtr x R) m3 := by
    have s1 := sep_mono (P' := CaFullSlot ic) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm3 : (region ic 144 ⋆ _) m3)
    have s2 := sep_mono (P' := CaFullSlot pic) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s1 : (region pic 144 ⋆ _) m3)
    have s3 := sep_mono (P' := CaFullSlot diff) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s2 : (region diff 144 ⋆ _) m3)
    framecalc using s3
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, _, hst, har3, by framecalc using hm3Sl,
    fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
  have hStep0I := CaStep.trans hStep03 hStepI
  dsimp only; refine ⟨fun h1I hwfIc hscIc hDenIc hmI => ?_, fun h0I hmI => ?_⟩
  rotate_left
  · subst h0I; fbranch _hok hbad
    · wp_unfold
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
        (by framecalc using hmI : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) mI)
      exact hFail stI arI csI _ mI hStep0I (by framecalc using s1)
    · exact absurd rfl hbad
  subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
  have hmIU := sep_mono (P' := CaUnaryPre L stI csI resPtr xPtr x R)
    (fun _ h => caLog_unaryPre_mono hStepI.2.1 hStepI.2.2.2.2.1 h)
    (by framecalc using hmI : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) mI)
  have hcsIWf : csI.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmIU : (CaCtxFullAt L ctx stI arI csI ⋆ _) mI)).1
  let InvMid : Mem 64 → Prop := fun mM =>
    ∃ (stM : PoolState) (arM : ArenaState) (csM : CaCtxState) (P : Mem 64 → Prop),
      CaStep st stM ar arM cs csM ∧ csI.Extends csM ∧ stI.Extends stM ∧
      (CaCtxFullAt L ctx stM arM csM ⋆ CaFullSlot diff ⋆ CaFullAt stM ic icE ⋆ CaFullSlot pic ⋆
       CaUnaryPre L stM csM resPtr xPtr x R ⋆ P) mM
  have hOp : ∀ b : Bool, Γ.Has (if b then "ca_add" else "ca_sub")
      (if b then caAddFullSpec else caSubFullSpec) := fun b => by cases b <;> assumption
  refine wp_join0 InvMid (fun _ mSub ⟨stS, arS, csS, PS, hStepS, hExtIS, hPoolIS, hmS⟩ => ?_)
    (fun Jsub hJsub => ?_)
  · wp_unfold
    refine wp_join0 InvMid (fun _ mAdd ⟨stA, arA, csA, PA, hStepA, hExtIA, hPoolIA, hmA⟩ => ?_)
      (fun Jadd hJadd => ?_)
    · wp_unfold
      have hRdXA := caLog_unaryPre_to_caReads_full (by framecalc using hmA :
        (CaCtxFullAt L ctx stA arA csA ⋆ CaUnaryPre L stA csA resPtr xPtr x R ⋆ _) mAdd)
      have hldFiA : loadVal mAdd i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
        cases x with
        | rat _ => exact hRdXA.1
        | nf _ _ => exact hRdXA.1
        | mpolyQ _ _ _ => exact hRdXA.1
        | special tag => exact absurd rfl (hNotSp tag)
      refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hmA),
        BitVec.ofNat 64 (caElemFieldIdx x), hldFiA, ?_⟩
      refine wp_join0 (fun mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (csF : CaCtxState) (PF : Mem 64 → Prop),
          CaStep st stF ar arF cs csF ∧
          (CaCtxFullAt L ctx stF arF csF ⋆ PF ⋆ CaUnaryPre L stF csF resPtr xPtr x R) mF)
        (fun _ mF ⟨stF, arF, csF, PF, hStepF, hmF⟩ => by
          wp_unfold
          refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepF.2.2.1 rfl 8#64 rfl (by decide)
            (by framecalc using hmF) (fun eslot arE mE harE hEE hmE => ?_)
          have hStepFE := CaStep.trans hStepF (CaStep.of_arena hStepF.1 harE hEE)
          wp_unfold; fbranch hes0 hesNz
          · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caLog_unaryPre_to_caFullSlot h)
              (by framecalc using hmE : (CaUnaryPre L stF csF resPtr xPtr x R ⋆ _) mE)
            exact hFail stF arE csF _ mE hStepFE (by framecalc using s1)
          simp only [show eslot ≠ 0#64 from hesNz, ↓reduceIte] at hmE
          obtain ⟨wE0, hmE1⟩ : ∃ w : BitVec 64, (CaCtxFullAt L ctx stF arE csF ⋆
              cell64 eslot w ⋆ CaUnaryPre L stF csF resPtr xPtr x R ⋆ PF) mE := by
            obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hmE :
              (region eslot 8 ⋆ (CaCtxFullAt L ctx stF arE csF ⋆
                CaUnaryPre L stF csF resPtr xPtr x R ⋆ PF)) mE)
            obtain ⟨w, hw⟩ := region8_to_cell64 hA
            have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hw, hB⟩
            exact ⟨w, by framecalc using ht⟩
          have hExtPre : (CaCtxFullAt L ctx stF arE csF ⋆ cell64 eslot wE0 ⋆
              CaReadPre L stF csF xPtr x (CaUnaryPre L stF csF resPtr xPtr x R ⋆ PF)) mE := by
            obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hmE1 :
              ((CaCtxFullAt L ctx stF arE csF ⋆ cell64 eslot wE0) ⋆
                (CaUnaryPre L stF csF resPtr xPtr x R ⋆ PF)) mE)
            have hRd : CaReadable L stF csF mO xPtr x := by
              obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp hO
              exact CaReadable.mono_mem (by rw [← huU]; exact memSub_union_left hdU)
                (caLog_unaryPre_to_caReadable hU)
            have ht : ((CaCtxFullAt L ctx stF arE csF ⋆ cell64 eslot wE0) ⋆
                CaReadPre L stF csF xPtr x (CaUnaryPre L stF csF resPtr xPtr x R ⋆ PF)) mE :=
              sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, ⟨hRd, hO⟩⟩
            framecalc using ht
          refine wp_call_spec hExtU ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stF, arE, csF, wE0, x, zx, _, hStepFE.1, harE, Or.inr (Or.inl rfl),
            caElemWf_mono_ctx hStepF.2.2.2.2.1 hwfX,
            by rw [caFieldScale_elem_mono hcsWf hStepF.2.2.2.2.1 hwfX]; exact hscX,
            caDen_mono_ctx hcsWf hStepF.2.2.2.2.1 hDenX, hExtPre,
            fun rcU arU csU eIdx mU hrcU harU hExtAU hExtCU hCQU hLNU => ?_⟩
          have hStepU : CaStep st stF ar arU cs csU :=
            ⟨hStepFE.1, hStepFE.2.1, harU, ArenaState.Extends.trans hStepFE.2.2.2.1 hExtAU,
             CaCtxState.Extends.trans hStepFE.2.2.2.2.1 hExtCU,
             fun hCQ => hCQU (hStepFE.2.2.2.2.2.1 hCQ),
             fun hLN => hLNU (hStepFE.2.2.2.2.2.2 hLN) (fun _ => hNzX hLN)⟩
          dsimp only; refine ⟨fun h1U ⟨eEnt, hGetE, hKindE⟩ hmU => ?_, fun h0U hmU => ?_⟩
          · subst h1U; fbranch hbadU _hokU; · exact absurd hbadU (by decide)
            wp_unfold
            refine ⟨BitVec.ofNat 64 eIdx, loadVal_cell64 (by framecalc using hmU), ?_⟩
            have hmUSl := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caLog_unaryPre_to_caFullSlot h)
              (by framecalc using hmU : (CaUnaryPre L stF csF resPtr xPtr x R ⋆ _) mU)
            refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stF, arU, csU, _, hStepU.1, harU, by framecalc using hmUSl,
              fun rcG stG arG csG xrG mG hrcG hStepG hExtsG => ?_⟩
            have hStepUG := CaStep.trans hStepU hStepG
            dsimp only; refine ⟨fun h1G hwfG hscG hDenG hmG => ?_, fun h0G hmG => ?_⟩
            · subst h1G; wp_unfold
              have hcsUWf : csU.Wf L :=
                (caCtxFullAt_unpack (by framecalc using hmU :
                  (CaCtxFullAt L ctx stF arU csU ⋆ _) mU)).1
              have heIdxLt : eIdx < csU.exts.length := by
                cases hlt : decide (eIdx < csU.exts.length)
                · exfalso; have hge : csU.exts.length ≤ eIdx := by simp at hlt; omega
                  rw [List.getElem?_eq_none hge] at hGetE; cases hGetE
                · simpa using hlt
              have heIdxNat : (BitVec.ofNat 64 eIdx).toNat = eIdx := by
                have h1 := hcsUWf.1.2.2.2.2.1; have h2 := hcsUWf.2.1
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine hSucc stG arG csG xrG _ mG hStepUG hwfG hscG ?_ (by framecalc using hmG)
              rw [hDenG eEnt (by rw [hExtsG, heIdxNat]; exact hGetE), hKindE]
              have heq44 : (4 : BitVec 64) = 4#64 := rfl
              have hne43 : ¬ ((4#64 : BitVec 64) = 3#64) := by decide
              simp only [heq44, hne43, ↓reduceIte, CaExtKind.denote]
            · subst h0G; wp_unfold; exact hFail stG arG csG _ mG hStepUG (by framecalc using hmG)
          · subst h0U; fbranch _hokU hbadU
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ h => caLog_unaryPre_to_caFullSlot h)
                (by framecalc using hmU : (CaUnaryPre L stF csF resPtr xPtr x R ⋆ _) mU)
              exact hFail stF arU csU _ mU hStepU (by framecalc using s1)
            · exact absurd rfl hbadU)
        (fun Jfb hJfb => ?_)
      have hBr := caLog_exp_branch_wp (X := X) (m0 := mAdd) (Jfb := Jfb) Γ hT hCmp hIsOne hAlloc
        hEvalAcb hAcbLog hArbSub hArbPi hArbMulSi hArbDiv hArbUniq hCopy hPi hMul hMulSi hSetZ hAdd
        hStepA (caElemWf_mono_ctx hStepA.2.2.2.2.1 hwfX)
        (by rw [caFieldScale_elem_mono hcsWf hStepA.2.2.2.2.1 hwfX]; exact hscX)
        (caDen_mono_ctx hcsWf hStepA.2.2.2.2.1 hDenX) hNotSp
        (caElemWf_mono_ctx hExtIA hwfIc)
        (by rw [caFieldScale_elem_mono hcsIWf hExtIA hwfIc]; exact hscIc)
        (caDen_mono_ctx hcsIWf hExtIA hDenIc)
        (P0 := CaFullSlot diff ⋆ PA) (by framecalc using hmA) hFail hSucc
        (fun st' ar' cs' P' m' hSt' hm' => hJfb m' ⟨st', ar', cs', P', hSt', hm'⟩)
      dsimp only [caLogExpCertExpr, caLogExpFinishExpr] at hBr
      exact Eq.mp (congrArg (fun e => wp Γ Q X e mAdd) (by rfl)) hBr
    · exact caLog_check_pm_i_wp Γ hT hPi hMul hDivSi hNeg hOp true hStepS
        (caElemWf_mono_ctx hStepS.2.2.2.2.1 hwfX)
        (by rw [caFieldScale_elem_mono hcsWf hStepS.2.2.2.2.1 hwfX]; exact hscX)
        (caDen_mono_ctx hcsWf hStepS.2.2.2.2.1 hDenX)
        (caElemWf_mono_ctx hExtIS hwfIc)
        (by rw [caFieldScale_elem_mono hcsIWf hExtIS hwfIc]; exact hscIc)
        (caDen_mono_ctx hcsIWf hExtIS hDenIc) (by framecalc using hmS) hFail hSucc
        (fun st' ar' cs' P' m' hSt' hExt' hPool' hm' =>
          hJadd m' ⟨st', ar', cs', P', hSt', CaCtxState.Extends.trans hExtIS hExt',
            PoolState.Extends.trans hPoolIS hPool', hm'⟩)
  · exact caLog_check_pm_i_wp Γ hT hPi hMul hDivSi hNeg hOp false hStep0I
      (caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfX)
      (by rw [caFieldScale_elem_mono hcsWf hStepI.2.2.2.2.1 hwfX]; exact hscX)
      (caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hDenX)
      hwfIc hscIc hDenIc (P0 := emp) (by framecalc using hmIU) hFail hSucc
      (fun st' ar' cs' P' m' hSt' hExt' hPool' hm' =>
        hJsub m' ⟨st', ar', cs', P', hSt', hExt', hPool', hm'⟩)

#assert_std3 ca_log_wp

end

end LeanQbe.T.Examples.Flint.Proofs
