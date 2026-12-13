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
      hDenD _ _ hDenX0 hDenIc trivial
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
      dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
      rotate_left
      · subst h0M; fbranch _hok hbad
        · wp_unfold; exact hFail stM arM csM _ mM hStep0M (by framecalc using hmM)
        · exact absurd rfl hbad
      subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
      have hscM' := hscM hscP hscIcP
      have hDenM' : caDen csM.toRef picM = some (0, cPi) := by
        have h1 := hDenM _ _ hDenP (caDen_mono_ctx hcs0Wf hExt0P hDenIc)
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
      hDenD _ _ hDenX0 hDenIc trivial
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
      dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
      rotate_left
      · subst h0M; fbranch _hok hbad
        · wp_unfold; exact hFail stM arM csM _ mM hStep0M (by framecalc using hmM)
        · exact absurd rfl hbad
      subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
      have hscM' := hscM hscP hscIcP
      have hDenM' : caDen csM.toRef picM = some (0, cPi) := by
        have h1 := hDenM _ _ hDenP (caDen_mono_ctx hcs0Wf hExt0P hDenIc)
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

set_option maxHeartbeats 500000 in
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
    wp Γ Q X
      (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF1 =>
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
            (Arg.var L.arenaPtr, Arg.imm 8, ()) fun rUf =>
          .let_ { code := .mul i64, args := (Arg.var ldLen, Arg.imm 8, ()) } fun pBytes =>
          .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
            (Arg.var L.arenaPtr, Arg.var pBytes.1, ()) fun rEb =>
          .let_ { code := .cmp .eq i64 .bool rfl,
                  args := (Arg.var rUf.1, Arg.imm 0, ()) } fun bUf =>
          .jnz (Arg.var bUf.1) (.ret (Arg.imm 0, ()))
            (.let_ { code := .cmp .eq i64 .bool rfl,
                     args := (Arg.var rEb.1, Arg.imm 0, ()) } fun bEb =>
             .jnz (Arg.var bEb.1) (.ret (Arg.imm 0, ()))
               (.group (sig := [[i64]]) (fun Js =>
                  Blocks.cons (fun pUi =>
                    .let_ { code := .cmp .ult i64 .bool rfl,
                            args := (Arg.var pUi.1, Arg.var ldLen, ()) } fun bUi =>
                    .jnz (Arg.var bUi.1)
                      (.let_ { code := .mul i64,
                               args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8a =>
                       .let_ { code := .add i64,
                               args := (Arg.var rEb.1, Arg.var pU8a.1, ()) } fun pDst =>
                       .let_ { code := .add i64,
                               args := (Arg.var pFld2.1, Arg.imm 16, ()) } fun pEx =>
                       .load i64 (Arg.var pEx.1) fun ldEx =>
                       .let_ { code := .mul i64,
                               args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8b =>
                       .let_ { code := .add i64,
                               args := (Arg.var ldEx, Arg.var pU8b.1, ()) } fun pSrc =>
                       .load i64 (Arg.var pSrc.1) fun ldVal =>
                       .store (t := i64) (Arg.var ldVal) (Arg.var pDst.1)
                         (.let_ { code := .add i64, args := (Arg.var pUi.1, Arg.imm 1, ()) }
                            fun pUn =>
                          .jump Js.1 (Arg.var pUn.1, ())))
                      (.call (as := [i64, i64, i64, i64]) (bs := [i64])
                         "ca_ctx_field_mpoly_from_exts"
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
          .let_ { code := .cmp .eq i64 .bool rfl,
                  args := (Arg.var rCp.1, Arg.imm 0, ()) } fun bCp =>
          .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ()))
            (.jump Jarg ()))) mK := by
  wp_unfold
  have hRdX : CaReads stK mK xPtr x :=
    caLog_unaryPre_to_caReads_full (by framecalc using hmK :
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
        CaUnaryPre L stK csK arg xPtr x
          (CaUnaryPre L stK csK resPtr xPtr x R ⋆ P0)) mK :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmK)
        (fun mR hR => by
          obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
            (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mR)
          exact CaReadable.mono_mem (memSub_union_left hdU) (caLog_unaryPre_to_caReadable hU))
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, stK, arK, csK, x, _, hStepK.1, hStepK.2.2.1, hwfXK, hCpPre,
      fun rcC arC mC hrcC harC hEC => ?_⟩
    have hStepC := CaStep.trans hStepK (CaStep.of_arena hStepK.1 harC hEC)
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
      wp_unfold
      exact hJarg stK arC csK x emp mC hStepC hwfXK hscX hDenXK (by framecalc using hmC)
    · subst h0C; fbranch _hokC hbadC
      · wp_unfold
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caLog_unaryPre_to_caFullSlot h)
          (by framecalc using hmC : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mC)
        exact hFail stK arC csK _ mC hStepC (by framecalc using s1)
      · exact absurd rfl hbadC
  obtain ⟨_, hUnpK⟩ :=
    caCtxFullAt_unpack (by framecalc using hmK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mK)
  refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hmK),
    BitVec.ofNat 64 (caElemFieldIdx x), hldFi, ?_⟩
  rw [caLog_bv64_mul_96]
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    dsimp only [caElemFieldIdx]
    have h0Lt : 0 < csK.fields.length := (List.getElem?_eq_some_iff.mp hcsKWf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caLog_fieldArrayAt_split h0Lt
      (by framecalc using hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hEq0 : csK.fields[0]'h0Lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsKWf.2.2.2.2.1)
    rw [hEq0] at hF0; dsimp only [CaFieldFullAt] at hF0
    refine ⟨0#64, loadVal_cell64 (by framecalc using hF0), ?_⟩
    fbranch hbad _hok; · exact absurd rfl hbad
    exact hDoElse (caFieldScale_zero hcsKWf)
  | nf fi poly =>
    dsimp only [caElemFieldIdx]
    obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfXK
    obtain ⟨_, hF⟩ := caLog_fieldArrayAt_split hfiLt
      (by framecalc using hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hFEq : csK.fields[fi]'hfiLt = .nf extIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF
    have hldV : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) = some 0#64 :=
      loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨0#64, hldV, ?_⟩
    fbranch hbad _hok; · exact absurd rfl hbad
    exact hDoElse (by simp [caFieldScale, caElemFieldIdx, hGetF, CaFieldEntry.scale])
  | mpolyQ fi Nx Dx =>
    dsimp only [caElemFieldIdx]
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfXK
    have hfiLt : fi < csK.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hFWf := hcsKWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    obtain ⟨_, hF⟩ := caLog_fieldArrayAt_split hfiLt
      (by framecalc using hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hFEq : csK.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨extPtr, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
    have hSubF : memSub mF mK := by rw [← huF]; exact memSub_union_left hdF
    have hldV : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) =
        some (if isVieta then 1#64 else 0#64) :=
      loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨if isVieta then 1#64 else 0#64, hldV, ?_⟩
    cases isVieta with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      fbranch hbad _hok; · exact absurd rfl hbad
      have hsc1 : sc = 1 := hFWf.2.2.2.2.1 rfl
      exact hDoElse (by simp [caFieldScale, caElemFieldIdx, hGetF, CaFieldEntry.scale, hsc1])
    | true =>
      simp only [↓reduceIte]
      fbranch _hokV hbadV; rotate_left; · exact absurd hbadV (by decide)
      have hesPos : 0 < es.length := hFWf.2.2.2.2.2.2.1
      have hesLt : es.length < 2 ^ 24 := hFWf.2.2.1
      have hldLen : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
          some (BitVec.ofNat 64 es.length) :=
        loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
      refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hmK),
        BitVec.ofNat 64 fi, hldFi, ?_⟩
      rw [caLog_bv64_mul_96]
      refine ⟨BitVec.ofNat 64 es.length, hldLen, ?_⟩
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepK.2.2.1 rfl 8#64 rfl (by decide)
        (by framecalc using hmK) (fun ufslot ar1 m1 har1 hE1 hm1 => ?_)
      have hBytesEq : (BitVec.ofNat 64 es.length * 8#64).toNat = 8 * es.length := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hAlEq : ((if (BitVec.ofNat 64 es.length * 8#64).toNat = 0 then 8
          else (BitVec.ofNat 64 es.length * 8#64).toNat) + 7) / 8 * 8 = 8 * es.length := by
        rw [hBytesEq]; simp only [show ¬ (8 * es.length = 0) by omega, ↓reduceIte]; omega
      refine wp_ca_arena_alloc_opt (al := 8 * es.length) hAlloc har1 rfl
        (BitVec.ofNat 64 es.length * 8#64) rfl hAlEq
        (by framecalc using hm1) (fun ebuf ar2 m2 har2 hE2 hm2 => ?_)
      have hStep02 :=
        CaStep.trans hStepK (CaStep.of_arena hStepK.1 har2 (ArenaState.Extends.trans hE1 hE2))
      have hFail2 : Q (0#64, ()) m2 := by
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caLog_unaryPre_to_caFullSlot h)
          (by framecalc using hm2 : (CaUnaryPre L stK csK resPtr xPtr _ R ⋆ _) m2)
        exact hFail stK ar2 csK _ m2 hStep02 (by framecalc using s1)
      fbranch huf0 hufNz; · exact hFail2
      fbranch heb0 hebNz; · exact hFail2
      simp only [show ufslot ≠ 0#64 from hufNz, show ebuf ≠ 0#64 from hebNz, ↓reduceIte] at hm2
      obtain ⟨wUf, hm2U⟩ : ∃ wUf : BitVec 64,
          (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ region ebuf (8 * es.length) ⋆
           CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0) m2 := by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm2 :
          (region ufslot 8 ⋆ (CaCtxFullAt L ctx stK ar2 csK ⋆ region ebuf (8 * es.length) ⋆
            CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0)) m2)
        obtain ⟨w, hw⟩ := region8_to_cell64 hA
        exact ⟨w, by have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hw, hB⟩; framecalc using ht⟩
      obtain ⟨ws0, hws0Len, hm2A⟩ : ∃ ws0 : List (BitVec 64), ws0.length = es.length ∧
          (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ array64 ebuf ws0 ⋆
           CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0) m2 := by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm2U :
          (region ebuf (8 * es.length) ⋆ (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆
            CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0)) m2)
        obtain ⟨ws, hlen, hws⟩ := region_to_array64C es.length ebuf (by omega) hA
        exact ⟨ws, hlen, by have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hws, hB⟩; framecalc using ht⟩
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
          wp_unfold
          exact hJu (0, ws0) m2 ⟨Nat.zero_le _, hws0Len, rfl⟩
            (by dsimp only [MemU]; framecalc using hm2A))
        (fun Ju ⟨ui, cur⟩ mlU ⟨huiLe, hcurLen, hpref⟩ hmlU ihU => ?_)
      simp only [Blocks.get]; wp_unfold; dsimp only [MemU] at hmlU
      have huiNat : (BitVec.ofNat 64 ui).toNat = ui := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlenNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      fbranch huiLt huiGe
      · have huiLt' : ui < es.length := by rw [huiNat, hlenNat] at huiLt; exact huiLt
        obtain ⟨_, hUnpU⟩ :=
          caCtxFullAt_unpack (by framecalc using hmlU : (CaCtxFullAt L ctx stK ar2 csK ⋆ _) mlU)
        obtain ⟨_, hFU⟩ := caLog_fieldArrayAt_split hfiLt
          (by framecalc using hUnpU : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mlU)
        rw [hFEq] at hFU; unfold CaFieldFullAt at hFU
        obtain ⟨mFU, _, huFU, hdFU, ⟨extPtrU, _, _, _, _, _, _, hFCellsU⟩, _⟩ := sep_iff.mp hFU
        have hSubFU : memSub mFU mlU := by rw [← huFU]; exact memSub_union_left hdFU
        have hldExP : loadVal mlU i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
            some extPtrU := loadVal_of_memSub hSubFU (loadVal_cell64 (by framecalc using hFCellsU))
        have hui8 : BitVec.ofNat 64 ui * (8 : BitVec 64) = BitVec.ofNat 64 (8 * ui) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
          rw [Nat.mod_mul_mod, Nat.mul_comm]
        have hldElem : loadVal mlU i64 (extPtrU + BitVec.ofNat 64 ui * 8) =
            some (target[ui]'(by simp [target, huiLt'])) := by
          have hv := loadVal_of_memSub hSubFU (loadVal_array64 (i := ui) (by simp [target, huiLt'])
            (by framecalc using hFCellsU : (array64 extPtrU target ⋆ _) mFU))
          rwa [hui8]
        refine ⟨extPtrU, hldExP, target[ui]'(by simp [target, huiLt']), hldElem, ?_⟩
        rw [hui8]
        obtain ⟨hsU, hmU1⟩ := store_array64 (a := ebuf) (xs := cur) (i := ui)
          (target[ui]'(by simp [target, huiLt'])) (by omega)
          (by framecalc using hmlU : (array64 ebuf cur ⋆ _) mlU)
        refine ⟨hsU, ?_⟩
        generalize storeMem mlU i64 (ebuf + BitVec.ofNat 64 (8 * ui))
          (target[ui]'(by simp [target, huiLt'])) = mU1 at hmU1 ⊢
        rw [bv64_ofNat_add_one (by omega)]
        exact ihU (ui + 1, cur.set ui (target[ui]'(by simp [target, huiLt']))) mU1
          (by dsimp only; omega)
          ⟨by omega, by simp [hcurLen],
           caLog_list_set_take (by simp [target, huiLt']) (by omega) hpref⟩
          (by dsimp only [MemU]; framecalc using hmU1)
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
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact heiLt
        refine wp_call_spec hFieldFromExts ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stK, ar2, csK, wUf, target, _, hStep02.1, har2,
          by simp [target, hlenNat], hTargetBnd, by framecalc using hmlU,
          fun rcF st3 ar3 cs3 ufi m3 hrcF hStepF _ => ?_⟩
        have hStep03 := CaStep.trans hStep02 hStepF
        dsimp only; refine ⟨fun h1F ⟨fU, hGetFU, hScaleFU, _⟩ hm3 => ?_, fun h0F _ hCsEq hm3 => ?_⟩
        · subst h1F; fbranch hbadF _hokF; · exact absurd hbadF (by decide)
          wp_unfold
          refine ⟨BitVec.ofNat 64 ufi, loadVal_cell64 (by framecalc using hm3), ?_⟩
          have hcs3Wf : cs3.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ _) m3)).1
          have hufiLt : ufi < cs3.fields.length := (List.getElem?_eq_some_iff.mp hGetFU).1
          have hufiNat : (BitVec.ofNat 64 ufi).toNat = ufi := by
            have : cs3.fields.length ≤ L.fieldCap := hcs3Wf.2.2.1
            have : L.fieldCap < 2 ^ 24 := hcs3Wf.1.2.2.2.2.2.2.1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hm3U := sep_mono (P' := CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R)
            (fun _ h => caLog_unaryPre_mono hStepF.2.1 hStepF.2.2.2.2.1 h)
            (by framecalc using hm3 :
              (CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m3)
          have hLiftPre : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
              CaUnaryPre L st3 cs3 arg xPtr (.mpolyQ fi Nx Dx)
                (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
                 cell64 ufslot (BitVec.ofNat 64 ufi) ⋆ array64 ebuf target ⋆ P0)) m3 :=
            caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm3U)
              (fun mR hR => by
                obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
                  (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mR)
                exact CaReadable.mono_mem (memSub_union_left hdU) (caLog_unaryPre_to_caReadable hU))
          have hwfX3 := caElemWf_mono_ctx (x := .mpolyQ fi Nx Dx) hStepF.2.2.2.2.1
            ⟨es, ideal, true, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
          refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st3, ar3, cs3, .mpolyQ fi Nx Dx, fU, _, hStep03.1, hStep03.2.2.1, hwfX3,
            by rw [hufiNat]; exact hGetFU, hLiftPre,
            fun rcL st4 ar4 argE m4 hrcL hPL => ?_⟩
          have hStep04 := CaStep.trans hStep03 (CaStep.of_poly hPL)
          dsimp only; refine ⟨fun h1L hwfArg _ _ hDenL _ hm4 => ?_, fun h0L hm4 => ?_⟩
          · subst h1L; fbranch hbadL _hokL; · exact absurd hbadL (by decide)
            wp_unfold
            have hm4U := sep_mono (P' := CaUnaryPre L st4 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R)
              (fun _ h => caLog_unaryPre_mono hPL.2.1 (CaCtxState.Extends.refl cs3) h)
              (by framecalc using hm4 :
                (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m4)
            have ⟨hDenArg, hFiArg⟩ := hDenL zx (caDen_mono_ctx hcsKWf hStepF.2.2.2.2.1 hDenXK)
            have hScArg : caFieldScale cs3 (caElemFieldIdx argE) = 1 := by
              rw [hFiArg, hufiNat]; simp [caFieldScale, hGetFU, hScaleFU]
            exact hJarg st4 ar4 cs3 argE
              (cell64 ufslot (BitVec.ofNat 64 ufi) ⋆ array64 ebuf target) m4
              hStep04 hwfArg hScArg hDenArg (by framecalc using hm4U)
          · subst h0L; fbranch _hokL hbadL
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ h => caLog_unaryPre_to_caFullSlot h)
                (by framecalc using hm4 :
                  (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m4)
              exact hFail st4 ar4 cs3 _ m4 hStep04 (by framecalc using s1)
            · exact absurd rfl hbadL
        · subst h0F; subst hCsEq; fbranch _hokF hbadF
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caLog_unaryPre_to_caFullSlot h)
              (by framecalc using hm3 :
                (CaUnaryPre L stK cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m3)
            exact hFail st3 ar3 cs3 _ m3 hStep03 (by framecalc using s1)
          · exact absurd rfl hbadF

set_option maxHeartbeats 500000 in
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
             (fun Jarg =>
               .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF1 =>
               .load i64 (Arg.var pF1.1) fun ldF1 =>
               .load i64 (Arg.var xPtr) fun ldFi1 =>
               .let_ { code := .mul i64, args := (Arg.var ldFi1, Arg.imm 96, ()) } fun pOff1 =>
               .let_ { code := .add i64, args := (Arg.var ldF1, Arg.var pOff1.1, ()) } fun pFld1 =>
               .let_ { code := .add i64, args := (Arg.var pFld1.1, Arg.imm 80, ()) } fun pV =>
               .load i64 (Arg.var pV.1) fun ldV =>
               .let_ { code := .cmp .ne i64 .bool rfl,
                       args := (Arg.var ldV, Arg.imm 0, ()) } fun bV =>
               .jnz (Arg.var bV.1)
                 (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF2 =>
                  .load i64 (Arg.var pF2.1) fun ldF2 =>
                  .load i64 (Arg.var xPtr) fun ldFi2 =>
                  .let_ { code := .mul i64, args := (Arg.var ldFi2, Arg.imm 96, ()) } fun pOff2 =>
                  .let_ { code := .add i64,
                          args := (Arg.var ldF2, Arg.var pOff2.1, ()) } fun pFld2 =>
                  .let_ { code := .add i64, args := (Arg.var pFld2.1, Arg.imm 8, ()) } fun pLen =>
                  .load i64 (Arg.var pLen.1) fun ldLen =>
                  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                    (Arg.var L.arenaPtr, Arg.imm 8, ()) fun rUf =>
                  .let_ { code := .mul i64, args := (Arg.var ldLen, Arg.imm 8, ()) } fun pBytes =>
                  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                    (Arg.var L.arenaPtr, Arg.var pBytes.1, ()) fun rEb =>
                  .let_ { code := .cmp .eq i64 .bool rfl,
                          args := (Arg.var rUf.1, Arg.imm 0, ()) } fun bUf =>
                  .jnz (Arg.var bUf.1) (.ret (Arg.imm 0, ()))
                    (.let_ { code := .cmp .eq i64 .bool rfl,
                             args := (Arg.var rEb.1, Arg.imm 0, ()) } fun bEb =>
                     .jnz (Arg.var bEb.1) (.ret (Arg.imm 0, ()))
                       (.group (sig := [[i64]]) (fun Js =>
                          Blocks.cons (fun pUi =>
                            .let_ { code := .cmp .ult i64 .bool rfl,
                                    args := (Arg.var pUi.1, Arg.var ldLen, ()) } fun bUi =>
                            .jnz (Arg.var bUi.1)
                              (.let_ { code := .mul i64,
                                       args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8a =>
                               .let_ { code := .add i64,
                                       args := (Arg.var rEb.1, Arg.var pU8a.1, ()) } fun pDst =>
                               .let_ { code := .add i64,
                                       args := (Arg.var pFld2.1, Arg.imm 16, ()) } fun pEx =>
                               .load i64 (Arg.var pEx.1) fun ldEx =>
                               .let_ { code := .mul i64,
                                       args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8b =>
                               .let_ { code := .add i64,
                                       args := (Arg.var ldEx, Arg.var pU8b.1, ()) } fun pSrc =>
                               .load i64 (Arg.var pSrc.1) fun ldVal =>
                               .store (t := i64) (Arg.var ldVal) (Arg.var pDst.1)
                                 (.let_ { code := .add i64,
                                          args := (Arg.var pUi.1, Arg.imm 1, ()) } fun pUn =>
                                  .jump Js.1 (Arg.var pUn.1, ())))
                              (.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                 "ca_ctx_field_mpoly_from_exts"
                                 (Arg.var ctx, Arg.var rUf.1, Arg.var rEb.1, Arg.var ldLen, ())
                                 fun rF =>
                               .let_ { code := .cmp .eq i64 .bool rfl,
                                       args := (Arg.var rF.1, Arg.imm 0, ()) } fun bF =>
                               .jnz (Arg.var bF.1) (.ret (Arg.imm 0, ()))
                                 (.load i64 (Arg.var rUf.1) fun ldUf =>
                                  .call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "ca_lift_to_field"
                                    (Arg.var ctx, Arg.var pArg.1, Arg.var xPtr, Arg.var ldUf, ())
                                    fun rL =>
                                  .let_ { code := .cmp .eq i64 .bool rfl,
                                          args := (Arg.var rL.1, Arg.imm 0, ()) } fun bL =>
                                  .jnz (Arg.var bL.1) (.ret (Arg.imm 0, ()))
                                    (.jump Jarg.1 ()))))
                          Blocks.nil) (fun Js => .jump Js.1 (Arg.imm 0, ())))))
                 (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
                    (Arg.var ctx, Arg.var pArg.1, Arg.var xPtr, ()) fun rCp =>
                  .let_ { code := .cmp .eq i64 .bool rfl,
                          args := (Arg.var rCp.1, Arg.imm 0, ()) } fun bCp =>
                  .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ()))
                    (.jump Jarg.1 ())))))) mF := by
  have hcsFWf : csF.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmF : (CaCtxFullAt L ctx stF arF csF ⋆ _) mF)).1
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepF.2.2.1 rfl 144#64 rfl (by decide)
    (by framecalc using hmF) (fun arg ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
    (by framecalc using hm1) (fun ball ar2 m2 har2 hE2 hm2 => ?_)
  have hStepF2 := CaStep.trans hStepF
    (CaStep.of_arena hStepF.1 har2 (ArenaState.Extends.trans hE1 hE2))
  have hFail2 : Q (0#64, ()) m2 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hm2 : (CaUnaryPre L stF csF resPtr xPtr x R ⋆ _) m2)
    exact hFail stF ar2 csF _ m2 hStepF2 (by framecalc using s1)
  wp_unfold
  fbranch harg0 hargNz; · exact hFail2
  fbranch hball0 hballNz; · exact hFail2
  simp only [show arg ≠ 0#64 from hargNz, show ball ≠ 0#64 from hballNz, ↓reduceIte] at hm2
  have hm2Sl : (CaCtxFullAt L ctx stF ar2 csF ⋆ CaFullSlot arg ⋆
      CaUnaryPre L stF csF resPtr xPtr x R ⋆ (AcbSlot ball ⋆ PF)) m2 := by
    have s1 := sep_mono (P' := CaFullSlot arg) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm2 : (region arg 144 ⋆ _) m2)
    have s2 := sep_mono (P' := AcbSlot ball) (fun _ h => caTail_region80_to_acbSlot h)
      (by framecalc using s1 : (region ball 80 ⋆ _) m2)
    framecalc using s2
  refine wp_join0 (fun mU => ∃ stU arU csU argE PU, CaStep st stU ar arU cs csU ∧
      CaElemWf csU argE ∧ caFieldScale csU (caElemFieldIdx argE) = 1 ∧
      caDen csU.toRef argE = some zx ∧
      (CaCtxFullAt L ctx stU arU csU ⋆ CaFullAt stU arg argE ⋆ AcbSlot ball ⋆ PU ⋆
       CaUnaryPre L stU csU resPtr xPtr x R) mU)
    (fun _ mU ⟨stU, arU, csU, argE, PU, hStepU, hwfArg, hscArg, hDenArg, hmU⟩ => ?_)
    (fun Jarg hJarg =>
      caLog_unscale_wp Γ hAlloc hFieldFromExts hLift hCopy hStepF2 hcsFWf
        (caElemWf_mono_ctx hStepF.2.2.2.2.1 hwfX) hNotSp
        (caDen_mono_ctx hcsWf hStepF.2.2.2.2.1 hDenX) hm2Sl hFail
        (fun stU arU csU argE PU mU hStU hwfA hscA hDenA hmU =>
          hJarg mU ⟨stU, arU, csU, argE, PU ⋆ PF, hStU, hwfA, hscA, hDenA,
            by framecalc using hmU⟩))
  simp only [Blocks.get]; wp_unfold
  have hcsUWf : csU.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
  refine ⟨csU.precLim, caCtxFullAt_load_precLim (by framecalc using hmU), ?_⟩
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun lim mL => mU = mL ∧ lim.toNat ≤ 16777216)
    (fun _ lim mL ⟨hmL, hLimLe⟩ => ?_)
    (fun Jlim hJlim => by
      wp_unfold; fbranch hGt hLe
      · exact hJlim 16777216#64 mU ⟨rfl, by decide⟩
      · exact hJlim csU.precLim mU
          ⟨rfl, by simpa [show (16777216#64 : BitVec 64).toNat = 16777216 from rfl] using hLe⟩)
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
        wp_unfold
        exact hJp (64#64, stU, csU) mU
          ⟨by decide, by decide, hStepU, CaCtxState.Extends.refl csU, PoolState.Extends.refl stU⟩
          (by dsimp only [MemP]; framecalc using hmU))
      (fun Jp ⟨prec, stP, csP⟩ mlP ⟨hPGe, hPLeMax, hStepP, hExtUP, hPoolUP⟩ hmlP ihP => ?_)
    simp only [Blocks.get]; wp_unfold; dsimp only [MemP] at hmlP
    fbranch hLeLim hGtLim
    · have hEvalPre : (CaCtxFullAt L ctx stP arU csP ⋆ AcbSlot ball ⋆
          CaReadPre L stP csP arg argE
            (CaFullAt stP arg argE ⋆ PU ⋆ CaUnaryPre L stP csP resPtr xPtr x R)) mlP := by
        obtain ⟨mC, mB, hu, hd, hC, hB⟩ := sep_iff.mp (by framecalc using hmlP :
          ((CaCtxFullAt L ctx stP arU csP ⋆ AcbSlot ball) ⋆
           (CaFullAt stP arg argE ⋆ PU ⋆ CaUnaryPre L stP csP resPtr xPtr x R)) mlP)
        have ht : ((CaCtxFullAt L ctx stP arU csP ⋆ AcbSlot ball) ⋆
            CaReadPre L stP csP arg argE
              (CaFullAt stP arg argE ⋆ PU ⋆ CaUnaryPre L stP csP resPtr xPtr x R)) mlP :=
          sep_iff.mpr ⟨mC, mB, hu, hd, hC,
            ⟨Or.inl (caFullAt_to_caReads (by framecalc using hB)), hB⟩⟩
        framecalc using ht
      refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stP, arU, csP, argE, _, hStepP.1, hStepP.2.2.1,
        caElemWf_mono_ctx hExtUP hwfArg, hEvalPre,
        fun rcE stE csE vBall mE hrcE hStepE => ?_⟩
      have hStep0E := CaStep.trans hStepP hStepE
      have hExtUE := CaCtxState.Extends.trans hExtUP hStepE.2.2.2.2.1
      have hPoolUE := PoolState.Extends.trans hPoolUP hStepE.2.1
      dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
      · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
        have hmE1 := sep_mono (P' := CaFullAt stE arg argE)
          (fun _ h => CaFullAt.mono hStepE.2.1 h)
          (by framecalc using hmE : (CaFullAt stP arg argE ⋆ _) mE)
        have hmE2 := sep_mono (P' := CaUnaryPre L stE csE resPtr xPtr x R)
          (fun _ h => caLog_unaryPre_mono hStepE.2.1 hStepE.2.2.2.2.1 h)
          (by framecalc using hmE1 : (CaUnaryPre L stP csP resPtr xPtr x R ⋆ _) mE)
        obtain ⟨Fp, hSpP, _, _⟩ :=
          caCtxFullAt_split_pool (by framecalc using hmE2 : (CaCtxFullAt L ctx stE arU csE ⋆ _) mE)
        refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
        refine ⟨stE, vBall, _, hStep0E.1, by framecalc using hSpP, fun rcZ hrcZ hCz0 => ?_⟩
        dsimp only; wp_unfold
        have hmESl := sep_mono (P' := AcbSlot ball) (fun _ h => caLog_acbAt_to_slot h)
          (by framecalc using hmE2 : (AcbAt stE ball vBall ⋆ _) mE)
        fbranch hCzEq0 hCzNe0
        · have hNotZ : ¬ vBall.contains (0, 0) := hCz0 hCzEq0
          have hContZx : vBall.contains zx :=
            hContE zx (caDen_mono_ctx hcsUWf hExtUE hDenArg)
          have hZxNe : zx ≠ (0, 0) := fun h0 => hNotZ (h0 ▸ hContZx)
          exact hJbrk (1#64, prec, stE, csE) mE
            ⟨hStep0E, hExtUE, hPoolUE, fun _ => hZxNe, by framecalc using hmESl⟩
        · have hShlNat : (prec <<< (1 : BitVec 64)).toNat = 2 * prec.toNat := by
            have hEq : prec <<< (1 : BitVec 64) = prec <<< (1 : Nat) := rfl
            rw [hEq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
              Nat.mod_eq_of_lt (by omega)]; omega
          exact ihP (prec <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
            ⟨by omega, by omega, hStep0E, hExtUE, hPoolUE⟩
            (by dsimp only [MemP]; framecalc using hmESl)
      · subst h0E; fbranch _hokE hbadE
        · wp_unfold
          have hmE1 := sep_mono (P' := CaFullAt stE arg argE)
            (fun _ h => CaFullAt.mono hStepE.2.1 h)
            (by framecalc using hmE : (CaFullAt stP arg argE ⋆ _) mE)
          have hmE2 := sep_mono (P' := CaUnaryPre L stE csE resPtr xPtr x R)
            (fun _ h => caLog_unaryPre_mono hStepE.2.1 hStepE.2.2.2.2.1 h)
            (by framecalc using hmE1 : (CaUnaryPre L stP csP resPtr xPtr x R ⋆ _) mE)
          exact hJbrk (0#64, prec, stE, csE) mE
            ⟨hStep0E, hExtUE, hPoolUE, fun h => absurd rfl h, by framecalc using hmE2⟩
        · exact absurd rfl hbadE
    · exact hJbrk (0#64, prec, stP, csP) mlP
        ⟨hStepP, hExtUP, hPoolUP, fun h => absurd rfl h, by framecalc using hmlP⟩
  -- Inside `Jbrk`: fail closed if `nz_ok == 0`, else adjoin `CA_EXT_LOG(arg)` (`zx ≠ 0`)!
  simp only [Blocks.get]; wp_unfold
  fbranch hNzEq0 hNzNe0
  · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hmB : (CaUnaryPre L stB csB resPtr xPtr x R ⋆ _) mB)
    exact hFail stB arU csB _ mB hStepB (by framecalc using s1)
  have hZxNe : zx ≠ (0, 0) := hNzOk hNzNe0
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepB.2.2.1 rfl 8#64 rfl (by decide)
    (by framecalc using hmB) (fun eslot arE mE harE hEE hmE => ?_)
  have hStepBE := CaStep.trans hStepB (CaStep.of_arena hStepB.1 harE hEE)
  wp_unfold; fbranch hes0 hesNz
  · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hmE : (CaUnaryPre L stB csB resPtr xPtr x R ⋆ _) mE)
    exact hFail stB arE csB _ mE hStepBE (by framecalc using s1)
  simp only [show eslot ≠ 0#64 from hesNz, ↓reduceIte] at hmE
  obtain ⟨wE0, hmE1⟩ : ∃ w : BitVec 64, (CaCtxFullAt L ctx stB arE csB ⋆
      cell64 eslot w ⋆ CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆
      CaUnaryPre L stB csB resPtr xPtr x R) mE := by
    obtain ⟨mA, mB', hu, hd, hA, hB'⟩ := sep_iff.mp (by framecalc using hmE :
      (region eslot 8 ⋆ (CaCtxFullAt L ctx stB arE csB ⋆ CaFullAt stB arg argE ⋆
        AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE)
    obtain ⟨w, hw⟩ := region8_to_cell64 hA
    exact ⟨w, by have ht := sep_iff.mpr ⟨mA, mB', hu, hd, hw, hB'⟩; framecalc using ht⟩
  have hExtPre : (CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0 ⋆
      CaReadPre L stB csB arg argE
        (CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE := by
    obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hmE1 :
      ((CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0) ⋆
        (CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE)
    have ht : ((CaCtxFullAt L ctx stB arE csB ⋆ cell64 eslot wE0) ⋆
        CaReadPre L stB csB arg argE
          (CaFullAt stB arg argE ⋆ AcbSlot ball ⋆ PU ⋆ CaUnaryPre L stB csB resPtr xPtr x R)) mE :=
      sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), hO⟩⟩
    framecalc using ht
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
  · subst h1U; fbranch hbadU _hokU; · exact absurd hbadU (by decide)
    wp_unfold
    refine ⟨BitVec.ofNat 64 eIdx, loadVal_cell64 (by framecalc using hmU'), ?_⟩
    have hmUSl := sep_mono (P' := CaFullSlot resPtr ⋆ R)
      (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hmU' : (CaUnaryPre L stB csB resPtr xPtr x R ⋆ _) mU')
    refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stB, arU', csU', _, hStepU'.1, harU', by framecalc using hmUSl,
      fun rcG stG arG csG xrG mG hrcG hStepG hExtsG => ?_⟩
    have hStepUG := CaStep.trans hStepU' hStepG
    dsimp only; refine ⟨fun h1G hwfG hscG hDenG hmG => ?_, fun h0G hmG => ?_⟩
    · subst h1G; wp_unfold
      have hcsU'Wf : csU'.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hmU' : (CaCtxFullAt L ctx stB arU' csU' ⋆ _) mU')).1
      have heIdxLt : eIdx < csU'.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
      have heIdxNat : (BitVec.ofNat 64 eIdx).toNat = eIdx := by
        have h1 := hcsU'Wf.1.2.2.2.2.1; have h2 := hcsU'Wf.2.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine hSucc stG arG csG xrG _ mG hStepUG hwfG hscG ?_ (by framecalc using hmG)
      rw [hDenG eEnt (by rw [hExtsG, heIdxNat]; exact hGetE), hKindE]
      have heq44 : (4 : BitVec 64) = 4#64 := rfl
      have hne43 : ¬ ((4#64 : BitVec 64) = 3#64) := by decide
      simp only [heq44, hne43, ↓reduceIte, CaExtKind.denote]
    · subst h0G; wp_unfold; exact hFail stG arG csG _ mG hStepUG (by framecalc using hmG)
  · subst h0U; fbranch _hokU hbadU
    · wp_unfold
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
        (by framecalc using hmU' : (CaUnaryPre L stB csB resPtr xPtr x R ⋆ _) mU')
      exact hFail stB arU' csU' _ mU' hStepU' (by framecalc using s1)
    · exact absurd rfl hbadU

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
            exact absurd (Option.some.inj hz).symm hG)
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
        (P0 := CaFullSlot diff ⋆ PA) (by framecalc using hmA) hFail hSucc
        (fun st' ar' cs' P' m' hSt' hm' => hJfb m' ⟨st', ar', cs', P', hSt', hm'⟩)
      dsimp only [caLogExpCertExpr, caLogExpFinishExpr] at hBr
      exact Eq.mp (congrArg (fun e => wp Γ Q X e mAdd) (by rfl)) hBr
    · exact caLog_check_pm_i_wp Γ hT hPi hMul hDivSi hNeg hOp true hStepS
        (caElemWf_mono_ctx hStepS.2.2.2.2.1 hwfX)
        (caDen_mono_ctx hcsWf hStepS.2.2.2.2.1 hDenX)
        (caElemWf_mono_ctx hExtIS hwfIc)
        (by rw [caFieldScale_elem_mono hcsIWf hExtIS hwfIc]; exact hscIc)
        (caDen_mono_ctx hcsIWf hExtIS hDenIc) (by framecalc using hmS) hFail hSucc
        (fun st' ar' cs' P' m' hSt' hExt' hPool' hm' =>
          hJadd m' ⟨st', ar', cs', P', hSt', CaCtxState.Extends.trans hExtIS hExt',
            PoolState.Extends.trans hPoolIS hPool', hm'⟩)
  · exact caLog_check_pm_i_wp Γ hT hPi hMul hDivSi hNeg hOp false hStep0I
      (caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfX)
      (caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hDenX)
      hwfIc hscIc hDenIc (P0 := emp) (by framecalc using hmIU) hFail hSucc
      (fun st' ar' cs' P' m' hSt' hExt' hPool' hm' =>
        hJsub m' ⟨st', ar', cs', P', hSt', hExt', hPool', hm'⟩)

#assert_std3 ca_log_wp

end

end LeanQbe.T.Examples.Flint.Proofs
