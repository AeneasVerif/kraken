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
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.CaDecideLogBody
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

/-!
# FrameCalc WP Soundness Proofs for Calcium Decision Engine (`Flint/Proofs/CaDecideLog.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_ext_is_i` (Fn 53), `ca_check_log_lincomb_zero_cand` (Fn 54), `ca_simplify_logs_is_zero`
(Fn 55), `ca_check_is_zero` (Fn 56), and `ca_check_equal` (Fn 57) of `Flint/Src/Ca.lean`.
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

private theorem cdl_bv64_ofNat_le_lt56 {n m : Nat} (h1 : n ≤ m) (h2 : m < 2 ^ 56) :
    (BitVec.ofNat 64 n).toNat = n :=
  fk_ofNat64 (Nat.lt_trans (Nat.lt_of_le_of_lt h1 h2) (by decide))

private theorem cdl_denotes_inline_one {st : PoolState} : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; decide, by unfold encodeInline; decide⟩

private theorem cdl_readPre_mono {L : CaCtxLayout} {st1 st2 : PoolState} {cs1 cs2 : CaCtxState}
    {p : BitVec 64} {e : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hS : st1.Extends st2) (hC : cs1.Extends cs2) (h : CaReadPre L st1 cs1 p e R m) :
    CaReadPre L st2 cs2 p e R m := ⟨CaReadable.mono hS hC h.1, h.2⟩

public section

/-! ### Main Theorem: `ca_check_log_lincomb_zero_cand_wp` (Fn 54) -/

private theorem caLogCand_env_eq {cs : CaCtxState} {v : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {sc : Int} {vp : FmpzPoly}
    {eV0 : CaExtEntry}
    (hv : v < es.length) (hGetV0 : cs.exts[es[v]'hv]? = some eV0) :
    ((CaFieldEntry.mpoly es ideal false sc vp).toRef cs.exts).env v = eV0.kind.denote := by
  simp only [CaFieldEntry.toRef, CaFieldRef.env, Bool.false_eq_true, ↓reduceIte,
    List.getElem?_map, List.getElem?_eq_getElem hv, Option.map_some, hGetV0]

private theorem caLogCand_parity_mul {cPiBv mBv : BitVec 64} {c : Int} {pVal : CComplex}
    (hmToInt : mBv.toInt = c) :
    CComplex.cMul
      (CComplex.cMul pVal (if (cPiBv &&& 1#64) ≠ 0#64 then (-1, 0) else (1, 0)))
      (if c % 2 = 0 then (1, 0) else (-1, 0)) =
    CComplex.cMul pVal (if ((cPiBv + mBv) &&& 1#64) ≠ 0#64 then (-1, 0) else (1, 0)) := by
  have hPar := bv64_parity_add cPiBv mBv; rw [hmToInt] at hPar
  by_cases hc : (cPiBv &&& 1#64) ≠ 0#64 <;> by_cases hm2 : c % 2 = 0
  · have hc' : ((cPiBv + mBv) &&& 1#64) ≠ 0#64 := hPar.mpr (by simp [hc, hm2])
    rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd hm2 h),
      ite_eq_left_iff.mpr (fun h => absurd hc' h)]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  · have hc' : ¬ (((cPiBv + mBv) &&& 1#64) ≠ 0#64) := fun h => by
      have := hPar.mp h; simp [hc, hm2] at this
    rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_right_iff.mpr (fun h => absurd h hm2),
      ite_eq_right_iff.mpr (fun h => absurd h hc')]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  · have hc' : ¬ (((cPiBv + mBv) &&& 1#64) ≠ 0#64) := fun h => by
      have := hPar.mp h; simp [hc, hm2] at this
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_left_iff.mpr (fun h => absurd hm2 h),
      ite_eq_right_iff.mpr (fun h => absurd h hc')]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  · have hc' : ((cPiBv + mBv) &&& 1#64) ≠ 0#64 := hPar.mpr (by simp [hc, hm2])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h hm2),
      ite_eq_left_iff.mpr (fun h => absurd hc' h)]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

private theorem caLogCand_pow_mul_wp (Γ : Env) (hT : CaTransLaws)
    (hPowSi : Γ.Has "ca_pow_si" caPowSiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    {L : CaCtxLayout} {ctx zPtr prod base pw cPiBv mBv : BitVec 64}
    {st stB : PoolState} {ar arB : ArenaState} {cs csI csB : CaCtxState}
    {fi i : Nat} {Nx Dx : FmpzMpoly} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly} {prodE baseE : CaElemRef}
    {eL0 : CaExtEntry} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {Jterm : Cont [i64, i64]} {mB : Mem 64}
    (hcsIWf : csI.Wf L) (hStepB : CaStep st stB ar arB cs csB) (hcsIB : csI.Extends csB)
    (hiLtN : i < Nx.terms.length) (hmToInt : mBv.toInt = (Nx.terms[i]'hiLtN).coeff)
    (hwfP : CaElemWf csI prodE) (hwfB : CaElemWf csB baseE)
    (hTermM :
      evalMonomialCAux ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env 0
        (Nx.terms[i]'hiLtN).exp = eL0.kind.denote)
    (hDenB : cs.LogNonzero →
      ∃ aVal, aVal ≠ (0, 0) ∧ caDen csB.toRef baseE = some aVal ∧
        eL0.kind.denote = caComplexLog aVal)
    (hExpI : cs.LogNonzero →
      (∃ tag, prodE = .special tag) ∨
      (∃ pVal, caDen csI.toRef prodE = some pVal ∧
        caComplexExp ((Nx.terms.take i).foldl (fun a t => CComplex.cAdd a
          (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
            (evalMonomialCAux ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env 0
              t.exp))) (0, 0)) =
          CComplex.cMul pVal (if (cPiBv &&& 1#64) ≠ 0#64 then (-1, 0) else (1, 0))))
    (hmB : (CaCtxFullAt L ctx stB arB csB ⋆ CaFullAt stB prod prodE ⋆ CaFullAt stB base baseE ⋆
      CaFullSlot pw ⋆ CaReadPre L stB csB zPtr (.mpolyQ fi Nx Dx) R) mB)
    (hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (0#64, ()) m')
    (hJterm : ∀ (stM : PoolState) (arM : ArenaState) (csM : CaCtxState) (prod1 : CaElemRef)
      (mM : Mem 64), CaStep st stM ar arM cs csM → CaElemWf csM prod1 →
      (cs.LogNonzero →
        (∃ tag, prod1 = .special tag) ∨
        (∃ pVal, caDen csM.toRef prod1 = some pVal ∧
          caComplexExp ((Nx.terms.take (i + 1)).foldl (fun a t => CComplex.cAdd a
            (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
              (evalMonomialCAux ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env 0
                t.exp))) (0, 0)) =
            CComplex.cMul pVal (if (cPiBv &&& 1#64) ≠ 0#64 then (-1, 0) else (1, 0)))) →
      (CaCtxFullAt L ctx stM arM csM ⋆ CaFullAt stM prod prod1 ⋆ CaFullSlot base ⋆ CaFullSlot pw ⋆
        CaReadPre L stM csM zPtr (.mpolyQ fi Nx Dx) R) mM →
      Jterm (1#64, cPiBv, ()) mM) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_pow_si"
         (Arg.var ctx, Arg.var pw, Arg.var base, Arg.var mBv, ()) fun rP =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rP.1, Arg.imm 0, ()) } fun bP =>
       .jnz (Arg.var bP.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
            (Arg.var ctx, Arg.var prod, Arg.var prod, Arg.var pw, ()) fun rM =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rM.1, Arg.imm 0, ()) } fun bM =>
          .jnz (Arg.var bM.1) (.ret (Arg.imm 0, ()))
            (.jump Jterm (Arg.imm 1, Arg.var cPiBv, ())))) mB := by
  let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
  let ti := Nx.terms[i]'hiLtN
  let termVal : MpolyTerm → CComplex := fun t =>
    CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux env 0 t.exp)
  have hPowPre : (CaCtxFullAt L ctx stB arB csB ⋆ CaUnaryPre L stB csB pw base baseE
      (CaFullAt stB prod prodE ⋆ CaFullAt stB base baseE ⋆
        CaReadPre L stB csB zPtr (.mpolyQ fi Nx Dx) R)) mB :=
    caFullSlot_readable_to_unaryPre_ctx (fperm% hmB)
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stB prod prodE ⋆
        CaReadPre L stB csB zPtr (.mpolyQ fi Nx Dx) R) (fperm% hR)))
  refine wp_call_spec hPowSi ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stB, arB, csB, baseE, _, hStepB.1, hStepB.2.2.1, hwfB, hPowPre,
    fun rcP stP arP csP pwE mP hrcP hStepP => ?_⟩
  dsimp only; refine ⟨fun h1P hwfPw _hscPw hDenPw hmP => ?_, fun h0P hmP => ?_⟩
  · subst h1P; fguard
    have hStep0P := CaStep.trans hStepB hStepP
    have hcsIP := CaCtxState.Extends.trans hcsIB hStepP.2.2.2.2.1
    fsep_apply [CaFullAt.mono hStepP.2.1 (p := prod), caFullAt_to_caFullSlot (p := base),
      cdl_readPre_mono hStepP.2.1 hStepP.2.2.2.2.1] at hmP
    have hMulPre : (CaCtxFullAt L ctx stP arP csP ⋆ CaBinPre L stP csP prod prod pw prodE pwE
        (CaFullAt stP pw pwE ⋆ CaFullSlot base ⋆
          CaReadPre L stP csP zPtr (.mpolyQ fi Nx Dx) R)) mP := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmP :
        (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP prod prodE ⋆
          (CaFullAt stP pw pwE ⋆ CaFullSlot base ⋆
           CaReadPre L stP csP zPtr (.mpolyQ fi Nx Dx) R))) mP)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP) (fperm% hO)
          (fun _ hR => caFullAt_to_caReads (R := CaFullSlot base ⋆
            CaReadPre L stP csP zPtr (.mpolyQ fi Nx Dx) R) (fperm% hR))⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, arP, csP, prodE, pwE, _, hStep0P.1, hStep0P.2.2.1,
      caElemWf_mono_ctx hcsIP hwfP, hwfPw, hMulPre, fun rcM stM arM csM prod1 mM hrcM hStepM => ?_⟩
    dsimp only; refine ⟨fun h1M hwfM _hscM hDenM _hPoleM hSpM hmM => ?_, fun h0M hmM => ?_⟩
    · subst h1M; fguard; fsteps_straight
      fsep_apply [caFullAt_to_caFullSlot (p := pw),
        cdl_readPre_mono hStepM.2.1 hStepM.2.2.2.2.1] at hmM
      refine hJterm stM arM csM prod1 mM (CaStep.trans hStep0P hStepM) hwfM
        (fun hLN => ?_) (fperm% hmM)
      rcases hExpI hLN with hSp | ⟨pVal, hpDen, hpExp⟩
      · exact Or.inl (hSpM (Or.inl hSp))
      · obtain ⟨aVal, haNe, haDen, hLogEq⟩ := hDenB hLN
        have hPwS := hDenPw aVal haDen (fun _ => haNe)
        right
        refine ⟨CComplex.cMul pVal (caZPow aVal mBv.toInt),
          hDenM _ _ (caDen_mono_ctx hcsIWf hcsIP hpDen) hPwS, ?_⟩
        have hSumStep : (Nx.terms.take (i + 1)).foldl (fun a t => CComplex.cAdd a (termVal t))
            (0, 0) = CComplex.cAdd ((Nx.terms.take i).foldl
              (fun a t => CComplex.cAdd a (termVal t)) (0, 0)) (termVal ti) := by
          simp only [List.take_succ_eq_append_getElem hiLtN, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          rfl
        change caComplexExp ((Nx.terms.take (i + 1)).foldl
          (fun a t => CComplex.cAdd a (termVal t)) (0, 0)) = _
        rw [hSumStep, hT.caComplexExp_add, hpExp]
        have hTExp : caComplexExp (termVal ti) = caZPow aVal mBv.toInt := by
          dsimp only [termVal]
          rw [hTermM, hLogEq, hT.caComplexExp_mul_int, hT.caComplexExp_log haNe, hmToInt]
          rfl
        rw [hTExp]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    · subst h0M; fguard; fsteps_straight
      fsep_apply [cdl_readPre_mono hStepM.2.1 hStepM.2.2.2.2.1] at hmM
      exact hRet0 stM arM csM _ mM (CaStep.trans hStep0P hStepM) (fperm% hmM)
  · subst h0P; fguard; fsteps_straight
    fsep_apply [cdl_readPre_mono hStepP.2.1 hStepP.2.2.2.2.1] at hmP
    exact hRet0 stP arP csP _ mP (CaStep.trans hStepB hStepP) (fperm% hmP)

private theorem caLogCand_load_base_wp (Γ : Env) (hT : CaTransLaws)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx zPtr prod base pw : BitVec 64}
    {st stI : PoolState} {ar arI : ArenaState} {cs csI : CaCtxState}
    {fi eIdx : Nat} {Nx Dx : FmpzMpoly} {prodE : CaElemRef} {eL0 eLI : CaExtEntry}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jbase : Cont []} {mlI : Mem 64}
    (hcsIWf : csI.Wf L) (hStepI : CaStep st stI ar arI cs csI)
    (hGetL0 : cs.exts[eIdx]? = some eL0) (hGetLI : csI.exts[eIdx]? = some eLI)
    (hKindEqL : eLI.kind = eL0.kind) (hLogOr : eL0.kind = .constLog2 ∨ ∃ arg, eL0.kind = .logOf arg)
    (hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI prod prodE ⋆ CaFullSlot base ⋆
      CaFullSlot pw ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) mlI)
    (hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (0#64, ()) m')
    (hJbase : ∀ (stB : PoolState) (arB : ArenaState) (csB : CaCtxState) (baseE : CaElemRef)
      (mB : Mem 64), CaStep st stB ar arB cs csB → csI.Extends csB → stI.Extends stB →
      CaElemWf csB baseE →
      (cs.LogNonzero →
        ∃ aVal, aVal ≠ (0, 0) ∧ caDen csB.toRef baseE = some aVal ∧
          eL0.kind.denote = caComplexLog aVal) →
      (CaCtxFullAt L ctx stB arB csB ⋆ CaFullAt stB prod prodE ⋆ CaFullAt stB base baseE ⋆
        CaFullSlot pw ⋆ CaReadPre L stB csB zPtr (.mpolyQ fi Nx Dx) R) mB → Jbase () mB) :
    let lePtr := L.extsPtr + BitVec.ofNat 64 (224 * eIdx)
    wp Γ Q X
      (.load i64 (Arg.var lePtr) fun ldK =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldK, Arg.imm 2, ()) } fun bK =>
       .jnz (Arg.var bK.1)
         (.let_ { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun twoI =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
            (Arg.var ctx, Arg.var base, Arg.var twoI.1, ()) fun rS =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rS.1, Arg.imm 0, ()) } fun bS =>
          .jnz (Arg.var bS.1) (.ret (Arg.imm 0, ())) (.jump Jbase ()))
         (.let_ { code := .add i64, args := (Arg.var lePtr, Arg.imm 16, ()) } fun pAi =>
          .load i64 (Arg.var pAi.1) fun ldAi =>
          .let_
            { code := .cmp .ne i64 .bool rfl,
              args := (Arg.var ldAi, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun bAi =>
          .jnz (Arg.var bAi.1)
            (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 72, ()) } fun pArgs =>
             .load i64 (Arg.var pArgs.1) fun argsP =>
             .let_ { code := .add i64, args := (Arg.var lePtr, Arg.imm 16, ()) } fun pAi2 =>
             .load i64 (Arg.var pAi2.1) fun ldAi2 =>
             .let_ { code := .mul i64, args := (Arg.var ldAi2, Arg.imm 144, ()) } fun off =>
             .let_ { code := .add i64, args := (Arg.var argsP, Arg.var off.1, ()) } fun argP =>
             .call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
               (Arg.var ctx, Arg.var base, Arg.var argP.1, ()) fun rC =>
             .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rC.1, Arg.imm 0, ()) }
               fun bC =>
             .jnz (Arg.var bC.1) (.ret (Arg.imm 0, ())) (.jump Jbase ()))
            (.ret (Arg.imm 0, ())))) mlI := by
  dsimp only
  have hElLtI : eIdx < csI.exts.length := (List.getElem?_eq_some_iff.mp hGetLI).1
  have hElEqI : csI.exts[eIdx]'hElLtI = eLI :=
    Option.some.inj ((List.getElem?_eq_getElem hElLtI).symm.trans hGetLI)
  obtain ⟨_, hUI⟩ :=
    caCtxFullAt_unpack (fperm% hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)
  obtain ⟨_, hExL⟩ := caExtArrayAt_split_elem hElLtI
    (fperm% hUI : (CaExtArrayAt stI L.extsPtr csI.exts ⋆ _) mlI)
  rw [hElEqI] at hExL
  obtain ⟨mEL, mOEL, huEL, hdEL, ⟨_, _, hECL⟩, hOEL⟩ := sep_iff.mp hExL
  have hFlatEL := sep_iff.mpr ⟨mEL, mOEL, huEL, hdEL, hECL, hOEL⟩
  refine wp_ld (loadVal_cell64 (fperm% hFlatEL)) ?_
  fbranch hIsLog2 hNotLog2
  · have hKindLog2 : eL0.kind = .constLog2 := by
      cases hK : eL0.kind <;> rw [hKindEqL, hK] at hIsLog2 <;>
        first | rfl | simp [caExtTag] at hIsLog2
    fsteps_straight; refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stI, arI, csI, _, hStepI.1, hStepI.2.2.1, fperm% hmlI,
      fun rcS stS arS mS hrcS hPSS => ?_⟩
    dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S; fguard; fsteps_straight
      fsep_apply [CaFullAt.mono hPSS.2.1 (p := prod),
        cdl_readPre_mono hPSS.2.1 (CaCtxState.Extends.refl csI)] at hmS
      refine hJbase stS arS csI (.rat ((2#64 : BitVec 64).toInt : Rat)) mS
        (CaStep.trans hStepI (CaStep.of_poly hPSS)) (CaCtxState.Extends.refl csI) hPSS.2.1
        trivial (fun _ => ?_) (fperm% hmS)
      have h2Pos : (0 : CReal) < CReal.ofRat 2 := (cReal_ofRat_lt_iff 0 2).mpr (by decide)
      refine ⟨(CReal.ofRat 2, 0), fun h => h2Pos.2 (congrArg Prod.fst h).symm, by simp [caDen], ?_⟩
      rw [hKindLog2]; simp only [CaExtKind.denote]; rw [hT.caComplexLog_real_pos h2Pos, hT.cLog_two]
    · subst h0S; fguard; fsteps_straight
      fsep_apply [cdl_readPre_mono hPSS.2.1 (CaCtxState.Extends.refl csI)] at hmS
      exact hRet0 stS arS csI _ mS (CaStep.trans hStepI (CaStep.of_poly hPSS)) (fperm% hmS)
  · fsteps_straight
    cases hAI : eLI.argIdx with
    | none =>
      rw [hAI] at hFlatEL; dsimp only at hFlatEL
      refine wp_ld (loadVal_cell64 (fperm% hFlatEL)) ?_; fguard; fsteps_straight
      exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
    | some aidx =>
      rw [hAI] at hFlatEL; dsimp only at hFlatEL
      have hldAI : loadVal mlI i64 (L.extsPtr + BitVec.ofNat 64 (224 * eIdx) + 16#64) =
          some (BitVec.ofNat 64 aidx) := loadVal_cell64 (fperm% hFlatEL)
      refine wp_ld hldAI ?_
      fbranch _hHasArg _hNoArg; rotate_left
      · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
      have heWfI : eLI.WfAt csI eIdx := by rw [← hElEqI]; exact hcsIWf.2.2.2.2.2.1 _ hElLtI
      have hKindLog : ∃ arg, eL0.kind = .logOf arg := by
        rcases hLogOr with hL2 | hLg
        · exfalso; rw [hKindEqL, hL2] at hNotLog2; exact hNotLog2 rfl
        · exact hLg
      obtain ⟨argVal, hKindLogEq⟩ := hKindLog
      have heWfLog := heWfI.2.2; rw [hKindEqL, hKindLogEq] at heWfLog
      obtain ⟨aidx', argElem, hAI', hGetArg, hwfArg, _, hDenArg, _⟩ := heWfLog
      have hAEq : aidx' = aidx := Option.some.inj (hAI'.symm.trans hAI)
      subst aidx'
      have haidxLt : aidx < csI.args.length := (List.getElem?_eq_some_iff.mp hGetArg).1
      have hCopyPre : (CaCtxFullAt L ctx stI arI csI ⋆
          CaUnaryPre L stI csI base (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) argElem
            (CaFullAt stI prod prodE ⋆ CaFullSlot pw ⋆
              CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)) mlI :=
        caFullSlot_readable_to_unaryPre_ctx (fperm% hmlI)
          (fun _ _ => Or.inr (Or.inl ⟨aidx, haidxLt, rfl, hGetArg⟩))
      fsteps_straight
      refine wp_ld (caCtxFullAt_load_args (fperm% hmlI)) ?_; fsteps_straight
      refine wp_ld hldAI ?_; fsteps_straight
      rw [show BitVec.ofNat 64 aidx * 144 = BitVec.ofNat 64 (144 * aidx) from bv64_mul_144_eq aidx]
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, stI, arI, csI, argElem, _, hStepI.1, hStepI.2.2.1, hwfArg, hCopyPre,
        fun rcC arC mC hrcC harC hExtC => ?_⟩
      dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
      · subst h1C; fguard; fsteps_straight
        exact hJbase stI arC csI argElem mC
          (CaStep.trans hStepI (CaStep.of_arena hStepI.1 harC hExtC))
          (CaCtxState.Extends.refl csI) (PoolState.Extends.refl stI) hwfArg
          (fun hLN => ⟨argVal, hLN eL0 (List.mem_of_getElem? hGetL0) argVal hKindLogEq,
            hDenArg, by rw [hKindLogEq]; rfl⟩) (fperm% hmC)
      · subst h0C; fguard; fsteps_straight
        exact hRet0 stI arC csI _ mC (CaStep.trans hStepI (CaStep.of_arena hStepI.1 harC hExtC))
          (fperm% hmC)

private theorem caLogCand_finish_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hArbOne : Γ.Has "arb_one" arbOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hArbAbs : Γ.Has "arb_abs" arbAbsSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtSpec)
    {L : CaCtxLayout} {ctx zPtr prod base pw hasLog cPiBv : BitVec 64}
    {st stI : PoolState} {ar arI : ArenaState} {cs csI : CaCtxState}
    {fi : Nat} {Nx Dx : FmpzMpoly} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly} {prodE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mlI : Mem 64}
    (hcsIWf : csI.Wf L) (hStepI : CaStep st stI ar arI cs csI)
    (hGetF : cs.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hGetFI : csI.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hnvN : Nx.nvars = es.length) (hnvD : Dx.nvars = es.length) (hnvLt : Nx.nvars < 2 ^ 24)
    (hCanN : mpolyIsCanonical Nx) (hCanD : mpolyIsCanonical Dx)
    (hU32N : mpolyExpsU32 Nx.terms) (hU32D : mpolyExpsU32 Dx.terms)
    (hesLt : ∀ i ∈ es, i < cs.exts.length) (hwfP : CaElemWf csI prodE)
    (hExpI : cs.LogNonzero →
      (∃ tag, prodE = .special tag) ∨
      (∃ pVal, caDen csI.toRef prodE = some pVal ∧
        caComplexExp (evalMpolyC Nx
          ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env) =
          CComplex.cMul pVal (if (cPiBv &&& 1#64) ≠ 0#64 then (-1, 0) else (1, 0))))
    (hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI prod prodE ⋆ CaFullSlot base ⋆
      CaFullSlot pw ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) mlI)
    (hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (0#64, ()) m')
    (hRet1 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (cs.LogNonzero → caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var hasLog, Arg.imm 0, ()) } fun bh =>
       .jnz (Arg.var bh.1) (.ret (Arg.imm 0, ()))
         (.let_ { code := .add i64, args := (Arg.var prod, Arg.imm 8, ()) } fun pSp =>
          .load i64 (Arg.var pSp.1) fun ldSp =>
          .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var ldSp, Arg.imm 0, ()) } fun bSp =>
          .jnz (Arg.var bSp.1) (.ret (Arg.imm 0, ()))
            (.load i64 (Arg.var prod) fun ldFi =>
             .let_
               { code := .cmp .ne i64 .bool rfl, args := (Arg.var ldFi, Arg.imm 0, ()) } fun bFi =>
             .jnz (Arg.var bFi.1) (.ret (Arg.imm 0, ()))
               (.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun pEx =>
                 .let_ { code := .add i64, args := (Arg.var prod, Arg.imm 16, ()) } fun pN =>
                 .load i64 (Arg.var pN.1) fun ldN =>
                 .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
                   (Arg.var L.poolPtr, Arg.var ldN, Arg.var pEx.1, ()) fun r1 =>
                 .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) }
                   fun z1 =>
                 .let_
                   { code := .cmp .ne i64 .bool rfl,
                     args := (Arg.var r1.1, Arg.var z1.1, ()) } fun b1 =>
                 .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
                   (.let_ { code := .add i64, args := (Arg.var prod, Arg.imm 24, ()) }
                      fun pD =>
                    .load i64 (Arg.var pD.1) fun ldD =>
                    .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
                      (Arg.var L.poolPtr, Arg.var ldD, Arg.imm 3, ()) fun r2 =>
                    .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) }
                      fun z2 =>
                    .let_
                      { code := .cmp .ne i64 .bool rfl,
                        args := (Arg.var r2.1, Arg.var z2.1, ()) } fun b2 =>
                    .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
                      (.group (sig := [[]]) (fun _JsD => Blocks.cons (fun _ =>
                         .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                           (Arg.var L.arenaPtr, Arg.imm 144, ()) fun sNum =>
                         .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                           (Arg.var L.arenaPtr, Arg.imm 80, ()) fun sb =>
                         .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                           (Arg.var L.arenaPtr, Arg.imm 40, ()) fun arP =>
                         .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                           (Arg.var L.arenaPtr, Arg.imm 40, ()) fun aiP =>
                         .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                           (Arg.var L.arenaPtr, Arg.imm 40, ()) fun oneB =>
                         .let_
                           { code := .cmp .eq i64 .bool rfl,
                             args := (Arg.var sNum.1, Arg.imm 0, ()) } fun bs1 =>
                         .jnz (Arg.var bs1.1) (.ret (Arg.imm 0, ()))
                           (.let_
                              { code := .cmp .eq i64 .bool rfl,
                                args := (Arg.var sb.1, Arg.imm 0, ()) } fun bs2 =>
                            .jnz (Arg.var bs2.1) (.ret (Arg.imm 0, ()))
                              (.let_
                                 { code := .cmp .eq i64 .bool rfl,
                                   args := (Arg.var arP.1, Arg.imm 0, ()) } fun bs3 =>
                               .jnz (Arg.var bs3.1) (.ret (Arg.imm 0, ()))
                                 (.let_
                                    { code := .cmp .eq i64 .bool rfl,
                                      args := (Arg.var aiP.1, Arg.imm 0, ()) } fun bs4 =>
                                  .jnz (Arg.var bs4.1) (.ret (Arg.imm 0, ()))
                                    (.let_
                                       { code := .cmp .eq i64 .bool rfl,
                                         args := (Arg.var oneB.1, Arg.imm 0, ()) } fun bs5 =>
                                     .jnz (Arg.var bs5.1) (.ret (Arg.imm 0, ()))
                                       (caLogCandArbCertExpr ctx zPtr sNum.1 sb.1 arP.1 aiP.1
                                         oneB.1 L.arenaPtr L.poolPtr Nx.nvars))))))
                         Blocks.nil)
                       fun Jden =>
                       .let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 104, ()) }
                         fun pDen =>
                       .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_is_one"
                         (Arg.var L.poolPtr, Arg.var pDen.1, ()) fun rOne =>
                       .let_
                         { code := .cmp .eq i64 .bool rfl,
                           args := (Arg.var rOne.1, Arg.imm 0, ()) } fun bOne =>
                       .jnz (Arg.var bOne.1)
                         (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                            (Arg.var L.arenaPtr, Arg.imm 144, ()) fun sDen =>
                          .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                            (Arg.var L.arenaPtr, Arg.imm 80, ()) fun db =>
                          .let_
                            { code := .cmp .eq i64 .bool rfl,
                              args := (Arg.var sDen.1, Arg.imm 0, ()) } fun bd1 =>
                          .jnz (Arg.var bd1.1) (.ret (Arg.imm 0, ()))
                            (.let_
                               { code := .cmp .eq i64 .bool rfl,
                                 args := (Arg.var db.1, Arg.imm 0, ()) } fun bd2 =>
                             .jnz (Arg.var bd2.1) (.ret (Arg.imm 0, ()))
                               (caCertDenNzExpr ctx zPtr sDen.1 db.1 L.arenaPtr L.poolPtr
                                 Nx.nvars (Arg.imm 512) 0#64 Jden.1)))
                         (.jump Jden.1 ()))))
                 Blocks.nil)
                 fun Jex =>
                 .let_ { code := .and i64, args := (Arg.var cPiBv, Arg.imm 1, ()) } fun pAnd =>
                 .let_
                   { code := .cmp .ne i64 .bool rfl,
                     args := (Arg.var pAnd.1, Arg.imm 0, ()) } fun bOdd =>
                 .jnz (Arg.var bOdd.1) (.jump Jex.1 (Arg.imm 0xFFFFFFFFFFFFFFFF, ()))
                   (.jump Jex.1 (Arg.imm 3, ())))))) mlI := by
  obtain ⟨spP, fiP, qnP, hldSpP, hldFiP, _, hRatP, _⟩ :=
    caFullAt_load_fields hcsIWf hwfP
      (fperm% hmlI : (CaFullAt stI prod prodE ⋆ _) mlI)
  fbranch _hNoLog _hHasLog; · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
  fsteps_straight; refine wp_ld hldSpP ?_
  fbranch _hSpPNz hSpP0; · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
  refine wp_ld hldFiP ?_
  fbranch _hFiPNz hFiP0; · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
  obtain ⟨qP, hProdRat, _⟩ := hRatP hSpP0 hFiP0
  rw [hProdRat] at hmlI
  have hmlIRat := hmlI; simp only [CaFullAt] at hmlIRat
  obtain ⟨mRat, mOR, huR, hdR, ⟨qnH, qdH, hRC, hQNum, hQDen⟩, hOR⟩ := sep_iff.mp
    (fperm% hmlIRat : (BigRat.AtRat stI (prod + 16#64) qP ⋆ _) mlI)
  have hRFlat := sep_iff.mpr ⟨mRat, mOR, huR, hdR, hRC, hOR⟩
  have hldQNum : loadVal mlI i64 (prod + 16#64) = some qnH :=
    loadVal_cell64 (fperm% hRFlat)
  have hldQDen : loadVal mlI i64 (prod + 24#64) = some qdH := by
    have h :=
      loadVal_cell64 (fperm% hRFlat : (cell64 (prod + 16#64 + 8#64) qdH ⋆ _) mlI)
    rwa [show prod + 16#64 + 8#64 = prod + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  refine wp_join_state1 (α := Int) (proj := encodeInline)
    (fun expZ m0 => m0 = mlI ∧ expZ = if (cPiBv &&& 1#64) ≠ 0#64 then (-1 : Int) else 1)
    (fun _ expZ m0 ⟨hm0, hexpEq⟩ => by
      subst m0; simp only [Blocks.get]; fsteps_straight
      obtain ⟨Fp, hSpP, _, _⟩ :=
        caCtxFullAt_split_pool (fperm% hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)
      have hDenExp : BigInt.Denotes stI (encodeInline expZ) expZ :=
        Or.inl ⟨by rw [hexpEq]; split <;> (unfold isInlineInt; decide), rfl⟩
      refine wp_ld hldQNum ?_
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stI, qP.num, expZ, _, hStepI.1, hQNum, hDenExp, fperm% hSpP, ?_⟩
      dsimp only; fsteps_straight; fbranch _hNumNe hNumEq
      · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
      have hQNumEq : qP.num = expZ := cmpInt64_eq_zero_iff.mp hNumEq
      fsteps_straight; refine wp_ld hldQDen ?_
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stI, (qP.den : Int), 1, _, hStepI.1, hQDen, cdl_denotes_inline_one, fperm% hSpP, ?_⟩
      dsimp only; fsteps_straight; fbranch _hDenNe hDenEq
      · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
      have hQDenEq : qP.den = 1 := Int.ofNat.inj (cmpInt64_eq_zero_iff.mp hDenEq)
      have hExpS1 : cs.LogNonzero →
          caComplexExp (evalMpolyC Nx
            ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env) = (1, 0) :=
        fun hLN => by
          rcases hExpI hLN with ⟨_, hSp⟩ | ⟨pVal, hpDen, hpExp⟩
          · rw [hProdRat] at hSp; cases hSp
          · rw [hProdRat] at hpDen; simp only [caDen] at hpDen
            have hpEq : pVal = (CReal.ofRat qP, 0) := (Option.some.inj hpDen).symm
            have hqVal : qP = (expZ : Rat) := Rat.ext (by simp [hQNumEq]) (by simp [hQDenEq])
            rw [hpExp, hpEq, hqVal, hexpEq]
            split
            · have hN1 : CReal.ofRat ((-1 : Int) : Rat) = -1 := by
                rw [Rat.intCast_neg, Rat.intCast_one, CReal.ofRat_neg, CReal.ofRat_one]
              rw [hN1]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
            · have hP1 : CReal.ofRat ((1 : Int) : Rat) = 1 := by
                rw [Rat.intCast_one, CReal.ofRat_one]
              rw [hP1]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      have hfiLt0 : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
      let PEx : Mem 64 → Prop := CaFullAt stI prod (.rat qP) ⋆ CaFullSlot base ⋆ CaFullSlot pw
      refine wp_join0 (fun mD => ∃ stD arD csD, CaStep st stD ar arD cs csD ∧
          evalMpolyC Dx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env ≠ (0, 0) ∧
          (CaCtxFullAt L ctx stD arD csD ⋆ CaReadPre L stD csD zPtr (.mpolyQ fi Nx Dx) R ⋆ PEx) mD)
        (fun _ mD ⟨stD, arD, csD, hStepD, hDenNz, hmD⟩ => by
          simp only [Blocks.get]
          refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepD.2.2.1 rfl 144#64 rfl (by decide)
            (fperm% hmD) (fun sNum arA mA harA hExtA hmA => ?_)
          refine wp_ca_arena_alloc_opt (al := 80) hAlloc harA rfl 80#64 rfl (by decide)
            (fperm% hmA) (fun sb arB mB harB hExtB hmB => ?_)
          refine wp_ca_arena_alloc_opt (al := 40) hAlloc harB rfl 40#64 rfl (by decide)
            (fperm% hmB) (fun arP arC mC harC hExtC hmC => ?_)
          refine wp_ca_arena_alloc_opt (al := 40) hAlloc harC rfl 40#64 rfl (by decide)
            (fperm% hmC) (fun aiP arD2 mD2 harD2 hExtD2 hmD2 => ?_)
          refine wp_ca_arena_alloc_opt (al := 40) hAlloc harD2 rfl 40#64 rfl (by decide)
            (fperm% hmD2) (fun oneB arE mE harE hExtE hmE => ?_)
          have hExtDE := ArenaState.Extends.trans hExtA (ArenaState.Extends.trans hExtB
            (ArenaState.Extends.trans hExtC (ArenaState.Extends.trans hExtD2 hExtE)))
          have hStepE := CaStep.trans hStepD (CaStep.of_arena hStepD.1 harE hExtDE)
          have hFailE : Q (0#64, ()) mE := hRet0 stD arE csD _ mE hStepE (fperm% hmE)
          fbranch _h1 hs1Nz; · exact hFailE
          fbranch _h2 hs2Nz; · exact hFailE
          fbranch _h3 hs3Nz; · exact hFailE
          fbranch _h4 hs4Nz; · exact hFailE
          fbranch _h5 hs5Nz; · exact hFailE
          simp only [show sNum ≠ 0#64 from hs1Nz, show sb ≠ 0#64 from hs2Nz,
            show arP ≠ 0#64 from hs3Nz, show aiP ≠ 0#64 from hs4Nz,
            show oneB ≠ 0#64 from hs5Nz, ↓reduceIte] at hmE
          have hGetFD : csD.fields[fi]? = some (.mpoly es ideal isVieta sc vp) := by
            rw [hStepD.2.2.2.2.1.2.2.2.2.1 fi hfiLt0, hGetF]
          exact caLogCand_arb_cert Γ hT hInit hMpOne hArbOne hEvalAcb hArbAbs hArbLt
            hStepE hGetF hGetFD hnvN hnvLt hCanN hU32N hesLt hDenNz hExpS1
            (fperm% hmE) hRet0 hRet1)
        (fun Jden hJden => by
          fsteps_straight
          obtain ⟨FPR, hSpPR⟩ := caCtxFullAt_split_pool_reads (m := mlI) (PExtra := PEx)
            (by dsimp only [PEx]; fperm hmlI)
          refine wp_call_spec hMpIsOne ?_; dsimp only [vals, Arg.val]
          refine ⟨stI, Dx, FPR, hStepI.1, ?_, ?_⟩
          · have h1 := sep_mono (P' := fun mR => FmpzMpolyReads stI mR (zPtr + 104#64) Dx ∧ FPR mR)
              (fun _ ⟨hRd, hF⟩ => ⟨by simpa only [BitVec.add_assoc,
                show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hRd.2.2.2.2.2, hF⟩)
              (fperm% hSpPR :
                ((fun mR => CaReads stI mR zPtr (.mpolyQ fi Nx Dx) ∧ FPR mR) ⋆ _) mlI)
            rw [sep_comm]; exact h1
          dsimp only; fbranch hNotOne hIsOne
          · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepI.2.2.1 rfl 144#64 rfl (by decide)
              (fperm% hmlI) (fun sDen ar1 m1 har1 hExt1 hm1 => ?_)
            refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
              (fperm% hm1) (fun db ar2 m2 har2 hExt2 hm2 => ?_)
            have hStep2 := CaStep.trans hStepI
              (CaStep.of_arena hStepI.1 har2 (ArenaState.Extends.trans hExt1 hExt2))
            have hFail2 : Q (0#64, ()) m2 :=
              hRet0 stI ar2 csI _ m2 hStep2 (fperm% hm2)
            fbranch _hd1 hd1Nz; · exact hFail2
            fbranch _hd2 hd2Nz; · exact hFail2
            simp only [show sDen ≠ 0#64 from hd1Nz, show db ≠ 0#64 from hd2Nz, ↓reduceIte] at hm2
            rw [hnvN.trans hnvD.symm]
            exact caCertDenNz_wp Γ hInit hMpOne hEvalAcb hAcbZ hStep2 hGetFI hnvD
              (by rwa [hnvD, ← hnvN])
              hCanD hU32D hesLt (by decide) (PExtra := PEx)
              (by dsimp only [PEx]; fperm hm2) hRet0
              (fun st' ar' cs' m' hSt' hNz hm' => hJden m' ⟨st', ar', cs', hSt', hNz, hm'⟩)
          · fsteps_straight
            have hDx1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩] := by
              by_cases h1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]
              · exact h1
              · simp [h1] at hIsOne
            exact hJden mlI ⟨stI, arI, csI, hStepI, evalMpolyC_is_one_ne_zero Dx _ hDx1,
              by dsimp only [PEx]; fperm hmlI⟩))
    (fun Jex hJex => by
      fsteps_straight; fbranch hOdd hEven
      · fsteps_straight
        exact hJex (-1 : Int) mlI ⟨rfl, by split <;> first | rfl | exact absurd hOdd ‹_›⟩
      · fsteps_straight
        exact hJex 1 mlI ⟨rfl, by split <;> first | rfl | exact absurd hEven ‹_›⟩)

private theorem caLogCand_wp_nonmpoly (Γ : Env)
    {L : CaCtxLayout} {ctx zPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hwfX : CaElemWf cs x)
    (hNon : (∃ tag, x = .special tag) ∨ (∃ q, x = .rat q) ∨ (∃ fi poly, x = .nf fi poly))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs zPtr x R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → cs.LogNonzero → caDen cs.toRef x = some (0, 0)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ ca_check_log_lincomb_zero_cand.body (ctx, zPtr, ()) m Q X := by
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hRet0 : Q (0#64, ()) m := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hm
    exact hQ 0#64 st ar cs m (Or.inl rfl) (CaStep.refl cs hst har)
      (fun h => absurd h (by decide)) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m zPtr x := caReadable_to_caReads_full hm
  obtain ⟨spX, hldSpX, hspX⟩ :=
    caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  dsimp only [Func.wp, ca_check_log_lincomb_zero_cand, ca_check_log_lincomb_zero_cand_body]
  fsteps_straight; refine wp_ld hldSpX ?_
  fbranch hspNz hsp0; · fsteps_straight; exact hRet0
  rcases hNon with ⟨tag, rfl⟩ | ⟨q, rfl⟩ | ⟨fi, poly, rfl⟩
  · exact absurd (hspX.mpr ⟨tag, rfl⟩) (by rw [hsp0]; exact fun h => h rfl)
  · obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hf0 : 0 < cs.fields.length := (List.getElem?_eq_some_iff.mp hcsWf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_elem_dc hf0
      (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hF0Eq : cs.fields[0]'hf0 = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem hf0).symm.trans hcsWf.2.2.2.2.1)
    rw [hF0Eq] at hF0; simp only [CaFieldFullAt, Nat.mul_zero, BitVec.add_zero] at hF0
    fsteps_straight
    refine wp_ld (caCtxFullAt_load_fields hm) ?_
    refine wp_ld hRdX.1 ?_; fsteps_straight
    rw [show L.fieldsPtr + 0#64 * 96 = L.fieldsPtr by bv_normalize]
    refine wp_ld (loadVal_cell64 (fperm% hF0)) ?_; fguard; fsteps_straight; exact hRet0
  · rcases hwfX with ⟨hfiLt, ⟨ext0, nfMod, hGetF⟩, _⟩
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hFf⟩ := caFieldArrayAt_split_elem_dc hfiLt
      (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hFEq : cs.fields[fi]'hfiLt = .nf ext0 nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hFf
    obtain ⟨mF, mOF, huF, hdF, ⟨_, hFC⟩, hOF⟩ := sep_iff.mp hFf
    have hFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFC, hOF⟩
    fsteps_straight
    refine wp_ld (caCtxFullAt_load_fields hm) ?_
    refine wp_ld hRdX.1 ?_; fsteps_straight
    rw [show BitVec.ofNat 64 fi * 96 = BitVec.ofNat 64 (96 * fi) from bv64_mul_96_dc fi]
    refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fguard; fsteps_straight; exact hRet0

private theorem caLogCand_ld_exp_elem {ePtrI : BitVec 64} {Nx : FmpzMpoly} {i v : Nat}
    {eTailI : List (BitVec 32)} {F : Mem 64 → Prop} {mSubI mlI : Mem 64}
    (hSubI : memSub mSubI mlI) (hCanN : mpolyIsCanonical Nx) (hU32N : mpolyExpsU32 Nx.terms)
    (hiLtN : i < Nx.terms.length) (hvLtN : v < Nx.nvars)
    (hCells : (array (t := i32) ePtrI (mpolyEncodeExps Nx.terms ++ eTailI) ⋆ F) mSubI) :
    have htiLen : (Nx.terms[i]'hiLtN).exp.length = Nx.nvars :=
      (hCanN.1 _ (List.getElem_mem hiLtN)).2
    (Nx.terms[i]'hiLtN).exp[v]'(htiLen.symm ▸ hvLtN) < 2 ^ 32 ∧
    loadVal mlI i32 (ePtrI + BitVec.ofNat 64 (4 * (i * Nx.nvars + v))) =
      some (BitVec.ofNat 32 ((Nx.terms[i]'hiLtN).exp[v]'(htiLen.symm ▸ hvLtN))) := by
  have htiLen : (Nx.terms[i]'hiLtN).exp.length = Nx.nvars := (hCanN.1 _ (List.getElem_mem hiLtN)).2
  have hEncLen : (mpolyEncodeExps Nx.terms).length = Nx.terms.length * Nx.nvars :=
    mpolyEncodeExps_length_dc (fun u hu => (hCanN.1 u hu).2)
  have hivLt : i * Nx.nvars + v < (mpolyEncodeExps Nx.terms).length := by
    rw [hEncLen]
    have h1 : i * Nx.nvars + v < (i + 1) * Nx.nvars := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hvLtN _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right Nx.nvars (Nat.succ_le_of_lt hiLtN))
  refine ⟨hU32N _ (List.getElem_mem hiLtN) _ (List.getElem_mem (htiLen.symm ▸ hvLtN)), ?_⟩
  have h := loadVal_array (t := i32) (by decide) (i := i * Nx.nvars + v)
    (Nat.lt_of_lt_of_le hivLt (by rw [List.length_append]; exact Nat.le_add_right _ _)) hCells
  rw [List.getElem_append_left hivLt,
    mpolyEncodeExps_getElem_dc (fun u hu => (hCanN.1 u hu).2) hiLtN hvLtN hivLt] at h
  exact loadVal_of_memSub hSubI h

theorem ca_check_log_lincomb_zero_cand_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec) (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hPowSi : Γ.Has "ca_pow_si" caPowSiFullSpec) (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hExtIsI : Γ.Has "ca_ext_is_i" caExtIsIFullSpec) (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec) (hArbOne : Γ.Has "arb_one" arbOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hArbAbs : Γ.Has "arb_abs" arbAbsSpec) (hArbLt : Γ.Has "arb_lt" arbLtSpec) :
    ∀ xs m Q X, caCheckLogLincombZeroCandFullSpec xs m Q X →
      Func.wp Γ ca_check_log_lincomb_zero_cand.body xs m Q X := by
  rintro ⟨ctx, zPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  cases x with
  | special tag => exact caLogCand_wp_nonmpoly Γ hst har hwfX (Or.inl ⟨tag, rfl⟩) hm hQ
  | rat q => exact caLogCand_wp_nonmpoly Γ hst har hwfX (Or.inr (Or.inl ⟨q, rfl⟩)) hm hQ
  | nf fi poly => exact caLogCand_wp_nonmpoly Γ hst har hwfX (Or.inr (Or.inr ⟨fi, poly, rfl⟩)) hm hQ
  | mpolyQ fi Nx Dx =>
    have hcsWf : cs.Wf L :=
      (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
    have hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
      exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
        (fun h => absurd h (by decide)) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
    have hRet1 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (cs.LogNonzero → caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (1#64, ()) m' := fun st' ar' cs' P m' hSt' hSound hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
      exact hQ 1#64 st' arF cs' m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
        (fun _ => hSound) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
    have hRdX : CaReads st m zPtr (.mpolyQ fi Nx Dx) := caReadable_to_caReads_full hm
    dsimp only [Func.wp, ca_check_log_lincomb_zero_cand, ca_check_log_lincomb_zero_cand_body]
    fsteps_straight; refine wp_ld hRdX.2.1 ?_; fguard; fsteps_straight
    rcases hwfX with ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
    have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    have hFldWf := hcsWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt); rw [hFEq] at hFldWf
    rcases hFldWf.2 with ⟨hesLt, hesLenLt, _, _, _, hesPos⟩
    obtain ⟨_, hUnp⟩ := caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hFf⟩ := caFieldArrayAt_split_elem_dc hfiLt (fperm% hUnp)
    rw [hFEq] at hFf
    obtain ⟨mF, mOF, huF, hdF, ⟨_, _, _, _, _, _, _, hFC⟩, hOF⟩ := sep_iff.mp hFf
    have hFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFC, hOF⟩
    obtain ⟨mSub0, hSub0, cP0, eP0, hs0, cT0, eT0, hCanN, _, hhsL0, hallL0, _, _, hCells0⟩ :=
      hRdX.2.2.2.2.1
    dsimp only at hCanN hhsL0 hallL0 hCells0
    have hldLen0 : loadVal m i64 (zPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) := by
      have h := loadVal_of_memSub hSub0 (loadVal_cell64 (fperm% hCells0 :
        (cell64 (zPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mSub0))
      rwa [show zPtr + 64#64 + 16#64 = zPtr + 80#64 by rw [BitVec.add_assoc]; rfl] at h
    have hldNv0 : loadVal m i64 (zPtr + 64#64 + 32#64) = some (BitVec.ofNat 64 Nx.nvars) :=
      loadVal_of_memSub hSub0 (loadVal_cell64 (fperm% hCells0 :
        (cell64 (zPtr + 64#64 + 32#64) (BitVec.ofNat 64 Nx.nvars) ⋆ _) mSub0))
    refine wp_ld (caCtxFullAt_load_fields hm) (wp_ld hRdX.1 ?_); fsteps_straight
    rw [show BitVec.ofNat 64 fi * 96 = BitVec.ofNat 64 (96 * fi) from bv64_mul_96_dc fi]
    refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_; fguard; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hFlat)) ?_
    fbranch _hvietaNz hvieta0
    · fsteps_straight; exact hRet0 st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)
    have hNotVieta : isVieta = false := by
      cases isVieta <;> first | rfl | exact absurd hvieta0 (by decide)
    subst hNotVieta; fsteps_straight; refine wp_ld hldLen0 ?_
    fbranch hlen0 hlenNz
    · fsteps_straight; exact hRet0 st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)
    refine wp_ld (caCtxFullAt_load_poly hm) ?_; fsteps_straight
    refine wp_ld (caCtxFullAt_load_arena hm) (wp_ld (caCtxFullAt_load_poly hm)
      (wp_ld (caCtxFullAt_load_pool hm) ?_))
    fsteps_straight; refine wp_ld hldNv0 ?_
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
      (fun prod ar1 m1 har1 hExt1 hm1 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
      (fperm% hm1) (fun base ar2 m2 har2 hExt2 hm2 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
      (fperm% hm2) (fun pw ar3 m3 har3 hExt3 hm3 => ?_)
    have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
    have hFailA : Q (0#64, ()) m3 :=
      hRet0 st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (fperm% hm3)
    fbranch hp0 hpNz; · exact hFailA
    fbranch hb0 hbNz; · exact hFailA
    fbranch hw0 hwNz; · exact hFailA
    simp only [show prod ≠ 0#64 from hpNz, show base ≠ 0#64 from hbNz,
      show pw ≠ 0#64 from hwNz, ↓reduceIte] at hm3
    fsep_apply! [fun {p m} (h : region p 144 m) => caHdrSlot_to_caFullSlot h] at hm3
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar3, cs, _, hst, har3, fperm% hm3, fun ar4 m4 har4 hExt4 hm4 => ?_⟩
    dsimp only
    have hStep04 := CaStep.of_arena (cs := cs) hst har4 (ArenaState.Extends.trans hExt03 hExt4)
    have hlenLt : Nx.terms.length < 2 ^ 56 :=
      Nat.lt_of_le_of_lt (hhsL0 ▸ Nat.le_add_right hs0.length cT0.length) hallL0
    have hnvLt : Nx.nvars < 2 ^ 24 := hnvN.symm ▸ hesLenLt
    have hlenNat : (BitVec.ofNat 64 Nx.terms.length).toNat = Nx.terms.length :=
      cdl_bv64_ofNat_le_lt56 (Nat.le_refl _) hlenLt
    have hnvNat : (BitVec.ofNat 64 Nx.nvars).toNat = Nx.nvars :=
      cdl_bv64_ofNat_le_lt56 (Nat.le_refl _) (Nat.lt_trans hnvLt (by decide))
    let env := ((CaFieldEntry.mpoly es ideal false sc vp).toRef cs.exts).env
    let termVal : MpolyTerm → CComplex := fun t =>
      CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0) (evalMonomialCAux env 0 t.exp)
    let sumPref : Nat → CComplex := fun k =>
      (Nx.terms.take k).foldl (fun a t => CComplex.cAdd a (termVal t)) (0, 0)
    let InvI : Nat × BitVec 64 × BitVec 64 × PoolState × ArenaState × CaCtxState × CaElemRef →
      Prop :=
      fun ⟨i, hasLog, cPiBv, stI, arI, csI, prodE⟩ =>
        i ≤ Nx.terms.length ∧ CaStep st stI ar arI cs csI ∧ CaElemWf csI prodE ∧
        (cs.LogNonzero →
          (∃ tag, prodE = .special tag) ∨
          (∃ pVal, caDen csI.toRef prodE = some pVal ∧
            caComplexExp (sumPref i) =
              CComplex.cMul pVal (if (cPiBv &&& 1#64) ≠ 0#64 then (-1, 0) else (1, 0))))
    let MemI : Nat × BitVec 64 × BitVec 64 × PoolState × ArenaState × CaCtxState × CaElemRef →
      Mem 64 → Prop :=
      fun ⟨_, _, _, stI, arI, csI, prodE⟩ =>
        CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI prod prodE ⋆ CaFullSlot base ⋆ CaFullSlot pw ⋆
        CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R
    refine wp_while_record
      (α := Nat × BitVec 64 × BitVec 64 × PoolState × ArenaState × CaCtxState × CaElemRef)
      (proj := fun s => (s.2.1, s.2.2.1, BitVec.ofNat 64 s.1, ()))
      (μ := fun s => Nx.terms.length - s.1) InvI MemI emp
      (fun Ji hJi => by
        fsteps_straight
        refine hJi (0, 0#64, 0#64, st, ar4, cs, .rat 1) m4
          ⟨Nat.zero_le _, hStep04, trivial, fun _ => Or.inr ⟨(1, 0), ?_, ?_⟩⟩
          (by dsimp only [MemI]; fperm hm4)
        · simp [caDen, CReal.ofRat_one]
        · simp only [sumPref, List.take_zero, List.foldl_nil, hT.caComplexExp_zero,
            show ((0#64 : BitVec 64) &&& 1#64 ≠ 0#64) ↔ False by decide, ↓reduceIte]
          apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind)
      (fun Ji ⟨i, hasLog, cPiBv, stI, arI, csI, prodE⟩ mlI
        ⟨hiLe, hStepI, hwfP, hExpI⟩ hmlI ihI => ?_)
    have hiNat : (BitVec.ofNat 64 i).toNat = i := cdl_bv64_ofNat_le_lt56 hiLe hlenLt
    have hcsIWf : csI.Wf L :=
      (caCtxFullAt_unpack
        (by dsimp only [MemI] at hmlI; fperm hmlI :
          (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)).1
    simp only [Blocks.get]; dsimp only [MemI] at hmlI; fsteps_straight
    have hRdI : CaReads stI mlI zPtr (.mpolyQ fi Nx Dx) := by
      obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp
        (fperm% hmlI :
          ((CaCtxFullAt L ctx stI arI csI ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆ _) mlI)
      exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
    obtain
      ⟨mSubI, hSubI, cPtrI, ePtrI, hsI, cTailI, eTailI, _, _, hhsLI, hallLI, hetLI, hLDI,
        hCellsI⟩ := hRdI.2.2.2.2.1
    dsimp only at hhsLI hallLI hetLI hLDI hCellsI
    have hldLenI : loadVal mlI i64 (zPtr + 64#64 + 16#64) =
        some (BitVec.ofNat 64 Nx.terms.length) :=
      loadVal_of_memSub hSubI (loadVal_cell64 (fperm% hCellsI :
        (cell64 (zPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mSubI))
    refine wp_ld hldLenI ?_
    fbranch hiLt hiGe
    · have hiLtN : i < Nx.terms.length := by rw [hiNat, hlenNat] at hiLt; exact hiLt
      have hiHs : i < hsI.length := hhsLI.symm ▸ hiLtN
      let ti := Nx.terms[i]'hiLtN
      have htiLen : ti.exp.length = Nx.nvars := (hCanN.1 ti (List.getElem_mem hiLtN)).2
      have hldCi : loadVal mlI i64 (cPtrI + BitVec.ofNat 64 (8 * i)) = some (hsI[i]'hiHs) := by
        have h := loadVal_array64 (i := i)
          (Nat.lt_of_lt_of_le hiHs (by rw [List.length_append]; exact Nat.le_add_right _ _))
          (fperm% hCellsI : (array64 cPtrI (hsI ++ cTailI) ⋆ _) mSubI)
        rw [List.getElem_append_left hiHs] at h; exact loadVal_of_memSub hSubI h
      fsteps_straight
      refine wp_ld (loadVal_of_memSub hSubI
        (loadVal_cell64 (fperm% hCellsI : (cell64 (zPtr + 64#64) cPtrI ⋆ _) mSubI))) ?_
      fsteps_straight
      rw [show BitVec.ofNat 64 i * 8 = BitVec.ofNat 64 (8 * i) from bv64_mul_8_eq i]
      refine wp_ld hldCi ?_
      fbranch hciEven hciOdd
      · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
      have hDenCi : BigInt.Denotes stI (hsI[i]'hiHs) ti.coeff := by
        have h0 := bigIntListDenotes_getElem hLDI i hiHs (by simp; exact hiLtN)
        simp only [List.getElem_map] at h0; exact h0
      obtain ⟨_, hmToInt⟩ := bigInt_denotes_inline_sshiftRight hDenCi hciOdd
      let mBv : BitVec 64 := (hsI[i]'hiHs).sshiftRight 1
      have hGetFI : csI.fields[fi]? = some (.mpoly es ideal false sc vp) := by
        rw [hStepI.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
      have hfiLtI : fi < csI.fields.length := (List.getElem?_eq_some_iff.mp hGetFI).1
      have hFEqI : csI.fields[fi]'hfiLtI = .mpoly es ideal false sc vp :=
        Option.some.inj ((List.getElem?_eq_getElem hfiLtI).symm.trans hGetFI)
      obtain ⟨_, hUI⟩ :=
        caCtxFullAt_unpack (fperm% hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)
      obtain ⟨_, hFI⟩ :=
        caFieldArrayAt_split_elem_dc hfiLtI
          (fperm% hUI : (CaFieldArrayAt stI L.fieldsPtr csI.fields ⋆ _) mlI)
      rw [hFEqI] at hFI
      obtain ⟨mFI, mOFI, huFI, hdFI, ⟨epI, _, _, _, _, _, _, hCFI⟩, hOFI⟩ := sep_iff.mp hFI
      have hFlatFI := sep_iff.mpr ⟨mFI, mOFI, huFI, hdFI, hCFI, hOFI⟩
      -- Inner read-only scan loop `v = 0 .. Nx.nvars`
      let ScanInv : Nat × Nat × Nat × Nat × Nat → Prop := fun ⟨v, logV, piC, iC, oth⟩ =>
        v ≤ Nx.nvars ∧ logV ≤ Nx.nvars ∧ (logV < Nx.nvars → logV < v) ∧ piC ≤ v ∧ iC ≤ v ∧ oth ≤ 1 ∧
        (oth = 0 → ∀ (hlg : logV < Nx.nvars),
          ∃ eL : CaExtEntry, cs.exts[es[logV]'(hnvN ▸ hlg)]? = some eL ∧
            (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg)) ∧
        (oth = 0 →
          let M := evalMonomialCAux env 0 (ti.exp.take v)
          (logV = Nx.nvars ∧ piC = 0 ∧ iC = 0 → M = (1, 0)) ∧
          (∀ (hlg : logV < Nx.nvars), piC = 0 → iC = 0 →
            ∃ eL : CaExtEntry, cs.exts[es[logV]'(hnvN ▸ hlg)]? = some eL ∧
              (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg) ∧ M = eL.kind.denote) ∧
          (logV = Nx.nvars ∧ piC = 1 ∧ iC = 0 → M = (cPi, 0)) ∧
          (logV = Nx.nvars ∧ piC = 0 ∧ iC = 1 → ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = eI) ∧
          (logV = Nx.nvars ∧ piC = 1 ∧ iC = 1 →
            ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = CComplex.cMul eI (cPi, 0)))
      refine wp_while_record
        (α := Nat × Nat × Nat × Nat × Nat)
        (proj := fun s => (BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2.1,
          BitVec.ofNat 64 s.2.2.2.1, BitVec.ofNat 64 s.2.2.2.2, BitVec.ofNat 64 s.1, ()))
        (μ := fun s => Nx.nvars - s.1) ScanInv (fun _ m0 => m0 = mlI) emp
        (fun Jv hJv => by
          fsteps_straight
          exact hJv (0, Nx.nvars, 0, 0, 0) mlI
            ⟨Nat.zero_le _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _),
             Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
             fun _ h => absurd h (Nat.lt_irrefl _),
             fun _ => ⟨fun _ => rfl, fun h _ _ => absurd h (Nat.lt_irrefl _),
               fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2 (by decide),
               fun h => absurd h.2.1 (by decide)⟩⟩
            (by rw [sep_emp]))
        (fun Jv ⟨v, logV, piC, iC, oth⟩ mlV
          ⟨hvLe, hlgLe, hlgLtV, hpiLe, hiCLe, hothLe, hScanLog, hScan⟩ hmlV ihV => ?_)
      have hmlVEq : mlV = mlI := by rw [sep_emp] at hmlV; exact hmlV
      subst mlV
      have hvNat : (BitVec.ofNat 64 v).toNat = v :=
        cdl_bv64_ofNat_le_lt56 hvLe (Nat.lt_trans hnvLt (by decide))
      simp only [Blocks.get]
      fbranch hvLt hvGe
      · have hvLtN : v < Nx.nvars := by rw [hvNat, hnvNat] at hvLt; exact hvLt
        have hvExp : v < ti.exp.length := htiLen.symm ▸ hvLtN
        obtain ⟨hevLt, hldEv⟩ := caLogCand_ld_exp_elem hSubI hCanN hU32N hiLtN hvLtN
          (fperm% hCellsI)
        fsteps_straight
        have hldEPtrI : loadVal mlI i64 (zPtr + 64#64 + 8#64) = some ePtrI :=
          loadVal_of_memSub hSubI (loadVal_cell64 (fperm% hCellsI :
            (cell64 (zPtr + 64#64 + 8#64) ePtrI ⋆ _) mSubI))
        refine wp_ld hldEPtrI ?_; fsteps_straight
        rw [bv64_mul_add_dc i Nx.nvars v,
          show BitVec.ofNat 64 (i * Nx.nvars + v) * 4 =
            BitVec.ofNat 64 (4 * (i * Nx.nvars + v)) from bv64_mul_4_dc _]
        refine wp_ld32 hldEv ?_
        refine wp_join_state (α := Nat × Nat × Nat × Nat)
          (proj := fun s =>
            (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2.1,
              BitVec.ofNat 64 s.2.2.2, ()))
          (fun s m0 => m0 = mlI ∧ ScanInv (v + 1, s.1, s.2.1, s.2.2.1, s.2.2.2))
          (fun _ ⟨lg1, pi1, i1, o1⟩ m0 ⟨hm0, hInv1⟩ => by
            subst m0; simp only [Blocks.get]; fsteps_straight; rw [fk_ofNat_succ]
            exact ihV (v + 1, lg1, pi1, i1, o1) mlI
              (Nat.sub_lt_sub_left hvLtN (Nat.lt_succ_self v)) hInv1 (by rw [sep_emp]))
          (fun Jv1 hJv1 => ?_)
        fbranch heNz heZ
        · have hvEs : v < es.length := hnvN ▸ hvLtN
          have heIdxLt : es[v]'hvEs < cs.exts.length := hesLt _ (List.getElem_mem hvEs)
          obtain ⟨eV0, eVI, hGetV0, hGetVI, hKindEqV, _, _, _⟩ :=
            hStepI.2.2.2.2.1.2.2.2.1 (es[v]'hvEs) heIdxLt
          have hEvLtI : es[v]'hvEs < csI.exts.length :=
            (List.getElem?_eq_some_iff.mp hGetVI).1
          have hEvEqI : csI.exts[es[v]'hvEs]'hEvLtI = eVI :=
            Option.some.inj ((List.getElem?_eq_getElem hEvLtI).symm.trans hGetVI)
          have hEvBv : (BitVec.ofNat 64 (es[v]'hvEs)).toNat = es[v]'hvEs :=
            cdl_bv64_ofNat_le_lt56 (Nat.le_trans (Nat.le_of_lt heIdxLt) hcsWf.2.1)
              (Nat.lt_trans hcsWf.1.2.2.2.2.1 (by decide))
          have hldEidx : loadVal mlI i64 (epI + BitVec.ofNat 64 (8 * v)) =
            some (BitVec.ofNat 64 (es[v]'hvEs)) := by
            have h :=
              loadVal_array64 (i := v) (by rw [List.length_map]; exact hvEs)
              (fperm% hFlatFI : (array64 epI (es.map (BitVec.ofNat 64)) ⋆ _) mlI)
            simpa only [List.getElem_map] using h
          obtain ⟨_, hExI⟩ := caExtArrayAt_split_elem hEvLtI
            (fperm% hUI : (CaExtArrayAt stI L.extsPtr csI.exts ⋆ _) mlI)
          rw [hEvEqI] at hExI
          obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hEC⟩, hOE⟩ := sep_iff.mp hExI
          have hFlatE := sep_iff.mpr ⟨mE, mOE, huE, hdE, hEC, hOE⟩
          have hldKind : loadVal mlI i64 (L.extsPtr + BitVec.ofNat 64 (224 * es[v]'hvEs)) =
              some (caExtTag eV0.kind) := by
            rw [← hKindEqV]; exact loadVal_cell64 (fperm% hFlatE)
          fsteps_straight
          refine wp_ld (loadVal_cell64 (fperm% hFlatFI)) ?_; fsteps_straight
          rw [show BitVec.ofNat 64 v * 8 = BitVec.ofNat 64 (8 * v) from bv64_mul_8_eq v]
          refine wp_ld hldEidx ?_; fsteps_straight
          refine wp_ld (caCtxFullAt_load_exts (fperm% hmlI)) ?_; fsteps_straight
          rw [show BitVec.ofNat 64 (es[v]'hvEs) * 224 =
            BitVec.ofNat 64 (224 * es[v]'hvEs) from bv64_mul_224_eq _]
          refine wp_ld hldKind ?_
          have hEnvV : env v = eV0.kind.denote := caLogCand_env_eq hvEs hGetV0
          have heVWf : eV0.WfAt cs (es[v]'hvEs) := by
            have h0 := hcsWf.2.2.2.2.2.1 (es[v]'hvEs) heIdxLt
            rwa [Option.some.inj ((List.getElem?_eq_getElem heIdxLt).symm.trans hGetV0)] at h0
          exact caLogCand_scan_step Γ hExtIsI hStepI.1 hStepI.2.2.1 hvLtN hnvLt hlgLe hlgLtV
            hpiLe hiCLe hothLe htiLen rfl hevLt hnvN.symm hGetV0 heVWf hGetVI hKindEqV hEvBv hEnvV
            hScanLog hScan (fperm% hmlI)
            (fun lg1 pi1 i1 o1 h1 h2 h3 h4 h5 h6 h7 =>
              hJv1 (lg1, pi1, i1, o1) mlI
                ⟨rfl, Nat.succ_le_of_lt hvLtN, h1, h2, h3, h4, h5, h6, h7⟩)
        · fsteps_straight
          have he0 : ti.exp[v]'hvExp = 0 := by
            have := congrArg BitVec.toNat heZ
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt] at this
          refine hJv1 (logV, piC, iC, oth) mlI
            ⟨rfl, Nat.succ_le_of_lt hvLtN, hlgLe, fun h => Nat.lt_succ_of_lt (hlgLtV h),
             Nat.le_succ_of_le hpiLe, Nat.le_succ_of_le hiCLe, hothLe, hScanLog, fun ho0 => ?_⟩
          have hSp : evalMonomialCAux env 0 (ti.exp.take (v + 1)) =
            evalMonomialCAux env 0 (ti.exp.take v) := by
            have h := evalMonomialCAux_split_dc env 0 ti.exp v hvExp
            rw [Nat.zero_add, he0] at h; rw [h]; simp only [caComplexPow]
            apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
          rw [hSp]; exact hScan ho0
      · -- Inner scan loop finished (`v = Nx.nvars`): classify term `i`!
        have hvEq : v = Nx.nvars := by rw [hvNat, hnvNat] at hvGe; exact Nat.le_antisymm hvLe hvGe
        subst v
        have hTakeAll : ti.exp.take Nx.nvars = ti.exp := by rw [← htiLen, List.take_length]
        have hSumStep : sumPref (i + 1) = CComplex.cAdd (sumPref i) (termVal ti) := by
          simp only [sumPref, List.take_succ_eq_append_getElem hiLtN, List.foldl_append,
            List.foldl_cons, List.foldl_nil]; rfl
        have hnvLt56 : Nx.nvars < 2 ^ 56 := Nat.lt_trans hnvLt (by decide)
        have hOthNat := cdl_bv64_ofNat_le_lt56 hothLe (by decide)
        have hlgNat := cdl_bv64_ofNat_le_lt56 hlgLe hnvLt56
        have hpiNat := cdl_bv64_ofNat_le_lt56 hpiLe hnvLt56
        have hiCNat := cdl_bv64_ofNat_le_lt56 hiCLe hnvLt56
        fbranch hothNz hoth0
        · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
        have hOthEq0 : oth = 0 := by
          have := congrArg BitVec.toNat hoth0; rw [hOthNat] at this; exact this
        refine wp_join_state
          (α := BitVec 64 × BitVec 64 × PoolState × ArenaState × CaCtxState × CaElemRef)
          (proj := fun s => (s.1, s.2.1, ()))
          (fun s m0 => InvI (i + 1, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) ∧
            (MemI (i + 1, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) ⋆ emp) m0)
          (fun _ ⟨hl1, cp1, st1, ar1, cs1, pr1⟩ m0 ⟨hInv1, hMem1⟩ => by
            simp only [Blocks.get]; fsteps_straight; rw [fk_ofNat_succ]
            exact ihI (i + 1, hl1, cp1, st1, ar1, cs1, pr1) m0
              (Nat.sub_lt_sub_left hiLtN (Nat.lt_succ_self i)) hInv1 hMem1)
          (fun Jterm hJterm => ?_)
        refine wp_join0 (fun m0 => m0 = mlI) (fun _ m0 hm0 => by
          subst m0; simp only [Blocks.get]
          fbranch hlgEqN _hlgNe
          · fbranch hpi1 _hpiNe
            · fbranch hi1 _hiNe
              · fsteps_straight
                have hlgEq : logV = Nx.nvars := by
                  have := congrArg BitVec.toNat hlgEqN; rwa [hlgNat, hnvNat] at this
                have hpiEq : piC = 1 := by have := congrArg BitVec.toNat hpi1; rwa [hpiNat] at this
                have hiCEq : iC = 1 := by have := congrArg BitVec.toNat hi1; rwa [hiCNat] at this
                refine hJterm (hasLog, cPiBv + mBv, stI, arI, csI, prodE) mlI
                  ⟨⟨Nat.succ_le_of_lt hiLtN, hStepI, hwfP, fun hLN => ?_⟩,
                    by dsimp only [MemI]; fperm hmlI⟩
                rcases hExpI hLN with hSp | ⟨pVal, hpDen, hpExp⟩
                · exact Or.inl hSp
                · right; refine ⟨pVal, hpDen, ?_⟩
                  obtain ⟨eI, heI, hMEq⟩ := (hScan hOthEq0).2.2.2.2 ⟨hlgEq, hpiEq, hiCEq⟩
                  rw [hTakeAll] at hMEq
                  rw [hSumStep, hT.caComplexExp_add, hpExp]
                  have hTermExp : caComplexExp (termVal ti) =
                      if ti.coeff % 2 = 0 then (1, 0) else (-1, 0) := by
                    dsimp only [termVal]; rw [hMEq]; exact hT.caComplexExp_pm_i_pi_int heI ti.coeff
                  rw [hTermExp, caLogCand_parity_mul hmToInt]
              · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
            · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
          · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI))
          (fun Jelse hJelse => ?_)
        fbranch hlgLt _hlgGe
        · fbranch hpi0 _hpiNz
          · fbranch hi0 _hiNz
            · have hlgLtN : logV < Nx.nvars := by rw [hlgNat, hnvNat] at hlgLt; exact hlgLt
              have hlgEs : logV < es.length := hnvN ▸ hlgLtN
              have hpiEq0 : piC = 0 := by have := congrArg BitVec.toNat hpi0; rwa [hpiNat] at this
              have hiCEq0 : iC = 0 := by have := congrArg BitVec.toNat hi0; rwa [hiCNat] at this
              fbranch _hLo _hLoOk
              · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
              fbranch _hHi _hHiOk
              · fsteps_straight; exact hRet0 stI arI csI _ mlI hStepI (fperm% hmlI)
              have heIdxLt : es[logV]'hlgEs < cs.exts.length :=
                hesLt _ (List.getElem_mem hlgEs)
              obtain ⟨eL0, eLI, hGetL0, hGetLI, hKindEqL, _, _, _⟩ :=
                hStepI.2.2.2.2.1.2.2.2.1 (es[logV]'hlgEs) heIdxLt
              have hldEl : loadVal mlI i64 (epI + BitVec.ofNat 64 (8 * logV)) =
                some (BitVec.ofNat 64 (es[logV]'hlgEs)) := by
                have h :=
                  loadVal_array64 (i := logV) (by rw [List.length_map]; exact hlgEs)
                  (fperm% hFlatFI : (array64 epI (es.map (BitVec.ofNat 64)) ⋆ _) mlI)
                simpa only [List.getElem_map] using h
              fsteps_straight
              refine wp_ld (caCtxFullAt_load_exts (fperm% hmlI)) ?_; fsteps_straight
              refine wp_ld (loadVal_cell64 (fperm% hFlatFI)) ?_; fsteps_straight
              rw [show BitVec.ofNat 64 logV * 8 =
                BitVec.ofNat 64 (8 * logV) from bv64_mul_8_eq logV]
              refine wp_ld hldEl ?_; fsteps_straight
              rw [show BitVec.ofNat 64 (es[logV]'hlgEs) * 224 =
                BitVec.ofNat 64 (224 * es[logV]'hlgEs) from bv64_mul_224_eq _]
              refine wp_join0 (fun mB => ∃ stB arB csB baseE,
                  CaStep st stB ar arB cs csB ∧ csI.Extends csB ∧ stI.Extends stB ∧
                  CaElemWf csB baseE ∧
                  (cs.LogNonzero →
                    ∃ aVal, aVal ≠ (0, 0) ∧ caDen csB.toRef baseE = some aVal ∧
                      eL0.kind.denote = caComplexLog aVal) ∧
                  (CaCtxFullAt L ctx stB arB csB ⋆ CaFullAt stB prod prodE ⋆
                    CaFullAt stB base baseE ⋆
                   CaFullSlot pw ⋆ CaReadPre L stB csB zPtr (.mpolyQ fi Nx Dx) R) mB)
                (fun _ mB ⟨stB, arB, csB, baseE, hStepB, hcsIB, _, hwfB, hDenB, hmB⟩ => by
                  simp only [Blocks.get]
                  refine caLogCand_pow_mul_wp Γ hT hPowSi hMul hcsIWf hStepB hcsIB hiLtN hmToInt
                    hwfP hwfB (by
                      obtain ⟨eL', hGetL', _, hMEq⟩ := (hScan hOthEq0).2.1 hlgLtN hpiEq0 hiCEq0
                      have heEq : eL' = eL0 := Option.some.inj (hGetL'.symm.trans hGetL0)
                      rwa [hTakeAll, heEq] at hMEq)
                    hDenB hExpI hmB hRet0
                    (fun stM arM csM prod1 mM hStM hwfM hExpM hmM =>
                      hJterm (1#64, cPiBv, stM, arM, csM, prod1) mM
                        ⟨⟨Nat.succ_le_of_lt hiLtN, hStM, hwfM, hExpM⟩,
                         by dsimp only [MemI]; fperm hmM⟩))
                (fun Jbase hJbase => by
                  obtain ⟨eL', hGetL', hLogK'⟩ := hScanLog hOthEq0 hlgLtN
                  have heEq : eL' = eL0 := Option.some.inj (hGetL'.symm.trans hGetL0)
                  rw [heEq] at hLogK'
                  exact caLogCand_load_base_wp Γ hT hSetSi hCopy hcsIWf hStepI hGetL0 hGetLI
                    hKindEqL hLogK' (fperm% hmlI) hRet0
                    (fun stB arB csB baseE mB h1 h2 h3 h4 h5 h6 =>
                      hJbase mB ⟨stB, arB, csB, baseE, h1, h2, h3, h4, h5, h6⟩))
            · fsteps_straight; exact hJelse mlI rfl
          · fsteps_straight; exact hJelse mlI rfl
        · fsteps_straight; exact hJelse mlI rfl
    · have hiEq : i = Nx.terms.length := by
        rw [hiNat, hlenNat] at hiGe; exact Nat.le_antisymm hiLe hiGe
      subst i
      have hSumAll : sumPref Nx.terms.length = evalMpolyC Nx env := by
        simp only [sumPref, List.take_length, evalMpolyC]; rfl
      have hGetFI : csI.fields[fi]? = some (.mpoly es ideal false sc vp) := by
        rw [hStepI.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
      exact caLogCand_finish_wp (base := base) (pw := pw) (mlI := mlI) Γ hT hAlloc hInit hCmp
        hMpIsOne hMpOne hArbOne hEvalAcb hAcbZ hArbAbs hArbLt hcsIWf hStepI hGetF hGetFI hnvN hnvD
        hnvLt hCanN hCanQ.2.2.1 hU32N hU32D hesLt hwfP
        (fun hLN => by simpa only [hSumAll] using hExpI hLN)
        (fperm% hmlI) hRet0 hRet1

#assert_std3 ca_check_log_lincomb_zero_cand_wp

end

end LeanQbe.T.Examples.Flint.Proofs
