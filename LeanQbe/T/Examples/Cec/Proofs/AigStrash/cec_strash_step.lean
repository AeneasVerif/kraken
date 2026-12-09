module

public import LeanQbe.T.Examples.Cec.Src.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_strash_step
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_mk_and
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.StrashLemmas
import LeanQbe.T.Examples.Cec.Model.Strash

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Proofs.Common

private def cecMkAndAtSpec : Spec [i64, i32, i32] [i32] :=
  fun (cxPtr, lhs, rhs, ()) m Q _ =>
    ∃ s newW ht ng R,
      StrashInv s newW ht ng ∧
      (Eq ((toCecCtx s).At cxPtr) ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆ R) m ∧
      ∀ out s' newW' ht' ng' m',
        StrashInv s' newW' ht' ng' →
        StrashHdrPreserved s s' →
        NgExtends ng ng' →
        (Eq ((toCecCtx s').At cxPtr) ⋆ array64 s'.new_aig newW' ⋆
        array (t := i32) s'.ht ht' ⋆ R) m' →
        (out ≠ cecNone32 → MkAndPost ng ng' ⟨lhs⟩ ⟨rhs⟩ ⟨out⟩) →
        Q (out, ()) m'

private theorem ss_substInv_of_pres {sL s1 : CecCtxState} {subL : List (BitVec 32)}
    (hPres : StrashHdrPreserved sL s1) (hSubst : SubstInv sL subL) : SubstInv s1 subL := by
  rcases hSubst with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [← hPres.1]
  exact ⟨h1, h2, h3, h4, h5, fun i hi =>
    let ⟨v, hv1, hv2⟩ := h6 i hi
    ⟨v, hv1, Nat.lt_of_lt_of_le hv2 hPres.2⟩⟩

private theorem ss_substOk_of_pres {orig ngL ng1 : Bitblast.Ref.Aig} {sL s1 : CecCtxState}
    {subL : List (BitVec 32)} (hPres : StrashHdrPreserved sL s1)
    (hOkL : Model.SubstOk orig ngL (List.map UInt32.ofBitVec subL).toArray sL.cur.toNat)
    (hwf1 : ng1.Wf) (hExt1 : NgExtends ngL ng1) :
    Model.SubstOk orig ng1 (List.map UInt32.ofBitVec subL).toArray s1.cur.toNat := by
  have hCur1 : s1.cur = sL.cur := by rw [← hPres.1]
  rw [hCur1]
  refine ⟨hOkL.orig_wf, hwf1, hExt1.1.trans hOkL.atoms_eq,
    hOkL.cur_ge, hOkL.cur_le, hOkL.subst_sz, ?_, ?_⟩
  · intro n hn
    have hBd := hOkL.subst_bd n hn
    rw [← hExt1.1] at hBd
    have := hExt1.2.1; omega
  · intro n hn ρ
    have hBd := hOkL.subst_bd n hn
    have hDiv : ((List.map UInt32.ofBitVec subL).toArray.getD n 0).toNat / 2 <
        ngL.A + 1 + ngL.nodes.size := by
      simpa [Nat.shiftRight_eq_div_pow] using hBd
    rw [hExt1.2.2 _ hDiv ρ, hOkL.subst_ok n hn ρ]

private theorem ss_lit_lt_sub {l : UInt32} {cur subLen : Nat}
    (hb : l.toNat / 2 < cur) (hc : cur < subLen) : (l.toBitVec >>> 1).toNat < subLen := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change l.toNat / 2 < subLen; omega

private theorem ss_cur_add1_bounds {cur stop cur0 origLen : Nat} {c : BitVec 32}
    (hcEq : c.toNat = cur) (hLo : cur0 ≤ cur) (hLt : cur < stop)
    (hStop : stop ≤ origLen) (hMax : origLen < cecMaxNodesNat) :
    (c + 1#32).toNat = cur + 1 ∧ cur0 ≤ cur + 1 ∧ cur + 1 ≤ stop ∧
      stop - (cur + 1) < stop - cur ∧ cur < origLen := by
  have hCeil : cecMaxNodesNat < 2 ^ 32 := by decide
  have hAdd : (c + 1#32).toNat = cur + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, hcEq,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨hAdd, by omega, by omega, by omega, by omega⟩

private theorem ss_eq_of_le_not_lt {a b : BitVec 32} (h1 : a.toNat ≤ b.toNat)
    (h2 : ¬ a.toNat < b.toNat) : a = b := BitVec.eq_of_toNat_eq (by omega)

public theorem cec_strash_step_wp (Γ : Env)
    (hSubst : Γ.Has "cec_subst_lit" cecSubstLitSpec)
    (hMkAnd : Γ.Has "cec_mk_and" cecMkAndSpec) :
    ∀ xs m Q X, cecStrashStepSpec xs m Q X → Func.wp Γ cec_strash_step_body xs m Q X := by
  rintro ⟨cx, stopNode, ⟨⟩⟩ m Q X
    ⟨s, origW, newW, sub, ht, orig, ng, R, hOrig, hStrash, hSubstInv, hOk, hMem, hQ⟩
  have hMem0 := hMem
  have hNgRefl : NgExtends ng ng := by simp [NgExtends]
  have hMkAndAt : Γ.Has "cec_mk_and" cecMkAndAtSpec := by
    rintro ⟨cx', lhs', rhs', ⟨⟩⟩ m' Q' X' ⟨s', newW', ht', ng', R', hI', hM', hQ'⟩
    refine hMkAnd (cx', lhs', rhs', ()) m' Q' X' ⟨s', newW', ht', ng', R', hI', ?_, ?_⟩
    · rw [strashStateMem, cecCtxMem_eq_At]
      exact hM'
    · intro out s'' newW'' ht'' ng'' m'' hI'' hP'' hE'' hM'' hPost''
      rw [strashStateMem, cecCtxMem_eq_At] at hM''
      exact hQ' out s'' newW'' ht'' ng'' m'' hI'' hP'' hE'' hM'' hPost''
  rw [strashStepMem, cecCtxMem_eq_At] at hMem
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ false s newW sub ht ng m hStrash hSubstInv rfl hOk hNgRefl hMem0
          (fun h => by cases h)
    · ftactic =>
        exact hQ false s newW sub ht ng m hStrash hSubstInv rfl hOk hNgRefl hMem0
          (fun h => by cases h)
    · floop
        ghost (sL : CecCtxState) (newWL : List (BitVec 64))
          (subL : List (BitVec 32)) (htL : List (BitVec 32)) (ngL : Bitblast.Ref.Aig)
        inv (hEqL : { s with cur := sL.cur, new_len := sL.new_len } = sL)
            (hStrashL : StrashInv sL newWL htL ngL)
            (hSubstL : SubstInv sL subL)
            (hOkL : Model.SubstOk orig ngL (List.map UInt32.ofBitVec subL).toArray sL.cur.toNat)
            (hExtL : NgExtends ng ngL)
            (hCurLo : s.cur.toNat ≤ sL.cur.toNat)
            (hCurHi : sL.cur.toNat ≤ stopNode.toNat)
        mem (Eq ((toCecCtx sL).At cx) ⋆ array64 s.orig_aig origW ⋆
          array64 s.new_aig newWL ⋆ array (t := i32) s.subst subL ⋆ array (t := i32) s.ht htL ⋆ R)
        decreasing (stopNode.toNat - sL.cur.toNat)
      · fsteps
        ftactic =>
          exact ⟨(s, newW, sub, ht, ng), rfl, hStrash, hSubstInv, hOk, hNgRefl,
            Nat.le_refl _, Nat.le_of_not_lt ‹¬ stopNode.toNat < s.cur.toNat›, hMem⟩
      · fsteps
        · ftactic =>
            have hOrigLen : origW.length = s.orig_len.toNat := hOrig.2.2.2.2.1
            have hSubLen : subL.length = s.orig_len.toNat := by
              have := hSubstL.1; rw [← hEqL] at this; exact this
            have hStopLe : stopNode.toNat ≤ s.orig_len.toNat :=
              Nat.not_lt.mp ‹¬ s.orig_len.toNat < stopNode.toNat›
            have hCurLtOrig : sL.cur.toNat < s.orig_len.toNat :=
              Nat.lt_of_lt_of_le ‹sL.cur.toNat < stopNode.toNat› hStopLe
            have hCurOrig : sL.cur.toNat < origW.length := hOrigLen.symm ▸ hCurLtOrig
            have hPiLt : s.n_pi.toNat + 1 ≤ sL.cur.toNat := by
              have := hSubstL.2.1; rw [← hEqL] at this; exact this
            have ⟨gate, hGate, hWord, hB1, hB2⟩ :=
              hOrig.2.2.2.2.2 sL.cur.toNat (hOrig.2.1 ▸ hPiLt) hCurLtOrig
            have hOrigAt : origW[sL.cur.toNat] = encodeGate64 gate.fst gate.snd := by
              have hGet := hWord
              rw [List.getElem?_eq_getElem hCurOrig, Option.some.injEq] at hGet
              exact hGet
            have hDecLo : BitVec.setWidth 32 (origW[sL.cur.toNat] &&& 4294967295#64) =
                gate.fst.toBitVec := by
              rw [hOrigAt]; exact decodeLo_encodeGate64 gate.fst gate.snd
            have hDecHi : BitVec.setWidth 32 (origW[sL.cur.toNat] >>> (32 : Nat)) =
                gate.snd.toBitVec := by
              rw [hOrigAt]; exact decodeHi_encodeGate64 gate.fst gate.snd
            have hIdx1 : (gate.fst.toBitVec >>> 1).toNat < subL.length :=
              ss_lit_lt_sub hB1 (hSubLen.symm ▸ hCurLtOrig)
            have hIdx2 : (gate.snd.toBitVec >>> 1).toNat < subL.length :=
              ss_lit_lt_sub hB2 (hSubLen.symm ▸ hCurLtOrig)
            have hW1 : subL[(gate.fst.toBitVec >>> 1).toNat]? =
                some subL[(gate.fst.toBitVec >>> 1).toNat] := List.getElem?_eq_getElem hIdx1
            have hW2 : subL[(gate.snd.toBitVec >>> 1).toNat]? =
                some subL[(gate.snd.toBitVec >>> 1).toNat] := List.getElem?_eq_getElem hIdx2
          fsteps
          ftactic =>
            dsimp only
            rw [show (4294967295 : BitVec 64) = 4294967295#64 from rfl, hDecLo]
          fcall hSubst
          · ftactic =>
              rw [show (origW[sL.cur.toNat] >>> OfNat.ofNat 32) =
                (origW[sL.cur.toNat] >>> (32 : Nat)) from rfl, hDecHi]
            fcall hSubst
            · fcall hMkAndAt
              · fsteps
                · ftactic =>
                    rename_i out1 s1 newW1 ht1 ng1 m1 hStrash1 hPres1 hExt1 _
                    have hCur1 : s1.cur = sL.cur := by rw [← hPres1.1]
                    have hEq1 : { s with cur := s1.cur, new_len := s1.new_len } = s1 := by
                      have h := hPres1.1; rw [← hEqL] at h; rw [hCur1]; simpa using h
                    have hSubst1 := ss_substInv_of_pres hPres1 hSubstL
                    have hOk1 := ss_substOk_of_pres hPres1 hOkL hStrash1.1.1 hExt1
                    have hMem1 : (strashStepMem cx s1 origW newW1 subL ht1 ⋆ R) m1 := by
                      have h1 : s1.orig_aig = s.orig_aig := by rw [← hEq1]
                      have h2 : s1.subst = s.subst := by rw [← hEq1]
                      rw [strashStepMem, cecCtxMem_eq_At, h1, h2]
                      framecalc
                    exact hQ false s1 newW1 subL ht1 ng1 m1 hStrash1 hSubst1 hEq1 hOk1
                      (ngExtends_trans hExtL hExt1) hMem1 (fun h => by cases h)
                · ftactic =>
                    rename_i out1 s1 newW1 ht1 ng1 _ hStrash1 hPres1 hExt1 hPost1
                      _ pk hPk _ _ m2 hm2
                    have hNe : out1 ≠ cecNone32 := by simpa [cecNone32] using hc
                    have hP1 := hPost1 hNe
                    have hOutLt := lt_newLen_of_mkAndPost hStrash1 hP1 hNe
                    have hMax : sL.orig_len.toNat < cecMaxNodesNat := by
                      rw [← hEqL]; exact hOrig.2.2.2.1
                    have hStopLe : stopNode.toNat ≤ s.orig_len.toNat :=
                      Nat.not_lt.mp ‹¬ s.orig_len.toNat < BitVec.toNat stopNode›
                    have hCurLtStop : sL.cur.toNat < stopNode.toNat :=
                      ‹sL.cur.toNat < BitVec.toNat stopNode›
                    have ⟨hCurAdd, hLo1, hHi1, hDec1, hCurLtO⟩ :=
                      ss_cur_add1_bounds rfl hCurLo hCurLtStop hStopLe hOrig.2.2.2.1
                    have hCurOrigL : sL.cur.toNat < sL.orig_len.toNat := by
                      rw [← hEqL]; exact hCurLtO
                    let s2 := { s1 with cur := s1.cur + 1#32 }
                    have hEq1 : { s with cur := sL.cur, new_len := s1.new_len } = s1 := by
                      have h := hPres1.1; rw [← hEqL] at h; simpa using h
                    have hEq2 : { s with cur := s2.cur, new_len := s2.new_len } = s2 := by
                      change { s with cur := s1.cur + 1#32, new_len := s1.new_len } =
                        { s1 with cur := s1.cur + 1#32 }
                      rw [← hEq1]
                    have hCur1 : s1.cur = sL.cur := by rw [← hPres1.1]
                    have hPtrs : s1.new_aig = s.new_aig ∧ s1.ht = s.ht := by
                      rw [← hPres1.1, ← hEqL]; exact ⟨rfl, rfl⟩
                    have hLhsEq := substLit_getElem subL gate.fst hW1
                    have hRhsEq := substLit_getElem subL gate.snd hW2
                    have hSubst2 := substInv_step hPres1 hSubstL hCurOrigL hMax hOutLt
                    have hCurOrigN : sL.cur.toNat < orig.A + 1 + orig.nodes.size :=
                      hOrig.2.2.1 ▸ hCurLtO
                    have hMaxOrig : orig.A + 1 + orig.nodes.size < cecMaxNodesNat :=
                      hOrig.2.2.1 ▸ hOrig.2.2.2.1
                    have hOk2 := substOk_step hOkL hStrash1.1.1 hExt1 hCurOrigN hMaxOrig
                      hGate hB1 hB2 hLhsEq hRhsEq hP1 hNe
                    have hStrash2 : StrashInv s2 newW1 ht1 ng1 := strashInv_set_cur hStrash1 _
                    have hExt2 := ngExtends_trans hExtL hExt1
                    refine ⟨(s2, newW1, subL.set sL.cur.toNat out1, ht1, ng1),
                      ⟨hEq2, hStrash2, hSubst2, ?_, hExt2, ?_, ?_, ?_⟩, ?_⟩
                    · simpa [s2, hCur1, hCurAdd] using hOk2
                    · dsimp only [s2]; rw [hCur1, hCurAdd]; exact hLo1
                    · dsimp only [s2]; rw [hCur1, hCurAdd]; exact hHi1
                    · rw [← hCur1, ← toCecCtx_set_cur] at hm2
                      change (Eq ((toCecCtx s2).At cx) ⋆ array64 s.orig_aig origW ⋆
                        array64 s.new_aig newW1 ⋆
                        array (t := i32) s.subst (subL.set sL.cur.toNat out1) ⋆
                        array (t := i32) s.ht ht1 ⋆ R) m2
                      rw [← hPtrs.1, ← hPtrs.2, ← hPk]
                      framecalc
                    · dsimp only [s2]; rw [hCur1, hCurAdd]; exact hDec1
        · ftactic =>
            have hCurEq : sL.cur = stopNode :=
              ss_eq_of_le_not_lt hCurHi ‹¬ sL.cur.toNat < stopNode.toNat›
            have hMem' : (strashStepMem cx sL origW newWL subL htL ⋆ R) mL := by
              have h1 : sL.orig_aig = s.orig_aig := by rw [← hEqL]
              have h2 : sL.new_aig = s.new_aig := by rw [← hEqL]
              have h3 : sL.subst = s.subst := by rw [← hEqL]
              have h4 : sL.ht = s.ht := by rw [← hEqL]
              rw [strashStepMem, cecCtxMem_eq_At, h1, h2, h3, h4]
              exact hm
            exact hQ true sL newWL subL htL ngL mL hStrashL hSubstL hEqL hOkL hExtL hMem'
              (fun _ => ⟨hCurEq, Nat.le_trans hCurLo hCurHi,
                Nat.le_of_not_lt ‹¬ s.orig_len.toNat < stopNode.toNat›⟩)

end LeanQbe.T.Examples.Cec.Proofs.AigStrash
