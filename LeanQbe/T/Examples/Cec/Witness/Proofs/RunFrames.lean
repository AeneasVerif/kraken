/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Src.Check
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Check
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for Frame Simulation Loop (`Cec/Witness/Proofs/RunFrames.lean`)

Proves `wc_run_frames_wp` against `wcRunFramesSpec` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Witness.Src.Check
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. Pure Trace-Prefix & Witness-Assembly Helpers -/

private theorem stateAt_eq_of_prefix (c : SeqCircuit) (s0 : Bits c.nReg)
    (tr1 tr2 : Nat → Bits c.nIn) :
    ∀ t : Nat, (∀ u < t, tr1 u = tr2 u) → stateAt c s0 tr1 t = stateAt c s0 tr2 t
  | 0, _ => rfl
  | t + 1, h => by
    have hPrev := stateAt_eq_of_prefix c s0 tr1 tr2 t (fun u hu => h u (by omega))
    have hCur := h t (by omega)
    simp only [stateAt, hPrev, hCur]

private def wcGroundFrame (I : Nat) (bits : Array (Option Bool)) : Bits I :=
  fun i => match bits.getD i.val none with | some b => b | none => false

private def wcGroundTraceOfAcc (I : Nat) (acc : Array (Array (Option Bool))) : Nat → Bits I :=
  fun u => wcGroundFrame I (acc.getD u #[])

private theorem wcGroundFrame_val_bytes {I : Nat} {bits : Array (Option Bool)}
    {a c : List UInt8} (hA : a.length = 1) (hBits : bits.size = I) (i : Fin I) :
    (a ++ wcBitsToBytes bits ++ c)[1 + i.val]? = some (wcBoolByte (wcGroundFrame I bits i)) := by
  have hi : i.val < bits.size := by omega
  have hLenB : (wcBitsToBytes bits).length = I := by rw [wcBitsToBytes_length, hBits]
  have hLt : 1 + i.val < (a ++ wcBitsToBytes bits ++ c).length := by
    simp only [List.length_append, hA, hLenB]; omega
  rw [List.getElem?_eq_getElem hLt,
    List.getElem_append_left (by simp only [List.length_append, hA, hLenB]; omega),
    List.getElem_append_right (by omega)]
  simp only [hA, Nat.add_sub_cancel_left, wcBitsToBytes, List.getElem_map, Array.getElem_toList]
  simp only [wcGroundFrame]
  rw [show bits.getD i.val none = bits[i.val]'hi by simp [Array.getD, hi]]
  cases bits[i.val]'hi with
  | none => rfl
  | some b => cases b <;> rfl

private theorem wcGroundTrace_eq_of_getElem? {I : Nat}
    {acc1 acc2 : Array (Array (Option Bool))} {u : Nat}
    (hEq : acc1[u]? = acc2[u]?) :
    wcGroundFrame I (acc1.getD u #[]) = wcGroundFrame I (acc2.getD u #[]) := by
  have hD : acc1.getD u #[] = acc2.getD u #[] := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, hEq]
  rw [hD]

private theorem wcGroundTrace_witness_eq {g : Aiger19} {prop : Nat}
    {init : Array (Option Bool)} {frames acc : Array (Array (Option Bool))} {u : Nat}
    (hEq : frames[u]? = acc[u]?) :
    Witness19.groundTrace g { prop := prop, init := init, frames := frames } u =
      wcGroundTraceOfAcc g.base.I acc u :=
  wcGroundTrace_eq_of_getElem? hEq

private theorem wcRun_step_inv {g : Aiger19} {witBs : List UInt8}
    {s0Bits : Bits g.base.L} {st : Bits g.base.L}
    {p6 pCur pNext t : Nat}
    {acc : Array (Array (Option Bool))} {bits : Array (Option Bool)}
    (hpLt : pCur < witBs.length) (hNDot : witBs[pCur]'hpLt ≠ 46)
    (hLine : parseWitBitsLine witBs g.base.I pCur = some (bits, pNext))
    (hAccSz : acc.size = t)
    (hFramesP : parseWitnessFramesAux witBs g.base.I p6 #[] =
      parseWitnessFramesAux witBs g.base.I pCur acc)
    (hStEq : st = stateAt g.base.toSeqCircuit s0Bits (wcGroundTraceOfAcc g.base.I acc) t)
    (hConsPrev : ∀ u < t, ∀ c ∈ g.cons.toList,
      g.base.evalLit (wcGroundTraceOfAcc g.base.I acc u)
        (stateAt g.base.toSeqCircuit s0Bits (wcGroundTraceOfAcc g.base.I acc) u) c = true)
    (hConsCur : ∀ c ∈ g.cons.toList,
      g.base.evalLit (wcGroundFrame g.base.I bits) st c = true) :
    let inp := wcGroundFrame g.base.I bits
    parseWitnessFramesAux witBs g.base.I p6 #[] =
      parseWitnessFramesAux witBs g.base.I pNext (acc.push bits) ∧
    g.base.toSeqCircuit.nextState inp st =
      stateAt g.base.toSeqCircuit s0Bits (wcGroundTraceOfAcc g.base.I (acc.push bits)) (t + 1) ∧
    (∀ u < t + 1, ∀ c ∈ g.cons.toList,
      g.base.evalLit (wcGroundTraceOfAcc g.base.I (acc.push bits) u)
        (stateAt g.base.toSeqCircuit s0Bits
          (wcGroundTraceOfAcc g.base.I (acc.push bits)) u) c = true) := by
  intro inp
  have hTrEq : ∀ u < t,
      wcGroundTraceOfAcc g.base.I (acc.push bits) u = wcGroundTraceOfAcc g.base.I acc u := by
    intro u hu
    exact wcGroundTrace_eq_of_getElem? (by
      rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_push_lt (by omega),
        ← Array.getElem?_eq_getElem (by omega)])
  have hTrT : wcGroundTraceOfAcc g.base.I (acc.push bits) t = inp := by
    dsimp only [wcGroundTraceOfAcc, inp]
    have hAt : (acc.push bits)[t]? = some bits := by
      subst hAccSz; rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]
    rw [Array.getD_eq_getD_getElem?, hAt, Option.getD_some]
  refine ⟨by rw [hFramesP, parseWitnessFramesAux_step hpLt hNDot hLine], ?_, ?_⟩
  · simp only [stateAt]
    rw [stateAt_eq_of_prefix g.base.toSeqCircuit s0Bits _ _ t hTrEq, ← hStEq, hTrT]
  · intro u hu c hc
    rw [stateAt_eq_of_prefix g.base.toSeqCircuit s0Bits _ _ u (fun k hk => hTrEq k (by omega))]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | hEq
    · rw [hTrEq u hlt]; exact hConsPrev u hlt c hc
    · subst hEq; rw [hTrT, ← hStEq]; exact hConsCur c hc

private theorem wcRun_hit_witness {g : Aiger19} {witBs : List UInt8}
    {p1 p2 p3 p4 p5 p6 : Nat} {prop32 : UInt32}
    {init : Array (Option Bool)} {acc frames : Array (Array (Option Bool))}
    {bits : Array (Option Bool)} {t : Nat}
    (hc1 : parseCh witBs 0 49 = some p1)
    (hc2 : parseCh witBs p1 10 = some p2)
    (hc3 : parseCh witBs p2 98 = some p3)
    (hd : parseDec witBs p3 = some (prop32, p4))
    (hc4 : parseCh witBs p4 10 = some p5)
    (hInit : parseWitBitsLine witBs g.base.L p5 = some (init, p6))
    (hFrames : parseWitnessFramesAux witBs g.base.I p6 #[] = some frames)
    (hPropLt : prop32.toNat < g.badLits.size)
    (hAccSz : acc.size = t)
    (hFrLe : (acc.push bits).size ≤ frames.size)
    (hFrPfx : ∀ u < (acc.push bits).size, frames[u]? = (acc.push bits)[u]?)
    (hCompat : Witness19.initCompat g { prop := 0, init := init, frames := #[] })
    (hConsPrev : ∀ u < t, ∀ c ∈ g.cons.toList,
      g.base.evalLit (wcGroundTraceOfAcc g.base.I acc u)
        (stateAt g.base.toSeqCircuit
          (Witness19.groundInit g { prop := 0, init := init, frames := #[] })
          (wcGroundTraceOfAcc g.base.I acc) u) c = true)
    (hConsCur : ∀ c ∈ g.cons.toList,
      g.base.evalLit (wcGroundFrame g.base.I bits)
        (stateAt g.base.toSeqCircuit
          (Witness19.groundInit g { prop := 0, init := init, frames := #[] })
          (wcGroundTraceOfAcc g.base.I acc) t) c = true)
    (hBadCur :
      g.base.evalLit (wcGroundFrame g.base.I bits)
        (stateAt g.base.toSeqCircuit
          (Witness19.groundInit g { prop := 0, init := init, frames := #[] })
          (wcGroundTraceOfAcc g.base.I acc) t) (g.badLits[prop32.toNat]'hPropLt) = true) :
    let w : Witness19 := { prop := prop32.toNat, init := init, frames := frames }
    parseWitness19 witBs g.base.I g.base.L = some w ∧
    t + 1 ≤ w.frames.size ∧
    WitnessHits g w t ∧
    g.BadReachableAt w.prop t := by
  intro w
  have hPw : parseWitness19 witBs g.base.I g.base.L = some w :=
    parseWitness19_of_stages hc1 hc2 hc3 hd hc4 hInit hFrames
  have hPushSz : (acc.push bits).size = t + 1 := by simp [hAccSz]
  have hTLe : t + 1 ≤ w.frames.size := by dsimp only [w]; omega
  have hInitEq : Witness19.groundInit g w =
      Witness19.groundInit g { prop := 0, init := init, frames := #[] } := rfl
  have hTrEqLt : ∀ u < t, w.groundTrace g u = wcGroundTraceOfAcc g.base.I acc u := by
    intro u hu
    have h1 := hFrPfx u (by omega)
    have h2 : (acc.push bits)[u]? = acc[u]? := by
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem_push_lt (by omega),
        ← Array.getElem?_eq_getElem (by omega)]
    exact wcGroundTrace_witness_eq (h1.trans h2)
  have hTrEqT : w.groundTrace g t = wcGroundFrame g.base.I bits := by
    have h1 := hFrPfx t (by omega)
    have h2 : (acc.push bits)[t]? = some bits := by
      subst hAccSz; rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]
    have hD : frames.getD t #[] = bits := by
      rw [Array.getD_eq_getD_getElem?, h1, h2, Option.getD_some]
    funext i
    simp only [Witness19.groundTrace, w, wcGroundFrame, hD]
    cases bits.getD i.val none <;> rfl
  have hStEqLe : ∀ u ≤ t,
      stateAt g.base.toSeqCircuit (w.groundInit g) (w.groundTrace g) u =
        stateAt g.base.toSeqCircuit
          (Witness19.groundInit g { prop := 0, init := init, frames := #[] })
          (wcGroundTraceOfAcc g.base.I acc) u := by
    intro u hu
    rw [hInitEq]
    exact stateAt_eq_of_prefix g.base.toSeqCircuit _ _ _ u (fun k hk => hTrEqLt k (by omega))
  have hHits : WitnessHits g w t := by
    refine ⟨hPropLt, by omega, hCompat, ?_, ?_⟩
    · intro u hu c hc
      rcases Nat.lt_or_eq_of_le hu with hlt | hEq
      · rw [hTrEqLt u hlt, hStEqLe u hu]; exact hConsPrev u hlt c hc
      · subst hEq; rw [hTrEqT, hStEqLe u (Nat.le_refl _)]; exact hConsCur c hc
    · rw [hTrEqT, hStEqLe t (Nat.le_refl _)]; exact hBadCur
  exact ⟨hPw, hTLe, hHits, witnessHits_badReachable hHits⟩

private theorem wcRun_badHit_of_ne_zero {g : AigerSeq} {inp : Bits g.I} {st : Bits g.L}
    {bl : UInt32} (hShr : (bl >>> 1).toNat < g.M + 1)
    (hNe : BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes
          (((wcEvalVals g inp st).drop (bl.toBitVec >>> 1#32).toNat).take 1))) ^^^
      BitVec.setWidth 32 (BitVec.setWidth 8 (bl.toBitVec &&& 1#32)) ≠ 0#32) :
    g.evalLit inp st bl = true := by
  have hLen : (wcEvalVals g inp st).length = g.M + 1 := wcEvalVals_length g inp st
  have hShrBv : (bl.toBitVec >>> 1#32).toNat < (wcEvalVals g inp st).length := by
    rw [hLen]; exact hShr
  have hByteB :
      BitVec.ofInt 8 (Int.ofBytes
        (((wcEvalVals g inp st).drop (bl.toBitVec >>> 1#32).toNat).take 1)) =
      ((wcEvalVals g inp st)[(bl >>> 1).toNat]'(by rw [hLen]; exact hShr)).toBitVec := by
    rw [FC.ofInt_ofBytes_take1 _ _ hShrBv]; rfl
  cases hb : g.evalLit inp st bl with
  | true => rfl
  | false =>
    exfalso; apply hNe
    have h0 :
        ((wcEvalVals g inp st)[(bl >>> 1).toNat]'(by rw [hLen]; exact hShr)) ^^^
          UInt8.ofBitVec ((bl.toBitVec &&& 1#32).setWidth 8) = 0 := by
      rw [wcEvalVals_lit g inp st hShr, hb]; rfl
    have hEq0 :
        (((wcEvalVals g inp st)[(bl >>> 1).toNat]'(by rw [hLen]; exact hShr)).toBitVec ^^^
          (bl.toBitVec &&& 1#32).setWidth 8) = 0#8 := by
      have hU := congrArg UInt8.toBitVec h0
      simpa [UInt8.toBitVec_xor] using hU
    rw [hByteB]
    exact bv32_zext_xor_eq_zero hEq0

private theorem wcRun_witLenFit {n : Nat} {w : BitVec 64} (h : w.toNat = n) : n ≤ 2 ^ 64 := by
  have := w.isLt; omega

private theorem wcRun_im_le {I L A M : Nat} (hM : M = I + L + A) : I ≤ M := by omega

private theorem wcRun_blShrLt {bl : UInt32} {M : Nat} (h : bl.toNat ≤ 2 * M + 1) :
    (bl >>> 1).toNat < M + 1 := by
  change bl.toNat / 2 < M + 1; omega

private theorem wcRun_val_split_bound {I M len : Nat} (hIM : I ≤ M) (hLen : len = M + 1) :
    1 + I ≤ len := by omega

private theorem wcRun_val1_len {I M : Nat} {curVal dst1 : List UInt8}
    (hIM : I ≤ M) (hVLen : curVal.length = M + 1) (hDst : dst1.length = I) :
    (curVal.take 1 ++ dst1 ++ curVal.drop (1 + I)).length = M + 1 := by
  simp [List.length_append, hDst, hVLen]; omega

private theorem wcRun_evalFit {M : Nat} {mBv : BitVec 32} (hGM : mBv.toNat = M) :
    M + 1 ≤ 2 ^ 64 := by
  have := mBv.isLt; omega

private theorem wcRun_sub_lt {pCur pNext witLen : Nat}
    (h1 : pCur < pNext) (h2 : pCur < witLen) : witLen - pNext < witLen - pCur := by omega

private def wcRunBadRest (s : WcCtxState) (g : Aiger19) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.bad (wcU32List g.badLits) ⋆ R

private def wcRunIterRest (s : WcCtxState) (g : Aiger19) (st : Bits g.base.L)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) s.cons (wcU32List g.cons) ⋆
    array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
    bytesMem s.state (wcBitsVecBytes st) ⋆ wcRunBadRest s g R

private def wcRunLoopRest (s : WcCtxState) (g : Aiger19) (curVal : List UInt8)
    (st : Bits g.base.L) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) s.cons (wcU32List g.cons) ⋆
    array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
    bytesMem s.val curVal ⋆ bytesMem s.state (wcBitsVecBytes st) ⋆ wcRunBadRest s g R

/-! ## 2. `wc_run_frames_wp` -/

private theorem wr_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

/-- FrameCalc V2 WP soundness for `wc_run_frames`. -/
public theorem wc_run_frames_wp (Γ : Env)
    (hParseBits : Γ.Has "wc_parse_bits" wcParseBitsSpec)
    (hEval : Γ.Has "wc_eval_frame" wcEvalFrameSpec)
    (hCons : Γ.Has "wc_check_cons" wcCheckConsSpec)
    (hStep : Γ.Has "wc_step_state" wcStepStateSpec)
    (hDrain : Γ.Has "wc_drain_frames" wcDrainFramesSpec) :
    ∀ xs m Q X, wcRunFramesSpec xs m Q X → Func.wp Γ wc_run_frames_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, g, witBs, val0, init, p1, p2, p3, p4, p5, p6, prop32, R,
    hwf, hWitLen, hWitFit, hGI, hGL, hGA, hGM, hGBad, hGCons, hVal0Len,
    hc1, hc2, hc3, hDec, hc4, hInitLine, hPropLt, hsProp, hsPos, hCompat, hm, hQ⟩
  have hWitLenFit : witBs.length ≤ 2 ^ 64 := wcRun_witLenFit hWitLen
  have hBaseWf : g.base.Wf := hwf.base_wf
  have hIM : s.I.toNat ≤ s.M.toNat :=
    wcRun_im_le (L := g.base.L) (A := g.base.A) (by rw [← hGM, ← hGI]; rfl)
  let bl : UInt32 := g.badLits[prop32.toNat]'hPropLt
  have hBlAt : (wcU32List g.badLits)[prop32.toNat]'(by rw [wcU32List_length]; exact hPropLt) =
      bl.toBitVec := by simp [wcU32List, bl, Array.getElem_toList]
  have hBlBd : bl.toNat ≤ 2 * g.base.M + 1 := hwf.badLits_bd _ hPropLt
  have hBlShrLt : (bl >>> 1).toNat < g.base.M + 1 := wcRun_blShrLt hBlBd
  let s0Bits : Bits g.base.L :=
    Witness19.groundInit g { prop := 0, init := init, frames := #[] }
  have hQRej : ∀ (sCur : WcCtxState) (valC stC : List UInt8) (mC : Mem 64),
      valC.length = g.base.M + 1 → stC.length = g.base.L →
      (∃ p', sCur = { s with wit_pos := p' }) →
      (wcCtxMem cx sCur ⋆ array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
        array (t := i32) s.cons (wcU32List g.cons) ⋆
        array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
        bytesMem s.val valC ⋆ bytesMem s.state stC ⋆ bytesMem s.wit_ptr witBs ⋆
        wcRunBadRest s g R) mC →
      Q (wcReject64, ()) mC := by
    intro sCur valC stC mC hV hS hP hmC
    unfold wcRunBadRest at hmC
    exact hQ wcReject64 sCur valC stC mC hV hS hP (Or.inr rfl) (fun h => by cases h)
      (wr_sep_of_eq hmC (by ac_rfl))
  have hBadLen : (wcU32List g.badLits).length = g.badLits.size := wcU32List_length _
  rw [wcCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    tactic =>
      have hmL0 : (wcCtxMem cx s ⋆ bytesMem s.wit_ptr witBs ⋆
          wcRunLoopRest s g val0 s0Bits R) m := by
        rw [← wcCtxMem_eq_At] at hm
        unfold wcRunLoopRest wcRunBadRest; exact wr_sep_of_eq hm (by ac_rfl)
      clear hm
      sym =>
        floop at mL
          ghost (sCur : WcCtxState) (pCur : BitVec 64) (curVal : List UInt8) (t : Nat)
            (acc : Array (Array (Option Bool))) (st : Bits g.base.L)
          inv
            (hsCur : sCur = { s with wit_pos := pCur })
            (hVLen : curVal.length = g.base.M + 1)
            (hAccSz : acc.size = t)
            (hFramesP : parseWitnessFramesAux witBs g.base.I p6 #[] =
              parseWitnessFramesAux witBs g.base.I pCur.toNat acc)
            (hStEq : st = stateAt g.base.toSeqCircuit s0Bits
              (wcGroundTraceOfAcc g.base.I acc) t)
            (hConsPrev : ∀ u < t, ∀ c ∈ g.cons.toList,
              g.base.evalLit (wcGroundTraceOfAcc g.base.I acc u)
                (stateAt g.base.toSeqCircuit s0Bits
                  (wcGroundTraceOfAcc g.base.I acc) u) c = true)
          mem
            (wcCtxMem cx sCur ⋆ bytesMem s.wit_ptr witBs ⋆ wcRunLoopRest s g curVal st R)
          decreasing (s.wit_len.toNat - sCur.wit_pos.toNat)
        · fsteps_nogrp
          ftactic =>
            exact ⟨(s, s.wit_pos, val0, 0, #[], s0Bits), rfl, hVal0Len, rfl,
              by rw [hsPos], rfl, fun _ hu => absurd hu (Nat.not_lt_zero _), hmL0⟩
        · tactic =>
            subst hsCur
            rw [wcCtxMem_eq_At] at hm
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hpLt : pCur.toNat < witBs.length := by
                    rw [← hWitLen]; exact ‹pCur.toNat < s.wit_len.toNat›
                  have hByteW :
                      BitVec.ofInt 8 (Int.ofBytes ((witBs.drop pCur.toNat).take 1)) =
                        (witBs[pCur.toNat]'hpLt).toBitVec :=
                    FC.ofInt_ofBytes_take1 witBs pCur.toNat hpLt
                  rw [bytesMem_eq_bytes s.wit_ptr witBs hWitLenFit] at hm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [← wcCtxMem_eq_At,
                          ← bytesMem_eq_bytes s.wit_ptr witBs hWitLenFit] at hm
                        unfold wcRunLoopRest at hm
                        exact hQRej _ curVal _ mL hVLen (wcBitsVecBytes_length st)
                          ⟨pCur, rfl⟩ (wr_sep_of_eq hm (by ac_rfl))
                    · tactic =>
                        have hNDot : witBs[pCur.toNat] ≠ 46 := by
                          intro h46; apply hc
                          have h46Eq : BitVec.setWidth 32 (46#8) = 46#32 := by decide
                          have hB46 : BitVec.ofInt 8 (Int.ofBytes
                              ((witBs.drop pCur.toNat).take 1)) = 46#8 := by
                            rw [hByteW, h46]; rfl
                          exact (congrArg (BitVec.setWidth 32) hB46).trans h46Eq
                        rw [← wcCtxMem_eq_At,
                          ← bytesMem_eq_bytes s.wit_ptr witBs hWitLenFit] at hm
                        have hmSplit := bytesMem_split3_val (I := s.I.toNat)
                          (wcRun_val_split_bound (hGM ▸ hIM) hVLen)
                          (by unfold wcRunLoopRest at hm; unfold wcRunIterRest
                              exact wr_sep_of_eq hm (by ac_rfl) :
                            (bytesMem s.val curVal ⋆
                              (wcCtxMem cx { s with wit_pos := pCur } ⋆
                                bytesMem s.wit_ptr witBs ⋆ wcRunIterRest s g st R)) mL)
                        clear hm
                        sym =>
                          fcall hParseBits using hmSplit
                          rename_i okB sB dst1 mB hDst1 hBT hBF
                          fsteps_nogrp
                          · tactic =>
                              obtain ⟨bits, pNext, hLine, hsBEq, hsBPos, hGt, hDst1Eq⟩ :=
                                hBT ‹okB = true›
                              have hsBS : sB = { s with wit_pos := BitVec.ofNat 64 pNext } := by
                                rw [hsBEq]
                              have hLine' : parseWitBitsLine witBs g.base.I pCur.toNat =
                                  some (bits, pNext) := by
                                rw [← hGI] at hLine; exact hLine
                              have hBitsSz : bits.size = g.base.I :=
                                (parseWitBitsLine_props hLine').1
                              let curVal1 := curVal.take 1 ++ dst1 ++ curVal.drop (1 + s.I.toNat)
                              have hV1Len : curVal1.length = g.base.M + 1 :=
                                wcRun_val1_len (hGM ▸ hIM) hVLen hDst1
                              have hmJoin := bytesMem_join3_val (I := s.I.toNat)
                                (by simp [hVLen]) hDst1
                                (by
                                  rw [show s.val + BitVec.ofNat 64 1 = s.val + 1#64 from rfl] at hm
                                  exact wr_sep_of_eq hm (by ac_rfl) :
                                  (bytesMem s.val (curVal.take 1) ⋆
                                    bytesMem (s.val + 1#64) dst1 ⋆
                                    bytesMem (s.val + 1#64 + BitVec.ofNat 64 s.I.toNat)
                                      (curVal.drop (1 + s.I.toNat)) ⋆
                                    (wcCtxMem cx sB ⋆ bytesMem s.wit_ptr witBs ⋆
                                      wcRunIterRest s g st R)) mB)
                              clear hm
                              have hmEv0 : (wcCtxMem cx sB ⋆
                                  array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
                                  bytesMem s.val curVal1 ⋆
                                  bytesMem s.state (wcBitsVecBytes st) ⋆
                                  (array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
                                    array (t := i32) s.cons (wcU32List g.cons) ⋆
                                    bytesMem s.wit_ptr witBs ⋆ wcRunBadRest s g R)) mB := by
                                unfold wcRunIterRest at hmJoin; dsimp only [curVal1]
                                exact wr_sep_of_eq hmJoin (by ac_rfl)
                              clear hmJoin
                              let inp : Bits g.base.I := wcGroundFrame g.base.I bits
                              have hInpBytes : ∀ i : Fin g.base.I,
                                  curVal1[1 + i.val]? = some (wcBoolByte (inp i)) := by
                                intro i; dsimp only [curVal1]; rw [hDst1Eq]
                                exact wcGroundFrame_val_bytes (by simp [hVLen]) hBitsSz i
                              sym =>
                                fcall hEval using hmEv0
                                rename_i mE
                                fcall hCons
                                rename_i okC hConsT
                                fsteps_nogrp
                                · tactic =>
                                    have hConsCur := hConsT ‹okC = true›
                                    have hEvalLen :
                                        (wcEvalVals g.base inp st).length = g.base.M + 1 :=
                                      wcEvalVals_length g.base inp st
                                    have hEvalFit :
                                        (wcEvalVals g.base inp st).length ≤ 2 ^ 64 :=
                                      hEvalLen.symm ▸ wcRun_evalFit hGM.symm
                                    rw [wcCtxMem_eq_At,
                                      bytesMem_eq_bytes s.val _ hEvalFit] at hm
                                    unfold wcRunBadRest at hm
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          rw [← wcCtxMem_eq_At,
                                            ← bytesMem_eq_bytes s.val _ hEvalFit] at hm
                                          have hBadHit : g.base.evalLit inp st bl = true :=
                                            wcRun_badHit_of_ne_zero hBlShrLt (by
                                              intro hEq0; apply hc
                                              simp +zetaDelta only [hsProp, UInt32.toNat_toBitVec,
                                                hBlAt]
                                              exact hEq0)
                                          have hmDr0 : (wcCtxMem cx sB ⋆ bytesMem s.wit_ptr witBs ⋆
                                              bytesMem s.val (wcEvalVals g.base inp st) ⋆
                                              wcRunIterRest s g st R) mE := by
                                            unfold wcRunIterRest wcRunBadRest
                                            exact wr_sep_of_eq hm (by ac_rfl)
                                          clear hm
                                          sym =>
                                            fcall hDrain using hmDr0
                                            rename_i okD sD valD mD hValD hDrainT pD hsDEq
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hsDS : sD = { s with wit_pos := pD } := by
                                                  rw [hsDEq, hsBS]
                                                obtain ⟨frames, hFrEq, hFrLe, hFrPfx⟩ :=
                                                  hDrainT ‹okD = true› (acc.push bits) (by simp)
                                                have hAllFr :
                                                    parseWitnessFramesAux witBs g.base.I p6 #[] =
                                                      some frames := by
                                                  rw [hFramesP,
                                                    parseWitnessFramesAux_step hpLt hNDot hLine',
                                                    ← hsBPos,
                                                    show g.base.I = sB.I.toNat by rw [hsBS, hGI]]
                                                  exact hFrEq
                                                have hWit := wcRun_hit_witness hc1 hc2 hc3 hDec
                                                  hc4 hInitLine hAllFr hPropLt hAccSz hFrLe hFrPfx
                                                  hCompat hConsPrev
                                                  (by rw [← hStEq]; exact hConsCur)
                                                  (by rw [← hStEq]; exact hBadHit)
                                                unfold wcRunIterRest wcRunBadRest at hm
                                                exact hQ wcSat64 sD valD _ mD
                                                  (by rw [hsBS] at hValD; rw [hGM]; exact hValD)
                                                  (wcBitsVecBytes_length st) ⟨pD, hsDS⟩
                                                  (Or.inl rfl)
                                                  (fun _ => ⟨_, t, hWit.1, hWit.2.1, hWit.2.2.1,
                                                    hWit.2.2.2⟩)
                                                  (wr_sep_of_eq hm (by ac_rfl))
                                            · ftactic =>
                                                have hsDS : sD = { s with wit_pos := pD } := by
                                                  rw [hsDEq, hsBS]
                                                exact hQRej sD valD _ mD
                                                  (by rw [hsBS] at hValD; rw [hGM]; exact hValD)
                                                  (wcBitsVecBytes_length st) ⟨pD, hsDS⟩
                                                  (by
                                                    unfold wcRunIterRest at hm
                                                    exact wr_sep_of_eq hm (by ac_rfl))
                                      · tactic =>
                                          rw [← wcCtxMem_eq_At,
                                            ← bytesMem_eq_bytes s.val _ hEvalFit] at hm
                                          have hStLen : (wcBitsVecBytes st).length = g.base.L :=
                                            wcBitsVecBytes_length st
                                          sym =>
                                            fcall hStep
                                            rename_i mS
                                            fsteps_nogrp
                                            ftactic =>
                                              obtain ⟨hFrN, hStN, hCnN⟩ := wcRun_step_inv hpLt
                                                hNDot hLine' hAccSz hFramesP hStEq hConsPrev
                                                hConsCur
                                              have hPosEq : (BitVec.ofNat 64 pNext).toNat = pNext :=
                                                by have h := hsBPos; rw [hsBS] at h; exact h
                                              let stNext : Bits g.base.L :=
                                                g.base.toSeqCircuit.nextState inp st
                                              have hm0 : (wcCtxMem cx sB ⋆
                                                  (array (t := i32) s.ands
                                                    (wcAndsFlat g.base.ands) ⋆
                                                    (bytesMem s.val (wcEvalVals g.base inp st) ⋆
                                                      (bytesMem s.state (wcBitsVecBytes stNext) ⋆
                                                        (array (t := i32) s.lnxt
                                                          (wcU32List g.base.latchNext) ⋆
                                                          (array (t := i32) s.cons
                                                            (wcU32List g.cons) ⋆
                                                            (bytesMem s.wit_ptr witBs ⋆
                                                              (array (t := i32) s.bad
                                                                (wcU32List g.badLits) ⋆ R))))))))
                                                  mS := hm
                                              have hm' : (wcCtxMem cx sB ⋆
                                                  bytesMem s.wit_ptr witBs ⋆
                                                  wcRunLoopRest s g (wcEvalVals g.base inp st)
                                                    stNext R) mS := by
                                                unfold wcRunLoopRest wcRunBadRest
                                                exact wr_sep_of_eq hm0 (by ac_rfl)
                                              refine ⟨(sB, BitVec.ofNat 64 pNext,
                                                wcEvalVals g.base inp st, t + 1, acc.push bits,
                                                stNext),
                                                ⟨hsBS, hEvalLen, by simp [hAccSz],
                                                  by rw [hPosEq]; exact hFrN, hStN, hCnN, hm'⟩,
                                                by dsimp only; rw [hsBPos]
                                                   exact wcRun_sub_lt hGt
                                                     ‹pCur.toNat < s.wit_len.toNat›⟩
                                · ftactic =>
                                    exact hQRej sB _ _ mE (wcEvalVals_length g.base inp st)
                                      (wcBitsVecBytes_length st) ⟨BitVec.ofNat 64 pNext, hsBS⟩
                                      (wr_sep_of_eq hm (by ac_rfl))
                          · ftactic =>
                              have hsBEq := hBF ‹okB = false›
                              have hsBS : sB = { s with wit_pos := pCur } := by rw [hsBEq]
                              have hV1Len :
                                  (curVal.take 1 ++ dst1 ++ curVal.drop (1 + s.I.toNat)).length =
                                    g.base.M + 1 :=
                                wcRun_val1_len (hGM ▸ hIM) hVLen hDst1
                              have hmJoin := bytesMem_join3_val (I := s.I.toNat)
                                (by simp [hVLen]) hDst1
                                (by
                                  rw [show s.val + BitVec.ofNat 64 1 = s.val + 1#64 from rfl] at hm
                                  exact wr_sep_of_eq hm (by ac_rfl) :
                                  (bytesMem s.val (curVal.take 1) ⋆
                                    bytesMem (s.val + 1#64) dst1 ⋆
                                    bytesMem (s.val + 1#64 + BitVec.ofNat 64 s.I.toNat)
                                      (curVal.drop (1 + s.I.toNat)) ⋆
                                    (wcCtxMem cx sB ⋆ bytesMem s.wit_ptr witBs ⋆
                                      wcRunIterRest s g st R)) mB)
                              exact hQRej sB _ _ mB hV1Len (wcBitsVecBytes_length st)
                                ⟨pCur, hsBS⟩
                                (by
                                  unfold wcRunIterRest at hmJoin
                                  exact wr_sep_of_eq hmJoin (by ac_rfl))
              · ftactic =>
                  rw [← wcCtxMem_eq_At] at hm
                  unfold wcRunLoopRest at hm
                  exact hQRej _ curVal _ mL hVLen (wcBitsVecBytes_length st) ⟨pCur, rfl⟩
                    (wr_sep_of_eq hm (by ac_rfl))

end LeanQbe.T.Examples.Cec.Witness.Proofs
