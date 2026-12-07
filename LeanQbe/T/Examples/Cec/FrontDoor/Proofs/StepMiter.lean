/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterCommon
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAigerEnd
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterB
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterC
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.StepMiterD
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.InitCtx
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# Top-Level Front-Door WP Soundness Proofs (`Cec/FrontDoor/Proofs/StepMiter.lean`)

Proves `cec_build_aiger_step_miter_wp` and `cec_check_aiger_pair_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem fdInitOk_with_pos0 {s : FdCtxState} {ctxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : FdInitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    FdInitOk { s with pos0 := p } ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm :=
  h

private theorem fdInitOk_with_pos1 {s : FdCtxState} {ctxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : FdInitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    FdInitOk { s with pos1 := p } ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm :=
  h

private theorem fd_arena_collapse {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    {d : CecPairDescState} {R : Mem 64 → Prop} {m : Mem 64}
    (hInit : FdInitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hm : (fdArenaMem s ctxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = d.work_cap.toNat ∧
      workBs'.take cec2Bs.length = cec2Bs ∧
      (bytesMem d.work_ptr workBs' ⋆ R) m := by
  rcases hInit with
    ⟨_, _, _, _, hOEq, _, _, hI0, hL0, hO0, _, _, _, hL1, hO1, _, _, _, _, _, _, _, _, _,
     _, hCecBs, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
  rcases hLay with ⟨_, _, _, _, _, _, _, _, _, _, hNoWrap, _, ⟨hCtxLe,
    hPtrPi, hPtrR1, hPtrL0, hPtrO0, hPtrL1, hPtrO1, hScrLe⟩⟩
  have hSOEq : s.O0 = s.O1 := BitVec.eq_of_toNat_eq (by omega)
  obtain ⟨wb, hLen, hTake, hm'⟩ := fdArenaMem_to_bytesMem
    hCecBs (by rw [hPiLen, hI0]) (by rw [hR1Len, hL1]) (by rw [hL0Len, hL0])
    (by rw [hO0Len, hO0]) (by rw [hL1Len, hL1]) (by rw [hO1Len, hO1])
    hPtrPi hPtrR1 hPtrL0 hPtrO0 hPtrL1 hPtrO1 hScrLe hCtxLe hNoWrap hSOEq hm
  rw [hWc] at hLen
  rw [hWp] at hm'
  exact ⟨wb, hLen, hTake, hm'⟩

private theorem parseAigerSeq_of_stages {bs : List UInt8} {hdr : AigerHdr}
    {p1 p2 p3 p4 : Nat} {lnxt : Array UInt32} {lrst : Array LatchReset}
    {outs : Array UInt32} {ands : Array (UInt32 × UInt32)}
    (hHdr : parseAigerHdr bs = some (hdr, p1))
    (hLat : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] = some (lnxt, lrst, p2))
    (hOut : parseAigOutsAux bs hdr.M hdr.O p2 #[] = some (outs, p3))
    (hAnd : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] = some (ands, p4)) :
    let g : AigerSeq :=
      { I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
        latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands }
    parseAigerSeq bs = some g := by
  simp only [parseAigerSeq, bind, Option.bind, hHdr, hLat, hOut, hAnd]

private theorem parseCh_pos_le {bs : List UInt8} {p : Nat} {b : UInt8} {p' : Nat}
    (h : parseCh bs p b = some p') : p' ≤ bs.length := by
  unfold parseCh at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · cases h
  · cases h

private theorem parseAigerHdr_pos_le' {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) : pos ≤ bs.length := by
  unfold parseAigerHdr at h
  simp only [bind, Option.bind] at h
  rcases h1 : parseCh bs 0 97 with _ | p1; · simp [h1] at h
  simp only [h1] at h
  rcases h2 : parseCh bs p1 105 with _ | p2; · simp [h2] at h
  simp only [h2] at h
  rcases h3 : parseCh bs p2 103 with _ | p3; · simp [h3] at h
  simp only [h3] at h
  rcases h4 : parseCh bs p3 32 with _ | p4; · simp [h4] at h
  simp only [h4] at h
  rcases h5 : parseDec bs p4 with _ | ⟨m32, p5⟩; · simp [h5] at h
  simp only [h5] at h
  rcases h6 : parseCh bs p5 32 with _ | p6; · simp [h6] at h
  simp only [h6] at h
  rcases h7 : parseDec bs p6 with _ | ⟨i32, p7⟩; · simp [h7] at h
  simp only [h7] at h
  rcases h8 : parseCh bs p7 32 with _ | p8; · simp [h8] at h
  simp only [h8] at h
  rcases h9 : parseDec bs p8 with _ | ⟨l32, p9⟩; · simp [h9] at h
  simp only [h9] at h
  rcases h10 : parseCh bs p9 32 with _ | p10; · simp [h10] at h
  simp only [h10] at h
  rcases h11 : parseDec bs p10 with _ | ⟨o32, p11⟩; · simp [h11] at h
  simp only [h11] at h
  rcases h12 : parseCh bs p11 32 with _ | p12; · simp [h12] at h
  simp only [h12] at h
  rcases h13 : parseDec bs p12 with _ | ⟨a32, p13⟩; · simp [h13] at h
  simp only [h13] at h
  rcases h14 : parseCh bs p13 10 with _ | p14; · simp [h14] at h
  simp only [h14] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact parseCh_pos_le h14
  · cases h

private theorem parseLatchesAux_pos_le {bs : List UInt8} {I M total : Nat} :
    ∀ k idx pos accNxt accRst resNxt resRst pos',
      k = total - idx → idx ≤ total → pos ≤ bs.length →
      parseLatchesAux bs I M total idx pos accNxt accRst = some (resNxt, resRst, pos') →
      pos' ≤ bs.length := by
  intro k
  induction k with
  | zero =>
    intro idx pos accNxt accRst resNxt resRst pos' hk hle hpos h
    have heq : idx = total := by omega
    subst heq
    unfold parseLatchesAux at h
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    exact hpos
  | succ k ih =>
    intro idx pos accNxt accRst resNxt resRst pos' hk hle hpos h
    have hlt : idx < total := by omega
    unfold parseLatchesAux at h
    simp only [hlt, ↓reduceIte] at h
    rcases hd : parseDec bs pos with _ | ⟨nxt, pos1⟩
    · simp [hd] at h
    simp only [hd] at h
    by_cases hM : 2 * M + 1 < nxt.toNat
    · simp [hM] at h
    simp only [hM, ↓reduceIte] at h
    split at h
    · next hpos1 =>
      by_cases hb10 : bs[pos1] = 10
      · simp only [hb10, beq_self_eq_true, ↓reduceIte] at h
        exact ih (idx + 1) (pos1 + 1) _ _ resNxt resRst pos' (by omega) hlt (by omega) h
      · have hne10 : (bs[pos1] == 10) = false := beq_false_of_ne hb10
        simp only [hne10, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hb32 : bs[pos1] = 32
        · simp only [hb32, beq_self_eq_true, ↓reduceIte] at h
          rcases hd2 : parseDec bs (pos1 + 1) with _ | ⟨rst, pos2⟩
          · simp [hd2] at h
          simp only [hd2] at h
          rcases hc : parseCh bs pos2 10 with _ | pos3
          · simp [hc] at h
          simp only [hc] at h
          split at h
          · simp at h
          · exact ih (idx + 1) pos3 _ _ resNxt resRst pos' (by omega) hlt (parseCh_pos_le hc) h
        · have hne32 : (bs[pos1] == 32) = false := beq_false_of_ne hb32
          simp [hne32] at h
    · simp at h

private theorem parseAigOutsAux_pos_le {bs : List UInt8} {M k pos : Nat}
    {acc res : Array UInt32} {pos' : Nat} (hpos : pos ≤ bs.length)
    (h : parseAigOutsAux bs M k pos acc = some (res, pos')) : pos' ≤ bs.length := by
  induction k generalizing pos acc with
  | zero =>
    simp only [parseAigOutsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact hpos
  | succ k ih =>
    unfold parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩
    · simp [hd] at h
    simp only [hd] at h
    split at h
    · simp at h
    · rcases hc : parseCh bs pos1 10 with _ | pos2
      · simp [hc] at h
      simp only [hc] at h
      exact ih (parseCh_pos_le hc) h

private theorem fd_latchPairs_finRange_len (g0 g1 : AigerSeq) (rm : RMap) (nPiM : Nat)
    (hRmSz : rm.entries.size = g1.L) :
    ((List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val)).length =
      fdNMapped rm := by
  have hFin : (List.finRange g1.L).map Fin.val = List.range g1.L := by
    apply List.ext_getElem (by simp)
    intro k _ _
    simp
  have hEq : (List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) =
      (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM) := by
    rw [← hFin, List.filterMap_map]; rfl
  have hLen : ∀ k ≤ rm.entries.size,
      ((List.range k).filterMap (fdLatchPairOf g0 g1 rm nPiM)).length =
        fdCountMapped rm.entries k := by
    intro k hk
    induction k with
    | zero => simp [fdCountMapped]
    | succ k ih =>
      rw [fd_latchPairs_range_succ, List.length_append, ih (by omega), fdCountMapped_succ hk]
      simp only [fdLatchPairOf]
      cases rm.entries.getD k .free <;> simp
  rw [hEq, hLen g1.L (by omega), ← hRmSz]
  exact fdCountMapped_full

private theorem buildStepMiterOuts_len (g0 g1 : AigerSeq) (rm : RMap)
    (hRmSz : rm.entries.size = g1.L) :
    (buildStepMiterOuts g0 g1 rm).length =
      if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm := by
  have hLPLen := fd_latchPairs_finRange_len g0 g1 rm (g0.I + g0.L + rm.nFree) hRmSz
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))
  let latchPairs := (List.finRange g1.L).filterMap fun i =>
    fdLatchPairOf g0 g1 rm (g0.I + g0.L + rm.nFree) i.val
  have hOutsEq : buildStepMiterOuts g0 g1 rm =
      if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs := rfl
  rw [hOutsEq]
  have hPoLen : poPairs.length = g0.O := List.length_ofFn
  by_cases hZ : g0.O + fdNMapped rm = 0
  · have hEmpty : (poPairs ++ latchPairs).isEmpty = true := by
      rw [List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, List.length_append, hPoLen, hLPLen]
      exact hZ
    simp [hZ, hEmpty]
  · have hNe : (poPairs ++ latchPairs).isEmpty = false := by
      cases hEm : (poPairs ++ latchPairs).isEmpty
      · rfl
      · exfalso
        have hLen0 : (poPairs ++ latchPairs).length = 0 :=
          List.eq_nil_iff_length_eq_zero.mp (List.isEmpty_iff.mp hEm)
        rw [List.length_append, hPoLen, hLPLen] at hLen0
        exact hZ hLen0
    rw [show (if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs) =
        poPairs ++ latchPairs from by simp [hNe]]
    dsimp only [latchPairs]
    rw [List.length_append, hPoLen, hLPLen]
    exact (ite_eq_right_iff.mpr fun h => absurd h hZ).symm

private theorem buildStepMiterProb_of_fd (g0 g1 : AigerSeq) (rm : RMap)
    (hIEq : g0.I = g1.I) (hOEq : g0.O = g1.O) (hRmSz : rm.entries.size = g1.L)
    (hMaxN : g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < fdCecMaxNodesNat)
    (hOBd : (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ≤ fdCecMaxOutNat) :
    ∃ p : CecProb, buildStepMiterProb g0 g1 rm = some p := by
  have hOutLen := buildStepMiterOuts_len g0 g1 rm hRmSz
  unfold buildStepMiterProb buildStepMiterOk
  have hOk : (g0.I == g1.I && g0.O == g1.O && rm.entries.size == g1.L &&
      decide (g0.I + g0.L + rm.nFree + 1 + (g0.A + g1.A) < cecMaxNodes) &&
      decide ((buildStepMiterOuts g0 g1 rm).length ≤ cecMaxOut)) = true := by
    unfold fdCecMaxNodesNat cecMaxNodes fdCecMaxOutNat cecMaxOut at *
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hIEq, hOEq⟩, hRmSz⟩, hMaxN⟩, ?_⟩
    rw [hOutLen]; exact Nat.le_trans hOBd (by decide)
  simp only [hOk, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem list_take_add {α : Type} (l : List α) (a b : Nat) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs => simp [Nat.succ_add, ih]

private theorem list_drop_take_add {α : Type} (l : List α) (a b : Nat) :
    (l.drop a).take b = (l.take (a + b)).drop a := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs => simp [Nat.succ_add, ih]

private theorem fd_buildStepMiterOuts_eq (g0 g1 : AigerSeq) (rm : RMap) :
    buildStepMiterOuts g0 g1 rm =
      if ((List.ofFn fun j : Fin g0.O =>
            (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
             remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))) ++
          (List.range g1.L).filterMap
            (fdLatchPairOf g0 g1 rm (g0.I + g0.L + rm.nFree))).isEmpty
      then [(0, 0)]
      else (List.ofFn fun j : Fin g0.O =>
            (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
             remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))) ++
          (List.range g1.L).filterMap
            (fdLatchPairOf g0 g1 rm (g0.I + g0.L + rm.nFree)) := by
  unfold buildStepMiterOuts
  dsimp only
  refine congrArg (fun z =>
    let poPairs := List.ofFn fun j : Fin g0.O =>
      (remapGoldLit g0.I g0.L (g0.I + g0.L + rm.nFree) rm.piConsts (g0.outs.getD j.val 0),
       remapImplLit g0.I g0.L g0.A (g0.I + g0.L + rm.nFree) rm (g1.outs.getD j.val 0))
    if (poPairs ++ z).isEmpty then [(0, 0)] else poPairs ++ z) ?_
  have hMap : (List.finRange g1.L).map Fin.val = List.range g1.L := by
    apply List.ext_getElem (by simp); intro k _ _; simp
  rw [← hMap, List.filterMap_map]
  refine congrArg (List.filterMap · (List.finRange g1.L)) (funext fun i => ?_)
  cases hE : rm.entries.getD i.val .free <;> simp [fdLatchPairOf, hE]

private theorem cec2_bytes_prefix_eq {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    {cec2Bs1 cec2Bs2 cec2Bs3 : List UInt8}
    {nPiM nGatesM nOutM : Nat}
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf) (hRmWf : rm.Wf g0.I g0.L g1.L)
    (hNPiM : nPiM = g0.I + g0.L + rm.nFree)
    (hNGM : nGatesM = g0.A + g1.A)
    (hNOM : nOutM = if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm)
    (hAnd0Take : (cec2Bs1.drop 20).take (8 * g0.A) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
         remapGoldLit g0.I g0.L nPiM rm.piConsts r0)).flatMap fun g => [g.1.toNat, g.2.toNat]))
    (hAnd1Pfx : cec2Bs2.take (20 + 8 * g0.A) = cec2Bs1.take (20 + 8 * g0.A))
    (hAnd1Take : (cec2Bs2.drop (20 + 8 * g0.A)).take (8 * g1.A) =
      u32sLE ((g1.ands.toList.map fun (r1, r0) =>
        (remapImplLit g0.I g0.L g0.A nPiM rm r1,
         remapImplLit g0.I g0.L g0.A nPiM rm r0)).flatMap fun g => [g.1.toNat, g.2.toNat]))
    (hPoHdr : cec2Bs3.take 20 =
      u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat, nPiM, nGatesM, nOutM])
    (hPoGates : (cec2Bs3.drop 20).take (8 * nGatesM) = (cec2Bs2.drop 20).take (8 * nGatesM))
    (hPoOuts : (cec2Bs3.drop (20 + 8 * nGatesM)).take (8 * g0.O) =
      u32sLE ((List.ofFn fun j : Fin g0.O =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
         remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))).flatMap
        fun q => [q.1.toNat, q.2.toNat])) :
    cec2Bs3.take (20 + 8 * nGatesM + 8 * g0.O) =
      (encodeCecProbOf p).take (20 + 8 * nGatesM + 8 * g0.O) := by
  have hPDef : p =
      { orig :=
          { A := nPiM
            nodes := (g0.ands.map fun (r1, r0) =>
              (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
               remapGoldLit g0.I g0.L nPiM rm.piConsts r0)) ++
              (g1.ands.map fun (r1, r0) =>
                (remapImplLit g0.I g0.L g0.A nPiM rm r1,
                 remapImplLit g0.I g0.L g0.A nPiM rm r0)) }
        outs := buildStepMiterOuts g0 g1 rm } := by
    unfold buildStepMiterProb at hProb
    split at hProb
    · simp only [Option.some.injEq] at hProb
      rw [← hProb, hNPiM]
    · cases hProb
  let poPairs := List.ofFn fun j : Fin g0.O =>
    (remapGoldLit g0.I g0.L nPiM rm.piConsts (g0.outs.getD j.val 0),
     remapImplLit g0.I g0.L g0.A nPiM rm (g1.outs.getD j.val 0))
  let latchPairs := (List.range g1.L).filterMap (fdLatchPairOf g0 g1 rm nPiM)
  have hFin : (List.finRange g1.L).filterMap
      (fun i => fdLatchPairOf g0 g1 rm nPiM i.val) = latchPairs := by
    dsimp only [latchPairs]
    have hMap : (List.finRange g1.L).map Fin.val = List.range g1.L := by
      apply List.ext_getElem (by simp); intro k _ _; simp
    rw [← hMap, List.filterMap_map]; rfl
  have hLPLen := fd_latchPairs_finRange_len g0 g1 rm nPiM hRmWf.entries_sz
  have hPoLen : poPairs.length = g0.O := List.length_ofFn
  have hOutsLen : p.outs.length = nOutM := by
    rw [hPDef]; dsimp only
    rw [buildStepMiterOuts_len g0 g1 rm hRmWf.entries_sz, hNOM]
  have hPairLen : ∀ l : List (UInt32 × UInt32),
      (u32sLE (l.flatMap fun q => [q.1.toNat, q.2.toNat])).length = 8 * l.length := by
    intro l; rw [u32sLE_len4]
    have hfm : (l.flatMap fun q => [q.1.toNat, q.2.toNat]).length = 2 * l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, ih]; omega
    omega
  have hMapEq : ∀ l : List (UInt32 × UInt32),
      ((l.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2]) =
        (l.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hNodesSz : p.orig.nodes.size = nGatesM := by
    rw [hPDef]; dsimp only; simp [Array.size_append, hG0Wf.ands_sz, hG1Wf.ands_sz, hNGM]
  have hEncUnfold : encodeCecProbOf p =
      u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM, nGatesM, nOutM] ++
      u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat]) ++
      u32sLE (p.outs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    unfold encodeCecProbOf encodeCecProb
    have hPiEq : p.orig.A = nPiM := by rw [hPDef]
    simp only [List.length_map, Array.length_toList, hPiEq, hNodesSz, hOutsLen, hMapEq,
      List.append_assoc]
  have hHdrLen :
      (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM, nGatesM, nOutM]).length = 20 := by
    rw [u32sLE_len4]; rfl
  have hGatesLen :
      (u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat])).length =
        8 * nGatesM := by
    rw [hPairLen]; simp [hNodesSz]
  have hMagicEq : cec2Magic.toNat = fdCec2Magic32.toNat := rfl
  have hVerEq : cec2Version.toNat = fdCec2Version32.toNat := rfl
  have hEncHdr : (encodeCecProbOf p).take 20 =
      u32sLE [fdCec2Magic32.toNat, fdCec2Version32.toNat, nPiM, nGatesM, nOutM] := by
    rw [hEncUnfold, ← hMagicEq, ← hVerEq, List.append_assoc, List.take_left' hHdrLen]
  have hEncGates : ((encodeCecProbOf p).drop 20).take (8 * nGatesM) =
      u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    rw [hEncUnfold, List.append_assoc, List.drop_left' hHdrLen, List.take_left' hGatesLen]
  have hNodesList :
      u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat]) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
         remapGoldLit g0.I g0.L nPiM rm.piConsts r0)).flatMap fun g => [g.1.toNat, g.2.toNat]) ++
      u32sLE ((g1.ands.toList.map fun (r1, r0) =>
        (remapImplLit g0.I g0.L g0.A nPiM rm r1,
         remapImplLit g0.I g0.L g0.A nPiM rm r0)).flatMap fun g => [g.1.toNat, g.2.toNat]) := by
    rw [hPDef]; dsimp only
    simp only [Array.toList_append, Array.toList_map, List.flatMap_append, u32sLE,
      List.flatMap_append]
  have hB2Split : (cec2Bs2.drop 20).take (8 * nGatesM) =
      (cec2Bs1.drop 20).take (8 * g0.A) ++ (cec2Bs2.drop (20 + 8 * g0.A)).take (8 * g1.A) := by
    rw [hNGM, Nat.mul_add, list_take_add]
    congr 1
    · rw [list_drop_take_add, hAnd1Pfx, ← list_drop_take_add]
    · rw [List.drop_drop, Nat.add_comm]
  have hEncOutsTake :
      ((encodeCecProbOf p).drop (20 + 8 * nGatesM)).take (8 * g0.O) =
        u32sLE (poPairs.flatMap fun q => [q.1.toNat, q.2.toNat]) := by
    have hPfxLen :
        (u32sLE [cec2Magic.toNat, cec2Version.toNat, nPiM, nGatesM, nOutM] ++
          u32sLE (p.orig.nodes.toList.flatMap fun q => [q.1.toNat, q.2.toNat])).length =
          20 + 8 * nGatesM := by
      rw [List.length_append, hHdrLen, hGatesLen]
    rw [hEncUnfold, List.drop_left' hPfxLen]
    by_cases hOZ : g0.O = 0
    · dsimp only [poPairs]; rw [hOZ]; simp [u32sLE]
    · have hNe : (poPairs ++ latchPairs).isEmpty = false := by
        cases hEm : (poPairs ++ latchPairs).isEmpty
        · rfl
        · exfalso
          have h0 : (poPairs ++ latchPairs).length = 0 :=
            List.eq_nil_iff_length_eq_zero.mp (List.isEmpty_iff.mp hEm)
          rw [List.length_append, hPoLen] at h0
          omega
      have hPOuts : p.outs = poPairs ++ latchPairs := by
        have hEqOuts := fd_buildStepMiterOuts_eq g0 g1 rm
        rw [← hNPiM] at hEqOuts
        change buildStepMiterOuts g0 g1 rm =
            if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs at hEqOuts
        rw [hPDef]; dsimp only; rw [hEqOuts]; simp [hNe]
      rw [hPOuts, List.flatMap_append]
      have hU32App : ∀ a b : List Nat, u32sLE (a ++ b) = u32sLE a ++ u32sLE b := fun a b => by
        unfold u32sLE; exact List.flatMap_append
      rw [hU32App]
      exact List.take_left' (by rw [hPairLen, hPoLen])
  rw [list_take_add cec2Bs3 (20 + 8 * nGatesM) (8 * g0.O),
    list_take_add cec2Bs3 20 (8 * nGatesM),
    list_take_add (encodeCecProbOf p) (20 + 8 * nGatesM) (8 * g0.O),
    list_take_add (encodeCecProbOf p) 20 (8 * nGatesM)]
  congr 1
  · congr 1
    · rw [hPoHdr, hEncHdr]
    · rw [hPoGates, hB2Split, hAnd0Take, hAnd1Take, hEncGates, hNodesList]
  · rw [hPoOuts, hEncOutsTake]

private theorem fd_ret_cec2_len_wp (Γ : Env) (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (cxPtr : BitVec 64) (s : FdCtxState) (Rctx : Mem 64 → Prop) (m : Mem 64)
    (hm : (fdCtxMem cxPtr s ⋆ Rctx) m) (hQ : Q (s.cec2_len, ()) m) :
    wp Γ Q X (Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 80)) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld => Expr.ret (Arg.var ld, PUnit.unit)) m := by
  rw [fdCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp

private def fdEmitPairsTailExpr {L : List Ty → Type} (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_emit_po_pairs" (as := [i64]) (bs := []) (Arg.var cxPtr, PUnit.unit) fun _ =>
    Expr.call "fd_emit_latch_pairs" (as := [i64]) (bs := []) (Arg.var cxPtr, PUnit.unit) fun _ =>
      Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 80)) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.ret (Arg.var ld, PUnit.unit)

private def fdParseImplExpr {L : List Ty → Type} (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_parse_latches" (as := [i64, i32]) (bs := [.bool])
    (Arg.var cxPtr, Arg.imm 1, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call "fd_parse_outs" (as := [i64, i32]) (bs := [.bool])
        (Arg.var cxPtr, Arg.imm 1, PUnit.unit) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call "fd_emit_ands" (as := [i64, i32]) (bs := [.bool])
            (Arg.var cxPtr, Arg.imm 1, PUnit.unit) fun p =>
            Expr.jnz (Arg.var p.fst)
              (fdEmitPairsTailExpr cxPtr)
              (Expr.ret (Arg.imm 0, PUnit.unit)))
          (Expr.ret (Arg.imm 0, PUnit.unit)))
      (Expr.ret (Arg.imm 0, PUnit.unit))

private theorem fd_build_miter_tail (Γ : Env)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs1 cec2Bs2 : List UInt8}
    {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {g0 g1 : AigerSeq}
    {s : FdCtxState} {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {m : Mem 64}
    (hInit : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs2
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (_hA0p : s.aig0_ptr = d.aig0_ptr) (_hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hParse0 : parseAigerSeq aig0Bs = some g0) (hParse1 : parseAigerSeq aig1Bs = some g1)
    (hG0I : g0.I = hdr0.I) (hG0L : g0.L = hdr0.L) (hG0O : g0.O = hdr0.O) (hG0A : g0.A = hdr0.A)
    (hG1I : g1.I = hdr1.I) (hG1L : g1.L = hdr1.L) (hG1O : g1.O = hdr1.O) (hG1A : g1.A = hdr1.A)
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hOut0Eq : out0 = g0.outs.toList.map UInt32.toBitVec)
    (hLn1Eq : lnxt1 = g1.latchNext.toList.map UInt32.toBitVec)
    (hOut1Eq : out1 = g1.outs.toList.map UInt32.toBitVec)
    (hAnd0Take : (cec2Bs1.drop 20).take (8 * hdr0.A) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r1,
         remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
          fun g => [g.1.toNat, g.2.toNat]))
    (hAnd1Pfx : cec2Bs2.take (20 + 8 * hdr0.A) = cec2Bs1.take (20 + 8 * hdr0.A))
    (hAnd1Take : (cec2Bs2.drop (20 + 8 * hdr0.A)).take (8 * hdr1.A) =
      u32sLE ((g1.ands.toList.map fun (r1, r0) =>
        (remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r1,
         remapImplLit hdr0.I hdr0.L hdr0.A s.n_pi_m.toNat rm r0)).flatMap
          fun g => [g.1.toNat, g.2.toNat]))
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 →
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          res.toNat ≤ workBs'.length ∧
          d.work_ptr ≠ 0#64 ∧ d.work_ptr.toNat % 8 = 0 ∧
          parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
          parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          workBs'.take res.toNat = encodeCecProbOf p) →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m')
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs2 (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    wp Γ Q X (fdEmitPairsTailExpr cxPtr) m := by
  have hG0Wf := parseAigerSeq_wf hParse0
  have hG1Wf := parseAigerSeq_wf hParse1
  have hInit' := hInit
  rcases hInit' with
    ⟨_, _, hRmap, hIEq, hOEq, _hOBd, _hM0, _hI0, _hL0, _hO0, _hA0,
     _hM1, _hI1, _hL1, _hO1, _hA1, _hNF, _hNM, _hNP, hNPiM, hNGM, hNOM, hNOBd, hMaxN,
     hCecLen, hCecBs, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
  have hRmWf := parseRMap_wf hRmap
  have hRmWfG : rm.Wf g0.I g0.L g1.L := by rwa [hG0I, hG0L, hG1L]
  obtain ⟨p, hProb⟩ := buildStepMiterProb_of_fd g0 g1 rm (by omega) (by omega)
    hRmWfG.entries_sz (by
      unfold fdCecMaxNodesNat at hMaxN
      rw [hG0I, hG0L, hG0A, hG1A, ← hNPiM, ← hNGM]; exact hMaxN)
    (by rw [hG0O, ← hNOM]; exact hNOBd)
  have hEnc := buildStepMiterProb_encode_eq hProb hG0Wf.ands_sz.symm hG1Wf.ands_sz.symm
    hRmWfG.entries_sz
  dsimp only at hEnc
  unfold fdEmitPairsTailExpr
  sym =>
    fcall hPo using hm
    tactic =>
      rename_i cec2Bs3 m3 hLen3 hPoHdr hPoGates hPoOuts _hPoTail
      have hInit3 : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs3
          (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
          lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm :=
        ⟨hInit.1, hInit.2.1, hRmap, hIEq, hOEq, _hOBd, _hM0, _hI0, _hL0, _hO0, _hA0,
          _hM1, _hI1, _hL1, _hO1, _hA1, _hNF, _hNM, _hNP, hNPiM, hNGM, hNOM, hNOBd, hMaxN,
          hCecLen, by rw [hLen3, hCecBs], hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
      have hOfFnEq : ∀ (n m : Nat) (h : n = m) (f : Nat → UInt32 × UInt32),
          List.ofFn (fun j : Fin n => f j.val) = List.ofFn (fun j : Fin m => f j.val) := by
        rintro n m rfl f; rfl
      have hAnd0' : (cec2Bs1.drop 20).take (8 * g0.A) =
          u32sLE ((g0.ands.toList.map fun (r1, r0) =>
            (remapGoldLit g0.I g0.L s.n_pi_m.toNat rm.piConsts r1,
             remapGoldLit g0.I g0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
              fun g => [g.1.toNat, g.2.toNat]) := by
        rw [hG0A, hG0I, hG0L]; exact hAnd0Take
      have hAnd1Pfx' : cec2Bs2.take (20 + 8 * g0.A) = cec2Bs1.take (20 + 8 * g0.A) := by
        rw [hG0A]; exact hAnd1Pfx
      have hAnd1' : (cec2Bs2.drop (20 + 8 * g0.A)).take (8 * g1.A) =
          u32sLE ((g1.ands.toList.map fun (r1, r0) =>
            (remapImplLit g0.I g0.L g0.A s.n_pi_m.toNat rm r1,
             remapImplLit g0.I g0.L g0.A s.n_pi_m.toNat rm r0)).flatMap
              fun g => [g.1.toNat, g.2.toNat]) := by
        rw [hG0I, hG0L, hG0A, hG1A]; exact hAnd1Take
      have hPoOuts' : (cec2Bs3.drop (20 + 8 * s.n_gates_m.toNat)).take (8 * g0.O) =
          u32sLE ((List.ofFn fun j : Fin g0.O =>
            (remapGoldLit g0.I g0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD j.val 0),
             remapImplLit g0.I g0.L g0.A s.n_pi_m.toNat rm (g1.outs.getD j.val 0))).flatMap
            fun q => [q.1.toNat, q.2.toNat]) := by
        have hF := hOfFnEq g0.O hdr0.O hG0O (fun idx =>
          (remapGoldLit g0.I g0.L s.n_pi_m.toNat rm.piConsts (g0.outs.getD idx 0),
           remapImplLit g0.I g0.L g0.A s.n_pi_m.toNat rm (g1.outs.getD idx 0)))
        rw [hF, hG0O]
        simpa [hG0I, hG0L, hG0A] using hPoOuts
      have hTakeP : cec2Bs3.take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) =
          (encodeCecProbOf p).take (20 + 8 * s.n_gates_m.toNat + 8 * hdr0.O) := by
        have h1 := cec2_bytes_prefix_eq (nPiM := s.n_pi_m.toNat) (nGatesM := s.n_gates_m.toNat)
          (nOutM := s.n_out_m.toNat) hProb hG0Wf hG1Wf hRmWfG
          (by rw [hNPiM, hG0I, hG0L]) (by rw [hNGM, hG0A, hG1A]) (by rw [hNOM, hG0O])
          hAnd0' hAnd1Pfx' hAnd1' hPoHdr hPoGates hPoOuts'
        simpa [hG0O] using h1
      rw [← hRmp] at hm
      sym =>
        fcall hLatch using hm
        tactic =>
          rename_i cec2Bs4 m4 hCec4Eq
          rw [hRmp] at hm
          have hCec4Len : cec2Bs4.length = s.cec2_len.toNat := by
            rw [hCec4Eq, hEnc.1, hCecLen, hNGM, hNOM, hG0A, hG1A, hG0O]
          have hInit4 : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs4
              (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
              lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm :=
            ⟨hInit.1, hInit.2.1, hRmap, hIEq, hOEq, _hOBd, _hM0, _hI0, _hL0, _hO0, _hA0,
              _hM1, _hI1, _hL1, _hO1, _hA1, _hNF, _hNM, _hNP, hNPiM, hNGM, hNOM, hNOBd, hMaxN,
              hCecLen, hCec4Len, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
          have hm4'' : (fdArenaMem s cxPtr cec2Bs4 (fdPiValList rm hdr0.I)
              (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
              (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
               bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m4 := by
            framecalc using hm
          obtain ⟨workBs', hLen', hTake', hmRes⟩ := fd_arena_collapse hInit4 hWp hWc hm4''
          unfold fdArenaMem at hm; dsimp only at hm
          have hmCtx : (fdCtxMem cxPtr s ⋆
              (bytesMem s.rmap_ptr rmapBs ⋆ bytesMem s.work_ptr cec2Bs4 ⋆
               region (s.work_ptr + BitVec.ofNat 64 cec2Bs4.length)
                 (align8Nat s.cec2_len.toNat - cec2Bs4.length) ⋆
               array (t := i32) s.pi_val (fdPiValList rm hdr0.I) ⋆
               region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
                 (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
               array (t := i32) s.remap1_latch (fdRemap1LatchList hdr0.I hdr0.L rm) ⋆
               region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
                 (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
               array (t := i32) s.lnxt0 lnxt0 ⋆
               region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
                 (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
               array (t := i32) s.out0 out0 ⋆
               region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
                 (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
               array (t := i32) s.lnxt1 lnxt1 ⋆
               region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
                 (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
               array (t := i32) s.out1 out1 ⋆
               region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
                 (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
               region (BitVec.ofNat 64 (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
                 align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
                 align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
                 align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)))
                 (cxPtr.toNat - (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
                 align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
                 align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
                 align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat))) ⋆
               region (cxPtr + BitVec.ofNat 64 fdCtxBytesNat)
                 (s.work_ptr.toNat + s.work_cap.toNat - (cxPtr.toNat + fdCtxBytesNat)) ⋆
               (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ R))) m4 := by
            framecalc using hm
          refine fd_ret_cec2_len_wp Γ Q X cxPtr s _ m4 hmCtx ?_
          rcases hLay with ⟨_, _, _, _, _, _, _, _, hWNz, hWAlign, _, _, _⟩
          refine hQ s.cec2_len workBs' m4 hLen' ?_ ?_
          · intro _
            refine ⟨g0, g1, rm, p, ?_, hWp ▸ hWNz, hWp ▸ hWAlign, hParse0, hParse1,
              by rwa [hG0I, hG0L, hG1L], hProb, ?_⟩
            · have hLenTake : cec2Bs4.length ≤ workBs'.length := by
                have h1 : (workBs'.take cec2Bs4.length).length ≤ workBs'.length := by
                  rw [List.length_take]; exact Nat.min_le_right _ _
                rwa [hTake'] at h1
              omega
            · rw [← hCec4Len, hTake', hCec4Eq]
          · framecalc using hmRes

private theorem fd_build_miter_impl (Γ : Env)
    (hLatches : Γ.Has "fd_parse_latches" fdParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fdParseOutsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fdEmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs1 : List UInt8}
    {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {g0 : AigerSeq}
    {s : FdCtxState} {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {m : Mem 64}
    (hInit : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hHdr1 : parseAigerHdr aig1Bs = some (hdr1, s.pos1.toNat))
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hParse0 : parseAigerSeq aig0Bs = some g0)
    (hG0I : g0.I = hdr0.I) (hG0L : g0.L = hdr0.L) (hG0O : g0.O = hdr0.O) (hG0A : g0.A = hdr0.A)
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hOut0Eq : out0 = g0.outs.toList.map UInt32.toBitVec)
    (hAnd0Take : (cec2Bs1.drop 20).take (8 * hdr0.A) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r1,
         remapGoldLit hdr0.I hdr0.L s.n_pi_m.toNat rm.piConsts r0)).flatMap
          fun g => [g.1.toNat, g.2.toNat]))
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 →
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          res.toNat ≤ workBs'.length ∧
          d.work_ptr ≠ 0#64 ∧ d.work_ptr.toNat % 8 = 0 ∧
          parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
          parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          workBs'.take res.toNat = encodeCecProbOf p) →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m')
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    wp Γ Q X (fdParseImplExpr cxPtr) m := by
  have hMemPre : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m := by
    rw [hA0p, hA1p]; framecalc using hm
  have hA1LenLt : aig1Bs.length < 2 ^ 64 := by
    have := hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hPos1Le : s.pos1.toNat ≤ aig1Bs.length := parseAigerHdr_pos_le' hHdr1
  unfold fdParseImplExpr
  sym =>
    fcall hLatches using hMemPre
    fsteps_nogrp
    · tactic =>
        rename_i okL sL lnxt0L lnxt1L mL hSpecL _hFailL hL0Len hL1Len
        have hmL : (bytesMem sL.aig0_ptr aig0Bs ⋆ bytesMem sL.aig1_ptr aig1Bs ⋆
            fdArenaMem sL cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
              (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0 lnxt1L out1 ⋆
            (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mL := by
          obtain ⟨arrL, lrstL, posL, hLat1, hsLEq, _, _⟩ := hSpecL ‹okL = true›
          rw [hsLEq]; framecalc using hm
        clear hm hMemPre
        obtain ⟨arrL, lrstL, posL, hLat1, hsLEq, hLn1Eq, hLn0Kept⟩ := hSpecL ‹okL = true›
        have hPosLLe : posL ≤ aig1Bs.length :=
          parseLatchesAux_pos_le (hdr1.L - 0) 0 s.pos1.toNat #[] #[] arrL lrstL posL rfl
            (Nat.zero_le _) hPos1Le hLat1
        have hInitL : FdInitOk sL cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
            (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
            lnxt0L out0 lnxt1L out1 hdr0 hdr1 rm := by
          rw [hsLEq, hLn0Kept]
          have h0 := fdInitOk_with_pos1 (p := BitVec.ofNat 64 posL) hInit
          rcases h0 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
             h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, _, h32, h33⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hL1Len, h32, h33⟩
        have hsLPos1 : sL.pos1.toNat = posL := by
          rw [hsLEq]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fcall hOuts using hmL
          fsteps_nogrp
          · tactic =>
              rename_i okO sO out0O out1O mO hSpecO _hFailO hO0Len hO1Len
              have hmO : (bytesMem sO.aig0_ptr aig0Bs ⋆ bytesMem sO.aig1_ptr aig1Bs ⋆
                  fdArenaMem sO cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
                    (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆
                  (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mO := by
                obtain ⟨arrO, posO, hOut1, hsOEq, _, _⟩ := hSpecO ‹okO = true›
                rw [hsOEq]; framecalc using hm
              clear hm hmL
              obtain ⟨arrO, posO, hOut1, hsOEq, hOut1Eq, hOut0Kept⟩ := hSpecO ‹okO = true›
              have hPosOLe : posO ≤ aig1Bs.length :=
                parseAigOutsAux_pos_le hPosLLe (by rwa [← hsLPos1])
              have hInitO : FdInitOk sO cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
                  (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                  lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                rw [hsOEq, hOut0Kept]
                have h0 := fdInitOk_with_pos1 (p := BitVec.ofNat 64 posO) hInitL
                rcases h0 with
                  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
                   h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, _, h33⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                  h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, hO1Len, h33⟩
              have hsOPos1 : sO.pos1.toNat = posO := by
                rw [hsOEq]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              sym =>
                fcall hAnds using hmO
                fsteps_nogrp
                · tactic =>
                    rename_i okA sA cec2Bs2 mA hLenA hSpecA _hFailA
                    obtain ⟨arrA, posA, hAnd1, hsAEq, hAndPfx, hAndEm, _⟩ := hSpecA ‹okA = true›
                    have hmA : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                        fdArenaMem sA cxPtr cec2Bs2 (fdPiValList rm hdr0.I)
                          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆ R)
                        mA := by
                      rw [hsAEq, hsOEq, hsLEq, hA0p, hA1p]; framecalc using hm
                    clear hm hmO
                    have hInitA : FdInitOk sA cxPtr aig0Bs aig1Bs rmapBs cec2Bs2
                        (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                        lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                      rw [hsAEq]
                      have h0 := fdInitOk_with_pos1 (p := BitVec.ofNat 64 posA) hInitO
                      rcases h0 with
                        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                         h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
                         h33⟩
                      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
                        h17, h18, h19, h20, h21, h22, h23, h24, h25, by rw [hLenA, h26], h27, h28,
                        h29, h30, h31, h32, h33⟩
                    let g1 : AigerSeq :=
                      { I := hdr1.I, L := hdr1.L, O := hdr1.O, A := hdr1.A,
                        latchNext := arrL, latchReset := lrstL, outs := arrO, ands := arrA }
                    have hParse1 : parseAigerSeq aig1Bs = some g1 :=
                      parseAigerSeq_of_stages hHdr1 hLat1 (by rwa [← hsLPos1]) (by rwa [← hsOPos1])
                    have hsA_wp : sA.work_ptr = d.work_ptr := by
                      rw [hsAEq, hsOEq, hsLEq]; exact hWp
                    have hsA_wc : sA.work_cap = d.work_cap := by
                      rw [hsAEq, hsOEq, hsLEq]; exact hWc
                    have hsA_a0p : sA.aig0_ptr = d.aig0_ptr := by
                      rw [hsAEq, hsOEq, hsLEq]; exact hA0p
                    have hsA_a1p : sA.aig1_ptr = d.aig1_ptr := by
                      rw [hsAEq, hsOEq, hsLEq]; exact hA1p
                    have hsA_rmp : sA.rmap_ptr = d.rmap_ptr := by
                      rw [hsAEq, hsOEq, hsLEq]; exact hRmp
                    have hsA_npim : sA.n_pi_m.toNat = s.n_pi_m.toNat := by
                      rw [hsAEq, hsOEq, hsLEq]
                    have hsO_npim : sO.n_pi_m.toNat = s.n_pi_m.toNat := by rw [hsOEq, hsLEq]
                    exact fd_build_miter_tail Γ hPo hLatch hInitA hsA_wp hsA_wc hsA_a0p hsA_a1p
                      hsA_rmp hParse0 hParse1 hG0I hG0L hG0O hG0A rfl rfl rfl rfl
                      (hLn0Kept.trans hLn0Eq) (hOut0Kept.trans hOut0Eq) hLn1Eq hOut1Eq
                      (by rw [hsA_npim]; exact hAnd0Take)
                      (by simpa [← hsAEq, ← hsOEq, ← hsLEq, hG0A] using hAndPfx)
                      (by rw [hsA_npim, ← hsO_npim]; simpa [g1, hG0I, hG0L, hG0A] using hAndEm)
                      hQ hmA
                · ftactic =>
                    rename_i okA sA cec2Bs2 mA hLenA _hSpecA hFailA
                    have hsAEqF := hFailA ‹okA = false›
                    have hInitF : FdInitOk sA cxPtr aig0Bs aig1Bs rmapBs cec2Bs2
                        (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                        lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                      rw [hsAEqF]
                      rcases hInitO with
                        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                         h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
                         h33⟩
                      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
                        h17, h18, h19, h20, h21, h22, h23, h24, h25, by rw [hLenA, h26], h27, h28,
                        h29, h30, h31, h32, h33⟩
                    have hsO_a0p : sO.aig0_ptr = d.aig0_ptr := by rw [hsOEq, hsLEq]; exact hA0p
                    have hsO_a1p : sO.aig1_ptr = d.aig1_ptr := by rw [hsOEq, hsLEq]; exact hA1p
                    have hmF : (fdArenaMem sA cxPtr cec2Bs2 (fdPiValList rm hdr0.I)
                        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆
                        (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                         cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mA := by
                      rw [← hsO_a0p, ← hsO_a1p]; framecalc using hm
                    obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse hInitF
                      (by rw [hsAEqF, hsOEq, hsLEq]; exact hWp)
                      (by rw [hsAEqF, hsOEq, hsLEq]; exact hWc) hmF
                    exact hQ 0#64 wb mA hLen (fun h => absurd rfl h) (by framecalc using hmRes)
          · ftactic =>
              rename_i okO sO out0O out1O mO _hSpecO hFailO hO0Len hO1Len
              have hsOEqF := hFailO ‹okO = false›
              have hInitF : FdInitOk sO cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
                  (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                  lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                rw [hsOEqF]
                rcases hInitL with
                  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
                   h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, h31, _, h33⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                  h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hO0Len, h31, hO1Len,
                  h33⟩
              have hsL_a0p : sL.aig0_ptr = d.aig0_ptr := by rw [hsLEq]; exact hA0p
              have hsL_a1p : sL.aig1_ptr = d.aig1_ptr := by rw [hsLEq]; exact hA1p
              have hmF : (fdArenaMem sO cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
                  (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆
                  (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                   cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mO := by
                rw [← hsL_a0p, ← hsL_a1p]; framecalc using hm
              obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse hInitF
                (by rw [hsOEqF, hsLEq]; exact hWp)
                (by rw [hsOEqF, hsLEq]; exact hWc) hmF
              exact hQ 0#64 wb mO hLen (fun h => absurd rfl h) (by framecalc using hmRes)
    · ftactic =>
        rename_i okL sL lnxt0L lnxt1L mL _hSpecL hFailL hL0Len hL1Len
        have hsLEqF := hFailL ‹okL = false›
        have hInitF : FdInitOk sL cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
            (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
            lnxt0L out0 lnxt1L out1 hdr0 hdr1 rm := by
          rw [hsLEqF]
          rcases hInit with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
             h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, _, h30, _, h32, h33⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hL0Len, h30, hL1Len, h32, h33⟩
        have hmF : (fdArenaMem sL cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0 lnxt1L out1 ⋆
            (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
             cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mL := by
          rw [← hA0p, ← hA1p]; framecalc using hm
        obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse hInitF
          (by rw [hsLEqF]; exact hWp) (by rw [hsLEqF]; exact hWc) hmF
        exact hQ 0#64 wb mL hLen (fun h => absurd rfl h) (by framecalc using hmRes)

private def fdParseGoldExpr {L : List Ty → Type} (cxPtr : BitVec 64) : Expr Val L [i64] :=
  Expr.call "fd_parse_latches" (as := [i64, i32]) (bs := [.bool])
    (Arg.var cxPtr, Arg.imm 0, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call "fd_parse_outs" (as := [i64, i32]) (bs := [.bool])
        (Arg.var cxPtr, Arg.imm 0, PUnit.unit) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call "fd_emit_ands" (as := [i64, i32]) (bs := [.bool])
            (Arg.var cxPtr, Arg.imm 0, PUnit.unit) fun p =>
            Expr.jnz (Arg.var p.fst)
              (fdParseImplExpr cxPtr)
              (Expr.ret (Arg.imm 0, PUnit.unit)))
          (Expr.ret (Arg.imm 0, PUnit.unit)))
      (Expr.ret (Arg.imm 0, PUnit.unit))

private theorem fd_build_miter_gold (Γ : Env)
    (hLatches : Γ.Has "fd_parse_latches" fdParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fdParseOutsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fdEmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    {s : FdCtxState} {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {m : Mem 64}
    (hInit : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hHdr0 : parseAigerHdr aig0Bs = some (hdr0, s.pos0.toNat))
    (hHdr1 : parseAigerHdr aig1Bs = some (hdr1, s.pos1.toNat))
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 →
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          res.toNat ≤ workBs'.length ∧
          d.work_ptr ≠ 0#64 ∧ d.work_ptr.toNat % 8 = 0 ∧
          parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
          parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          workBs'.take res.toNat = encodeCecProbOf p) →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m')
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    wp Γ Q X (fdParseGoldExpr cxPtr) m := by
  have hMemPre : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m := by
    rw [hA0p, hA1p]; framecalc using hm
  have hA0LenLt : aig0Bs.length < 2 ^ 64 := by
    have := hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hPos0Le : s.pos0.toNat ≤ aig0Bs.length := parseAigerHdr_pos_le' hHdr0
  unfold fdParseGoldExpr
  sym =>
    fcall hLatches using hMemPre
    fsteps_nogrp
    · tactic =>
        rename_i okL sL lnxt0L lnxt1L mL hSpecL _hFailL hL0Len hL1Len
        obtain ⟨arrL, lrstL, posL, hLat0, hsLEq, hLn0Eq, hLn1Kept⟩ := hSpecL ‹okL = true›
        have hmL : (bytesMem sL.aig0_ptr aig0Bs ⋆ bytesMem sL.aig1_ptr aig1Bs ⋆
            fdArenaMem sL cxPtr cec2Bs (fdPiValList rm hdr0.I)
              (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0 lnxt1L out1 ⋆
            (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mL := by
          rw [hsLEq]; framecalc using hm
        clear hm hMemPre
        have hPosLLe : posL ≤ aig0Bs.length :=
          parseLatchesAux_pos_le (hdr0.L - 0) 0 s.pos0.toNat #[] #[] arrL lrstL posL rfl
            (Nat.zero_le _) hPos0Le hLat0
        have hInitL : FdInitOk sL cxPtr aig0Bs aig1Bs rmapBs cec2Bs
            (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
            lnxt0L out0 lnxt1L out1 hdr0 hdr1 rm := by
          rw [hsLEq, hLn1Kept]
          have h0 := fdInitOk_with_pos0 (p := BitVec.ofNat 64 posL) hInit
          rcases h0 with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
             h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, _, h30, h31, h32, h33⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hL0Len, h30, h31, h32, h33⟩
        have hsLPos0 : sL.pos0.toNat = posL := by
          rw [hsLEq]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fcall hOuts using hmL
          fsteps_nogrp
          · tactic =>
              rename_i okO sO out0O out1O mO hSpecO _hFailO hO0Len hO1Len
              obtain ⟨arrO, posO, hOut0, hsOEq, hOut0Eq, hOut1Kept⟩ := hSpecO ‹okO = true›
              have hmO : (bytesMem sO.aig0_ptr aig0Bs ⋆ bytesMem sO.aig1_ptr aig1Bs ⋆
                  fdArenaMem sO cxPtr cec2Bs (fdPiValList rm hdr0.I)
                    (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆
                  (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mO := by
                rw [hsOEq]; framecalc using hm
              clear hm hmL
              have hPosOLe : posO ≤ aig0Bs.length :=
                parseAigOutsAux_pos_le hPosLLe (by rwa [← hsLPos0])
              have hInitO : FdInitOk sO cxPtr aig0Bs aig1Bs rmapBs cec2Bs
                  (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                  lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                rw [hsOEq, hOut1Kept]
                have h0 := fdInitOk_with_pos0 (p := BitVec.ofNat 64 posO) hInitL
                rcases h0 with
                  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
                   h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, h31, h32, h33⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                  h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hO0Len, h31, h32, h33⟩
              have hsOPos0 : sO.pos0.toNat = posO := by
                rw [hsOEq]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              sym =>
                fcall hAnds using hmO
                fsteps_nogrp
                · tactic =>
                    rename_i okA sA cec2Bs1 mA hLenA hSpecA _hFailA
                    obtain ⟨arrA, posA, hAnd0, hsAEq, _, hAndEm, _⟩ := hSpecA ‹okA = true›
                    have hmA : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                        fdArenaMem sA cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
                          (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆ R)
                        mA := by
                      rw [hsAEq, hsOEq, hsLEq, hA0p, hA1p]; framecalc using hm
                    clear hm hmO
                    have hInitA : FdInitOk sA cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
                        (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                        lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                      rw [hsAEq]
                      have h0 := fdInitOk_with_pos0 (p := BitVec.ofNat 64 posA) hInitO
                      rcases h0 with
                        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                         h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
                         h33⟩
                      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
                        h17, h18, h19, h20, h21, h22, h23, h24, h25, by rw [hLenA, h26], h27, h28,
                        h29, h30, h31, h32, h33⟩
                    let g0 : AigerSeq :=
                      { I := hdr0.I, L := hdr0.L, O := hdr0.O, A := hdr0.A,
                        latchNext := arrL, latchReset := lrstL, outs := arrO, ands := arrA }
                    have hParse0 : parseAigerSeq aig0Bs = some g0 :=
                      parseAigerSeq_of_stages hHdr0 hLat0 (by rwa [← hsLPos0]) (by rwa [← hsOPos0])
                    have hsA_npim : sA.n_pi_m.toNat = sO.n_pi_m.toNat := by rw [hsAEq]
                    exact fd_build_miter_impl Γ hLatches hOuts hAnds hPo hLatch hInitA
                      (by rw [hsAEq, hsOEq, hsLEq]; exact hHdr1)
                      (by rw [hsAEq, hsOEq, hsLEq]; exact hWp)
                      (by rw [hsAEq, hsOEq, hsLEq]; exact hWc)
                      (by rw [hsAEq, hsOEq, hsLEq]; exact hA0p)
                      (by rw [hsAEq, hsOEq, hsLEq]; exact hA1p)
                      (by rw [hsAEq, hsOEq, hsLEq]; exact hRmp)
                      hParse0 rfl rfl rfl rfl hLn0Eq hOut0Eq
                      (by rw [hsA_npim]; simpa [g0] using hAndEm) hQ hmA
                · ftactic =>
                    rename_i okA sA cec2Bs1 mA hLenA _hSpecA hFailA
                    have hsAEqF := hFailA ‹okA = false›
                    have hInitF : FdInitOk sA cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
                        (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                        lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                      rw [hsAEqF]
                      rcases hInitO with
                        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                         h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
                         h33⟩
                      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
                        h17, h18, h19, h20, h21, h22, h23, h24, h25, by rw [hLenA, h26], h27, h28,
                        h29, h30, h31, h32, h33⟩
                    have hsO_a0p : sO.aig0_ptr = d.aig0_ptr := by rw [hsOEq, hsLEq]; exact hA0p
                    have hsO_a1p : sO.aig1_ptr = d.aig1_ptr := by rw [hsOEq, hsLEq]; exact hA1p
                    have hmF : (fdArenaMem sA cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
                        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆
                        (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                         cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mA := by
                      rw [← hsO_a0p, ← hsO_a1p]; framecalc using hm
                    obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse hInitF
                      (by rw [hsAEqF, hsOEq, hsLEq]; exact hWp)
                      (by rw [hsAEqF, hsOEq, hsLEq]; exact hWc) hmF
                    exact hQ 0#64 wb mA hLen (fun h => absurd rfl h) (by framecalc using hmRes)
          · ftactic =>
              rename_i okO sO out0O out1O mO _hSpecO hFailO hO0Len hO1Len
              have hsOEqF := hFailO ‹okO = false›
              have hInitF : FdInitOk sO cxPtr aig0Bs aig1Bs rmapBs cec2Bs
                  (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                  lnxt0L out0O lnxt1L out1O hdr0 hdr1 rm := by
                rw [hsOEqF]
                rcases hInitL with
                  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
                   h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, h31, _, h33⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                  h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hO0Len, h31, hO1Len,
                  h33⟩
              have hsL_a0p : sL.aig0_ptr = d.aig0_ptr := by rw [hsLEq]; exact hA0p
              have hsL_a1p : sL.aig1_ptr = d.aig1_ptr := by rw [hsLEq]; exact hA1p
              have hmF : (fdArenaMem sO cxPtr cec2Bs (fdPiValList rm hdr0.I)
                  (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0O lnxt1L out1O ⋆
                  (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                   cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mO := by
                rw [← hsL_a0p, ← hsL_a1p]; framecalc using hm
              obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse hInitF
                (by rw [hsOEqF, hsLEq]; exact hWp)
                (by rw [hsOEqF, hsLEq]; exact hWc) hmF
              exact hQ 0#64 wb mO hLen (fun h => absurd rfl h) (by framecalc using hmRes)
    · ftactic =>
        rename_i okL sL lnxt0L lnxt1L mL _hSpecL hFailL hL0Len hL1Len
        have hsLEqF := hFailL ‹okL = false›
        have hInitF : FdInitOk sL cxPtr aig0Bs aig1Bs rmapBs cec2Bs
            (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
            lnxt0L out0 lnxt1L out1 hdr0 hdr1 rm := by
          rw [hsLEqF]
          rcases hInit with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
             h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, _, h30, _, h32, h33⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hL0Len, h30, hL1Len, h32, h33⟩
        have hmF : (fdArenaMem sL cxPtr cec2Bs (fdPiValList rm hdr0.I)
            (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0L out0 lnxt1L out1 ⋆
            (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
             cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mL := by
          rw [← hA0p, ← hA1p]; framecalc using hm
        obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse hInitF
          (by rw [hsLEqF]; exact hWp) (by rw [hsLEqF]; exact hWc) hmF
        exact hQ 0#64 wb mL hLen (fun h => absurd rfl h) (by framecalc using hmRes)

/-- FrameCalc V2 WP soundness for `cec_build_aiger_step_miter`. -/
public theorem cec_build_aiger_step_miter_wp (Γ : Env)
    (hInit : Γ.Has "fd_init_ctx" fdInitCtxSpec)
    (hFill : Γ.Has "fd_fill_tables" fdFillTablesSpec)
    (hLatches : Γ.Has "fd_parse_latches" fdParseLatchesSpec)
    (hOuts : Γ.Has "fd_parse_outs" fdParseOutsSpec)
    (hAnds : Γ.Has "fd_emit_ands" fdEmitAndsSpec)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec) :
    ∀ xs m Q X, cecBuildAigerStepMiterSpec xs m Q X →
      Func.wp Γ cec_build_aiger_step_miter_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X
    ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R, hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, hQ⟩
  sym =>
    fsteps_nogrp
    fcall hInit using hm
    fsteps_nogrp
    · ftactic =>
        rename_i workBs' m1 hWLen
        exact hQ 0#64 workBs' m1 hWLen (fun h => absurd rfl h) (by framecalc using hm)
    · tactic =>
        rename_i cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm m1
          hCxNz hInitOk hHdr0 hHdr1 hWp hWc hA0p hA1p hRmp
        have hm1 : (bytesMem s.rmap_ptr rmapBs ⋆
            fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
            (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
             bytesMem d.aig1_ptr aig1Bs ⋆ R)) m1 := by
          rw [hRmp]; framecalc using hm
        clear hm
        sym =>
          fcall hFill using hm1
          tactic =>
            rename_i m2
            have hm2 : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I)
                  (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m2 := by
              rw [hRmp] at hm; framecalc using hm
            clear hm hm1
            have hInitFill : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
                (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
                lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm := by
              rcases hInitOk with
                ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
                 h19, h20, h21, h22, h23, h24, h25, h26, _, _, h29, h30, h31, h32, h33⟩
              have hPiL : (fdPiValList rm hdr0.I).length = hdr0.I := List.length_ofFn
              have hR1L : (fdRemap1LatchList hdr0.I hdr0.L rm).length = hdr1.L := by
                simp only [fdRemap1LatchList, List.length_ofFn, (parseRMap_wf h3).entries_sz]
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                h18, h19, h20, h21, h22, h23, h24, h25, h26, hPiL, hR1L, h29, h30, h31, h32, h33⟩
            exact fd_build_miter_gold Γ hLatches hOuts hAnds hPo hLatch hInitFill hHdr0 hHdr1
              hWp hWc hA0p hA1p hRmp hQ hm2

private theorem cec2_off_align8 {len : BitVec 64} (hLt : len.toNat < 2 ^ 30) :
    let off := (len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    off = BitVec.ofNat 64 (align8Nat len.toNat) ∧
    len.toNat ≤ off.toNat ∧
    off.toNat < 2 ^ 31 := by
  have hAlignLt : align8Nat len.toNat < 2 ^ 31 := by unfold align8Nat; omega
  have hLe : len.toNat ≤ align8Nat len.toNat := by unfold align8Nat; omega
  have hEq : (len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (align8Nat len.toNat) := by
    simpa [BitVec.ofNat_toNat] using align8_bv64 len.toNat (by omega)
  have hToNat : ((len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64).toNat = align8Nat len.toNat := by
    rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hEq, by rw [hToNat]; exact hLe, by rw [hToNat]; exact hAlignLt⟩

/-- FrameCalc V2 WP soundness for `cec_check_aiger_pair`. -/
public theorem cec_check_aiger_pair_wp (Γ : Env)
    (hBuild : Γ.Has "cec_build_aiger_step_miter" cecBuildAigerStepMiterSpec)
    (hCheckBytes : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, cecCheckAigerPairSpec xs m Q X →
      Func.wp Γ cec_check_aiger_pair_body xs m Q X := by
  rintro ⟨descPtr, hintsPtr, hintsLen, ⟨⟩⟩ m Q X
    ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
     hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, hQ⟩
  rw [cecPairDescMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    tactic =>
      have hmBuild : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem d.work_ptr workBs ⋆ (bytesMem hintsPtr hintsBs ⋆ R)) m := by
        rw [cecPairDescMem_eq_At]; framecalc using hm
      clear hm
      sym =>
        fcall hBuild using hmBuild
        fsteps_nogrp
        · ftactic =>
            rename_i cec2Len workBs' m1 hWLen _hFail
            exact hQ fdReject64 workBs' m1 hWLen (Or.inr (Or.inr rfl))
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (by framecalc using hm)
        · ftactic =>
            rename_i cec2Len workBs' m1 hWLen _hOk _hBr
            exact hQ fdReject64 workBs' m1 hWLen (Or.inr (Or.inr rfl))
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (by framecalc using hm)
        · tactic =>
            rename_i cec2Len workBs' m1 hWLen hOk hBr
            have hNe0 : cec2Len ≠ 0#64 := by simpa using hBr
            obtain ⟨g0, g1, rm, p, hCecLeW, hWNz, hWAlign, hP0, hP1, hRm, hProb, hTake⟩ :=
              hOk hNe0
            have hProbWf :=
              buildStepMiterProb_wf (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
                (parseRMap_wf hRm) hProb
            have hEnc := buildStepMiterProb_encode_eq hProb (parseAigerSeq_wf hP0).ands_sz.symm
              (parseAigerSeq_wf hP1).ands_sz.symm (parseRMap_wf hRm).entries_sz
            have hEncLenLt : (encodeCecProbOf p).length < 2 ^ 30 := by
              have hBd := hProbWf.orig_bd
              have hOLe := hProbWf.outs_le
              unfold cecMaxNodes at hBd
              unfold cecMaxOut at hOLe
              have hPFields : p.orig.nodes.size = g0.A + g1.A ∧
                  p.outs = buildStepMiterOuts g0 g1 rm := by
                unfold buildStepMiterProb at hProb
                split at hProb
                · simp only [Option.some.injEq] at hProb
                  subst hProb
                  simp [(parseAigerSeq_wf hP0).ands_sz, (parseAigerSeq_wf hP1).ands_sz]
                · cases hProb
              have hOutLen := buildStepMiterOuts_len g0 g1 rm (parseRMap_wf hRm).entries_sz
              have hOutIf : (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ≤
                  1048576 := by
                rw [← hOutLen, ← hPFields.2]; exact hOLe
              rw [hEnc.1]
              omega
            have hCecLenEq : cec2Len.toNat = (encodeCecProbOf p).length := by
              have hLenT := congrArg List.length hTake
              rwa [List.length_take, Nat.min_eq_left hCecLeW] at hLenT
            have hCecLt : cec2Len.toNat < 2 ^ 30 := by omega
            obtain ⟨hOffEq, hCecLeOff, hOffLt⟩ := cec2_off_align8 hCecLt
            let off := (cec2Len + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
            have hCecLeOff' : cec2Len.toNat ≤ off.toNat := hCecLeOff
            have hOffLtCap : off.toNat < d.work_cap.toNat := Nat.lt_of_not_le hc
            have hOffLeW : off.toNat ≤ workBs'.length := by omega
            let probBs := encodeCecProbOf p
            let padBs := (workBs'.drop cec2Len.toNat).take (off.toNat - cec2Len.toNat)
            let workTail := workBs'.drop off.toNat
            have hSplit1 := bytesMem_split d.work_ptr workBs' (off := off.toNat) hOffLeW
            have hTakeOffLen : (workBs'.take off.toNat).length = off.toNat := by
              simp [List.length_take, Nat.min_eq_left hOffLeW]
            have hSplit2 := bytesMem_split d.work_ptr (workBs'.take off.toNat)
              (off := cec2Len.toNat) (by rw [hTakeOffLen]; exact hCecLeOff')
            have hProbTake : (workBs'.take off.toNat).take cec2Len.toNat = probBs := by
              rw [List.take_take, Nat.min_eq_left hCecLeOff']; exact hTake
            have hPadTake : (workBs'.take off.toNat).drop cec2Len.toNat = padBs := by
              dsimp only [padBs]
              rw [list_drop_take_add, show cec2Len.toNat + (off.toNat - cec2Len.toNat) =
                off.toNat by omega]
            have hPtrOff : d.work_ptr + BitVec.ofNat 64 off.toNat = d.work_ptr + off := by
              simp [BitVec.ofNat_toNat]
            rw [hSplit1, hSplit2, hProbTake, hPadTake, hPtrOff] at hm
            have hWorkTailLen : workTail.length = (d.work_cap - off).toNat := by
              dsimp only [workTail]
              rw [List.length_drop, hWLen, BitVec.toNat_sub_of_le (by c0_bv_omega)]
            have hmCheck : (bytesMem d.work_ptr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
                bytesMem (d.work_ptr + off) workTail ⋆
                (bytesMem (d.work_ptr + BitVec.ofNat 64 cec2Len.toNat) padBs ⋆
                 cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                 bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m1 := by
              framecalc using hm
            clear hm
            sym =>
              fcall hCheckBytes using hmCheck
              fsteps_nogrp
              ftactic =>
                rename_i res workTail' m2 hWtLen hResCases hAcc hSat
                have hPadLen : padBs.length = off.toNat - cec2Len.toNat := by
                  dsimp only [padBs]
                  rw [List.length_take, List.length_drop, hWLen]; omega
                have hPfxLen : (probBs ++ padBs).length = off.toNat := by
                  rw [List.length_append, show probBs.length = cec2Len.toNat from hCecLenEq.symm,
                    hPadLen]
                  omega
                have hJoin1 : d.work_ptr + BitVec.ofNat 64 cec2Len.toNat =
                    d.work_ptr + BitVec.ofNat 64 probBs.length := by
                  rw [hCecLenEq]
                have hJoin2 : d.work_ptr + off =
                    d.work_ptr + BitVec.ofNat 64 (probBs ++ padBs).length := by
                  rw [hPfxLen, hPtrOff]
                let workBs'' := probBs ++ padBs ++ workTail'
                have hWLen'' : workBs''.length = d.work_cap.toNat := by
                  have hOffSubEq :
                      (d.work_cap - (cec2Len + 7 &&& 18446744073709551608)).toNat =
                        d.work_cap.toNat - off.toNat := by
                    change (d.work_cap - off).toNat = _
                    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hOffLtCap))
                  dsimp only [workBs'']
                  rw [List.length_append, hPfxLen, hWtLen, hOffSubEq]
                  omega
                have hmRes : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                    bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs'' ⋆ R) m2 := by
                  have h1 : (bytesMem d.work_ptr (probBs ++ padBs) ⋆
                      bytesMem (d.work_ptr + off) workTail' ⋆
                      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                       bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                       bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
                    rw [← bytesMem_join hJoin1]; framecalc using hm
                  have h2 : (bytesMem d.work_ptr workBs'' ⋆
                      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                       bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                       bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
                    dsimp only [workBs'']
                    rw [← bytesMem_join hJoin2]; framecalc using h1
                  framecalc using h2
                have hProbEq : ∀ {p'}, parseCecProb probBs = some p' → p' = p := by
                  intro p' hParseP'
                  have h1 := parseCecProb_encodeCecProbOf hProbWf
                  dsimp only [probBs] at hParseP'
                  rw [h1, Option.some.injEq] at hParseP'
                  exact hParseP'.symm
                refine hQ res workBs'' m2 hWLen'' ?_ ?_ ?_ hmRes
                · simpa [fdAccept64, fdSat64, fdReject64,
                    LeanQbe.T.Examples.Cec.Spec.cecAccept64,
                    LeanQbe.T.Examples.Cec.Spec.cecSat64,
                    LeanQbe.T.Examples.Cec.Spec.cecReject64] using hResCases
                · intro hResAcc
                  have hCecAcc : res = LeanQbe.T.Examples.Cec.Spec.cecAccept64 := by
                    simpa [fdAccept64, LeanQbe.T.Examples.Cec.Spec.cecAccept64] using hResAcc
                  obtain ⟨p', hParseP', hMiter⟩ := hAcc hCecAcc
                  exact ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hProbEq hParseP' ▸ hMiter⟩
                · intro hResSat
                  have hCecSat : res = LeanQbe.T.Examples.Cec.Spec.cecSat64 := by
                    simpa [fdSat64, LeanQbe.T.Examples.Cec.Spec.cecSat64] using hResSat
                  obtain ⟨p', hParseP', hNonEq⟩ := hSat hCecSat
                  exact ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hProbEq hParseP' ▸ hNonEq⟩
