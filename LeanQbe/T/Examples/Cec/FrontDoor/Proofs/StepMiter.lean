/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.Spec.Driver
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
import LeanQbe.T.Logic.Arith

/-!
# Parametric Top-Level Front-Door WP Soundness (`Cec/FrontDoor/Proofs/StepMiter.lean`)

Defines `fdBuildStepMiterBodyOf` and `fdCheckPairBodyOf` (matching both `v07` `FrontDoor` and
`v19` `FrontDoor19` compiled `Func` bodies by `rfl`), proves `cec_build_step_miter_wp_of` and
`cec_check_pair_wp_of`, and instantiates `cec_build_aiger_step_miter_wp` and
`cec_check_aiger_pair_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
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

private theorem fdArenaMem_extract_ctx {s : FdCtxState} {cxPtr : BitVec 64}
    {cec2Bs : List UInt8} {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    ∃ Rctx, (fdCtxMem cxPtr s ⋆ Rctx) m := by
  unfold fdArenaMem at hm; dsimp only at hm
  exact ⟨_, by fperm hm⟩

private theorem fd_step_collapse_ret0_base {s : FdCtxState} {descPtr cxPtr : BitVec 64}
    {d : CecPairDescState} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {R : Mem 64 → Prop}
    {Q : Tup Val [i64] → Mem 64 → Prop} {m : Mem 64}
    (hInit : FdInitBase s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m)
    (hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m') :
    Q (0#64, ()) m := by
  rw [hA0p, hA1p] at hm
  obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse_base (m := m) hInit hWp hWc
    (R := bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
      cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)
    (by fperm hm)
  exact hRet0 wb m hLen (by fperm hmRes)

public theorem parseCh_pos_le_len {bs : List UInt8} {p : Nat} {b : UInt8} {p' : Nat}
    (h : parseCh bs p b = some p') : p' ≤ bs.length := by
  unfold parseCh at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · cases h
  · cases h

private theorem parseLatchesAux_pos_le_len {bs : List UInt8} {I M total : Nat} :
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
          · exact ih (idx + 1) pos3 _ _ resNxt resRst pos'
              (by omega) hlt (parseCh_pos_le_len hc) h
        · have hne32 : (bs[pos1] == 32) = false := beq_false_of_ne hb32
          simp [hne32] at h
    · simp at h

public theorem parseAigOutsAux_pos_le_len {bs : List UInt8} {M k pos : Nat}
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
      exact ih (parseCh_pos_le_len hc) h

private theorem fd_latchPairs_finRange_len (g0 g1 : AigerSeq) (rm : RMap) (nPiM : Nat)
    (hRmSz : rm.entries.size = g1.L) :
    ((List.finRange g1.L).filterMap (fun i => fdLatchPairOf g0 g1 rm nPiM i.val)).length =
      fdNMapped rm := by
  have hFin : (List.finRange g1.L).map Fin.val = List.range g1.L := by
    apply List.ext_getElem (by simp); intro k _ _; simp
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
  unfold buildStepMiterOuts; dsimp only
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
    {cec2Bs1 cec2Bs2 cec2Bs3 : List UInt8} {nPiM nGatesM nOutM : Nat}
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
    intro l; induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]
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
    simp only [Array.toList_append, Array.toList_map, List.flatMap_append, u32sLE]
  have hB2Split : (cec2Bs2.drop 20).take (8 * nGatesM) =
      (cec2Bs1.drop 20).take (8 * g0.A) ++ (cec2Bs2.drop (20 + 8 * g0.A)).take (8 * g1.A) := by
    rw [hNGM, Nat.mul_add, List.take_add]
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
          rw [List.length_append, hPoLen] at h0; omega
      have hPOuts : p.outs = poPairs ++ latchPairs := by
        have hEqOuts := fd_buildStepMiterOuts_eq g0 g1 rm
        rw [← hNPiM] at hEqOuts
        change buildStepMiterOuts g0 g1 rm =
            if (poPairs ++ latchPairs).isEmpty then [(0, 0)] else poPairs ++ latchPairs at hEqOuts
        rw [hPDef]; dsimp only; rw [hEqOuts]; simp [hNe]
      rw [hPOuts, List.flatMap_append, u32sLE_append]
      exact List.take_left' (by rw [hPairLen, hPoLen])
  rw [List.take_add (l := cec2Bs3) (i := 20 + 8 * nGatesM) (j := 8 * g0.O),
    List.take_add (l := cec2Bs3) (i := 20) (j := 8 * nGatesM),
    List.take_add (l := encodeCecProbOf p) (i := 20 + 8 * nGatesM) (j := 8 * g0.O),
    List.take_add (l := encodeCecProbOf p) (i := 20) (j := 8 * nGatesM)]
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
  sym => fsteps_nogrp

/-! ## 1. Shared Parametric HOAS Bodies (`fdBuildStepMiterBodyOf` & `fdCheckPairBodyOf`) -/

@[expose] public def fdEmitPairsTailExpr {V} {L : List Ty → Type} (cxPtr : V i64) :
    Expr V L [i64] :=
  Expr.call "fd_emit_po_pairs" (as := [i64]) (bs := []) (Arg.var cxPtr, ()) fun _ =>
    Expr.call "fd_emit_latch_pairs" (as := [i64]) (bs := []) (Arg.var cxPtr, ()) fun _ =>
      Expr.let_ (op2 (.add i64) (Arg.var cxPtr) (Arg.imm 80)) fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld => Expr.ret (Arg.var ld, ())

@[expose] public def fdParseSideExpr {V} {L : List Ty → Type} (cxPtr : V i64) (side : BitVec 32)
    (mid : Expr V L [i64] → Expr V L [i64]) (kNext : Expr V L [i64]) : Expr V L [i64] :=
  Expr.call "fd_parse_latches" (as := [i64, i32]) (bs := [.bool])
    (Arg.var cxPtr, Arg.imm side, ()) fun pL =>
    Expr.jnz (Arg.var pL.fst)
      (Expr.call "fd_parse_outs" (as := [i64, i32]) (bs := [.bool])
        (Arg.var cxPtr, Arg.imm side, ()) fun pO =>
        Expr.jnz (Arg.var pO.fst)
          (mid (Expr.call "fd_emit_ands" (as := [i64, i32]) (bs := [.bool])
            (Arg.var cxPtr, Arg.imm side, ()) fun pA =>
            Expr.jnz (Arg.var pA.fst) kNext (Expr.ret (Arg.imm 0, ()))))
          (Expr.ret (Arg.imm 0, ())))
      (Expr.ret (Arg.imm 0, ()))

/-- Per-side optional middle expression builder (`id` for `v07`, `fd19_skip_props` for `v19`). -/
public abbrev FdMidFn : Type 1 :=
  ∀ (V : Ty → Type) (L : List Ty → Type), V i64 → BitVec 32 → Expr V L [i64] → Expr V L [i64]

@[expose] public def fdBuildStepMiterBodyOf (initSym : Sym) (mid : FdMidFn) :
    Func [i64] [i64] :=
  fun V L p =>
    Expr.call initSym (as := [i64]) (bs := [i64]) (Arg.var p.fst, ()) fun cx =>
      Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var cx.fst) (Arg.imm 0)) fun p1 =>
        Expr.jnz (Arg.var p1.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.call "fd_fill_tables" (as := [i64]) (bs := []) (Arg.var cx.fst, ()) fun _ =>
            fdParseSideExpr cx.fst 0 (mid V L cx.fst 0)
              (fdParseSideExpr cx.fst 1 (mid V L cx.fst 1) (fdEmitPairsTailExpr cx.fst)))

@[expose] public def fdCheckPairBodyOf (buildSym : Sym) : Func [i64, i64, i64] [i64] :=
  fun _ _ p =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var p.fst) (Arg.imm 0)) fun p1 =>
      Expr.jnz (Arg.var p1.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 48)) fun p2 =>
          Expr.load i64 (Arg.var p2.fst) fun ld =>
            Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 56)) fun p3 =>
              Expr.load i64 (Arg.var p3.fst) fun ld1 =>
                Expr.call buildSym (as := [i64]) (bs := [i64]) (Arg.var p.fst, ()) fun p4 =>
                  Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var p4.fst) (Arg.imm 0)) fun p5 =>
                    Expr.jnz (Arg.var p5.fst) (Expr.ret (Arg.imm 0, ()))
                      (Expr.let_ (op2 (.add i64) (Arg.var p4.fst) (Arg.imm 7)) fun p6 =>
                        Expr.let_ (op2 (.and i64) (Arg.var p6.fst) (Arg.imm 0xFFFFFFFFFFFFFFF8))
                          fun p7 =>
                          Expr.let_ (op2 (.cmp .uge i64 .bool rfl) (Arg.var p7.fst) (Arg.var ld1))
                            fun p8 =>
                            Expr.jnz (Arg.var p8.fst) (Expr.ret (Arg.imm 0, ()))
                              (Expr.let_ (op2 (.add i64) (Arg.var ld) (Arg.var p7.fst)) fun p9 =>
                                Expr.let_ (op2 (.sub i64) (Arg.var ld1) (Arg.var p7.fst))
                                  fun p10 =>
                                  Expr.call "cec_check_bytes"
                                    (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                    (Arg.var ld, Arg.var p4.fst, Arg.var p.snd.fst,
                                     Arg.var p.snd.snd.fst, Arg.var p9.fst, Arg.var p10.fst, ())
                                    fun pr => Expr.ret (Arg.var pr.fst, ()))))

/-! ## 2. Shared Tail & Per-Side Stage WP Soundness -/

private theorem fd_emit_pairs_tail_wp (Γ : Env)
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs1 cec2Bs2 : List UInt8}
    {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {g0 g1 : AigerSeq}
    {okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop}
    {s : FdCtxState} {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {m : Mem 64}
    (hBase : FdInitBase s cxPtr aig0Bs aig1Bs rmapBs cec2Bs2
      (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
      lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hG0Wf : g0.Wf) (hG1Wf : g1.Wf)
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
    (hMkPost : ∀ (p : CecProb) (res : BitVec 64) (workBs' : List UInt8),
      res.toNat ≤ workBs'.length → d.work_ptr ≠ 0#64 → d.work_ptr.toNat % 8 = 0 →
      parseRMap rmapBs g0.I g0.L g1.L = some rm →
      buildStepMiterProb g0 g1 rm = some p →
      workBs'.take res.toNat = encodeCecProbOf p →
      okPost d aig0Bs aig1Bs rmapBs res workBs')
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 → okPost d aig0Bs aig1Bs rmapBs res workBs') →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m')
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs2 (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    wp Γ Q X (fdEmitPairsTailExpr cxPtr) m := by
  have t := hBase.2.2
  have hRmap := t.1
  have hIEq := t.2.1
  have hOEq := t.2.2.1
  have hNPiM := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNGM := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNOM := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNOBd := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaxN := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCecLen := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases fdInitBase_buf_lens hBase with
    ⟨hCecBs, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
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
  apply wp_call_of_spec; apply hPo
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs2, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm, g0, g1,
    (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
      bytesMem d.rmap_ptr rmapBs ⋆ R),
    hBase, hOut0Eq, hOut1Eq, hG0Wf, hG1Wf, hG0I, hG0L, hG0O, hG0A, hG1I, hG1L, hG1O, hG1A,
    by fperm hm, ?_⟩
  intro cec2Bs3 m3 hLen3 hPoHdr hPoGates hPoOuts _ hm3
  have hBase3 := fdInitBase_with_bufs hBase (by rw [hLen3, hCecBs])
    hPiLen hR1Len hL0Len hO0Len hL1Len hO1Len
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
  apply wp_call_of_spec; apply hLatch
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs3, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm, p, g0, g1,
    (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆ R),
    hBase3, hLn0Eq, hLn1Eq, hG0Wf, hG1Wf, hG0I, hG0L, hG0O, hG0A, hG1I, hG1L, hG1O, hG1A,
    hProb, hTakeP, by rw [hRmp]; fperm hm3, ?_⟩
  intro cec2Bs4 m4 hCec4Eq hm4
  rw [hRmp] at hm4
  have hCec4Len : cec2Bs4.length = s.cec2_len.toNat := by
    rw [hCec4Eq, hEnc.1, hCecLen, hNGM, hNOM, hG0A, hG1A, hG0O]
  have hBase4 := fdInitBase_with_bufs hBase hCec4Len hPiLen hR1Len hL0Len hO0Len hL1Len hO1Len
  have hm4'' : (fdArenaMem s cxPtr cec2Bs4 (fdPiValList rm hdr0.I)
      (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
       bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m4 := by fperm hm4
  obtain ⟨workBs', hLen', hTake', hmRes⟩ := fd_arena_collapse_base hBase4 hWp hWc hm4''
  obtain ⟨Rctx, hmCtx⟩ := fdArenaMem_extract_ctx hm4''
  refine fd_ret_cec2_len_wp Γ Q X cxPtr s Rctx m4 hmCtx ?_
  have hWNz := hLay.2.2.2.2.2.2.2.2.1
  have hWAlign := hLay.2.2.2.2.2.2.2.2.2.1
  refine hQ s.cec2_len workBs' m4 hLen' ?_ (by fperm hmRes)
  intro _
  have hLenTake : cec2Bs4.length ≤ workBs'.length := by
    have h1 : (workBs'.take cec2Bs4.length).length ≤ workBs'.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    rwa [hTake'] at h1
  exact hMkPost p s.cec2_len workBs' (by omega) (hWp ▸ hWNz) (hWp ▸ hWAlign)
    (by rwa [hG0I, hG0L, hG1L]) hProb (by rw [← hCec4Len, hTake', hCec4Eq])

private def FdKeep (s' s : FdCtxState) : Prop :=
  s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧
  s'.aig0_ptr = s.aig0_ptr ∧ s'.aig1_ptr = s.aig1_ptr ∧
  s'.rmap_ptr = s.rmap_ptr ∧ s'.cec2_len = s.cec2_len ∧
  s'.n_pi_m = s.n_pi_m ∧ s'.A0 = s.A0 ∧ s'.pos1 = s.pos1

private theorem FdKeep.of_pos0 {s' s : FdCtxState} {p : BitVec 64}
    (h : s' = { s with pos0 := p }) : FdKeep s' s := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def FdKeep1 (s' s : FdCtxState) : Prop :=
  s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧
  s'.aig0_ptr = s.aig0_ptr ∧ s'.aig1_ptr = s.aig1_ptr ∧
  s'.rmap_ptr = s.rmap_ptr ∧ s'.cec2_len = s.cec2_len ∧
  s'.n_pi_m = s.n_pi_m ∧ s'.A0 = s.A0

private theorem FdKeep1.of_pos1 {s' s : FdCtxState} {p : BitVec 64}
    (h : s' = { s with pos1 := p }) : FdKeep1 s' s := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem FdKeep.trans {a b c : FdCtxState} (h1 : FdKeep a b) (h2 : FdKeep b c) :
    FdKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

private theorem FdKeep1.trans {a b c : FdCtxState} (h1 : FdKeep1 a b) (h2 : FdKeep1 b c) :
    FdKeep1 a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

private theorem fd_pos_toNat_of_pos0 {s s' : FdCtxState} {pos len : Nat}
    (hs' : s' = { s with pos0 := BitVec.ofNat 64 pos }) (hLe : pos ≤ len) (hLt : len < 2 ^ 64) :
    s'.pos0.toNat = pos := by
  subst hs'; dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe hLt)]

private theorem fd_pos_toNat_of_pos1 {s s' : FdCtxState} {pos len : Nat}
    (hs' : s' = { s with pos1 := BitVec.ofNat 64 pos }) (hLe : pos ≤ len) (hLt : len < 2 ^ 64) :
    s'.pos1.toNat = pos := by
  subst hs'; dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe hLt)]

/-- Obligation for the optional middle property-skip step (`id` for `v07`, `fd19_skip_props`
for `v19`) between `fd_parse_outs` and `fd_emit_ands`. -/
public abbrev FdMidStepOblig {Hdr Mid : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr)
    (mid : FdMidFn)
    (MidRel : List UInt8 → Hdr → Nat → Nat → Mid → Prop)
    (Γ : Env) : Prop :=
  ∀ (side : BitVec 32) (cxPtr : BitVec 64) (sO : FdCtxState)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (ln0 out0 ln1 out1 : List (BitVec 32)) (hdr0 hdr1 : Hdr) (rm : RMap)
    (Rframe : Mem 64 → Prop) (Q : Post [i64]) (X : XPost)
    (kNext : Expr Val Cont [i64]) (mO : Mem 64),
    (side = 0#32 ∨ side = 1#32) →
    (if side == 0#32 then sO.pos0.toNat ≤ aig0Bs.length else sO.pos1.toNat ≤ aig1Bs.length) →
    initOk sO cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      (fdPiValList rm (toHdr hdr0).I)
      (fdRemap1LatchList (toHdr hdr0).I (toHdr hdr0).L rm)
      ln0 out0 ln1 out1 hdr0 hdr1 rm →
    (bytesMem sO.aig0_ptr aig0Bs ⋆ bytesMem sO.aig1_ptr aig1Bs ⋆
      fdArenaMem sO cxPtr cec2Bs (fdPiValList rm (toHdr hdr0).I)
        (fdRemap1LatchList (toHdr hdr0).I (toHdr hdr0).L rm)
        ln0 out0 ln1 out1 ⋆ Rframe) mO →
    (∀ mF,
      (bytesMem sO.aig0_ptr aig0Bs ⋆ bytesMem sO.aig1_ptr aig1Bs ⋆
        fdArenaMem sO cxPtr cec2Bs (fdPiValList rm (toHdr hdr0).I)
          (fdRemap1LatchList (toHdr hdr0).I (toHdr hdr0).L rm)
          ln0 out0 ln1 out1 ⋆ Rframe) mF →
      Q (0#64, ()) mF) →
    (∀ (sM : FdCtxState) (posM : Nat) (mw : Mid) (mM : Mem 64),
      (if side == 0#32 then
        sM = { sO with pos0 := BitVec.ofNat 64 posM } ∧
        posM ≤ aig0Bs.length ∧ MidRel aig0Bs hdr0 sO.pos0.toNat posM mw
       else
        sM = { sO with pos1 := BitVec.ofNat 64 posM } ∧
        posM ≤ aig1Bs.length ∧ MidRel aig1Bs hdr1 sO.pos1.toNat posM mw) →
      (bytesMem sO.aig0_ptr aig0Bs ⋆ bytesMem sO.aig1_ptr aig1Bs ⋆
        fdArenaMem sM cxPtr cec2Bs (fdPiValList rm (toHdr hdr0).I)
          (fdRemap1LatchList (toHdr hdr0).I (toHdr hdr0).L rm)
          ln0 out0 ln1 out1 ⋆ Rframe) mM →
      wp Γ Q X kNext mM) →
    wp Γ Q X (mid Val Cont cxPtr side kNext) mO

private theorem fd_build_miter_impl_of
    {Hdr Mid : Type} {toHdr : Hdr → AigerHdr} {initOk : FdInitOkPred Hdr}
    {mid : FdMidFn}
    {MidRel : List UInt8 → Hdr → Nat → Nat → Mid → Prop}
    {okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop}
    (Γ : Env)
    (hToBase : ∀ {s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      FdInitBase s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 (toHdr h0) (toHdr h1) rm)
    (hInitPos1 : ∀ {s cx p a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      initOk { s with pos1 := p } cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm)
    (hInitBufs : ∀ {s cx a0 a1 rmBs cec2 cec2' pv pv' r1 r1' l0 l0' o0 o0' l1 l1' o1 o1'
        h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      cec2'.length = s.cec2_len.toNat → pv'.length = (toHdr h0).I → r1'.length = (toHdr h1).L →
      l0'.length = (toHdr h0).L → o0'.length = (toHdr h0).O →
      l1'.length = (toHdr h1).L → o1'.length = (toHdr h1).O →
      initOk s cx a0 a1 rmBs cec2' pv' r1' l0' o0' l1' o1' h0 h1 rm)
    (hLatches : Γ.Has "fd_parse_latches" (fdParseLatchesSpecOf toHdr initOk))
    (hOuts : Γ.Has "fd_parse_outs" (fdParseOutsSpecOf toHdr initOk))
    (hMid : FdMidStepOblig toHdr initOk mid MidRel Γ)
    (hAnds : Γ.Has "fd_emit_ands" (fdEmitAndsSpecOf toHdr initOk))
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs1 : List UInt8}
    {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {raw0 raw1 : Hdr} {rm : RMap} {g0 : AigerSeq}
    {s : FdCtxState} {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {m : Mem 64}
    (hInit : initOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
      (fdPiValList rm (toHdr raw0).I) (fdRemap1LatchList (toHdr raw0).I (toHdr raw0).L rm)
      lnxt0 out0 lnxt1 out1 raw0 raw1 rm)
    (hPos1Le : s.pos1.toNat ≤ aig1Bs.length)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hG0Wf : g0.Wf)
    (hG0I : g0.I = (toHdr raw0).I) (hG0L : g0.L = (toHdr raw0).L)
    (hG0O : g0.O = (toHdr raw0).O) (hG0A : g0.A = (toHdr raw0).A)
    (hLn0Eq : lnxt0 = g0.latchNext.toList.map UInt32.toBitVec)
    (hOut0Eq : out0 = g0.outs.toList.map UInt32.toBitVec)
    (hAnd0Take : (cec2Bs1.drop 20).take (8 * (toHdr raw0).A) =
      u32sLE ((g0.ands.toList.map fun (r1, r0) =>
        (remapGoldLit (toHdr raw0).I (toHdr raw0).L s.n_pi_m.toNat rm.piConsts r1,
         remapGoldLit (toHdr raw0).I (toHdr raw0).L s.n_pi_m.toNat rm.piConsts r0)).flatMap
          fun g => [g.1.toNat, g.2.toNat]))
    (hAssemble1 : ∀ (arrL : Array UInt32) (lrst : Array LatchReset) (posL : Nat)
        (arrO : Array UInt32) (posO : Nat) (mw1 : Mid) (posM : Nat)
        (arrA : Array (UInt32 × UInt32)) (posA : Nat),
      parseLatchesAux aig1Bs (toHdr raw1).I (toHdr raw1).M (toHdr raw1).L
        0 s.pos1.toNat #[] #[] = some (arrL, lrst, posL) →
      parseAigOutsAux aig1Bs (toHdr raw1).M (toHdr raw1).O posL #[] = some (arrO, posO) →
      MidRel aig1Bs raw1 posO posM mw1 →
      parseAigAndsAux aig1Bs (toHdr raw1).I (toHdr raw1).L (toHdr raw1).A
        0 posM #[] = some (arrA, posA) →
      let g1 : AigerSeq :=
        { I := (toHdr raw1).I, L := (toHdr raw1).L, O := (toHdr raw1).O, A := (toHdr raw1).A
          latchNext := arrL, latchReset := lrst, outs := arrO, ands := arrA }
      g1.Wf ∧
      ∀ (p : CecProb) (res : BitVec 64) (workBs' : List UInt8),
        res.toNat ≤ workBs'.length → d.work_ptr ≠ 0#64 → d.work_ptr.toNat % 8 = 0 →
        parseRMap rmapBs g0.I g0.L g1.L = some rm →
        buildStepMiterProb g0 g1 rm = some p →
        workBs'.take res.toNat = encodeCecProbOf p →
        okPost d aig0Bs aig1Bs rmapBs res workBs')
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 → okPost d aig0Bs aig1Bs rmapBs res workBs') →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m')
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs1 (fdPiValList rm (toHdr raw0).I)
        (fdRemap1LatchList (toHdr raw0).I (toHdr raw0).L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    wp Γ Q X (fdParseSideExpr cxPtr 1 (mid Val Cont cxPtr 1) (fdEmitPairsTailExpr cxPtr)) m := by
  let hdr0 := toHdr raw0
  let hdr1 := toHdr raw1
  have hBase := hToBase hInit
  have hMemPre : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs1 (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m := by
    rw [hA0p, hA1p]; fperm hm
  rcases fdInitBase_buf_lens hBase with
    ⟨hCec1L, hPiL, hR1L, _, hO0InitL, _, hO1InitL, hLay⟩
  have hA1LenLt : aig1Bs.length < 2 ^ 64 := by
    have hL := hLay.2.1; have := s.aig1_len.isLt; omega
  have hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb m' hL hm' => hQ 0#64 wb m' hL (fun h => absurd rfl h) hm'
  have hb1 : (1 == 0#32) = false := rfl
  unfold fdParseSideExpr
  apply wp_call_of_spec; apply hLatches
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs1, fdPiValList rm hdr0.I,
    fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0, out0, lnxt1, out1, raw0, raw1, rm,
    (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit, hMemPre, ?_⟩
  intro okL sL lnxt0L lnxt1L mL hSpecL hFailL hL0Len hL1Len hmL
  rw [wp_jnz]; constructor
  · intro hOkL
    dsimp only [Arg.val] at hOkL
    have hSpecL' := hSpecL hOkL; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hSpecL'
    obtain ⟨arrL, lrstL, posL, hLat1, hsLEq, hLn1Eq, hLn0Kept⟩ := hSpecL'
    have hkL : FdKeep1 sL s := FdKeep1.of_pos1 hsLEq
    have hPosLLe : posL ≤ aig1Bs.length :=
      parseLatchesAux_pos_le_len (hdr1.L - 0) 0 s.pos1.toNat #[] #[] arrL lrstL posL rfl
        (Nat.zero_le _) hPos1Le hLat1
    have hInitL := hInitBufs (hsLEq ▸ hInitPos1 hInit)
      (by rw [hkL.2.2.2.2.2.1]; exact hCec1L) hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    have hsLPos1 : sL.pos1.toNat = posL := fd_pos_toNat_of_pos1 hsLEq hPosLLe hA1LenLt
    apply wp_call_of_spec; apply hOuts
    dsimp only [vals, Arg.val]
    refine ⟨sL, aig0Bs, aig1Bs, rmapBs, cec2Bs1, fdPiValList rm hdr0.I,
      fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0L, out0, lnxt1L, out1, raw0, raw1, rm,
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitL,
      by rw [hkL.2.2.1, hkL.2.2.2.1]; exact hmL, ?_⟩
    intro okO sO out0O out1O mO hSpecO hFailO hO0Len hO1Len hmO
    rw [wp_jnz]; constructor
    · intro hOkO
      dsimp only [Arg.val] at hOkO
      have hSpecO' := hSpecO hOkO; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hSpecO'
      obtain ⟨arrO, posO, hOut1, hsOEq, hOut1Eq, hOut0Kept⟩ := hSpecO'
      have hkOL : FdKeep1 sO sL := FdKeep1.of_pos1 hsOEq
      have hkO : FdKeep1 sO s := hkOL.trans hkL
      have hOut1' : parseAigOutsAux aig1Bs hdr1.M hdr1.O posL #[] = some (arrO, posO) := by
        rwa [← hsLPos1]
      have hPosOLe : posO ≤ aig1Bs.length := parseAigOutsAux_pos_le_len hPosLLe hOut1'
      have hInitO := hInitBufs (hsOEq ▸ hInitPos1 hInitL)
        (by rw [hkO.2.2.2.2.2.1]; exact hCec1L) hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      have hsOPos1 : sO.pos1.toNat = posO := fd_pos_toNat_of_pos1 hsOEq hPosOLe hA1LenLt
      refine hMid 1 cxPtr sO aig0Bs aig1Bs rmapBs cec2Bs1 lnxt0L out0O lnxt1L out1O
        raw0 raw1 rm (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) Q X _ mO
        (Or.inr rfl) (by simp only [hb1, Bool.false_eq_true, ↓reduceIte, hsOPos1]; exact hPosOLe)
        hInitO (by rw [hkOL.2.2.1, hkOL.2.2.2.1]; exact hmO)
        (fun mF hmF => fd_step_collapse_ret0_base (hToBase hInitO)
          (hkO.1.trans hWp) (hkO.2.1.trans hWc)
          (hkO.2.2.1.trans hA0p) (hkO.2.2.2.1.trans hA1p) hmF hRet0) ?_
      intro sM posM mw1 mM hMidRes hmM
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hMidRes
      rcases hMidRes with ⟨hsMEq, hPosMLe, hMidRel1⟩
      rw [hsOPos1] at hMidRel1
      have hkMO : FdKeep1 sM sO := FdKeep1.of_pos1 hsMEq
      have hkM : FdKeep1 sM s := hkMO.trans hkO
      have hInitM : initOk sM cxPtr aig0Bs aig1Bs rmapBs cec2Bs1
          (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
          lnxt0L out0O lnxt1L out1O raw0 raw1 rm := hsMEq ▸ hInitPos1 hInitO
      have hsMPos1 : sM.pos1.toNat = posM := fd_pos_toNat_of_pos1 hsMEq hPosMLe hA1LenLt
      apply wp_call_of_spec; apply hAnds
      dsimp only [vals, Arg.val]
      refine ⟨sM, aig0Bs, aig1Bs, rmapBs, cec2Bs1, lnxt0L, out0O, lnxt1L, out1O, raw0, raw1, rm,
        (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitM,
        by rw [hkMO.2.2.1, hkMO.2.2.2.1]; exact hmM, ?_⟩
      intro okA sA cec2Bs2 mA hLenA hSpecA hFailA hmA
      rw [wp_jnz]; constructor
      · intro hOkA
        dsimp only [Arg.val] at hOkA
        have hSpecA' := hSpecA hOkA; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hSpecA'
        obtain ⟨arrA, posA, hAnd1, hsAEq, hAndPfx, hAndEm, _⟩ := hSpecA'
        have hkAM : FdKeep1 sA sM := FdKeep1.of_pos1 hsAEq
        have hkA : FdKeep1 sA s := hkAM.trans hkM
        have hInitA := hInitBufs (hsAEq ▸ hInitPos1 hInitM)
          (hLenA.trans (by rw [hkA.2.2.2.2.2.1]; exact hCec1L))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        obtain ⟨hG1Wf, hMkPost⟩ :=
          hAssemble1 arrL lrstL posL arrO posO mw1 posM arrA posA hLat1 hOut1' hMidRel1
            (by rwa [← hsMPos1])
        rw [hkMO.2.2.1, hkMO.2.2.2.1, hkOL.2.2.1, hkOL.2.2.2.1, hkL.2.2.1, hkL.2.2.2.1,
          hA0p, hA1p] at hmA
        exact fd_emit_pairs_tail_wp Γ hPo hLatch (hToBase hInitA)
          (hkA.1.trans hWp) (hkA.2.1.trans hWc) (hkA.2.2.2.2.1.trans hRmp)
          hG0Wf hG1Wf hG0I hG0L hG0O hG0A rfl rfl rfl rfl
          (hLn0Kept.trans hLn0Eq) (hOut0Kept.trans hOut0Eq) hLn1Eq hOut1Eq
          (by rw [hkA.2.2.2.2.2.2.1]; exact hAnd0Take)
          hAndPfx
          (by rw [hkA.2.2.2.2.2.2.1, ← hkM.2.2.2.2.2.2.1]; exact hAndEm)
          hMkPost hQ (by fperm hmA)
      · intro hNoA
        dsimp only [Arg.val] at hNoA
        have hFA : okA = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoA; cases hNoA
        rw [hFailA hFA] at hmA
        have hBaseF := fdInitBase_with_bufs (hToBase hInitM)
          (hLenA.trans (by rw [hkM.2.2.2.2.2.1]; exact hCec1L))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        rw [wp_ret]
        exact fd_step_collapse_ret0_base hBaseF (hkM.1.trans hWp) (hkM.2.1.trans hWc)
          (hkM.2.2.1.trans hA0p) (hkM.2.2.2.1.trans hA1p) hmA hRet0
    · intro hNoO
      dsimp only [Arg.val] at hNoO
      have hFO : okO = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoO; cases hNoO
      rw [hFailO hFO] at hmO
      have hBaseF := fdInitBase_with_bufs (hToBase hInitL)
        (by rw [hkL.2.2.2.2.2.1]; exact hCec1L) hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      rw [wp_ret]
      exact fd_step_collapse_ret0_base hBaseF (hkL.1.trans hWp) (hkL.2.1.trans hWc)
        (hkL.2.2.1.trans hA0p) (hkL.2.2.2.1.trans hA1p) hmO hRet0
  · intro hNoL
    dsimp only [Arg.val] at hNoL
    have hFL : okL = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoL; cases hNoL
    rw [hFailL hFL] at hmL
    have hBaseF := fdInitBase_with_bufs hBase hCec1L hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    rw [wp_ret]
    exact fd_step_collapse_ret0_base hBaseF hWp hWc hA0p hA1p hmL hRet0

private theorem fd_build_miter_gold_of
    {Hdr Mid : Type} {toHdr : Hdr → AigerHdr} {initOk : FdInitOkPred Hdr}
    {mid : FdMidFn}
    {MidRel : List UInt8 → Hdr → Nat → Nat → Mid → Prop}
    {okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop}
    (Γ : Env)
    (hToBase : ∀ {s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      FdInitBase s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 (toHdr h0) (toHdr h1) rm)
    (hInitPos0 : ∀ {s cx p a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      initOk { s with pos0 := p } cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm)
    (hInitPos1 : ∀ {s cx p a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      initOk { s with pos1 := p } cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm)
    (hInitBufs : ∀ {s cx a0 a1 rmBs cec2 cec2' pv pv' r1 r1' l0 l0' o0 o0' l1 l1' o1 o1'
        h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      cec2'.length = s.cec2_len.toNat → pv'.length = (toHdr h0).I → r1'.length = (toHdr h1).L →
      l0'.length = (toHdr h0).L → o0'.length = (toHdr h0).O →
      l1'.length = (toHdr h1).L → o1'.length = (toHdr h1).O →
      initOk s cx a0 a1 rmBs cec2' pv' r1' l0' o0' l1' o1' h0 h1 rm)
    (hLatches : Γ.Has "fd_parse_latches" (fdParseLatchesSpecOf toHdr initOk))
    (hOuts : Γ.Has "fd_parse_outs" (fdParseOutsSpecOf toHdr initOk))
    (hMid : FdMidStepOblig toHdr initOk mid MidRel Γ)
    (hAnds : Γ.Has "fd_emit_ands" (fdEmitAndsSpecOf toHdr initOk))
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec)
    {descPtr cxPtr : BitVec 64} {d : CecPairDescState}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {raw0 raw1 : Hdr} {rm : RMap}
    {s : FdCtxState} {R : Mem 64 → Prop} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    {m : Mem 64}
    (hInit : initOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
      (fdPiValList rm (toHdr raw0).I) (fdRemap1LatchList (toHdr raw0).I (toHdr raw0).L rm)
      lnxt0 out0 lnxt1 out1 raw0 raw1 rm)
    (hPos0Le : s.pos0.toNat ≤ aig0Bs.length)
    (hPos1Le : s.pos1.toNat ≤ aig1Bs.length)
    (hWp : s.work_ptr = d.work_ptr) (hWc : s.work_cap = d.work_cap)
    (hA0p : s.aig0_ptr = d.aig0_ptr) (hA1p : s.aig1_ptr = d.aig1_ptr)
    (hRmp : s.rmap_ptr = d.rmap_ptr)
    (hAssemble : ∀ (arrL0 : Array UInt32) (lrst0 : Array LatchReset) (posL0 : Nat)
        (arrO0 : Array UInt32) (posO0 : Nat) (mw0 : Mid) (posM0 : Nat)
        (arrA0 : Array (UInt32 × UInt32)) (posA0 : Nat),
      parseLatchesAux aig0Bs (toHdr raw0).I (toHdr raw0).M (toHdr raw0).L
        0 s.pos0.toNat #[] #[] = some (arrL0, lrst0, posL0) →
      parseAigOutsAux aig0Bs (toHdr raw0).M (toHdr raw0).O posL0 #[] = some (arrO0, posO0) →
      MidRel aig0Bs raw0 posO0 posM0 mw0 →
      parseAigAndsAux aig0Bs (toHdr raw0).I (toHdr raw0).L (toHdr raw0).A
        0 posM0 #[] = some (arrA0, posA0) →
      let g0 : AigerSeq :=
        { I := (toHdr raw0).I, L := (toHdr raw0).L, O := (toHdr raw0).O, A := (toHdr raw0).A
          latchNext := arrL0, latchReset := lrst0, outs := arrO0, ands := arrA0 }
      g0.Wf ∧
      ∀ (arrL1 : Array UInt32) (lrst1 : Array LatchReset) (posL1 : Nat)
          (arrO1 : Array UInt32) (posO1 : Nat) (mw1 : Mid) (posM1 : Nat)
          (arrA1 : Array (UInt32 × UInt32)) (posA1 : Nat),
        parseLatchesAux aig1Bs (toHdr raw1).I (toHdr raw1).M (toHdr raw1).L
          0 s.pos1.toNat #[] #[] = some (arrL1, lrst1, posL1) →
        parseAigOutsAux aig1Bs (toHdr raw1).M (toHdr raw1).O posL1 #[] = some (arrO1, posO1) →
        MidRel aig1Bs raw1 posO1 posM1 mw1 →
        parseAigAndsAux aig1Bs (toHdr raw1).I (toHdr raw1).L (toHdr raw1).A
          0 posM1 #[] = some (arrA1, posA1) →
        let g1 : AigerSeq :=
          { I := (toHdr raw1).I, L := (toHdr raw1).L, O := (toHdr raw1).O, A := (toHdr raw1).A
            latchNext := arrL1, latchReset := lrst1, outs := arrO1, ands := arrA1 }
        g1.Wf ∧
        ∀ (p : CecProb) (res : BitVec 64) (workBs' : List UInt8),
          res.toNat ≤ workBs'.length → d.work_ptr ≠ 0#64 → d.work_ptr.toNat % 8 = 0 →
          parseRMap rmapBs g0.I g0.L g1.L = some rm →
          buildStepMiterProb g0 g1 rm = some p →
          workBs'.take res.toNat = encodeCecProbOf p →
          okPost d aig0Bs aig1Bs rmapBs res workBs')
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) m',
      workBs'.length = d.work_cap.toNat →
      (res ≠ 0#64 → okPost d aig0Bs aig1Bs rmapBs res workBs') →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (res, ()) m')
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      fdArenaMem s cxPtr cec2Bs (fdPiValList rm (toHdr raw0).I)
        (fdRemap1LatchList (toHdr raw0).I (toHdr raw0).L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    wp Γ Q X (fdParseSideExpr cxPtr 0 (mid Val Cont cxPtr 0)
      (fdParseSideExpr cxPtr 1 (mid Val Cont cxPtr 1) (fdEmitPairsTailExpr cxPtr))) m := by
  let hdr0 := toHdr raw0
  let hdr1 := toHdr raw1
  have hBase := hToBase hInit
  have hMemPre : (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I)
        (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m := by
    rw [hA0p, hA1p]; fperm hm
  rcases fdInitBase_buf_lens hBase with
    ⟨hCecL, hPiL, hR1L, _, hO0InitL, _, hO1InitL, hLay⟩
  have hA0LenLt : aig0Bs.length < 2 ^ 64 := by
    have hL := hLay.1; have := s.aig0_len.isLt; omega
  have hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb m' hL hm' => hQ 0#64 wb m' hL (fun h => absurd rfl h) hm'
  have hb0 : (0 == 0#32) = true := rfl
  unfold fdParseSideExpr
  apply wp_call_of_spec; apply hLatches
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
    fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0, out0, lnxt1, out1, raw0, raw1, rm,
    (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit, hMemPre, ?_⟩
  intro okL sL lnxt0L lnxt1L mL hSpecL hFailL hL0Len hL1Len hmL
  rw [wp_jnz]; constructor
  · intro hOkL
    dsimp only [Arg.val] at hOkL
    have hSpecL' := hSpecL hOkL; simp only [hb0, ↓reduceIte] at hSpecL'
    obtain ⟨arrL, lrstL, posL, hLat0, hsLEq, hLn0Eq, _⟩ := hSpecL'
    have hkL : FdKeep sL s := FdKeep.of_pos0 hsLEq
    have hPosLLe : posL ≤ aig0Bs.length :=
      parseLatchesAux_pos_le_len (hdr0.L - 0) 0 s.pos0.toNat #[] #[] arrL lrstL posL rfl
        (Nat.zero_le _) hPos0Le hLat0
    have hInitL := hInitBufs (hsLEq ▸ hInitPos0 hInit)
      (by rw [hkL.2.2.2.2.2.1]; exact hCecL) hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    have hsLPos0 : sL.pos0.toNat = posL := fd_pos_toNat_of_pos0 hsLEq hPosLLe hA0LenLt
    apply wp_call_of_spec; apply hOuts
    dsimp only [vals, Arg.val]
    refine ⟨sL, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
      fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0L, out0, lnxt1L, out1, raw0, raw1, rm,
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitL,
      by rw [hkL.2.2.1, hkL.2.2.2.1]; exact hmL, ?_⟩
    intro okO sO out0O out1O mO hSpecO hFailO hO0Len hO1Len hmO
    rw [wp_jnz]; constructor
    · intro hOkO
      dsimp only [Arg.val] at hOkO
      have hSpecO' := hSpecO hOkO; simp only [hb0, ↓reduceIte] at hSpecO'
      obtain ⟨arrO, posO, hOut0, hsOEq, hOut0Eq, _⟩ := hSpecO'
      have hkOL : FdKeep sO sL := FdKeep.of_pos0 hsOEq
      have hkO : FdKeep sO s := hkOL.trans hkL
      have hOut0' : parseAigOutsAux aig0Bs hdr0.M hdr0.O posL #[] = some (arrO, posO) := by
        rwa [← hsLPos0]
      have hPosOLe : posO ≤ aig0Bs.length := parseAigOutsAux_pos_le_len hPosLLe hOut0'
      have hInitO := hInitBufs (hsOEq ▸ hInitPos0 hInitL)
        (by rw [hkO.2.2.2.2.2.1]; exact hCecL) hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      have hsOPos0 : sO.pos0.toNat = posO := fd_pos_toNat_of_pos0 hsOEq hPosOLe hA0LenLt
      refine hMid 0 cxPtr sO aig0Bs aig1Bs rmapBs cec2Bs lnxt0L out0O lnxt1L out1O
        raw0 raw1 rm (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) Q X _ mO
        (Or.inl rfl) (by simp only [hb0, ↓reduceIte, hsOPos0]; exact hPosOLe)
        hInitO (by rw [hkOL.2.2.1, hkOL.2.2.2.1]; exact hmO)
        (fun mF hmF => fd_step_collapse_ret0_base (hToBase hInitO)
          (hkO.1.trans hWp) (hkO.2.1.trans hWc)
          (hkO.2.2.1.trans hA0p) (hkO.2.2.2.1.trans hA1p) hmF hRet0) ?_
      intro sM posM mw0 mM hMidRes hmM
      simp only [hb0, ↓reduceIte] at hMidRes
      rcases hMidRes with ⟨hsMEq, hPosMLe, hMidRel0⟩
      rw [hsOPos0] at hMidRel0
      have hkMO : FdKeep sM sO := FdKeep.of_pos0 hsMEq
      have hkM : FdKeep sM s := hkMO.trans hkO
      have hInitM : initOk sM cxPtr aig0Bs aig1Bs rmapBs cec2Bs
          (fdPiValList rm hdr0.I) (fdRemap1LatchList hdr0.I hdr0.L rm)
          lnxt0L out0O lnxt1L out1O raw0 raw1 rm := hsMEq ▸ hInitPos0 hInitO
      have hsMPos0 : sM.pos0.toNat = posM := fd_pos_toNat_of_pos0 hsMEq hPosMLe hA0LenLt
      apply wp_call_of_spec; apply hAnds
      dsimp only [vals, Arg.val]
      refine ⟨sM, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0L, out0O, lnxt1L, out1O, raw0, raw1, rm,
        (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitM,
        by rw [hkMO.2.2.1, hkMO.2.2.2.1]; exact hmM, ?_⟩
      intro okA sA cec2Bs1 mA hLenA hSpecA hFailA hmA
      rw [wp_jnz]; constructor
      · intro hOkA
        dsimp only [Arg.val] at hOkA
        have hSpecA' := hSpecA hOkA; simp only [hb0, ↓reduceIte] at hSpecA'
        obtain ⟨arrA, posA, hAnd0, hsAEq, _, hAndEm, _⟩ := hSpecA'
        have hkAM : FdKeep sA sM := FdKeep.of_pos0 hsAEq
        have hkA : FdKeep sA s := hkAM.trans hkM
        have hInitA := hInitBufs (hsAEq ▸ hInitPos0 hInitM)
          (hLenA.trans (by rw [hkA.2.2.2.2.2.1]; exact hCecL))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        obtain ⟨hG0Wf, hAssemble1⟩ :=
          hAssemble arrL lrstL posL arrO posO mw0 posM arrA posA hLat0 hOut0' hMidRel0
            (by rwa [← hsMPos0])
        rw [hkMO.2.2.1, hkMO.2.2.2.1, hkOL.2.2.1, hkOL.2.2.2.1, hkL.2.2.1, hkL.2.2.2.1,
          hA0p, hA1p] at hmA
        exact fd_build_miter_impl_of Γ (fun h => hToBase h) (fun h => hInitPos1 h)
          (fun h c p r l0 o0 l1 o1 => hInitBufs h c p r l0 o0 l1 o1)
          hLatches hOuts hMid hAnds hPo hLatch hInitA
          (by rw [hkA.2.2.2.2.2.2.2.2]; exact hPos1Le)
          (hkA.1.trans hWp) (hkA.2.1.trans hWc)
          (hkA.2.2.1.trans hA0p) (hkA.2.2.2.1.trans hA1p) (hkA.2.2.2.2.1.trans hRmp)
          hG0Wf rfl rfl rfl rfl hLn0Eq hOut0Eq
          (by rw [hkAM.2.2.2.2.2.2.1]; exact hAndEm)
          (by rw [hkA.2.2.2.2.2.2.2.2]; exact hAssemble1) hQ (by fperm hmA)
      · intro hNoA
        dsimp only [Arg.val] at hNoA
        have hFA : okA = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoA; cases hNoA
        rw [hFailA hFA] at hmA
        have hBaseF := fdInitBase_with_bufs (hToBase hInitM)
          (hLenA.trans (by rw [hkM.2.2.2.2.2.1]; exact hCecL))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        rw [wp_ret]
        exact fd_step_collapse_ret0_base hBaseF (hkM.1.trans hWp) (hkM.2.1.trans hWc)
          (hkM.2.2.1.trans hA0p) (hkM.2.2.2.1.trans hA1p) hmA hRet0
    · intro hNoO
      dsimp only [Arg.val] at hNoO
      have hFO : okO = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoO; cases hNoO
      rw [hFailO hFO] at hmO
      have hBaseF := fdInitBase_with_bufs (hToBase hInitL)
        (by rw [hkL.2.2.2.2.2.1]; exact hCecL) hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      rw [wp_ret]
      exact fd_step_collapse_ret0_base hBaseF (hkL.1.trans hWp) (hkL.2.1.trans hWc)
        (hkL.2.2.1.trans hA0p) (hkL.2.2.2.1.trans hA1p) hmO hRet0
  · intro hNoL
    dsimp only [Arg.val] at hNoL
    have hFL : okL = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoL; cases hNoL
    rw [hFailL hFL] at hmL
    have hBaseF := fdInitBase_with_bufs hBase hCecL hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    rw [wp_ret]
    exact fd_step_collapse_ret0_base hBaseF hWp hWc hA0p hA1p hmL hRet0

private theorem liftCmp_eq_i64 (a b : BitVec 64) :
    liftCmp (fun {_} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64 a b = (a == b) := rfl

private theorem liftCmp_uge_i64 (a b : BitVec 64) :
    liftCmp (fun {_} => CmpOp.uge.evalBits) CmpOp.uge.evalBool i64 a b = decide (b ≤ a) := rfl

private theorem liftCmp_ult_i64 (a b : BitVec 64) :
    liftCmp (fun {_} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 a b = decide (a < b) := rfl

private theorem lift2_add64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 + x2) (fun x1 x2 => x1 ^^ x2) i64 a b = a + b := rfl

private theorem lift2_sub64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 - x2) (fun x1 x2 => x1 ^^ x2) i64 a b = a - b := rfl

private theorem lift2_and64 (a b : BitVec 64) :
    lift2 (fun {_} x1 x2 => x1 &&& x2) (fun x1 x2 => x1 && x2) i64 a b = a &&& b := rfl

/-! ## 3. Parametric `cec_build_step_miter_wp_of` & `cec_check_pair_wp_of` -/

/-- Parametric WP soundness for `fdBuildStepMiterBodyOf` covering `v07` and `v19`. -/
public theorem cec_build_step_miter_wp_of
    {Hdr Extra Mid : Type} (toHdr : Hdr → AigerHdr)
    (initSym : Sym) (initOk : FdInitOkPred Hdr)
    (initOkBranch : BitVec 64 → CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      (Mem 64 → Prop) → Post [i64] → Prop)
    (ExtraRel : List UInt8 → List UInt8 → List UInt8 → Hdr → Hdr → RMap →
      Nat → Nat → Extra → Prop)
    (mid : FdMidFn)
    (MidRel : List UInt8 → Hdr → Nat → Nat → Mid → Prop)
    (okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop)
    (hToBase : ∀ {s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      FdInitBase s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 (toHdr h0) (toHdr h1) rm)
    (hInitPos0 : ∀ {s cx p a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      initOk { s with pos0 := p } cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm)
    (hInitPos1 : ∀ {s cx p a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      initOk { s with pos1 := p } cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm)
    (hInitBufs : ∀ {s cx a0 a1 rmBs cec2 cec2' pv pv' r1 r1' l0 l0' o0 o0' l1 l1' o1 o1'
        h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      cec2'.length = s.cec2_len.toNat → pv'.length = (toHdr h0).I → r1'.length = (toHdr h1).L →
      l0'.length = (toHdr h0).L → o0'.length = (toHdr h0).O →
      l1'.length = (toHdr h1).L → o1'.length = (toHdr h1).O →
      initOk s cx a0 a1 rmBs cec2' pv' r1' l0' o0' l1' o1' h0 h1 rm)
    (hInitIntro : ∀ {descPtr d aig0Bs aig1Bs rmapBs R kPost},
      (∀ (cxPtr : BitVec 64) (s : FdCtxState) (cec2Bs : List UInt8)
          (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
          (raw0 raw1 : Hdr) (rm : RMap) (extra : Extra) m1,
        cxPtr ≠ 0#64 →
        initOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
          piVal r1Latch lnxt0 out0 lnxt1 out1 raw0 raw1 rm →
        s.pos0.toNat ≤ aig0Bs.length → s.pos1.toNat ≤ aig1Bs.length →
        ExtraRel aig0Bs aig1Bs rmapBs raw0 raw1 rm s.pos0.toNat s.pos1.toNat extra →
        s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
        s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m1 →
        kPost (cxPtr, ()) m1) →
      initOkBranch descPtr d aig0Bs aig1Bs rmapBs R kPost)
    (hAssembleAll : ∀ {d aig0Bs aig1Bs rmapBs raw0 raw1 rm p0 p1} (extra : Extra),
      ExtraRel aig0Bs aig1Bs rmapBs raw0 raw1 rm p0 p1 extra →
      ∀ (arrL0 : Array UInt32) (lrst0 : Array LatchReset) (posL0 : Nat)
          (arrO0 : Array UInt32) (posO0 : Nat) (mw0 : Mid) (posM0 : Nat)
          (arrA0 : Array (UInt32 × UInt32)) (posA0 : Nat),
        parseLatchesAux aig0Bs (toHdr raw0).I (toHdr raw0).M (toHdr raw0).L
          0 p0 #[] #[] = some (arrL0, lrst0, posL0) →
        parseAigOutsAux aig0Bs (toHdr raw0).M (toHdr raw0).O posL0 #[] = some (arrO0, posO0) →
        MidRel aig0Bs raw0 posO0 posM0 mw0 →
        parseAigAndsAux aig0Bs (toHdr raw0).I (toHdr raw0).L (toHdr raw0).A
          0 posM0 #[] = some (arrA0, posA0) →
        let g0 : AigerSeq :=
          { I := (toHdr raw0).I, L := (toHdr raw0).L, O := (toHdr raw0).O, A := (toHdr raw0).A
            latchNext := arrL0, latchReset := lrst0, outs := arrO0, ands := arrA0 }
        g0.Wf ∧
        ∀ (arrL1 : Array UInt32) (lrst1 : Array LatchReset) (posL1 : Nat)
            (arrO1 : Array UInt32) (posO1 : Nat) (mw1 : Mid) (posM1 : Nat)
            (arrA1 : Array (UInt32 × UInt32)) (posA1 : Nat),
          parseLatchesAux aig1Bs (toHdr raw1).I (toHdr raw1).M (toHdr raw1).L
            0 p1 #[] #[] = some (arrL1, lrst1, posL1) →
          parseAigOutsAux aig1Bs (toHdr raw1).M (toHdr raw1).O posL1 #[] = some (arrO1, posO1) →
          MidRel aig1Bs raw1 posO1 posM1 mw1 →
          parseAigAndsAux aig1Bs (toHdr raw1).I (toHdr raw1).L (toHdr raw1).A
            0 posM1 #[] = some (arrA1, posA1) →
          let g1 : AigerSeq :=
            { I := (toHdr raw1).I, L := (toHdr raw1).L, O := (toHdr raw1).O, A := (toHdr raw1).A
              latchNext := arrL1, latchReset := lrst1, outs := arrO1, ands := arrA1 }
          g1.Wf ∧
          ∀ (p : CecProb) (res : BitVec 64) (workBs' : List UInt8),
            res.toNat ≤ workBs'.length → d.work_ptr ≠ 0#64 → d.work_ptr.toNat % 8 = 0 →
            parseRMap rmapBs g0.I g0.L g1.L = some rm →
            buildStepMiterProb g0 g1 rm = some p →
            workBs'.take res.toNat = encodeCecProbOf p →
            okPost d aig0Bs aig1Bs rmapBs res workBs')
    (Γ : Env)
    (hInit : Γ.Has initSym (fdInitCtxSpecOf initOkBranch))
    (hFill : Γ.Has "fd_fill_tables" fdFillTablesSpec)
    (hLatches : Γ.Has "fd_parse_latches" (fdParseLatchesSpecOf toHdr initOk))
    (hOuts : Γ.Has "fd_parse_outs" (fdParseOutsSpecOf toHdr initOk))
    (hMid : FdMidStepOblig toHdr initOk mid MidRel Γ)
    (hAnds : Γ.Has "fd_emit_ands" (fdEmitAndsSpecOf toHdr initOk))
    (hPo : Γ.Has "fd_emit_po_pairs" fdEmitPoPairsSpec)
    (hLatch : Γ.Has "fd_emit_latch_pairs" fdEmitLatchPairsSpec) :
    ∀ xs m Q X, cecBuildStepMiterSpecOf okPost xs m Q X →
      Func.wp Γ (fdBuildStepMiterBodyOf initSym mid) xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X
    ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R, hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, hQ⟩
  dsimp only [Func.wp, fdBuildStepMiterBodyOf]
  apply wp_call_of_spec; apply hInit
  dsimp only [vals, Arg.val]
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hm, ?_, hInitIntro ?_⟩
  · intro workBs' m0 hW0 hm0
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro _; rw [wp_ret]
      exact hQ 0#64 workBs' m0 hW0 (fun h => absurd rfl h) hm0
    · intro hNe0; dsimp only [Arg.val] at hNe0; simp at hNe0
  · intro cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 raw0 raw1 rm extra m1
      hCxNz hInitOk hPos0Le hPos1Le hExtra hWp hWc hA0p hA1p hRmp hm1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro hEq0
      dsimp only [Arg.val] at hEq0
      exact absurd (beq_iff_eq.mp hEq0) hCxNz
    · intro _
      have hBase := hToBase hInitOk
      have hmFill : (bytesMem s.rmap_ptr rmapBs ⋆
          fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ R)) m1 := by
        rw [hRmp]; fperm hm1
      apply wp_call_of_spec; apply hFill
      dsimp only [vals, Arg.val]
      refine ⟨s, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
        toHdr raw0, toHdr raw1, rm, aig0Bs, aig1Bs,
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ R), hBase, hmFill, ?_⟩
      intro m2 hm2
      rw [hRmp] at hm2
      rcases fdInitBase_buf_lens hBase with ⟨hCecL, _, _, hL0L, hO0L, hL1L, hO1L, _⟩
      have hPiL : (fdPiValList rm (toHdr raw0).I).length = (toHdr raw0).I := List.length_ofFn
      have hR1L : (fdRemap1LatchList (toHdr raw0).I (toHdr raw0).L rm).length = (toHdr raw1).L := by
        simp only [fdRemap1LatchList, List.length_ofFn, (parseRMap_wf hBase.2.2.1).entries_sz]
      have hInitFill := hInitBufs hInitOk hCecL hPiL hR1L hL0L hO0L hL1L hO1L
      exact fd_build_miter_gold_of Γ (fun h => hToBase h) (fun h => hInitPos0 h)
        (fun h => hInitPos1 h) (fun h c p r l0 o0 l1 o1 => hInitBufs h c p r l0 o0 l1 o1)
        hLatches hOuts hMid hAnds hPo hLatch hInitFill hPos0Le hPos1Le
        hWp hWc hA0p hA1p hRmp (hAssembleAll extra hExtra) hQ (by fperm hm2)

/-- Parametric WP soundness for `fdCheckPairBodyOf` covering `v07` and `v19`. -/
public theorem cec_check_pair_wp_of (buildSym : Sym)
    (okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop)
    (miterRel : List UInt8 → List UInt8 → List UInt8 → (CecMiter → Prop) → Prop)
    (hExtract : ∀ {d aig0Bs aig1Bs rmapBs res workBs'},
      okPost d aig0Bs aig1Bs rmapBs res workBs' →
      ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
        res.toNat ≤ workBs'.length ∧
        g0.Wf ∧ g1.Wf ∧
        parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
        buildStepMiterProb g0 g1 rm = some p ∧
        workBs'.take res.toNat = encodeCecProbOf p ∧
        ∀ (P : CecMiter → Prop), P p.toMiter → miterRel aig0Bs aig1Bs rmapBs P)
    (Γ : Env)
    (hBuild : Γ.Has buildSym (cecBuildStepMiterSpecOf okPost))
    (hCheckBytes : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, cecCheckPairSpecOf miterRel xs m Q X →
      Func.wp Γ (fdCheckPairBodyOf buildSym) xs m Q X := by
  rintro ⟨descPtr, hintsPtr, hintsLen, ⟨⟩⟩ m Q X
    ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
     hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, hQ⟩
  dsimp only [Func.wp, fdCheckPairBodyOf, op2]
  apply wp_let_cmp (hm := rfl); · rfl
  rw [liftCmp_eq_i64, wp_jnz]; constructor
  · intro hEq0
    dsimp only [Arg.val] at hEq0
    exact absurd (beq_iff_eq.mp hEq0) hDescNz
  · intro _
    have hmDesc : (cecPairDescMem descPtr d ⋆
        (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
          bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs ⋆ R)) m := by fperm hm
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
    rw [wp_load]; refine ⟨d.work_ptr, load_desc_u64 6 (by decide) 48 rfl hmDesc, ?_⟩
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
    rw [wp_load]; refine ⟨d.work_cap, load_desc_u64 7 (by decide) 56 rfl hmDesc, ?_⟩
    have hmBuild : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ (bytesMem hintsPtr hintsBs ⋆ R)) m := by fperm hm
    apply wp_call_of_spec; apply hBuild
    dsimp only [vals, Arg.val]
    refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, (bytesMem hintsPtr hintsBs ⋆ R),
      hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hmBuild, ?_⟩
    intro res workBs' m1 hWLen1 hBuildT hm1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro _
      rw [wp_ret]
      exact hQ fdReject64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (by fperm hm1)
    · intro hNe0
      dsimp only [Arg.val] at hNe0
      have hResNz : res ≠ 0#64 := fun h => by rw [h] at hNe0; simp at hNe0
      obtain ⟨g0, g1, rm, p, hResLe, hWf0, hWf1, hRm, hProb, hTakeEnc, hLiftRel⟩ :=
        hExtract (hBuildT hResNz)
      have hRmWf := parseRMap_wf hRm
      have hPWf := buildStepMiterProb_wf hWf0 hWf1 hRmWf hProb
      have hProbLenEq : res.toNat = (encodeCecProbOf p).length := by
        have := congrArg List.length hTakeEnc
        simpa [List.length_take, Nat.min_eq_left hResLe] using this
      have hResLt : res.toNat + 7 < 2 ^ 64 := by
        have hBd := hPWf.orig_bd
        have hOLe := hPWf.outs_le
        unfold cecMaxNodes at hBd; unfold cecMaxOut at hOLe
        have hPFields : p.orig.nodes.size = g0.A + g1.A ∧
            p.outs = buildStepMiterOuts g0 g1 rm := by
          unfold buildStepMiterProb at hProb
          split at hProb
          · simp only [Option.some.injEq] at hProb
            subst hProb; simp [hWf0.ands_sz, hWf1.ands_sz]
          · cases hProb
        have hOutLen := buildStepMiterOuts_len g0 g1 rm hRmWf.entries_sz
        have hOutIf : (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ≤
            1048576 := by
          rw [← hOutLen, ← hPFields.2]; exact hOLe
        have hEncL := buildStepMiterProb_encode_eq hProb hWf0.ands_sz.symm
          hWf1.ands_sz.symm hRmWf.entries_sz
        rw [hProbLenEq, hEncL.1]; omega
      rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
      rw [wp_let_and_eq, lift2_and64]; dsimp only [Arg.val]
      have hAl : (res + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 =
          BitVec.ofNat 64 (align8Nat res.toNat) := by
        simpa [BitVec.ofNat_toNat] using align8_bv64 res.toNat hResLt
      erw [hAl]
      apply wp_let_cmp (hm := rfl); · rfl
      rw [liftCmp_uge_i64, wp_jnz]; constructor
      · intro _
        rw [wp_ret]
        exact hQ fdReject64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (by fperm hm1)
      · intro hNotUge
        dsimp only [Arg.val] at hNotUge
        have hNotLe : ¬ (d.work_cap ≤ BitVec.ofNat 64 (align8Nat res.toNat)) :=
          of_decide_eq_false hNotUge
        have hAlLtCap : (BitVec.ofNat 64 (align8Nat res.toNat)).toNat < d.work_cap.toNat :=
          Nat.lt_of_not_le (fun h => hNotLe (BitVec.le_def.mpr h))
        have hAlNatLt64 : align8Nat res.toNat < 2 ^ 64 := by
          have := align8Nat_le_add7 res.toNat; omega
        have hAlNatLtCap : align8Nat res.toNat < d.work_cap.toNat := by
          simpa [Nat.mod_eq_of_lt hAlNatLt64] using hAlLtCap
        have hResLeAl : res.toNat ≤ align8Nat res.toNat := align8Nat_le res.toNat
        have hAlLeLen : align8Nat res.toNat ≤ workBs'.length := by omega
        have hSplit1 := bytesMem_split d.work_ptr workBs' hAlLeLen
        have hSplit2 := bytesMem_split d.work_ptr (workBs'.take (align8Nat res.toNat))
          (by simp only [List.length_take, Nat.min_eq_left hAlLeLen]; exact hResLeAl)
        let probBs := (workBs'.take (align8Nat res.toNat)).take res.toNat
        let padBs := (workBs'.take (align8Nat res.toNat)).drop res.toNat
        let scratchBs := workBs'.drop (align8Nat res.toNat)
        have hProbEq : probBs = workBs'.take res.toNat := by
          dsimp only [probBs]; rw [List.take_take, Nat.min_eq_left hResLeAl]
        have hProbLen : probBs.length = res.toNat := by rw [hProbEq]; simp [hResLe]
        have hPadLen : padBs.length = align8Nat res.toNat - res.toNat := by
          dsimp only [padBs]; simp [hAlLeLen]
        have hScrLen : scratchBs.length =
            (d.work_cap - BitVec.ofNat 64 (align8Nat res.toNat)).toNat := by
          dsimp only [scratchBs]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hAlLtCap))]
          simp [hWLen1, Nat.mod_eq_of_lt hAlNatLt64]
        rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
        rw [wp_let_sub_eq, lift2_sub64]; dsimp only [Arg.val]
        have hmChk : (bytesMem d.work_ptr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs ⋆
            (bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
              cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m1 := by
          rw [hSplit1, hSplit2] at hm1; fperm hm1
        apply wp_call_of_spec; apply hCheckBytes
        dsimp only [vals, Arg.val]
        refine ⟨probBs, hintsBs, scratchBs,
          (bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
            cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R),
          hProbLen, hHintsLen, hScrLen, hmChk, ?_⟩
        intro resChk scratchBs' m2 hScrLen' hResChk hChkAcc hChkSat hm2
        rw [wp_ret]; dsimp only [Arg.val]
        let workBs'' := (probBs ++ padBs) ++ scratchBs'
        have hWLen2 : workBs''.length = d.work_cap.toNat := by
          dsimp only [workBs'']
          rw [List.length_append, List.length_append, hProbLen, hPadLen, hScrLen',
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hAlLtCap)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlNatLt64]
          omega
        have hmJoin2 : (bytesMem d.work_ptr workBs'' ⋆
            (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
              bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
          have hPP : (probBs ++ padBs).length = align8Nat res.toNat := by
            rw [List.length_append, hProbLen, hPadLen]; omega
          have hJ := bytesMem_join (a := d.work_ptr)
            (p := d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat))
            (xs := probBs ++ padBs) (ys := scratchBs') (by rw [hPP])
          have hJ1 := bytesMem_join (a := d.work_ptr)
            (p := d.work_ptr + BitVec.ofNat 64 res.toNat) (xs := probBs) (ys := padBs)
            (by rw [hProbLen])
          have hmRe : (bytesMem d.work_ptr probBs ⋆
              bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
              bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs' ⋆
              (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                bytesMem hintsPtr hintsBs ⋆ R)) m2 := by fperm hm2
          rw [hJ1] at hmRe
          have hmMid : ((bytesMem d.work_ptr (probBs ++ padBs) ⋆
              bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs') ⋆
              (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                bytesMem hintsPtr hintsBs ⋆ R)) m2 := by fperm hmRe
          rw [hJ] at hmMid; exact hmMid
        refine hQ resChk workBs'' m2 hWLen2 hResChk ?_ ?_ (by fperm hmJoin2)
        · intro hAcc
          rcases hChkAcc hAcc with ⟨p', hPars', hMeq⟩
          rw [hProbEq, hTakeEnc, parseCecProb_encodeCecProbOf hPWf, Option.some.injEq] at hPars'
          subst hPars'; exact hLiftRel MiterEquiv hMeq
        · intro hSat
          rcases hChkSat hSat with ⟨p', hPars', hMne⟩
          rw [hProbEq, hTakeEnc, parseCecProb_encodeCecProbOf hPWf, Option.some.injEq] at hPars'
          subst hPars'; exact hLiftRel MiterNonEquiv hMne

/-! ## 4. `FrontDoor` (`v07`) Instantiations -/

private theorem parseAigerSeq_of_stages {bs : List UInt8} {hdr : AigerHdr}
    {p1 p2 p3 p4 : Nat} {lnxt : Array UInt32} {lrst : Array LatchReset}
    {outs : Array UInt32} {ands : Array (UInt32 × UInt32)}
    (hHdr : parseAigerHdr bs = some (hdr, p1))
    (hLat : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] = some (lnxt, lrst, p2))
    (hOut : parseAigOutsAux bs hdr.M hdr.O p2 #[] = some (outs, p3))
    (hAnd : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] = some (ands, p4)) :
    parseAigerSeq bs =
      some { I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A,
             latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands } := by
  simp only [parseAigerSeq, bind, Option.bind, hHdr, hLat, hOut, hAnd]

private theorem fdInitOk_with_bufs {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal piVal' r1Latch r1Latch' lnxt0 lnxt0' out0 out0' lnxt1 lnxt1' out1 out1' :
      List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : FdInitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm)
    (hCec : cec2Bs'.length = s.cec2_len.toNat)
    (hPi : piVal'.length = hdr0.I) (hR1 : r1Latch'.length = hdr1.L)
    (hL0 : lnxt0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : lnxt1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    FdInitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal' r1Latch' lnxt0' out0' lnxt1' out1'
      hdr0 hdr1 rm :=
  ⟨h.1, h.2.1, (fdInitBase_with_bufs (fdInitOk_to_base h) hCec hPi hR1 hL0 hO0 hL1 hO1).2.2⟩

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
      Func.wp Γ cec_build_aiger_step_miter_body xs m Q X :=
  cec_build_step_miter_wp_of (Extra := PUnit) (Mid := PUnit) (fun h : AigerHdr => h)
    "fd_init_ctx" FdInitOk _
    (fun a0 a1 _ h0 h1 _ p0 p1 _ =>
      parseAigerHdr a0 = some (h0, p0) ∧ parseAigerHdr a1 = some (h1, p1))
    (fun _ _ _ _ k => k) (fun _ _ pO pM _ => pM = pO) _
    (fun h => fdInitOk_to_base h) (fun h => h) (fun h => h)
    (fun h c p r l0 o0 l1 o1 => fdInitOk_with_bufs h c p r l0 o0 l1 o1)
    (fun hk cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm m1
        hCxNz hInitOk hH0 hH1 hWp hWc hA0p hA1p hRmp hm1 =>
      hk cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm () m1
        hCxNz hInitOk (parseAigerHdr_bounds hH0).2 (parseAigerHdr_bounds hH1).2
        ⟨hH0, hH1⟩ hWp hWc hA0p hA1p hRmp hm1)
    (fun _ ⟨hH0, hH1⟩ _ _ _ _ _ _ _ _ _ hLat0 hOut0 hEq0 hAnd0 => by
      have hP0 := parseAigerSeq_of_stages hH0 hLat0 hOut0 (hEq0 ▸ hAnd0)
      refine ⟨parseAigerSeq_wf hP0,
        fun _ _ _ _ _ _ _ _ _ hLat1 hOut1 hEq1 hAnd1 => ?_⟩
      have hP1 := parseAigerSeq_of_stages hH1 hLat1 hOut1 (hEq1 ▸ hAnd1)
      exact ⟨parseAigerSeq_wf hP1, fun p _ _ hLe hWNz hW8 hRm hProb hTake =>
        ⟨_, _, _, p, hLe, hWNz, hW8, hP0, hP1, hRm, hProb, hTake⟩⟩)
    Γ hInit hFill hLatches hOuts
    (fun side _ sO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mO hSide hPosOLe _ hmO _ hCont => by
      rcases hSide with rfl | rfl
      · exact hCont sO sO.pos0.toNat () mO
          ⟨by cases sO; simp [BitVec.ofNat_toNat], hPosOLe, rfl⟩ hmO
      · exact hCont sO sO.pos1.toNat () mO
          ⟨by cases sO; simp [BitVec.ofNat_toNat], hPosOLe, rfl⟩ hmO)
    hAnds hPo hLatch

/-- Tail-trimmed pair-checker HOAS body (`cec_check_aiger_pair`): excludes the trailing
`200`-byte `FdCtx` + alignment slack (`usable = (w_cap & ~7) - 200`) from `cec_check_bytes`'s
workspace so `FdCtx`'s raw pointers are never passed into `cec_check_bytes`. -/
private def fdCheckPairNoTailBodyOf (buildSym : Sym) : Func [i64, i64, i64] [i64] :=
  fun _ _ p =>
    Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var p.fst) (Arg.imm 0)) fun p1 =>
      Expr.jnz (Arg.var p1.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 48)) fun p2 =>
          Expr.load i64 (Arg.var p2.fst) fun ld =>
            Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.imm 56)) fun p3 =>
              Expr.load i64 (Arg.var p3.fst) fun ld1 =>
                Expr.call buildSym (as := [i64]) (bs := [i64]) (Arg.var p.fst, ()) fun p4 =>
                  Expr.let_ (op2 (.cmp .eq i64 .bool rfl) (Arg.var p4.fst) (Arg.imm 0)) fun p5 =>
                    Expr.jnz (Arg.var p5.fst) (Expr.ret (Arg.imm 0, ()))
                      (Expr.let_ (op2 (.cmp .ult i64 .bool rfl) (Arg.var ld1) (Arg.imm 200))
                        fun p6 =>
                        Expr.jnz (Arg.var p6.fst) (Expr.ret (Arg.imm 0, ()))
                          (Expr.let_ (op2 (.add i64) (Arg.var p4.fst) (Arg.imm 7)) fun p7 =>
                            Expr.let_ (op2 (.and i64) (Arg.var p7.fst) (Arg.imm 0xFFFFFFFFFFFFFFF8))
                              fun p8 =>
                              Expr.let_ (op2 (.and i64) (Arg.var ld1) (Arg.imm 0xFFFFFFFFFFFFFFF8))
                                fun p9 =>
                                Expr.let_ (op2 (.sub i64) (Arg.var p9.fst) (Arg.imm 200)) fun p10 =>
                                  Expr.let_ (op2 (.cmp .uge i64 .bool rfl) (Arg.var p8.fst)
                                      (Arg.var p10.fst)) fun p11 =>
                                    Expr.jnz (Arg.var p11.fst) (Expr.ret (Arg.imm 0, ()))
                                      (Expr.let_ (op2 (.add i64) (Arg.var ld) (Arg.var p8.fst))
                                        fun p12 =>
                                        Expr.let_ (op2 (.sub i64) (Arg.var p10.fst)
                                            (Arg.var p8.fst)) fun p13 =>
                                          Expr.call "cec_check_bytes"
                                            (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                            (Arg.var ld, Arg.var p4.fst, Arg.var p.snd.fst,
                                             Arg.var p.snd.snd.fst, Arg.var p12.fst,
                                             Arg.var p13.fst, ())
                                            fun pr => Expr.ret (Arg.var pr.fst, ())))))

private theorem align8Down_bv64_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64).toNat = (x.toNat / 8) * 8 := by
  rw [align8_bv64_mask]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hDiv : x.toNat >>> 3 = x.toNat / 8 := Nat.shiftRight_eq_div_pow _ 3
  have hMul : (x.toNat / 8) <<< 3 = (x.toNat / 8) * 8 := by
    rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide]
  rw [hDiv, hMul]
  exact Nat.mod_eq_of_lt (by have := x.isLt; omega)

private theorem cec_check_pair_noTail_wp_of (buildSym : Sym)
    (okPost : CecPairDescState → List UInt8 → List UInt8 → List UInt8 →
      BitVec 64 → List UInt8 → Prop)
    (miterRel : List UInt8 → List UInt8 → List UInt8 → (CecMiter → Prop) → Prop)
    (hExtract : ∀ {d aig0Bs aig1Bs rmapBs res workBs'},
      okPost d aig0Bs aig1Bs rmapBs res workBs' →
      ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
        res.toNat ≤ workBs'.length ∧
        g0.Wf ∧ g1.Wf ∧
        parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
        buildStepMiterProb g0 g1 rm = some p ∧
        workBs'.take res.toNat = encodeCecProbOf p ∧
        ∀ (P : CecMiter → Prop), P p.toMiter → miterRel aig0Bs aig1Bs rmapBs P)
    (Γ : Env)
    (hBuild : Γ.Has buildSym (cecBuildStepMiterSpecOf okPost))
    (hCheckBytes : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, cecCheckPairSpecOf miterRel xs m Q X →
      Func.wp Γ (fdCheckPairNoTailBodyOf buildSym) xs m Q X := by
  rintro ⟨descPtr, hintsPtr, hintsLen, ⟨⟩⟩ m Q X
    ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
     hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, hQ⟩
  dsimp only [Func.wp, fdCheckPairNoTailBodyOf, op2]
  apply wp_let_cmp (hm := rfl); · rfl
  rw [liftCmp_eq_i64, wp_jnz]; constructor
  · intro hEq0
    dsimp only [Arg.val] at hEq0
    exact absurd (beq_iff_eq.mp hEq0) hDescNz
  · intro _
    have hmDesc : (cecPairDescMem descPtr d ⋆
        (bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
          bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs ⋆ R)) m := by fperm hm
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
    rw [wp_load]; refine ⟨d.work_ptr, load_desc_u64 6 (by decide) 48 rfl hmDesc, ?_⟩
    rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
    rw [wp_load]; refine ⟨d.work_cap, load_desc_u64 7 (by decide) 56 rfl hmDesc, ?_⟩
    have hmBuild : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ (bytesMem hintsPtr hintsBs ⋆ R)) m := by fperm hm
    apply wp_call_of_spec; apply hBuild
    dsimp only [vals, Arg.val]
    refine ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, (bytesMem hintsPtr hintsBs ⋆ R),
      hDescNz, hA0Len, hA1Len, hRmLen, hWCapLen, hmBuild, ?_⟩
    intro res workBs' m1 hWLen1 hBuildT hm1
    apply wp_let_cmp (hm := rfl); · rfl
    rw [liftCmp_eq_i64, wp_jnz]; constructor
    · intro _
      rw [wp_ret]
      exact hQ fdReject64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (by fperm hm1)
    · intro hNe0
      dsimp only [Arg.val] at hNe0
      have hResNz : res ≠ 0#64 := fun h => by rw [h] at hNe0; simp at hNe0
      obtain ⟨g0, g1, rm, p, hResLe, hWf0, hWf1, hRm, hProb, hTakeEnc, hLiftRel⟩ :=
        hExtract (hBuildT hResNz)
      have hRmWf := parseRMap_wf hRm
      have hPWf := buildStepMiterProb_wf hWf0 hWf1 hRmWf hProb
      have hProbLenEq : res.toNat = (encodeCecProbOf p).length := by
        have := congrArg List.length hTakeEnc
        simpa [List.length_take, Nat.min_eq_left hResLe] using this
      have hResLt : res.toNat + 7 < 2 ^ 64 := by
        have hBd := hPWf.orig_bd
        have hOLe := hPWf.outs_le
        unfold cecMaxNodes at hBd; unfold cecMaxOut at hOLe
        have hPFields : p.orig.nodes.size = g0.A + g1.A ∧
            p.outs = buildStepMiterOuts g0 g1 rm := by
          unfold buildStepMiterProb at hProb
          split at hProb
          · simp only [Option.some.injEq] at hProb
            subst hProb; simp [hWf0.ands_sz, hWf1.ands_sz]
          · cases hProb
        have hOutLen := buildStepMiterOuts_len g0 g1 rm hRmWf.entries_sz
        have hOutIf : (if g0.O + fdNMapped rm = 0 then 1 else g0.O + fdNMapped rm) ≤
            1048576 := by
          rw [← hOutLen, ← hPFields.2]; exact hOLe
        have hEncL := buildStepMiterProb_encode_eq hProb hWf0.ands_sz.symm
          hWf1.ands_sz.symm hRmWf.entries_sz
        rw [hProbLenEq, hEncL.1]; omega
      apply wp_let_cmp (hm := rfl); · rfl
      rw [liftCmp_ult_i64, wp_jnz]; constructor
      · intro _
        rw [wp_ret]
        exact hQ fdReject64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (by fperm hm1)
      · intro hNotUlt
        dsimp only [Arg.val] at hNotUlt
        have hGe200 : 200 ≤ d.work_cap.toNat := by
          have h : ¬ d.work_cap < 200#64 := of_decide_eq_false hNotUlt
          exact Nat.le_of_not_lt fun hlt => h (BitVec.lt_def.mpr hlt)
        rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
        rw [wp_let_and_eq, lift2_and64]; dsimp only [Arg.val]
        have hAl : (res + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 =
            BitVec.ofNat 64 (align8Nat res.toNat) := by
          simpa [BitVec.ofNat_toNat] using align8_bv64 res.toNat hResLt
        erw [hAl]
        rw [wp_let_and_eq, lift2_and64]; dsimp only [Arg.val]
        rw [wp_let_sub_eq, lift2_sub64]; dsimp only [Arg.val]
        let usableBv : BitVec 64 := (d.work_cap &&& 0xFFFFFFFFFFFFFFF8#64) - 200#64
        have hAlCapToNat : (d.work_cap &&& 0xFFFFFFFFFFFFFFF8#64).toNat =
            (d.work_cap.toNat / 8) * 8 := align8Down_bv64_toNat d.work_cap
        have hUsableToNat : usableBv.toNat = (d.work_cap.toNat / 8) * 8 - 200 := by
          dsimp only [usableBv]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [hAlCapToNat, show (200#64 : BitVec 64).toNat = 200 from rfl]; omega)),
            hAlCapToNat, show (200#64 : BitVec 64).toNat = 200 from rfl]
        have hUsableLeCap : usableBv.toNat ≤ d.work_cap.toNat := by omega
        apply wp_let_cmp (hm := rfl); · rfl
        rw [liftCmp_uge_i64, wp_jnz]; constructor
        · intro _
          rw [wp_ret]
          exact hQ fdReject64 workBs' m1 hWLen1 (Or.inr (Or.inr rfl))
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (by fperm hm1)
        · intro hNotUge
          dsimp only [Arg.val] at hNotUge
          have hNotLe : ¬ (usableBv ≤ BitVec.ofNat 64 (align8Nat res.toNat)) :=
            of_decide_eq_false hNotUge
          have hAlLtUsable : (BitVec.ofNat 64 (align8Nat res.toNat)).toNat < usableBv.toNat :=
            Nat.lt_of_not_le (fun h => hNotLe (BitVec.le_def.mpr h))
          have hAlNatLt64 : align8Nat res.toNat < 2 ^ 64 := by
            have := align8Nat_le_add7 res.toNat; omega
          have hAlNatLtUsable : align8Nat res.toNat < usableBv.toNat := by
            simpa [Nat.mod_eq_of_lt hAlNatLt64] using hAlLtUsable
          have hResLeAl : res.toNat ≤ align8Nat res.toNat := align8Nat_le res.toNat
          have hUsableLeLen : usableBv.toNat ≤ workBs'.length := by omega
          have hSplit0 := bytesMem_split d.work_ptr workBs' hUsableLeLen
          let usableBs := workBs'.take usableBv.toNat
          let tailBs := workBs'.drop usableBv.toNat
          have hUsableBsLen : usableBs.length = usableBv.toNat := by
            dsimp only [usableBs]; simp [hUsableLeLen]
          have hAlLeUsableBs : align8Nat res.toNat ≤ usableBs.length := by omega
          have hSplit1 := bytesMem_split d.work_ptr usableBs hAlLeUsableBs
          have hSplit2 := bytesMem_split d.work_ptr (usableBs.take (align8Nat res.toNat))
            (by simp only [List.length_take, Nat.min_eq_left hAlLeUsableBs]; exact hResLeAl)
          let probBs := (usableBs.take (align8Nat res.toNat)).take res.toNat
          let padBs := (usableBs.take (align8Nat res.toNat)).drop res.toNat
          let scratchBs := usableBs.drop (align8Nat res.toNat)
          have hProbEq : probBs = workBs'.take res.toNat := by
            dsimp only [probBs, usableBs]
            rw [List.take_take, Nat.min_eq_left hResLeAl, List.take_take,
              Nat.min_eq_left (by omega)]
          have hProbLen : probBs.length = res.toNat := by rw [hProbEq]; simp [hResLe]
          have hPadLen : padBs.length = align8Nat res.toNat - res.toNat := by
            dsimp only [padBs]; simp [hAlLeUsableBs]
          have hScrLen : scratchBs.length =
              (usableBv - BitVec.ofNat 64 (align8Nat res.toNat)).toNat := by
            dsimp only [scratchBs]
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hAlLtUsable))]
            simp [hUsableBsLen, Nat.mod_eq_of_lt hAlNatLt64]
          rw [wp_let_add_eq, lift2_add64]; dsimp only [Arg.val]
          rw [wp_let_sub_eq, lift2_sub64]; dsimp only [Arg.val]
          have hmChk : (bytesMem d.work_ptr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
              bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs ⋆
              (bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 usableBv.toNat) tailBs ⋆
                cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m1 := by
            rw [hSplit0, hSplit1, hSplit2] at hm1; fperm hm1
          apply wp_call_of_spec; apply hCheckBytes
          dsimp only [vals, Arg.val]
          refine ⟨probBs, hintsBs, scratchBs,
            (bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
              bytesMem (d.work_ptr + BitVec.ofNat 64 usableBv.toNat) tailBs ⋆
              cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R),
            hProbLen, hHintsLen, hScrLen, hmChk, ?_⟩
          intro resChk scratchBs' m2 hScrLen' hResChk hChkAcc hChkSat hm2
          rw [wp_ret]; dsimp only [Arg.val]
          let usableBs' := (probBs ++ padBs) ++ scratchBs'
          let workBs'' := usableBs' ++ tailBs
          have hUsableLen2 : usableBs'.length = usableBv.toNat := by
            dsimp only [usableBs']
            rw [List.length_append, List.length_append, hProbLen, hPadLen, hScrLen']
            change res.toNat + (align8Nat res.toNat - res.toNat) +
              (usableBv - BitVec.ofNat 64 (align8Nat res.toNat)).toNat = usableBv.toNat
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hAlLtUsable)),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlNatLt64]
            omega
          have hWLen2 : workBs''.length = d.work_cap.toNat := by
            dsimp only [workBs'', tailBs]
            rw [List.length_append, hUsableLen2, List.length_drop, hWLen1]; omega
          have hmJoin2 : (bytesMem d.work_ptr workBs'' ⋆
              (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                bytesMem hintsPtr hintsBs ⋆ R)) m2 := by
            have hPP : (probBs ++ padBs).length = align8Nat res.toNat := by
              rw [List.length_append, hProbLen, hPadLen]; omega
            have hJ0 := bytesMem_join (a := d.work_ptr)
              (p := d.work_ptr + BitVec.ofNat 64 usableBv.toNat)
              (xs := usableBs') (ys := tailBs) (by rw [hUsableLen2])
            have hJ := bytesMem_join (a := d.work_ptr)
              (p := d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat))
              (xs := probBs ++ padBs) (ys := scratchBs') (by rw [hPP])
            have hJ1 := bytesMem_join (a := d.work_ptr)
              (p := d.work_ptr + BitVec.ofNat 64 res.toNat) (xs := probBs) (ys := padBs)
              (by rw [hProbLen])
            have hmRe : (bytesMem d.work_ptr probBs ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 res.toNat) padBs ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs' ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 usableBv.toNat) tailBs ⋆
                (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                  bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                  bytesMem hintsPtr hintsBs ⋆ R)) m2 := by fperm hm2
            rw [hJ1] at hmRe
            have hmMid : ((bytesMem d.work_ptr (probBs ++ padBs) ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 (align8Nat res.toNat)) scratchBs') ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 usableBv.toNat) tailBs ⋆
                (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                  bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                  bytesMem hintsPtr hintsBs ⋆ R)) m2 := by fperm hmRe
            rw [hJ] at hmMid
            have hmMid2 : ((bytesMem d.work_ptr usableBs' ⋆
                bytesMem (d.work_ptr + BitVec.ofNat 64 usableBv.toNat) tailBs) ⋆
                (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                  bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                  bytesMem hintsPtr hintsBs ⋆ R)) m2 := by fperm hmMid
            rw [hJ0] at hmMid2; exact hmMid2
          refine hQ resChk workBs'' m2 hWLen2 hResChk ?_ ?_ (by fperm hmJoin2)
          · intro hAcc
            rcases hChkAcc hAcc with ⟨p', hPars', hMeq⟩
            rw [hProbEq, hTakeEnc, parseCecProb_encodeCecProbOf hPWf, Option.some.injEq] at hPars'
            subst hPars'; exact hLiftRel MiterEquiv hMeq
          · intro hSat
            rcases hChkSat hSat with ⟨p', hPars', hMne⟩
            rw [hProbEq, hTakeEnc, parseCecProb_encodeCecProbOf hPWf, Option.some.injEq] at hPars'
            subst hPars'; exact hLiftRel MiterNonEquiv hMne

/-- FrameCalc V2 WP soundness for `cec_check_aiger_pair`. -/
public theorem cec_check_aiger_pair_wp (Γ : Env)
    (hBuild : Γ.Has "cec_build_aiger_step_miter" cecBuildAigerStepMiterSpec)
    (hCheckBytes : Γ.Has "cec_check_bytes" cecCheckBytesSpec) :
    ∀ xs m Q X, cecCheckAigerPairSpec xs m Q X →
      Func.wp Γ cec_check_aiger_pair_body xs m Q X :=
  cec_check_pair_noTail_wp_of "cec_build_aiger_step_miter" _ FdMiterRel
    (fun ⟨g0, g1, rm, p, hLe, _, _, hP0, hP1, hRm, hProb, hTake⟩ =>
      ⟨g0, g1, rm, p, hLe, parseAigerSeq_wf hP0, parseAigerSeq_wf hP1, hRm, hProb, hTake,
        fun _ hP => ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hP⟩⟩)
    Γ hBuild hCheckBytes

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
