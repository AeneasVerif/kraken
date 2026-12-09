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
import LeanQbe.T.Logic.Arith

/-!
# Top-Level Front-Door WP Soundness Proofs (`Cec/FrontDoor/Proofs/StepMiter.lean`)

Proves `cec_build_aiger_step_miter_wp` and `cec_check_aiger_pair_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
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

local instance : @Std.Associative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_assoc⟩
local instance : @Std.Commutative (Mem 64 → Prop) Std.ExtHashMap.sep :=
  ⟨Std.ExtHashMap.sep_comm⟩

private theorem sep_perm {P Q : Mem 64 → Prop} (hEq : P = Q) {m : Mem 64} (hm : P m) : Q m :=
  hEq ▸ hm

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
      hdr0 hdr1 rm := by
  have t := h.2.2
  exact ⟨h.1, h.2.1, t.1, t.2.1, t.2.2.1, t.2.2.2.1,
    t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hCec, hPi, hR1, hL0, hO0, hL1, hO1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem fdInitOk_buf_lens {s : FdCtxState} {ctxPtr : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (h : FdInitOk s ctxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1
      hdr0 hdr1 rm) :
    cec2Bs.length = s.cec2_len.toNat ∧ piVal.length = hdr0.I ∧ r1Latch.length = hdr1.L ∧
    lnxt0.length = hdr0.L ∧ out0.length = hdr0.O ∧ lnxt1.length = hdr1.L ∧
    out1.length = hdr1.O ∧ FdLayoutWf s ctxPtr aig0Bs aig1Bs rmapBs :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem sep_pull (Q P R : Mem 64 → Prop) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem fdArenaMem_extract_ctx {s : FdCtxState} {cxPtr : BitVec 64}
    {cec2Bs : List UInt8} {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m) :
    ∃ Rctx, (fdCtxMem cxPtr s ⋆ Rctx) m := by
  unfold fdArenaMem at hm; dsimp only at hm
  simp only [Std.ExtHashMap.sep_assoc] at hm
  simp only [sep_pull (fdCtxMem cxPtr s)] at hm
  exact ⟨_, hm⟩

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
  have t := hInit.2.2
  have hOEq : hdr0.O = hdr1.O := t.2.2.1
  have hI0 : s.I0.toNat = hdr0.I := t.2.2.2.2.2.1
  have hL0 : s.L0.toNat = hdr0.L := t.2.2.2.2.2.2.1
  have hO0 : s.O0.toNat = hdr0.O := t.2.2.2.2.2.2.2.1
  have hL1 : s.L1.toNat = hdr1.L := t.2.2.2.2.2.2.2.2.2.2.2.1
  have hO1 : s.O1.toNat = hdr1.O := t.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases fdInitOk_buf_lens hInit with
    ⟨hCecBs, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
  have hNoWrap := hLay.2.2.2.2.2.2.2.2.2.2.1
  rcases hLay.2.2.2.2.2.2.2.2.2.2.2.2 with
    ⟨hCtxLe, hPtrPi, hPtrR1, hPtrL0, hPtrO0, hPtrL1, hPtrO1, hScrLe⟩
  have hSOEq : s.O0 = s.O1 := BitVec.eq_of_toNat_eq (by rw [hO0, hO1, hOEq])
  obtain ⟨wb, hLen, hTake, hm'⟩ := fdArenaMem_to_bytesMem
    hCecBs (by rw [hPiLen, hI0]) (by rw [hR1Len, hL1]) (by rw [hL0Len, hL0])
    (by rw [hO0Len, hO0]) (by rw [hL1Len, hL1]) (by rw [hO1Len, hO1])
    hPtrPi hPtrR1 hPtrL0 hPtrO0 hPtrL1 hPtrO1 hScrLe hCtxLe hNoWrap hSOEq hm
  rw [hWc] at hLen
  rw [hWp] at hm'
  exact ⟨wb, hLen, hTake, hm'⟩

private theorem fd_step_collapse_ret0 {s : FdCtxState} {descPtr cxPtr : BitVec 64}
    {d : CecPairDescState} {aig0Bs aig1Bs rmapBs cec2Bs : List UInt8}
    {piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap} {R : Mem 64 → Prop}
    {Q : Tup Val [i64] → Mem 64 → Prop} {m : Mem 64}
    (hInit : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs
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
  obtain ⟨wb, hLen, _, hmRes⟩ := fd_arena_collapse (m := m) hInit hWp hWc
    (R := bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
      cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)
    (sep_perm (by ac_rfl) hm)
  exact hRet0 wb m hLen (sep_perm (by ac_rfl) hmRes)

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

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem parseAigerHdr_pos_le' {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) : pos ≤ bs.length := by
  unfold parseAigerHdr at h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, _, h⟩ := option_bind_eq_some h
  obtain ⟨_, h14, h⟩ := option_bind_eq_some h
  dsimp only at h
  split at h
  · injection h with hEq
    injection hEq with _ hPos
    rw [← hPos]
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
  have t := hInit.2.2
  have hRmap := t.1
  have hIEq := t.2.1
  have hOEq := t.2.2.1
  have hNPiM := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNGM := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNOM := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNOBd := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaxN := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCecLen := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases fdInitOk_buf_lens hInit with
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
    hInit, hOut0Eq, hOut1Eq, hG0Wf, hG1Wf, hG0I, hG0L, hG0O, hG0A, hG1I, hG1L, hG1O, hG1A,
    sep_perm (by ac_rfl) hm, ?_⟩
  intro cec2Bs3 m3 hLen3 hPoHdr hPoGates hPoOuts _hPoTail hm3
  have hInit3 := fdInitOk_with_bufs hInit (by rw [hLen3, hCecBs])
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
    hInit3, hLn0Eq, hLn1Eq, hG0Wf, hG1Wf, hG0I, hG0L, hG0O, hG0A, hG1I, hG1L, hG1O, hG1A,
    hProb, hTakeP, by rw [hRmp]; exact sep_perm (by ac_rfl) hm3, ?_⟩
  intro cec2Bs4 m4 hCec4Eq hm4
  rw [hRmp] at hm4
  have hCec4Len : cec2Bs4.length = s.cec2_len.toNat := by
    rw [hCec4Eq, hEnc.1, hCecLen, hNGM, hNOM, hG0A, hG1A, hG0O]
  have hInit4 := fdInitOk_with_bufs hInit hCec4Len hPiLen hR1Len hL0Len hO0Len hL1Len hO1Len
  have hm4'' : (fdArenaMem s cxPtr cec2Bs4 (fdPiValList rm hdr0.I)
      (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
       bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m4 :=
    sep_perm (by ac_rfl) hm4
  obtain ⟨workBs', hLen', hTake', hmRes⟩ := fd_arena_collapse hInit4 hWp hWc hm4''
  obtain ⟨Rctx, hmCtx⟩ := fdArenaMem_extract_ctx hm4''
  refine fd_ret_cec2_len_wp Γ Q X cxPtr s Rctx m4 hmCtx ?_
  have hWNz := hLay.2.2.2.2.2.2.2.2.1
  have hWAlign := hLay.2.2.2.2.2.2.2.2.2.1
  refine hQ s.cec2_len workBs' m4 hLen' ?_ (sep_perm (by ac_rfl) hmRes)
  intro _
  refine ⟨g0, g1, rm, p, ?_, hWp ▸ hWNz, hWp ▸ hWAlign, hParse0, hParse1,
    by rwa [hG0I, hG0L, hG1L], hProb, ?_⟩
  · have hLenTake : cec2Bs4.length ≤ workBs'.length := by
      have h1 : (workBs'.take cec2Bs4.length).length ≤ workBs'.length := by
        rw [List.length_take]; exact Nat.min_le_right _ _
      rwa [hTake'] at h1
    omega
  · rw [← hCec4Len, hTake', hCec4Eq]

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

private theorem fdInitOk_step_pos0 {s s' : FdCtxState} {cxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 ln0' out0' ln1' out1' : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (hs' : s' = { s with pos0 := p })
    (hInit : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm)
    (hCL : cec2Bs'.length = s'.cec2_len.toNat)
    (hPi : piVal.length = hdr0.I) (hR1 : r1Latch.length = hdr1.L)
    (hL0 : ln0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : ln1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    FdInitOk s' cxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal r1Latch ln0' out0' ln1' out1'
      hdr0 hdr1 rm := by
  subst hs'
  exact fdInitOk_with_bufs (fdInitOk_with_pos0 hInit) hCL hPi hR1 hL0 hO0 hL1 hO1

private theorem fdInitOk_step_pos1 {s s' : FdCtxState} {cxPtr p : BitVec 64}
    {aig0Bs aig1Bs rmapBs cec2Bs cec2Bs' : List UInt8}
    {piVal r1Latch ln0 out0 ln1 out1 ln0' out0' ln1' out1' : List (BitVec 32)}
    {hdr0 hdr1 : AigerHdr} {rm : RMap}
    (hs' : s' = { s with pos1 := p })
    (hInit : FdInitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch ln0 out0 ln1 out1
      hdr0 hdr1 rm)
    (hCL : cec2Bs'.length = s'.cec2_len.toNat)
    (hPi : piVal.length = hdr0.I) (hR1 : r1Latch.length = hdr1.L)
    (hL0 : ln0'.length = hdr0.L) (hO0 : out0'.length = hdr0.O)
    (hL1 : ln1'.length = hdr1.L) (hO1 : out1'.length = hdr1.O) :
    FdInitOk s' cxPtr aig0Bs aig1Bs rmapBs cec2Bs' piVal r1Latch ln0' out0' ln1' out1'
      hdr0 hdr1 rm := by
  subst hs'
  exact fdInitOk_with_bufs (fdInitOk_with_pos1 hInit) hCL hPi hR1 hL0 hO0 hL1 hO1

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
    rw [hA0p, hA1p]; exact sep_perm (by ac_rfl) hm
  rcases fdInitOk_buf_lens hInit with
    ⟨hCec1L, hPiL, hR1L, hL0InitL, hO0InitL, hL1InitL, hO1InitL, hLay⟩
  have hA1LenLt : aig1Bs.length < 2 ^ 64 := by
    have hL := hLay.2.1; have := s.aig1_len.isLt; omega
  have hPos1Le : s.pos1.toNat ≤ aig1Bs.length := parseAigerHdr_pos_le' hHdr1
  have hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb m' hL hm' => hQ 0#64 wb m' hL (fun h => absurd rfl h) hm'
  have hb1 : (1 == 0#32) = false := rfl
  unfold fdParseImplExpr
  apply wp_call_of_spec; apply hLatches
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs1, fdPiValList rm hdr0.I,
    fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
    (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit, hMemPre, ?_⟩
  intro okL sL lnxt0L lnxt1L mL hSpecL hFailL hL0Len hL1Len hmL
  rw [wp_jnz]; constructor
  · intro hOkL
    dsimp only [Arg.val] at hOkL
    have hSpecL' := hSpecL hOkL; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hSpecL'
    obtain ⟨arrL, lrstL, posL, hLat1, hsLEq, hLn1Eq, hLn0Kept⟩ := hSpecL'
    have hkL : FdKeep1 sL s := FdKeep1.of_pos1 hsLEq
    have hPosLLe : posL ≤ aig1Bs.length :=
      parseLatchesAux_pos_le (hdr1.L - 0) 0 s.pos1.toNat #[] #[] arrL lrstL posL rfl
        (Nat.zero_le _) hPos1Le hLat1
    have hInitL := fdInitOk_step_pos1 hsLEq hInit (by rw [hkL.2.2.2.2.2.1]; exact hCec1L)
      hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    have hsLPos1 : sL.pos1.toNat = posL := fd_pos_toNat_of_pos1 hsLEq hPosLLe hA1LenLt
    apply wp_call_of_spec; apply hOuts
    dsimp only [vals, Arg.val]
    refine ⟨sL, aig0Bs, aig1Bs, rmapBs, cec2Bs1, fdPiValList rm hdr0.I,
      fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0L, out0, lnxt1L, out1, hdr0, hdr1, rm,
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
      have hPosOLe : posO ≤ aig1Bs.length :=
        parseAigOutsAux_pos_le hPosLLe (by rwa [← hsLPos1])
      have hInitO := fdInitOk_step_pos1 hsOEq hInitL (by rw [hkO.2.2.2.2.2.1]; exact hCec1L)
        hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      have hsOPos1 : sO.pos1.toNat = posO := fd_pos_toNat_of_pos1 hsOEq hPosOLe hA1LenLt
      apply wp_call_of_spec; apply hAnds
      dsimp only [vals, Arg.val]
      refine ⟨sO, aig0Bs, aig1Bs, rmapBs, cec2Bs1, lnxt0L, out0O, lnxt1L, out1O, hdr0, hdr1, rm,
        (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitO,
        by rw [hkOL.2.2.1, hkOL.2.2.2.1]; exact hmO, ?_⟩
      intro okA sA cec2Bs2 mA hLenA hSpecA hFailA hmA
      rw [wp_jnz]; constructor
      · intro hOkA
        dsimp only [Arg.val] at hOkA
        have hSpecA' := hSpecA hOkA; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hSpecA'
        obtain ⟨arrA, posA, hAnd1, hsAEq, hAndPfx, hAndEm, _⟩ := hSpecA'
        have hkAO : FdKeep1 sA sO := FdKeep1.of_pos1 hsAEq
        have hkA : FdKeep1 sA s := hkAO.trans hkO
        have hInitA := fdInitOk_step_pos1 hsAEq hInitO
          (hLenA.trans (by rw [hkA.2.2.2.2.2.1]; exact hCec1L))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        have hParse1 : parseAigerSeq aig1Bs =
            some { I := hdr1.I, L := hdr1.L, O := hdr1.O, A := hdr1.A,
                   latchNext := arrL, latchReset := lrstL, outs := arrO, ands := arrA } :=
          parseAigerSeq_of_stages hHdr1 hLat1 (by rwa [← hsLPos1]) (by rwa [← hsOPos1])
        rw [hkOL.2.2.1, hkOL.2.2.2.1, hkL.2.2.1, hkL.2.2.2.1, hA0p, hA1p] at hmA
        exact fd_build_miter_tail Γ hPo hLatch hInitA
          (hkA.1.trans hWp) (hkA.2.1.trans hWc)
          (hkA.2.2.1.trans hA0p) (hkA.2.2.2.1.trans hA1p) (hkA.2.2.2.2.1.trans hRmp)
          hParse0 hParse1 hG0I hG0L hG0O hG0A rfl rfl rfl rfl
          (hLn0Kept.trans hLn0Eq) (hOut0Kept.trans hOut0Eq) hLn1Eq hOut1Eq
          (by rw [hkA.2.2.2.2.2.2.1]; exact hAnd0Take)
          hAndPfx
          (by rw [hkA.2.2.2.2.2.2.1, ← hkO.2.2.2.2.2.2.1]; simpa [hG0I, hG0L, hG0A] using hAndEm)
          hQ (sep_perm (by ac_rfl) hmA)
      · intro hNoA
        dsimp only [Arg.val] at hNoA
        have hFA : okA = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoA; cases hNoA
        rw [hFailA hFA] at hmA
        have hInitF := fdInitOk_with_bufs hInitO
          (hLenA.trans (by rw [hkO.2.2.2.2.2.1]; exact hCec1L))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        rw [wp_ret]
        exact fd_step_collapse_ret0 hInitF (hkO.1.trans hWp)
          (hkO.2.1.trans hWc) (hkO.2.2.1.trans hA0p)
          (hkO.2.2.2.1.trans hA1p) hmA hRet0
    · intro hNoO
      dsimp only [Arg.val] at hNoO
      have hFO : okO = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoO; cases hNoO
      rw [hFailO hFO] at hmO
      have hInitF := fdInitOk_with_bufs hInitL (by rw [hkL.2.2.2.2.2.1]; exact hCec1L)
        hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      rw [wp_ret]
      exact fd_step_collapse_ret0 hInitF (hkL.1.trans hWp)
        (hkL.2.1.trans hWc) (hkL.2.2.1.trans hA0p)
        (hkL.2.2.2.1.trans hA1p) hmO hRet0
  · intro hNoL
    dsimp only [Arg.val] at hNoL
    have hFL : okL = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoL; cases hNoL
    rw [hFailL hFL] at hmL
    have hInitF := fdInitOk_with_bufs hInit hCec1L hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    rw [wp_ret]
    exact fd_step_collapse_ret0 hInitF hWp hWc hA0p hA1p hmL hRet0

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
    rw [hA0p, hA1p]; exact sep_perm (by ac_rfl) hm
  rcases fdInitOk_buf_lens hInit with
    ⟨hCecL, hPiL, hR1L, hL0InitL, hO0InitL, hL1InitL, hO1InitL, hLay⟩
  have hA0LenLt : aig0Bs.length < 2 ^ 64 := by
    have hL := hLay.1; have := s.aig0_len.isLt; omega
  have hPos0Le : s.pos0.toNat ≤ aig0Bs.length := parseAigerHdr_pos_le' hHdr0
  have hRet0 : ∀ workBs' m', workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun wb m' hL hm' => hQ 0#64 wb m' hL (fun h => absurd rfl h) hm'
  have hb0 : (0 == 0#32) = true := rfl
  unfold fdParseGoldExpr
  apply wp_call_of_spec; apply hLatches
  dsimp only [vals, Arg.val]
  refine ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
    fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
    (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInit, hMemPre, ?_⟩
  intro okL sL lnxt0L lnxt1L mL hSpecL hFailL hL0Len hL1Len hmL
  rw [wp_jnz]; constructor
  · intro hOkL
    dsimp only [Arg.val] at hOkL
    have hSpecL' := hSpecL hOkL; simp only [hb0, ↓reduceIte] at hSpecL'
    obtain ⟨arrL, lrstL, posL, hLat0, hsLEq, hLn0Eq, hLn1Kept⟩ := hSpecL'
    have hkL : FdKeep sL s := FdKeep.of_pos0 hsLEq
    have hPosLLe : posL ≤ aig0Bs.length :=
      parseLatchesAux_pos_le (hdr0.L - 0) 0 s.pos0.toNat #[] #[] arrL lrstL posL rfl
        (Nat.zero_le _) hPos0Le hLat0
    have hInitL := fdInitOk_step_pos0 hsLEq hInit (by rw [hkL.2.2.2.2.2.1]; exact hCecL)
      hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    have hsLPos0 : sL.pos0.toNat = posL := fd_pos_toNat_of_pos0 hsLEq hPosLLe hA0LenLt
    apply wp_call_of_spec; apply hOuts
    dsimp only [vals, Arg.val]
    refine ⟨sL, aig0Bs, aig1Bs, rmapBs, cec2Bs, fdPiValList rm hdr0.I,
      fdRemap1LatchList hdr0.I hdr0.L rm, lnxt0L, out0, lnxt1L, out1, hdr0, hdr1, rm,
      (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitL,
      by rw [hkL.2.2.1, hkL.2.2.2.1]; exact hmL, ?_⟩
    intro okO sO out0O out1O mO hSpecO hFailO hO0Len hO1Len hmO
    rw [wp_jnz]; constructor
    · intro hOkO
      dsimp only [Arg.val] at hOkO
      have hSpecO' := hSpecO hOkO; simp only [hb0, ↓reduceIte] at hSpecO'
      obtain ⟨arrO, posO, hOut0, hsOEq, hOut0Eq, hOut1Kept⟩ := hSpecO'
      have hkOL : FdKeep sO sL := FdKeep.of_pos0 hsOEq
      have hkO : FdKeep sO s := hkOL.trans hkL
      have hPosOLe : posO ≤ aig0Bs.length :=
        parseAigOutsAux_pos_le hPosLLe (by rwa [← hsLPos0])
      have hInitO := fdInitOk_step_pos0 hsOEq hInitL (by rw [hkO.2.2.2.2.2.1]; exact hCecL)
        hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      have hsOPos0 : sO.pos0.toNat = posO := fd_pos_toNat_of_pos0 hsOEq hPosOLe hA0LenLt
      apply wp_call_of_spec; apply hAnds
      dsimp only [vals, Arg.val]
      refine ⟨sO, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0L, out0O, lnxt1L, out1O, hdr0, hdr1, rm,
        (cecPairDescMem descPtr d ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R), hInitO,
        by rw [hkOL.2.2.1, hkOL.2.2.2.1]; exact hmO, ?_⟩
      intro okA sA cec2Bs1 mA hLenA hSpecA hFailA hmA
      rw [wp_jnz]; constructor
      · intro hOkA
        dsimp only [Arg.val] at hOkA
        have hSpecA' := hSpecA hOkA; simp only [hb0, ↓reduceIte] at hSpecA'
        obtain ⟨arrA, posA, hAnd0, hsAEq, _, hAndEm, _⟩ := hSpecA'
        have hkAO : FdKeep sA sO := FdKeep.of_pos0 hsAEq
        have hkA : FdKeep sA s := hkAO.trans hkO
        have hInitA := fdInitOk_step_pos0 hsAEq hInitO
          (hLenA.trans (by rw [hkA.2.2.2.2.2.1]; exact hCecL))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        have hParse0 : parseAigerSeq aig0Bs =
            some { I := hdr0.I, L := hdr0.L, O := hdr0.O, A := hdr0.A,
                   latchNext := arrL, latchReset := lrstL, outs := arrO, ands := arrA } :=
          parseAigerSeq_of_stages hHdr0 hLat0 (by rwa [← hsLPos0]) (by rwa [← hsOPos0])
        rw [hkOL.2.2.1, hkOL.2.2.2.1, hkL.2.2.1, hkL.2.2.2.1, hA0p, hA1p] at hmA
        exact fd_build_miter_impl Γ hLatches hOuts hAnds hPo hLatch hInitA
          (by rw [hkA.2.2.2.2.2.2.2.2]; exact hHdr1)
          (hkA.1.trans hWp) (hkA.2.1.trans hWc)
          (hkA.2.2.1.trans hA0p) (hkA.2.2.2.1.trans hA1p) (hkA.2.2.2.2.1.trans hRmp)
          hParse0 rfl rfl rfl rfl hLn0Eq hOut0Eq
          (by rw [hkAO.2.2.2.2.2.2.1]; simpa using hAndEm) hQ (sep_perm (by ac_rfl) hmA)
      · intro hNoA
        dsimp only [Arg.val] at hNoA
        have hFA : okA = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoA; cases hNoA
        rw [hFailA hFA] at hmA
        have hInitF := fdInitOk_with_bufs hInitO
          (hLenA.trans (by rw [hkO.2.2.2.2.2.1]; exact hCecL))
          hPiL hR1L hL0Len hO0Len hL1Len hO1Len
        rw [wp_ret]
        exact fd_step_collapse_ret0 hInitF (hkO.1.trans hWp)
          (hkO.2.1.trans hWc) (hkO.2.2.1.trans hA0p)
          (hkO.2.2.2.1.trans hA1p) hmA hRet0
    · intro hNoO
      dsimp only [Arg.val] at hNoO
      have hFO : okO = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoO; cases hNoO
      rw [hFailO hFO] at hmO
      have hInitF := fdInitOk_with_bufs hInitL (by rw [hkL.2.2.2.2.2.1]; exact hCecL)
        hPiL hR1L hL0Len hO0Len hL1Len hO1Len
      rw [wp_ret]
      exact fd_step_collapse_ret0 hInitF (hkL.1.trans hWp)
        (hkL.2.1.trans hWc) (hkL.2.2.1.trans hA0p)
        (hkL.2.2.2.1.trans hA1p) hmO hRet0
  · intro hNoL
    dsimp only [Arg.val] at hNoL
    have hFL : okL = false := Bool.eq_false_iff.mpr fun hT => by rw [hT] at hNoL; cases hNoL
    rw [hFailL hFL] at hmL
    have hInitF := fdInitOk_with_bufs hInit hCecL hPiL hR1L hL0Len hO0InitL hL1Len hO1InitL
    rw [wp_ret]
    exact fd_step_collapse_ret0 hInitF hWp hWc hA0p hA1p hmL hRet0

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
        exact hQ 0#64 workBs' m1 hWLen (fun h => absurd rfl h) (sep_perm (by ac_rfl) hm)
    · tactic =>
        rename_i cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm m1
          hCxNz hInitOk hHdr0 hHdr1 hWp hWc hA0p hA1p hRmp
        have hm1 : (bytesMem s.rmap_ptr rmapBs ⋆
            fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
            (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
             bytesMem d.aig1_ptr aig1Bs ⋆ R)) m1 := by
          rw [hRmp]; exact sep_perm (by ac_rfl) hm
        clear hm
        sym =>
          fcall hFill using hm1
          tactic =>
            rename_i m2
            have hm2 : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                fdArenaMem s cxPtr cec2Bs (fdPiValList rm hdr0.I)
                  (fdRemap1LatchList hdr0.I hdr0.L rm) lnxt0 out0 lnxt1 out1 ⋆ R) m2 := by
              rw [hRmp] at hm; exact sep_perm (by ac_rfl) hm
            clear hm hm1
            rcases fdInitOk_buf_lens hInitOk with
              ⟨hCecL, _, _, hL0L, hO0L, hL1L, hO1L, _⟩
            have hPiL : (fdPiValList rm hdr0.I).length = hdr0.I := List.length_ofFn
            have hR1L : (fdRemap1LatchList hdr0.I hdr0.L rm).length = hdr1.L := by
              simp only [fdRemap1LatchList, List.length_ofFn,
                (parseRMap_wf hInitOk.2.2.1).entries_sz]
            have hInitFill := fdInitOk_with_bufs hInitOk hCecL hPiL hR1L hL0L hO0L hL1L hO1L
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
        rw [← cecPairDescMem_eq_At] at hm; exact sep_perm (by ac_rfl) hm
      clear hm
      sym =>
        fcall hBuild using hmBuild
        fsteps_nogrp
        · ftactic =>
            rename_i cec2Len workBs' m1 hWLen _hFail
            exact hQ fdReject64 workBs' m1 hWLen (Or.inr (Or.inr rfl))
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (sep_perm (by ac_rfl) hm)
        · ftactic =>
            rename_i cec2Len workBs' m1 hWLen _hOk _hBr
            exact hQ fdReject64 workBs' m1 hWLen (Or.inr (Or.inr rfl))
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
              (sep_perm (by ac_rfl) hm)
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
              rw [List.length_drop, hWLen,
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hOffLtCap))]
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
