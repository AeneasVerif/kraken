/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StaticSchedule

/-!
# Static PC & Image Certificates for `X25519_3Bio` (`BaoWeb3Plus1.X25519Cluster012Pcs`)

Private-helper module discharging kernel-checked static PC/memory/event discipline on every
executed PC of `x25519_3core_c{0,1,2}` (`c0RefAll_pcs_ok`, `c1RefAll_pcs_ok`, `c2RefAll_pcs_ok`,
`c0RefAll_0b70_is_setEv0`, `c2RefStart_no_0c12`, `c1Park_memAddr_none`, `c2Park_memAddr_none`,
`c1Park_no_ev_fifo`, `c2Park_no_ev_fifo`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

@[expose] public section

def isMemLoadOp : Kraken.RISCV.Operation → Option (Kraken.RISCV.Reg × Kraken.RISCV.MemExpr)
  | .LB rd src | .LH rd src | .LW rd src | .LBU rd src | .LHU rd src => some (rd, src)
  | _ => none

def isMemStoreOp : Kraken.RISCV.Operation → Option (Kraken.RISCV.Reg × Kraken.RISCV.MemExpr)
  | .SB rs2 dst | .SH rs2 dst | .SW rs2 dst => some (rs2, dst)
  | _ => none

def isLocalBaseReg (r : Kraken.RISCV.Reg) : Bool :=
  r.toNat < 16 || r == .x26 || r == .x27

def isWritableLoadRd (r : Kraken.RISCV.Reg) : Bool :=
  (1 ≤ r.toNat && r.toNat < 20) || r == .x26 || r == .x27

def pcInText (ci : CoreImg) (pc : W32) : Bool :=
  decide (pc.toNat < ci.textBytes ∧ pc.toNat % 2 = 0) &&
  (decide (pc.toNat + 2 < ci.textBytes) ||
    ((ci.hwAt (pc.toNat / 2)).extractLsb' 0 2 != 3#2))

def checkPcMemAndEv (ci : CoreImg) (allowEvSet allowEvClr : Bool) (evSetPc : Nat)
    (pc : W32) : Bool :=
  pcInText ci pc &&
  match ci.decodeAt pc.toNat with
  | none => true
  | some d =>
    let noEvClk := !bioEventRd d && d.raddr1 != .x31 && d.raddr2 != .x31
    let loadOk := match isMemLoadOp d.instr.op with
      | none => true
      | some (rd, src) =>
        decide (d.rd = some rd) && isLocalBaseReg src.base && isWritableLoadRd rd && noEvClk
    let storeOk := match isMemStoreOp d.instr.op with
      | none => true
      | some (_, dst) => decide (d.rd = none) && isLocalBaseReg dst.base && noEvClk
    let setOk := decide (d.rd ≠ some .x28) || (allowEvSet && pc.toNat == evSetPc)
    let clrOk := decide (d.rd ≠ some .x29) || allowEvClr
    loadOk && storeOk && setOk && clrOk

theorem c0RefAll_pcs_ok :
    ∀ e ∈ c0RefAll, checkPcMemAndEv c0Img true true 0x0b70 e.1 = true := by
  have hA : c0RefStageA.all (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by
    decide +kernel
  have hBI : c0RefStageBInit.all (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by
    decide +kernel
  have hLr : ∀ (b : Fin 2) (tk : Fin 3),
      (c0LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32)
        (if b.val = 0 then 3#32 else 5#32) z8 z8 z8 z8 z8 z8 z8 tk.val).all
        (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by decide +kernel
  have hFsw : c0RefFswSgInit.all (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by
    decide +kernel
  have hSgF : ∀ i : Fin 19,
      (c0RefSgFull (19 - i.val)).all
        (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by decide +kernel
  have hSgL : c0RefSgLast.all (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by
    decide +kernel
  have hBF : c0RefStageBFin.all (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by
    decide +kernel
  have hC : c0RefStageC.all (fun e => checkPcMemAndEv c0Img true true 0x0b70 e.1) = true := by
    decide +kernel
  intro e he
  simp only [c0RefAll, c0RefStageB, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
  rcases he with ((h | (((((h | ⟨_, ⟨r, rfl⟩, h⟩) | h) | ⟨_, ⟨i, rfl⟩, h⟩) | h) | h)) | h)
  · exact List.all_eq_true.mp hA e h
  · exact List.all_eq_true.mp hBI e h
  · have htk : c0LadderTailKind r.val < 3 := by
      unfold c0LadderTailKind
      split
      · decide
      · split
        · decide
        · decide
    have hLr' := List.all_eq_true.mp (hLr ⟨r.val % 2, by omega⟩ ⟨c0LadderTailKind r.val, htk⟩) e
    unfold c0RefLadderRound ladderEvBit ladderWaitObs at h
    exact hLr' h
  · exact List.all_eq_true.mp hFsw e h
  · exact List.all_eq_true.mp (hSgF i) e h
  · exact List.all_eq_true.mp hSgL e h
  · exact List.all_eq_true.mp hBF e h
  · exact List.all_eq_true.mp hC e h

theorem c1RefAll_pcs_ok :
    ∀ e ∈ c1RefAll, checkPcMemAndEv c1Img false false 0 e.1 = true := by
  have hS : c1RefStart.all (fun e => checkPcMemAndEv c1Img false false 0 e.1) = true := by
    decide +kernel
  have hL : c1RefLadderRound.all (fun e => checkPcMemAndEv c1Img false false 0 e.1) = true := by
    decide +kernel
  have hF : c1RefFswSgInit.all (fun e => checkPcMemAndEv c1Img false false 0 e.1) = true := by
    decide +kernel
  have hG : c1RefSgFull.all (fun e => checkPcMemAndEv c1Img false false 0 e.1) = true := by
    decide +kernel
  have hGL : c1RefSgLast.all (fun e => checkPcMemAndEv c1Img false false 0 e.1) = true := by
    decide +kernel
  intro e he
  simp only [c1RefAll, List.mem_append, List.mem_flatten, List.mem_replicate] at he
  rcases he with ((((h | ⟨_, ⟨_, rfl⟩, h⟩) | h) | ⟨_, ⟨_, rfl⟩, h⟩) | h)
  · exact List.all_eq_true.mp hS e h
  · exact List.all_eq_true.mp hL e h
  · exact List.all_eq_true.mp hF e h
  · exact List.all_eq_true.mp hG e h
  · exact List.all_eq_true.mp hGL e h

theorem c2RefAll_pcs_ok :
    ∀ e ∈ c2RefAll, checkPcMemAndEv c2Img true false 0x0c12 e.1 = true := by
  have hS : c2RefStart.all (fun e => checkPcMemAndEv c2Img true false 0x0c12 e.1) = true := by
    decide +kernel
  have hL : ∀ b : Fin 2,
      (c2LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32) z8 z8 z8 z8 z8 z8).all
        (fun e => checkPcMemAndEv c2Img true false 0x0c12 e.1) = true := by decide +kernel
  have hF : c2RefFswSgInit.all (fun e => checkPcMemAndEv c2Img true false 0x0c12 e.1) = true := by
    decide +kernel
  have hP : c2RefSgPairFull.all (fun e => checkPcMemAndEv c2Img true false 0x0c12 e.1) = true := by
    decide +kernel
  have hPL : c2RefSgPairLast.all (fun e => checkPcMemAndEv c2Img true false 0x0c12 e.1) = true := by
    decide +kernel
  have hFin : c2RefFin.all (fun e => checkPcMemAndEv c2Img true false 0x0c12 e.1) = true := by
    decide +kernel
  intro e he
  simp only [c2RefAll, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_replicate] at he
  rcases he with (((((h | ⟨_, ⟨r, rfl⟩, h⟩) | h) | ⟨_, ⟨_, rfl⟩, h⟩) | h) | h)
  · exact List.all_eq_true.mp hS e h
  · unfold c2RefLadderRound ladderEvBit at h
    exact List.all_eq_true.mp (hL ⟨r.val % 2, by omega⟩) e h
  · exact List.all_eq_true.mp hF e h
  · exact List.all_eq_true.mp hP e h
  · exact List.all_eq_true.mp hPL e h
  · exact List.all_eq_true.mp hFin e h

theorem c0RefAll_0b70_is_setEv0 :
    ∀ e ∈ c0RefAll, e.1 = 0x0b70#32 → evToTag e.2 = .setEv 0 := by
  have hA : c0RefStageA.all (fun e => e.1 != 0x0b70#32 || evToTag e.2 == .setEv 0) = true := by
    decide +kernel
  have hBI : c0RefStageBInit.all (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  have hLr : ∀ (b : Fin 2) (tk : Fin 3),
      (c0LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32)
        (if b.val = 0 then 3#32 else 5#32) z8 z8 z8 z8 z8 z8 z8 tk.val).all
        (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  have hFsw : c0RefFswSgInit.all (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  have hSgF : ∀ i : Fin 19,
      (c0RefSgFull (19 - i.val)).all (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  have hSgL : c0RefSgLast.all (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  have hBF : c0RefStageBFin.all (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  have hC : c0RefStageC.all (fun e => e.1 != 0x0b70#32) = true := by decide +kernel
  intro e he hpc
  simp only [c0RefAll, c0RefStageB, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
  rcases he with ((h | (((((h | ⟨_, ⟨r, rfl⟩, h⟩) | h) | ⟨_, ⟨i, rfl⟩, h⟩) | h) | h)) | h)
  · simpa [hpc] using List.all_eq_true.mp hA e h
  · have h1 := List.all_eq_true.mp hBI e h
    simp [hpc] at h1
  · have htk : c0LadderTailKind r.val < 3 := by
      unfold c0LadderTailKind
      split
      · decide
      · split
        · decide
        · decide
    have h1 := List.all_eq_true.mp (hLr ⟨r.val % 2, by omega⟩ ⟨c0LadderTailKind r.val, htk⟩) e h
    simp [hpc] at h1
  · have h1 := List.all_eq_true.mp hFsw e h
    simp [hpc] at h1
  · have h1 := List.all_eq_true.mp (hSgF i) e h
    simp [hpc] at h1
  · have h1 := List.all_eq_true.mp hSgL e h
    simp [hpc] at h1
  · have h1 := List.all_eq_true.mp hBF e h
    simp [hpc] at h1
  · have h1 := List.all_eq_true.mp hC e h
    simp [hpc] at h1

theorem c2RefStart_no_0c12 : ∀ e ∈ c2RefStart, e.1 ≠ 0x0c12#32 := by
  have hS : c2RefStart.all (fun e => e.1 != 0x0c12#32) = true := by decide +kernel
  intro e he
  simpa using List.all_eq_true.mp hS e he

theorem decode_of_pcInText {ci : CoreImg} {cid : CoreId} {sh : BioSharedState}
    {pc : W32} (hload : ci.Loaded (sh.imems.get cid)) (hin : pcInText ci pc = true) :
    bioDecode (bioFetchHalf cid sh (pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (pc &&& ~~~1#32)) = ci.decodeAt pc.toNat := by
  simp only [pcInText, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hin
  have hpcEq : BitVec.ofNat 32 pc.toNat = pc := BitVec.eq_of_toNat_eq (by simp)
  simpa only [hpcEq] using ci.bioDecode_eq cid hload hin.1.2 hin.1.1 hin.2

private def isNonMemNoEvAt (ci : CoreImg) (pc : Nat) : Bool :=
  match ci.decodeAt pc with
  | none => false
  | some d =>
    (isMemLoadOp d.instr.op).isNone && (isMemStoreOp d.instr.op).isNone &&
    decide (d.rd = none) && bioFifoRdMask d == 0#4

private theorem park_memAddr_none {ci : CoreImg} {cid : CoreId} {pc : W32} {pcNat : Nat}
    {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    (hNat : pc.toNat = pcNat) (hin : pcInText ci pc = true) (hchk : isNonMemNoEvAt ci pcNat = true)
    (hload : ci.Loaded (sh.imems.get cid)) (hpc : c.pc = pc) :
    bioStepMemAddr? cid c sh env = none := by
  have hdec := decode_of_pcInText (cid := cid) hload hin
  rw [hNat] at hdec
  unfold isNonMemNoEvAt at hchk
  unfold bioStepMemAddr?
  cases c.trapped with
  | true => rfl
  | false =>
    cases c.pendingWb with
    | some _ => rfl
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, hpc, hdec]
      cases hd : ci.decodeAt pcNat with
      | none => simp [hd] at hchk
      | some d =>
        simp only [hd, Bool.and_eq_true] at hchk
        dsimp only
        cases checkReadBlock c sh env d with
        | some _ => rfl
        | none =>
          dsimp only
          have hno1 := hchk.1.1.1
          have hno2 := hchk.1.1.2
          cases hop : d.instr.op <;> simp [hop, isMemLoadOp, isMemStoreOp] at hno1 hno2 ⊢

private theorem park_no_ev_fifo {ci : CoreImg} {cid : CoreId} {pc : W32} {pcNat : Nat}
    {s : BioSystem} (hNat : pc.toNat = pcNat) (hin : pcInText ci pc = true)
    (hchk : isNonMemNoEvAt ci pcNat = true)
    (hload : ci.Loaded (s.shared.imems.get cid))
    (hnp : (s.cores.get cid).pendingWb = none) (hpc : (s.cores.get cid).pc = pc) :
    ¬ CoreWritesEvSet cid s ∧ ¬ CoreWritesEvClr cid s ∧
    (∀ f, ¬ CoreWritesFifo cid f s ∧ ¬ CoreReadsFifo cid f s) := by
  have hdec := decode_of_pcInText (cid := cid) hload hin
  rw [hNat] at hdec
  unfold isNonMemNoEvAt at hchk
  cases hd : ci.decodeAt pcNat with
  | none => simp [hd] at hchk
  | some d =>
    simp only [hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    refine ⟨?_, ?_, fun f => ⟨?_, ?_⟩⟩
    · intro ⟨_, _, hw⟩
      simp only [hnp] at hw
      rw [hpc, hdec, hd] at hw
      simp [hchk.1.2] at hw
    · intro ⟨_, _, hw⟩
      simp only [hnp] at hw
      rw [hpc, hdec, hd] at hw
      simp [hchk.1.2] at hw
    · intro ⟨_, _, hw⟩
      simp only [hnp] at hw
      rw [hpc, hdec, hd] at hw
      simp [hchk.1.2] at hw
    · intro ⟨_, _, _, hr⟩
      change (match bioDecode _ _ with
        | some d => (bioFifoRdMask d).getLsbD f.val = true | none => False) at hr
      rw [hpc, hdec, hd] at hr
      simp [hchk.2] at hr

theorem c1Park_memAddr_none {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    (hload : c1Img.Loaded (sh.imems.get 1)) (hpc : c.pc = 0x0f58#32) :
    bioStepMemAddr? 1 c sh env = none :=
  park_memAddr_none (pc := 0x0f58#32) (pcNat := 0x0f58) rfl (by decide +kernel) (by decide +kernel)
    hload hpc

theorem c2Park_memAddr_none {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    (hload : c2Img.Loaded (sh.imems.get 2)) (hpc : c.pc = 0x0e24#32) :
    bioStepMemAddr? 2 c sh env = none :=
  park_memAddr_none (pc := 0x0e24#32) (pcNat := 0x0e24) rfl (by decide +kernel) (by decide +kernel)
    hload hpc

theorem c1Park_no_ev_fifo {s : BioSystem}
    (hload : c1Img.Loaded (s.shared.imems.get 1))
    (hnp : (s.cores.get 1).pendingWb = none) (hpc : (s.cores.get 1).pc = 0x0f58#32) :
    ¬ CoreWritesEvSet 1 s ∧ ¬ CoreWritesEvClr 1 s ∧
    (∀ f, ¬ CoreWritesFifo 1 f s ∧ ¬ CoreReadsFifo 1 f s) :=
  park_no_ev_fifo (pc := 0x0f58#32) (pcNat := 0x0f58) rfl (by decide +kernel) (by decide +kernel)
    hload hnp hpc

theorem c2Park_no_ev_fifo {s : BioSystem}
    (hload : c2Img.Loaded (s.shared.imems.get 2))
    (hnp : (s.cores.get 2).pendingWb = none) (hpc : (s.cores.get 2).pc = 0x0e24#32) :
    ¬ CoreWritesEvSet 2 s ∧ ¬ CoreWritesEvClr 2 s ∧
    (∀ f, ¬ CoreWritesFifo 2 f s ∧ ¬ CoreReadsFifo 2 f s) :=
  park_no_ev_fifo (pc := 0x0e24#32) (pcNat := 0x0e24) rfl (by decide +kernel) (by decide +kernel)
    hload hnp hpc

def checkPcTagFifo (ci : CoreImg) (pc : W32) (t : CommTag) : Bool :=
  match ci.decodeAt pc.toNat with
  | none => true
  | some d =>
    let wrOk := match d.rd with
      | some rd => match regToFifo? rd with
        | some f => t == .push f
        | none => true
      | none => true
    let rdOk :=
      (!(bioFifoRdMask d).getLsbD 0 || t == .pop 0) &&
      (!(bioFifoRdMask d).getLsbD 1 || t == .pop 1) &&
      (!(bioFifoRdMask d).getLsbD 2 || t == .pop 2) &&
      (!(bioFifoRdMask d).getLsbD 3 || t == .pop 3)
    wrOk && rdOk

theorem c0RefAll_fifo_tag_ok :
    ∀ e ∈ c0RefAll, checkPcTagFifo c0Img e.1 (evToTag e.2) = true := by
  have hA : c0RefStageA.all (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hBI : c0RefStageBInit.all (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hLr : ∀ (b : Fin 2) (tk : Fin 3),
      (c0LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32)
        (if b.val = 0 then 3#32 else 5#32) z8 z8 z8 z8 z8 z8 z8 tk.val).all
        (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by decide +kernel
  have hFsw : c0RefFswSgInit.all (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hSgF : ∀ i : Fin 19,
      (c0RefSgFull (19 - i.val)).all
        (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by decide +kernel
  have hSgL : c0RefSgLast.all (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hBF : c0RefStageBFin.all (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hC : c0RefStageC.all (fun e => checkPcTagFifo c0Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  intro e he
  simp only [c0RefAll, c0RefStageB, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
  rcases he with ((h | (((((h | ⟨_, ⟨r, rfl⟩, h⟩) | h) | ⟨_, ⟨i, rfl⟩, h⟩) | h) | h)) | h)
  · exact List.all_eq_true.mp hA e h
  · exact List.all_eq_true.mp hBI e h
  · have htk : c0LadderTailKind r.val < 3 := by
      unfold c0LadderTailKind
      split
      · decide
      · split
        · decide
        · decide
    have hLr' := List.all_eq_true.mp (hLr ⟨r.val % 2, by omega⟩ ⟨c0LadderTailKind r.val, htk⟩) e
    unfold c0RefLadderRound ladderEvBit ladderWaitObs at h
    exact hLr' h
  · exact List.all_eq_true.mp hFsw e h
  · exact List.all_eq_true.mp (hSgF i) e h
  · exact List.all_eq_true.mp hSgL e h
  · exact List.all_eq_true.mp hBF e h
  · exact List.all_eq_true.mp hC e h

theorem c1RefAll_fifo_tag_ok :
    ∀ e ∈ c1RefAll, checkPcTagFifo c1Img e.1 (evToTag e.2) = true := by
  have hS : c1RefStart.all (fun e => checkPcTagFifo c1Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hL : c1RefLadderRound.all (fun e => checkPcTagFifo c1Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hF : c1RefFswSgInit.all (fun e => checkPcTagFifo c1Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hG : c1RefSgFull.all (fun e => checkPcTagFifo c1Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hGL : c1RefSgLast.all (fun e => checkPcTagFifo c1Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  intro e he
  simp only [c1RefAll, List.mem_append, List.mem_flatten, List.mem_replicate] at he
  rcases he with ((((h | ⟨_, ⟨_, rfl⟩, h⟩) | h) | ⟨_, ⟨_, rfl⟩, h⟩) | h)
  · exact List.all_eq_true.mp hS e h
  · exact List.all_eq_true.mp hL e h
  · exact List.all_eq_true.mp hF e h
  · exact List.all_eq_true.mp hG e h
  · exact List.all_eq_true.mp hGL e h

theorem c2RefAll_fifo_tag_ok :
    ∀ e ∈ c2RefAll, checkPcTagFifo c2Img e.1 (evToTag e.2) = true := by
  have hS : c2RefStart.all (fun e => checkPcTagFifo c2Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hL : ∀ b : Fin 2,
      (c2LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32) z8 z8 z8 z8 z8 z8).all
        (fun e => checkPcTagFifo c2Img e.1 (evToTag e.2)) = true := by decide +kernel
  have hF : c2RefFswSgInit.all (fun e => checkPcTagFifo c2Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hP : c2RefSgPairFull.all (fun e => checkPcTagFifo c2Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hPL : c2RefSgPairLast.all (fun e => checkPcTagFifo c2Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  have hFin : c2RefFin.all (fun e => checkPcTagFifo c2Img e.1 (evToTag e.2)) = true := by
    decide +kernel
  intro e he
  simp only [c2RefAll, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_replicate] at he
  rcases he with (((((h | ⟨_, ⟨r, rfl⟩, h⟩) | h) | ⟨_, ⟨_, rfl⟩, h⟩) | h) | h)
  · exact List.all_eq_true.mp hS e h
  · unfold c2RefLadderRound ladderEvBit at h
    exact List.all_eq_true.mp (hL ⟨r.val % 2, by omega⟩) e h
  · exact List.all_eq_true.mp hF e h
  · exact List.all_eq_true.mp hP e h
  · exact List.all_eq_true.mp hPL e h
  · exact List.all_eq_true.mp hFin e h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
