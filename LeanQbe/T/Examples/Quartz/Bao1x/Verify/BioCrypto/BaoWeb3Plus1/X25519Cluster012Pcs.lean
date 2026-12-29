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

private theorem sgFgMidRepEvs_all {P : W32 × CommEvent → Bool}
    (h : sgFgIterMidEvs.all P = true) : ∀ k, (sgFgMidRepEvs k).all P = true
  | 0 => rfl
  | k + 1 => by
    simp only [sgFgMidRepEvs, List.all_append, Bool.and_eq_true]
    exact ⟨h, sgFgMidRepEvs_all h k⟩

private theorem c0RefSgFull_all {P : W32 × CommEvent → Bool}
    (hBase : (([(0x0e50#32, CommEvent.pop 0 0#32), (0x0e52#32, .pop 0 0#32)] ++
      c0LocEvs [0x0e54, 0x0e56, 0x0e58, 0x0e5a] ++
      [(0x0e5e#32, CommEvent.pop 0 0#32), (0x0e60#32, .pop 0 0#32)] ++
      c0LocEvs [0x0e62, 0x0e64, 0x0e66, 0x0e68, 0x0e6a, 0x0e6c, 0x0e6e] ++ c0SgLimb0Evs ++
      [(0x0e70#32, CommEvent.push 1 0#32)] ++ c0LocEvs [0x0e72, 0x0e74, 0x0e76] ++
      [(0x0e78#32, CommEvent.push 1 0#32)] ++
      c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e88, 0x0e8a] ++
      c0LocEvs [0x0e8c, 0x0e8e, 0x0e90, 0x0e92, 0x0e94, 0x0e96] ++
      c0LocEvs [0x0aec, 0x0aee] ++ sgFgIter0Evs ++ sgFgIterMidEvs ++ sgFgIterTopEvs ++
      c0LocEvs [0x0e98, 0x0e9a, 0x0e9c, 0x0e9e, 0x0ea0, 0x0ea2, 0x0ea4] ++
      c0LocEvs [0x0ea6, 0x0ea8, 0x0eaa, 0x0eac] ++
      c0LocEvs [0x0eae, 0x0eb0, 0x0eb2, 0x0eb4, 0x0eb6, 0x0eb8] ++
      [(0x0ebc#32, CommEvent.local)]) : List (W32 × CommEvent)).all P = true) (rem : Nat) :
    (c0RefSgFull rem).all P = true := by
  simp only [List.all_append, Bool.and_eq_true, and_assoc] at hBase
  rcases hBase with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  have hUp : ∀ n, (c0SgUpdateFgNEvs n).all P = true := fun n => by
    simp only [c0SgUpdateFgNEvs, List.all_append, Bool.and_eq_true, and_assoc]
    exact ⟨h11, h12, sgFgMidRepEvs_all h13 _, h14⟩
  have hClamp : (c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e8a]).all P = true := by
    simp only [c0LocEvs, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true] at h9 ⊢
    exact ⟨h9.1, h9.2.1, h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2.2⟩
  have hRep : ∀ k, (List.replicate k
      (c0LocEvs [0x0eae, 0x0eb0, 0x0eb2, 0x0eb4, 0x0eb6, 0x0eb8])).flatten.all P = true := by
    intro k
    induction k with
    | zero => rfl
    | succ _ ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.all_append, Bool.and_eq_true]
      exact ⟨h17, ih⟩
  unfold c0RefSgFull c0SgRoundFullEvs
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h5, h8, ?_, h10, hUp _, h15, hUp _, h16, hRep _, h18⟩
  split
  · exact hClamp
  · exact h9

private theorem c0LadderRoundEvs_all {P : W32 × CommEvent → Bool}
    (h1 : (c0LadderRoundEvs 0#32 2#32 3#32 z8 z8 z8 z8 z8 z8 z8 1).all P = true)
    (hW : P (0x0dbc#32, .waitEv 4#32 5#32) = true)
    (hC : P (0x0dbe#32, .clrEv ((4#32 : W32).extractLsb' 0 24)) = true)
    (b : Fin 2) (tk : Fin 3) :
    (c0LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32)
      (if b.val = 0 then 3#32 else 5#32) z8 z8 z8 z8 z8 z8 z8 tk.val).all P = true := by
  unfold c0LadderRoundEvs at h1 ⊢
  simp only [List.all_append, Bool.and_eq_true] at h1 ⊢
  rcases h1 with ⟨⟨⟨⟨⟨hPre, hm⟩, hE⟩, hM1⟩, hM2⟩, ht⟩
  refine ⟨⟨⟨⟨⟨hPre, ?_⟩, hE⟩, hM1⟩, hM2⟩, ?_⟩
  · rcases b with ⟨_ | _ | _, _⟩
    · exact hm
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hm ⊢
      exact ⟨hm.1, hm.2.1, hW, hC, hm.2.2.2.2⟩
    · omega
  · rcases tk with ⟨_ | _ | _ | _, _⟩
    · simp only [c0LadderTailEvs, c0LocEvs, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true] at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    · exact ht
    · simp only [c0LadderTailEvs, c0LocEvs, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true] at ht ⊢
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
        ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1⟩
    · omega

private theorem c0RefAll_of_all (P : W32 × CommEvent → Bool)
    (hA : c0RefStageA.all P = true) (hBI : c0RefStageBInit.all P = true)
    (hLr : ∀ (b : Fin 2) (tk : Fin 3),
      (c0LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32)
        (if b.val = 0 then 3#32 else 5#32) z8 z8 z8 z8 z8 z8 z8 tk.val).all P = true)
    (hFsw : c0RefFswSgInit.all P = true)
    (hSgF : ∀ i : Fin 19, (c0RefSgFull (19 - i.val)).all P = true)
    (hSgL : c0RefSgLast.all P = true) (hBF : c0RefStageBFin.all P = true)
    (hC : c0RefStageC.all P = true) : ∀ e ∈ c0RefAll, P e = true := by
  intro e he
  simp only [c0RefAll, c0RefStageB, List.mem_append, List.mem_flatten, List.mem_ofFn] at he
  rcases he with ((h | (((((h | ⟨_, ⟨r, rfl⟩, h⟩) | h) | ⟨_, ⟨i, rfl⟩, h⟩) | h) | h)) | h)
  · exact List.all_eq_true.mp hA e h
  · exact List.all_eq_true.mp hBI e h
  · have htk : c0LadderTailKind r.val < 3 := by
      unfold c0LadderTailKind
      split <;> first | decide | (split <;> decide)
    unfold c0RefLadderRound ladderEvBit ladderWaitObs at h
    exact List.all_eq_true.mp (hLr ⟨r.val % 2, by omega⟩ ⟨c0LadderTailKind r.val, htk⟩) e h
  · exact List.all_eq_true.mp hFsw e h
  · exact List.all_eq_true.mp (hSgF i) e h
  · exact List.all_eq_true.mp hSgL e h
  · exact List.all_eq_true.mp hBF e h
  · exact List.all_eq_true.mp hC e h

private theorem c1RefAll_of_all (P : W32 × CommEvent → Bool)
    (hS : c1RefStart.all P = true) (hL : c1RefLadderRound.all P = true)
    (hF : c1RefFswSgInit.all P = true) (hG : c1RefSgFull.all P = true)
    (hGL : c1RefSgLast.all P = true) : ∀ e ∈ c1RefAll, P e = true := by
  intro e he
  simp only [c1RefAll, List.mem_append, List.mem_flatten, List.mem_replicate] at he
  rcases he with ((((h | ⟨_, ⟨_, rfl⟩, h⟩) | h) | ⟨_, ⟨_, rfl⟩, h⟩) | h)
  · exact List.all_eq_true.mp hS e h
  · exact List.all_eq_true.mp hL e h
  · exact List.all_eq_true.mp hF e h
  · exact List.all_eq_true.mp hG e h
  · exact List.all_eq_true.mp hGL e h

private theorem c2RefAll_of_all (P : W32 × CommEvent → Bool)
    (hS : c2RefStart.all P = true)
    (hL : ∀ b : Fin 2,
      (c2LadderRoundEvs 0#32 (if b.val = 0 then 2#32 else 4#32) z8 z8 z8 z8 z8 z8).all P = true)
    (hF : c2RefFswSgInit.all P = true) (hP : c2RefSgPairFull.all P = true)
    (hPL : c2RefSgPairLast.all P = true) (hFin : c2RefFin.all P = true) :
    ∀ e ∈ c2RefAll, P e = true := by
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

def checkPcTagFifo (ci : CoreImg) (pc : W32) (t : CommTag) : Bool :=
  match ci.decodeAt pc.toNat with
  | none => true
  | some d =>
    let wrOk := match d.rd with
      | some rd => match regToFifo? rd with | some f => t == .push f | none => true
      | none => true
    let rdOk :=
      (!(bioFifoRdMask d).getLsbD 0 || t == .pop 0) &&
      (!(bioFifoRdMask d).getLsbD 1 || t == .pop 1) &&
      (!(bioFifoRdMask d).getLsbD 2 || t == .pop 2) &&
      (!(bioFifoRdMask d).getLsbD 3 || t == .pop 3)
    wrOk && rdOk

private def checkPcCombined (ci : CoreImg) (allowEvSet allowEvClr : Bool) (evSetPc : Nat)
    (e : W32 × CommEvent) : Bool :=
  let pc := e.1
  let t := evToTag e.2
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
    let wrOk := match d.rd with
      | some rd => match regToFifo? rd with | some f => t == .push f | none => true
      | none => true
    let rdOk :=
      (!(bioFifoRdMask d).getLsbD 0 || t == .pop 0) &&
      (!(bioFifoRdMask d).getLsbD 1 || t == .pop 1) &&
      (!(bioFifoRdMask d).getLsbD 2 || t == .pop 2) &&
      (!(bioFifoRdMask d).getLsbD 3 || t == .pop 3)
    loadOk && storeOk && setOk && clrOk && wrOk && rdOk

private theorem checkPcCombined_iff (ci : CoreImg) (aS aC : Bool) (evPc : Nat)
    (e : W32 × CommEvent) :
    checkPcCombined ci aS aC evPc e = true →
      checkPcMemAndEv ci aS aC evPc e.1 = true ∧ checkPcTagFifo ci e.1 (evToTag e.2) = true := by
  unfold checkPcCombined checkPcMemAndEv checkPcTagFifo
  dsimp only
  cases h : ci.decodeAt e.1.toNat with
  | none => simp
  | some _ =>
    simp only [Bool.and_eq_true]
    intro ⟨h1, ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
    exact ⟨⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩, h6, h7⟩

private theorem c0RefAll_combined :
    ∀ e ∈ c0RefAll,
      (checkPcCombined c0Img true true 0x0b70 e &&
       (e.1 != 0x0b70#32 || evToTag e.2 == .setEv 0)) = true :=
  c0RefAll_of_all
    (fun e => checkPcCombined c0Img true true 0x0b70 e &&
      (e.1 != 0x0b70#32 || evToTag e.2 == .setEv 0))
    (by decide +kernel) (by decide +kernel)
    (c0LadderRoundEvs_all (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (fun i => c0RefSgFull_all (by decide +kernel) (19 - i.val))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem c1RefAll_combined :
    ∀ e ∈ c1RefAll, checkPcCombined c1Img false false 0 e = true :=
  c1RefAll_of_all (checkPcCombined c1Img false false 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

private theorem c2RefAll_combined :
    ∀ e ∈ c2RefAll, checkPcCombined c2Img true false 0x0c12 e = true :=
  c2RefAll_of_all (checkPcCombined c2Img true false 0x0c12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem c0RefAll_pcs_ok :
    ∀ e ∈ c0RefAll, checkPcMemAndEv c0Img true true 0x0b70 e.1 = true := fun e he =>
  (checkPcCombined_iff _ _ _ _ e (Bool.and_eq_true _ _ |>.mp (c0RefAll_combined e he)).1).1

theorem c1RefAll_pcs_ok :
    ∀ e ∈ c1RefAll, checkPcMemAndEv c1Img false false 0 e.1 = true := fun e he =>
  (checkPcCombined_iff _ _ _ _ e (c1RefAll_combined e he)).1

theorem c2RefAll_pcs_ok :
    ∀ e ∈ c2RefAll, checkPcMemAndEv c2Img true false 0x0c12 e.1 = true := fun e he =>
  (checkPcCombined_iff _ _ _ _ e (c2RefAll_combined e he)).1

theorem c0RefAll_0b70_is_setEv0 :
    ∀ e ∈ c0RefAll, e.1 = 0x0b70#32 → evToTag e.2 = .setEv 0 := fun e he hpc => by
  have h := (Bool.and_eq_true _ _ |>.mp (c0RefAll_combined e he)).2
  simpa [hpc] using h

theorem c2RefStart_no_0c12 : ∀ e ∈ c2RefStart, e.1 ≠ 0x0c12#32 := fun e he => by
  simpa using List.all_eq_true.mp
    (by decide +kernel : c2RefStart.all (fun e => e.1 != 0x0c12#32) = true) e he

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
  have hdec := hNat ▸ decode_of_pcInText (cid := cid) hload hin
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
  have hdec := hNat ▸ decode_of_pcInText (cid := cid) hload hin
  unfold isNonMemNoEvAt at hchk
  cases hd : ci.decodeAt pcNat with
  | none => simp [hd] at hchk
  | some d =>
    simp only [hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    refine ⟨fun ⟨_, _, hw⟩ => ?_, fun ⟨_, _, hw⟩ => ?_, fun f =>
      ⟨fun ⟨_, _, hw⟩ => ?_, fun ⟨_, _, _, hr⟩ => ?_⟩⟩
    · simp only [hnp] at hw
      rw [hpc, hdec, hd] at hw
      simp [hchk.1.2] at hw
    · simp only [hnp] at hw
      rw [hpc, hdec, hd] at hw
      simp [hchk.1.2] at hw
    · simp only [hnp] at hw
      rw [hpc, hdec, hd] at hw
      simp [hchk.1.2] at hw
    · change (match bioDecode _ _ with
        | some d => (bioFifoRdMask d).getLsbD f.val = true
        | none => False) at hr
      rw [hpc, hdec, hd] at hr
      simp [hchk.2] at hr

theorem c1Park_memAddr_none {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    (hload : c1Img.Loaded (sh.imems.get 1)) (hpc : c.pc = 0x0f58#32) :
    bioStepMemAddr? 1 c sh env = none :=
  park_memAddr_none (pc := 0x0f58#32) (pcNat :=
    0x0f58) rfl (by decide +kernel) (by decide +kernel) hload hpc

theorem c2Park_memAddr_none {c : BioCoreState} {sh : BioSharedState} {env : BioCoreEnv}
    (hload : c2Img.Loaded (sh.imems.get 2)) (hpc : c.pc = 0x0e24#32) :
    bioStepMemAddr? 2 c sh env = none :=
  park_memAddr_none (pc := 0x0e24#32) (pcNat :=
    0x0e24) rfl (by decide +kernel) (by decide +kernel) hload hpc

theorem c1Park_no_ev_fifo {s : BioSystem}
    (hload : c1Img.Loaded (s.shared.imems.get 1))
    (hnp : (s.cores.get 1).pendingWb = none) (hpc : (s.cores.get 1).pc = 0x0f58#32) :
    ¬ CoreWritesEvSet 1 s ∧ ¬ CoreWritesEvClr 1 s ∧
    (∀ f, ¬ CoreWritesFifo 1 f s ∧ ¬ CoreReadsFifo 1 f s) :=
  park_no_ev_fifo (pc := 0x0f58#32) (pcNat :=
    0x0f58) rfl (by decide +kernel) (by decide +kernel) hload hnp hpc

theorem c2Park_no_ev_fifo {s : BioSystem}
    (hload : c2Img.Loaded (s.shared.imems.get 2))
    (hnp : (s.cores.get 2).pendingWb = none) (hpc : (s.cores.get 2).pc = 0x0e24#32) :
    ¬ CoreWritesEvSet 2 s ∧ ¬ CoreWritesEvClr 2 s ∧
    (∀ f, ¬ CoreWritesFifo 2 f s ∧ ¬ CoreReadsFifo 2 f s) :=
  park_no_ev_fifo (pc := 0x0e24#32) (pcNat :=
    0x0e24) rfl (by decide +kernel) (by decide +kernel) hload hnp hpc

theorem c0RefAll_fifo_tag_ok :
    ∀ e ∈ c0RefAll, checkPcTagFifo c0Img e.1 (evToTag e.2) = true := fun e he =>
  (checkPcCombined_iff _ _ _ _ e (Bool.and_eq_true _ _ |>.mp (c0RefAll_combined e he)).1).2

theorem c1RefAll_fifo_tag_ok :
    ∀ e ∈ c1RefAll, checkPcTagFifo c1Img e.1 (evToTag e.2) = true := fun e he =>
  (checkPcCombined_iff _ _ _ _ e (c1RefAll_combined e he)).2

theorem c2RefAll_fifo_tag_ok :
    ∀ e ∈ c2RefAll, checkPcTagFifo c2Img e.1 (evToTag e.2) = true := fun e he =>
  (checkPcCombined_iff _ _ _ _ e (c2RefAll_combined e he)).2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
