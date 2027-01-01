/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Step
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Layer-B Clean BIO ISA View & Layer-A Equivalence (`BioIsa.Clean`)

Provides a lightweight, errata-free single-instruction view `stepCoreCleanOp` parameterized
directly by `op : Kraken.RISCV.Operation` and byte length `sz` (with zero duplicated state,
memory, or system definitions), and proves:
1. **3-tier hierarchy:** `isPureRv32eBioInstr ⟹ bioWellFormedInstr ⟹ bioRefinableInstr`.
2. **RV32C port agreement:** `rvcDecodedRs_agrees_with_expandRvc_used_operands` linking
   `rvcDecodedRs` (`picorv32.v:948-1088`) to `Kraken.RISCV.decode16 .RV32`.
3. **Datapath totality:** `execBioDatapathOp_isSome_of_supported` and
   `execBioDatapath_isSome_of_bioDecode` showing `execBioDatapath` never fails closed on
   any instruction accepted by `bioDecode`.
4. **Layer A = Layer B:** `stepCore_eq_clean_of_wellFormed`, proving `stepCore` equals
   `stepCoreCleanOp` on every instruction satisfying `bioWellFormedInstr`.
5. **Clean BIO idiom theorems:** push/pop FIFO, quantum wait/release, GPIO/dir writes,
   event wait/poll, and `{core_id, clk_count}` read.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (extract_append_ge extract_append_lt)

/-! ## 1. Layer-B Clean Single-Instruction Semantics (`stepCoreCleanOp`) -/

/-- Build a temporary `Kraken.RISCV.RegFile 32` using strictly the architectural source
registers `opSrcRegs op` (zero phantom-register fields). -/
@[expose] def archEvalRegs (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (op : Operation) : RegFile 32 :=
  let (s1, s2) := opSrcRegs op
  let base := core.regs.toRegFile
  let r1 := match s1 with
    | some r => if r.toNat ≥ 16 then base.set r (readBioReg cid core shared env r) else base
    | none   => base
  match s2 with
  | some r => if r.toNat ≥ 16 then r1.set r (readBioReg cid core shared env r) else r1
  | none   => r1

/-- Clean Layer-B read-phase blocking check using strictly architectural operands
(no phantom `quanta_rd`, no E3 clobber, no phantom `LUI`/`AUIPC`/`FENCE` reads). -/
@[expose] def checkArchReadBlock (core : BioCoreState) (shared : BioSharedState)
    (op : Operation) : Option BlockReason :=
  match firstEmptyFifo shared (archFifoRdMask op) with
  | some fid => some (.fifoEmpty fid)
  | none =>
    if archEventRd op && core.eventMask != 0#32 &&
        (core.eventMask &&& shared.aggregatedEvents) == 0#32 then
      some .event
    else
      none

/-- Clean Layer-B single-instruction step on a decoded `op : Kraken.RISCV.Operation` of
byte length `sz` (assuming `!core.trapped`, `core.pendingWb = none`, and errata-free
`bioWellFormedInstr`). Shares `BioCoreState`, `BioSharedState`, `execBioDatapathOp`, and
`applyDeviceWrite` with Layer A (`stepCore`) — zero duplicated semantics. -/
@[expose] def stepCoreCleanOp (cid : CoreId) (core : BioCoreState) (shared : BioSharedState)
    (env : BioCoreEnv) (op : Operation) (sz : Nat) :
    BioCoreState × BioSharedState × StepStatus :=
  let pc32 := core.pc &&& ~~~1#32
  match checkArchReadBlock core shared op with
  | some reason => (core, shared, .blocked reason)
  | none =>
    let evalRegs := archEvalRegs cid core shared env op
    let sharedAfterRead := popMaskedFifos shared (archFifoRdMask op)
    let rd? := opArchRd op
    match execBioDatapathOp cid sharedAfterRead evalRegs pc32 op sz rd? with
    | none => ({ core with trapped := true }, shared, .trapped)
    | some (nextPc, wbVal?, sharedAfterMem) =>
      match rd?, wbVal? with
      | some rd, some wdata =>
        match checkWriteBlock sharedAfterMem env rd with
        | none =>
          let (core1, shared1) := applyDeviceWrite core sharedAfterMem rd wdata
          ({ core1 with pc := nextPc }, shared1, .stepped)
        | some reason =>
          if archHasSideEffectOrVolatileRead op then
            let core1 := { core with pendingWb := some { rd, wdata, nextPc } }
            (core1, sharedAfterMem, .blockedWriteback reason)
          else
            (core, shared, .blocked reason)
      | _, _ =>
        ({ core with pc := nextPc }, sharedAfterMem, .stepped)

/-! ## 2. 3-Tier Well-Formedness Hierarchy -/

theorem bioWellFormedInstr_implies_refinable {d : DecodedBioInstr}
    (h : bioWellFormedInstr d = true) : bioRefinableInstr d = true := by
  unfold bioWellFormedInstr at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem isPureRv32eBioInstr_implies_wellFormed {d : DecodedBioInstr}
    (h : isPureRv32eBioInstr d = true) : bioWellFormedInstr d = true := by
  unfold isPureRv32eBioInstr at h
  exact ((Bool.and_eq_true _ _).mp h).1

theorem isPureRv32eBioInstr_implies_refinable {d : DecodedBioInstr}
    (h : isPureRv32eBioInstr d = true) : bioRefinableInstr d = true :=
  bioWellFormedInstr_implies_refinable (isPureRv32eBioInstr_implies_wellFormed h)

/-! ## 3. Structural Decoder Port-Agreement Lemmas (Bomb-Free) -/

private theorem ite_elim {p : Prop} [d : Decidable p] {α : Type} {t e x : α} {R : Prop}
    (h : (if p then t else e) = x) (ht : p → t = x → R) (he : ¬ p → e = x → R) : R := by
  cases d with | isTrue hp => exact ht hp h | isFalse hn => exact he hn h

private theorem extract_append_lo {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' 0 n = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem extract_append_hi {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' n m = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(n + i < n) := Nat.not_lt.mpr (Nat.le_add_right n i)
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append, hge, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRs1_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encR f7 rs2 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encR
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs2_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs2 (encR f7 rs2 rs1 f3 rd op) = rs2 := by
  unfold rvRs2 encR; rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvOpcode_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encI imm12 rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRs1_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encI imm12 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encI; rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvOpcode_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvOpcode (encS imm12 rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRs1_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs1 (encS imm12 rs2 rs1 f3 op) = rs1 := by
  unfold rvRs1 encS
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs2_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs2 (encS imm12 rs2 rs1 f3 op) = rs2 := by
  unfold rvRs2 encS; rw [extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvOpcode_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm13 rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvRs1_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs1 (encB imm13 rs2 rs1 f3) = rs1 := by
  unfold rvRs1 encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvRs2_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs2 (encB imm13 rs2 rs1 f3) = rs2 := by
  unfold rvRs2 encB
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_hi]

private theorem rvOpcode_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm20 rd op) = op := by
  unfold rvOpcode encU; rw [extract_append_lt _ _ (by decide), extract_append_lo]

private theorem rvOpcode_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm21 rd) = opJal := by
  unfold rvOpcode encJ
  rw [extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide),
    extract_append_lt _ _ (by decide), extract_append_lt _ _ (by decide), extract_append_lo]

/-- Architectural operand agreement predicate for `DecodedBioInstr`: every source register
consumed by `opSrcRegs op` matches `r1`/`r2` with `ren1`/`ren2` asserted, and unused
`ren2` is `false` (except on `FENCE`). -/
@[expose] def portsMatchArchSrc (op : Operation) (r1 r2 : Reg) (ren1 ren2 : Bool) : Prop :=
  (∀ s1, (opSrcRegs op).1 = some s1 → r1 = s1 ∧ ren1 = true) ∧
  (∀ s2, (opSrcRegs op).2 = some s2 → r2 = s2 ∧ ren2 = true) ∧
  ((opSrcRegs op).2 = none → !isFenceOp op = true → ren2 = false)

private theorem ports_of_twoSrc {op : Operation} {r1 r2 : Reg}
    (hs : opSrcRegs op = (some r1, some r2))
    (hj : isJalOp op = false) (hr2 : opRen2 op = true) :
    portsMatchArchSrc op r1 r2 (!isJalOp op) (opRen2 op) := by
  refine ⟨fun s1 h => ?_, fun s2 h => ?_, fun h _ => ?_⟩
  · rw [hs] at h; cases h; exact ⟨rfl, by rw [hj]; rfl⟩
  · rw [hs] at h; cases h; exact ⟨rfl, hr2⟩
  · rw [hs] at h; cases h

private theorem ports_of_oneSrc {op : Operation} {r1 r2 : Reg}
    (hs : opSrcRegs op = (some r1, none))
    (hj : isJalOp op = false) (hr2 : opRen2 op = false) :
    portsMatchArchSrc op r1 r2 (!isJalOp op) (opRen2 op) := by
  refine ⟨fun s1 h => ?_, fun s2 h => ?_, fun _ _ => hr2⟩
  · rw [hs] at h; cases h; exact ⟨rfl, by rw [hj]; rfl⟩
  · rw [hs] at h; cases h

/-- Shift-amount bound satisfied by every instruction decoded by `decode32`/`decode16`. -/
@[expose] def shiftValid (op : Operation) : Prop :=
  match op with
  | .SLLI _ _ sh | .SRLI _ _ sh | .SRAI _ _ sh => sh < 32
  | _ => True

private theorem decodeBranch_ports {w : BitVec 32} {ins : Instr}
    (h : decodeBranch w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ !isFenceOp ins.op = true ∧ shiftValid ins.op := by
  unfold decodeBranch at h; dsimp only at h
  repeat (refine ite_elim h (fun _ h => by
    cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl, trivial⟩) ?_; intro _ h)
  cases h

private theorem decodeLoad_ports {w : BitVec 32} {ins : Instr}
    (h : decodeLoad .RV32 w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧
    (opSrcRegs ins.op).2 = none ∧ !isFenceOp ins.op = true ∧ shiftValid ins.op := by
  unfold decodeLoad at h; dsimp only at h
  repeat (refine ite_elim h (fun _ h => by
    first | (cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩)
          | cases h) ?_; intro _ h)
  cases h

private theorem decodeStore_ports {w : BitVec 32} {ins : Instr}
    (h : decodeStore .RV32 w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ !isFenceOp ins.op = true ∧ shiftValid ins.op := by
  unfold decodeStore at h; dsimp only at h
  repeat (refine ite_elim h (fun _ h => by
    first | (cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl, trivial⟩)
          | cases h) ?_; intro _ h)
  cases h

private theorem decodeOpImm_ports {w : BitVec 32} {ins : Instr}
    (h : decodeOpImm .RV32 w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧
    (opSrcRegs ins.op).2 = none ∧ !isFenceOp ins.op = true ∧ shiftValid ins.op := by
  unfold decodeOpImm at h; dsimp only at h
  repeat (refine ite_elim h (fun _ h => by
    cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩) ?_; intro _ h)
  refine ite_elim h (fun _ h => ite_elim h
      (fun _ h => by cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, BitVec.isLt _⟩)
      (fun _ h => by cases h))
    (fun _ h => ite_elim h (fun _ h => ite_elim h
      (fun _ h => by cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, BitVec.isLt _⟩)
      (fun _ h => ite_elim h
        (fun _ h => by cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, BitVec.isLt _⟩)
        (fun _ h => by cases h))) (fun _ h => by cases h))

private theorem decodeOpReg_ports {w : BitVec 32} {ins : Instr}
    (h : decodeOpReg w = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ !isFenceOp ins.op = true ∧ shiftValid ins.op := by
  unfold decodeOpReg at h; dsimp only at h
  refine ite_elim h (fun _ h => ?_) (fun _ h => ite_elim h (fun _ h => ?_)
    (fun _ h => ite_elim h (fun _ h => ?_) (fun _ h => by cases h)))
  · repeat (refine ite_elim h (fun _ h => by
      cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl, trivial⟩) ?_; intro _ h)
    cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl, trivial⟩
  · repeat (refine ite_elim h (fun _ h => by
      cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl, trivial⟩) ?_; intro _ h)
    cases h
  · repeat (refine ite_elim h (fun _ h => by
      cases h
      first | exact ⟨ports_of_twoSrc rfl rfl rfl, rfl, trivial⟩ | cases hsup) ?_; intro _ h)
    cases h; cases hsup

private theorem decodeMiscMem_ports {w : BitVec 32} {ins : Instr}
    (h : decodeMiscMem w = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ shiftValid ins.op := by
  unfold decodeMiscMem at h; dsimp only at h
  refine ite_elim h (fun _ h => by
      cases h
      exact ⟨⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs),
        fun _ hnf => nomatch hnf⟩, trivial⟩)
    (fun _ h => ite_elim h (fun _ h => by cases h; cases hsup)
    (fun _ h => ite_elim h (fun _ h => by cases h; cases hsup) (fun _ h => by cases h)))

private theorem decodeAmo_unsupported {w : BitVec 32} {ins : Instr}
    (h : decodeAmo w = some ins) (hsup : isBioSupportedOp ins.op = true) : False := by
  unfold decodeAmo at h; dsimp only at h
  refine ite_elim h (fun _ h => ?_) (fun _ h => by cases h)
  refine ite_elim h (fun _ h => ite_elim h (fun _ h => by cases h; cases hsup)
      (fun _ h => by cases h))
    (fun _ h => ?_)
  repeat (refine ite_elim h (fun _ h => (by cases h; cases hsup)) (fun _ h => ?_))
  cases h

private theorem decodeSystem_unsupported {w : BitVec 32} {ins : Instr}
    (h : decodeSystem w = some ins) (hsup : isBioSupportedOp ins.op = true) : False := by
  unfold decodeSystem at h; dsimp only at h
  refine ite_elim h (fun _ h => ?_) (fun _ h => ?_)
  · repeat (refine ite_elim h (fun _ h => (by cases h; cases hsup)) (fun _ h => ?_))
    cases h
  · repeat (refine ite_elim h (fun _ h => (by cases h; cases hsup)) (fun _ h => ?_))
    cases h

private theorem decode32_portsMatchArchSrc (word : BitVec 32) (ins : Instr)
    (hdec : decode32 .RV32 word = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 word)) (Reg.ofBitVec5 (rvRs2 word))
      (!isJalOp ins.op) (opRen2 ins.op) ∧
    (rvOpcode word ≠ opMiscMem → !isFenceOp ins.op = true) ∧
    shiftValid ins.op := by
  unfold decode32 at hdec; dsimp only at hdec
  refine ite_elim hdec (fun _ h => by
      cases h; exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl⟩,
        fun _ => rfl, trivial⟩)
    (fun _ hdec => ite_elim hdec (fun _ h => by
      cases h; exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl⟩,
        fun _ => rfl, trivial⟩)
    (fun _ hdec => ite_elim hdec (fun _ h => by
      cases h; exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl⟩,
        fun _ => rfl, trivial⟩)
    (fun _ hdec => ite_elim hdec (fun _ h => ite_elim h
      (fun _ h => by cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, fun _ => rfl, trivial⟩)
      (fun _ h => by cases h))
    (fun _ hdec => ite_elim hdec (fun _ h =>
      let ⟨hp, hnf, hsh⟩ := decodeBranch_ports h; ⟨hp, fun _ => hnf, hsh⟩)
    (fun _ hdec => ite_elim hdec (fun _ h =>
      let ⟨hp, _, hnf, hsh⟩ := decodeLoad_ports h; ⟨hp, fun _ => hnf, hsh⟩)
    (fun _ hdec => ite_elim hdec (fun _ h =>
      let ⟨hp, hnf, hsh⟩ := decodeStore_ports h; ⟨hp, fun _ => hnf, hsh⟩)
    (fun _ hdec => ite_elim hdec (fun _ h =>
      let ⟨hp, _, hnf, hsh⟩ := decodeOpImm_ports h; ⟨hp, fun _ => hnf, hsh⟩)
    (fun _ hdec => ite_elim hdec (fun _ h => by cases h)
    (fun _ hdec => ite_elim hdec (fun _ h =>
      let ⟨hp, hnf, hsh⟩ := decodeOpReg_ports h hsup; ⟨hp, fun _ => hnf, hsh⟩)
    (fun _ hdec => ite_elim hdec (fun _ h => by cases h)
    (fun _ hdec => ite_elim hdec (fun hMM h =>
      let ⟨hp, hsh⟩ := decodeMiscMem_ports h hsup
      ⟨hp, fun hne => absurd (beq_iff_eq.mp hMM) hne, hsh⟩)
    (fun _ hdec => ite_elim hdec (fun _ h => (decodeAmo_unsupported h hsup).elim)
    (fun _ hdec => ite_elim hdec (fun _ h => (decodeSystem_unsupported h hsup).elim)
    (fun _ h => by cases h))))))))))))))

private theorem rvc_ports_of_encI {i : BitVec 12} {r : BitVec 5} {f : BitVec 3} {d : BitVec 5}
    {o : BitVec 7} {r1 r2 : Reg} {ins : Instr}
    (ho : o = opImm ∨ o = opLoad ∨ o = opJalr) (hr1 : r1 = Reg.ofBitVec5 r)
    (hd : decode32 .RV32 (encI i r f d o) = some ins)
    (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  have ⟨hpm, _, _⟩ := decode32_portsMatchArchSrc (encI i r f d o) ins hd hsup
  rw [rvRs1_encI] at hpm
  have hno2 : (opSrcRegs ins.op).2 = none := by
    unfold decode32 at hd; dsimp only at hd; rw [rvOpcode_encI] at hd
    rcases ho with rfl | rfl | rfl
    · change decodeOpImm .RV32 (encI i r f d opImm) = some ins at hd
      exact (decodeOpImm_ports hd).2.1
    · change decodeLoad .RV32 (encI i r f d opLoad) = some ins at hd
      exact (decodeLoad_ports hd).2.1
    · change (if (rvFunct3 (encI i r f d opJalr) == 0#3) = true then _ else none) = some ins at hd
      exact ite_elim hd (fun _ h => by cases h; rfl) (fun _ h => by cases h)
  refine ⟨fun s1 hs1 => hr1 ▸ hpm.1 s1 hs1, fun s2 hs2 => ?_, hpm.2.2⟩
  rw [hno2] at hs2; cases hs2

private theorem rvc_ports_of_encJ {imm21 : BitVec 21} {rd : BitVec 5} {r1 r2 : Reg} {ins : Instr}
    (hd : decode32 .RV32 (encJ imm21 rd) = some ins) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  unfold decode32 at hd; dsimp only at hd; rw [rvOpcode_encJ] at hd
  change some ⟨.JAL _ _⟩ = some ins at hd; cases hd
  exact ⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs), fun _ _ => rfl⟩

private theorem rvc_ports_of_encU_lui {imm20 : BitVec 20} {rd : BitVec 5}
    {r1 r2 : Reg} {ins : Instr}
    (hd : decode32 .RV32 (encU imm20 rd opLui) = some ins) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  unfold decode32 at hd; dsimp only at hd; rw [rvOpcode_encU] at hd
  change some ⟨.LUI _ _⟩ = some ins at hd; cases hd
  exact ⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs), fun _ _ => rfl⟩

private theorem rvc_ports_of_twoSrc_word {w : BitVec 32} {r1 r2 : Reg} {ins : Instr}
    (hr1 : r1 = Reg.ofBitVec5 (rvRs1 w)) (hr2 : r2 = Reg.ofBitVec5 (rvRs2 w))
    (hd : decode32 .RV32 w = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  have ⟨hpm, _, _⟩ := decode32_portsMatchArchSrc w ins hd hsup
  rw [hr1, hr2]; exact hpm

private theorem bv16_b12_ne0 (c : BitVec 16) : (c.extractLsb' 12 1 != 0#1) = c.getLsbD 12 := by
  have h0 : (c.extractLsb' 12 1).getLsbD 0 = c.getLsbD 12 := by simp
  cases hbit : c.getLsbD 12 <;> rw [hbit] at h0
  · have hz : c.extractLsb' 12 1 = 0#1 := BitVec.eq_of_getLsbD_eq fun k hk => by
      cases Nat.lt_one_iff.mp hk; simpa using h0
    rw [hz]; rfl
  · have ho : c.extractLsb' 12 1 = 1#1 := BitVec.eq_of_getLsbD_eq fun k hk => by
      cases Nat.lt_one_iff.mp hk; simpa using h0
    rw [ho]; rfl

private theorem rvc_ite_pair {p : Prop} [d : Decidable p] {t1 e1 : BitVec 32} {t2 e2 : Reg × Reg}
    {ins : Instr} (h : decode32 .RV32 (if p then t1 else e1) = some ins)
    (ht : p → decode32 .RV32 t1 = some ins →
      portsMatchArchSrc ins.op t2.1 t2.2 (!isJalOp ins.op) (opRen2 ins.op))
    (he : ¬ p → decode32 .RV32 e1 = some ins →
      portsMatchArchSrc ins.op e2.1 e2.2 (!isJalOp ins.op) (opRen2 ins.op)) :
    portsMatchArchSrc ins.op (if p then t2 else e2).1 (if p then t2 else e2).2
      (!isJalOp ins.op) (opRen2 ins.op) := by
  cases d with | isTrue hp => exact ht hp h | isFalse hn => exact he hn h

private theorem rvc_ite_elim {p : Prop} [d : Decidable p] {t e : BitVec 32} {ins : Instr} {R : Prop}
    (h : decode32 .RV32 (if p then t else e) = some ins)
    (ht : p → decode32 .RV32 t = some ins → R)
    (he : ¬ p → decode32 .RV32 e = some ins → R) : R := by
  cases d with | isTrue hp => exact ht hp h | isFalse hn => exact he hn h

/-- **RV32C Port Agreement Theorem (`rvcDecodedRs_agrees_with_expandRvc_used_operands`):**
For every legal BIO-supported 16-bit compressed instruction `c`, `rvcDecodedRs c` agrees
exact-for-exact with `Kraken.RISCV.decode16 .RV32 c` on all consumed architectural
source operands (and sets `opRen2 = false` whenever `rs2` is unused). -/
theorem rvcDecodedRs_agrees_with_expandRvc_used_operands (c : BitVec 16) (ins : Instr)
    (hdec : decode16 .RV32 c = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (rvcDecodedRs c).1 (rvcDecodedRs c).2
      (!isJalOp ins.op) (opRen2 ins.op) := by
  unfold decode16 expandRvc at hdec; dsimp only at hdec
  cases hleg : rvcLegal c with
  | false => rw [hleg] at hdec; cases hdec
  | true =>
    rw [hleg] at hdec
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind] at hdec
    change decode32 .RV32 _ = some ins at hdec
    unfold rvcDecodedRs; dsimp only at hdec ⊢
    refine rvc_ite_pair hdec
      (fun _ hdec =>
        rvc_ite_pair hdec (fun _ h => rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
        (fun _ hdec => rvc_ite_pair hdec
          (fun _ h => rvc_ports_of_encI (Or.inr (Or.inl rfl)) rfl h hsup)
          (fun _ h => rvc_ports_of_twoSrc_word (by rw [rvRs1_encS]) (by rw [rvRs2_encS]) h hsup)))
      (fun hop0 hdec => rvc_ite_pair hdec
        (fun _ hdec =>
          rvc_ite_pair hdec (fun _ h => rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
          (fun _ hdec => rvc_ite_pair hdec (fun _ h => rvc_ports_of_encJ h)
          (fun _ hdec => rvc_ite_pair hdec (fun _ h => rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
          (fun _ hdec => rvc_ite_pair hdec
            (fun _ hdec => rvc_ite_pair hdec
              (fun _ h => rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
              (fun _ h => rvc_ports_of_encU_lui h))
          (fun _ hdec => rvc_ite_pair hdec
            (fun _ hdec =>
              rvc_ite_elim hdec (fun hs0 h => by
                rw [ite_eq_left (by rw [hs0]; rfl)]
                exact rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
              (fun hs0 hdec => rvc_ite_elim hdec (fun hs1 h => by
                rw [ite_eq_left (by rw [hs1]; exact Bool.or_true _)]
                exact rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
              (fun hs1 hdec => by
                have h01 : ¬ (c.extractLsb' 10 2 == 0#2 || c.extractLsb' 10 2 == 1#2) = true := by
                  rw [Bool.eq_false_iff.mpr hs0, Bool.eq_false_iff.mpr hs1]
                  exact Bool.false_ne_true
                rw [ite_eq_right h01]
                exact rvc_ite_pair hdec
                  (fun _ h => rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
                  (fun _ h => rvc_ports_of_twoSrc_word (by rw [rvRs1_encR])
                    (by rw [rvRs2_encR]) h hsup))))
          (fun _ hdec => rvc_ite_pair hdec (fun _ h => rvc_ports_of_encJ h)
          (fun _ h => rvc_ports_of_twoSrc_word (by rw [rvRs1_encB])
            (by rw [rvRs2_encB]; rfl) h hsup)))))))
        (fun hop1 hdec => rvc_ite_elim hdec
          (fun _ hdec =>
            rvc_ite_pair hdec (fun _ h => rvc_ports_of_encI (Or.inl rfl) rfl h hsup)
            (fun _ hdec => rvc_ite_pair hdec
              (fun _ h => rvc_ports_of_encI (Or.inr (Or.inl rfl)) rfl h hsup)
            (fun _ hdec => rvc_ite_pair hdec
              (fun _ hdec => rvc_ite_pair hdec
                (fun _ hdec => rvc_ite_elim hdec
                  (fun _ hdec => rvc_ite_elim hdec
                    (fun _ h => rvc_ports_of_encI (Or.inr (Or.inr rfl)) rfl h hsup)
                    (fun _ h => by
                      have heb : decode32 .RV32 0x00100073#32 = some ⟨.EBREAK⟩ := rfl
                      rw [heb] at h; cases h; cases hsup))
                  (fun _ h => rvc_ports_of_encI (Or.inr (Or.inr rfl)) rfl h hsup))
                (fun _ hdec => by
                  rw [bv16_b12_ne0] at hdec
                  cases h12 : c.getLsbD 12 <;> rw [h12] at hdec <;>
                    simp only [↓reduceIte, Bool.false_eq_true] at hdec ⊢
                  · exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encR]; rfl)
                      (by rw [rvRs2_encR]) hdec hsup
                  · exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encR])
                      (by rw [rvRs2_encR]) hdec hsup))
              (fun _ h => rvc_ports_of_twoSrc_word (by rw [rvRs1_encS]; rfl)
                (by rw [rvRs2_encS]) h hsup))))
          (fun hop2 _ => by
            unfold rvcLegal at hleg; dsimp only at hleg
            rw [ite_eq_right hop0, ite_eq_right hop1, ite_eq_right hop2] at hleg; cases hleg)))

private theorem bioDestReg_eq_opArchRd (op : Operation) (r : Reg) (hnf : ¬ isFenceOp op = true) :
    bioDestReg op r = opArchRd op := by
  cases op with | FENCE _ _ => exact absurd rfl hnf | _ => rfl

private theorem opArchRd_none_of_fence (op : Operation) (hf : isFenceOp op = true) :
    opArchRd op = none := by
  cases op with | FENCE _ _ => rfl | _ => cases hf

/-- Every instruction returned by `bioDecode` satisfies `isBioSupportedOp`, `portsMatchArchSrc`,
`d.size = 2 ∨ d.size = 4`, `¬isFenceOp → d.rd = opArchRd`, and `shiftValid`. -/
theorem bioDecode_spec {lo16 : BitVec 16} {full32 : BitVec 32} {d : DecodedBioInstr}
    (hdec : bioDecode lo16 full32 = some d) :
    isBioSupportedOp d.instr.op = true ∧
    portsMatchArchSrc d.instr.op d.raddr1 d.raddr2 d.ren1 d.ren2 ∧
    (d.size = 2 ∨ d.size = 4) ∧
    (¬isFenceOp d.instr.op → d.rd = opArchRd d.instr.op) ∧
    shiftValid d.instr.op := by
  unfold bioDecode at hdec
  refine ite_elim hdec (fun _ hdec => ?_) (fun _ hdec => ?_)
  · cases hd : decode32 .RV32 full32 with
    | none => rw [hd] at hdec; cases hdec
    | some ins =>
      rw [hd] at hdec; dsimp only at hdec
      refine ite_elim hdec (fun _ h => by cases h) fun hnsup hdec => ?_
      have hsup : isBioSupportedOp ins.op = true := by
        cases h : isBioSupportedOp ins.op
        · rw [h] at hnsup; exact absurd rfl hnsup
        · rfl
      cases hdec; have ⟨hpm, _, hsh⟩ := decode32_portsMatchArchSrc full32 ins hd hsup
      exact ⟨hsup, hpm, Or.inr rfl, bioDestReg_eq_opArchRd ins.op _, hsh⟩
  · cases hd : decode16 .RV32 lo16 with
    | none => rw [hd] at hdec; cases hdec
    | some ins =>
      rw [hd] at hdec; dsimp only at hdec
      refine ite_elim hdec (fun _ h => by cases h) fun hnsup hdec => ?_
      have hsup : isBioSupportedOp ins.op = true := by
        cases h : isBioSupportedOp ins.op
        · rw [h] at hnsup; exact absurd rfl hnsup
        · rfl
      cases hdec
      have hsh : shiftValid ins.op := by
        unfold decode16 at hd; cases hex : expandRvc .RV32 lo16 with
        | none => rw [hex] at hd; cases hd
        | some w => rw [hex] at hd; exact (decode32_portsMatchArchSrc w ins hd hsup).2.2
      exact ⟨hsup, rvcDecodedRs_agrees_with_expandRvc_used_operands lo16 ins hd hsup,
        Or.inl rfl, bioDestReg_eq_opArchRd ins.op _, hsh⟩

/-! ## 4. Datapath Totality (`execBioDatapathOp_isSome_of_supported`) -/

private theorem mem_loadInt_empty (addr : BitVec 32) (mw : MemWidth) :
    _root_.Mem.loadInt (∅ : _root_.Mem 32) addr mw.bytes = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases mw <;> simp [List.range, List.range.loop]

private theorem evalBioEffects_require_access {cid : CoreId} {shared : BioSharedState}
    {addr : BitVec 32} {mw : MemWidth} {k : Unit → Kraken.RISCV.Effects 32} :
    evalBioEffects cid shared (Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 mw.bytes) k) = evalBioEffects cid shared (k ()) ∧
    evalBioEffects cid shared (Kraken.require_access .require_write_access addr
        (BitVec.ofNat 32 mw.bytes) k) = evalBioEffects cid shared (k ()) := by
  unfold Kraken.require_access; dsimp only
  by_cases hw : (addr.toFin.castSucc : Nat) + (BitVec.ofNat 32 mw.bytes).toNat ≤ 2 ^ 32
  · simp only [hw, ↓reduceDIte]; exact ⟨rfl, rfl⟩
  · simp only [hw, ↓reduceDIte]; exact ⟨rfl, rfl⟩

private theorem evalBioEffects_load_aligned {cid : CoreId} {shared : BioSharedState}
    {s : Kraken.RISCV.MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32}
    (hdmem : s.dmem = ∅) (hal : isAligned mw addr = true)
    (hret : ∀ v, (evalBioEffects cid shared (ret v { s with dmem := ∅ })).isSome = true) :
    (evalBioEffects cid shared (s.load addr mw ret)).isSome = true := by
  unfold MachineData.load
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdmem]
  rw [evalBioEffects_require_access.1, mem_loadInt_empty]; exact hret _

private theorem evalBioEffects_store_aligned {cid : CoreId} {shared : BioSharedState}
    {s : Kraken.RISCV.MachineData 32} {addr : BitVec 32} {mw : MemWidth} {v : mw.type}
    {ret : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32}
    (hdmem : s.dmem = ∅) (hal : isAligned mw addr = true)
    (hret : ∀ sh', (evalBioEffects cid sh' (ret { s with dmem := ∅ })).isSome = true) :
    (evalBioEffects cid shared (s.store addr v ret)).isSome = true := by
  unfold MachineData.store
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdmem]
  rw [evalBioEffects_require_access.2, mem_loadInt_empty]; exact hret _

private theorem option_isSome_map_of_isSome {α β : Type} {o : Option α} {f : α → β}
    (h : o.isSome = true) : (o.map f).isSome = true := by
  cases o with | none => cases h | some _ => rfl

private theorem isSome_ite_branch {α : Type} (c : Bool) (a b : Option α)
    (ha : a.isSome = true) (hb : b.isSome = true) : (if c then a else b).isSome = true := by
  cases c with | false => exact hb | true => exact ha

private theorem isSome_option_match {α β : Type} (o : Option α) (f : α → β) (g : β) :
    (match o with | some x => some (f x) | none => some g).isSome = true := by
  cases o <;> rfl

/-- **Datapath Totality (`execBioDatapathOp_isSome_of_supported`):**
For every BIO-supported instruction (`shiftValid op`), `execBioDatapathOp` always returns
`some _`. Hence the fail-closed `none` arm in `stepCore` is unreachable. -/
theorem execBioDatapathOp_isSome_of_supported
    (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc32 : BitVec 32) (op : Operation) (sz : Nat) (rd? : Option Reg)
    (hsup : isBioSupportedOp op = true) (hsh : shiftValid op) :
    (execBioDatapathOp cid shared evalRegs pc32 op sz rd?).isSome = true := by
  unfold execBioDatapathOp
  revert hsup hsh
  let em : ∀ {P : Prop}, false = true → P := fun h => Bool.noConfusion h
  cases op with
  | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | FENCE _ _ => intro _ _; rfl
  | BEQ rs1 rs2 _ => intro _ _; dsimp only [Operation.interp]
                     cases (evalRegs.get rs1 == evalRegs.get rs2) <;> rfl
  | BNE rs1 rs2 _ => intro _ _; dsimp only [Operation.interp]
                     cases (evalRegs.get rs1 != evalRegs.get rs2) <;> rfl
  | BLT rs1 rs2 _ | BGE rs1 rs2 _ => intro _ _; dsimp only [Operation.interp]
                                     cases (evalRegs.get rs1).slt (evalRegs.get rs2) <;> rfl
  | BLTU rs1 rs2 _ | BGEU rs1 rs2 _ => intro _ _; dsimp only [Operation.interp]
                                       cases (evalRegs.get rs1).ult (evalRegs.get rs2) <;> rfl
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    intro _ hsh
    have hd : decide (sh < 32) = true := decide_eq_true hsh
    dsimp only [Operation.interp, Config.bits, Xlen.bits]; rw [hd]; rfl
  | LB rd src =>
    intro _ _; letI : Kraken.Labels := ⟨fun _ => none⟩; dsimp only [Operation.interp]
    have hs := evalBioEffects_load_aligned (cid := cid) (shared := shared)
      (s := { regs := evalRegs, dmem := ∅, csrs := {} })
      (addr := src.eval evalRegs ⟨Int64.ofBitVec (pc32.zeroExtend 64),
        Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      (mw := .W8)
      (ret := fun val s' => s'.setReg rd (val.signExtend 32) fun d' =>
        .done ⟨d', Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      rfl rfl (fun _ => rfl)
    cases h : evalBioEffects cid shared _ with | some _ => rfl | none => rw [h] at hs; cases hs
  | LBU rd src =>
    intro _ _; letI : Kraken.Labels := ⟨fun _ => none⟩; dsimp only [Operation.interp]
    have hs := evalBioEffects_load_aligned (cid := cid) (shared := shared)
      (s := { regs := evalRegs, dmem := ∅, csrs := {} })
      (addr := src.eval evalRegs ⟨Int64.ofBitVec (pc32.zeroExtend 64),
        Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      (mw := .W8)
      (ret := fun val s' => s'.setReg rd (val.zeroExtend 32) fun d' =>
        .done ⟨d', Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      rfl rfl (fun _ => rfl)
    cases h : evalBioEffects cid shared _ with | some _ => rfl | none => rw [h] at hs; cases hs
  | LH _ _ | LHU _ _ | LW _ _ =>
    intro _ _; dsimp only [Operation.interp]; cases evalBioEffects cid shared _ <;> rfl
  | SB rs2 dst =>
    intro _ _; letI : Kraken.Labels := ⟨fun _ => none⟩; dsimp only [Operation.interp]
    have hs := evalBioEffects_store_aligned (cid := cid) (shared := shared)
      (s := { regs := evalRegs, dmem := ∅, csrs := {} })
      (addr := dst.eval evalRegs ⟨Int64.ofBitVec (pc32.zeroExtend 64),
        Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      (mw := .W8) (v := (evalRegs.get rs2).setWidth 8)
      (ret := fun d' =>
        .done ⟨d', Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      rfl rfl (fun _ => rfl)
    cases h : evalBioEffects cid shared _ with | some _ => rfl | none => rw [h] at hs; cases hs
  | SH _ _ | SW _ _ =>
    intro _ _; dsimp only [Operation.interp]; cases evalBioEffects cid shared _ <;> rfl
  | _ => intro h; exact em h

theorem execBioDatapath_isSome_of_bioDecode (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d) :
    (execBioDatapath cid shared evalRegs pc32 d).isSome = true :=
  execBioDatapathOp_isSome_of_supported cid shared evalRegs pc32 d.instr.op d.size d.rd
    (bioDecode_spec hdec).1 (bioDecode_spec hdec).2.2.2.2

/-! ## 5. Layer-A = Layer-B Equivalence (`stepCore_eq_clean_of_wellFormed`) -/

private theorem bioQuantaRd_eq_false_of_wf {d : DecodedBioInstr}
    (hwf : bioWellFormedInstr d = true) : bioQuantaRd d = false := by
  have href := bioWellFormedInstr_implies_refinable hwf
  unfold bioRefinableInstr at href
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at href
  exact href.1.1.1.1

private theorem bioRd_eq_opArchRd_of_wf {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d)
    (hwf : bioWellFormedInstr d = true) : d.rd = opArchRd d.instr.op := by
  cases hf : isFenceOp d.instr.op with
  | false => exact (bioDecode_spec hdec).2.2.2.1 (by rw [hf]; exact Bool.false_ne_true)
  | true =>
    have href := bioWellFormedInstr_implies_refinable hwf
    unfold bioRefinableInstr at href
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at href
    have hnone : d.rd.isSome = false := by
      rcases href.1.1.1.2 with h1 | h2
      · rw [hf] at h1; cases h1
      · exact h2
    cases hd : d.rd with
    | some _ => rw [hd] at hnone; cases hnone
    | none => exact (opArchRd_none_of_fence d.instr.op hf).symm

private theorem regToFifo_none_iff_mask_zero (r : Reg) :
    (regToFifo? r).isSome = false ↔ fifoMaskOfReg r = 0#4 := by
  cases r <;> decide

private theorem fifoMask_and_not_of_ne (r1 r2 : Reg) (hne : r1 ≠ r2) :
    fifoMaskOfReg r1 &&& ~~~(fifoMaskOfReg r2) = fifoMaskOfReg r1 := by
  have hz : ∀ r : Reg, fifoMaskOfReg r = 0#4 →
      fifoMaskOfReg r &&& ~~~(fifoMaskOfReg r2) = fifoMaskOfReg r := fun r h => by
    rw [h]; exact BitVec.zero_and
  cases r1 with
  | x16 | x17 | x18 | x19 =>
    cases r2 with
    | x16 | x17 | x18 | x19 => first | exact absurd rfl hne | rfl
    | _ => rfl
  | _ => exact hz _ rfl

private theorem bioFifoRdMask_of_ports (d : DecodedBioInstr)
    (hnoClob : !(!d.ren2 && d.ren1 && d.raddr1 == d.raddr2 &&
      (regToFifo? d.raddr1).isSome) = true) :
    bioFifoRdMask d =
      (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) |||
      (if d.ren2 then fifoMaskOfReg d.raddr2 else 0#4) := by
  have hzero : ∀ (m : BitVec 4) (b : Bool), m = if b then m ||| 0#4 else m &&& ~~~0#4 :=
    fun m b => by
      cases b
      · change m = m &&& BitVec.allOnes 4; exact BitVec.and_allOnes.symm
      · exact BitVec.or_zero.symm
  have hbody : bioFifoRdMask d =
      if d.ren2 then
        (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) ||| fifoMaskOfReg d.raddr2
      else
        (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) &&& ~~~(fifoMaskOfReg d.raddr2) := by
    rcases d with ⟨ins, sz, r1, r2, ren1, ren2, rd⟩
    let d0 : DecodedBioInstr := ⟨ins, sz, r1, .x0, ren1, false, rd⟩
    have hm1 : bioFifoRdMask d0 = if ren1 then fifoMaskOfReg r1 else 0#4 := by
      unfold bioFifoRdMask; dsimp only [d0]; cases r1 <;> cases ren1 <;> rfl
    unfold bioFifoRdMask; dsimp only
    cases r2 with
    | x16 =>
      change (if ren2 then bioFifoRdMask d0 ||| 0b0001#4
        else bioFifoRdMask d0 &&& ~~~0b0001#4) = _
      rw [hm1]; rfl
    | x17 =>
      change (if ren2 then bioFifoRdMask d0 ||| 0b0010#4
        else bioFifoRdMask d0 &&& ~~~0b0010#4) = _
      rw [hm1]; rfl
    | x18 =>
      change (if ren2 then bioFifoRdMask d0 ||| 0b0100#4
        else bioFifoRdMask d0 &&& ~~~0b0100#4) = _
      rw [hm1]; rfl
    | x19 =>
      change (if ren2 then bioFifoRdMask d0 ||| 0b1000#4
        else bioFifoRdMask d0 &&& ~~~0b1000#4) = _
      rw [hm1]; rfl
    | _ =>
      change bioFifoRdMask d0 = _
      rw [hm1]; exact hzero _ ren2
  rw [hbody]
  cases hren2 : d.ren2 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    cases hren1 : d.ren1 with
    | false => exact BitVec.zero_and
    | true =>
      simp only [↓reduceIte]
      by_cases heq : d.raddr1 = d.raddr2
      · rw [hren2, hren1, heq] at hnoClob
        have hnf : (regToFifo? d.raddr2).isSome = false := by
          cases h2 : (regToFifo? d.raddr2).isSome
          · rfl
          · have hbeq : (d.raddr2 == d.raddr2) = true := by cases d.raddr2 <;> rfl
            rw [h2, hbeq] at hnoClob; cases hnoClob
        rw [heq, (regToFifo_none_iff_mask_zero d.raddr2).mp hnf]; exact BitVec.zero_and
      · exact fifoMask_and_not_of_ne d.raddr1 d.raddr2 heq

private theorem bioDecode_ren1_eq_not_isJal {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d) :
    d.ren1 = !isJalOp d.instr.op := by
  unfold bioDecode at hdec
  refine ite_elim hdec (fun _ hdec => ?_) (fun _ hdec => ?_)
  · cases hd : decode32 .RV32 full32 with
    | none => rw [hd] at hdec; cases hdec
    | some _ =>
      rw [hd] at hdec; dsimp only at hdec
      exact ite_elim hdec (fun _ h => by cases h) (fun _ h => by cases h; rfl)
  · cases hd : decode16 .RV32 lo16 with
    | none => rw [hd] at hdec; cases hdec
    | some _ =>
      rw [hd] at hdec; dsimp only at hdec
      exact ite_elim hdec (fun _ h => by cases h) (fun _ h => by cases h; rfl)

private theorem opSrc1_none_cases (op : Operation) (hsup : isBioSupportedOp op = true)
    (hs1 : (opSrcRegs op).1 = none) :
    (∃ rd imm, op = .LUI rd imm ∨ op = .AUIPC rd imm) ∨
    (∃ rd imm, op = .JAL rd imm) ∨ (∃ p s, op = .FENCE p s) := by
  revert hsup hs1
  let emS : ∀ {P : Prop}, false = true → P := fun h => Bool.noConfusion h
  cases op with
  | LUI rd imm => intro _ _; exact Or.inl ⟨rd, imm, Or.inl rfl⟩
  | AUIPC rd imm => intro _ _; exact Or.inl ⟨rd, imm, Or.inr rfl⟩
  | JAL rd imm => intro _ _; exact Or.inr (Or.inl ⟨rd, imm, rfl⟩)
  | FENCE p s => intro _ _; exact Or.inr (Or.inr ⟨p, s, rfl⟩)
  | JALR _ _ _ | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
  | LB _ _ | LH _ _ | LW _ _ | LBU _ _ | LHU _ _ | SB _ _ | SH _ _ | SW _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ => intro _ h; cases h
  | _ => intro h; exact emS h

private theorem bioFifoRdMask_eq_arch_of_wf {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d)
    (hwf : bioWellFormedInstr d = true) :
    bioFifoRdMask d = archFifoRdMask d.instr.op := by
  have hspec := bioDecode_spec hdec
  have hwf' := hwf; unfold bioWellFormedInstr at hwf'; simp only [Bool.and_eq_true] at hwf'
  have hclob := hwf'.1.2; have hu := hwf'.1.1.2; have hf := hwf'.2
  rw [bioFifoRdMask_of_ports d hclob]; unfold archFifoRdMask; dsimp only
  have h1 : (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) =
      match (opSrcRegs d.instr.op).1 with | some r => fifoMaskOfReg r | none => 0#4 := by
    cases hs1 : (opSrcRegs d.instr.op).1 with
    | some s1 => obtain ⟨hr1, hren1⟩ := hspec.2.1.1 s1 hs1; rw [hr1, hren1]; rfl
    | none =>
      rcases opSrc1_none_cases d.instr.op hspec.1 hs1 with
        ⟨_, _, hop | hop⟩ | ⟨_, _, hop⟩ | ⟨_, _, hop⟩
      · rw [hop] at hu
        have hm := (regToFifo_none_iff_mask_zero d.raddr1).mp
          (by simpa using ((Bool.and_eq_true _ _).mp hu).1)
        rw [hm]; cases d.ren1 <;> rfl
      · rw [hop] at hu
        have hm := (regToFifo_none_iff_mask_zero d.raddr1).mp
          (by simpa using ((Bool.and_eq_true _ _).mp hu).1)
        rw [hm]; cases d.ren1 <;> rfl
      · have hren1 := bioDecode_ren1_eq_not_isJal hdec
        rw [hop] at hren1; rw [hren1]; rfl
      · rw [hop] at hf
        change (((!(regToFifo? d.raddr1).isSome && (d.raddr1 != .x30)) &&
          !(regToFifo? d.raddr2).isSome) && (d.raddr2 != .x30)) = true at hf
        simp only [Bool.and_eq_true] at hf
        have hm := (regToFifo_none_iff_mask_zero d.raddr1).mp (by simpa using hf.1.1.1)
        rw [hm]; cases d.ren1 <;> rfl
  have h2 : (if d.ren2 then fifoMaskOfReg d.raddr2 else 0#4) =
      match (opSrcRegs d.instr.op).2 with | some r => fifoMaskOfReg r | none => 0#4 := by
    cases hs2 : (opSrcRegs d.instr.op).2 with
    | some s2 => obtain ⟨hr2, hren2⟩ := hspec.2.1.2.1 s2 hs2; rw [hr2, hren2]; rfl
    | none =>
      cases hfen : isFenceOp d.instr.op with
      | true =>
        rw [hfen] at hf; simp only [↓reduceIte, Bool.and_eq_true] at hf
        have hm := (regToFifo_none_iff_mask_zero d.raddr2).mp (by simpa using hf.1.2)
        rw [hm]; cases d.ren2 <;> rfl
      | false =>
        have hren2 := hspec.2.1.2.2 hs2 (by rw [hfen]; rfl)
        rw [hren2]; rfl
  rw [h1, h2]; rfl

private theorem bioEventRd_eq_arch_of_wf {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d)
    (hwf : bioWellFormedInstr d = true) :
    bioEventRd d = archEventRd d.instr.op := by
  have hspec := bioDecode_spec hdec
  have hwf' := hwf; unfold bioWellFormedInstr at hwf'; simp only [Bool.and_eq_true] at hwf'
  have hu := hwf'.1.1.2; have hf := hwf'.2
  unfold bioEventRd archEventRd
  have h1 : (d.ren1 && (d.raddr1 == .x30)) = ((opSrcRegs d.instr.op).1 == some .x30) := by
    cases hs1 : (opSrcRegs d.instr.op).1 with
    | some s1 => obtain ⟨hr1, hren1⟩ := hspec.2.1.1 s1 hs1; rw [hr1, hren1]; rfl
    | none =>
      rcases opSrc1_none_cases d.instr.op hspec.1 hs1 with
        ⟨_, _, hop | hop⟩ | ⟨_, _, hop⟩ | ⟨_, _, hop⟩
      · rw [hop] at hu
        have hne : (d.raddr1 == .x30) = false := by
          simpa [bne] using ((Bool.and_eq_true _ _).mp hu).2
        rw [hne]; exact Bool.and_false _
      · rw [hop] at hu
        have hne : (d.raddr1 == .x30) = false := by
          simpa [bne] using ((Bool.and_eq_true _ _).mp hu).2
        rw [hne]; exact Bool.and_false _
      · have hren1 := bioDecode_ren1_eq_not_isJal hdec
        rw [hop] at hren1; rw [hren1]; rfl
      · rw [hop] at hf
        change (((!(regToFifo? d.raddr1).isSome && (d.raddr1 != .x30)) &&
          !(regToFifo? d.raddr2).isSome) && (d.raddr2 != .x30)) = true at hf
        simp only [Bool.and_eq_true] at hf
        have hne : (d.raddr1 == .x30) = false := by simpa [bne] using hf.1.1.2
        rw [hne]; exact Bool.and_false _
  have h2 : (d.ren2 && (d.raddr2 == .x30)) = ((opSrcRegs d.instr.op).2 == some .x30) := by
    cases hs2 : (opSrcRegs d.instr.op).2 with
    | some s2 => obtain ⟨hr2, hren2⟩ := hspec.2.1.2.1 s2 hs2; rw [hr2, hren2]; rfl
    | none =>
      cases hfen : isFenceOp d.instr.op with
      | true =>
        rw [hfen] at hf; simp only [↓reduceIte, Bool.and_eq_true] at hf
        have hne : (d.raddr2 == .x30) = false := by simpa [bne] using hf.2
        rw [hne]; exact Bool.and_false _
      | false =>
        have hren2 := hspec.2.1.2.2 hs2 (by rw [hfen]; rfl)
        rw [hren2]; rfl
  rw [h1, h2]

private theorem regFile_get_buildKrakenEvalRegs_eq_arch
    (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    {lo16 : BitVec 16} {full32 : BitVec 32} {d : DecodedBioInstr}
    (hdec : bioDecode lo16 full32 = some d) :
    (∀ s1, (opSrcRegs d.instr.op).1 = some s1 →
      (buildKrakenEvalRegs cid core shared env d).get s1 =
        (archEvalRegs cid core shared env d.instr.op).get s1) ∧
    (∀ s2, (opSrcRegs d.instr.op).2 = some s2 →
      (buildKrakenEvalRegs cid core shared env d).get s2 =
        (archEvalRegs cid core shared env d.instr.op).get s2) := by
  have hspec := bioDecode_spec hdec
  have hget_lt : ∀ (rf : RegFile 32) (r s : Reg) (v : BitVec 32),
      16 ≤ r.toNat → s.toNat < 16 → (rf.set r v).get s = rf.get s := fun rf r s v hr hs =>
    RegFile.get_set_of_ne rf (fun heq => by subst heq; exact Nat.not_lt.mpr hr hs) v
  have hget_ge : ∀ (r : Reg), 16 ≤ r.toNat → r ≠ .x0 := fun r hr heq => by
    subst heq; exact Nat.not_lt.mpr hr (by decide)
  have hbuild : ∀ (r : Reg), (r = d.raddr1 ∨ r = d.raddr2) →
      (buildKrakenEvalRegs cid core shared env d).get r =
        if r.toNat ≥ 16 then readBioReg cid core shared env r else core.regs.get r := by
    intro r hr; unfold buildKrakenEvalRegs
    by_cases h16 : r.toNat ≥ 16
    · simp only [h16, ↓reduceIte]
      rcases hr with rfl | rfl
      · by_cases heq : d.raddr2 = d.raddr1
        · rw [heq]; simp only [h16, ↓reduceIte, RegFile.get_set_same _ (hget_ge _ h16)]
        · by_cases h2 : d.raddr2.toNat ≥ 16
          · simp only [h2, ↓reduceIte, RegFile.get_set_of_ne _ heq,
              h16, RegFile.get_set_same _ (hget_ge _ h16)]
          · simp only [h2, ↓reduceIte, h16, RegFile.get_set_same _ (hget_ge _ h16)]
      · simp only [h16, ↓reduceIte, RegFile.get_set_same _ (hget_ge _ h16)]
    · have hlt : r.toNat < 16 := Nat.lt_of_not_ge h16
      simp only [h16, ↓reduceIte]
      have hset : ∀ (rf : RegFile 32) (s : Reg),
          (if s.toNat ≥ 16 then rf.set s (readBioReg cid core shared env s) else rf).get r =
            rf.get r := fun rf s => by
        by_cases hsg : s.toNat ≥ 16
        · rw [ite_eq_left hsg]; exact hget_lt _ _ _ _ hsg hlt
        · rw [ite_eq_right hsg]
      rw [hset, hset, BioRegs.toRegFile_get_lt16 _ hlt]
  have harch : ∀ (r : Reg),
      ((opSrcRegs d.instr.op).1 = some r ∨ (opSrcRegs d.instr.op).2 = some r) →
      (archEvalRegs cid core shared env d.instr.op).get r =
        if r.toNat ≥ 16 then readBioReg cid core shared env r else core.regs.get r := by
    intro r hr; unfold archEvalRegs
    by_cases h16 : r.toNat ≥ 16
    · simp only [h16, ↓reduceIte]
      rcases hr with h1 | h2
      · rw [h1]; dsimp only
        cases hs2 : (opSrcRegs d.instr.op).2 with
        | none => simp only [h16, ↓reduceIte, RegFile.get_set_same _ (hget_ge _ h16)]
        | some s2 =>
          dsimp only
          by_cases heq : s2 = r
          · subst heq; simp only [h16, ↓reduceIte, RegFile.get_set_same _ (hget_ge _ h16)]
          · by_cases hs2g : s2.toNat ≥ 16
            · simp only [hs2g, ↓reduceIte, RegFile.get_set_of_ne _ heq,
                h16, RegFile.get_set_same _ (hget_ge _ h16)]
            · simp only [hs2g, ↓reduceIte, h16, RegFile.get_set_same _ (hget_ge _ h16)]
      · rw [h2]; dsimp only; simp only [h16, ↓reduceIte, RegFile.get_set_same _ (hget_ge _ h16)]
    · have hlt : r.toNat < 16 := Nat.lt_of_not_ge h16
      simp only [h16, ↓reduceIte]
      have hstep : ∀ (rf : RegFile 32) (s? : Option Reg),
          (match s? with
           | some s => if s.toNat ≥ 16 then rf.set s (readBioReg cid core shared env s) else rf
           | none => rf).get r = rf.get r := fun rf s? => by
        cases s? with
        | none => rfl
        | some s =>
          dsimp only
          by_cases hsg : s.toNat ≥ 16
          · rw [ite_eq_left hsg]; exact hget_lt _ _ _ _ hsg hlt
          · rw [ite_eq_right hsg]
      rw [hstep, hstep, BioRegs.toRegFile_get_lt16 _ hlt]
  exact ⟨fun s1 hs1 => by
      rw [hbuild s1 (Or.inl (hspec.2.1.1 s1 hs1).1.symm), harch s1 (Or.inl hs1)],
    fun s2 hs2 => by
      rw [hbuild s2 (Or.inr (hspec.2.1.2.1 s2 hs2).1.symm), harch s2 (Or.inr hs2)]⟩

private theorem map_rd_setReg_eq (rd : Reg) (rf₁ rf₂ : RegFile 32) (v : BitVec 32) :
    (if rd == .x0 then none else some rd).map (fun r => (rf₁.set rd v).get r) =
    (if rd == .x0 then none else some rd).map (fun r => (rf₂.set rd v).get r) := by
  cases rd with
  | x0 => rfl
  | _ =>
    change some ((rf₁.set _ v).get _) = some ((rf₂.set _ v).get _)
    rw [RegFile.get_set_same _ (by intro h; cases h), RegFile.get_set_same _ (by intro h; cases h)]

private theorem evalBioEffects_load_aligned_val {cid : CoreId} {shared : BioSharedState}
    (rf : RegFile 32) (addr : BitVec 32) (mw : MemWidth)
    (hal : isAligned mw addr = true)
    (ret : mw.type → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (MachineData.load { regs := rf, dmem := ∅, csrs := {} } addr mw ret) =
    evalBioEffects cid shared (ret ((
      if mw.bits == 8 then (bioReadByte cid shared addr).zeroExtend 32
      else if mw.bits == 16 then (bioReadHalf cid shared addr).zeroExtend 32
      else bioReadWord32 cid shared addr).setWidth mw.bits)
      { regs := rf, dmem := ∅, csrs := {} }) := by
  unfold MachineData.load
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_access.1, mem_loadInt_empty]
  exact evalBioEffects_nonmem_load_ofBytes cid shared ∅ addr mw (fun v dmem =>
    ret v { regs := rf, dmem, csrs := {} })

private theorem evalBioEffects_load_unaligned_none {cid : CoreId} {shared : BioSharedState}
    (rf : RegFile 32) (addr : BitVec 32) (mw : MemWidth)
    (hal : isAligned mw addr = false)
    (ret : mw.type → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (MachineData.load { regs := rf, dmem := ∅, csrs := {} } addr mw ret) = none := by
  unfold MachineData.load; rw [hal]; rfl

private theorem evalBioEffects_store_aligned_val {cid : CoreId} {shared : BioSharedState}
    (rf : RegFile 32) (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    (hal : isAligned mw addr = true)
    (ret : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) =
    evalBioEffects cid (
      if mw.bits == 8 then bioWriteByte cid shared addr (v.setWidth 8)
      else if mw.bits == 16 then bioWriteHalf cid shared addr (v.setWidth 16)
      else bioWriteWord32 cid shared addr (v.setWidth 32))
      (ret { regs := rf, dmem := ∅, csrs := {} }) := by
  unfold MachineData.store
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [evalBioEffects_require_access.2, mem_loadInt_empty]
  exact evalBioEffects_nonmem_store_toBytes cid shared ∅ addr v (fun dmem =>
    ret { regs := rf, dmem, csrs := {} })

private theorem evalBioEffects_store_unaligned_none {cid : CoreId} {shared : BioSharedState}
    (rf : RegFile 32) (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    (hal : isAligned mw addr = false)
    (ret : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) = none := by
  unfold MachineData.store; rw [hal]; rfl

private theorem congr_setReg_done {rd : Reg} {rf₁ rf₂ : RegFile 32} {v : BitVec 32}
    {pc : BitVec 32} {sh : BioSharedState} :
    some (pc, (if rd == .x0 then none else some rd).map (fun r => (rf₁.set rd v).get r), sh) =
    some (pc, (if rd == .x0 then none else some rd).map (fun r => (rf₂.set rd v).get r), sh) := by
  rw [map_rd_setReg_eq rd rf₁ rf₂ v]

private theorem execBioDatapathOp_congr_regs (cid : CoreId) (shared : BioSharedState)
    (rf₁ rf₂ : RegFile 32) (pc32 : BitVec 32) (op : Operation) (sz : Nat)
    (hsup : isBioSupportedOp op = true)
    (h1 : ∀ s1, (opSrcRegs op).1 = some s1 → rf₁.get s1 = rf₂.get s1)
    (h2 : ∀ s2, (opSrcRegs op).2 = some s2 → rf₁.get s2 = rf₂.get s2) :
    execBioDatapathOp cid shared rf₁ pc32 op sz (opArchRd op) =
      execBioDatapathOp cid shared rf₂ pc32 op sz (opArchRd op) := by
  unfold execBioDatapathOp
  revert hsup h1 h2
  let em : ∀ {P : Prop}, false = true → P := fun h => Bool.noConfusion h
  cases op with
  | LUI _ _ | AUIPC _ _ | JAL _ _ => intro _ _ _; exact congr_setReg_done
  | JALR _ rs1 _ =>
    intro _ h1 _; have hs1 := h1 rs1 rfl
    dsimp only [Operation.interp, MachineData.setReg, opArchRd, bioDestReg]; rw [hs1]
    exact congr_setReg_done
  | BEQ rs1 rs2 _ | BNE rs1 rs2 _ | BLT rs1 rs2 _ | BGE rs1 rs2 _
  | BLTU rs1 rs2 _ | BGEU rs1 rs2 _ =>
    intro _ h1 h2; have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; rw [hs1, hs2]
    cases (rf₂.get rs1 == rf₂.get rs2) <;> try rfl
    all_goals (first | (cases (rf₂.get rs1 != rf₂.get rs2) <;> rfl)
                     | (cases (rf₂.get rs1).slt (rf₂.get rs2) <;> rfl)
                     | (cases (rf₂.get rs1).ult (rf₂.get rs2) <;> rfl))
  | ADDI _ rs1 _ | SLTI _ rs1 _ | SLTIU _ rs1 _ | XORI _ rs1 _ | ORI _ rs1 _ | ANDI _ rs1 _ =>
    intro _ h1 _; have hs1 := h1 rs1 rfl
    dsimp only [Operation.interp, MachineData.setReg, opArchRd, bioDestReg]; rw [hs1]
    exact congr_setReg_done
  | SLLI _ rs1 sh | SRLI _ rs1 sh | SRAI _ rs1 sh =>
    intro _ h1 _; have hs1 := h1 rs1 rfl
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits, opArchRd, bioDestReg]
    cases decide (sh < 32); rfl; rw [hs1]; exact congr_setReg_done
  | ADD _ rs1 rs2 | SUB _ rs1 rs2 | SLL _ rs1 rs2 | SLT _ rs1 rs2 | SLTU _ rs1 rs2
  | XOR _ rs1 rs2 | SRL _ rs1 rs2 | SRA _ rs1 rs2 | OR _ rs1 rs2 | AND _ rs1 rs2
  | MUL _ rs1 rs2 | MULH _ rs1 rs2 | MULHSU _ rs1 rs2 | MULHU _ rs1 rs2 =>
    intro _ h1 h2; have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, MachineData.setReg, opArchRd, bioDestReg]; rw [hs1, hs2]
    exact congr_setReg_done
  | FENCE _ _ => intro _ _ _; rfl
  | LB rd src | LH rd src | LW rd src | LBU rd src | LHU rd src =>
    intro _ h1 _; letI : Kraken.Labels := ⟨fun _ => none⟩
    have hs1 := h1 src.base rfl
    have haddr : ∀ p, src.eval rf₁ p = src.eval rf₂ p := fun p => by unfold MemExpr.eval; rw [hs1]
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [haddr]
    cases hal : isAligned _ (src.eval rf₂ _)
    · rw [evalBioEffects_load_unaligned_none rf₁ _ _ hal,
          evalBioEffects_load_unaligned_none rf₂ _ _ hal]
      dsimp only [execMisalignedFallback]; try simp only [haddr]
    · rw [evalBioEffects_load_aligned_val rf₁ _ _ hal,
          evalBioEffects_load_aligned_val rf₂ _ _ hal]
      exact congr_setReg_done
  | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
    intro _ h1 h2; letI : Kraken.Labels := ⟨fun _ => none⟩
    have hs1 := h1 dst.base rfl; have hs2 := h2 rs2 rfl
    have haddr : ∀ p, dst.eval rf₁ p = dst.eval rf₂ p := fun p => by unfold MemExpr.eval; rw [hs1]
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [haddr, hs2]
    cases hal : isAligned _ (dst.eval rf₂ _)
    · rw [evalBioEffects_store_unaligned_none rf₁ _ _ hal,
          evalBioEffects_store_unaligned_none rf₂ _ _ hal]
      dsimp only [execMisalignedFallback]; try simp only [haddr, hs2]
    · rw [evalBioEffects_store_aligned_val rf₁ _ _ hal,
          evalBioEffects_store_aligned_val rf₂ _ _ hal]
      rfl
  | _ => intro h; exact em h

/-- **Layer-A = Layer-B Bridge Theorem (`stepCore_eq_clean_of_wellFormed`):**
For any non-trapped core with `pendingWb = none` executing an instruction that satisfies
Tier-2 `bioWellFormedInstr`, Layer-A `stepCore` (which models `BioMachine` Tier-1 RTL errata;
see `ERRATA.md` E1–E16 for out-of-tier caveats) equals errata-free `stepCoreCleanOp` (Layer B)
over `d.instr.op` and `d.size`. -/
theorem stepCore_eq_clean_of_wellFormed
    (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) (env : BioCoreEnv)
    {d : DecodedBioInstr}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
                      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) :
    stepCore cid core shared env =
      stepCoreCleanOp cid core shared env d.instr.op d.size := by
  have hspec := bioDecode_spec hdec
  have hq : bioQuantaRd d = false := bioQuantaRd_eq_false_of_wf hwf
  have hf : bioFifoRdMask d = archFifoRdMask d.instr.op := bioFifoRdMask_eq_arch_of_wf hdec hwf
  have he : bioEventRd d = archEventRd d.instr.op := bioEventRd_eq_arch_of_wf hdec hwf
  have hrd : d.rd = opArchRd d.instr.op := bioRd_eq_opArchRd_of_wf hdec hwf
  have hvol : hasSideEffectOrVolatileRead d = archHasSideEffectOrVolatileRead d.instr.op := by
    unfold hasSideEffectOrVolatileRead archHasSideEffectOrVolatileRead
    rw [hf, he]; unfold archEventRd
    rcases opSrcRegs d.instr.op with ⟨s1, s2⟩; dsimp only
    have hreg : ∀ s : Option Reg, (s == some .x30) = true → s = some .x30 := fun s hs => by
      cases s with | none => cases hs | some r => cases r <;> first | rfl | cases hs
    have hv30 : isVolatileOrSideEffectReg .x30 = true := rfl
    cases h1 : (s1 == some .x30) <;> cases h2 : (s2 == some .x30)
    · simp only [Bool.or_false]
    · rw [hreg s2 h2]; dsimp only; rw [hv30]; simp only [Bool.or_true, Bool.true_or]
    · rw [hreg s1 h1]; dsimp only; rw [hv30]; simp only [Bool.true_or, Bool.or_true]
    · rw [hreg s1 h1]; dsimp only; rw [hv30]; simp only [Bool.true_or, Bool.or_true]
  have hrb : checkReadBlock core shared env d = checkArchReadBlock core shared d.instr.op := by
    unfold checkReadBlock checkArchReadBlock; rw [hq, hf, he]; rfl
  have hregs := regFile_get_buildKrakenEvalRegs_eq_arch cid core shared env hdec
  have hdp :
      execBioDatapath cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
        (buildKrakenEvalRegs cid core shared env d) (core.pc &&& ~~~1#32) d =
      execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
        (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) := by
    unfold execBioDatapath; rw [hrd]
    exact execBioDatapathOp_congr_regs cid _ _ _ _ d.instr.op d.size hspec.1 hregs.1 hregs.2
  unfold stepCore stepCoreCleanOp; dsimp only
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  rw [hnp]; dsimp only; rw [hdec]; dsimp only; rw [hrb]
  cases checkArchReadBlock core shared d.instr.op with
  | some _ => rfl
  | none => dsimp only; rw [hf, hdp, hrd, hvol]; rfl

/-! ## 6. Clean BIO Idiom Theorems (Corollaries of `stepCoreCleanOp`) -/

private theorem popMaskedFifos_zero (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := rfl
private theorem firstEmptyFifo_zero (sh : BioSharedState) : firstEmptyFifo sh 0#4 = none := rfl

private theorem reg_lt16_props {r : Reg} (hr : r.toNat < 16) :
    fifoMaskOfReg r = 0#4 ∧ (some r == some .x30) = false ∧
    isVolatileOrSideEffectReg r = false ∧
    (∀ sh env, checkWriteBlock sh env r = none) ∧
    (∀ core sh v, r ≠ .x0 → applyDeviceWrite core sh r v =
      ({ core with regs := core.regs.set r v }, sh)) := by
  have hnot16 : ∀ {n : Nat}, 16 ≤ n → n < 16 → False := fun h1 h2 => Nat.not_lt.mpr h1 h2
  cases r with
  | x0 => exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | _ => exact absurd hr (Nat.not_lt.mpr (by decide))

private theorem archEvalRegs_mv_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs : Reg) (hrs : rs.toNat < 16) :
    archEvalRegs cid core shared env (.ADDI rd rs (.int64 0)) = core.regs.toRegFile := by
  have hge : ¬(rs.toNat ≥ 16) := Nat.not_le.mpr hrs
  unfold archEvalRegs; dsimp only [opSrcRegs]; rw [ite_eq_right hge]

private theorem execBioDatapathOp_mv (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (rd rs1 : Reg) (sz : Nat)
    (hrd : rd ≠ .x0) :
    execBioDatapathOp cid shared evalRegs pc32 (.ADDI rd rs1 (.int64 0)) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (evalRegs.get rs1), shared) := by
  unfold execBioDatapathOp
  have h0 : (Int64.toBitVec (0 : Int64)).setWidth 32 = 0#32 := rfl
  have hpc :
      (Int64.toBitVec (Int64.ofBitVec
        (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32 =
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  dsimp only [Operation.interp, MachineData.setReg, ConstExpr.interp!]
  change some ((Int64.toBitVec (Int64.ofBitVec
      (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32,
    some ((evalRegs.set rd (evalRegs.get rs1 + (Int64.toBitVec (0 : Int64)).setWidth 32)).get rd),
    shared) = _
  rw [h0, BitVec.add_zero, RegFile.get_set_same _ hrd, hpc]

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r with | x0 => exact absurd rfl h | _ => rfl

private theorem opArchRd_addi {rd rs : Reg} {imm : ConstExpr} (hrd0 : rd ≠ .x0) :
    opArchRd (.ADDI rd rs imm) = some rd := by
  unfold opArchRd bioDestReg; dsimp only; rw [reg_beq_x0_false hrd0]; rfl

private theorem mv_lt16_readBlock_none (core : BioCoreState) (shared : BioSharedState)
    (rd rs : Reg) (hrs : rs.toNat < 16) :
    checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) = none ∧
    archFifoRdMask (.ADDI rd rs (.int64 0)) = 0#4 ∧
    archHasSideEffectOrVolatileRead (.ADDI rd rs (.int64 0)) = false := by
  have ⟨hm, hne30, hvol, _, _⟩ := reg_lt16_props hrs
  have ham : archFifoRdMask (.ADDI rd rs (.int64 0)) = 0#4 := by
    unfold archFifoRdMask; dsimp only [opSrcRegs]; rw [hm]; rfl
  refine ⟨?_, ham, ?_⟩
  · unfold checkArchReadBlock; rw [ham, firstEmptyFifo_zero]
    have hev : archEventRd (.ADDI rd rs (.int64 0)) = false := by
      unfold archEventRd; dsimp only [opSrcRegs]; rw [hne30]; rfl
    rw [hev]; rfl
  · unfold archHasSideEffectOrVolatileRead; dsimp only [opSrcRegs]; rw [ham, hvol]; rfl

private theorem fid_ge4_absurd {k : Nat} (hn : k + 4 < 4) : False :=
  Nat.not_lt.mpr (Nat.le_add_left 4 k) hn

/-- Idiom: `mv x(16+k), rs` (`rs < 16`) pushes `core.regs.get rs` to FIFO `k` when writable. -/
theorem stepCoreCleanOp_mv_pushFifo_ok (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : rs.toNat < 16) (hw : (shared.fifos.get fid).writable = true) :
    let rd : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f' := (shared.fifos.get fid).push (core.regs.get rs)
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      ({ core with pc := nextPc }, { shared with fifos := shared.fifos.set fid f' }, .stepped) := by
  let pushFs (fid : FifoId) :=
    shared.fifos.set fid ((shared.fifos.get fid).push (core.regs.get rs))
  have hstep : ∀ (fid : FifoId) (rd : Reg) (hrd0 : rd ≠ .x0)
      (hcw : checkWriteBlock shared env rd = none)
      (hwr : applyDeviceWrite core shared rd (core.regs.get rs) =
        (core, { shared with fifos := pushFs fid })),
      stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
        ({ core with pc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { shared with fifos := pushFs fid }, .stepped) := by
    intro fid rd hrd0 hcw hwr
    have ⟨hrb', ham', _⟩ := mv_lt16_readBlock_none core shared rd rs hrs
    unfold stepCoreCleanOp; dsimp only
    rw [hrb', ham', popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs, opArchRd_addi hrd0,
      execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]; dsimp only
    rw [BioRegs.toRegFile_get_lt16 _ hrs, hcw]; dsimp only; rw [hwr]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact hstep ⟨0, by decide⟩ .x16 (by intro h; cases h)
      (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
  | 1, _ =>
    exact hstep ⟨1, by decide⟩ .x17 (by intro h; cases h)
      (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
  | 2, _ =>
    exact hstep ⟨2, by decide⟩ .x18 (by intro h; cases h)
      (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
  | 3, _ =>
    exact hstep ⟨3, by decide⟩ .x19 (by intro h; cases h)
      (by unfold checkWriteBlock; dsimp only; rw [hw]; rfl) rfl
  | _ + 4, hn => exact (fid_ge4_absurd hn).elim

/-- Idiom: `mv x(16+k), rs` (`rs < 16`) blocks with `.fifoFull k` and zero state change
when FIFO `k` is full (`level = 9`). -/
theorem stepCoreCleanOp_mv_pushFifo_full (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : rs.toNat < 16) (hfull : (shared.fifos.get fid).writable = false) :
    let rd : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      (core, shared, .blocked (.fifoFull fid)) := by
  have hstep : ∀ (rd : Reg) (hrd0 : rd ≠ .x0)
      (hcw : checkWriteBlock shared env rd = some (.fifoFull fid)),
      stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
        (core, shared, .blocked (.fifoFull fid)) := by
    intro rd hrd0 hcw
    have ⟨hrb', ham', hvol'⟩ := mv_lt16_readBlock_none core shared rd rs hrs
    unfold stepCoreCleanOp; dsimp only
    rw [hrb', ham', popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs, opArchRd_addi hrd0,
      execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]; dsimp only
    rw [hcw]; dsimp only; rw [hvol']; rfl
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact hstep .x16 (by intro h; cases h) (by unfold checkWriteBlock; dsimp only; rw [hfull]; rfl)
  | 1, _ =>
    exact hstep .x17 (by intro h; cases h) (by unfold checkWriteBlock; dsimp only; rw [hfull]; rfl)
  | 2, _ =>
    exact hstep .x18 (by intro h; cases h) (by unfold checkWriteBlock; dsimp only; rw [hfull]; rfl)
  | 3, _ =>
    exact hstep .x19 (by intro h; cases h) (by unfold checkWriteBlock; dsimp only; rw [hfull]; rfl)
  | _ + 4, hn => exact (fid_ge4_absurd hn).elim

/-- Idiom: `mv rd, x(16+k)` (`rd ∈ x1..x15`) pops FIFO `k` into `rd` when readable. -/
theorem stepCoreCleanOp_mv_popFifo_ok (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rd : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hr : (shared.fifos.get fid).readable = true) :
    let rs : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (v, f') := (shared.fifos.get fid).pop
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v },
       { shared with fifos := shared.fifos.set fid f' }, .stepped) := by
  have ⟨_, _, _, hcw, hwr⟩ := reg_lt16_props hrd16
  have hpopPeek : ∀ f : BioFifo, f.pop.1 = f.peek := fun f => by
    cases f with | mk es _ => cases es <;> rfl
  let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
  have hstep : ∀ (fid : FifoId) (rs : Reg) (hrs0 : rs ≠ .x0) (hrs16 : rs.toNat ≥ 16)
      (hrb : checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) = none)
      (hpop : popMaskedFifos shared (archFifoRdMask (.ADDI rd rs (.int64 0))) =
        { shared with fifos := shared.fifos.set fid (shared.fifos.get fid).pop.2 })
      (hread : readBioReg cid core shared env rs = (shared.fifos.get fid).peek),
      stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
        ({ core with pc := nextPc, regs := core.regs.set rd (shared.fifos.get fid).pop.1 },
         { shared with fifos := shared.fifos.set fid (shared.fifos.get fid).pop.2 }, .stepped) := by
    intro fid rs hrs0 hrs16 hrb hpop hread
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, hpop, opArchRd_addi hrd0, execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]; dsimp only
    have hget : (archEvalRegs cid core shared env (.ADDI rd rs (.int64 0))).get rs =
        (shared.fifos.get fid).pop.1 := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left hrs16, RegFile.get_set_same _ hrs0, hread, hpopPeek]
    rw [hget, hcw]; dsimp only; rw [hwr _ _ _ hrd0]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact hstep ⟨0, by decide⟩ .x16 (by intro h; cases h) (by decide)
      (by unfold checkArchReadBlock; change (match firstEmptyFifo shared 0b0001#4 with
        | some fid => some (BlockReason.fifoEmpty fid) | none => none) = none
          unfold firstEmptyFifo; rw [hr]; rfl)
      (by rw [show archFifoRdMask (.ADDI rd .x16 (.int64 0)) = 0b0001#4 from rfl]
          unfold popMaskedFifos; rfl) rfl
  | 1, _ =>
    exact hstep ⟨1, by decide⟩ .x17 (by intro h; cases h) (by decide)
      (by unfold checkArchReadBlock; change (match firstEmptyFifo shared 0b0010#4 with
        | some fid => some (BlockReason.fifoEmpty fid) | none => none) = none
          unfold firstEmptyFifo; rw [hr]; rfl)
      (by rw [show archFifoRdMask (.ADDI rd .x17 (.int64 0)) = 0b0010#4 from rfl]
          unfold popMaskedFifos; rfl) rfl
  | 2, _ =>
    exact hstep ⟨2, by decide⟩ .x18 (by intro h; cases h) (by decide)
      (by unfold checkArchReadBlock; change (match firstEmptyFifo shared 0b0100#4 with
        | some fid => some (BlockReason.fifoEmpty fid) | none => none) = none
          unfold firstEmptyFifo; rw [hr]; rfl)
      (by rw [show archFifoRdMask (.ADDI rd .x18 (.int64 0)) = 0b0100#4 from rfl]
          unfold popMaskedFifos; rfl) rfl
  | 3, _ =>
    exact hstep ⟨3, by decide⟩ .x19 (by intro h; cases h) (by decide)
      (by unfold checkArchReadBlock; change (match firstEmptyFifo shared 0b1000#4 with
        | some fid => some (BlockReason.fifoEmpty fid) | none => none) = none
          unfold firstEmptyFifo; rw [hr]; rfl)
      (by rw [show archFifoRdMask (.ADDI rd .x19 (.int64 0)) = 0b1000#4 from rfl]
          unfold popMaskedFifos; rfl) rfl
  | _ + 4, hn => exact (fid_ge4_absurd hn).elim

/-- Idiom: `mv rd, x(16+k)` blocks with `.fifoEmpty k` and zero state change when empty. -/
theorem stepCoreCleanOp_mv_popFifo_empty (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rd : Reg) (sz : Nat)
    (he : (shared.fifos.get fid).readable = false) :
    let rs : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      (core, shared, .blocked (.fifoEmpty fid)) := by
  have hstep : ∀ (rs : Reg)
      (hrb : checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) = some (.fifoEmpty fid)),
      stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
        (core, shared, .blocked (.fifoEmpty fid)) := by
    intro rs hrb; unfold stepCoreCleanOp; dsimp only; rw [hrb]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact hstep .x16 (by unfold checkArchReadBlock
                         rw [show archFifoRdMask (.ADDI rd .x16 (.int64 0)) = 0b0001#4 from rfl]
                         unfold firstEmptyFifo; rw [he]; rfl)
  | 1, _ =>
    exact hstep .x17 (by unfold checkArchReadBlock
                         rw [show archFifoRdMask (.ADDI rd .x17 (.int64 0)) = 0b0010#4 from rfl]
                         unfold firstEmptyFifo; rw [he]; rfl)
  | 2, _ =>
    exact hstep .x18 (by unfold checkArchReadBlock
                         rw [show archFifoRdMask (.ADDI rd .x18 (.int64 0)) = 0b0100#4 from rfl]
                         unfold firstEmptyFifo; rw [he]; rfl)
  | 3, _ =>
    exact hstep .x19 (by unfold checkArchReadBlock
                         rw [show archFifoRdMask (.ADDI rd .x19 (.int64 0)) = 0b1000#4 from rfl]
                         unfold firstEmptyFifo; rw [he]; rfl)
  | _ + 4, hn => exact (fid_ge4_absurd hn).elim

/-- Idiom: `mv x20, x0` (`wait_quantum()`) blocks with `.quantum` and zero state change
when `env.quantum = false`. -/
theorem stepCoreCleanOp_waitQuantum_block (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (sz : Nat)
    (hq : env.quantum = false) :
    stepCoreCleanOp cid core shared env (.ADDI .x20 .x0 (.int64 0)) sz =
      (core, shared, .blocked .quantum) := by
  have ⟨hrb, ham, hvol⟩ := mv_lt16_readBlock_none core shared .x20 .x0 (by decide)
  have hcw : checkWriteBlock shared env .x20 = some .quantum := by
    unfold checkWriteBlock; dsimp only; rw [hq]; rfl
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ (by decide),
    show opArchRd (.ADDI .x20 .x0 (.int64 0)) = some .x20 from rfl,
    execBioDatapathOp_mv _ _ _ _ _ _ _ (by intro h; cases h)]; dsimp only
  rw [hcw]; dsimp only; rw [hvol]; rfl

/-- Idiom: `mv x20, x0` (`wait_quantum()`) completes and advances `pc` when `env.quantum = true`. -/
theorem stepCoreCleanOp_waitQuantum_release (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (sz : Nat)
    (hq : env.quantum = true) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADDI .x20 .x0 (.int64 0)) sz =
      ({ core with pc := nextPc }, shared, .stepped) := by
  have ⟨hrb, ham, _⟩ := mv_lt16_readBlock_none core shared .x20 .x0 (by decide)
  have hcw : checkWriteBlock shared env .x20 = none := by
    unfold checkWriteBlock; dsimp only; rw [hq]; rfl
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ (by decide),
    show opArchRd (.ADDI .x20 .x0 (.int64 0)) = some .x20 from rfl,
    execBioDatapathOp_mv _ _ _ _ _ _ _ (by intro h; cases h)]; dsimp only
  rw [hcw]; rfl

/-- Idiom: `mv rd, x30` blocks with `.event` and zero state change when `eventMask ≠ 0` and
`(eventMask &&& aggregatedEvents) = 0`. -/
theorem stepCoreCleanOp_eventWait_block (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (sz : Nat)
    (hm : core.eventMask ≠ 0#32)
    (he : (core.eventMask &&& shared.aggregatedEvents) = 0#32) :
    stepCoreCleanOp cid core shared env (.ADDI rd .x30 (.int64 0)) sz =
      (core, shared, .blocked .event) := by
  have hmb : (core.eventMask != 0#32) = true := bne_iff_ne.mpr hm
  have heb : ((core.eventMask &&& shared.aggregatedEvents) == 0#32) = true := beq_iff_eq.mpr he
  have hrb : checkArchReadBlock core shared (.ADDI rd .x30 (.int64 0)) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 from rfl, firstEmptyFifo_zero]
    dsimp only; rw [show archEventRd (.ADDI rd .x30 (.int64 0)) = true from rfl, hmb, heb]; rfl
  unfold stepCoreCleanOp; dsimp only; rw [hrb]

/-- Idiom: `mv rd, x30` (`rd ∈ x1..x15`) returns unmasked `aggregatedEvents` whenever
`eventMask = 0` (E7) or `(eventMask &&& aggregatedEvents) ≠ 0`. -/
theorem stepCoreCleanOp_eventWait_ok (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : core.eventMask = 0#32 ∨ (core.eventMask &&& shared.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADDI rd .x30 (.int64 0)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd shared.aggregatedEvents },
       shared, .stepped) := by
  have ⟨_, _, _, hcw, hwr⟩ := reg_lt16_props hrd16
  have hrb : checkArchReadBlock core shared (.ADDI rd .x30 (.int64 0)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 from rfl, firstEmptyFifo_zero]
    dsimp only; rw [show archEventRd (.ADDI rd .x30 (.int64 0)) = true from rfl]
    rcases hready with h0 | hnz
    · rw [h0]; rfl
    · rw [beq_false_of_ne hnz, Bool.and_false]; rfl
  have hget30 : (archEvalRegs cid core shared env (.ADDI rd .x30 (.int64 0))).get .x30 =
      shared.aggregatedEvents := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    rw [ite_eq_left (by decide : Reg.toNat .x30 ≥ 16), RegFile.get_set_same _ (by intro h; cases h)]
    rfl
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, show archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 from rfl, popMaskedFifos_zero,
    opArchRd_addi hrd0, execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]; dsimp only
  rw [hget30, hcw]; dsimp only; rw [hwr _ _ _ hrd0]

/-- Idiom: `mv rd, x31` (`rd ∈ x1..x15`) reads `{core_id[1:0], env.clkCount[29:0]}`. -/
theorem stepCoreCleanOp_readClkId (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ env.clkCount
    stepCoreCleanOp cid core shared env (.ADDI rd .x31 (.int64 0)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd clkId }, shared, .stepped) := by
  have ⟨_, _, _, hcw, hwr⟩ := reg_lt16_props hrd16
  have hrb : checkArchReadBlock core shared (.ADDI rd .x31 (.int64 0)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl, firstEmptyFifo_zero]; rfl
  have hget31 : (archEvalRegs cid core shared env (.ADDI rd .x31 (.int64 0))).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
    unfold archEvalRegs; dsimp only [opSrcRegs]
    rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16), RegFile.get_set_same _ (by intro h; cases h)]
    rfl
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl, popMaskedFifos_zero,
    opArchRd_addi hrd0, execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]; dsimp only
  rw [hget31, hcw]; dsimp only; rw [hwr _ _ _ hrd0]

/-- Idiom: `mv rd, rs` (`rs < 16`) writing a non-blocking GPIO/mask/event device register
`rd ∈ {x21..x29}` updates via `applyDeviceWrite` and advances `pc`. -/
theorem stepCoreCleanOp_mv_deviceWrite (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock shared env rd = none) (hrs : rs.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (core1, shared1) := applyDeviceWrite core shared rd (core.regs.get rs)
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      ({ core1 with pc := nextPc }, shared1, .stepped) := by
  have ⟨hrb, ham, _⟩ := mv_lt16_readBlock_none core shared rd rs hrs
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs, opArchRd_addi hrd0,
    execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]; dsimp only
  rw [BioRegs.toRegFile_get_lt16 _ hrs, hnb]

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
