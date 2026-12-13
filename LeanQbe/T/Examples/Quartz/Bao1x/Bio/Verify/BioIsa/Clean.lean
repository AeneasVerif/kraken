/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Step
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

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

private theorem extract_append_lo {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' 0 n = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_append, hi]

private theorem extract_append_hi {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).extractLsb' n m = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(n + i < n) := by omega
  simp [BitVec.getLsbD_append, hi, hge]

private theorem extract_append_ge {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (hs : n ≤ s) : (a ++ b).extractLsb' s len = a.extractLsb' (s - n) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(s + i < n) := by omega
  have heq : s + i - n = s - n + i := by omega
  simp [BitVec.getLsbD_append, hi, hge, heq]

private theorem extract_append_lt {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + len ≤ n) : (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : s + i < n := by omega
  simp [BitVec.getLsbD_append, hi, hlt]

private theorem rvOpcode_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encR f7 rs2 rs1 f3 rd op) = op := by
  unfold rvOpcode encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRs1_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encR f7 rs2 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encR
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encR (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs2 (encR f7 rs2 rs1 f3 rd op) = rs2 := by
  unfold rvRs2 encR
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvOpcode_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvOpcode (encI imm12 rs1 f3 rd op) = op := by
  unfold rvOpcode encI
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRs1_encI (imm12 : BitVec 12) (rs1 : BitVec 5) (f3 : BitVec 3)
    (rd : BitVec 5) (op : BitVec 7) : rvRs1 (encI imm12 rs1 f3 rd op) = rs1 := by
  unfold rvRs1 encI
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvOpcode_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvOpcode (encS imm12 rs2 rs1 f3 op) = op := by
  unfold rvOpcode encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRs1_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs1 (encS imm12 rs2 rs1 f3 op) = rs1 := by
  unfold rvRs1 encS
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encS (imm12 : BitVec 12) (rs2 rs1 : BitVec 5) (f3 : BitVec 3)
    (op : BitVec 7) : rvRs2 (encS imm12 rs2 rs1 f3 op) = rs2 := by
  unfold rvRs2 encS
  rw [extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvOpcode_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvOpcode (encB imm13 rs2 rs1 f3) = opBranch := by
  unfold rvOpcode encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvRs1_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs1 (encB imm13 rs2 rs1 f3) = rs1 := by
  unfold rvRs1 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvRs2_encB (imm13 : BitVec 13) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) :
    rvRs2 (encB imm13 rs2 rs1 f3) = rs2 := by
  unfold rvRs2 encB
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_hi]

private theorem rvOpcode_encU (imm20 : BitVec 20) (rd : BitVec 5) (op : BitVec 7) :
    rvOpcode (encU imm20 rd op) = op := by
  unfold rvOpcode encU
  rw [extract_append_lt _ _ (by omega), extract_append_lo]

private theorem rvOpcode_encJ (imm21 : BitVec 21) (rd : BitVec 5) :
    rvOpcode (encJ imm21 rd) = opJal := by
  unfold rvOpcode encJ
  rw [extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega),
    extract_append_lt _ _ (by omega), extract_append_lt _ _ (by omega), extract_append_lo]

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
  · rw [hs] at h; cases h; exact ⟨rfl, by simp [hj]⟩
  · rw [hs] at h; cases h; exact ⟨rfl, hr2⟩
  · rw [hs] at h; cases h

private theorem ports_of_oneSrc {op : Operation} {r1 r2 : Reg}
    (hs : opSrcRegs op = (some r1, none))
    (hj : isJalOp op = false) (hr2 : opRen2 op = false) :
    portsMatchArchSrc op r1 r2 (!isJalOp op) (opRen2 op) := by
  refine ⟨fun s1 h => ?_, fun s2 h => ?_, fun _ _ => hr2⟩
  · rw [hs] at h; cases h; exact ⟨rfl, by simp [hj]⟩
  · rw [hs] at h; cases h

private theorem decodeBranch_ports {w : BitVec 32} {ins : Instr}
    (h : decodeBranch w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ !isFenceOp ins.op = true := by
  unfold decodeBranch at h; dsimp only at h
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  cases h

private theorem decodeLoad_ports {w : BitVec 32} {ins : Instr}
    (h : decodeLoad .RV32 w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧
    (opSrcRegs ins.op).2 = none ∧ !isFenceOp ins.op = true := by
  unfold decodeLoad at h; dsimp only at h
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl⟩
  split at h
  · cases h
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl⟩
  split at h
  · cases h
  cases h

private theorem decodeStore_ports {w : BitVec 32} {ins : Instr}
    (h : decodeStore .RV32 w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ !isFenceOp ins.op = true := by
  unfold decodeStore at h; dsimp only at h
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
  split at h
  · cases h
  cases h

private theorem decodeOpImm_ports {w : BitVec 32} {ins : Instr}
    (h : decodeOpImm .RV32 w = some ins) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧
    (opSrcRegs ins.op).2 = none ∧ !isFenceOp ins.op = true ∧
    (match ins.op with | .SLLI _ _ sh | .SRLI _ _ sh | .SRAI _ _ sh => sh < 32 | _ => True) := by
  unfold decodeOpImm at h; dsimp only at h
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩
  split at h
  · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, trivial⟩
  split at h
  · split at h
    · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, BitVec.isLt _⟩
    · cases h
  split at h
  · split at h
    · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, BitVec.isLt _⟩
    split at h
    · cases h; exact ⟨ports_of_oneSrc rfl rfl rfl, rfl, rfl, BitVec.isLt _⟩
    · cases h
  cases h

private theorem decodeOpReg_ports {w : BitVec 32} {ins : Instr}
    (h : decodeOpReg w = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) ∧ !isFenceOp ins.op = true := by
  unfold decodeOpReg at h; dsimp only at h
  split at h
  · repeat (split at h <;> try (cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩))
  split at h
  · split at h; · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
    split at h; · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
    cases h
  split at h
  · split at h; · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
    split at h; · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
    split at h; · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
    split at h; · cases h; exact ⟨ports_of_twoSrc rfl rfl rfl, rfl⟩
    split at h; · cases h; cases hsup
    split at h; · cases h; cases hsup
    split at h; · cases h; cases hsup
    cases h; cases hsup
  cases h

private theorem decodeMiscMem_ports {w : BitVec 32} {ins : Instr}
    (h : decodeMiscMem w = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 w)) (Reg.ofBitVec5 (rvRs2 w))
      (!isJalOp ins.op) (opRen2 ins.op) := by
  unfold decodeMiscMem at h; dsimp only at h
  by_cases h0 : (rvFunct3 w == 0#3) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
    refine ⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs), fun _ hnf => ?_⟩
    simp [isFenceOp] at hnf
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (rvFunct3 w == 1#3) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (w == 0x0000500f#32) = true
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeAmo_unsupported {w : BitVec 32} {ins : Instr}
    (h : decodeAmo w = some ins) (hsup : isBioSupportedOp ins.op = true) : False := by
  unfold decodeAmo at h; dsimp only at h
  by_cases hf3 : (rvFunct3 w == 2#3) = true
  · simp only [hf3, ↓reduceIte] at h
    by_cases h0 : (w.extractLsb' 27 5 == 0b00010#5) = true
    · simp only [h0, ↓reduceIte] at h
      by_cases hr : (rvRs2 w == 0#5) = true
      · simp only [hr, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (w.extractLsb' 27 5 == 0b00011#5) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (w.extractLsb' 27 5 == 0b00001#5) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (w.extractLsb' 27 5 == 0b00000#5) = true
    · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h4 : (w.extractLsb' 27 5 == 0b00100#5) = true
    · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : (w.extractLsb' 27 5 == 0b01100#5) = true
    · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h6 : (w.extractLsb' 27 5 == 0b01000#5) = true
    · simp only [h6, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h7 : (w.extractLsb' 27 5 == 0b10000#5) = true
    · simp only [h7, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h8 : (w.extractLsb' 27 5 == 0b10100#5) = true
    · simp only [h8, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h9 : (w.extractLsb' 27 5 == 0b11000#5) = true
    · simp only [h9, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h10 : (w.extractLsb' 27 5 == 0b11100#5) = true
    · simp only [h10, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h10, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeSystem_unsupported {w : BitVec 32} {ins : Instr}
    (h : decodeSystem w = some ins) (hsup : isBioSupportedOp ins.op = true) : False := by
  unfold decodeSystem at h; dsimp only at h
  by_cases hf0 : (rvFunct3 w == 0#3) = true
  · simp only [hf0, ↓reduceIte] at h
    by_cases h0 : (w == 0x00000073#32) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (w == 0x00100073#32) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (w == 0x30200073#32) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (w == 0x10500073#32) = true
    · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (rvFunct3 w == 1#3) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (rvFunct3 w == 2#3) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : (rvFunct3 w == 3#3) = true
    · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : (rvFunct3 w == 5#3) = true
    · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h6 : (rvFunct3 w == 6#3) = true
    · simp only [h6, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h7 : (rvFunct3 w == 7#3) = true
    · simp only [h7, ↓reduceIte, Option.some.injEq] at h; subst h; cases hsup
    simp only [h7, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Shift-amount bound satisfied by every instruction decoded by `decode32`/`decode16`. -/
@[expose] def shiftValid (op : Operation) : Prop :=
  match op with
  | .SLLI _ _ sh | .SRLI _ _ sh | .SRAI _ _ sh => sh < 32
  | _ => True

private theorem shiftValid_of_twoSrc {op : Operation} (hr2 : opRen2 op = true) :
    shiftValid op := by
  cases op <;> first | trivial | cases hr2

private theorem shiftValid_of_load {w : BitVec 32} {ins : Instr}
    (h : decodeLoad .RV32 w = some ins) : shiftValid ins.op := by
  unfold decodeLoad at h; dsimp only at h
  split at h; · cases h; trivial
  split at h; · cases h; trivial
  split at h; · cases h; trivial
  split at h; · cases h
  split at h; · cases h; trivial
  split at h; · cases h; trivial
  split at h; · cases h
  cases h

private theorem shiftValid_of_miscMem {w : BitVec 32} {ins : Instr}
    (h : decodeMiscMem w = some ins) : shiftValid ins.op := by
  unfold decodeMiscMem at h; dsimp only at h
  split at h; · cases h; trivial
  split at h; · cases h; trivial
  split at h; · cases h; trivial
  cases h

private theorem decode32_portsMatchArchSrc (word : BitVec 32) (ins : Instr)
    (hdec : decode32 .RV32 word = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op (Reg.ofBitVec5 (rvRs1 word)) (Reg.ofBitVec5 (rvRs2 word))
      (!isJalOp ins.op) (opRen2 ins.op) ∧
    (rvOpcode word ≠ opMiscMem → !isFenceOp ins.op = true) ∧
    shiftValid ins.op := by
  unfold decode32 at hdec; dsimp only at hdec
  by_cases hLui : (rvOpcode word == opLui) = true
  · simp only [hLui, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
    exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl⟩, fun _ => rfl, trivial⟩
  simp only [hLui, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hAuipc : (rvOpcode word == opAuipc) = true
  · simp only [hAuipc, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
    exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl⟩, fun _ => rfl, trivial⟩
  simp only [hAuipc, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hJal : (rvOpcode word == opJal) = true
  · simp only [hJal, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
    exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => rfl⟩, fun _ => rfl, trivial⟩
  simp only [hJal, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hJalr : (rvOpcode word == opJalr) = true
  · simp only [hJalr, ↓reduceIte] at hdec
    by_cases hf : (rvFunct3 word == 0#3) = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
      exact ⟨ports_of_oneSrc rfl rfl rfl, fun _ => rfl, trivial⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
  simp only [hJalr, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hBr : (rvOpcode word == opBranch) = true
  · simp only [hBr, ↓reduceIte] at hdec
    have ⟨hp, hnf⟩ := decodeBranch_ports hdec
    have hsh : shiftValid ins.op := by
      unfold decodeBranch at hdec; dsimp only at hdec
      repeat (split at hdec <;> try (cases hdec; trivial))
      cases hdec
    exact ⟨hp, fun _ => hnf, hsh⟩
  simp only [hBr, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hLd : (rvOpcode word == opLoad) = true
  · simp only [hLd, ↓reduceIte] at hdec
    have ⟨hp, _, hnf⟩ := decodeLoad_ports hdec
    exact ⟨hp, fun _ => hnf, shiftValid_of_load hdec⟩
  simp only [hLd, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hSt : (rvOpcode word == opStore) = true
  · simp only [hSt, ↓reduceIte] at hdec
    have ⟨hp, hnf⟩ := decodeStore_ports hdec
    have hsh : shiftValid ins.op := by
      unfold decodeStore at hdec; dsimp only at hdec
      split at hdec; · cases hdec; trivial
      split at hdec; · cases hdec; trivial
      split at hdec; · cases hdec; trivial
      split at hdec; · cases hdec
      cases hdec
    exact ⟨hp, fun _ => hnf, hsh⟩
  simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hImm : (rvOpcode word == opImm) = true
  · simp only [hImm, ↓reduceIte] at hdec
    have ⟨hp, _, hnf, hsh⟩ := decodeOpImm_ports hdec
    exact ⟨hp, fun _ => hnf, hsh⟩
  simp only [hImm, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hImm32 : (rvOpcode word == opImm32) = true
  · simp only [hImm32, ↓reduceIte, decodeOpImm32] at hdec; cases hdec
  simp only [hImm32, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hReg : (rvOpcode word == opReg) = true
  · simp only [hReg, ↓reduceIte] at hdec
    have ⟨hp, hnf⟩ := decodeOpReg_ports hdec hsup
    have hsh : shiftValid ins.op := by
      apply shiftValid_of_twoSrc
      unfold decodeOpReg at hdec; dsimp only at hdec
      by_cases h0 : (rvFunct7 word == 0#7) = true
      · simp only [h0, ↓reduceIte] at hdec
        repeat (split at hdec <;> try (cases hdec; rfl))
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hdec
      by_cases h1 : (rvFunct7 word == 0b0100000#7) = true
      · simp only [h1, ↓reduceIte] at hdec
        split at hdec; · cases hdec; rfl
        split at hdec; · cases hdec; rfl
        cases hdec
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdec
      by_cases h2 : (rvFunct7 word == 1#7) = true
      · simp only [h2, ↓reduceIte] at hdec
        split at hdec; · cases hdec; rfl
        split at hdec; · cases hdec; rfl
        split at hdec; · cases hdec; rfl
        split at hdec; · cases hdec; rfl
        split at hdec; · cases hdec; cases hsup
        split at hdec; · cases hdec; cases hsup
        split at hdec; · cases hdec; cases hsup
        cases hdec; cases hsup
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
    exact ⟨hp, fun _ => hnf, hsh⟩
  simp only [hReg, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hReg32 : (rvOpcode word == opReg32) = true
  · simp only [hReg32, ↓reduceIte, decodeOpReg32] at hdec; cases hdec
  simp only [hReg32, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hMM : (rvOpcode word == opMiscMem) = true
  · simp only [hMM, ↓reduceIte] at hdec
    have hEq : rvOpcode word = opMiscMem := beq_iff_eq.mp hMM
    exact ⟨decodeMiscMem_ports hdec hsup, fun hne => absurd hEq hne, shiftValid_of_miscMem hdec⟩
  simp only [hMM, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hAmo : (rvOpcode word == opAmo) = true
  · simp only [hAmo, ↓reduceIte] at hdec
    exact (decodeAmo_unsupported hdec hsup).elim
  simp only [hAmo, Bool.false_eq_true, ↓reduceIte] at hdec
  by_cases hSys : (rvOpcode word == opSystem) = true
  · simp only [hSys, ↓reduceIte] at hdec
    exact (decodeSystem_unsupported hdec hsup).elim
  simp only [hSys, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec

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
    · simp only [opImm, opLui, opAuipc, opJal, opJalr, opBranch, opLoad, opStore,
        beq_self_eq_true, ↓reduceIte] at hd
      exact (decodeOpImm_ports (by simpa using hd)).2.1
    · simp only [opLoad, opLui, opAuipc, opJal, opJalr, opBranch,
        beq_self_eq_true, ↓reduceIte] at hd
      exact (decodeLoad_ports (by simpa using hd)).2.1
    · simp only [opJalr, opLui, opAuipc, opJal, beq_self_eq_true, ↓reduceIte] at hd
      have hd' : (if rvFunct3 (encI i r f d opJalr) == 0#3 then
          some ⟨.JALR (Reg.ofBitVec5 (rvRd (encI i r f d opJalr)))
                      (Reg.ofBitVec5 (rvRs1 (encI i r f d opJalr)))
                      (.int64 (rvImmI (encI i r f d opJalr)))⟩ else none) = some ins := by
        simpa using hd
      split at hd'
      · cases hd'; rfl
      · cases hd'
  refine ⟨fun s1 hs1 => hr1 ▸ hpm.1 s1 hs1,
          fun s2 hs2 => (by rw [hno2] at hs2; cases hs2),
          hpm.2.2⟩

private theorem rvc_ports_of_encJ {imm21 : BitVec 21} {rd : BitVec 5} {r1 r2 : Reg} {ins : Instr}
    (hd : decode32 .RV32 (encJ imm21 rd) = some ins) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  unfold decode32 at hd; dsimp only at hd; rw [rvOpcode_encJ] at hd
  have hEq : some ⟨.JAL (Reg.ofBitVec5 (rvRd (encJ imm21 rd)))
                        (.int64 (rvImmJ (encJ imm21 rd)))⟩ = some ins := by
    simpa [opJal, opLui, opAuipc] using hd
  cases hEq
  exact ⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs), fun _ _ => rfl⟩

private theorem rvc_ports_of_encU_lui {imm20 : BitVec 20} {rd : BitVec 5}
    {r1 r2 : Reg} {ins : Instr}
    (hd : decode32 .RV32 (encU imm20 rd opLui) = some ins) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  unfold decode32 at hd; dsimp only at hd; rw [rvOpcode_encU] at hd
  have hEq : some ⟨.LUI (Reg.ofBitVec5 (rvRd (encU imm20 rd opLui)))
                        (.int64 (rvImmU (encU imm20 rd opLui)))⟩ = some ins := by
    simpa using hd
  cases hEq
  exact ⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs), fun _ _ => rfl⟩

private theorem rvc_ports_of_twoSrc_word {w : BitVec 32} {r1 r2 : Reg} {ins : Instr}
    (hr1 : r1 = Reg.ofBitVec5 (rvRs1 w)) (hr2 : r2 = Reg.ofBitVec5 (rvRs2 w))
    (hd : decode32 .RV32 w = some ins) (hsup : isBioSupportedOp ins.op = true) :
    portsMatchArchSrc ins.op r1 r2 (!isJalOp ins.op) (opRen2 ins.op) := by
  have ⟨hpm, _, _⟩ := decode32_portsMatchArchSrc w ins hd hsup
  rw [hr1, hr2]; exact hpm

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
    unfold rvcDecodedRs
    by_cases hop0 : (c.extractLsb' 0 2 == 0#2) = true
    · simp only [hop0, ↓reduceIte] at hdec ⊢
      by_cases hf0 : (c.extractLsb' 13 3 == 0#3) = true
      · simp only [hf0, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
      simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf2 : (c.extractLsb' 13 3 == 2#3) = true
      · simp only [hf2, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encI (Or.inr (Or.inl rfl)) rfl hdec hsup
      simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encS]) (by rw [rvRs2_encS]) hdec hsup
    simp only [hop0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
    by_cases hop1 : (c.extractLsb' 0 2 == 1#2) = true
    · simp only [hop1, ↓reduceIte] at hdec ⊢
      by_cases hf0 : (c.extractLsb' 13 3 == 0#3) = true
      · simp only [hf0, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
      simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf1 : (c.extractLsb' 13 3 == 1#3) = true
      · simp only [hf1, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encJ hdec
      simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf2 : (c.extractLsb' 13 3 == 2#3) = true
      · simp only [hf2, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
      simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf3 : (c.extractLsb' 13 3 == 3#3) = true
      · simp only [hf3, ↓reduceIte] at hdec ⊢
        by_cases hrd2 : (c.extractLsb' 7 5 == 2#5) = true
        · simp only [hrd2, ↓reduceIte] at hdec ⊢
          exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
        simp only [hrd2, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encU_lui hdec
      simp only [hf3, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf4 : (c.extractLsb' 13 3 == 4#3) = true
      · simp only [hf4, ↓reduceIte] at hdec ⊢
        by_cases hs0 : (c.extractLsb' 10 2 == 0#2) = true
        · simp only [hs0, Bool.true_or, ↓reduceIte] at hdec ⊢
          exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
        simp only [hs0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
        by_cases hs1 : (c.extractLsb' 10 2 == 1#2) = true
        · simp only [hs1, ↓reduceIte] at hdec ⊢
          exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
        simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
        by_cases hs2 : (c.extractLsb' 10 2 == 2#2) = true
        · simp only [hs2, ↓reduceIte] at hdec ⊢
          exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
        simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encR]) (by rw [rvRs2_encR]) hdec hsup
      simp only [hf4, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf5 : (c.extractLsb' 13 3 == 5#3) = true
      · simp only [hf5, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encJ hdec
      simp only [hf5, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encB]) (by rw [rvRs2_encB]; rfl) hdec hsup
    simp only [hop1, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
    by_cases hop2 : (c.extractLsb' 0 2 == 2#2) = true
    · simp only [hop2, ↓reduceIte] at hdec ⊢
      by_cases hf0 : (c.extractLsb' 13 3 == 0#3) = true
      · simp only [hf0, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encI (Or.inl rfl) rfl hdec hsup
      simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf2 : (c.extractLsb' 13 3 == 2#3) = true
      · simp only [hf2, ↓reduceIte] at hdec ⊢
        exact rvc_ports_of_encI (Or.inr (Or.inl rfl)) rfl hdec hsup
      simp only [hf2, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      by_cases hf4 : (c.extractLsb' 13 3 == 4#3) = true
      · simp only [hf4, ↓reduceIte] at hdec ⊢
        by_cases hrs2 : (c.extractLsb' 2 5 == 0#5) = true
        · simp only [hrs2, ↓reduceIte] at hdec ⊢
          by_cases hb12 : (c.extractLsb' 12 1 != 0#1) = true
          · simp only [hb12, ↓reduceIte] at hdec ⊢
            by_cases hrd0 : (c.extractLsb' 7 5 != 0#5) = true
            · simp only [hrd0, ↓reduceIte] at hdec ⊢
              exact rvc_ports_of_encI (Or.inr (Or.inr rfl)) rfl hdec hsup
            · simp only [hrd0, Bool.false_eq_true, ↓reduceIte] at hdec
              have heb : decode32 .RV32 0x00100073#32 = some ⟨.EBREAK⟩ := rfl
              change decode32 .RV32 0x00100073#32 = some ins at hdec
              rw [heb] at hdec; cases hdec; cases hsup
          · simp only [hb12, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
            exact rvc_ports_of_encI (Or.inr (Or.inr rfl)) rfl hdec hsup
        · simp only [hrs2, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
          have hb12_eq : (c.extractLsb' 12 1 != 0#1) = c.getLsbD 12 := by
            have h0 : (c.extractLsb' 12 1).getLsbD 0 = c.getLsbD 12 := by simp
            cases hbit : c.getLsbD 12
            · rw [hbit] at h0
              have hz : c.extractLsb' 12 1 = 0#1 := by
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                have : k = 0 := by omega
                subst this; simpa using h0
              simp [hz]
            · rw [hbit] at h0
              have ho : c.extractLsb' 12 1 = 1#1 := by
                apply BitVec.eq_of_getLsbD_eq; intro k hk
                have : k = 0 := by omega
                subst this; simpa using h0
              simp [ho]
          rw [hb12_eq] at hdec
          cases hc12 : c.getLsbD 12
          · simp only [hc12, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
            exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encR]; rfl) (by rw [rvRs2_encR]) hdec hsup
          · simp only [hc12, ↓reduceIte] at hdec ⊢
            exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encR]) (by rw [rvRs2_encR]) hdec hsup
      simp only [hf4, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      exact rvc_ports_of_twoSrc_word (by rw [rvRs1_encS]; rfl) (by rw [rvRs2_encS]) hdec hsup
    · unfold rvcLegal at hleg
      simp only [hop0, hop1, hop2, Bool.false_eq_true, ↓reduceIte] at hleg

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
  by_cases h32 : (lo16.extractLsb' 0 2 == 3#2) = true
  · simp only [h32, ↓reduceIte] at hdec
    cases hd : decode32 .RV32 full32 with
    | none => rw [hd] at hdec; cases hdec
    | some ins =>
      rw [hd] at hdec; dsimp only at hdec
      cases hsup : isBioSupportedOp ins.op with
      | false => simp [hsup] at hdec
      | true =>
        simp only [hsup, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
        subst hdec
        have ⟨hpm, _, hsh⟩ := decode32_portsMatchArchSrc full32 ins hd hsup
        refine ⟨hsup, hpm, Or.inr rfl, ?_, hsh⟩
        intro hnf; rcases ins with ⟨op⟩
        cases op <;> first | rfl | exact absurd rfl hnf
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hdec
    cases hd : decode16 .RV32 lo16 with
    | none => rw [hd] at hdec; cases hdec
    | some ins =>
      rw [hd] at hdec; dsimp only at hdec
      cases hsup : isBioSupportedOp ins.op with
      | false => simp [hsup] at hdec
      | true =>
        simp only [hsup, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
        subst hdec
        have hsh : shiftValid ins.op := by
          unfold decode16 at hd
          cases hex : expandRvc .RV32 lo16 with
          | none => rw [hex] at hd; cases hd
          | some w =>
            rw [hex] at hd
            exact (decode32_portsMatchArchSrc w ins hd hsup).2.2
        refine ⟨hsup, rvcDecodedRs_agrees_with_expandRvc_used_operands lo16 ins hd hsup,
                Or.inl rfl, ?_, hsh⟩
        intro hnf; rcases ins with ⟨op⟩
        cases op <;> first | rfl | exact absurd rfl hnf

/-! ## 4. Datapath Totality (`execBioDatapathOp_isSome_of_supported`) -/

private theorem mem_loadInt_empty (addr : BitVec 32) (mw : MemWidth) :
    _root_.Mem.loadInt (∅ : _root_.Mem 32) addr mw.bytes = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases mw <;> simp [List.range, List.range.loop]

private theorem evalBioEffects_load_aligned {cid : CoreId} {shared : BioSharedState}
    {s : Kraken.RISCV.MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32}
    (hdmem : s.dmem = ∅) (hal : isAligned mw addr = true)
    (hret : ∀ v, (evalBioEffects cid shared (ret v { s with dmem := ∅ })).isSome = true) :
    (evalBioEffects cid shared (s.load addr mw ret)).isSome = true := by
  unfold MachineData.load
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdmem]
  have hnone := mem_loadInt_empty addr mw
  unfold Kraken.require_access; dsimp only
  split
  · dsimp only [evalBioEffects]; rw [hnone]; exact hret _
  · dsimp only [evalBioEffects]; rw [hnone]; exact hret _

private theorem evalBioEffects_store_aligned {cid : CoreId} {shared : BioSharedState}
    {s : Kraken.RISCV.MachineData 32} {addr : BitVec 32} {mw : MemWidth} {v : mw.type}
    {ret : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32}
    (hdmem : s.dmem = ∅) (hal : isAligned mw addr = true)
    (hret : ∀ sh', (evalBioEffects cid sh' (ret { s with dmem := ∅ })).isSome = true) :
    (evalBioEffects cid shared (s.store addr v ret)).isSome = true := by
  unfold MachineData.store
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdmem]
  have hnone := mem_loadInt_empty addr mw
  unfold Kraken.require_access; dsimp only
  split
  · dsimp only [evalBioEffects]; rw [hnone]; exact hret _
  · dsimp only [evalBioEffects]; rw [hnone]; exact hret _

/-- **Datapath Totality (`execBioDatapathOp_isSome_of_supported`):**
For every BIO-supported instruction (`shiftValid op`), `execBioDatapathOp` always returns
`some _`. Hence the fail-closed `none` arm in `stepCore` is unreachable. -/
theorem execBioDatapathOp_isSome_of_supported
    (cid : CoreId) (shared : BioSharedState) (evalRegs : RegFile 32)
    (pc32 : BitVec 32) (op : Operation) (sz : Nat) (rd? : Option Reg)
    (hsup : isBioSupportedOp op = true) (hsh : shiftValid op) :
    (execBioDatapathOp cid shared evalRegs pc32 op sz rd?).isSome = true := by
  unfold execBioDatapathOp
  cases op with
  | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | FENCE _ _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects]; rfl
  | BEQ rs1 rs2 _ =>
    dsimp only [Operation.interp]
    cases hbr : (evalRegs.get rs1 == evalRegs.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BNE rs1 rs2 _ =>
    dsimp only [Operation.interp]
    cases hbr : (evalRegs.get rs1 != evalRegs.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BLT rs1 rs2 _ =>
    dsimp only [Operation.interp]
    cases hbr : (evalRegs.get rs1).slt (evalRegs.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BGE rs1 rs2 _ =>
    dsimp only [Operation.interp]
    cases hbr : (evalRegs.get rs1).slt (evalRegs.get rs2) <;>
      (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
         evalBioEffects]; rfl)
  | BLTU rs1 rs2 _ =>
    dsimp only [Operation.interp]
    cases hbr : (evalRegs.get rs1).ult (evalRegs.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BGEU rs1 rs2 _ =>
    dsimp only [Operation.interp]
    cases hbr : (evalRegs.get rs1).ult (evalRegs.get rs2) <;>
      (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
         evalBioEffects]; rfl)
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    have hd : decide (sh < 32) = true := decide_eq_true hsh
    dsimp only [Operation.interp, Config.bits, Xlen.bits]
    rw [hd]; rfl
  | LB rd src =>
    letI : Kraken.Labels := ⟨fun _ => none⟩
    dsimp only [Operation.interp]
    have hs := evalBioEffects_load_aligned (cid := cid) (shared := shared)
      (s := { regs := evalRegs, dmem := ∅, csrs := {} })
      (addr := src.eval evalRegs ⟨Int64.ofBitVec (pc32.zeroExtend 64),
        Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      (mw := .W8)
      (ret := fun val s' => s'.setReg rd (val.signExtend 32) fun d' =>
        .done ⟨d', Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      rfl rfl (fun _ => rfl)
    cases h : evalBioEffects cid shared _ with
    | some _ => rfl
    | none => rw [h] at hs; cases hs
  | LBU rd src =>
    letI : Kraken.Labels := ⟨fun _ => none⟩
    dsimp only [Operation.interp]
    have hs := evalBioEffects_load_aligned (cid := cid) (shared := shared)
      (s := { regs := evalRegs, dmem := ∅, csrs := {} })
      (addr := src.eval evalRegs ⟨Int64.ofBitVec (pc32.zeroExtend 64),
        Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      (mw := .W8)
      (ret := fun val s' => s'.setReg rd (val.zeroExtend 32) fun d' =>
        .done ⟨d', Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      rfl rfl (fun _ => rfl)
    cases h : evalBioEffects cid shared _ with
    | some _ => rfl
    | none => rw [h] at hs; cases hs
  | LH _ src | LHU _ src | LW _ src =>
    dsimp only [Operation.interp]
    cases evalBioEffects cid shared _ <;> rfl
  | SB rs2 dst =>
    letI : Kraken.Labels := ⟨fun _ => none⟩
    dsimp only [Operation.interp]
    have hs := evalBioEffects_store_aligned (cid := cid) (shared := shared)
      (s := { regs := evalRegs, dmem := ∅, csrs := {} })
      (addr := dst.eval evalRegs ⟨Int64.ofBitVec (pc32.zeroExtend 64),
        Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      (mw := .W8) (v := (evalRegs.get rs2).setWidth 8)
      (ret := fun d' =>
        .done ⟨d', Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)⟩)
      rfl rfl (fun _ => rfl)
    cases h : evalBioEffects cid shared _ with
    | some _ => rfl
    | none => rw [h] at hs; cases hs
  | SH _ dst | SW _ dst =>
    dsimp only [Operation.interp]
    cases evalBioEffects cid shared _ <;> rfl
  | _ => cases hsup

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
  by_cases hf : isFenceOp d.instr.op = true
  · have href := bioWellFormedInstr_implies_refinable hwf
    unfold bioRefinableInstr at href
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at href
    have hnone : d.rd.isSome = false := by
      rcases href.1.1.1.2 with h1 | h2
      · rw [hf] at h1; cases h1
      · exact h2
    cases hd : d.rd with
    | some _ => rw [hd] at hnone; cases hnone
    | none =>
      rcases d with ⟨⟨op⟩, _, _, _, _, _, _⟩
      cases op <;> first | rfl | cases hf
  · exact (bioDecode_spec hdec).2.2.2.1 (by simp [hf])

private theorem regToFifo_none_iff_mask_zero (r : Reg) :
    (regToFifo? r).isSome = false ↔ fifoMaskOfReg r = 0#4 := by
  cases r <;> decide

private theorem bioFifoRdMask_of_ports (d : DecodedBioInstr)
    (hnoClob : !(!d.ren2 && d.ren1 && d.raddr1 == d.raddr2 &&
      (regToFifo? d.raddr1).isSome) = true) :
    bioFifoRdMask d =
      (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) |||
      (if d.ren2 then fifoMaskOfReg d.raddr2 else 0#4) := by
  have hm1_eq : (match d.raddr1 with
      | .x16 => if d.ren1 then 0b0001#4 else 0#4
      | .x17 => if d.ren1 then 0b0010#4 else 0#4
      | .x18 => if d.ren1 then 0b0100#4 else 0#4
      | .x19 => if d.ren1 then 0b1000#4 else 0#4
      | _    => 0#4) = (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) := by
    cases d.ren1 <;> cases d.raddr1 <;> rfl
  have hm1_and15 : ∀ m : BitVec 4, m &&& 15#4 = m := fun m => by
    change m &&& BitVec.allOnes 4 = m; exact BitVec.and_allOnes
  have hbody : bioFifoRdMask d =
      if d.ren2 then
        (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) ||| fifoMaskOfReg d.raddr2
      else
        (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) &&& ~~~(fifoMaskOfReg d.raddr2) := by
    unfold bioFifoRdMask
    cases h1 : d.ren1 <;> cases h2 : d.ren2 <;> cases hr2 : d.raddr2 <;>
      cases hr1 : d.raddr1 <;>
      first | rfl | (simp [fifoMaskOfReg, hm1_and15])
  rw [hbody]
  have hdisj : ∀ (r1 r2 : Reg), r1 ≠ r2 →
      fifoMaskOfReg r1 &&& ~~~(fifoMaskOfReg r2) = fifoMaskOfReg r1 := by
    intro r1 r2 hne
    cases r1 with
    | x16 | x17 | x18 | x19 =>
      cases r2 with
      | x16 | x17 | x18 | x19 => first | exact absurd rfl hne | decide
      | _ => decide
    | _ => simp [fifoMaskOfReg]
  cases hren2 : d.ren2
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    cases hren1 : d.ren1
    · simp
    · simp only [↓reduceIte]
      by_cases heq : d.raddr1 = d.raddr2
      · rw [hren2, hren1, heq] at hnoClob
        have hnf : (regToFifo? d.raddr2).isSome = false := by
          cases h2 : (regToFifo? d.raddr2).isSome
          · rfl
          · have hbeq : (d.raddr2 == d.raddr2) = true := by cases d.raddr2 <;> rfl
            simp [h2, hbeq] at hnoClob
        have hz := (regToFifo_none_iff_mask_zero d.raddr2).mp hnf
        rw [heq, hz]; simp
      · exact hdisj d.raddr1 d.raddr2 heq
  · rfl

private theorem bioDecode_ren1_eq_not_isJal {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d) :
    d.ren1 = !isJalOp d.instr.op := by
  unfold bioDecode at hdec
  split at hdec
  · cases hd : decode32 .RV32 full32 <;> rw [hd] at hdec <;> try cases hdec
    dsimp only at hdec; split at hdec; · cases hdec
    cases hdec; rfl
  · cases hd : decode16 .RV32 lo16 <;> rw [hd] at hdec <;> try cases hdec
    dsimp only at hdec; split at hdec; · cases hdec
    cases hdec; rfl

private theorem bioFifoRdMask_eq_arch_of_wf {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d)
    (hwf : bioWellFormedInstr d = true) :
    bioFifoRdMask d = archFifoRdMask d.instr.op := by
  have hspec := bioDecode_spec hdec
  have hwf' := hwf
  unfold bioWellFormedInstr at hwf'
  simp only [Bool.and_eq_true] at hwf'
  have hclob := hwf'.1.2
  have hu := hwf'.1.1.2
  have hf := hwf'.2
  rw [bioFifoRdMask_of_ports d hclob]
  unfold archFifoRdMask; dsimp only
  have h1 : (if d.ren1 then fifoMaskOfReg d.raddr1 else 0#4) =
      match (opSrcRegs d.instr.op).1 with | some r => fifoMaskOfReg r | none => 0#4 := by
    cases hs1 : (opSrcRegs d.instr.op).1 with
    | some s1 =>
      obtain ⟨hr1, hren1⟩ := hspec.2.1.1 s1 hs1
      simp [hr1, hren1]
    | none =>
      cases hop : d.instr.op with
      | LUI _ _ | AUIPC _ _ =>
        rw [hop] at hu
        have hu1 := ((Bool.and_eq_true _ _).mp hu).1
        have hm : fifoMaskOfReg d.raddr1 = 0#4 :=
          (regToFifo_none_iff_mask_zero d.raddr1).mp (by simpa using hu1)
        simp [hm]
      | JAL _ _ =>
        have hren1 := bioDecode_ren1_eq_not_isJal hdec
        rw [hop] at hren1; simp [hren1, isJalOp]
      | FENCE _ _ =>
        rw [hop] at hf; simp only [isFenceOp, ↓reduceIte, Bool.and_eq_true] at hf
        have hm : fifoMaskOfReg d.raddr1 = 0#4 :=
          (regToFifo_none_iff_mask_zero d.raddr1).mp (by simpa using hf.1.1.1)
        simp [hm]
      | _ =>
        rw [hop] at hs1
        have hsup := hspec.1; rw [hop] at hsup
        dsimp only [isBioSupportedOp, opSrcRegs] at hsup hs1
        contradiction
  have h2 : (if d.ren2 then fifoMaskOfReg d.raddr2 else 0#4) =
      match (opSrcRegs d.instr.op).2 with | some r => fifoMaskOfReg r | none => 0#4 := by
    cases hs2 : (opSrcRegs d.instr.op).2 with
    | some s2 =>
      obtain ⟨hr2, hren2⟩ := hspec.2.1.2.1 s2 hs2
      simp [hr2, hren2]
    | none =>
      by_cases hfen : isFenceOp d.instr.op = true
      · simp only [hfen, ↓reduceIte, Bool.and_eq_true] at hf
        have hm : fifoMaskOfReg d.raddr2 = 0#4 :=
          (regToFifo_none_iff_mask_zero d.raddr2).mp (by simpa using hf.1.2)
        simp [hm]
      · have hren2 := hspec.2.1.2.2 hs2 (by simp [hfen])
        simp [hren2]
  rw [h1, h2]
  rfl

private theorem bioEventRd_eq_arch_of_wf {lo16 : BitVec 16} {full32 : BitVec 32}
    {d : DecodedBioInstr} (hdec : bioDecode lo16 full32 = some d)
    (hwf : bioWellFormedInstr d = true) :
    bioEventRd d = archEventRd d.instr.op := by
  have hspec := bioDecode_spec hdec
  have hwf' := hwf
  unfold bioWellFormedInstr at hwf'
  simp only [Bool.and_eq_true] at hwf'
  have hu := hwf'.1.1.2
  have hf := hwf'.2
  unfold bioEventRd archEventRd
  have h1 : (d.ren1 && (d.raddr1 == .x30)) = ((opSrcRegs d.instr.op).1 == some .x30) := by
    cases hs1 : (opSrcRegs d.instr.op).1 with
    | some s1 =>
      obtain ⟨hr1, hren1⟩ := hspec.2.1.1 s1 hs1
      simp [hr1, hren1]
    | none =>
      cases hop : d.instr.op with
      | LUI _ _ | AUIPC _ _ =>
        rw [hop] at hu
        have hne : (d.raddr1 == .x30) = false := by
          have := ((Bool.and_eq_true _ _).mp hu).2
          simpa [bne] using this
        simp [hne]
      | JAL _ _ =>
        have hren1 := bioDecode_ren1_eq_not_isJal hdec
        rw [hop] at hren1; simp [hren1, isJalOp]
      | FENCE _ _ =>
        rw [hop] at hf; simp only [isFenceOp, ↓reduceIte, Bool.and_eq_true] at hf
        have hne : (d.raddr1 == .x30) = false := by simpa [bne] using hf.1.1.2
        simp [hne]
      | _ =>
        rw [hop] at hs1
        have hsup := hspec.1; rw [hop] at hsup
        dsimp only [isBioSupportedOp, opSrcRegs] at hsup hs1
        contradiction
  have h2 : (d.ren2 && (d.raddr2 == .x30)) = ((opSrcRegs d.instr.op).2 == some .x30) := by
    cases hs2 : (opSrcRegs d.instr.op).2 with
    | some s2 =>
      obtain ⟨hr2, hren2⟩ := hspec.2.1.2.1 s2 hs2
      simp [hr2, hren2]
    | none =>
      by_cases hfen : isFenceOp d.instr.op = true
      · simp only [hfen, ↓reduceIte, Bool.and_eq_true] at hf
        have hne : (d.raddr2 == .x30) = false := by simpa [bne] using hf.2
        simp [hne]
      · have hren2 := hspec.2.1.2.2 hs2 (by simp [hfen])
        simp [hren2]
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
      16 ≤ r.toNat → s.toNat < 16 → (rf.set r v).get s = rf.get s := by
    intro rf r s v hr hs
    have hne : r ≠ s := fun heq => by subst heq; omega
    exact RegFile.get_set_of_ne rf hne v
  have hget_ge : ∀ (r : Reg), 16 ≤ r.toNat → r ≠ .x0 := by
    intro r hr heq; subst heq; simp [Reg.toNat] at hr
  have hbuild : ∀ (r : Reg), (r = d.raddr1 ∨ r = d.raddr2) →
      (buildKrakenEvalRegs cid core shared env d).get r =
        if r.toNat ≥ 16 then readBioReg cid core shared env r else core.regs.get r := by
    intro r hr
    unfold buildKrakenEvalRegs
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
    · have hlt : r.toNat < 16 := by omega
      simp only [h16, ↓reduceIte]
      by_cases h2 : d.raddr2.toNat ≥ 16
      · simp only [h2, ↓reduceIte]
        rw [hget_lt _ _ _ _ h2 hlt]
        by_cases h1 : d.raddr1.toNat ≥ 16
        · simp only [h1, ↓reduceIte]; rw [hget_lt _ _ _ _ h1 hlt, BioRegs.toRegFile_get_lt16 _ hlt]
        · simp only [h1, ↓reduceIte, BioRegs.toRegFile_get_lt16 _ hlt]
      · simp only [h2, ↓reduceIte]
        by_cases h1 : d.raddr1.toNat ≥ 16
        · simp only [h1, ↓reduceIte]; rw [hget_lt _ _ _ _ h1 hlt, BioRegs.toRegFile_get_lt16 _ hlt]
        · simp only [h1, ↓reduceIte, BioRegs.toRegFile_get_lt16 _ hlt]
  have harch : ∀ (r : Reg),
      ((opSrcRegs d.instr.op).1 = some r ∨ (opSrcRegs d.instr.op).2 = some r) →
      (archEvalRegs cid core shared env d.instr.op).get r =
        if r.toNat ≥ 16 then readBioReg cid core shared env r else core.regs.get r := by
    intro r hr
    unfold archEvalRegs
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
      · rw [h2]; dsimp only
        simp only [h16, ↓reduceIte, RegFile.get_set_same _ (hget_ge _ h16)]
    · have hlt : r.toNat < 16 := by omega
      simp only [h16, ↓reduceIte]
      have hstep : ∀ (rf : RegFile 32) (s? : Option Reg),
          (match s? with
           | some s => if s.toNat ≥ 16 then rf.set s (readBioReg cid core shared env s) else rf
           | none => rf).get r = rf.get r := by
        intro rf s?
        cases s? with
        | none => rfl
        | some s =>
          by_cases hsg : s.toNat ≥ 16
          · simp only [hsg, ↓reduceIte]; exact hget_lt _ _ _ _ hsg hlt
          · simp only [hsg, ↓reduceIte]
      rw [hstep, hstep, BioRegs.toRegFile_get_lt16 _ hlt]
  refine ⟨fun s1 hs1 => ?_, fun s2 hs2 => ?_⟩
  · have hr1 := (hspec.2.1.1 s1 hs1).1
    rw [hbuild s1 (Or.inl hr1.symm), harch s1 (Or.inl hs1)]
  · have hr2 := (hspec.2.1.2.1 s2 hs2).1
    rw [hbuild s2 (Or.inr hr2.symm), harch s2 (Or.inr hs2)]

private theorem map_rd_setReg_eq (rd : Reg) (rf₁ rf₂ : RegFile 32) (v : BitVec 32) :
    (if rd == .x0 then none else some rd).map (fun r => (rf₁.set rd v).get r) =
    (if rd == .x0 then none else some rd).map (fun r => (rf₂.set rd v).get r) := by
  cases rd <;> rfl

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
  unfold Kraken.require_access; dsimp only
  split <;> (dsimp only [evalBioEffects]; rw [mem_loadInt_empty]; rfl)

private theorem evalBioEffects_load_unaligned_none {cid : CoreId} {shared : BioSharedState}
    (rf : RegFile 32) (addr : BitVec 32) (mw : MemWidth)
    (hal : isAligned mw addr = false)
    (ret : mw.type → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (MachineData.load { regs := rf, dmem := ∅, csrs := {} } addr mw ret) = none := by
  unfold MachineData.load
  simp only [hal, Bool.not_false, ↓reduceIte, evalBioEffects]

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
  unfold Kraken.require_access; dsimp only
  split <;> (dsimp only [evalBioEffects]; rw [mem_loadInt_empty]; rfl)

private theorem evalBioEffects_store_unaligned_none {cid : CoreId} {shared : BioSharedState}
    (rf : RegFile 32) (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    (hal : isAligned mw addr = false)
    (ret : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared
      (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) = none := by
  unfold MachineData.store
  simp only [hal, Bool.not_false, ↓reduceIte, evalBioEffects]

private theorem execBioDatapathOp_congr_regs (cid : CoreId) (shared : BioSharedState)
    (rf₁ rf₂ : RegFile 32) (pc32 : BitVec 32) (op : Operation) (sz : Nat)
    (hsup : isBioSupportedOp op = true)
    (h1 : ∀ s1, (opSrcRegs op).1 = some s1 → rf₁.get s1 = rf₂.get s1)
    (h2 : ∀ s2, (opSrcRegs op).2 = some s2 → rf₁.get s2 = rf₂.get s2) :
    execBioDatapathOp cid shared rf₁ pc32 op sz (opArchRd op) =
      execBioDatapathOp cid shared rf₂ pc32 op sz (opArchRd op) := by
  unfold execBioDatapathOp
  cases op with
  | LUI rd _ | AUIPC rd _ | JAL rd _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte]
    rw [map_rd_setReg_eq rd rf₁ rf₂]
  | JALR rd rs1 _ =>
    have hs1 := h1 rs1 rfl
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, hs1]
    rw [map_rd_setReg_eq rd rf₁ rf₂]
  | BEQ rs1 rs2 _ =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [isFenceOp, hs1, hs2]
    cases hbr : (rf₂.get rs1 == rf₂.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BNE rs1 rs2 _ =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [isFenceOp, hs1, hs2]
    cases hbr : (rf₂.get rs1 != rf₂.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BLT rs1 rs2 _ =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [isFenceOp, hs1, hs2]
    cases hbr : (rf₂.get rs1).slt (rf₂.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BGE rs1 rs2 _ =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [isFenceOp, hs1, hs2]
    cases hbr : (rf₂.get rs1).slt (rf₂.get rs2) <;>
      (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
         evalBioEffects]; rfl)
  | BLTU rs1 rs2 _ =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [isFenceOp, hs1, hs2]
    cases hbr : (rf₂.get rs1).ult (rf₂.get rs2) <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, evalBioEffects]; rfl)
  | BGEU rs1 rs2 _ =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, opArchRd, bioDestReg]; simp only [isFenceOp, hs1, hs2]
    cases hbr : (rf₂.get rs1).ult (rf₂.get rs2) <;>
      (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
         evalBioEffects]; rfl)
  | ADDI rd rs1 _ | SLTI rd rs1 _ | SLTIU rd rs1 _
  | XORI rd rs1 _ | ORI rd rs1 _ | ANDI rd rs1 _ =>
    have hs1 := h1 rs1 rfl
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, hs1]
    rw [map_rd_setReg_eq rd rf₁ rf₂]
  | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
    have hs1 := h1 rs1 rfl
    dsimp only [Operation.interp, MachineData.setReg, Config.bits, Xlen.bits]
    cases decide (sh < 32)
    · rfl
    · dsimp only [evalBioEffects, opArchRd, bioDestReg]
      simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, hs1]
      rw [map_rd_setReg_eq rd rf₁ rf₂]
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2 =>
    have hs1 := h1 rs1 rfl; have hs2 := h2 rs2 rfl
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, opArchRd, bioDestReg]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, hs1, hs2]
    rw [map_rd_setReg_eq rd rf₁ rf₂]
  | FENCE _ _ =>
    dsimp only [Operation.interp, evalBioEffects, opArchRd]; rfl
  | LB rd src | LH rd src | LW rd src | LBU rd src | LHU rd src =>
    letI : Kraken.Labels := ⟨fun _ => none⟩
    have hs1 := h1 src.base rfl
    have haddr : ∀ p, src.eval rf₁ p = src.eval rf₂ p := fun p => by
      unfold MemExpr.eval; rw [hs1]
    dsimp only [Operation.interp, opArchRd, bioDestReg]
    simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, haddr]
    cases hal : isAligned _ (src.eval rf₂ _)
    · rw [evalBioEffects_load_unaligned_none rf₁ _ _ hal,
          evalBioEffects_load_unaligned_none rf₂ _ _ hal]
      dsimp only [execMisalignedFallback]; try simp only [haddr]
    · rw [evalBioEffects_load_aligned_val rf₁ _ _ hal,
          evalBioEffects_load_aligned_val rf₂ _ _ hal]
      dsimp only [MachineData.setReg, evalBioEffects]
      rw [map_rd_setReg_eq rd rf₁ rf₂]
  | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
    letI : Kraken.Labels := ⟨fun _ => none⟩
    have hs1 := h1 dst.base rfl; have hs2 := h2 rs2 rfl
    have haddr : ∀ p, dst.eval rf₁ p = dst.eval rf₂ p := fun p => by
      unfold MemExpr.eval; rw [hs1]
    dsimp only [Operation.interp, opArchRd, bioDestReg]
    simp only [isFenceOp, haddr, hs2]
    cases hal : isAligned _ (dst.eval rf₂ _)
    · rw [evalBioEffects_store_unaligned_none rf₁ _ _ hal,
          evalBioEffects_store_unaligned_none rf₂ _ _ hal]
      dsimp only [execMisalignedFallback]; try simp only [haddr, hs2]
    · rw [evalBioEffects_store_aligned_val rf₁ _ _ hal,
          evalBioEffects_store_aligned_val rf₂ _ _ hal]
      rfl
  | _ => cases hsup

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
    rcases opSrcRegs d.instr.op with ⟨s1, s2⟩
    dsimp only
    have hreg : ∀ s : Option Reg, (s == some .x30) = true → s = some .x30 := by
      intro s hs; cases s with
      | none => cases hs
      | some r => cases r <;> first | rfl | cases hs
    cases h1 : (s1 == some .x30) <;> cases h2 : (s2 == some .x30)
    · simp
    · rw [hreg s2 h2]; simp [isVolatileOrSideEffectReg]
    · rw [hreg s1 h1]; simp [isVolatileOrSideEffectReg]
    · rw [hreg s1 h1]; simp [isVolatileOrSideEffectReg]
  have hrb : checkReadBlock core shared env d = checkArchReadBlock core shared d.instr.op := by
    unfold checkReadBlock checkArchReadBlock
    rw [hq, hf, he]; rfl
  have hregs := regFile_get_buildKrakenEvalRegs_eq_arch cid core shared env hdec
  have hdp :
      execBioDatapath cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
        (buildKrakenEvalRegs cid core shared env d) (core.pc &&& ~~~1#32) d =
      execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
        (archEvalRegs cid core shared env d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) := by
    unfold execBioDatapath; rw [hrd]
    exact execBioDatapathOp_congr_regs cid _ _ _ _ d.instr.op d.size hspec.1 hregs.1 hregs.2
  unfold stepCore stepCoreCleanOp
  dsimp only
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  rw [hnp]; dsimp only
  rw [hdec]; dsimp only
  rw [hrb]
  cases checkArchReadBlock core shared d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hf, hdp, hrd, hvol]; rfl

/-! ## 6. Clean BIO Idiom Theorems (Corollaries of `stepCoreCleanOp`) -/

private theorem popMaskedFifos_zero (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := rfl

private theorem firstEmptyFifo_zero (sh : BioSharedState) : firstEmptyFifo sh 0#4 = none := rfl

private theorem archEvalRegs_mv_lt16 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs : Reg) (hrs : rs.toNat < 16) :
    archEvalRegs cid core shared env (.ADDI rd rs (.int64 0)) = core.regs.toRegFile := by
  have hge : ¬(rs.toNat ≥ 16) := by omega
  dsimp only [archEvalRegs, opSrcRegs]; simp only [hge, ↓reduceIte]

private theorem execBioDatapathOp_mv (cid : CoreId) (shared : BioSharedState)
    (evalRegs : RegFile 32) (pc32 : BitVec 32) (rd rs1 : Reg) (sz : Nat)
    (hrd : rd ≠ .x0) :
    execBioDatapathOp cid shared evalRegs pc32 (.ADDI rd rs1 (.int64 0)) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (evalRegs.get rs1), shared) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, ConstExpr.interp!]
  have h0 : (Int64.toBitVec (0 : Int64)).setWidth 32 = 0#32 := rfl
  have hpc :
      (Int64.toBitVec (Int64.ofBitVec
        (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64))).setWidth 32 &&& ~~~1#32 =
      (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, h0, BitVec.add_zero,
    RegFile.get_set_same _ hrd, Option.map_some, hpc]

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r
  · exact absurd rfl h
  all_goals rfl

/-- Idiom: `mv x(16+k), rs` (`rs < 16`) pushes `core.regs.get rs` to FIFO `k` when writable. -/
theorem stepCoreCleanOp_mv_pushFifo_ok (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : rs.toNat < 16) (hw : (shared.fifos.get fid).writable = true) :
    let rd : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f' := (shared.fifos.get fid).push (core.regs.get rs)
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      ({ core with pc := nextPc }, { shared with fifos := shared.fifos.set fid f' }, .stepped) := by
  have hmask : fifoMaskOfReg rs = 0#4 := by cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hne30 : (some rs == some .x30) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hrb : ∀ rd, checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) = none := fun rd => by
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp [hmask, firstEmptyFifo_zero, hne30]
  have ham : ∀ rd, archFifoRdMask (.ADDI rd rs (.int64 0)) = 0#4 := fun rd => by
    dsimp only [archFifoRdMask, opSrcRegs]; simp [hmask]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (shared.fifos.get 0).writable = true at hw
    change stepCoreCleanOp cid core shared env (.ADDI .x16 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x16 rs (.int64 0)) = some .x16 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [BioRegs.toRegFile_get_lt16 _ hrs, checkWriteBlock, hw, applyDeviceWrite]
  | 1, _ =>
    change (shared.fifos.get 1).writable = true at hw
    change stepCoreCleanOp cid core shared env (.ADDI .x17 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x17 rs (.int64 0)) = some .x17 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [BioRegs.toRegFile_get_lt16 _ hrs, checkWriteBlock, hw, applyDeviceWrite]
  | 2, _ =>
    change (shared.fifos.get 2).writable = true at hw
    change stepCoreCleanOp cid core shared env (.ADDI .x18 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x18 rs (.int64 0)) = some .x18 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [BioRegs.toRegFile_get_lt16 _ hrs, checkWriteBlock, hw, applyDeviceWrite]
  | 3, _ =>
    change (shared.fifos.get 3).writable = true at hw
    change stepCoreCleanOp cid core shared env (.ADDI .x19 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x19 rs (.int64 0)) = some .x19 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [BioRegs.toRegFile_get_lt16 _ hrs, checkWriteBlock, hw, applyDeviceWrite]
  | _ + 4, hn => omega

/-- Idiom: `mv x(16+k), rs` (`rs < 16`) blocks with `.fifoFull k` and zero state change
when FIFO `k` is full (`level = 9`). -/
theorem stepCoreCleanOp_mv_pushFifo_full (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Reg) (sz : Nat)
    (hrs : rs.toNat < 16) (hfull : (shared.fifos.get fid).writable = false) :
    let rd : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      (core, shared, .blocked (.fifoFull fid)) := by
  have hmask : fifoMaskOfReg rs = 0#4 := by cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hne30 : (some rs == some .x30) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hvol : isVolatileOrSideEffectReg rs = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hrb : ∀ rd, checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) = none := fun rd => by
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp [hmask, firstEmptyFifo_zero, hne30]
  have ham : ∀ rd, archFifoRdMask (.ADDI rd rs (.int64 0)) = 0#4 := fun rd => by
    dsimp only [archFifoRdMask, opSrcRegs]; simp [hmask]
  have hvol_arch : ∀ rd,
      archHasSideEffectOrVolatileRead (.ADDI rd rs (.int64 0)) = false := fun rd => by
    dsimp only [archHasSideEffectOrVolatileRead, archFifoRdMask, opSrcRegs]
    simp [hmask, hvol, isLoadOp]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (shared.fifos.get 0).writable = false at hfull
    change stepCoreCleanOp cid core shared env (.ADDI .x16 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x16 rs (.int64 0)) = some .x16 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [checkWriteBlock, hfull, hvol_arch]
  | 1, _ =>
    change (shared.fifos.get 1).writable = false at hfull
    change stepCoreCleanOp cid core shared env (.ADDI .x17 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x17 rs (.int64 0)) = some .x17 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [checkWriteBlock, hfull, hvol_arch]
  | 2, _ =>
    change (shared.fifos.get 2).writable = false at hfull
    change stepCoreCleanOp cid core shared env (.ADDI .x18 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x18 rs (.int64 0)) = some .x18 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [checkWriteBlock, hfull, hvol_arch]
  | 3, _ =>
    change (shared.fifos.get 3).writable = false at hfull
    change stepCoreCleanOp cid core shared env (.ADDI .x19 rs (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs,
      show opArchRd (.ADDI .x19 rs (.int64 0)) = some .x19 from rfl]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
    simp [checkWriteBlock, hfull, hvol_arch]
  | _ + 4, hn => omega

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
  have hrdne : (rd == .x0) = false := reg_beq_x0_false hrd0
  have hcw : ∀ sh, checkWriteBlock sh env rd = none := fun sh => by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ sh v, applyDeviceWrite core sh rd v =
      ({ core with regs := core.regs.set rd v }, sh) := fun sh v => by
    cases rd
    · exact absurd rfl hrd0
    all_goals first | rfl | exact absurd hrd16 (by decide)
  have hpopPeek : ∀ f : BioFifo, f.pop.1 = f.peek := fun f => by
    cases f with | mk es lr => cases es <;> rfl
  have hrd_eq : ∀ rs, opArchRd (.ADDI rd rs (.int64 0)) = some rd := fun rs => by
    dsimp only [opArchRd, bioDestReg]; simp [hrdne]
  have hpop0 : popMaskedFifos shared 0b0001#4 =
      { shared with fifos := shared.fifos.set 0 (shared.fifos.get 0).pop.2 } := rfl
  have hpop1 : popMaskedFifos shared 0b0010#4 =
      { shared with fifos := shared.fifos.set 1 (shared.fifos.get 1).pop.2 } := rfl
  have hpop2 : popMaskedFifos shared 0b0100#4 =
      { shared with fifos := shared.fifos.set 2 (shared.fifos.get 2).pop.2 } := rfl
  have hpop3 : popMaskedFifos shared 0b1000#4 =
      { shared with fifos := shared.fifos.set 3 (shared.fifos.get 3).pop.2 } := rfl
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (shared.fifos.get 0).readable = true at hr
    change stepCoreCleanOp cid core shared env (.ADDI rd .x16 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only; rw [hrd_eq]
    have hrb : checkArchReadBlock core shared (.ADDI rd .x16 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x16 (.int64 0)) = 0b0001#4 from rfl,
          show archEventRd (.ADDI rd .x16 (.int64 0)) = false from rfl]
      simp [firstEmptyFifo, hr]
    rw [hrb, show archFifoRdMask (.ADDI rd .x16 (.int64 0)) = 0b0001#4 from rfl, hpop0]
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x16 ≥ 16 from by decide, ↓reduceIte]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0, RegFile.get_set_same (r := .x16) _ (by decide)]
    dsimp only [readBioReg]; simp only [hcw, hwr, ← hpopPeek]; rfl
  | 1, _ =>
    change (shared.fifos.get 1).readable = true at hr
    change stepCoreCleanOp cid core shared env (.ADDI rd .x17 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only; rw [hrd_eq]
    have hrb : checkArchReadBlock core shared (.ADDI rd .x17 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x17 (.int64 0)) = 0b0010#4 from rfl,
          show archEventRd (.ADDI rd .x17 (.int64 0)) = false from rfl]
      simp [firstEmptyFifo, hr]
    rw [hrb, show archFifoRdMask (.ADDI rd .x17 (.int64 0)) = 0b0010#4 from rfl, hpop1]
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x17 ≥ 16 from by decide, ↓reduceIte]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0, RegFile.get_set_same (r := .x17) _ (by decide)]
    dsimp only [readBioReg]; simp only [hcw, hwr, ← hpopPeek]; rfl
  | 2, _ =>
    change (shared.fifos.get 2).readable = true at hr
    change stepCoreCleanOp cid core shared env (.ADDI rd .x18 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only; rw [hrd_eq]
    have hrb : checkArchReadBlock core shared (.ADDI rd .x18 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x18 (.int64 0)) = 0b0100#4 from rfl,
          show archEventRd (.ADDI rd .x18 (.int64 0)) = false from rfl]
      simp [firstEmptyFifo, hr]
    rw [hrb, show archFifoRdMask (.ADDI rd .x18 (.int64 0)) = 0b0100#4 from rfl, hpop2]
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x18 ≥ 16 from by decide, ↓reduceIte]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0, RegFile.get_set_same (r := .x18) _ (by decide)]
    dsimp only [readBioReg]; simp only [hcw, hwr, ← hpopPeek]; rfl
  | 3, _ =>
    change (shared.fifos.get 3).readable = true at hr
    change stepCoreCleanOp cid core shared env (.ADDI rd .x19 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only; rw [hrd_eq]
    have hrb : checkArchReadBlock core shared (.ADDI rd .x19 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x19 (.int64 0)) = 0b1000#4 from rfl,
          show archEventRd (.ADDI rd .x19 (.int64 0)) = false from rfl]
      simp [firstEmptyFifo, hr]
    rw [hrb, show archFifoRdMask (.ADDI rd .x19 (.int64 0)) = 0b1000#4 from rfl, hpop3]
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x19 ≥ 16 from by decide, ↓reduceIte]
    rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0, RegFile.get_set_same (r := .x19) _ (by decide)]
    dsimp only [readBioReg]; simp only [hcw, hwr, ← hpopPeek]; rfl
  | _ + 4, hn => omega

/-- Idiom: `mv rd, x(16+k)` blocks with `.fifoEmpty k` and zero state change when empty. -/
theorem stepCoreCleanOp_mv_popFifo_empty (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rd : Reg) (sz : Nat)
    (he : (shared.fifos.get fid).readable = false) :
    let rs : Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      (core, shared, .blocked (.fifoEmpty fid)) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change (shared.fifos.get 0).readable = false at he
    change stepCoreCleanOp cid core shared env (.ADDI rd .x16 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    have hrb : checkArchReadBlock core shared (.ADDI rd .x16 (.int64 0)) =
        some (.fifoEmpty 0) := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x16 (.int64 0)) = 0b0001#4 from rfl]
      simp [firstEmptyFifo, he]
    rw [hrb]; rfl
  | 1, _ =>
    change (shared.fifos.get 1).readable = false at he
    change stepCoreCleanOp cid core shared env (.ADDI rd .x17 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    have hrb : checkArchReadBlock core shared (.ADDI rd .x17 (.int64 0)) =
        some (.fifoEmpty 1) := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x17 (.int64 0)) = 0b0010#4 from rfl]
      simp [firstEmptyFifo, he]
    rw [hrb]; rfl
  | 2, _ =>
    change (shared.fifos.get 2).readable = false at he
    change stepCoreCleanOp cid core shared env (.ADDI rd .x18 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    have hrb : checkArchReadBlock core shared (.ADDI rd .x18 (.int64 0)) =
        some (.fifoEmpty 2) := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x18 (.int64 0)) = 0b0100#4 from rfl]
      simp [firstEmptyFifo, he]
    rw [hrb]; rfl
  | 3, _ =>
    change (shared.fifos.get 3).readable = false at he
    change stepCoreCleanOp cid core shared env (.ADDI rd .x19 (.int64 0)) sz = _
    unfold stepCoreCleanOp; dsimp only
    have hrb : checkArchReadBlock core shared (.ADDI rd .x19 (.int64 0)) =
        some (.fifoEmpty 3) := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI rd .x19 (.int64 0)) = 0b1000#4 from rfl]
      simp [firstEmptyFifo, he]
    rw [hrb]; rfl
  | _ + 4, hn => omega

/-- Idiom: `mv x20, x0` (`wait_quantum()`) blocks with `.quantum` and zero state change
when `env.quantum = false`. -/
theorem stepCoreCleanOp_waitQuantum_block (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (sz : Nat)
    (hq : env.quantum = false) :
    stepCoreCleanOp cid core shared env (.ADDI .x20 .x0 (.int64 0)) sz =
      (core, shared, .blocked .quantum) := by
  unfold stepCoreCleanOp; dsimp only
  have hrb : checkArchReadBlock core shared (.ADDI .x20 .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI .x20 .x0 (.int64 0)) = 0#4 from rfl,
        show archEventRd (.ADDI .x20 .x0 (.int64 0)) = false from rfl, firstEmptyFifo_zero]
    rfl
  rw [hrb, show archFifoRdMask (.ADDI .x20 .x0 (.int64 0)) = 0#4 from rfl, popMaskedFifos_zero,
    archEvalRegs_mv_lt16 _ _ _ _ _ _ (by decide),
    show opArchRd (.ADDI .x20 .x0 (.int64 0)) = some .x20 from rfl]
  rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
  rw [show archHasSideEffectOrVolatileRead (.ADDI .x20 .x0 (.int64 0)) = false from rfl]
  simp [checkWriteBlock, hq]

/-- Idiom: `mv x20, x0` (`wait_quantum()`) completes and advances `pc` when `env.quantum = true`. -/
theorem stepCoreCleanOp_waitQuantum_release (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (sz : Nat)
    (hq : env.quantum = true) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.ADDI .x20 .x0 (.int64 0)) sz =
      ({ core with pc := nextPc }, shared, .stepped) := by
  unfold stepCoreCleanOp; dsimp only
  have hrb : checkArchReadBlock core shared (.ADDI .x20 .x0 (.int64 0)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI .x20 .x0 (.int64 0)) = 0#4 from rfl,
        show archEventRd (.ADDI .x20 .x0 (.int64 0)) = false from rfl, firstEmptyFifo_zero]
    rfl
  rw [hrb, show archFifoRdMask (.ADDI .x20 .x0 (.int64 0)) = 0#4 from rfl, popMaskedFifos_zero,
    archEvalRegs_mv_lt16 _ _ _ _ _ _ (by decide),
    show opArchRd (.ADDI .x20 .x0 (.int64 0)) = some .x20 from rfl]
  rw [execBioDatapathOp_mv _ _ _ _ _ _ _ (by decide)]
  simp [checkWriteBlock, hq, applyDeviceWrite]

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
  unfold stepCoreCleanOp; dsimp only
  have hrb : checkArchReadBlock core shared (.ADDI rd .x30 (.int64 0)) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 from rfl,
        show archEventRd (.ADDI rd .x30 (.int64 0)) = true from rfl, firstEmptyFifo_zero]
    simp [hmb, heb]
  rw [hrb]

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
  have hrdne : (rd == .x0) = false := reg_beq_x0_false hrd0
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v, applyDeviceWrite core shared rd v =
      ({ core with regs := core.regs.set rd v }, shared) := fun v => by
    cases rd
    · exact absurd rfl hrd0
    all_goals first | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADDI rd .x30 (.int64 0)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 from rfl, firstEmptyFifo_zero,
      show archEventRd (.ADDI rd .x30 (.int64 0)) = true from rfl]
    rcases hready with h0 | hnz
    · simp [h0]
    · have hf : ((core.eventMask &&& shared.aggregatedEvents) == 0#32) = false :=
        beq_false_of_ne hnz
      simp [hf]
  have hrd_eq : opArchRd (.ADDI rd .x30 (.int64 0)) = some rd := by
    dsimp only [opArchRd, bioDestReg]; simp [hrdne]
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, show archFifoRdMask (.ADDI rd .x30 (.int64 0)) = 0#4 from rfl, popMaskedFifos_zero,
    hrd_eq]
  dsimp only
  rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]
  have hget30 : (archEvalRegs cid core shared env (.ADDI rd .x30 (.int64 0))).get .x30 =
      shared.aggregatedEvents := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x30 ≥ 16 from by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  simp only [hget30, hcw, hwr]

/-- Idiom: `mv rd, x31` (`rd ∈ x1..x15`) reads `{core_id[1:0], env.clkCount[29:0]}`. -/
theorem stepCoreCleanOp_readClkId (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let clkId := (BitVec.ofNat 2 cid.val) ++ env.clkCount
    stepCoreCleanOp cid core shared env (.ADDI rd .x31 (.int64 0)) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd clkId }, shared, .stepped) := by
  have hrdne : (rd == .x0) = false := reg_beq_x0_false hrd0
  have hcw : checkWriteBlock shared env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v, applyDeviceWrite core shared rd v =
      ({ core with regs := core.regs.set rd v }, shared) := fun v => by
    cases rd
    · exact absurd rfl hrd0
    all_goals first | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core shared (.ADDI rd .x31 (.int64 0)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl, firstEmptyFifo_zero,
      show archEventRd (.ADDI rd .x31 (.int64 0)) = false from rfl]
    rfl
  have hrd_eq : opArchRd (.ADDI rd .x31 (.int64 0)) = some rd := by
    dsimp only [opArchRd, bioDestReg]; simp [hrdne]
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, show archFifoRdMask (.ADDI rd .x31 (.int64 0)) = 0#4 from rfl, popMaskedFifos_zero,
    hrd_eq]
  dsimp only
  rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]
  have hget31 : (archEvalRegs cid core shared env (.ADDI rd .x31 (.int64 0))).get .x31 =
      (BitVec.ofNat 2 cid.val) ++ env.clkCount := by
    dsimp only [archEvalRegs, opSrcRegs]
    simp only [show Reg.toNat .x31 ≥ 16 from by decide, ↓reduceIte]
    rw [RegFile.get_set_same _ (by decide)]; rfl
  simp only [hget31, hcw, hwr]

/-- Idiom: `mv rd, rs` (`rs < 16`) writing a non-blocking GPIO/mask/event device register
`rd ∈ {x21..x29}` updates via `applyDeviceWrite` and advances `pc`. -/
theorem stepCoreCleanOp_mv_deviceWrite (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (rd rs : Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock shared env rd = none) (hrs : rs.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (core1, shared1) := applyDeviceWrite core shared rd (core.regs.get rs)
    stepCoreCleanOp cid core shared env (.ADDI rd rs (.int64 0)) sz =
      ({ core1 with pc := nextPc }, shared1, .stepped) := by
  have hmask : fifoMaskOfReg rs = 0#4 := by cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hne30 : (some rs == some .x30) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hrdne : (rd == .x0) = false := reg_beq_x0_false hrd0
  have hrb : checkArchReadBlock core shared (.ADDI rd rs (.int64 0)) = none := by
    dsimp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs]
    simp [hmask, firstEmptyFifo_zero, hne30]
  have ham : archFifoRdMask (.ADDI rd rs (.int64 0)) = 0#4 := by
    dsimp only [archFifoRdMask, opSrcRegs]; simp [hmask]
  have hrd_eq : opArchRd (.ADDI rd rs (.int64 0)) = some rd := by
    dsimp only [opArchRd, bioDestReg]; simp [hrdne]
  unfold stepCoreCleanOp; dsimp only
  rw [hrb, ham, popMaskedFifos_zero, archEvalRegs_mv_lt16 _ _ _ _ _ _ hrs, hrd_eq]
  dsimp only
  rw [execBioDatapathOp_mv _ _ _ _ _ _ _ hrd0]
  simp only [BioRegs.toRegFile_get_lt16 _ hrs, hnb]

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
