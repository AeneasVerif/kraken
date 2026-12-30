/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.MiniOpSound
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Soundness of Reflective 4-Core Straight-Line Blocks (`Ecdh4Bio.BlockExecSound`)

Proves `CoreObsIoExec` soundness for single straight-line instructions decoded by `decodeMini4At`,
for arbitrary straight-line blocks decoded by `decodeSLBlock4`, and for Core 0's `fifoPushAny`
cycle-count output.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg fifoReg regToFifoId? bv32_even_and_not1)

@[expose] public section

private theorem stepClean_of_opToMini4 {cid : CoreId} {op : Operation} {mop : MiniOp4} {sz : Nat}
    (hm : opToMini4? op = some mop)
    (c : BioCoreState) (im : Imem) (sh : BioSharedState) (pops : List (BitVec 32))
    (him : sh.imems.get cid = im)
    (hnext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 = c.pc + BitVec.ofNat 32 sz)
    (hpcEven : c.pc &&& ~~~1#32 = c.pc)
    (hpre : Mini4Pre cid mop c pops)
    (hstepEq : ∀ env : BioCoreEnv, stepCore cid c sh env = stepCoreCleanOp cid c sh env op sz) :
    (match opMemAccessSpec op with
      | none => none
      | some (isStore, rs1, imm, width) => some (isStore, bioGprVal c rs1 + imm, width)) =
      mini4MemAccess mop c ∧
    NoQuantumAccess cid c sh ∧
    IoStepMatches cid (execMini4 mop sz c im pops).2.2.2.2.2 c sh
      (fun c0 im0 => c0 = (execMini4 mop sz c im pops).1 ∧
        im0 = (execMini4 mop sz c im pops).2.1) := by
  have hpure : ∀ (c1 : BioCoreState) (im1 : Imem),
      (∀ env, stepCoreCleanOp cid c sh env op sz =
        (c1, { sh with imems := sh.imems.set cid im1 }, .stepped)) →
      imemAgreeOutside im im1 (coreStackWord cid) 1024 →
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid .pure c sh (fun c0 im0 => c0 = c1 ∧ im0 = im1) :=
    fun c1 im1 hcl hag =>
      ⟨noQuantumAccess_of_stepped (by rw [hstepEq, hcl]),
       fun env => ⟨c1, im1, by rw [hstepEq, hcl], him.symm ▸ hag, rfl, rfl⟩⟩
  have hpureNoMem : ∀ (c1 : BioCoreState),
      (∀ env, stepCoreCleanOp cid c sh env op sz = (c1, sh, .stepped)) →
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid .pure c sh (fun c0 im0 => c0 = c1 ∧ im0 = im) :=
    fun c1 hcl => hpure c1 im (fun env => by
      have hsh : { sh with imems := sh.imems.set cid im } = sh := by
        rw [← him, vec4_set_get_self]
      rw [hsh, hcl env]) (fun _ _ _ => rfl)
  have hpush : ∀ (fid : FifoId) (val : BitVec 32) (c1 : BioCoreState),
      ((sh.fifos.get fid).writable = false → ∀ env,
        stepCoreCleanOp cid c sh env op sz = (c, sh, .blocked (.fifoFull fid))) →
      ((sh.fifos.get fid).writable = true → ∀ env,
        stepCoreCleanOp cid c sh env op sz =
          (c1, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }, .stepped)) →
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid (.fifoPush fid val) c sh (fun c0 im0 => c0 = c1 ∧ im0 = im) :=
    fun fid val c1 hblk hok => by
      have hnq : NoQuantumAccess cid c sh := by
        cases hw : (sh.fifos.get fid).writable
        · exact noQuantumAccess_of_step (by
            rw [hstepEq, hblk hw]
            exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)
        · exact noQuantumAccess_of_stepped (by rw [hstepEq, hok hw])
      exact ⟨hnq, fun hf env => by rw [hstepEq, hblk hf],
        fun hw env => ⟨c1, by rw [hstepEq, hok hw], rfl, him⟩⟩
  have hpop : ∀ (fid : FifoId) (v : BitVec 32) (c1 : BitVec 32 → BioCoreState),
      ((sh.fifos.get fid).readable = false → ∀ env,
        stepCoreCleanOp cid c sh env op sz = (c, sh, .blocked (.fifoEmpty fid))) →
      ((sh.fifos.get fid).readable = true → ∀ env,
        stepCoreCleanOp cid c sh env op sz =
          (c1 (sh.fifos.get fid).pop.1,
           { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped)) →
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid (.fifoPop fid v) c sh (fun c0 im0 => c0 = c1 v ∧ im0 = im) :=
    fun fid v c1 hblk hok => by
      have hnq : NoQuantumAccess cid c sh := by
        cases hr : (sh.fifos.get fid).readable
        · exact noQuantumAccess_of_step (by
            rw [hstepEq, hblk hr]
            exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)
        · exact noQuantumAccess_of_stepped (by rw [hstepEq, hok hr])
      exact ⟨hnq, fun he env => by rw [hstepEq, hblk he],
        fun rest hent env => by
          have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
          have hv : (sh.fifos.get fid).pop.1 = v := by simp [BioFifo.pop, hent]
          exact ⟨c1 v, by rw [hstepEq, hok hr, hv], rfl, him⟩⟩
  have hbin : ∀ (bop : BinOp4) (rd rs1 rs2 : Reg), op = mkBinOp4 bop rd rs1 rs2 →
      isWritableSReg rd = true → isSReg rs1 = true → isSReg rs2 = true →
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid .pure c sh
        (fun c0 im0 => c0 = { setSReg c rd (evalBinOp4 bop (getSReg c rs1) (getSReg c rs2)) with
          pc := c.pc + BitVec.ofNat 32 sz } ∧ im0 = im) :=
    fun bop rd rs1 rs2 heq hwr h1 h2 =>
      hpureNoMem _ (fun env => by rw [heq, stepClean_bin hwr h1 h2, hnext])
  have himm : ∀ (iop : ImmOp4) (rd rs1 : Reg) (v : Int64),
      (match iop with
        | .addi => op = .ADDI rd rs1 (.int64 v)
        | .andi => op = .ANDI rd rs1 (.int64 v)
        | .xori => op = .XORI rd rs1 (.int64 v)
        | .sltiu => op = .SLTIU rd rs1 (.int64 v)
        | .slli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SLLI rd rs1 n
        | .srli => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRLI rd rs1 n
        | .srai => ∃ n : Nat, n < 32 ∧ v = Int64.ofNat n ∧ op = .SRAI rd rs1 n
        | .lui => rs1 = .x0 ∧ op = .LUI rd (.int64 v)
        | .auipc => rs1 = .x0 ∧ op = .AUIPC rd (.int64 v)) →
      isWritableSReg rd = true → isSReg rs1 = true →
      NoQuantumAccess cid c sh ∧
      IoStepMatches cid .pure c sh
        (fun c0 im0 => c0 = { setSReg c rd (evalImmOp4 c.pc iop (getSReg c rs1) v) with
          pc := c.pc + BitVec.ofNat 32 sz } ∧ im0 = im) :=
    fun iop rd rs1 v hop hwr h1 =>
      hpureNoMem _ (fun env => by rw [stepClean_imm (iop := iop) hop hwr h1 hpcEven, hnext])
  cases op <;> dsimp only [opToMini4?] at hm
  all_goals try cases hm
  case ADD rd rs1 rs2 =>
    by_cases hrs1 : (rs1 == .x0) = true
    · simp only [hrs1, ↓reduceIte] at hm
      have hx0 := reg_beq_eq hrs1
      subst hx0
      by_cases h28 : (rd == .x28) = true
      · simp only [h28, ↓reduceIte] at hm
        have hEq := reg_beq_eq h28
        subst hEq
        cases h2 : isSReg rs2
        · simp [h2] at hm
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          dsimp only [execMini4]
          exact ⟨rfl, noQuantumAccess_of_stepped (by rw [hstepEq, stepClean_evSet h2]),
            fun env => ⟨_, by rw [hstepEq, stepClean_evSet h2, hnext], rfl, him⟩⟩
      · simp only [h28, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases h29 : (rd == .x29) = true
        · simp only [h29, ↓reduceIte] at hm
          have hEq := reg_beq_eq h29
          subst hEq
          cases h2 : isSReg rs2
          · simp [h2] at hm
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            dsimp only [execMini4]
            exact ⟨rfl, noQuantumAccess_of_stepped (by rw [hstepEq, stepClean_evClr h2]),
              fun env => ⟨_, by rw [hstepEq, stepClean_evClr h2, hnext], rfl, him⟩⟩
        · simp only [h29, Bool.false_eq_true, ↓reduceIte] at hm
          cases hf1 : regToFifoId? rd <;> cases hf2 : regToFifoId? rs2 <;>
            rw [hf1, hf2] at hm <;> dsimp only at hm
          · cases hc : isWritableSReg rd && isSReg rs2
            · simp [hc] at hm
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
              subst hm
              simp only [Bool.and_eq_true] at hc
              exact ⟨rfl, hbin .add rd .x0 rs2 rfl hc.1 rfl hc.2⟩
          · rename_i fid
            cases hwr : isWritableSReg rd
            · simp [hwr] at hm
            · simp only [hwr, ↓reduceIte, Option.some.injEq] at hm
              subst hm
              have hfeq := regToFifoId?_some_eq hf2
              subst hfeq
              cases pops with
              | nil => exact absurd rfl hpre
              | cons v vs =>
                exact ⟨rfl, hpop fid v
                  (fun x => { setSReg c rd x with pc := c.pc + BitVec.ofNat 32 sz })
                  (fun he env => (stepClean_addFifoPop hwr rfl).1 he)
                  (fun hr env => by
                    rw [(stepClean_addFifoPop hwr rfl).2 hr, hnext]
                    simp [getSReg, BioRegs.get_x0, BitVec.zero_add])⟩
          · rename_i fid
            cases h2 : isSReg rs2
            · simp [h2] at hm
            · simp only [h2, ↓reduceIte, Option.some.injEq] at hm
              subst hm
              have hfeq := regToFifoId?_some_eq hf1
              subst hfeq
              exact ⟨rfl, hpush fid (getSReg c rs2) { c with pc := c.pc + BitVec.ofNat 32 sz }
                (fun hf env => (stepClean_fifoPush_add h2).1 hf)
                (fun hw env => by rw [(stepClean_fifoPush_add h2).2 hw, hnext])⟩
          · cases hm
    · simp only [hrs1, Bool.false_eq_true, ↓reduceIte] at hm
      cases hf2 : regToFifoId? rs2 <;> rw [hf2] at hm <;> dsimp only at hm
      · cases hc : isWritableSReg rd && isSReg rs1 && isSReg rs2
        · simp [hc] at hm
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          simp only [Bool.and_eq_true] at hc
          exact ⟨rfl, hbin .add rd rs1 rs2 rfl hc.1.1 hc.1.2 hc.2⟩
      · rename_i fid
        cases hc : isWritableSReg rd && isSReg rs1
        · simp [hc] at hm
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          simp only [Bool.and_eq_true] at hc
          have hfeq := regToFifoId?_some_eq hf2
          subst hfeq
          cases pops with
          | nil => exact absurd rfl hpre
          | cons v vs =>
            exact ⟨rfl, hpop fid v
              (fun x => { setSReg c rd (getSReg c rs1 + x) with pc := c.pc + BitVec.ofNat 32 sz })
              (fun he env => (stepClean_addFifoPop hc.1 hc.2).1 he)
              (fun hr env => by rw [(stepClean_addFifoPop hc.1 hc.2).2 hr, hnext])⟩
  case ADDI rd rs1 ce =>
    cases ce <;> dsimp only at hm <;> try cases hm
    rename_i imm
    by_cases him0 : (imm == 0) = true
    · simp only [him0, ↓reduceIte] at hm
      have h0 : imm = 0 := beq_iff_eq.mp him0
      subst h0
      by_cases hnop : (rd == .x0 && rs1 == .x0) = true
      · simp only [hnop, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        simp only [Bool.and_eq_true] at hnop
        have hr0 := reg_beq_eq hnop.1
        have hs0 := reg_beq_eq hnop.2
        subst hr0
        subst hs0
        dsimp only [execMini4]
        exact ⟨rfl, hpureNoMem _ (fun env => by rw [stepClean_nop, hnext])⟩
      · simp only [hnop, Bool.false_eq_true, ↓reduceIte] at hm
        cases hf1 : regToFifoId? rd <;> cases hf2 : regToFifoId? rs1 <;>
          rw [hf1, hf2] at hm <;> dsimp only at hm
        · cases hc : isWritableSReg rd && isSReg rs1
          · simp [hc] at hm
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            simp only [Bool.and_eq_true] at hc
            exact ⟨rfl, himm .addi rd rs1 0 rfl hc.1 hc.2⟩
        · rename_i fid
          cases hwr : isWritableSReg rd
          · simp [hwr] at hm
          · simp only [hwr, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hfeq := regToFifoId?_some_eq hf2
            subst hfeq
            cases pops with
            | nil => exact absurd rfl hpre
            | cons v vs =>
              exact ⟨rfl, hpop fid v
                (fun x => { setSReg c rd x with pc := c.pc + BitVec.ofNat 32 sz })
                (fun he env => (stepClean_fifoPop_addi hwr).1 he)
                (fun hr env => by rw [(stepClean_fifoPop_addi hwr).2 hr, hnext])⟩
        · rename_i fid
          have hfeq := regToFifoId?_some_eq hf1
          subst hfeq
          by_cases hx0 : (rs1 == .x0) = true
          · simp only [hx0, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hs0 := reg_beq_eq hx0
            subst hs0
            exact ⟨rfl, hpush fid 0#32 { c with pc := c.pc + BitVec.ofNat 32 sz }
              (fun hf env => (stepClean_fifoPush_addi rfl).1 hf)
              (fun hw env => by
                rw [(stepClean_fifoPush_addi rfl).2 hw, hnext]
                rfl)⟩
          · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hm
            cases h1 : isSReg rs1
            · simp [h1] at hm
            · simp only [h1, ↓reduceIte, Option.some.injEq] at hm
              subst hm
              exact ⟨rfl, hpush fid (getSReg c rs1) { c with pc := c.pc + BitVec.ofNat 32 sz }
                (fun hf env => (stepClean_fifoPush_addi h1).1 hf)
                (fun hw env => by rw [(stepClean_fifoPush_addi h1).2 hw, hnext])⟩
        · cases hm
    · simp only [him0, Bool.false_eq_true, ↓reduceIte] at hm
      cases hc : isWritableSReg rd && isSReg rs1
      · simp [hc] at hm
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        simp only [Bool.and_eq_true] at hc
        exact ⟨rfl, himm .addi rd rs1 imm rfl hc.1 hc.2⟩
  case LW rd mem =>
    cases mem with
    | mk base ce =>
      cases ce <;> dsimp only at hm <;> try cases hm
      rename_i ofs
      cases hc : isWritableSReg rd && isSReg base
      · simp [hc] at hm
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        simp only [Bool.and_eq_true] at hc
        dsimp only [execMini4]
        exact ⟨by simp only [opMemAccessSpec, mini4MemAccess, bioGprVal_eq_getSReg c hc.2],
          hpureNoMem _ (fun env => by rw [stepClean_lw hc.1 hc.2 hpre, him, hnext])⟩
  case SW rs2 mem =>
    cases mem with
    | mk base ce =>
      cases ce <;> dsimp only at hm <;> try cases hm
      rename_i ofs
      cases hc : isSReg rs2 && isSReg base
      · simp [hc] at hm
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        simp only [Bool.and_eq_true] at hc
        have hloc : isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32) :=
          ⟨hpre.2.1, hpre.2.2⟩
        dsimp only [execMini4]
        exact ⟨by simp only [opMemAccessSpec, mini4MemAccess, bioGprVal_eq_getSReg c hc.2],
          hpure _ _ (fun env => by rw [stepClean_sw hc.1 hc.2 hloc, him, hnext])
            (imem_writeWord_stack_frame cid im hpre (getSReg c rs2))⟩
  case SUB rd r1 r2 | XOR rd r1 r2 | AND rd r1 r2 | OR rd r1 r2 | SLTU rd r1 r2 |
      SLL rd r1 r2 | SRL rd r1 r2 | MUL rd r1 r2 | MULH rd r1 r2 | MULHSU rd r1 r2 |
      MULHU rd r1 r2 =>
    cases hc : isWritableSReg rd && isSReg r1 && isSReg r2
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, hbin _ rd r1 r2 rfl hc.1.1 hc.1.2 hc.2⟩
  case ANDI rd rs1 ce =>
    cases ce <;> dsimp only at hm <;> try cases hm
    cases hc : isWritableSReg rd && isSReg rs1
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, himm .andi rd rs1 _ rfl hc.1 hc.2⟩
  case XORI rd rs1 ce =>
    cases ce <;> dsimp only at hm <;> try cases hm
    cases hc : isWritableSReg rd && isSReg rs1
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, himm .xori rd rs1 _ rfl hc.1 hc.2⟩
  case SLTIU rd rs1 ce =>
    cases ce <;> dsimp only at hm <;> try cases hm
    cases hc : isWritableSReg rd && isSReg rs1
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, himm .sltiu rd rs1 _ rfl hc.1 hc.2⟩
  case SLLI rd rs1 n =>
    cases hc : decide (n < 32) && isWritableSReg rd && isSReg rs1
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, himm .slli rd rs1 _ ⟨n, hc.1.1, rfl, rfl⟩ hc.1.2 hc.2⟩
  case SRLI rd rs1 n =>
    cases hc : decide (n < 32) && isWritableSReg rd && isSReg rs1
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, himm .srli rd rs1 _ ⟨n, hc.1.1, rfl, rfl⟩ hc.1.2 hc.2⟩
  case SRAI rd rs1 n =>
    cases hc : decide (n < 32) && isWritableSReg rd && isSReg rs1
    · simp [hc] at hm
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, himm .srai rd rs1 _ ⟨n, hc.1.1, rfl, rfl⟩ hc.1.2 hc.2⟩
  case LUI rd ce =>
    cases ce <;> dsimp only at hm <;> try cases hm
    cases hwr : isWritableSReg rd
    · simp [hwr] at hm
    · simp only [hwr, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact ⟨rfl, himm .lui rd .x0 _ ⟨rfl, rfl⟩ hwr rfl⟩
  case AUIPC rd ce =>
    cases ce <;> dsimp only at hm <;> try cases hm
    cases hwr : isWritableSReg rd
    · simp [hwr] at hm
    · simp only [hwr, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact ⟨rfl, himm .auipc rd .x0 _ ⟨rfl, rfl⟩ hwr rfl⟩

private theorem decodeMini4At_extract {cid : CoreId} {pc : Nat} {op : MiniOp4} {sz : Nat}
    (hdec : decodeMini4At cid pc = some (op, sz)) :
    pc % 2 = 0 ∧ pc < coreTextBytes cid ∧ (sz = 2 ∨ sz = 4) ∧
    ∃ d, bioWellFormedInstr d = true ∧ noGpioDecoded d = true ∧
      d.size = sz ∧ opToMini4? d.instr.op = some op ∧
      ∀ {c : BioCoreState} {sh : BioSharedState},
        coreImemLoaded cid (sh.imems.get cid) → c.pc = BitVec.ofNat 32 pc →
        bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d ∧
        decodeMemAccessSpec (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = opMemAccessSpec d.instr.op := by
  unfold decodeMini4At at hdec
  split at hdec
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨heven, hlt⟩, h16⟩
    dsimp only at hdec
    generalize hw32 : (if (coreHwAt cid (pc / 2)).extractLsb' 0 2 == 3#2 then
        coreHwAt cid (pc / 2 + 1) ++ coreHwAt cid (pc / 2)
       else 0#16 ++ coreHwAt cid (pc / 2)) = w32 at hdec
    cases hd : bioDecode (coreHwAt cid (pc / 2)) w32 with
    | none =>
      rw [hd] at hdec
      cases hdec
    | some d =>
      rw [hd] at hdec
      dsimp only at hdec
      split at hdec
      · next hchk =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨hwf, hng⟩, hma⟩
        cases hm : opToMini4? d.instr.op with
        | none =>
          rw [hm] at hdec
          cases hdec
        | some op' =>
          rw [hm] at hdec
          cases hdec
          refine ⟨heven, hlt, bioDecode_size_2_or_4 hd, d, hwf, hng, rfl, hm,
            fun hload hpc => ⟨?_, ?_⟩⟩
          · rw [hpc, bioDecode_core cid hload heven hlt h16]
            unfold coreDecodeAt
            dsimp only
            rw [hw32]
            exact hd
          · rw [hpc, bioFetchHalf_core cid hload heven hlt]
            rcases h16 with hlt2 | hcomp
            · rw [bioFetchWord32_core cid hload heven hlt2]
              rw [← hw32] at hma
              generalize coreHwAt cid (pc / 2) = lo at hma ⊢
              generalize coreHwAt cid (pc / 2 + 1) = hi at hma ⊢
              by_cases h32 : lo.extractLsb' 0 2 = 3#2
              · simpa [h32] using hma
              · have hf : (lo.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne h32
                rw [decodeMemAccessSpec_of_lo16_non32 _ (0#16 ++ lo) hf]
                simpa [h32] using hma
            · rw [← hw32] at hma
              generalize coreHwAt cid (pc / 2) = lo at hma hcomp ⊢
              have hf : (lo.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne hcomp
              rw [decodeMemAccessSpec_of_lo16_non32 _ (0#16 ++ lo) hf]
              simpa [hcomp] using hma
      · cases hdec
  · cases hdec

private theorem coreObsIoExec_single {cid : CoreId} {st : CoreStepSpec}
    {P Q : BioCoreState → Imem → Prop}
    (h : ∀ c im sh, P c im → sh.imems.get cid = im →
      c.pc = st.1 ∧ c.trapped = false ∧ bioCoreMemAccess cid c sh = st.2.1 ∧
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧ IoStepMatches cid st.2.2 c sh Q) :
    CoreObsIoExec cid [st] P Q := by
  rcases st with ⟨pc, mem, op⟩
  exact .step h (.nil fun _ _ hq => hq)

/-- Single-step `CoreObsIoExec` soundness for any instruction decoded by `decodeMini4At`. -/
theorem coreObsIoExec_of_decodeMini4At {cid : CoreId} {pc : Nat} {op : MiniOp4} {sz : Nat}
    (hdec : decodeMini4At cid pc = some (op, sz))
    (c : BioCoreState) (im : Imem) (pops : List (BitVec 32))
    (hload : coreImemLoaded cid im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : Mini4Pre cid op c pops) :
    CoreObsIoExec cid [(execMini4 op sz c im pops).2.2.2]
      (fun c0 im0 => c0 = c ∧ im0 = im)
      (fun c0 im0 => c0 = (execMini4 op sz c im pops).1 ∧
        im0 = (execMini4 op sz c im pops).2.1) ∧
    coreImemLoaded cid (execMini4 op sz c im pops).2.1 ∧
    (execMini4 op sz c im pops).1.trapped = false ∧
    (execMini4 op sz c im pops).1.pendingWb = none ∧
    (execMini4 op sz c im pops).1.pc = BitVec.ofNat 32 (pc + sz) := by
  rcases decodeMini4At_extract hdec with ⟨heven, hlt, hsz24, d, hwf, hng, rfl, hm, hex⟩
  have htb := coreTextBytes_lt_0x1000 cid
  have hnext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      c.pc + BitVec.ofNat 32 d.size := by
    rw [hpc]
    exact bv32_nextPc_ofNat pc d.size heven hsz24 (by omega)
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := by
    rw [hpc]
    exact bv32_even_and_not1 heven (by omega)
  have hpcAdd : c.pc + BitVec.ofNat 32 d.size = BitVec.ofNat 32 (pc + d.size) := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hpres :
      coreImemLoaded cid (execMini4 op d.size c im pops).2.1 ∧
      (execMini4 op d.size c im pops).1.trapped = false ∧
      (execMini4 op d.size c im pops).1.pendingWb = none ∧
      (execMini4 op d.size c im pops).1.pc = BitVec.ofNat 32 (pc + d.size) := by
    cases op with
    | sw rs2 base ofs =>
      exact ⟨coreImemLoaded_of_stackWrite cid hload hpre (getSReg c rs2), hnt, hnp, hpcAdd⟩
    | nop | fifoPush _ _ | fifoPushZero _ | evSet _ | evClr _ =>
      exact ⟨hload, hnt, hnp, hpcAdd⟩
    | bin _ rd _ _ | imm _ rd _ _ | lw rd _ _ | fifoPop rd _ | addFifoPop rd _ _ =>
      dsimp only [execMini4]
      exact ⟨hload, by simpa [setSReg_trapped] using hnt,
        by simpa [setSReg_pendingWb] using hnp, hpcAdd⟩
  have hst1 : (execMini4 op d.size c im pops).2.2.2.1 = c.pc := by
    cases op <;> rfl
  have hst2 : (execMini4 op d.size c im pops).2.2.2.2.1 = mini4MemAccess op c := by
    cases op <;> rfl
  refine ⟨coreObsIoExec_single fun c0 im0 sh hEq him => ?_, hpres⟩
  rcases hEq with ⟨rfl, rfl⟩
  have ⟨hbd, hma⟩ := hex (him ▸ hload) hpc
  have hst := stepClean_of_opToMini4 hm c0 im0 sh pops him hnext hpcEven hpre
    (fun env => stepCore_eq_clean_of_wellFormed cid c0 sh env hnt hnp hbd hwf)
  have hmaEq : bioCoreMemAccess cid c0 sh = mini4MemAccess op c0 := by
    unfold bioCoreMemAccess
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hma]
    exact hst.1
  exact ⟨hst1.symm, hnt, hst2.symm ▸ hmaEq, hst.2.1,
    noGpioAccess_of_decoded hnt hnp hbd hng, hst.2.2⟩

/-- Multi-step `CoreObsIoExec` soundness for any straight-line block decoded by `decodeSLBlock4`. -/
theorem coreObsIoExec_of_slBlock4 {cid : CoreId} {pc n : Nat}
    {blk : List (Nat × MiniOp4 × Nat)}
    (hblk : decodeSLBlock4 cid pc n = some blk)
    (c : BioCoreState) (im : Imem) (pops : List (BitVec 32))
    (hload : coreImemLoaded cid im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlock4Pre cid blk c im pops) :
    let (c1, im1, _, tr) := evalSLBlock4 blk c im pops
    CoreObsIoExec cid tr (fun c0 im0 => c0 = c ∧ im0 = im) (fun c0 im0 => c0 = c1 ∧ im0 = im1) ∧
    coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none := by
  induction n generalizing pc blk c im pops with
  | zero =>
    unfold decodeSLBlock4 at hblk
    cases hblk
    exact ⟨.nil fun _ _ h => h, hload, hnt, hnp⟩
  | succ k ih =>
    unfold decodeSLBlock4 at hblk
    cases h1 : decodeMini4At cid pc with
    | none =>
      rw [h1] at hblk
      cases hblk
    | some p =>
      rcases p with ⟨op, sz⟩
      rw [h1] at hblk
      dsimp only at hblk
      cases h2 : decodeSLBlock4 cid (pc + sz) k with
      | none =>
        rw [h2] at hblk
        cases hblk
      | some rest =>
        rw [h2] at hblk
        cases hblk
        dsimp only [SLBlock4Pre] at hpre
        rcases hpre with ⟨hmp, hrestPre⟩
        have hstep1 := coreObsIoExec_of_decodeMini4At h1 c im pops hload hnt hnp hpc hmp
        rcases hstep1 with ⟨hex1, hload1, hnt1, hnp1, hpc1⟩
        have hstep2 := ih h2
          (execMini4 op sz c im pops).1
          (execMini4 op sz c im pops).2.1
          (execMini4 op sz c im pops).2.2.1
          hload1 hnt1 hnp1 hpc1 hrestPre
        rcases hstep2 with ⟨hex2, hload2, hnt2, hnp2⟩
        exact ⟨hex1.trans hex2, hload2, hnt2, hnp2⟩

/-- Weakening a single `fifoPush fid v` step to `fifoPushAny fid` (used for Core 0's cycle-count
output to `F3`). -/
theorem coreObsIoExec_fifoPush_to_any {cid : CoreId} {pc : BitVec 32}
    {mem : Option (Bool × BitVec 32 × Nat)} {fid : FifoId} {val : BitVec 32}
    {P Q : BioCoreState → Imem → Prop}
    (h : CoreObsIoExec cid [(pc, mem, .fifoPush fid val)] P Q) :
    CoreObsIoExec cid [(pc, mem, .fifoPushAny fid)] P Q := by
  cases h with
  | step hs hrest =>
    refine .step (fun c im sh hp him => ?_) hrest
    rcases hs c im sh hp him with ⟨hpc, hnt, hma, hnq, hng, hblk, hok⟩
    exact ⟨hpc, hnt, hma, hnq, hng, hblk, fun hw env => by
      rcases hok hw env with ⟨c', hst, hm⟩
      exact ⟨c', val, hst, hm⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
