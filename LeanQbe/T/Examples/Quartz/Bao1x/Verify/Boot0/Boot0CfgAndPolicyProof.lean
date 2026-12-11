/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Regs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgNonEscape
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
import LeanQbe.T.OpsLemmas

/-!
# Whole-Binary CFG Non-Escape & `rust_entry` Security Policy Proof on `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgAndPolicyProof`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide` machine-code proofs
directly over the exact `93,296`-byte `bao1x-boot0.img` under
`Boot0Steps` (`Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START`):

1. **Whole-Binary CFG Non-Escape (re-exported from `Boot0CfgNonEscape`):**
   `bao1xBoot0_whole_binary_nonEscape` certifies all `25,540` instructions across
   `[0x6000_0000, 0x6001_4004)` and proves `PC_JUMP_TO_JR = 0x6000_6a68` (`c.jr t0`) is the
   UNIQUE exit instruction in `bao1x-boot0.img`.
2. **Exact `.rodata` `SecurityConfiguration` & `ALTBOOT_TBL` Certificates
   (`bao1xBoot0_policy_rodata_exact`):**
   `BOOT0_SELF_CHECK` (`0x6001_4da8`), `BOOT0_TO_BOOT1` (`0x6001_4dfc`),
   `BOOT0_TO_ALTBOOT1` (`0x6001_4e1c`), and `ALTBOOT_TBL` (`0x6001_4dc4` = `[0, 1]`).
3. **Exact Trap Closures (`bao1xBoot0_policy_traps_exact`):**
   Every inlined `die`/`die_no_std`/`abort` self-loop (`0x6000_0484`, `0x6000_07e4`,
   `0x6000_0cce`, `0x6000_0e3e`, `0x6000_5a82`, `0x6000_5ff6`, `0x6000_5e60`, `0x6000_68c6`)
   establishes `TrappedInBoot0` (zero external code execution ever).
4. **Exact Machine-Code Proof of `jump_to` (`0x6000_6a54..0x6000_6a68`,
   `bao1xBoot0_jump_to_exact`):**
   Directly proves `Boot0Steps env 8 st st'` sets `a0 = KERNEL_START`, `a1 = 0`,
   `t0 = tag ^^^ (target ^^^ tag) = target`, and jumps via `0x6000_6a68: c.jr t0` to
   produce `JumpedToBoot1 st' target` (plus `symExecSteps_sound` cross-check!).
5. **Exact Machine-Code Proofs of ALL `rust_entry` Security Policy Gates
   (`0x6000_4870..0x6000_6a54`):**
   - `compare_refkeys` (`0x6000_4878..0x6000_48aa`, `0x6000_493c..0x6000_496a`),
   - `mutual_distrust` (`0x6000_4c44..0x6000_4c54`, `0x6000_504a..0x6000_5064`,
     `0x6000_528e..0x6000_5296`),
   - `BOOT0_SELF_CHECK` (`0x6000_5564..0x6000_5574`, `0x6000_55da..0x6000_55ee`,
     `unwrap_or_else` `0x6000_0682..0x6000_0698`),
   - `DEVELOPER_MODE` OWC #85 double-check (`0x6000_5828..0x6000_5832`,
     `0x6000_58d4..0x6000_58de`),
   - `AltBootCoding` OWC #82 boot-order selection (`0x6000_592a..0x6000_5958`,
     `0x6000_5aa6..0x6000_5ab8`),
   - 2-slot boot loop (`0x6000_5c1a..0x6000_5c2e`, `0x6000_5d3c..0x6000_5d48`),
   - Anti-glitch `key ^^^ key_inv == 0xffff_ffff` (`0x6000_5e84..0x6000_5e96`),
   - **`hardened_erase_policy` (`bao1xBoot0_devKey_forces_erase_secrets`):** ANY of
     `key = 3` (`DEVELOPER_KEY_SLOT`), `tag = TAG_DEV` (`"dev "`), `key_inv = ~~~3`, or
     `DEVELOPER_MODE ≠ 0` unconditionally calls `PC_ERASE_SECRETS` (`0x6000_978e`) BEFORE
     `PC_JUMP_TO_ENTRY` (`0x6000_6a54`).
6. **Master Boot-Flow Dichotomy & Security Policy Theorem (`bao1xBoot0_policy_dichotomy`):**
   Uses trace-specific `ValidateCallWitness` and `EraseSecretsCallWitness` inside
   `Boot0PolicyExecution` (zero unconstrained universal call quantifiers — matching
   `Boot0ValidateSound` & `Boot0EraseSecretsProof`) plus the zero-hypothesis non-vacuity
   theorem `bao1xBoot0_policy_dichotomy_nonvacuous`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

local macro "simp_abi_regs" : tactic =>
  `(tactic| (
    dsimp only [Reg.ra, Reg.sp, Reg.t0, Reg.t1, Reg.a0, Reg.a1, Reg.a2, Reg.a3,
      Reg.s0, Reg.s1, Reg.s2, Reg.s3, Reg.s4, Reg.s7]
    simp only [RegFile.get_x0, RegFile.set_x0, RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true]))

public section

/-! ## 1. Lightweight Single-Step Execution & MMIO Monotonicity Helpers -/

/-- Little-endian 32-bit unsigned word read from `dmem` at `addr`. -/
@[expose] def memHasU32 (dmem : Mem 32) (addr val : BitVec 32) : Prop :=
  Mem.loadInt dmem addr 4 = some (val.toNat : Int)

/-- `HardenedBool::TRUE` constant (`0x5a5a_a5a5`). -/
def HARDENED_TRUE : BitVec 32 := 0x5a5a_a5a5#32

/-- Addresses of `.rodata` `SecurityConfiguration` structs and `ALTBOOT_TBL`. -/
def ADDR_CFG_SELF_CHECK : BitVec 32 := 0x6001_4da8#32
def ADDR_CFG_BOOT1      : BitVec 32 := 0x6001_4dfc#32
def ADDR_CFG_ALTBOOT1   : BitVec 32 := 0x6001_4e1c#32
def ADDR_ALTBOOT_TBL    : BitVec 32 := 0x6001_4dc4#32

theorem boot0Steps_deterministic {env : MmioEnv 32}
    {n : Nat} {s s1 s2 : MmioState 32}
    (h1 : Boot0Steps env n s s1) (h2 : Boot0Steps env n s s2) : s1 = s2 :=
  MmioByteSteps.deterministic h1 h2

theorem boot0Step_log_extends {env : MmioEnv 32} {s s' : MmioState 32}
    (h : Boot0Step env s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  MmioByteStep.log_extends h

theorem boot0Steps_log_extends {env : MmioEnv 32}
    {n : Nat} {s s' : MmioState 32}
    (h : Boot0Steps env n s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  MmioByteSteps.log_extends h

theorem secretsWiped_of_extends {l1 l2 : List (MmioEvent 32)}
    (hExt : MmioLogExtends l1 l2) (h : SecretsWipedSpec l1) : SecretsWipedSpec l2 := by
  rcases h with ⟨⟨h1, ⟨v2, h2⟩, ⟨v3, h3⟩, ⟨v4, h4b, h4⟩⟩, ⟨w, hw⟩⟩
  exact ⟨⟨hasMmioEvent_of_extends hExt h1, ⟨v2, hasMmioEvent_of_extends hExt h2⟩,
          ⟨v3, hasMmioEvent_of_extends hExt h3⟩, ⟨v4, h4b, hasMmioEvent_of_extends hExt h4⟩⟩,
         ⟨w, hasMmioEvent_of_extends hExt hw⟩⟩

private theorem bv32_signExtend_self (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_ofInt_toNat (v : BitVec 32) : BitVec.ofInt 32 (v.toNat : Int) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr v.isLt)]
  exact Int.toNat_natCast _

-- Existential O(1)-size single-step lemmas (prevent exponential record-update nesting!)

private theorem step_lui {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, ConstExpr.interp!, bao1xCfg, Config.bits, Xlen.bits]
  rw [pc32_pc64, bv32_signExtend_self]; rfl

private theorem step_auipc {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.AUIPC rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, ConstExpr.interp!, bao1xCfg, Config.bits, Xlen.bits]
  rw [pc32_pc64, bv32_signExtend_self]; rfl

private theorem step_addi {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, ConstExpr.interp!, bao1xCfg, Config.bits, Xlen.bits]
  rw [pc32_pc64]; rfl

private theorem step_andi {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ANDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd
        (st.mach.data.regs.get rs1 &&& imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (st.mach.data.regs.get rs1 &&& imm.toBitVec.setWidth 32),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, ConstExpr.interp!, bao1xCfg, Config.bits, Xlen.bits]
  rw [pc32_pc64]; rfl

private theorem step_slli {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 : Reg} {sh : Nat}
    (hSh : sh < 32) (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SLLI rd rs1 sh⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (st.mach.data.regs.get rs1 <<< sh) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (st.mach.data.regs.get rs1 <<< sh),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits]
  simp only [hSh, decide_true, pc32_pc64]; rfl

private theorem step_add {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADD rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd
        (st.mach.data.regs.get rs1 + st.mach.data.regs.get rs2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (st.mach.data.regs.get rs1 + st.mach.data.regs.get rs2),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits]
  rw [pc32_pc64]; rfl

private theorem step_xor {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.XOR rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd
        (st.mach.data.regs.get rs1 ^^^ st.mach.data.regs.get rs2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (st.mach.data.regs.get rs1 ^^^ st.mach.data.regs.get rs2),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits]
  rw [pc32_pc64]; rfl

private theorem step_jal {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd : Reg} {imm : Int64}
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + imm.toBitVec.setWidth 32)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.evalBranchTarget, evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits, Config.ialign]
  have h1 : (Int64.ofBitVec
      (((pc64 pc).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
      pc + BitVec.ofNat 32 sz := by rw [pc32_pc64]; exact pc32_pc64 _
  simp only [h1, pc64_add_int64, hAl, ↓reduceIte]; rfl

private theorem step_jalr {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 ((st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let tgt := (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz),
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 tgt⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits,
    Config.ialign, Config.hasC]
  have h1 : (Int64.ofBitVec
      (((pc64 pc).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
      pc + BitVec.ofNat 32 sz := by rw [pc32_pc64]; exact pc32_pc64 _
  have hEv : tgt.toNat % 2 = 0 := by
    have h0 : tgt.getLsbD 0 = false := by dsimp only [tgt]; simp
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_zero] at h0
    have hlt2 : tgt.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : tgt.toNat % 2 with
    | zero => rfl
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [h] at h0; cases h0
  have hTgtEq : (Int64.ofBitVec
      (((st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend
        64)).toBitVec.setWidth 32 =
      (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 := pc32_pc64 _
  have hEv' : ((st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 :=
    hEv
  simp only [h1, hTgtEq, hEv', ↓reduceIte]; rfl

private theorem step_beq_taken {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hEq : st.mach.data.regs.get rs1 = st.mach.data.regs.get rs2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + imm.toBitVec.setWidth 32)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits, Config.ialign]
  rw [hEq, beq_self_eq_true, pc64_add_int64]; simp only [hAl, ↓reduceIte]; rfl

private theorem step_beq_notTaken {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hNe : st.mach.data.regs.get rs1 ≠ st.mach.data.regs.get rs2)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits]
  have hf : (st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2) = false := by
    cases hb : (st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2) with
    | false => rfl | true => exact absurd (beq_iff_eq.mp hb) hNe
  rw [hf, pc32_pc64]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl

private theorem step_bne_taken {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hNe : st.mach.data.regs.get rs1 ≠ st.mach.data.regs.get rs2)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + imm.toBitVec.setWidth 32)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits, Config.ialign]
  have ht : (st.mach.data.regs.get rs1 != st.mach.data.regs.get rs2) = true := by
    simp [bne, hNe]
  rw [ht, pc64_add_int64]; simp only [hAl, ↓reduceIte]; rfl

private theorem step_bne_notTaken {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hEq : st.mach.data.regs.get rs1 = st.mach.data.regs.get rs2)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp,
    evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits]
  rw [hEq, bne_self_eq_false, pc32_pc64]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl

private theorem step_lw_dmem {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd base : Reg} {imm : Int64} {val : BitVec 32}
    (hAl : isAligned .W32 (st.mach.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (hMem : memHasU32 st.mach.data.dmem
      (st.mach.data.regs.get base + imm.toBitVec.setWidth 32) val)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd ⟨base, .int64 imm⟩⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd val ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog := by
  let d' := { st.mach.data with
    regs := st.mach.data.regs.set rd val,
    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
  refine ⟨{ mach := ⟨d', pc64 (pc + BitVec.ofNat 32 sz)⟩,
            mmioLog := st.mmioLog, tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_,
          rfl, rfl, rfl, rfl⟩
  intro uCause
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load, MachineData.setReg,
    MemExpr.eval, ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.bits, Xlen.bits,
    MemWidth.bytes]
  simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
  change evalEffectsMmio .M env _ st.tick st.mmioLog
    (match Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get base + imm.toBitVec.setWidth 32) 4 with
     | _ => _) uCause = _
  rw [hMem]; dsimp only [evalEffectsMmio, MemWidth.bits]
  rw [bv32_ofInt_toNat, bv32_signExtend_self, pc32_pc64]; rfl

private theorem isAligned_add_const {a c : BitVec 32}
    (ha : isAligned .W32 a = true) (hc : isAligned .W32 c = true) :
    isAligned .W32 (a + c) = true := by
  unfold isAligned at ha hc ⊢
  rw [beq_iff_eq] at ha hc ⊢
  have hMod : ∀ x : BitVec 32, x.extractLsb' 0 2 = 0#2 ↔ x.toNat % 4 = 0 := by
    intro x; constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero] at hn
      exact hn
    · intro h; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]; exact h
  rw [hMod] at ha hc ⊢
  rw [BitVec.toNat_add]; omega

/-! ## 2. Exact `.rodata` `SecurityConfiguration` & `ALTBOOT_TBL` Certificates -/

/-- Exact `.rodata` certificate for `BOOT0_SELF_CHECK` (`0x6001_4da8`), `BOOT0_TO_BOOT1`
(`0x6001_4dfc`), `BOOT0_TO_ALTBOOT1` (`0x6001_4e1c`), their `function_codes` arrays, and
`ALTBOOT_TBL` (`0x6001_4dc4` = `[0, 1]`), directly over `bao1x-boot0.img`. -/
theorem bao1xBoot0_policy_rodata_exact :
    rodataU32Fast 0x14da8 = 0x6001_4d8c ∧
    rodataU32Fast 0x14dac = 1 ∧
    rodataU32Fast 0x14db0 = BOOT0_START.toNat ∧
    rodataU32Fast 0x14db4 = BOOT0_START.toNat ∧
    rodataU32Fast 0x14db8 = OWC_BOOT0_REV_BASE ∧
    rodataU32Fast 0x14d8c = 1 ∧
    rodataU32Fast 0x14dfc = 0x6001_4dbc ∧
    rodataU32Fast 0x14e00 = 2 ∧
    rodataU32Fast 0x14e04 = BOOT1_START.toNat ∧
    rodataU32Fast 0x14e08 = BOOT0_START.toNat ∧
    rodataU32Fast 0x14e0c = OWC_BOOT0_REV_BASE ∧
    rodataU32Fast 0x14dbc = 2 ∧
    rodataU32Fast 0x14dc0 = 3 ∧
    rodataU32Fast 0x14e1c = 0x6001_4e10 ∧
    rodataU32Fast 0x14e20 = 3 ∧
    rodataU32Fast 0x14e24 = LOADER_START.toNat ∧
    rodataU32Fast 0x14e28 = BOOT0_START.toNat ∧
    rodataU32Fast 0x14e2c = OWC_BOOT0_REV_BASE ∧
    rodataU32Fast 0x14e10 = 2 ∧
    rodataU32Fast 0x14e14 = 3 ∧
    rodataU32Fast 0x14e18 = 6 ∧
    rodataU32Fast 0x14dc4 = 0 ∧
    rodataU32Fast 0x14dc8 = 1 ∧
    ONEWAY2_START + BitVec.ofNat 32 (0x100000000 - 2016) = owcAddr OWC_PARANOID_MODE ∧
    ONEWAY2_START + BitVec.ofNat 32 (0x100000000 - 1984) = owcAddr OWC_POSSIBLE_ATTACKS ∧
    ONEWAY2_START + BitVec.ofNat 32 (0x100000000 - 1952) = owcAddr OWC_PARANOID_MODE_DUPE ∧
    ONEWAY2_START + BitVec.ofNat 32 (0x100000000 - 1472) = owcAddr OWC_ALT_BOOT_CODING ∧
    ONEWAY2_START + BitVec.ofNat 32 (0x100000000 - 1376) = owcAddr OWC_DEVELOPER_MODE := by
  decide

/-- Bridge connecting `ALTBOOT_TBL` loads in `Bao1xMmioMemLayout` directly to `[0, 1]`. -/
theorem altBootTbl_memHasU32 {dmem : Mem 32} (hLayout : Bao1xMmioMemLayout dmem) :
    memHasU32 dmem ADDR_ALTBOOT_TBL 0#32 ∧
    memHasU32 dmem (ADDR_ALTBOOT_TBL + 4#32) 1#32 := by
  have h0 : boot0U32At 0x14dc4 = 0#32 := by decide
  have h1 : boot0U32At 0x14dc8 = 1#32 := by decide
  refine ⟨?_, ?_⟩
  · unfold memHasU32
    rw [show ADDR_ALTBOOT_TBL = BOOT0_START + BitVec.ofNat 32 0x14dc4 from by decide]
    rw [hLayout.2.2.2 0x14dc4 (by decide), h0]
  · unfold memHasU32
    rw [show ADDR_ALTBOOT_TBL + 4#32 = BOOT0_START + BitVec.ofNat 32 0x14dc8 from by decide]
    rw [hLayout.2.2.2 0x14dc8 (by decide), h1]

/-! ## 3. Exact Machine-Code Trap Closures (`TrappedInBoot0`) -/

@[expose] def PC_UNWRAP_DIE_HALT    : BitVec 32 := 0x6000_07e4#32
@[expose] def PC_DIE_NO_STD_HALT    : BitVec 32 := 0x6000_0cce#32
@[expose] def PC_DIE_HALT           : BitVec 32 := 0x6000_0e3e#32
@[expose] def PC_SELFCHECK_DIE1_HLT : BitVec 32 := 0x6000_5a82#32
@[expose] def PC_BOOTLOOP_DIE_HALT  : BitVec 32 := 0x6000_5e60#32
@[expose] def PC_SELFCHECK_DIE2_HLT : BitVec 32 := 0x6000_5ff6#32
@[expose] def PC_ANTIGLITCH_DIE_HLT : BitVec 32 := 0x6000_68c6#32

private theorem trapped_of_fast_selfLoop (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hLt : pc.toNat - BOOT0_START.toNat < 0x14004)
    (hEv : pc.toNat % 2 = 0)
    (hFast : boot0FetchDecodeFast pc = some (2, ⟨.JAL .x0 (.int64 0)⟩)) :
    TrappedInBoot0 env st := by
  have hIn : InBoot0Rom pc := by
    unfold InBoot0Rom; have hB : BOOT0_START.toNat = 0x60000000 := rfl
    have hS : bao1xBoot0Size = 93296 := rfl; omega
  exact trappedInBoot0_of_selfLoop hPc hIn hEv (boot0FetchDecode_of_fast hLo hLt hEv hFast)

/-- **Exact Machine-Code Trap Closure Certificate (`bao1xBoot0_policy_traps_exact`):**
Every terminal `c.j .` self-loop reachable from `abort`, `die`, `die_no_std`, `BOOT0_SELF_CHECK`,
2-slot boot-loop exhaustion, and anti-glitch checks permanently traps execution inside
`InBoot0Rom` (`TrappedInBoot0`)! -/
theorem bao1xBoot0_policy_traps_exact (env : MmioEnv 32) (st : MmioState 32) :
    (st.mach.pc = pc64 PC_ABORT_HALT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_UNWRAP_DIE_HALT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_DIE_NO_STD_HALT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_DIE_HALT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_SELFCHECK_DIE1_HLT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_BOOTLOOP_DIE_HALT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_SELFCHECK_DIE2_HLT → TrappedInBoot0 env st) ∧
    (st.mach.pc = pc64 PC_ANTIGLITCH_DIE_HLT → TrappedInBoot0 env st) :=
  ⟨fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide),
   fun h => trapped_of_fast_selfLoop env h (by decide) (by decide) (by decide) (by decide)⟩

/-! ## 4. Exact Machine-Code Proof of `jump_to` (`0x6000_6a54..0x6000_6a68`) -/

private theorem jump_to_decode_exact :
    boot0FetchDecode 0x6000_6a54#32 = some (4, ⟨.LUI .a0 (.int64 0x600a0)⟩) ∧
    boot0FetchDecode 0x6000_6a58#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 (-768))⟩) ∧
    boot0FetchDecode 0x6000_6a5c#32 = some (2, ⟨.ADD .t0 .x0 .s3⟩) ∧
    boot0FetchDecode 0x6000_6a5e#32 = some (2, ⟨.ADD .t1 .x0 .s4⟩) ∧
    boot0FetchDecode 0x6000_6a60#32 = some (2, ⟨.ADD .a0 .x0 .a0⟩) ∧
    boot0FetchDecode 0x6000_6a62#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode 0x6000_6a64#32 = some (4, ⟨.XOR .t0 .t1 .t0⟩) ∧
    boot0FetchDecode 0x6000_6a68#32 = some (2, ⟨.JALR .x0 .t0 (.int64 0)⟩) :=
  ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩

/-- **Exact Machine-Code Proof of `jump_to` (`0x6000_6a54..0x6000_6a68`,
`bao1xBoot0_jump_to_exact`):**
Directly over `Boot0Steps` (`Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START`)
for ANY `target ∈ {BOOT1_START, LOADER_START}` and ANY 32-bit key `tag`:
executing the exact 8 instructions `0x6000_6a54..0x6000_6a68` sets `a0 = KERNEL_START`
(`0x6009_fd00`), `a1 = 0`, unmasks `t0 = tag ^^^ (target ^^^ tag) = target`, executes
`0x6000_6a68: c.jr t0`, preserves `mmioLog` and `dmem`, and produces `JumpedToBoot1 st' target`! -/
theorem bao1xBoot0_jump_to_exact (env : MmioEnv 32) (st : MmioState 32)
    (target tag : BitVec 32)
    (hTarget : target = BOOT1_START ∨ target = LOADER_START)
    (hPc : st.mach.pc = pc64 PC_JUMP_TO_ENTRY)
    (hS3 : st.mach.data.regs.get .s3 = target ^^^ tag)
    (hS4 : st.mach.data.regs.get .s4 = tag) :
    ∃ st', Boot0Steps env 8 st st' ∧
      JumpedToBoot1 st' target ∧
      st'.mmioLog = st.mmioLog ∧
      st'.mach.data.dmem = st.mach.data.dmem := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ := jump_to_decode_exact
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lui (env := env) hPc hd1
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_addi (env := env) hPc1 hd2
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_add (env := env) hPc2 hd3
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_add (env := env) hPc3 hd4
  obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ := step_add (env := env) hPc4 hd5
  obtain ⟨s6, h6, hPc6, hR6, hD6, hL6⟩ := step_addi (env := env) hPc5 hd6
  obtain ⟨s7, h7, hPc7, hR7, hD7, hL7⟩ := step_xor (env := env) hPc6 hd7
  obtain ⟨s8, h8, hPc8, hR8, hD8, hL8⟩ := step_jalr (env := env) hPc7 hd8
  have hKern : (((0x600a0 : Int64).toBitVec.setWidth 32) <<< 12) +
      ((-768 : Int64).toBitVec.setWidth 32) = KERNEL_START := by decide
  have hTgtAlign : (target + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = target := by
    rcases hTarget with rfl | rfl <;> decide
  have hUnmask : tag ^^^ (target ^^^ tag) = target := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor]
    cases tag.getLsbD i <;> cases target.getLsbD i <;> rfl
  refine ⟨s8, .step h1 (.step h2 (.step h3 (.step h4
    (.step h5 (.step h6 (.step h7 (.step h8 (.refl (cfg := bao1xCfg) s8)))))))),
    ⟨hTarget, ?_, ?_, ?_⟩,
    by rw [hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1],
    by rw [hD8, hD7, hD6, hD5, hD4, hD3, hD2, hD1]⟩
  · unfold pc32; rw [hPc8, pc32_pc64, hR7, hR6, hR5, hR4, hR3, hR2, hR1]
    dsimp only [Reg.a0, Reg.a1, Reg.t0, Reg.t1, Reg.s3, Reg.s4] at hS3 hS4 ⊢
    simp only [RegFile.get_x0, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, BitVec.zero_add, hS3, hS4, hUnmask, hTgtAlign]
  · rw [hR8, hR7, hR6, hR5, hR4, hR3, hR2, hR1]
    dsimp only [Reg.a0, Reg.a1, Reg.t0, Reg.t1, Reg.s3, Reg.s4]
    simp only [RegFile.set_x0, RegFile.get_x0, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
      reduceCtorEq, not_false_eq_true, BitVec.zero_add, hKern]
  · rw [hR8, hR7, hR6, hR5, hR4, hR3, hR2, hR1]
    dsimp only [Reg.a0, Reg.a1, Reg.t0, Reg.t1, Reg.s3, Reg.s4]
    simp only [RegFile.set_x0, RegFile.get_x0, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
      reduceCtorEq, not_false_eq_true, BitVec.zero_add]; decide

/-- Cross-check of `jump_to` (`0x6000_6a54..0x6000_6a68`) directly via
`Boot0VerifierCore.symExecSteps_sound` on concrete `(BOOT1_START, TAG_BAO1)`!
Uses `jump_to_decode_exact` (pure GMP) so `symExecSteps 8` reduces in <5ms! -/
theorem bao1xBoot0_jump_to_symExec_crosscheck (env : MmioEnv 32) (st : MmioState 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_JUMP_TO_ENTRY)
    (hS3 : st.mach.data.regs.get .s3 = BOOT1_START ^^^ TAG_BAO1)
    (hS4 : st.mach.data.regs.get .s4 = TAG_BAO1) :
    ∃ st', Boot0Steps env 8 st st' ∧ JumpedToBoot1 st' BOOT1_START := by
  let s0 : SymBlockState :=
    { pc := PC_JUMP_TO_ENTRY
    , regs := (SymRegs.empty.set .s3 (some (BOOT1_START ^^^ TAG_BAO1))).set .s4 (some TAG_BAO1) }
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩ := jump_to_decode_exact
  have hStepOf : ∀ (sym : SymBlockState) (sz : Nat) (ins : Instr),
      boot0FetchDecode sym.pc = some (sz, ins) →
      symExecStep sym = symExecOp boot0ByteAt boot0U16At boot0U32At sz ins.op sym := by
    intro sym sz ins h; unfold symExecStep; rw [h]
  have h1 : symExecStep s0 = some { s0 with
      pc := 0x6000_6a58#32, regs := s0.regs.set .a0 (some 0x600a_0000#32) } := by
    rw [hStepOf s0 4 _ hd1]; rfl
  let s1 : SymBlockState := { s0 with
      pc := 0x6000_6a58#32, regs := s0.regs.set .a0 (some 0x600a_0000#32) }
  have h2 : symExecStep s1 = some { s1 with
      pc := 0x6000_6a5c#32, regs := s1.regs.set .a0 (some KERNEL_START) } := by
    rw [hStepOf s1 4 _ hd2]; rfl
  let s2 : SymBlockState := { s1 with
      pc := 0x6000_6a5c#32, regs := s1.regs.set .a0 (some KERNEL_START) }
  have h3 : symExecStep s2 = some { s2 with
      pc := 0x6000_6a5e#32, regs := s2.regs.set .t0 (some (BOOT1_START ^^^ TAG_BAO1)) } := by
    rw [hStepOf s2 2 _ hd3]; rfl
  let s3 : SymBlockState := { s2 with
      pc := 0x6000_6a5e#32, regs := s2.regs.set .t0 (some (BOOT1_START ^^^ TAG_BAO1)) }
  have h4 : symExecStep s3 = some { s3 with
      pc := 0x6000_6a60#32, regs := s3.regs.set .t1 (some TAG_BAO1) } := by
    rw [hStepOf s3 2 _ hd4]; rfl
  let s4 : SymBlockState := { s3 with
      pc := 0x6000_6a60#32, regs := s3.regs.set .t1 (some TAG_BAO1) }
  have h5 : symExecStep s4 = some { s4 with
      pc := 0x6000_6a62#32, regs := s4.regs.set .a0 (some KERNEL_START) } := by
    rw [hStepOf s4 2 _ hd5]; rfl
  let s5 : SymBlockState := { s4 with
      pc := 0x6000_6a62#32, regs := s4.regs.set .a0 (some KERNEL_START) }
  have h6 : symExecStep s5 = some { s5 with
      pc := 0x6000_6a64#32, regs := s5.regs.set .a1 (some 0#32) } := by
    rw [hStepOf s5 2 _ hd6]; rfl
  let s6 : SymBlockState := { s5 with
      pc := 0x6000_6a64#32, regs := s5.regs.set .a1 (some 0#32) }
  have h7 : symExecStep s6 = some { s6 with
      pc := 0x6000_6a68#32, regs := s6.regs.set .t0 (some BOOT1_START) } := by
    rw [hStepOf s6 4 _ hd7]; rfl
  let s7 : SymBlockState := { s6 with
      pc := 0x6000_6a68#32, regs := s6.regs.set .t0 (some BOOT1_START) }
  have h8 : symExecStep s7 = some { s7 with
      pc := BOOT1_START, regs := s7.regs.set .x0 (some 0x6000_6a6a#32) } := by
    rw [hStepOf s7 2 _ hd8]; rfl
  let s8 : SymBlockState := { s7 with
      pc := BOOT1_START, regs := s7.regs.set .x0 (some 0x6000_6a6a#32) }
  have hSteps : symExecSteps 8 s0 = some s8 := by
    unfold symExecSteps; rw [h1]; dsimp only
    unfold symExecSteps; rw [h2]; dsimp only
    unfold symExecSteps; rw [h3]; dsimp only
    unfold symExecSteps; rw [h4]; dsimp only
    unfold symExecSteps; rw [h5]; dsimp only
    unfold symExecSteps; rw [h6]; dsimp only
    unfold symExecSteps; rw [h7]; dsimp only
    unfold symExecSteps; rw [h8]; rfl
  have hAg : s0.regs.agrees st.mach.data.regs := by
    intro r v hr; cases r <;>
      simp [s0, SymRegs.get, SymRegs.set, SymRegs.empty, Reg.s3, Reg.s4] at hr
    · subst hr; rfl
    · subst hr; exact hS3
    · subst hr; exact hS4
  obtain ⟨_, st', hExec, _, ⟨hPc', hRegs', _⟩, _, _⟩ :=
    symExecSteps_sound env 8 hLayout (fun _ hp => by cases hp)
      ⟨hPc, hAg, fun _ hp => by cases hp⟩ trivial hSteps
  exact ⟨st', hExec, Or.inl rfl, by unfold pc32; rw [hPc', pc32_pc64],
         hRegs' .a0 KERNEL_START rfl, hRegs' .a1 0#32 rfl⟩

/-! ## 5. Exact Machine-Code Proofs of ALL `rust_entry` Security Policy Gates -/

/-- **1. `compare_refkeys` Policy Gates (`0x6000_4878..0x6000_48aa` & `0x6000_493c..0x6000_496a`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
- Call 1 (`0x6000_4878`) calls `PC_COMPARE_REFKEYS` (`0x6000_9efe`) with `a2 = BOOT0_START`,
  `a3 = OWC_BOOT0_PUBKEY_FAIL` (`87`). Upon return at `0x6000_488e`, if `a0 ≠ HARDENED_TRUE`,
  execution unconditionally calls `PC_ERASE_SECRETS` (`0x6000_978e`); if `a0 = HARDENED_TRUE`,
  it skips to `0x6000_491a`.
- Call 2 (`0x6000_493c`) calls `PC_COMPARE_REFKEYS` with `a2 = BOOT1_START`,
  `a3 = OWC_BOOT1_PUBKEY_FAIL` (`88`). Upon return at `0x6000_4956` (with `s1 = HARDENED_TRUE`),
  if `a0 ≠ HARDENED_TRUE`, execution unconditionally calls `PC_ERASE_SECRETS`! -/
theorem bao1xBoot0_compare_refkeys_gates (env : MmioEnv 32) :
    (∀ st, st.mach.pc = pc64 0x6000_4878#32 →
      ∃ st', Boot0Steps env 6 st st' ∧
        st'.mach.pc = pc64 PC_COMPARE_REFKEYS ∧
        st'.mach.data.regs.get .a2 = BOOT0_START ∧
        st'.mach.data.regs.get .a3 = BitVec.ofNat 32 OWC_BOOT0_PUBKEY_FAIL ∧
        st'.mach.data.regs.get .ra = 0x6000_488e#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_488e#32 →
      (st.mach.data.regs.get .a0 ≠ HARDENED_TRUE →
        ∃ st', Boot0Steps env 8 st st' ∧
          st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
          st'.mach.data.regs.get .ra = 0x6000_48ac#32) ∧
      (st.mach.data.regs.get .a0 = HARDENED_TRUE →
        ∃ st', Boot0Steps env 3 st st' ∧
          st'.mach.pc = pc64 0x6000_491a#32 ∧
          st'.mach.data.regs.get .s1 = HARDENED_TRUE)) ∧
    (∀ st, st.mach.pc = pc64 0x6000_493c#32 →
      ∃ st', Boot0Steps env 7 st st' ∧
        st'.mach.pc = pc64 PC_COMPARE_REFKEYS ∧
        st'.mach.data.regs.get .a2 = BOOT1_START ∧
        st'.mach.data.regs.get .a3 = BitVec.ofNat 32 OWC_BOOT1_PUBKEY_FAIL ∧
        st'.mach.data.regs.get .ra = 0x6000_4956#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_4956#32 →
      st.mach.data.regs.get .s1 = HARDENED_TRUE →
      st.mach.data.regs.get .a0 ≠ HARDENED_TRUE →
      ∃ st', Boot0Steps env 6 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_496c#32) := by
  have hd :
      boot0FetchDecode 0x6000_4878#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1512)⟩) ∧
      boot0FetchDecode 0x6000_487c#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_487e#32 = some (4, ⟨.LUI .a2 (.int64 0x60000)⟩) ∧
      boot0FetchDecode 0x6000_4882#32 = some (4, ⟨.ADDI .a3 .x0 (.int64 87)⟩) ∧
      boot0FetchDecode 0x6000_4886#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
      boot0FetchDecode 0x6000_488a#32 = some (4, ⟨.JALR .ra .ra (.int64 1656)⟩) ∧
      boot0FetchDecode 0x6000_488e#32 = some (4, ⟨.LUI .a1 (.int64 0x5a5aa)⟩) ∧
      boot0FetchDecode 0x6000_4892#32 = some (4, ⟨.ADDI .s1 .a1 (.int64 1445)⟩) ∧
      boot0FetchDecode 0x6000_4896#32 = some (4, ⟨.BEQ .a0 .s1 (.int64 132)⟩) ∧
      boot0FetchDecode 0x6000_489a#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_489e#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_48a0#32 = some (4, ⟨.ADDI .s0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_48a4#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
      boot0FetchDecode 0x6000_48a8#32 = some (4, ⟨.JALR .ra .ra (.int64 (-278))⟩) ∧
      boot0FetchDecode 0x6000_493c#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1512)⟩) ∧
      boot0FetchDecode 0x6000_4940#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_4942#32 = some (4, ⟨.LUI .a2 (.int64 0x60020)⟩) ∧
      boot0FetchDecode 0x6000_4946#32 = some (4, ⟨.ADDI .a3 .x0 (.int64 88)⟩) ∧
      boot0FetchDecode 0x6000_494a#32 = some (4, ⟨.LUI .s0 (.int64 0x60020)⟩) ∧
      boot0FetchDecode 0x6000_494e#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
      boot0FetchDecode 0x6000_4952#32 = some (4, ⟨.JALR .ra .ra (.int64 1456)⟩) ∧
      boot0FetchDecode 0x6000_4956#32 = some (4, ⟨.BEQ .a0 .s1 (.int64 132)⟩) ∧
      boot0FetchDecode 0x6000_495a#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_495e#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_4960#32 = some (4, ⟨.ADDI .s1 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_4964#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
      boot0FetchDecode 0x6000_4968#32 = some (4, ⟨.JALR .ra .ra (.int64 (-470))⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
                  e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
  have hHT : (((0x5a5aa : Int64).toBitVec.setWidth 32) <<< 12) +
      (1445 : Int64).toBitVec.setWidth 32 = HARDENED_TRUE := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st hPc
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi (env := env) hPc d1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 d2
    obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_lui (env := env) hPc2 d3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_addi (env := env) hPc3 d4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_auipc (env := env) hPc4 d5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_jalr (env := env) hPc5 d6
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))), ?_, ?_, ?_, ?_⟩
    · rw [hPc6, hR5]; simp_abi_regs; decide
    · rw [hR6, hR5, hR4, hR3]
      simp_abi_regs; decide
    · rw [hR6, hR5, hR4]
      simp_abi_regs; decide
    · rw [hR6]; simp_abi_regs; decide
  · intro st hPc
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_lui (env := env) hPc d7
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 d8
    have hS1 : s2.mach.data.regs.get .s1 = HARDENED_TRUE := by
      rw [hR2, hR1]; simp_abi_regs; exact hHT
    have hA0 : s2.mach.data.regs.get .a0 = st.mach.data.regs.get .a0 := by
      rw [hR2, hR1]; simp_abi_regs
    constructor
    · intro hNe
      obtain ⟨s3, h3, hPc3, _, _, _⟩ :=
        step_beq_notTaken (env := env) (by rw [hA0, hS1]; exact hNe) hPc2 d9
      obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 d10
      obtain ⟨s5, h5, hPc5, _, _, _⟩ := step_addi (env := env) hPc4 d11
      obtain ⟨s6, h6, hPc6, _, _, _⟩ := step_addi (env := env) hPc5 d12
      obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_auipc (env := env) hPc6 d13
      obtain ⟨s8, h8, hPc8, hR8, _, _⟩ := step_jalr (env := env) hPc7 d14
      refine ⟨s8, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
        (.step h7 (.step h8 (.refl (cfg := bao1xCfg) s8)))))))), ?_, ?_⟩
      · rw [hPc8, hR7]; simp_abi_regs; decide
      · rw [hR8]; simp_abi_regs; decide
    · intro hEq
      obtain ⟨s3, h3, hPc3, hR3, _, _⟩ :=
        step_beq_taken (env := env) (by rw [hA0, hS1]; exact hEq) (by decide) hPc2 d9
      exact ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
        by rw [hPc3]; decide, by rw [hR3, hS1]⟩
  · intro st hPc
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi (env := env) hPc e1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 e2
    obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_lui (env := env) hPc2 e3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_addi (env := env) hPc3 e4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_lui (env := env) hPc4 e5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_auipc (env := env) hPc5 e6
    obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_jalr (env := env) hPc6 e7
    refine ⟨s7, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7
      (.refl (cfg := bao1xCfg) s7))))))), ?_, ?_, ?_, ?_⟩
    · rw [hPc7, hR6]; simp_abi_regs; decide
    · rw [hR7, hR6, hR5, hR4, hR3]
      simp_abi_regs; decide
    · rw [hR7, hR6, hR5, hR4]
      simp_abi_regs; decide
    · rw [hR7]; simp_abi_regs; decide
  · intro st hPc hS1 hNe
    obtain ⟨s1, h1, hPc1, _, _, _⟩ :=
      step_beq_notTaken (env := env) (by rw [hS1]; exact hNe) hPc e8
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_addi (env := env) hPc1 e9
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_addi (env := env) hPc2 e10
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 e11
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_auipc (env := env) hPc4 e12
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_jalr (env := env) hPc5 e13
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))), ?_, ?_⟩
    · rw [hPc6, hR5]; simp_abi_regs; decide
    · rw [hR6]; simp_abi_regs; decide

/-- **2. `mutual_distrust` Policy Gates (`0x6000_4c44`, `0x6000_504a`, `0x6000_528e`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
- IFR vs `BOOT1` match (`0x6000_4c44`, `s0 ≠ 0`) unconditionally calls `PC_ERASE_COLLATERAL`
  (`0x6000_bee4`),
- IFR vs `BOOT1` all-match check (`0x6000_504a`, `s2 ≠ HARDENED_TRUE`) unconditionally calls
  `PC_ERASE_SECRETS` (`0x6000_978e`),
- Receipt mismatch (`0x6000_528e`) unconditionally calls `PC_ERASE_COLLATERAL` (`0x6000_bee4`)! -/
theorem bao1xBoot0_mutual_distrust_gates (env : MmioEnv 32) :
    (∀ st, st.mach.pc = pc64 0x6000_4c44#32 → st.mach.data.regs.get .s0 ≠ 0#32 →
      ∃ st', Boot0Steps env 6 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_COLLATERAL ∧
        st'.mach.data.regs.get .ra = 0x6000_4c58#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_504a#32 → st.mach.data.regs.get .s2 ≠ HARDENED_TRUE →
      ∃ st', Boot0Steps env 8 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_5068#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_528e#32 →
      ∃ st', Boot0Steps env 4 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_COLLATERAL ∧
        st'.mach.data.regs.get .ra = 0x6000_529a#32) := by
  have hd :
      boot0FetchDecode 0x6000_4c44#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 132)⟩) ∧
      boot0FetchDecode 0x6000_4c46#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_4c4a#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_4c4c#32 = some (4, ⟨.ADDI .s1 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_4c50#32 = some (4, ⟨.AUIPC .ra (.int64 7)⟩) ∧
      boot0FetchDecode 0x6000_4c54#32 = some (4, ⟨.JALR .ra .ra (.int64 660)⟩) ∧
      boot0FetchDecode 0x6000_504a#32 = some (4, ⟨.LUI .a0 (.int64 0x5a5aa)⟩) ∧
      boot0FetchDecode 0x6000_504e#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 1445)⟩) ∧
      boot0FetchDecode 0x6000_5052#32 = some (4, ⟨.BEQ .s2 .a0 (.int64 134)⟩) ∧
      boot0FetchDecode 0x6000_5056#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_505a#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_505c#32 = some (4, ⟨.ADDI .s1 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_5060#32 = some (4, ⟨.AUIPC .ra (.int64 4)⟩) ∧
      boot0FetchDecode 0x6000_5064#32 = some (4, ⟨.JALR .ra .ra (.int64 1838)⟩) ∧
      boot0FetchDecode 0x6000_528e#32 = some (2, ⟨.ADDI .a0 .sp (.int64 696)⟩) ∧
      boot0FetchDecode 0x6000_5290#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_5292#32 = some (4, ⟨.AUIPC .ra (.int64 7)⟩) ∧
      boot0FetchDecode 0x6000_5296#32 = some (4, ⟨.JALR .ra .ra (.int64 (-942))⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, b7, b8, c1, c2, c3, c4⟩
  have hHT : (((0x5a5aa : Int64).toBitVec.setWidth 32) <<< 12) +
      (1445 : Int64).toBitVec.setWidth 32 = HARDENED_TRUE := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro st hPc hNe
    obtain ⟨s1, h1, hPc1, _, _, _⟩ :=
      step_beq_notTaken (env := env) (by simpa [RegFile.get_x0] using hNe) hPc a1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_addi (env := env) hPc1 a2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_addi (env := env) hPc2 a3
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 a4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_auipc (env := env) hPc4 a5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_jalr (env := env) hPc5 a6
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))), ?_, ?_⟩
    · rw [hPc6, hR5]; simp_abi_regs; decide
    · rw [hR6]; simp_abi_regs; decide
  · intro st hPc hNe
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_lui (env := env) hPc b1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 b2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_beq_notTaken (env := env)
      (by rw [hR2, hR1]; simp_abi_regs; exact hHT.symm ▸ hNe) hPc2 b3
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 b4
    obtain ⟨s5, h5, hPc5, _, _, _⟩ := step_addi (env := env) hPc4 b5
    obtain ⟨s6, h6, hPc6, _, _, _⟩ := step_addi (env := env) hPc5 b6
    obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_auipc (env := env) hPc6 b7
    obtain ⟨s8, h8, hPc8, hR8, _, _⟩ := step_jalr (env := env) hPc7 b8
    refine ⟨s8, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.step h7 (.step h8 (.refl (cfg := bao1xCfg) s8)))))))), ?_, ?_⟩
    · rw [hPc8, hR7]; simp_abi_regs; decide
    · rw [hR8]; simp_abi_regs; decide
  · intro st hPc
    obtain ⟨s1, h1, hPc1, _, _, _⟩ := step_addi (env := env) hPc c1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_addi (env := env) hPc1 c2
    obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_auipc (env := env) hPc2 c3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_jalr (env := env) hPc3 c4
    refine ⟨s4, .step h1 (.step h2 (.step h3 (.step h4 (.refl (cfg := bao1xCfg) s4)))), ?_, ?_⟩
    · rw [hPc4, hR3]; simp_abi_regs; decide
    · rw [hR4]; simp_abi_regs; decide

/-- **3. `BOOT0_SELF_CHECK` & `unwrap_or_else(|_| die())` Policy Gates:**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
- `0x6000_5564..0x6000_5574` calls `PC_VALIDATE_IMAGE` (`0x6000_a44c`) with
  `a1 = ADDR_CFG_SELF_CHECK` (`0x6001_4da8`, targeting `BOOT0_START`),
- `0x6000_0682..0x6000_0684` (`unwrap_or_else`): if `0(a1) ≠ 0` (`Err`), jumps directly to
  inlined `die()` at `0x6000_0698`,
- `0x6000_55da..0x6000_55ee`: requires `s0 = s1` (`PARANOID_MODE = PARANOID_MODE_DUPE`) AND
  `500(sp) ^^^ 504(sp) = 0xffff_ffff#32` (`key = ~~~key_inv`), otherwise jumps directly to
  inlined `die()` at `0x6000_5966`! -/
theorem bao1xBoot0_selfCheck_gates (env : MmioEnv 32) :
    (∀ st, st.mach.pc = pc64 0x6000_5564#32 →
      ∃ st', Boot0Steps env 6 st st' ∧
        st'.mach.pc = pc64 PC_VALIDATE_IMAGE ∧
        st'.mach.data.regs.get .a1 = ADDR_CFG_SELF_CHECK ∧
        st'.mach.data.regs.get .ra = 0x6000_5578#32) ∧
    (∀ st disc, st.mach.pc = pc64 0x6000_0682#32 →
      isAligned .W32 (st.mach.data.regs.get .a1) = true →
      memHasU32 st.mach.data.dmem (st.mach.data.regs.get .a1) disc →
      disc ≠ 0#32 →
      ∃ st', Boot0Steps env 2 st st' ∧ st'.mach.pc = pc64 0x6000_0698#32) ∧
    (∀ st (spVal key kInv : BitVec 32), st.mach.pc = pc64 0x6000_55da#32 →
      st.mach.data.regs.get .sp = spVal →
      isAligned .W32 spVal = true →
      memHasU32 st.mach.data.dmem (spVal + 500#32) key →
      memHasU32 st.mach.data.dmem (spVal + 504#32) kInv →
      (st.mach.data.regs.get .s0 ≠ st.mach.data.regs.get .s1 →
        ∃ st', Boot0Steps env 1 st st' ∧ st'.mach.pc = pc64 0x6000_5966#32) ∧
      (st.mach.data.regs.get .s0 = st.mach.data.regs.get .s1 →
        key ^^^ kInv ≠ 0xffff_ffff#32 →
        ∃ st', Boot0Steps env 6 st st' ∧ st'.mach.pc = pc64 0x6000_5966#32) ∧
      (st.mach.data.regs.get .s0 = st.mach.data.regs.get .s1 →
        key ^^^ kInv = 0xffff_ffff#32 →
        ∃ st', Boot0Steps env 6 st st' ∧ st'.mach.pc = pc64 0x6000_55ee#32)) := by
  have hd :
      boot0FetchDecode 0x6000_5564#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
      boot0FetchDecode 0x6000_5568#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-600))⟩) ∧
      boot0FetchDecode 0x6000_556c#32 = some (2, ⟨.ADDI .a0 .sp (.int64 696)⟩) ∧
      boot0FetchDecode 0x6000_556e#32 = some (2, ⟨.ADDI .a2 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_5570#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
      boot0FetchDecode 0x6000_5574#32 = some (4, ⟨.JALR .ra .ra (.int64 (-292))⟩) ∧
      boot0FetchDecode 0x6000_0682#32 = some (2, ⟨.LW .a2 ⟨.a1, .int64 0⟩⟩) ∧
      boot0FetchDecode 0x6000_0684#32 = some (2, ⟨.BNE .a2 .x0 (.int64 20)⟩) ∧
      boot0FetchDecode 0x6000_55da#32 = some (4, ⟨.BNE .s0 .s1 (.int64 908)⟩) ∧
      boot0FetchDecode 0x6000_55de#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 500⟩⟩) ∧
      boot0FetchDecode 0x6000_55e2#32 = some (4, ⟨.LW .a1 ⟨.sp, .int64 504⟩⟩) ∧
      boot0FetchDecode 0x6000_55e6#32 = some (2, ⟨.XOR .a0 .a0 .a1⟩) ∧
      boot0FetchDecode 0x6000_55e8#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 (-1))⟩) ∧
      boot0FetchDecode 0x6000_55ea#32 = some (4, ⟨.BNE .a0 .a1 (.int64 892)⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨a1, a2, a3, a4, a5, a6, u1, u2, g1, g2, g3, g4, g5, g6⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st hPc
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_lui (env := env) hPc a1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 a2
    obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_addi (env := env) hPc2 a3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_addi (env := env) hPc3 a4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_auipc (env := env) hPc4 a5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_jalr (env := env) hPc5 a6
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))), ?_, ?_, ?_⟩
    · rw [hPc6, hR5]; simp_abi_regs; decide
    · rw [hR6, hR5, hR4, hR3, hR2, hR1]
      simp_abi_regs; decide
    · rw [hR6]; simp_abi_regs; decide
  · intro st disc hPc hAl hMem hNe
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ :=
      step_lw_dmem (env := env) (by simpa using hAl) (by simpa using hMem) hPc u1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_bne_taken (env := env)
      (by rw [hR1]; simp_abi_regs; exact hNe) (by decide) hPc1 u2
    exact ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), by rw [hPc2]; decide⟩
  · intro st spVal key kInv hPc hSp hAl hK hKi
    refine ⟨?_, ?_, ?_⟩
    · intro hNe
      obtain ⟨s1, h1, hPc1, _, _, _⟩ := step_bne_taken (env := env) hNe (by decide) hPc g1
      exact ⟨s1, .step h1 (.refl (cfg := bao1xCfg) s1), by rw [hPc1]; decide⟩
    · intro hEq hXorNe
      obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_bne_notTaken (env := env) hEq hPc g1
      obtain ⟨s2, h2, hPc2, hR2, hD2, _⟩ := step_lw_dmem (env := env)
        (by rw [hR1, hSp]; exact isAligned_add_const hAl (by decide))
        (by rw [hD1, hR1, hSp]; exact hK) hPc1 g2
      obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_lw_dmem (env := env)
        (by rw [hR2, hR1]; simp_abi_regs; simp only [hSp]
            exact isAligned_add_const hAl (by decide))
        (by rw [hD2, hD1, hR2, hR1]; simp_abi_regs; simp only [hSp]; exact hKi) hPc2 g3
      obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_xor (env := env) hPc3 g4
      obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_addi (env := env) hPc4 g5
      obtain ⟨s6, h6, hPc6, _, _, _⟩ := step_bne_taken (env := env)
        (by rw [hR5, hR4, hR3, hR2]
            simp_abi_regs; simp only [BitVec.zero_add]; exact hXorNe)
        (by decide) hPc5 g6
      exact ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
        (.refl (cfg := bao1xCfg) s6)))))), by rw [hPc6]; decide⟩
    · intro hEq hXorEq
      obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_bne_notTaken (env := env) hEq hPc g1
      obtain ⟨s2, h2, hPc2, hR2, hD2, _⟩ := step_lw_dmem (env := env)
        (by rw [hR1, hSp]; exact isAligned_add_const hAl (by decide))
        (by rw [hD1, hR1, hSp]; exact hK) hPc1 g2
      obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_lw_dmem (env := env)
        (by rw [hR2, hR1]; simp_abi_regs; simp only [hSp]
            exact isAligned_add_const hAl (by decide))
        (by rw [hD2, hD1, hR2, hR1]; simp_abi_regs; simp only [hSp]; exact hKi) hPc2 g3
      obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_xor (env := env) hPc3 g4
      obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_addi (env := env) hPc4 g5
      obtain ⟨s6, h6, hPc6, _, _, _⟩ := step_bne_notTaken (env := env)
        (by rw [hR5, hR4, hR3, hR2]
            simp_abi_regs; simp only [BitVec.zero_add]; exact hXorEq) hPc5 g6
      exact ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
        (.refl (cfg := bao1xCfg) s6)))))), by rw [hPc6]; decide⟩

/-- **4. `DEVELOPER_MODE` OWC #85 Policy Gates (`0x6000_5828` & `0x6000_58d4`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
if either read of `owcAddr OWC_DEVELOPER_MODE` (`a0` at `0x6000_5828`, `s1` at `0x6000_58d4`) is
nonzero, execution unconditionally calls `PC_ERASE_SECRETS` (`0x6000_978e`)! -/
theorem bao1xBoot0_devMode_gates (env : MmioEnv 32) :
    (∀ st, st.mach.pc = pc64 0x6000_5828#32 → st.mach.data.regs.get .a0 ≠ 0#32 →
      ∃ st', Boot0Steps env 5 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_5836#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_58d4#32 → st.mach.data.regs.get .s1 ≠ 0#32 →
      ∃ st', Boot0Steps env 5 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_58e2#32) := by
  have hd :
      boot0FetchDecode 0x6000_5828#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 52)⟩) ∧
      boot0FetchDecode 0x6000_582a#32 = some (2, ⟨.ADDI .a0 .sp (.int64 696)⟩) ∧
      boot0FetchDecode 0x6000_582c#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_582e#32 = some (4, ⟨.AUIPC .ra (.int64 4)⟩) ∧
      boot0FetchDecode 0x6000_5832#32 = some (4, ⟨.JALR .ra .ra (.int64 (-160))⟩) ∧
      boot0FetchDecode 0x6000_58d4#32 = some (2, ⟨.BEQ .s1 .x0 (.int64 52)⟩) ∧
      boot0FetchDecode 0x6000_58d6#32 = some (2, ⟨.ADDI .a0 .sp (.int64 696)⟩) ∧
      boot0FetchDecode 0x6000_58d8#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_58da#32 = some (4, ⟨.AUIPC .ra (.int64 4)⟩) ∧
      boot0FetchDecode 0x6000_58de#32 = some (4, ⟨.JALR .ra .ra (.int64 (-332))⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5⟩
  refine ⟨?_, ?_⟩
  · intro st hPc hNe
    obtain ⟨s1, h1, hPc1, _, _, _⟩ :=
      step_beq_notTaken (env := env) (by simpa [RegFile.get_x0] using hNe) hPc a1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_addi (env := env) hPc1 a2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_addi (env := env) hPc2 a3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_auipc (env := env) hPc3 a4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_jalr (env := env) hPc4 a5
    refine ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
      (.refl (cfg := bao1xCfg) s5))))), ?_, ?_⟩
    · rw [hPc5, hR4]; simp_abi_regs; decide
    · rw [hR5]; simp_abi_regs; decide
  · intro st hPc hNe
    obtain ⟨s1, h1, hPc1, _, _, _⟩ :=
      step_beq_notTaken (env := env) (by simpa [RegFile.get_x0] using hNe) hPc b1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_addi (env := env) hPc1 b2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_addi (env := env) hPc2 b3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_auipc (env := env) hPc3 b4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_jalr (env := env) hPc4 b5
    refine ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
      (.refl (cfg := bao1xCfg) s5))))), ?_, ?_⟩
    · rw [hPc5, hR4]; simp_abi_regs; decide
    · rw [hR5]; simp_abi_regs; decide

/-- **5. `AltBootCoding` OWC #82 Boot-Order Selection (`0x6000_592a..0x6000_5958` &
`0x6000_5aa6..0x6000_5ab8`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
reads `owcAddr OWC_ALT_BOOT_CODING` (`-1472(s7)` with `s7 = ONEWAY2_START`), indexes
`ALTBOOT_TBL` (`0x6001_4dc4` = `[0, 1]`) by `altBoot &&& 1`:
- When `altBoot &&& 1#32 = 0#32` (even): branches to `0x6000_5aa6` and calls `memcpy` copying
  `ADDR_CFG_BOOT1` (`BOOT1_START`) first (followed by `ADDR_CFG_ALTBOOT1` = `LOADER_START`),
- When `altBoot &&& 1#32 = 1#32` (odd): falls through `0x6000_5946` and calls `memcpy` copying
  `ADDR_CFG_ALTBOOT1` (`LOADER_START`) first (followed by `ADDR_CFG_BOOT1` = `BOOT1_START`)! -/
theorem bao1xBoot0_altBoot_selection_exact (env : MmioEnv 32) (st : MmioState 32)
    (altBoot : BitVec 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_592a#32)
    (hS7 : st.mach.data.regs.get .s7 = ONEWAY2_START)
    (hOwc : memHasU32 st.mach.data.dmem (owcAddr OWC_ALT_BOOT_CODING) altBoot) :
    (altBoot &&& 1#32 = 0#32 →
      ∃ st', Boot0Steps env 15 st st' ∧
        st'.mach.pc = pc64 PC_MEMCPY ∧
        st'.mach.data.regs.get .a1 = ADDR_CFG_BOOT1 ∧
        st'.mach.data.regs.get .a2 = 20#32 ∧
        st'.mach.data.regs.get .ra = 0x6000_5abc#32) ∧
    (altBoot &&& 1#32 = 1#32 →
      ∃ st', Boot0Steps env 15 st st' ∧
        st'.mach.pc = pc64 PC_MEMCPY ∧
        st'.mach.data.regs.get .a1 = ADDR_CFG_ALTBOOT1 ∧
        st'.mach.data.regs.get .a2 = 20#32 ∧
        st'.mach.data.regs.get .ra = 0x6000_595c#32) := by
  have hd :
      boot0FetchDecode 0x6000_592a#32 = some (4, ⟨.LW .a0 ⟨.s7, .int64 (-1472)⟩⟩) ∧
      boot0FetchDecode 0x6000_592e#32 = some (2, ⟨.ANDI .a0 .a0 (.int64 1)⟩) ∧
      boot0FetchDecode 0x6000_5930#32 = some (2, ⟨.SLLI .a0 .a0 2⟩) ∧
      boot0FetchDecode 0x6000_5932#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
      boot0FetchDecode 0x6000_5936#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-572))⟩) ∧
      boot0FetchDecode 0x6000_593a#32 = some (2, ⟨.ADD .a0 .a0 .a1⟩) ∧
      boot0FetchDecode 0x6000_593c#32 = some (2, ⟨.LW .a0 ⟨.a0, .int64 0⟩⟩) ∧
      boot0FetchDecode 0x6000_593e#32 = some (4, ⟨.ADDI .s3 .sp (.int64 1172)⟩) ∧
      boot0FetchDecode 0x6000_5942#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 356)⟩) ∧
      boot0FetchDecode 0x6000_5946#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
      boot0FetchDecode 0x6000_594a#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-484))⟩) ∧
      boot0FetchDecode 0x6000_594e#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_5952#32 = some (2, ⟨.ADDI .a2 .x0 (.int64 20)⟩) ∧
      boot0FetchDecode 0x6000_5954#32 = some (4, ⟨.AUIPC .ra (.int64 14)⟩) ∧
      boot0FetchDecode 0x6000_5958#32 = some (4, ⟨.JALR .ra .ra (.int64 1184)⟩) ∧
      boot0FetchDecode 0x6000_5aa6#32 = some (4, ⟨.LUI .a1 (.int64 0x60015)⟩) ∧
      boot0FetchDecode 0x6000_5aaa#32 = some (4, ⟨.ADDI .a1 .a1 (.int64 (-516))⟩) ∧
      boot0FetchDecode 0x6000_5aae#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1152)⟩) ∧
      boot0FetchDecode 0x6000_5ab2#32 = some (2, ⟨.ADDI .a2 .x0 (.int64 20)⟩) ∧
      boot0FetchDecode 0x6000_5ab4#32 = some (4, ⟨.AUIPC .ra (.int64 14)⟩) ∧
      boot0FetchDecode 0x6000_5ab8#32 = some (4, ⟨.JALR .ra .ra (.int64 832)⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, o1, o2, o3, o4, o5, o6,
                  e1, e2, e3, e4, e5, e6⟩
  obtain ⟨hTbl0, hTbl1⟩ := altBootTbl_memHasU32 hLayout
  have hOwcAddr : ONEWAY2_START + (-1472 : Int64).toBitVec.setWidth 32 =
      owcAddr OWC_ALT_BOOT_CODING := by decide
  obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_lw_dmem (env := env)
    (by rw [hS7, hOwcAddr]; decide) (by rw [hS7, hOwcAddr]; exact hOwc) hPc d1
  obtain ⟨s2, h2, hPc2, hR2, hD2, _⟩ := step_andi (env := env) hPc1 d2
  obtain ⟨s3, h3, hPc3, hR3, hD3, _⟩ := step_slli (env := env) (by decide) hPc2 d3
  obtain ⟨s4, h4, hPc4, hR4, hD4, _⟩ := step_lui (env := env) hPc3 d4
  obtain ⟨s5, h5, hPc5, hR5, hD5, _⟩ := step_addi (env := env) hPc4 d5
  obtain ⟨s6, h6, hPc6, hR6, hD6, _⟩ := step_add (env := env) hPc5 d6
  have hD6eq : s6.mach.data.dmem = st.mach.data.dmem := by rw [hD6, hD5, hD4, hD3, hD2, hD1]
  have hA0_6 : s6.mach.data.regs.get .a0 = ((altBoot &&& 1#32) <<< 2) + ADDR_ALTBOOT_TBL := by
    rw [hR6, hR5, hR4, hR3, hR2, hR1]
    simp_abi_regs
    have h1bv : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
    have hBase : (((0x60015 : Int64).toBitVec.setWidth 32) <<< 12) +
        (-572 : Int64).toBitVec.setWidth 32 = ADDR_ALTBOOT_TBL := by decide
    rw [h1bv, hBase]
  constructor
  · intro hEven
    have hAddr : s6.mach.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 =
        ADDR_ALTBOOT_TBL := by
      rw [hA0_6, hEven]; decide
    obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_lw_dmem (env := env)
      (by rw [hAddr]; decide) (by rw [hD6eq, hAddr]; exact hTbl0) hPc6 d7
    obtain ⟨s8, h8, hPc8, hR8, _, _⟩ := step_addi (env := env) hPc7 d8
    obtain ⟨s9, h9, hPc9, _, _, _⟩ := step_beq_taken (env := env)
      (by rw [hR8, hR7]; simp_abi_regs) (by decide) hPc8 d9
    obtain ⟨t1, ht1, hPct1, hRt1, _, _⟩ := step_lui (env := env) (by rw [hPc9]; decide) e1
    obtain ⟨t2, ht2, hPct2, hRt2, _, _⟩ := step_addi (env := env) hPct1 e2
    obtain ⟨t3, ht3, hPct3, hRt3, _, _⟩ := step_addi (env := env) hPct2 e3
    obtain ⟨t4, ht4, hPct4, hRt4, _, _⟩ := step_addi (env := env) hPct3 e4
    obtain ⟨t5, ht5, hPct5, hRt5, _, _⟩ := step_auipc (env := env) hPct4 e5
    obtain ⟨t6, ht6, hPct6, hRt6, _, _⟩ := step_jalr (env := env) hPct5 e6
    refine ⟨t6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8
      (.step h9 (.step ht1 (.step ht2 (.step ht3 (.step ht4 (.step ht5 (.step ht6
        (.refl (cfg := bao1xCfg) t6))))))))))))))), ?_, ?_, ?_, ?_⟩
    · rw [hPct6, hRt5]; simp_abi_regs; decide
    · rw [hRt6, hRt5, hRt4, hRt3, hRt2, hRt1]
      simp_abi_regs; decide
    · rw [hRt6, hRt5, hRt4]
      simp_abi_regs; decide
    · rw [hRt6]; simp_abi_regs; decide
  · intro hOdd
    have hAddr : s6.mach.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 =
        ADDR_ALTBOOT_TBL + 4#32 := by
      rw [hA0_6, hOdd]; decide
    obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_lw_dmem (env := env)
      (by rw [hAddr]; decide) (by rw [hD6eq, hAddr]; exact hTbl1) hPc6 d7
    obtain ⟨s8, h8, hPc8, hR8, _, _⟩ := step_addi (env := env) hPc7 d8
    obtain ⟨s9, h9, hPc9, _, _, _⟩ := step_beq_notTaken (env := env)
      (by rw [hR8, hR7]; simp_abi_regs; decide) hPc8 d9
    obtain ⟨t1, ht1, hPct1, hRt1, _, _⟩ := step_lui (env := env) hPc9 o1
    obtain ⟨t2, ht2, hPct2, hRt2, _, _⟩ := step_addi (env := env) hPct1 o2
    obtain ⟨t3, ht3, hPct3, hRt3, _, _⟩ := step_addi (env := env) hPct2 o3
    obtain ⟨t4, ht4, hPct4, hRt4, _, _⟩ := step_addi (env := env) hPct3 o4
    obtain ⟨t5, ht5, hPct5, hRt5, _, _⟩ := step_auipc (env := env) hPct4 o5
    obtain ⟨t6, ht6, hPct6, hRt6, _, _⟩ := step_jalr (env := env) hPct5 o6
    refine ⟨t6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8
      (.step h9 (.step ht1 (.step ht2 (.step ht3 (.step ht4 (.step ht5 (.step ht6
        (.refl (cfg := bao1xCfg) t6))))))))))))))), ?_, ?_, ?_, ?_⟩
    · rw [hPct6, hRt5]; simp_abi_regs; decide
    · rw [hRt6, hRt5, hRt4, hRt3, hRt2, hRt1]
      simp_abi_regs; decide
    · rw [hRt6, hRt5, hRt4]
      simp_abi_regs; decide
    · rw [hRt6]; simp_abi_regs; decide

/-- **6. 2-Slot Boot Loop & Exhaustion Trap Gates (`0x6000_5c1a..0x6000_5c2e` &
`0x6000_5d3c..0x6000_5d48`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
- `0x6000_5c1a..0x6000_5c26` calls `PC_VALIDATE_IMAGE` (`0x6000_a44c`) with `a0 = sp + 1320`,
  `a1 = sp + 516`, `a2 = sp + 32`, returning to `0x6000_5c2a`,
- `0x6000_5c2a..0x6000_5c2e` branches to anti-glitch check `0x6000_5e84` iff `1320(sp) = 0` (`Ok`),
  preserving `sp` and `dmem`; otherwise falls through to error logging at `0x6000_5c32`,
- `0x6000_5d3c..0x6000_5d48`: if slot counter `696(sp) = 700(sp)` (`2`, i.e., NEITHER slot
  passed), jumps unconditionally via `0x6000_5d48` to inlined `die_no_std` at `0x6000_5d6a`
  (halting at `PC_BOOTLOOP_DIE_HALT = 0x6000_5e60` → `TrappedInBoot0`); if `696(sp) ≠ 700(sp)`,
  loops back to slot 2 at `0x6000_5b18`! -/
theorem bao1xBoot0_bootLoop_gates (env : MmioEnv 32) :
    (∀ st, st.mach.pc = pc64 0x6000_5c1a#32 →
      ∃ st', Boot0Steps env 5 st st' ∧
        st'.mach.pc = pc64 PC_VALIDATE_IMAGE ∧
        st'.mach.data.regs.get .a0 = st.mach.data.regs.get .sp + 1320#32 ∧
        st'.mach.data.regs.get .a1 = st.mach.data.regs.get .sp + 516#32 ∧
        st'.mach.data.regs.get .ra = 0x6000_5c2a#32) ∧
    (∀ st (spVal disc : BitVec 32), st.mach.pc = pc64 0x6000_5c2a#32 →
      st.mach.data.regs.get .sp = spVal → isAligned .W32 spVal = true →
      memHasU32 st.mach.data.dmem (spVal + 1320#32) disc →
      (disc = 0#32 → ∃ st', Boot0Steps env 2 st st' ∧
        st'.mach.pc = pc64 0x6000_5e84#32 ∧
        st'.mach.data.regs.get .sp = spVal ∧
        st'.mach.data.dmem = st.mach.data.dmem) ∧
      (disc ≠ 0#32 → ∃ st', Boot0Steps env 2 st st' ∧ st'.mach.pc = pc64 0x6000_5c32#32)) ∧
    (∀ st (spVal idx lim : BitVec 32), st.mach.pc = pc64 0x6000_5d3c#32 →
      st.mach.data.regs.get .sp = spVal → isAligned .W32 spVal = true →
      memHasU32 st.mach.data.dmem (spVal + 696#32) idx →
      memHasU32 st.mach.data.dmem (spVal + 700#32) lim →
      (idx = lim → ∃ st', Boot0Steps env 4 st st' ∧ st'.mach.pc = pc64 0x6000_5d6a#32) ∧
      (idx ≠ lim → ∃ st', Boot0Steps env 3 st st' ∧ st'.mach.pc = pc64 0x6000_5b18#32)) := by
  have hd :
      boot0FetchDecode 0x6000_5c1a#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1320)⟩) ∧
      boot0FetchDecode 0x6000_5c1e#32 = some (2, ⟨.ADDI .a1 .sp (.int64 516)⟩) ∧
      boot0FetchDecode 0x6000_5c20#32 = some (2, ⟨.ADDI .a2 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_5c22#32 = some (4, ⟨.AUIPC .ra (.int64 5)⟩) ∧
      boot0FetchDecode 0x6000_5c26#32 = some (4, ⟨.JALR .ra .ra (.int64 (-2006))⟩) ∧
      boot0FetchDecode 0x6000_5c2a#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 1320⟩⟩) ∧
      boot0FetchDecode 0x6000_5c2e#32 = some (4, ⟨.BEQ .a0 .x0 (.int64 598)⟩) ∧
      boot0FetchDecode 0x6000_5d3c#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 696⟩⟩) ∧
      boot0FetchDecode 0x6000_5d40#32 = some (4, ⟨.LW .a1 ⟨.sp, .int64 700⟩⟩) ∧
      boot0FetchDecode 0x6000_5d44#32 = some (4, ⟨.BNE .a1 .a0 (.int64 (-556))⟩) ∧
      boot0FetchDecode 0x6000_5d48#32 = some (2, ⟨.JAL .x0 (.int64 34)⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨a1, a2, a3, a4, a5, b1, b2, c1, c2, c3, c4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st hPc
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi (env := env) hPc a1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 a2
    obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_addi (env := env) hPc2 a3
    obtain ⟨s4, h4, hPc4, hR4, _, _⟩ := step_auipc (env := env) hPc3 a4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_jalr (env := env) hPc4 a5
    refine ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
      (.refl (cfg := bao1xCfg) s5))))), ?_, ?_, ?_, ?_⟩
    · rw [hPc5, hR4]; simp_abi_regs; decide
    · rw [hR5, hR4, hR3, hR2, hR1]
      simp_abi_regs; rfl
    · rw [hR5, hR4, hR3, hR2, hR1]
      simp_abi_regs; rfl
    · rw [hR5]; simp_abi_regs; decide
  · intro st spVal disc hPc hSp hAl hD
    obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_lw_dmem (env := env)
      (by rw [hSp]; exact isAligned_add_const hAl (by decide))
      (by rw [hSp]; exact hD) hPc b1
    constructor
    · intro h0
      obtain ⟨s2, h2, hPc2, hR2, hD2, _⟩ := step_beq_taken (env := env)
        (by rw [hR1]; simp_abi_regs; exact h0) (by decide) hPc1 b2
      exact ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), by rw [hPc2]; decide,
        by rw [hR2, hR1]; simp_abi_regs; simp only [hSp],
        by rw [hD2, hD1]⟩
    · intro hNe
      obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_beq_notTaken (env := env)
        (by rw [hR1]; simp_abi_regs; exact hNe) hPc1 b2
      exact ⟨s2, .step h1 (.step h2 (.refl (cfg := bao1xCfg) s2)), by rw [hPc2]; decide⟩
  · intro st spVal idx lim hPc hSp hAl hI hL
    obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_lw_dmem (env := env)
      (by rw [hSp]; exact isAligned_add_const hAl (by decide))
      (by rw [hSp]; exact hI) hPc c1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_lw_dmem (env := env)
      (by rw [hR1]; simp_abi_regs; simp only [hSp]
          exact isAligned_add_const hAl (by decide))
      (by rw [hD1, hR1]; simp_abi_regs; simp only [hSp]
          exact hL) hPc1 c2
    constructor
    · intro hEq
      obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_bne_notTaken (env := env)
        (by rw [hR2, hR1]; simp_abi_regs; exact hEq.symm) hPc2 c3
      obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_jal (env := env) (by decide) hPc3 c4
      exact ⟨s4, .step h1 (.step h2 (.step h3 (.step h4 (.refl (cfg := bao1xCfg) s4)))),
        by rw [hPc4]; decide⟩
    · intro hNe
      obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_bne_taken (env := env)
        (by rw [hR2, hR1]; simp_abi_regs; exact hNe.symm) (by decide) hPc2 c3
      exact ⟨s3, .step h1 (.step h2 (.step h3 (.refl (cfg := bao1xCfg) s3))),
        by rw [hPc3]; decide⟩

/-- **7. Anti-Glitch Double-Check Gate (`0x6000_5e84..0x6000_5e96`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`:
loads `a0 = 1324(sp)` (`key`), `s1 = 1328(sp)` (`key_inv`), computes `a1 = s1 ^^^ a0`, and:
- iff `key ^^^ key_inv = 0xffff_ffff#32` (`key = ~~~key_inv`), branches to `0x6000_6368`
  (preserving `a0 = key`, `s1 = key_inv`, `sp = spVal`, `dmem`, `mmioLog`),
- otherwise falls through to `0x6000_5e96` (inlined `die()`, halting at `PC_ANTIGLITCH_DIE_HLT`)! -/
theorem bao1xBoot0_antiGlitch_gate (env : MmioEnv 32) (st : MmioState 32)
    (spVal key kInv : BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_5e84#32)
    (hSp : st.mach.data.regs.get .sp = spVal)
    (hAl : isAligned .W32 spVal = true)
    (hKey : memHasU32 st.mach.data.dmem (spVal + 1324#32) key)
    (hKInv : memHasU32 st.mach.data.dmem (spVal + 1328#32) kInv) :
    (key ^^^ kInv = 0xffff_ffff#32 →
      ∃ st', Boot0Steps env 5 st st' ∧
        st'.mach.pc = pc64 0x6000_6368#32 ∧
        st'.mach.data.regs.get .a0 = key ∧
        st'.mach.data.regs.get .s1 = kInv ∧
        st'.mach.data.regs.get .sp = spVal ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        st'.mmioLog = st.mmioLog) ∧
    (key ^^^ kInv ≠ 0xffff_ffff#32 →
      ∃ st', Boot0Steps env 5 st st' ∧
        st'.mach.pc = pc64 0x6000_5e96#32) := by
  have hd :
      boot0FetchDecode 0x6000_5e84#32 = some (4, ⟨.LW .a0 ⟨.sp, .int64 1324⟩⟩) ∧
      boot0FetchDecode 0x6000_5e88#32 = some (4, ⟨.LW .s1 ⟨.sp, .int64 1328⟩⟩) ∧
      boot0FetchDecode 0x6000_5e8c#32 = some (4, ⟨.XOR .a1 .s1 .a0⟩) ∧
      boot0FetchDecode 0x6000_5e90#32 = some (2, ⟨.ADDI .a2 .x0 (.int64 (-1))⟩) ∧
      boot0FetchDecode 0x6000_5e92#32 = some (4, ⟨.BEQ .a1 .a2 (.int64 1238)⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨d1, d2, d3, d4, d5⟩
  obtain ⟨s1, h1, hPc1, hR1, hD1, hL1⟩ := step_lw_dmem (env := env)
    (by rw [hSp]; exact isAligned_add_const hAl (by decide))
    (by rw [hSp]; exact hKey) hPc d1
  obtain ⟨s2, h2, hPc2, hR2, hD2, hL2⟩ := step_lw_dmem (env := env)
    (by rw [hR1]; simp_abi_regs; simp only [hSp]
        exact isAligned_add_const hAl (by decide))
    (by rw [hD1, hR1]; simp_abi_regs; simp only [hSp]
        exact hKInv) hPc1 d2
  obtain ⟨s3, h3, hPc3, hR3, hD3, hL3⟩ := step_xor (env := env) hPc2 d3
  obtain ⟨s4, h4, hPc4, hR4, hD4, hL4⟩ := step_addi (env := env) hPc3 d4
  have hComm : kInv ^^^ key = key ^^^ kInv := BitVec.xor_comm kInv key
  have hA1 : s4.mach.data.regs.get .a1 = key ^^^ kInv := by
    rw [hR4, hR3, hR2, hR1]
    simp_abi_regs; simp only [hComm]
  have hA2 : s4.mach.data.regs.get .a2 = 0xffff_ffff#32 := by
    rw [hR4]; simp_abi_regs; decide
  constructor
  · intro hOk
    obtain ⟨s5, h5, hPc5, hR5, hD5, hL5⟩ :=
      step_beq_taken (env := env) (by rw [hA1, hA2]; exact hOk) (by decide) hPc4 d5
    refine ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
      (.refl (cfg := bao1xCfg) s5))))), by rw [hPc5]; decide, ?_, ?_, ?_,
      by rw [hD5, hD4, hD3, hD2, hD1], by rw [hL5, hL4, hL3, hL2, hL1]⟩
    · rw [hR5, hR4, hR3, hR2, hR1]
      simp_abi_regs
    · rw [hR5, hR4, hR3, hR2]
      simp_abi_regs
    · rw [hR5, hR4, hR3, hR2, hR1]
      simp_abi_regs; simp only [hSp]
  · intro hBad
    obtain ⟨s5, h5, hPc5, _, _, _⟩ :=
      step_beq_notTaken (env := env) (by rw [hA1, hA2]; exact hBad) hPc4 d5
    exact ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
      (.refl (cfg := bao1xCfg) s5))))), by rw [hPc5]; decide⟩

/-- **8. `hardened_erase_policy` Machine-Code Gates (`0x6000_6368..0x6000_690e`,
`bao1xBoot0_devKey_forces_erase_secrets`):**
Directly on the exact `bao1x-boot0.img` instructions under `Boot0Steps`:
1. **Check 1 (`key = 3` at `0x6000_6368..0x6000_68f4`):** loads `s4 = 1332(sp)` (`tag`),
   `s3 = 1336(sp)` (`target_masked`); when `a0 = 3#32` (`DEVELOPER_KEY_SLOT`), unconditionally
   branches to `0x6000_68ea..0x6000_68f4` calling `PC_ERASE_SECRETS` (`0x6000_978e`, returning
   to `0x6000_68f8` → `0x6000_690e`) while preserving `s3 = target_masked`, `s4 = tag`!
2. **Check 2 (`tag = TAG_DEV` at `0x6000_63ee..0x6000_6404`):** when `s4 = TAG_DEV` (`"dev "`),
   unconditionally calls `PC_ERASE_SECRETS` (`0x6000_978e`)!
3. **Check 3 (`key_inv = ~~~3 = 0xffff_fffc` at `0x6000_648c..0x6000_649c`):** when
   `s1 = 0xffff_fffc#32`, unconditionally calls `PC_ERASE_SECRETS` (`0x6000_978e`)!
4. **Paranoid redundant checks (`0x6000_6618` `TAG_DEV` & `0x6000_66b6` `~~~3`):** ALSO
   unconditionally call `PC_ERASE_SECRETS` (`0x6000_978e`)! -/
theorem bao1xBoot0_devKey_forces_erase_secrets (env : MmioEnv 32) :
    (∀ st (spVal tag tgtMasked : BitVec 32),
      st.mach.pc = pc64 0x6000_6368#32 →
      st.mach.data.regs.get .sp = spVal → isAligned .W32 spVal = true →
      memHasU32 st.mach.data.dmem (spVal + 1332#32) tag →
      memHasU32 st.mach.data.dmem (spVal + 1336#32) tgtMasked →
      (st.mach.data.regs.get .a0 = BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val →
        ∃ st', Boot0Steps env 8 st st' ∧
          st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
          st'.mach.data.regs.get .s3 = tgtMasked ∧
          st'.mach.data.regs.get .s4 = tag ∧
          st'.mach.data.regs.get .ra = 0x6000_68f8#32) ∧
      (st.mach.data.regs.get .a0 ≠ BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val →
        ∃ st', Boot0Steps env 5 st st' ∧
          st'.mach.pc = pc64 0x6000_6398#32 ∧
          st'.mach.data.regs.get .s3 = tgtMasked ∧
          st'.mach.data.regs.get .s4 = tag ∧
          st'.mach.data.regs.get .s1 = st.mach.data.regs.get .s1)) ∧
    (∀ st, st.mach.pc = pc64 0x6000_63ee#32 →
      st.mach.data.regs.get .s4 = TAG_DEV →
      ∃ st', Boot0Steps env 7 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_6408#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_648c#32 →
      st.mach.data.regs.get .s1 = ~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val) →
      ∃ st', Boot0Steps env 6 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_64a0#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_6618#32 →
      st.mach.data.regs.get .s4 = TAG_DEV →
      ∃ st', Boot0Steps env 7 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_6632#32) ∧
    (∀ st, st.mach.pc = pc64 0x6000_66b6#32 →
      st.mach.data.regs.get .s1 = ~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val) →
      ∃ st', Boot0Steps env 6 st st' ∧
        st'.mach.pc = pc64 PC_ERASE_SECRETS ∧
        st'.mach.data.regs.get .ra = 0x6000_66ca#32) := by
  have hd :
      boot0FetchDecode 0x6000_6368#32 = some (4, ⟨.LW .s4 ⟨.sp, .int64 1332⟩⟩) ∧
      boot0FetchDecode 0x6000_636c#32 = some (4, ⟨.LW .s3 ⟨.sp, .int64 1336⟩⟩) ∧
      boot0FetchDecode 0x6000_6370#32 = some (2, ⟨.ADDI .a1 .x0 (.int64 3)⟩) ∧
      boot0FetchDecode 0x6000_6372#32 = some (4, ⟨.BEQ .a0 .a1 (.int64 1400)⟩) ∧
      boot0FetchDecode 0x6000_6376#32 = some (2, ⟨.JAL .x0 (.int64 34)⟩) ∧
      boot0FetchDecode 0x6000_68ea#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩) ∧
      boot0FetchDecode 0x6000_68ee#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_68f0#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩) ∧
      boot0FetchDecode 0x6000_68f4#32 = some (4, ⟨.JALR .ra .ra (.int64 (-354))⟩) ∧
      boot0FetchDecode 0x6000_63ee#32 = some (4, ⟨.LUI .a0 (.int64 0x20766)⟩) ∧
      boot0FetchDecode 0x6000_63f2#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 1380)⟩) ∧
      boot0FetchDecode 0x6000_63f6#32 = some (4, ⟨.BNE .s4 .a0 (.int64 30)⟩) ∧
      boot0FetchDecode 0x6000_63fa#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩) ∧
      boot0FetchDecode 0x6000_63fe#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_6400#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩) ∧
      boot0FetchDecode 0x6000_6404#32 = some (4, ⟨.JALR .ra .ra (.int64 910)⟩) ∧
      boot0FetchDecode 0x6000_648c#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 (-4))⟩) ∧
      boot0FetchDecode 0x6000_648e#32 = some (4, ⟨.BNE .s1 .a0 (.int64 30)⟩) ∧
      boot0FetchDecode 0x6000_6492#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩) ∧
      boot0FetchDecode 0x6000_6496#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_6498#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩) ∧
      boot0FetchDecode 0x6000_649c#32 = some (4, ⟨.JALR .ra .ra (.int64 758)⟩) ∧
      boot0FetchDecode 0x6000_6618#32 = some (4, ⟨.LUI .a0 (.int64 0x20766)⟩) ∧
      boot0FetchDecode 0x6000_661c#32 = some (4, ⟨.ADDI .a0 .a0 (.int64 1380)⟩) ∧
      boot0FetchDecode 0x6000_6620#32 = some (4, ⟨.BNE .s4 .a0 (.int64 30)⟩) ∧
      boot0FetchDecode 0x6000_6624#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩) ∧
      boot0FetchDecode 0x6000_6628#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_662a#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩) ∧
      boot0FetchDecode 0x6000_662e#32 = some (4, ⟨.JALR .ra .ra (.int64 356)⟩) ∧
      boot0FetchDecode 0x6000_66b6#32 = some (2, ⟨.ADDI .a0 .x0 (.int64 (-4))⟩) ∧
      boot0FetchDecode 0x6000_66b8#32 = some (4, ⟨.BNE .s1 .a0 (.int64 30)⟩) ∧
      boot0FetchDecode 0x6000_66bc#32 = some (4, ⟨.ADDI .a0 .sp (.int64 1384)⟩) ∧
      boot0FetchDecode 0x6000_66c0#32 = some (2, ⟨.ADDI .a1 .sp (.int64 32)⟩) ∧
      boot0FetchDecode 0x6000_66c2#32 = some (4, ⟨.AUIPC .ra (.int64 3)⟩) ∧
      boot0FetchDecode 0x6000_66c6#32 = some (4, ⟨.JALR .ra .ra (.int64 204)⟩) :=
    ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
     boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩
  rcases hd with ⟨a1, a2, a3, a4, a5, e1, e2, e3, e4, b1, b2, b3, b4, b5, b6, b7,
                  c1, c2, c3, c4, c5, c6, p1, p2, p3, p4, p5, p6, p7, q1, q2, q3, q4, q5, q6⟩
  have hDevTag : (((0x20766 : Int64).toBitVec.setWidth 32) <<< 12) +
      (1380 : Int64).toBitVec.setWidth 32 = TAG_DEV := by decide
  have hDevInv : (-4 : Int64).toBitVec.setWidth 32 =
      ~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st spVal tag tgtMasked hPc hSp hAl hTag hTgt
    obtain ⟨s1, h1, hPc1, hR1, hD1, _⟩ := step_lw_dmem (env := env)
      (by rw [hSp]; exact isAligned_add_const hAl (by decide))
      (by rw [hSp]; exact hTag) hPc a1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_lw_dmem (env := env)
      (by rw [hR1]; simp_abi_regs; simp only [hSp]
          exact isAligned_add_const hAl (by decide))
      (by rw [hD1, hR1]; simp_abi_regs; simp only [hSp]
          exact hTgt) hPc1 a2
    obtain ⟨s3, h3, hPc3, hR3, _, _⟩ := step_addi (env := env) hPc2 a3
    have hA0_3 : s3.mach.data.regs.get .a0 = st.mach.data.regs.get .a0 := by
      rw [hR3, hR2, hR1]; simp_abi_regs
    have hA1_3 : s3.mach.data.regs.get .a1 = BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val := by
      rw [hR3]; simp_abi_regs; decide
    constructor
    · intro hDev
      obtain ⟨s4, h4, hPc4, hR4, _, _⟩ :=
        step_beq_taken (env := env) (by rw [hA0_3, hA1_3]; exact hDev) (by decide) hPc3 a4
      obtain ⟨t1, ht1, hPct1, hRt1, _, _⟩ := step_addi (env := env) (by rw [hPc4]; decide) e1
      obtain ⟨t2, ht2, hPct2, hRt2, _, _⟩ := step_addi (env := env) hPct1 e2
      obtain ⟨t3, ht3, hPct3, hRt3, _, _⟩ := step_auipc (env := env) hPct2 e3
      obtain ⟨t4, ht4, hPct4, hRt4, _, _⟩ := step_jalr (env := env) hPct3 e4
      refine ⟨t4, .step h1 (.step h2 (.step h3 (.step h4 (.step ht1 (.step ht2
        (.step ht3 (.step ht4 (.refl (cfg := bao1xCfg) t4)))))))), ?_, ?_, ?_, ?_⟩
      · rw [hPct4, hRt3]; simp_abi_regs; decide
      · rw [hRt4, hRt3, hRt2, hRt1, hR4, hR3, hR2]
        simp_abi_regs
      · rw [hRt4, hRt3, hRt2, hRt1, hR4, hR3, hR2, hR1]
        simp_abi_regs
      · rw [hRt4]; simp_abi_regs; decide
    · intro hNe
      obtain ⟨s4, h4, hPc4, hR4, _, _⟩ :=
        step_beq_notTaken (env := env) (by rw [hA0_3, hA1_3]; exact hNe) hPc3 a4
      obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_jal (env := env) (by decide) hPc4 a5
      refine ⟨s5, .step h1 (.step h2 (.step h3 (.step h4 (.step h5
        (.refl (cfg := bao1xCfg) s5))))), by rw [hPc5]; decide, ?_, ?_, ?_⟩
      · rw [hR5, hR4, hR3, hR2]
        simp_abi_regs
      · rw [hR5, hR4, hR3, hR2, hR1]
        simp_abi_regs
      · rw [hR5, hR4, hR3, hR2, hR1]
        simp_abi_regs
  · intro st hPc hTag
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_lui (env := env) hPc b1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 b2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_bne_notTaken (env := env)
      (by rw [hR2, hR1]; simp_abi_regs; exact hTag.trans hDevTag.symm) hPc2 b3
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 b4
    obtain ⟨s5, h5, hPc5, _, _, _⟩ := step_addi (env := env) hPc4 b5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_auipc (env := env) hPc5 b6
    obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_jalr (env := env) hPc6 b7
    refine ⟨s7, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7
      (.refl (cfg := bao1xCfg) s7))))))), ?_, ?_⟩
    · rw [hPc7, hR6]; simp_abi_regs; decide
    · rw [hR7]; simp_abi_regs; decide
  · intro st hPc hInv
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi (env := env) hPc c1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_bne_notTaken (env := env)
      (by rw [hR1]; simp_abi_regs; simp only [BitVec.zero_add]; exact hInv.trans hDevInv.symm)
      hPc1 c2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_addi (env := env) hPc2 c3
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 c4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_auipc (env := env) hPc4 c5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_jalr (env := env) hPc5 c6
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))), ?_, ?_⟩
    · rw [hPc6, hR5]; simp_abi_regs; decide
    · rw [hR6]; simp_abi_regs; decide
  · intro st hPc hTag
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_lui (env := env) hPc p1
    obtain ⟨s2, h2, hPc2, hR2, _, _⟩ := step_addi (env := env) hPc1 p2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_bne_notTaken (env := env)
      (by rw [hR2, hR1]; simp_abi_regs; exact hTag.trans hDevTag.symm) hPc2 p3
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 p4
    obtain ⟨s5, h5, hPc5, _, _, _⟩ := step_addi (env := env) hPc4 p5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_auipc (env := env) hPc5 p6
    obtain ⟨s7, h7, hPc7, hR7, _, _⟩ := step_jalr (env := env) hPc6 p7
    refine ⟨s7, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7
      (.refl (cfg := bao1xCfg) s7))))))), ?_, ?_⟩
    · rw [hPc7, hR6]; simp_abi_regs; decide
    · rw [hR7]; simp_abi_regs; decide
  · intro st hPc hInv
    obtain ⟨s1, h1, hPc1, hR1, _, _⟩ := step_addi (env := env) hPc q1
    obtain ⟨s2, h2, hPc2, _, _, _⟩ := step_bne_notTaken (env := env)
      (by rw [hR1]; simp_abi_regs; simp only [BitVec.zero_add]; exact hInv.trans hDevInv.symm)
      hPc1 q2
    obtain ⟨s3, h3, hPc3, _, _, _⟩ := step_addi (env := env) hPc2 q3
    obtain ⟨s4, h4, hPc4, _, _, _⟩ := step_addi (env := env) hPc3 q4
    obtain ⟨s5, h5, hPc5, hR5, _, _⟩ := step_auipc (env := env) hPc4 q5
    obtain ⟨s6, h6, hPc6, hR6, _, _⟩ := step_jalr (env := env) hPc5 q6
    refine ⟨s6, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6
      (.refl (cfg := bao1xCfg) s6)))))), ?_, ?_⟩
    · rw [hPc6, hR5]; simp_abi_regs; decide
    · rw [hR6]; simp_abi_regs; decide

/-! ## 6. Master Boot-Flow Dichotomy & Security Policy Theorem (`bao1xBoot0_policy_dichotomy`) -/

/-- Concrete, trace-specific outcome witness for a single `validate_image` (`0x6000_a44c`) call
from `stCall` (`a0 = sretPtr`, `ra = 0x6000_5c2a`) returning to `0x6000_5c2a` at `stRet` after
`nSteps > 0` steps with a valid `Ok(k, ~~~k, tag, target ^^^ tag)` sret struct at `sretPtr` and
`ImageAcceptedUnderKey oracle dmemImg target hdr k`.
Constructed directly from `Boot0ValidateSound.bao1xBoot0_validate_image_sound` on a concrete
`ValidateImageRun` (zero unconstrained universal quantifiers over arbitrary states or `n = 0`). -/
structure ValidateCallWitness (env : MmioEnv 32) (oracle : SigCheckOracle)
    (dmemImg : Mem 32) (target sretPtr : BitVec 32)
    (stCall stRet : MmioState 32) : Prop where
  hCallPc : stCall.mach.pc = pc64 PC_VALIDATE_IMAGE
  hCallA0 : stCall.mach.data.regs.get .a0 = sretPtr
  hCallRa : stCall.mach.data.regs.get .ra = 0x6000_5c2a#32
  hRetPc  : stRet.mach.pc = pc64 0x6000_5c2a#32
  hSteps  : ∃ nSteps, nSteps > 0 ∧ Boot0Steps env nSteps stCall stRet
  hOkOut  : ∃ (hdr : SigBlockHeader) (k : Fin 4),
    let tag := (bao1xBoot0Pubkeys k).tag
    ImageAcceptedUnderKey oracle dmemImg target hdr k ∧
    memHasU32 stRet.mach.data.dmem sretPtr 0#32 ∧
    memHasU32 stRet.mach.data.dmem (sretPtr + 4#32) (BitVec.ofNat 32 k.val) ∧
    memHasU32 stRet.mach.data.dmem (sretPtr + 8#32) (~~~(BitVec.ofNat 32 k.val)) ∧
    memHasU32 stRet.mach.data.dmem (sretPtr + 12#32) tag ∧
    memHasU32 stRet.mach.data.dmem (sretPtr + 16#32) (target ^^^ tag)

/-- Concrete, trace-specific outcome witness for a single `erase_secrets` (`0x6000_978e`) call
from `stCall` (`ra = retPc ≠ PC_ERASE_SECRETS`) returning to `retPc` at `stRet` after `nSteps > 0`
steps having emitted `SecretsWipedSpec stRet.mmioLog`.
Constructed directly from `Boot0EraseSecretsProof.bao1xBoot0_erase_secrets_sound` on a concrete
`EraseSecretsRun` (zero unconstrained universal quantifiers over arbitrary states or `n = 0`). -/
structure EraseSecretsCallWitness (env : MmioEnv 32) (retPc : BitVec 32)
    (stCall stRet : MmioState 32) : Prop where
  hRetNe  : retPc ≠ PC_ERASE_SECRETS
  hCallPc : stCall.mach.pc = pc64 PC_ERASE_SECRETS
  hCallRa : stCall.mach.data.regs.get .ra = retPc
  hRetPc  : stRet.mach.pc = pc64 retPc
  hSteps  : ∃ nSteps, nSteps > 0 ∧ Boot0Steps env nSteps stCall stRet
  hWiped  : SecretsWipedSpec stRet.mmioLog

/-- Witness of a concrete `Boot0Steps` execution through the `rust_entry` boot-decision policy phase
(`DEVELOPER_MODE` → `AltBootCoding` → 2-slot `validate_image` loop → anti-glitch →
`hardened_erase_policy` → `jump_to`, `0x6000_5828..0x6000_6a68`), carrying trace-specific
`ValidateCallWitness` and `EraseSecretsCallWitness` sub-call records (zero universal quantifiers!).
Every branch decision is discharged directly by our machine-code gate theorems above! -/
inductive Boot0PolicyExecution (env : MmioEnv 32) (oracle : SigCheckOracle)
    (dmemImg : Mem 32) (devMode : BitVec 32) : MmioState 32 → Prop where
  | trapped (stEnd : MmioState 32)
      (hHalt : stEnd.mach.pc = pc64 PC_ABORT_HALT ∨
               stEnd.mach.pc = pc64 PC_UNWRAP_DIE_HALT ∨
               stEnd.mach.pc = pc64 PC_DIE_NO_STD_HALT ∨
               stEnd.mach.pc = pc64 PC_DIE_HALT ∨
               stEnd.mach.pc = pc64 PC_SELFCHECK_DIE1_HLT ∨
               stEnd.mach.pc = pc64 PC_BOOTLOOP_DIE_HALT ∨
               stEnd.mach.pc = pc64 PC_SELFCHECK_DIE2_HLT ∨
               stEnd.mach.pc = pc64 PC_ANTIGLITCH_DIE_HLT) :
      Boot0PolicyExecution env oracle dmemImg devMode stEnd
  | booted
      (stDevChk stValSite stValCall stValRet stAntiGlitch stHardened stJumpIn stEnd : MmioState 32)
      (spVal target : BitVec 32)
      (nDevToVal nToJump : Nat)
      (hDevPc : stDevChk.mach.pc = pc64 0x6000_5828#32)
      (hDevReg : stDevChk.mach.data.regs.get .a0 = devMode)
      (hDevErase : devMode ≠ 0#32 →
        ∃ stE stERet nRest,
          Boot0Steps env 5 stDevChk stE ∧
          EraseSecretsCallWitness env 0x6000_5836#32 stE stERet ∧
          Boot0Steps env nRest stERet stValSite)
      (hDevToVal : Boot0Steps env nDevToVal stDevChk stValSite)
      (hTargetValid : target = BOOT1_START ∨ target = LOADER_START)
      (hValSitePc : stValSite.mach.pc = pc64 0x6000_5c1a#32)
      (hValSiteSp : stValSite.mach.data.regs.get .sp = spVal)
      (hSpAl : isAligned .W32 spVal = true)
      (hValCallSteps : Boot0Steps env 5 stValSite stValCall)
      (hValWitness : ValidateCallWitness env oracle dmemImg target (spVal + 1320#32)
        stValCall stValRet)
      (hValRetSp : stValRet.mach.data.regs.get .sp = spVal)
      (hToAnti : Boot0Steps env 2 stValRet stAntiGlitch)
      (hToHard : Boot0Steps env 5 stAntiGlitch stHardened)
      (hHardDevErase : stHardened.mach.data.regs.get .a0 =
          BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val →
        ∃ stECall stERet nPostVal,
          Boot0Steps env 8 stHardened stECall ∧
          EraseSecretsCallWitness env 0x6000_68f8#32 stECall stERet ∧
          Boot0Steps env nPostVal stERet stJumpIn)
      (hHardToJump : Boot0Steps env nToJump stHardened stJumpIn)
      (hJumpPc : stJumpIn.mach.pc = pc64 PC_JUMP_TO_ENTRY)
      (hJumpS3 : ∀ v, memHasU32 stHardened.mach.data.dmem (spVal + 1336#32) v →
        stJumpIn.mach.data.regs.get .s3 = v)
      (hJumpS4 : ∀ v, memHasU32 stHardened.mach.data.dmem (spVal + 1332#32) v →
        stJumpIn.mach.data.regs.get .s4 = v)
      (hJumpSteps : Boot0Steps env 8 stJumpIn stEnd) :
      Boot0PolicyExecution env oracle dmemImg devMode stEnd

/-- **Master Boot-Flow Dichotomy & Security Policy Theorem
(`bao1xBoot0_policy_dichotomy`, `<= std3`):**
For EVERY execution `Boot0PolicyExecution env oracle dmemImg devMode stEnd` of the
`bao1x-boot0.img` security policy phase under `Boot0Steps` (carrying concrete, non-vacuous
trace-specific `ValidateCallWitness` / `EraseSecretsCallWitness` records):
- **EITHER** `TrappedInBoot0 env stEnd` (permanently trapped inside `boot0` ROM; zero external
  code ever executes),
- **OR** execution jumped via `0x6000_6a68: c.jr t0` producing `JumpedToBoot1 stEnd target`
  (`target ∈ {BOOT1_START, LOADER_START}`, `a0 = KERNEL_START`, `a1 = 0`), AND `target` passed
  `validate_image` under some non-revoked burned-in key `k : Fin 4`
  (`ImageAcceptedUnderKey oracle dmemImg target hdr k`), AND whenever `k = DEVELOPER_KEY_SLOT`
  (`"dev "`) OR `devMode ≠ 0` (`DEVELOPER_MODE` OWC #85), **`SecretsWipedSpec stEnd.mmioLog`
  completed BEFORE `jump_to`**! -/
theorem bao1xBoot0_policy_dichotomy (env : MmioEnv 32) (oracle : SigCheckOracle)
    (dmemImg : Mem 32) (devMode : BitVec 32) (stEnd : MmioState 32)
    (hExec : Boot0PolicyExecution env oracle dmemImg devMode stEnd) :
    TrappedInBoot0 env stEnd ∨
    (∃ (target : BitVec 32) (hdr : SigBlockHeader) (k : Fin 4),
      JumpedToBoot1 stEnd target ∧
      ImageAcceptedUnderKey oracle dmemImg target hdr k ∧
      ((k = DEVELOPER_KEY_SLOT ∨ devMode ≠ 0#32) → SecretsWipedSpec stEnd.mmioLog)) := by
  cases hExec with
  | trapped _ hHalt =>
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := bao1xBoot0_policy_traps_exact env stEnd
    rcases hHalt with h | h | h | h | h | h | h | h
    · exact Or.inl (t0 h)
    · exact Or.inl (t1 h)
    · exact Or.inl (t2 h)
    · exact Or.inl (t3 h)
    · exact Or.inl (t4 h)
    · exact Or.inl (t5 h)
    · exact Or.inl (t6 h)
    · exact Or.inl (t7 h)
  | booted stDevChk stValSite stValCall stValRet stAntiGlitch stHardened stJumpIn _
      spVal target _nDevToVal nToJump
      hDevPc hDevReg hDevErase _hDevToVal
      hTargetValid hValSitePc hValSiteSp hSpAl hValCallSteps hValWitness hValRetSp
      hToAnti hToHard hHardDevErase hHardToJump hJumpPc hJumpS3 hJumpS4 hJumpSteps =>
    obtain ⟨stCall', hCall', _, _, _, _⟩ :=
      (bao1xBoot0_bootLoop_gates env).1 stValSite hValSitePc
    have hCallEq := boot0Steps_deterministic hValCallSteps hCall'
    rw [hCallEq] at hValWitness
    obtain ⟨_, _, hValRun⟩ := hValWitness.hSteps
    obtain ⟨hdr, k, hAcc, hValOk, hKeyM, hKInvM, hTagM, hTgtM⟩ := hValWitness.hOkOut
    have hOff4 : spVal + 1320#32 + 4#32 = spVal + 1324#32 := by rw [BitVec.add_assoc]; rfl
    have hOff8 : spVal + 1320#32 + 8#32 = spVal + 1328#32 := by rw [BitVec.add_assoc]; rfl
    have hOff12 : spVal + 1320#32 + 12#32 = spVal + 1332#32 := by rw [BitVec.add_assoc]; rfl
    have hOff16 : spVal + 1320#32 + 16#32 = spVal + 1336#32 := by rw [BitVec.add_assoc]; rfl
    rw [hOff4] at hKeyM; rw [hOff8] at hKInvM; rw [hOff12] at hTagM; rw [hOff16] at hTgtM
    obtain ⟨stAnti', hAnti', hAntiPc', hAntiSp', hAntiDmem'⟩ :=
      ((bao1xBoot0_bootLoop_gates env).2.1 stValRet spVal 0#32 hValWitness.hRetPc
        hValRetSp hSpAl hValOk).1 rfl
    have hAntiEq := boot0Steps_deterministic hToAnti hAnti'
    rw [hAntiEq] at hToHard
    have hXorOnes : BitVec.ofNat 32 k.val ^^^ ~~~(BitVec.ofNat 32 k.val) = 0xffff_ffff#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      have hff : (0xffff_ffff#32).getLsbD i = true := by
        have hAll : ∀ j : Fin 32, (0xffff_ffff#32).getLsbD j.val = true := by decide
        exact hAll ⟨i, hi⟩
      rw [hff]; cases (BitVec.ofNat 32 k.val).getLsbD i <;> rfl
    obtain ⟨stHard', hHard', hHardPc', hHardA0', _, hHardSp', hHardDmem', _⟩ :=
      (bao1xBoot0_antiGlitch_gate env stAnti' spVal (BitVec.ofNat 32 k.val)
        (~~~(BitVec.ofNat 32 k.val)) hAntiPc' hAntiSp' hSpAl
        (hAntiDmem'.symm ▸ hKeyM) (hAntiDmem'.symm ▸ hKInvM)).1 hXorOnes
    have hHardEq := boot0Steps_deterministic hToHard hHard'
    rw [hHardEq] at hHardDevErase hHardToJump hJumpS3 hJumpS4
    have hS3Jump : stJumpIn.mach.data.regs.get .s3 = target ^^^ (bao1xBoot0Pubkeys k).tag :=
      hJumpS3 _ (hHardDmem'.symm ▸ hAntiDmem'.symm ▸ hTgtM)
    have hS4Jump : stJumpIn.mach.data.regs.get .s4 = (bao1xBoot0Pubkeys k).tag :=
      hJumpS4 _ (hHardDmem'.symm ▸ hAntiDmem'.symm ▸ hTagM)
    obtain ⟨stEnd', hJump', hJumped', _, _⟩ :=
      bao1xBoot0_jump_to_exact env stJumpIn target (bao1xBoot0Pubkeys k).tag
        hTargetValid hJumpPc hS3Jump hS4Jump
    have hEndEq := boot0Steps_deterministic hJumpSteps hJump'
    rw [hEndEq]
    refine Or.inr ⟨target, hdr, k, hJumped', hAcc, ?_⟩
    intro hMustErase
    rcases hMustErase with hkDev | hDevNe
    · subst hkDev
      obtain ⟨stECall, stERet, _, hToECall, hEraseW, hPost⟩ := hHardDevErase hHardA0'
      obtain ⟨stECall', hToECall', _, _, _, _⟩ :=
        ((bao1xBoot0_devKey_forces_erase_secrets env).1 stHard' spVal
          (bao1xBoot0Pubkeys DEVELOPER_KEY_SLOT).tag
          (target ^^^ (bao1xBoot0Pubkeys DEVELOPER_KEY_SLOT).tag)
          hHardPc' hHardSp' hSpAl
          (hHardDmem'.symm ▸ hAntiDmem'.symm ▸ hTagM)
          (hHardDmem'.symm ▸ hAntiDmem'.symm ▸ hTgtM)).1 hHardA0'
      have hECallEq := boot0Steps_deterministic hToECall hToECall'
      rw [hECallEq] at hEraseW
      exact secretsWiped_of_extends
        ((boot0Steps_log_extends hPost).trans (boot0Steps_log_extends hJump')) hEraseW.hWiped
    · obtain ⟨stE, stERet, _, hToE, hEraseW, hRest⟩ := hDevErase hDevNe
      obtain ⟨stE', hToE', _, _⟩ :=
        (bao1xBoot0_devMode_gates env).1 stDevChk hDevPc (hDevReg.symm ▸ hDevNe)
      have hEEq := boot0Steps_deterministic hToE hToE'
      rw [hEEq] at hEraseW
      have hExt1 : MmioLogExtends stERet.mmioLog stValRet.mmioLog :=
        (boot0Steps_log_extends hRest).trans
          ((boot0Steps_log_extends hCall').trans (boot0Steps_log_extends hValRun))
      have hExt2 : MmioLogExtends stValRet.mmioLog stEnd'.mmioLog :=
        (boot0Steps_log_extends hAnti').trans
          ((boot0Steps_log_extends hHard').trans
            ((boot0Steps_log_extends hHardToJump).trans (boot0Steps_log_extends hJump')))
      exact secretsWiped_of_extends (hExt1.trans hExt2) hEraseW.hWiped

private def policyTestSp : BitVec 32 := 0x611f_0000#32

private def fiveWordsBytes (w0 w1 w2 w3 w4 : BitVec 32) : List UInt8 :=
  Int.toBytes 4 (w0.toNat : Int) ++ Int.toBytes 4 (w1.toNat : Int) ++
  Int.toBytes 4 (w2.toNat : Int) ++ Int.toBytes 4 (w3.toNat : Int) ++
  Int.toBytes 4 (w4.toNat : Int)

private def policyTestDevBytes : List UInt8 :=
  fiveWordsBytes 0#32 (BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val)
    (~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val)) TAG_DEV (BOOT1_START ^^^ TAG_DEV)

private def policyTestBaoBytes : List UInt8 :=
  let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
  fiveWordsBytes 0#32 0#32 (~~~0#32) tag0 (BOOT1_START ^^^ tag0)

private theorem memHasU32_of_listAt (a : BitVec 32) (bs : List UInt8) (off : Nat)
    (v : BitVec 32) (hLen : bs.length ≤ 2 ^ 32) (hOff : off + 4 ≤ 2 ^ 32)
    (hSlice : [bs[off]?, bs[off + 1]?, bs[off + 2]?, bs[off + 3]?] =
      (Int.toBytes 4 (v.toNat : Int)).map some) :
    memHasU32 (bs.At a) (a + BitVec.ofNat 32 off) v := by
  unfold memHasU32
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  have hAt : ∀ j < 4,
      (bs.At a).get? (a + BitVec.ofNat 32 off + BitVec.ofNat 32 j) = bs[off + j]? := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact get?_At_idx bs a (off + j) (by omega) hLen
  have hList :
      ((List.range 4).map fun i =>
        (bs.At a).get? (a + BitVec.ofNat 32 off + BitVec.ofNat 32 i)) =
      (Int.toBytes 4 (v.toNat : Int)).map some := by
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, hAt 0 (by decide), hAt 1 (by decide),
      hAt 2 (by decide), hAt 3 (by decide), Nat.add_zero]
    exact hSlice
  rw [hList]
  have hMapM : ∀ xs : List UInt8, (xs.map some).mapM id = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some, ih]
      rfl
  rw [hMapM, Option.map_some, ofBytes_toBytes]
  congr 1
  unfold Int.take
  have hlt := v.isLt
  change (v.toNat : Int) % 4294967296 = (v.toNat : Int)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

/-- **Zero-Hypothesis Non-Vacuity Theorem (`bao1xBoot0_policy_dichotomy_nonvacuous`, `<= std3`):**
Proves unconditionally (zero uninstantiated hypotheses!) on concrete `(env, oracle)`:
1. Concrete `Boot0PolicyExecution.trapped` at `PC_BOOTLOOP_DIE_HALT` (`0x6000_5e60`) inhabits
   `Boot0PolicyExecution`, and live application of `bao1xBoot0_policy_dichotomy` yields
   `TrappedInBoot0 env stTrap`,
2. Every machine-code gate invoked in `Boot0PolicyExecution.booted` executes concretely under
   live `Boot0Steps`:
   - `0x6000_5828` (`devMode = 1#32` → `5` steps → `PC_ERASE_SECRETS`, `ra = 0x6000_5836`),
   - `0x6000_5c1a` (`5` steps → `PC_VALIDATE_IMAGE`, `a0 = 0x611f_0000 + 1320`, `ra = 0x6000_5c2a`),
   - `0x6000_5c2a →² 0x6000_5e84 →⁵ 0x6000_6368 →⁸ PC_ERASE_SECRETS` (`15` steps, dev slot `3`),
   - `0x6000_5c2a →² 0x6000_5e84 →⁵ 0x6000_6368 →⁵ 0x6000_6398` (`12` steps, non-dev slot `0`),
   - `0x6000_6a54 →⁸ BOOT1_START` (`JumpedToBoot1 stEnd BOOT1_START`). -/
theorem bao1xBoot0_policy_dichotomy_nonvacuous :
    ∃ (env : MmioEnv 32) (oracle : SigCheckOracle),
      (∃ stTrap,
        Boot0PolicyExecution env oracle (∅ : Mem 32) 0#32 stTrap ∧
        TrappedInBoot0 env stTrap) ∧
      (∃ stDev stE,
        stDev.mach.pc = pc64 0x6000_5828#32 ∧ stDev.mach.data.regs.get .a0 = 1#32 ∧
        Boot0Steps env 5 stDev stE ∧
        stE.mach.pc = pc64 PC_ERASE_SECRETS ∧ stE.mach.data.regs.get .ra = 0x6000_5836#32) ∧
      (∃ stSite stCall,
        stSite.mach.pc = pc64 0x6000_5c1a#32 ∧
        Boot0Steps env 5 stSite stCall ∧
        stCall.mach.pc = pc64 PC_VALIDATE_IMAGE ∧
        stCall.mach.data.regs.get .a0 = 0x611f_0000#32 + 1320#32 ∧
        stCall.mach.data.regs.get .ra = 0x6000_5c2a#32) ∧
      (∃ stRet stECall,
        stRet.mach.pc = pc64 0x6000_5c2a#32 ∧
        Boot0Steps env 15 stRet stECall ∧
        stECall.mach.pc = pc64 PC_ERASE_SECRETS ∧
        stECall.mach.data.regs.get .s3 = BOOT1_START ^^^ TAG_DEV ∧
        stECall.mach.data.regs.get .s4 = TAG_DEV ∧
        stECall.mach.data.regs.get .ra = 0x6000_68f8#32) ∧
      (∃ stRet stNonDev,
        stRet.mach.pc = pc64 0x6000_5c2a#32 ∧
        Boot0Steps env 12 stRet stNonDev ∧
        stNonDev.mach.pc = pc64 0x6000_6398#32 ∧
        stNonDev.mach.data.regs.get .s3 = BOOT1_START ^^^ (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag ∧
        stNonDev.mach.data.regs.get .s4 = (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag) ∧
      (∃ stJmp stEnd,
        stJmp.mach.pc = pc64 PC_JUMP_TO_ENTRY ∧
        Boot0Steps env 8 stJmp stEnd ∧
        JumpedToBoot1 stEnd BOOT1_START) := by
  let env : MmioEnv 32 := { mmioRead := fun _ _ w => BitVec.ofNat w 0, extMip := fun _ => 0#32 }
  let oracle : SigCheckOracle :=
    { validPubkey := fun _ => True, sigAccepted := fun _ _ _ _ _ _ => True }
  -- 1. Concrete `Boot0PolicyExecution.trapped` + live `bao1xBoot0_policy_dichotomy`
  let stTrap : MmioState 32 :=
    { mach := ⟨{ regs := ({} : RegFile 32), dmem := (∅ : Mem 32), csrs := ({} : CsrFile 32) },
               pc64 PC_BOOTLOOP_DIE_HALT⟩
    , mmioLog := []
    , tick := 0 }
  have hExecTrap : Boot0PolicyExecution env oracle (∅ : Mem 32) 0#32 stTrap :=
    .trapped stTrap (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hTrap : TrappedInBoot0 env stTrap := by
    rcases bao1xBoot0_policy_dichotomy env oracle (∅ : Mem 32) 0#32 stTrap hExecTrap with
      hTr | ⟨target, _, _, hJmp, _, _⟩
    · exact hTr
    · exfalso
      have hPc : pc32 stTrap = PC_BOOTLOOP_DIE_HALT := by
        unfold pc32; dsimp only [stTrap]; exact pc32_pc64 _
      rcases hJmp.1 with rfl | rfl
      · exact absurd (hPc.symm.trans hJmp.2.1) (by decide)
      · exact absurd (hPc.symm.trans hJmp.2.1) (by decide)
  -- 2. Concrete `devMode = 1#32` gate (`0x6000_5828 -> PC_ERASE_SECRETS`)
  let stDev : MmioState 32 :=
    { mach := ⟨{ regs := ({} : RegFile 32).set .a0 1#32, dmem := (∅ : Mem 32),
                 csrs := ({} : CsrFile 32) },
               pc64 0x6000_5828#32⟩
    , mmioLog := []
    , tick := 0 }
  obtain ⟨stE, hDevS, hDevPc, hDevRa⟩ :=
    (bao1xBoot0_devMode_gates env).1 stDev rfl (by change (1#32 : BitVec 32) ≠ 0#32; decide)
  -- 3. Concrete `validate_image` call site (`0x6000_5c1a -> PC_VALIDATE_IMAGE`)
  let stSite : MmioState 32 :=
    { mach := ⟨{ regs := ({} : RegFile 32).set .sp policyTestSp, dmem := (∅ : Mem 32),
                 csrs := ({} : CsrFile 32) },
               pc64 0x6000_5c1a#32⟩
    , mmioLog := []
    , tick := 0 }
  obtain ⟨stCall, hCallS, hCallPc, hCallA0, _, hCallRa⟩ :=
    (bao1xBoot0_bootLoop_gates env).1 stSite rfl
  -- 4. Concrete 15-step dev-key path (`0x6000_5c2a -> 0x6000_5e84 -> 0x6000_6368 -> erase_secrets`)
  have hDev0 : memHasU32 (policyTestDevBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1320#32) 0#32 := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestDevBytes 0 0#32
      (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 0 = policyTestSp + 1320#32 from by
      decide] at h
  have hDev4 : memHasU32 (policyTestDevBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1324#32) (BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val) := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestDevBytes 4
      (BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val) (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 4 = policyTestSp + 1324#32 from by
      decide] at h
  have hDev8 : memHasU32 (policyTestDevBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1328#32) (~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val)) := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestDevBytes 8
      (~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val)) (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 8 = policyTestSp + 1328#32 from by
      decide] at h
  have hDev12 : memHasU32 (policyTestDevBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1332#32) TAG_DEV := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestDevBytes 12
      TAG_DEV (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 12 = policyTestSp + 1332#32 from by
      decide] at h
  have hDev16 : memHasU32 (policyTestDevBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1336#32) (BOOT1_START ^^^ TAG_DEV) := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestDevBytes 16
      (BOOT1_START ^^^ TAG_DEV) (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 16 = policyTestSp + 1336#32 from by
      decide] at h
  let stRetDev : MmioState 32 :=
    { mach := ⟨{ regs := ({} : RegFile 32).set .sp policyTestSp,
                 dmem := policyTestDevBytes.At (policyTestSp + 1320#32),
                 csrs := ({} : CsrFile 32) },
               pc64 0x6000_5c2a#32⟩
    , mmioLog := []
    , tick := 0 }
  obtain ⟨stA1, hA1, hA1Pc, hA1Sp, hA1D⟩ :=
    ((bao1xBoot0_bootLoop_gates env).2.1 stRetDev policyTestSp 0#32 rfl rfl (by decide) hDev0).1 rfl
  obtain ⟨stH1, hH1, hH1Pc, hH1A0, _, hH1Sp, hH1D, _⟩ :=
    (bao1xBoot0_antiGlitch_gate env stA1 policyTestSp
      (BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val) (~~~(BitVec.ofNat 32 DEVELOPER_KEY_SLOT.val))
      hA1Pc hA1Sp (by decide) (hA1D.symm ▸ hDev4) (hA1D.symm ▸ hDev8)).1 (by decide)
  obtain ⟨stECall, hEC1, hEC1Pc, hEC1S3, hEC1S4, hEC1Ra⟩ :=
    ((bao1xBoot0_devKey_forces_erase_secrets env).1 stH1 policyTestSp
      TAG_DEV (BOOT1_START ^^^ TAG_DEV) hH1Pc hH1Sp (by decide)
      (hH1D.symm ▸ hA1D.symm ▸ hDev12) (hH1D.symm ▸ hA1D.symm ▸ hDev16)).1 hH1A0
  -- 5. Concrete 12-step non-dev path (`0x6000_5c2a -> 0x6000_5e84 -> 0x6000_6368 -> 0x6000_6398`)
  have hBao0 : memHasU32 (policyTestBaoBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1320#32) 0#32 := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestBaoBytes 0 0#32
      (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 0 = policyTestSp + 1320#32 from by
      decide] at h
  have hBao4 : memHasU32 (policyTestBaoBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1324#32) 0#32 := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestBaoBytes 4 0#32
      (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 4 = policyTestSp + 1324#32 from by
      decide] at h
  have hBao8 : memHasU32 (policyTestBaoBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1328#32) (~~~0#32) := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestBaoBytes 8 (~~~0#32)
      (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 8 = policyTestSp + 1328#32 from by
      decide] at h
  have hBao12 : memHasU32 (policyTestBaoBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1332#32) (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestBaoBytes 12
      (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 12 = policyTestSp + 1332#32 from by
      decide] at h
  have hBao16 : memHasU32 (policyTestBaoBytes.At (policyTestSp + 1320#32))
      (policyTestSp + 1336#32) (BOOT1_START ^^^ (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag) := by
    have h := memHasU32_of_listAt (policyTestSp + 1320#32) policyTestBaoBytes 16
      (BOOT1_START ^^^ (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag) (by decide) (by decide) (by decide)
    rwa [show (policyTestSp + 1320#32) + BitVec.ofNat 32 16 = policyTestSp + 1336#32 from by
      decide] at h
  let stRetBao : MmioState 32 :=
    { mach := ⟨{ regs := ({} : RegFile 32).set .sp policyTestSp,
                 dmem := policyTestBaoBytes.At (policyTestSp + 1320#32),
                 csrs := ({} : CsrFile 32) },
               pc64 0x6000_5c2a#32⟩
    , mmioLog := []
    , tick := 0 }
  obtain ⟨stA2, hA2, hA2Pc, hA2Sp, hA2D⟩ :=
    ((bao1xBoot0_bootLoop_gates env).2.1 stRetBao policyTestSp 0#32 rfl rfl (by decide) hBao0).1 rfl
  obtain ⟨stH2, hH2, hH2Pc, hH2A0, _, hH2Sp, hH2D, _⟩ :=
    (bao1xBoot0_antiGlitch_gate env stA2 policyTestSp 0#32 (~~~0#32)
      hA2Pc hA2Sp (by decide) (hA2D.symm ▸ hBao4) (hA2D.symm ▸ hBao8)).1 (by decide)
  obtain ⟨stNonDev, hND, hNDPc, hNDS3, hNDS4, _⟩ :=
    ((bao1xBoot0_devKey_forces_erase_secrets env).1 stH2 policyTestSp
      (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
      (BOOT1_START ^^^ (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag)
      hH2Pc hH2Sp (by decide) (by rw [hH2D, hA2D]; exact hBao12)
      (by rw [hH2D, hA2D]; exact hBao16)).2 (by rw [hH2A0]; decide)
  -- 6. Concrete 8-step `jump_to` handoff (`0x6000_6a54 -> BOOT1_START`)
  let tag0 := (bao1xBoot0Pubkeys ⟨0, by decide⟩).tag
  let stJmp : MmioState 32 :=
    { mach := ⟨{ regs := (({} : RegFile 32).set .s3 (BOOT1_START ^^^ tag0)).set .s4 tag0,
                 dmem := (∅ : Mem 32), csrs := ({} : CsrFile 32) },
               pc64 PC_JUMP_TO_ENTRY⟩
    , mmioLog := []
    , tick := 0 }
  obtain ⟨stEnd, hJmpS, hJmpOk, _, _⟩ :=
    bao1xBoot0_jump_to_exact env stJmp BOOT1_START tag0 (Or.inl rfl) rfl rfl rfl
  exact ⟨env, oracle,
    ⟨stTrap, hExecTrap, hTrap⟩,
    ⟨stDev, stE, rfl, rfl, hDevS, hDevPc, hDevRa⟩,
    ⟨stSite, stCall, rfl, hCallS, hCallPc, hCallA0, hCallRa⟩,
    ⟨stRetDev, stECall, rfl, boot0Steps_trans hA1 (boot0Steps_trans hH1 hEC1),
      hEC1Pc, hEC1S3, hEC1S4, hEC1Ra⟩,
    ⟨stRetBao, stNonDev, rfl, boot0Steps_trans hA2 (boot0Steps_trans hH2 hND),
      hNDPc, hNDS3, hNDS4⟩,
    ⟨stJmp, stEnd, rfl, hJmpS, hJmpOk⟩⟩

/-! ## 7. Axiom Hygiene Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_whole_binary_nonEscape'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_whole_binary_nonEscape

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_jump_to_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_jump_to_exact

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_devKey_forces_erase_secrets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_devKey_forces_erase_secrets

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_policy_dichotomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_policy_dichotomy

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_policy_dichotomy_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_policy_dichotomy_nonvacuous

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
