/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgStepCases

/-!
# Whole-Binary CFG Non-Escape Theorem on `bao1x-boot0.img` (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgNonEscape`)

Proves directly on the exact `93,296`-byte `bao1x-boot0.img` under
`Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START`:
1. `.rodata` jump-table, vtable, `mtvec`, and unique exit-instruction certificates
   (`bao1xBoot0_rodata_tables_and_mtvec_exact`),
2. Whole-binary CFG closure (`Boot0CfgInv`, `boot0CfgInv_step`),
3. The headline **Whole-Binary CFG Non-Escape Theorem (`bao1xBoot0_whole_binary_nonEscape`)**
   proving that EVERY execution from `PC_ENTRY_TRAMP0` (`0x6000_0000`) either stays inside
   `InBoot0Rom` forever or exits EXCLUSIVELY through `PC_JUMP_TO_JR = 0x6000_6a68` (`c.jr t0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section
/-- Landmark address of `_start_trap` (Bao1x M-mode IRQ/trap vector installed at `0x6000_3684`). -/
def PC_START_TRAP : BitVec 32 := 0x6000_22ce#32
/-- Unique `MRET` instruction address in the entire `93,296`-byte `bao1x-boot0.img`. -/
def PC_UNIQUE_MRET : BitVec 32 := 0x6000_2368#32
/-- Masked direct-mode trap target of `PC_ABORT` (`0x6000_045a &&& ~~~3 = 0x6000_0458`,
illegal `0x0000` halfword forming a 1-step self-trap loop inside `InBoot0Rom`). -/
def PC_ABORT_MASKED : BitVec 32 := 0x6000_0458#32

/-- Valid direct-mode `mtvec` value whose 4-byte-aligned trap target (`v &&& ~~~3#32`) lands
either in `inBoot0EntryPc` (e.g., `BOOT0_START = 0x6000_0000`, `PC_START_TRAP = 0x6000_22ce`
→ `0x6000_22cc`) or at `PC_ABORT_MASKED = 0x6000_0458` (from `PC_ABORT = 0x6000_045a`). -/
def isBoot0TrapTarget (v : BitVec 32) : Bool :=
  inBoot0EntryPc (v &&& ~~~3#32) || (v &&& ~~~3#32 == PC_ABORT_MASKED)

private theorem isBoot0TrapTarget_abort : isBoot0TrapTarget PC_ABORT = true := by decide

private theorem isBoot0TrapTarget_startTrap : isBoot0TrapTarget PC_START_TRAP = true := by decide

private theorem boot0FetchDecode_abortMasked_none :
    boot0FetchDecode PC_ABORT_MASKED = none :=
  boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)

private theorem inBoot0CodePc_abortMasked_false :
    inBoot0CodePc PC_ABORT_MASKED = false := by decide

private theorem inBoot0Rom_abortMasked : InBoot0Rom PC_ABORT_MASKED := by
  unfold InBoot0Rom PC_ABORT_MASKED; decide

/-- **Kernel-checked `.rodata` Jump Tables, Vtable Code Pointers, `mtvec` Setup, & Exit Cert:**
Verifies directly on `bao1x-boot0.img`:
1. `PC_ENTRY_TRAMP0`, `PC_ABORT`, `PC_START_TRAP` are valid non-forbidden code entries,
2. ALL `65` entries across ALL `4` `.rodata` jump tables (`0x6001_4004` ×7, `0x6001_4020` ×10,
   `0x6001_4048` ×8 `validateImageJumpTable`, `0x6001_4068` ×40 `core::fmt::Parser`) land inside
   `inBoot0EntryPc` (`⊆ InBoot0Rom`),
3. ALL `15` `.rodata` vtable code pointers land inside `inBoot0EntryPc`,
4. Both `mtvec` setup sequences (`0x6000_0448..0x6000_0450` → `PC_ABORT`, `0x6000_367c..0x6000_3684`
   → `PC_START_TRAP`) decode verbatim,
5. `PC_JUMP_TO_JR = 0x6000_6a68` decodes verbatim as `c.jr t0` (`JALR .x0 .t0 0`),
6. The 4 inner `mtvec`-setup offsets (`0x044c`, `0x0450`, `0x3680`, `0x3684`) are excluded
   from `inBoot0EntryOff`. -/
private theorem bao1xBoot0_rodata_tables_and_mtvec_exact :
    inBoot0EntryPc PC_ENTRY_TRAMP0 = true ∧
    inBoot0EntryPc PC_ABORT = true ∧
    inBoot0EntryPc PC_START_TRAP = true ∧
    (List.range 7).all  (fun i => inBoot0EntryPc (BitVec.ofNat 32 (rodataU32Fast (0x14004 +
      4 * i)))) = true ∧
    (List.range 10).all (fun i => inBoot0EntryPc (BitVec.ofNat 32 (rodataU32Fast (0x14020 +
      4 * i)))) = true ∧
    (List.range 8).all  (fun i => inBoot0EntryPc (BitVec.ofNat 32 (rodataU32Fast (0x14048 +
      4 * i)))) = true ∧
    (List.range 40).all (fun i => inBoot0EntryPc (BitVec.ofNat 32 (rodataU32Fast (0x14068 +
      4 * i)))) = true ∧
    boot0RodataVtablePtrOffs.all (fun off => inBoot0EntryPc (BitVec.ofNat 32 (rodataU32Fast off))) =
      true ∧
    boot0FetchDecode 0x6000_0448#32 = some (4, ⟨.AUIPC .t0 (.int64 0)⟩) ∧
    boot0FetchDecode 0x6000_044c#32 = some (4, ⟨.ADDI .t0 .t0 (.int64 18)⟩) ∧
    boot0FetchDecode 0x6000_0450#32 = some (4, ⟨.CSRRW .x0 .t0 0x305#12⟩) ∧
    boot0FetchDecode 0x6000_367c#32 = some (4, ⟨.AUIPC .t0 (.int64 0xfffff)⟩) ∧
    boot0FetchDecode 0x6000_3680#32 = some (4, ⟨.ADDI .t0 .t0 (.int64 (-942))⟩) ∧
    boot0FetchDecode 0x6000_3684#32 = some (4, ⟨.CSRRW .x0 .t0 0x305#12⟩) ∧
    boot0FetchDecode PC_JUMP_TO_JR  = some (2, ⟨.JALR .x0 .t0 (.int64 0)⟩) ∧
    inBoot0EntryOff 0x044c = false ∧ inBoot0EntryOff 0x0450 = false ∧
    inBoot0EntryOff 0x3680 = false ∧ inBoot0EntryOff 0x3684 = false ∧
    inBoot0CodeOff 0x044c = true ∧ inBoot0CodeOff 0x0450 = true ∧
    inBoot0CodeOff 0x3680 = true ∧ inBoot0CodeOff 0x3684 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Well-formed runtime discipline ONLY on genuine dynamic indirect control transfers
(`112` function returns `c.jr ra`, `4` `.rodata` jump-table dispatches, `73` Rust `core::fmt`
vtable calls/tail-calls, and the `1` in-M-mode `MRET` at `0x6000_2368`; note that M-mode
`Boot0Step` only steps `MRET` when `mstatus.MPP = 3` matching `boot0`'s M-mode trap handler,
and is stuck (`none`) on out-of-model U-mode drops `MPP ≠ 3`).
All `798` `AUIPC+JALR` direct pairs, all `3,005` direct jumps/branches, both `mtvec` writes,
and all synchronous traps are **100% discharged unconditionally** without any hypothesis! -/
@[expose] def Boot0IndirectDiscipline (st : MmioState 32) : Prop :=
  let pc := pc32 st
  let off := pc.toNat - BOOT0_START.toNat
  (boot0FetchDecode pc = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) →
    inBoot0EntryPc (st.mach.data.regs.get .ra &&& ~~~1#32) = true) ∧
  (∀ rs1, isJumpTableOff off = true →
    boot0FetchDecode pc = some (2, ⟨.JALR .x0 rs1 (.int64 0)⟩) →
    inBoot0EntryPc (st.mach.data.regs.get rs1 &&& ~~~1#32) = true) ∧
  (∀ rd rs1, isVtableJalrOff off = true →
    boot0FetchDecode pc = some (2, ⟨.JALR rd rs1 (.int64 0)⟩) →
    inBoot0EntryPc (st.mach.data.regs.get rs1 &&& ~~~1#32) = true) ∧
  (pc = PC_UNIQUE_MRET →
    st.mach.data.csrs.mstatus.extractLsb' 11 2 = 3#2 ∧
    inBoot0EntryPc (st.mach.data.csrs.mepc &&& ~~~1#32) = true)

/-- **Whole-Binary CFG Closure Invariant (`Boot0CfgInv`):**
Maintains:
1. Canonical zero-extended PC (`st.mach.pc = pc64 (pc32 st)`),
2. `pc32 st` lies inside `bao1x-boot0.img`'s exact 25,540-instruction code set (`inBoot0CodePc`)
   OR at the masked `PC_ABORT_MASKED` (`0x6000_0458`) self-trap loop with
   `mtvec &&& ~~~3#32 = PC_ABORT_MASKED`,
3. `mtvec` satisfies `isBoot0TrapTarget` (its 4-byte-aligned direct-mode trap target
   `mtvec &&& ~~~3#32` lies in `inBoot0EntryPc` or equals `PC_ABORT_MASKED`),
4. Whenever `pc32 st` is an inner instruction of one of the `798` `AUIPC+JALR` pairs or the `2`
   `mtvec`-setup sequences (`inBoot0CodePc = true ∧ inBoot0EntryPc = false`), the pipeline register
   holds the exact upper-20 / target address computed by the immediately preceding instruction! -/
def Boot0CfgInv (st : MmioState 32) : Prop :=
  let pc := pc32 st
  let off := pc.toNat - BOOT0_START.toNat
  st.mach.pc = pc64 pc ∧
  (inBoot0CodePc pc = true ∨
    (pc = PC_ABORT_MASKED ∧ st.mach.data.csrs.mtvec &&& ~~~3#32 = PC_ABORT_MASKED)) ∧
  isBoot0TrapTarget st.mach.data.csrs.mtvec = true ∧
  (inBoot0CodePc pc = true → inBoot0EntryPc pc = false →
    (pc = 0x6000_044c#32 → st.mach.data.regs.get .t0 = 0x6000_0448#32) ∧
    (pc = 0x6000_0450#32 → st.mach.data.regs.get .t0 = PC_ABORT) ∧
    (pc = 0x6000_3680#32 → st.mach.data.regs.get .t0 = 0x6000_267c#32) ∧
    (pc = 0x6000_3684#32 → st.mach.data.regs.get .t0 = PC_START_TRAP) ∧
    (pc ≠ 0x6000_044c#32 → pc ≠ 0x6000_0450#32 → pc ≠ 0x6000_3680#32 → pc ≠ 0x6000_3684#32 →
      off ≥ 4 ∧
      let pw := rawU32Fast (off - 4)
      let rd := Reg.ofBitVec5 (BitVec.ofNat 5 ((pw / 128) % 32))
      st.mach.data.regs.get rd = (pc - 4#32) + BitVec.ofNat 32 (pw - pw % 4096)))

private theorem boot0CfgInv_of_entry {st : MmioState 32}
    (hPc : st.mach.pc = pc64 (pc32 st))
    (hEnt : inBoot0EntryPc (pc32 st) = true)
    (hMtvec : isBoot0TrapTarget st.mach.data.csrs.mtvec = true) :
    Boot0CfgInv st :=
  ⟨hPc, Or.inl (inBoot0CodePc_of_entry hEnt), hMtvec,
   fun _ hf => by rw [hEnt] at hf; cases hf⟩

private theorem boot0CfgInv_of_abortMasked {st : MmioState 32}
    (hPc : st.mach.pc = pc64 (pc32 st))
    (hAbPc : pc32 st = PC_ABORT_MASKED)
    (hAbMt : st.mach.data.csrs.mtvec &&& ~~~3#32 = PC_ABORT_MASKED) :
    Boot0CfgInv st :=
  ⟨hPc, Or.inr ⟨hAbPc, hAbMt⟩,
   by unfold isBoot0TrapTarget; rw [hAbMt]; simp,
   fun hCode _ => by
     rw [hAbPc, inBoot0CodePc_abortMasked_false] at hCode; cases hCode⟩

private theorem boot0CfgInv_inBoot0Rom {s : MmioState 32} (h : Boot0CfgInv s) :
    InBoot0Rom (pc32 s) := by
  rcases h.2.1 with hCode | ⟨hAb, _⟩
  · exact inBoot0Rom_of_codePc hCode
  · rw [hAb]; exact inBoot0Rom_abortMasked

private theorem bv32_sub_boot0_add (pc : BitVec 32) (d : Nat)
    (hLo : BOOT0_START.toNat ≤ pc.toNat) (hSum : (pc.toNat - BOOT0_START.toNat) + d < 0x14004) :
    (pc + BitVec.ofNat 32 d).toNat = pc.toNat + d ∧
    (pc + BitVec.ofNat 32 d) = BOOT0_START + BitVec.ofNat 32 ((pc.toNat - BOOT0_START.toNat) + d) :=
      by
  have hB : BOOT0_START.toNat = 0x60000000 := rfl
  have h1 : (pc + BitVec.ofNat 32 d).toNat = pc.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv32_add_imm_eq_off (pc : BitVec 32) (immNat : Nat)
    (hLo : BOOT0_START.toNat ≤ pc.toNat) (_hLt : pc.toNat - BOOT0_START.toNat < 0x14004)
    (_hTgtLt : ((pc.toNat - BOOT0_START.toNat) + immNat) % 0x100000000 < 0x14004) :
    pc + BitVec.ofNat 32 immNat = BOOT0_START + BitVec.ofNat 32 (((pc.toNat - BOOT0_START.toNat) +
      immNat) % 0x100000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 : Nat) = 0x100000000 from by decide, Nat.add_mod_mod, Nat.mod_mod,
    Nat.add_mod_mod]
  rw [← Nat.add_assoc, Nat.add_sub_of_le hLo]

private theorem execDecoded_addi_t0 {env : MmioEnv 32} {dIn : MachineData 32}
    {pc : BitVec 32} {tick uCause : Nat} {log log' : List (MmioEvent 32)}
    {imm : Int64} {mach' : MachineState 32}
    (hEv : evalEffectsMmio bao1xCfg.priv env ⟨dIn, pc64 pc⟩ tick log
      (execDecoded bao1xCfg ⟨dIn, pc64 pc⟩ 4 ⟨.ADDI .t0 .t0 (.int64 imm)⟩ .done) uCause =
      some (mach', log')) :
    mach'.data.regs.get .t0 = dIn.regs.get .t0 + imm.toBitVec.setWidth 32 ∧
    mach'.pc.toBitVec.setWidth 32 = pc + 4#32 := by
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, ConstExpr.interp!, bao1xCfg, Config.rv32imacM, Config.bits, Xlen.bits] at hEv
  injection hEv with hp; injection hp with hm _; subst hm
  exact ⟨rfl, by dsimp only; rw [pc32_pc64]; exact pc32_pc64 _⟩

private theorem boot0Step_addi_t0_gen (img : ByteArray)
    (hStepB : ∀ pc sz ins d, boot0FetchDecode pc = some (sz, ins) →
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done = execDecoded bao1xCfg ⟨d,
        pc64 pc⟩ sz ins .done)
    {env : MmioEnv 32} {s s' : MmioState 32} {pc : BitVec 32} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (4, ⟨.ADDI .t0 .t0 (.int64 imm)⟩))
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env s s') :
    s'.mach.data.regs.get .t0 = s.mach.data.regs.get .t0 + imm.toBitVec.setWidth 32 ∧
    pc32 s' = pc + 4#32 := by
  rcases hStep with ⟨_, hEv⟩
  dsimp only at hEv
  cases hRes : evalEffectsMmio bao1xCfg.priv env
      ⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
        s.mach.pc⟩
      s.tick s.mmioLog
      (stepB bao1xCfg img BOOT0_START
        ⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
          s.mach.pc⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START s.mach.pc) with
  | none => rw [hRes] at hEv; exact False.elim hEv
  | some pair =>
    rcases pair with ⟨mach', log'⟩
    rw [hRes] at hEv; subst hEv
    let dIn : MachineData 32 :=
      { s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } }
    rw [hPc, hStepB pc 4 _ dIn hDec] at hRes
    exact execDecoded_addi_t0 (dIn := dIn) hRes

private theorem bv32_and_not_one_toNat (x : BitVec 32) :
    (x &&& ~~~1#32).toNat = x.toNat - x.toNat % 2 := by
  have hMask : ∀ j : Fin 32, j.val ≥ 1 → (~~~1#32).getLsbD j.val = true := by decide
  have h1 : x &&& ~~~1#32 = (x >>> 1) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simp
    | succ k =>
      rw [BitVec.getLsbD_and, hMask ⟨k + 1, hi⟩ (Nat.succ_le_succ (Nat.zero_le k))]
      simp [hi, Nat.add_comm 1 k]
  rw [h1]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt := x.isLt; omega

private theorem insn32_fallthrough_nonEntry_off {off : Nat} {op : Operation} {isEnt : Bool}
    (hDec32 : decode32 .RV32 (boot0U32At off) = some ⟨op⟩)
    (hcl : classifyOp op = .fallthroughNoMtvec)
    (hSlow : checkInsn32Slow off (boot0U32At off).toNat isEnt false = true) :
    off = 0x044c ∨ off = 0x3680 := by
  unfold checkInsn32Slow at hSlow; simp only [natDiv_eq, natMod_eq] at hSlow
  have hNot6f : (boot0U32At off).toNat % 128 ≠ 0x6f := by
    intro hEq; unfold decode32 at hDec32
    have hOpV : rvOpcode (boot0U32At off) = opJal := by
      apply BitVec.eq_of_toNat_eq; rw [rvOpcode_toNat]; exact hEq
    rw [hOpV] at hDec32
    simp only [show (opJal == opLui) = false from rfl, show (opJal == opAuipc) = false from rfl,
      show (opJal == opJal) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec32
    injection hDec32 with hi; injection hi with ho; subst ho; cases hcl
  have hNot63 : (boot0U32At off).toNat % 128 ≠ 0x63 := by
    intro hEq; unfold decode32 at hDec32
    have hOpV : rvOpcode (boot0U32At off) = opBranch := by
      apply BitVec.eq_of_toNat_eq; rw [rvOpcode_toNat]; exact hEq
    rw [hOpV] at hDec32
    simp only [show (opBranch == opLui) = false from rfl,
      show (opBranch == opAuipc) = false from rfl,
      show (opBranch == opJal) = false from rfl, show (opBranch == opJalr) = false from rfl,
      show (opBranch == opBranch) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec32
    have hb := decodeBranch_classify hDec32; rw [hcl] at hb; cases hb
  have hNot67 : (boot0U32At off).toNat % 128 ≠ 0x67 := by
    intro hEq; unfold decode32 at hDec32
    have hOpV : rvOpcode (boot0U32At off) = opJalr := by
      apply BitVec.eq_of_toNat_eq; rw [rvOpcode_toNat]; exact hEq
    rw [hOpV] at hDec32
    simp only [show (opJalr == opLui) = false from rfl, show (opJalr == opAuipc) = false from rfl,
      show (opJalr == opJal) = false from rfl, show (opJalr == opJalr) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec32
    split at hDec32; · injection hDec32 with hi; injection hi with ho; subst ho; cases hcl
    · cases hDec32
  have hNot17 : (boot0U32At off).toNat % 128 ≠ 0x17 := by
    intro hEq; unfold decode32 at hDec32
    have hOpV : rvOpcode (boot0U32At off) = opAuipc := by
      apply BitVec.eq_of_toNat_eq; rw [rvOpcode_toNat]; exact hEq
    rw [hOpV] at hDec32
    simp only [show (opAuipc == opLui) = false from rfl, show (opAuipc == opAuipc) = true from rfl,
      Bool.false_eq_true, ↓reduceIte] at hDec32
    injection hDec32 with hi; injection hi with ho; subst ho; cases hcl
  have hNotMret : (boot0U32At off).toNat ≠ 0x30200073 := by
    intro hEq; have hw : boot0U32At off = 0x30200073#32 := BitVec.eq_of_toNat_eq hEq
    rw [hw] at hDec32; have hm : decode32 .RV32 0x30200073#32 = some ⟨.MRET⟩ := by decide
    rw [hm] at hDec32; injection hDec32 with hi; injection hi with ho; subst ho; cases hcl
  have hBeqF : ∀ a b, a ≠ b → Nat.beq a b = false := fun a b hne => by
    cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hne
  rw [hBeqF _ 0x6f hNot6f, hBeqF _ 0x63 hNot63, hBeqF _ 0x67 hNot67, hBeqF _ 0x17 hNot17] at hSlow
  dsimp only at hSlow
  cases h73 : Nat.beq ((boot0U32At off).toNat % 128) 0x73 with
  | true =>
    rw [h73] at hSlow; dsimp only at hSlow
    cases hf0 : Nat.beq (((boot0U32At off).toNat / 4096) % 8) 0 with
    | false => rw [hf0] at hSlow; cases hSlow
    | true =>
      rw [hf0, hBeqF _ 0x30200073 hNotMret] at hSlow; dsimp only at hSlow
      cases hwfi : Nat.beq (boot0U32At off).toNat 0x10500073 <;> rw [hwfi] at hSlow <;> cases hSlow
  | false =>
    rw [h73] at hSlow; dsimp only at hSlow
    cases h13 : Nat.beq ((boot0U32At off).toNat % 128) 0x13 with
    | false => rw [h13] at hSlow; cases hSlow
    | true =>
      rw [h13] at hSlow; dsimp only at hSlow
      cases h44c : Nat.beq off 0x044c with
      | true => exact Or.inl (Nat.eq_of_beq_eq_true h44c)
      | false => rw [h44c] at hSlow; exact Or.inr (Nat.eq_of_beq_eq_true hSlow)


private theorem boot0CfgInv_step_insn32_auipc {s s' : MmioState 32}
    {pc : BitVec 32} {off : Nat} {op : Operation} {rd : Reg} {imm : Int64} {isEnt : Bool}
    (hOffDef : off = pc.toNat - BOOT0_START.toNat)
    (hMtvec : isBoot0TrapTarget s.mach.data.csrs.mtvec = true)
    (hPcCanon' : s'.mach.pc = pc64 (pc32 s'))
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hOffLt : off < 0x14004)
    (hU32 : (boot0U32At off).toNat = rawU32Fast off)
    (hDec : boot0FetchDecode pc = some (4, ⟨op⟩))
    (hcl : classifyOp op = .auipc rd imm)
    (hOp17 : (boot0U32At off).toNat % 128 = 0x17)
    (hRdDef : rd = Reg.ofBitVec5 (BitVec.ofNat 5 (((boot0U32At off).toNat / 128) % 32)))
    (hImmShl : ((imm.toBitVec.setWidth 32) <<< 12).toNat =
      (boot0U32At off).toNat - (boot0U32At off).toNat % 4096)
    (hNextPc : pc32 s' = pc + BitVec.ofNat 32 4)
    (hNextMt : s'.mach.data.csrs.mtvec = s.mach.data.csrs.mtvec)
    (hRdVal : s'.mach.data.regs.get rd =
      if rd = .x0 then 0#32 else pc + ((imm.toBitVec.setWidth 32) <<< 12))
    (hPcOfOff : ∀ k, off = k → pc = BOOT0_START + BitVec.ofNat 32 k)
    (hScan : checkInsn32Slow off (boot0U32At off).toNat isEnt false = true) :
    Boot0CfgInv s' := by
  unfold checkInsn32Slow at hScan
  simp only [natDiv_eq, natMod_eq, hOp17, show Nat.beq 0x17 0x6f = false from rfl,
    show Nat.beq 0x17 0x63 = false from rfl, show Nat.beq 0x17 0x67 = false from rfl,
    show Nat.beq 0x17 0x73 = false from rfl, show Nat.beq 0x17 0x17 = true from rfl] at hScan
  obtain ⟨_, _, _, _, _, _, _, _, hD448, _, _, hD367c, _, _, _, _, _, _, _, hC44c, _, hC3680, _⟩ :=
    bao1xBoot0_rodata_tables_and_mtvec_exact
  cases h448 : Nat.beq off 0x0448 with
  | true =>
    have hOffEq : off = 0x0448 := Nat.eq_of_beq_eq_true h448
    have hPc448 : pc = 0x6000_0448#32 := hPcOfOff 0x0448 hOffEq
    have hStep1 : s'.mach.data.regs.get .t0 = 0x6000_0448#32 ∧ pc32 s' = 0x6000_044c#32 := by
      rw [hPc448] at hDec; rw [hD448] at hDec
      injection hDec with hp; injection hp with _ hi; injection hi with hop
      rw [← hop] at hcl; unfold classifyOp at hcl; injection hcl with hrd himm
      subst hrd; subst himm
      exact ⟨by rw [hRdVal, hPc448]; decide, by rw [hNextPc, hPc448]; decide⟩
    refine ⟨hPcCanon', Or.inl ?_, hNextMt.symm ▸ hMtvec, fun _ _ =>
      ⟨fun _ => hStep1.1, fun h => (by rw [hStep1.2] at h; cases h),
       fun h => (by rw [hStep1.2] at h; cases h), fun h => (by rw [hStep1.2] at h; cases h),
       fun hne _ _ _ => absurd hStep1.2 hne⟩⟩
    rw [hStep1.2, show (0x6000_044c#32) = BOOT0_START + BitVec.ofNat 32 0x044c from by decide]
    exact inBoot0CodePc_of_off hC44c
  | false =>
    rw [h448] at hScan; dsimp only at hScan
    cases h367c : Nat.beq off 0x367c with
    | true =>
      have hOffEq : off = 0x367c := Nat.eq_of_beq_eq_true h367c
      have hPc367c : pc = 0x6000_367c#32 := hPcOfOff 0x367c hOffEq
      have hStep1 : s'.mach.data.regs.get .t0 = 0x6000_267c#32 ∧ pc32 s' = 0x6000_3680#32 := by
        rw [hPc367c] at hDec; rw [hD367c] at hDec
        injection hDec with hp; injection hp with _ hi; injection hi with hop
        rw [← hop] at hcl; unfold classifyOp at hcl; injection hcl with hrd himm
        subst hrd; subst himm
        exact ⟨by rw [hRdVal, hPc367c]; decide, by rw [hNextPc, hPc367c]; decide⟩
      refine ⟨hPcCanon', Or.inl ?_, hNextMt.symm ▸ hMtvec, fun _ _ =>
        ⟨fun h => (by rw [hStep1.2] at h; cases h), fun h => (by rw [hStep1.2] at h; cases h),
         fun _ => hStep1.1, fun h => (by rw [hStep1.2] at h; cases h),
         fun _ _ hne _ => absurd hStep1.2 hne⟩⟩
      rw [hStep1.2, show (0x6000_3680#32) = BOOT0_START + BitVec.ofNat 32 0x3680 from by decide]
      exact inBoot0CodePc_of_off hC3680
    | false =>
      rw [h367c] at hScan; dsimp only at hScan
      -- General `AUIPC` followed by 32-bit `JALR`!
      cases hRdZ : Nat.beq (((boot0U32At off).toNat / 128) % 32) 0 with
      | true => rw [hRdZ] at hScan; cases hScan
      | false =>
        rw [hRdZ] at hScan; dsimp only at hScan
        cases hNxtCode : inBoot0CodeOff (off + 4) with
        | false => rw [hNxtCode] at hScan; cases hScan
        | true =>
          rw [hNxtCode] at hScan; dsimp only at hScan
          obtain ⟨hNxtLt, _⟩ := inBoot0CodeOff_lt hNxtCode
          have hNextEq := bv32_sub_boot0_add pc 4 hLo (by omega)
          have hNextCodePc : inBoot0CodePc (pc32 s') = true := by
            rw [hNextPc, hNextEq.2, ← hOffDef]; exact inBoot0CodePc_of_off hNxtCode
          have hNextOff : (pc32 s').toNat - BOOT0_START.toNat = off + 4 := by
            rw [hNextPc, hNextEq.1]; omega
          cases h67 : Nat.beq (rawU32Fast (off + 4) % 128) 0x67 with
          | false => rw [h67] at hScan; cases hScan
          | true =>
            have hNw67 : rawU32Fast (off + 4) % 128 = 0x67 := Nat.eq_of_beq_eq_true h67
            have hNotMt : pc32 s' ≠ 0x6000_044c#32 ∧ pc32 s' ≠ 0x6000_0450#32 ∧
                          pc32 s' ≠ 0x6000_3680#32 ∧ pc32 s' ≠ 0x6000_3684#32 := by
              have hNo67 : rawU32Fast 0x044c % 128 ≠ 0x67 ∧ rawU32Fast 0x0450 % 128 ≠ 0x67 ∧
                           rawU32Fast 0x3680 % 128 ≠ 0x67 ∧ rawU32Fast 0x3684 % 128 ≠ 0x67 :=
                             by decide
              refine ⟨fun heq => hNo67.1 (by rw [← hNw67, ← hNextOff, heq]; rfl),
                      fun heq => hNo67.2.1 (by rw [← hNw67, ← hNextOff, heq]; rfl),
                      fun heq => hNo67.2.2.1 (by rw [← hNw67, ← hNextOff, heq]; rfl),
                      fun heq => hNo67.2.2.2 (by rw [← hNw67, ← hNextOff, heq]; rfl)⟩
            have hRdNotX0 : rd ≠ .x0 := by
              intro hx0; rw [hx0] at hRdDef
              have htoN := congrArg Reg.toNat hRdDef
              have hfin : (Reg.ofBitVec5 (BitVec.ofNat 5
                (((boot0U32At off).toNat / 128) % 32))).toNat =
                  ((boot0U32At off).toNat / 128) % 32 := by
                have hlt32 : ((boot0U32At off).toNat / 128) % 32 < 32 := Nat.mod_lt _ (by decide)
                have h1 := congrArg Fin.val (Reg.toFin_ofFin ⟨((boot0U32At off).toNat / 128) % 32,
                  hlt32⟩)
                simpa [Reg.ofBitVec5, Reg.toFin, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hlt32] using h1
              rw [hfin] at htoN
              have hz : ((boot0U32At off).toNat / 128) % 32 = 0 := htoN.symm
              rw [hz] at hRdZ; cases hRdZ
            refine ⟨hPcCanon', Or.inl hNextCodePc, hNextMt.symm ▸ hMtvec, fun _ _ =>
              ⟨fun h => absurd h hNotMt.1, fun h => absurd h hNotMt.2.1,
               fun h => absurd h hNotMt.2.2.1, fun h => absurd h hNotMt.2.2.2,
               fun _ _ _ _ => ?_⟩⟩
            refine ⟨by omega, ?_⟩
            have hSub4 : (pc32 s').toNat - BOOT0_START.toNat - 4 = off := by omega
            have hPcSub4 : pc32 s' - 4#32 = pc := by
              rw [hNextPc]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, hNextEq.1]; simp only [BitVec.toNat_ofNat]
              have hlt := pc.isLt; have hB : BOOT0_START.toNat = 0x60000000 := rfl; omega
            have hImmEq : (imm.toBitVec.setWidth 32) <<< 12 =
              BitVec.ofNat 32 (rawU32Fast off - rawU32Fast off % 4096) := by
              have hlt : rawU32Fast off < 2 ^ 32 := by rw [← hU32]; exact (boot0U32At off).isLt
              apply BitVec.eq_of_toNat_eq
              rw [hImmShl, hU32, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show rawU32Fast off - rawU32Fast off % 4096 < 2 ^ 32 by omega)]
            dsimp only
            rw [hSub4, ← hU32, ← hRdDef, hRdVal, hPcSub4, hImmEq, ← hU32]
            simp only [hRdNotX0, ↓reduceIte]

private theorem boot0CfgInv_step_insn32_jalr {s s' : MmioState 32}
    {pc : BitVec 32} {off : Nat} {rd rs1 : Reg} {imm : Int64} {e0 e2 e4 : Nat}
    (hOffDef : off = pc.toNat - BOOT0_START.toNat)
    (hMtvec : isBoot0TrapTarget s.mach.data.csrs.mtvec = true)
    (hPipe : inBoot0EntryPc pc = false →
      (pc = 0x6000_044c#32 → s.mach.data.regs.get .t0 = 0x6000_0448#32) ∧
      (pc = 0x6000_0450#32 → s.mach.data.regs.get .t0 = PC_ABORT) ∧
      (pc = 0x6000_3680#32 → s.mach.data.regs.get .t0 = 0x6000_267c#32) ∧
      (pc = 0x6000_3684#32 → s.mach.data.regs.get .t0 = PC_START_TRAP) ∧
      (pc ≠ 0x6000_044c#32 → pc ≠ 0x6000_0450#32 → pc ≠ 0x6000_3680#32 → pc ≠ 0x6000_3684#32 →
        off ≥ 4 ∧
        let pw := rawU32Fast (off - 4)
        let rd := Reg.ofBitVec5 (BitVec.ofNat 5 ((pw / 128) % 32))
        s.mach.data.regs.get rd = (pc - 4#32) + BitVec.ofNat 32 (pw - pw % 4096)))
    (hPcCanon' : s'.mach.pc = pc64 (pc32 s'))
    (hOffLt : off < 0x14004)
    (hMod128 : rawU32Fast off % 128 = (boot0U32At off).toNat % 128)
    (hE0 : (e0 + e2 + e4) % 2 = 1 ↔ inBoot0EntryOff off = true)
    (hSlowOf : ∀ (_ : ¬((boot0U32At off).toNat % 128 ≤ 0x62)),
      checkInsn32Slow off (boot0U32At off).toNat
        (Nat.beq ((e0 + e2 + e4) % 2) 1) (Nat.beq (((e0 + e2 + e4) / 4) % 2) 1) = true)
    (hCl : (boot0U32At off).toNat % 128 = 0x67 ∧
      ((boot0U32At off).toNat / 4096) % 8 = 0 ∧
      rd = Reg.ofBitVec5 (BitVec.ofNat 5 (((boot0U32At off).toNat / 128) % 32)) ∧
      rs1 = Reg.ofBitVec5 (BitVec.ofNat 5 (((boot0U32At off).toNat / 32768) % 32)) ∧
      (imm.toBitVec.setWidth 32).toNat = immI32Nat (boot0U32At off).toNat)
    (hOp : pc32 s' = ((s.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32) ∧
      s'.mach.data.csrs.mtvec = s.mach.data.csrs.mtvec) :
    Boot0CfgInv s' := by
  rcases hCl with ⟨hOp67, hf3z, _, hRs1Def, hImmI⟩
  rcases hOp with ⟨hNextPc, hNextMt⟩
  have hSlow := hSlowOf (by omega)
  unfold checkInsn32Slow at hSlow
  simp only [natDiv_eq, natMod_eq, natAdd_eq, natSub_eq, hOp67,
    show Nat.beq 0x67 0x6f = false from rfl,
    show Nat.beq 0x67 0x63 = false from rfl, show Nat.beq 0x67 0x67 = true from rfl] at hSlow
  cases hIsEnt : Nat.beq ((e0 + e2 + e4) % 2) 1 with
  | true => rw [hIsEnt] at hSlow; cases hSlow
  | false =>
    rw [hIsEnt] at hSlow; dsimp only at hSlow
    have hNotEntPc : inBoot0EntryPc pc = false := by
      unfold inBoot0EntryPc; rw [← hOffDef]
      cases he : inBoot0EntryOff off with
      | false => simp
      | true =>
        have h1 : Nat.beq ((e0 + e2 + e4) % 2) 1 = true := by rw [hE0.mpr he]; rfl
        rw [h1] at hIsEnt; cases hIsEnt
    have hNotMt : pc ≠ 0x6000_044c#32 ∧ pc ≠ 0x6000_0450#32 ∧ pc ≠ 0x6000_3680#32 ∧
      pc ≠ 0x6000_3684#32 := by
      have hNo67 : rawU32Fast 0x044c % 128 ≠ 0x67 ∧ rawU32Fast 0x0450 % 128 ≠ 0x67 ∧
                   rawU32Fast 0x3680 % 128 ≠ 0x67 ∧ rawU32Fast 0x3684 % 128 ≠ 0x67 := by decide
      have hMkNe : ∀ (k : Nat) (p : BitVec 32), rawU32Fast k % 128 ≠ 0x67 →
          p.toNat - BOOT0_START.toNat = k → pc ≠ p := by
        intro k p hne hk hp; apply hne
        have ho : off = k := by rw [hOffDef, hp, hk]
        rw [← ho, hMod128, hOp67]
      exact ⟨hMkNe 0x044c 0x6000_044c#32 hNo67.1 (by decide),
             hMkNe 0x0450 0x6000_0450#32 hNo67.2.1 (by decide),
             hMkNe 0x3680 0x6000_3680#32 hNo67.2.2.1 (by decide),
             hMkNe 0x3684 0x6000_3684#32 hNo67.2.2.2 (by decide)⟩
    obtain ⟨hGe4, hRegBase⟩ := (hPipe hNotEntPc).2.2.2.2 hNotMt.1 hNotMt.2.1 hNotMt.2.2.1
      hNotMt.2.2.2
    rw [show Nat.beq ((boot0U32At off).toNat / 4096 % 8) 0 = true from by rw [hf3z]; rfl,
        show Nat.ble 4 off = true from Nat.ble_eq_true_of_le hGe4] at hSlow
    dsimp only at hSlow
    cases hPrevC : inBoot0CodeOff (off - 4) with
    | false => rw [hPrevC] at hSlow; cases hSlow
    | true =>
      rw [hPrevC] at hSlow; dsimp only at hSlow
      cases hPw17 : Nat.beq (rawU32Fast (off - 4) % 128) 0x17 with
      | false => rw [hPw17] at hSlow; cases hSlow
      | true =>
        rw [hPw17] at hSlow; dsimp only at hSlow
        cases hSameR : Nat.beq ((rawU32Fast (off - 4) / 128) % 32)
          (((boot0U32At off).toNat / 32768) % 32) with
        | false => rw [hSameR] at hSlow; cases hSlow
        | true =>
          rw [hSameR] at hSlow; dsimp only at hSlow
          have hRs1Eq : rs1 = Reg.ofBitVec5 (BitVec.ofNat 5 ((rawU32Fast (off - 4) / 128) % 32)) :=
            by
            rw [hRs1Def, Nat.eq_of_beq_eq_true hSameR]
          let pw := rawU32Fast (off - 4)
          let tgtRaw := ((off - 4) + (pw - pw % 4096) +
            immI32Nat (boot0U32At off).toNat) % 0x100000000
          let tgtAl := tgtRaw - tgtRaw % 2
          cases hTgt : inBoot0EntryOff tgtAl with
          | false => rw [hTgt] at hSlow; cases hSlow
          | true =>
            obtain ⟨hTgtLt, _⟩ := inBoot0EntryOff_lt hTgt
            have hImmBv : imm.toBitVec.setWidth 32 =
              BitVec.ofNat 32 (immI32Nat (boot0U32At off).toNat) :=
              BitVec.eq_of_toNat_eq (by rw [hImmI, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by rw [← hImmI]; exact (imm.toBitVec.setWidth 32).isLt)])
            have hNextEq : pc32 s' = BOOT0_START + BitVec.ofNat 32 tgtAl := by
              rw [hNextPc, hRs1Eq, hRegBase, hImmBv]
              have hB : BOOT0_START.toNat = 0x60000000 := rfl
              have hPcM4 : (pc - 4#32).toNat = BOOT0_START.toNat + (off - 4) := by
                rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
                have hlt := pc.isLt; omega
              apply BitVec.eq_of_toNat_eq
              rw [bv32_and_not_one_toNat]
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hPcM4]
              rw [show (2 ^ 32 : Nat) = 0x100000000 from by decide]
              have hSumMod : (((BOOT0_START.toNat + (off - 4) +
                (pw - pw % 4096) % 0x100000000) % 0x100000000) +
                  immI32Nat (boot0U32At off).toNat % 0x100000000) % 0x100000000 =
                  (BOOT0_START.toNat + tgtRaw) % 0x100000000 := by
                dsimp only [tgtRaw]
                rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_assoc,
                    Nat.add_mod, Nat.add_mod (off - 4),
                      Nat.add_mod ((pw - pw % 4096) % 0x100000000), Nat.mod_mod,
                    ← Nat.add_mod (pw - pw % 4096), ← Nat.add_mod (off - 4), ← Nat.add_mod,
                      Nat.add_assoc]
              rw [hSumMod]
              have hTgtRawLt : tgtRaw < 0x14004 + 2 := by dsimp only [tgtAl] at hTgtLt; omega
              rw [Nat.mod_eq_of_lt (show BOOT0_START.toNat + tgtRaw < 0x100000000 by omega),
                  Nat.mod_eq_of_lt (show tgtAl < 0x100000000 by omega),
                  Nat.mod_eq_of_lt (show BOOT0_START.toNat + tgtAl < 0x100000000 by omega)]
              dsimp only [tgtAl]; omega
            exact boot0CfgInv_of_entry hPcCanon' (hNextEq.symm ▸ inBoot0EntryPc_of_off hTgt)
              (hNextMt.symm ▸ hMtvec)

private theorem boot0CfgInv_step_insn32 {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {off sz : Nat} {op : Operation}
    (hPcDef : pc = pc32 s)
    (hOffDef : off = pc.toNat - BOOT0_START.toNat)
    (hPcCanon : s.mach.pc = pc64 pc)
    (hMtvec : isBoot0TrapTarget s.mach.data.csrs.mtvec = true)
    (hPipe : inBoot0EntryPc pc = false →
      (pc = 0x6000_044c#32 → s.mach.data.regs.get .t0 = 0x6000_0448#32) ∧
      (pc = 0x6000_0450#32 → s.mach.data.regs.get .t0 = PC_ABORT) ∧
      (pc = 0x6000_3680#32 → s.mach.data.regs.get .t0 = 0x6000_267c#32) ∧
      (pc = 0x6000_3684#32 → s.mach.data.regs.get .t0 = PC_START_TRAP) ∧
      (pc ≠ 0x6000_044c#32 → pc ≠ 0x6000_0450#32 → pc ≠ 0x6000_3680#32 → pc ≠ 0x6000_3684#32 →
        off ≥ 4 ∧
        let pw := rawU32Fast (off - 4)
        let rd := Reg.ofBitVec5 (BitVec.ofNat 5 ((pw / 128) % 32))
        s.mach.data.regs.get rd = (pc - 4#32) + BitVec.ofNat 32 (pw - pw % 4096)))
    (hDisc : Boot0IndirectDiscipline s)
    (hStep : Boot0Step env s s')
    (hPcCanon' : s'.mach.pc = pc64 (pc32 s'))
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hOffLt : off < 0x14004)
    (hOffEven : off % 2 = 0)
    (hScan : checkSlot off (rawU32Fast off) 1
        ((if inBoot0EntryOff off then 1 else 0) +
         (if inBoot0EntryOff (off + 2) then 2 else 0) +
         (if inBoot0EntryOff (off + 4) then 4 else 0)) = true)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hOp : OpStepPost pc sz op s.mach.data s'.mach.data (pc32 s'))
    (h32 : (rawU32Fast off % 128) % 4 = 3) :
    Boot0CfgInv s' := by
  have hU32 := boot0U32At_toNat off hOffLt hOffEven
  have hMod16 := rawU32Fast_mod65536 off hOffLt hOffEven
  have hMod128 : rawU32Fast off % 128 = (boot0U32At off).toNat % 128 := by rw [hU32]
  have hDec' := hDec
  unfold boot0FetchDecode fetchDecodeFast at hDec'
  have hCond : BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size ∧
    pc.toNat % 2 = 0 := by
    have hB : BOOT0_START.toNat = 0x60000000 := rfl; unfold bao1xBoot0Size; omega
  have h32b : ((boot0U16At off).extractLsb' 0 2 == 3#2) = true := by
    have h1 : ((boot0U16At off).extractLsb' 0 2).toNat = (boot0U16At off).toNat % 4 := by
      rw [bv_extractLsb'_toNat]; simp only [Nat.pow_zero, Nat.div_one]
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h1, ← hMod16]; simp only [BitVec.toNat_ofNat]
    omega
  rw [← hOffDef] at hDec'
  simp only [hCond, ↓reduceIte, show off + 2 ≤ bao1xBoot0Size by unfold bao1xBoot0Size; omega,
    h32b, show off + 4 ≤ bao1xBoot0Size by unfold bao1xBoot0Size; omega] at hDec'
  have ⟨hszEq, hDec32⟩ : sz = 4 ∧ decode32 .RV32 (boot0U32At off) = some ⟨op⟩ := by
    cases hd : decode32 .RV32 (boot0U32At off) with
    | none => rw [hd] at hDec'; cases hDec'
    | some ins =>
      rw [hd] at hDec'; injection hDec' with hPair; injection hPair with hsz hi
      exact ⟨hsz.symm, by rw [hi]⟩
  subst hszEq
  have hCl := decode32_classify hDec32
  have hW32 : rawU32Fast off % 0x100000000 = (boot0U32At off).toNat := by
    rw [← hU32, Nat.mod_eq_of_lt (boot0U32At off).isLt]
  let e0 := if inBoot0EntryOff off then 1 else 0
  let e2 := if inBoot0EntryOff (off + 2) then 2 else 0
  let e4 := if inBoot0EntryOff (off + 4) then 4 else 0
  have hE0 : (e0 + e2 + e4) % 2 = 1 ↔ inBoot0EntryOff off = true := by
    dsimp only [e0, e2, e4]
    cases inBoot0EntryOff off <;> cases inBoot0EntryOff (off + 2) <;> cases inBoot0EntryOff (off +
      4) <;> decide
  have hE4 : ((e0 + e2 + e4) / 4) % 2 = 1 ↔ inBoot0EntryOff (off + 4) = true := by
    dsimp only [e0, e2, e4]
    cases inBoot0EntryOff off <;> cases inBoot0EntryOff (off + 2) <;> cases inBoot0EntryOff (off +
      4) <;> decide
  have hNxt4Entry : ((e0 + e2 + e4) / 4) % 2 = 1 → inBoot0EntryPc (pc + BitVec.ofNat 32 4) = true :=
    by
    intro h4; have he := hE4.mp h4; obtain ⟨hlt, _⟩ := inBoot0EntryOff_lt he
    rw [(bv32_sub_boot0_add pc 4 hLo (by omega)).2, ← hOffDef]; exact inBoot0EntryPc_of_off he
  have hPcOfOff : ∀ k, off = k → pc = BOOT0_START + BitVec.ofNat 32 k := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    have hB : BOOT0_START.toNat = 0x60000000 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  unfold checkSlot at hScan
  simp only [natDiv_eq, natMod_eq, h32] at hScan
  simp only [hW32, hMod128] at hScan
  have hSlowOf : ∀ (hOpGe : ¬((boot0U32At off).toNat % 128 ≤ 0x62)),
      checkInsn32Slow off (boot0U32At off).toNat (Nat.beq ((e0 + e2 + e4) % 2) 1) (Nat.beq (((e0 +
        e2 + e4) / 4) % 2) 1) = true := by
    intro hOpGe
    rw [show Nat.ble ((boot0U32At off).toNat % 128) 0x62 = false from by
      cases hb : Nat.ble _ 0x62 with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega] at hScan
    exact hScan
  unfold OpStepPost at hOp
  cases hcl : classifyOp op <;> rw [hcl] at hOp hCl
  · -- fallthroughNoMtvec
    rcases hOp with ⟨hNextPc, hNextMt⟩
    by_cases hN4 : ((e0 + e2 + e4) / 4) % 2 = 1
    · exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hNxt4Entry hN4) (hNextMt.symm ▸ hMtvec)
    · -- Only possible when `op7 == 0x13` at `off = 0x044c` or `off = 0x3680`!
      have hN4F : Nat.beq (((e0 + e2 + e4) / 4) % 2) 1 = false := by
        cases hb : Nat.beq (((e0 + e2 + e4) / 4) % 2) 1 with
        | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hN4
      have hSlow : checkInsn32Slow off (boot0U32At off).toNat (Nat.beq ((e0 + e2 +
        e4) % 2) 1) false = true := by
        by_cases hle62 : (boot0U32At off).toNat % 128 ≤ 0x62
        · rw [show Nat.ble _ 0x62 = true from Nat.ble_eq_true_of_le hle62, hN4F] at hScan
          exact hScan
        · have hs := hSlowOf hle62; rw [hN4F] at hs; exact hs
      have hOp13 := insn32_fallthrough_nonEntry_off hDec32 hcl hSlow
      -- Discharge exact ADDI at `0x6000_044c` (sets `t0 := PC_ABORT`) and `0x6000_3680` (sets `t0
      -- := PC_START_TRAP`)!
      obtain ⟨_, _, _, _, _, _, _, _, _, hD44c, _, _, hD3680, _, _, hE44c, hE450, hE3680, hE3684, _,
        hC450, _, hC3684⟩ :=
        bao1xBoot0_rodata_tables_and_mtvec_exact
      rcases hOp13 with h44c | h3680
      · have hPc44c : pc = 0x6000_044c#32 := hPcOfOff 0x044c h44c
        have hT0In : s.mach.data.regs.get .t0 = 0x6000_0448#32 :=
          (hPipe (by unfold inBoot0EntryPc; rw [hPc44c]; rw [show
            (0x6000_044c#32).toNat - BOOT0_START.toNat = 0x044c from rfl, hE44c]; simp)).1 hPc44c
        obtain ⟨hT0Out, hPcOut⟩ := boot0Step_addi_t0_gen bao1xBoot0Bytes
          (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) (hPc44c ▸ hPcCanon) hD44c hStep
        have hT0Val : s'.mach.data.regs.get .t0 = PC_ABORT := by rw [hT0Out, hT0In]; decide
        have hPcVal : pc32 s' = 0x6000_0450#32 := by rw [hPcOut]; decide
        refine ⟨hPcCanon', Or.inl ?_, hNextMt.symm ▸ hMtvec, fun _ _ =>
          ⟨fun h => (by rw [hPcVal] at h; cases h), fun _ => hT0Val,
           fun h => (by rw [hPcVal] at h; cases h), fun h => (by rw [hPcVal] at h; cases h),
           fun _ hne _ _ => absurd hPcVal hne⟩⟩
        rw [hPcVal, show (0x6000_0450#32) = BOOT0_START + BitVec.ofNat 32 0x0450 from by decide]
        exact inBoot0CodePc_of_off hC450
      · have hPc3680 : pc = 0x6000_3680#32 := hPcOfOff 0x3680 h3680
        have hT0In : s.mach.data.regs.get .t0 = 0x6000_267c#32 :=
          (hPipe (by unfold inBoot0EntryPc; rw [hPc3680]; rw [show
            (0x6000_3680#32).toNat - BOOT0_START.toNat =
            0x3680 from rfl, hE3680]; simp)).2.2.1 hPc3680
        obtain ⟨hT0Out, hPcOut⟩ := boot0Step_addi_t0_gen bao1xBoot0Bytes
          (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) (hPc3680 ▸ hPcCanon) hD3680 hStep
        have hT0Val : s'.mach.data.regs.get .t0 = PC_START_TRAP := by rw [hT0Out, hT0In]; decide
        have hPcVal : pc32 s' = 0x6000_3684#32 := by rw [hPcOut]; decide
        refine ⟨hPcCanon', Or.inl ?_, hNextMt.symm ▸ hMtvec, fun _ _ =>
          ⟨fun h => (by rw [hPcVal] at h; cases h), fun h => (by rw [hPcVal] at h; cases h),
           fun h => (by rw [hPcVal] at h; cases h), fun _ => hT0Val,
           fun _ _ _ hne => absurd hPcVal hne⟩⟩
        rw [hPcVal, show (0x6000_3684#32) = BOOT0_START + BitVec.ofNat 32 0x3684 from by decide]
        exact inBoot0CodePc_of_off hC3684
  · -- auipc rd imm
    rename_i rd imm
    rcases hCl with ⟨hOp17, hRdDef, hImmShl⟩
    rcases hOp with ⟨hNextPc, hNextMt, hRdVal⟩
    by_cases hN4 : ((e0 + e2 + e4) / 4) % 2 = 1
    · exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hNxt4Entry hN4) (hNextMt.symm ▸ hMtvec)
    · have hN4F : Nat.beq (((e0 + e2 + e4) / 4) % 2) 1 = false := by
        cases hb : Nat.beq (((e0 + e2 + e4) / 4) % 2) 1 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hN4
      rw [hOp17, show Nat.ble 0x17 0x62 = true from rfl, hN4F] at hScan
      exact boot0CfgInv_step_insn32_auipc hOffDef hMtvec hPcCanon' hLo hOffLt hU32 hDec
        hcl hOp17 hRdDef hImmShl hNextPc hNextMt hRdVal hPcOfOff hScan
  · -- jal rd imm
    rename_i rd imm
    rcases hCl with ⟨hOp6f, _, hImmJ⟩
    rcases hOp with ⟨hNextPc, hNextMt⟩
    have hSlow := hSlowOf (by omega)
    unfold checkInsn32Slow at hSlow
    simp only [natDiv_eq, natMod_eq, natAdd_eq, hOp6f,
      show Nat.beq 0x6f 0x6f = true from rfl] at hSlow
    cases hTgt : inBoot0EntryOff ((off + immJ32Nat (boot0U32At off).toNat) % 0x100000000) with
    | false => rw [hTgt] at hSlow; cases hSlow
    | true =>
      obtain ⟨hTgtLt, _⟩ := inBoot0EntryOff_lt hTgt
      have hImmBv : imm.toBitVec.setWidth 32 = BitVec.ofNat 32 (immJ32Nat (boot0U32At off).toNat) :=
        BitVec.eq_of_toNat_eq (by rw [hImmJ, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by rw [← hImmJ]; exact (imm.toBitVec.setWidth 32).isLt)])
      have hPcEq : pc32 s' = BOOT0_START + BitVec.ofNat 32 ((off +
        immJ32Nat (boot0U32At off).toNat) % 0x100000000) := by
        rw [hNextPc, hImmBv, hOffDef]
        exact bv32_add_imm_eq_off pc _ hLo (by omega) (by rw [← hOffDef]; exact hTgtLt)
      exact boot0CfgInv_of_entry hPcCanon' (hPcEq.symm ▸ inBoot0EntryPc_of_off hTgt)
        (hNextMt.symm ▸ hMtvec)
  · -- jalr rd rs1 imm (32-bit -> ALWAYS an `AUIPC+JALR` pair!)
    rename_i rd rs1 imm
    exact boot0CfgInv_step_insn32_jalr hOffDef hMtvec hPipe hPcCanon' hOffLt hMod128
      hE0 hSlowOf hCl hOp
  · -- branch imm
    rename_i imm
    rcases hCl with ⟨hOp63, hImmB⟩
    rcases hOp with ⟨hBrCases, hNextMt⟩
    have hSlow := hSlowOf (by omega)
    unfold checkInsn32Slow at hSlow
    simp only [natDiv_eq, natMod_eq, natAdd_eq, hOp63, show Nat.beq 0x63 0x6f = false from rfl,
      show Nat.beq 0x63 0x63 = true from rfl] at hSlow
    cases hf2 : Nat.beq (((boot0U32At off).toNat / 4096) % 8) 2 with
    | true => rw [hf2] at hSlow; cases hSlow
    | false =>
      rw [hf2] at hSlow; dsimp only at hSlow
      cases hf3 : Nat.beq (((boot0U32At off).toNat / 4096) % 8) 3 with
      | true => rw [hf3] at hSlow; cases hSlow
      | false =>
        rw [hf3] at hSlow; dsimp only at hSlow
        cases hN4 : Nat.beq (((e0 + e2 + e4) / 4) % 2) 1 with
        | false => rw [hN4] at hSlow; cases hSlow
        | true =>
          rw [hN4] at hSlow; dsimp only at hSlow
          rcases hBrCases with hFall | hTaken
          · exact boot0CfgInv_of_entry hPcCanon' (hFall.symm ▸ hNxt4Entry
              (Nat.eq_of_beq_eq_true hN4)) (hNextMt.symm ▸ hMtvec)
          · obtain ⟨hTgtLt, _⟩ := inBoot0EntryOff_lt hSlow
            have hImmBv : imm.toBitVec.setWidth 32 =
              BitVec.ofNat 32 (immB32Nat (boot0U32At off).toNat) :=
              BitVec.eq_of_toNat_eq (by rw [hImmB, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by rw [← hImmB]; exact (imm.toBitVec.setWidth 32).isLt)])
            have hPcEq : pc32 s' = BOOT0_START + BitVec.ofNat 32 ((off +
              immB32Nat (boot0U32At off).toNat) % 0x100000000) := by
              rw [hTaken, hImmBv, hOffDef]
              exact bv32_add_imm_eq_off pc _ hLo (by omega) (by rw [← hOffDef]; exact hTgtLt)
            exact boot0CfgInv_of_entry hPcCanon' (hPcEq.symm ▸ inBoot0EntryPc_of_off hSlow)
              (hNextMt.symm ▸ hMtvec)
  · -- csrMtvec
    rcases hCl with ⟨hOp73, hf3Ne, hCsr305⟩
    rcases hOp with ⟨hNextPc, hMtWrite⟩
    have hSlow := hSlowOf (by omega)
    unfold checkInsn32Slow at hSlow
    simp only [natDiv_eq, natMod_eq, hOp73, show Nat.beq 0x73 0x6f = false from rfl,
      show Nat.beq 0x73 0x63 = false from rfl, show Nat.beq 0x73 0x67 = false from rfl,
      show Nat.beq 0x73 0x73 = true from rfl, hCsr305, show Nat.beq 0x305 0x305 =
        true from rfl] at hSlow
    have hf0 : Nat.beq (((boot0U32At off).toNat / 4096) % 8) 0 = false := by
      cases hb : Nat.beq (((boot0U32At off).toNat / 4096) % 8) 0 with
      | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) hf3Ne
    rw [hf0] at hSlow; dsimp only at hSlow
    cases hN4 : Nat.beq (((e0 + e2 + e4) / 4) % 2) 1 with
    | false => rw [hN4] at hSlow; cases hSlow
    | true =>
      rw [hN4] at hSlow; dsimp only at hSlow
      obtain ⟨_, hEntAb, hEntTr, _, _, _, _, _, _, _, hD450, _, _, hD3684, _, _, hE450, _, hE3684,
        _, _, _, _⟩ :=
        bao1xBoot0_rodata_tables_and_mtvec_exact
      cases h450 : Nat.beq off 0x0450 with
      | true =>
        have hPc450 : pc = 0x6000_0450#32 := hPcOfOff 0x0450 (Nat.eq_of_beq_eq_true h450)
        have hOpEq : op = .CSRRW .x0 .t0 0x305#12 := by
          rw [hPc450] at hDec; rw [hD450] at hDec; injection hDec with hp; injection hp with _ hi
          injection hi with ho; exact ho.symm
        have hT0 : s.mach.data.regs.get .t0 = PC_ABORT :=
          (hPipe (by unfold inBoot0EntryPc; rw [hPc450]; rw [show
            (0x6000_0450#32).toNat - BOOT0_START.toNat = 0x0450 from rfl, hE450]; simp)).2.1 hPc450
        have hNewMt : isBoot0TrapTarget s'.mach.data.csrs.mtvec = true := by
          rw [hMtWrite hOpEq, hT0]; exact isBoot0TrapTarget_abort
        exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hNxt4Entry
          (Nat.eq_of_beq_eq_true hN4)) hNewMt
      | false =>
        rw [h450] at hSlow
        have hPc3684 : pc = 0x6000_3684#32 := hPcOfOff 0x3684 (Nat.eq_of_beq_eq_true hSlow)
        have hOpEq : op = .CSRRW .x0 .t0 0x305#12 := by
          rw [hPc3684] at hDec; rw [hD3684] at hDec; injection hDec with hp; injection hp with _ hi
          injection hi with ho; exact ho.symm
        have hT0 : s.mach.data.regs.get .t0 = PC_START_TRAP :=
          (hPipe (by unfold inBoot0EntryPc; rw [hPc3684]; rw [show
            (0x6000_3684#32).toNat - BOOT0_START.toNat =
            0x3684 from rfl, hE3684]; simp)).2.2.2.1 hPc3684
        have hNewMt : isBoot0TrapTarget s'.mach.data.csrs.mtvec = true := by
          rw [hMtWrite hOpEq, hT0]; exact isBoot0TrapTarget_startTrap
        exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hNxt4Entry
          (Nat.eq_of_beq_eq_true hN4)) hNewMt
  · -- mret -> UNIQUE at 0x6000_2368, discharged by `hDisc.2.2.2`!
    rcases hOp with ⟨hNextPc, hNextMt⟩
    have hSlow := hSlowOf (by omega)
    unfold checkInsn32Slow at hSlow
    simp only [natDiv_eq, natMod_eq, hCl, show (0x30200073 : Nat) % 128 = 0x73 from rfl,
      show (0x30200073 : Nat) / 4096 % 8 = 0 from rfl, show Nat.beq 0x73 0x6f = false from rfl,
      show Nat.beq 0x73 0x63 = false from rfl, show Nat.beq 0x73 0x67 = false from rfl,
      show Nat.beq 0x73 0x73 = true from rfl, show Nat.beq 0 0 = true from rfl,
      show Nat.beq 0x30200073 0x30200073 = true from rfl] at hSlow
    have hPcMret : pc = PC_UNIQUE_MRET := hPcOfOff 0x2368 (Nat.eq_of_beq_eq_true hSlow)
    exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ (hDisc.2.2.2 (hPcDef ▸ hPcMret)).2)
      (hNextMt.symm ▸ hMtvec)
  · exact False.elim hOp

private theorem op_eq_jalr_of_classifyOp {op : Operation} {rd rs1 : Reg} {imm : Int64}
    (h : classifyOp op = .jalr rd rs1 imm) : op = .JALR rd rs1 (.int64 imm) := by
  cases op with
  | JALR rd' rs1' t =>
    cases t with
    | int64 i =>
      unfold classifyOp at h; injection h with h1 h2 h3; subst h1; subst h2; subst h3; rfl
    | _ => unfold classifyOp at h; cases h
  | AUIPC _ t => cases t <;> (unfold classifyOp at h; cases h)
  | JAL _ t => cases t <;> (unfold classifyOp at h; cases h)
  | BEQ _ _ t | BNE _ _ t | BLT _ _ t | BGE _ _ t | BLTU _ _ t | BGEU _ _ t =>
    cases t <;> (unfold classifyOp at h; cases h)
  | CSRRW _ _ csr | CSRRS _ _ csr | CSRRC _ _ csr
  | CSRRWI _ _ csr | CSRRSI _ _ csr | CSRRCI _ _ csr =>
    unfold classifyOp at h
    cases hc : (csr == 0x305#12) <;> simp [hc] at h
  | _ => unfold classifyOp at h; cases h

private theorem boot0CfgInv_step_insn16 {s s' : MmioState 32}
    {pc : BitVec 32} {off sz : Nat} {op : Operation}
    (hPcDef : pc = pc32 s)
    (hOffDef : off = pc.toNat - BOOT0_START.toNat)
    (hMtvec : isBoot0TrapTarget s.mach.data.csrs.mtvec = true)
    (hDisc : Boot0IndirectDiscipline s)
    (hNeExit : pc ≠ PC_JUMP_TO_JR)
    (hPcCanon' : s'.mach.pc = pc64 (pc32 s'))
    (hLo : BOOT0_START.toNat ≤ pc.toNat)
    (hOffLt : off < 0x14004)
    (hOffEven : off % 2 = 0)
    (hScan : checkSlot off (rawU32Fast off) 1
        ((if inBoot0EntryOff off then 1 else 0) +
         (if inBoot0EntryOff (off + 2) then 2 else 0) +
         (if inBoot0EntryOff (off + 4) then 4 else 0)) = true)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hOp : OpStepPost pc sz op s.mach.data s'.mach.data (pc32 s'))
    (h16 : (rawU32Fast off % 128) % 4 ≠ 3) :
    Boot0CfgInv s' := by
  have hMod16 := rawU32Fast_mod65536 off hOffLt hOffEven
  have hDec' := hDec
  unfold boot0FetchDecode fetchDecodeFast at hDec'
  have hCond : BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size ∧
    pc.toNat % 2 = 0 := by
    have hB : BOOT0_START.toNat = 0x60000000 := rfl; unfold bao1xBoot0Size; omega
  have h16b : ((boot0U16At off).extractLsb' 0 2 == 3#2) = false := by
    have h1 : ((boot0U16At off).extractLsb' 0 2).toNat = (boot0U16At off).toNat % 4 := by
      rw [bv_extractLsb'_toNat]; simp only [Nat.pow_zero, Nat.div_one]
    cases hb : ((boot0U16At off).extractLsb' 0 2 == 3#2) with
    | false => rfl
    | true =>
      have hEq : (boot0U16At off).toNat % 4 = 3 := by rw [← h1, beq_iff_eq.mp hb]; rfl
      exfalso; apply h16; rw [← hMod16] at hEq; omega
  rw [← hOffDef] at hDec'
  simp only [hCond, ↓reduceIte, show off + 2 ≤ bao1xBoot0Size by unfold bao1xBoot0Size; omega,
    h16b, Bool.false_eq_true] at hDec'
  have ⟨hszEq, hDec16⟩ : sz = 2 ∧ decode16 .RV32 (boot0U16At off) = some ⟨op⟩ := by
    cases hd : decode16 .RV32 (boot0U16At off) with
    | none => rw [hd] at hDec'; cases hDec'
    | some ins =>
      rw [hd] at hDec'; injection hDec' with hPair; injection hPair with hsz hi
      exact ⟨hsz.symm, by rw [hi]⟩
  subst hszEq
  have hCl := decode16_classify hDec16
  have hQ16 : (rawU32Fast off % 128) % 4 = (boot0U16At off).toNat % 4 := by rw [← hMod16]; omega
  let e0 := if inBoot0EntryOff off then 1 else 0
  let e2 := if inBoot0EntryOff (off + 2) then 2 else 0
  let e4 := if inBoot0EntryOff (off + 4) then 4 else 0
  have hE2 : ((e0 + e2 + e4) / 2) % 2 = 1 ↔ inBoot0EntryOff (off + 2) = true := by
    dsimp only [e0, e2, e4]
    cases inBoot0EntryOff off <;> cases inBoot0EntryOff (off + 2) <;> cases inBoot0EntryOff (off +
      4) <;> decide
  have hNxt2Entry : ((e0 + e2 + e4) / 2) % 2 = 1 → inBoot0EntryPc (pc + BitVec.ofNat 32 2) = true :=
    by
    intro h2; have he := hE2.mp h2; obtain ⟨hlt, _⟩ := inBoot0EntryOff_lt he
    rw [(bv32_sub_boot0_add pc 2 hLo (by omega)).2, ← hOffDef]; exact inBoot0EntryPc_of_off he
  have hPcOfOff : ∀ k, off = k → pc = BOOT0_START + BitVec.ofNat 32 k := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    have hB : BOOT0_START.toNat = 0x60000000 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  unfold checkSlot at hScan
  simp only [natDiv_eq, natMod_eq, hQ16, hMod16] at hScan
  unfold OpStepPost at hOp
  cases hcl : classifyOp op <;> rw [hcl] at hOp hCl
  · -- fallthroughNoMtvec (16-bit)
    rcases hOp with ⟨hNextPc, hNextMt⟩
    -- Every 16-bit fallthrough instruction has `nxt2 = true` in `checkSlot`!
    have hN2 : ((e0 + e2 + e4) / 2) % 2 = 1 := by
      have hqLt : (boot0U16At off).toNat % 4 < 3 := by omega
      match hqv : (boot0U16At off).toNat % 4, hqLt with
      | 0, _ => rw [hqv] at hScan; exact Nat.eq_of_beq_eq_true hScan
      | 1, _ =>
        rw [hqv] at hScan
        by_cases hN : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 = true
        · exact Nat.eq_of_beq_eq_true hN
        · exfalso
          have hNF : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 = false := Bool.eq_false_iff.mpr hN
          rw [hNF] at hScan
          -- `f3 ∈ {1, 5, 6, 7}` would decode as `JAL` or `BEQ/BNE`, contradicting `hcl =
          -- fallthroughNoMtvec`!
          have hNotJBr : (boot0U16At off).toNat / 8192 ≠ 1 ∧ (boot0U16At off).toNat / 8192 ≠ 5 ∧
                         (boot0U16At off).toNat / 8192 ≠ 6 ∧ (boot0U16At off).toNat / 8192 ≠ 7 := by
            have hf3N : ((boot0U16At off).extractLsb' 13 3).toNat = (boot0U16At off).toNat / 8192 :=
              by
              rw [bv_extractLsb'_toNat]; have := (boot0U16At off).isLt
              rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))]
            have hq1 : (boot0U16At off).extractLsb' 0 2 = 1#2 := by
              apply BitVec.eq_of_toNat_eq; rw [bv_extractLsb'_toNat]
              simp only [Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]; exact hqv
            -- Check each of f3 = 1, 5, 6, 7 yields JAL/branch in decode16
            have hBadF3 : ∀ k : BitVec 3, k = 1#3 ∨ k = 5#3 ∨ k = 6#3 ∨ k = 7#3 →
                (boot0U16At off).extractLsb' 13 3 ≠ k := by
              intro k hk heq
              unfold decode16 expandRvc at hDec16
              cases hL : rvcLegal (boot0U16At off) with
              | false => rw [hL] at hDec16; cases hDec16
              | true =>
                rw [hL] at hDec16
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some, hq1,
                  heq] at hDec16
                rcases hk with rfl | rfl | rfl | rfl
                · simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                    show (1#3 == 0#3) = false from rfl, show (1#3 == 1#3) =
                      true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  unfold decode32 at hDec16; rw [rvOpcode_encJ] at hDec16
                  simp only [show (opJal == opLui) = false from rfl,
                    show (opJal == opAuipc) = false from rfl, show (opJal == opJal) =
                    true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  injection hDec16 with hi; injection hi with ho; subst ho; cases hcl
                · simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                    show (5#3 == 0#3) = false from rfl, show (5#3 == 1#3) =
                      false from rfl, show (5#3 == 2#3) = false from rfl,
                    show (5#3 == 3#3) = false from rfl, show (5#3 == 4#3) =
                      false from rfl, show (5#3 == 5#3) =
                      true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  unfold decode32 at hDec16; rw [rvOpcode_encJ] at hDec16
                  simp only [show (opJal == opLui) = false from rfl,
                    show (opJal == opAuipc) = false from rfl, show (opJal == opJal) =
                    true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  injection hDec16 with hi; injection hi with ho; subst ho; cases hcl
                · simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                    show (6#3 == 0#3) = false from rfl, show (6#3 == 1#3) =
                      false from rfl, show (6#3 == 2#3) = false from rfl,
                    show (6#3 == 3#3) = false from rfl, show (6#3 == 4#3) =
                      false from rfl, show (6#3 == 5#3) =
                      false from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  unfold decode32 at hDec16; rw [rvOpcode_encB] at hDec16
                  simp only [show (opBranch == opLui) = false from rfl,
                    show (opBranch == opAuipc) = false from rfl, show (opBranch == opJal) =
                    false from rfl, show (opBranch == opJalr) =
                    false from rfl, show (opBranch == opBranch) =
                    true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  have hb := decodeBranch_classify hDec16; rw [hcl] at hb; cases hb
                · simp only [show (1#2 == 0#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
                    show (7#3 == 0#3) = false from rfl, show (7#3 == 1#3) =
                      false from rfl, show (7#3 == 2#3) = false from rfl,
                    show (7#3 == 3#3) = false from rfl, show (7#3 == 4#3) =
                      false from rfl, show (7#3 == 5#3) =
                      false from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  unfold decode32 at hDec16; rw [rvOpcode_encB] at hDec16
                  simp only [show (opBranch == opLui) = false from rfl,
                    show (opBranch == opAuipc) = false from rfl, show (opBranch == opJal) =
                    false from rfl, show (opBranch == opJalr) =
                    false from rfl, show (opBranch == opBranch) =
                    true from rfl, Bool.false_eq_true, ↓reduceIte] at hDec16
                  have hb := decodeBranch_classify hDec16; rw [hcl] at hb; cases hb
            refine ⟨fun heq => hBadF3 1#3 (Or.inl rfl)
                      (BitVec.eq_of_toNat_eq (by rw [hf3N, heq]; rfl)),
                    fun heq => hBadF3 5#3 (Or.inr (Or.inl rfl))
                      (BitVec.eq_of_toNat_eq (by rw [hf3N, heq]; rfl)),
                    fun heq => hBadF3 6#3 (Or.inr (Or.inr (Or.inl rfl)))
                      (BitVec.eq_of_toNat_eq (by rw [hf3N, heq]; rfl)),
                    fun heq => hBadF3 7#3 (Or.inr (Or.inr (Or.inr rfl)))
                      (BitVec.eq_of_toNat_eq (by rw [hf3N, heq]; rfl))⟩
          have hlt8 : (boot0U16At off).toNat / 8192 < 8 := by have := (boot0U16At off).isLt; omega
          have hle4 : (boot0U16At off).toNat / 8192 ≤ 4 := by omega
          rw [show Nat.ble _ 4 = true from Nat.ble_eq_true_of_le hle4,
              show Nat.beq ((boot0U16At off).toNat / 8192) 1 = false from by
                cases hb : Nat.beq _ 1 with
                | false => rfl
                | true => exact absurd (Nat.eq_of_beq_eq_true hb) hNotJBr.1] at hScan
          cases hScan
      | 2, _ =>
        rw [hqv] at hScan
        by_cases hN : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 = true
        · exact Nat.eq_of_beq_eq_true hN
        · exfalso
          have hNF : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 = false := Bool.eq_false_iff.mpr hN
          rw [hNF] at hScan
          cases hf4 : Nat.beq ((boot0U16At off).toNat / 8192) 4 with
          | false => rw [hf4] at hScan; cases hScan
          | true =>
            rw [hf4] at hScan; dsimp only at hScan
            cases hrs2 : Nat.beq (((boot0U16At off).toNat / 4) % 32) 0 with
            | false => rw [hrs2] at hScan; cases hScan
            | true =>
              -- q=2, f3=4, rs2=0 decodes ONLY as JALR or EBREAK, contradicting `hcl =
              -- fallthroughNoMtvec`!
              have hq2 : (boot0U16At off).extractLsb' 0 2 = 2#2 := by
                apply BitVec.eq_of_toNat_eq; rw [bv_extractLsb'_toNat]
                simp only [Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]; exact hqv
              have hf4v : (boot0U16At off).extractLsb' 13 3 = 4#3 := by
                apply BitVec.eq_of_toNat_eq; rw [bv_extractLsb'_toNat]
                have := (boot0U16At off).isLt
                rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))]
                exact Nat.eq_of_beq_eq_true hf4
              have hrs2v : (boot0U16At off).extractLsb' 2 5 = 0#5 := by
                apply BitVec.eq_of_toNat_eq; rw [bv_extractLsb'_toNat]
                exact Nat.eq_of_beq_eq_true hrs2
              unfold decode16 expandRvc at hDec16
              cases hL : rvcLegal (boot0U16At off) with
              | false => rw [hL] at hDec16; cases hDec16
              | true =>
                rw [hL] at hDec16
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some, hq2,
                  hf4v, hrs2v,
                  show (2#2 == 0#2) = false from rfl, show (2#2 == 1#2) =
                    false from rfl, show (2#2 == 2#2) = true from rfl,
                  show (4#3 == 0#3) = false from rfl, show (4#3 == 2#3) =
                    false from rfl, show (4#3 == 4#3) = true from rfl,
                  show (0#5 == 0#5) = true from rfl] at hDec16
                split at hDec16
                · split at hDec16
                  · rw [decode32_encI_jalr] at hDec16; injection hDec16 with hi
                    injection hi with ho; subst ho; cases hcl
                  · have hEb : decode32 .RV32 0x00100073#32 = some ⟨.EBREAK⟩ := by decide
                    rw [hEb] at hDec16; injection hDec16 with hi; injection hi with ho; subst ho
                    cases hcl
                · rw [decode32_encI_jalr] at hDec16; injection hDec16 with hi; injection hi with ho
                  subst ho; cases hcl
    exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hNxt2Entry hN2) (hNextMt.symm ▸ hMtvec)
  · exact False.elim hCl
  · -- 16-bit jal (`c.j` / `c.jal`)
    rename_i rd imm
    rcases hCl with ⟨hq1, hf15, hImmJ⟩
    rcases hOp with ⟨hNextPc, hNextMt⟩
    rw [hq1] at hScan
    have hSlow : checkInsn16Slow off (boot0U16At off).toNat (Nat.beq (((e0 + e2 + e4) / 2) % 2) 1) =
      true := by
      rcases hf15 with h1 | h5
      · rw [h1, show Nat.ble 1 4 = true from rfl, show Nat.beq 1 1 = true from rfl] at hScan
        exact hScan
      · rw [h5, show Nat.ble 5 4 = false from rfl] at hScan; exact hScan
    unfold checkInsn16Slow at hSlow
    simp only [natDiv_eq, natMod_eq, natAdd_eq, hq1, show Nat.beq 1 1 = true from rfl] at hSlow
    have hTgt : inBoot0EntryOff ((off + cImmJ32Nat (boot0U16At off).toNat) % 0x100000000) = true :=
      by
      rcases hf15 with h1 | h5
      · rw [h1] at hSlow
        cases hN2 : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 with
        | false => rw [hN2] at hSlow; cases hSlow
        | true => rw [hN2] at hSlow; exact hSlow
      · rw [h5] at hSlow; exact hSlow
    obtain ⟨hTgtLt, _⟩ := inBoot0EntryOff_lt hTgt
    have hImmBv : imm.toBitVec.setWidth 32 = BitVec.ofNat 32 (cImmJ32Nat (boot0U16At off).toNat) :=
      BitVec.eq_of_toNat_eq (by rw [hImmJ, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [← hImmJ]; exact (imm.toBitVec.setWidth 32).isLt)])
    have hPcEq : pc32 s' = BOOT0_START + BitVec.ofNat 32 ((off +
      cImmJ32Nat (boot0U16At off).toNat) % 0x100000000) := by
      rw [hNextPc, hImmBv, hOffDef]
      exact bv32_add_imm_eq_off pc _ hLo (by omega) (by rw [← hOffDef]; exact hTgtLt)
    exact boot0CfgInv_of_entry hPcCanon' (hPcEq.symm ▸ inBoot0EntryPc_of_off hTgt)
      (hNextMt.symm ▸ hMtvec)
  · -- 16-bit jalr (`c.jr` / `c.jalr` -> ret, jtable, vtable, OR unique exit `PC_JUMP_TO_JR`!)
    rename_i rd rs1 imm
    rcases hCl with ⟨hq2, hf4, hrs2, rfl, hRs1Def, hRs1Ne0, hRdDef⟩
    have hOpJalr : op = .JALR rd rs1 (.int64 0) := op_eq_jalr_of_classifyOp hcl
    subst hOpJalr
    rcases hOp with ⟨hNextPc, hNextMt⟩
    rw [hq2, hf4, hrs2] at hScan
    unfold checkInsn16Slow at hScan
    simp only [natDiv_eq, natMod_eq, hq2, show Nat.beq 2 1 = false from rfl] at hScan
    rw [show Nat.beq ((boot0U16At off).toNat / 128 % 32) 0 = false from by
      cases hb : Nat.beq _ 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hRs1Ne0] at hScan
    dsimp only at hScan
    have hAddZ : (s.mach.data.regs.get rs1 + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
        s.mach.data.regs.get rs1 &&& ~~~1#32 := by simp
    rw [hAddZ] at hNextPc
    cases hb12 : Nat.beq (((boot0U16At off).toNat / 4096) % 2) 0 with
    | true =>
      rw [hb12] at hScan; dsimp only at hScan
      have hRdX0 : rd = .x0 := by rw [hRdDef, Nat.eq_of_beq_eq_true hb12]; rfl
      subst hRdX0
      cases hrs1_1 : Nat.beq (((boot0U16At off).toNat / 128) % 32) 1 with
      | true =>
        have hRs1Ra : rs1 = .ra := by rw [hRs1Def, Nat.eq_of_beq_eq_true hrs1_1]; rfl
        subst hRs1Ra
        exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hDisc.1 (hPcDef ▸ hDec))
          (hNextMt.symm ▸ hMtvec)
      | false =>
        rw [hrs1_1] at hScan; dsimp only at hScan
        cases hExit : Nat.beq off 0x6a68 with
        | true =>
          exfalso; exact hNeExit (hPcOfOff 0x6a68 (Nat.eq_of_beq_eq_true hExit))
        | false =>
          rw [hExit] at hScan; dsimp only at hScan
          cases hJt : isJumpTableOff off with
          | true =>
            exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hDisc.2.1 rs1
              (hPcDef ▸ hOffDef ▸ hJt) (hPcDef ▸ hDec)) (hNextMt.symm ▸ hMtvec)
          | false =>
            rw [hJt] at hScan
            exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hDisc.2.2.1 .x0 rs1
              (hPcDef ▸ hOffDef ▸ hScan) (hPcDef ▸ hDec)) (hNextMt.symm ▸ hMtvec)
    | false =>
      rw [hb12] at hScan; dsimp only at hScan
      cases hN2 : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 with
      | false => rw [hN2] at hScan; cases hScan
      | true =>
        rw [hN2] at hScan
        exact boot0CfgInv_of_entry hPcCanon' (hNextPc.symm ▸ hDisc.2.2.1 rd rs1
          (hPcDef ▸ hOffDef ▸ hScan) (hPcDef ▸ hDec)) (hNextMt.symm ▸ hMtvec)
  · -- 16-bit branch (`c.beqz` / `c.bnez`)
    rename_i imm
    rcases hCl with ⟨hq1, hf67, hImmB⟩
    rcases hOp with ⟨hBrCases, hNextMt⟩
    rw [hq1] at hScan
    have hGt4 : Nat.ble ((boot0U16At off).toNat / 8192) 4 = false := by
      rcases hf67 with h6 | h7
      · rw [h6]; rfl
      · rw [h7]; rfl
    rw [hGt4] at hScan; dsimp only at hScan
    unfold checkInsn16Slow at hScan
    simp only [natDiv_eq, natMod_eq, natAdd_eq, hq1, show Nat.beq 1 1 = true from rfl] at hScan
    have hfNe : Nat.beq ((boot0U16At off).toNat / 8192) 5 = false ∧
      Nat.beq ((boot0U16At off).toNat / 8192) 1 = false := by
      rcases hf67 with h6 | h7
      · rw [h6]; exact ⟨rfl, rfl⟩
      · rw [h7]; exact ⟨rfl, rfl⟩
    rw [hfNe.1, hfNe.2] at hScan; dsimp only at hScan
    cases hN2 : Nat.beq (((e0 + e2 + e4) / 2) % 2) 1 with
    | false => rw [hN2] at hScan; cases hScan
    | true =>
      rw [hN2] at hScan
      rcases hBrCases with hFall | hTaken
      · exact boot0CfgInv_of_entry hPcCanon' (hFall.symm ▸ hNxt2Entry (Nat.eq_of_beq_eq_true hN2))
          (hNextMt.symm ▸ hMtvec)
      · obtain ⟨hTgtLt, _⟩ := inBoot0EntryOff_lt hScan
        have hImmBv : imm.toBitVec.setWidth 32 = BitVec.ofNat 32 (cImmB32Nat
          (boot0U16At off).toNat) :=
          BitVec.eq_of_toNat_eq (by rw [hImmB, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by rw [← hImmB]; exact (imm.toBitVec.setWidth 32).isLt)])
        have hPcEq : pc32 s' = BOOT0_START + BitVec.ofNat 32 ((off +
          cImmB32Nat (boot0U16At off).toNat) % 0x100000000) := by
          rw [hTaken, hImmBv, hOffDef]
          exact bv32_add_imm_eq_off pc _ hLo (by omega) (by rw [← hOffDef]; exact hTgtLt)
        exact boot0CfgInv_of_entry hPcCanon' (hPcEq.symm ▸ inBoot0EntryPc_of_off hScan)
          (hNextMt.symm ▸ hMtvec)
  · exact False.elim hCl
  · exact False.elim hCl
  · exact False.elim hOp

/-- **Single-Step Preservation of `Boot0CfgInv` for EVERY Non-Exit PC (`pc ≠ PC_JUMP_TO_JR`):**
Directly over `Kraken.RISCV.MmioByteStep bao1xCfg bao1xBoot0Bytes BOOT0_START`! -/
private theorem boot0CfgInv_step {env : MmioEnv 32} {s s' : MmioState 32}
    (hInv : Boot0CfgInv s)
    (hDisc : Boot0IndirectDiscipline s)
    (hNeExit : pc32 s ≠ PC_JUMP_TO_JR)
    (hStep : Boot0Step env s s') :
    Boot0CfgInv s' := by
  rcases hInv with ⟨hPcCanon, hCodeOrAb, hMtvec, hPipe⟩
  obtain ⟨hPcCanon', hCases⟩ := boot0Step_step_cases hPcCanon hStep
  rcases hCases with ⟨hTrapPc, hTrapMt⟩ | ⟨sz, op, hDec, hOp⟩
  · have hMt' : isBoot0TrapTarget s'.mach.data.csrs.mtvec = true := hTrapMt.symm ▸ hMtvec
    have hTr := hMtvec
    unfold isBoot0TrapTarget at hTr
    rcases (Bool.or_eq_true _ _).mp hTr with hEnt | hAb
    · exact boot0CfgInv_of_entry hPcCanon' (hTrapPc.symm ▸ hEnt) hMt'
    · exact boot0CfgInv_of_abortMasked hPcCanon'
        (hTrapPc.trans (beq_iff_eq.mp hAb)) (hTrapMt.symm ▸ beq_iff_eq.mp hAb)
  · rcases hCodeOrAb with hCodePc | ⟨hAbPc, _⟩
    · have hCodeUnf := hCodePc
      unfold inBoot0CodePc at hCodeUnf
      obtain ⟨hLoB, hCodeOff⟩ := Bool.and_eq_true _ _ |>.mp hCodeUnf
      have hLo : BOOT0_START.toNat ≤ (pc32 s).toNat := Nat.le_of_ble_eq_true hLoB
      obtain ⟨hOffLt, hOffEven⟩ := inBoot0CodeOff_lt hCodeOff
      have hScan := boot0_scan_all_slots ((pc32 s).toNat - BOOT0_START.toNat) hOffLt hOffEven
      rw [hCodeOff] at hScan; simp only [↓reduceIte] at hScan
      by_cases h32 : (rawU32Fast ((pc32 s).toNat - BOOT0_START.toNat) % 128) % 4 = 3
      · exact boot0CfgInv_step_insn32 rfl rfl hPcCanon hMtvec (hPipe hCodePc) hDisc hStep
          hPcCanon' hLo hOffLt hOffEven hScan hDec hOp h32
      · exact boot0CfgInv_step_insn16 rfl rfl hMtvec hDisc hNeExit hPcCanon' hLo hOffLt hOffEven
          hScan hDec hOp h32
    · rw [hAbPc, boot0FetchDecode_abortMasked_none] at hDec
      cases hDec

/-! ## 4. Unconditional No-Trap Entry Preamble (`0x6000_0000 → 0x6000_0450 → Boot0CfgInv`) -/

private theorem pre_pc64_add_int64 (pc : BitVec 32) (i : Int64) :
    (pc64 pc + i).toBitVec.setWidth 32 = pc + i.toBitVec.setWidth 32 := by
  unfold pc64; apply BitVec.eq_of_toNat_eq
  change ((pc.setWidth 64 + i.toBitVec).setWidth 32).toNat = (pc + i.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have hlt := pc.isLt
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
    Nat.add_mod, Nat.mod_eq_of_lt hlt]

private theorem pre_require_access {env : MmioEnv 32}
    {stIn : MachineState 32} {tick uCause : Nat} {log : List (MmioEvent 32)}
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    (hAcc : ∀ sp ok, evalEffectsMmio .M env stIn tick log (acc sp ok) uCause =
      evalEffectsMmio .M env stIn tick log (ok ()) uCause)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio .M env stIn tick log (Kraken.require_access acc addr bytes ok) uCause =
      evalEffectsMmio .M env stIn tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem boot0Step_exec_of_decode_gen (img : ByteArray)
    (hStepB : ∀ pc sz ins d, boot0FetchDecode pc = some (sz, ins) →
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ins .done)
    {env : MmioEnv 32} {s s' : MmioState 32} {pc : BitVec 32} {sz : Nat} {op : Operation}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env s s') :
    ∃ uCause : Nat,
      evalEffectsMmio .M env
        ⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
          pc64 pc⟩
        s.tick s.mmioLog
        (execDecoded bao1xCfg
          ⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
            pc64 pc⟩ sz ⟨op⟩ .done)
        uCause = some (s'.mach, s'.mmioLog) := by
  rcases hStep with ⟨_, hEv⟩
  dsimp only at hEv
  cases hRes : evalEffectsMmio bao1xCfg.priv env
      ⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
        s.mach.pc⟩
      s.tick s.mmioLog
      (stepB bao1xCfg img BOOT0_START
        ⟨{ s.mach.data with csrs := { s.mach.data.csrs with mip := env.extMip s.tick } },
          s.mach.pc⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START s.mach.pc) with
  | none => rw [hRes] at hEv; exact False.elim hEv
  | some pair =>
    rcases pair with ⟨mach', log'⟩
    rw [hRes] at hEv; subst hEv
    rw [hPc, hStepB pc sz ⟨op⟩ _ hDec] at hRes
    exact ⟨_, hRes⟩

private theorem pre_jal {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL .x0 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + imm.toBitVec.setWidth 32 := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Config.ialign,
    Xlen.bits] at hEv
  simp only [pre_pc64_add_int64, hAl, ↓reduceIte] at hEv
  dsimp only [evalEffectsMmio] at hEv
  injection hEv with hp; injection hp with hm _
  have hPc' : s'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) := by rw [← hm]; rfl
  exact ⟨by unfold pc32; rw [hPc', pc32_pc64], by unfold pc32; rw [hPc', pc32_pc64]⟩

private theorem pre_lui {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩))
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    s'.mach.data.regs =
      s.mach.data.regs.set rd (((imm.toBitVec.setWidth 32) <<< 12).signExtend 32) := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Xlen.bits] at hEv
  injection hEv with hp; injection hp with hm _
  have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
    rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
  exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
         by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]⟩

private theorem pre_auipc {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.AUIPC rd (.int64 imm)⟩))
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    s'.mach.data.regs =
      s.mach.data.regs.set rd (pc + (((imm.toBitVec.setWidth 32) <<< 12).signExtend 32)) := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Xlen.bits] at hEv
  injection hEv with hp; injection hp with hm _
  have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
    rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
  exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
         by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]; dsimp only; rw [pc32_pc64]⟩

private theorem pre_add {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADD rd rs1 rs2⟩))
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    s'.mach.data.regs =
      s.mach.data.regs.set rd (s.mach.data.regs.get rs1 + s.mach.data.regs.get rs2) := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Xlen.bits] at hEv
  injection hEv with hp; injection hp with hm _
  have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
    rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
  exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
         by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]⟩

private theorem pre_addi {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADDI rd rs1 (.int64 imm)⟩))
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    s'.mach.data.regs =
      s.mach.data.regs.set rd (s.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Xlen.bits] at hEv
  injection hEv with hp; injection hp with hm _
  have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
    rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
  exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
         by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]⟩

private theorem pre_bltu {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {r1 r2 : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BLTU r1 r2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧
    (pc32 s' = pc + BitVec.ofNat 32 sz ∨ pc32 s' = pc + imm.toBitVec.setWidth 32) ∧
    s'.mach.data.regs = s.mach.data.regs := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Config.ialign, Xlen.bits] at hEv
  split at hEv
  · simp only [pre_pc64_add_int64, hAl, ↓reduceIte] at hEv
    dsimp only [evalEffectsMmio] at hEv; injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) := by rw [← hm]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           Or.inr (by unfold pc32; rw [hPc', pc32_pc64]), by rw [← hm]⟩
  · dsimp only [evalEffectsMmio] at hEv; injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
      rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           Or.inl (by unfold pc32; rw [hPc', pc32_pc64]), by rw [← hm]⟩

private theorem pre_bne {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {r1 r2 : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BNE r1 r2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧
    (pc32 s' = pc + BitVec.ofNat 32 sz ∨ pc32 s' = pc + imm.toBitVec.setWidth 32) ∧
    s'.mach.data.regs = s.mach.data.regs := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Config.ialign, Xlen.bits] at hEv
  split at hEv
  · simp only [pre_pc64_add_int64, hAl, ↓reduceIte] at hEv
    dsimp only [evalEffectsMmio] at hEv; injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) := by rw [← hm]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           Or.inr (by unfold pc32; rw [hPc', pc32_pc64]), by rw [← hm]⟩
  · dsimp only [evalEffectsMmio] at hEv; injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
      rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           Or.inl (by unfold pc32; rw [hPc', pc32_pc64]), by rw [← hm]⟩

private theorem pre_sw {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rs2 breg : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAl : isAligned .W32 (s.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    s'.mach.data.regs = s.mach.data.regs := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.store, MemExpr.eval,
    ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits, Xlen.bits,
    MemWidth.bytes] at hEv
  simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEv
  rw [pre_require_access (acc := Kraken.Effects.require_write_access) (fun _ _ => rfl)] at hEv
  cases hLd : Mem.loadInt s.mach.data.dmem
      (s.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4 with
  | some _ =>
    rw [hLd] at hEv; dsimp only [evalEffectsMmio] at hEv
    injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
      rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]⟩
  | none =>
    rw [hLd] at hEv; dsimp only [evalEffectsMmio] at hEv
    injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
      rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]⟩

private theorem pre_lw {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rd breg : Reg} {imm : Int64}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAl : isAligned .W32 (s.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    ∃ v, s'.mach.data.regs = s.mach.data.regs.set rd v := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.load, MachineData.setReg,
    MemExpr.eval, ConstExpr.interp!, evalEffectsMmio, bao1xCfg, Config.rv32imacM, Config.bits,
    Xlen.bits, MemWidth.bytes] at hEv
  simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEv
  rw [pre_require_access (acc := Kraken.Effects.require_read_access) (fun _ _ => rfl)] at hEv
  cases hLd : Mem.loadInt s.mach.data.dmem
      (s.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4 with
  | some _ =>
    rw [hLd] at hEv; dsimp only [evalEffectsMmio] at hEv
    injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
      rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           by unfold pc32; rw [hPc', pc32_pc64], _, by rw [← hm]⟩
  | none =>
    rw [hLd] at hEv; dsimp only [evalEffectsMmio] at hEv
    injection hEv with hp; injection hp with hm _
    have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
      rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
    exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
           by unfold pc32; rw [hPc', pc32_pc64], _, by rw [← hm]⟩

private theorem pre_csrrw_mtvec {env : MmioEnv 32} {s s' : MmioState 32}
    {pc : BitVec 32} {sz : Nat}
    (hPc : s.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.CSRRW .x0 .t0 0x305#12⟩))
    (hStep : Boot0Step env s s') :
    s'.mach.pc = pc64 (pc32 s') ∧ pc32 s' = pc + BitVec.ofNat 32 sz ∧
    s'.mach.data.csrs.mtvec = s.mach.data.regs.get .t0 := by
  obtain ⟨_, hEv⟩ := boot0Step_exec_of_decode_gen bao1xBoot0Bytes
    (fun _ _ _ d hd => stepB_of_boot0FetchDecode hd d) hPc hDec hStep
  dsimp only [execDecoded, Instr.interp, Operation.interp, MachineData.setReg, evalEffectsMmio,
    bao1xCfg, Config.rv32imacM, Config.priv, Config.hasZicsr, Config.bits, Xlen.bits] at hEv
  have hAcc : csrAccessible .M 0x305#12 true = true := by decide
  rw [hAcc] at hEv; dsimp only [evalEffectsMmio] at hEv
  injection hEv with hp; injection hp with hm _
  have hPc' : s'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) := by
    rw [← hm]; dsimp only; rw [pc32_pc64]; rfl
  exact ⟨by unfold pc32; rw [hPc', pc32_pc64],
         by unfold pc32; rw [hPc', pc32_pc64], by rw [← hm]; rfl⟩

private theorem pre_isAligned32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq; rw [bv_extractLsb'_toNat]; simpa using h

private theorem pre_add4_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    (a + 4#32).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
  have hMod : (a.toNat + 4) % 2 ^ 32 % 4 = (a.toNat + 4) % 4 :=
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32)
  rw [hMod]; omega

/-- Pre-`mtvec` entry invariant on the `27`-instruction `_start` preamble
(`0x6000_0000 → 0x6000_0300 → 0x6000_0400..0x6000_0450`), which executes unconditionally without
ever trapping and installs `mtvec = PC_ABORT` at `0x6000_0450`. -/
private def PreMtvecInv (st : MmioState 32) : Prop :=
  let pc := pc32 st
  st.mach.pc = pc64 pc ∧
  (pc = 0x6000_0000#32 ∨ pc = 0x6000_0300#32 ∨ pc = 0x6000_0400#32 ∨ pc = 0x6000_0404#32 ∨
   (pc = 0x6000_0408#32 ∧ st.mach.data.regs.get .a1 = 0x6100_0000#32) ∨
   ((pc = 0x6000_040a#32 ∨ pc = 0x6000_040c#32 ∨ pc = 0x6000_0410#32 ∨ pc = 0x6000_0412#32) ∧
     (st.mach.data.regs.get .t0).toNat % 4 = 0) ∨
   pc = 0x6000_0416#32 ∨ pc = 0x6000_0418#32 ∨ pc = 0x6000_041a#32 ∨
   ((pc = 0x6000_041e#32 ∨ pc = 0x6000_0422#32 ∨ pc = 0x6000_0426#32 ∨ pc = 0x6000_042a#32 ∨
     pc = 0x6000_042c#32 ∨ pc = 0x6000_0430#32 ∨ pc = 0x6000_0432#32 ∨ pc = 0x6000_0436#32 ∨
     pc = 0x6000_043a#32 ∨ pc = 0x6000_043e#32 ∨ pc = 0x6000_0442#32 ∨ pc = 0x6000_0444#32) ∧
     st.mach.data.regs.get .t0 = 0x4004_2000#32) ∨
   pc = 0x6000_0448#32 ∨
   (pc = 0x6000_044c#32 ∧ st.mach.data.regs.get .t0 = 0x6000_0448#32) ∨
   (pc = 0x6000_0450#32 ∧ st.mach.data.regs.get .t0 = PC_ABORT))

private theorem preMtvecInv_inBoot0Rom {s : MmioState 32} (h : PreMtvecInv s) :
    InBoot0Rom (pc32 s) := by
  rcases h.2 with h0 | h0 | h0 | h0 | ⟨h0, _⟩ | ⟨hSram, _⟩ | h0 | h0 | h0 |
      ⟨hDuart, _⟩ | h0 | ⟨h0, _⟩ | ⟨h0, _⟩
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rcases hSram with h0 | h0 | h0 | h0 <;> (rw [h0]; unfold InBoot0Rom; decide)
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rcases hDuart with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
      (rw [h0]; unfold InBoot0Rom; decide)
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide
  · rw [h0]; unfold InBoot0Rom; decide

private theorem pre_dec (pc : BitVec 32) (sz : Nat) (op : Operation)
    (h1 : BOOT0_START.toNat ≤ pc.toNat) (h2 : pc.toNat - BOOT0_START.toNat < 0x14004)
    (h3 : pc.toNat % 2 = 0) (h4 : boot0FetchDecodeFast pc = some (sz, ⟨op⟩)) :
    boot0FetchDecode pc = some (sz, ⟨op⟩) :=
  boot0FetchDecode_of_fast h1 h2 h3 h4

private theorem pre_reg_t1_t0 (r : RegFile 32) (v : BitVec 32) :
    (r.set .t1 v).get .t0 = r.get .t0 := by cases r; rfl

private theorem pre_reg_t2_t0 (r : RegFile 32) (v : BitVec 32) :
    (r.set .t2 v).get .t0 = r.get .t0 := by cases r; rfl

private theorem pre_reg_t3_t0 (r : RegFile 32) (v : BitVec 32) :
    (r.set .t3 v).get .t0 = r.get .t0 := by cases r; rfl

private theorem pre_reg_t0_same (r : RegFile 32) (v : BitVec 32) :
    (r.set .t0 v).get .t0 = v := by cases r; rfl

private theorem pre_reg_a1_same (r : RegFile 32) (v : BitVec 32) :
    (r.set .a1 v).get .a1 = v := by cases r; rfl

private theorem pre_reg_x0 (r : RegFile 32) : r.get .x0 = 0#32 := rfl

private theorem preMtvecInv_step_duart {env : MmioEnv 32} {s s' : MmioState 32}
    (hCanon : s.mach.pc = pc64 (pc32 s))
    (hDuart : pc32 s = 0x6000_041e#32 ∨ pc32 s = 0x6000_0422#32 ∨
              pc32 s = 0x6000_0426#32 ∨ pc32 s = 0x6000_042a#32 ∨
              pc32 s = 0x6000_042c#32 ∨ pc32 s = 0x6000_0430#32 ∨
              pc32 s = 0x6000_0432#32 ∨ pc32 s = 0x6000_0436#32 ∨
              pc32 s = 0x6000_043a#32 ∨ pc32 s = 0x6000_043e#32 ∨
              pc32 s = 0x6000_0442#32 ∨ pc32 s = 0x6000_0444#32)
    (hT0D : s.mach.data.regs.get .t0 = 0x4004_2000#32)
    (hStep : Boot0Step env s s') :
    PreMtvecInv s' ∨ Boot0CfgInv s' := by
  have mkD : ∀ (hC' : s'.mach.pc = pc64 (pc32 s'))
      (hPc' : pc32 s' = 0x6000_041e#32 ∨ pc32 s' = 0x6000_0422#32 ∨
              pc32 s' = 0x6000_0426#32 ∨ pc32 s' = 0x6000_042a#32 ∨
              pc32 s' = 0x6000_042c#32 ∨ pc32 s' = 0x6000_0430#32 ∨
              pc32 s' = 0x6000_0432#32 ∨ pc32 s' = 0x6000_0436#32 ∨
              pc32 s' = 0x6000_043a#32 ∨ pc32 s' = 0x6000_043e#32 ∨
              pc32 s' = 0x6000_0442#32 ∨ pc32 s' = 0x6000_0444#32)
      (hT0' : s'.mach.data.regs.get .t0 = 0x4004_2000#32),
      PreMtvecInv s' ∨ Boot0CfgInv s' := fun hC' hPc' hT0' =>
    Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hPc', hT0'⟩)))))))))⟩
  rcases hDuart with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · have hd := pre_dec 0x6000_041e#32 4 (.SW .x0 { base := .t0, offset := .int64 4 })
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_sw (h0 ▸ hCanon) hd (by rw [hT0D]; decide) hStep
    exact mkD hC' (Or.inr (Or.inl (by rw [hP']; decide))) (by rw [hR']; exact hT0D)
  · have hd := pre_dec 0x6000_0422#32 4 (.ADDI .t1 .x0 (.int64 34))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inl (by rw [hP']; decide))))
      (by rw [hR', pre_reg_t1_t0]; exact hT0D)
  · have hd := pre_dec 0x6000_0426#32 4 (.SW .t1 { base := .t0, offset := .int64 12 })
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_sw (h0 ▸ hCanon) hd (by rw [hT0D]; decide) hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hP']; decide)))))
      (by rw [hR']; exact hT0D)
  · have hd := pre_dec 0x6000_042a#32 2 (.ADDI .t1 .x0 (.int64 1))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hP']; decide))))))
      (by rw [hR', pre_reg_t1_t0]; exact hT0D)
  · have hd := pre_dec 0x6000_042c#32 4 (.SW .t1 { base := .t0, offset := .int64 4 })
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_sw (h0 ▸ hCanon) hd (by rw [hT0D]; decide) hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hP']; decide)))))))
      (by rw [hR']; exact hT0D)
  · have hd := pre_dec 0x6000_0430#32 2 (.ADDI .t2 .x0 (.int64 4))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by rw [hP']; decide))))))))
      (by rw [hR', pre_reg_t2_t0]; exact hT0D)
  · have hd := pre_dec 0x6000_0432#32 4 (.ADDI .t1 .x0 (.int64 90))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by rw [hP']; decide)))))))))
      (by rw [hR', pre_reg_t1_t0]; exact hT0D)
  · have hd := pre_dec 0x6000_0436#32 4 (.SW .t1 { base := .t0, offset := .int64 0 })
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_sw (h0 ▸ hCanon) hd (by rw [hT0D]; decide) hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by rw [hP']; decide)))))))))) (by rw [hR']; exact hT0D)
  · have hd := pre_dec 0x6000_043a#32 4 (.LW .t3 { base := .t0, offset := .int64 8 })
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', _, hR'⟩ := pre_lw (h0 ▸ hCanon) hd (by rw [hT0D]; decide) hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by rw [hP']; decide)))))))))))
      (by rw [hR', pre_reg_t3_t0]; exact hT0D)
  · have hd := pre_dec 0x6000_043e#32 4 (.BNE .x0 .t3 (.int64 (-4)))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_bne (h0 ▸ hCanon) hd (by decide) hStep
    rcases hP' with hFall | hTkn
    · exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (by rw [hFall]; decide)))))))))))) (by rw [hR']; exact hT0D)
    · exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by rw [hTkn]; decide)))))))))) (by rw [hR']; exact hT0D)
  · have hd := pre_dec 0x6000_0442#32 2 (.ADDI .t2 .t2 (.int64 (-1)))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (by rw [hP']; decide))))))))))))
      (by rw [hR', pre_reg_t2_t0]; exact hT0D)
  · have hd := pre_dec 0x6000_0444#32 4 (.BNE .x0 .t2 (.int64 (-14)))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_bne (h0 ▸ hCanon) hd (by decide) hStep
    rcases hP' with hFall | hTkn
    · exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (by rw [hFall]; decide)))))))))))⟩
    · exact mkD hC' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (by rw [hTkn]; decide))))))))) (by rw [hR']; exact hT0D)

private theorem preMtvecInv_step {env : MmioEnv 32} {s s' : MmioState 32}
    (hPre : PreMtvecInv s) (hStep : Boot0Step env s s') :
    PreMtvecInv s' ∨ Boot0CfgInv s' := by
  rcases hPre with ⟨hCanon, hCases⟩
  rcases hCases with h0 | h0 | h0 | h0 | ⟨h0, hA1⟩ | ⟨hSram, hT0Al⟩ | h0 | h0 | h0 |
      ⟨hDuart, hT0D⟩ | h0 | ⟨h0, hT0⟩ | ⟨h0, hT0⟩
  · -- 0x6000_0000: jal zero, 0x300
    have hd := pre_dec 0x6000_0000#32 4 (.JAL .x0 (.int64 0x300))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP'⟩ := pre_jal (h0 ▸ hCanon) hd (by decide) hStep
    exact Or.inl ⟨hC', Or.inr (Or.inl (by rw [hP']; decide))⟩
  · -- 0x6000_0300: jal zero, 0x100
    have hd := pre_dec 0x6000_0300#32 4 (.JAL .x0 (.int64 0x100))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP'⟩ := pre_jal (h0 ▸ hCanon) hd (by decide) hStep
    exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inl (by rw [hP']; decide)))⟩
  · -- 0x6000_0400: lui a0, 0x61200
    have hd := pre_dec 0x6000_0400#32 4 (.LUI .a0 (.int64 0x61200))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', _⟩ := pre_lui (h0 ▸ hCanon) hd hStep
    exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inl (by rw [hP']; decide))))⟩
  · -- 0x6000_0404: lui a1, 0x61000
    have hd := pre_dec 0x6000_0404#32 4 (.LUI .a1 (.int64 0x61000))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_lui (h0 ▸ hCanon) hd hStep
    refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hP']; decide, ?_⟩))))⟩
    rw [hR', pre_reg_a1_same]; decide
  · -- 0x6000_0408: c.mv t0, a1
    have hd := pre_dec 0x6000_0408#32 2 (.ADD .t0 .x0 .a1)
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_add (h0 ▸ hCanon) hd hStep
    refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨Or.inl (by rw [hP']; decide), ?_⟩)))))⟩
    rw [hR', pre_reg_t0_same, hA1, pre_reg_x0]; decide
  · -- SRAM zero loop: 0x6000_040a..0x6000_0412
    rcases hSram with h0 | h0 | h0 | h0
    · have hd := pre_dec 0x6000_040a#32 2 (.ADD .t2 .x0 .a0)
        (by decide) (by decide) (by decide) rfl
      obtain ⟨hC', hP', hR'⟩ := pre_add (h0 ▸ hCanon) hd hStep
      refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨Or.inr (Or.inl (by rw [hP']; decide)), ?_⟩)))))⟩
      rw [hR', pre_reg_t2_t0]; exact hT0Al
    · have hd := pre_dec 0x6000_040c#32 4 (.SW .x0 { base := .t0, offset := .int64 0 })
        (by decide) (by decide) (by decide) rfl
      have hAl : isAligned .W32
          (s.mach.data.regs.get .t0 + (0 : Int64).toBitVec.setWidth 32) = true := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from by decide, BitVec.add_zero]
        exact pre_isAligned32_of_mod4 hT0Al
      obtain ⟨hC', hP', hR'⟩ := pre_sw (h0 ▸ hCanon) hd hAl hStep
      exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨Or.inr (Or.inr (Or.inl (by rw [hP']; decide))), by rw [hR']; exact hT0Al⟩)))))⟩
    · have hd := pre_dec 0x6000_0410#32 2 (.ADDI .t0 .t0 (.int64 4))
        (by decide) (by decide) (by decide) rfl
      obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
      refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨Or.inr (Or.inr (Or.inr (by rw [hP']; decide))), ?_⟩)))))⟩
      rw [hR', pre_reg_t0_same,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide]
      exact pre_add4_mod4 hT0Al
    · have hd := pre_dec 0x6000_0412#32 4 (.BLTU .t0 .t2 (.int64 (-6)))
        (by decide) (by decide) (by decide) rfl
      obtain ⟨hC', hP', hR'⟩ := pre_bltu (h0 ▸ hCanon) hd (by decide) hStep
      rcases hP' with hFall | hTkn
      · exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by rw [hFall]; decide)))))))⟩
      · exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨Or.inr (Or.inl (by rw [hTkn]; decide)), by rw [hR']; exact hT0Al⟩)))))⟩
  · -- 0x6000_0416: c.mv sp, a0
    have hd := pre_dec 0x6000_0416#32 2 (.ADD .sp .x0 .a0)
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', _⟩ := pre_add (h0 ▸ hCanon) hd hStep
    exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by rw [hP']; decide))))))))⟩
  · -- 0x6000_0418: c.addi sp, -4
    have hd := pre_dec 0x6000_0418#32 2 (.ADDI .sp .sp (.int64 (-4)))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', _⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    exact Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (by rw [hP']; decide)))))))))⟩
  · -- 0x6000_041a: lui t0, 0x40042
    have hd := pre_dec 0x6000_041a#32 4 (.LUI .t0 (.int64 0x40042))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_lui (h0 ▸ hCanon) hd hStep
    refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨Or.inl (by rw [hP']; decide), ?_⟩)))))))))⟩
    rw [hR', pre_reg_t0_same]; decide
  · -- DUART init & `'Z'` probe loop: 0x6000_041e..0x6000_0444 (all with t0 = 0x4004_2000)
    exact preMtvecInv_step_duart hCanon hDuart hT0D hStep
  · -- 0x6000_0448: auipc t0, 0
    have hd := pre_dec 0x6000_0448#32 4 (.AUIPC .t0 (.int64 0))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_auipc (h0 ▸ hCanon) hd hStep
    refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨by rw [hP']; decide, ?_⟩)))))))))))⟩
    rw [hR', pre_reg_t0_same]; decide
  · -- 0x6000_044c: addi t0, t0, 18
    have hd := pre_dec 0x6000_044c#32 4 (.ADDI .t0 .t0 (.int64 18))
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hR'⟩ := pre_addi (h0 ▸ hCanon) hd hStep
    refine Or.inl ⟨hC', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨by rw [hP']; decide, ?_⟩)))))))))))⟩
    rw [hR', pre_reg_t0_same, hT0]; decide
  · -- 0x6000_0450: csrrw zero, mtvec, t0 -> enters `Boot0CfgInv` at 0x6000_0454 (mtvec=PC_ABORT)
    have hd := pre_dec 0x6000_0450#32 4 (.CSRRW .x0 .t0 0x305#12)
      (by decide) (by decide) (by decide) rfl
    obtain ⟨hC', hP', hMt'⟩ := pre_csrrw_mtvec (h0 ▸ hCanon) hd hStep
    have hEnt454 : inBoot0EntryPc (pc32 s') = true := by rw [hP']; decide
    have hMtAb : isBoot0TrapTarget s'.mach.data.csrs.mtvec = true := by
      rw [hMt', hT0]; exact isBoot0TrapTarget_abort
    exact Or.inr (boot0CfgInv_of_entry hC' hEnt454 hMtAb)

/-- **Whole-Binary CFG Non-Escape Theorem (`bao1xBoot0_whole_binary_nonEscape`, `<= std3`):**
For **EVERY** `n`-step `Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START` execution
starting at `PC_ENTRY_TRAMP0` (`0x6000_0000`) and satisfying `Boot0IndirectDiscipline` on visited
states (note `_start` unconditionally installs `mtvec = PC_ABORT` before any trap can occur):
- **EITHER** execution remains strictly inside `InBoot0Rom` (`[0x6000_0000, 0x6001_6c70)`) for all
  `n` steps (never executing a single external instruction),
- **OR** execution exits `bao1x-boot0.img` **EXCLUSIVELY** through the unique exit instruction
  `PC_JUMP_TO_JR = 0x6000_6a68` (`c.jr t0`)! -/
theorem bao1xBoot0_whole_binary_nonEscape {env : MmioEnv 32} {n : Nat} {st0 stEnd : MmioState 32}
    (hPc0 : st0.mach.pc = pc64 PC_ENTRY_TRAMP0)
    (_hMtvec0 : inBoot0EntryPc st0.mach.data.csrs.mtvec = true)
    (hDisc : ∀ m s, Boot0Steps env m st0 s → Boot0IndirectDiscipline s)
    (hSteps : Boot0Steps env n st0 stEnd) :
    InBoot0Rom (pc32 stEnd) ∨
    (∃ k stExit stAfter,
      k < n ∧
      Boot0Steps env k st0 stExit ∧
      pc32 stExit = PC_JUMP_TO_JR ∧
      Boot0Step env stExit stAfter ∧
      Boot0Steps env (n - (k + 1)) stAfter stEnd) := by
  let Inv : MmioState 32 → Prop :=
    fun s => (PreMtvecInv s ∨ Boot0CfgInv s) ∧ ∃ m, Boot0Steps env m st0 s
  have hInvRom : ∀ s, Inv s → InBoot0Rom (pc32 s) := fun s h => by
    rcases h.1 with hPre | hCfg
    · exact preMtvecInv_inBoot0Rom hPre
    · exact boot0CfgInv_inBoot0Rom hCfg
  have hStepClosed : ∀ s s', Inv s → pc32 s ≠ PC_JUMP_TO_JR → Boot0Step env s s' → Inv s' := by
    intro s s' ⟨hInvS, m, hReach⟩ hNe hSt
    refine ⟨?_, m + 1, hReach.trans (.step hSt (.refl (cfg := bao1xCfg) s'))⟩
    rcases hInvS with hPre | hCfg
    · exact preMtvecInv_step hPre hSt
    · exact Or.inr (boot0CfgInv_step hCfg (hDisc m s hReach) hNe hSt)
  have hPc32_0 : pc32 st0 = PC_ENTRY_TRAMP0 := by unfold pc32; rw [hPc0, pc32_pc64]
  have hInv0 : Inv st0 :=
    ⟨Or.inl ⟨by rw [hPc32_0]; exact hPc0, Or.inl hPc32_0⟩,
     0, .refl (cfg := bao1xCfg) st0⟩
  rcases cfgClosed_nonEscape hInvRom hStepClosed hInv0 hSteps with ⟨_, hRom⟩ | ⟨k, sE, sA, hlt,
    hPre, _, hPcE, hSE, hPost⟩
  · exact Or.inl hRom
  · exact Or.inr ⟨k, sE, sA, hlt, hPre, hPcE, hSE, hPost⟩


/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_whole_binary_nonEscape'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_whole_binary_nonEscape

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
