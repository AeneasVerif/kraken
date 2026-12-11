/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
import LeanQbe.T.OpsLemmas

/-!
# Early-Init SRAM, Step-Wrapper, & CSR-Preservation Kit (`bao1x-boot0.img`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit`)

Strictly `<= std3`, zero-`sorry` single-step atomic wrappers, SRAM memory-layout framing,
MMIO-prefix runners, and CPU IRQ CSR-preservation combinators shared across the
`Boot0` early-initialization verification modules.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

@[expose] public section

/-! ## 1. SRAM Memory Discipline, Single-Step Execution Primitives, and SRAM-Aware Symbolic Executor
-/

theorem bv32_add_ofNat_toNat {a : BitVec 32} {i : Nat} (hNoWrap : a.toNat + i < 2 ^ 32) :
    (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hi : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  rw [hi, Nat.mod_eq_of_lt hNoWrap]

theorem sram_top_lt_pow32 : SRAM_TOP.toNat < 2 ^ 32 := by decide

private theorem sram_disjoint_m0_m1 {addr : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ addr.toNat) (hHi : addr.toNat < SRAM_TOP.toNat) :
    ¬(boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) := by
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hHi4 : addr.extractLsb' 28 4 = 0x6#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]
    change (addr.toNat >>> 28) % 16 = 6
    omega
  unfold boot0Aperture
  rw [hHi4]
  decide

private theorem sram_disjoint_rom {addr : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ addr.toNat) :
    ¬(BOOT0_START.toNat ≤ addr.toNat ∧ addr.toNat < BOOT0_START.toNat + bao1xBoot0Size) := by
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hRom : BOOT0_START.toNat + bao1xBoot0Size = 0x6001_6c70 := by decide
  omega

private theorem mem_loadBytes_of_forall {m : Mem 32} {a : BitVec 32} {n : Nat}
    (hAll : ∀ i < n, ∃ b : UInt8, m.get? (a + BitVec.ofNat 32 i) = some b) :
    ∃ bs : List UInt8, Mem.loadBytes m a n = some bs ∧ bs.length = n := by
  rw [LeanQbe.T.mem_loadBytes_def]
  have hGen : ∀ (xs : List Nat),
      (∀ i ∈ xs, ∃ b : UInt8, m.get? (a + BitVec.ofNat 32 i) = some b) →
      ∃ bs : List UInt8, (xs.map (fun i => m.get? (a + BitVec.ofNat 32 i))).mapM id = some bs ∧
        bs.length = xs.length := by
    intro xs hxs
    induction xs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons x rest ih =>
      obtain ⟨b, hb⟩ := hxs x (List.mem_cons_self ..)
      obtain ⟨bs, hbs, hlen⟩ := ih (fun i hi => hxs i (List.mem_cons_of_mem x hi))
      refine ⟨b :: bs, ?_, by simp [hlen]⟩
      simp only [List.map_cons, List.mapM_cons, id_eq, hb, Option.bind_eq_bind, Option.bind_some]
      rw [hbs]; rfl
  obtain ⟨bs, hbs, hlen⟩ := hGen (List.range n) (fun i hi => hAll i (List.mem_range.mp hi))
  exact ⟨bs, hbs, by simpa using hlen⟩

theorem storeBytes_get?_eq_or {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 32) (k : BitVec 32) :
    (Mem.storeBytes m a bs).get? k =
      if (k - a).toNat < bs.length then bs[(k - a).toNat]? else m.get? k := by
  rw [LeanQbe.T.mem_storeBytes_def]
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      get?_At bs a k hlen, Std.ExtHashMap.get?_eq_getElem?]
  by_cases hlt : (k - a).toNat < bs.length
  · rw [ite_eq_left hlt, List.getElem?_eq_getElem hlt]; rfl
  · rw [ite_eq_right hlt, List.getElem?_eq_none (by omega)]; rfl

theorem storeBytes_get?_outside {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 32) {k : BitVec 32} (hOut : ∀ i < bs.length,
      k ≠ a + BitVec.ofNat 32 i) :
    (Mem.storeBytes m a bs).get? k = m.get? k := by
  rw [storeBytes_get?_eq_or hlen k]
  split
  · rename_i hlt
    exfalso
    have hself : BitVec.ofNat 32 (k - a).toNat = k - a :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - a).isLt)
    have heq : k = a + BitVec.ofNat 32 (k - a).toNat := by
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
    exact hOut (k - a).toNat hlt heq
  · rfl

theorem storeBytes_get?_inside {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 32) {i : Nat} (hi : i < bs.length) :
    (Mem.storeBytes m a bs).get? (a + BitVec.ofNat 32 i) = some bs[i] := by
  rw [storeBytes_get?_eq_or hlen (a + BitVec.ofNat 32 i)]
  have hsub : (a + BitVec.ofNat 32 i - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  rw [hsub, ite_eq_left hi, List.getElem?_eq_getElem hi]

theorem mem_loadBytes_eq_some_of_get? {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hAll : ∀ (i : Nat) (hi : i < bs.length), m.get? (a + BitVec.ofNat 32 i) = some bs[i]) :
    Mem.loadBytes m a bs.length = some bs := by
  rw [LeanQbe.T.mem_loadBytes_def]
  have hAux : ∀ (k : Nat) (hk : k ≤ bs.length),
      ((List.range k).map (fun i => m.get? (a + BitVec.ofNat 32 i))).mapM id = some (bs.take k) :=
        by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [hAll k (by omega)]
      simp only [Option.bind_some, Option.some.injEq]
      exact (List.take_succ_eq_append_getElem (by omega)).symm
  simpa using hAux bs.length (Nat.le_refl _)

/-! ### Single-Step Direct Execution Helpers via `stepB_of_boot0FetchDecode` -/

private theorem require_access_evalMmio' {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    (access : Std.Rco (Kraken.AddressBound w) → (Unit → Effects w) → Effects w)
    {uCause : Nat}
    (hAcc : ∀ span ok, evalEffectsMmio priv env orig tick log (access span ok) uCause =
      evalEffectsMmio priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec w) (ok : Unit → Effects w) :
    evalEffectsMmio priv env orig tick log (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio priv env orig tick log (ok ()) uCause :=
  require_access_evalMmio priv env orig tick log access hAcc addr bytes ok

private theorem csrAccessible_of_tracked {csr : BitVec 12} (h : isTrackedCsr csr = true)
    (isWrite : Bool) : csrAccessible .M csr isWrite = true := by
  unfold isTrackedCsr at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    subst h <;> cases isWrite <;> decide

private theorem pcInImage_of_fetchDecodeFast' {r16 : Nat → BitVec 16} {r32 : Nat → BitVec 32}
    {pc : BitVec 32} {p : Nat × Kraken.RISCV.Instr}
    (hDec : fetchDecodeFast r16 r32 pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) := by
  unfold fetchDecodeFast at hDec
  split at hDec
  · rename_i hCond
    unfold pcInImage
    rw [pc64_toUInt64_toNat, bao1xBoot0Bytes_size]
    have hSz : bao1xBoot0Size = 93296 := rfl
    rw [hSz] at hCond
    exact ⟨by decide, hCond.1, hCond.2.1⟩
  · cases hDec

theorem pc64_add_nat' (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (((pc64 a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (a + BitVec.ofNat 32 sz) := by
  rw [pc32_pc64]; rfl

private theorem pc64_add_int64' (a : BitVec 32) (imm : Int64) :
    (pc64 a + imm).toBitVec.setWidth 32 = a + imm.toBitVec.setWidth 32 := by
  unfold pc64
  apply BitVec.eq_of_toNat_eq
  change ((a.setWidth 64 + imm.toBitVec).setWidth 32).toNat = (a + imm.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 := a.isLt
  have h2 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  rw [Nat.add_mod, Nat.mod_eq_of_lt h1]

/-- Direct single-step execution of a conditional branch (`BEQ`/`BNE`/`BLTU`/`BGEU`). -/
theorem boot0Step_branch {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {op : Operation} {cond : Bool} {tgt : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hBr : match op with
      | .BEQ r1 r2 (.int64 imm)  =>
        cond = (st.mach.data.regs.get r1 == st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | .BNE r1 r2 (.int64 imm)  =>
        cond = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | .BLTU r1 r2 (.int64 imm) =>
        cond = (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | .BGEU r1 r2 (.int64 imm) =>
        cond = !(st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | _ => False)
    (hAl : cond = true → tgt.toNat % 2 = 0) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (if cond then tgt else pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  cases op with
  | BEQ r1 r2 target =>
    cases target with
    | int64 imm =>
      rcases hBr with ⟨hCond, hTgt⟩
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, bao1xCfg]
      rw [← hCond]
      cases hC : cond
      · simp only [Bool.false_eq_true, ↓reduceIte, evalEffectsMmio, pc64_add_nat']
      · simp only [↓reduceIte]
        rw [pc64_add_int64', ← hTgt]
        simp only [hAl hC, ↓reduceIte, evalEffectsMmio, pc64]
    | _ => exact False.elim hBr
  | BNE r1 r2 target =>
    cases target with
    | int64 imm =>
      rcases hBr with ⟨hCond, hTgt⟩
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, bao1xCfg]
      rw [← hCond]
      cases hC : cond
      · simp only [Bool.false_eq_true, ↓reduceIte, evalEffectsMmio, pc64_add_nat']
      · simp only [↓reduceIte]
        rw [pc64_add_int64', ← hTgt]
        simp only [hAl hC, ↓reduceIte, evalEffectsMmio, pc64]
    | _ => exact False.elim hBr
  | BLTU r1 r2 target =>
    cases target with
    | int64 imm =>
      rcases hBr with ⟨hCond, hTgt⟩
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, bao1xCfg]
      rw [← hCond]
      cases hC : cond
      · simp only [Bool.false_eq_true, ↓reduceIte, evalEffectsMmio, pc64_add_nat']
      · simp only [↓reduceIte]
        rw [pc64_add_int64', ← hTgt]
        simp only [hAl hC, ↓reduceIte, evalEffectsMmio, pc64]
    | _ => exact False.elim hBr
  | BGEU r1 r2 target =>
    cases target with
    | int64 imm =>
      rcases hBr with ⟨hCond, hTgt⟩
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, bao1xCfg]
      rw [← hCond]
      cases hC : cond
      · simp only [Bool.false_eq_true, ↓reduceIte, evalEffectsMmio, pc64_add_nat']
      · simp only [↓reduceIte]
        rw [pc64_add_int64', ← hTgt]
        simp only [hAl hC, ↓reduceIte, evalEffectsMmio, pc64]
    | _ => exact False.elim hBr
  | _ => exact False.elim hBr

/-- Direct single-step execution of an aligned 32-bit M0/M1 MMIO `SW`. -/
theorem boot0Step_mmio_sw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := .write addr val 32 :: st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  have hNone := hLayout.1 addr hAp 4 (by decide)
  unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hVal, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl)]
  rw [hNone]
  dsimp only [evalEffectsMmio]
  rw [pc64_add_nat']
  have hsw : val.setWidth 32 = val := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hze : val.zeroExtend 32 = val := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hsw, hze]

/-- Direct single-step execution of an aligned 32-bit SRAM `SW` (no MMIO event emitted, preserves
`Bao1xMmioMemLayout` and `SramMapped`). -/
theorem eiStep_sram_sw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hSram : SramMapped st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hAl : isAligned .W32 addr = true)
    (hSpan : InSramSpan addr 4) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    dmem := Mem.storeInt st.mach.data.dmem addr 4 val.toInt
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  obtain ⟨oldV, hOld⟩ := sram_loadInt_isSome hSram hSpan
  unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hVal, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl)]
  rw [hOld]
  dsimp only [evalEffectsMmio]
  rw [pc64_add_nat']
  have hsw : val.setWidth 32 = val := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hsw]

/-- Direct single-step execution of an aligned 32-bit Boot0 ROM `LW`. -/
theorem boot0Step_rom_lw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLo : BOOT0_START.toNat ≤ addr.toNat)
    (hHi : addr.toNat + 4 ≤ BOOT0_START.toNat + bao1xBoot0Size) :
    let w := boot0U32At (addr.toNat - BOOT0_START.toNat)
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd w
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  let offN := addr.toNat - BOOT0_START.toNat
  have hAddrEq : BOOT0_START + BitVec.ofNat 32 offN = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt := addr.isLt
    have hsub : offN % 2 ^ 32 = offN := Nat.mod_eq_of_lt (by omega)
    rw [hsub, Nat.add_sub_of_le hLo, Nat.mod_eq_of_lt hlt]
  have hLoad : Mem.loadInt st.mach.data.dmem addr 4 = some ((boot0U32At offN).toNat : Int) := by
    rw [← hAddrEq]; exact hLayout.2.2.2 offN (by omega)
  unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
  rw [hLoad]
  dsimp only [evalEffectsMmio, MemWidth.bits]
  have hOf : BitVec.ofInt 32 ((boot0U32At offN).toNat : Int) = boot0U32At offN := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; have := (boot0U32At offN).isLt; omega
  have hSe : (boot0U32At offN).signExtend 32 = boot0U32At offN := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hOf, hSe, pc64_add_nat']

/-- Direct single-step execution of a `LBU` from mapped `dmem` (e.g., SRAM or Boot0 ROM). -/
theorem boot0Step_mem_lbu {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32} {b : UInt8}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LBU rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hLoad : Mem.loadInt st.mach.data.dmem addr 1 = some (b.toNat : Int)) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd (b.toBitVec.zeroExtend 32)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes,
    isAligned]
  simp only [hAddr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
  rw [hLoad]
  dsimp only [evalEffectsMmio, MemWidth.bits]
  have hOf : BitVec.ofInt 8 (b.toNat : Int) = b.toBitVec := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
    have hlt : b.toBitVec.toNat < 2 ^ 8 := b.toBitVec.isLt
    change ((b.toBitVec.toNat : Int) % (2 ^ 8 : Nat)).toNat = b.toBitVec.toNat
    omega
  rw [hOf, pc64_add_nat']

/-- Direct single-step execution of an aligned 32-bit `LW` from mapped `dmem` (e.g. SRAM stack). -/
theorem boot0Step_mem_lw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLoad : Mem.loadInt st.mach.data.dmem addr 4 = some raw) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd (BitVec.ofInt 32 raw)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
  rw [hLoad]
  dsimp only [evalEffectsMmio, MemWidth.bits]
  have hSe : (BitVec.ofInt 32 raw).signExtend 32 = BitVec.ofInt 32 raw := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hSe, pc64_add_nat']

/-- Direct single-step execution of `CSRRS` on any tracked CSR (works for arbitrary initial CSR
values). -/
theorem boot0Step_csrrs {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {csr : BitVec 12}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.CSRRS rd rs1 csr⟩))
    (hTr : isTrackedCsr csr = true) :
    let oldVal := st.mach.data.csrs.read csr
    let csrs' :=
      let cIn := { st.mach.data.csrs with mip := env.extMip st.tick }
      if rs1 == .x0 then cIn else cIn.write csr (oldVal ||| st.mach.data.regs.get rs1)
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd oldVal
                    csrs := csrs' },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  have hMip : ({ st.mach.data.csrs with mip := env.extMip st.tick }).read csr =
    st.mach.data.csrs.read csr := by
    unfold isTrackedCsr at hTr
    simp only [Bool.or_eq_true, beq_iff_eq] at hTr
    rcases hTr with ((((((h | h) | h) | h) | h) | h) | h) | h <;> subst h <;> rfl
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
  rw [csrAccessible_of_tracked hTr]; dsimp only [evalEffectsMmio]
  rw [hMip]
  cases h0 : (rs1 == .x0)
  · simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat']
  · simp only [↓reduceIte, pc64_add_nat']

/-- Direct single-step execution of `CSRRW` on any tracked CSR. -/
theorem boot0Step_csrrw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {csr : BitVec 12}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.CSRRW rd rs1 csr⟩))
    (hTr : isTrackedCsr csr = true) :
    let oldVal := st.mach.data.csrs.read csr
    let cIn := { st.mach.data.csrs with mip := env.extMip st.tick }
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd oldVal
                    csrs := cIn.write csr (st.mach.data.regs.get rs1) },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  have hMip : ({ st.mach.data.csrs with mip := env.extMip st.tick }).read csr =
    st.mach.data.csrs.read csr := by
    unfold isTrackedCsr at hTr
    simp only [Bool.or_eq_true, beq_iff_eq] at hTr
    rcases hTr with ((((((h | h) | h) | h) | h) | h) | h) | h <;> subst h <;> rfl
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
  rw [csrAccessible_of_tracked hTr]; dsimp only [evalEffectsMmio]
  rw [hMip, pc64_add_nat']

/-- Direct single-step execution of `JALR rd, rs1, imm`. -/
theorem boot0Step_jalr {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {tgt : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩))
    (hTgt : (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hAl : tgt.toNat % 2 = 0) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 tgt⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  have hTgtEq : (Int64.ofBitVec (tgt.zeroExtend 64)).toBitVec.setWidth 32 = tgt := pc32_pc64 tgt
  have hLinkEq : (Int64.ofBitVec ((pc + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
      pc + BitVec.ofNat 32 sz := pc32_pc64 _
  simp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
    bao1xCfg, pc32_pc64, hTgt, hTgtEq, hLinkEq, hAl, ↓reduceIte]
  rfl

/-- Direct single-step execution of `ORI rd, rs1, imm`. -/
theorem boot0Step_ori {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ORI rd rs1 (.int64 imm)⟩)) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs :=
                      st.mach.data.regs.set rd
                        (st.mach.data.regs.get rs1 ||| imm.toBitVec.setWidth 32)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat']

/-- Direct single-step execution of `JAL rd, imm`. -/
theorem boot0Step_jal {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} {tgt : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (hTgt : pc + imm.toBitVec.setWidth 32 = tgt)
    (hAl : tgt.toNat % 2 = 0) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 tgt⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget MachineData.setReg
  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat', pc32_pc64, pc64_add_int64', hTgt]
  simp only [hAl, ↓reduceIte, pc64]
  rfl

/-- Direct single-step execution of `SUB rd, rs1, rs2`. -/
theorem boot0Step_sub {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SUB rd rs1 rs2⟩)) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs :=
                      st.mach.data.regs.set rd
                        (st.mach.data.regs.get rs1 - st.mach.data.regs.get rs2)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat']

/-- Direct single-step execution of `LUI rd, imm`. -/
theorem boot0Step_lui {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩)) :
    Boot0Step env st
      { mach := ⟨{ st.mach.data with
                    regs := st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12)
                    csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                 pc64 (pc + BitVec.ofNat 32 sz)⟩
      , mmioLog := st.mmioLog
      , tick := st.tick + 1 } := by
  apply boot0Step_of_eval hPc hDec
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
  have hSe : ((imm.toBitVec.setWidth 32) <<< 12).signExtend 32 =
    (imm.toBitVec.setWidth 32) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hSe, pc64_add_nat']

/-- Helper: `SymRegs.agrees` extraction at a concrete register. -/
theorem symRegs_get_eq {sym : SymBlockState} {st : MmioState 32} {r : Reg} {v : BitVec 32}
    (hMatch : sym.matches st) (hGet : sym.regs.get r = some v) :
    st.mach.data.regs.get r = v :=
  hMatch.2.1 r v hGet

/-- Helper: `SymBlockState.matches` extraction for a tracked CSR. -/
theorem symCsrs_read_eq {sym : SymBlockState} {st : MmioState 32} {csr : BitVec 12} {v : BitVec 32}
    (hMatch : sym.matches st) (hMem : (csr, v) ∈ sym.csrs) :
    st.mach.data.csrs.read csr = v :=
  hMatch.2.2 (csr, v) hMem

private theorem symExecAlu_preserves_dmem (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn mach' : MachineState 32} {tick : Nat}
    {log log' : List (MmioEvent 32)} {uCause : Nat}
    (hA : symExecAlu sz op sym = some sym')
    (hEval : evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log')) :
    mach'.data.dmem = stIn.data.dmem := by
  unfold symExecAlu at hA
  cases op with
  | LUI _ imm | AUIPC _ imm | ADDI _ _ imm | SLTI _ _ imm | SLTIU _ _ imm
  | XORI _ _ imm | ORI _ _ imm | ANDI _ _ imm =>
    cases imm with
    | int64 _ =>
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg] at hEval
      injection hEval with hp; injection hp with hm _; rw [← hm]
    | _ => cases hA
  | JAL _ target =>
    cases target with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget MachineData.setReg
        at hEval
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg,
        Config.rv32imacM] at hEval
      by_cases hAl : ((stIn.pc + imm).toBitVec.setWidth 32).toNat % 2 = 0
      · simp only [hAl, ↓reduceIte, evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
        rw [← hEval.1]
      · simp only [hAl, ↓reduceIte, evalEffectsMmio, mModeTrap, Option.some.injEq,
          Prod.mk.injEq] at hEval
        rw [← hEval.1]
    | _ => cases hA
  | JALR _ rs1 off =>
    cases off with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
        bao1xCfg, Config.rv32imacM] at hEval
      by_cases hAl : ((Int64.ofBitVec (((stIn.data.regs.get rs1 +
        imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32).toNat % 2 = 0
      · simp only [hAl, ↓reduceIte, evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
        rw [← hEval.1]
      · simp only [hAl, ↓reduceIte, evalEffectsMmio, mModeTrap, Option.some.injEq,
          Prod.mk.injEq] at hEval
        rw [← hEval.1]
    | _ => cases hA
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    dsimp only at hA; split at hA
    · rename_i hSh
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg] at hEval
      simp only [decide_eq_true hSh, evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
      rw [← hEval.1]
    · cases hA
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | FENCE _ _ | FENCE_I | CFLUSH_D_L1 | WFI =>
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg] at hEval
    injection hEval with hp; injection hp with hm _; rw [← hm]
  | _ => cases hA

private theorem symExecMem_preserves_dmem (r8 : Nat → UInt8) (r16 : Nat → BitVec 16)
    (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn mach' : MachineState 32} {tick : Nat}
    {log log' : List (MmioEvent 32)} {uCause : Nat}
    (hM0M1 : ∀ addr : BitVec 32, (boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) →
      ∀ wBytes, wBytes > 0 → Mem.loadInt stIn.data.dmem addr wBytes = none)
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hM : symExecMem r8 r16 r32 sz op sym = some sym')
    (hEval : evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log')) :
    mach'.data.dmem = stIn.data.dmem := by
  unfold symExecMem at hM
  cases op with
  | SW _ dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hCond
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
              boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCond).2 with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hM0M1 _ hAp 4 (by decide)
          have hAl : isAligned .W32 (base + imm.toBitVec.setWidth 32) = true :=
            ((Bool.and_eq_true _ _).mp hCond).1
          unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl),
            hNone] at hEval
          simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval; rw [← hEval.1]
        · cases hM
    | _ => cases hM
  | SH _ dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hCond
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
              boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCond).2 with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hM0M1 _ hAp 2 (by decide)
          have hAl : isAligned .W16 (base + imm.toBitVec.setWidth 32) = true :=
            ((Bool.and_eq_true _ _).mp hCond).1
          unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl),
            hNone] at hEval
          simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval; rw [← hEval.1]
        · cases hM
    | _ => cases hM
  | SB _ dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hCond
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
              boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp hCond with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hM0M1 _ hAp 1 (by decide)
          unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes, isAligned] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl),
            hNone] at hEval
          simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval; rw [← hEval.1]
        · cases hM
    | _ => cases hM
  | LW _ src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
        MemExpr.eval at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
        Config.rv32imacM, MemWidth.bytes] at hEval
      cases hAl : isAligned .W32 (stIn.data.regs.get breg + imm.toBitVec.setWidth 32)
      · simp only [hAl, Bool.not_false, ↓reduceIte, evalEffectsMmio, mModeTrap, Option.some.injEq,
          Prod.mk.injEq] at hEval; rw [← hEval.1]
      · simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
        rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
        cases hLd : Mem.loadInt stIn.data.dmem _ 4 <;>
          (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
            Prod.mk.injEq] at hEval; rw [← hEval.1])
    | _ => cases hM
  | LHU _ src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
        MemExpr.eval at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
        Config.rv32imacM, MemWidth.bytes] at hEval
      cases hAl : isAligned .W16 (stIn.data.regs.get breg + imm.toBitVec.setWidth 32)
      · simp only [hAl, Bool.not_false, ↓reduceIte, evalEffectsMmio, mModeTrap, Option.some.injEq,
          Prod.mk.injEq] at hEval; rw [← hEval.1]
      · simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
        rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
        cases hLd : Mem.loadInt stIn.data.dmem _ 2 <;>
          (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
            Prod.mk.injEq] at hEval; rw [← hEval.1])
    | _ => cases hM
  | LBU _ src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
        MemExpr.eval at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
        MemWidth.bytes, isAligned] at hEval
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
      rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
      cases hLd : Mem.loadInt stIn.data.dmem _ 1 <;>
        (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
          Prod.mk.injEq] at hEval; rw [← hEval.1])
    | _ => cases hM
  | _ => cases hM

private theorem symExecCsr_preserves_dmem (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn mach' : MachineState 32} {tick : Nat}
    {log log' : List (MmioEvent 32)} {uCause : Nat}
    (hC : symExecCsr sz op sym = some sym')
    (hEval : evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log')) :
    mach'.data.dmem = stIn.data.dmem := by
  unfold symExecCsr at hC
  cases op with
  | CSRRW _ _ csr | CSRRWI _ _ csr =>
    dsimp only at hC; cases hTr : isTrackedCsr csr with
    | false => simp [hTr] at hC
    | true =>
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM] at hEval
      rw [csrAccessible_of_tracked hTr] at hEval
      dsimp only [evalEffectsMmio] at hEval
      injection hEval with hp; injection hp with hm _; rw [← hm]
  | CSRRS _ _ csr | CSRRC _ _ csr | CSRRSI _ _ csr | CSRRCI _ _ csr =>
    dsimp only at hC; cases hTr : isTrackedCsr csr with
    | false => simp [hTr] at hC
    | true =>
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM] at hEval
      rw [csrAccessible_of_tracked hTr] at hEval
      dsimp only [evalEffectsMmio] at hEval
      split at hEval <;>
        (simp only [Option.some.injEq, Prod.mk.injEq] at hEval; rw [← hEval.1])
  | _ => cases hC

private theorem symExecStep_preserves_dmem_gen (img : ByteArray)
    (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {st st' : MmioState 32}
    (hM0M1 : ∀ addr : BitVec 32, (boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) →
      ∀ wBytes, wBytes > 0 → Mem.loadInt st.mach.data.dmem addr wBytes = none)
    (hMatch : sym.matches st)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 sym.pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 sym.pc⟩ sz ⟨op⟩ .done)
    (hOp : symExecOp r8 r16 r32 sz op sym = some sym')
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st') :
    st'.mach.data.dmem = st.mach.data.dmem := by
  rcases hStep with ⟨_, hEv⟩
  dsimp only at hEv
  rw [hMatch.1] at hEv
  rw [hStepB] at hEv
  cases hEval : evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 sym.pc⟩
      st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 sym.pc⟩
        sz ⟨op⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 sym.pc)) with
  | none => rw [hEval] at hEv; exact False.elim hEv
  | some p =>
    rw [hEval] at hEv
    subst hEv
    dsimp only
    have hEval' : evalEffectsMmio bao1xCfg.priv env
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 sym.pc⟩
        st.tick st.mmioLog
        (execDecoded bao1xCfg
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 sym.pc⟩
          sz ⟨op⟩ .done)
        (unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 sym.pc)) = some (p.1, p.2) := hEval
    unfold symExecOp at hOp
    cases hA : symExecAlu sz op sym with
    | some _ =>
      have hRes := symExecAlu_preserves_dmem env hA hEval'
      exact hRes
    | none =>
      rw [hA] at hOp
      cases hM : symExecMem r8 r16 r32 sz op sym with
      | some _ =>
        have hRes := symExecMem_preserves_dmem r8 r16 r32 env
          (stIn :=
            ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
              pc64 sym.pc⟩)
          hM0M1 hMatch.2.1 hM hEval'
        exact hRes
      | none =>
        rw [hM] at hOp
        have hRes := symExecCsr_preserves_dmem env hOp hEval'
        exact hRes

/-- `symExecSteps` never modifies `dmem` (only ALU/M, jumps, M0/M1 MMIO, ROM loads, CSRs). -/
theorem symExecSteps_preserves_dmem (env : MmioEnv 32) :
    ∀ (n : Nat) {sym sym' : SymBlockState} {st st' : MmioState 32},
      Bao1xMmioMemLayout st.mach.data.dmem →
      (∀ p ∈ sym.csrs, isTrackedCsr p.1 = true) →
      sym.matches st →
      HasOrderedMmio st.mmioLog sym.emitted →
      symExecSteps n sym = some sym' →
      Boot0Steps env n st st' →
      st'.mach.data.dmem = st.mach.data.dmem
  | 0, _, _, _, _, _, _, _, _, _, .refl _ => rfl
  | k + 1, sym, sym', st, st', hLayout, hTr, hMatch, hOrd, hExec,
      @MmioByteSteps.step _ _ _ _ _ _ st1 _ hS1 hRest => by
    unfold symExecSteps at hExec
    cases h1 : symExecStep sym with
    | none => rw [h1] at hExec; cases hExec
    | some sym1 =>
      rw [h1] at hExec
      obtain ⟨hTr1, st1', hStep1, hLayout1, hMatch1, _, hOrd1⟩ :=
        symExecStep_sound env hLayout hTr hMatch hOrd h1
      have hEq := MmioByteStep.deterministic hStep1 hS1
      subst hEq
      have hD1 : st1'.mach.data.dmem = st.mach.data.dmem := by
        unfold symExecStep at h1
        cases hd : boot0FetchDecode sym.pc with
        | none => rw [hd] at h1; cases h1
        | some pair =>
          rcases pair with ⟨sz, ⟨op⟩⟩
          rw [hd] at h1
          exact symExecStep_preserves_dmem_gen bao1xBoot0Bytes boot0ByteAt boot0U16At boot0U32At env
            hLayout.1 hMatch (stepB_of_boot0FetchDecode hd) h1 hS1
      exact (symExecSteps_preserves_dmem env k hLayout1 hTr1 hMatch1 hOrd1 hExec hRest).trans hD1

/-- Run `symExecSteps n sym` via a decidable projection `obs : SymBlockState → α`, avoiding
equality comparison on `SymRegs` function values! -/
theorem symRun {α : Type} (env : MmioEnv 32)
    (n : Nat) (sym : SymBlockState) (obs : SymBlockState → α) (expected : α)
    {st : MmioState 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hCheck : (symExecSteps n sym).map obs = some expected) :
    ∃ sym' st',
      symExecSteps n sym = some sym' ∧
      obs sym' = expected ∧
      Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  cases hEq : symExecSteps n sym with
  | none => rw [hEq] at hCheck; cases hCheck
  | some sym' =>
    rw [hEq] at hCheck
    have hObs : obs sym' = expected := Option.some.inj hCheck
    obtain ⟨_, st', hSteps, hL', hM', hExt', hOrd'⟩ :=
      symExecSteps_sound env n hLayout hTr hMatch hOrd hEq
    have hDmem := symExecSteps_preserves_dmem env n hLayout hTr hMatch hOrd hEq hSteps
    exact ⟨sym', st', rfl, hObs, hSteps, hL', hDmem, hM', hExt', hOrd'⟩

/-- Convenience wrapper of `symRun` starting from `SymRegs.empty` at `startPc`. -/
theorem symRun_empty {α : Type} (env : MmioEnv 32)
    (n : Nat) (startPc : BitVec 32) (obs : SymBlockState → α) (expected : α)
    {st : MmioState 32}
    (hPc : st.mach.pc = pc64 startPc)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hCheck : (symExecSteps n { pc := startPc, regs := SymRegs.empty }).map obs = some expected) :
    ∃ sym' st',
      obs sym' = expected ∧
      Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  obtain ⟨sym', st', _, hObs, hSteps, hL', hD', hM', hExt', hOrd'⟩ :=
    symRun env n { pc := startPc, regs := SymRegs.empty } obs expected hLayout
      (fun _ h => by cases h) ⟨hPc, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hCheck
  exact ⟨sym', st', hObs, hSteps, hL', hD', hM', hExt', hOrd'⟩

/-- Fast register read-after-write at the same non-zero register (O(1) proof via
`SymRegs.set_agrees`). -/
theorem regFile_get_set_eq (rf : RegFile 32) (r : Reg) (hr : r ≠ .x0) (v : BitVec 32) :
    (rf.set r v).get r = v := by
  have h :=
    SymRegs.set_agrees (SymRegs.empty_agrees rf) r v (some v) (fun _ h => (Option.some.inj h).symm)
  exact h r v (by unfold SymRegs.get SymRegs.set; simp [hr])

/-- Fast register read-after-write at distinct registers (O(1) proof via `SymRegs.set_agrees`). -/
theorem regFile_get_set_ne (rf : RegFile 32) (r1 r2 : Reg) (hne : r1 ≠ r2) (v : BitVec 32) :
    (rf.set r1 v).get r2 = rf.get r2 := by
  by_cases h2 : r2 = .x0
  · subst h2
    have h := SymRegs.set_agrees (SymRegs.empty_agrees rf) r1 v none (fun _ h => by cases h)
    exact h .x0 0#32 rfl
  · let sr : SymRegs := fun r => if r = r2 then some (rf.get r2) else none
    have hA : sr.agrees rf := by
      intro r x hx
      unfold SymRegs.get sr at hx
      by_cases h0 : r = .x0
      · subst h0; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx; rfl
      · simp only [h0, ↓reduceIte] at hx
        by_cases hr : r = r2
        · subst hr; simp only [↓reduceIte, Option.some.injEq] at hx; exact hx
        · simp only [hr, ↓reduceIte] at hx; cases hx
    have h := SymRegs.set_agrees hA r1 v none (fun _ h => by cases h)
    exact h r2 (rf.get r2) (by
      unfold SymRegs.get SymRegs.set sr
      by_cases h1 : r1 = .x0
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm hne])

/-! ### Atomic Existential Step Wrappers (keep intermediate states atomic — zero nested record
blowup!) -/

theorem boot0Step_addi_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_addi hPc hDec, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_lui_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_lui hPc hDec, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_andi_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ANDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get rs1 &&& imm.toBitVec.setWidth 32) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_andi hPc hDec, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_ori_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ORI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get rs1 ||| imm.toBitVec.setWidth 32) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_ori hPc hDec, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_sub_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SUB rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get rs1 - st.mach.data.regs.get rs2) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_sub hPc hDec, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_jal_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} {tgt : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (hTgt : pc + imm.toBitVec.setWidth 32 = tgt)
    (hAl : tgt.toNat % 2 = 0) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 tgt ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_jal hPc hDec hTgt hAl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_jalr_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {tgt : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩))
    (hTgt : (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hAl : tgt.toNat % 2 = 0) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 tgt ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_jalr hPc hDec hTgt hAl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_branch_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {op : Operation} {cond : Bool} {tgt : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hBr : match op with
      | .BEQ r1 r2 (.int64 imm)  =>
        cond = (st.mach.data.regs.get r1 == st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | .BNE r1 r2 (.int64 imm)  =>
        cond = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | .BLTU r1 r2 (.int64 imm) =>
        cond = (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | .BGEU r1 r2 (.int64 imm) =>
        cond = !(st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) ∧
        tgt = pc + imm.toBitVec.setWidth 32
      | _ => False)
    (hAl : cond = true → tgt.toNat % 2 = 0) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (if cond then tgt else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_branch hPc hDec hBr hAl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_mmio_sw_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = .write addr val 32 :: st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_mmio_sw hLayout hPc hDec hAddr hVal hAl hAp, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_mmio_lw_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    let rv := env.mmioRead st.tick addr 32
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd rv ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = .read addr rv 32 :: st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_mmio_lw hLayout hPc hDec hAddr hAl hAp, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_sram_sw_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hSram : SramMapped st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hAl : isAligned .W32 addr = true)
    (hSpan : InSramSpan addr 4) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = Mem.storeInt st.mach.data.dmem addr 4 val.toInt ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, eiStep_sram_sw hSram hPc hDec hAddr hVal hAl hSpan, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_rom_lw_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLo : BOOT0_START.toNat ≤ addr.toNat)
    (hHi : addr.toNat + 4 ≤ BOOT0_START.toNat + bao1xBoot0Size) :
    let w := boot0U32At (addr.toNat - BOOT0_START.toNat)
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd w ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_rom_lw hLayout hPc hDec hAddr hAl hLo hHi, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_mem_lbu_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32} {b : UInt8}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LBU rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hLoad : Mem.loadInt st.mach.data.dmem addr 1 = some (b.toNat : Int)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (b.toBitVec.zeroExtend 32) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_mem_lbu hPc hDec hAddr hLoad, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_mem_lw_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd breg : Reg} {imm : Int64} {addr : BitVec 32} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLoad : Mem.loadInt st.mach.data.dmem addr 4 = some raw) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (BitVec.ofInt 32 raw) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_mem_lw hPc hDec hAddr hAl hLoad, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_csrrs_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {csr : BitVec 12}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.CSRRS rd rs1 csr⟩))
    (hTr : isTrackedCsr csr = true) :
    let oldVal := st.mach.data.csrs.read csr
    let csrs' :=
      let cIn := { st.mach.data.csrs with mip := env.extMip st.tick }
      if rs1 == .x0 then cIn else cIn.write csr (oldVal ||| st.mach.data.regs.get rs1)
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd oldVal ∧
      st'.mach.data.csrs = csrs' ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_csrrs hPc hDec hTr, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boot0Step_csrrw_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {csr : BitVec 12}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.CSRRW rd rs1 csr⟩))
    (hTr : isTrackedCsr csr = true) :
    let oldVal := st.mach.data.csrs.read csr
    let cIn := { st.mach.data.csrs with mip := env.extMip st.tick }
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd oldVal ∧
      st'.mach.data.csrs = cIn.write csr (st.mach.data.regs.get rs1) ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 :=
  ⟨_, boot0Step_csrrw hPc hDec hTr, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ### MMIO-Log Prefix Soundness & Framing Combinators -/

/-- Run `symExecSteps n sym` (with `sym.emitted = []`) and obtain the exact NEW prefix `pfx`
such that `st'.mmioLog = pfx ++ st.mmioLog` AND `HasOrderedMmio pfx sym'.emitted`! -/
theorem symRun_pfx {α : Type} (env : MmioEnv 32)
    (n : Nat) (sym : SymBlockState) (obs : SymBlockState → α) (expected : α)
    {st : MmioState 32}
    (hEm0 : sym.emitted = [])
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st)
    (hCheck : (symExecSteps n sym).map obs = some expected) :
    ∃ sym' st' pfx,
      symExecSteps n sym = some sym' ∧
      obs sym' = expected ∧
      Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      sym'.matches st' ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx sym'.emitted := by
  cases hEq : symExecSteps n sym with
  | none => rw [hEq] at hCheck; cases hCheck
  | some sym' =>
    rw [hEq] at hCheck
    have hObs : obs sym' = expected := Option.some.inj hCheck
    let stEmpty : MmioState 32 := { st with mmioLog := [] }
    have hME : sym.matches stEmpty := hMatch
    have hOrdE : HasOrderedMmio stEmpty.mmioLog sym.emitted := by rw [hEm0]; trivial
    obtain ⟨_, stE', hStepsE, hLE', hME', _, hOrdE'⟩ :=
      symExecSteps_sound env n (st := stEmpty) hLayout hTr hME hOrdE hEq
    have hDmemE :=
      symExecSteps_preserves_dmem env n (st := stEmpty) hLayout hTr hME hOrdE hEq hStepsE
    have hStepsApp := mmioByteSteps_append_log (cfg := bao1xCfg) st.mmioLog hStepsE
    have hStEq : ({ stEmpty with mmioLog := stEmpty.mmioLog ++ st.mmioLog } : MmioState 32) = st :=
      by
      cases st; rfl
    rw [hStEq] at hStepsApp
    let st' : MmioState 32 := { stE' with mmioLog := stE'.mmioLog ++ st.mmioLog }
    exact ⟨sym', st', stE'.mmioLog, rfl, hObs, hStepsApp, hLE', hDmemE, hME', rfl, hOrdE'⟩


/-! ### CPU IRQ CSR Preservation (`IrqCsrsEq`, `symNoCsrSteps`) -/

/-- Predicate that `csrs2` agrees with `csrs1` on all interrupt-control CSRs (`mstatus`, `mie`,
`mim`). -/
def IrqCsrsEq (c1 c2 : CsrFile 32) : Prop :=
  c2.mstatus = c1.mstatus ∧ c2.mie = c1.mie ∧ c2.mim = c1.mim

theorem IrqCsrsEq.refl (c : CsrFile 32) : IrqCsrsEq c c := ⟨rfl, rfl, rfl⟩
theorem IrqCsrsEq.trans {a b c : CsrFile 32} (h1 : IrqCsrsEq a b) (h2 : IrqCsrsEq b c) : IrqCsrsEq a
  c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Check whether `n` steps of `symExecSteps` execute only non-CSR instructions
(ALU/M/jumps/MMIO/ROM). -/
def symNoCsrStep (sym : SymBlockState) : Bool :=
  match boot0FetchDecode sym.pc with
  | none => false
  | some (sz, ⟨op⟩) =>
    (symExecAlu sz op sym).isSome || (symExecMem boot0ByteAt boot0U16At boot0U32At sz op sym).isSome

def symNoCsrSteps : Nat → SymBlockState → Bool
  | 0, _ => true
  | n + 1, sym =>
    symNoCsrStep sym &&
    match symExecStep sym with
    | none => false
    | some sym' => symNoCsrSteps n sym'

private theorem symExecAlu_preserves_irqCsrs (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn mach' : MachineState 32} {tick : Nat}
    {log log' : List (MmioEvent 32)} {uCause : Nat}
    (hPc : stIn.pc = pc64 sym.pc)
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hA : symExecAlu sz op sym = some sym')
    (hEval : evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log')) :
    IrqCsrsEq stIn.data.csrs mach'.data.csrs := by
  unfold symExecAlu at hA
  cases op with
  | LUI _ imm | AUIPC _ imm | ADDI _ _ imm | SLTI _ _ imm | SLTIU _ _ imm
  | XORI _ _ imm | ORI _ _ imm | ANDI _ _ imm =>
    cases imm with
    | int64 _ =>
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg] at hEval
      injection hEval with hp; injection hp with hm _; rw [← hm]; exact IrqCsrsEq.refl _
    | _ => cases hA
  | JAL _ target =>
    cases target with
    | int64 imm =>
      dsimp only at hA; split at hA
      · rename_i hAl
        unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          MachineData.setReg at hEval
        dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg] at hEval
        rw [hPc, pc64_add_int64'] at hEval
        simp only [hAl, ↓reduceIte, evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
        rw [← hEval.1]; exact IrqCsrsEq.refl _
      · cases hA
    | _ => cases hA
  | JALR _ rs1 off =>
    cases off with
    | int64 imm =>
      dsimp only at hA
      cases hBase : sym.regs.get rs1 with
      | none => rw [hBase] at hA; cases hA
      | some base =>
        rw [hBase] at hA; dsimp only at hA; split at hA
        · rename_i hAl
          have hRs1 : stIn.data.regs.get rs1 = base := hRegs rs1 base hBase
          have hTgtEq :
              (Int64.ofBitVec (((base + imm.toBitVec.setWidth 32) &&&
                ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
                (base + imm.toBitVec.setWidth 32) &&& ~~~1#32 :=
            pc32_pc64 ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32)
          unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
            bao1xCfg] at hEval
          rw [hRs1] at hEval
          simp only [hTgtEq, hAl, ↓reduceIte, evalEffectsMmio, Option.some.injEq,
            Prod.mk.injEq] at hEval
          rw [← hEval.1]; exact IrqCsrsEq.refl _
        · cases hA
    | _ => cases hA
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    dsimp only at hA; split at hA
    · rename_i hSh
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg] at hEval
      simp only [decide_eq_true hSh, evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
      rw [← hEval.1]; exact IrqCsrsEq.refl _
    · cases hA
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | FENCE _ _ | FENCE_I | CFLUSH_D_L1 | WFI =>
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg at hEval
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg] at hEval
    injection hEval with hp; injection hp with hm _; rw [← hm]; exact IrqCsrsEq.refl _
  | _ => cases hA

private theorem symExecMem_preserves_irqCsrs (r8 : Nat → UInt8) (r16 : Nat → BitVec 16)
    (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn mach' : MachineState 32} {tick : Nat}
    {log log' : List (MmioEvent 32)} {uCause : Nat}
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hM : symExecMem r8 r16 r32 sz op sym = some sym')
    (hEval : evalEffectsMmio bao1xCfg.priv env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log')) :
    IrqCsrsEq stIn.data.csrs mach'.data.csrs := by
  unfold symExecMem at hM
  cases op with
  | SW _ dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hCond
          have hAl : isAligned .W32 (base + imm.toBitVec.setWidth 32) = true :=
            ((Bool.and_eq_true _ _).mp hCond).1
          unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl)] at hEval
          cases hLd : Mem.loadInt stIn.data.dmem (base + imm.toBitVec.setWidth 32) 4 <;>
            (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
              Prod.mk.injEq] at hEval;
             rw [← hEval.1]; exact IrqCsrsEq.refl _)
        · cases hM
    | _ => cases hM
  | SH _ dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hCond
          have hAl : isAligned .W16 (base + imm.toBitVec.setWidth 32) = true :=
            ((Bool.and_eq_true _ _).mp hCond).1
          unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl)] at hEval
          cases hLd : Mem.loadInt stIn.data.dmem (base + imm.toBitVec.setWidth 32) 2 <;>
            (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
              Prod.mk.injEq] at hEval;
             rw [← hEval.1]; exact IrqCsrsEq.refl _)
        · cases hM
    | _ => cases hM
  | SB _ dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
        MemWidth.bytes, isAligned] at hEval
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
      rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl)] at hEval
      cases hLd : Mem.loadInt stIn.data.dmem _ 1 <;>
        (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval;
         rw [← hEval.1]; exact IrqCsrsEq.refl _)
    | _ => cases hM
  | LW _ src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hAl
          unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
            MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
          cases hLd : Mem.loadInt stIn.data.dmem (base + imm.toBitVec.setWidth 32) 4 <;>
            (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
              Prod.mk.injEq] at hEval;
             rw [← hEval.1]; exact IrqCsrsEq.refl _)
        · cases hM
    | _ => cases hM
  | LHU _ src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hM
      cases hB : sym.regs.get breg with
      | none => rw [hB] at hM; cases hM
      | some base =>
        rw [hB] at hM; dsimp only at hM; split at hM
        · rename_i hAl
          unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
            MemExpr.eval at hEval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes] at hEval
          rw [hRegs breg base hB] at hEval
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
          rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
          cases hLd : Mem.loadInt stIn.data.dmem (base + imm.toBitVec.setWidth 32) 2 <;>
            (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq,
              Prod.mk.injEq] at hEval;
             rw [← hEval.1]; exact IrqCsrsEq.refl _)
        · cases hM
    | _ => cases hM
  | LBU _ src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
        MemExpr.eval at hEval
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
        MemWidth.bytes, isAligned] at hEval
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEval
      rw [require_access_evalMmio' _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at hEval
      cases hLd : Mem.loadInt stIn.data.dmem _ 1 <;>
        (rw [hLd] at hEval; simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval;
         rw [← hEval.1]; exact IrqCsrsEq.refl _)
    | _ => cases hM
  | _ => cases hM

private theorem symExecStep_preserves_irqCsrs_gen (img : ByteArray)
    (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation} {sym : SymBlockState} {st st' : MmioState 32}
    (hMatch : sym.matches st)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 sym.pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 sym.pc⟩ sz ⟨op⟩ .done)
    (hNoCsr : (symExecAlu sz op sym).isSome || (symExecMem r8 r16 r32 sz op sym).isSome = true)
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st') :
    IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs := by
  rcases hStep with ⟨_, hEv⟩
  dsimp only at hEv; rw [hMatch.1, hStepB] at hEv
  cases hEval : evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 sym.pc⟩
      st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 sym.pc⟩
        sz ⟨op⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 sym.pc)) with
  | none => rw [hEval] at hEv; exact False.elim hEv
  | some p =>
    rw [hEval] at hEv; subst hEv; dsimp only
    have hEval' : evalEffectsMmio bao1xCfg.priv env
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 sym.pc⟩
        st.tick st.mmioLog
        (execDecoded bao1xCfg
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 sym.pc⟩
          sz ⟨op⟩ .done)
        (unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 sym.pc)) = some (p.1, p.2) := hEval
    rcases (Bool.or_eq_true _ _).mp hNoCsr with hA | hM
    · cases hA' : symExecAlu sz op sym with
      | none => rw [hA'] at hA; cases hA
      | some _ =>
        have hRes := symExecAlu_preserves_irqCsrs env
          (stIn :=
            ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
              pc64 sym.pc⟩)
          rfl hMatch.2.1 hA' hEval'
        exact hRes
    · cases hM' : symExecMem r8 r16 r32 sz op sym with
      | none => rw [hM'] at hM; cases hM
      | some _ =>
        have hRes := symExecMem_preserves_irqCsrs r8 r16 r32 env
          (stIn :=
            ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
              pc64 sym.pc⟩)
          hMatch.2.1 hM' hEval'
        exact hRes

/-- Any `symExecSteps` block with `symNoCsrSteps n sym = true` preserves `mstatus`, `mie`, and
`mim`! -/
theorem symExecSteps_preserves_irqCsrs (env : MmioEnv 32) :
    ∀ (n : Nat) {sym sym' : SymBlockState} {st st' : MmioState 32},
      Bao1xMmioMemLayout st.mach.data.dmem →
      (∀ p ∈ sym.csrs, isTrackedCsr p.1 = true) →
      sym.matches st →
      HasOrderedMmio st.mmioLog sym.emitted →
      symExecSteps n sym = some sym' →
      symNoCsrSteps n sym = true →
      Boot0Steps env n st st' →
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs
  | 0, _, _, _, _, _, _, _, _, _, _, .refl _ => IrqCsrsEq.refl _
  | k + 1, sym, sym', st, st', hLayout, hTr, hMatch, hOrd, hExec, hNoCsr,
      @MmioByteSteps.step _ _ _ _ _ _ st1 _ hS1 hRest => by
    unfold symExecSteps at hExec
    unfold symNoCsrSteps at hNoCsr
    have hNC := (Bool.and_eq_true _ _).mp hNoCsr
    cases h1 : symExecStep sym with
    | none => rw [h1] at hExec; cases hExec
    | some sym1 =>
      rw [h1] at hExec
      have hRestNC : symNoCsrSteps k sym1 = true := by
        have h2 := hNC.2; rw [h1] at h2; exact h2
      obtain ⟨hTr1, st1', hStep1, hLayout1, hMatch1, _, hOrd1⟩ :=
        symExecStep_sound env hLayout hTr hMatch hOrd h1
      have hEq := MmioByteStep.deterministic hStep1 hS1; subst hEq
      have hCsr1 : IrqCsrsEq st.mach.data.csrs st1'.mach.data.csrs := by
        have hN1 := hNC.1; unfold symNoCsrStep at hN1
        cases hd : boot0FetchDecode sym.pc with
        | none => rw [hd] at hN1; cases hN1
        | some pair =>
          rcases pair with ⟨sz, ⟨op⟩⟩
          rw [hd] at hN1
          exact symExecStep_preserves_irqCsrs_gen bao1xBoot0Bytes boot0ByteAt boot0U16At boot0U32At
            env hMatch (stepB_of_boot0FetchDecode hd) hN1 hS1
      exact hCsr1.trans
        (symExecSteps_preserves_irqCsrs env k hLayout1 hTr1 hMatch1 hOrd1 hExec hRestNC hRest)


/-- Helper: `SymRegs.agrees` preservation when adding a concrete known register value. -/
theorem symRegs_set_agrees_same {sr : SymRegs} {rf : RegFile 32} (r : Reg) (v : BitVec 32)
    (hA : sr.agrees rf) (hrv : rf.get r = v) :
    (sr.set r (some v)).agrees rf := by
  intro r' x hx
  by_cases h0 : r' = .x0
  · subst h0; unfold SymRegs.get at hx; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
    rfl
  · by_cases he : r' = r
    · subst he; unfold SymRegs.get SymRegs.set at hx; simp only [h0, ↓reduceIte] at hx
      injection hx with hxv; exact hrv.trans hxv
    · unfold SymRegs.get SymRegs.set at hx
      by_cases hr0 : r = .x0
      · simp only [hr0, ↓reduceIte, h0] at hx; exact hA r' x (by unfold SymRegs.get; simp [h0, hx])
      · simp only [hr0, ↓reduceIte, h0, he] at hx
        exact hA r' x (by unfold SymRegs.get; simp [h0, hx])


theorem bv32_or_and_self (x m : BitVec 32) : (x ||| m) &&& m = m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases m.getLsbD i <;> simp


/-- Direct single-step execution of a byte SRAM `SB` (preserves `Bao1xMmioMemLayout` and
`SramMapped`). -/
theorem boot0Step_sram_sb_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hSram : SramMapped st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SB rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hSpan : InSramSpan addr 1) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = Mem.storeInt st.mach.data.dmem addr 1 (val.setWidth 8).toInt ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 := by
  obtain ⟨oldV, hOld⟩ := sram_loadInt_isSome hSram hSpan
  refine ⟨{ mach := ⟨{ st.mach.data with
                        dmem := Mem.storeInt st.mach.data.dmem addr 1 (val.setWidth 8).toInt
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                     pc64 (pc + BitVec.ofNat 32 sz)⟩
          , mmioLog := st.mmioLog
          , tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes,
    isAligned]
  simp only [hAddr, hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio' _ _ _ _ _ .require_write_access (fun _ _ => rfl), hOld]
  dsimp only [evalEffectsMmio]; rw [pc64_add_nat']


/-- Atomic existential wrapper for single-step `ADD` (used by `init_hash` loop verification). -/
theorem boot0Step_add_ex {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg}
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADD rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd
        (st.mach.data.regs.get rs1 + st.mach.data.regs.get rs2) ∧
      st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick } ∧
      st'.mmioLog = st.mmioLog ∧
      st'.tick = st.tick + 1 := by
  refine ⟨{ mach := ⟨{ st.mach.data with
                        regs := st.mach.data.regs.set rd
                          (st.mach.data.regs.get rs1 + st.mach.data.regs.get rs2)
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                     pc64 (pc + BitVec.ofNat 32 sz)⟩
          , mmioLog := st.mmioLog
          , tick := st.tick + 1 }, boot0Step_of_eval hPc hDec ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat']

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
