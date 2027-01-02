/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsEnc
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsMem
import LeanQbe.T.Logic.MemLemmas

/-!
# Deterministic `byteStep1` Instruction Rules & Frame Helpers (`JitA64.StepRules`)

Provides:
1. Terminal epilogue predicates `JitAtOk` (at `jitOkIdx = 28`) and `JitAtTrap` (at
   `jitTrapIdx = 34`).
2. Deterministic single-instruction `byteStep1` rules for every AArch64 instruction constructor
   emitted by `JitA64.Lower` (`MOVZ`, `MOVK`, `MOV`, `ADD`/`SUB` imm & reg, `SUBS`, `MUL`, `UDIV`,
   `MSUB`, `AND`/`ORR`/`EOR`, `LSLV`/`LSRV`/`ASRV`, `CSET`, `LDR`/`STR` 8/32/64, `STP`/`LDP` 64,
   `B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `RET`).
3. `JitMemInv` frame-slot & linear-arena read/write helpers plus `sim_fnPrologue`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.AArch64

public section

/-! ## 1. Terminal Epilogue States (`JitAtOk`, `JitAtTrap`) & `Eventually` Chaining -/

/-- Machine state positioned at `L_ok` (`jitOkIdx = 39`) right after `fn0` returns `rc` in `X0`. -/
structure JitAtOk (ctx : JitCtx) (rc : Nat) (mem : List Nat) (ms : MachineState) : Prop where
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (4 * jitOkIdx)
  x0_eq : ms.data.regs.X0 = UInt64.ofNat rc
  mem_len : mem.length = ctx.arenaLen
  x21 : ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase
  sp : ms.data.regs.SP =
    UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
  callee_hi : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
    ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r
  fw_ex : ∃ fw : List (BitVec 64),
    fw.length = jitFrameBufWords ctx.m.maxDepth ∧
    JitMemInv ctx mem fw ms.data.dmem

/-- Machine state positioned at `L_trap` (`jitTrapIdx = 46`) after an SFI guard or `trap` jumps
to the trap epilogue. -/
structure JitAtTrap (ctx : JitCtx) (ms : MachineState) : Prop where
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (4 * jitTrapIdx)
  x21 : ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase
  sp : ms.data.regs.SP =
    UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
  callee_hi : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
    ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r
  mem_ex : ∃ (mem : List Nat) (fw : List (BitVec 64)),
    mem.length = ctx.arenaLen ∧
    fw.length = jitFrameBufWords ctx.m.maxDepth ∧
    JitMemInv ctx mem fw ms.data.dmem

/-- Machine state positioned at `L_oof` (`jitOofIdx = 55`) when runtime fuel `X24` reaches `0`. -/
structure JitAtOof (ctx : JitCtx) (ms : MachineState) : Prop where
  pc_eq : ms.pc = ctx.baseAddr + Int64.ofNat (4 * jitOofIdx)
  x21 : ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase
  sp : ms.data.regs.SP =
    UInt64.ofBitVec (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
  callee_hi : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
    ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r
  mem_ex : ∃ (mem : List Nat) (fw : List (BitVec 64)),
    mem.length = ctx.arenaLen ∧
    fw.length = jitFrameBufWords ctx.m.maxDepth ∧
    JitMemInv ctx mem fw ms.data.dmem

theorem ev_step1 {ctx : JitCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : Eventually (byteStep1 ctx.img ctx.baseAddr) P ms') :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep (fun _ h => h ▸ hrest)

/-! ## 2. Small `BitVec 64` / `Int64` / `Reg64s` Algebraic Helpers -/

theorem int64_ofInt_signed (x : Int64) : Int64.ofInt x.toBitVec.signed = x := by
  apply int64_eq_of_toBitVec_eq
  rw [Int64.toBitVec_ofInt]
  exact BitVec.ofInt_toInt

theorem bv64_ofInt_int64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  change BitVec.ofInt 64 x.toBitVec.toInt = x.toBitVec
  exact BitVec.ofInt_toInt

theorem bv64_ofInt_ofNat_small (n : Nat) :
    BitVec.ofInt 64 (Int64.ofNat n).toInt = BitVec.ofNat 64 n := by
  rw [bv64_ofInt_int64, Int64.toBitVec_ofNat']

theorem bv64_addr_eval (base : BitVec 64) (off : Nat) :
    BitVec.ofInt 64 (base.signed + (Int64.ofNat off).toInt) = base + BitVec.ofNat 64 off := by
  rw [BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt, bv64_ofInt_int64, Int64.toBitVec_ofNat']

theorem bv64_take64 (v : BitVec 64) : v.take 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

theorem bv_zeroExtend_8_32_64 (v : BitVec 8) :
    (v.zeroExtend 32).zeroExtend 64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (((v.setWidth 32).setWidth 64).toNat) = (v.setWidth 64).toNat
  simp only [BitVec.toNat_setWidth]
  have hv := v.isLt
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]

private theorem bv64_take_toNat (v : BitVec 64) (k : Nat) :
    (v.take k).toNat = v.toNat % 2 ^ k := by
  simp [BitVec.take, BitVec.extractLsb']

theorem toBytes4_take32 (v : BitVec 64) :
    Int.toBytes 4 (v.take 32).toInt = Int.toBytes 4 (v.toNat : Int) := by
  rw [toBytes_bv_eq_nat (w := 4) (v.take 32)]
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int))]
  congr 1
  simp only [Int.take, bv64_take_toNat]
  have hp : (2 ^ (8 * 4) : Int) = (2 ^ 32 : Nat) := rfl
  rw [hp, ← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod]

theorem toBytes1_take8 (v : BitVec 64) :
    Int.toBytes 1 ((v.take 32).take 8).toInt = Int.toBytes 1 (v.toNat : Int) := by
  rw [toBytes_bv_eq_nat (w := 1) ((v.take 32).take 8)]
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int))]
  congr 1
  simp only [Int.take]
  have ht : ((v.take 32).take 8).toNat = v.toNat % 2 ^ 8 := by
    have h1 : ((v.take 32).take 8).toNat = (v.take 32).toNat % 2 ^ 8 := by
      simp [BitVec.take, BitVec.extractLsb']
    rw [h1, bv64_take_toNat]
    omega
  rw [ht]
  have hp : (2 ^ (8 * 1) : Int) = (2 ^ 8 : Nat) := rfl
  rw [hp, ← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod]

theorem reg_getXReg_setXReg_eq (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).getXReg r = UInt64.ofBitVec v := by
  cases r <;> rfl

theorem reg_getXReg_setXReg_ne (regs : Reg64s) {r1 r2 : XReg} (hne : r1 ≠ r2) (v : BitVec 64) :
    (regs.setXReg r1 v).getXReg r2 = regs.getXReg r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem reg_sp_setXReg (regs : Reg64s) (r : XReg) (v : BitVec 64) :
    (regs.setXReg r v).SP = regs.SP := by
  cases r <;> rfl

theorem callee_hi_setXReg {regs sEntry : Reg64s} {r : XReg} {v : BitVec 64}
    (hhi : ∀ c ∈ [XReg.X25, .X26, .X27, .X28, .X29], regs.getXReg c = sEntry.getXReg c)
    (hnot : r ∉ [XReg.X25, .X26, .X27, .X28, .X29]) :
    ∀ c ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      (regs.setXReg r v).getXReg c = sEntry.getXReg c := by
  intro c hc
  rw [reg_getXReg_setXReg_ne regs (fun heq => hnot (by subst heq; exact hc)) v]
  exact hhi c hc

/-! ## 3. Core `step_at` & Deterministic Single-Instruction Rules -/

private theorem step_at {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {k : Nat} {ins : Instr} (hget : (lowerMod ctx.m)[k]? = some ins)
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := ⟨fun _ => none⟩
          ins.interp ms.data ⟨ms.pc, ms.pc + Int64.ofNat 4⟩
            (fun data' => .done ⟨data', ms.pc + Int64.ofNat 4⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 ctx.img ctx.baseAddr ms P := by
  have hk : k < (lowerMod ctx.m).length := (List.getElem?_eq_some_iff.mp hget).1
  have heq : (lowerMod ctx.m)[k] = ins := (List.getElem?_eq_some_iff.mp hget).2
  apply byteStep1_at_idx hctx.code_ok hctx.base_align hctx.base_fit hk hpc
  rw [heq]
  exact h

private theorem pc_next (baseAddr : Int64) (k : Nat) :
    baseAddr + Int64.ofNat (4 * k) + Int64.ofNat 4 = baseAddr + Int64.ofNat (4 * (k + 1)) := by
  rw [int64_pc_add4, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem a64_load_all_eq {s : MachineData} {addr : BitVec 64} {w : MemWidth} {z : Int}
    {ret : w.type → MachineData → Effects} {P : MachineState → Prop}
    (hload : Mem.loadInt s.dmem addr w.bytes = some z) :
    (s.load addr w ret).All P ↔ (ret (BitVec.ofInt w.bits z) s).All P := by
  dsimp only [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes]
  rw [Kraken.Effects.All_require_read_access]
  unfold Mem.loadInt at hload
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at hload; cases hload
  | some bs =>
    rw [hb] at hload
    have hz : Int.ofBytes bs = z := Option.some.inj hload
    dsimp only [BitVec.ofBytes]
    rw [hz]

theorem a64_store_all_eq {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {z : Int} {next : MachineData → Effects} {P : MachineState → Prop}
    (hload : Mem.loadInt s.dmem addr w.bytes = some z) :
    (s.store addr v next).All P ↔
      (next { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All P := by
  dsimp only [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes, BitVec.toBytes]
  rw [Int.toBytes_length, Kraken.Effects.All_require_write_access]
  unfold Mem.loadInt at hload
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at hload; cases hload
  | some bs => unfold Mem.storeInt; rfl

theorem step_movz {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd : XReg} {imm16 : Nat}
    {sh : MovShift .W64} (hget : (lowerMod ctx.m)[k]? = some (iMovz rd imm16 sh))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let val := (BitVec.ofInt 64 (Int64.ofNat imm16).toInt &&& 0xFFFF#64) <<< sh.toNat
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rd val }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iMovz, Instr.interp, Kraken.Effects.All, Operation.interp, ConstExpr.interp!,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegWidth.bits]
  rw [hpc, pc_next]

theorem step_movk {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd : XReg} {imm16 : Nat}
    {sh : MovShift .W64} (hget : (lowerMod ctx.m)[k]? = some (iMovk rd imm16 sh))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let oldVal := (ms.data.regs.getXReg rd).toBitVec
    let val := (oldVal &&& ~~~(0xFFFF#64 <<< sh.toNat)) |||
      ((BitVec.ofInt 64 (Int64.ofNat imm16).toInt &&& 0xFFFF#64) <<< sh.toNat)
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rd val }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iMovk, Instr.interp, Kraken.Effects.All, Operation.interp, ConstExpr.interp!,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, hpc, pc_next]

theorem step_movReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iMovReg rd rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rd (ms.data.regs.getXReg rm).toBitVec }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iMovReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hz :
      ((0 : UInt64).toBitVec ||| (ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change 0#64 ||| ((ms.data.regs.getXReg rm).toBitVec <<< 0) = _
    simp
  rw [hz, hpc, pc_next]

theorem step_addImm {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn : XRegOrSp} {n : Nat}
    (hget : (lowerMod ctx.m)[k]? = some (iAddImm rd rn n))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setRegOrSp64 rd (ms.data.regs.getRegOrSp64 rn + BitVec.ofNat 64 n) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iAddImm, imm12, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp,
    ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.getRegOrSp,
    RegOrSp.base, RegWidth.bits]
  rw [bv64_take64, bv64_ofInt_int64, Int64.toBitVec_ofNat', hpc, pc_next]

theorem step_subImm {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn : XRegOrSp} {n : Nat}
    (hget : (lowerMod ctx.m)[k]? = some (iSubImm rd rn n))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setRegOrSp64 rd (ms.data.regs.getRegOrSp64 rn - BitVec.ofNat 64 n) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iSubImm, imm12, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp,
    ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.getRegOrSp,
    RegOrSp.base, RegWidth.bits]
  rw [bv64_take64, bv64_ofInt_int64, Int64.toBitVec_ofNat', hpc, pc_next]

theorem step_addReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iAddReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec + (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iAddReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _
    exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, pc_next]

theorem step_subReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iSubReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec - (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iSubReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _
    exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, pc_next]

theorem step_subsReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat}
    {rd : XRegOrXzr} {rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iSubsReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let v1 := (ms.data.regs.getXReg rn).toBitVec
    let v2 := (ms.data.regs.getXReg rm).toBitVec
    let res := v1 - v2
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        status := StatusFlags.subs res v1 v2
        regs := ms.data.regs.setRegOrZr64 rd res }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iSubsReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp,
    ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _
    exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, pc_next]

theorem step_mulReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iMulReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec * (ms.data.regs.getXReg rm).toBitVec + 0#64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iMulReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, bv64_take64, hpc, pc_next]
  rfl

theorem step_udivReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iUdivReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let v1 := (ms.data.regs.getXReg rn).toBitVec
    let v2 := (ms.data.regs.getXReg rm).toBitVec
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd (if v2 == 0#64 then 0#64 else v1 / v2) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iUdivReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  simp only [bv64_take64, hpc, pc_next]; rfl

theorem step_msubReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm ra : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iMsubReg rd rn rm ra))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg ra).toBitVec -
            (ms.data.regs.getXReg rn).toBitVec * (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iMsubReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, bv64_take64, hpc, pc_next]

theorem step_andReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iAndReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec &&& (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iAndReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _
    exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, pc_next]

theorem step_orrReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iOrrReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec ||| (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iOrrReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _
    exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, pc_next]

theorem step_eorReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iEorReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec ^^^ (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iEorReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _
    exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, pc_next]

theorem step_lslvReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iLslvReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec <<< ((ms.data.regs.getXReg rm).toBitVec.toNat % 64)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iLslvReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, hpc, pc_next]

theorem step_lsrvReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iLsrvReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec.ushiftRight
            ((ms.data.regs.getXReg rm).toBitVec.toNat % 64)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iLsrvReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, hpc, pc_next]

theorem step_asrvReg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerMod ctx.m)[k]? = some (iAsrvReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec.sshiftRight
            ((ms.data.regs.getXReg rm).toBitVec.toNat % 64)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iAsrvReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, hpc, pc_next]

theorem step_cset {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rd : XReg} {invCond : CondCode}
    (hget : (lowerMod ctx.m)[k]? = some (iCset rd invCond))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          (if invCond.interp ms.data.status then 0#64 else 0#64 + 1#64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iCset, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, hpc, pc_next]
  rfl

theorem step_ldr64_reg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerMod ctx.m)[k]? = some (iLdr64 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 8
      = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rt (BitVec.ofInt 64 z) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iLdr64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    ConstExpr.interp!, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [bv64_take64, bv64_addr_eval, a64_load_all_eq (w := .W64) hload]
  dsimp only [Kraken.Effects.All, MemWidth.bits]
  rw [hpc, pc_next]

theorem step_str64_reg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat}
    {rt : XRegOrXzr} {base : XReg} {off : Nat} {z : Int}
    (hget : (lowerMod ctx.m)[k]? = some (iStr64 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 8
      = some z) :
    let addr := (ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off
    let val := ms.data.regs.getRegOrZr64 rt
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 8 val.toInt }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iStr64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr,
    RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, bv64_addr_eval, a64_store_all_eq (w := .W64) hload]
  dsimp only [Kraken.Effects.All, MemWidth.bytes]
  rw [hpc, pc_next]

theorem step_ldr32_reg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerMod ctx.m)[k]? = some (iLdr32 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 4
      = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rt ((BitVec.ofInt 32 z).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iLdr32, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    ConstExpr.interp!, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [bv64_take64, bv64_addr_eval, a64_load_all_eq (w := .W32) hload]
  dsimp only [Kraken.Effects.All, MemWidth.bits]
  rw [hpc, pc_next]

theorem step_str32_reg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerMod ctx.m)[k]? = some (iStr32 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 4
      = some z) :
    let addr := (ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off
    let val := (ms.data.regs.getXReg rt).toBitVec.take 32
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 4 val.toInt }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iStr32, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr, Reg64s.getRegOrZr64,
    RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_addr_eval, a64_store_all_eq (w := .W32) hload]
  dsimp only [Kraken.Effects.All, MemWidth.bytes]
  rw [hpc, pc_next]

theorem step_ldrb_reg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerMod ctx.m)[k]? = some (iLdrb rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 1
      = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rt ((BitVec.ofInt 8 z).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iLdrb, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [bv64_take64, bv64_addr_eval, a64_load_all_eq (w := .W8) hload]
  dsimp only [Kraken.Effects.All, MemWidth.bits]
  rw [bv_zeroExtend_8_32_64, hpc, pc_next]

theorem step_strb_reg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerMod ctx.m)[k]? = some (iStrb rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 1
      = some z) :
    let addr := (ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off
    let val := ((ms.data.regs.getXReg rt).toBitVec.take 32).take 8
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 1 val.toInt }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iStrb, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr, Reg64s.getRegOrZr64,
    RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_addr_eval, a64_store_all_eq (w := .W8) hload]
  dsimp only [Kraken.Effects.All, MemWidth.bytes]
  rw [hpc, pc_next]

private theorem sp_mod16_eq_zero {sp : UInt64} (h : sp.toNat % 16 = 0) :
    (sp.toBitVec % 16#64 != 0#64) = false := by
  rw [bne_eq_false_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
  exact h

theorem step_stp64_sp {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt1 rt2 : XReg} {off : Nat}
    {z1 z2 : Int} (hget : (lowerMod ctx.m)[k]? = some (iStp64 rt1 rt2 .SP off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hsp : ms.data.regs.SP.toNat % 16 = 0)
    (h1 : Mem.loadInt ms.data.dmem (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off) 8 = some z1)
    (h2 : Mem.loadInt
        (Mem.storeInt ms.data.dmem (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off) 8
          (ms.data.regs.getXReg rt1).toBitVec.toInt)
        (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off + 8#64) 8 = some z2) :
    let addr := ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off
    let m1 := Mem.storeInt ms.data.dmem addr 8 (ms.data.regs.getXReg rt1).toBitVec.toInt
    let m2 := Mem.storeInt m1 (addr + 8#64) 8 (ms.data.regs.getXReg rt2).toBitVec.toInt
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := m2 }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iStp64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp,
    Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base,
    RegWidth.bits, RegWidth.bytesv]
  simp only [bv64_take64, sp_mod16_eq_zero hsp, Bool.false_eq_true, ↓reduceIte]
  rw [bv64_addr_eval, a64_store_all_eq (w := .W64) h1]
  dsimp only [MemWidth.bytes]
  rw [a64_store_all_eq (w := .W64) h2]
  dsimp only [Kraken.Effects.All, MemWidth.bytes]
  rw [hpc, pc_next]

theorem step_ldp64_sp {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt1 rt2 : XReg} {off : Nat}
    {z1 z2 : Int} (hget : (lowerMod ctx.m)[k]? = some (iLdp64 rt1 rt2 .SP off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hsp : ms.data.regs.SP.toNat % 16 = 0)
    (h1 : Mem.loadInt ms.data.dmem (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off) 8 = some z1)
    (h2 : Mem.loadInt ms.data.dmem (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off + 8#64) 8 =
      some z2) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := (ms.data.regs.setXReg rt1 (BitVec.ofInt 64 z1)).setXReg rt2 (BitVec.ofInt 64 z2) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iLdp64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp,
    Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits, RegWidth.bytesv,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  simp only [bv64_take64, sp_mod16_eq_zero hsp, Bool.false_eq_true, ↓reduceIte]
  rw [bv64_addr_eval, a64_load_all_eq (w := .W64) h1, a64_load_all_eq (w := .W64) h2]
  dsimp only [Kraken.Effects.All, MemWidth.bits]
  rw [hpc, pc_next]

theorem step_b_relDelta {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat}
    (hget : (lowerMod ctx.m)[k]? = some (iB (relDelta k toIdx)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply step_at hctx hget hpc
  dsimp only [iB, relDelta, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget]
  rw [hpc, int64_pc_relDelta]

theorem step_b_relBytes {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat} {delta : Int}
    (hget : (lowerMod ctx.m)[k]? = some (iB (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply step_at hctx hget hpc
  dsimp only [iB, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget]
  rw [hpc, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem step_bl_relDelta {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat}
    (hget : (lowerMod ctx.m)[k]? = some (iBl (relDelta k toIdx)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg .X30 (ctx.baseAddr + Int64.ofNat (4 * (k + 1))).toBitVec }
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply step_at hctx hget hpc
  dsimp only [iBl, relDelta, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [hpc, pc_next, bv64_ofInt_int64, int64_pc_relDelta]

theorem step_bl_relBytes {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat} {delta : Int}
    (hget : (lowerMod ctx.m)[k]? = some (iBl (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg .X30 (ctx.baseAddr + Int64.ofNat (4 * (k + 1))).toBitVec }
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply step_at hctx hget hpc
  dsimp only [iBl, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [hpc, pc_next, bv64_ofInt_int64, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem step_bcond {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat} {cc : CondCode}
    {delta : Int} (hget : (lowerMod ctx.m)[k]? = some (iBcond cc (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := if cc.interp ms.data.status then ctx.baseAddr + Int64.ofNat (4 * toIdx)
            else ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iBcond, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget]
  cases hc : cc.interp ms.data.status
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]; rw [hpc, pc_next]
  · simp only [↓reduceIte, Kraken.Effects.All]
    rw [hpc, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem step_cbz {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat} {rt : XReg} {delta : Int}
    (hget : (lowerMod ctx.m)[k]? = some (iCbz rt (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := if (ms.data.regs.getXReg rt).toBitVec == 0#64 then
              ctx.baseAddr + Int64.ofNat (4 * toIdx)
            else ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iCbz, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  simp only [bv64_take64]
  cases hc : ((ms.data.regs.getXReg rt).toBitVec == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]; rw [hpc, pc_next]
  · simp only [↓reduceIte, Kraken.Effects.All]
    rw [hpc, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem step_cbnz {ctx : JitCtx} (hctx : JitCtxOk ctx) {k toIdx : Nat} {rt : XReg} {delta : Int}
    (hget : (lowerMod ctx.m)[k]? = some (iCbnz rt (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := if (ms.data.regs.getXReg rt).toBitVec != 0#64 then
              ctx.baseAddr + Int64.ofNat (4 * toIdx)
            else ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply step_at hctx hget hpc
  dsimp only [iCbnz, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  simp only [bv64_take64]
  cases hc : ((ms.data.regs.getXReg rt).toBitVec != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]; rw [hpc, pc_next]
  · simp only [↓reduceIte, Kraken.Effects.All]
    rw [hpc, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem step_ret {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat}
    (hget : (lowerMod ctx.m)[k]? = some iRet)
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := Int64.ofInt ms.data.regs.X30.toBitVec.signed }) := by
  apply step_at hctx hget hpc
  dsimp only [iRet, Instr.interp, Kraken.Effects.All, Operation.interp,
    Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits, Reg64s.getXReg]
  rw [bv64_take64]

/-! ## 4. `JitMemInv` Frame & Linear-Arena Access Helpers -/

theorem frameSlot_addr (frameBase : BitVec 64) (d r : Nat) :
    frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d) + BitVec.ofNat 64 (8 * r) =
      frameBase + BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * d + r)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  dsimp only [jitFrameHdrBytes, jitFrameBytes, jitFrameHdrWords, jitFrameWords]
  omega

theorem jitMemInv_load_frame {ctx : JitCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {idx : Nat}
    (hmem : JitMemInv ctx mem fw dmem) (hi : idx < fw.length) :
    ∃ z, Mem.loadInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 = some z ∧
      BitVec.ofInt 64 z = fw[idx] := by
  have h1 : (array64 ctx.frameBase fw ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
          (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem
    sep_ac hmem
  exact mem_loadInt_array64 hi h1

theorem jitMemInv_store_frame {ctx : JitCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {idx : Nat} (v : BitVec 64)
    (hmem : JitMemInv ctx mem fw dmem) (hi : idx < fw.length) :
    (∃ z, Mem.loadInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 = some z) ∧
      JitMemInv ctx mem (fw.set idx v)
        (Mem.storeInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 v.toInt) := by
  have h1 : (array64 ctx.frameBase fw ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
          (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem
    sep_ac hmem
  obtain ⟨hld, hst⟩ := mem_storeInt_array64 v hi h1
  refine ⟨hld, ?_⟩
  unfold JitMemInv
  sep_ac hst

theorem jitMemInv_load_arena {ctx : JitCtx} (hctx : JitCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {dmem : Mem 64} {addr w : Nat}
    (hmem : JitMemInv ctx mem fw dmem) (hlen : mem.length = ctx.arenaLen)
    (hbd : addr + w ≤ mem.length) :
    Mem.loadInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w =
      some (Int.ofBytes (((memToBytes mem).drop addr).take w)) := by
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
          (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem
    sep_ac hmem
  have hsz : (memToBytes mem).length ≤ 2 ^ 64 := by
    rw [memToBytes_length, hlen]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  exact mem_loadInt_bytes_slice hsz (by rw [memToBytes_length]; exact hbd) h1

theorem jitMemInv_store_arena {ctx : JitCtx} (hctx : JitCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {dmem : Mem 64} {addr w val : Nat} {v : Int}
    (hmem : JitMemInv ctx mem fw dmem) (hlen : mem.length = ctx.arenaLen)
    (hbd : addr + w ≤ mem.length) (hv : Int.toBytes w v = Int.toBytes w (val : Int)) :
    (∃ z, Mem.loadInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w = some z) ∧
      JitMemInv ctx (storeLE mem addr val w) fw
        (Mem.storeInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w v) := by
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound)
          (savedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold JitMemInv at hmem
    sep_ac hmem
  have hsz : (memToBytes mem).length ≤ 2 ^ 64 := by
    rw [memToBytes_length, hlen]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  obtain ⟨hld, hst⟩ := mem_storeInt_bytes_slice v hsz (by rw [memToBytes_length]; exact hbd) h1
  refine ⟨⟨_, hld⟩, ?_⟩
  rw [hv, ← memToBytes_storeLE_eq w mem addr val hbd] at hst
  unfold JitMemInv
  sep_ac hst

/-! ## 5. Function Prologue Simulation (`sim_fnPrologue`) -/

private theorem sim_zero_locals {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {fnIdx : Nat} {fn : FlatFn0} (hf : getFn? ctx.m.fns fnIdx = some fn)
    {d fuel : Nat} (hd : d ≤ ctx.m.maxDepth) (hnr : fn.numRegs ≤ maxRegs)
    {mem : List Nat} :
    ∀ (rem idx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      idx + rem = fn.numRegs →
      fw.length = jitFrameBufWords ctx.m.maxDepth →
      ms.pc = ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + 3)) →
      ms.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * d + idx))) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
      ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
      ms.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) →
      ms.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) →
      ms.data.regs.X24 = UInt64.ofNat fuel →
      ms.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
      (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      JitMemInv ctx mem fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitFrameHdrWords + jitFrameWords * d + idx, fw'[j]? = fw[j]?) ∧
          (∀ r, idx ≤ r → r < fn.numRegs →
            fw'[jitFrameHdrWords + jitFrameWords * d + r]? = some 0#64) ∧
          fw'[jitFrameHdrWords + jitFrameWords * d + jitFrameLrSlot]? =
            fw[jitFrameHdrWords + jitFrameWords * d + jitFrameLrSlot]? ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + jitFnPrologueLen)) ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X20 = UInt64.ofNat ctx.arenaLen ∧
          ms'.data.regs.X21 = UInt64.ofBitVec ctx.frameBase ∧
          ms'.data.regs.X22 = UInt64.ofBitVec
            (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * d)) ∧
          ms'.data.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - d) ∧
          ms'.data.regs.X24 = UInt64.ofNat fuel ∧
          ms'.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) ∧
          (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
            ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          JitMemInv ctx mem fw' ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro idx fw ms hsum hfwLen hpc hx10 hx11 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem
    have h3 : (lowerMod ctx.m)[fnStartIdx ctx.m fnIdx + 3]? = some (iCbz .X11 (relBytes 20)) := by
      rw [lowerMod_fnPrologue_getElem? hf (by decide)]; rfl
    have hstep := step_cbz hctx h3 hpc (toIdx := fnStartIdx ctx.m fnIdx + jitFnPrologueLen)
      (by dsimp only [jitFnPrologueLen]; omega)
    have h0 : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true
      rw [hx11]; rfl
    rw [h0] at hstep; simp only [↓reduceIte] at hstep
    exact ev_step1 hstep (.done _ ⟨fw, hfwLen, fun _ _ => rfl, fun r hr1 hr2 => by omega, rfl,
      rfl, hx19, hx20, hx21, hx22, hx23, hx24, hsp, hhi, hmem⟩)
  | succ rem' ih =>
    intro idx fw ms hsum hfwLen hpc hx10 hx11 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem
    have h3 : (lowerMod ctx.m)[fnStartIdx ctx.m fnIdx + 3]? = some (iCbz .X11 (relBytes 20)) := by
      rw [lowerMod_fnPrologue_getElem? hf (by decide)]; rfl
    have h4 : (lowerMod ctx.m)[fnStartIdx ctx.m fnIdx + 4]? = some (iStr64 .XZR (.reg .X10) 0) := by
      rw [lowerMod_fnPrologue_getElem? hf (by decide)]; rfl
    have h5 : (lowerMod ctx.m)[fnStartIdx ctx.m fnIdx + 5]? =
        some (iAddImm (.reg .X10) (.reg .X10) 8) := by
      rw [lowerMod_fnPrologue_getElem? hf (by decide)]; rfl
    have h6 : (lowerMod ctx.m)[fnStartIdx ctx.m fnIdx + 6]? =
        some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerMod_fnPrologue_getElem? hf (by decide)]; rfl
    have h7 : (lowerMod ctx.m)[fnStartIdx ctx.m fnIdx + 7]? = some (iB (relBytes (-16))) := by
      rw [lowerMod_fnPrologue_getElem? hf (by decide)]; rfl
    -- Step 3: CBZ X11 (not taken, rem' + 1 > 0)
    have hstep3 := step_cbz hctx h3 hpc (toIdx := fnStartIdx ctx.m fnIdx + jitFnPrologueLen)
      (by dsimp only [jitFnPrologueLen]; omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false
      rw [hx11, beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      dsimp only [maxRegs] at hnr
      rw [UInt64.toBitVec_ofNat'] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [hnz] at hstep3; simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine ev_step1 hstep3 ?_
    -- Step 4: STR XZR, [X10, #0]
    let slot := jitFrameHdrWords + jitFrameWords * d + idx
    have hslotLt : slot < fw.length := by
      rw [hfwLen]; unfold jitFrameBufWords
      dsimp only [slot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
      have := Nat.mul_le_mul_left 256 hd
      omega
    obtain ⟨⟨z, hz⟩, hmem1⟩ := jitMemInv_store_frame (idx := slot) 0#64 hmem hslotLt
    have haddr0 : (ms.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
      change ms.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    have hstep4 := step_str64_reg hctx h4
      (ms := { data := ms.data
               pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + 4)) })
      rfl (by rw [haddr0]; exact hz)
    refine ev_step1 hstep4 ?_
    -- Step 5: ADD X10, X10, #8
    let data1 : MachineData := { ms.data with
      dmem := Mem.storeInt ms.data.dmem
        ((ms.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0) 8
        (ms.data.regs.getRegOrZr64 .XZR).toInt }
    have hmem1' : JitMemInv ctx mem (fw.set slot 0#64) data1.dmem := by
      dsimp only [data1]; rw [haddr0]; exact hmem1
    have hstep5 := step_addImm hctx h5
      (ms := { data := data1, pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + 5)) })
      rfl
    refine ev_step1 hstep5 ?_
    -- Step 6: SUB X11, X11, #1
    let data2 : MachineData := { data1 with
      regs := data1.regs.setRegOrSp64 (.reg .X10)
        (data1.regs.getRegOrSp64 (.reg .X10) + BitVec.ofNat 64 8) }
    have hstep6 := step_subImm hctx h6
      (ms := { data := data2, pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + 6)) })
      rfl
    refine ev_step1 hstep6 ?_
    -- Step 7: B -16 (back to fnStartIdx + 3)
    let data3 : MachineData := { data2 with
      regs := data2.regs.setRegOrSp64 (.reg .X11)
        (data2.regs.getRegOrSp64 (.reg .X11) - BitVec.ofNat 64 1) }
    have hstep7 := step_b_relBytes hctx h7
      (ms := { data := data3, pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + 7)) })
      rfl (toIdx := fnStartIdx ctx.m fnIdx + 3) (by omega)
    refine ev_step1 hstep7 ?_
    -- Apply IH for rem' and idx + 1
    have hx10' : data3.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (8 * (jitFrameHdrWords + jitFrameWords * d + (idx + 1)))) := by
      change UInt64.ofBitVec (ms.data.regs.X10.toBitVec + BitVec.ofNat 64 8) = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hx11' : data3.regs.X11 = UInt64.ofNat rem' := by
      change UInt64.ofBitVec (ms.data.regs.X11.toBitVec - BitVec.ofNat 64 1) = UInt64.ofNat rem'
      rw [hx11]
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq
      dsimp only [maxRegs] at hnr
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have h1 : (rem' + 1) % 2 ^ 64 = rem' + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : rem' % 2 ^ 64 = rem' := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      omega
    have hhi' : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        data3.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      apply callee_hi_setXReg (r := .X11) _ (by simp)
      exact callee_hi_setXReg (r := .X10) hhi (by simp)
    have hev := ih (idx + 1) (fw.set slot 0#64)
      { data := data3, pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m fnIdx + 3)) }
      (by omega) (by rw [List.length_set]; exact hfwLen) rfl hx10' hx11' hx19 hx20 hx21 hx22 hx23
      hx24 hsp hhi' hmem1'
    refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
    obtain ⟨fw', hlen', hpre', hzero', hlr', hrest⟩ := h
    refine ⟨fw', hlen', ?_, ?_, ?_, hrest⟩
    · intro j hj
      rw [hpre' j (by omega), List.getElem?_set_ne (by dsimp only [slot]; omega)]
    · intro r hr1 hr2
      by_cases hreq : r = idx
      · subst hreq
        rw [hpre' slot (by dsimp only [slot]; omega), List.getElem?_set_self hslotLt]
      · exact hzero' r (by omega) hr2
    · rw [hlr', List.getElem?_set_ne (by
        dsimp only [slot, jitFrameLrSlot, maxRegs] at *; omega)]

/-- Full 8-instruction function-prologue simulation: saves `X30 = curLr` into `[fp + 2040]` and
zeros local virtual registers `fn.numArgs .. fn.numRegs - 1`, landing at `instrStartIdx m fnIdx 0`
in `JitStateInv`. -/
theorem sim_fnPrologue {ctx : JitCtx} (hctx : JitCtxOk ctx)
    {st : ExecState} {fn : FlatFn0} {fuel : Nat}
    (hguard : GuardInv ctx.m st)
    (hfn : getFn? ctx.m.fns st.fnIdx = some fn)
    (hpc0 : st.pc = 0)
    (hregs : st.regs = (st.regs.take fn.numArgs) ++ List.replicate (fn.numRegs - fn.numArgs) 0)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    {fw : List (BitVec 64)} {curLr : BitVec 64} {ms : MachineState}
    (hfwLen : fw.length = jitFrameBufWords ctx.m.maxDepth)
    (hargs : ∀ r < fn.numArgs,
      fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hcs : CallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length curLr)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * fnStartIdx ctx.m st.fnIdx))
    (hx30 : ms.data.regs.X30 = UInt64.ofBitVec curLr)
    (hx19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase)
    (hx20 : ms.data.regs.X20 = UInt64.ofNat ctx.arenaLen)
    (hx21 : ms.data.regs.X21 = UInt64.ofBitVec ctx.frameBase)
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)))
    (hx23 : ms.data.regs.X23 = UInt64.ofNat st.remDepth)
    (hx24 : ms.data.regs.X24 = UInt64.ofNat fuel)
    (hfuelLt : fuel < u64Mod)
    (hsp : ms.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound))
    (hhi : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r)
    (hmem : JitMemInv ctx st.mem fw ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (JitStateInv ctx st fuel) ms := by
  have ⟨_, hargsLe, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hfn
  have hdLe : st.frames.length ≤ ctx.m.maxDepth := by omega
  have h0 : (lowerMod ctx.m)[fnStartIdx ctx.m st.fnIdx + 0]? =
      some (iStr64 (.reg .X30) (.reg .X22) jitFrameLrOff) := by
    rw [lowerMod_fnPrologue_getElem? hfn (by decide)]; rfl
  have h1 : (lowerMod ctx.m)[fnStartIdx ctx.m st.fnIdx + 1]? =
      some (iAddImm (.reg .X10) (.reg .X22) (8 * fn.numArgs)) := by
    rw [lowerMod_fnPrologue_getElem? hfn (by decide)]; rfl
  have h2 : (lowerMod ctx.m)[fnStartIdx ctx.m st.fnIdx + 2]? =
      some (iMovz .X11 ((fn.numRegs - fn.numArgs) % 65536) .LSL0) := by
    rw [lowerMod_fnPrologue_getElem? hfn (by decide)]; rfl
  -- Step 0: STR X30, [X22, #2040]
  let lrSlot := jitFrameHdrWords + jitFrameWords * st.frames.length + jitFrameLrSlot
  have hlrLt : lrSlot < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords
    dsimp only [lrSlot, jitFrameHdrWords, jitFrameWords, jitFrameLrSlot]
    have := Nat.mul_le_mul_left 256 hdLe; omega
  obtain ⟨⟨z, hz⟩, hmem1⟩ := jitMemInv_store_frame (idx := lrSlot) curLr hmem hlrLt
  have hlrAddr : (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 jitFrameLrOff =
      ctx.frameBase + BitVec.ofNat 64 (8 * lrSlot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * jitFrameLrSlot) = _
    rw [hx22, UInt64.toBitVec_ofBitVec]
    exact frameSlot_addr ctx.frameBase st.frames.length jitFrameLrSlot
  have hstep0 := step_str64_reg hctx (k := fnStartIdx ctx.m st.fnIdx)
    (by simpa using h0) hpc (by rw [hlrAddr]; exact hz)
  refine ev_step1 hstep0 ?_
  let fw1 := fw.set lrSlot curLr
  let data1 : MachineData := { ms.data with
    dmem := Mem.storeInt ms.data.dmem
      ((ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 jitFrameLrOff) 8
      (ms.data.regs.getRegOrZr64 (.reg .X30)).toInt }
  have hmem1' : JitMemInv ctx st.mem fw1 data1.dmem := by
    have hv : (ms.data.regs.getRegOrZr64 (.reg .X30)) = curLr := by
      change ms.data.regs.X30.toBitVec = curLr; rw [hx30, UInt64.toBitVec_ofBitVec]
    dsimp only [data1, fw1]; rw [hlrAddr, hv]; exact hmem1
  -- Step 1: ADD X10, X22, #(8 * fn.numArgs)
  have hstep1 := step_addImm hctx h1
    (ms := { data := data1
             pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m st.fnIdx + 1)) })
    (by rfl)
  refine ev_step1 hstep1 ?_
  let data2 : MachineData := { data1 with
    regs := data1.regs.setRegOrSp64 (.reg .X10)
      (data1.regs.getRegOrSp64 (.reg .X22) + BitVec.ofNat 64 (8 * fn.numArgs)) }
  -- Step 2: MOVZ X11, #(fn.numRegs - fn.numArgs)
  have hstep2 := step_movz hctx h2
    (ms := { data := data2
             pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m st.fnIdx + 2)) })
    rfl
  refine ev_step1 hstep2 ?_
  let val11 :=
    (BitVec.ofInt 64 (Int64.ofNat ((fn.numRegs - fn.numArgs) % 65536)).toInt &&& 0xFFFF#64)
    <<< MovShift.toNat (w := .W64) .LSL0
  let data3 : MachineData := { data2 with regs := data2.regs.setXReg .X11 val11 }
  have hx10 : data3.regs.X10 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64
        (8 * (jitFrameHdrWords + jitFrameWords * st.frames.length + fn.numArgs))) := by
    have h32 : data3.regs.X10 = data2.regs.X10 := rfl
    have h21 : data2.regs.X10 =
        UInt64.ofBitVec (ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * fn.numArgs)) := rfl
    rw [h32, h21, hx22, UInt64.toBitVec_ofBitVec]
    exact congrArg UInt64.ofBitVec (frameSlot_addr ctx.frameBase st.frames.length fn.numArgs)
  have hx11 : data3.regs.X11 = UInt64.ofNat (fn.numRegs - fn.numArgs) := by
    change UInt64.ofBitVec val11 = UInt64.ofNat (fn.numRegs - fn.numArgs)
    dsimp only [val11, MovShift.toNat]
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', BitVec.shiftLeft_zero]
    have hlt65 : fn.numRegs - fn.numArgs < 65536 := by dsimp only [maxRegs] at hnr; omega
    rw [Nat.mod_eq_of_lt hlt65, bv64_ofInt_ofNat_small]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : (fn.numRegs - fn.numArgs) % 2 ^ 64 = fn.numRegs - fn.numArgs :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (0xFFFF : Nat) % 2 ^ 64 = 2 ^ 16 - 1 := by decide
    rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      data3.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    apply callee_hi_setXReg (r := .X11) _ (by simp)
    exact callee_hi_setXReg (r := .X10) hhi (by simp)
  have hx23' : data3.regs.X23 = UInt64.ofNat (ctx.m.maxDepth - st.frames.length) := by
    dsimp only [data3, data2, data1, Reg64s.setRegOrSp64, Reg64s.setXReg]
    rw [hx23, show ctx.m.maxDepth - st.frames.length = st.remDepth by omega]
  have hev := sim_zero_locals hctx hfn hdLe hnr (fn.numRegs - fn.numArgs) fn.numArgs fw1
    { data := data3, pc := ctx.baseAddr + Int64.ofNat (4 * (fnStartIdx ctx.m st.fnIdx + 3)) }
    (by omega) (by simp [fw1, hfwLen]) rfl hx10 hx11 hx19 hx20 hx21 hx22 hx23' hx24 hsp hhi3 hmem1'
  refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
  obtain ⟨fw', hfw'Len, hpre', hzero', hlr', hpc', hx19', hx20', hx21', hx22', hx23'', hx24', hsp',
    hhi', hmem'⟩ := h
  have hpcEq : ms'.pc = ctx.baseAddr + Int64.ofNat (4 * instrStartIdx ctx.m st.fnIdx st.pc) := by
    rw [hpc', hpc0]; unfold instrStartIdx; rw [hfn]; dsimp only
    cases fn.code <;> rfl
  have hx23Final : ms'.data.regs.X23 = UInt64.ofNat st.remDepth := by
    rw [hx23'', show ctx.m.maxDepth - st.frames.length = st.remDepth by omega]
  have hcs' : CallStackRel ctx.m ctx.baseAddr fw' st.frames st.frames.length curLr := by
    refine hcs.mono_hi (fun i hi => ?_)
    rw [hpre' i (by omega)]
    dsimp only [fw1]
    exact List.getElem?_set_ne (by dsimp only [lrSlot, jitFrameLrSlot]; omega)
  have hlrEq : fw'[lrSlot]? = some curLr := by
    rw [hlr']; dsimp only [fw1]; exact List.getElem?_set_self hlrLt
  have hregsLen : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hguard
    rw [hfn] at hfn'; cases hfn'; exact hrl
  refine ⟨hguard, hpcEq, hmemLen, hx19', hx20', hx21', hx22', hx23Final, hx24', hfuelLt,
    hsp', hhi', hdepth, fw', curLr, hfw'Len, ?_, hlrEq, hcs', hmem'⟩
  intro r hr
  by_cases hlt : r < fn.numArgs
  · rw [hpre' _ (by omega)]
    dsimp only [fw1]
    rw [List.getElem?_set_ne (by
      dsimp only [lrSlot, jitFrameLrSlot, maxRegs] at *; omega)]
    exact hargs r hlt
  · rw [hzero' r (by omega) (by omega)]
    have hnth : nthNat st.regs r = 0 := by
      have hge : fn.numArgs ≤ r := by omega
      have htakeLen : (st.regs.take fn.numArgs).length = fn.numArgs := by
        simp [hregsLen]; omega
      have hget : st.regs[r] = 0 := by
        have hr' : r < ((st.regs.take fn.numArgs) ++
            List.replicate (fn.numRegs - fn.numArgs) 0).length := by
          rw [← hregs]; exact hr
        have heq : st.regs[r] =
            ((st.regs.take fn.numArgs) ++ List.replicate (fn.numRegs - fn.numArgs) 0)[r] := by
          congr 1
        rw [heq, List.getElem_append_right (by rw [htakeLen]; exact hge), List.getElem_replicate]
      have hnthEq : ∀ (xs : List Nat) (k : Nat) (hk : k < xs.length), nthNat xs k = xs[k] := by
        intro xs
        induction xs with
        | nil => intro _ hk; simp at hk
        | cons x rest ih =>
          intro k hk
          cases k with
          | zero => rfl
          | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
      rw [hnthEq st.regs r hr]
      exact hget
    rw [hnth]

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
