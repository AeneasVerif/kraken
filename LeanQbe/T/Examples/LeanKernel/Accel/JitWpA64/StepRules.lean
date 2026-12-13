/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.ProofsEnc
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.StepRules
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode-V AArch64 Deterministic `byteStep1` Rules & Prologue (`JitWpA64.StepRules`)

Compact zero-SFI, zero-fuel single-instruction `byteStep1` rules, `WpMemInv` frame/arena access
helpers, and `sim_wpFnPrologue` (no `B.cond`, no `CBNZ`, no `X20`/`X21`/`X23`/`X24`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64

public section

/-! ## 1. `Eventually` Chaining & Untouched Callee-Saved Helper -/

abbrev wpUntouchedRegs : List XReg :=
  [.X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

theorem wp_ev_step1 {ctx : WpCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : Eventually (byteStep1 ctx.img ctx.baseAddr) P ms') :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep (fun _ h => h ▸ hrest)

theorem wp_ev_trans {ctx : WpCtx} {P Q : MachineState → Prop} {ms : MachineState}
    (h1 : Eventually (byteStep1 ctx.img ctx.baseAddr) P ms)
    (h2 : ∀ ms', P ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) Q ms') :
    Eventually (byteStep1 ctx.img ctx.baseAddr) Q ms := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s R hs _ ih => exact .step s R hs (fun s' hr => ih s' hr)

theorem untouched_setXReg {regs sEntry : Reg64s} {r : XReg} {v : BitVec 64}
    (hu : ∀ c ∈ wpUntouchedRegs, regs.getXReg c = sEntry.getXReg c)
    (hnot : r ∉ wpUntouchedRegs) :
    ∀ c ∈ wpUntouchedRegs, (regs.setXReg r v).getXReg c = sEntry.getXReg c := by
  intro c hc
  rw [reg_getXReg_setXReg_ne regs (fun heq => hnot (by subst heq; exact hc)) v]
  exact hu c hc

/-! ## 2. Core `wp_step_at` & Single-Instruction `byteStep1` Rules -/

private theorem wp_step_at {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {k : Nat} {ins : Instr} (hget : (lowerWpMod ctx.m)[k]? = some ins)
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := ⟨fun _ => none⟩
          ins.interp ms.data ⟨ms.pc, ms.pc + Int64.ofNat 4⟩
            (fun data' => .done ⟨data', ms.pc + Int64.ofNat 4⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 ctx.img ctx.baseAddr ms P := by
  have hk : k < (lowerWpMod ctx.m).length := (List.getElem?_eq_some_iff.mp hget).1
  have heq : (lowerWpMod ctx.m)[k] = ins := (List.getElem?_eq_some_iff.mp hget).2
  apply wpByteStep1_at_idx hctx.code_ok hctx.base_align hctx.base_fit hk hpc
  rw [heq]; exact h

private theorem wp_pc_next (baseAddr : Int64) (k : Nat) :
    baseAddr + Int64.ofNat (4 * k) + Int64.ofNat 4 = baseAddr + Int64.ofNat (4 * (k + 1)) := by
  rw [int64_pc_add4, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem wp_step_movz {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd : XReg} {imm16 : Nat}
    {sh : MovShift .W64} (hget : (lowerWpMod ctx.m)[k]? = some (iMovz rd imm16 sh))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let val := (BitVec.ofInt 64 (Int64.ofNat imm16).toInt &&& 0xFFFF#64) <<< sh.toNat
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rd val }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iMovz, Instr.interp, Kraken.Effects.All, Operation.interp, ConstExpr.interp!,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegWidth.bits]
  rw [hpc, wp_pc_next]

theorem wp_step_movk {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd : XReg} {imm16 : Nat}
    {sh : MovShift .W64} (hget : (lowerWpMod ctx.m)[k]? = some (iMovk rd imm16 sh))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let oldVal := (ms.data.regs.getXReg rd).toBitVec
    let val := (oldVal &&& ~~~(0xFFFF#64 <<< sh.toNat)) |||
      ((BitVec.ofInt 64 (Int64.ofNat imm16).toInt &&& 0xFFFF#64) <<< sh.toNat)
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rd val }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iMovk, Instr.interp, Kraken.Effects.All, Operation.interp, ConstExpr.interp!,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, hpc, wp_pc_next]

theorem wp_step_movReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iMovReg rd rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rd (ms.data.regs.getXReg rm).toBitVec }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iMovReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hz :
      ((0 : UInt64).toBitVec |||
        (ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change 0#64 ||| ((ms.data.regs.getXReg rm).toBitVec <<< 0) = _; simp
  rw [hz, hpc, wp_pc_next]

theorem wp_step_addImm {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn : XRegOrSp} {n : Nat}
    (hget : (lowerWpMod ctx.m)[k]? = some (iAddImm rd rn n))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setRegOrSp64 rd (ms.data.regs.getRegOrSp64 rn + BitVec.ofNat 64 n) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iAddImm, imm12, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp,
    Reg64s.getRegOrSp, RegOrSp.base, RegWidth.bits]
  rw [bv64_take64, bv64_ofInt_int64, Int64.toBitVec_ofNat', hpc, wp_pc_next]

theorem wp_step_subImm {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn : XRegOrSp} {n : Nat}
    (hget : (lowerWpMod ctx.m)[k]? = some (iSubImm rd rn n))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setRegOrSp64 rd (ms.data.regs.getRegOrSp64 rn - BitVec.ofNat 64 n) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iSubImm, imm12, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp,
    Reg64s.getRegOrSp, RegOrSp.base, RegWidth.bits]
  rw [bv64_take64, bv64_ofInt_int64, Int64.toBitVec_ofNat', hpc, wp_pc_next]

theorem wp_step_addReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iAddReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec + (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iAddReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _; exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, wp_pc_next]

theorem wp_step_subReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iSubReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec - (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iSubReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _; exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, wp_pc_next]

theorem wp_step_subsReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat}
    {rd : XRegOrXzr} {rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iSubsReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let v1 := (ms.data.regs.getXReg rn).toBitVec
    let v2 := (ms.data.regs.getXReg rm).toBitVec
    let res := v1 - v2
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        status := StatusFlags.subs res v1 v2
        regs := ms.data.regs.setRegOrZr64 rd res }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iSubsReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp,
    ShiftRegExpr.interp, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _; exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, wp_pc_next]

theorem wp_step_mulReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iMulReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec * (ms.data.regs.getXReg rm).toBitVec + 0#64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iMulReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, bv64_take64, hpc, wp_pc_next]; rfl

theorem wp_step_udivReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iUdivReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    let v1 := (ms.data.regs.getXReg rn).toBitVec
    let v2 := (ms.data.regs.getXReg rm).toBitVec
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd (if v2 == 0#64 then 0#64 else v1 / v2) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iUdivReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  simp only [bv64_take64, hpc, wp_pc_next]; rfl

theorem wp_step_msubReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm ra : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iMsubReg rd rn rm ra))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg ra).toBitVec -
            (ms.data.regs.getXReg rn).toBitVec * (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iMsubReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, bv64_take64, hpc, wp_pc_next]

theorem wp_step_andReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iAndReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec &&& (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iAndReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _; exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, wp_pc_next]

theorem wp_step_orrReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iOrrReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec ||| (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iOrrReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _; exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, wp_pc_next]

theorem wp_step_eorReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iEorReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec ^^^ (ms.data.regs.getXReg rm).toBitVec) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iEorReg, sh0, Instr.interp, Kraken.Effects.All, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64]
  have hsh0 : ((ms.data.regs.getXReg rm).toBitVec <<< (0 : Int64).toInt.toNat) =
      (ms.data.regs.getXReg rm).toBitVec := by
    change (ms.data.regs.getXReg rm).toBitVec <<< 0 = _; exact BitVec.shiftLeft_zero _
  rw [hsh0, hpc, wp_pc_next]

theorem wp_step_lslvReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iLslvReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec <<< ((ms.data.regs.getXReg rm).toBitVec.toNat % 64)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iLslvReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, hpc, wp_pc_next]

theorem wp_step_lsrvReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iLsrvReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec.ushiftRight
            ((ms.data.regs.getXReg rm).toBitVec.toNat % 64)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iLsrvReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, hpc, wp_pc_next]

theorem wp_step_asrvReg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd rn rm : XReg}
    (hget : (lowerWpMod ctx.m)[k]? = some (iAsrvReg rd rn rm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          ((ms.data.regs.getXReg rn).toBitVec.sshiftRight
            ((ms.data.regs.getXReg rm).toBitVec.toNat % 64)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iAsrvReg, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, bv64_take64, hpc, wp_pc_next]

theorem wp_step_cset {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rd : XReg} {invCond : CondCode}
    (hget : (lowerWpMod ctx.m)[k]? = some (iCset rd invCond))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rd
          (if invCond.interp ms.data.status then 0#64 else 0#64 + 1#64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iCset, Instr.interp, Kraken.Effects.All, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  rw [bv64_take64, hpc, wp_pc_next]; rfl

theorem wp_step_ldr64_reg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iLdr64 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 8
      = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rt (BitVec.ofInt 64 z) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iLdr64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    ConstExpr.interp!, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits,
    MemWidth.bytes, MachineData.load, MachineData.setRegOrZr, Reg64s.setRegOrZr,
    Reg64s.setRegOrZr64]
  rw [Kraken.Effects.All_require_read_access, bv64_take64, bv64_addr_eval, hload]
  dsimp only [Kraken.Effects.All]; rw [hpc, wp_pc_next]

theorem wp_step_str64_reg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat}
    {rt : XRegOrXzr} {base : XReg} {off : Nat} {z : Int}
    (hget : (lowerWpMod ctx.m)[k]? = some (iStr64 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 8
      = some z) :
    let addr := (ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off
    let val := ms.data.regs.getRegOrZr64 rt
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 8 val.toInt }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iStr64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr,
    RegOrZr.base, RegWidth.bits, MemWidth.bytes, MachineData.store]
  rw [Kraken.Effects.All_require_write_access, bv64_take64, bv64_take64, bv64_addr_eval, hload]
  dsimp only [Kraken.Effects.All]; rw [hpc, wp_pc_next]

theorem wp_step_ldr32_reg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iLdr32 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 4
      = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rt ((BitVec.ofInt 32 z).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iLdr32, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    ConstExpr.interp!, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits,
    MemWidth.bytes, MachineData.load, MachineData.setRegOrZr, Reg64s.setRegOrZr,
    Reg64s.setRegOrZr64]
  rw [Kraken.Effects.All_require_read_access, bv64_take64, bv64_addr_eval, hload]
  dsimp only [Kraken.Effects.All]; rw [hpc, wp_pc_next]

theorem wp_step_str32_reg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iStr32 rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 4
      = some z) :
    let addr := (ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off
    let val := (ms.data.regs.getXReg rt).toBitVec.take 32
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 4 val.toInt }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iStr32, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr, Reg64s.getRegOrZr64,
    RegOrZr.base, RegWidth.bits, MemWidth.bytes, MachineData.store]
  rw [Kraken.Effects.All_require_write_access, bv64_take64, bv64_addr_eval, hload]
  dsimp only [Kraken.Effects.All]; rw [hpc, wp_pc_next]

theorem wp_step_ldrb_reg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iLdrb rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 1
      = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg rt ((BitVec.ofInt 8 z).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iLdrb, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits, MemWidth.bytes,
    MachineData.load, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [Kraken.Effects.All_require_read_access, bv64_take64, bv64_addr_eval, hload]
  dsimp only [Kraken.Effects.All]; rw [bv_zeroExtend_8_32_64, hpc, wp_pc_next]

theorem wp_step_strb_reg {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt base : XReg} {off : Nat}
    {z : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iStrb rt (.reg base) off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hload : Mem.loadInt ms.data.dmem ((ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off) 1
      = some z) :
    let addr := (ms.data.regs.getXReg base).toBitVec + BitVec.ofNat 64 off
    let val := ((ms.data.regs.getXReg rt).toBitVec.take 32).take 8
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 1 val.toInt }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iStrb, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr, Reg64s.getRegOrZr64,
    RegOrZr.base, RegWidth.bits, MemWidth.bytes, MachineData.store]
  rw [Kraken.Effects.All_require_write_access, bv64_take64, bv64_addr_eval, hload]
  dsimp only [Kraken.Effects.All]; rw [hpc, wp_pc_next]

private theorem wp_sp_mod16 {sp : UInt64} (h : sp.toNat % 16 = 0) :
    (sp.toBitVec % 16#64 != 0#64) = false := by
  rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]; exact h

theorem wp_step_stp64_sp {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt1 rt2 : XReg} {off : Nat}
    {z1 z2 : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iStp64 rt1 rt2 .SP off))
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
  apply wp_step_at hctx hget hpc
  dsimp only [iStp64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp,
    Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base,
    RegWidth.bits, RegWidth.bytesv, MemWidth.bytes, MachineData.store]
  simp only [bv64_take64, wp_sp_mod16 hsp, Bool.false_eq_true, ↓reduceIte]
  rw [Kraken.Effects.All_require_write_access, bv64_addr_eval, h1]; dsimp only [Kraken.Effects.All]
  rw [Kraken.Effects.All_require_write_access, h2]; dsimp only [Kraken.Effects.All]
  rw [hpc, wp_pc_next]

theorem wp_step_ldp64_sp {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat} {rt1 rt2 : XReg} {off : Nat}
    {z1 z2 : Int} (hget : (lowerWpMod ctx.m)[k]? = some (iLdp64 rt1 rt2 .SP off))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hsp : ms.data.regs.SP.toNat % 16 = 0)
    (h1 : Mem.loadInt ms.data.dmem (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off) 8 = some z1)
    (h2 : Mem.loadInt ms.data.dmem (ms.data.regs.SP.toBitVec + BitVec.ofNat 64 off + 8#64) 8 =
      some z2) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := (ms.data.regs.setXReg rt1 (BitVec.ofInt 64 z1)).setXReg rt2 (BitVec.ofInt 64 z2) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iLdp64, addrOff, Instr.interp, Kraken.Effects.All, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp,
    Reg64s.getRegOrSp64, RegOrSp.base, RegWidth.bits, RegWidth.bytesv, MemWidth.bytes,
    MachineData.load, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  simp only [bv64_take64, wp_sp_mod16 hsp, Bool.false_eq_true, ↓reduceIte]
  rw [Kraken.Effects.All_require_read_access, bv64_addr_eval, h1]; dsimp only [Kraken.Effects.All]
  rw [Kraken.Effects.All_require_read_access, h2]; dsimp only [Kraken.Effects.All]
  rw [hpc, wp_pc_next]

theorem wp_step_b_relDelta {ctx : WpCtx} (hctx : WpCtxOk ctx) {k toIdx : Nat}
    (hget : (lowerWpMod ctx.m)[k]? = some (iB (relDelta k toIdx)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iB, relDelta, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget]
  rw [hpc, int64_pc_relDelta]

theorem wp_step_b_relBytes {ctx : WpCtx} (hctx : WpCtxOk ctx) {k toIdx : Nat} {delta : Int}
    (hget : (lowerWpMod ctx.m)[k]? = some (iB (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iB, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget]
  rw [hpc, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem wp_step_bl_relDelta {ctx : WpCtx} (hctx : WpCtxOk ctx) {k toIdx : Nat}
    (hget : (lowerWpMod ctx.m)[k]? = some (iBl (relDelta k toIdx)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg .X30 (ctx.baseAddr + Int64.ofNat (4 * (k + 1))).toBitVec }
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iBl, relDelta, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [hpc, wp_pc_next, bv64_ofInt_int64, int64_pc_relDelta]

theorem wp_step_bl_relBytes {ctx : WpCtx} (hctx : WpCtxOk ctx) {k toIdx : Nat} {delta : Int}
    (hget : (lowerWpMod ctx.m)[k]? = some (iBl (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.setXReg .X30 (ctx.baseAddr + Int64.ofNat (4 * (k + 1))).toBitVec }
      pc := ctx.baseAddr + Int64.ofNat (4 * toIdx) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iBl, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  rw [hpc, wp_pc_next, bv64_ofInt_int64, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem wp_step_cbz {ctx : WpCtx} (hctx : WpCtxOk ctx) {k toIdx : Nat} {rt : XReg} {delta : Int}
    (hget : (lowerWpMod ctx.m)[k]? = some (iCbz rt (relBytes delta)))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hdelta : (4 * toIdx : Int) = (4 * k : Int) + delta) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := if (ms.data.regs.getXReg rt).toBitVec == 0#64 then
              ctx.baseAddr + Int64.ofNat (4 * toIdx)
            else ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iCbz, relBytes, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.evalBranchTarget, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits]
  simp only [bv64_take64]
  cases hc : ((ms.data.regs.getXReg rt).toBitVec == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]; rw [hpc, wp_pc_next]
  · simp only [↓reduceIte, Kraken.Effects.All]
    rw [hpc, int64_pc_relBytes ctx.baseAddr k toIdx delta hdelta]

theorem wp_step_ret {ctx : WpCtx} (hctx : WpCtxOk ctx) {k : Nat}
    (hget : (lowerWpMod ctx.m)[k]? = some iRet)
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k)) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := Int64.ofInt ms.data.regs.X30.toBitVec.signed }) := by
  apply wp_step_at hctx hget hpc
  dsimp only [iRet, Instr.interp, Kraken.Effects.All, Operation.interp,
    Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits, Reg64s.getXReg]
  rw [bv64_take64]

/-! ## 3. `WpMemInv` Frame & Linear-Arena Access Helpers -/

theorem wpSlotOff_eq {r : Nat} (hr : r < 256) : slotOff r = 8 * r := by
  unfold slotOff; rw [Nat.mod_eq_of_lt hr]

theorem wpFrameSlot_addr (frameBase : BitVec 64) (d r : Nat) :
    frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d) + BitVec.ofNat 64 (8 * r) =
      frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + r)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  dsimp only [jitWpFrameBytes, jitFrameBytes, jitWpFrameWords, jitFrameWords]; omega

theorem wpMemInv_load_frame {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {idx : Nat}
    (hmem : WpMemInv ctx mem fw dmem) (hi : idx < fw.length) :
    ∃ z, Mem.loadInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 = some z ∧
      BitVec.ofInt 64 z = fw[idx] := by
  have h1 : (array64 ctx.frameBase fw ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
          (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  exact mem_loadInt_array64 hi h1

theorem wpMemInv_store_frame {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {dmem : Mem 64} {idx : Nat} (v : BitVec 64)
    (hmem : WpMemInv ctx mem fw dmem) (hi : idx < fw.length) :
    (∃ z, Mem.loadInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 = some z) ∧
      WpMemInv ctx mem (fw.set idx v)
        (Mem.storeInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 v.toInt) := by
  have h1 : (array64 ctx.frameBase fw ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((memToBytes mem).At ctx.arenaBase) ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
          (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  obtain ⟨hld, hst⟩ := mem_storeInt_array64 v hi h1
  refine ⟨hld, ?_⟩; unfold WpMemInv; sep_ac hst

theorem wpMemInv_load_arena {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {dmem : Mem 64} {addr w : Nat}
    (hmem : WpMemInv ctx mem fw dmem) (hlen : mem.length = ctx.arenaLen)
    (hbd : addr + w ≤ mem.length) :
    Mem.loadInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w =
      some (Int.ofBytes (((memToBytes mem).drop addr).take w)) := by
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
          (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  have hsz : (memToBytes mem).length ≤ 2 ^ 64 := by
    rw [memToBytes_length, hlen]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  exact mem_loadInt_bytes_slice hsz (by rw [memToBytes_length]; exact hbd) h1

theorem wpMemInv_store_arena {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {dmem : Mem 64} {addr w val : Nat} {v : Int}
    (hmem : WpMemInv ctx mem fw dmem) (hlen : mem.length = ctx.arenaLen)
    (hbd : addr + w ≤ mem.length) (hv : Int.toBytes w v = Int.toBytes w (val : Int)) :
    (∃ z, Mem.loadInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w = some z) ∧
      WpMemInv ctx (storeLE mem addr val w) fw
        (Mem.storeInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w v) := by
  have h1 : (Eq ((memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        array64 (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound)
          (wpSavedStackWords ctx.sEntry) ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem; sep_ac hmem
  have hsz : (memToBytes mem).length ≤ 2 ^ 64 := by
    rw [memToBytes_length, hlen]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  obtain ⟨hld, hst⟩ := mem_storeInt_bytes_slice v hsz (by rw [memToBytes_length]; exact hbd) h1
  refine ⟨⟨_, hld⟩, ?_⟩
  rw [hv, ← memToBytes_storeLE_eq w mem addr val hbd] at hst
  unfold WpMemInv; sep_ac hst

/-! ## 4. Function Prologue Simulation (`sim_wpFnPrologue`) -/

private theorem sim_wp_zero_locals {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {fnIdx : Nat} {fn : FlatFn0} (hf : getFn? ctx.m.fns fnIdx = some fn)
    {d : Nat} (hd : d ≤ ctx.m.maxDepth) (hnr : fn.numRegs ≤ maxRegs)
    {mem : List Nat} :
    ∀ (rem idx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      idx + rem = fn.numRegs →
      fw.length = jitWpFrameBufWords ctx.m.maxDepth →
      ms.pc = ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + 3)) →
      ms.data.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + idx))) →
      ms.data.regs.X11 = UInt64.ofNat rem →
      ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d)) →
      ms.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) →
      (∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      WpMemInv ctx mem fw ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitWpFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitWpFrameWords * d + idx, fw'[j]? = fw[j]?) ∧
          (∀ r, idx ≤ r → r < fn.numRegs → fw'[jitWpFrameWords * d + r]? = some 0#64) ∧
          fw'[jitWpFrameWords * d + jitWpFrameLrSlot]? =
            fw[jitWpFrameWords * d + jitWpFrameLrSlot]? ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + wpFnPrologueLen)) ∧
          ms'.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase ∧
          ms'.data.regs.X22 = UInt64.ofBitVec
            (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d)) ∧
          ms'.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound) ∧
          (∀ r ∈ wpUntouchedRegs, ms'.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) ∧
          WpMemInv ctx mem fw' ms'.data.dmem) ms := by
  intro rem
  induction rem with
  | zero =>
    intro idx fw ms hsum hfwLen hpc hx10 hx11 hx19 hx22 hsp hu hmem
    have h3 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m fnIdx + 3]? =
        some (iCbz .X11 (relBytes 20)) := by
      rw [lowerWpMod_at_fnPrologue hf (by decide)]; rfl
    have hstep := wp_step_cbz hctx h3 hpc (toIdx := wpFnStartIdx ctx.m fnIdx + wpFnPrologueLen)
      (by dsimp only [wpFnPrologueLen, jitFnPrologueLen]; omega)
    have h0 : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = true := by
      change (ms.data.regs.X11.toBitVec == 0#64) = true; rw [hx11]; rfl
    rw [h0] at hstep; simp only [↓reduceIte] at hstep
    exact wp_ev_step1 hstep (.done _ ⟨fw, hfwLen, fun _ _ => rfl, fun r hr1 hr2 => by omega, rfl,
      rfl, hx19, hx22, hsp, hu, hmem⟩)
  | succ rem' ih =>
    intro idx fw ms hsum hfwLen hpc hx10 hx11 hx19 hx22 hsp hu hmem
    have h3 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m fnIdx + 3]? =
        some (iCbz .X11 (relBytes 20)) := by
      rw [lowerWpMod_at_fnPrologue hf (by decide)]; rfl
    have h4 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m fnIdx + 4]? =
        some (iStr64 .XZR (.reg .X10) 0) := by
      rw [lowerWpMod_at_fnPrologue hf (by decide)]; rfl
    have h5 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m fnIdx + 5]? =
        some (iAddImm (.reg .X10) (.reg .X10) 8) := by
      rw [lowerWpMod_at_fnPrologue hf (by decide)]; rfl
    have h6 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m fnIdx + 6]? =
        some (iSubImm (.reg .X11) (.reg .X11) 1) := by
      rw [lowerWpMod_at_fnPrologue hf (by decide)]; rfl
    have h7 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m fnIdx + 7]? = some (iB (relBytes (-16))) := by
      rw [lowerWpMod_at_fnPrologue hf (by decide)]; rfl
    have hstep3 := wp_step_cbz hctx h3 hpc (toIdx := wpFnStartIdx ctx.m fnIdx + wpFnPrologueLen)
      (by dsimp only [wpFnPrologueLen, jitFnPrologueLen]; omega)
    have hnz : ((ms.data.regs.getXReg .X11).toBitVec == 0#64) = false := by
      change (ms.data.regs.X11.toBitVec == 0#64) = false
      rw [hx11, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      dsimp only [maxRegs] at hnr
      rw [UInt64.toBitVec_ofNat'] at this; simp only [BitVec.toNat_ofNat] at this; omega
    rw [hnz] at hstep3; simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine wp_ev_step1 hstep3 ?_
    let slot := jitWpFrameWords * d + idx
    have hslotLt : slot < fw.length := by
      rw [hfwLen]; unfold jitWpFrameBufWords
      dsimp only [slot, jitWpFrameWords, jitFrameWords, maxRegs] at *
      have := Nat.mul_le_mul_left 256 hd; omega
    obtain ⟨⟨z, hz⟩, hmem1⟩ := wpMemInv_store_frame (idx := slot) 0#64 hmem hslotLt
    have haddr0 : (ms.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
      change ms.data.regs.X10.toBitVec + 0#64 = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_zero]
    have hstep4 := wp_step_str64_reg hctx h4
      (ms := { data := ms.data
               pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + 4)) })
      rfl (by rw [haddr0]; exact hz)
    refine wp_ev_step1 hstep4 ?_
    let data1 : MachineData := { ms.data with
      dmem := Mem.storeInt ms.data.dmem
        ((ms.data.regs.getXReg .X10).toBitVec + BitVec.ofNat 64 0) 8
        (ms.data.regs.getRegOrZr64 .XZR).toInt }
    have hmem1' : WpMemInv ctx mem (fw.set slot 0#64) data1.dmem := by
      dsimp only [data1]; rw [haddr0]; exact hmem1
    have hstep5 := wp_step_addImm hctx h5
      (ms := { data := data1
               pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + 5)) }) rfl
    refine wp_ev_step1 hstep5 ?_
    let data2 : MachineData := { data1 with
      regs := data1.regs.setRegOrSp64 (.reg .X10)
        (data1.regs.getRegOrSp64 (.reg .X10) + BitVec.ofNat 64 8) }
    have hstep6 := wp_step_subImm hctx h6
      (ms := { data := data2
               pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + 6)) }) rfl
    refine wp_ev_step1 hstep6 ?_
    let data3 : MachineData := { data2 with
      regs := data2.regs.setRegOrSp64 (.reg .X11)
        (data2.regs.getRegOrSp64 (.reg .X11) - BitVec.ofNat 64 1) }
    have hstep7 := wp_step_b_relBytes hctx h7
      (ms := { data := data3
               pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + 7)) })
      rfl (toIdx := wpFnStartIdx ctx.m fnIdx + 3) (by omega)
    refine wp_ev_step1 hstep7 ?_
    have hx10' : data3.regs.X10 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + (idx + 1)))) := by
      change UInt64.ofBitVec (ms.data.regs.X10.toBitVec + BitVec.ofNat 64 8) = _
      rw [hx10, UInt64.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hx11' : data3.regs.X11 = UInt64.ofNat rem' := by
      change UInt64.ofBitVec (ms.data.regs.X11.toBitVec - BitVec.ofNat 64 1) = UInt64.ofNat rem'
      rw [hx11]; apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat']
      apply BitVec.eq_of_toNat_eq; dsimp only [maxRegs] at hnr
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
      omega
    have hu' : ∀ r ∈ wpUntouchedRegs, data3.regs.getXReg r = ctx.sEntry.regs.getXReg r :=
      untouched_setXReg (r := .X11) (untouched_setXReg (r := .X10) hu (by simp)) (by simp)
    have hev := ih (idx + 1) (fw.set slot 0#64)
      { data := data3, pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m fnIdx + 3)) }
      (by omega) (by rw [List.length_set]; exact hfwLen) rfl hx10' hx11' hx19 hx22 hsp hu' hmem1'
    refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
    obtain ⟨fw', hlen', hpre', hzero', hlr', hrest⟩ := h
    refine ⟨fw', hlen', ?_, ?_, ?_, hrest⟩
    · intro j hj; rw [hpre' j (by omega), List.getElem?_set_ne (by dsimp only [slot]; omega)]
    · intro r hr1 hr2
      by_cases hreq : r = idx
      · subst hreq; rw [hpre' slot (by dsimp only [slot]; omega), List.getElem?_set_self hslotLt]
      · exact hzero' r (by omega) hr2
    · rw [hlr', List.getElem?_set_ne (by
        dsimp only [slot, jitWpFrameLrSlot, jitFrameLrSlot, maxRegs] at *; omega)]

theorem sim_wpFnPrologue {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {st : ExecState} {fn : FlatFn0}
    (hfn : getFn? ctx.m.fns st.fnIdx = some fn)
    (hpc0 : st.pc = 0)
    (hregs : st.regs = (st.regs.take fn.numArgs) ++ List.replicate (fn.numRegs - fn.numArgs) 0)
    (hregsLen : st.regs.length = fn.numRegs)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    {fw : List (BitVec 64)} {curLr : BitVec 64} {ms : MachineState}
    (hfwLen : fw.length = jitWpFrameBufWords ctx.m.maxDepth)
    (hargs : ∀ r < fn.numArgs,
      fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hcs : WpCallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length curLr)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * wpFnStartIdx ctx.m st.fnIdx))
    (hx30 : ms.data.regs.X30 = UInt64.ofBitVec curLr)
    (hx19 : ms.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase)
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)))
    (hsp : ms.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 wpStackBound))
    (hu : ∀ r ∈ wpUntouchedRegs, ms.data.regs.getXReg r = ctx.sEntry.regs.getXReg r)
    (hmem : WpMemInv ctx st.mem fw ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (WpStateInv ctx st) ms := by
  have ⟨hargsLe, hnr⟩ := wpHeaderOk_getFn hctx.hdr_ok hfn
  have hdLe : st.frames.length ≤ ctx.m.maxDepth := by omega
  have hnaLt : fn.numArgs < 256 := by dsimp only [maxRegs] at hnr; omega
  have h0 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m st.fnIdx + 0]? =
      some (iStr64 (.reg .X30) (.reg .X22) jitWpFrameLrOff) := by
    rw [lowerWpMod_at_fnPrologue hfn (by decide)]; rfl
  have h1 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m st.fnIdx + 1]? =
      some (iAddImm (.reg .X10) (.reg .X22) (slotOff fn.numArgs)) := by
    rw [lowerWpMod_at_fnPrologue hfn (by decide)]; rfl
  have h2 : (lowerWpMod ctx.m)[wpFnStartIdx ctx.m st.fnIdx + 2]? =
      some (iMovz .X11 ((fn.numRegs - fn.numArgs) % 65536) .LSL0) := by
    rw [lowerWpMod_at_fnPrologue hfn (by decide)]; rfl
  -- Step 0: STR X30, [X22, #2040]
  let lrSlot := jitWpFrameWords * st.frames.length + jitWpFrameLrSlot
  have hlrLt : lrSlot < fw.length := by
    rw [hfwLen]; unfold jitWpFrameBufWords
    dsimp only [lrSlot, jitWpFrameWords, jitFrameWords, jitWpFrameLrSlot, jitFrameLrSlot] at *
    have := Nat.mul_le_mul_left 256 hdLe; omega
  obtain ⟨⟨z, hz⟩, hmem1⟩ := wpMemInv_store_frame (idx := lrSlot) curLr hmem hlrLt
  have haddrLr : (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 jitWpFrameLrOff =
      ctx.frameBase + BitVec.ofNat 64 (8 * lrSlot) := by
    change ms.data.regs.X22.toBitVec + _ = _
    rw [hx22, UInt64.toBitVec_ofBitVec]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length jitWpFrameLrSlot
  have hstep0 := wp_step_str64_reg hctx h0 hpc (by rw [haddrLr]; exact hz)
  refine wp_ev_step1 hstep0 ?_
  let fw1 := fw.set lrSlot curLr
  let data1 : MachineData := { ms.data with
    dmem := Mem.storeInt ms.data.dmem
      ((ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 jitWpFrameLrOff) 8
      (ms.data.regs.getRegOrZr64 (.reg .X30)).toInt }
  have hmem1' : WpMemInv ctx st.mem fw1 data1.dmem := by
    dsimp only [data1, fw1]
    rw [haddrLr]
    dsimp only [Reg64s.getRegOrZr64, Reg64s.getXReg]
    rw [hx30, UInt64.toBitVec_ofBitVec]; exact hmem1
  -- Step 1: ADD X10, X22, #(slotOff fn.numArgs)
  have hstep1 := wp_step_addImm hctx h1
    (ms := { data := data1
             pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m st.fnIdx + 1)) }) rfl
  refine wp_ev_step1 hstep1 ?_
  let data2 : MachineData := { data1 with
    regs := data1.regs.setRegOrSp64 (.reg .X10)
      (data1.regs.getRegOrSp64 (.reg .X22) + BitVec.ofNat 64 (slotOff fn.numArgs)) }
  -- Step 2: MOVZ X11, #(fn.numRegs - fn.numArgs)
  have hstep2 := wp_step_movz hctx h2
    (ms := { data := data2
             pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m st.fnIdx + 2)) }) rfl
  refine wp_ev_step1 hstep2 ?_
  let data3 : MachineData := { data2 with
    regs := data2.regs.setXReg .X11
      ((BitVec.ofInt 64 (Int64.ofNat ((fn.numRegs - fn.numArgs) % 65536)).toInt &&& 0xFFFF#64) <<<
        (MovShift.LSL0 : MovShift .W64).toNat) }
  have hx10_3 : data3.regs.X10 = UInt64.ofBitVec
      (ctx.frameBase +
        BitVec.ofNat 64 (8 * (jitWpFrameWords * st.frames.length + fn.numArgs))) := by
    change UInt64.ofBitVec (ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (slotOff fn.numArgs)) = _
    rw [hx22, UInt64.toBitVec_ofBitVec, wpSlotOff_eq hnaLt]
    exact congrArg UInt64.ofBitVec (wpFrameSlot_addr ctx.frameBase st.frames.length fn.numArgs)
  have hx11_3 : data3.regs.X11 = UInt64.ofNat (fn.numRegs - fn.numArgs) := by
    change UInt64.ofBitVec _ = UInt64.ofNat _
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat', bv64_ofInt_ofNat_small]
    apply BitVec.eq_of_toNat_eq; dsimp only [MovShift.toNat, maxRegs] at hnr ⊢
    simp only [BitVec.shiftLeft_zero, BitVec.toNat_and, BitVec.toNat_ofNat]
    have hlt16 : fn.numRegs - fn.numArgs < 65536 := by omega
    rw [Nat.mod_eq_of_lt hlt16, Nat.mod_eq_of_lt (by omega : fn.numRegs - fn.numArgs < 2 ^ 64),
      show (65535 % 2 ^ 64 : Nat) = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt16]
  have hu3 : ∀ r ∈ wpUntouchedRegs, data3.regs.getXReg r = ctx.sEntry.regs.getXReg r :=
    untouched_setXReg (r := .X11) (untouched_setXReg (r := .X10) hu (by simp)) (by simp)
  have hev := sim_wp_zero_locals hctx hfn hdLe hnr (fn.numRegs - fn.numArgs) fn.numArgs fw1
    { data := data3, pc := ctx.baseAddr + Int64.ofNat (4 * (wpFnStartIdx ctx.m st.fnIdx + 3)) }
    (by omega) (by simp [fw1, hfwLen]) rfl hx10_3 hx11_3 hx19 hx22 hsp hu3 hmem1'
  refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
  obtain ⟨fw', hfw'Len, hpre', hzero', hlr', hpc', hx19', hx22', hsp', hu', hmem'⟩ := h
  have hpcEq : ms'.pc = ctx.baseAddr + Int64.ofNat (4 * wpInstrStartIdx ctx.m st.fnIdx st.pc) := by
    rw [hpc', hpc0, wpInstrStartIdx_zero hfn]
  have hcs1 : WpCallStackRel ctx.m ctx.baseAddr fw1 st.frames st.frames.length curLr :=
    hcs.mono_hi (fun i hi => by
      dsimp only [fw1, lrSlot]
      rw [List.getElem?_set_ne (by omega)])
  have hcs' : WpCallStackRel ctx.m ctx.baseAddr fw' st.frames st.frames.length curLr :=
    hcs1.mono_hi (fun i hi => hpre' i (by omega))
  have hlrEq : fw'[jitWpFrameWords * st.frames.length + jitWpFrameLrSlot]? = some curLr := by
    rw [hlr']; exact List.getElem?_set_self hlrLt
  refine ⟨⟨fn, hfn, hregsLen, hnr⟩, hpcEq, hmemLen, hx19', hx22', hsp', hu', hdepth,
    fw', curLr, hfw'Len, ?_, hlrEq, hcs', hmem'⟩
  intro r hr
  by_cases hlt : r < fn.numArgs
  · rw [hpre' _ (by omega)]
    dsimp only [fw1, lrSlot]
    rw [List.getElem?_set_ne (by
      dsimp only [jitWpFrameLrSlot, jitFrameLrSlot, maxRegs] at *; omega)]
    exact hargs r hlt
  · rw [hzero' r (by omega) (by omega)]
    have hge : fn.numArgs ≤ r := by omega
    have htakeLen : (st.regs.take fn.numArgs).length = fn.numArgs := by simp [hregsLen]; omega
    have hnth : nthNat st.regs r = 0 := by
      have hget : st.regs[r]'(by omega) = 0 := by
        have heq : st.regs[r]'(by omega) =
            ((st.regs.take fn.numArgs) ++ List.replicate (fn.numRegs - fn.numArgs) 0)[r]'(by
              rw [← hregs]; omega) := by congr 1
        rw [heq, List.getElem_append_right (by rw [htakeLen]; exact hge), List.getElem_replicate]
      have hnthEq : ∀ (xs : List Nat) (k : Nat) (hk : k < xs.length), nthNat xs k = xs[k] := by
        intro xs; induction xs with
        | nil => intro _ hk; simp at hk
        | cons x rest ih =>
          intro k hk
          cases k with
          | zero => rfl
          | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
      rw [hnthEq st.regs r (by omega)]; exact hget
    rw [hnth]

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
