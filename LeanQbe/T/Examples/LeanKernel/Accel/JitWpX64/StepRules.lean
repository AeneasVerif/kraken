/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.ProofsEnc
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.ProofsOpArith
import LeanQbe.T.Amd64.Base
import LeanQbe.T.Logic.MemLemmas

/-!
# Mode-V x86-64 Deterministic `byteStep1` Rules & Prologue (`JitWpX64.StepRules`)

Provides:
1. `Eventually` chaining combinators, `wpUntouched_set64`, and `WpPinnedOk` (pinning only
   `RBX`, `R15`, `RSP`, keeping `RBP, R12, R13, R14` untouched!).
2. Single-instruction `byteStep1` WP rules over `wpByteStep1_at_off` for every x86-64
   instruction emitted by `JitWpX64.Lower`.
3. `WpMemInv` frame-slot, linear-arena, and native `CALL`/`RET` stack helpers plus
   `sim_wpFnPrologue` (zero `GuardInv`, zero header words).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64

public section

/-! ## 1. `Eventually` Combinators, Untouched Callee-Saved, & `WpPinnedOk` -/

theorem wp_ev_step1 {ctx : WpCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : Eventually (byteStep1 ctx.img ctx.baseAddr) P ms') :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep (fun _ h => h ▸ hrest)

theorem wp_ev_step1_flags {ctx : WpCtx} {ms : MachineState} {P : MachineState → Prop}
    {f : StatusFlags → MachineState}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = f sf))
    (hrest : ∀ sf, Eventually (byteStep1 ctx.img ctx.baseAddr) P (f sf)) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms _ hstep (fun _ ⟨sf, h⟩ => h ▸ hrest sf)

theorem wp_ev_step1_bind {ctx : WpCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : ∀ ms1, ms1 = ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) P ms1) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep hrest

theorem wp_ev_step1_flags_bind {ctx : WpCtx} {ms : MachineState} {P : MachineState → Prop}
    {f : StatusFlags → MachineState}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = f sf))
    (hrest : ∀ ms1 sf, ms1 = f sf → Eventually (byteStep1 ctx.img ctx.baseAddr) P ms1) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms _ hstep (fun ms1 ⟨sf, h⟩ => hrest ms1 sf h)

theorem wp_ev_trans {ctx : WpCtx} {P Q : MachineState → Prop} {ms : MachineState}
    (h1 : Eventually (byteStep1 ctx.img ctx.baseAddr) P ms)
    (h2 : ∀ ms', P ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) Q ms') :
    Eventually (byteStep1 ctx.img ctx.baseAddr) Q ms := by
  induction h1 with
  | done s hp => exact h2 s hp
  | step s R hs _ ih => exact .step s R hs (fun s' hr => ih s' hr)

theorem wpUntouched_set64 {regs sEntry : Reg64s} {r : Reg64} {v : BitVec 64}
    (hu : ∀ c ∈ wpUntouchedRegs, regs.get64 c = sEntry.get64 c)
    (hnot : r ∉ wpUntouchedRegs) :
    ∀ c ∈ wpUntouchedRegs, (regs.set64 r v).get64 c = sEntry.get64 c := by
  intro c hc
  rw [reg64_get_set_ne regs (fun heq => hnot (by subst heq; exact hc)) v]
  exact hu c hc

/-- Minimal Mode-V pinned register invariant: only `RBX`, `R15`, `RSP` pinned; `RBP, R12, R13, R14`
completely untouched! -/
structure WpPinnedOk (ctx : WpCtx) (st : ExecState) (regs : Reg64s) : Prop where
  rbx : regs.get64 .rbx = ctx.arenaBase
  r15 : regs.get64 .r15 =
    ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length)
  rsp : regs.get64 .rsp =
    ctx.sEntry.regs.get64 .rsp -
      BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (st.frames.length + 1))
  untouched : ∀ r ∈ wpUntouchedRegs, regs.get64 r = ctx.sEntry.regs.get64 r

theorem WpPinnedOk.of_inv {ctx : WpCtx} {st : ExecState} {ms : MachineState}
    (h : WpStateInv ctx st ms) : WpPinnedOk ctx st ms.data.regs :=
  ⟨h.rbx, h.r15, h.rsp, h.callee_untouched⟩

theorem WpPinnedOk.set_scratch {ctx : WpCtx} {st : ExecState} {regs : Reg64s} {r : Reg64}
    {v : BitVec 64} (h : WpPinnedOk ctx st regs) [hs : IsScratchReg r] :
    WpPinnedOk ctx st (regs.set64 r v) := by
  have hr := hs.mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨h.rbx, h.r15, h.rsp, wpUntouched_set64 h.untouched (by simp)⟩

/-! ## 2. Core `wp_step_at` & Single-Instruction x86-64 `byteStep1` Rules -/

private theorem wp_step_at {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {off : Nat} {ji : JitInstr} (hat : AtByteOff (lowerWpMod ctx.m) 0 off ji)
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    {P : MachineState → Prop}
    (h : (letI : Kraken.Labels := jitInstrLabels ctx.baseAddr ji
          let len := jitInstrBytes ji
          (jitInstrToKraken ji).interp ms.data ⟨ms.pc, ms.pc + Int64.ofNat len⟩
            (fun data' => .done ⟨data', ms.pc + Int64.ofNat len⟩)
            (fun tgt data' => .done ⟨data', tgt⟩)).All P) :
    byteStep1 ctx.img ctx.baseAddr ms P :=
  wpByteStep1_at_off hctx.code_ok hctx.base_fit hat hpc h

theorem wp_step_push {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {r : Reg64} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iPush r))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 .rsp - 8#64) 8 = some z) :
    let rsp' := ms.data.regs.get64 .rsp - 8#64
    let v := ms.data.regs.get64 r
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 .rsp rsp'
        dmem := Mem.storeInt ms.data.dmem rsp' 8 v.toInt }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iPush r)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iPush, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    MachineData.store, Width.bytesv, Width.bytes, Kraken.Effects.All_require_write_access,
    hload, hpc, int64_pc_add]

theorem wp_step_pop {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {r : Reg64} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iPop r))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 .rsp) 8 = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := (ms.data.regs.set64 .rsp (ms.data.regs.get64 .rsp + 8#64)).set64 r
          (BitVec.ofInt 64 z) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iPop r)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iPop, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.set_low64,
    MachineData.load, Width.bits, Width.bytesv, Width.bytes,
    Kraken.Effects.All_require_read_access, hload, hpc, int64_pc_add]

theorem wp_step_ret {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off iRet)
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 .rsp) 8 = some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 .rsp (ms.data.regs.get64 .rsp + 8#64) }
      pc := Int64.ofBitVec (BitVec.ofInt 64 z) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iRet, rawInstr, jitInstrToKraken, t_step_simp, MachineData.load, Width.bits,
    Width.bytes, Kraken.Effects.All_require_read_access, hload]
  rfl

theorem wp_step_movReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iMovReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.set64 dst (ms.data.regs.get64 src) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iMovReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iMovReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]

theorem wp_step_movReg32 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iMovReg32 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (((ms.data.regs.get64 src).take 32).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iMovReg32 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iMovReg32, rawInstr, jitInstrToKraken, r32, t_step_simp, take_eq_setWidth,
    hpc, int64_pc_add]

theorem wp_step_movImm32 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64} {imm : Nat}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iMovImm32 dst imm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (BitVec.ofNat 64 (imm % u32Mod)) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iMovImm32 dst imm)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iMovImm32, rawInstr, jitInstrToKraken, r32, t_step_simp, Width.bits,
    bv64_constLo_eq, hpc, int64_pc_add]

theorem wp_step_load64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst base : Reg64}
    {disp : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iLoad64 dst base disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 8 =
      some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.set64 dst (BitVec.ofInt 64 z) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iLoad64 dst base disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iLoad64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.set_low64,
    MachineData.load, Width.bits, Width.bytes, Kraken.Effects.All_require_read_access,
    bv64_addrBase_eval, bv64_zeroExtend64, hload, hpc, int64_pc_add]

theorem wp_step_store64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {base src : Reg64}
    {disp : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iStore64 base src disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 8 =
      some z) :
    let addr := ms.data.regs.get64 base + BitVec.ofNat 64 disp
    let v := ms.data.regs.get64 src
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 8 v.toInt }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iStore64 base src disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iStore64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    MachineData.store, Width.bits, Width.bytes, Kraken.Effects.All_require_write_access,
    bv64_addrBase_eval, bv64_zeroExtend64, hload, hpc, int64_pc_add]

theorem wp_step_storeImm64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {base : Reg64}
    {disp imm : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iStoreImm64 base disp imm))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 8 =
      some z) :
    let addr := ms.data.regs.get64 base + BitVec.ofNat 64 disp
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        dmem := Mem.storeInt ms.data.dmem addr 8 (BitVec.ofNat 64 imm).toInt }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iStoreImm64 base disp imm)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iStoreImm64, rawInstr, jitInstrToKraken, t_step_simp, MachineData.store,
    Width.bits, Width.bytes, Kraken.Effects.All_require_write_access, bv64_addrBase_eval,
    bv64_zeroExtend64, hload, Int64.toBitVec_ofNat', hpc, int64_pc_add]

theorem wp_step_load32 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst base : Reg64}
    {disp : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iLoad32 dst base disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 4 =
      some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst ((BitVec.ofInt 32 z).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iLoad32 dst base disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iLoad32, rawInstr, jitInstrToKraken, r32, t_step_simp, MachineData.load,
    Width.bits, Width.bytes, Kraken.Effects.All_require_read_access, bv64_addrBase_eval,
    bv64_zeroExtend64, hload, hpc, int64_pc_add]

theorem wp_step_store32 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {base src : Reg64}
    {disp : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iStore32 base src disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 4 =
      some z) :
    let addr := ms.data.regs.get64 base + BitVec.ofNat 64 disp
    let v := (ms.data.regs.get64 src).take 32
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 4 v.toInt }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iStore32 base src disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iStore32, rawInstr, jitInstrToKraken, r32, t_step_simp, take_eq_setWidth,
    MachineData.store, Width.bits, Width.bytes, Kraken.Effects.All_require_write_access,
    bv64_addrBase_eval, bv64_zeroExtend64, hload, hpc, int64_pc_add]

theorem wp_step_load8Z {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst base : Reg64}
    {disp : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iLoad8Z dst base disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 1 =
      some z) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst ((BitVec.ofInt 8 z).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iLoad8Z dst base disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iLoad8Z, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.set_low64,
    MachineData.load, Width.bits, Width.bytes, Kraken.Effects.All_require_read_access,
    bv64_addrBase_eval, bv64_zeroExtend64, hload, hpc, int64_pc_add]

theorem wp_step_store8 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {base src : Reg64}
    {disp : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iStore8 base src disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 base + BitVec.ofNat 64 disp) 1 =
      some z) :
    let addr := ms.data.regs.get64 base + BitVec.ofNat 64 disp
    let v := (ms.data.regs.get64 src).take 8
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with dmem := Mem.storeInt ms.data.dmem addr 1 v.toInt }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iStore8 base src disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iStore8, rawInstr, jitInstrToKraken, r8, t_step_simp, Reg64s.get, Reg.base,
    Reg.offset, bv64_drop0, MachineData.store, Width.bits, Width.bytes,
    Kraken.Effects.All_require_write_access, bv64_addrBase_eval, bv64_zeroExtend64,
    hload, hpc, int64_pc_add]

theorem wp_step_movzx8To64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iMovzx8To64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (((ms.data.regs.get64 src).take 8).zeroExtend 64) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iMovzx8To64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iMovzx8To64, rawInstr, jitInstrToKraken, r64, r8, t_step_simp, Reg64s.get,
    Reg.base, Reg.offset, bv64_drop0, Reg64s.set_low64, Width.bits, hpc, int64_pc_add]

theorem wp_step_leaOff64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst base : Reg64}
    {disp : Nat} (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iLeaOff64 dst base disp))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 base + BitVec.ofNat 64 disp) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iLeaOff64 dst base disp)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iLeaOff64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.set_low64,
    bv64_addrBase_eval, bv64_zeroExtend64, hpc, int64_pc_add]

theorem wp_step_addReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iAddReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst + ms.data.regs.get64 src)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iAddReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iAddReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]
  rw [BitVec.add_comm]
  exact ⟨_, rfl⟩

theorem wp_step_subReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iSubReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    let a := ms.data.regs.get64 dst
    let b := ms.data.regs.get64 src
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (a - b)
        status := x64SubFlags a b }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iSubReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iSubReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]
  rfl

theorem wp_step_addImm64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64} {n : Nat}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iAddImm64 dst n))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst + BitVec.ofNat 64 n)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iAddImm64 dst n)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iAddImm64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits, Int64.toBitVec_ofNat', bv64_truncate64, hpc, int64_pc_add]
  rw [BitVec.add_comm]
  exact ⟨_, rfl⟩

theorem wp_step_subImm64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64} {n : Nat}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iSubImm64 dst n))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst - BitVec.ofNat 64 n)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iSubImm64 dst n)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iSubImm64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits, Int64.toBitVec_ofNat', bv64_truncate64, hpc, int64_pc_add]
  exact ⟨_, rfl⟩

theorem wp_step_imulReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iImulReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst * ms.data.regs.get64 src)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iImulReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iImulReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]
  intro _ _ _ _
  exact ⟨_, rfl⟩

theorem wp_step_divReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iDivReg64 src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hrdx : ms.data.regs.get64 .rdx = 0#64) (hnz : ms.data.regs.get64 src ≠ 0#64) :
    let a := ms.data.regs.get64 .rax
    let b := ms.data.regs.get64 src
    let regs' := (ms.data.regs.set64 .rax (BitVec.ofNat 64 (a.toNat / b.toNat))).set64
      .rdx (BitVec.ofNat 64 (a.toNat % b.toNat))
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with regs := regs', status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iDivReg64 src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iDivReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits, hrdx]
  have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [hzero, Nat.zero_mul, Nat.zero_add]
  have hbeqF : (ms.data.regs.get64 src == 0#64) = false := beq_false_of_ne hnz
  have hqLt : (ms.data.regs.get64 .rax).toNat / (ms.data.regs.get64 src).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ms.data.regs.get64 .rax).isLt
  have hqMod : (BitVec.ofNat 64
      ((ms.data.regs.get64 .rax).toNat / (ms.data.regs.get64 src).toNat)).toNat =
      (ms.data.regs.get64 .rax).toNat / (ms.data.regs.get64 src).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt]
  have hcond : (ms.data.regs.get64 src == 0 ||
      (BitVec.ofNat 64
        ((ms.data.regs.get64 .rax).toNat / (ms.data.regs.get64 src).toNat)).toNat !=
        (ms.data.regs.get64 .rax).toNat / (ms.data.regs.get64 src).toNat) = false := by
    rw [hqMod, bne_self_eq_false, Bool.or_false]
    exact hbeqF
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro _
  rw [hpc, int64_pc_add]
  exact ⟨_, rfl⟩

theorem wp_step_andReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iAndReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst &&& ms.data.regs.get64 src)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iAndReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iAndReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]
  intro _
  exact ⟨_, rfl⟩

theorem wp_step_orReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iOrReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst ||| ms.data.regs.get64 src)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iOrReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iOrReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]
  intro _
  exact ⟨_, rfl⟩

theorem wp_step_xorReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst src : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iXorReg64 dst src))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst ^^^ ms.data.regs.get64 src)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iXorReg64 dst src)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iXorReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, hpc, int64_pc_add]
  intro _
  exact ⟨_, rfl⟩

theorem wp_step_shlCl64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iShlCl64 dst))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    let sh := (ms.data.regs.get64 .rcx).toNat % 64
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst <<< sh)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iShlCl64 dst)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iShlCl64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits]
  have hsh : (ms.data.regs.rcx.toBitVec.take 8).toNat &&& 0x3f =
      (ms.data.regs.get64 .rcx).toNat % 64 := bv64_shiftMask_eq (ms.data.regs.get64 .rcx)
  rw [hsh, hpc, int64_pc_add]
  by_cases h0 : (ms.data.regs.get64 .rcx).toNat % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
    exact ⟨ms.data.status, rfl⟩
  · have hne : ((ms.data.regs.get64 .rcx).toNat % 64 == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro _
    split <;> (try intro _) <;> split <;> (try intro _) <;> exact ⟨_, rfl⟩

theorem wp_step_shrCl64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iShrCl64 dst))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    let sh := (ms.data.regs.get64 .rcx).toNat % 64
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst ((ms.data.regs.get64 dst).ushiftRight sh)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iShrCl64 dst)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iShrCl64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits]
  have hsh : (ms.data.regs.rcx.toBitVec.take 8).toNat &&& 0x3f =
      (ms.data.regs.get64 .rcx).toNat % 64 := bv64_shiftMask_eq (ms.data.regs.get64 .rcx)
  rw [hsh, hpc, int64_pc_add]
  by_cases h0 : (ms.data.regs.get64 .rcx).toNat % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact ⟨ms.data.status, rfl⟩
  · have hne : ((ms.data.regs.get64 .rcx).toNat % 64 == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro _
    split <;> (try intro _) <;> split <;> (try intro _) <;> exact ⟨_, rfl⟩

theorem wp_step_sarCl64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iSarCl64 dst))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    let sh := (ms.data.regs.get64 .rcx).toNat % 64
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst ((ms.data.regs.get64 dst).sshiftRight sh)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iSarCl64 dst)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iSarCl64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits]
  have hsh : (ms.data.regs.rcx.toBitVec.take 8).toNat &&& 0x3f =
      (ms.data.regs.get64 .rcx).toNat % 64 := bv64_shiftMask_eq (ms.data.regs.get64 .rcx)
  rw [hsh, hpc, int64_pc_add]
  by_cases h0 : (ms.data.regs.get64 .rcx).toNat % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, BitVec.sshiftRight_zero]
    exact ⟨ms.data.status, rfl⟩
  · have hne : ((ms.data.regs.get64 .rcx).toNat % 64 == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro _
    split <;> (try intro _) <;> exact ⟨_, rfl⟩

theorem wp_step_shlImm64_32 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {dst : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iShlImm64 dst 32))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst (ms.data.regs.get64 dst <<< 32)
        status := sf }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iShlImm64 dst 32)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iShlImm64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Reg64s.set_low64, Width.bits]
  have h32 : (((Int64.ofNat 32).toBitVec.take 8).toNat &&& 0x3f) = 32 := by decide
  rw [h32, hpc, int64_pc_add]
  simp only [show (32 == 0) = false from rfl, show (32 == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, show (32 < 64) by decide, Kraken.Effects.All]
  intro _ _
  exact ⟨_, rfl⟩

theorem wp_step_cmpReg64 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {a b : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iCmpReg64 a b))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        status := x64SubFlags (ms.data.regs.get64 a) (ms.data.regs.get64 b) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iCmpReg64 a b)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iCmpReg64, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    hpc, int64_pc_add]
  rfl

theorem wp_step_cmpImm0 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {a : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iCmpImm0 a))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        status := x64SubFlags (ms.data.regs.get64 a) 0#64 }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iCmpImm0 a)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iCmpImm0, rawInstr, jitInstrToKraken, r64, t_step_simp, Reg64s.get_low64,
    Width.bits, hpc, int64_pc_add]
  rfl

theorem wp_step_setcc8 {ctx : WpCtx} (hctx : WpCtxOk ctx) {off : Nat} {cc : CondCode} {dst : Reg64}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iSetcc8 cc dst))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    let b := BitVec.ofNat 8 (cc.interp ms.data.status).toNat
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 dst ((ms.data.regs.get64 dst).replaceLow b) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iSetcc8 cc dst)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iSetcc8, rawInstr, jitInstrToKraken, r8, t_step_simp, Reg64s.set, hpc, int64_pc_add]

theorem wp_step_jmpRel {ctx : WpCtx} (hctx : WpCtxOk ctx) {fromOff toOff : Nat}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 fromOff (iJmpRel fromOff toOff))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat fromOff) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := ctx.baseAddr + Int64.ofNat toOff }) := by
  apply wp_step_at hctx hat hpc
  dsimp only
  rw [jitInstrBytes_iJmpRel]
  simp only [iJmpRel, rawInstr, jitInstrToKraken, t_step_simp,
    hpc, int64_pc_rel5, int64_ofBitVec_toBitVec]

theorem wp_step_callRel {ctx : WpCtx} (hctx : WpCtxOk ctx) {fromOff toOff : Nat} {z : Int}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 fromOff (iCallRel fromOff toOff))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat fromOff)
    (hload : Mem.loadInt ms.data.dmem (ms.data.regs.get64 .rsp - 8#64) 8 = some z) :
    let rsp' := ms.data.regs.get64 .rsp - 8#64
    let retAddr := (ctx.baseAddr + Int64.ofNat (fromOff + 5)).toBitVec
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 .rsp rsp'
        dmem := Mem.storeInt ms.data.dmem rsp' 8 retAddr.toInt }
      pc := ctx.baseAddr + Int64.ofNat toOff }) := by
  apply wp_step_at hctx hat hpc
  dsimp only
  rw [jitInstrBytes_iCallRel]
  simp only [iCallRel, rawInstr, jitInstrToKraken, t_step_simp, MachineData.store,
    Width.bytesv, Width.bytes, Kraken.Effects.All_require_write_access, hload]
  rw [hpc, int64_pc_rel5, int64_ofBitVec_toBitVec, int64_pc_add]

theorem wp_step_jccRel {ctx : WpCtx} (hctx : WpCtxOk ctx) {off toOff : Nat} {cc : CondCode}
    (hat : AtByteOff (lowerWpMod ctx.m) 0 off (iJccRel cc toOff))
    {ms : MachineState} (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := ms.data
      pc := if cc.interp ms.data.status then ctx.baseAddr + Int64.ofNat toOff
            else ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iJccRel cc toOff)) }) := by
  apply wp_step_at hctx hat hpc
  simp only [iJccRel, jitInstrToKraken, t_step_simp, Kraken.label!]
  cases hc : cc.interp ms.data.status
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]; rw [hpc, int64_pc_add]
  · simp only [↓reduceIte, Kraken.Effects.All]; rfl

/-! ## 3. `WpMemInv` Frame, Linear-Arena, & Hardware Call-Stack Helpers -/

theorem wpFrameSlot_addr (frameBase : BitVec 64) (d r : Nat) :
    frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d) + BitVec.ofNat 64 (8 * r) =
      frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + r)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  dsimp only [jitWpFrameBytes, jitWpFrameWords, JitCommon.jitFrameBytes, JitCommon.jitFrameWords]
  omega

theorem wpSlotOff_eq_of_lt {r : Nat} (hr : r < 256) : JitCommon.slotOff r = 8 * r := by
  unfold JitCommon.slotOff; rw [Nat.mod_eq_of_lt hr]

theorem wpMemInv_load_frame {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64} {idx : Nat}
    (hmem : WpMemInv ctx mem fw remDepth raStack dmem) (hi : idx < fw.length) :
    ∃ z, Mem.loadInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 = some z ∧
      BitVec.ofInt 64 z = fw[idx] := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (array64 ctx.frameBase fw ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem
    sep_ac hmem
  exact mem_loadInt_array64 hi h1

theorem wpMemInv_store_frame {ctx : WpCtx} {mem : List Nat} {fw : List (BitVec 64)}
    {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64} {idx : Nat} (v : BitVec 64)
    (hmem : WpMemInv ctx mem fw remDepth raStack dmem) (hi : idx < fw.length) :
    (∃ z, Mem.loadInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 = some z) ∧
      WpMemInv ctx mem (fw.set idx v) remDepth raStack
        (Mem.storeInt dmem (ctx.frameBase + BitVec.ofNat 64 (8 * idx)) 8 v.toInt) := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (array64 ctx.frameBase fw ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem
    sep_ac hmem
  obtain ⟨hld, hst⟩ := mem_storeInt_array64 v hi h1
  refine ⟨hld, ?_⟩
  unfold WpMemInv
  sep_ac hst

theorem wpMemToBytes_eq (mem : List Nat) : JitCommon.memToBytes mem = JitX64.memToBytes mem := rfl

theorem wpMemInv_load_arena {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64}
    {addr w : Nat} (hmem : WpMemInv ctx mem fw remDepth raStack dmem)
    (hlen : mem.length = ctx.arenaLen) (hbd : addr + w ≤ mem.length) :
    Mem.loadInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w =
      some (Int.ofBytes (((JitX64.memToBytes mem).drop addr).take w)) := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (Eq ((JitX64.memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem
    rw [wpMemToBytes_eq] at hmem
    sep_ac hmem
  have hsz : (JitX64.memToBytes mem).length ≤ 2 ^ 64 := by
    rw [memToBytes_length, hlen]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  exact mem_loadInt_bytes_slice hsz (by rw [memToBytes_length]; exact hbd) h1

theorem wpMemInv_store_arena {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64}
    {addr w val : Nat} {v : Int} (hmem : WpMemInv ctx mem fw remDepth raStack dmem)
    (hlen : mem.length = ctx.arenaLen) (hbd : addr + w ≤ mem.length)
    (hv : Int.toBytes w v = Int.toBytes w (val : Int)) :
    (∃ z, Mem.loadInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w = some z) ∧
      WpMemInv ctx (storeLE mem addr val w) fw remDepth raStack
        (Mem.storeInt dmem (ctx.arenaBase + BitVec.ofNat 64 addr) w v) := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have h1 : (Eq ((JitX64.memToBytes mem).At ctx.arenaBase) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ array64 ctx.frameBase fw ⋆
        region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem
    rw [wpMemToBytes_eq] at hmem
    sep_ac hmem
  have hsz : (JitX64.memToBytes mem).length ≤ 2 ^ 64 := by
    rw [memToBytes_length, hlen]
    have ha := hctx.arena_le; dsimp only [maxArenaLen] at ha; omega
  obtain ⟨hld, hst⟩ := mem_storeInt_bytes_slice v hsz (by rw [memToBytes_length]; exact hbd) h1
  refine ⟨⟨_, hld⟩, ?_⟩
  rw [hv, ← memToBytes_storeLE_eq w mem addr val hbd] at hst
  unfold WpMemInv
  rw [wpMemToBytes_eq]
  sep_ac hst

private theorem wp_bv64_sub_add_cancel_right (a b c : BitVec 64) :
    a - (b + c) + c = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  omega

private theorem wp_stack_slot_addr_eq (sp0 : BitVec 64) {maxDepth remDepth k : Nat}
    (hsum : k + (remDepth + 1) = maxDepth + 1) :
    sp0 - BitVec.ofNat 64 (wpStackBound maxDepth) + BitVec.ofNat 64 (8 * remDepth) =
      sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (k + 1)) := by
  have hbound : wpStackBound maxDepth = wpSavedRegsBytes + 8 * (k + 1) + 8 * remDepth := by
    unfold wpStackBound; omega
  rw [hbound, BitVec.ofNat_add]
  exact wp_bv64_sub_add_cancel_right _ _ _

private theorem wp_stack_slot_add8 (sp0 : BitVec 64) (k : Nat) :
    sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (k + 1)) + 8#64 =
      sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * k) := by
  have h1 : wpSavedRegsBytes + 8 * (k + 1) = (wpSavedRegsBytes + 8 * k) + 8 := by omega
  rw [h1, BitVec.ofNat_add]
  exact wp_bv64_sub_add_cancel_right _ _ 8#64

private theorem wp_maxDepth_bound_lt {ctx : WpCtx} (hctx : WpCtxOk ctx) :
    8 * (ctx.m.maxDepth + 1) ≤ 2 ^ 64 := by
  have hmd : ctx.m.maxDepth ≤ maxAllowedDepth := (headerOk_bounds hctx.hdr_ok).2.1
  dsimp only [maxAllowedDepth] at hmd
  omega

theorem wpMemInv_push_ra {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {remDepth : Nat} {raStack : List (BitVec 64)} {dmem : Mem 64}
    (raNew : BitVec 64)
    (hsum : raStack.length + (remDepth + 1) = ctx.m.maxDepth + 1)
    (hmem : WpMemInv ctx mem fw (remDepth + 1) raStack dmem) :
    let sp0 := ctx.sEntry.regs.get64 .rsp
    let addr := sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raStack.length + 1))
    (∃ z, Mem.loadInt dmem addr 8 = some z) ∧
      WpMemInv ctx mem fw remDepth (raNew :: raStack) (Mem.storeInt dmem addr 8 raNew.toInt) := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have hbd : 8 * remDepth + 8 ≤ 2 ^ 64 := by
    have := wp_maxDepth_bound_lt hctx; omega
  have haddr : sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth) +
      BitVec.ofNat 64 (8 * remDepth) =
      sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raStack.length + 1)) :=
    wp_stack_slot_addr_eq sp0 hsum
  have hreg : (region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth + 8) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    unfold WpMemInv at hmem
    have hmul : 8 * (remDepth + 1) = 8 * remDepth + 8 := by omega
    rw [hmul] at hmem
    sep_ac hmem
  have hsplit := sep_mono (fun _ =>
    region_split_add (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) hbd) hreg
  rw [haddr] at hsplit
  have h8 : (region (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raStack.length + 1))) 8 ⋆
      (region (sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth)) (8 * remDepth) ⋆
        Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        array64 (sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack ⋆
        array64 (sp0 - BitVec.ofNat 64 wpSavedRegsBytes) (wpSavedStackWords ctx.sEntry) ⋆
        cell64 sp0 ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    sep_ac hsplit
  obtain ⟨hld, hst⟩ := region_8_store64 _ raNew h8
  refine ⟨hld, ?_⟩
  unfold WpMemInv
  dsimp only [sp0] at hst ⊢
  have hcons :
      array64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raNew :: raStack).length)) (raNew :: raStack) =
      (cell64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raStack.length + 1))) raNew ⋆
        array64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length)) raStack) := by
    simp only [List.length_cons, array64_cons]
    have h8eq : ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raStack.length + 1)) + 8 =
        ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * raStack.length) :=
      wp_stack_slot_add8 (ctx.sEntry.regs.get64 .rsp) raStack.length
    rw [h8eq]
  rw [hcons]
  sep_ac hst

theorem wpMemInv_pop_ra {ctx : WpCtx} (hctx : WpCtxOk ctx) {mem : List Nat}
    {fw : List (BitVec 64)} {remDepth : Nat} {raTop : BitVec 64} {restRa : List (BitVec 64)}
    {dmem : Mem 64}
    (hsum : (raTop :: restRa).length + remDepth = ctx.m.maxDepth + 1)
    (hmem : WpMemInv ctx mem fw remDepth (raTop :: restRa) dmem) :
    let sp0 := ctx.sEntry.regs.get64 .rsp
    let addr := sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1))
    (∃ z, Mem.loadInt dmem addr 8 = some z ∧ BitVec.ofInt 64 z = raTop) ∧
      WpMemInv ctx mem fw (remDepth + 1) restRa dmem := by
  let sp0 := ctx.sEntry.regs.get64 .rsp
  have hsum' : restRa.length + (remDepth + 1) = ctx.m.maxDepth + 1 := by
    simp only [List.length_cons] at hsum; omega
  have hbd : 8 * remDepth + 8 ≤ 2 ^ 64 := by
    have := wp_maxDepth_bound_lt hctx; omega
  have haddr : sp0 - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth) +
      BitVec.ofNat 64 (8 * remDepth) =
      sp0 - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1)) :=
    wp_stack_slot_addr_eq sp0 hsum'
  have hcons :
      array64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (raTop :: restRa).length)) (raTop :: restRa) =
      (cell64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1))) raTop ⋆
        array64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * restRa.length)) restRa) := by
    simp only [List.length_cons, array64_cons]
    have h8eq : ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1)) + 8 =
        ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * restRa.length) :=
      wp_stack_slot_add8 (ctx.sEntry.regs.get64 .rsp) restRa.length
    rw [h8eq]
  unfold WpMemInv at hmem
  dsimp only at hmem
  rw [hcons] at hmem
  dsimp only [sp0] at haddr ⊢
  have hcell : (cell64 (ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1))) raTop ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        region (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
          (8 * remDepth) ⋆
        array64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * restRa.length)) restRa ⋆
        array64 (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes)
          (wpSavedStackWords ctx.sEntry) ⋆
        cell64 (ctx.sEntry.regs.get64 .rsp) ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    sep_ac hmem
  refine ⟨mem_loadInt_cell64 hcell, ?_⟩
  have hpair :
      ((region (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
        (8 * remDepth) ⋆
      cell64 (ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (restRa.length + 1))) raTop) ⋆
      (Eq (ctx.inBs.At ctx.inPtr) ⋆ Eq ((JitCommon.memToBytes mem).At ctx.arenaBase) ⋆
        array64 ctx.frameBase fw ⋆
        array64 (ctx.sEntry.regs.get64 .rsp -
          BitVec.ofNat 64 (wpSavedRegsBytes + 8 * restRa.length)) restRa ⋆
        array64 (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 wpSavedRegsBytes)
          (wpSavedStackWords ctx.sEntry) ⋆
        cell64 (ctx.sEntry.regs.get64 .rsp) ctx.ra.toBitVec ⋆ ctx.frameR)) dmem := by
    sep_ac hmem
  have hjoin := sep_mono (fun _ hp =>
    region_join_add (ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpStackBound ctx.m.maxDepth))
      hbd (by rw [haddr]; exact sep_mono_r (fun _ => cell64_to_region _ _) hp)) hpair
  unfold WpMemInv
  dsimp only
  have hmul : 8 * (remDepth + 1) = 8 * remDepth + 8 := by omega
  rw [hmul]
  sep_ac hjoin

/-! ## 4. Function Prologue Simulation (`sim_wp_zero_locals`, `sim_wpFnPrologue`) -/

private theorem jb_cmpImm0_rcx : jitInstrBytes (iCmpImm0 .rcx) = 4 := rfl
private theorem jb_storeImm64_rdi : jitInstrBytes (iStoreImm64 .rdi 0 0) = 7 := rfl
private theorem jb_addImm64_rdi_8 : jitInstrBytes (iAddImm64 .rdi 8) = 4 := rfl
private theorem jb_subImm64_rcx_1 : jitInstrBytes (iSubImm64 .rcx 1) = 4 := rfl

private theorem sim_wp_zero_locals {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {fnIdx : Nat} {fn : FlatFn0} (hf : getFn? ctx.m.fns fnIdx = some fn)
    {d : Nat} (hd : d ≤ ctx.m.maxDepth) (hnr : fn.numRegs ≤ maxRegs)
    {mem : List Nat} {remDepth : Nat} {raStack : List (BitVec 64)} :
    ∀ (rem idx : Nat) (fw : List (BitVec 64)) (ms : MachineState),
      idx + rem = fn.numRegs →
      fw.length = jitWpFrameBufWords ctx.m.maxDepth →
      ms.pc = ctx.baseAddr + Int64.ofNat
        (wpFnStartOff ctx.m fnIdx + 8 + JitX64.slotDispBytes fn.numArgs) →
      ms.data.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + idx)) →
      ms.data.regs.get64 .rcx = BitVec.ofNat 64 rem →
      ms.data.regs.get64 .rbx = ctx.arenaBase →
      ms.data.regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d) →
      ms.data.regs.get64 .rsp =
        ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (d + 1)) →
      (∀ r ∈ wpUntouchedRegs, ms.data.regs.get64 r = ctx.sEntry.regs.get64 r) →
      WpMemInv ctx mem fw remDepth raStack ms.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr)
        (fun ms' => ∃ fw' : List (BitVec 64),
          fw'.length = jitWpFrameBufWords ctx.m.maxDepth ∧
          (∀ j < jitWpFrameWords * d + idx, fw'[j]? = fw[j]?) ∧
          (∀ r, idx ≤ r → r < fn.numRegs → fw'[jitWpFrameWords * d + r]? = some 0#64) ∧
          ms'.pc = ctx.baseAddr + Int64.ofNat (wpFnStartOff ctx.m fnIdx + wpFnPrologueBytes fn) ∧
          ms'.data.regs.get64 .rbx = ctx.arenaBase ∧
          ms'.data.regs.get64 .r15 = ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * d) ∧
          ms'.data.regs.get64 .rsp =
            ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (d + 1)) ∧
          (∀ r ∈ wpUntouchedRegs, ms'.data.regs.get64 r = ctx.sEntry.regs.get64 r) ∧
          WpMemInv ctx mem fw' remDepth raStack ms'.data.dmem) ms := by
  let cur := wpFnStartOff ctx.m fnIdx
  let checkOff := cur + 8 + JitX64.slotDispBytes fn.numArgs
  let doneOff := checkOff + 30
  have hdone : doneOff = cur + wpFnPrologueBytes fn := by
    dsimp only [doneOff, checkOff, wpFnPrologueBytes, fnPrologueBytes]; omega
  have h01 : cur + jitInstrBytes (iLeaOff64 .rdi .r15 (JitX64.slotOff fn.numArgs)) +
      jitInstrBytes (iMovImm32 .rcx ((fn.numRegs - fn.numArgs) % u32Mod)) = checkOff := by
    rw [jitInstrBytes_iLeaOff64_r15, jitInstrBytes_iMovImm32_rcx]
    dsimp only [checkOff]; omega
  have hat2 : AtByteOff (lowerWpMod ctx.m) 0 checkOff (iCmpImm0 .rcx) := by
    refine lowerWpMod_at_fnPrologue hf ?_
    unfold lowerFnPrologue
    exact atByteOff_tail (atByteOff_step h01 atByteOff_head)
  have hat3 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 4) (iJccRel .z doneOff) := by
    refine lowerWpMod_at_fnPrologue hf ?_
    unfold lowerFnPrologue
    exact atByteOff_tail (atByteOff_step h01 (atByteOff_step (by rw [jb_cmpImm0_rcx])
      atByteOff_head))
  have hat4 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 10) (iStoreImm64 .rdi 0 0) := by
    refine lowerWpMod_at_fnPrologue hf ?_
    unfold lowerFnPrologue
    exact atByteOff_tail (atByteOff_step h01 (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel]) atByteOff_head)))
  have hat5 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 17) (iAddImm64 .rdi 8) := by
    refine lowerWpMod_at_fnPrologue hf ?_
    unfold lowerFnPrologue
    exact atByteOff_tail (atByteOff_step h01 (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_storeImm64_rdi]) atByteOff_head))))
  have hat6 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 21) (iSubImm64 .rcx 1) := by
    refine lowerWpMod_at_fnPrologue hf ?_
    unfold lowerFnPrologue
    exact atByteOff_tail (atByteOff_step h01 (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_storeImm64_rdi])
          (atByteOff_step (by rw [jb_addImm64_rdi_8]) atByteOff_head)))))
  have hat7 : AtByteOff (lowerWpMod ctx.m) 0 (checkOff + 25)
      (iJmpRel (checkOff + 25) checkOff) := by
    refine lowerWpMod_at_fnPrologue hf ?_
    unfold lowerFnPrologue
    exact atByteOff_tail (atByteOff_step h01 (atByteOff_step (by rw [jb_cmpImm0_rcx])
      (atByteOff_step (by rw [jitInstrBytes_iJccRel])
        (atByteOff_step (by rw [jb_storeImm64_rdi])
          (atByteOff_step (by rw [jb_addImm64_rdi_8])
            (atByteOff_step (by rw [jb_subImm64_rcx_1]) atByteOff_head))))))
  intro rem
  induction rem with
  | zero =>
    intro idx fw ms hsum hfwLen hpc hrdi hrcx hrbx hr15 hrsp hu hmem
    have hstep2 := wp_step_cmpImm0 hctx hat2 hpc
    rw [jb_cmpImm0_rcx] at hstep2
    refine wp_ev_step1 hstep2 ?_
    have hstep3 := wp_step_jccRel hctx hat3
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat (checkOff + 4) }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = true := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]; decide
    rw [hzf] at hstep3; simp only [↓reduceIte] at hstep3
    refine wp_ev_step1 hstep3 (.done _ ?_)
    exact ⟨fw, hfwLen, fun _ _ => rfl, fun r hr1 hr2 => by omega,
      by rw [hdone], hrbx, hr15, hrsp, hu, hmem⟩
  | succ rem' ih =>
    intro idx fw ms hsum hfwLen hpc hrdi hrcx hrbx hr15 hrsp hu hmem
    have hstep2 := wp_step_cmpImm0 hctx hat2 hpc
    rw [jb_cmpImm0_rcx] at hstep2
    refine wp_ev_step1 hstep2 ?_
    have hstep3 := wp_step_jccRel hctx hat3
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat (checkOff + 4) }) rfl
    have hzf : CondCode.z.interp (x64SubFlags (ms.data.regs.get64 .rcx) 0#64) = false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff, hrcx]
      apply decide_eq_false
      intro h
      have hn := congrArg BitVec.toNat h
      dsimp only [maxRegs] at hnr
      simp only [BitVec.toNat_ofNat] at hn
      omega
    rw [hzf, jitInstrBytes_iJccRel] at hstep3
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine wp_ev_step1 hstep3 ?_
    let slot := jitWpFrameWords * d + idx
    have hslotLt : slot < fw.length := by
      rw [hfwLen]; unfold jitWpFrameBufWords
      dsimp only [slot, jitWpFrameWords, JitCommon.jitFrameWords, maxRegs] at *
      have := Nat.mul_le_mul_left 256 hd; omega
    obtain ⟨⟨z, hz⟩, hmem1⟩ := wpMemInv_store_frame (idx := slot) 0#64 hmem hslotLt
    have haddr0 : ms.data.regs.get64 .rdi + BitVec.ofNat 64 0 =
        ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
      rw [hrdi]; exact BitVec.add_zero _
    have hstep4 := wp_step_storeImm64 hctx hat4
      (ms := { data := { ms.data with status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64 }
               pc := ctx.baseAddr + Int64.ofNat (checkOff + 10) })
      (by rfl) (by rw [haddr0]; exact hz)
    rw [jb_storeImm64_rdi] at hstep4
    refine wp_ev_step1 hstep4 ?_
    let data1 : MachineData := { ms.data with
      status := x64SubFlags (ms.data.regs.get64 .rcx) 0#64
      dmem := Mem.storeInt ms.data.dmem (ms.data.regs.get64 .rdi + BitVec.ofNat 64 0) 8
        (BitVec.ofNat 64 0).toInt }
    have hmem1' : WpMemInv ctx mem (fw.set slot 0#64) remDepth raStack data1.dmem := by
      dsimp only [data1]; rw [haddr0]; exact hmem1
    have hstep5 := wp_step_addImm64 hctx hat5
      (ms := { data := data1, pc := ctx.baseAddr + Int64.ofNat (checkOff + 17) }) (by rfl)
    rw [jb_addImm64_rdi_8] at hstep5
    refine wp_ev_step1_flags hstep5 (fun sf5 => ?_)
    let data2 : MachineData := { data1 with
      regs := data1.regs.set64 .rdi (data1.regs.get64 .rdi + BitVec.ofNat 64 8)
      status := sf5 }
    have hstep6 := wp_step_subImm64 hctx hat6
      (ms := { data := data2, pc := ctx.baseAddr + Int64.ofNat (checkOff + 21) }) (by rfl)
    rw [jb_subImm64_rcx_1] at hstep6
    refine wp_ev_step1_flags hstep6 (fun sf6 => ?_)
    let data3 : MachineData := { data2 with
      regs := data2.regs.set64 .rcx (data2.regs.get64 .rcx - BitVec.ofNat 64 1)
      status := sf6 }
    have hstep7 := wp_step_jmpRel hctx hat7
      (ms := { data := data3, pc := ctx.baseAddr + Int64.ofNat (checkOff + 25) }) (by rfl)
    refine wp_ev_step1 hstep7 ?_
    have hrdi' : data3.regs.get64 .rdi =
        ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * d + (idx + 1))) := by
      dsimp only [data3, data2, data1]
      rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrdi, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    have hrcx' : data3.regs.get64 .rcx = BitVec.ofNat 64 rem' := by
      dsimp only [data3, data2, data1]
      rw [reg64_get_set_eq, reg64_get_set_ne _ (by decide), hrcx]
      apply BitVec.eq_of_toNat_eq
      dsimp only [maxRegs] at hnr
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have h1 : (rem' + 1) % 2 ^ 64 = rem' + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : rem' % 2 ^ 64 = rem' := Nat.mod_eq_of_lt (by omega)
      have h3 : (1 : Nat) % 2 ^ 64 = 1 := by decide
      rw [h1, h2, h3]; dsimp only [Width.bits]; omega
    have hu3 : ∀ r ∈ wpUntouchedRegs, data3.regs.get64 r = ctx.sEntry.regs.get64 r :=
      wpUntouched_set64 (wpUntouched_set64 hu (by simp)) (by simp)
    have hev := ih (idx + 1) (fw.set slot 0#64)
      { data := data3, pc := ctx.baseAddr + Int64.ofNat checkOff }
      (by omega) (by rw [List.length_set]; exact hfwLen) rfl hrdi' hrcx'
      hrbx hr15 hrsp hu3 hmem1'
    refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
    obtain ⟨fw', hlen', hpre', hzero', hrest⟩ := h
    refine ⟨fw', hlen', ?_, ?_, hrest⟩
    · intro j hj
      rw [hpre' j (by omega), List.getElem?_set_ne (by dsimp only [slot]; omega)]
    · intro r hr1 hr2
      by_cases hreq : r = idx
      · subst hreq
        rw [hpre' slot (by dsimp only [slot]; omega), List.getElem?_set_self hslotLt]
      · exact hzero' r (by omega) hr2

/-- Full 8-instruction Mode-V function-prologue simulation: zeros local virtual registers
`fn.numArgs .. fn.numRegs - 1`, landing at `wpInstrStartOff ctx.m st.fnIdx 0` in `WpStateInv`. -/
theorem sim_wpFnPrologue {ctx : WpCtx} (hctx : WpCtxOk ctx)
    {st : ExecState} {fn : FlatFn0}
    (hfn : getFn? ctx.m.fns st.fnIdx = some fn)
    (hpc0 : st.pc = 0)
    (hregs : st.regs = (st.regs.take fn.numArgs) ++ List.replicate (fn.numRegs - fn.numArgs) 0)
    (hregsLen : st.regs.length = fn.numRegs)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    {fw : List (BitVec 64)} {raStack : List (BitVec 64)} {ms : MachineState}
    (hfwLen : fw.length = jitWpFrameBufWords ctx.m.maxDepth)
    (hargs : ∀ r < fn.numArgs,
      fw[jitWpFrameWords * st.frames.length + r]? = some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hcs : WpCallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length raStack)
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (wpFnStartOff ctx.m st.fnIdx))
    (hrbx : ms.data.regs.get64 .rbx = ctx.arenaBase)
    (hr15 : ms.data.regs.get64 .r15 =
      ctx.frameBase + BitVec.ofNat 64 (jitWpFrameBytes * st.frames.length))
    (hrsp : ms.data.regs.get64 .rsp =
      ctx.sEntry.regs.get64 .rsp -
        BitVec.ofNat 64 (wpSavedRegsBytes + 8 * (st.frames.length + 1)))
    (hu : ∀ r ∈ wpUntouchedRegs, ms.data.regs.get64 r = ctx.sEntry.regs.get64 r)
    (hmem : WpMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) (WpStateInv ctx st) ms := by
  have ⟨hargsLe, hnr⟩ := wpHeaderOk_getFn hctx.hdr_ok hfn
  have hdLe : st.frames.length ≤ ctx.m.maxDepth := by omega
  let cur := wpFnStartOff ctx.m st.fnIdx
  have hat0 : AtByteOff (lowerWpMod ctx.m) 0 cur
      (iLeaOff64 .rdi .r15 (JitX64.slotOff fn.numArgs)) :=
    lowerWpMod_at_fnPrologue hfn (by unfold lowerFnPrologue; exact atByteOff_head)
  have hat1 : AtByteOff (lowerWpMod ctx.m) 0 (cur + 3 + JitX64.slotDispBytes fn.numArgs)
      (iMovImm32 .rcx ((fn.numRegs - fn.numArgs) % u32Mod)) := by
    refine lowerWpMod_at_fnPrologue hfn ?_
    unfold lowerFnPrologue
    exact atByteOff_step (by rw [jitInstrBytes_iLeaOff64_r15]; omega) atByteOff_head
  -- Step 0: LEA rdi, [r15 + slotOff fn.numArgs]
  have hstep0 := wp_step_leaOff64 hctx hat0 hpc
  rw [jitInstrBytes_iLeaOff64_r15] at hstep0
  have hpc1 : cur + (3 + JitX64.slotDispBytes fn.numArgs) =
      cur + 3 + JitX64.slotDispBytes fn.numArgs := by omega
  rw [hpc1] at hstep0
  refine wp_ev_step1 hstep0 ?_
  let data1 : MachineData := { ms.data with
    regs := ms.data.regs.set64 .rdi
      (ms.data.regs.get64 .r15 + BitVec.ofNat 64 (JitX64.slotOff fn.numArgs)) }
  -- Step 1: MOV ecx, (fn.numRegs - fn.numArgs) % u32Mod
  have hstep1 := wp_step_movImm32 hctx hat1
    (ms := { data := data1
             pc := ctx.baseAddr + Int64.ofNat (cur + 3 + JitX64.slotDispBytes fn.numArgs) })
    rfl
  rw [jitInstrBytes_iMovImm32_rcx] at hstep1
  have hpc2 : cur + 3 + JitX64.slotDispBytes fn.numArgs + 5 =
      cur + 8 + JitX64.slotDispBytes fn.numArgs := by omega
  rw [hpc2] at hstep1
  refine wp_ev_step1 hstep1 ?_
  let data2 : MachineData := { data1 with
    regs := data1.regs.set64 .rcx
      (BitVec.ofNat 64 ((fn.numRegs - fn.numArgs) % u32Mod % u32Mod)) }
  have hrdi2 : data2.regs.get64 .rdi =
      ctx.frameBase + BitVec.ofNat 64 (8 * (jitWpFrameWords * st.frames.length + fn.numArgs)) := by
    dsimp only [data2, data1]
    rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hr15,
      slotOff_eq_of_lt (by dsimp only [maxRegs] at hnr; omega)]
    exact wpFrameSlot_addr ctx.frameBase st.frames.length fn.numArgs
  have hrcx2 : data2.regs.get64 .rcx = BitVec.ofNat 64 (fn.numRegs - fn.numArgs) := by
    dsimp only [data2, data1]
    rw [reg64_get_set_eq, Nat.mod_mod,
      Nat.mod_eq_of_lt (by dsimp only [maxRegs, u32Mod] at hnr ⊢; omega)]
  have hu2 : ∀ r ∈ wpUntouchedRegs, data2.regs.get64 r = ctx.sEntry.regs.get64 r :=
    wpUntouched_set64 (wpUntouched_set64 hu (by simp)) (by simp)
  have hev := sim_wp_zero_locals hctx hfn hdLe hnr (fn.numRegs - fn.numArgs) fn.numArgs fw
    { data := data2, pc := ctx.baseAddr + Int64.ofNat (cur + 8 + JitX64.slotDispBytes fn.numArgs) }
    (by omega) hfwLen rfl hrdi2 hrcx2 hrbx hr15 hrsp hu2 hmem
  refine eventually_weaken _ _ _ _ (fun ms' h => ?_) hev
  obtain ⟨fw', hfw'Len, hpre', hzero', hpc', hrbx', hr15', hrsp', hu', hmem'⟩ := h
  have hpcEq : ms'.pc = ctx.baseAddr + Int64.ofNat (wpInstrStartOff ctx.m st.fnIdx st.pc) := by
    rw [hpc', hpc0, wpInstrStartOff_zero hfn]
  have hcs' : WpCallStackRel ctx.m ctx.baseAddr fw' st.frames st.frames.length raStack :=
    hcs.mono_hi (fun i hi => hpre' i (by omega))
  refine ⟨⟨fn, hfn, hregsLen, hnr⟩, hpcEq, hmemLen, hrbx', hr15', hrsp', hu', hdepth,
    fw', raStack, hfw'Len, ?_, hcs', hmem'⟩
  intro r hr
  by_cases hlt : r < fn.numArgs
  · rw [hpre' _ (by omega)]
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

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
