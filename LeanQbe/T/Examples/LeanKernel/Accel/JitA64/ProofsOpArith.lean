/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.StepRules

/-!
# Arithmetic, Bitop, Shift, Cmp, & Memory Opcode Proofs (`JitA64.ProofsOpArith`)

Proves exact `byteStep1` simulation for all 30 `LQB0` opcodes (`0..29`):
- `constLo` (`0`), `constHi` (`1`), `mov` (`2`),
- all 14 64-bit ALU/bitop/shift/cmp ops (`3..16`),
- `load8`/`load32`/`load64` (`17..19`) & `store8`/`store32`/`store64` (`20..22`),
- `jmp` (`23`), `jnz` (`24`), `call` (`25`, including argument-copy loop & callee prologue),
- `ret` (`26`, both root return to `L_ok` and nested return through caller post-call epilogue),
- `sfiCheckMem` (`27`), `sfiCheckDepth` (`28`), `trap` (`29`).

Exports the single-step simulation theorem `sim_stepUnchecked` connecting `SfiWrap.stepUnchecked`
(and `GuardInv`) directly to `Eventually (byteStep1 ctx.img ctx.baseAddr)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.AArch64

public section

/-! ## 1. Small List & Register Helpers -/

theorem setNat_length (xs : List Nat) (i v : Nat) : (setNat xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setNat, ih]

theorem nthNat_setNat_eq : ∀ (xs : List Nat) (i v : Nat),
    i < xs.length → nthNat (setNat xs i v) i = v
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, k + 1, v, hi => nthNat_setNat_eq rest k v (Nat.lt_of_succ_lt_succ hi)

theorem nthNat_setNat_ne : ∀ (xs : List Nat) (i j v : Nat),
    i ≠ j → nthNat (setNat xs i v) j = nthNat xs j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: rest, i + 1, j + 1, v, hne => nthNat_setNat_ne rest i j v (by omega)

theorem storeLE_length (w : Nat) (mem : List Nat) (addr val : Nat) :
    (storeLE mem addr val w).length = mem.length := by
  induction w generalizing mem addr val with
  | zero => rfl
  | succ k ih => simp only [storeLE, ih, setNat_length]

theorem sliceRegs_length (regs : List Nat) (start k : Nat) :
    (sliceRegs regs start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp [sliceRegs, ih]

theorem nthNat_sliceRegs (regs : List Nat) :
    ∀ (start k i : Nat), i < k → nthNat (sliceRegs regs start k) i = nthNat regs (start + i)
  | _, 0, _, hi => by omega
  | start, k + 1, 0, _ => by simp [sliceRegs, nthNat]
  | start, k + 1, i + 1, hi => by
    simp only [sliceRegs, nthNat]
    rw [nthNat_sliceRegs regs (start + 1) k i (by omega),
      show start + 1 + i = start + (i + 1) by omega]

theorem nthNat_append_left {xs ys : List Nat} {i : Nat} (hi : i < xs.length) :
    nthNat (xs ++ ys) i = nthNat xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem bv64_ofNat_mod_u64 (x : Nat) :
    BitVec.ofNat 64 (x % u64Mod) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp [u64Mod]

theorem u64_ofNat_eq_ofBitVec (x : Nat) :
    UInt64.ofNat x = UInt64.ofBitVec (BitVec.ofNat 64 x) := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_ofNat', UInt64.toBitVec_ofBitVec]

/-! ## 2. Shared Virtual-Register Load & Destination-Store Helpers -/

theorem ev_step1_bind {ctx : JitCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : ∀ ms1, ms1 = ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) P ms1) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep hrest

theorem step_load_vreg {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt : XReg}
    {r : Nat} {st : ExecState} {fw : List (BitVec 64)} {ms : MachineState}
    (hget : (lowerMod ctx.m)[k]? = some (iLdr64 rt (.reg .X22) (8 * r)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hx22 : ms.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)))
    (hfwR : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
      some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hmem : JitMemInv ctx st.mem fw ms.data.dmem) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with regs := ms.data.regs.setXReg rt (BitVec.ofNat 64 (nthNat st.regs r)) }
      pc := ctx.baseAddr + Int64.ofNat (4 * (k + 1)) }) := by
  let slot := jitFrameHdrWords + jitFrameWords * st.frames.length + r
  have hslotLt : slot < fw.length := (List.getElem?_eq_some_iff.mp hfwR).1
  have hslotVal : fw[slot] = BitVec.ofNat 64 (nthNat st.regs r) :=
    (List.getElem?_eq_some_iff.mp hfwR).2
  obtain ⟨z, hz, hbv⟩ := jitMemInv_load_frame hmem hslotLt
  have haddr : (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * r) = _
    rw [hx22, UInt64.toBitVec_ofBitVec]
    exact frameSlot_addr ctx.frameBase st.frames.length r
  have hstep := step_ldr64_reg hctx hget hpc (by rw [haddr]; exact hz)
  rw [hbv, hslotVal] at hstep
  exact hstep

theorem sim_store_dst {ctx : JitCtx} (hctx : JitCtxOk ctx) {k : Nat} {rt : XReg}
    {st : ExecState} {dst newVal fuel : Nat} {fw : List (BitVec 64)} {curLr : BitVec 64}
    {ms : MachineState}
    (hget : (lowerMod ctx.m)[k]? = some (iStr64 (.reg rt) (.reg .X22) (8 * dst)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat (4 * k))
    (hnextPc : instrStartIdx ctx.m st.fnIdx (st.pc + 1) = k + 1)
    (hnextGuard : GuardInv ctx.m { st with pc := st.pc + 1, regs := setNat st.regs dst newVal })
    (hdst : dst < st.regs.length)
    (hnr : st.regs.length ≤ maxRegs)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    (hrt : ms.data.regs.getXReg rt = UInt64.ofBitVec (BitVec.ofNat 64 newVal))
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
    (hfwLen : fw.length = jitFrameBufWords ctx.m.maxDepth)
    (hfwRegs : ∀ r < st.regs.length,
      fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hfwLr : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + jitFrameLrSlot]? = some curLr)
    (hcs : CallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length curLr)
    (hmem : JitMemInv ctx st.mem fw ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx { st with pc := st.pc + 1, regs := setNat st.regs dst newVal } fuel) ms := by
  let slot := jitFrameHdrWords + jitFrameWords * st.frames.length + dst
  have hslotLt : slot < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords
    dsimp only [slot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
    have := Nat.mul_le_mul_left 256 (show st.frames.length ≤ ctx.m.maxDepth by omega)
    omega
  obtain ⟨⟨z, hz⟩, hmem'⟩ :=
    jitMemInv_store_frame (idx := slot) (BitVec.ofNat 64 newVal) hmem hslotLt
  have haddr : (ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * dst) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    change ms.data.regs.X22.toBitVec + BitVec.ofNat 64 (8 * dst) = _
    rw [hx22, UInt64.toBitVec_ofBitVec]
    exact frameSlot_addr ctx.frameBase st.frames.length dst
  have hstep := step_str64_reg hctx hget hpc (by rw [haddr]; exact hz)
  refine ev_step1 hstep (.done _ ?_)
  have hvRt : ms.data.regs.getRegOrZr64 (.reg rt) = BitVec.ofNat 64 newVal := by
    change (ms.data.regs.getXReg rt).toBitVec = _; rw [hrt, UInt64.toBitVec_ofBitVec]
  have hmem'' : JitMemInv ctx st.mem (fw.set slot (BitVec.ofNat 64 newVal))
      (Mem.storeInt ms.data.dmem
        ((ms.data.regs.getXReg .X22).toBitVec + BitVec.ofNat 64 (8 * dst)) 8
        (ms.data.regs.getRegOrZr64 (.reg rt)).toInt) := by
    rw [haddr, hvRt]; exact hmem'
  refine ⟨hnextGuard, by simp [hnextPc], hmemLen, hx19, hx20, hx21, hx22, hx23, hx24, hfuelLt,
    hsp, hhi, hdepth,
    fw.set slot (BitVec.ofNat 64 newVal), curLr, by rw [List.length_set]; exact hfwLen, ?_, ?_, ?_,
    hmem''⟩
  · intro r hr
    rw [setNat_length] at hr
    by_cases heq : r = dst
    · subst heq
      rw [List.getElem?_set_self hslotLt, nthNat_setNat_eq st.regs r newVal hdst]
    · rw [List.getElem?_set_ne (by dsimp only [slot]; omega),
        nthNat_setNat_ne st.regs dst r newVal (Ne.symm heq)]
      exact hfwRegs r hr
  · rw [List.getElem?_set_ne (by dsimp only [slot, jitFrameLrSlot, maxRegs] at *; omega)]
    exact hfwLr
  · exact hcs.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [slot]; omega))

/-! ## 3. Per-Opcode Simulation Lemmas (`0..29`) -/

theorem sim_constLo {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .constLo)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (ins.imm % u32Mod) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (ins.imm % u32Mod) } fuel)
      ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iMovz .X9 (ins.imm % 65536) .LSL0) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iMovk .X9 ((ins.imm / 65536) % 65536) .LSL16) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  refine ev_step1 (step_movz hctx (by simpa using hg0) hinv.pc_eq) ?_
  refine ev_step1 (step_movk hctx hg1 rfl) ?_
  have hx9 : UInt64.ofBitVec
      ((((BitVec.ofInt 64 (Int64.ofNat (ins.imm % 65536)).toInt &&& 0xFFFF#64) <<< 0) &&&
        ~~~(0xFFFF#64 <<< 16)) |||
        ((BitVec.ofInt 64 (Int64.ofNat ((ins.imm / 65536) % 65536)).toInt &&& 0xFFFF#64) <<< 16)) =
      UInt64.ofBitVec (BitVec.ofNat 64 (ins.imm % u32Mod)) :=
    congrArg UInt64.ofBitVec (bv64_constLo_eq ins.imm)
  have hhi2 : ∀ (v1 v2 : BitVec 64), ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ((ms.data.regs.setXReg .X9 v1).setXReg .X9 v2).getXReg r = ctx.sEntry.regs.getXReg r :=
    fun _ _ => callee_hi_setXReg (callee_hi_setXReg hinv.callee_hi (by simp)) (by simp)
  exact sim_store_dst hctx hg2 rfl (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.depth_eq hx9 hinv.x19 hinv.x20 hinv.x21 hinv.x22 hinv.x23 hinv.x24 hinv.fuel_lt
    hinv.sp (hhi2 _ _)
    hfwLen hfwRegs hfwLr hcs hmem

theorem sim_constHi {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .constHi)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs ins.dst
          (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst
            (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod) } fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * ins.dst)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iMovk .X9 (ins.imm % 65536) .LSL32) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iMovk .X9 ((ins.imm / 65536) % 65536) .LSL48) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  refine ev_step1 (step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.dst (by omega)) hmem) ?_
  refine ev_step1 (step_movk hctx hg1 rfl) ?_
  refine ev_step1 (step_movk hctx hg2 rfl) ?_
  have hx9 :
      let oldVal := BitVec.ofNat 64 (nthNat st.regs ins.dst)
      let v1 := (oldVal &&& ~~~(0xFFFF#64 <<< 32)) |||
        ((BitVec.ofInt 64 (Int64.ofNat (ins.imm % 65536)).toInt &&& 0xFFFF#64) <<< 32)
      UInt64.ofBitVec ((v1 &&& ~~~(0xFFFF#64 <<< 48)) |||
        ((BitVec.ofInt 64 (Int64.ofNat ((ins.imm / 65536) % 65536)).toInt &&& 0xFFFF#64) <<< 48)) =
      UInt64.ofBitVec (BitVec.ofNat 64
        (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod)) := by
    dsimp only
    rw [bv64_constHi_eq]
    have hmod : (BitVec.ofNat 64 (nthNat st.regs ins.dst)).toNat % u32Mod =
        nthNat st.regs ins.dst % u32Mod := by
      simp only [BitVec.toNat_ofNat]
      dsimp only [u32Mod]; omega
    rw [hmod]
  have hhi3 : ∀ (v1 v2 v3 : BitVec 64), ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      (((ms.data.regs.setXReg .X9 v1).setXReg .X9 v2).setXReg .X9 v3).getXReg r =
        ctx.sEntry.regs.getXReg r :=
    fun _ _ _ => callee_hi_setXReg (callee_hi_setXReg (callee_hi_setXReg hinv.callee_hi (by simp))
      (by simp)) (by simp)
  exact sim_store_dst hctx hg3 rfl (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.depth_eq hx9 hinv.x19 hinv.x20 hinv.x21 hinv.x22 hinv.x23 hinv.x24 hinv.fuel_lt
    hinv.sp (hhi3 _ _ _)
    hfwLen hfwRegs hfwLr hcs hmem

theorem sim_mov {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .mov)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs ins.dst (nthNat st.regs ins.src1 % u64Mod) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst (nthNat st.regs ins.src1 % u64Mod) } fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * ins.src1)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by simp [instrBodyArmLen, hk])]
    simp [lowerInstrBodyAt, hk]
  refine ev_step1 (step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22
    (hfwRegs ins.src1 (by omega)) hmem) ?_
  have hx9 : UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1)) =
      UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs ins.src1 % u64Mod)) :=
    congrArg UInt64.ofBitVec (bv64_ofNat_mod_u64 _).symm
  exact sim_store_dst hctx hg1 rfl (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.depth_eq hx9 hinv.x19 hinv.x20 hinv.x21 hinv.x22 hinv.x23 hinv.x24 hinv.fuel_lt
    hinv.sp
    (callee_hi_setXReg hinv.callee_hi (by simp)) hfwLen hfwRegs hfwLr hcs hmem

private theorem sim_binOp_prefix {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState}
    {src1 src2 fuel : Nat} {fw : List (BitVec 64)} {ms : MachineState} {P : MachineState → Prop}
    (hinv : JitBodyInv ctx st fuel ms)
    (hg0 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 0]? =
      some (iLdr64 .X9 (.reg .X22) (8 * src1)))
    (hg1 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 1]? =
      some (iLdr64 .X10 (.reg .X22) (8 * src2)))
    (hfw1 : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + src1]? =
      some (BitVec.ofNat 64 (nthNat st.regs src1)))
    (hfw2 : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + src2]? =
      some (BitVec.ofNat 64 (nthNat st.regs src2)))
    (hmem : JitMemInv ctx st.mem fw ms.data.dmem)
    (hcont : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr +
        Int64.ofNat (4 * (instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 2)) →
      ms2.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) →
      ms2.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) →
      ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
      ms2.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
      ms2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
      ms2.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) →
      ms2.data.regs.X23 = UInt64.ofNat st.remDepth →
      ms2.data.regs.X24 = UInt64.ofNat fuel →
      ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
      (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
      JitMemInv ctx st.mem fw ms2.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
  refine ev_step1_bind (step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22 hfw1 hmem)
    fun ms1 hms1 => ?_
  have hpc1 :
      ms1.pc = ctx.baseAddr +
        Int64.ofNat (4 * (instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 1)) := by
    rw [hms1]
  have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) := by
    rw [hms1]; rfl
  have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hinv.x19
  have hx20_1 : ms1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms1]; exact hinv.x20
  have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact hinv.x21
  have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms1]; exact hinv.x22
  have hx23_1 : ms1.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms1]; exact hinv.x23
  have hx24_1 : ms1.data.regs.X24 = UInt64.ofNat fuel := by rw [hms1]; exact hinv.x24
  have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms1]; exact hinv.sp
  have hhi1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms1]; exact callee_hi_setXReg hinv.callee_hi (by simp)
  have hmem1 : JitMemInv ctx st.mem fw ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine ev_step1_bind (step_load_vreg hctx hg1 hpc1 hx22_1 hfw2 hmem1) fun ms2 hms2 => ?_
  have hpc2 :
      ms2.pc = ctx.baseAddr +
        Int64.ofNat (4 * (instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 2)) := by
    rw [hms2]
  have hx9_2 : ms2.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) := by
    rw [hms2]; exact hx9_1
  have hx10_2 : ms2.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) := by
    rw [hms2]; rfl
  have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms2]; exact hx19_1
  have hx20_2 : ms2.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms2]; exact hx20_1
  have hx21_2 : ms2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms2]; exact hx21_1
  have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms2]; exact hx22_1
  have hx23_2 : ms2.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms2]; exact hx23_1
  have hx24_2 : ms2.data.regs.X24 = UInt64.ofNat fuel := by rw [hms2]; exact hx24_1
  have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms2]; exact hsp1
  have hhi2 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms2]; exact callee_hi_setXReg hhi1 (by simp)
  have hmem2 : JitMemInv ctx st.mem fw ms2.data.dmem := by rw [hms2]; exact hmem1
  clear hms2
  exact hcont ms2 hpc2 hx9_2 hx10_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hsp2 hhi2
    hmem2

private theorem sim_binOp_alu4 {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {op dst src1 src2 imm fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨op, dst, src1, src2, imm⟩)
    (hlen : instrBodyArmLen ⟨op, dst, src1, src2, imm⟩ = 4)
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs dst
          (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) })
    (hg0 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 0]? =
      some (iLdr64 .X9 (.reg .X22) (8 * src1)))
    (hg1 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 1]? =
      some (iLdr64 .X10 (.reg .X22) (8 * src2)))
    (hg3 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 3]? =
      some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)))
    (hmid : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr +
        Int64.ofNat (4 * (instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 2)) →
      ms2.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) →
      ms2.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) →
      byteStep1 ctx.img ctx.baseAddr ms2 (· = {
        data := { ms2.data with
          regs := ms2.data.regs.setXReg .X9
            (BitVec.ofNat 64
              (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) }
        pc := ctx.baseAddr +
          Int64.ofNat (4 * (instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 3)) })) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) } fuel)
      ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  unfold instrArmLen at hnextIdx; rw [hlen] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  refine sim_binOp_prefix hctx hinv hg0 hg1 (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega))
    hmem
    fun ms2 hpc2 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi
      hmem2 => ?_
  refine ev_step1_bind (hmid ms2 hpc2 hx9 hx10) fun ms3 hms3 => ?_
  have hpc3 :
      ms3.pc = ctx.baseAddr +
        Int64.ofNat (4 * (instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 3)) := by
    rw [hms3]
  have hx9_3 : ms3.data.regs.getXReg .X9 =
      UInt64.ofBitVec (BitVec.ofNat 64
        (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) := by
    rw [hms3]; rfl
  have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms3]; exact hx19
  have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms3]; exact hx20
  have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms3]; exact hx21
  have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms3]; exact hx22
  have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms3]; exact hx23
  have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by rw [hms3]; exact hx24
  have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms3]; exact hsp
  have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3]; exact callee_hi_setXReg hhi (by simp)
  have hmem3 : JitMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  exact sim_store_dst hctx hg3 hpc3 (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.depth_eq hx9_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hinv.fuel_lt hsp3 hhi3
    hfwLen hfwRegs hfwLr hcs hmem3

private theorem sim_binOp_umod {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {dst src1 src2 imm fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨7, dst, src1, src2, imm⟩)
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs dst
          (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) } fuel)
      ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hlen : instrBodyArmLen ⟨7, dst, src1, src2, imm⟩ = 5 := rfl
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  unfold instrArmLen at hnextIdx; rw [hlen] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by rw [hlen]; omega)]; rfl
  have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by rw [hlen]; omega)]; rfl
  have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iUdivReg .X11 .X9 .X10) := by
    rw [lowerMod_instrBody_getElem? hf hi (by rw [hlen]; omega)]; rfl
  have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iMsubReg .X9 .X11 .X10 .X9) := by
    rw [lowerMod_instrBody_getElem? hf hi (by rw [hlen]; omega)]; rfl
  have hg4 : (lowerMod ctx.m)[cur + 4]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
    rw [lowerMod_instrBody_getElem? hf hi (by rw [hlen]; omega)]; rfl
  refine sim_binOp_prefix hctx hinv hg0 hg1 (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega))
    hmem
    fun ms2 hpc2 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi
      hmem2 => ?_
  refine ev_step1_bind (step_udivReg hctx hg2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
  have hx9_3 : ms3.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) := by
    rw [hms3]; exact hx9
  have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) := by
    rw [hms3]; exact hx10
  have hx11_3 : ms3.data.regs.X11 = UInt64.ofBitVec
      (if BitVec.ofNat 64 (nthNat st.regs src2) == 0#64 then 0#64
       else BitVec.ofNat 64 (nthNat st.regs src1) / BitVec.ofNat 64 (nthNat st.regs src2)) := by
    rw [hms3]; dsimp only
    change UInt64.ofBitVec (if ms2.data.regs.X10.toBitVec == 0#64 then 0#64
      else ms2.data.regs.X9.toBitVec / ms2.data.regs.X10.toBitVec) = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
  have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms3]; exact hx19
  have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms3]; exact hx20
  have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms3]; exact hx21
  have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms3]; exact hx22
  have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms3]; exact hx23
  have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by rw [hms3]; exact hx24
  have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms3]; exact hsp
  have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms3]; exact callee_hi_setXReg hhi (by simp)
  have hmem3 : JitMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  refine ev_step1_bind (step_msubReg hctx hg3 hpc3) fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 4)) := by rw [hms4]
  have hx9_4 : ms4.data.regs.getXReg .X9 =
      UInt64.ofBitVec (BitVec.ofNat 64
        (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) := by
    rw [hms4]; dsimp only
    change UInt64.ofBitVec
      (ms3.data.regs.X9.toBitVec - ms3.data.regs.X11.toBitVec * ms3.data.regs.X10.toBitVec) = _
    rw [hx9_3, hx10_3, hx11_3, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec,
      UInt64.toBitVec_ofBitVec]
    apply congrArg UInt64.ofBitVec
    simpa [evalBinOp, Nat.mod_mod] using bv64_umod_eq (nthNat st.regs src1) (nthNat st.regs src2)
  have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms4]; exact hx19_3
  have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms4]; exact hx20_3
  have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms4]; exact hx21_3
  have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms4]; exact hx22_3
  have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms4]; exact hx23_3
  have hx24_4 : ms4.data.regs.X24 = UInt64.ofNat fuel := by rw [hms4]; exact hx24_3
  have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms4]; exact hsp3
  have hhi4 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms4]; exact callee_hi_setXReg hhi3 (by simp)
  have hmem4 : JitMemInv ctx st.mem fw ms4.data.dmem := by rw [hms4]; exact hmem3
  clear hms4
  exact sim_store_dst hctx hg4 hpc4 (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.depth_eq hx9_4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hinv.fuel_lt hsp4 hhi4
    hfwLen hfwRegs hfwLr hcs hmem4

private theorem sim_binOp_cmp {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {op dst src1 src2 imm fuel : Nat} {cc : CondCode} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨op, dst, src1, src2, imm⟩)
    (hlen : instrBodyArmLen ⟨op, dst, src1, src2, imm⟩ = 5)
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs dst
          (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) })
    (hg0 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 0]? =
      some (iLdr64 .X9 (.reg .X22) (8 * src1)))
    (hg1 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 1]? =
      some (iLdr64 .X10 (.reg .X22) (8 * src2)))
    (hg2 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 2]? =
      some (iSubsReg .XZR .X9 .X10))
    (hg3 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 3]? =
      some (iCset .X9 cc))
    (hg4 : (lowerMod ctx.m)[instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen + 4]? =
      some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)))
    (hres :
      (if cc.interp (StatusFlags.subs
            (BitVec.ofNat 64 (nthNat st.regs src1) - BitVec.ofNat 64 (nthNat st.regs src2))
            (BitVec.ofNat 64 (nthNat st.regs src1)) (BitVec.ofNat 64 (nthNat st.regs src2)))
       then 0#64 else 0#64 + 1#64) =
      BitVec.ofNat 64
        (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) } fuel)
      ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  unfold instrArmLen at hnextIdx; rw [hlen] at hnextIdx
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  refine sim_binOp_prefix hctx hinv hg0 hg1 (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega))
    hmem
    fun ms2 hpc2 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi
      hmem2 => ?_
  refine ev_step1_bind (step_subsReg hctx hg2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
  have hst3 : ms3.data.status = StatusFlags.subs
      (BitVec.ofNat 64 (nthNat st.regs src1) - BitVec.ofNat 64 (nthNat st.regs src2))
      (BitVec.ofNat 64 (nthNat st.regs src1)) (BitVec.ofNat 64 (nthNat st.regs src2)) := by
    rw [hms3]; dsimp only
    change StatusFlags.subs (ms2.data.regs.X9.toBitVec - ms2.data.regs.X10.toBitVec)
      ms2.data.regs.X9.toBitVec ms2.data.regs.X10.toBitVec = _
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
  have hregs3 : ms3.data.regs = ms2.data.regs := by rw [hms3]; rfl
  have hmem3 : JitMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem2
  clear hms3
  refine ev_step1_bind (step_cset hctx hg3 hpc3) fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 4)) := by rw [hms4]
  have hx9_4 : ms4.data.regs.getXReg .X9 =
      UInt64.ofBitVec (BitVec.ofNat 64
        (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) := by
    rw [hms4]; dsimp only
    change UInt64.ofBitVec (if cc.interp ms3.data.status then 0#64 else 0#64 + 1#64) = _
    rw [hst3, hres]
  have hx19_4 : ms4.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hx19
  have hx20_4 : ms4.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hx20
  have hx21_4 : ms4.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hx21
  have hx22_4 : ms4.data.regs.X22 = UInt64.ofBitVec
      (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hx22
  have hx23_4 : ms4.data.regs.X23 = UInt64.ofNat st.remDepth := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hx23
  have hx24_4 : ms4.data.regs.X24 = UInt64.ofNat fuel := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hx24
  have hsp4 : ms4.data.regs.SP = UInt64.ofBitVec
      (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by
    rw [hms4]; dsimp only; rw [hregs3]; exact hsp
  have hhi4 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
      ms4.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
    rw [hms4]; dsimp only; rw [hregs3]; exact callee_hi_setXReg hhi (by simp)
  have hmem4 : JitMemInv ctx st.mem fw ms4.data.dmem := by rw [hms4]; exact hmem3
  clear hms4
  exact sim_store_dst hctx hg4 hpc4 (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.depth_eq hx9_4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hinv.fuel_lt hsp4 hhi4
    hfwLen hfwRegs hfwLr hcs hmem4

theorem sim_binOp {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .binOp)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs ins.dst
          (evalBinOp ins.op (nthNat st.regs ins.src1 % u64Mod)
            (nthNat st.regs ins.src2 % u64Mod)) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst
            (evalBinOp ins.op (nthNat st.regs ins.src1 % u64Mod)
              (nthNat st.regs ins.src2 % u64Mod)) } fuel)
      ms := by
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hopRange : 3 ≤ ins.op ∧ ins.op ≤ 16 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
    | 0 | 1 | 2 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | n + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hval hnextGuard hopRange ⊢
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  let a := nthNat st.regs src1
  let b := nthNat st.regs src2
  have hopCases : op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨
      op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 := by omega
  rcases hopCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · -- op 3: add
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_addReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec + ms2.data.regs.X10.toBitVec) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_add_eq] at hs
  · -- op 4: sub
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iSubReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_subReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec - ms2.data.regs.X10.toBitVec) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_sub_eq] at hs
  · -- op 5: mul
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iMulReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_mulReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec * ms2.data.regs.X10.toBitVec + 0#64) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_mul_eq] at hs
  · -- op 6: udiv
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iUdivReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_udivReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (if ms2.data.regs.X10.toBitVec == 0#64 then 0#64
               else ms2.data.regs.X9.toBitVec / ms2.data.regs.X10.toBitVec) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_udiv_eq] at hs
  · -- op 7: umod
    exact sim_binOp_umod hctx hinv hf hi (by omega) (by omega) (by omega) hnextGuard
  · -- op 8: and
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAndReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_andReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec &&& ms2.data.regs.X10.toBitVec) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_land_eq] at hs
  · -- op 9: or
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iOrrReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_orrReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec ||| ms2.data.regs.X10.toBitVec) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_lor_eq] at hs
  · -- op 10: xor
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iEorReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_eorReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec ^^^ ms2.data.regs.X10.toBitVec) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_xor_eq] at hs
  · -- op 11: shl
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iLslvReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_lslvReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec <<< (ms2.data.regs.X10.toBitVec.toNat % 64)) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_shl_eq] at hs
  · -- op 12: lshr
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iLsrvReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_lsrvReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec.ushiftRight (ms2.data.regs.X10.toBitVec.toNat % 64)) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_lshr_eq] at hs
  · -- op 13: ashr
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAsrvReg .X9 .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    exact sim_binOp_alu4 hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg3 fun ms2 hpc2 hx9 hx10 => by
        have hs := step_asrvReg hctx hg2 hpc2
        change byteStep1 ctx.img ctx.baseAddr ms2 (· = {
          data := { ms2.data with
            regs := ms2.data.regs.setXReg .X9
              (ms2.data.regs.X9.toBitVec.sshiftRight (ms2.data.regs.X10.toBitVec.toNat % 64)) }
          pc := _ }) at hs
        rwa [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, bv64_ashr_eq] at hs
  · -- op 14: ceq
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 5; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 5; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 5; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iCset .X9 .NE) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 5; decide)]; rfl
    have hg4 : (lowerMod ctx.m)[cur + 4]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 4 < 5; decide)]; rfl
    exact sim_binOp_cmp hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg2 hg3 hg4 (by simpa [evalBinOp, Nat.mod_mod] using bv64_subs_ceq_eq a b)
  · -- op 15: cult
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 5; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 5; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 5; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iCset .X9 .CS) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 5; decide)]; rfl
    have hg4 : (lowerMod ctx.m)[cur + 4]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 4 < 5; decide)]; rfl
    exact sim_binOp_cmp hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg2 hg3 hg4 (by simpa [evalBinOp, Nat.mod_mod] using bv64_subs_cult_eq a b)
  · -- op 16: cslt
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 5; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 5; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iSubsReg .XZR .X9 .X10) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 5; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iCset .X9 .GE) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 5; decide)]; rfl
    have hg4 : (lowerMod ctx.m)[cur + 4]? = some (iStr64 (.reg .X9) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 4 < 5; decide)]; rfl
    exact sim_binOp_cmp hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      hg0 hg1 hg2 hg3 hg4 (bv64_subs_cslt_eq a b)

theorem sim_load {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .load)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs ins.dst
          (loadLE st.mem (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op)) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs ins.dst
            (loadLE st.mem (nthNat st.regs ins.src1 % u64Mod) (memOpWidth ins.op)) } fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  obtain ⟨fn', ins', hfn', hins', hrl, _, hmemGuard, _⟩ := hinv.guard
  rw [hf] at hfn'; cases hfn'
  rw [hi] at hins'; cases hins'
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  have hbdBool := hmemGuard (by unfold isMemOp; rw [hk])
  have hbd : nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length := by
    unfold inBounds at hbdBool
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbdBool
    omega
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  have hopCases : ins.op = 17 ∨ ins.op = 18 ∨ ins.op = 19 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 17 | 18 | 19 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | n + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hval hnextGuard hnextIdx hbd hopCases ⊢
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  let addr := nthNat st.regs src1 % u64Mod
  have haddrEq :
      (ctx.arenaBase + BitVec.ofNat 64 (nthNat st.regs src1)) + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, ← bv64_ofNat_mod_u64]
  have execAddr : ∀ (hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)))
      (hg1 : (lowerMod ctx.m)[cur + 1]? = some (iAddReg .X9 .X19 .X9))
      {P : MachineState → Prop},
      (∀ ms2 : MachineState,
        ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) →
        ms2.data.regs.X9 = UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (nthNat st.regs src1)) →
        ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
        ms2.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
        ms2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
        ms2.data.regs.X22 = UInt64.ofBitVec
          (ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) →
        ms2.data.regs.X23 = UInt64.ofNat st.remDepth →
        ms2.data.regs.X24 = UInt64.ofNat fuel →
        ms2.data.regs.SP = UInt64.ofBitVec
          (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
        (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
          ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
        JitMemInv ctx st.mem fw ms2.data.dmem →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro hg0 hg1 _ hcont
    refine ev_step1_bind (step_load_vreg hctx (by simpa using hg0) hinv.pc_eq hinv.x22
      (hfwRegs src1 (by omega)) hmem) fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 1)) := by rw [hms1]
    have hx9_1 : ms1.data.regs.X9 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src1)) := by
      rw [hms1]; rfl
    have hx19_1 : ms1.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms1]; exact hinv.x19
    have hx20_1 : ms1.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms1]; exact hinv.x20
    have hx21_1 : ms1.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms1]; exact hinv.x21
    have hx22_1 : ms1.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms1]; exact hinv.x22
    have hx23_1 : ms1.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms1]; exact hinv.x23
    have hx24_1 : ms1.data.regs.X24 = UInt64.ofNat fuel := by rw [hms1]; exact hinv.x24
    have hsp1 : ms1.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms1]; exact hinv.sp
    have hhi1 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms1.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms1]; exact callee_hi_setXReg hinv.callee_hi (by simp)
    have hmem1 : JitMemInv ctx st.mem fw ms1.data.dmem := by rw [hms1]; exact hmem
    clear hms1
    refine ev_step1_bind (step_addReg hctx hg1 hpc1) fun ms2 hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 2)) := by rw [hms2]
    have hx9_2 : ms2.data.regs.X9 =
        UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (nthNat st.regs src1)) := by
      rw [hms2]; dsimp only
      change UInt64.ofBitVec (ms1.data.regs.X19.toBitVec + ms1.data.regs.X9.toBitVec) = _
      rw [hx19_1, hx9_1, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    have hx19_2 : ms2.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms2]; exact hx19_1
    have hx20_2 : ms2.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms2]; exact hx20_1
    have hx21_2 : ms2.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms2]; exact hx21_1
    have hx22_2 : ms2.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms2]; exact hx22_1
    have hx23_2 : ms2.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms2]; exact hx23_1
    have hx24_2 : ms2.data.regs.X24 = UInt64.ofNat fuel := by rw [hms2]; exact hx24_1
    have hsp2 : ms2.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms2]; exact hsp1
    have hhi2 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms2.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms2]; exact callee_hi_setXReg hhi1 (by simp)
    have hmem2 : JitMemInv ctx st.mem fw ms2.data.dmem := by rw [hms2]; exact hmem1
    clear hms2
    exact hcont ms2 hpc2 hx9_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hsp2 hhi2 hmem2
  rcases hopCases with rfl | rfl | rfl
  · -- load8 (op 17, w = 1)
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iAddReg .X9 .X19 .X9) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iLdrb .X10 (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X10) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    refine execAddr hg0 hg1 fun ms2 hpc2 hx9 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem2 => ?_
    have hld := jitMemInv_load_arena hctx hmem2 hinv.mem_len (w := 1) (addr := addr) hbd
    refine ev_step1_bind (step_ldrb_reg hctx hg2 hpc2 (by
      change Mem.loadInt ms2.data.dmem (ms2.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 1 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, haddrEq]; exact hld)) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
    have hx10_3 : ms3.data.regs.getXReg .X10 =
        UInt64.ofBitVec (BitVec.ofNat 64 (loadLE st.mem addr 1)) := by
      rw [hms3]; dsimp only
      exact congrArg UInt64.ofBitVec (bv_ofBytes_memToBytes_eq_loadLE (w := 1) (by decide) hbd)
    exact sim_store_dst hctx hg3 hpc3 (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.depth_eq hx10_3 (by rw [hms3]; exact hx19) (by rw [hms3]; exact hx20)
      (by rw [hms3]; exact hx21) (by rw [hms3]; exact hx22) (by rw [hms3]; exact hx23)
      (by rw [hms3]; exact hx24) hinv.fuel_lt (by rw [hms3]; exact hsp)
      (by rw [hms3]; exact callee_hi_setXReg hhi (by simp))
      hfwLen hfwRegs hfwLr hcs (by rw [hms3]; exact hmem2)
  · -- load32 (op 18, w = 4)
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iAddReg .X9 .X19 .X9) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iLdr32 .X10 (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X10) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    refine execAddr hg0 hg1 fun ms2 hpc2 hx9 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem2 => ?_
    have hld := jitMemInv_load_arena hctx hmem2 hinv.mem_len (w := 4) (addr := addr) hbd
    refine ev_step1_bind (step_ldr32_reg hctx hg2 hpc2 (by
      change Mem.loadInt ms2.data.dmem (ms2.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 4 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, haddrEq]; exact hld)) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
    have hx10_3 : ms3.data.regs.getXReg .X10 =
        UInt64.ofBitVec (BitVec.ofNat 64 (loadLE st.mem addr 4)) := by
      rw [hms3]; dsimp only
      exact congrArg UInt64.ofBitVec (bv_ofBytes_memToBytes_eq_loadLE (w := 4) (by decide) hbd)
    exact sim_store_dst hctx hg3 hpc3 (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.depth_eq hx10_3 (by rw [hms3]; exact hx19) (by rw [hms3]; exact hx20)
      (by rw [hms3]; exact hx21) (by rw [hms3]; exact hx22) (by rw [hms3]; exact hx23)
      (by rw [hms3]; exact hx24) hinv.fuel_lt (by rw [hms3]; exact hsp)
      (by rw [hms3]; exact callee_hi_setXReg hhi (by simp))
      hfwLen hfwRegs hfwLr hcs (by rw [hms3]; exact hmem2)
  · -- load64 (op 19, w = 8)
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iAddReg .X9 .X19 .X9) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iLdr64 .X10 (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X10) (.reg .X22) (8 * dst)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    refine execAddr hg0 hg1 fun ms2 hpc2 hx9 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem2 => ?_
    have hld := jitMemInv_load_arena hctx hmem2 hinv.mem_len (w := 8) (addr := addr) hbd
    refine ev_step1_bind (step_ldr64_reg hctx hg2 hpc2 (by
      change Mem.loadInt ms2.data.dmem (ms2.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 8 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, haddrEq]; exact hld)) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
    have hx10_3 : ms3.data.regs.getXReg .X10 =
        UInt64.ofBitVec (BitVec.ofNat 64 (loadLE st.mem addr 8)) := by
      rw [hms3]; dsimp only
      have hz := bv_ofBytes_memToBytes_eq_loadLE (w := 8) (by decide) hbd
      exact congrArg UInt64.ofBitVec (by simpa using hz)
    exact sim_store_dst hctx hg3 hpc3 (by omega) hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.depth_eq hx10_3 (by rw [hms3]; exact hx19) (by rw [hms3]; exact hx20)
      (by rw [hms3]; exact hx21) (by rw [hms3]; exact hx22) (by rw [hms3]; exact hx23)
      (by rw [hms3]; exact hx24) hinv.fuel_lt (by rw [hms3]; exact hsp)
      (by rw [hms3]; exact callee_hi_setXReg hhi (by simp))
      hfwLen hfwRegs hfwLr hcs (by rw [hms3]; exact hmem2)

theorem sim_store {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {ins : Instr0} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ins)
    (hk : opKind ins.op = .store)
    (hval : instrValidRaw ctx.m.fns fn ins = true)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        mem := storeLE st.mem (nthNat st.regs ins.src1 % u64Mod)
          (nthNat st.regs ins.src2 % u64Mod) (memOpWidth ins.op) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          mem := storeLE st.mem (nthNat st.regs ins.src1 % u64Mod)
            (nthNat st.regs ins.src2 % u64Mod) (memOpWidth ins.op) } fuel) ms := by
  obtain ⟨fn', ins', hfn', hins', hrl, _, hmemGuard, _⟩ := hinv.guard
  rw [hf] at hfn'; cases hfn'
  rw [hi] at hins'; cases hins'
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hnextIdx := (instrStartIdx_bound hf hi).2.2
  simp only [instrArmLen, instrBodyArmLen, hk] at hnextIdx
  have hbdBool := hmemGuard (by unfold isMemOp; rw [hk])
  have hbd : nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length := by
    unfold inBounds at hbdBool
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbdBool
    omega
  obtain ⟨fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, hmem⟩ := hinv.fw_ex
  have hopCases : ins.op = 20 ∨ ins.op = 21 ∨ ins.op = 22 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 20 | 21 | 22 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 17 | 18 | 19 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | n + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hval hnextGuard hnextIdx hbd hopCases ⊢
  let cur := instrStartIdx ctx.m st.fnIdx st.pc + jitFuelPrefixLen
  let addr := nthNat st.regs src1 % u64Mod
  let val := nthNat st.regs src2 % u64Mod
  have haddrEq :
      (ctx.arenaBase + BitVec.ofNat 64 (nthNat st.regs src1)) + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, ← bv64_ofNat_mod_u64]
  have hvalNat : (BitVec.ofNat 64 (nthNat st.regs src2)).toNat = val := by
    simp [val, u64Mod]
  have hpcNext : cur + 3 + 1 = instrStartIdx ctx.m st.fnIdx (st.pc + 1) := by
    dsimp only [cur]; omega
  have execPrefix :
      ∀ (hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)))
        (hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)))
        (hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X19 .X9))
        {P : MachineState → Prop},
        (∀ ms3 : MachineState,
          ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) →
          ms3.data.regs.X9 =
            UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (nthNat st.regs src1)) →
          ms3.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) →
          ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase →
          ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen →
          ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase →
          ms3.data.regs.X22 = UInt64.ofBitVec
            (ctx.frameBase +
              BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) →
          ms3.data.regs.X23 = UInt64.ofNat st.remDepth →
          ms3.data.regs.X24 = UInt64.ofNat fuel →
          ms3.data.regs.SP = UInt64.ofBitVec
            (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) →
          (∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
            ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r) →
          JitMemInv ctx st.mem fw ms3.data.dmem →
          Eventually (byteStep1 ctx.img ctx.baseAddr) P ms3) →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro hg0 hg1 hg2 _ hcont
    refine sim_binOp_prefix hctx hinv hg0 hg1
      (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
      fun ms2 hpc2 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi
      hmem2 => ?_
    refine ev_step1_bind (step_addReg hctx hg2 hpc2) fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (4 * (cur + 3)) := by rw [hms3]
    have hx9_3 : ms3.data.regs.X9 =
        UInt64.ofBitVec (ctx.arenaBase + BitVec.ofNat 64 (nthNat st.regs src1)) := by
      rw [hms3]; dsimp only
      change UInt64.ofBitVec (ms2.data.regs.X19.toBitVec + ms2.data.regs.X9.toBitVec) = _
      rw [hx19, hx9, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
    have hx10_3 : ms3.data.regs.X10 = UInt64.ofBitVec (BitVec.ofNat 64 (nthNat st.regs src2)) := by
      rw [hms3]; exact hx10
    have hx19_3 : ms3.data.regs.X19 = UInt64.ofBitVec ctx.arenaBase := by rw [hms3]; exact hx19
    have hx20_3 : ms3.data.regs.X20 = UInt64.ofNat ctx.arenaLen := by rw [hms3]; exact hx20
    have hx21_3 : ms3.data.regs.X21 = UInt64.ofBitVec ctx.frameBase := by rw [hms3]; exact hx21
    have hx22_3 : ms3.data.regs.X22 = UInt64.ofBitVec
        (ctx.frameBase +
          BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)) := by
      rw [hms3]; exact hx22
    have hx23_3 : ms3.data.regs.X23 = UInt64.ofNat st.remDepth := by rw [hms3]; exact hx23
    have hx24_3 : ms3.data.regs.X24 = UInt64.ofNat fuel := by rw [hms3]; exact hx24
    have hsp3 : ms3.data.regs.SP = UInt64.ofBitVec
        (ctx.sEntry.regs.SP.toBitVec - BitVec.ofNat 64 jitStackBound) := by rw [hms3]; exact hsp
    have hhi3 : ∀ r ∈ [XReg.X25, .X26, .X27, .X28, .X29],
        ms3.data.regs.getXReg r = ctx.sEntry.regs.getXReg r := by
      rw [hms3]; exact callee_hi_setXReg hhi (by simp)
    have hmem3 : JitMemInv ctx st.mem fw ms3.data.dmem := by rw [hms3]; exact hmem2
    clear hms3
    exact hcont ms3 hpc3 hx9_3 hx10_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hsp3 hhi3
      hmem3
  rcases hopCases with rfl | rfl | rfl
  · -- store8 (op 20, w = 1)
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X19 .X9) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStrb .X10 (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    refine execPrefix hg0 hg1 hg2
      fun ms3 hpc3 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem3 => ?_
    have hv : Int.toBytes 1 (((BitVec.ofNat 64 (nthNat st.regs src2)).take 32).take 8).toInt =
        Int.toBytes 1 (val : Int) := by
      rw [toBytes1_take8, hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := jitMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine ev_step1 (step_strb_reg hctx hg3 hpc3 (by
      change Mem.loadInt ms3.data.dmem (ms3.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 1 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, haddrEq]; exact hz)) (.done _ ?_)
    refine ⟨hnextGuard, by rw [hpcNext], by rw [storeLE_length]; exact hinv.mem_len,
      hx19, hx20, hx21, hx22, hx23, hx24, hinv.fuel_lt, hsp, hhi, hinv.depth_eq,
      fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, ?_⟩
    change JitMemInv ctx (storeLE st.mem addr val 1) fw
      (Mem.storeInt ms3.data.dmem (ms3.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 1
        ((ms3.data.regs.X10.toBitVec.take 32).take 8).toInt)
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, haddrEq]; exact hmem'
  · -- store32 (op 21, w = 4)
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X19 .X9) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr32 .X10 (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    refine execPrefix hg0 hg1 hg2
      fun ms3 hpc3 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem3 => ?_
    have hv : Int.toBytes 4 ((BitVec.ofNat 64 (nthNat st.regs src2)).take 32).toInt =
        Int.toBytes 4 (val : Int) := by
      rw [toBytes4_take32, hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := jitMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine ev_step1 (step_str32_reg hctx hg3 hpc3 (by
      change Mem.loadInt ms3.data.dmem (ms3.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 4 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, haddrEq]; exact hz)) (.done _ ?_)
    refine ⟨hnextGuard, by rw [hpcNext], by rw [storeLE_length]; exact hinv.mem_len,
      hx19, hx20, hx21, hx22, hx23, hx24, hinv.fuel_lt, hsp, hhi, hinv.depth_eq,
      fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, ?_⟩
    change JitMemInv ctx (storeLE st.mem addr val 4) fw
      (Mem.storeInt ms3.data.dmem (ms3.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 4
        (ms3.data.regs.X10.toBitVec.take 32).toInt)
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, haddrEq]; exact hmem'
  · -- store64 (op 22, w = 8)
    have hg0 : (lowerMod ctx.m)[cur + 0]? = some (iLdr64 .X9 (.reg .X22) (8 * src1)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 0 < 4; decide)]; rfl
    have hg1 : (lowerMod ctx.m)[cur + 1]? = some (iLdr64 .X10 (.reg .X22) (8 * src2)) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 1 < 4; decide)]; rfl
    have hg2 : (lowerMod ctx.m)[cur + 2]? = some (iAddReg .X9 .X19 .X9) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 2 < 4; decide)]; rfl
    have hg3 : (lowerMod ctx.m)[cur + 3]? = some (iStr64 (.reg .X10) (.reg .X9) 0) := by
      rw [lowerMod_instrBody_getElem? hf hi (by change 3 < 4; decide)]; rfl
    refine execPrefix hg0 hg1 hg2
      fun ms3 hpc3 hx9 hx10 hx19 hx20 hx21 hx22 hx23 hx24 hsp hhi hmem3 => ?_
    have hv : Int.toBytes 8 (BitVec.ofNat 64 (nthNat st.regs src2)).toInt =
        Int.toBytes 8 (val : Int) := by
      rw [toBytes_bv_eq_nat (w := 8), hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := jitMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine ev_step1 (step_str64_reg hctx hg3 hpc3 (by
      change Mem.loadInt ms3.data.dmem (ms3.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 8 = _
      rw [hx9, UInt64.toBitVec_ofBitVec, haddrEq]; exact hz)) (.done _ ?_)
    refine ⟨hnextGuard, by rw [hpcNext], by rw [storeLE_length]; exact hinv.mem_len,
      hx19, hx20, hx21, hx22, hx23, hx24, hinv.fuel_lt, hsp, hhi, hinv.depth_eq,
      fw, curLr, hfwLen, hfwRegs, hfwLr, hcs, ?_⟩
    change JitMemInv ctx (storeLE st.mem addr val 8) fw
      (Mem.storeInt ms3.data.dmem (ms3.data.regs.X9.toBitVec + BitVec.ofNat 64 0) 8
        ms3.data.regs.X10.toBitVec.toInt)
    rw [hx9, hx10, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, haddrEq]; exact hmem'


end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
