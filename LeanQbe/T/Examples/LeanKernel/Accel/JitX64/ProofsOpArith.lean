/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.StepRules

/-!
# Arithmetic, Bitop, Shift, Cmp, & Memory Opcode Proofs (`JitX64.ProofsOpArith`)

Proves exact x86-64 `byteStep1` simulation for `LQB0` opcodes `0..22`:
- `constLo` (`0`), `constHi` (`1`), `mov` (`2`),
- all 14 64-bit ALU/bitop/shift/cmp ops (`3..16`, including divide-by-zero guarded `udiv`/`umod`),
- `load8`/`load32`/`load64` (`17..19`) and `store8`/`store32`/`store64` (`20..22`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.X64

public section

/-! ## 1. Small List, Register, & Pinned-State Helpers -/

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

/-- Bundled invariant for the 6 pinned SysV callee-saved registers plus `RSP`. -/
structure PinnedOk (ctx : JitCtx) (st : ExecState) (regs : Reg64s) : Prop where
  rbx : regs.get64 .rbx = ctx.arenaBase
  rbp : regs.get64 .rbp = BitVec.ofNat 64 ctx.arenaLen
  r12 : regs.get64 .r12 = BitVec.ofNat 64 st.remDepth
  r13 : regs.get64 .r13 = ctx.sEntry.regs.get64 .rsp - BitVec.ofNat 64 jitSavedRegsBytes
  r14 : regs.get64 .r14 = ctx.frameBase
  r15 : regs.get64 .r15 =
    ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length)
  rsp : regs.get64 .rsp =
    ctx.sEntry.regs.get64 .rsp -
      BitVec.ofNat 64 (jitSavedRegsBytes + 8 * (st.frames.length + 1))

theorem PinnedOk.of_inv {ctx : JitCtx} {st : ExecState} {fuel : Nat} {ms : MachineState}
    (h : JitBodyInv ctx st fuel ms) : PinnedOk ctx st ms.data.regs :=
  ⟨h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15, h.rsp⟩

/-- Typeclass tagging the 9 caller-saved / scratch x86-64 GPRs (disjoint from pinned
`RBX, RBP, R12, R13, R14, R15, RSP`). -/
class IsScratchReg (r : Reg64) : Prop where
  mem : r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

instance : IsScratchReg .rax := ⟨by simp⟩
instance : IsScratchReg .rcx := ⟨by simp⟩
instance : IsScratchReg .rdx := ⟨by simp⟩
instance : IsScratchReg .rsi := ⟨by simp⟩
instance : IsScratchReg .rdi := ⟨by simp⟩
instance : IsScratchReg .r8 := ⟨by simp⟩
instance : IsScratchReg .r9 := ⟨by simp⟩
instance : IsScratchReg .r10 := ⟨by simp⟩
instance : IsScratchReg .r11 := ⟨by simp⟩

theorem PinnedOk.set_scratch {ctx : JitCtx} {st : ExecState} {regs : Reg64s} {r : Reg64}
    {v : BitVec 64} (h : PinnedOk ctx st regs) [hs : IsScratchReg r] :
    PinnedOk ctx st (regs.set64 r v) := by
  have hr := hs.mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15, h.rsp⟩

theorem effects_all_mono {e : Effects} {P Q : MachineState → Prop}
    (h : ∀ s, P s → Q s) (he : e.All P) : e.All Q := by
  induction e with
  | done a => exact h a he
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact he
  | undefined _ ih => exact fun v => ih v (he v)
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () he

theorem byteStep1_mono {img : CodeImage} {baseAddr : Int64} {ms : MachineState}
    {P Q : MachineState → Prop} (h : ∀ s, P s → Q s)
    (hs : byteStep1 img baseAddr ms P) : byteStep1 img baseAddr ms Q :=
  effects_all_mono h hs

theorem atByteOff_eq {xs : List JitInstr} {cur off1 off2 : Nat} {ji : JitInstr}
    (h : off1 = off2) (hat : AtByteOff xs cur off1 ji) : AtByteOff xs cur off2 ji :=
  h ▸ hat

theorem ev_step1_bind {ctx : JitCtx} {ms ms' : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (· = ms'))
    (hrest : ∀ ms1, ms1 = ms' → Eventually (byteStep1 ctx.img ctx.baseAddr) P ms1) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms (· = ms') hstep hrest

theorem ev_step1_flags_bind {ctx : JitCtx} {ms : MachineState} {P : MachineState → Prop}
    {f : StatusFlags → MachineState}
    (hstep : byteStep1 ctx.img ctx.baseAddr ms (fun ms' => ∃ sf, ms' = f sf))
    (hrest : ∀ ms1 sf, ms1 = f sf → Eventually (byteStep1 ctx.img ctx.baseAddr) P ms1) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms :=
  .step ms _ hstep (fun ms1 ⟨sf, h⟩ => hrest ms1 sf h)

/-! ## 2. Shared Virtual-Register Load & Destination-Store Helpers -/

theorem step_load_vreg {ctx : JitCtx} (hctx : JitCtxOk ctx) {off : Nat} {rt : Reg64}
    {r : Nat} {st : ExecState} {fw : List (BitVec 64)} {raStack : List (BitVec 64)}
    {ms : MachineState}
    (hat : AtByteOff (lowerMod ctx.m) 0 off (iLoad64 rt .r15 (slotOff r)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hr : r < 256)
    (hr15 : ms.data.regs.get64 .r15 =
      ctx.frameBase + BitVec.ofNat 64 (jitFrameHdrBytes + jitFrameBytes * st.frames.length))
    (hfwR : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
      some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hmem : JitMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem) :
    byteStep1 ctx.img ctx.baseAddr ms (· = {
      data := { ms.data with
        regs := ms.data.regs.set64 rt (BitVec.ofNat 64 (nthNat st.regs r)) }
      pc := ctx.baseAddr + Int64.ofNat (off + jitInstrBytes (iLoad64 rt .r15 (slotOff r))) }) := by
  let slot := jitFrameHdrWords + jitFrameWords * st.frames.length + r
  have hslotLt : slot < fw.length := (List.getElem?_eq_some_iff.mp hfwR).1
  have hslotVal : fw[slot] = BitVec.ofNat 64 (nthNat st.regs r) :=
    (List.getElem?_eq_some_iff.mp hfwR).2
  obtain ⟨z, hz, hbv⟩ := jitMemInv_load_frame hmem hslotLt
  have haddr : ms.data.regs.get64 .r15 + BitVec.ofNat 64 (slotOff r) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    rw [hr15, slotOff_eq_of_lt hr]
    exact frameSlot_addr ctx.frameBase st.frames.length r
  have hstep := step_load64 hctx hat hpc (by rw [haddr]; exact hz)
  rw [hbv, hslotVal] at hstep
  exact hstep

theorem sim_store_dst {ctx : JitCtx} (hctx : JitCtxOk ctx) {off : Nat} {rt : Reg64}
    {st : ExecState} {dst newVal fuel : Nat} {fw : List (BitVec 64)} {raStack : List (BitVec 64)}
    {ms : MachineState}
    (hat : AtByteOff (lowerMod ctx.m) 0 off (iStore64 .r15 rt (slotOff dst)))
    (hpc : ms.pc = ctx.baseAddr + Int64.ofNat off)
    (hnextOff : off + jitInstrBytes (iStore64 .r15 rt (slotOff dst)) =
      instrStartOff ctx.m st.fnIdx (st.pc + 1))
    (hnextGuard : GuardInv ctx.m { st with pc := st.pc + 1, regs := setNat st.regs dst newVal })
    (hdst : dst < st.regs.length)
    (hnr : st.regs.length ≤ maxRegs)
    (hmemLen : st.mem.length = ctx.arenaLen)
    (hfuelLt : fuel < u64Mod)
    (hdepth : st.frames.length + st.remDepth = ctx.m.maxDepth)
    (hrt : ms.data.regs.get64 rt = BitVec.ofNat 64 newVal)
    (hpin : PinnedOk ctx st ms.data.regs)
    (hfwLen : fw.length = jitFrameBufWords ctx.m.maxDepth)
    (hfwFuel : fw[1]? = some (BitVec.ofNat 64 fuel))
    (hfwRegs : ∀ r < st.regs.length,
      fw[jitFrameHdrWords + jitFrameWords * st.frames.length + r]? =
        some (BitVec.ofNat 64 (nthNat st.regs r)))
    (hcs : CallStackRel ctx.m ctx.baseAddr fw st.frames st.frames.length raStack)
    (hmem : JitMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx { st with pc := st.pc + 1, regs := setNat st.regs dst newVal } fuel) ms := by
  let slot := jitFrameHdrWords + jitFrameWords * st.frames.length + dst
  have hdst256 : dst < 256 := by dsimp only [maxRegs] at hnr; omega
  have hslotLt : slot < fw.length := by
    rw [hfwLen]; unfold jitFrameBufWords
    dsimp only [slot, jitFrameHdrWords, jitFrameWords, maxRegs] at *
    have := Nat.mul_le_mul_left 256 (show st.frames.length ≤ ctx.m.maxDepth by omega)
    omega
  obtain ⟨⟨z, hz⟩, hmem'⟩ :=
    jitMemInv_store_frame (idx := slot) (BitVec.ofNat 64 newVal) hmem hslotLt
  have haddr : ms.data.regs.get64 .r15 + BitVec.ofNat 64 (slotOff dst) =
      ctx.frameBase + BitVec.ofNat 64 (8 * slot) := by
    rw [hpin.r15, slotOff_eq_of_lt hdst256]
    exact frameSlot_addr ctx.frameBase st.frames.length dst
  have hstep := step_store64 hctx hat hpc (by rw [haddr]; exact hz)
  refine ev_step1 hstep (.done _ ?_)
  have hmem'' : JitMemInv ctx st.mem (fw.set slot (BitVec.ofNat 64 newVal)) st.remDepth raStack
      (Mem.storeInt ms.data.dmem (ms.data.regs.get64 .r15 + BitVec.ofNat 64 (slotOff dst)) 8
        (ms.data.regs.get64 rt).toInt) := by
    rw [haddr, hrt]; exact hmem'
  have hfwFuel' : (fw.set slot (BitVec.ofNat 64 newVal))[1]? = some (BitVec.ofNat 64 fuel) := by
    rw [List.getElem?_set_ne (by dsimp only [slot, jitFrameHdrWords]; omega)]; exact hfwFuel
  refine ⟨hnextGuard, by simp [hnextOff], hmemLen, hfuelLt, hpin.rbx, hpin.rbp, hpin.r12, hpin.r13,
    hpin.r14, hpin.r15, hpin.rsp, hdepth,
    fw.set slot (BitVec.ofNat 64 newVal), raStack, by rw [List.length_set]; exact hfwLen,
    hfwFuel', ?_, ?_, hmem''⟩
  · intro r hr
    rw [setNat_length] at hr
    by_cases heq : r = dst
    · subst heq
      rw [List.getElem?_set_self hslotLt, nthNat_setNat_eq st.regs r newVal hdst]
    · rw [List.getElem?_set_ne (by dsimp only [slot]; omega),
        nthNat_setNat_ne st.regs dst r newVal (Ne.symm heq)]
      exact hfwRegs r hr
  · exact hcs.mono_hi (fun i hi => List.getElem?_set_ne (by dsimp only [slot]; omega))

/-! ## 3. Per-Opcode Simulation Lemmas (`0..22`) -/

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
        { st with pc := st.pc + 1, regs := setNat st.regs ins.dst (ins.imm % u32Mod) }
        fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  simp only [instrValidRaw, hk, Nat.ble_eq] at hval
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iMovImm32 .rax (ins.imm % u32Mod)
  let j1 := iStore64 .r15 .rax (slotOff ins.dst)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, j1] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 =
      instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ins, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]
  refine ev_step1_bind (step_movImm32 hctx hat0 hinv.pc_eq) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (ins.imm % u32Mod) := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod]
  have hpin1 : PinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  exact sim_store_dst hctx hat1 hpc1 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.fuel_lt hinv.depth_eq hrax1 hpin1 hfwLen hfwFuel hfwRegs hcs hmem1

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
  have hdst256 : ins.dst < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iLoad64 .rax .r15 (slotOff ins.dst)
  let j1 := iMovReg32 .rax .rax
  let j2 := iMovImm32 .rdx (ins.imm % u32Mod)
  let j3 := iShlImm64 .rdx 32
  let j4 := iOrReg64 .rax .rdx
  let j5 := iStore64 .r15 .rax (slotOff ins.dst)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, j1, j2, j3, j4, j5] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hat3 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat4 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) j4 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat5 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) j5 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail
        (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hlenSum :
      cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4 + jitInstrBytes j5 = instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ins, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]
  let oldBv := BitVec.ofNat 64 (nthNat st.regs ins.dst)
  refine ev_step1_bind (step_load_vreg hctx hat0 hinv.pc_eq hdst256 hinv.r15
    (hfwRegs ins.dst (by omega)) hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = oldBv := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : PinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine ev_step1_bind (step_movReg32 hctx hat1 hpc1) fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) := by
    rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = (oldBv.take 32).zeroExtend 64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrax1]
  have hpin2 : PinnedOk ctx st ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
    rw [hms2]; exact hmem1
  clear hms2
  refine ev_step1_bind (step_movImm32 hctx hat2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = (oldBv.take 32).zeroExtend 64 := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
  have hrdx3 : ms3.data.regs.get64 .rdx = BitVec.ofNat 64 (ins.imm % u32Mod) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, Nat.mod_mod]
  have hpin3 : PinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  refine ev_step1_flags_bind (step_shlImm64_32 hctx hat3 hpc3) fun ms4 _ hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) := by
    rw [hms4]
  have hrax4 : ms4.data.regs.get64 .rax = (oldBv.take 32).zeroExtend 64 := by
    rw [hms4]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax3]
  have hrdx4 : ms4.data.regs.get64 .rdx = BitVec.ofNat 64 (ins.imm % u32Mod) <<< 32 := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, hrdx3]
  have hpin4 : PinnedOk ctx st ms4.data.regs := by
    rw [hms4]; dsimp only; exact hpin3.set_scratch
  have hmem4 : JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
    rw [hms4]; exact hmem3
  clear hms4
  refine ev_step1_flags_bind (step_orReg64 hctx hat4 hpc4) fun ms5 _ hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax =
      BitVec.ofNat 64 (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod) := by
    rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrax4, hrdx4, bv64_constHi_eq]
    have hmod : oldBv.toNat % u32Mod = nthNat st.regs ins.dst % u32Mod := by
      dsimp only [oldBv, u32Mod]; simp only [BitVec.toNat_ofNat]; omega
    rw [hmod]
  have hpin5 : PinnedOk ctx st ms5.data.regs := by
    rw [hms5]; dsimp only; exact hpin4.set_scratch
  have hmem5 : JitMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
    rw [hms5]; exact hmem4
  clear hms5
  exact sim_store_dst hctx hat5 hpc5 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.fuel_lt hinv.depth_eq hrax5 hpin5 hfwLen hfwFuel hfwRegs hcs hmem5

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
  have hsrc256 : ins.src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iLoad64 .rax .r15 (slotOff ins.src1)
  let j1 := iStore64 .r15 .rax (slotOff ins.dst)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ins = [j0, j1] := by
    unfold lowerInstrBodyAt; rw [hk]
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 =
      instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ins, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]
  refine ev_step1_bind (step_load_vreg hctx hat0 hinv.pc_eq hsrc256 hinv.r15
    (hfwRegs ins.src1 (by omega)) hmem) fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs ins.src1 % u64Mod) := by
    rw [hms1]; dsimp only; rw [reg64_get_set_eq, bv64_ofNat_mod_u64]
  have hpin1 : PinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  exact sim_store_dst hctx hat1 hpc1 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.fuel_lt hinv.depth_eq hrax1 hpin1 hfwLen hfwFuel hfwRegs hcs hmem1

private theorem sim_binOp_prefix {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState}
    {src1 src2 : Nat} {fw : List (BitVec 64)} {raStack : List (BitVec 64)}
    {fuel : Nat} {ms : MachineState} {P : MachineState → Prop}
    (hinv : JitBodyInv ctx st fuel ms)
    (hs1 : src1 < 256) (hs2 : src2 < 256)
    (hat0 : AtByteOff (lowerMod ctx.m) 0 (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes)
      (iLoad64 .rax .r15 (slotOff src1)))
    (hat1 : AtByteOff (lowerMod ctx.m) 0
      (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes +
        jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)))
      (iLoad64 .rcx .r15 (slotOff src2)))
    (hfw1 : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + src1]? =
      some (BitVec.ofNat 64 (nthNat st.regs src1)))
    (hfw2 : fw[jitFrameHdrWords + jitFrameWords * st.frames.length + src2]? =
      some (BitVec.ofNat 64 (nthNat st.regs src2)))
    (hmem : JitMemInv ctx st.mem fw st.remDepth raStack ms.data.dmem)
    (hcont : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr + Int64.ofNat
        (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes +
          jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) →
      ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) →
      ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) →
      PinnedOk ctx st ms2.data.regs →
      JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) :
    Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iLoad64 .rax .r15 (slotOff src1)
  let j1 := iLoad64 .rcx .r15 (slotOff src2)
  refine ev_step1_bind (step_load_vreg hctx hat0 hinv.pc_eq hs1 hinv.r15 hfw1 hmem)
    fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
  have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : PinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  refine ev_step1_bind (step_load_vreg hctx hat1 hpc1 hs2 hpin1.r15 hfw2 hmem1)
    fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) := by
    rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax1]
  have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms2]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin2 : PinnedOk ctx st ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
    rw [hms2]; exact hmem1
  clear hms2
  exact hcont ms2 hpc2 hrax2 hrcx2 hpin2 hmem2

private theorem sim_binOp_alu4 {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {op dst src1 src2 imm : Nat} {j2 : JitInstr} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨op, dst, src1, src2, imm⟩)
    (hlow : lowerInstrBodyAt ctx.m st.fnIdx
      (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes)
      ⟨op, dst, src1, src2, imm⟩ =
      [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2), j2,
        iStore64 .r15 .rax (slotOff dst)])
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs dst
          (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) })
    (hmid : ∀ ms2 : MachineState,
      ms2.pc = ctx.baseAddr + Int64.ofNat
        (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes +
          jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) →
      ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) →
      ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) →
      byteStep1 ctx.img ctx.baseAddr ms2 (fun ms3 => ∃ sf, ms3 = {
        data := { ms2.data with
          regs := ms2.data.regs.set64 .rax
            (BitVec.ofNat 64
              (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)))
          status := sf }
        pc := ctx.baseAddr + Int64.ofNat
          (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes +
            jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
            jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2)) + jitInstrBytes j2) })) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }
        fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iLoad64 .rax .r15 (slotOff src1)
  let j1 := iLoad64 .rcx .r15 (slotOff src2)
  let j3 := iStore64 .r15 .rax (slotOff dst)
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat3 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hlenSum : cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
      instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨op, dst, src1, src2, imm⟩, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
  refine sim_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
    (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
    fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
  refine ev_step1_flags_bind (hmid ms2 hpc2 hrax2 hrcx2) fun ms3 _ hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64
      (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
    rw [hms3]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin3 : PinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  exact sim_store_dst hctx hat3 hpc3 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.fuel_lt hinv.depth_eq hrax3 hpin3 hfwLen hfwFuel hfwRegs hcs hmem3

private theorem jb_cmpImm0_rcx_ar : jitInstrBytes (iCmpImm0 .rcx) = 4 := rfl
private theorem jb_divReg_rcx_ar : jitInstrBytes (iDivReg64 .rcx) = 3 := rfl
private theorem jb_movReg_rdx_rax_ar : jitInstrBytes (iMovReg64 .rdx .rax) = 3 := rfl

private theorem sim_binOp_udiv {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {dst src1 src2 imm : Nat} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨6, dst, src1, src2, imm⟩)
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs dst
          (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }
        fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let d1 := slotDispBytes src1
  let d2 := slotDispBytes src2
  let doneOff := cur + 29 + d1 + d2
  let j0 := iLoad64 .rcx .r15 (slotOff src2)
  let j1 := iMovImm32 .rax 0
  let j2 := iCmpImm0 .rcx
  let j3 := iJccRel .z doneOff
  let j4 := iLoad64 .rax .r15 (slotOff src1)
  let j5 := iMovImm32 .rdx 0
  let j6 := iDivReg64 .rcx
  let j7 := iStore64 .r15 .rax (slotOff dst)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨6, dst, src1, src2, imm⟩ =
      [j0, j1, j2, j3, j4, j5, j6, j7] := rfl
  have hb0 : jitInstrBytes j0 = 3 + d2 := jitInstrBytes_iLoad64_r15 .rcx src2
  have hb1 : jitInstrBytes j1 = 5 := jitInstrBytes_iMovImm32_rax 0
  have hb2 : jitInstrBytes j2 = 4 := jb_cmpImm0_rcx_ar
  have hb3 : jitInstrBytes j3 = 6 := jitInstrBytes_iJccRel .z doneOff
  have hb4 : jitInstrBytes j4 = 3 + d1 := jitInstrBytes_iLoad64_r15 .rax src1
  have hb5 : jitInstrBytes j5 = 5 := jitInstrBytes_iMovImm32_rdx 0
  have hb6 : jitInstrBytes j6 = 3 := jb_divReg_rcx_ar
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + (3 + d2)) j1 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]; exact atByteOff_eq (by rw [hb0]) (atByteOff_tail atByteOff_head))
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + 8 + d2) j2 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1]; omega) (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat3 : AtByteOff (lowerMod ctx.m) 0 (cur + 12 + d2) j3 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat4 : AtByteOff (lowerMod ctx.m) 0 (cur + 18 + d2) j4 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hat5 : AtByteOff (lowerMod ctx.m) 0 (cur + 21 + d1 + d2) j5 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail atByteOff_head))))))
  have hat6 : AtByteOff (lowerMod ctx.m) 0 (cur + 26 + d1 + d2) j6 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))))
  have hat7 : AtByteOff (lowerMod ctx.m) 0 doneOff j7 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))))))
  have hdoneNext : doneOff + jitInstrBytes j7 = instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨6, dst, src1, src2, imm⟩, hlow]
    simp only [listBytes, Nat.add_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff, cur]; omega
  -- Step 0: load src2 -> rcx
  have hstep0 := step_load_vreg hctx hat0 hinv.pc_eq hs2' hinv.r15 (hfwRegs src2 (by omega)) hmem
  rw [hb0] at hstep0
  refine ev_step1_bind hstep0 fun ms1 hms1 => ?_
  have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + (3 + d2)) := by rw [hms1]
  have hrcx1 : ms1.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
  have hpin1 : PinnedOk ctx st ms1.data.regs := by
    rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
  have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by rw [hms1]; exact hmem
  clear hms1
  -- Step 1: mov eax, 0
  have hstep1 := step_movImm32 hctx hat1 hpc1
  rw [hb1, show cur + (3 + d2) + 5 = cur + 8 + d2 by omega] at hstep1
  refine ev_step1_bind hstep1 fun ms2 hms2 => ?_
  have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + 8 + d2) := by rw [hms2]
  have hrax2 : ms2.data.regs.get64 .rax = 0#64 := by
    rw [hms2]; dsimp only; rw [reg64_get_set_eq]; rfl
  have hrcx2 : ms2.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms2]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx1]
  have hpin2 : PinnedOk ctx st ms2.data.regs := by
    rw [hms2]; dsimp only; exact hpin1.set_scratch
  have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
    rw [hms2]; exact hmem1
  clear hms2
  -- Step 2: cmp rcx, 0
  have hstep2 := step_cmpImm0 hctx hat2 hpc2
  rw [hb2, show cur + 8 + d2 + 4 = cur + 12 + d2 by omega] at hstep2
  refine ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cur + 12 + d2) := by rw [hms3]
  have hst3 : ms3.data.status = x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64 := by
    rw [hms3]; dsimp only; rw [hrcx2]
  have hrax3 : ms3.data.regs.get64 .rax = 0#64 := by rw [hms3]; exact hrax2
  have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms3]; exact hrcx2
  have hpin3 : PinnedOk ctx st ms3.data.regs := by rw [hms3]; exact hpin2
  have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  -- Step 3: jz doneOff
  have hstep3 := step_jccRel hctx hat3 hpc3
  rw [hst3, hb3, show cur + 12 + d2 + 6 = cur + 18 + d2 by omega] at hstep3
  by_cases hzero : nthNat st.regs src2 % u64Mod = 0
  · have hbv0 : BitVec.ofNat 64 (nthNat st.regs src2) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simpa [u64Mod] using hzero
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        true := by simp only [CondCode.interp, x64SubFlags_zf_iff, hbv0]; decide
    rw [hzf] at hstep3; simp only [↓reduceIte] at hstep3
    refine ev_step1_bind hstep3 fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms4]
    have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64
        (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms4]; dsimp only; rw [hrax3]; unfold evalBinOp
      have hbeq : Nat.beq (nthNat st.regs src2 % u64Mod) 0 = true := Nat.beq_eq.mpr hzero
      rw [hbeq]; rfl
    have hpin4 : PinnedOk ctx st ms4.data.regs := by rw [hms4]; exact hpin3
    have hmem4 : JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    exact sim_store_dst hctx hat7 hpc4 hdoneNext hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrax4 hpin4 hfwLen hfwFuel hfwRegs hcs hmem4
  · have hbvNe : BitVec.ofNat 64 (nthNat st.regs src2) ≠ 0#64 := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; exact hzero hn
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff]
      exact decide_eq_false hbvNe
    rw [hzf] at hstep3; simp only [Bool.false_eq_true, ↓reduceIte] at hstep3
    refine ev_step1_bind hstep3 fun ms4 hms4 => ?_
    have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (cur + 18 + d2) := by rw [hms4]
    have hrcx4 : ms4.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms4]; exact hrcx3
    have hpin4 : PinnedOk ctx st ms4.data.regs := by rw [hms4]; exact hpin3
    have hmem4 : JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
      rw [hms4]; exact hmem3
    clear hms4
    -- Step 4: load src1 -> rax
    have hstep4 := step_load_vreg hctx hat4 hpc4 hs1' hpin4.r15 (hfwRegs src1 (by omega)) hmem4
    rw [hb4, show cur + 18 + d2 + (3 + d1) = cur + 21 + d1 + d2 by omega] at hstep4
    refine ev_step1_bind hstep4 fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (cur + 21 + d1 + d2) := by rw [hms5]
    have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms5]; dsimp only; exact reg64_get_set_eq _ _ _
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms5]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx4]
    have hpin5 : PinnedOk ctx st ms5.data.regs := by
      rw [hms5]; dsimp only; exact hpin4.set_scratch
    have hmem5 : JitMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    clear hms5
    -- Step 5: mov edx, 0
    have hstep5 := step_movImm32 hctx hat5 hpc5
    rw [hb5, show cur + 21 + d1 + d2 + 5 = cur + 26 + d1 + d2 by omega] at hstep5
    refine ev_step1_bind hstep5 fun ms6 hms6 => ?_
    have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (cur + 26 + d1 + d2) := by rw [hms6]
    have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax5]
    have hrcx6 : ms6.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx5]
    have hrdx6 : ms6.data.regs.get64 .rdx = 0#64 := by
      rw [hms6]; dsimp only; rw [reg64_get_set_eq]; rfl
    have hpin6 : PinnedOk ctx st ms6.data.regs := by
      rw [hms6]; dsimp only; exact hpin5.set_scratch
    have hmem6 : JitMemInv ctx st.mem fw st.remDepth raStack ms6.data.dmem := by
      rw [hms6]; exact hmem5
    clear hms6
    -- Step 6: div rcx
    have hstep6 := step_divReg64 hctx hat6 hpc6 hrdx6 (by rw [hrcx6]; exact hbvNe)
    rw [hb6, show cur + 26 + d1 + d2 + 3 = doneOff by dsimp only [doneOff]; omega] at hstep6
    refine ev_step1_flags_bind hstep6 fun ms7 _ hms7 => ?_
    have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms7]
    have hrax7 : ms7.data.regs.get64 .rax = BitVec.ofNat 64
        (evalBinOp 6 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms7]; dsimp only
      rw [reg64_get_set_ne _ (by decide), reg64_get_set_eq, hrax6, hrcx6]
      simpa [evalBinOp, Nat.mod_mod] using
        bv64_udiv_nonzero_eq (nthNat st.regs src1) (nthNat st.regs src2) hzero
    have hpin7 : PinnedOk ctx st ms7.data.regs := by
      rw [hms7]; dsimp only; exact (hpin6.set_scratch).set_scratch
    have hmem7 : JitMemInv ctx st.mem fw st.remDepth raStack ms7.data.dmem := by
      rw [hms7]; exact hmem6
    exact sim_store_dst hctx hat7 hpc7 hdoneNext hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrax7 hpin7 hfwLen hfwFuel hfwRegs hcs hmem7

private theorem sim_binOp_umod {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {dst src1 src2 imm : Nat} {fuel : Nat} {ms : MachineState}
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
            (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }
        fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let d1 := slotDispBytes src1
  let d2 := slotDispBytes src2
  let doneOff := cur + 27 + d1 + d2
  let j0 := iLoad64 .rax .r15 (slotOff src1)
  let j1 := iLoad64 .rcx .r15 (slotOff src2)
  let j2 := iMovReg64 .rdx .rax
  let j3 := iCmpImm0 .rcx
  let j4 := iJccRel .z doneOff
  let j5 := iMovImm32 .rdx 0
  let j6 := iDivReg64 .rcx
  let j7 := iStore64 .r15 .rdx (slotOff dst)
  have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨7, dst, src1, src2, imm⟩ =
      [j0, j1, j2, j3, j4, j5, j6, j7] := rfl
  have hb0 : jitInstrBytes j0 = 3 + d1 := jitInstrBytes_iLoad64_r15 .rax src1
  have hb1 : jitInstrBytes j1 = 3 + d2 := jitInstrBytes_iLoad64_r15 .rcx src2
  have hb2 : jitInstrBytes j2 = 3 := jb_movReg_rdx_rax_ar
  have hb3 : jitInstrBytes j3 = 4 := jb_cmpImm0_rcx_ar
  have hb4 : jitInstrBytes j4 = 6 := jitInstrBytes_iJccRel .z doneOff
  have hb5 : jitInstrBytes j5 = 5 := jitInstrBytes_iMovImm32_rdx 0
  have hb6 : jitInstrBytes j6 = 3 := jb_divReg_rcx_ar
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + 6 + d1 + d2) j2 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1]; omega) (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat3 : AtByteOff (lowerMod ctx.m) 0 (cur + 9 + d1 + d2) j3 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat4 : AtByteOff (lowerMod ctx.m) 0 (cur + 13 + d1 + d2) j4 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hat5 : AtByteOff (lowerMod ctx.m) 0 (cur + 19 + d1 + d2) j5 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail atByteOff_head))))))
  have hat6 : AtByteOff (lowerMod ctx.m) 0 (cur + 24 + d1 + d2) j6 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))))))
  have hat7 : AtByteOff (lowerMod ctx.m) 0 doneOff j7 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_eq (by rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff]; omega)
        (atByteOff_tail (atByteOff_tail (atByteOff_tail
          (atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))))))
  have hdoneNext : doneOff + jitInstrBytes j7 = instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨7, dst, src1, src2, imm⟩, hlow]
    simp only [listBytes, Nat.add_zero]
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; dsimp only [doneOff, cur]; omega
  refine sim_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
    (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
    fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
  have hpc2' : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + 6 + d1 + d2) := by
    rw [hpc2, hb0, hb1]; congr 2; omega
  -- Step 2: mov rdx, rax
  have hstep2 := step_movReg64 hctx hat2 hpc2'
  rw [hb2, show cur + 6 + d1 + d2 + 3 = cur + 9 + d1 + d2 by omega] at hstep2
  refine ev_step1_bind hstep2 fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat (cur + 9 + d1 + d2) := by rw [hms3]
  have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax2]
  have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx2]
  have hrdx3 : ms3.data.regs.get64 .rdx = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrax2]
  have hpin3 : PinnedOk ctx st ms3.data.regs := by
    rw [hms3]; dsimp only; exact hpin2.set_scratch
  have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  -- Step 3: cmp rcx, 0
  have hstep3 := step_cmpImm0 hctx hat3 hpc3
  rw [hb3, show cur + 9 + d1 + d2 + 4 = cur + 13 + d1 + d2 by omega] at hstep3
  refine ev_step1_bind hstep3 fun ms4 hms4 => ?_
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat (cur + 13 + d1 + d2) := by rw [hms4]
  have hst4 : ms4.data.status = x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64 := by
    rw [hms4]; dsimp only; rw [hrcx3]
  have hrax4 : ms4.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms4]; exact hrax3
  have hrcx4 : ms4.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
    rw [hms4]; exact hrcx3
  have hrdx4 : ms4.data.regs.get64 .rdx = BitVec.ofNat 64 (nthNat st.regs src1) := by
    rw [hms4]; exact hrdx3
  have hpin4 : PinnedOk ctx st ms4.data.regs := by rw [hms4]; exact hpin3
  have hmem4 : JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
    rw [hms4]; exact hmem3
  clear hms4
  -- Step 4: jz doneOff
  have hstep4 := step_jccRel hctx hat4 hpc4
  rw [hst4, hb4, show cur + 13 + d1 + d2 + 6 = cur + 19 + d1 + d2 by omega] at hstep4
  by_cases hzero : nthNat st.regs src2 % u64Mod = 0
  · have hbv0 : BitVec.ofNat 64 (nthNat st.regs src2) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simpa [u64Mod] using hzero
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        true := by simp only [CondCode.interp, x64SubFlags_zf_iff, hbv0]; decide
    rw [hzf] at hstep4; simp only [↓reduceIte] at hstep4
    refine ev_step1_bind hstep4 fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms5]
    have hrdx5 : ms5.data.regs.get64 .rdx = BitVec.ofNat 64
        (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms5]; dsimp only; rw [hrdx4]; unfold evalBinOp
      have hbeq : Nat.beq (nthNat st.regs src2 % u64Mod) 0 = true := Nat.beq_eq.mpr hzero
      rw [hbeq]; simp only [↓reduceIte, bv64_ofNat_mod_u64]
    have hpin5 : PinnedOk ctx st ms5.data.regs := by rw [hms5]; exact hpin4
    have hmem5 : JitMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    exact sim_store_dst hctx hat7 hpc5 hdoneNext hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrdx5 hpin5 hfwLen hfwFuel hfwRegs hcs hmem5
  · have hbvNe : BitVec.ofNat 64 (nthNat st.regs src2) ≠ 0#64 := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; exact hzero hn
    have hzf : CondCode.z.interp (x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src2)) 0#64) =
        false := by
      simp only [CondCode.interp, x64SubFlags_zf_iff]
      exact decide_eq_false hbvNe
    rw [hzf] at hstep4; simp only [Bool.false_eq_true, ↓reduceIte] at hstep4
    refine ev_step1_bind hstep4 fun ms5 hms5 => ?_
    have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat (cur + 19 + d1 + d2) := by rw [hms5]
    have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms5]; exact hrax4
    have hrcx5 : ms5.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms5]; exact hrcx4
    have hpin5 : PinnedOk ctx st ms5.data.regs := by rw [hms5]; exact hpin4
    have hmem5 : JitMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
      rw [hms5]; exact hmem4
    clear hms5
    -- Step 5: mov edx, 0
    have hstep5 := step_movImm32 hctx hat5 hpc5
    rw [hb5, show cur + 19 + d1 + d2 + 5 = cur + 24 + d1 + d2 by omega] at hstep5
    refine ev_step1_bind hstep5 fun ms6 hms6 => ?_
    have hpc6 : ms6.pc = ctx.baseAddr + Int64.ofNat (cur + 24 + d1 + d2) := by rw [hms6]
    have hrax6 : ms6.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrax5]
    have hrcx6 : ms6.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms6]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx5]
    have hrdx6 : ms6.data.regs.get64 .rdx = 0#64 := by
      rw [hms6]; dsimp only; rw [reg64_get_set_eq]; rfl
    have hpin6 : PinnedOk ctx st ms6.data.regs := by
      rw [hms6]; dsimp only; exact hpin5.set_scratch
    have hmem6 : JitMemInv ctx st.mem fw st.remDepth raStack ms6.data.dmem := by
      rw [hms6]; exact hmem5
    clear hms6
    -- Step 6: div rcx
    have hstep6 := step_divReg64 hctx hat6 hpc6 hrdx6 (by rw [hrcx6]; exact hbvNe)
    rw [hb6, show cur + 24 + d1 + d2 + 3 = doneOff by dsimp only [doneOff]; omega] at hstep6
    refine ev_step1_flags_bind hstep6 fun ms7 _ hms7 => ?_
    have hpc7 : ms7.pc = ctx.baseAddr + Int64.ofNat doneOff := by rw [hms7]
    have hrdx7 : ms7.data.regs.get64 .rdx = BitVec.ofNat 64
        (evalBinOp 7 (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
      rw [hms7]; dsimp only; rw [reg64_get_set_eq, hrax6, hrcx6]
      simpa [evalBinOp, Nat.mod_mod] using
        bv64_umod_nonzero_eq (nthNat st.regs src1) (nthNat st.regs src2) hzero
    have hpin7 : PinnedOk ctx st ms7.data.regs := by
      rw [hms7]; dsimp only; exact (hpin6.set_scratch).set_scratch
    have hmem7 : JitMemInv ctx st.mem fw st.remDepth raStack ms7.data.dmem := by
      rw [hms7]; exact hmem6
    exact sim_store_dst hctx hat7 hpc7 hdoneNext hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrdx7 hpin7 hfwLen hfwFuel hfwRegs hcs hmem7

private theorem sim_binOp_cmp {ctx : JitCtx} (hctx : JitCtxOk ctx) {st : ExecState} {fn : FlatFn0}
    {op dst src1 src2 imm : Nat} {cc : CondCode} {fuel : Nat} {ms : MachineState}
    (hinv : JitBodyInv ctx st fuel ms)
    (hf : getFn? ctx.m.fns st.fnIdx = some fn)
    (hi : getInstr? fn.code st.pc = some ⟨op, dst, src1, src2, imm⟩)
    (hlow : lowerInstrBodyAt ctx.m st.fnIdx
      (instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes)
      ⟨op, dst, src1, src2, imm⟩ =
      [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
        iCmpReg64 .rax .rcx, iSetcc8 cc .rax, iMovzx8To64 .rax .rax,
        iStore64 .r15 .rax (slotOff dst)])
    (hdst : dst < fn.numRegs) (hs1 : src1 < fn.numRegs) (hs2 : src2 < fn.numRegs)
    (hnextGuard : GuardInv ctx.m
      { st with
        pc := st.pc + 1
        regs := setNat st.regs dst
          (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) })
    (hres :
      (BitVec.ofNat 8 (cc.interp (x64SubFlags
        (BitVec.ofNat 64 (nthNat st.regs src1))
        (BitVec.ofNat 64 (nthNat st.regs src2)))).toNat).zeroExtend 64 =
      BitVec.ofNat 64
        (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod))) :
    Eventually (byteStep1 ctx.img ctx.baseAddr)
      (JitStateInv ctx
        { st with
          pc := st.pc + 1
          regs := setNat st.regs dst
            (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) }
        fuel) ms := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  have hrl : st.regs.length = fn.numRegs := by
    obtain ⟨fn', _, hfn', _, hrl, _, _, _⟩ := hinv.guard
    rw [hf] at hfn'; cases hfn'; exact hrl
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hnextOff := (instrStartOff_bound hf hi).2.2
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let j0 := iLoad64 .rax .r15 (slotOff src1)
  let j1 := iLoad64 .rcx .r15 (slotOff src2)
  let j2 := iCmpReg64 .rax .rcx
  let j3 := iSetcc8 cc .rax
  let j4 := iMovzx8To64 .rax .rax
  let j5 := iStore64 .r15 .rax (slotOff dst)
  have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
  have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
  have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
    lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
  have hat3 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
  have hat4 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) j4 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head))))
  have hat5 : AtByteOff (lowerMod ctx.m) 0
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) j5 :=
    lowerMod_at_instrBody hf hi (by
      rw [hlow]
      exact atByteOff_tail (atByteOff_tail (atByteOff_tail
        (atByteOff_tail (atByteOff_tail atByteOff_head)))))
  have hlenSum :
      cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4 + jitInstrBytes j5 = instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
    rw [hnextOff]; unfold instrX64Bytes
    rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨op, dst, src1, src2, imm⟩, hlow]
    dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
  refine sim_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
    (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
    fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
  refine ev_step1_bind (step_cmpReg64 hctx hat2 hpc2) fun ms3 hms3 => ?_
  have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
  have hst3 : ms3.data.status =
      x64SubFlags (BitVec.ofNat 64 (nthNat st.regs src1))
        (BitVec.ofNat 64 (nthNat st.regs src2)) := by
    rw [hms3]; dsimp only; rw [hrax2, hrcx2]
  have hpin3 : PinnedOk ctx st ms3.data.regs := by rw [hms3]; exact hpin2
  have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
    rw [hms3]; exact hmem2
  clear hms3
  refine ev_step1_bind (step_setcc8 hctx hat3 hpc3) fun ms4 hms4 => ?_
  let b := BitVec.ofNat 8 (cc.interp (x64SubFlags
    (BitVec.ofNat 64 (nthNat st.regs src1)) (BitVec.ofNat 64 (nthNat st.regs src2)))).toNat
  have hpc4 : ms4.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3) := by
    rw [hms4]
  have hrax4 : (ms4.data.regs.get64 .rax).take 8 = b := by
    rw [hms4]; dsimp only; rw [reg64_get_set_eq, hst3, bv64_replaceLow_take8]
  have hpin4 : PinnedOk ctx st ms4.data.regs := by
    rw [hms4]; dsimp only; exact hpin3.set_scratch
  have hmem4 : JitMemInv ctx st.mem fw st.remDepth raStack ms4.data.dmem := by
    rw [hms4]; exact hmem3
  clear hms4
  refine ev_step1_bind (step_movzx8To64 hctx hat4 hpc4) fun ms5 hms5 => ?_
  have hpc5 : ms5.pc = ctx.baseAddr + Int64.ofNat
      (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 +
        jitInstrBytes j4) := by rw [hms5]
  have hrax5 : ms5.data.regs.get64 .rax = BitVec.ofNat 64
      (evalBinOp op (nthNat st.regs src1 % u64Mod) (nthNat st.regs src2 % u64Mod)) := by
    rw [hms5]; dsimp only; rw [reg64_get_set_eq, hrax4, hres]
  have hpin5 : PinnedOk ctx st ms5.data.regs := by
    rw [hms5]; dsimp only; exact hpin4.set_scratch
  have hmem5 : JitMemInv ctx st.mem fw st.remDepth raStack ms5.data.dmem := by
    rw [hms5]; exact hmem4
  clear hms5
  exact sim_store_dst hctx hat5 hpc5 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
    hinv.fuel_lt hinv.depth_eq hrax5 hpin5 hfwLen hfwFuel hfwRegs hcs hmem5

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
              (nthNat st.regs ins.src2 % u64Mod)) } fuel) ms := by
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hopRange : 3 ≤ ins.op ∧ ins.op ≤ 16 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
    | 0 | 1 | 2 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | _ + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hval hnextGuard hopRange ⊢
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let a := nthNat st.regs src1
  let b := nthNat st.regs src2
  have hopCases : op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨
      op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 := by omega
  rcases hopCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · -- op 3: add
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨3, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iAddReg64 .rax .rcx, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iAddReg64 .rax .rcx) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_addReg64 hctx hat2 hpc2
        rwa [hrax, hrcx, bv64_add_eq] at hs
  · -- op 4: sub
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨4, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iSubReg64 .rax .rcx, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iSubReg64 .rax .rcx) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_subReg64 hctx hat2 hpc2
        dsimp only at hs
        rw [hrax, hrcx, bv64_sub_eq] at hs
        exact byteStep1_mono (fun _ h => ⟨_, h⟩) hs
  · -- op 5: mul
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨5, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iImulReg64 .rax .rcx, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iImulReg64 .rax .rcx) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_imulReg64 hctx hat2 hpc2
        have hmul := bv64_mul_eq (nthNat st.regs src1) (nthNat st.regs src2)
        rw [BitVec.add_zero] at hmul
        rwa [hrax, hrcx, hmul] at hs
  · -- op 6: udiv
    exact sim_binOp_udiv hctx hinv hf hi (by omega) (by omega) (by omega) hnextGuard
  · -- op 7: umod
    exact sim_binOp_umod hctx hinv hf hi (by omega) (by omega) (by omega) hnextGuard
  · -- op 8: and
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨8, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iAndReg64 .rax .rcx, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iAndReg64 .rax .rcx) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_andReg64 hctx hat2 hpc2
        rwa [hrax, hrcx, bv64_land_eq] at hs
  · -- op 9: or
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨9, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iOrReg64 .rax .rcx, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iOrReg64 .rax .rcx) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_orReg64 hctx hat2 hpc2
        rwa [hrax, hrcx, bv64_lor_eq] at hs
  · -- op 10: xor
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨10, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iXorReg64 .rax .rcx, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iXorReg64 .rax .rcx) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_xorReg64 hctx hat2 hpc2
        rwa [hrax, hrcx, bv64_xor_eq] at hs
  · -- op 11: shl
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨11, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iShlCl64 .rax, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iShlCl64 .rax) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_shlCl64 hctx hat2 hpc2
        dsimp only at hs
        rwa [hrax, hrcx, bv64_shl_eq] at hs
  · -- op 12: lshr
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨12, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iShrCl64 .rax, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iShrCl64 .rax) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_shrCl64 hctx hat2 hpc2
        dsimp only at hs
        rwa [hrax, hrcx, bv64_lshr_eq] at hs
  · -- op 13: ashr
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨13, dst, src1, src2, imm⟩ =
        [iLoad64 .rax .r15 (slotOff src1), iLoad64 .rcx .r15 (slotOff src2),
          iSarCl64 .rax, iStore64 .r15 .rax (slotOff dst)] := rfl
    have hat2 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes (iLoad64 .rax .r15 (slotOff src1)) +
          jitInstrBytes (iLoad64 .rcx .r15 (slotOff src2))) (iSarCl64 .rax) :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    exact sim_binOp_alu4 hctx hinv hf hi hlow (by omega) (by omega) (by omega) hnextGuard
      fun ms2 hpc2 hrax hrcx => by
        have hs := step_sarCl64 hctx hat2 hpc2
        dsimp only at hs
        rwa [hrax, hrcx, bv64_ashr_eq] at hs
  · -- op 14: ceq
    exact sim_binOp_cmp hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      (by simpa [evalBinOp, Nat.mod_mod] using bv64_cmp_ceq_eq a b)
  · -- op 15: cult
    exact sim_binOp_cmp hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      (by simpa [evalBinOp, Nat.mod_mod] using bv64_cmp_cult_eq a b)
  · -- op 16: cslt
    exact sim_binOp_cmp hctx hinv hf hi rfl (by omega) (by omega) (by omega) hnextGuard
      (by simpa [evalBinOp, Nat.mod_mod] using bv64_cmp_cslt_eq a b)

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
  have hnextOff := (instrStartOff_bound hf hi).2.2
  have hbdBool := hmemGuard (by unfold isMemOp; rw [hk])
  have hbd : nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length := by
    unfold inBounds at hbdBool
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbdBool
    omega
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  have hopCases : ins.op = 17 ∨ ins.op = 18 ∨ ins.op = 19 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 17 | 18 | 19 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | _ + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hval hnextGuard hnextOff hbd hopCases ⊢
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let addr := nthNat st.regs src1 % u64Mod
  let j0 := iLoad64 .rax .r15 (slotOff src1)
  let j1 := iAddReg64 .rax .rbx
  let j3 := iStore64 .r15 .rax (slotOff dst)
  have haddrEq :
      (BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase) + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, BitVec.add_comm, ← bv64_ofNat_mod_u64]
  have execAddr : ∀ (hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0)
      (hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1)
      {P : MachineState → Prop},
      (∀ ms2 : MachineState,
        ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) →
        ms2.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase →
        PinnedOk ctx st ms2.data.regs →
        JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms2) →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro hat0 hat1 _ hcont
    refine ev_step1_bind (step_load_vreg hctx hat0 hinv.pc_eq hs1' hinv.r15
      (hfwRegs src1 (by omega)) hmem) fun ms1 hms1 => ?_
    have hpc1 : ms1.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0) := by rw [hms1]
    have hrax1 : ms1.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) := by
      rw [hms1]; dsimp only; exact reg64_get_set_eq _ _ _
    have hpin1 : PinnedOk ctx st ms1.data.regs := by
      rw [hms1]; dsimp only; exact (PinnedOk.of_inv hinv).set_scratch
    have hmem1 : JitMemInv ctx st.mem fw st.remDepth raStack ms1.data.dmem := by
      rw [hms1]; exact hmem
    clear hms1
    refine ev_step1_flags_bind (step_addReg64 hctx hat1 hpc1) fun ms2 _ hms2 => ?_
    have hpc2 : ms2.pc = ctx.baseAddr + Int64.ofNat (cur + jitInstrBytes j0 + jitInstrBytes j1) :=
      by rw [hms2]
    have hrax2 : ms2.data.regs.get64 .rax =
        BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase := by
      rw [hms2]; dsimp only; rw [reg64_get_set_eq, hrax1, hpin1.rbx]
    have hpin2 : PinnedOk ctx st ms2.data.regs := by
      rw [hms2]; dsimp only; exact hpin1.set_scratch
    have hmem2 : JitMemInv ctx st.mem fw st.remDepth raStack ms2.data.dmem := by
      rw [hms2]; exact hmem1
    clear hms2
    exact hcont ms2 hpc2 hrax2 hpin2 hmem2
  rcases hopCases with rfl | rfl | rfl
  · -- load8 (op 17, w = 1)
    let j2 := iLoad8Z .rax .rax 0
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨17, dst, src1, src2, imm⟩ =
        [j0, j1, j2, j3] := rfl
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerMod_at_instrBody hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff]; unfold instrX64Bytes
      rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨17, dst, src1, src2, imm⟩, hlow]
      dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
    refine execAddr hat0 hat1 fun ms2 hpc2 hrax2 hpin2 hmem2 => ?_
    have hld := jitMemInv_load_arena hctx hmem2 hinv.mem_len (w := 1) (addr := addr) hbd
    refine ev_step1_bind (step_load8Z hctx hat2 hpc2 (by rw [hrax2, haddrEq]; exact hld))
      fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (loadLE st.mem addr 1) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq]
      exact bv_ofBytes_memToBytes_eq_loadLE (w := 1) (by decide) hbd
    exact sim_store_dst hctx hat3 hpc3 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrax3 (by rw [hms3]; dsimp only; exact hpin2.set_scratch)
      hfwLen hfwFuel hfwRegs hcs (by rw [hms3]; exact hmem2)
  · -- load32 (op 18, w = 4)
    let j2 := iLoad32 .rax .rax 0
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨18, dst, src1, src2, imm⟩ =
        [j0, j1, j2, j3] := rfl
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerMod_at_instrBody hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff]; unfold instrX64Bytes
      rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨18, dst, src1, src2, imm⟩, hlow]
      dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
    refine execAddr hat0 hat1 fun ms2 hpc2 hrax2 hpin2 hmem2 => ?_
    have hld := jitMemInv_load_arena hctx hmem2 hinv.mem_len (w := 4) (addr := addr) hbd
    refine ev_step1_bind (step_load32 hctx hat2 hpc2 (by rw [hrax2, haddrEq]; exact hld))
      fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (loadLE st.mem addr 4) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq]
      exact bv_ofBytes_memToBytes_eq_loadLE (w := 4) (by decide) hbd
    exact sim_store_dst hctx hat3 hpc3 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrax3 (by rw [hms3]; dsimp only; exact hpin2.set_scratch)
      hfwLen hfwFuel hfwRegs hcs (by rw [hms3]; exact hmem2)
  · -- load64 (op 19, w = 8)
    let j2 := iLoad64 .rax .rax 0
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨19, dst, src1, src2, imm⟩ =
        [j0, j1, j2, j3] := rfl
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerMod_at_instrBody hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff]; unfold instrX64Bytes
      rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨19, dst, src1, src2, imm⟩, hlow]
      dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
    refine execAddr hat0 hat1 fun ms2 hpc2 hrax2 hpin2 hmem2 => ?_
    have hld := jitMemInv_load_arena hctx hmem2 hinv.mem_len (w := 8) (addr := addr) hbd
    refine ev_step1_bind (step_load64 hctx hat2 hpc2 (by rw [hrax2, haddrEq]; exact hld))
      fun ms3 hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax = BitVec.ofNat 64 (loadLE st.mem addr 8) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq]
      have hz := bv_ofBytes_memToBytes_eq_loadLE (w := 8) (by decide) hbd
      simpa using hz
    exact sim_store_dst hctx hat3 hpc3 hlenSum hnextGuard (by omega) (by omega) hinv.mem_len
      hinv.fuel_lt hinv.depth_eq hrax3 (by rw [hms3]; dsimp only; exact hpin2.set_scratch)
      hfwLen hfwFuel hfwRegs hcs (by rw [hms3]; exact hmem2)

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
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hctx.mod_ok hf
  obtain ⟨fn', ins', hfn', hins', hrl, _, hmemGuard, _⟩ := hinv.guard
  rw [hf] at hfn'; cases hfn'
  rw [hi] at hins'; cases hins'
  simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
  have hnextOff := (instrStartOff_bound hf hi).2.2
  have hbdBool := hmemGuard (by unfold isMemOp; rw [hk])
  have hbd : nthNat st.regs ins.src1 % u64Mod + memOpWidth ins.op ≤ st.mem.length := by
    unfold inBounds at hbdBool
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbdBool
    omega
  obtain ⟨fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, hmem⟩ := hinv.fw_ex
  have hopCases : ins.op = 20 ∨ ins.op = 21 ∨ ins.op = 22 := by
    unfold opKind at hk
    rcases ins with ⟨op, _, _, _, _⟩
    dsimp only at hk ⊢
    match op with
    | 20 | 21 | 22 => omega
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 17 | 18 | 19 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => cases hk
    | _ + 30 => cases hk
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at hk hval hnextGuard hnextOff hbd hopCases ⊢
  have hs1' : src1 < 256 := by dsimp only [maxRegs] at hnr; omega
  have hs2' : src2 < 256 := by dsimp only [maxRegs] at hnr; omega
  let cur := instrStartOff ctx.m st.fnIdx st.pc + jitFuelPrefixBytes
  let addr := nthNat st.regs src1 % u64Mod
  let val := nthNat st.regs src2 % u64Mod
  let j0 := iLoad64 .rax .r15 (slotOff src1)
  let j1 := iLoad64 .rcx .r15 (slotOff src2)
  let j2 := iAddReg64 .rax .rbx
  have haddrEq :
      (BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase) + BitVec.ofNat 64 0 =
        ctx.arenaBase + BitVec.ofNat 64 addr := by
    rw [BitVec.add_zero, BitVec.add_comm, ← bv64_ofNat_mod_u64]
  have hvalNat : (BitVec.ofNat 64 (nthNat st.regs src2)).toNat = val := by
    simp [val, u64Mod]
  have execPrefix : ∀ (hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0)
      (hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1)
      (hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2)
      {P : MachineState → Prop},
      (∀ ms3 : MachineState,
        ms3.pc = ctx.baseAddr + Int64.ofNat
          (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) →
        ms3.data.regs.get64 .rax = BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase →
        ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) →
        PinnedOk ctx st ms3.data.regs →
        JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem →
        Eventually (byteStep1 ctx.img ctx.baseAddr) P ms3) →
      Eventually (byteStep1 ctx.img ctx.baseAddr) P ms := by
    intro hat0 hat1 hat2 _ hcont
    refine sim_binOp_prefix hctx hinv hs1' hs2' hat0 hat1
      (hfwRegs src1 (by omega)) (hfwRegs src2 (by omega)) hmem
      fun ms2 hpc2 hrax2 hrcx2 hpin2 hmem2 => ?_
    refine ev_step1_flags_bind (step_addReg64 hctx hat2 hpc2) fun ms3 _ hms3 => ?_
    have hpc3 : ms3.pc = ctx.baseAddr + Int64.ofNat
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) := by rw [hms3]
    have hrax3 : ms3.data.regs.get64 .rax =
        BitVec.ofNat 64 (nthNat st.regs src1) + ctx.arenaBase := by
      rw [hms3]; dsimp only; rw [reg64_get_set_eq, hrax2, hpin2.rbx]
    have hrcx3 : ms3.data.regs.get64 .rcx = BitVec.ofNat 64 (nthNat st.regs src2) := by
      rw [hms3]; dsimp only; rw [reg64_get_set_ne _ (by decide), hrcx2]
    have hpin3 : PinnedOk ctx st ms3.data.regs := by
      rw [hms3]; dsimp only; exact hpin2.set_scratch
    have hmem3 : JitMemInv ctx st.mem fw st.remDepth raStack ms3.data.dmem := by
      rw [hms3]; exact hmem2
    clear hms3
    exact hcont ms3 hpc3 hrax3 hrcx3 hpin3 hmem3
  rcases hopCases with rfl | rfl | rfl
  · -- store8 (op 20, w = 1)
    let j3 := iStore8 .rax .rcx 0
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨20, dst, src1, src2, imm⟩ =
        [j0, j1, j2, j3] := rfl
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerMod_at_instrBody hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff]; unfold instrX64Bytes
      rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨20, dst, src1, src2, imm⟩, hlow]
      dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
    refine execPrefix hat0 hat1 hat2 fun ms3 hpc3 hrax3 hrcx3 hpin3 hmem3 => ?_
    have hv : Int.toBytes 1 ((BitVec.ofNat 64 (nthNat st.regs src2)).take 8).toInt =
        Int.toBytes 1 (val : Int) := by rw [toBytes1_take8, hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := jitMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine ev_step1 (step_store8 hctx hat3 hpc3 (by rw [hrax3, haddrEq]; exact hz)) (.done _ ?_)
    refine ⟨hnextGuard, by rw [hlenSum], by rw [storeLE_length]; exact hinv.mem_len,
      hinv.fuel_lt, hpin3.rbx, hpin3.rbp, hpin3.r12, hpin3.r13, hpin3.r14, hpin3.r15, hpin3.rsp,
      hinv.depth_eq, fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, ?_⟩
    dsimp only; rw [hrax3, hrcx3, haddrEq]; exact hmem'
  · -- store32 (op 21, w = 4)
    let j3 := iStore32 .rax .rcx 0
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨21, dst, src1, src2, imm⟩ =
        [j0, j1, j2, j3] := rfl
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerMod_at_instrBody hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff]; unfold instrX64Bytes
      rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨21, dst, src1, src2, imm⟩, hlow]
      dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
    refine execPrefix hat0 hat1 hat2 fun ms3 hpc3 hrax3 hrcx3 hpin3 hmem3 => ?_
    have hv : Int.toBytes 4 ((BitVec.ofNat 64 (nthNat st.regs src2)).take 32).toInt =
        Int.toBytes 4 (val : Int) := by rw [toBytes4_take32, hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := jitMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine ev_step1 (step_store32 hctx hat3 hpc3 (by rw [hrax3, haddrEq]; exact hz)) (.done _ ?_)
    refine ⟨hnextGuard, by rw [hlenSum], by rw [storeLE_length]; exact hinv.mem_len,
      hinv.fuel_lt, hpin3.rbx, hpin3.rbp, hpin3.r12, hpin3.r13, hpin3.r14, hpin3.r15, hpin3.rsp,
      hinv.depth_eq, fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, ?_⟩
    dsimp only; rw [hrax3, hrcx3, haddrEq]; exact hmem'
  · -- store64 (op 22, w = 8)
    let j3 := iStore64 .rax .rcx 0
    have hlow : lowerInstrBodyAt ctx.m st.fnIdx cur ⟨22, dst, src1, src2, imm⟩ =
        [j0, j1, j2, j3] := rfl
    have hat0 : AtByteOff (lowerMod ctx.m) 0 cur j0 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_head)
    have hat1 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0) j1 :=
      lowerMod_at_instrBody hf hi (by rw [hlow]; exact atByteOff_tail atByteOff_head)
    have hat2 : AtByteOff (lowerMod ctx.m) 0 (cur + jitInstrBytes j0 + jitInstrBytes j1) j2 :=
      lowerMod_at_instrBody hf hi
        (by rw [hlow]; exact atByteOff_tail (atByteOff_tail atByteOff_head))
    have hat3 : AtByteOff (lowerMod ctx.m) 0
        (cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2) j3 :=
      lowerMod_at_instrBody hf hi (by
        rw [hlow]; exact atByteOff_tail (atByteOff_tail (atByteOff_tail atByteOff_head)))
    have hlenSum :
        cur + jitInstrBytes j0 + jitInstrBytes j1 + jitInstrBytes j2 + jitInstrBytes j3 =
          instrStartOff ctx.m st.fnIdx (st.pc + 1) := by
      rw [hnextOff]; unfold instrX64Bytes
      rw [← listBytes_lowerInstrBodyAt ctx.m st.fnIdx cur ⟨22, dst, src1, src2, imm⟩, hlow]
      dsimp only [cur]; simp only [listBytes, Nat.add_zero, Nat.add_assoc]; try rfl
    refine execPrefix hat0 hat1 hat2 fun ms3 hpc3 hrax3 hrcx3 hpin3 hmem3 => ?_
    have hv : Int.toBytes 8 (BitVec.ofNat 64 (nthNat st.regs src2)).toInt =
        Int.toBytes 8 (val : Int) := by rw [toBytes_bv_eq_nat (w := 8), hvalNat]
    obtain ⟨⟨z, hz⟩, hmem'⟩ := jitMemInv_store_arena hctx hmem3 hinv.mem_len hbd hv
    refine ev_step1 (step_store64 hctx hat3 hpc3 (by rw [hrax3, haddrEq]; exact hz)) (.done _ ?_)
    refine ⟨hnextGuard, by rw [hlenSum], by rw [storeLE_length]; exact hinv.mem_len,
      hinv.fuel_lt, hpin3.rbx, hpin3.rbp, hpin3.r12, hpin3.r13, hpin3.r14, hpin3.r15, hpin3.rsp,
      hinv.depth_eq, fw, raStack, hfwLen, hfwFuel, hfwRegs, hcs, ?_⟩
    dsimp only; rw [hrax3, hrcx3, haddrEq]; exact hmem'

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
