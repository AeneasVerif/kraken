module

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.Tactics

open Kraken (Labels)

/-! Concrete-evaluation tests of semantics that the native asm tests can't observe. -/

private partial def accessChecks :
    Effects → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok => (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | _ => none

/-- 64 bytes of data memory at `0x1000`. -/
private def s : MachineData := { dmem := (List.replicate 64 0).At 0x1000 }

#guard accessChecks (s.loadAvx 0x1000 .W128 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1000, 0x1010)], [])
#guard accessChecks (s.loadAvx 0x1000 .W256 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1000, 0x1020)], [])
#guard accessChecks (s.loadAvx 0x1000 .W512 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1000, 0x1040)], [])
#guard accessChecks (s.storeAvx (w := .W128) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0x1000, 0x1010)])
#guard accessChecks (s.storeAvx (w := .W256) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0x1000, 0x1020)])
#guard accessChecks (s.storeAvx (w := .W512) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0x1000, 0x1040)])

#guard ([Width.W8, .W16, .W32, .W64].all fun w =>
  accessChecks (s.load 0x1000 w fun _ s => .done ⟨s, 0⟩) ==
    some ([(0x1000, 0x1000 + w.bytes)], []) &&
  accessChecks (s.store (w := w) 0x1000 0 fun s => .done ⟨s, 0⟩) ==
    some ([], [(0x1000, 0x1000 + w.bytes)]))

#guard accessChecks (s.loadAvx 0x1001 .W128 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0x1001, 0x1011)], [])
#guard match s.loadAvx 0x1001 .W128 (fun _ s => .done ⟨s, 0⟩) (checkAlign := true) with
  | .gp_unaligned addr bytes => addr == 0x1001 && bytes == 16
  | _ => false
#guard match s.storeAvx (w := .W128) 0x1001 0 (fun s => .done ⟨s, 0⟩) (checkAlign := true) with
  | .gp_unaligned addr bytes => addr == 0x1001 && bytes == 16
  | _ => false

private def wrapping : MachineData :=
  { dmem := (List.replicate 64 0).At 0xfffffffffffffff8 }

#guard accessChecks (wrapping.load 0xffffffffffffffff .W8 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xffffffffffffffff, UInt64.size)], [])
#guard accessChecks (wrapping.loadAvx 0xfffffffffffffff8 .W128 fun _ s => .done ⟨s, 0⟩) ==
  some ([(0xfffffffffffffff8, UInt64.size), (0, 8)], [])
#guard accessChecks (wrapping.storeAvx (w := .W128) 0xfffffffffffffff8 0 fun s => .done ⟨s, 0⟩) ==
  some ([], [(0xfffffffffffffff8, UInt64.size), (0, 8)])

/-! `cld`/`std` write only the direction flag. -/

private def runOp (op : Operation .W64) (s : MachineData) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩) (fun _ _ => .unimplemented "jump") with
  | .done st => some st.data
  | _ => none

/-- A state with every status flag set and some register and memory contents. -/
private def busy : MachineData :=
  { s with regs := { rax := 7 }, status := .mk true true true true true true }

#guard runOp .std busy == some { busy with df := true }
#guard runOp .cld { busy with df := true } == some busy
#guard runOp .cld busy == some busy
#guard (runOp .std busy >>= runOp .std) == some { busy with df := true }
#guard (runOp .std busy >>= runOp .cld) == some busy

#guard ([PrefetchLevel.t0, .t1, .t2, .nta].all fun h =>
  runOp (.prefetch h ⟨none, none, .int64 0⟩) busy == some busy &&
  letI : Labels := ⟨fun _ => none⟩
  letI : AddressSize := ⟨.W64⟩
  accessChecks (Operation.interp (w := .W64) (.prefetch h ⟨none, none, .int64 0⟩) ⟨0, 1⟩ busy
    (fun s => .done ⟨s, 1⟩) (fun _ _ => .unimplemented "jump")) == some ([], []))

/-! `interp!` and `jcc` resolve labels through the `Labels` instance. -/

@[instance_reducible] private def known : Labels := ⟨fun l => if l == "known" then some 16 else none⟩

#guard (letI := known; ConstExpr.interp! (.add (.label "known") (.int64 4)) ⟨0, 5⟩) == 20

#guard match (letI := known; letI : AddressSize := ⟨.W64⟩
    Operation.interp (w := .W64) (.jcc .z "known") ⟨0, 2⟩ { s with status := { s.status with zf := true } } (fun st => .done ⟨st, 2⟩) (fun a st => .done ⟨st, a⟩)) with
  | .done st => st.pc == 16
  | _ => false

private def runLoop (aw : Width) (cond : Option ZfCond) (s : MachineData) : Option (MachineData × Int64) :=
  letI := known
  letI : AddressSize := ⟨aw⟩
  match Operation.interp (w := .W64) (.loop cond "known") ⟨0, 2⟩ s
      (fun st => .done ⟨st, 2⟩) (fun a st => .done ⟨st, a⟩) with
  | .done st => some (st.data, st.pc)
  | _ => none

#guard match runLoop .W64 none (busy.setReg (.low .rcx .W64) 2) with
  | some (s', 16) => s'.regs.rcx == 1 && s'.status == busy.status
  | _ => false

#guard match runLoop .W64 none (busy.setReg (.low .rcx .W64) 1) with
  | some (s', 2) => s'.regs.rcx == 0 && s'.status == busy.status
  | _ => false

#guard match runLoop .W64 none (busy.setReg (.low .rcx .W64) 0) with
  | some (s', 16) => s'.regs.rcx == UInt64.ofNat (2 ^ 64 - 1)
  | _ => false

#guard match runLoop .W64 (some .e) { s.setReg (.low .rcx .W64) 2 with status := { s.status with zf := true } } with
  | some (s', 16) => s'.regs.rcx == 1
  | _ => false

#guard match runLoop .W64 (some .e) { s.setReg (.low .rcx .W64) 2 with status := { s.status with zf := false } } with
  | some (s', 2) => s'.regs.rcx == 1
  | _ => false

#guard match runLoop .W64 (some .e) { s.setReg (.low .rcx .W64) 1 with status := { s.status with zf := true } } with
  | some (s', 2) => s'.regs.rcx == 0
  | _ => false

#guard match runLoop .W64 (some .ne) { s.setReg (.low .rcx .W64) 2 with status := { s.status with zf := false } } with
  | some (s', 16) => s'.regs.rcx == 1
  | _ => false

#guard match runLoop .W64 (some .ne) { s.setReg (.low .rcx .W64) 2 with status := { s.status with zf := true } } with
  | some (s', 2) => s'.regs.rcx == 1
  | _ => false

#guard match runLoop .W32 none (s.setReg (.low .rcx .W64) 0x100000001) with
  | some (s', 2) => s'.regs.rcx == 0
  | _ => false

#guard match runLoop .W32 none (s.setReg (.low .rcx .W64) 0x100000002) with
  | some (s', 16) => s'.regs.rcx == 1
  | _ => false

#guard match runLoop .W16 none (s.setReg (.low .rcx .W64) 0x1000000010001) with
  | some (s', 2) => s'.regs.rcx == 0x1000000010000
  | _ => false

#guard match runLoop .W16 none (s.setReg (.low .rcx .W64) 0x1000000010002) with
  | some (s', 16) => s'.regs.rcx == 0x1000000010001
  | _ => false

/-! `toBitVec32x4` and `ofBitVec32x4` order the dwords from the lowest up. -/

#guard (0x33333333_22222222_11111111_00000000#128).toBitVec32x4 ==
  (0x00000000#32, 0x11111111#32, 0x22222222#32, 0x33333333#32)
#guard BitVec.ofBitVec32x4 (0x00000000#32, 0x11111111#32, 0x22222222#32, 0x33333333#32) ==
  0x33333333_22222222_11111111_00000000#128

/-! `toLanes` and `Lanes.toBitVec` order the lanes from the lowest up, at other widths too. -/

#guard (0x33333333_33333333_22222222_22222222_11111111_11111111_00000000_00000000#256).toLanes .W64 ==
  (0x00000000_00000000#64, 0x11111111_11111111#64, 0x22222222_22222222#64, 0x33333333_33333333#64)
#guard Lanes.toBitVec (laneW := .W128) (simdW := .W256) (1#128, 2#128) == (2#256 <<< 128 ||| 1#256)

/-! A vector has no lanes as wide as itself. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `grind` failed
-/
#guard_msgs (substring := true) in
example (x : BitVec 128) := x.toLanes .W128 (simdW := .W128)

private def runDiv (prog : Program) : Option String :=
  let exe := Program.fakeLayout ([.label "start"] ++ prog ++ [.label "end"])
  let r : Except String Unit := do
    let some start := exe.labels.label? "start" | throw "missing start"
    let stop := exe.labels.label? "end"
    let _ ← exe.eval ⟨{}, start⟩ (fun s => some s.pc == stop)
  match r with | .ok () => none | .error e => some e

private def divideError : Option String := some "#DE: Divide error"

#guard runDiv ⸨prog| movq $5, %rax; divq %rcx ⸩ == divideError
#guard runDiv ⸨prog| movabsq $0x3333333300000000, %rcx; movl $5, %eax; divl %ecx ⸩ == divideError
#guard runDiv ⸨prog| movq $5, %rax; idivb %cl ⸩ == divideError
#guard runDiv ⸨prog| movq $1, %rdx; movq $1, %rcx; divq %rcx ⸩ == divideError
#guard runDiv ⸨prog| movl $1, %edx; movl $0, %eax; movl $1, %ecx; divl %ecx ⸩ == divideError
#guard runDiv ⸨prog| movw $1, %dx; movw $0, %ax; movw $1, %cx; divw %cx ⸩ == divideError
#guard runDiv ⸨prog| movw $0x100, %ax; movb $1, %cl; divb %cl ⸩ == divideError
#guard runDiv ⸨prog| movq $1, %rdx; divq %rdx ⸩ == divideError
#guard runDiv ⸨prog| movq $-1, %rdx; movabsq $0x8000000000000000, %rax; movq $-1, %rcx; idivq %rcx ⸩ ==
  divideError
#guard runDiv ⸨prog| movl $-1, %edx; movl $0x80000000, %eax; movl $-1, %ecx; idivl %ecx ⸩ ==
  divideError
#guard runDiv ⸨prog| movw $-1, %dx; movw $-32768, %ax; movw $-1, %cx; idivw %cx ⸩ == divideError
#guard runDiv ⸨prog| movw $-128, %ax; movb $-1, %cl; idivb %cl ⸩ == divideError
#guard runDiv ⸨prog| movl $0x80000000, %eax; movl $1, %ecx; idivl %ecx ⸩ == divideError
#guard runDiv ⸨prog| movw $-258, %ax; movb $2, %cl; idivb %cl ⸩ == divideError
#guard runDiv ⸨prog| movq $-1, %rax; movq $-1, %rdx; movq $-1, %rcx; divq %rcx ⸩ == divideError

#guard match (letI : Labels := ⟨fun _ => none⟩; letI : AddressSize := ⟨.W64⟩
    Operation.interp (w := .W64) (.div (.reg (.low .rcx .W64))) ⟨0, 3⟩ {}
      (fun st => .done ⟨st, 3⟩) (fun a st => .done ⟨st, a⟩)) with
  | .divide_error => true
  | _ => false

example (s : MachineData) (hrcx : s.regs.rcx = 0) :
    ¬ (letI : Labels := ⟨fun _ => none⟩; letI : AddressSize := ⟨.W64⟩
      Operation.interp (w := .W64) (.div (.reg (.low .rcx .W64))) ⟨0, 3⟩ s
        (fun st => .done ⟨st, 3⟩) (fun a st => .done ⟨st, a⟩)).All (fun _ => True) := by
  simp only [Operation.interp, RegOrMem.interp, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset,
    hrcx, UInt64.toBitVec_zero]
  rw [show (((0#64).drop 0).take Width.W64.bits == 0) = true from rfl]
  simp [Kraken.Effects.All]

private def divqStepProg : Program := ⸨prog| divq %rcx ⸩

example [layout : Kraken.WellFormedLayout divqStepProg] (s : MachineData)
    (hrdx : s.regs.rdx = 0) (hrcx : s.regs.rcx ≠ 0) :
    Eventually (step1 divqStepProg.toExecutable)
      (fun st =>
        st.pc = divqStepProg.toExecutable.addrOf divqStepProg.length ∧
        st.data.regs.rax = s.regs.rax / s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rax % s.regs.rcx ∧
        st.data.regs.rbx = s.regs.rbx ∧
        st.data.df = s.df ∧
        st.data.dmem = s.dmem)
      ⟨s, layout.start⟩ := by
  kprologue divqStepProg with s
  sym => kstep; tactic =>
  split
  · exfalso
    have hlt : rax.toNat / rcx.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) rax.toNat_lt_size
    have hne : rcx.toBitVec ≠ 0#64 := fun h => hrcx (UInt64.eq_of_toBitVec_eq h)
    grind
  · intro _
    refine Eventually.done _ ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; grind [BitVec.toNat_udiv]
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; grind [BitVec.toNat_umod]

/-! `vmovdqa` faults on a memory operand not aligned to its width, and `vmovdqu` does not. -/

private def runAvx {w} (op : AvxOperation w) : Effects :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩)

private def at0x1010 {w} : AvxRegOrMem w := .mem { base := none, idx := none, disp := .int64 0x1010 }

#guard match runAvx (w := .W256) (.vmovdqa (.avx (.ymm .mm0)) at0x1010) with
  | .gp_unaligned addr bytes => addr == 0x1010 && bytes == 32
  | _ => false
#guard match runAvx (w := .W256) (.vmovdqa at0x1010 (.avx (.ymm .mm0))) with
  | .gp_unaligned addr bytes => addr == 0x1010 && bytes == 32
  | _ => false
#guard match runAvx (w := .W128) (.vmovdqa (.avx (.xmm .mm0)) at0x1010) with
  | .require_read_access .. => true
  | _ => false
#guard match runAvx (w := .W256) (.vmovdqu (.avx (.ymm .mm0)) at0x1010) with
  | .require_read_access .. => true
  | _ => false

/-! A shift count in memory is 128 bits wide whatever the operation width. -/

#guard accessChecks (runAvx (w := .W512)
    (.vpsll .W32 (.avx (.zmm .mm0)) (.avx (.zmm .mm1)) (.regOrMem at0x1010))) ==
  some ([(0x1010, 0x1020)], [])

/-! `vpermi2b` picks bytes by the low bits of each index byte, and the table by the next bit up. -/

#guard
  let a := 0x0f0e0d0c0b0a09080706050403020100#128
  let b := 0x1f1e1d1c1b1a19181716151413121110#128
  let idx := 0xff_e0_9f_80_7f_60_5f_40_3f_20_1f_10_0f_05_11_00#128
  BitVec.permute2 8 idx a b == 0x1f_00_1f_00_1f_00_1f_00_1f_00_1f_10_0f_05_11_00#128

/-! A legacy SSE shift faults on a count in memory that is not 16-byte aligned, and the VEX form does not. -/

private def at0x1008 {w} : AvxRegOrMem w := .mem { base := none, idx := none, disp := .int64 0x1008 }

#guard match runAvx (w := .W128) (.psll .W32 (.avx (.xmm .mm0)) (.regOrMem at0x1008)) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpsll .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.regOrMem at0x1008)) with
  | .require_read_access .. => true
  | _ => false
