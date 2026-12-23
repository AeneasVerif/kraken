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

-- `cwd`/`cdq`/`cqo` sign-extend `%ax`/`%eax`/`%rax` into `%dx`/`%edx`/`%rdx` without touching flags.
private def runOpW {w : Width} (op : Operation w) (s : MachineData) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩) (fun _ _ => .unimplemented "jump") with
  | .done st => some st.data
  | _ => none

#guard runOpW (w := .W64) .cwd { busy with regs := { rax := 0x8000000000000000, rdx := 0x1234 } } ==
  some { busy with regs := { rax := 0x8000000000000000, rdx := 0xffffffffffffffff } }
#guard runOpW (w := .W64) .cwd { busy with regs := { rax := 0x7fffffffffffffff, rdx := 0x1234 } } ==
  some { busy with regs := { rax := 0x7fffffffffffffff, rdx := 0 } }
#guard runOpW (w := .W32) .cwd { busy with regs := { rax := 0x0000000080000000, rdx := 0x1234567800000000 } } ==
  some { busy with regs := { rax := 0x0000000080000000, rdx := 0x00000000ffffffff } }
#guard runOpW (w := .W32) .cwd { busy with regs := { rax := 0xffffffff7fffffff, rdx := 0x12345678deadbeef } } ==
  some { busy with regs := { rax := 0xffffffff7fffffff, rdx := 0 } }
#guard runOpW (w := .W16) .cwd { busy with regs := { rax := 0x0000000000008000, rdx := 0x12345678deadbeef } } ==
  some { busy with regs := { rax := 0x0000000000008000, rdx := 0x12345678deadffff } }
#guard runOpW (w := .W16) .cwd { busy with regs := { rax := 0xffffffffffff7fff, rdx := 0x12345678deadbeef } } ==
  some { busy with regs := { rax := 0xffffffffffff7fff, rdx := 0x12345678dead0000 } }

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

/-! `toBitVec32x4` and `ofBitVec32x4` order the dwords from the lowest up. -/

#guard (0x33333333_22222222_11111111_00000000#128).toBitVec32x4 ==
  (0x00000000#32, 0x11111111#32, 0x22222222#32, 0x33333333#32)
#guard BitVec.ofBitVec32x4 (0x00000000#32, 0x11111111#32, 0x22222222#32, 0x33333333#32) ==
  0x33333333_22222222_11111111_00000000#128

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
  dsimp +zeta only [Operation.interp, RegOrMem.interp, Reg64s.get, Reg64s.get64, Reg.base,
    Reg.offset]
  simp only [hrcx, UInt64.toBitVec_zero,
    show (((0#64).drop 0).take Width.W64.bits == 0) = true from rfl, Bool.true_or, ↓reduceIte,
    Kraken.Effects.All, not_false_eq_true]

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

/-! Intel SDM Vol. 1 §14.5.2 FMA3 NaN precedence (`src1 > src2 > dst`) for `vfmadd231{sd,pd}`. -/

private def qnan1 : BitVec 64 := 0x7ff8000000000001#64
private def qnan2 : BitVec 64 := 0x7ff8000000000002#64
private def qnan3 : BitVec 64 := 0x7ff8000000000003#64
private def snan1 : BitVec 64 := 0x7ff0000000000011#64
private def snan2 : BitVec 64 := 0x7ff0000000000022#64
private def snan3 : BitVec 64 := 0x7ff0000000000033#64
private def f64Zero : BitVec 64 := 0x0000000000000000#64
private def f64One  : BitVec 64 := 0x3ff0000000000000#64
private def f64Inf  : BitVec 64 := 0x7ff0000000000000#64
private def qnanIndef : BitVec 64 := 0xfff8000000000000#64

#guard sseFma231_64 qnan1 qnan2 qnan3 == qnan2
#guard sseFma231_64 snan1 snan2 snan3 == (snan2 ||| 0x0008000000000000#64)
#guard sseFma231_64 qnan1 f64One snan3 == (snan3 ||| 0x0008000000000000#64)
#guard sseFma231_64 snan1 f64One f64One == (snan1 ||| 0x0008000000000000#64)
#guard sseFma231_64 qnan1 f64Zero f64Inf == qnan1
#guard sseFma231_64 f64One f64Zero f64Inf == qnanIndef

private def runAvx128 (op : AvxOperation .W128) (s : MachineData) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩) with
  | .done st => some st.data
  | _ => none

private def runAvx256 (op : AvxOperation .W256) (s : MachineData) : Option MachineData :=
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  match op.interp ⟨0, 1⟩ s (fun s => .done ⟨s, 1⟩) with
  | .done st => some st.data
  | _ => none

-- `vfmadd231sd` selects NaNs in `src1 > src2 > dst` order, preserves `dst[127:64]`, and zeros
-- `dst[511:128]`.
#guard
  let hi128 : BitVec 64 := 0xfeedfacecafebeef#64
  let poison : BitVec 384 := 0xdeadbeef#384
  let s0 : MachineData :=
    { zmms :=
        (({} : RegZmms).set (.zmm .mm0) (poison ++ hi128 ++ qnan1)
          |>.set (.zmm .mm1) (0#448 ++ snan2)
          |>.set (.zmm .mm2) (0#448 ++ qnan3)) }
  match runAvx128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))) s0 with
  | some s1 =>
    s1.zmms.get (.zmm .mm0) == (0#384 ++ hi128 ++ (snan2 ||| 0x0008000000000000#64))
  | none => false

-- `vfmadd231sd` prefers `src2` NaN over `dst` NaN when `src1` is finite.
#guard
  let s0 : MachineData :=
    { zmms :=
        (({} : RegZmms).set (.zmm .mm0) (0#448 ++ qnan1)
          |>.set (.zmm .mm1) (0#448 ++ f64One)
          |>.set (.zmm .mm2) (0#448 ++ snan3)) }
  match runAvx128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))) s0 with
  | some s1 => s1.zmms.get (.xmm .mm0) == (0#64 ++ (snan3 ||| 0x0008000000000000#64))
  | none => false

-- `vfmadd231pd` (YMM) obeys per-lane `src1 > src2 > dst` NaN precedence and zeros `[511:256]`.
#guard
  let pack4 (l3 l2 l1 l0 : BitVec 64) : BitVec 512 :=
    0xdeadbeef#256 ++ l3 ++ l2 ++ l1 ++ l0
  let s0 : MachineData :=
    { zmms :=
        (({} : RegZmms).set (.zmm .mm0) (pack4 f64One snan1 qnan1 qnan1)
          |>.set (.zmm .mm1) (pack4 f64Zero f64Zero f64One qnan2)
          |>.set (.zmm .mm2) (pack4 f64Inf f64Inf snan3 qnan3)) }
  match runAvx256 (.vfmadd231pd (.ymm .mm0) (.ymm .mm1) (.avx (.ymm .mm2))) s0 with
  | some s1 =>
    s1.zmms.get (.zmm .mm0) ==
      (0#256 ++ qnanIndef ++ (snan1 ||| 0x0008000000000000#64) ++
        (snan3 ||| 0x0008000000000000#64) ++ qnan2)
  | none => false

theorem sseFma231_64_nan_precedence_src1 :
    sseFma231_64 qnan1 qnan2 qnan3 = qnan2 := by
  rfl

theorem sseFma231_64_nan_precedence_src2_over_dst :
    sseFma231_64 qnan1 f64One snan3 = (snan3 ||| 0x0008000000000000#64) := by
  rfl

theorem sseFma231_64_nan_precedence_dst_over_invalid :
    sseFma231_64 qnan1 f64Zero f64Inf = qnan1 := by
  rfl

theorem vfmadd231sd_nan_precedence :
    let hi128 : BitVec 64 := 0xfeedfacecafebeef#64
    let s0 : MachineData :=
      { zmms :=
          (({} : RegZmms).set (.xmm .mm0) (hi128 ++ qnan1)
            |>.set (.xmm .mm1) (0#64 ++ snan2)
            |>.set (.xmm .mm2) (0#64 ++ qnan3)) }
    (runAvx128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.avx (.xmm .mm2))) s0).map
      (fun st => st.zmms.get (.xmm .mm0)) =
      some (hi128 ++ (snan2 ||| 0x0008000000000000#64)) := by
  rfl

-- `vcvtps2pd` (`.W512`) reads all 8 `f32` lanes from a 256-bit `ymm`/`m256` source (Audit P2-1).
#guard
  letI : Labels := ⟨fun _ => none⟩; letI : AddressSize := ⟨.W64⟩
  let src256 : BitVec 256 :=
    0x40400000#32 ++ 0x7f800000#32 ++ 0xc0000000#32 ++ 0x40800000#32 ++
    0x3f000000#32 ++ 0xbf800000#32 ++ 0x40000000#32 ++ 0x3f800000#32
  let exp512 : BitVec 512 :=
    0x4008000000000000#64 ++ 0x7ff0000000000000#64 ++ 0xc000000000000000#64 ++
    0x4010000000000000#64 ++ 0x3fe0000000000000#64 ++ 0xbff0000000000000#64 ++
    0x4000000000000000#64 ++ 0x3ff0000000000000#64
  let s0 : MachineData := { zmms := ({} : RegZmms).set (.ymm .mm1) src256 }
  (match (AvxOperation.vcvtps2pd (w := .W512) (.zmm .mm0) (.avx (.ymm .mm1))).interp ⟨0, 1⟩ s0
      (fun st => .done ⟨st, 1⟩) with
    | .done st => st.data.zmms.get (.zmm .mm0) == exp512 | _ => false) &&
  accessChecks ((AvxOperation.vcvtps2pd (w := .W512) (.zmm .mm0)
      (.mem ⟨none, none, .int64 0x1000⟩)).interp ⟨0, 1⟩ s (fun st => .done ⟨st, 1⟩)) ==
    some ([(0x1000, 0x1020)], [])
