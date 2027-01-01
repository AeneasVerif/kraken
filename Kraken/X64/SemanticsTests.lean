module

import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
meta import Kraken.X64.Parser
import Kraken.Tactics

open Kraken (Labels)
open Kraken.X64

/-! Concrete-evaluation tests of semantics that the native asm tests can't observe. -/

private partial def accessChecks :
    Effects → Option (List (Nat × Nat) × List (Nat × Nat))
  | .done _ => some ([], [])
  | .require_read_access p ok => (accessChecks (ok ())).map fun (rs, ws) => ((p.lower.val, p.upper.val) :: rs, ws)
  | .require_write_access p ok => (accessChecks (ok ())).map fun (rs, ws) => (rs, (p.lower.val, p.upper.val) :: ws)
  | .require_exec_access _ ok => accessChecks (ok ())
  | @Kraken.Effects.undefined _ _ _ t cont => accessChecks (cont (t.from_hash 0))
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

/-! `toLanes` and `Lanes.toBitVec` order the lanes from the lowest up, at other widths too. -/

#guard (0x33333333_33333333_22222222_22222222_11111111_11111111_00000000_00000000#256).toLanes .W64 ==
  (0x00000000_00000000#64, 0x11111111_11111111#64, 0x22222222_22222222#64, 0x33333333_33333333#64)
#guard Lanes.toBitVec (laneW := .W128) (simdW := .W256) (1#128, 2#128) == (2#256 <<< 128 ||| 1#256)

/-! A vector has no lanes as wide as itself. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `grind` has failed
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
  BitVec.permute2 (w := .W128) .W8 idx a b == 0x1f_00_1f_00_1f_00_1f_00_1f_00_1f_10_0f_05_11_00#128

/-! A legacy SSE shift faults on a count in memory that is not 16-byte aligned, and the VEX form does not. -/

private def at0x1008 {w} : AvxRegOrMem w := .mem { base := none, idx := none, disp := .int64 0x1008 }

#guard match runAvx (w := .W128) (.psll .W32 (.avx (.xmm .mm0)) (.regOrMem at0x1008)) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpsll .W32 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.regOrMem at0x1008)) with
  | .require_read_access .. => true
  | _ => false

/-! An unpack interleaves the lanes of the low or the high half of each 16-byte block. -/

#guard
  let a := 0x0f0e0d0c0b0a09080706050403020100#128
  let b := 0x1f1e1d1c1b1a19181716151413121110#128
  BitVec.unpack (w := .W128) .W8 (high := false) a b == 0x17_07_16_06_15_05_14_04_13_03_12_02_11_01_10_00#128
#guard
  let a := 0x33333333_22222222_11111111_00000000_77777777_66666666_55555555_44444444#256
  let b := 0xbbbbbbbb_aaaaaaaa_99999999_88888888_ffffffff_eeeeeeee_dddddddd_cccccccc#256
  BitVec.unpack (w := .W256) .W32 (high := true) a b ==
    0xbbbbbbbb_33333333_aaaaaaaa_22222222_ffffffff_77777777_eeeeeeee_66666666#256

/-! `vperm2i128` picks each half of its result by two bits of the immediate, and zeroes it by a third. -/

#guard
  let a := 0x11111111111111111111111111111111_00000000000000000000000000000000#256
  let b := 0x33333333333333333333333333333333_22222222222222222222222222222222#256
  a.permute2Halves b 0x21#8 ==
    0x22222222222222222222222222222222_11111111111111111111111111111111#256 &&
  a.permute2Halves b 0x83#8 ==
    0x00000000000000000000000000000000_33333333333333333333333333333333#256

/-! A legacy SSE unpack faults on a memory operand that is not 16-byte aligned, and the VEX form does not. -/

#guard match runAvx (w := .W128) (.punpckl .W8 (.avx (.xmm .mm0)) at0x1008) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpunpckl .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008) with
  | .require_read_access .. => true
  | _ => false

/-! Legacy `pcmpeq*` faults on unaligned memory, whereas `vpcmpeq*` does not. -/

#guard [Width.W8, .W16, .W32, .W64].all fun n =>
  match runAvx (w := .W128) (.pcmpeq n (.avx (.xmm .mm0)) at0x1008) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard [Width.W8, .W16, .W32, .W64].all fun n =>
  match runAvx (w := .W128) (.vpcmpeq n (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008) with
  | .require_read_access .. => true
  | _ => false

/-! `vpermb` picks bytes by the low bits of each index byte and clears bits above the operation width. -/

#guard
  let : Labels := ⟨fun _ => none⟩
  let : AddressSize := ⟨.W64⟩
  let idx := 0xff_f0_81_7f_40_33_22_11_10_0f_0e_0d_05_03_01_00#128
  let tbl := 0x1f_1e_1d_1c_1b_1a_19_18_17_16_15_14_13_12_11_10#128
  let s0 := (((s.setAvxReg (.zmm .mm0) (BitVec.allOnes 512))
    |>.setAvxReg (.xmm .mm1) idx)
    |>.setAvxReg (.xmm .mm2) tbl)
  match (AvxOperation.vperm (w := .W128) .W8
      (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) (.avx (.xmm .mm2))).interp ⟨0, 1⟩ s0 (fun s => .done ⟨s, 1⟩) with
  | .done ⟨s1, _⟩ =>
    s1.zmms.get (.zmm .mm0) ==
      (0x1f_10_11_1f_10_13_12_11_10_1f_1e_1d_15_13_11_10#128).zeroExtend 512
  | _ => false

/-! A carry-less product drops the carries: `(x + 1) ^ 2 = x ^ 2 + 1`, and `x ^ 63 * x ^ 63 = x ^ 126`. -/

#guard BitVec.clmul 0b11#64 0b11#64 == 0b101#128 &&
  BitVec.clmul (1#64 <<< 63) (1#64 <<< 63) == 1#128 <<< 126

/-! In each 16-byte block, bit 0 of the immediate picks the quadword of the first factor, and bit 4 that of
the second. -/

#guard
  let a := 0x0000000000000003_0000000000000002_0000000000000001_0000000000000008#256
  let b := 0x0000000000000007_0000000000000006_0000000000000005_0000000000000004#256
  BitVec.clmulQwords (w := .W256) a b 0x01#8 == 0x0000000000000000000000000000000a_00000000000000000000000000000004#256 &&
  BitVec.clmulQwords (w := .W256) a b 0x10#8 == 0x0000000000000000000000000000000e_00000000000000000000000000000028#256

/-! A legacy `pclmulqdq` faults on a memory operand that is not 16-byte aligned, and the VEX form does not. -/

#guard match runAvx (w := .W128) (.pclmulqdq (.avx (.xmm .mm0)) at0x1008 (.int64 0)) with
  | .gp_unaligned addr bytes => addr == 0x1008 && bytes == 16
  | _ => false
#guard match runAvx (w := .W128) (.vpclmulqdq (.avx (.xmm .mm0)) (.avx (.xmm .mm1)) at0x1008 (.int64 0)) with
  | .require_read_access .. => true
  | _ => false

section nop_and_align

private def nopAlignProg : Program := ⸨prog|
  .align 16
  .align 16, 0x90
  .nop
  .nop 4
  .nops 5
  .nops 0
  nop
  nopl (%rax)
⸩

example [l : Kraken.Layout nopAlignProg] :
    l.size 0 = l.alignSize 0 ∧
    l.size 1 = l.alignSize 1 ∧
    l.size 2 = l.instrSize 2 ∧
    l.size 3 = l.instrSize 3 ∧
    l.size 4 = 5 ∧
    l.size 5 = 0 ∧
    l.size 6 = l.instrSize 6 ∧
    l.size 7 = l.instrSize 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 none) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 0 none) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 none) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .unimplemented _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 (some 0x90)) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 8⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 (some 0)) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.align 16 (some 0)) s ⟨0, 8⟩ (fun st => .done ⟨st, 8⟩) (fun _ _ => .unimplemented "jmp")) with
  | .unimplemented _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nop none) s ⟨0, 1⟩ (fun st => .done ⟨st, 1⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 1⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nop (some 4)) s ⟨0, 4⟩ (fun st => .done ⟨st, 4⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 4⟩ && match ok () with | .done _ => true | _ => false
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nops 0) s ⟨0, 0⟩ (fun st => .done ⟨st, 0⟩) (fun _ _ => .unimplemented "jmp")) with
  | .done _ => true
  | _ => false
#guard match (letI : Labels := ⟨fun _ => none⟩
    Directive.interp (.nops 5) s ⟨0, 5⟩ (fun st => .done ⟨st, 5⟩) (fun _ _ => .unimplemented "jmp")) with
  | .require_exec_access p ok => p == ⟨0, 5⟩ && match ok () with | .done _ => true | _ => false
  | _ => false

private def nopExecProg : Program := ⸨prog|
  .align 0
  .align 16, 0x90
  .nop
  .nop 4
  .nops 5
  .nops 0
  nop
  nopl (%rax)
⸩

example [Kraken.WellFormedLayout nopExecProg] :
    FragmentSpec nopExecProg (fun _ => True) (fun s s' => s' = s) := by
  intro s _
  kprologue nopExecProg with s
  sym => kstep; tactic =>
  exact Eventually.done _ ⟨rfl, rfl⟩

end nop_and_align

#eval repr <$> Kraken.X64.Parser.Meta.parse "
  jmp b
a:
  .long 0
b:
  leaq b - a(%rip), %rax
"

/-! Bit-test (`bt`, `bts`, `btr`, `btc`) accesses, flags, and MMIO ordering. -/

private def runInstr (i : Instr) (st : MachineData := s) (p : Std.Rco Int64 := ⟨0, 1⟩) : Effects :=
  let : Labels := ⟨fun _ => none⟩
  i.interp st p (fun st => .done ⟨st, p.upper⟩) (fun _ _ => .unimplemented "jump")

private def accesses (i : Instr) (st : MachineData := s) (p : Std.Rco Int64 := ⟨0, 1⟩) :=
  accessChecks (runInstr i st p)

#guard accesses ⸨instr| btl $37, 0x1008 ⸩ == some ([(0x1008, 0x100c)], [])
#guard accesses ⸨instr| btw %cx, 0x1008 ⸩ { s with regs.rcx := 0xffff } ==
  some ([(0x1006, 0x1008)], [])
#guard accesses ⸨instr| btl %ecx, 0x1008 ⸩ { s with regs.rcx := 0xffffffff } ==
  some ([(0x1004, 0x1008)], [])
#guard accesses ⸨instr| btq %rcx, 0x1008 ⸩ { s with regs.rcx := 0xffffffffffffffff } ==
  some ([(0x1000, 0x1008)], [])
#guard accesses ⸨instr| btl %ecx, 0x1001 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x1005, 0x1009)], [])
#guard accesses ⸨instr| btsl $0, 0x1008 ⸩ { dmem := (List.replicate 64 0xff).At 0x1000 } ==
  some ([(0x1008, 0x100c)], [(0x1008, 0x100c)])
#guard accesses ⸨instr| btrl $0, 0x1008 ⸩ == some ([(0x1008, 0x100c)], [(0x1008, 0x100c)])
#guard accesses ⸨instr| btsl %ecx, 0x1008 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x100c, 0x1010)], [(0x100c, 0x1010)])
#guard accesses ⸨instr| btrl %ecx, 0x1008 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x100c, 0x1010)], [(0x100c, 0x1010)])
#guard accesses ⸨instr| btcl %ecx, 0x1008 ⸩ { s with regs.rcx := 32 } ==
  some ([(0x100c, 0x1010)], [(0x100c, 0x1010)])

#guard accesses ⸨instr| btq %rcx, (%rax) ⸩
    { s with regs := { rax := 0x1000000000001000, rcx := 0x8000000000000000 } } ==
  some ([(0x1000, 0x1008)], [])
#guard accesses ⸨instr| btl %ecx, (%eax) ⸩
    { wrapping with regs := { rax := 0x12340000fffffffc, rcx := 32 } } == some ([(0, 4)], [])
#guard accesses ⸨instr| btl %ecx, (%eax) ⸩
    { dmem := (List.replicate 4 0).At 0xfffffffc, regs := { rax := 0, rcx := 0xffffffff } } ==
  some ([(0xfffffffc, 0x100000000)], [])
#guard accesses ⸨instr| btq %rcx, (%eax) ⸩
    { dmem := (List.replicate 8 0).At 0x20001000, regs := { rax := 0x1000, rcx := 0x900000000 } } ==
  some ([(0x20001000, 0x20001008)], [])
#guard accesses ⸨instr| btl %ecx, 4(%rip) ⸩ { s with regs.rcx := 32 } ⟨0x1000, 0x1004⟩ ==
  some ([(0x100c, 0x1010)], [])
#guard
  let e := runInstr ⸨instr| btl $-1, 0x1008 ⸩ { dmem := ([0, 0, 0, 0x80] : List UInt8).At 0x1008 }
  accessChecks e == some ([(0x1008, 0x100c)], []) &&
  match e.run 0 with | .ok st => st.data.status.cf | .error _ => false

private def hasBitTestFlags (i : Instr) (st : MachineData) (cf zf : Bool) : Bool :=
  let st0 := { st with
    status := { cf := !cf, pf := false, af := false, zf, sf := false, of := false }, df := true }
  let e := runInstr i st0
  match e.run 0, e.run 0xffffffffffffffff with
  | .ok lo, .ok hi =>
    lo.data.status == { cf, pf := false, af := false, zf, sf := false, of := false } &&
    hi.data.status == { cf, pf := true, af := true, zf, sf := true, of := true } &&
    lo.data.df && hi.data.df
  | _, _ => false

#guard hasBitTestFlags ⸨instr| btq $3, %rax ⸩ { regs.rax := 8 } (cf := true) (zf := false)
#guard hasBitTestFlags ⸨instr| btq $0, %rax ⸩ { regs.rax := 8 } (cf := false) (zf := true)
#guard hasBitTestFlags ⸨instr| btsq $3, %rax ⸩ { regs.rax := 8 } (cf := true) (zf := true)
#guard hasBitTestFlags ⸨instr| btq $3, 0x1000 ⸩ { dmem := (8 : UInt64).At 0x1000 }
  (cf := true) (zf := false)
#guard hasBitTestFlags ⸨instr| btsq $3, 0x1000 ⸩ { dmem := (8 : UInt64).At 0x1000 }
  (cf := true) (zf := true)
#guard
  let st : MachineData := { dmem := ([0x80] : List UInt8).At 0x1007, regs.rcx := 0x12ff }
  accesses ⸨instr| btb %cl, 0x1008 ⸩ st == some ([(0x1007, 0x1008)], []) &&
  hasBitTestFlags ⸨instr| btb %cl, 0x1008 ⸩ st (cf := true) (zf := false)
#guard
  let st : MachineData := { regs.rax := 0x123456789abcde00 }
  hasBitTestFlags ⸨instr| btsb $3, %al ⸩ st (cf := false) (zf := false) &&
  match (runInstr ⸨instr| btsb $3, %al ⸩ st).run 0 with
  | .ok st' => st'.data.regs.rax == 0x123456789abcde08
  | .error _ => false

#guard Id.run do
  let .require_exec_access _ okE := runInstr ⸨instr| btl %ecx, 0x2000 ⸩ { regs.rcx := 32 }
    | return false
  let .require_read_access _ ok := okE () | return false
  let .nonmem_load _ addr 4 ret := ok () | return false
  let .ok st := (ret (1 : UInt32).toBytes s.dmem).run 0 | return false
  return addr == 0x2004 && st.data.dmem == s.dmem && st.data.status.cf
#guard Id.run do
  let .require_exec_access _ okE := runInstr ⸨instr| btsl %ecx, 0x2000 ⸩ { regs.rcx := 32 }
    | return false
  let .require_read_access _ okR := okE () | return false
  let .nonmem_load _ rAddr 4 retR := okR () | return false
  let .require_write_access _ okW := retR (0 : UInt32).toBytes s.dmem | return false
  let .nonmem_store dmem' wAddr bs retW := okW () | return false
  let .ok st := (retW wrapping.dmem).run 0 | return false
  return rAddr == 0x2004 && dmem' == s.dmem && wAddr == 0x2004 && bs == (1 : UInt32).toBytes &&
    st.data.dmem == wrapping.dmem && !st.data.status.cf

example [Labels] [AddressSize] {w} (r₁ r₂ : Reg w) (p s next jmp post) :
    ((Operation.movbe (.reg r₁) (.reg r₂)).interp p s next jmp).All post → False := id

example [Labels] [AddressSize] {w} (m₁ m₂ : AddrExpr) (p s next jmp post) :
    ((Operation.movbe (w := w) (.mem m₁) (.mem m₂)).interp p s next jmp).All post → False := id
