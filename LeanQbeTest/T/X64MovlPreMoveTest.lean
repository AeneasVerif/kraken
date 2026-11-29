module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.MainLemmas
import LeanQbe.T.Spill
import LeanQbeTest.T.RegaTestKit
meta import Lean
meta import LeanQbe.T.Amd64.TargLemmas
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.RegaTestKit

/-!
# SysV x86-64 `movl` 0-Cycle Pre-Move Tests (`X64MovlPreMoveTest`)

Verifies `X64-2` Part 2 (`movl` 0-cycle pre-moves on `8`/`16`-bit 2-address ops):
1. `movW` (`movWI`) emits `movl` (`movlI`) for `.W8`/`.W16`/`.W32` in non-widening pre-moves
   (`add`, `sub`, `mul`, `xor`, `neg`, `not`, `copy`, `trunc`, `bswap`, `shl`, `aluMem`), saving
   1–2 bytes per pre-move and enabling Zen 5 0-cycle register-rename elimination.
2. `opBitcntIns` (`.W8`/`.W16` `popcnt`, `clz`, `ctz`) continues to emit `movzbl`/`movzwl`
   (`movzxW`) so upper bits `w.bits..31` are cleanly zeroed before 32-bit bit-counting.
3. End-to-end `checkCompile` + directive inspection + upper-bit-garbage `x64GprSpec.op_spec`
   soundness + `std3` axiom audit (`0` `sorry`, `0` `Arm64`/`Vll` imports).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.X64MovlPreMoveTest

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.RegaTestKit

/-! ## 1. Direct ISel `movl` Pre-Move Encodings (`rfl`) -/

theorem movl_premoves_8_16_rfl :
    x64Gpr.op (.add i8) (.gpr .rax, .gpr .rsi, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax, aluBinIns .W8 .add .rdx (.reg (b8 .rsi))], maskAll) ∧
    x64Gpr.op (.xor i16) (.gpr .rax, .gpr .rsi, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax, aluBinIns .W16 .xor .rdx (.reg (h16 .rsi))], maskAll) ∧
    x64Gpr.op (.mul i8) (.gpr .rax, .gpr .rsi, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax, aluBinIns .W8 .mul .rdx (.reg (b8 .rsi))], maskAll) ∧
    x64Gpr.op (.neg i8) (.gpr .rax, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax, ins8 (.neg (.reg (b8 .rdx)))], maskAll) ∧
    x64Gpr.op (.not i16) (.gpr .rax, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax, ins16 (.not (.reg (h16 .rdx)))], maskNone) ∧
    x64Gpr.op (.copy i8) (.gpr .rax, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax], maskNone) ∧
    x64Gpr.op (.trunc 64 16) (.gpr .rax, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax], maskNone) ∧
    x64Gpr.op (.bswap i16) (.gpr .rax, ()) (.gpr .rdx, ()) .default =
      some ([movlD .rdx .rax, ins16 (.rol (.reg (h16 .rdx)) (.imm8 (.int64 8)))],
            maskCF ||| maskOF) ∧
    x64Gpr.aluMem 8 (.add i8) true (.baseDisp .rdi 0) (.gpr .rax) .rdx =
      some ([movlD .rdx .rax, aluBinIns .W8 .add .rdx (.regOrMem (.mem (atReg .rdi)))],
            maskAll) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `opBitcntIns` at `8`/`16` bits MUST preserve `movzbl`/`movzwl` (`movzxW`). -/
theorem bitcnt_keeps_movzx_rfl :
    x64Gpr.op (.popcnt 8) (.gpr .rax, ()) (.gpr .rdx, ()) .default =
      some ([ins32 (.movzx (.reg (d .rdx)) (.reg (b8 .rax))),
             ins32 (.popcnt (d .rdx) (.reg (d .rdx)))], maskAll) ∧
    x64Gpr.op (.clz 16) (.gpr .rax, ()) (.gpr .rax, ()) .default =
      some ([ins32 (.movzx (.reg (d .rax)) (.reg (h16 .rax))),
             ins32 (.lzcnt (d .rax) (.reg (d .rax))),
             aluBinIns .W32 .sub .rax (immBitsOp .W32 16#32)], maskAll) :=
  ⟨rfl, rfl⟩

/-! ## 2. End-to-End Compilation & Emitted Directive Checks -/

meta def x64Chk (fs : List Fn) : Bool :=
  chk x64Target x64Layout x64LegalTarget fs

meta def x64Code (fs : List Fn) : List Directive :=
  codeOf x64Target x64LegalTarget fs

meta def isMovzxReg : Directive → Bool
  | .instr (.regular _ _ (.movzx _ (.reg _))) => true
  | _ => false

meta def isMovlReg : Directive → Bool
  | .instr (.regular _ .W32 (.mov (.reg (.low _ .W32)) (.regOrMem (.reg (.low _ .W32))))) => true
  | _ => false

/-- Non-coalescing `8`/`16`-bit 2-addr binary & unary ops use `movl`, with `0` `movzx`. -/
meta def preMove816Fn : Fn :=
  ⟨"premove_8_16", [i8, i8, i16, i16], [i64], fun _ _ (a, b, c, d, ()) =>
    .let_ (op2 (.add i8) (.var a) (.var b)) fun (s0, ()) =>
    .let_ (op2 (.sub i8) (.var a) (.var b)) fun (d0, ()) =>
    .let_ (op2 (.xor i16) (.var c) (.var d)) fun (x0, ()) =>
    .let_ (op2 (.sub i16) (.var c) (.var d)) fun (y0, ()) =>
    .let_ (op1 (.neg i16) (.var d)) fun (n0, ()) =>
    .let_ (op2 (.add i16) (.var x0) (.var y0)) fun (xy, ()) =>
    .let_ (op2 (.add i16) (.var xy) (.var n0)) fun (xyn, ()) =>
    .let_ (op1 (.trunc 16 8) (.var xyn)) fun (t0, ()) =>
    .let_ (op2 (.xor i8) (.var s0) (.var d0)) fun (z0, ()) =>
    .let_ (op2 (.add i8) (.var z0) (.var t0)) fun (r, ()) =>
    .let_ (op1 (.sext 8 64) (.var r)) fun (out, ()) =>
    .ret (.var out, ())⟩

/-- `popcnt 8` preserves `movzbl` zero-extension so upper garbage bits are masked. -/
meta def popcnt8Fn : Fn :=
  ⟨"popcnt8_fn", [i8], [i8], fun _ _ (a, ()) =>
    .let_ (op1 (.popcnt 8) (.var a)) fun (r, ()) => .ret (.var r, ())⟩

#guard x64Chk [preMove816Fn, popcnt8Fn]
#guard countDirs isMovzxReg (x64Code [preMove816Fn]) == 0
#guard countDirs isMovlReg (x64Code [preMove816Fn]) >= 2
#guard countDirs isMovzxReg (x64Code [popcnt8Fn]) >= 1

/-! ## 3. Machine-Level Soundness Under Upper-Bit Garbage -/

theorem add8_premove_garbage_spec {h : x64Mach.Host} {k : Nat} {s : MachineData}
    {post : MachineState → Prop}
    (ha0 : s.regs.get64 .rax = 0xdeadbeef_0000ff05#64)
    (hb0 : s.regs.get64 .rsi = 0xfeedface_12345609#64)
    {c : List Directive} {clob : FlagMask}
    (hc : x64Gpr.op (.add i8) (.gpr .rax, .gpr .rsi, ()) (.gpr .rdx, ()) .default =
      some (c, clob)) :
    x64Mach.FallsTo x64Gpr.condReads h k c [.rdx, .r10, .r11] [] clob s
      (fun s' => GprHolds (s'.regs.get64 .rdx) i8 0x0e#8 ∧ s'.dmem = s.dmem) post := by
  have ha : x64Mach.PArgHolds s i8 (.gpr .rax) 0x05#8 := by
    dsimp [Machine.PArgHolds, x64Mach, Machine.getGpr, GprHolds]; rw [ha0]; exact ⟨by decide, rfl⟩
  have hb : x64Mach.PArgHolds s i8 (.gpr .rsi) 0x09#8 := by
    dsimp [Machine.PArgHolds, x64Mach, Machine.getGpr, GprHolds]; rw [hb0]; exact ⟨by decide, rfl⟩
  have hwp : (OpCode.add i8).wp (0x05#8, 0x09#8, ()) (fun (r : Tup Val [i8]) => r.1 = 0x0e#8) :=
    rfl
  have hspec := x64GprSpec.op_spec (h := h) (k := k) (post := post) hc
    (by simp [tupArgGprs, x64Scratch]) (by simp [tupDstGprs, x64Scratch])
    (TRel.cons ha (TRel.cons hb .nil)) hwp
  intro hinf hcont
  refine hspec hinf fun s' ⟨⟨⟨rv, ()⟩, hrv, hdst⟩, hm⟩ hfr => ?_
  dsimp at hrv; subst hrv; cases hdst with | cons hd _ => exact hcont s' ⟨hd, hm⟩ hfr

/-! ## 4. Axiom & Isolation Audit -/

#print axioms movl_premoves_8_16_rfl
#print axioms bitcnt_keeps_movzx_rfl
#print axioms add8_premove_garbage_spec
#print axioms LeanQbe.T.Amd64.x64GprSpec
#print axioms LeanQbe.T.compile_sound

open Lean

private def allowedStdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
private def isForbiddenMod (m : Name) : Bool :=
  (m.toString.splitOn "Arm64").length > 1 ||
  m.toString.startsWith "Kraken.AArch64" ||
  (m.toString.splitOn "Vll").length > 1

#eval show MetaM Unit from do
  let bad := (← getEnv).header.moduleNames.filter isForbiddenMod
  if !bad.isEmpty then throwError "X64MovlPreMoveTest imports Arm64/AArch64/Vll: {bad.toList}"
  for nm in [``add8_premove_garbage_spec, ``LeanQbe.T.Amd64.x64GprSpec,
      ``LeanQbe.T.compile_sound] do
    let axs ← Lean.collectAxioms nm
    let badAx := axs.filter fun a => !allowedStdAxioms.contains a
    if !badAx.isEmpty then throwError "Disallowed axioms for {nm}: {badAx.toList}"

end LeanQbeTest.T.X64MovlPreMoveTest
end
