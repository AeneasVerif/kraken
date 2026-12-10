module

import Kraken.RISCV.OmniSemantics
import Kraken.RISCV.Parser
import Kraken.RISCV.Semantics
import Kraken.RISCV.Sep
import Kraken.SeparationTactics
import Kraken.Tactics
import Std.Tactic.BVDecide

open Kraken (Layout WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser

private def kprologueTestProgram : Program := []
private def kprologueOtherProgram : Program := ⸨prog| li a0, 1 ⸩
private def kstepLabelProgram : Program := ⸨prog|
start:
  li a0, 1
  li a0, 2
⸩
private def kstepJumpProgram : Program := ⸨prog|
  li a0, 1
  j done
  li a0, 99
done:
  li a0, 42
⸩
private def addIncProgram : Program := ⸨prog|
  addi a0, a0, 1
  addi a0, a0, 2
⸩
private def xorCancelProgram : Program := ⸨prog|
  xor a0, a0, a1
  xor a0, a0, a1
⸩

-- The hygienic state alias must not capture an existing `ss`, and binds `X1..X31` and `mem`.
example [layout : Layout kprologueTestProgram] (P : Prop) (ss : Nat)
    (s : MachineData 32) (hP : P) :
    Eventually (step1 .rv32im kprologueTestProgram.toExecutable) (fun _ => P) ⟨s, layout.start⟩ := by
  kprologue kprologueTestProgram with s
  have _ : Nat := ss
  have _ : List (BitVec 32) := [
    X1,  X2,  X3,  X4,  X5,  X6,  X7,  X8,  X9,  X10, X11, X12, X13, X14, X15, X16,
    X17, X18, X19, X20, X21, X22, X23, X24, X25, X26, X27, X28, X29, X30, X31]
  have _ : Mem 32 := mem
  exact .done _ hP

/--
error: kprologue: refusing to shadow existing locals: X1
-/
#guard_msgs in
example [layout : Layout kprologueTestProgram] (X1 : BitVec 32) (s : MachineData 32) :
    Eventually (step1 .rv32im kprologueTestProgram.toExecutable) (fun _ => True) ⟨s, layout.start⟩ := by
  kprologue kprologueTestProgram with s

#guard_msgs (substring := true) in
/--
error: 'change' tactic failed
-/
example [layout : Layout kprologueTestProgram] [Layout kprologueOtherProgram] (s : MachineData 32) :
    Eventually (step1 .rv32im kprologueTestProgram.toExecutable) (fun _ => True) ⟨s, layout.start⟩ := by
  kprologue kprologueOtherProgram with s

-- `kstep 1` skips leading zero-size `.label` directives and steps one instruction.
example [layout : WellFormedLayout kstepLabelProgram] (s : MachineData 32) :
    Eventually (step1 .rv32im kstepLabelProgram.toExecutable)
      (fun s' => s'.pc = kstepLabelProgram.toExecutable.addrOf 2 ∧ s'.1.regs.X10 = 1#32)
      ⟨s, layout.start⟩ := by
  kprologue kstepLabelProgram with s
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl⟩

-- `kstep` follows unconditional jumps (`j done`) to internal labels.
example [layout : WellFormedLayout kstepJumpProgram] (s : MachineData 32) :
    Eventually (step1 .rv32im kstepJumpProgram.toExecutable)
      (fun s' => s'.pc = kstepJumpProgram.toExecutable.addrOf kstepJumpProgram.length ∧
        s'.1.regs.X10 = 42#32)
      ⟨s, layout.start⟩ := by
  kprologue kstepJumpProgram with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-! ## Fix M1-1: `bv_omega` and `bv_decide` directly on `kprologue`-introduced `X10` -/

-- `bv_omega` directly on `kprologue`-introduced `X10 : BitVec 32` at `Config.rv32im`
example [layout : WellFormedLayout addIncProgram] (s : MachineData 32) :
    Eventually (step1 .rv32im addIncProgram.toExecutable)
      (fun s' => s'.pc = addIncProgram.toExecutable.addrOf addIncProgram.length ∧
        s'.1.regs.X10 = s.regs.X10 + 3#32)
      ⟨s, layout.start⟩ := by
  kprologue addIncProgram with s
  have _ : X10 + 1#32 + 2#32 = X10 + 3#32 := by bv_omega
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_omega

-- `bv_decide` directly on `kprologue`-introduced `X10 : BitVec 32` at `Config.rv32im`
example [layout : WellFormedLayout xorCancelProgram] (s : MachineData 32) :
    Eventually (step1 .rv32im xorCancelProgram.toExecutable)
      (fun s' => s'.pc = xorCancelProgram.toExecutable.addrOf xorCancelProgram.length ∧
        s'.1.regs.X10 = s.regs.X10)
      ⟨s, layout.start⟩ := by
  kprologue xorCancelProgram with s
  have _ : (X10 ^^^ X11) ^^^ X11 = X10 := by bv_decide
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_decide

-- `bv_omega` directly on `kprologue`-introduced `X10 : BitVec 64` at `Config.rv64im`
example [layout : WellFormedLayout addIncProgram] (s : MachineData 64) :
    Eventually (step1 .rv64im addIncProgram.toExecutable)
      (fun s' => s'.pc = addIncProgram.toExecutable.addrOf addIncProgram.length ∧
        s'.1.regs.X10 = s.regs.X10 + 3#64)
      ⟨s, layout.start⟩ := by
  kprologue addIncProgram with s
  have _ : X10 + 1#64 + 2#64 = X10 + 3#64 := by bv_omega
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_omega

-- `bv_decide` directly on `kprologue`-introduced `X10 : BitVec 64` at `Config.rv64im`
example [layout : WellFormedLayout xorCancelProgram] (s : MachineData 64) :
    Eventually (step1 .rv64im xorCancelProgram.toExecutable)
      (fun s' => s'.pc = xorCancelProgram.toExecutable.addrOf xorCancelProgram.length ∧
        s'.1.regs.X10 = s.regs.X10)
      ⟨s, layout.start⟩ := by
  kprologue xorCancelProgram with s
  have _ : (X10 ^^^ X11) ^^^ X11 = X10 := by bv_decide
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_decide

/-! ## Ergonomics Probes: Bare `intro s _`, Immediate Shifts, M-Extension, `instances := true`, RV64 `Sep` -/

-- Bare `intro s _` on `FragmentSpec .rv32im` gives literal `BitVec 32` registers
example [WellFormedLayout addIncProgram] :
    FragmentSpec .rv32im addIncProgram (fun _ => True) fun s s' =>
      s'.regs.X10 = s.regs.X10 + 3#32 := by
  intro s _
  kprologue addIncProgram with s
  have _ : BitVec 32 := X10
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_omega

-- Bare `intro s _` on `FragmentSpec .rv64im` gives literal `BitVec 64` registers
example [WellFormedLayout xorCancelProgram] :
    FragmentSpec .rv64im xorCancelProgram (fun _ => True) fun s s' =>
      s'.regs.X10 = s.regs.X10 := by
  intro s _
  kprologue xorCancelProgram with s
  have _ : BitVec 64 := X10
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only []
  bv_decide

private def shiftImmProgram32 : Program := ⸨prog|
  slli a0, a0, 3
  srli a1, a1, 2
  srai a2, a2, 1⸩

-- All RV32 immediate shifts step in a single `kstep` with zero stalls
example [WellFormedLayout shiftImmProgram32] :
    FragmentSpec .rv32im shiftImmProgram32 (fun _ => True) fun s s' =>
      s'.regs.X10 = s.regs.X10 <<< 3 ∧
      s'.regs.X11 = s.regs.X11.ushiftRight 2 ∧
      s'.regs.X12 = s.regs.X12.sshiftRight 1 := by
  intro s _
  kprologue shiftImmProgram32 with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl⟩

private def shiftImmProgram64 : Program := ⸨prog|
  slliw a0, a0, 3
  srliw a1, a1, 2
  sraiw a2, a2, 1⸩

-- All RV64 `*IW` immediate shifts step in a single `kstep` with zero stalls
example [WellFormedLayout shiftImmProgram64] :
    FragmentSpec .rv64im shiftImmProgram64 (fun _ => True) fun s s' =>
      s'.regs.X10 = ((s.regs.X10.setWidth 32) <<< 3).signExtend 64 ∧
      s'.regs.X11 = ((s.regs.X11.setWidth 32).ushiftRight 2).signExtend 64 ∧
      s'.regs.X12 = ((s.regs.X12.setWidth 32).sshiftRight 1).signExtend 64 := by
  intro s _
  kprologue shiftImmProgram64 with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl⟩

private def mExtProgram32 : Program := ⸨prog|
  mul a2, a0, a1
  mulh a3, a0, a1
  mulhsu a4, a0, a1
  mulhu a5, a0, a1
  divu a6, a0, a1
  remu a7, a0, a1
  sltu t0, a0, a1⸩

-- M-extension ops + `SLTU` step in one `kstep` and bit-blast cleanly with `bv_decide` (`instances := true`)
example [WellFormedLayout mExtProgram32] :
    FragmentSpec .rv32im mExtProgram32 (fun s => s.regs.X11 ≠ 0#32) fun s s' =>
      s'.regs.X12 = s.regs.X10 * s.regs.X11 ∧
      s'.regs.X13 = (s.regs.X10.signExtend 64 * s.regs.X11.signExtend 64).extractLsb' 32 32 ∧
      s'.regs.X14 = (s.regs.X10.signExtend 64 * s.regs.X11.zeroExtend 64).extractLsb' 32 32 ∧
      s'.regs.X15 = (s.regs.X10.zeroExtend 64 * s.regs.X11.zeroExtend 64).extractLsb' 32 32 ∧
      s'.regs.X16 = s.regs.X10 / s.regs.X11 ∧
      s'.regs.X17 = s.regs.X10 % s.regs.X11 ∧
      (s'.regs.X5 = 1#32 ↔ s.regs.X10 < s.regs.X11) := by
  intro s hnz
  kprologue mExtProgram32 with s
  dsimp only at hnz
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals (dsimp only; bv_decide)

-- Non-trivial `bv_decide` identities directly over `mulh`, `mulhu`, `divu`, `remu` (power-of-2 divisor)
example [WellFormedLayout mExtProgram32] :
    FragmentSpec .rv32im mExtProgram32 (fun s => s.regs.X11 = 4#32) fun s s' =>
      s'.regs.X12 = s.regs.X10 <<< 2 ∧
      s'.regs.X13 = s.regs.X10.sshiftRight 30 ∧
      s'.regs.X14 = s.regs.X10.sshiftRight 30 ∧
      s'.regs.X15 = s.regs.X10.ushiftRight 30 ∧
      s'.regs.X16 = s.regs.X10.ushiftRight 2 ∧
      s'.regs.X17 = (s.regs.X10 &&& 3#32) := by
  intro s h4
  kprologue mExtProgram32 with s
  dsimp only at h4
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (dsimp only; bv_decide)

private def mExtWordProgram64 : Program := ⸨prog|
  mulw a2, a0, a1
  divw a3, a0, a1
  divuw a4, a0, a1
  remw a5, a0, a1
  remuw a6, a0, a1⸩

-- RV64M `*W` ops all step in a single `kstep` with zero stalls
example [WellFormedLayout mExtWordProgram64] :
    FragmentSpec .rv64im mExtWordProgram64 (fun _ => True) fun s s' =>
      s'.regs.X12 = (s.regs.X10.setWidth 32 * s.regs.X11.setWidth 32).signExtend 64 := by
  intro s _
  kprologue mExtWordProgram64 with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

private def branchInstanceProgram : Program := ⸨prog|
  bltu a0, a1, taken
  li a2, 0
  j done
taken:
  li a2, 1
done:⸩

-- Conditional branch (`bltu`) leaves clean reduced instances for `simp`/`bv_decide`
example [WellFormedLayout branchInstanceProgram] :
    FragmentSpec .rv32im branchInstanceProgram (fun s => s.regs.X10 < s.regs.X11) fun _ s' =>
      s'.regs.X12 = 1#32 := by
  intro s hlt
  kprologue branchInstanceProgram with s
  dsimp only at hlt
  sym => kstep; tactic =>
  have hult : X10.ult X11 = true := by bv_decide
  simp only [hult, ↓reduceIte]
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

private def mem64Program : Program := ⸨prog|
  sd a0, 0(a2)
  sd a1, 8(a2)
  ld a3, 0(a2)
  ld a4, 8(a2)⸩

-- RV64 `store_sep64`/`load_sep64` discharge `h_w` internally and auto-prove `h_align` via `grind`
example [WellFormedLayout mem64Program] (v1 v2 : UInt64) (R : Mem 64 → Prop) :
    FragmentSpec .rv64im mem64Program
      (fun s => isAligned .W64 s.regs.X12 = true ∧
        s.dmem =⋆ Eq (v1.At s.regs.X12) ⋆ Eq (v2.At (s.regs.X12 + 8#64)) ⋆ R)
      (fun s s' => s'.regs.X13 = s.regs.X10 ∧ s'.regs.X14 = s.regs.X11) := by
  intro s ⟨h_align, h_mem⟩
  kprologue mem64Program with s
  dsimp only at h_align h_mem
  have h_mem1 := Mem.storeInt_sep X12 8 v1.toBytes
    (Eq (v2.At (X12 + 8#64)) ⋆ R) mem ⟨by ecancel, UInt64.toBytes_length _⟩ X10.toInt
  have h_mem1' : (Eq (v2.toBytes.At (X12 + 8#64)) ⋆ (Eq ((Int.toBytes 8 X10.toInt).At X12) ⋆ R))
      (Mem.storeInt mem X12 8 X10.toInt) := by
    ecancel
  have h_mem2 := Mem.storeInt_sep (X12 + 8#64) 8 v2.toBytes
    (Eq ((Int.toBytes 8 X10.toInt).At X12) ⋆ R) _ ⟨h_mem1', UInt64.toBytes_length _⟩ X11.toInt
  have h_mem2' : (Eq ((Int.toBytes 8 X10.toInt).At X12) ⋆
      (Eq ((Int.toBytes 8 X11.toInt).At (X12 + 8#64)) ⋆ R))
      ((Mem.storeInt mem X12 8 X10.toInt).storeInt (X12 + 8#64) 8 X11.toInt) := by
    ecancel
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) only []
      ecancel
  case h_len => exact UInt64.toBytes_length _
  case h_align => exact h_align
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_⟩ <;>
    simp [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
