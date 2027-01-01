module

import Kraken.Tactics
import Kraken.RISCV.Parser
import Kraken.RISCV.Sep
public import Kraken.RISCV.OmniSemantics
public import Kraken.RISCV.RVABI

/-!
# A procedure call under the RISC-V ILP32 calling convention

`rv_inc` returns its first argument (`a0`) plus one. `rv_caller` is a RISC-V ABI procedure that
allocates a 16-byte stack frame, saves `ra` and `s0`, calls `rv_inc` via `call`, restores `s0`
and `ra`, deallocates its stack frame, and returns. Both satisfy `IncSpec`.
-/

open Kraken (WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser
open Kraken.RISCV.Stack
open Kraken.RISCV.RVABI
open Std.ExtHashMap

public section

namespace Examples.RISCV.CallConv

def prog : Program := ⸨prog|
rv_inc:
  addi a0, a0, 1
  ret
rv_caller:
  addi sp, sp, -16
  sw ra, 12(sp)
  sw s0, 8(sp)
  call rv_inc
  lw s0, 8(sp)
  lw ra, 12(sp)
  addi sp, sp, 16
  ret⸩

variable [WellFormedLayout prog]

/-- The specification of an increment procedure at `entry` that needs `d` bytes of stack. -/
abbrev IncSpec (d : Nat) (entry : Label)
    (h : entry ∈ Kraken.Program.labels prog := by decide) : Prop :=
  ∀ (n : BitVec 32) (R : Mem 32 → Prop) (ra : Int64),
    CallSpec .rv32im prog (some entry) ra
      (fun t => RVABI.Call .rv32im d R ra t ∧ Arg0 t n)
      (fun t s => RVABI.Ret d R ra t s ∧ Ret0 s (n + 1#32)) h

theorem inc_spec : IncSpec 0 "rv_inc" := by
  intro n R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hra, hvalid, hmem⟩, harg⟩
  sym => kstep; tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.add_zero,
    show t.regs.X1 = ra.toBitVec.setWidth 32 from hra,
    ValidRetAddr.tgt_getLsbD_one_eq_false (hvalid.2 rfl) (by decide : 1 < 32),
    Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  refine Eventually.done _ ⟨hvalid.1, ⟨rfl, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hmem⟩, ?_⟩
  simp (config := { zetaDelta := true }) only [show t.regs.X10 = n from harg]

omit [WellFormedLayout prog] in
private theorem reserve16_eq (r : BitVec 32) :
    Reserve 16 r = Owned 4 (r - 4#32) ⋆ Owned 4 (r - 8#32) ⋆ Owned 8 (r - 16#32) := by
  rw [Reserve, show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  have h8 : Owned 8 (r - 16#32 + 8#32) = Owned 4 (r - 8#32) ⋆ Owned 4 (r - 4#32) := by
    rw [show r - 16#32 + 8#32 = r - 8#32 by bv_omega,
        show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 _ (by omega),
        show BitVec.ofNat 32 4 = 4#32 from rfl,
        show r - 8#32 + 4#32 = r - 4#32 by bv_omega]
  rw [show BitVec.ofNat 32 16 = 16#32 from rfl,
      show BitVec.ofNat 32 8 = 8#32 from rfl, h8, sep_comm,
      sep_comm (Owned 4 (r - 8#32)), sep_assoc]

/-- The caller needs 16 bytes of stack to save and restore `ra` and `s0`. -/
theorem caller_spec (hinc : IncSpec 0 "rv_inc")
    (hret_addr : ValidRetAddr .rv32im (prog.toExecutable.addrOf 8)) :
    IncSpec 16 "rv_caller" := by
  intro n R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  replace hinc := fun n R ra => (Kraken.CallSpec.eq_of_findIdx? rfl).mp (hinc n R ra)
  rintro (t : MachineData 32) ⟨⟨hal, hra, hvalid, hmem⟩, harg⟩
  have hal_sp : isAligned .W32 t.regs.X2 = true := isAligned_of_entryAligned .W32 hal
  have hal_ra : isAligned .W32 (t.regs.X2 - 4#32) = true := isAligned_sub_of_aligned hal_sp rfl
  have hal_s0 : isAligned .W32 (t.regs.X2 - 8#32) = true := isAligned_sub_of_aligned hal_sp rfl
  dsimp only [EntryAligned, RegFile.get] at hal hmem
  rw [reserve16_eq, sep_assoc, sep_assoc] at hmem
  obtain ⟨bs_ra, hbs_ra, hmem⟩ := Owned.elim hmem
  rw [sep_comm_l] at hmem
  obtain ⟨bs_s0, hbs_s0, hmem⟩ := Owned.elim hmem
  rw [sep_comm_l] at hmem
  have hsp_sub : t.regs.X2 + 0xfffffff0#32 = t.regs.X2 - 16#32 := by bv_omega
  have hsp_ra : (t.regs.X2 - 16#32) + 12#32 = t.regs.X2 - 4#32 := by bv_omega
  have hsp_s0 : (t.regs.X2 - 16#32) + 8#32 = t.regs.X2 - 8#32 := by bv_omega
  have hmem1 := Mem.storeInt_sep (t.regs.X2 - 4#32) 4 bs_ra
    (Eq (bs_s0.At (t.regs.X2 - 8#32)) ⋆ (Owned 8 (t.regs.X2 - 16#32) ⋆ R))
    t.dmem ⟨hmem, hbs_ra⟩ t.regs.X1.toInt
  have hmem1' :
      (Eq (bs_s0.At (t.regs.X2 - 8#32)) ⋆
        (Eq ((Int.toBytes 4 t.regs.X1.toInt).At (t.regs.X2 - 4#32)) ⋆
          (Owned 8 (t.regs.X2 - 16#32) ⋆ R)))
        (Mem.storeInt t.dmem (t.regs.X2 - 4#32) 4 t.regs.X1.toInt) := by
    simpa only [sep_comm_l] using hmem1
  have hmem2 := Mem.storeInt_sep (t.regs.X2 - 8#32) 4 bs_s0
    (Eq ((Int.toBytes 4 t.regs.X1.toInt).At (t.regs.X2 - 4#32)) ⋆
      (Owned 8 (t.regs.X2 - 16#32) ⋆ R))
    _ ⟨hmem1', hbs_s0⟩ t.regs.X8.toInt
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [hsp_sub]
  sym =>
  kstep 1
  case h_mem =>
    tactic =>
      dsimp only
      rw [hsp_ra]
      exact hmem
  case h_len => exact hbs_ra
  case h_align =>
    tactic =>
      rw [hsp_ra]
      exact hal_ra
  tactic =>
  simp (config := { zetaDelta := true }) only [hsp_ra]
  sym =>
  kstep 1
  case h_mem =>
    tactic =>
      dsimp only
      rw [hsp_s0]
      exact hmem1'
  case h_len => exact hbs_s0
  case h_align =>
    tactic =>
      rw [hsp_s0]
      exact hal_s0
  tactic =>
  simp (config := { zetaDelta := true }) only [hsp_s0]
  sym =>
  kstep 1
  tactic =>
  refine eventually_trans _ _ _ _
    (hinc n
      (Eq ((Int.toBytes 4 t.regs.X8.toInt).At (t.regs.X2 - 8#32)) ⋆
        (Eq ((Int.toBytes 4 t.regs.X1.toInt).At (t.regs.X2 - 4#32)) ⋆
          (Owned 8 (t.regs.X2 - 16#32) ⋆ R)))
      (prog.toExecutable.addrOf 8) _ ⟨⟨?_, ?_, hret_addr, ?_⟩, ?_⟩) ?_
  · dsimp only [EntryAligned, RegFile.get]
    bv_omega
  · rfl
  · simp only [Owned.zero, emp_sep]
    exact hmem2
  · dsimp only [RegFile.get]
    exact harg
  rintro ⟨s', pc⟩ ⟨hpc, ⟨hrsp, hplat, hsaved, hm⟩, hret⟩
  dsimp only at hpc hrsp hplat hsaved hm hret
  subst hpc
  simp only [Owned.zero, emp_sep, RegFile.get] at hrsp hplat hsaved hm hret
  have hsp'_s0 : s'.regs.X2 + 8#32 = t.regs.X2 - 8#32 := by rw [hrsp, hsp_s0]
  have hsp'_ra : s'.regs.X2 + 12#32 = t.regs.X2 - 4#32 := by rw [hrsp, hsp_ra]
  have hm_ra :
      (Eq ((Int.toBytes 4 t.regs.X1.toInt).At (t.regs.X2 - 4#32)) ⋆
        (Eq ((Int.toBytes 4 t.regs.X8.toInt).At (t.regs.X2 - 8#32)) ⋆
          (Owned 8 (t.regs.X2 - 16#32) ⋆ R))) s'.dmem := by
    simpa only [sep_comm_l] using hm
  sym =>
  kstep 1
  case h_mem =>
    tactic =>
      rw [hsp'_s0]
      exact hm
  case h_len => exact Int.toBytes_length 4 _
  case h_align =>
    tactic =>
      rw [hsp'_s0]
      exact hal_s0
  kstep 1
  case h_mem =>
    tactic =>
      dsimp only
      rw [hsp'_ra]
      exact hm_ra
  case h_len => exact Int.toBytes_length 4 _
  case h_align =>
    tactic =>
      rw [hsp'_ra]
      exact hal_ra
  kstep 2
  tactic =>
  obtain ⟨-, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hsaved
  simp (config := { zetaDelta := true }) only [BitVec.add_zero,
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
    show t.regs.X1 = ra.toBitVec.setWidth 32 from hra,
    ValidRetAddr.tgt_getLsbD_one_eq_false (hvalid.2 rfl) (by decide : 1 < 32),
    Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  refine Eventually.done _ ⟨hvalid.1, ⟨?_, hplat,
    ⟨rfl, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, ?_⟩, hret⟩
  · simp (config := { zetaDelta := true }) only [hrsp]
    bv_omega
  · show (Reserve 16 t.regs.X2 ⋆ R) s'.dmem
    rw [reserve16_eq, sep_assoc, sep_assoc]
    refine Owned.intro (Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm' => ?_) hm_ra) (Int.toBytes_length _ _)
    exact Owned.intro hm' (Int.toBytes_length _ _)

/-- info: 'Examples.RISCV.CallConv.inc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc_spec

/-- info: 'Examples.RISCV.CallConv.caller_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms caller_spec

end Examples.RISCV.CallConv
