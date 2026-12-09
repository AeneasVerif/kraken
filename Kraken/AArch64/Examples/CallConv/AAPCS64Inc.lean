module

import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep
public import Kraken.AArch64.ProcSpec
public import Kraken.AArch64.AAPCS64

/-!
# A procedure call under the AArch64 AAPCS64 convention

`aapcs64_inc` returns its first argument plus one. `aapcs64_caller` is an AAPCS64 procedure that
saves `x29`/`x30` on the stack, calls `aapcs64_inc` via `bl`, restores `x29`/`x30`, and returns.
Both satisfy `IncSpec`.
-/

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.AArch64
open Kraken.AArch64.Parser
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

public section

namespace CallConv.AAPCS64Inc

def prog : Program := ⸨prog|
aapcs64_inc:
  add x0, x0, #1
  ret
aapcs64_caller:
  stp x29, x30, [sp, #-16]!
  bl aapcs64_inc
  ldp x29, x30, [sp], #16
  ret⸩

variable [WellFormedLayout prog]

/-- The address of label `l` in `prog`. -/
abbrev lbl (l : String) : Int64 := @Labels.label! prog.toExecutable.labels l

private theorem lbl_inc : lbl "aapcs64_inc" = prog.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

private theorem lbl_caller : lbl "aapcs64_caller" = prog.toExecutable.addrOf 3 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- The specification of an increment procedure at `entry` that needs `d` bytes of stack. -/
abbrev IncSpec (d : Nat) (entry : Int64) : Prop :=
  ∀ (n : BitVec 64) (R : Mem 64 → Prop) (ra : Int64),
    prog.toExecutable.ProcSpec entry ra
      (fun t => AAPCS64.Call d R ra t ∧ ArgU64 t n)
      (fun t s => AAPCS64.Ret d R ra t s ∧ RetU64 s (n + 1))

theorem inc_spec : IncSpec 0 (lbl "aapcs64_inc") := by
  rw [lbl_inc]
  rintro n R ra t ⟨⟨-, hlr, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, harg]
    rfl

omit [WellFormedLayout prog] in
private theorem reserve16_eq (r : BitVec 64) :
    Reserve 16 r = Owned 8 (r - 16) ⋆ Owned 8 (r - 8) := by
  rw [Reserve, show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  congr 2 <;> bv_omega

/-- The caller needs 16 bytes of stack to save and restore `x29` and `x30`. -/
theorem caller_spec (hinc : IncSpec 0 (lbl "aapcs64_inc")) :
    IncSpec 16 (lbl "aapcs64_caller") := by
  rw [lbl_inc] at hinc
  rw [lbl_caller]
  rintro n R ra t ⟨⟨hal, hlr, hmem⟩, harg⟩
  rw [reserve16_eq, sep_assoc] at hmem
  obtain ⟨bs1, hbs1, hmem⟩ := Owned.elim hmem
  rw [sep_comm_l] at hmem
  obtain ⟨bs2, hbs2, hmem⟩ := Owned.elim hmem
  rw [sep_comm_l] at hmem
  have hsp_align : (t.regs.SP.toBitVec % 16#64 != 0#64) = false := by
    dsimp only [EntryAligned] at hal; simp only [bne_eq_false_iff_eq]; bv_omega
  have hsp_addr : t.regs.SP.toBitVec + BitVec.ofInt 64 (Int64.toInt (-16)) =
      t.regs.SP.toBitVec - 16 := by
    rw [show BitVec.ofInt 64 (Int64.toInt (-16)) = -16#64 from rfl]; bv_omega
  have hsp_addr2 : (t.regs.SP.toBitVec - 16) + 8#64 = t.regs.SP.toBitVec - 8 := by bv_omega
  have hmem1 := Mem.storeInt_sep (t.regs.SP.toBitVec - 16) 8 bs1 _ _ ⟨hmem, hbs1⟩
    t.regs.X29.toBitVec.toInt
  have hmem1' : Mem.storeInt t.dmem (t.regs.SP.toBitVec - 16) 8 t.regs.X29.toBitVec.toInt =⋆
      Eq (bs2.At (t.regs.SP.toBitVec - 8)) ⋆
      (Eq ((Int.toBytes 8 t.regs.X29.toBitVec.toInt).At (t.regs.SP.toBitVec - 16)) ⋆ R) := by
    simpa only [sep_comm_l] using hmem1
  have hmem2 := Mem.storeInt_sep (t.regs.SP.toBitVec - 8) 8 bs2 _ _ ⟨hmem1', hbs2⟩
    t.regs.X30.toBitVec.toInt
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hsp_align,
    Bool.false_eq_true, ↓reduceIte, hsp_addr]
  rw [store_sep _ (t.regs.SP.toBitVec - 16) .W64 _ _ bs1 _ (by exact hmem) hbs1]
  rw [Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  rw [hsp_addr2, store_sep _ (t.regs.SP.toBitVec - 8) .W64 _ _ bs2 _ (by exact hmem1') hbs2]
  rw [Kraken.Effects.All_require_write_access]
  dsimp only [MemWidth.bytes]
  sym =>
  kstep 1
  tactic =>
  refine eventually_trans _ _ _ _
    (hinc n
      (Eq ((Int.toBytes 8 t.regs.X30.toBitVec.toInt).At (t.regs.SP.toBitVec - 8)) ⋆
       (Eq ((Int.toBytes 8 t.regs.X29.toBitVec.toInt).At (t.regs.SP.toBitVec - 16)) ⋆ R))
      (prog.toExecutable.addrOf 6) _ ⟨⟨?_, ?_, ?_⟩, harg⟩) ?_
  · dsimp only [EntryAligned] at hal ⊢; bv_omega
  · simp (config := { zetaDelta := true }) only [Int64.toInt, BitVec.ofInt_toInt]
  · simp only [Owned.zero, emp_sep]
    exact hmem2
  rintro ⟨s', pc⟩ ⟨hpc, ⟨hrsp, hsaved, hm⟩, hret⟩
  dsimp only at hpc hrsp hsaved hm hret
  subst hpc
  simp only [Owned.zero, emp_sep] at hrsp hsaved hm hret
  have hsp'_align : (s'.regs.SP.toBitVec % 16#64 != 0#64) = false := by
    have : t.regs.SP.toNat % 16 = 0 := hal
    rw [hrsp, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod, BitVec.toNat_sub]
    omega
  have hm_x29 : s'.dmem =⋆
      Eq ((Int.toBytes 8 t.regs.X29.toBitVec.toInt).At s'.regs.SP.toBitVec) ⋆
      (Eq ((Int.toBytes 8 t.regs.X30.toBitVec.toInt).At (s'.regs.SP.toBitVec + 8#64)) ⋆ R) := by
    rw [hrsp, hsp_addr2]
    simpa only [sep_comm_l] using hm
  have hm_x30 : s'.dmem =⋆
      Eq ((Int.toBytes 8 t.regs.X30.toBitVec.toInt).At (s'.regs.SP.toBitVec + 8#64)) ⋆
      (Eq ((Int.toBytes 8 t.regs.X29.toBitVec.toInt).At s'.regs.SP.toBitVec) ⋆ R) := by
    simpa only [sep_comm_l] using hm_x29
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hsp'_align,
    Bool.false_eq_true, ↓reduceIte]
  rw [load_sep _ s'.regs.SP.toBitVec .W64 _ _ _ (by exact hm_x29) (Int.toBytes_length _ _)]
  rw [Kraken.Effects.All_require_read_access]
  rw [load_sep _ (s'.regs.SP.toBitVec + 8#64) .W64 _ _ _ (by exact hm_x30) (Int.toBytes_length _ _)]
  rw [Kraken.Effects.All_require_read_access]
  dsimp only [MachineData.setRegOrZr]
  sym =>
  kstep 1
  tactic =>
  obtain ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, -⟩ := hsaved
  refine Eventually.done _ ⟨?_, ⟨?_, ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, ?_⟩, ?_⟩,
    hret⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [hrsp, show Int64.toInt 16 = 16 from rfl]
    bv_omega
  · apply UInt64.eq_of_toBitVec_eq
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  · show (Reserve 16 t.regs.SP.toBitVec ⋆ R) s'.dmem
    rw [reserve16_eq, sep_assoc]
    rw [hrsp, hsp_addr2] at hm_x29
    refine Owned.intro (sep_mono (fun _ h => h) (fun m hm' => ?_) hm_x29) (Int.toBytes_length _ _)
    exact Owned.intro hm' (Int.toBytes_length _ _)

end CallConv.AAPCS64Inc
