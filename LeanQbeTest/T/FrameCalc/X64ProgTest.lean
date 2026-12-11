module

import LeanQbe.T.Logic.FrameCalc.KStep
import Kraken.Eval
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import Kraken.X64.Sep
import LeanQbe.T.Native.Std3Guard

/-!
# framecalc v2 on Kraken X64 programs (step C)

The two program proofs of v1's `FrameCalcX64ProgTest`, re-proved with v2 and the `kframe` adapter.
v1 needed hand-built post-store hypotheses (`Mem.storeInt_sep` chains), explicit frames and
`simp` incantations per goal; here every memory goal `kstep` returns is closed by `kframe`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCX64ProgTest

open Std Std.ExtHashMap Kraken.X64.Parser LeanQbe.T LeanQbe.T.FC
open Kraken (WellFormedLayout)

def sib_prog : Program := ⸨prog|
  movq $42, %rax
  movq %rax, (%rdi, %r15, 8)
  movq $0, %rax
  movq (%rdi, %r15, 8), %rax
⸩

theorem sib_prog_correct [layout : WellFormedLayout sib_prog] (s₀ : MachineData)
    (v : UInt64) (R : DataMem → Prop)
    (h_mem : s₀.dmem =⋆ Eq (v.At (s₀.regs.rdi.toBitVec + s₀.regs.r15.toBitVec * 8#64)) ⋆ R) :
    Eventually (step1 sib_prog.toExecutable)
      (fun s' => s'.1.regs.rax = 42)
      ⟨s₀, layout.start⟩ := by
  kprologue sib_prog with s₀
  simp only at h_mem
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  rfl

def stack_sib_rmw_prog : Program := ⸨prog|
  pushq (%rdi, %r15, 8)
  addq  $1, (%rsp)
  movzbl 2(%rsp), %eax
  popq  8(%rdi, %r15, 8)
⸩

theorem stack_sib_rmw_prog_correct [layout : WellFormedLayout stack_sib_rmw_prog]
    (s₀ : MachineData)
    (buf stk : List UInt8) (R : DataMem → Prop)
    (hbuf : buf.length = 64) (hstk : stk.length = 16)
    (hr15_nn : 0 ≤ s₀.regs.r15.toBitVec.toInt)
    (hr15_lt : s₀.regs.r15.toBitVec.toInt.toNat * 8 + 16 ≤ 64)
    (h_mem : s₀.dmem =⋆ Eq (buf.At s₀.regs.rdi.toBitVec) ⋆
              Eq (stk.At (s₀.regs.rsp.toBitVec - 16#64)) ⋆ R) :
    Eventually (step1 stack_sib_rmw_prog.toExecutable)
      (fun s' => s'.1.regs.rsp = s₀.regs.rsp)
      ⟨s₀, layout.start⟩ := by
  kprologue stack_sib_rmw_prog with s₀
  simp only at h_mem hr15_nn hr15_lt
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  kframe
  kstep
  kframe
  kstep
  kframe
  kstep
  kframe
  kstep
  kframe
  tactic =>
  rw [Kraken.Effects.All_require_write_access]
  dsimp only [Kraken.Effects.All]
  apply Eventually.done
  show UInt64.ofBitVec (rsp.toBitVec - 8#64 + 8#64) = rsp
  simp [BitVec.sub_add_cancel]

/-- Regression: `kstep; kframe` stores directly into an unopened `region` without hitting rule 4. -/
theorem sib_region_prog_correct [layout : WellFormedLayout sib_prog] (s₀ : MachineData)
    (R : DataMem → Prop)
    (h_mem : (region (s₀.regs.rdi.toBitVec + s₀.regs.r15.toBitVec * 8#64) 8 ⋆ R) s₀.dmem) :
    Eventually (step1 sib_prog.toExecutable)
      (fun s' => s'.1.regs.rax = 42)
      ⟨s₀, layout.start⟩ := by
  kprologue sib_prog with s₀
  simp only at h_mem
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  rfl

/-- Regression: symbolic `Reg64` store into an unopened `region` neither hits rule 4 nor unfolds
`Reg64s.get64` into a 16-way match. -/
theorem symreg_store_region_correct (r : Reg64) (a : BitVec 64) {R : DataMem → Prop}
    (s : MachineData) (post : MachineState → Prop) (p : Std.Rco Int64)
    (h_mem : (region a 8 ⋆ R) s.dmem)
    (hk : ∀ s' : MachineData,
      (cell64 a (s.regs.get64 r) ⋆ R) s'.dmem → post ⟨s', p.upper⟩) :
    (MachineData.store s a (s.regs.get64 r) fun s' =>
      Kraken.Effects.done ⟨s', p.upper⟩).All post := by
  sym => kstep; kframe; kstep; tactic =>
  change post ⟨{ s with dmem := Mem.storeInt s.dmem a 8 (s.regs.get64 r).toInt }, p.upper⟩
  exact hk _ (by dsimp only; framecalc)

#assert_std3 sib_prog_correct
#assert_std3 stack_sib_rmw_prog_correct
#assert_std3 sib_region_prog_correct
#assert_std3 symreg_store_region_correct

end FCX64ProgTest
