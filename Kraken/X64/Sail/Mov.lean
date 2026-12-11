import Kraken.X64.Sail.Flags
import Kraken.X64.Sail.Operand

/-!
# `mov`

Kraken's `mov` against the Sail model's `MOV`. The two operands are not both in memory, and a
64-bit immediate is not moved to memory: x86 has no such encodings, and the model rejects them.
-/

open SailX86 (rmi_operand)
open SailX86.Functions (execute_MOV read_rmi_operand_with_lock write_rm_operand_with_lock)

namespace Kraken.X64.Sail

variable [Labels] [AddressSize] {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64}

omit [Labels] [AddressSize] in
/-- Once its checks on the operands pass, the model's `MOV` reads the source and writes it. -/
private theorem run_execute_MOV {w : Width} {l : Loc w} {x : Src w} {o : rmi_operand}
    (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : l.isMem → ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    run (execute_MOV w.bits l.rm o) σ =
      run (read_rmi_operand_with_lock false w.bits o >>=
        write_rm_operand_with_lock false w.bits l.rm) σ := by
  cases l <;> cases ho <;>
    simp_all [execute_MOV, SailX86.Functions.fail_if_two_mem_operands, Loc.rm, Loc.isMem, Src.isMem,
      SailX86.Functions.read_rmi_operand_without_lock,
      SailX86.Functions.write_rm_operand_without_lock, sail_run]

/-- The model's `MOV` simulates Kraken's `mov`. -/
theorem mov_refines {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : l.isMem → ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Refines c (step (.mov dst src) p s) (execute_MOV w.bits l.rm o) σ := by
  intro post hpost
  simp only [step, Operation.interp, All_interp_src hsrc, All_set_dst hdst] at hpost
  obtain ⟨v, hv, -, hpost⟩ := hpost
  obtain ⟨σ', hrun, hrel⟩ := run_write_loc h hdst.noWrap v
  refine ⟨σ', _, ?_, hrel, hpost⟩
  simp [run_execute_MOV ho hmem himm, sail_run, run_read_src_some h ho hsrc.noWrap hv, hrun]

/--
Kraken's `mov` cannot fail when the model's succeeds, provided the destination is mapped: the
model writes to unmapped memory, and Kraken does not.
-/
theorem mov_safe {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : l.isMem → ∀ i, o ≠ .rmi_IMM (.IMM64 i)) (hmapped : (l.read s).isSome) :
    Safe (step (.mov dst src) p s) (execute_MOV w.bits l.rm o) σ := by
  intro σ' hrun
  simp only [step, Operation.interp, All_interp_src hsrc, All_set_dst hdst, hmapped, Effects.All]
  cases hv : x.read s
  · obtain ⟨e, he⟩ := run_read_src_none h ho hsrc.noWrap hv
    simp [run_execute_MOV ho hmem himm, sail_run, he] at hrun
  · simp

end Kraken.X64.Sail
