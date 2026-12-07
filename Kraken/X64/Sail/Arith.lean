import Kraken.X64.Sail.Flags
import Kraken.X64.Sail.Operand

/-!
# `add`, `sub` and `cmp`

Kraken's `add`, `sub` and `cmp` against the Sail model's `ADD`, `SUB` and `CMP`, without a `lock`
prefix. The two operands are not both in memory and the source is not a 64-bit immediate: x86 has
no such encodings, and the model rejects them.

The final states agree on everything but CF and AF, which the model computes differently (see
`Kraken/X64/Sail/Counterexamples.lean`).
-/

open SailX86 (rmi_operand)
open SailX86.Functions (execute_ADD execute_SUB execute_CMP fail_if_two_mem_operands
  read_rm_operand_with_lock read_rmi_operand_with_lock read_rm_operand_without_lock
  read_rmi_operand_without_lock write_rm_operand_with_lock update_rflags_add update_rflags_sub)

namespace Kraken.X64.Sail

/-- Once its operands pass the model's checks, `ADD` reads both, writes the sum and sets the
flags. -/
private theorem run_execute_ADD {w : Width} {l : Loc w} {x : Src w} {o : rmi_operand} {σ : State}
    (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    run (execute_ADD false w.bits l.rm o) σ = run (do
      let b ← read_rm_operand_with_lock false w.bits l.rm
      let a ← read_rmi_operand_with_lock false w.bits o
      write_rm_operand_with_lock false w.bits l.rm (b + a)
      update_rflags_add b a (b + a)) σ := by
  cases l <;> cases ho <;>
    simp [execute_ADD, fail_if_two_mem_operands, Loc.rm, Loc.isMem, Src.isMem, sail_run,
      -Width.bits] at hmem ⊢

/-- Once its operands pass the model's checks, `SUB` reads both, writes the difference and sets the
flags. -/
private theorem run_execute_SUB {w : Width} {l : Loc w} {x : Src w} {o : rmi_operand} {σ : State}
    (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    run (execute_SUB false w.bits l.rm o) σ = run (do
      let b ← read_rm_operand_with_lock false w.bits l.rm
      let a ← read_rmi_operand_with_lock false w.bits o
      write_rm_operand_with_lock false w.bits l.rm (b - a)
      update_rflags_sub b a (b - a)) σ := by
  cases l <;> cases ho <;>
    simp [execute_SUB, fail_if_two_mem_operands, Loc.rm, Loc.isMem, Src.isMem, sail_run,
      -Width.bits] at hmem ⊢

/-- Once its operands pass the model's checks, `CMP` reads both and sets the flags. -/
private theorem run_execute_CMP {w : Width} {l : Loc w} {x : Src w} {o : rmi_operand} {σ : State}
    (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    run (execute_CMP w.bits l.rm o) σ = run (do
      let b ← read_rm_operand_with_lock false w.bits l.rm
      let a ← read_rmi_operand_with_lock false w.bits o
      update_rflags_sub b a (b - a)) σ := by
  cases l <;> cases ho <;>
    simp [execute_CMP, fail_if_two_mem_operands, read_rm_operand_without_lock,
      read_rmi_operand_without_lock, Loc.rm, Loc.isMem, Src.isMem, sail_run, -Width.bits] at hmem ⊢

/-- Both operands are mapped when the model reads them and goes on to succeed. -/
private theorem mapped_of_run {c : Bool} {s : MachineData} {pc : Int64} {σ σ' : State} {w : Width}
    {l : Loc w} {x : Src w} {o : rmi_operand} (h : Rel c ⟨s, pc⟩ σ) (hl : l.NoWrap)
    (ho : x.Encodes o) (hx : x.NoWrap) {f : w.type → w.type → SailX86.SailM Unit}
    (hrun : run (do
      let b ← read_rm_operand_with_lock false w.bits l.rm
      let a ← read_rmi_operand_with_lock false w.bits o
      f b a) σ = .ok () σ') :
    ∃ b a, l.read s = some b ∧ x.read s = some a := by
  cases hb : l.read s with
  | none =>
    obtain ⟨e, he⟩ := run_read_loc_none h hl hb
    simp [sail_run, he] at hrun
  | some b =>
    cases ha : x.read s with
    | none =>
      obtain ⟨e, he⟩ := run_read_src_none h ho hx ha
      simp [sail_run, run_read_loc_some h hl hb, he] at hrun
    | some a => exact ⟨b, a, rfl, rfl⟩

variable [Labels] [AddressSize] {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64}

/-- The model's `ADD` simulates Kraken's `add`, up to CF and AF. -/
theorem add_refines {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Refines false (step (.add dst src) p s) (execute_ADD false w.bits l.rm o) σ := by
  intro post hpost
  simp only [step, Operation.interp] at hpost
  obtain ⟨a, ha, hpost⟩ := (All_interp_src hsrc ..).1 hpost
  obtain ⟨b, hb, hpost⟩ := (All_interp_dst hdst ..).1 hpost
  obtain ⟨-, hpost⟩ := (All_set_dst (by exact hdst) ..).1 hpost
  rw [Loc.write_status, BitVec.add_comm] at hpost
  obtain ⟨σ₁, hw, h₁⟩ := run_write_loc h hdst.noWrap (b + a)
  refine (run_update_rflags_add h₁ b a _ ?_).elim fun σ₂ ⟨hf, h₂⟩ => ⟨σ₂, _, ?_, h₂, hpost⟩
  · simp [Int.add_comm]
  · simp only [run_execute_ADD ho hmem himm, sail_run, run_read_loc_some h hdst.noWrap hb,
      run_read_src_some h ho hsrc.noWrap ha, hw, hf]

/-- Kraken's `add` cannot fail when the model's succeeds. -/
theorem add_safe {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Safe (step (.add dst src) p s) (execute_ADD false w.bits l.rm o) σ := by
  intro σ' hrun
  rw [run_execute_ADD ho hmem himm] at hrun
  simp only [step, Operation.interp]
  obtain ⟨b, a, hb, ha⟩ := mapped_of_run h hdst.noWrap ho hsrc.noWrap hrun
  exact (All_interp_src hsrc ..).2 ⟨a, ha, (All_interp_dst hdst ..).2 ⟨b, hb,
    (All_set_dst (by exact hdst) ..).2 ⟨by simp [Loc.read_status, hb], trivial⟩⟩⟩

/-- The model's `SUB` simulates Kraken's `sub`, up to CF and AF. -/
theorem sub_refines {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Refines false (step (.sub dst src) p s) (execute_SUB false w.bits l.rm o) σ := by
  intro post hpost
  simp only [step, Operation.interp] at hpost
  obtain ⟨a, ha, hpost⟩ := (All_interp_src hsrc ..).1 hpost
  obtain ⟨b, hb, hpost⟩ := (All_interp_dst hdst ..).1 hpost
  obtain ⟨-, hpost⟩ := (All_set_dst (by exact hdst) ..).1 hpost
  rw [Loc.write_status] at hpost
  obtain ⟨σ₁, hw, h₁⟩ := run_write_loc h hdst.noWrap (b - a)
  refine (run_update_rflags_sub h₁ b a _ ?_).elim fun σ₂ ⟨hf, h₂⟩ => ⟨σ₂, _, ?_, h₂, hpost⟩
  · rfl
  · simp only [run_execute_SUB ho hmem himm, sail_run, run_read_loc_some h hdst.noWrap hb,
      run_read_src_some h ho hsrc.noWrap ha, hw, hf]

/-- Kraken's `sub` cannot fail when the model's succeeds. -/
theorem sub_safe {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Safe (step (.sub dst src) p s) (execute_SUB false w.bits l.rm o) σ := by
  intro σ' hrun
  rw [run_execute_SUB ho hmem himm] at hrun
  simp only [step, Operation.interp]
  obtain ⟨b, a, hb, ha⟩ := mapped_of_run h hdst.noWrap ho hsrc.noWrap hrun
  exact (All_interp_src hsrc ..).2 ⟨a, ha, (All_interp_dst hdst ..).2 ⟨b, hb,
    (All_set_dst (by exact hdst) ..).2 ⟨by simp [Loc.read_status, hb], trivial⟩⟩⟩

/-- The model's `CMP` simulates Kraken's `cmp`, up to CF and AF. -/
theorem cmp_refines {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Refines false (step (.cmp dst src) p s) (execute_CMP w.bits l.rm o) σ := by
  intro post hpost
  simp only [step, Operation.interp] at hpost
  obtain ⟨b, hb, hpost⟩ := (All_interp_dst hdst ..).1 hpost
  obtain ⟨a, ha, hpost⟩ := (All_interp_src hsrc ..).1 hpost
  refine (run_update_rflags_sub h b a _ ?_).elim fun σ' ⟨hf, h'⟩ => ⟨σ', _, ?_, h', hpost⟩
  · rfl
  · simp only [run_execute_CMP ho hmem himm, sail_run, run_read_loc_some h hdst.noWrap hb,
      run_read_src_some h ho hsrc.noWrap ha, hf]

/-- Kraken's `cmp` cannot fail when the model's succeeds. -/
theorem cmp_safe {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Safe (step (.cmp dst src) p s) (execute_CMP w.bits l.rm o) σ := by
  intro σ' hrun
  rw [run_execute_CMP ho hmem himm] at hrun
  simp only [step, Operation.interp]
  obtain ⟨b, a, hb, ha⟩ := mapped_of_run h hdst.noWrap ho hsrc.noWrap hrun
  exact (All_interp_dst hdst ..).2 ⟨b, hb, (All_interp_src hsrc ..).2 ⟨a, ha, trivial⟩⟩

end Kraken.X64.Sail
