import Kraken.X64.Sail.Flags
import Kraken.X64.Sail.Operand

/-!
# `xor`

Kraken's `xor` against the Sail model's `XOR`, without a `lock` prefix. The two operands are not
both in memory and the source is not a 64-bit immediate: x86 has no such encodings, and the model
rejects them.

Kraken leaves AF undefined and the model leaves it unchanged, so the final states agree on every
flag whatever the flags were before.
-/

open Sail.ArchSem.PreSail (readReg)
open SailX86 (rmi_operand Register)
open SailX86.Functions (execute_XOR fail_if_two_mem_operands)

namespace Kraken.X64.Sail

variable [Labels] [AddressSize] {c : Bool} {s : MachineData} {σ : State} {p : Std.Rco Int64}

/-- The model's `XOR` simulates Kraken's `xor`. -/
theorem xor_refines {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Refines true (step (.xor dst src) p s) (execute_XOR false w.bits l.rm o) σ := by
  intro post hpost
  simp only [step, Operation.interp, All_interp_dst hdst, All_interp_src hsrc, Effects.All] at hpost
  obtain ⟨a, ha, b, hb, hpost⟩ := hpost
  have hrd := run_read_loc_some h hdst.noWrap ha
  have hrs := run_read_src_some h ho hsrc.noWrap hb
  obtain ⟨σ', hwr, h'⟩ := run_write_loc h hdst.noWrap (a ^^^ b)
  obtain ⟨fl, hfl, -⟩ := h'.flags
  change BitVec 64 at fl
  obtain ⟨-, hpost⟩ := (All_set_dst (by exact hdst) _ _ _).1 (hpost fl[4])
  rw [Loc.write_status] at hpost
  refine ⟨_, _, ?_, h'.write_rflags (c' := true) (fl := ?fl) ?_, hpost⟩
  · cases l <;> cases ho <;> simp only [Loc.rm] at hrd hwr ⊢ <;>
      simp [execute_XOR, fail_if_two_mem_operands, sail_run, hrd, hrs, hwr, run_readReg_rflags, hfl,
        run_update_sign_flag, run_update_zero_flag, run_update_parity_flag, setRflags,
        insert_insert, Loc.isMem, Src.isMem] at hmem himm ⊢ <;>
      rfl
  · obtain ⟨pf, zf, sf, hr⟩ : ∃ pf zf sf, ∀ k, StatusFlags.from_result (a ^^^ b) k =
        ⟨k.cf, pf, k.af, zf, sf, k.of⟩ := ⟨_, _, _, fun _ => rfl⟩
    simp only [hr, FlagsRel, setFlag, _root_.Sail.BitVec.updateSubrange,
      _root_.Sail.BitVec.updateSubrange']
    bv_decide

/-- Kraken's `xor` cannot fail when the model's succeeds. -/
theorem xor_safe {w : Width} {dst : Dst w} {src : Operand w} {l : Loc w} {x : Src w}
    {o : rmi_operand} (h : Rel c ⟨s, p.upper⟩ σ) (hdst : DstDenotes s.regs p dst l)
    (hsrc : SrcDenotes s.regs p src x) (ho : x.Encodes o) (hmem : (l.isMem && x.isMem) = false)
    (himm : ∀ i, o ≠ .rmi_IMM (.IMM64 i)) :
    Safe (step (.xor dst src) p s) (execute_XOR false w.bits l.rm o) σ := by
  intro σ' hrun
  rcases ha : l.read s with _ | a
  · obtain ⟨e, he⟩ := run_read_loc_none h hdst.noWrap ha
    cases l <;> cases ho <;> simp only [Loc.rm] at he hrun <;>
      simp [execute_XOR, fail_if_two_mem_operands, sail_run, he, Loc.isMem, Src.isMem]
        at hmem himm hrun
  rcases hb : x.read s with _ | b
  · have hrd := run_read_loc_some h hdst.noWrap ha
    obtain ⟨e, he⟩ := run_read_src_none h ho hsrc.noWrap hb
    cases l <;> cases ho <;> simp only [Loc.rm] at hrd hrun <;>
      simp [execute_XOR, fail_if_two_mem_operands, sail_run, hrd, he, Loc.isMem, Src.isMem]
        at hmem himm hrun
  simp only [step, Operation.interp, All_interp_dst hdst, All_interp_src hsrc, Effects.All]
  exact ⟨a, ha, b, hb, fun _ =>
    (All_set_dst (by exact hdst) _ _ _).2 ⟨by simp [Loc.read_status, ha], trivial⟩⟩

end Kraken.X64.Sail
