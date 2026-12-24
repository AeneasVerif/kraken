module

public import KrakenSDM.Scope
import KrakenSDM.Proofs.InstrEqns

open Kraken.X64

/-!
# The scope ledger is the complement of the scope

`Instr.knownGap` (`Scope.lean`) lists the instructions outside `Instr.inScope` by reason. This file
proves that the list is exact: every instruction is in scope or in the ledger (`scope_total`), and
none is in both (`knownGap_not_inScope`). The proof splits on the constructor, so a new constructor
or operand shape outside the scope and not in the ledger breaks it.
-/

public section

namespace KrakenSDM.Spec

/-- `ripIndexed` on one operand's memory operand, if it has one. -/
theorem notInScope_rm {w} (r : RegOrMem w) : r.mem?.toList.any (!·.inScope) = !r.inScope := by
  cases r <;> simp [RegOrMem.mem?, RegOrMem.inScope]
theorem notInScope_avx {w} (r : AvxRegOrMem w) : r.mem?.toList.any (!·.inScope) = !r.inScope := by
  cases r <;> simp [AvxRegOrMem.mem?, AvxRegOrMem.inScope]
theorem notInScope_rel (r : RelRegOrMem) : r.mem?.toList.any (!·.inScope) = !r.inScope := by
  cases r <;> simp [RelRegOrMem.mem?, RelRegOrMem.inScope]
theorem notInScope_cnt (r : AvxShiftCount) : r.mem?.toList.any (!·.inScope) = !r.inScope := by
  rcases r with (_ | _) | _ <;> simp [AvxShiftCount.mem?, AvxShiftCount.inScope, AvxRegOrMem.mem?, AvxRegOrMem.inScope]

/-- An instruction without a memory operand has no `67` form. -/
theorem memInScope32_none : memInScope32 none = false := rfl

/-- The two reasons at a 32-bit address size together: no memory operand naming a register. -/
theorem addr32NoMem_or_noReg (m : Option AddrExpr) :
    (addr32NoMem m || addr32NoReg m) = !memInScope32 m := by
  cases m <;> simp [addr32NoMem, addr32NoReg, memInScope32]

/-- The ledger at a 64-bit address size, for legacy operations. -/
theorem knownGap_reg64 (w : Width) (op : Operation w) :
    (Instr.regular .W64 w op).knownGap = !(Instr.regular .W64 w op).inScope := by
  cases op
  case xchg d _ => cases d <;> rfl
  case cbw | cwd => cases w <;> rfl
  case movbe d s =>
    simp only [Instr.knownGap, addrGap, Operation.lockedXchg, Operation.unmapped, Operation.noWidth,
      Operation.noOperands, ripIndexed, Operation.memOperands, instr_eqns, List.any_append, notInScope_rm]
    cases w <;> cases isMem d <;> cases isMem s <;> cases d.inScope <;> cases s.inScope <;> rfl
  all_goals simp [Instr.knownGap, addrGap, Operation.lockedXchg, Operation.unmapped, Operation.noWidth,
    Operation.noOperands, ripIndexed,
    Operation.memOperands, instr_eqns, List.any_append, notInScope_rm, notInScope_rel, Bool.not_and]
  all_goals first
    | split <;> simp [Operand.mem?, notInScope_rm]
    | skip

/-- The ledger at a 32-bit address size, for legacy operations. -/
theorem knownGap_reg32 (w : Width) (op : Operation w) :
    (Instr.regular .W32 w op).knownGap = !(Instr.regular .W32 w op).inScope := by
  cases op
  case xchg d _ => cases d <;> rfl
  case cbw | cwd => cases w <;> rfl
  case movbe d s =>
    simp only [Instr.knownGap, addrGap, addr32NoMem_or_noReg, Operation.lockedXchg, Operation.unmapped,
      Operation.noWidth, Operation.noOperands, Operation.usesAddrSize, Operation.mem32?, instr_eqns]
    rcases d with _ | _ <;> rcases s with _ | _ <;> cases w <;> rfl
  all_goals simp [Instr.knownGap, addrGap, addr32NoMem_or_noReg, Operation.lockedXchg, Operation.unmapped,
    Operation.noWidth, Operation.noOperands,
    Operation.usesAddrSize, Operation.mem32?, instr_eqns, memInScope32_none]

/-- The simp call that closes `knownGap_avx64` once the operation is split. -/
local macro "kg_avx64" : tactic => `(tactic|
  simp [Instr.knownGap, addrGap, AvxOperation.unmapped, AvxOperation.noLane, AvxOperation.noWidth,
    shiftLane, ripIndexed,
    AvxOperation.memOperands, instr_eqns, List.any_append, notInScope_rm, notInScope_avx, notInScope_cnt, Bool.not_and,
    Bool.or_assoc])

/-- The simp call that closes `knownGap_avx32` once the operation is split. -/
local macro "kg_avx32" : tactic => `(tactic|
  simp [Instr.knownGap, addrGap, addr32NoMem_or_noReg, AvxOperation.unmapped, AvxOperation.noLane,
    AvxOperation.noWidth, shiftLane,
    AvxOperation.mem32?, instr_eqns, memInScope32_none])

/-- The ledger at a 64-bit address size, for vector operations. -/
theorem knownGap_avx64 (w : AvxWidth) (op : AvxOperation w) :
    (Instr.avx .W64 w op).knownGap = !(Instr.avx .W64 w op).inScope := by
  cases op
  case psll n _ _ | psrl n _ _ | vpsll n _ _ _ | vpsrl n _ _ _ | vpror n _ _ _ | vpternlog n _ _ _ _ => cases n <;> kg_avx64
  case vperm2i128 d a b c =>
    cases w
    all_goals first
      | rfl
      | rw [show (Instr.avx .W64 .W256 (.vperm2i128 d a b c)).inScope =
          (d.inScope && a.inScope && b.inScope) from rfl]; kg_avx64
  all_goals kg_avx64

/-- The ledger at a 32-bit address size, for vector operations. -/
theorem knownGap_avx32 (w : AvxWidth) (op : AvxOperation w) :
    (Instr.avx .W32 w op).knownGap = !(Instr.avx .W32 w op).inScope := by
  cases op
  case psll n _ _ | psrl n _ _ | vpsll n _ _ _ | vpsrl n _ _ _ | vpror n _ _ _ | vpternlog n _ _ _ _ => cases n <;> kg_avx32
  case vperm2i128 d a b c =>
    cases w
    all_goals first
      | rfl
      | rw [show (Instr.avx .W32 .W256 (.vperm2i128 d a b c)).inScope =
          memInScope32 (avxMem3? d a b) from rfl]; kg_avx32
  all_goals kg_avx32

/-- The ledger is exactly the complement of the scope. -/
theorem knownGap_eq (i : Instr) : i.knownGap = !i.inScope := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩ <;> cases aw
  case regular.W64 => exact knownGap_reg64 w op
  case regular.W32 => exact knownGap_reg32 w op
  case avx.W64 => exact knownGap_avx64 w op
  case avx.W32 => exact knownGap_avx32 w op
  case regular.W8 =>
    rw [show (Instr.regular .W8 w op).inScope = false from rfl]; simp [Instr.knownGap, addrGap, noAddrSize]
  case regular.W16 =>
    rw [show (Instr.regular .W16 w op).inScope = false from rfl]; simp [Instr.knownGap, addrGap, noAddrSize]
  case avx.W8 =>
    rw [show (Instr.avx .W8 w op).inScope = false from rfl]; simp [Instr.knownGap, addrGap, noAddrSize]
  case avx.W16 =>
    rw [show (Instr.avx .W16 w op).inScope = false from rfl]; simp [Instr.knownGap, addrGap, noAddrSize]

/-- Every instruction is in the encoder's scope or in the ledger of known gaps, with its reason. -/
theorem scope_total (i : Instr) : i.inScope = true ∨ i.knownGap = true := by
  rw [knownGap_eq]; cases i.inScope <;> simp

/-- No instruction is both in scope and in the ledger. -/
theorem knownGap_not_inScope (i : Instr) (h : i.knownGap = true) : i.inScope = false := by
  rw [knownGap_eq] at h; simpa using h

end KrakenSDM.Spec
