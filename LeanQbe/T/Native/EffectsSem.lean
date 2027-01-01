module

public import Kraken.OmniSemantics
public import LeanQbe.T.Native.CtTrace
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Generic Operational & Leakage Semantics over Unified `Kraken.Effects`
(`LeanQbe.T.Native.EffectsSem`)

Shared architecture-independent operational reachability (`effectsReach`), hardware side-channel
leakage trace relation (`effectsTrace`), and wrap-aware memory access event decomposition
(`accessEvents`) over canonical `Kraken.Effects Data addrW` (`0` ISA imports, `<= std3`).

Instantiated by both `Amd64` (`NativeBridge.x64EffectsReach`, `Native.x64EffectsTrace`) and
`Arm64` (`NativeBridge.arm64EffectsReach`, `Native.arm64EffectsTrace`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Kraken (AddressBound Effects MachineState NondetSupportingType require_access)

/-! ## 1. Dual Angelic / Operational Reachability (`effectsReach`) -/

/-- Dual angelic/operational reachability of a single `Kraken.Effects` tree. -/
@[expose] public def effectsReach {Data : Type} {addrW : Nat}
    (st' : MachineState Data) : Effects Data addrW → Prop
  | .done a => st' = a
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _
  | .nonmem_load .. | .nonmem_store .. | .nonmem_rmw .. => False
  | @Effects.undefined _ _ α _ cont => ∃ v : α, effectsReach st' (cont v)
  | .require_read_access _ cont | .require_write_access _ cont
  | .require_exec_access _ cont => effectsReach st' (cont ())

public theorem effectsReach_sound {Data : Type} {addrW : Nat} (eff : Effects Data addrW)
    {P : MachineState Data → Prop} {st' : MachineState Data}
    (hall : eff.All P) (hr : effectsReach st' eff) : P st' := by
  induction eff with
  | done _ => cases hr; exact hall
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hr.elim
  | undefined _ ih => rcases hr with ⟨v, hv⟩; exact ih v (hall v) hv
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall hr
#assert_std3 effectsReach_sound

public theorem effectsReach_exists {Data : Type} {addrW : Nat} (eff : Effects Data addrW)
    {P : MachineState Data → Prop} (hall : eff.All P) :
    ∃ st', effectsReach st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨a, rfl, hall⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hall.elim
  | @undefined α inst _ ih =>
    let v : α := inst.from_hash 0
    obtain ⟨st', hr, hp⟩ := ih v (hall v)
    exact ⟨st', ⟨v, hr⟩, hp⟩
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall
#assert_std3 effectsReach_exists

/-! ## 2. Hardware Leakage Trace Semantics (`effectsTrace`) & Access-Span Events -/

/-- Leakage-instrumented single-step operational semantics of a `Kraken.Effects` tree.
Rejects fault/unimplemented/MMIO branches (`False`), existentially quantifies `Effects.undefined`
nondeterminism, and records every `require_exec_access`, `require_read_access`,
`require_write_access`, and terminal `done` PC in exact execution order. -/
@[expose] public def effectsTrace {Data : Type} {addrW : Nat}
    (tr : LeakTrace) (st' : MachineState Data) : Effects Data addrW → Prop
  | .done a => tr = [.next a.pc] ∧ st' = a
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _
  | .nonmem_load .. | .nonmem_store .. | .nonmem_rmw .. => False
  | @Effects.undefined _ _ α _ cont => ∃ v : α, effectsTrace tr st' (cont v)
  | .require_exec_access p cont =>
      ∃ tr', tr = .exec p.lower p.upper :: tr' ∧ effectsTrace tr' st' (cont ())
  | .require_read_access span cont =>
      ∃ tr', tr = .read span.lower.val (span.upper.val - span.lower.val) :: tr' ∧
        effectsTrace tr' st' (cont ())
  | .require_write_access span cont =>
      ∃ tr', tr = .write span.lower.val (span.upper.val - span.lower.val) :: tr' ∧
        effectsTrace tr' st' (cont ())

/-- Forgetful projection from `effectsTrace` to `effectsReach`. -/
public theorem effectsTrace_to_reach {Data : Type} {addrW : Nat} (eff : Effects Data addrW)
    {tr : LeakTrace} {st' : MachineState Data}
    (htr : effectsTrace tr st' eff) : effectsReach st' eff := by
  induction eff generalizing tr with
  | done _ => exact htr.2
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact htr.elim
  | undefined _ ih => rcases htr with ⟨v, hv⟩; exact ⟨v, ih v hv⟩
  | require_exec_access _ _ ih | require_read_access _ _ ih
  | require_write_access _ _ ih =>
    rcases htr with ⟨_, _, hrest⟩
    exact ih () hrest
#assert_std3 effectsTrace_to_reach

/-- Soundness of `effectsTrace` against omnisemantic `Effects.All`. -/
public theorem effectsTrace_sound {Data : Type} {addrW : Nat} (eff : Effects Data addrW)
    {P : MachineState Data → Prop} {tr : LeakTrace} {st' : MachineState Data}
    (hall : eff.All P) (htr : effectsTrace tr st' eff) : P st' :=
  effectsReach_sound eff hall (effectsTrace_to_reach eff htr)
#assert_std3 effectsTrace_sound

/-- Every `Effects.All`-safe `Effects` tree admits at least one concrete leakage trace. -/
public theorem effectsTrace_exists {Data : Type} {addrW : Nat} (eff : Effects Data addrW)
    {P : MachineState Data → Prop} (hall : eff.All P) :
    ∃ tr st', effectsTrace tr st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨[.next a.pc], a, ⟨rfl, rfl⟩, hall⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hall.elim
  | @undefined α inst _ ih =>
    let v : α := inst.from_hash 0
    obtain ⟨tr, st', htr, hp⟩ := ih v (hall v)
    exact ⟨tr, st', ⟨v, htr⟩, hp⟩
  | require_exec_access p _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.exec p.lower p.upper :: tr', st', ⟨tr', rfl, htr⟩, hp⟩
  | require_read_access span _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.read span.lower.val (span.upper.val - span.lower.val) :: tr', st',
      ⟨tr', rfl, htr⟩, hp⟩
  | require_write_access span _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.write span.lower.val (span.upper.val - span.lower.val) :: tr', st',
      ⟨tr', rfl, htr⟩, hp⟩
#assert_std3 effectsTrace_exists

/-- Every valid `effectsTrace` emits at least the terminal `.next` event (`tr ≠ []`). -/
public theorem effectsTrace_ne_nil {Data : Type} {addrW : Nat} (eff : Effects Data addrW)
    {tr : LeakTrace} {st' : MachineState Data} (h : effectsTrace tr st' eff) : tr ≠ [] := by
  induction eff generalizing tr with
  | done _ => rw [h.1]; exact List.cons_ne_nil _ _
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact h.elim
  | undefined _ ih => rcases h with ⟨v, hv⟩; exact ih v hv
  | require_exec_access _ _ _ | require_read_access _ _ _ | require_write_access _ _ _ =>
    rcases h with ⟨_, rfl, _⟩; exact List.cons_ne_nil _ _
#assert_std3 effectsTrace_ne_nil

/-- Exact list of `LeakEvent`s emitted by `Kraken.require_access` for a read (`isWrite = false`)
or write (`isWrite = true`) at `(addr, bytes)`, including wrap-split spans. -/
@[expose] public def accessEvents {addrW : Nat} (isWrite : Bool)
    (addr bytes : BitVec addrW) : LeakTrace :=
  let mk (lo len : Nat) :=
    if isWrite then LeakEvent.write lo len else LeakEvent.read lo len
  let start := addr.toFin.val
  let stop := start + bytes.toNat
  if stop ≤ 2 ^ addrW then
    [mk start (stop - start)]
  else
    [mk start (2 ^ addrW - start), mk 0 (stop - 2 ^ addrW)]

private theorem effectsTrace_read {Data : Type} {addrW : Nat}
    {r : Std.Rco (AddressBound addrW)} {k : Unit → Effects Data addrW}
    {tr : LeakTrace} {st' : MachineState Data} :
    effectsTrace tr st' (.require_read_access r k) ↔
      ∃ tr', tr = .read r.lower.val (r.upper.val - r.lower.val) :: tr' ∧
        effectsTrace tr' st' (k ()) := Iff.rfl

private theorem effectsTrace_write {Data : Type} {addrW : Nat}
    {r : Std.Rco (AddressBound addrW)} {k : Unit → Effects Data addrW}
    {tr : LeakTrace} {st' : MachineState Data} :
    effectsTrace tr st' (.require_write_access r k) ↔
      ∃ tr', tr = .write r.lower.val (r.upper.val - r.lower.val) :: tr' ∧
        effectsTrace tr' st' (k ()) := Iff.rfl

private theorem effectsTrace_require_access {Data : Type} {addrW : Nat} {isWrite : Bool}
    {addr bytes : BitVec addrW} {ok : Unit → Effects Data addrW}
    {tr : LeakTrace} {st' : MachineState Data} :
    effectsTrace tr st'
      (require_access (if isWrite then .require_write_access else .require_read_access)
        addr bytes ok) ↔
      ∃ tr', tr = accessEvents isWrite addr bytes ++ tr' ∧ effectsTrace tr' st' (ok ()) := by
  cases isWrite <;> by_cases h : addr.toNat + bytes.toNat ≤ 2 ^ addrW <;>
    simp only [require_access, accessEvents, effectsTrace_read, effectsTrace_write, h,
      ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, BitVec.val_toFin, Fin.val_castSucc,
      Fin.val_last, Fin.val_zero, Nat.sub_zero, List.cons_append, List.nil_append]
  all_goals first
    | rfl
    | exact ⟨fun ⟨_, h1, tr', h2, hok⟩ => ⟨tr', by rw [h1, h2], hok⟩,
             fun ⟨tr', h1, hok⟩ => ⟨_, h1, tr', rfl, hok⟩⟩

public theorem effectsTrace_require_read_access {Data : Type} {addrW : Nat}
    {addr bytes : BitVec addrW} {ok : Unit → Effects Data addrW}
    {tr : LeakTrace} {st' : MachineState Data} :
    effectsTrace tr st' (require_access .require_read_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents false addr bytes ++ tr' ∧ effectsTrace tr' st' (ok ()) :=
  effectsTrace_require_access (isWrite := false)
#assert_std3 effectsTrace_require_read_access

public theorem effectsTrace_require_write_access {Data : Type} {addrW : Nat}
    {addr bytes : BitVec addrW} {ok : Unit → Effects Data addrW}
    {tr : LeakTrace} {st' : MachineState Data} :
    effectsTrace tr st' (require_access .require_write_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents true addr bytes ++ tr' ∧ effectsTrace tr' st' (ok ()) :=
  effectsTrace_require_access (isWrite := true)
#assert_std3 effectsTrace_require_write_access

end LeanQbe.T.Native
