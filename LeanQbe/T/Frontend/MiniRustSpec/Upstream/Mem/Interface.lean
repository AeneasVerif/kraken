/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Lang.Syntax

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Allocation identifier in the basic memory model (`spec/mem/basic.md`). -/
structure AllocId where
  id : Int
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord AllocId where compare a b := compare a.id b.id

/-- Memory model interface (`spec/mem/interface.md`). -/
class Memory (M : Type) where
  T : Type
  Provenance : Type
  FrameExtra : Type
  Params : Type
  [targetInst : Target T]
  [provDecEq : DecidableEq Provenance]
  [provOrd : Ord Provenance]
  [provRepr : Repr Provenance]
  [paramsInhabited : Inhabited Params]
  allocId : Provenance → AllocId
  new : Params → M
  allocate : M → AllocationKind → Size → Align →
    NdResultM Provenance (ThinPointer Provenance × M)
  deallocate : M → ThinPointer Provenance → AllocationKind → Size → Align → ResultPanicM M
  store : M → ThinPointer Provenance → SpecList (AbstractByte Provenance) → Align →
    ResultPanicM M
  load : M → ThinPointer Provenance → Size → Align →
    ResultPanicM (SpecList (AbstractByte Provenance) × M)
  is_dereferenceable : M → ThinPointer Provenance → Size → PanicM Bool
  dereferenceable : M → ThinPointer Provenance → Size → ResultPanicM Unit :=
    fun m ptr len => do
      let ok ← liftM (is_dereferenceable m ptr len)
      ensureElseUb ok "dereferencing invalid pointer"
  retag_ptr :
    M → FrameExtra → Pointer Provenance → PtrType → Bool → Bool →
    (ThinPointer Provenance → PanicM VTable) →
    ResultPanicM (Pointer Provenance × M × FrameExtra) :=
      fun m fe ptr _ _ _ _ => pure (ptr, m, fe)
  new_call : FrameExtra
  end_call : M → FrameExtra → ResultPanicM M :=
    fun m _ => pure m
  leak_check : M → ResultPanicM Unit

attribute [instance_reducible, instance]
  Memory.targetInst Memory.provDecEq Memory.provOrd Memory.provRepr Memory.paramsInhabited

namespace Memory

/-- Derived signed dereferenceability check (`spec/mem/interface.md`). -/
def signedDereferenceable {M : Type} [inst : Memory M]
    (m : M) (ptr : ThinPointer inst.Provenance) (len : Int) : ResultPanicM Unit := do
  if len > 0 then
    let sz ← (Size.fromBytes len).unwrapM "signed_dereferenceable: negative size"
    inst.dereferenceable m ptr sz
  else
    let beginPtr : ThinPointer inst.Provenance := { ptr with addr := ptr.addr + len }
    let sz ← (Size.fromBytes (-len)).unwrapM "signed_dereferenceable: negative negated size"
    inst.dereferenceable m beginPtr sz

end Memory

end

end MiniRust
