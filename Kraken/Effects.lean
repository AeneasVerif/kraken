module

public import Kraken.Layout
public import Kraken.Mem

@[expose] public section

namespace Kraken

class NondetSupportingType (α : Type) where
  from_hash : UInt64 → α

instance {n : Nat} : NondetSupportingType (BitVec n) where
  from_hash h := h.toBitVec.setWidth n

instance : NondetSupportingType Bool where
  from_hash h := h % 2 != 0

abbrev AddressBound := Fin (UInt64.size + 1)

inductive Effects (Data : Type)
  | done (a : MachineState Data)
  | unimplemented (msg : String)
  | gp_unaligned (addr : BitVec 64) (w : Nat)
  | unaligned_sp (sp : BitVec 64)
  | nonmem_load (dmem : DataMem) (addr : BitVec 64) (bits : Nat)
      (ret : BitVec bits → DataMem → Effects Data)
  | nonmem_store (dmem : DataMem) (addr : BitVec 64) {bits : Nat}
      (v : BitVec bits) (ret : DataMem → Effects Data)
  | undefined {α : Type} [NondetSupportingType α] (ret : α → Effects Data)
  | require_read_access (span : Std.Rco AddressBound) (ok : Unit → Effects Data)
  | require_write_access (span : Std.Rco AddressBound) (ok : Unit → Effects Data)
  | require_exec_access (p : Std.Rco Int64) (ok : Unit → Effects Data)

def require_access {Data : Type}
    (access : Std.Rco AddressBound → (Unit → Effects Data) → Effects Data)
    (addr : BitVec 64) (bytes : UInt64) (ok : Unit → Effects Data) : Effects Data :=
  let start : AddressBound := addr.toFin.castSucc
  let stop := start.val + bytes.toNat
  if h : stop ≤ UInt64.size then
    access ⟨start, ⟨stop, Nat.lt_succ_of_le h⟩⟩ ok
  else
    access ⟨start, Fin.last UInt64.size⟩ fun () =>
      access ⟨0, ⟨stop - UInt64.size, by have := bytes.toNat_lt_size; omega⟩⟩ ok

def Effects.run {Data : Type} (h : UInt64) : Effects Data → Except String (MachineState Data)
  | .done s => .ok s
  | .unimplemented msg => .error msg
  | .gp_unaligned addr w =>
    .error s!"#GP: Memory op at {repr addr} did not have mandatory alignment of {w}"
  | .unaligned_sp sp => .error s!"SP={sp} (is not 16-byte aligned)"
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).run h
  | .nonmem_load _ addr _ _ => .error s!"Load at unmapped address {repr addr}"
  | .nonmem_store _ addr _ _ => .error s!"Store at unmapped address {repr addr}"
  | @Effects.undefined _ _ t cont => (cont (t.from_hash h)).run h

def Effects.eval {Data : Type} (h : UInt64) (sawUndef : Bool := false) :
    Effects Data → Option (Data × Bool)
  | .done st => some (st.data, sawUndef)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).eval h sawUndef
  | @Effects.undefined _ _ t cont => (cont (t.from_hash h)).eval h true
  | _ => none

end Kraken
