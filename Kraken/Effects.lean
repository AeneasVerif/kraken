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
  | divide_error
  | unaligned_sp (sp : BitVec 64)
  | nonmem_load (dmem : DataMem) (addr : BitVec 64) (bytes : Nat)
      (ret : List UInt8 → DataMem → Effects Data)
  | nonmem_store (dmem : DataMem) (addr : BitVec 64)
      (bs : List UInt8) (ret : DataMem → Effects Data)
  -- An atomic read-modify-write outside the data memory. `op` is provided with the old value
  -- and returns the new value to write (or `none` if no value should be written). `ret` is
  -- always provided with the old value. We accept a `none` from `op` to model instructions
  -- like AArch64 `CAS` as not issuing writes when their comparisons fail. (In contrast,
  -- the x64 `xchg` always writes.)
  | nonmem_rmw (dmem : DataMem) (addr : BitVec 64) (bits : Nat)
      (op : BitVec bits → Option (BitVec bits)) (ret : BitVec bits → DataMem → Effects Data)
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

def Effects.loadBytes {Data : Type} (dmem : DataMem) (addr : BitVec 64) (bytes : Nat)
    (ret : List UInt8 → DataMem → Effects Data) : Effects Data :=
  require_access .require_read_access addr (UInt64.ofNat bytes) fun _ =>
    match Mem.loadBytes dmem addr bytes with
    | some bs => ret bs dmem
    | none => .nonmem_load dmem addr bytes ret

def Effects.storeBytes {Data : Type} (dmem : DataMem) (addr : BitVec 64) (bs : List UInt8)
    (ret : DataMem → Effects Data) : Effects Data :=
  require_access .require_write_access addr (UInt64.ofNat bs.length) fun _ =>
    match Mem.loadBytes dmem addr bs.length with
    | some _ => ret (Mem.storeBytes dmem addr bs)
    | none => .nonmem_store dmem addr bs ret

-- An atomic read-modify-write of `bytes` bytes at `addr`: on the data memory it is a load and a
-- store; anywhere else it is one `nonmem_rmw`.
def Effects.rmw {Data : Type} (dmem : DataMem) (addr : BitVec 64) (bits bytes : Nat)
    (op : BitVec bits → Option (BitVec bits)) (ret : BitVec bits → DataMem → Effects Data) :
    Effects Data :=
  require_access .require_read_access addr (UInt64.ofNat bytes) fun _ =>
  require_access .require_write_access addr (UInt64.ofNat bytes) fun _ =>
    match Mem.loadInt dmem addr bytes with
    | some i =>
      let old : BitVec bits := .ofInt _ i
      match op old with
      | some new => ret old (Mem.storeInt dmem addr bytes new.toInt)
      | none => ret old dmem
    | none => .nonmem_rmw dmem addr bits op ret

def Effects.run {Data : Type} (h : UInt64) : Effects Data → Except String (MachineState Data)
  | .done s => .ok s
  | .unimplemented msg => .error msg
  | .gp_unaligned addr w =>
    .error s!"#GP: Memory op at {repr addr} did not have mandatory alignment of {w}"
  | .divide_error => .error "#DE: Divide error"
  | .unaligned_sp sp => .error s!"SP={sp} (is not 16-byte aligned)"
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).run h
  | .nonmem_load _ addr _ _ => .error s!"Load at unmapped address {repr addr}"
  | .nonmem_store _ addr _ _ => .error s!"Store at unmapped address {repr addr}"
  | .nonmem_rmw _ addr _ _ _ => .error s!"Read-modify-write at unmapped address {repr addr}"
  | @Effects.undefined _ _ t cont => (cont (t.from_hash h)).run h

def Effects.deterministic {Data : Type} : Effects Data → Bool
  | @Effects.undefined _ _ _ _ => false
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).deterministic
  | _ => true

end Kraken
