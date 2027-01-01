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

abbrev AddressBound (addrW : Nat := 64) := Fin (2 ^ addrW + 1)

inductive Effects (Data : Type) (addrW : Nat := 64)
  | done (a : MachineState Data)
  | unimplemented (msg : String)
  | gp_unaligned (addr : BitVec addrW) (w : Nat)
  | divide_error
  | unaligned_sp (sp : BitVec addrW)
  | nonmem_load (dmem : Mem addrW) (addr : BitVec addrW) (bytes : Nat)
      (ret : List UInt8 → Mem addrW → Effects Data addrW)
  | nonmem_store (dmem : Mem addrW) (addr : BitVec addrW)
      (bs : List UInt8) (ret : Mem addrW → Effects Data addrW)
  -- An atomic read-modify-write outside the data memory. `op` is provided with the old value
  -- and returns the new value to write (or `none` if no value should be written). `ret` is
  -- always provided with the old value. We accept a `none` from `op` to model instructions
  -- like AArch64 `CAS` as not issuing writes when their comparisons fail. (In contrast,
  -- the x64 `xchg` always writes.)
  | nonmem_rmw (dmem : Mem addrW) (addr : BitVec addrW) (bits : Nat)
      (op : BitVec bits → Option (BitVec bits)) (ret : BitVec bits → Mem addrW → Effects Data addrW)
  | undefined {α : Type} [NondetSupportingType α] (ret : α → Effects Data addrW)
  | require_read_access (span : Std.Rco (AddressBound addrW)) (ok : Unit → Effects Data addrW)
  | require_write_access (span : Std.Rco (AddressBound addrW)) (ok : Unit → Effects Data addrW)
  | require_exec_access (p : Std.Rco Int64) (ok : Unit → Effects Data addrW)

def require_access {Data : Type} {addrW : Nat}
    (access : Std.Rco (AddressBound addrW) → (Unit → Effects Data addrW) → Effects Data addrW)
    (addr : BitVec addrW) (bytes : BitVec addrW) (ok : Unit → Effects Data addrW) :
    Effects Data addrW :=
  let start : AddressBound addrW := addr.toFin.castSucc
  let stop := start.val + bytes.toNat
  if h : stop ≤ 2 ^ addrW then
    access ⟨start, ⟨stop, Nat.lt_succ_of_le h⟩⟩ ok
  else
    access ⟨start, Fin.last (2 ^ addrW)⟩ fun () =>
      access ⟨0, ⟨stop - 2 ^ addrW, by have := bytes.isLt; omega⟩⟩ ok

def Effects.loadBytes {Data : Type} {addrW : Nat} (dmem : Mem addrW) (addr : BitVec addrW)
    (bytes : Nat) (ret : List UInt8 → Mem addrW → Effects Data addrW) : Effects Data addrW :=
  require_access .require_read_access addr (BitVec.ofNat addrW bytes) fun _ =>
    match Mem.loadBytes dmem addr bytes with
    | some bs => ret bs dmem
    | none => .nonmem_load dmem addr bytes ret

def Effects.storeBytes {Data : Type} {addrW : Nat} (dmem : Mem addrW) (addr : BitVec addrW)
    (bs : List UInt8) (ret : Mem addrW → Effects Data addrW) : Effects Data addrW :=
  require_access .require_write_access addr (BitVec.ofNat addrW bs.length) fun _ =>
    match Mem.loadBytes dmem addr bs.length with
    | some _ => ret (Mem.storeBytes dmem addr bs)
    | none => .nonmem_store dmem addr bs ret

-- An atomic read-modify-write of `bytes` bytes at `addr`: on the data memory it is a load and a
-- store; anywhere else it is one `nonmem_rmw`.
def Effects.rmw {Data : Type} {addrW : Nat} (dmem : Mem addrW) (addr : BitVec addrW)
    (bits bytes : Nat) (op : BitVec bits → Option (BitVec bits))
    (ret : BitVec bits → Mem addrW → Effects Data addrW) : Effects Data addrW :=
  require_access .require_read_access addr (BitVec.ofNat addrW bytes) fun _ =>
  require_access .require_write_access addr (BitVec.ofNat addrW bytes) fun _ =>
    match Mem.loadInt dmem addr bytes with
    | some i =>
      let old : BitVec bits := .ofInt _ i
      match op old with
      | some new => ret old (Mem.storeInt dmem addr bytes new.toInt)
      | none => ret old dmem
    | none => .nonmem_rmw dmem addr bits op ret

def Effects.run {Data : Type} {addrW : Nat} (h : UInt64) :
    Effects Data addrW → Except String (MachineState Data)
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
  | @Effects.undefined _ _ _ t cont => (cont (t.from_hash h)).run h

def Effects.deterministic {Data : Type} {addrW : Nat} : Effects Data addrW → Bool
  | @Effects.undefined _ _ _ _ _ => false
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).deterministic
  | _ => true

end Kraken
