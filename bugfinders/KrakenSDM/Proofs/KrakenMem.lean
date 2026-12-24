module

public import KrakenSDM.Statement
import all Kraken.Mem

open Kraken Kraken.X64

/-!
# Kraken's loads and stores, as the proofs read them

Since kraken#429, Kraken's `MachineData.load`, `store`, `loadAvx` and `storeAvx` go through
`MachineData.loadBytes` and `MachineData.storeBytes`. These lemmas restate each in the form the
proofs case on: the access check, then whether `Mem.loadInt` finds the bytes in the data memory.
The proofs rewrite with them where they used to unfold the definitions.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem MachineData.load_eq (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) :
    s.load addr w ret =
      require_access .require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        match Mem.loadInt s.dmem addr w.bytes with
        | some i => ret (.ofInt _ i) s
        | none => .nonmem_load s.dmem addr w.bytes (fun bs dmem => ret (.ofBytes _ bs) { s with dmem })) := by
  simp only [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes, Mem.loadInt]
  congr 1; funext _
  cases Mem.loadBytes s.dmem addr w.bytes <;> rfl

theorem MachineData.loadAvx_eq (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (checkAlign : Bool) :
    s.loadAvx addr w ret checkAlign =
      if checkAlign && !(isAligned w.bytes addr) then .gp_unaligned addr w.bytes
      else require_access .require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        match Mem.loadInt s.dmem addr w.bytes with
        | some i => ret (.ofInt _ i) s
        | none => .nonmem_load s.dmem addr w.bytes (fun bs dmem => ret (.ofBytes _ bs) { s with dmem })) := by
  simp only [MachineData.loadAvx, MachineData.loadBytes, Kraken.Effects.loadBytes, Mem.loadInt]
  split; · rfl
  congr 1; funext _
  cases Mem.loadBytes s.dmem addr w.bytes <;> rfl

theorem MachineData.store_eq (s : MachineData) (addr : BitVec 64) {w : Width} (v : w.type)
    (ret : MachineData → Effects) :
    s.store addr v ret =
      require_access .require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        match Mem.loadInt s.dmem addr w.bytes with
        | some _ => ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }
        | none => .nonmem_store s.dmem addr (v.toBytes w.bytes) (fun dmem => ret { s with dmem })) := by
  simp only [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes, Mem.loadInt,
    Mem.storeInt, BitVec.toBytes, Int.toBytes_length]
  congr 1; funext _
  cases Mem.loadBytes s.dmem addr w.bytes <;> rfl

theorem MachineData.storeAvx_eq (s : MachineData) (addr : BitVec 64) {w : AvxWidth} (v : w.type)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    s.storeAvx addr v ret checkAlign =
      if checkAlign && !(isAligned w.bytes addr) then .gp_unaligned addr w.bytes
      else require_access .require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        match Mem.loadInt s.dmem addr w.bytes with
        | some _ => ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }
        | none => .nonmem_store s.dmem addr (v.toBytes w.bytes) (fun dmem => ret { s with dmem })) := by
  simp only [MachineData.storeAvx, MachineData.storeBytes, Kraken.Effects.storeBytes, Mem.loadInt,
    Mem.storeInt, BitVec.toBytes, Int.toBytes_length]
  split; · rfl
  congr 1; funext _
  cases Mem.loadBytes s.dmem addr w.bytes <;> rfl

end KrakenSDM.Spec
