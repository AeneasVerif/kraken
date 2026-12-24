module

public import Kraken.AArch64.Semantics
import all Kraken.Mem

open Kraken Kraken.AArch64

/-!
# Kraken's loads and stores, as the proofs read them

Since kraken#428, Kraken's `MachineData.load` and `MachineData.store` go through
`MachineData.loadBytes` and `MachineData.storeBytes`. These lemmas restate each in the form the
proofs case on: the access check, then whether `Mem.loadInt` finds the bytes in the data memory.
The proofs rewrite with them where they used to unfold the definitions.
-/

@[expose] public section

namespace KrakenASL.Proofs

theorem MachineData.load_eq (s : MachineData) (addr : BitVec 64) (w : MemWidth)
    (ret : w.type → MachineData → Effects) :
    s.load addr w ret =
      require_access .require_read_access addr (UInt64.ofNat w.bytes) (fun _ =>
        match Mem.loadInt s.dmem addr w.bytes with
        | some i => ret (.ofInt _ i) s
        | none => .nonmem_load s.dmem addr w.bytes (fun bs dmem => ret (.ofBytes _ bs) { s with dmem })) := by
  simp only [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes, Mem.loadInt]
  congr 1; funext _
  cases Mem.loadBytes s.dmem addr w.bytes <;> rfl

theorem MachineData.store_eq (s : MachineData) (addr : BitVec 64) {w : MemWidth} (v : w.type)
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

end KrakenASL.Proofs
