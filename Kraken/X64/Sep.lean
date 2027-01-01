module

import Kraken.Attribute
public import Kraken.SeparationMem
public import Kraken.X64.Semantics

public section

namespace Kraken.X64

open Kraken (require_access)
open Std
open Std.ExtHashMap
open List

@[kspec]
theorem store_sep (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type) (ret : MachineData → Effects)
    (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    MachineData.store s addr v ret =
      require_access require_write_access addr (BitVec.ofNat 64 w.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadBytes s.dmem addr w.bytes = some bs :=
    Mem.loadBytes_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)
  simp only [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes,
    Int.toBytes_length, h_load, Mem.storeInt]

@[kspec]
theorem load_sep (s : MachineData) (addr : BitVec 64) (w : Width) (ret : w.type → MachineData → Effects)
    (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    MachineData.load s addr w ret =
      require_access require_read_access addr (BitVec.ofNat 64 w.bytes) (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  simp only [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes,
    Mem.loadBytes_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)]

@[kspec]
theorem rmw_sep (s : MachineData) (addr : BitVec 64) (w : Width) (op : w.type → Option w.type)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    have old : w.type := .ofInt w.bits (Int.ofBytes bs)
    MachineData.rmw s addr w op ret =
      require_access require_read_access addr (BitVec.ofNat 64 w.bytes) (fun _ =>
        require_access require_write_access addr (BitVec.ofNat 64 w.bytes) (fun _ =>
          match op old with
          | some new => ret old { s with dmem := Mem.storeInt s.dmem addr w.bytes new.toInt }
          | none => ret old s)) := by
  simp only [MachineData.rmw, Kraken.Effects.rmw,
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)]
  congr 1; funext _; congr 1; funext _
  cases op (.ofInt w.bits (Int.ofBytes bs)) <;> rfl

end Kraken.X64
