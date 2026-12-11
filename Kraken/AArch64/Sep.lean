module

import Kraken.Attribute
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Semantics
public import Kraken.SeparationMem

public section

open Kraken (require_access)
open Std
open Std.ExtHashMap
open List

@[kspec]
theorem store_sep (s : MachineData) (addr : BitVec 64) (w : MemWidth) (v : w.type) (ret : MachineData → Effects)
    (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    MachineData.store s addr v ret =
      require_access require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadInt s.dmem addr w.bytes = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)
  simp only [MachineData.store, h_load]

@[kspec]
theorem load_sep (s : MachineData) (addr : BitVec 64) (w : MemWidth) (ret : w.type → MachineData → Effects)
    (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) :
    MachineData.load s addr w ret =
      require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  simp only [MachineData.load,
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)]

abbrev Word64At (addr v : BitVec 64) : DataMem → Prop :=
  Eq ((Int.toBytes 8 v.toInt).At addr)

theorem load64_word {s : MachineData} {addr v : BitVec 64} {R : DataMem → Prop}
    {ret : BitVec 64 → MachineData → Effects} {post : MachineState → Prop}
    (hmem : s.dmem =⋆ Word64At addr v ⋆ R)
    (hk : (ret v s).All post) :
    (s.load addr .W64 ret).All post := by
  rw [load_sep s addr .W64 ret (Int.toBytes 8 v.toInt) R hmem (Int.toBytes_length 8 _)]
  rw [Kraken.Effects.All_require_read_access]
  simpa [BitVec.ofInt_ofBytes_toBytes 64 8 rfl] using hk

theorem store64_word {s : MachineData} {addr old v : BitVec 64} {R : DataMem → Prop}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (hmem : s.dmem =⋆ Word64At addr old ⋆ R)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr 8 v.toInt }).All post) :
    (s.store addr v ret).All post := by
  rw [store_sep s addr .W64 v ret (Int.toBytes 8 old.toInt) R hmem (Int.toBytes_length 8 _)]
  rw [Kraken.Effects.All_require_write_access]
  exact hk

theorem store64_bytes {s : MachineData} {addr v : BitVec 64} {bs : List UInt8}
    {R : DataMem → Prop} {ret : MachineData → Effects} {post : MachineState → Prop}
    (hmem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (hlen : bs.length = 8)
    (hk : (ret { s with dmem := Mem.storeInt s.dmem addr 8 v.toInt }).All post) :
    (s.store addr v ret).All post := by
  rw [store_sep s addr .W64 v ret bs R hmem hlen]
  rw [Kraken.Effects.All_require_write_access]
  exact hk

theorem storeInt_word {m : DataMem} {addr old v : BitVec 64} {R : DataMem → Prop}
    (hmem : m =⋆ Word64At addr old ⋆ R) :
    Mem.storeInt m addr 8 v.toInt =⋆ Word64At addr v ⋆ R :=
  Mem.storeInt_sep addr 8 (Int.toBytes 8 old.toInt) R m ⟨hmem, Int.toBytes_length 8 _⟩ v.toInt

theorem storeInt_bytes {m : DataMem} {addr v : BitVec 64} {bs : List UInt8}
    {R : DataMem → Prop} (hmem : m =⋆ Eq (bs.At addr) ⋆ R) (hlen : bs.length = 8) :
    Mem.storeInt m addr 8 v.toInt =⋆ Word64At addr v ⋆ R :=
  Mem.storeInt_sep addr 8 bs R m ⟨hmem, hlen⟩ v.toInt
