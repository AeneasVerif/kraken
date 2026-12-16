module

import Kraken.SeparationTactics
import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
public import Kraken.X64.Sep

open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Parser

public section

namespace Examples.X64.Movsd

/-- `movsd` between registers, to memory and back: the low 64 bits of `xmm0` reach `xmm2`. -/
def roundTrip : Program := ⸨prog|
  movsd %xmm0, %xmm1
  movsd %xmm1, (%rdi)
  movsd (%rdi), %xmm2⸩

theorem roundTrip_correct [WellFormedLayout roundTrip] (v : UInt64) (R : DataMem → Prop) :
    FragmentSpec roundTrip
      (fun s => s.dmem =⋆ Eq (v.At s.regs.rdi.toBitVec) ⋆ R)
      (fun s s' => (s'.zmms.get (.xmm .mm2)).take 64 = (s.zmms.get (.xmm .mm0)).take 64) := by
  intro s h_mem
  kprologue roundTrip with s
  have h_mem1 := Mem.storeInt_sep rdi.toBitVec 8 v.toBytes R mem ⟨h_mem, UInt64.toBytes_length _⟩
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      ecancel
  case h_len => exact UInt64.toBytes_length _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact h_mem1 _
  case h_len => exact Int.toBytes_length 8 _
  kstep
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp only [RegZmms.set512, RegZmms.get512, AvxReg.base, BitVec.ofNat_toNat,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.replaceLow, BitVec.drop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.append_eq, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb']
  simp [hi, show i < 128 by lia, show i < 512 by lia]

end Examples.X64.Movsd
