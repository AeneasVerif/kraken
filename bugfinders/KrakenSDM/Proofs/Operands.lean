module

public import KrakenSDM.Statement
public import KrakenSDM.Lemmas
public import KrakenSDM.Proofs.KrakenMem

open Kraken.X64

/-!
# Operands (layer L2): general-purpose registers

What the spec's `Read_GPR` and `Write_GPR` do in 64-bit mode, for the register index a form
builds from the REX and ModRM bits of an encoding of a Kraken register.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem BitVec.setWidth_one_ushiftRight {n} (x : BitVec n) (i : Nat) :
    (x >>> i).setWidth 1 = BitVec.ofBool (x.getLsbD i) := by
  ext j hj
  have : j = 0 := by omega
  subst this; simp

@[simp] theorem Logic.and_bool (a b : Bool) : Logic.and a b = (a && b) := rfl
@[simp] theorem Logic.or_bool (a b : Bool) : Logic.or a b = (a || b) := rfl
@[simp] theorem Logic.not_bool (a : Bool) : Logic.not a = !a := rfl

theorem bit_eq_one {n} (x : BitVec n) (i : Nat) :
    (Sliceable.slice (⟨n, x⟩ : Bits) (i : Int) 1 = Isa.bv 1 1) ↔ x.getLsbD i := by
  simp [Isa.bv, BitVec.setWidth_one_ushiftRight]
  cases x.getLsbD i <;> decide

theorem bit_eq_zero {n} (x : BitVec n) (i : Nat) :
    (Sliceable.slice (⟨n, x⟩ : Bits) (i : Int) 1 = Isa.bv 1 0) ↔ ¬x.getLsbD i := by
  simp [Isa.bv, BitVec.setWidth_one_ushiftRight]
  cases x.getLsbD i <;> decide

/-- `In_64Bit_Mode` holds under the invariant's long-mode and code-segment clauses. -/
theorem In64 (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) : In_64Bit_Mode.run σ = .ok (true, σ) := by
  obtain ⟨d, hd, h44, h43, h53, h54⟩ := hcs
  simp only [In_64Bit_Mode, Is_64Bit_Code_Segment, Is_Code_Segment, IA32_EFER, CS, 
    Segment_Descriptor.S, Segment_Descriptor.Code, Segment_Descriptor.L, Segment_Descriptor.D,
    IA32_EFER_Type.LMA, run_bind, run_get, run_pure, Outcome.bind, hd, IsaEq.eq_bits, Logic.and_bool]
  simp only [show ((10 : Int)) = ((10 : Nat) : Int) from rfl, show ((44 : Int)) = ((44 : Nat) : Int) from rfl,
    show ((43 : Int)) = ((43 : Nat) : Int) from rfl, show ((53 : Int)) = ((53 : Nat) : Int) from rfl,
    show ((54 : Int)) = ((54 : Nat) : Int) from rfl, bit_eq_one, bit_eq_zero, hlma, h44, h43, h53, h54]
  rfl

/-- The register index a form builds from REX and ModRM bits, for Kraken register `r`. -/
def idx (r : Reg64) : Bits := (Isa.bv 1 0 ++ Isa.bv 1 (r.num / 8)) ++ Isa.bv 3 (r.num % 8)

theorem idx_eq (r : Reg64) : idx r = ⟨5, BitVec.ofNat 5 r.num⟩ := by
  cases r <;> rfl

theorem Read_GPR_run (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg64) (N : Int) :
    (Read_GPR (idx r) N).run σ = .ok (Sliceable.slice (⟨64, σ.gpr r.fin⟩ : Bits) 0 N, σ) := by
  have h64 := In64 σ hlma hcs
  rw [idx_eq]
  cases r <;>
  simp only [Read_GPR, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj, Reg64.num, Reg64.fin] <;>
  simp (config := {decide := true}) [RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI,
    R8, R9, R10, R11, R12, R13, R14, R15, gprRead] <;> rfl

theorem Write_GPR_run (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg64) (v : BitVec 64) :
    (Write_GPR (idx r) ⟨64, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr r.fin v }) := by
  have h64 := In64 σ hlma hcs
  rw [idx_eq]
  cases r <;>
  simp only [Write_GPR, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj, Reg64.num, Reg64.fin] <;>
  simp (config := {decide := true}) [RAX_write, RCX_write, RDX_write, RBX_write, RSP_write, RBP_write, RSI_write, RDI_write,
    R8_write, R9_write, R10_write, R11_write, R12_write, R13_write, R14_write, R15_write, gprWrite,
    RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, gprRead, Merge_GPR]


/-- The index as a form spells it. -/
theorem idx_bits (r : Reg64) : (Isa.bv 1 0 ++ Isa.bv 1 (r.num / 8)) ++ Isa.bv 3 (r.num % 8) = idx r := rfl

@[simp] theorem slice_full64 (x : BitVec 64) : Sliceable.slice (⟨64, x⟩ : Bits) 0 64 = ⟨64, x⟩ := by
  simp [Sliceable.slice_mk]

-- Narrower widths

/-- Widths `add` and friends use with a register, other than 8 bits. -/
def Wide : Width → Prop | .W16 | .W32 | .W64 => True | .W8 => False

/-- The 64-bit register after Kraken writes `v` to its low `w` bits. -/
def wr (w : Width) (old : BitVec 64) (v : BitVec w.bits) : BitVec 64 :=
  match w with
  | .W64 => v
  | .W32 => v.zeroExtend 64
  | .W16 => old.replaceLow v
  | .W8 => old.replaceLow v

theorem Reg64s.set_low (regs : Reg64s) (r : Reg64) (w : Width) (hw : Wide w) (v : BitVec w.bits) :
    regs.set (.low r w) v = regs.set64 r (wr w (regs.get64 r) v) := by
  cases w <;> first | exact absurd hw id | rfl

theorem Reg64s.get_low (regs : Reg64s) (r : Reg64) (w : Width) :
    regs.get (.low r w) = (regs.get64 r).setWidth w.bits := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  ext i hi; simp

theorem replaceLow16 (x : BitVec 64) (v : BitVec 16) :
    x &&& 18446744073709486080#64 ||| BitVec.setWidth 64 v = x.replaceLow v := by
  have hm : (18446744073709486080#64) = ~~~(BitVec.setWidth 64 (BitVec.allOnes 16)) := by decide
  rw [hm]
  simp only [BitVec.replaceLow, BitVec.drop]
  ext i hi
  rw [BitVec.getElem_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getElem_not,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes]
  by_cases h : i < 16
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v i (by omega)]
    rw [show 16 + (i - 16) = i by omega]; simp [BitVec.getLsbD_eq_getElem hi]; omega

@[simp] theorem Bits.as_zext32 (v : BitVec 32) :
    Bits.as 64 (Isa.Zero_Extend ⟨32, v⟩ 64) = .ok (v.zeroExtend 64) := by
  simp [Isa.Zero_Extend]

theorem Write_GPR_run_w16 (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg64)
    (v : BitVec Width.W16.bits) :
    (Write_GPR (idx r) ⟨Width.W16.bits, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr r.fin (wr .W16 (σ.gpr r.fin) v) }) := by
  have h64 := In64 σ hlma hcs
  rw [idx_eq]
  cases r <;>
  simp only [Write_GPR, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj, Reg64.num, Reg64.fin] <;>
  simp (config := {decide := true}) [RAX_write, RCX_write, RDX_write, RBX_write, RSP_write, RBP_write, RSI_write, RDI_write,
    R8_write, R9_write, R10_write, R11_write, R12_write, R13_write, R14_write, R15_write, gprWrite,
    RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, gprRead, Merge_GPR, wr, replaceLow16]

theorem Write_GPR_run_w32 (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg64)
    (v : BitVec Width.W32.bits) :
    (Write_GPR (idx r) ⟨Width.W32.bits, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr r.fin (wr .W32 (σ.gpr r.fin) v) }) := by
  have h64 := In64 σ hlma hcs
  rw [idx_eq]
  cases r <;>
  simp only [Write_GPR, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj, Reg64.num, Reg64.fin] <;>
  simp (config := {decide := true}) [RAX_write, RCX_write, RDX_write, RBX_write, RSP_write, RBP_write, RSI_write, RDI_write,
    R8_write, R9_write, R10_write, R11_write, R12_write, R13_write, R14_write, R15_write, gprWrite,
    RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, gprRead, Merge_GPR, wr, Bits.as_zext32]

theorem Write_GPR_run_w64 (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg64)
    (v : BitVec Width.W64.bits) :
    (Write_GPR (idx r) ⟨Width.W64.bits, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr r.fin (wr .W64 (σ.gpr r.fin) v) }) := by
  have h64 := In64 σ hlma hcs
  rw [idx_eq]
  cases r <;>
  simp only [Write_GPR, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, Isa.bv, Bits.mk_inj, Reg64.num, Reg64.fin] <;>
  simp (config := {decide := true}) [RAX_write, RCX_write, RDX_write, RBX_write, RSP_write, RBP_write, RSI_write, RDI_write,
    R8_write, R9_write, R10_write, R11_write, R12_write, R13_write, R14_write, R15_write, gprWrite,
    RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, gprRead, Merge_GPR, wr]

theorem Write_GPR_run_w (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg64) (w : Width) (hw : Wide w)
    (v : BitVec w.bits) :
    (Write_GPR (idx r) ⟨w.bits, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr r.fin (wr w (σ.gpr r.fin) v) }) := by
  cases w
  · exact absurd hw id
  · exact Write_GPR_run_w16 σ hlma hcs r v
  · exact Write_GPR_run_w32 σ hlma hcs r v
  · exact Write_GPR_run_w64 σ hlma hcs r v

theorem Wide.le (w : Width) (hw : Wide w) : 8 ≤ w.bits := by cases w <;> simp_all [Wide]

theorem slice_low (x : BitVec 64) (n : Nat) :
    Sliceable.slice (⟨64, x⟩ : Bits) 0 (n : Int) = ⟨n, x.setWidth n⟩ := by
  simp [Sliceable.slice_mk]

end KrakenSDM.Spec
