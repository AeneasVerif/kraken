module

public import KrakenSDM.Statement
import all Kraken.Mem

open Kraken.X64

/-!
# The hypotheses can be met

`SoundFor` and `CompleteFor` assume a spec state satisfying `Inv`, related to Kraken's state by
`Rel`, with the encoding `Placed` in code memory. If no such state existed the theorems would hold
vacuously. `witness` builds one for any Kraken state, and `witness_ok` proves it qualifies. The
differential test starts the spec from the same `witness`.
-/

@[expose] public section
namespace KrakenSDM

open Spec

def flagBits (f : StatusFlags) (df : Bool) : BitVec 64 :=
  BitVec.ofNat 64 (2 + f.cf.toNat + 4 * f.pf.toNat + 16 * f.af.toNat + 64 * f.zf.toNat +
    128 * f.sf.toNat + 1024 * df.toNat + 2048 * f.of.toNat)

def seg (desc : Nat) (stack code : Bool) : Segment :=
  { selector := Isa.bv 16 0, descriptor := Isa.bv 64 desc, descriptor_high := Isa.bv 64 0,
    descriptor_valid := true, is_stack := stack, is_code := code, is_64bit_mode_data_segment := false }

/-- A spec state for Kraken state `st` with `code` at its program counter: 64-bit user mode, paging
on, SSE and AVX-512 state enabled, the SHA, ADX, BMI1, BMI2 and LZCNT extensions present, alignment checking and address masking
off, `MXCSR` at its default. -/
def witness (st : MachineState) (code : List UInt8) : St :=
  { gpr := fun i => if h : i.val < 16 then st.data.regs.get64 (Reg64.all[i.val]'(by simp [Reg64.all]; omega)) else 0
    zmm := fun i => st.data.zmms.get512 (RegMm.all[i.val]'(by simp [RegMm.all]))
    k := fun _ => 0
    rflags := flagBits st.data.status st.data.df
    rip := st.pc.toBitVec
    cr0 := BitVec.ofNat 64 (2 ^ 31 + 1), cr3 := 0, cr4 := BitVec.ofNat 64 (2 ^ 5 + 2 ^ 9 + 2 ^ 18)
    efer := BitVec.ofNat 64 (2 ^ 8 + 2 ^ 10), xcr0 := 0xE7, cpl := 3
    cs := seg (2 ^ 44 + 2 ^ 43 + 2 ^ 47 + 2 ^ 53 + 2 ^ 41) false true
    ds := seg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    ss := seg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) true false
    es := seg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    fs := seg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    gs := seg (2 ^ 44 + 2 ^ 47 + 2 ^ 41) false false
    mem := st.data.dmem
    code := code.At st.pc.toBitVec
    nextIp := 0, branchTaken := false, defaultErrorCode := 0
    cpuidLa57 := false, cpuidLam := false, cpuidLass := false, dr7 := 0, cpuidApxF := false, flat4G := false, cpuidSha := true, cpuidAdx := true, cpuidBmi2 := true, cpuidBmi1 := true, cpuidLzcnt := true, mxcsr := 0x1F80 }

theorem flagBits_ok (f : StatusFlags) (df : Bool) :
    flagsOf (flagBits f df) = f ∧ (flagBits f df).getLsbD 10 = df ∧ (flagBits f df).getLsbD 18 = false := by
  obtain ⟨cf, pf, af, zf, sf, of⟩ := f
  cases cf <;> cases pf <;> cases af <;> cases zf <;> cases sf <;> cases of <;> cases df <;> decide

/-- The hypotheses of `SoundFor` and `CompleteFor` can be met: every Kraken state whose data memory
is low, with an encoding placed at its program counter in low memory, has a related spec state
satisfying the invariant. -/
theorem witness_ok (s : MachineData) (e : Enc) (p : Std.Rco Int64)
    (hlen : p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 e.bytes.length)
    (hlow : p.lower.toBitVec.toNat + e.bytes.length ≤ 2 ^ 47) (hmem : ∀ a, a ∈ s.dmem → Low a) :
    let st : MachineState := ⟨s, p.lower⟩
    Inv (witness st e.bytes) .all ∧ Rel st (witness st e.bytes) ∧ Placed e p (witness st e.bytes) := by
  intro st
  obtain ⟨hf, hdf, hac⟩ := flagBits_ok s.status s.df
  have h1 : (BitVec.ofNat 64 (2 ^ 8 + 2 ^ 10)).getLsbD 8 ∧ (BitVec.ofNat 64 (2 ^ 8 + 2 ^ 10)).getLsbD 10 := by
    decide
  have h2 : (BitVec.ofNat 64 (2 ^ 31 + 1)).getLsbD 31 ∧ (BitVec.ofNat 64 (2 ^ 31 + 1)).getLsbD 0 ∧
      (BitVec.ofNat 64 (2 ^ 5 + 2 ^ 9 + 2 ^ 18)).getLsbD 5 := by decide
  have h3 : Cs64 (seg (2 ^ 44 + 2 ^ 43 + 2 ^ 47 + 2 ^ 53 + 2 ^ 41) false true) := ⟨_, rfl, by decide⟩
  have h4 : (BitVec.ofNat 64 (2 ^ 5 + 2 ^ 9 + 2 ^ 18)).getLsbD 9 ∧ ¬(BitVec.ofNat 64 (2 ^ 31 + 1)).getLsbD 2 ∧
      ¬(BitVec.ofNat 64 (2 ^ 31 + 1)).getLsbD 3 := by decide
  have h5 : (BitVec.ofNat 64 (2 ^ 5 + 2 ^ 9 + 2 ^ 18)).getLsbD 18 ∧ (0xE7 : BitVec 64) &&& 0xE7 = 0xE7 := by
    decide
  have h6 : ¬(BitVec.ofNat 64 (2 ^ 5 + 2 ^ 9 + 2 ^ 18)).getLsbD 23 := by decide
  have hnac : ¬(flagBits s.status s.df).getLsbD 18 = true := by rw [hac]; decide
  have hinv : Inv (witness st e.bytes) .all :=
    { longMode := h1, paging := h2, cs64 := h3, user := rfl, dataSegs := ⟨rfl, rfl, rfl⟩,
      noAlignmentCheck := hnac, sse := h4, noBreakpoints := BitVec.zero_and, noCet := h6,
      avx512 := fun _ => h5, sha := fun _ => rfl, adx := fun _ => rfl, bmi2 := fun _ => rfl, bmi1 := fun _ => rfl, lzcnt := fun _ => rfl }
  refine ⟨hinv, ⟨?_, ?_, hf, hdf, rfl, rfl, hmem, rfl⟩, ⟨hlen, ?_, hlow⟩⟩
  · intro r; cases r <;> rfl
  · intro r; cases r <;> rfl
  · intro k hk
    have hk64 : k < 2 ^ 64 := by omega
    show (e.bytes.At st.pc.toBitVec).get? _ = _
    rw [Std.ExtHashMap.get?_eq_getElem?, get?_At _ _ _ (by omega)]
    have : (p.lower.toBitVec + BitVec.ofNat 64 k - p.lower.toBitVec).toNat = k := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    rw [this, List.getElem?_eq_getElem hk]

end KrakenSDM
