module

public import KrakenSDM.Proofs.Pop

open Kraken.X64

/-!
# `bswap`

Soundness and completeness of Kraken's `bswap r` (`0F C8+r`) at 32 and 64 bits, the widths the
encoder emits, for every register. The spec's `Byte_Reverse` loop and Kraken's concatenation of
bytes are the same value (`Byte_Reverse_32`, `Byte_Reverse_64`, bit by bit); at 32 bits both
zero the upper half of the register.

`regPost` and `regPost_rel` describe an instruction whose only effect is writing a register, and
are shared with `cmovcc`.
-/

@[expose] public section

namespace KrakenSDM.Spec


theorem forall_lt_succ' {p : Nat → Prop} {n : Nat} : (∀ m, m < n + 1 → p m) ↔ (∀ m, m < n → p m) ∧ p n :=
  ⟨fun h => ⟨fun m hm => h m (by omega), h n (by omega)⟩, fun ⟨h, hn⟩ m hm => by
    by_cases e : m = n
    · subst e; exact hn
    · exact h m (by omega)⟩

theorem forall_lt_zero' {p : Nat → Prop} : (∀ m, m < 0 → p m) ↔ True := ⟨fun _ => trivial, fun _ _ h => absurd h (by omega)⟩

/-- Kraken's 32-bit `bswap` value. -/
def kbswap32 (x : BitVec 32) : BitVec 32 :=
  (x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.drop 24).setWidth 32

def kbswap64 (x : BitVec 64) : BitVec 64 :=
  (x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
            ++ x.extractLsb' 32 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.drop 56).setWidth 64

theorem Byte_Reverse_32 (x : BitVec 32) : Byte_Reverse ⟨32, x⟩ 4 = ⟨32, kbswap32 x⟩ := by
  simp [Byte_Reverse, Isa.intRange, Isa.Zero, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [kbswap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.take, BitVec.drop,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  revert i
  simp only [forall_lt_succ', forall_lt_zero', true_and]
  simp

theorem Byte_Reverse_64 (x : BitVec 64) : Byte_Reverse ⟨64, x⟩ 8 = ⟨64, kbswap64 x⟩ := by
  simp [Byte_Reverse, Isa.intRange, Isa.Zero, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [kbswap64, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.take, BitVec.drop,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  revert i
  simp only [forall_lt_succ', forall_lt_zero', true_and]
  simp

/-- `Inv` survives any change to the registers, memory and instruction pointer. -/
theorem Inv_data (σ : St) (h : Inv σ) (g : Fin 32 → BitVec 64) (m : Mem 64) (ip nip : BitVec 64) (bt : Bool)
    (dec : BitVec 32) :
    Inv { σ with gpr := g, mem := m, rip := ip, nextIp := nip, branchTaken := bt, defaultErrorCode := dec } :=
  h.congr rfl rfl

/-- The state after Intel writes `v` to the low `w` bits of register `d` (zero-extending at 32
bits), ending at `nip`, with nothing else changed. -/
def regPost (w : Width) (d : Reg64) (v : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  let g := σ.gpr
  { σ with
    gpr := update g d.fin (wr w (g d.fin) v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem regPost_rel (w : Width) (hw : Wide w) (d : Reg64) (v : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (regPost w d v σ pc.toBitVec) ∧ Rel ⟨s.setReg (.low d w) v, pc⟩ (regPost w d v σ pc.toBitVec) := by
  refine ⟨Inv_data σ hinv _ _ _ _ _ _, ?_⟩
  refine { hrel with gpr := fun r => ?_, pc := rfl }
  simp only [regPost, MachineData.setReg, update_fin, Reg64s.set_low _ _ w hw, Reg64s.get64_set64, hrel.gpr]

/-- Kraken's `bswap` value at width `w` (32 or 64 bits). -/
def kbswap : (w : Width) → BitVec w.bits → BitVec w.bits
  | .W32, x => kbswap32 x
  | .W64, x => kbswap64 x
  | _, x => x

theorem interp_bswap [Labels] (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.bswap (.low d w))) st p).All post ↔
      post ⟨st.setReg (.low d w) (kbswap w (st.regs.get (.low d w))), p.upper⟩ := by
  rcases hw with rfl | rfl <;> rfl

/-- What `encode` gives for `bswap r`: 32 or 64 bits, `0F C8+r`. -/
theorem encode_bswap (w : Width) (d : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.bswap (.low d w))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = .BSWAP_GPRv ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.rexB = d.num / 8 ∧ e.fields.opcode = setLow [0x0F, 0xC8] d.num := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, bswapRows] at hr
  cases w <;> simp (config := {decide := true}) only [ite_false, ite_true, List.not_mem_nil, List.mem_cons,
    or_false] at hr
  all_goals
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofOpReg, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [setLow]
    try omega

/-- The register a `0F +r` opcode names. -/
theorem opcode_low2 (d : Reg64) (b : UInt8) :
    Sliceable.slice (Isa.bv 8 (((setLow [0x0F, b] d.num).getLast?.getD 0).toNat)) (0 : Int) (3 : Int) =
      Isa.bv 3 (d.num % 8) := by
  simp [setLow, Isa.bv, Sliceable.slice_mk]
  apply BitVec.eq_of_toNat_eq; simp

theorem Instr_BSWAP_run (w : Width) (hw : w = .W32 ∨ w = .W64) (σ : St) (x : BitVec w.bits) :
    (Instr_BSWAP (w.bits : Int) ⟨w.bits, x⟩).run σ = .ok (⟨w.bits, kbswap w x⟩, σ) := by
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [Instr_BSWAP, Width.bits, ite_false, run_bind, Isa.div,
      run_lift_ok, run_pure, Outcome.bind, ite_true, kbswap] <;>
    first | exact congrArg (fun r => Outcome.ok (r, σ)) (Byte_Reverse_32 x) |
      exact congrArg (fun r => Outcome.ok (r, σ)) (Byte_Reverse_64 x)

theorem BSWAP_run (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hop : e.fields.opcode = setLow [0x0F, 0xC8] d.num) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.BSWAP_GPRv (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d (kbswap w ((σ.gpr d.fin).setWidth w.bits)) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++
      Sliceable.slice (e.decode pc σ.ds).opcode (0 : Int) (3 : Int) = idx d := by
    simp only [Enc.decode, Enc.context, hop, hb, opcode_low2 d 0xC8, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.BSWAP_GPRv, hd, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_BSWAP_run w hw]
  rw [Write_GPR_run_w { σ with nextIp := _, branchTaken := false, defaultErrorCode := 0 } hlma hcs d w hw']
  simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP, run_RIP_write]
  rfl

/-- Kraken's `bswap` matches Intel's spec, at 32 and 64 bits (the widths the encoder emits), for
every register. -/
theorem bswap_matches (w : Width) (d : Reg64) : MatchesSDM (.regular .W64 w (.bswap (.low d w))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hf, ho, hlen, hb, hop⟩ := encode_bswap w d choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
  have hr := regPost_rel w hw' d (kbswap w (s₀.regs.get (.low d w))) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      .ok ((), regPost w d (kbswap w (s₀.regs.get (.low d w))) σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hx]; exact BSWAP_run w hw d σ hinv _ e hop hb ho
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_bswap w hw d s₀ p post⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), regPost w d (kbswap w (s₀.regs.get (.low d w))) σ p.upper.toBitVec)

theorem bswap_placeable (w : Width) (d : Reg64) : Placeable (.regular .W64 w (.bswap (.low d w))) :=
  placeable_of_noMem _ (bswapRows w (.low d w)) (fun _ => rfl) (by cases w <;> rows_noMem [bswapRows])

end KrakenSDM.Spec
