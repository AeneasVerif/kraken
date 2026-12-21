module

public import KrakenSDM.Proofs.Flag
public import KrakenSDM.Proofs.Shift
public import KrakenSDM.Proofs.BitCount
public import KrakenSDM.Proofs.SseImm
import all Kraken.Mem

/-!
# `btc`

Soundness and completeness of Kraken's `btc` (`0F BB /r`, `0F BA /7 ib`) at 16, 32 and 64 bits,
of a register or of every memory operand in scope, at either address size, with a register or an
immediate bit offset. A memory bit offset has no encoding.

- Both sides toggle bit `k` and set CF to its old value, keep ZF and leave OF, SF, AF and PF
  undefined, which range over `StatusFlags` on both sides (`DetStepAll`, `MemStepAll`).
- With a register operand or an immediate, `k` is the offset modulo the width. The spec
  sign-extends the immediate byte and Kraken truncates the immediate to the width; the two agree in
  the low bits, which is all `k` reads (`btc_imm_idx`).
- With a memory operand and a register offset (bit-string addressing), the spec adds the offset's
  word index, `Bits_Align_Down` of its arithmetic shift right by 3, to the effective address
  (`Calculate_Bit_Offset`); that is the floor division Kraken computes (`btc_bitoff`), and both
  truncate the sum to the address size (`btc_mr_addr`, `btcAddr`).
-/

@[expose] public section

namespace KrakenSDM.Spec


theorem btc_flags (r : BitVec 64) (c p af s o : Bool) :
    setFlag 2 p (setFlag 4 af (setFlag 7 s (setFlag 11 o (setFlag 0 c r)))) =
      setStatus r c p af (r.getLsbD 6) s o := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [setStatus, setFlag_getLsbD _ _ _ _ (by decide : (0:Nat) < 64), setFlag_getLsbD _ _ _ _ (by decide : (2:Nat) < 64),
    setFlag_getLsbD _ _ _ _ (by decide : (4:Nat) < 64), setFlag_getLsbD _ _ _ _ (by decide : (6:Nat) < 64),
    setFlag_getLsbD _ _ _ _ (by decide : (7:Nat) < 64), setFlag_getLsbD _ _ _ _ (by decide : (11:Nat) < 64)]
  by_cases h0 : k = 0 <;> by_cases h2 : k = 2 <;> by_cases h4 : k = 4 <;> by_cases h6 : k = 6 <;>
    by_cases h7 : k = 7 <;> by_cases h11 : k = 11 <;> simp_all

theorem btc_toggle {n : Nat} (a : BitVec n) (k : Nat) (hk : k < n) :
    (a &&& ~~~((BitVec.allOnes 1).setWidth n <<< k)) |||
      ((BitVec.setWidth 1 (~~~(BitVec.ofBool (a.getLsbD k)))).setWidth n <<< k) =
      a ^^^ (BitVec.ofNat n 1 <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofBool,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hn : 0 < n := by omega
  by_cases h : i = k
  · subst h; simp [hn]
  · by_cases h' : i < k
    · simp [h']
    · have h1 : Nat.testBit 1 (i - k) = false := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - k ≠ 0)
        rw [hj, Nat.testBit_succ]; simp
      have h2 : i - k ≠ 0 := by omega
      simp [h', h1, h2]

theorem Instr_BTC_run (n : Nat) (hn : 0 < n) (a b : BitVec n) (σ : St) :
    (Instr_BTC n ⟨n, a⟩ ⟨n, b⟩).run σ =
      .choose 1 fun o => .choose 1 fun s => .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, a ^^^ (BitVec.ofNat n 1 <<< (b.toNat % n))⟩, { σ with
          rflags := setStatus σ.rflags (a.getLsbD (b.toNat % n)) (p.getLsbD 0) (af.getLsbD 0) (σ.rflags.getLsbD 6)
            (s.getLsbD 0) (o.getLsbD 0) }) := by
  simp [-Isa.setSlice_mk, Instr_BTC, Isa.mod, Isa.Unsigned, hn,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  have hk : ((b.toNat : Int) % (n : Int)) = ((b.toNat % n : Nat) : Int) := by omega
  have hlt : b.toNat % n < n := Nat.mod_lt _ hn
  rw [hk]
  have hsl : ∀ (r : BitVec 64) (i : Nat) (x : BitVec 1), Isa.setSlice (⟨64, r⟩ : Bits) ((i : Nat) : Int) 1 ⟨1, x⟩ =
      ⟨64, setFlag i (x.getLsbD 0) r⟩ := setSlice_bit
  simp only [Int.toNat_natCast, BitVec.setWidth_one_ushiftRight]
  simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
    show (7 : Int) = ((7 : Nat) : Int) from rfl, show (4 : Int) = ((4 : Nat) : Int) from rfl,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, hsl, run_RFLAGS_write, Outcome.bind]
  have hnot : Logic.not (⟨1, BitVec.ofBool (a.getLsbD (b.toNat % n))⟩ : Bits) =
      ⟨1, ~~~(BitVec.ofBool (a.getLsbD (b.toNat % n)))⟩ := rfl
  rw [hnot, Isa.setSlice_mk]
  have hb0 : ∀ c : Bool, (BitVec.ofBool c).getLsbD 0 = c := by decide
  simp only [Int.toNat_natCast, Int.toNat_one, btc_flags, hb0]
  rw [btc_toggle a _ hlt]
  simp

theorem btc_sx (n : Nat) (hn : 4 ≤ n) (hn64 : n ≤ 64) (b : BitVec n) :
    BitVec.signExtend 64 ((b >>> 3).setWidth (n - 3)) = (BitVec.signExtend 64 b).sshiftRight 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last, hi, decide_true, Bool.true_and,
    show ¬ 64 ≤ i by omega, decide_false, Bool.not_false]
  have e1 : 3 + (n - 3 - 1) = n - 1 := by omega
  rcases (by omega : i < n - 3 ∨ (n - 3 ≤ i ∧ 3 + i < 64) ∨ 64 ≤ 3 + i) with h | ⟨h1, h2⟩ | h
  · simp [h, show 3 + i < 64 by omega, show 3 + i < n by omega]
  · simp [show ¬ i < n - 3 by omega, h2, show ¬ 3 + i < n by omega, show n - 3 - 1 < n - 3 by omega, e1,
      show n - 1 < n by omega]
  · simp [show ¬ i < n - 3 by omega, show ¬ 3 + i < 64 by omega, show n - 3 - 1 < n - 3 by omega, e1,
      show n - 1 < n by omega]
    by_cases h6 : 64 - 1 < n
    · have : n = 64 := by omega
      subst this; simp
    · simp [h6]

theorem align_down (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1)) = (x.sshiftRight k) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp [h]
  · simp [h, show k + (i - k) = i by omega, hi, show ¬ 64 ≤ i - k by omega]

/-- Kraken's status flags after `btc` with the chosen values `f` of the undefined ones: CF is the
old bit, ZF is kept. -/
def btcFl (f : StatusFlags) (c : Bool) (s : StatusFlags) : StatusFlags := { f with cf := c, zf := s.zf }

/-- Kraken's state after `btc` of bit `k` of register `d`, whose value is `a`. -/
def btcRK (w : Width) (d : Reg64) (a : BitVec w.bits) (k : Nat) (s : MachineData) (pc : Int64) (f : StatusFlags) :
    MachineState :=
  ⟨{ s.setReg (.low d w) (a ^^^ (BitVec.ofNat w.bits 1 <<< k)) with status := btcFl f (a.getLsbD k) s.status }, pc⟩

/-- Kraken's state after `btc` of bit `k` of the memory at `A`, whose value is `a`. -/
def btcMK (w : Width) (A : BitVec 64) (a : BitVec w.bits) (k : Nat) (s : MachineData) (pc : Int64) (f : StatusFlags) :
    MachineState :=
  ⟨{ s with
      dmem := Mem.storeInt s.dmem A w.bytes (a ^^^ (BitVec.ofNat w.bits 1 <<< k)).toInt
      status := btcFl f (a.getLsbD k) s.status }, pc⟩

/-- Kraken's bit index (`b.toNat % w.bits`) is the spec's floored remainder of the signed offset. -/
theorem bitIdx_eq (w : Width) (b : BitVec w.bits) : b.toNat % w.bits = (b.toInt.fmod w.bits).toNat := by
  have hd : (w.bits : Int) ∣ 2 ^ w.bits := by
    cases w <;> decide
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega), ← Int.emod_emod_of_dvd _ hd, BitVec.toInt_emod_two_pow]
  omega

/-- Kraken's word offset (`b.toInt / w.bits`, Euclidean) is the floored quotient. -/
theorem wordIdx_eq (w : Width) (b : Int) : b / (w.bits : Int) = b.fdiv w.bits :=
  (Int.fdiv_eq_ediv_of_nonneg _ (by omega)).symm

theorem interp_btc_rr [Labels] (w : Width) (d r : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.btc (.reg (.low d w)) (.regOrMem (.reg (.low r w))))) st p).All post ↔
      ∀ f, post (btcRK w d (st.regs.get (.low d w)) ((st.regs.get (.low r w)).toNat % w.bits) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.bitTest, Operand.interp, RegOrMem.interp, MachineData.set,
    Kraken.Effects.All]
  rfl

theorem interp_btc_ri [Labels] (w : Width) (d : Reg64) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.btc (.reg (.low d w)) (.imm c))) st p).All post ↔
      ∀ f, post (btcRK w d (st.regs.get (.low d w)) ((v.toBitVec.setWidth w.bits).toNat % w.bits) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.bitTest, Operand.interp, RegOrMem.interp, MachineData.set,
    Kraken.Effects.All, hv, BitVec.truncate_eq_setWidth]
  rfl

theorem interp_btc_mi [Labels] (aw w : Width) (m : AddrExpr) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.btc (.mem m) (.imm c))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f, post (btcMK w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits i)
        ((v.toBitVec.setWidth w.bits).toNat % w.bits) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.bitTest, Operand.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.store, Kraken.Effects.All, hv, BitVec.truncate_eq_setWidth]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    rfl

/-- The address Kraken's `btc m, r` toggles a bit at: the operand's address `addr` plus the offset's
signed word index, at address size `aw`. -/
def btcAddr (aw w : Width) (addr : BitVec 64) (b : BitVec w.bits) : BitVec 64 :=
  (addr.setWidth aw.bits + BitVec.ofInt aw.bits (b.toInt.fdiv w.bits * w.bytes)).setWidth 64

theorem interp_btc_mr [Labels] (aw w : Width) (m : AddrExpr) (r : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.btc (.mem m) (.regOrMem (.reg (.low r w))))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (btcAddr aw w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp)
        (st.regs.get (.low r w))) w.bytes = some i ∧
      ∀ f, post (btcMK w (btcAddr aw w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.regs.get (.low r w)))
        (BitVec.ofInt w.bits i) (((st.regs.get (.low r w)).toInt.fmod w.bits).toNat) st p.upper f) := by
  have ha : ∀ X : BitVec aw.bits, btcAddr aw w (X.setWidth 64) (st.regs.get (.low r w)) =
      (X + BitVec.ofInt aw.bits ((st.regs.get (.low r w)).toInt.fdiv w.bits * w.bytes)).zeroExtend 64 := by
    intro X
    have hle : aw.bits ≤ 64 := by cases aw <;> decide
    simp only [btcAddr, BitVec.zeroExtend_eq_setWidth]
    congr 2
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth, hi]; omega
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.bitTest, Operand.interp, RegOrMem.interp, MachineData.load,
    MachineData.store, Kraken.Effects.All]
  simp only [interp_addrA hd, memAddrA, wordIdx_eq, bitIdx_eq, ha]
  rw [Kraken.Effects.All_require_read_access]
  cases h : Mem.loadInt st.dmem ((((memAddr st.regs.get64 p.upper.toBitVec m dp).setWidth aw.bits) +
      BitVec.ofInt aw.bits ((st.regs.get (.low r w)).toInt.fdiv w.bits * w.bytes)).zeroExtend 64) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    rfl

/-- The spec's `btc` once the operands are read, from `Next_IP` on, for a register destination. -/
def btcRTail (w : Width) (d : Reg64) (nip : BitVec 64) (a b : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_BTC (w.bits : Int) a b
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `btc` of bit `k` of register `d`, whose value is `a`. -/
def btcRS (w : Width) (d : Reg64) (a : BitVec w.bits) (k : Nat) (σ : St) (nip : BitVec 64) (f : StatusFlags) : St :=
  { regPost w d (a ^^^ (BitVec.ofNat w.bits 1 <<< k)) σ nip with
    rflags := setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags)) }

theorem btcRTail_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (a b : BitVec w.bits) :
    ((btcRTail w d nip ⟨w.bits, a⟩ ⟨w.bits, b⟩).run (resetStep σ)).PicksAll
      (fun f => ((), btcRS w d a (b.toNat % w.bits) σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw v
  refine PicksAll.congr ?_ (picks4 _ (a.getLsbD (b.toNat % w.bits)) (σ.rflags.getLsbD 6) (fun f => rfl))
  simp only [btcRTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_BTC_run w.bits (Wide.pos hw),
    Outcome.bind_choose]
  simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP, run_RIP_write]
  rfl

theorem btcR_rel (w : Width) (hw : Wide w) (d : Reg64) (a : BitVec w.bits) (k : Nat) (s : MachineData) (σ : St)
    (pc pc' : Int64) (f : StatusFlags) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (btcRS w d a k σ pc.toBitVec f) ∧ (btcRS w d a k σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (btcRK w d a k s pc f) (btcRS w d a k σ pc.toBitVec f) := by
  have h2 := regPost_rel w hw d (a ^^^ (BitVec.ofNat w.bits 1 <<< k)) s σ pc pc' hinv hrel
  have hac : (setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))).getLsbD 18 = σ.rflags.getLsbD 18 := by
    simp only [setFlags, setStatus_ac]
  have hfl : flagsOf (setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))) = btcFl f (a.getLsbD k) s.status := by
    simp only [setFlags, flagsOf_setStatus, hrel.flags]
  have hdf : (setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))).getLsbD 10 = σ.rflags.getLsbD 10 := by
    simp only [setFlags, setStatus_df]
  exact ⟨h2.1.congr rfl hac, rfl, { h2.2 with flags := hfl, df := hdf.trans hrel.df }⟩

theorem encode_btc_rr (w : Width) (d s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.btc (.reg (.low d w)) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    Wide w ∧ e.form = .BTC_GPRv_GPRv ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_btc] at hr
  cases w <;> simp (config := {decide := true}) only [btcRows, isMem, ite_true, ite_false, List.not_mem_nil,
    List.mem_singleton, Bool.false_eq_true] at hr
  all_goals
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, Fields.pre,
      List.foldlM] at hm
    subst hm
    simp (config := {decide := true})
    all_goals first | trivial | exact ⟨trivial, by omega⟩ | omega

theorem BTC_RR_run (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, s.num % 8, d.num % 8)) (hR : e.fields.rexR = s.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.BTC_GPRv_GPRv (e.decode pc σ.ds))).run σ =
      (btcRTail w d (pc + BitVec.ofNat 64 e.ipOffset) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.BTC_GPRv_GPRv, hdr, hsr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]; simp only [Outcome.bind]; rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, btcRTail,
    run_bind, Outcome.bind_assoc, resetStep_gpr]

theorem btc_rr_matches (w : Width) (d r : Reg64) :
    MatchesSDM (.regular .W64 w (.btc (.reg (.low d w)) (.regOrMem (.reg (.low r w))))) := by
  refine matches_of_stepAll StatusFlags _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hf, ho, hlen, hrm, hR, hB⟩ := encode_btc_rr w d r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : ∀ q : Reg64, (σ.gpr q.fin).setWidth w.bits = s₀.regs.get (.low q w) := fun q => by
    rw [Reg64s.get_low, hrel.gpr]
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      (btcRTail w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low d w)⟩ ⟨w.bits, s₀.regs.get (.low r w)⟩).run
        (resetStep σ) := by
    simp only [Sdm.runAt, hf, ← hu, ← hx, FormName.run_BTC_GPRv_GPRv]
    exact BTC_RR_run w d r σ hinv _ e hrm hR hB ho
  refine ⟨fun f => btcRS w d (s₀.regs.get (.low d w)) ((s₀.regs.get (.low r w)).toNat % w.bits) σ p.upper.toBitVec f,
    fun f => btcRK w d (s₀.regs.get (.low d w)) ((s₀.regs.get (.low r w)).toNat % w.bits) s₀ p.upper f, ?_,
    fun f => ?_, interp_btc_rr w d r s₀ p⟩
  · rw [hrun]; exact btcRTail_run w hw d σ hinv _ _ _
  · exact btcR_rel w hw d _ _ s₀ σ p.upper _ f hinv hrel

theorem mod_pow_of_low {W : Nat} (n k : Nat) (hn : n = 2 ^ k) (x y : BitVec W)
    (h : ∀ i < k, x.getLsbD i = y.getLsbD i) : x.toNat % n = y.toNat % n := by
  subst hn
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
  by_cases hi : i < k
  · simp [hi, h i hi]
  · simp [hi]

/-- The spec's bit index for `btc r/m, imm8`, the byte sign-extended to the width, is Kraken's, the
immediate truncated to the width: they agree in the low bits, which is all the index takes. -/
theorem btc_imm_idx (w : Width) (hw : Wide w) (v : BitVec 64) :
    ((v.take 8).signExtend w.bits).toNat % w.bits = (v.setWidth w.bits).toNat % w.bits := by
  cases w <;> try exact absurd hw id
  · exact mod_pow_of_low _ 4 rfl _ _ fun i hi => by
      simp only [BitVec.take, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      simp [show i < 8 by omega, show i < 16 by omega]
  · exact mod_pow_of_low _ 5 rfl _ _ fun i hi => by
      simp only [BitVec.take, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      simp [show i < 8 by omega, show i < 32 by omega]
  · exact mod_pow_of_low _ 6 rfl _ _ fun i hi => by
      simp only [BitVec.take, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      simp [show i < 8 by omega, show i < 64 by omega]

theorem encode_btc_ri (w : Width) (d : Reg64) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.btc (.reg (.low d w)) (.imm c))) choice val = some e) :
    Wide w ∧ ∃ v, val c = v ∧ e.form = .BTC_GPRv_IMMb ∧ e.operandSize = w.bits ∧
      e.fields.modrm = some (3, 7, d.num % 8) ∧ e.fields.rexB = d.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_btc] at hr
  generalize hv : val c = v
  simp only [btcRows, hv, isMem] at hr
  split at hr
  · simp at hr
  split at hr
  · rename_i h8 hrange
    have hw : Wide w := by cases w <;> first | trivial | simp at h8
    simp only [List.mem_singleton, Bool.false_eq_true, ite_false] at hr
    subst hr
    refine ⟨hw, v, rfl, ?_⟩
    cases w <;> try exact absurd hw id
    all_goals
      simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, Fields.pre,
        List.foldlM] at hm
      subst hm
      simp (config := {decide := true}) [leBytes]
      all_goals (repeat' split) <;> simp
  · simp at hr

theorem BTC_RI_run (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, 7, d.num % 8)) (hB : e.fields.rexB = d.num / 8)
    (ho : e.operandSize = w.bits) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.BTC_GPRv_IMMb (e.decode pc σ.ds))).run σ =
      (btcRTail w d (pc + BitVec.ofNat 64 e.ipOffset + 1#64) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩
        ⟨w.bits, x.signExtend w.bits⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  simp only [step, Form.BTC_GPRv_IMMb, hsr, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hfetch, slice_low, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, btcRTail,
    run_bind, Outcome.bind_assoc, resetStep_gpr, hip]
  rfl

theorem btc_ri_matches (w : Width) (d : Reg64) (c : ConstExpr) :
    MatchesSDM (.regular .W64 w (.btc (.reg (.low d w)) (.imm c))) := by
  refine matches_of_stepAll StatusFlags _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, v, hv, hf, ho, hrm, hB, hd, h15, hle⟩ := encode_btc_ri w d c choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
  have hx : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr]
  have hrun := BTC_RI_run w d σ hinv _ e hrm hB ho _ hfe
  rw [imm8_take, ← hup, hx] at hrun
  refine ⟨fun f => btcRS w d (s₀.regs.get (.low d w)) ((v.toBitVec.setWidth w.bits).toNat % w.bits) σ
      p.upper.toBitVec f,
    fun f => btcRK w d (s₀.regs.get (.low d w)) ((v.toBitVec.setWidth w.bits).toNat % w.bits) s₀ p.upper f, ?_,
    fun f => ?_, interp_btc_ri w d c s₀ p hv⟩
  · simp only [Sdm.runAt, hf, FormName.run_BTC_GPRv_IMMb, hrun, ← btc_imm_idx w hw]
    exact btcRTail_run w hw d σ hinv _ _ _
  · exact btcR_rel w hw d _ _ s₀ σ p.upper _ f hinv hrel

theorem shl_sshr (y : BitVec 64) (m k : Nat) :
    (y.sshiftRight m) <<< k = BitVec.ofInt 64 (y.toInt.fdiv (2 ^ m) * 2 ^ k) := by
  have h0 : (0 : Int) ≤ 2 ^ m := Int.pow_nonneg (by decide)
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, Int.fdiv_eq_ediv]
  simp only [h0, true_or, ite_true, Int.sub_zero]
  congr 1
  · rw [← BitVec.ofInt_toInt (x := y.sshiftRight m), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp
  · rw [BitVec.twoPow_eq, show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by simp, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.one_shiftLeft]

theorem bitoff_core (n k : Nat) (hn : n = 8 * 2 ^ k) (h4 : 4 ≤ n) (h64 : n ≤ 64) (b : BitVec n) :
    BitVec.signExtend 64 ((b >>> 3).setWidth (n - 3)) &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1)) =
      BitVec.ofInt 64 (b.toInt.fdiv n * 2 ^ k) := by
  have hk : k < 64 := by
    rcases Nat.lt_or_ge k 64 with h | h
    · exact h
    · have : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
      omega
  rw [btc_sx n h4 h64, align_down _ k hk, ← BitVec.sshiftRight_add, shl_sshr,
    BitVec.toInt_signExtend_of_le h64]
  congr 3
  rw [hn]; push_cast; rw [Int.pow_add]; rfl

theorem Calculate_Bit_Offset_run (n : Nat) (h4 : 4 ≤ n) (b : BitVec n) (τ : St) :
    (Calculate_Bit_Offset ⟨n, b⟩).run τ =
      .ok (⟨64, BitVec.signExtend 64 ((b >>> 3).setWidth (n - 3)) &&& ~~~(BitVec.ofNat 64 (n / 8 - 1))⟩, τ) := by
  have h1 : ((n : Int) - 1 - 3 + 1).toNat = n - 3 := by omega
  have h2 : 0 ≤ (n : Int) ∧ (0 : Int) < 8 := by omega
  have h3 : ((n : Int) / 8).toNat = n / 8 := by omega
  simp only [Calculate_Bit_Offset, Isa.div, Isa.Bits_Align_Down, Isa.Sign_Extend, Sliceable.slice_mk, h2,
    checked_eq, and_self, ite_true]
  rw [h1]
  show Outcome.ok (_, τ) = _
  rw [h3]; rfl

theorem bits_add64 (a b : BitVec 64) : (⟨64, a⟩ : Bits) + (⟨64, b⟩ : Bits) = ⟨64, a + b⟩ := by
  show Bits.same _ _ _ _ = _
  simp [Bits.same]

theorem bits64_inj {a b : BitVec 64} (h : (⟨64, a⟩ : Bits) = ⟨64, b⟩) : a = b := by
  cases h; rfl

theorem handle_add (aw : Width) (rr : Bool) (ea off u addr : BitVec 64)
    (hH : Handle_RIP_Relative_Address aw.bits rr ⟨64, ea⟩ ⟨64, u⟩ = ⟨64, addr⟩) :
    Handle_RIP_Relative_Address aw.bits rr ((⟨64, ea⟩ : Bits) + (⟨64, off⟩ : Bits)) ⟨64, u⟩ =
      ⟨64, (addr.setWidth aw.bits + off.setWidth aw.bits).setWidth 64⟩ := by
  have hle : aw.bits ≤ 64 := by cases aw <;> decide
  have hA : ∀ x : BitVec 64, Handle_RIP_Relative_Address aw.bits false ⟨64, x⟩ ⟨64, u⟩ =
      ⟨64, (x.setWidth aw.bits).setWidth 64⟩ := fun x => by
    rfl
  have hB : ∀ x : BitVec 64, Handle_RIP_Relative_Address aw.bits true ⟨64, x⟩ ⟨64, u⟩ =
      ⟨64, ((x + u).setWidth aw.bits).setWidth 64⟩ := fun x => by
    rfl
  rw [bits_add64]
  cases rr
  · rw [hA] at hH ⊢
    have := bits64_inj hH
    rw [← this, BitVec.setWidth_add _ _ hle, BitVec.setWidth_setWidth_of_le _ hle]
    simp only [BitVec.setWidth_setWidth_of_le _ (Nat.le_refl _)]
  · rw [hB] at hH ⊢
    have := bits64_inj hH
    rw [← this, BitVec.setWidth_add _ _ hle, BitVec.setWidth_add _ _ hle, BitVec.setWidth_setWidth_of_le _ hle,
      BitVec.setWidth_add _ _ hle]
    simp only [BitVec.setWidth_eq]
    congr 2; ac_rfl

theorem setWidth_ofInt' (n m : Nat) (h : n ≤ m) (z : Int) :
    (BitVec.ofInt m z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hp : (0 : Int) < ((2 ^ m : Nat) : Int) := by have := Nat.two_pow_pos m; omega
  have hd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ m : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  have h0 := Int.emod_nonneg z (Int.ne_of_gt hp)
  rw [← Int.emod_emod_of_dvd z hd]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hk, ← Int.natCast_emod, Int.toNat_natCast, Int.toNat_natCast]

theorem btc_bitoff (w : Width) (hw : Wide w) (b : BitVec w.bits) (τ : St) :
    (Calculate_Bit_Offset ⟨w.bits, b⟩).run τ =
      .ok (⟨64, BitVec.ofInt 64 (b.toInt.fdiv w.bits * w.bytes)⟩, τ) := by
  cases w <;> try exact absurd hw id
  · rw [Calculate_Bit_Offset_run _ (by decide)]; exact congrArg _ (congrArg (·, τ) (congrArg _
      (bitoff_core 16 1 rfl (by decide) (by decide) b)))
  · rw [Calculate_Bit_Offset_run _ (by decide)]; exact congrArg _ (congrArg (·, τ) (congrArg _
      (bitoff_core 32 2 rfl (by decide) (by decide) b)))
  · rw [Calculate_Bit_Offset_run _ (by decide)]; exact congrArg _ (congrArg (·, τ) (congrArg _
      (bitoff_core 64 3 rfl (by decide) (by decide) b)))

theorem btc_fmod (w : Width) (hw : Wide w) (b : BitVec w.bits) :
    (b.toInt.fmod w.bits).toNat = b.toNat % w.bits := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega), BitVec.toInt_eq_toNat_cond]
  have hb := b.isLt
  cases w <;> try exact absurd hw id
  all_goals
    simp only [Width.bits] at hb ⊢
    split <;> omega

/-- The spec's `btc` into memory once the operand has been read, from `Next_IP` on. -/
def btcMTail (w : Width) (seg : Segment) (addr nip : BitVec 64) (b a : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_BTC (w.bits : Int) a b
  Logical_Mem_Write seg ⟨64, addr⟩ r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `btc` of bit `k` of the memory at `addr`, whose value is `a`. -/
def btcMS (w : Width) (addr : BitVec 64) (a : BitVec w.bits) (k : Nat) (σ : St) (nip : BitVec 64) (f : StatusFlags) :
    St :=
  { σ with
    mem := σ.mem.storeBytes addr (wbytes w.bytes (a ^^^ (BitVec.ofNat w.bits 1 <<< k)))
    rflags := setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem btcMTail_run (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg) (addr nip : BitVec 64) (b : BitVec w.bits)
    (i : Int) (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((btcMTail w seg addr nip ⟨w.bits, b⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).PicksAll
      fun f => ((), btcMS w addr (BitVec.ofInt w.bits i) (b.toNat % w.bits) σ nip f) := by
  intro P
  have hσ := Inv_resetStep σ h
  refine Iff.trans ?_ (picks4 (fun f => ((), btcMS w addr (BitVec.ofInt w.bits i) (b.toNat % w.bits) σ nip f))
    ((BitVec.ofInt w.bits i).getLsbD (b.toNat % w.bits)) (σ.rflags.getLsbD 6) (fun f => rfl) P)
  simp only [btcMTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_BTC_run w.bits (Wide.pos hw),
    Outcome.bind_choose]
  simp only [Outcome.All]
  apply forall_congr'; intro o; apply forall_congr'; intro s; apply forall_congr'; intro af
  apply forall_congr'; intro q
  refine (Outcome.Det.bind (Logical_Mem_Write_det_w w _ ?_ dmem ?_ hlow seg hseg addr i hload _) _ _).trans ?_
  · exact hσ.congr rfl (by simp only [setStatus_ac])
  · exact hm
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem btcM_rel (w : Width) (A : BitVec 64) (a : BitVec w.bits) (k : Nat) (s : MachineData) (σ : St)
    (pc pc' : Int64) (f : StatusFlags) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int)
    (hload : Mem.loadInt s.dmem A w.bytes = some i) :
    Inv (btcMS w A a k σ pc.toBitVec f) ∧ (btcMS w A a k σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (btcMK w A a k s pc f) (btcMS w A a k σ pc.toBitVec f) := by
  have hac : (setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))).getLsbD 18 = σ.rflags.getLsbD 18 := by
    simp only [setFlags, setStatus_ac]
  have hfl : flagsOf (setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))) = btcFl f (a.getLsbD k) s.status := by
    simp only [setFlags, flagsOf_setStatus, hrel.flags]
  have hdf : (setFlags σ.rflags (btcFl f (a.getLsbD k) (flagsOf σ.rflags))).getLsbD 10 = σ.rflags.getLsbD 10 := by
    simp only [setFlags, setStatus_df]
  have hmem : (btcMS w A a k σ pc.toBitVec f).mem = (btcMK w A a k s pc f).data.dmem := by
    simp only [btcMS, btcMK, Mem.storeInt, hrel.mem, wbytes_eq_w]
  refine ⟨hinv.congr rfl hac, rfl, ?_⟩
  refine { hrel with flags := hfl, df := hdf.trans hrel.df, pc := rfl, mem := hmem, memLow := ?_ }
  rw [← hmem]
  simp only [btcMS]
  rw [hrel.mem]
  exact low_storeBytes s.dmem hrel.memLow A w.bytes i hload _ (by simp [wbytes])

theorem rows_btc32 (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    rows (.regular .W32 w (.btc dst src)) val = rows32 (memOf? dst src) (btcRows val w dst src) := rfl

/-- The rows of `btc m, src` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem btc_m_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (src : Operand w) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (.btc (.mem m) src)) val) :
    r ∈ (btcRows val w (.mem m) src).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [rows_btc32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [rows_btc] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok (btc_rows_ok val w _ src r hr)⟩

theorem encode_btc_mr {aw : Width} (haw : AddrW aw) (w : Width) (s : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.btc (.mem m) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    Wide w ∧ e.form = .BTC_MEMv_GPRv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := btc_m_rows haw w m _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hw : Wide w := by
    cases w <;> first | trivial | simp [btcRows] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [btcRows, isMem, h8, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil,
    List.mem_singleton] at hr
  subst hr
  obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩)
      e hm
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨hw, by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

theorem encode_btc_mi {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.btc (.mem m) (.imm c))) choice val = some e) :
    Wide w ∧ ∃ v, val c = v ∧ e.form = .BTC_MEMv_IMMb ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 7, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := btc_m_rows haw w m _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  have hw : Wide w := by
    cases w <;> first | trivial | simp [btcRows] at hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  generalize hv : val c = v
  simp only [btcRows, isMem, h8, hv, Bool.false_eq_true, ite_false, ite_true] at hr
  split at hr
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 7) trivial m
        (leBytes 1 (v.toInt % 256).toNat) (imm1_len_le _ _ _ (by simp [leBytes]))
        (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm])) e hm
    refine ⟨hw, v, rfl, by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hmf,
      by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
    rw [ho]; cases w <;> first | exact absurd hw id |
      simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]
  · simp at hr

/-- The address the spec's `btc m, r` reads: `btcAddr`. -/
theorem btc_mr_addr (aw w : Width) (rr : Bool) (ea nip addr : BitVec 64) (b : BitVec w.bits)
    (hH : Handle_RIP_Relative_Address aw.bits rr ⟨64, ea⟩ ⟨64, nip⟩ = ⟨64, addr⟩) :
    Handle_RIP_Relative_Address aw.bits rr ((⟨64, ea⟩ : Bits) +
      (⟨64, BitVec.ofInt 64 (b.toInt.fdiv w.bits * w.bytes)⟩ : Bits)) ⟨64, nip⟩ = ⟨64, btcAddr aw w addr b⟩ := by
  have hle : aw.bits ≤ 64 := by cases aw <;> decide
  rw [handle_add aw rr ea _ nip addr hH, btcAddr, setWidth_ofInt' _ _ hle]

/-- The spec's `btc m, r` up to the memory read, at address size `aw`: the read is at the operand's
address plus the offset's signed word index, in bytes. -/
theorem BTC_MR_step (w : Width) (hw : Wide w) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.BTC_MEMv_GPRv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, btcAddr aw w addr ((σ.gpr s.fin).setWidth w.bits)⟩ (w.bits : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (btcMTail w seg (btcAddr aw w addr ((σ.gpr s.fin).setWidth w.bits)) nip
            ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hA := btc_mr_addr aw w rr ea nip addr ((σ.gpr s.fin).setWidth w.bits) hH
  simp only [step, Form.BTC_MEMv_GPRv, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind_ok]
  simp only [slice_low, resetStep_gpr]
  rw [btc_bitoff w hw, Outcome.bind_ok]
  simp only [hA, Outcome.bind_assoc, btcMTail, run_bind]

theorem BTC_MI_step (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 7, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64)
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.BTC_MEMv_IMMb (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (btcMTail w seg addr upper ⟨w.bits, x.signExtend w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, Form.BTC_MEMv_IMMb, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hip, hH, Outcome.bind_assoc, btcMTail, run_bind]
  rfl

/-- Kraken's `btc m, r` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, at either address size: both toggle the bit at the signed bit offset from the operand, in
the word (of the operand's width) the offset's floor-division by the width selects. -/
theorem btc_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (r : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.btc (.mem m) (.regOrMem (.reg (.low r w))))) := by
  refine matches_of_memAllA StatusFlags _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_btc_mr haw w r m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := BTC_MR_step w hw r σ hinv p.lower.toBitVec e md rm hrm hR ho haw hasz _ _ hEA
  have hx : (σ.gpr r.fin).setWidth w.bits = s₀.regs.get (.low r w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [hx] at hstep
  refine ⟨resetStep σ, w, seg, _, .Memory_Read_Modify_Write, _,
    fun v f => btcMS w (btcAddr aw w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (s₀.regs.get (.low r w)))
      (BitVec.ofInt w.bits v) ((s₀.regs.get (.low r w)).toNat % w.bits) σ p.upper.toBitVec f,
    fun v f => btcMK w (btcAddr aw w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (s₀.regs.get (.low r w)))
      (BitVec.ofInt w.bits v) ((s₀.regs.get (.low r w)).toNat % w.bits) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, FormName.run_BTC_MEMv_GPRv]; exact hstep,
    fun post => by rw [interp_btc_mr aw w m r s₀ p dp hd, btc_fmod w hw],
    fun v hload => ⟨btcMTail_run w hw σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ v hload,
      fun f => btcM_rel w _ _ _ s₀ σ p.upper _ f hinv hrel v hload⟩⟩

/-- Kraken's `btc m, imm8` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, at either address size. -/
theorem btc_mi_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular aw w (.btc (.mem m) (.imm c))) := by
  refine matches_of_memAllA StatusFlags _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, v, hv, hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_btc_mi haw w m c choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
  rw [hhead, hpre] at hf hup
  obtain ⟨seg, hseg, hstep⟩ := BTC_MI_step w σ _ e _ _ hrm ho haw hasz _ _ _ hEA hup.symm _ hf
  rw [imm8_take] at hstep
  refine ⟨resetStep σ, w, seg, _, .Memory_Read_Modify_Write, _,
    fun i f => btcMS w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits i)
      ((v.toBitVec.setWidth w.bits).toNat % w.bits) σ p.upper.toBitVec f,
    fun i f => btcMK w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits i)
      ((v.toBitVec.setWidth w.bits).toNat % w.bits) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, FormName.run_BTC_MEMv_IMMb]; exact hstep,
    interp_btc_mi aw w m c s₀ p dp hd hv,
    fun i hload => ⟨?_, fun f => btcM_rel w _ _ _ s₀ σ p.upper _ f hinv hrel i hload⟩⟩
  rw [← btc_imm_idx w hw]
  exact btcMTail_run w hw σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ i hload

/-! ## Every encodable `btc` -/

/-- An encodable `btc dst, imm8` has its one row, like the row with a zero immediate. -/
theorem btc_i_row (w : Width) (hw : Wide w) (dst : Dst w) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (.btc dst (.imm c))).inScope &&
      (Instr.regular .W64 w (.btc dst (.imm c))).isEncodable val) = true) :
    ∃ r ∈ rows (.regular .W64 w (.btc dst (.imm c))) val,
      r.Like (row w (if isMem dst then .BTC_MEMv_IMMb else .BTC_GPRv_IMMb) [.ofRm dst, .imm (leBytes 1 0)]) ∧
      (r.encode val false).isSome := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  obtain ⟨r, hr, hs⟩ := exists_row _ val hp
  refine ⟨r, hr, ?_, hs⟩
  rw [rows_btc] at hr
  simp only [btcRows, h8, Bool.false_eq_true, ite_false] at hr
  generalize hv : val c = v
  simp only [hv] at hr
  split at hr
  · simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩
  · simp at hr

/-- `btc` with a register bit offset has one row. -/
theorem btc_r_rows (w : Width) (hw : Wide w) (dst : Dst w) (s : Reg w) (val : Val) :
    rows (.regular .W64 w (.btc dst (.regOrMem (.reg s)))) val =
      [row w (if isMem dst then .BTC_MEMv_GPRv else .BTC_GPRv_GPRv) [.ofReg s, .ofRm dst]] := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  rw [rows_btc]; simp only [btcRows, h8, Bool.false_eq_true, ite_false]

/-- `btc` with a memory bit offset, or at 8 bits, has no rows, at either address size. -/
theorem btc_no_rows {aw : Width} (haw : AddrW aw) (w : Width) (dst : Dst w) (src : Operand w)
    (h : w = .W8 ∨ ∃ m, src = .regOrMem (.mem m)) (val : Val) : rows (.regular aw w (.btc dst src)) val = [] := by
  have h64 : btcRows val w dst src = [] := by
    rcases h with rfl | ⟨m, rfl⟩
    · rfl
    · unfold btcRows; split <;> rfl
  rcases haw with rfl | rfl
  · rw [rows_btc32, h64]; unfold rows32; split <;> rfl
  · rw [rows_btc, h64]

/-- Every `btc` at 16, 32 or 64 bits, of a register or memory operand, with a register, memory or
immediate bit offset, has `MatchesSDM` and `Placeable` (a memory bit offset has no encoding). -/
theorem btc_proved (w : Width) (dst : Dst w) (src : Operand w) (hw : w ≠ .W8) :
    MatchesSDM (.regular .W64 w (.btc dst src)) ∧ Placeable (.regular .W64 w (.btc dst src)) := by
  have hw' : Wide w := by cases w <;> first | trivial | exact absurd rfl hw
  rcases src with (s | ms) | c
  · cases s with
    | low s _ =>
      refine ⟨?_, placeable_of_one_row _ _ (btc_r_rows w hw' dst _)⟩
      rcases dst with d | m
      · cases d with
        | low d _ => exact btc_rr_matches w d s
        | _ => exact absurd hw' id
      · exact btc_mr_matches (.inr rfl) w s m
    | _ => exact absurd hw' id
  · exact matches_of_no_rows _ (btc_no_rows (.inr rfl) w dst _ (.inr ⟨ms, rfl⟩))
  · refine ⟨?_, placeable_of_row _ _ (btc_i_row w hw' dst c)⟩
    rcases dst with d | m
    · cases d with
      | low d _ => exact btc_ri_matches w d c
      | _ => exact absurd hw' id
    · exact btc_mi_matches (.inr rfl) w m c

/-- Every `btc` at a 32-bit address size has `MatchesSDM` and `Placeable`: of a memory operand in
scope there, at 16, 32 or 64 bits, with a register or immediate bit offset, it has the row at 64
bits with a `67`, and otherwise none. -/
theorem btc32_proved (w : Width) (dst : Dst w) (src : Operand w) :
    MatchesSDM (.regular .W32 w (.btc dst src)) ∧ Placeable (.regular .W32 w (.btc dst src)) := by
  cases h : memInScope32 (memOf? dst src)
  · exact matches_of_no_rows _ fun val => by rw [rows_btc32]; unfold rows32; rw [h]; rfl
  by_cases hw : w = .W8
  · exact matches_of_no_rows _ (btc_no_rows (.inl rfl) w dst src (.inl hw))
  have hw' : Wide w := by cases w <;> first | trivial | exact absurd rfl hw
  rcases src with (s | ms) | c
  · rcases dst with d | m
    · cases h
    cases s with
    | low s _ =>
      exact ⟨btc_mr_matches (.inl rfl) w s m, placeable_of_rows32_one _ (some m) _
        (fun val => by rw [rows_btc32, ← rows_btc, btc_r_rows w hw']; rfl) h⟩
    | _ => exact absurd hw' id
  · exact matches_of_no_rows _ (btc_no_rows (.inl rfl) w dst _ (.inr ⟨ms, rfl⟩))
  · rcases dst with d | m
    · cases h
    exact ⟨btc_mi_matches (.inl rfl) w m c, placeable_of_row32 _ (.regular .W64 w (.btc (.mem m) (.imm c))) _ _
      (fun val => by rw [rows_btc32, rows_btc]) rfl (fun _ => rfl)
      (fun hm => by rw [inScope_btc]; exact inScope_of_memOf32 _ _ hm) (btc_i_row w hw' _ c)⟩

end KrakenSDM.Spec
