module

public import KrakenSDM.Proofs.Mov
import all Kraken.Mem

/-!
# `mov` between the accumulator and a 64-bit absolute address (`moffs`)

`A0`-`A3` (`mov al, moffs8`, `mov rAX, moffs`, and the stores) take the full 64-bit address after
the opcode, with no ModRM byte (`moffsRows`). The spec reads it with `Direct_Memory_Offset`, which,
on a processor with linear-address masking (`CPUID_LAM`) that applies it to `moffs` addresses
(`Config::Feature_LAM_Moffs_Displacement`), canonicalizes it at bit 49 (`LAM_Canonicalize_Effective_Address`).
That changes only an address no low memory has (`lam_moffs`), so the access faults on both sides or
on neither (`load_moffs`).

The theorems here combine the `moffs` encoding with the ModRM ones of `Mov.lean`: every encoding of
`mov` between a register and memory, and both `Placeable` theorems, whose fixed length for an
accumulator and an absolute address is the `moffs` row's (the ModRM one exists only where the
address fits in 32 bits).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Linear-address masking of a `moffs` address -/

theorem lam_bits (n m k s49 s48 s0 : Nat) (hn : n = 64) (hm : m = 50) (hk : k = 1) (h49 : s49 = 49)
    (h48 : s48 = 48) (h0 : s0 = 0) (a : BitVec 64) :
    let x := BitVec.signExtend n (BitVec.setWidth m ((a &&& ~~~(BitVec.setWidth 64 (BitVec.allOnes k) <<< s49) |||
      BitVec.setWidth 64 (BitVec.setWidth k (~~~BitVec.setWidth k (a >>> s48))) <<< s49) >>> s0))
    x.getLsbD 48 = a.getLsbD 48 ∧ x.getLsbD 49 = !a.getLsbD 48 := by
  subst hn hm hk h49 h48 h0
  simp only [BitVec.ushiftRight_zero, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, decide_true, decide_false, ite_true,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.or_false,
    Bool.false_or, and_self]

theorem canonical49_low (a : BitVec 64) (hl : Low a) : Is_Canonical_Wrt_Position ⟨64, a⟩ 49 = true := by
  simp [Is_Canonical_Wrt_Position, Id.run, Sliceable.slice, Isa.bv, Isa.Is_Zero, checked,
    high_zero a hl 48 1 (by decide), high_zero a hl 49 15 (by decide)]; rfl

theorem low_bit (a : BitVec 64) (hl : Low a) (i : Nat) (hi : 47 ≤ i) : a.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hi))

/-- `LAM_Canonicalize_Effective_Address` leaves an address canonical at bit 49 alone, and makes any
other one into an address that is not low either (its bits 48 and 49 differ). -/
theorem lam_moffs (a : BitVec 64) :
    ∃ a' : BitVec 64, LAM_Canonicalize_Effective_Address ⟨64, a⟩ = ⟨64, a'⟩ ∧ (a' = a ∨ (¬ Low a ∧ ¬ Low a')) := by
  by_cases hc : Is_Canonical_Wrt_Position ⟨64, a⟩ 49 = true
  · exact ⟨a, by simp only [LAM_Canonicalize_Effective_Address, Id.run, Logic.not, hc]; rfl, Or.inl rfl⟩
  · simp only [LAM_Canonicalize_Effective_Address, Id.run, Logic.not, hc, Isa.setSlice, Isa.Sign_Extend,
      Sliceable.slice, checked, Bool.not_false, ite_true]
    refine ⟨_, rfl, Or.inr ⟨fun hl => hc (canonical49_low a hl), fun hl => ?_⟩⟩
    obtain ⟨h48, h49⟩ := lam_bits (Int.toNat 64) (Int.toNat 50) (Int.toNat 1) (Int.toNat 49) (Int.toNat 48)
      (Int.toNat 0) rfl rfl rfl rfl rfl rfl a
    have e48 : a.getLsbD 48 = false := h48.symm.trans (low_bit _ hl 48 (by decide))
    have e49 : (!a.getLsbD 48) = false := h49.symm.trans (low_bit _ hl 49 (by decide))
    rw [e48] at e49; exact absurd e49 (by decide)

/-- Kraken's memory holds only low addresses, so a load at an address `a'` that is `a` or, with `a`,
not low, behaves as one at `a`. -/
theorem load_moffs (dmem : Mem 64) (hlow : ∀ x, x ∈ dmem → Low x) (a a' : BitVec 64)
    (h : a' = a ∨ (¬ Low a ∧ ¬ Low a')) (n : Nat) (hn : 0 < n) : Mem.loadInt dmem a' n = Mem.loadInt dmem a n := by
  rcases h with rfl | ⟨ha, ha'⟩
  · rfl
  · have hnone : ∀ x, ¬ Low x → Mem.loadInt dmem x n = none := fun x hx => by
      cases hl : Mem.loadInt dmem x n with
      | none => rfl
      | some i => exact absurd (low_of_load dmem hlow x n hn i hl).1 hx
    rw [hnone a ha, hnone a' ha']

/-- The spec's `Direct_Memory_Offset` at a 64-bit address size, from the 8 address bytes `a`: the
address is `a`, or its LAM canonicalization (`lam_moffs`). -/
theorem Direct_Memory_Offset_run (σ : St) (ctx : Instruction_Context) (ip a : BitVec 64)
    (hf : (Mem_Fetch ⟨64, ip⟩ 64).run σ = .ok (⟨64, a⟩, σ)) :
    ∃ a', (Direct_Memory_Offset 64 ctx ⟨64, ip⟩).run σ =
      .ok ((Get_Effective_Segment ctx ctx.segment, ⟨64, a'⟩, ⟨64, ip + 8#64⟩), σ) ∧
      (a' = a ∨ (¬ Low a ∧ ¬ Low a')) := by
  obtain ⟨a', hl, hc⟩ := lam_moffs a
  have hz : Isa.Zero_Extend ⟨64, a⟩ 64 = ⟨64, a⟩ := by simp [Isa.Zero_Extend]
  have hdiv : Isa.div 64 8 = .ok 8 := rfl
  have hip : (⟨64, ip⟩ : Bits) + (8 : Int) = ⟨64, ip + 8#64⟩ := rfl
  cases hm : (σ.cpuidLam && σ.lamMoffs)
  · refine ⟨a, ?_, Or.inl rfl⟩
    simp only [Direct_Memory_Offset, run_bind, hf, Outcome.bind, hz, CPUID_LAM, Config.Feature_LAM_Moffs_Displacement]
    have he : IsaEq.eq (64 : Int) 64 = true := by decide
    simp only [run_get, run_pure, Outcome.bind, Logic.and, he, Bool.true_and, hm, run_bind, run_lift_ok, hdiv,
      hip, hl, ite_false, Bool.false_eq_true]
  · refine ⟨a', ?_, hc⟩
    simp only [Direct_Memory_Offset, run_bind, hf, Outcome.bind, hz, CPUID_LAM, Config.Feature_LAM_Moffs_Displacement]
    have he : IsaEq.eq (64 : Int) 64 = true := by decide
    simp only [run_get, run_pure, Outcome.bind, Logic.and, he, Bool.true_and, hm, run_bind, run_lift_ok, hdiv,
      hip, hl, ite_true]

/-! ## The encoding -/

/-- An encoding from a `moffs` row: the form, the operand size, and the 8 address bytes after the
opcode. -/
theorem encode_moffs (val : Val) {w : Width} (reg : Reg w) (m : AddrExpr) (load : Bool) (r : Row)
    (hr : r ∈ moffsRows val reg m load) (wide : Bool) (e : Enc) (he : r.encode val wide = some e) :
    ∃ a, moffsAddr val reg m = some a ∧ e.form = moffsForm w load ∧ e.operandSize = w.bits ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length ∧ e.bytes.drop e.ipOffset = leBytes 8 a.toBitVec.toNat := by
  simp only [moffsRows] at hr
  split at hr
  · rename_i a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    refine ⟨a, ha, ?_⟩
    have h8 : (Width.W8 == Width.W8) = true := rfl
    have h16 : (Width.W16 == Width.W8) = false := rfl
    have h32 : (Width.W32 == Width.W8) = false := rfl
    have h64 : (Width.W64 == Width.W8) = false := rfl
    cases w <;> cases load <;>
      simp [Row.encode, row, formRow, moffsForm, h8, h16, h32, h64, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at he <;>
      subst he <;> simp (config := {decide := true}) [leBytes]
  · exact absurd hr List.not_mem_nil

/-- What `moffsAddr` admits: the accumulator and an absolute address whose displacement is `a`. -/
theorem moffsAddr_some (val : Val) {w : Width} (reg : Reg w) (m : AddrExpr) (a : Int64)
    (h : moffsAddr val reg m = some a) : reg = .low .rax w ∧ m = ⟨none, none, m.disp⟩ ∧ val m.disp = some a := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [moffsAddr] at h
  split at h
  · exact ⟨rfl, rfl, h⟩
  · simp at h

/-- The 8 address bytes of a placed `moffs` encoding: their fetch, and where the instruction ends. -/
theorem fetch_moffs (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (a : Int64) (hd : e.bytes.drop e.ipOffset = leBytes 8 a.toBitVec.toNat)
    (h15 : e.bytes.length ≤ 15) (hle : e.ipOffset ≤ e.bytes.length) :
    (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset⟩ 64).run σ = .ok (⟨64, a.toBitVec⟩, σ) ∧
    p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset + 8#64 := by
  obtain ⟨hf, hup⟩ := fetch_imm e p σ h hp hrip _ 8 64 hd (by simp [leBytes]) rfl h15 hle
  refine ⟨?_, hup⟩
  rw [hf, foldr_leBytes8, Nat.mod_eq_of_lt a.toBitVec.isLt]
  simp

/-! ## Loads -/

/-- What `mov rAX, moffs` does once the operand has been read. -/
def moffsLoadTail (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_RAX v
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem moffsLoadTail_run (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (nip : BitVec 64) (v : BitVec w.bits) :
    (moffsLoadTail nip ⟨w.bits, v⟩).run (resetStep σ) = .ok ((), regPost w .rax v σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [moffsLoadTail, run_bind, Outcome.bind, run_Next_IP_write]
  rw [Write_RAX_run _ w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `mov rAX, moffs` (`A1`), up to the memory read. -/
theorem MOV_OrAX_MEMv_step (w : Width) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (ho : e.operandSize = w.bits) (a : BitVec 64)
    (hf : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 64).run (resetStep σ) = .ok (⟨64, a⟩, resetStep σ)) :
    ∃ a', (a' = a ∨ (¬ Low a ∧ ¬ Low a')) ∧ ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_OrAX_MEMv (e.decode pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, a'⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (moffsLoadTail (pc + BitVec.ofNat 64 e.ipOffset + 8#64) r.1).run r.2 := by
  obtain ⟨a', hD, hc⟩ := Direct_Memory_Offset_run (resetStep σ) (e.decode pc σ.ds).context _ a hf
  refine ⟨a', hc, _, nullData_eff (e.decode pc σ.ds).context rfl rfl _ h.dataSegs.1, ?_⟩
  have hd_as : (e.decode pc σ.ds).address_size = 64 := rfl
  have hd_os : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hd_ip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_lock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOV_OrAX_MEMv, hd_as, hd_os, hd_ip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hD]
  simp only [Outcome.bind, hrip_none, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    moffsLoadTail, run_bind]
  rfl

/-- Kraken's `mov rAX, m` at 16, 32 and 64 bits matches Intel's spec in its `moffs` encoding (`A1`). -/
theorem mov_rm_moffs [Labels] (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (.mov (.reg (.low d w)) (.regOrMem (.mem m)))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form = moffsForm w true) :
    MemStep (.regular .W64 w (.mov (.reg (.low d w)) (.regOrMem (.mem m)))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨r, hr, wide, hre⟩ := mem_encodings (mem_of_encode he)
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [instr_eqns, movRows, h8, Bool.false_eq_true, ite_false, List.mem_cons] at hr
  rcases hr with rfl | hr
  · have := hmo.symm.trans (Row.encode_form _ _ _ e hre)
    cases w <;> first | exact absurd hw id | simp [row, formRow, moffsForm, h8] at this
  obtain ⟨a, ha, -, ho, h15, hle, hd⟩ := encode_moffs _ _ _ _ r hr wide e hre
  obtain ⟨hdr, hm, hva⟩ := moffsAddr_some _ _ _ a ha
  cases hdr
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hf, hup⟩ := fetch_moffs e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrel.pc a hd h15 hle
  obtain ⟨a', hc, seg, hseg, hstep⟩ := MOV_OrAX_MEMv_step w σ hinv p.lower.toBitVec e ho _ hf
  have hform : e.form = .MOV_OrAX_MEMv := by rw [hmo]; cases w <;> first | exact absurd hw id | rfl
  have hma : memAddr s₀.regs.get64 p.upper.toBitVec m a = a.toBitVec := by rw [hm]; simp [memAddr]
  refine MemStepG.ofPicks ⟨_, w, seg, a', .Memory_Read, moffsLoadTail p.upper.toBitVec, false,
    fun i _ => regPost w .rax (BitVec.ofInt w.bits i) σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg (.low .rax w) (BitVec.ofInt w.bits i), p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, ?_, fun post => ?_, fun i _ => ?_⟩
  · simp only [Sdm.runAt, hform]
    rw [show FormName.MOV_OrAX_MEMv.run = Form.MOV_OrAX_MEMv from rfl, hstep, ← hup]
  · rw [load_moffs s₀.dmem hrel.memLow _ a' hc _ (by cases w <;> decide), interp_mov_rm _ m s₀ p a hva, memAddrA_W64,
      hma]
  · have hr := regPost_rel w hw .rax (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel
    refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [moffsLoadTail_run w hw σ hinv _ _]
    exact Outcome.picks_ok false fun _ => ((), regPost w .rax (BitVec.ofInt w.bits i) σ p.upper.toBitVec)

/-- What `mov al, moffs8` does once the operand has been read. -/
def moffsLoadTail8 (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  AL_write v
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem moffsLoadTail8_run (σ : St) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (nip : BitVec 64)
    (v : BitVec 8) :
    (moffsLoadTail8 nip ⟨8, v⟩).run (resetStep σ) = .ok ((), set8Post (.low .rax .W8) v regs σ nip) := by
  simp only [moffsLoadTail8, run_bind, Outcome.bind, run_Next_IP_write]
  rw [AL_write_run { resetStep σ with nextIp := _ } regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `mov al, moffs8` (`A0`), up to the memory read. -/
theorem MOV_AL_MEMb_step (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (a : BitVec 64)
    (hf : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 64).run (resetStep σ) = .ok (⟨64, a⟩, resetStep σ)) :
    ∃ a', (a' = a ∨ (¬ Low a ∧ ¬ Low a')) ∧ ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_AL_MEMb (e.decode pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, a'⟩ ((Width.W8.bits : Nat) : Int)).run (resetStep σ)).bind fun r =>
          (moffsLoadTail8 (pc + BitVec.ofNat 64 e.ipOffset + 8#64) r.1).run r.2 := by
  obtain ⟨a', hD, hc⟩ := Direct_Memory_Offset_run (resetStep σ) (e.decode pc σ.ds).context _ a hf
  refine ⟨a', hc, _, nullData_eff (e.decode pc σ.ds).context rfl rfl _ h.dataSegs.1, ?_⟩
  have hd_as : (e.decode pc σ.ds).address_size = 64 := rfl
  have hd_ip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_lock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hd_rex2 : (e.decode pc σ.ds).context.rex2_prefix_present = false := rfl
  simp only [step, Form.MOV_AL_MEMb, hd_as, hd_ip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hD]
  simp only [Outcome.bind, hrip_none, hd_rex2, Logic.not, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, cond_LockPrefix_run, hd_lock, Outcome.bind_assoc, moffsLoadTail8, run_bind]
  rfl

/-- Kraken's 8-bit `mov al, m` matches Intel's spec in its `moffs` encoding (`A0`). -/
theorem mov_rm8_moffs [Labels] (dr : Reg .W8) (m : AddrExpr) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 .W8 (.mov (.reg dr) (.regOrMem (.mem m)))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form = moffsForm .W8 true) :
    MemStep (.regular .W64 .W8 (.mov (.reg dr) (.regOrMem (.mem m)))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨r, hr, wide, hre⟩ := mem_encodings (mem_of_encode he)
  have h8 : (Width.W8 == .W8) = true := rfl
  simp only [instr_eqns, movRows, h8, ite_true, List.mem_cons] at hr
  rcases hr with rfl | hr
  · have := hmo.symm.trans (Row.encode_form _ _ _ e hre)
    simp [row, formRow, moffsForm, h8] at this
  obtain ⟨a, ha, -, ho, h15, hle, hd⟩ := encode_moffs _ _ _ _ r hr wide e hre
  obtain ⟨hdr, hm, hva⟩ := moffsAddr_some _ _ _ a ha
  subst hdr
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hf, hup⟩ := fetch_moffs e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrel.pc a hd h15 hle
  obtain ⟨a', hc, seg, hseg, hstep⟩ := MOV_AL_MEMb_step σ hinv p.lower.toBitVec e _ hf
  have hform : e.form = .MOV_AL_MEMb := by rw [hmo]; rfl
  have hma : memAddr s₀.regs.get64 p.upper.toBitVec m a = a.toBitVec := by rw [hm]; simp [memAddr]
  refine MemStepG.ofPicks ⟨_, .W8, seg, a', .Memory_Read, moffsLoadTail8 p.upper.toBitVec, false,
    fun i _ => set8Post (.low .rax .W8) (BitVec.ofInt 8 i) s₀.regs σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg (.low .rax .W8) (BitVec.ofInt 8 i), p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, ?_, fun post => ?_, fun i _ => ?_⟩
  · simp only [Sdm.runAt, hform]
    rw [show FormName.MOV_AL_MEMb.run = Form.MOV_AL_MEMb from rfl, hstep, ← hup]
  · rw [load_moffs s₀.dmem hrel.memLow _ a' hc _ (by decide), interp_mov_rm _ m s₀ p a hva, memAddrA_W64, hma]
  · have hr := set8_rel (.low .rax .W8) (BitVec.ofInt 8 i) s₀ σ p.upper _ hinv hrel
    refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [moffsLoadTail8_run σ s₀.regs hrel.gpr _ _]
    exact Outcome.picks_ok false fun _ => ((), set8Post (.low .rax .W8) (BitVec.ofInt 8 i) s₀.regs σ p.upper.toBitVec)

/-! ## Stores -/

/-- Kraken's store to the `moffs` address, as the store to the spec's address `a'` (`load_moffs`):
where `a'` differs from `a`, neither is mapped, and both sides fault. -/
theorem interp_mov_moffs [Labels] {w : Width} (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (a : Int64)
    (hd : m.disp.value p = some a) (hm : m = ⟨none, none, m.disp⟩) (hlow : ∀ x, x ∈ st.dmem → Low x) (a' : BitVec 64)
    (hc : a' = a.toBitVec ∨ (¬ Low a.toBitVec ∧ ¬ Low a')) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.mov (.mem m) (.regOrMem (.reg (.low .rax w))))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem a' w.bytes = some j) ∧
      Pick.all false (fun _ => post (movMemK w a' (st.regs.get (.low .rax w)) st p.upper)) := by
  have hma : memAddr st.regs.get64 p.upper.toBitVec m a = a.toBitVec := by rw [hm]; simp [memAddr]
  rw [interp_mov_mr m _ st p a hd, memAddrA_W64, hma]
  rcases hc with rfl | ⟨h1, h2⟩
  · rfl
  · have hpos : 0 < w.bytes := by cases w <;> decide
    have hnone : ∀ x, ¬ Low x → ¬ ∃ j, Mem.loadInt st.dmem x w.bytes = some j :=
      fun x hx ⟨j, hj⟩ => hx (low_of_load st.dmem hlow x _ hpos j hj).1
    exact ⟨fun h => absurd h.1 (hnone _ h1), fun h => absurd h.1 (hnone _ h2)⟩

/-- The spec's `mov moffs, rAX` (`A3`), up to the store. -/
theorem MOV_MEMv_OrAX_step (w : Width) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (ho : e.operandSize = w.bits) (a : BitVec 64)
    (hf : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 64).run (resetStep σ) = .ok (⟨64, a⟩, resetStep σ)) :
    ∃ a', (a' = a ∨ (¬ Low a ∧ ¬ Low a')) ∧ ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_MEMv_OrAX (e.decode pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, a'⟩ ⟨w.bits, (σ.gpr Reg64.rax.fin).setWidth w.bits⟩).run
          (popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 8#64))).bind fun r => setMemTail.run r.2 := by
  obtain ⟨a', hD, hc⟩ := Direct_Memory_Offset_run (resetStep σ) (e.decode pc σ.ds).context _ a hf
  refine ⟨a', hc, _, nullData_eff (e.decode pc σ.ds).context rfl rfl _ h.dataSegs.1, ?_⟩
  have hd_as : (e.decode pc σ.ds).address_size = 64 := rfl
  have hd_os : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hd_ip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_lock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hd_rex2 : (e.decode pc σ.ds).context.rex2_prefix_present = false := rfl
  simp only [step, Form.MOV_MEMv_OrAX, hd_as, hd_os, hd_ip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hD]
  simp only [Outcome.bind, RAX, gprRead, run_bind, run_get, run_pure, slice_low, hrip_none, hd_rex2, Logic.not,
    Bool.not_false]
  rfl

/-- Kraken's `mov m, rAX` at 16, 32 and 64 bits matches Intel's spec in its `moffs` encoding (`A3`). -/
theorem mov_mr_moffs [Labels] (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (.mov (.mem m) (.regOrMem (.reg (.low s w))))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form = moffsForm w false) :
    FaultStep (.regular .W64 w (.mov (.mem m) (.regOrMem (.reg (.low s w))))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨r, hr, wide, hre⟩ := mem_encodings (mem_of_encode he)
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [instr_eqns, movRows, h8, Bool.false_eq_true, ite_false, List.mem_cons] at hr
  rcases hr with rfl | hr
  · have := hmo.symm.trans (Row.encode_form _ _ _ e hre)
    cases w <;> first | exact absurd hw id | simp [row, formRow, moffsForm, h8] at this
  obtain ⟨a, ha, -, ho, h15, hle, hd⟩ := encode_moffs _ _ _ _ r hr wide e hre
  obtain ⟨hdr, hm, hva⟩ := moffsAddr_some _ _ _ a ha
  cases hdr
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hf, hup⟩ := fetch_moffs e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrel.pc a hd h15 hle
  obtain ⟨a', hc, seg, hseg, hstep⟩ := MOV_MEMv_OrAX_step w σ hinv p.lower.toBitVec e ho _ hf
  have hform : e.form = .MOV_MEMv_OrAX := by rw [hmo]; cases w <;> first | exact absurd hw id | rfl
  have hx : (σ.gpr Reg64.rax.fin).setWidth w.bits = s₀.regs.get (.low .rax w) := by rw [Reg64s.get_low, hrel.gpr]
  refine movStore_step _ e s₀ p σ hinv hrel w seg hseg a' (s₀.regs.get (.low .rax w)) ?_
    (interp_mov_moffs m s₀ p a hva hm hrel.memLow a' hc)
  simp only [Sdm.runAt, hform]
  rw [show FormName.MOV_MEMv_OrAX.run = Form.MOV_MEMv_OrAX from rfl, hstep, hx, ← hup]

/-- The spec's `mov moffs8, al` (`A2`), up to the store. -/
theorem MOV_MEMb_AL_step (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (a : BitVec 64)
    (hf : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 64).run (resetStep σ) = .ok (⟨64, a⟩, resetStep σ)) :
    ∃ a', (a' = a ∨ (¬ Low a ∧ ¬ Low a')) ∧ ∃ seg : Segment, NullData seg ∧
      (step (Form.MOV_MEMb_AL (e.decode pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, a'⟩ ⟨Width.W8.bits, (σ.gpr Reg64.rax.fin).setWidth 8⟩).run
          (popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 8#64))).bind fun r => setMemTail.run r.2 := by
  obtain ⟨a', hD, hc⟩ := Direct_Memory_Offset_run (resetStep σ) (e.decode pc σ.ds).context _ a hf
  refine ⟨a', hc, _, nullData_eff (e.decode pc σ.ds).context rfl rfl _ h.dataSegs.1, ?_⟩
  have hd_as : (e.decode pc σ.ds).address_size = 64 := rfl
  have hd_ip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_rex2 : (e.decode pc σ.ds).context.rex2_prefix_present = false := rfl
  have hal : Sliceable.slice (⟨64, (resetStep σ).gpr 0⟩ : Bits) ((0 : Nat) : Int) 8 =
      ⟨8, (σ.gpr Reg64.rax.fin).setWidth 8⟩ := slice_low _ 8
  simp only [step, Form.MOV_MEMb_AL, hd_as, hd_ip, Instr_MOV_eq]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hD]
  simp only [Outcome.bind, AL, gprPartRead_run, hrip_none, hd_rex2, Logic.not, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, run_bind, hal]
  rfl

/-- Kraken's 8-bit `mov m, al` matches Intel's spec in its `moffs` encoding (`A2`). -/
theorem mov_mr8_moffs [Labels] (m : AddrExpr) (s : Reg .W8) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 .W8 (.mov (.mem m) (.regOrMem (.reg s)))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hs : Setting e s₀ p σ) (hmo : e.form = moffsForm .W8 false) :
    FaultStep (.regular .W64 .W8 (.mov (.mem m) (.regOrMem (.reg s)))) e s₀ p σ := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨r, hr, wide, hre⟩ := mem_encodings (mem_of_encode he)
  have h8 : (Width.W8 == .W8) = true := rfl
  simp only [instr_eqns, movRows, h8, ite_true, List.mem_cons] at hr
  rcases hr with rfl | hr
  · have := hmo.symm.trans (Row.encode_form _ _ _ e hre)
    simp [row, formRow, moffsForm, h8] at this
  obtain ⟨a, ha, -, ho, h15, hle, hd⟩ := encode_moffs _ _ _ _ r hr wide e hre
  obtain ⟨hdr, hm, hva⟩ := moffsAddr_some _ _ _ a ha
  subst hdr
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hf, hup⟩ := fetch_moffs e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrel.pc a hd h15 hle
  obtain ⟨a', hc, seg, hseg, hstep⟩ := MOV_MEMb_AL_step σ hinv p.lower.toBitVec e _ hf
  have hform : e.form = .MOV_MEMb_AL := by rw [hmo]; rfl
  have hx : (σ.gpr Reg64.rax.fin).setWidth 8 = s₀.regs.get (.low .rax .W8) := by rw [Reg64s.get_low, hrel.gpr]
  refine movStore_step _ e s₀ p σ hinv hrel .W8 seg hseg a' (s₀.regs.get (.low .rax .W8)) ?_
    (interp_mov_moffs m s₀ p a hva hm hrel.memLow a' hc)
  simp only [Sdm.runAt, hform]
  rw [show FormName.MOV_MEMb_AL.run = Form.MOV_MEMb_AL from rfl, hstep, hx, ← hup]

/-! ## Every encoding -/

/-- A `MemStepG` for one run function is one for another that agrees on this step. -/
theorem MemStepG.congr_run [Labels] {run run' : Enc → BitVec 64 → St → Outcome (Unit × St)} {i : Instr} {e : Enc}
    {s : MachineData} {p : Std.Rco Int64} {σ : St} (h : run e p.lower.toBitVec σ = run' e p.lower.toBitVec σ)
    (hm : MemStepG run i e s p σ) : MemStepG run' i e s p σ :=
  ⟨by rw [← h]; exact hm.run⟩

/-- A `FaultStepG` for one run function is one for another that agrees on this step. -/
theorem FaultStepG.congr_run [Labels] {run run' : Enc → BitVec 64 → St → Outcome (Unit × St)} {i : Instr} {e : Enc}
    {s : MachineData} {p : Std.Rco Int64} {σ : St} (h : run e p.lower.toBitVec σ = run' e p.lower.toBitVec σ)
    (hm : FaultStepG run i e s p σ) : FaultStepG run' i e s p σ :=
  ⟨by rw [← h]; exact hm.run⟩

/-- Without a `67`, the spec's step on either decode is the same. -/
theorem Sdm.runAt_eq_runAtA (e : Enc) (pc : BitVec 64) (σ : St) (h : e.fields.asz = false) :
    Sdm.runAt e pc σ = Sdm.runAtA e pc σ := by
  simp only [Sdm.runAt, Sdm.runAtA, Enc.decodeA_of_asz _ _ _ h]

/-- Kraken's `mov r, m` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, in each encoding: `8B /r`, and between `rAX` and an absolute address `A1`. -/
theorem mov_rm_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.mov (.reg (.low d w)) (.regOrMem (.mem m)))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ hs => ?_
  by_cases hmo : e.form = moffsForm w true
  · rcases haw with rfl | rfl
    · exact absurd hmo (mov32_not_moffs _ _ choice _ e he true)
    · exact MemStepG.congr_run (Sdm.runAt_eq_runAtA e _ σ (encode_asz he rfl))
        (mov_rm_moffs w hw d m p choice e he s₀ σ hs hmo)
  · exact mov_rm_modrm haw w hw d m p choice e he s₀ σ hs hmo

/-- Kraken's 8-bit `mov r8, m` matches Intel's spec, for every 8-bit register and memory operand in
scope, in each encoding: `8A /r`, and between `al` and an absolute address `A0`. -/
theorem mov_rm8_matches {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.mov (.reg dr) (.regOrMem (.mem m)))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ hs => ?_
  by_cases hmo : e.form = moffsForm .W8 true
  · rcases haw with rfl | rfl
    · exact absurd hmo (mov32_not_moffs _ _ choice _ e he true)
    · exact MemStepG.congr_run (Sdm.runAt_eq_runAtA e _ σ (encode_asz he rfl))
        (mov_rm8_moffs dr m p choice e he s₀ σ hs hmo)
  · exact mov_rm8_modrm haw dr m p choice e he s₀ σ hs hmo

/-- Kraken's `mov m, r` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, in each encoding: `89 /r`, and between `rAX` and an absolute address `A3`. Nothing is read
first, and the store faults on both sides or on neither. -/
theorem mov_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) :
    MatchesSDM (.regular aw w (.mov (.mem m) (.regOrMem (.reg (.low s w))))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ hs => ?_
  by_cases hmo : e.form = moffsForm w false
  · rcases haw with rfl | rfl
    · exact absurd hmo (mov32_not_moffs _ _ choice _ e he false)
    · exact FaultStepG.congr_run (Sdm.runAt_eq_runAtA e _ σ (encode_asz he rfl))
        (mov_mr_moffs w hw m s p choice e he s₀ σ hs hmo)
  · exact mov_mr_modrm haw w hw m s p choice e he s₀ σ hs hmo

/-- Kraken's 8-bit `mov m, r8` matches Intel's spec, for every 8-bit register and memory operand in
scope, in each encoding: `88 /r`, and between `al` and an absolute address `A2`. -/
theorem mov_mr8_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) :
    MatchesSDM (.regular aw .W8 (.mov (.mem m) (.regOrMem (.reg s)))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ hs => ?_
  by_cases hmo : e.form = moffsForm .W8 false
  · rcases haw with rfl | rfl
    · exact absurd hmo (mov32_not_moffs _ _ choice _ e he false)
    · exact FaultStepG.congr_run (Sdm.runAt_eq_runAtA e _ σ (encode_asz he rfl))
        (mov_mr8_moffs m s p choice e he s₀ σ hs hmo)
  · exact mov_mr8_modrm haw m s p choice e he s₀ σ hs hmo

/-- Outside the accumulator and an absolute address there is no `moffs` row. -/
theorem moffsAddr_none (val : Val) {w : Width} (r : Reg w) (m : AddrExpr)
    (h : ¬ (r = .low .rax w ∧ m.base = none ∧ m.idx = none)) : moffsAddr val r m = none := by
  cases hma : moffsAddr val r m with
  | none => rfl
  | some a =>
    obtain ⟨h1, h2, -⟩ := moffsAddr_some _ _ _ _ hma
    exact absurd ⟨h1, by rw [h2], by rw [h2]⟩ h

/-- `mov` between register `r` and memory `m` is placeable: with the accumulator and an absolute
address by its `moffs` row, whose length does not depend on the address, and otherwise by its one
ModRM row. -/
theorem mov_moffs_placeable (w : Width) (r : Reg w) (m : AddrExpr) (load : Bool)
    (i : Instr) (hrows : ∀ val, rows i val = row w (if load then (if w == .W8 then .MOV_GPR8_MEMb_1 else .MOV_GPRv_MEMv_1)
        else (if w == .W8 then .MOV_MEMb_GPR8_1 else .MOV_MEMv_GPRv_1)) [.ofReg r, .rmMem m] :: moffsRows val r m load)
    (henc : ∀ val, (i.inScope && i.isEncodable val) = true → (moffsAddr val r m).isSome ∨ (m.ok val = true)) :
    Placeable i := by
  by_cases hsh : r = .low .rax w ∧ m.base = none ∧ m.idx = none
  · obtain ⟨rfl, hb, hi⟩ := hsh
    refine placeable_of_row _ (row w (moffsForm w load) [.imm (leBytes 8 0)]) fun val hp => ?_
    have hmo : moffsAddr val (.low .rax w) m = val m.disp := by
      obtain ⟨base, idx, disp⟩ := m
      subst hb hi
      rfl
    obtain ⟨a, ha⟩ : ∃ a, val m.disp = some a := by
      cases hv : val m.disp with
      | some a => exact ⟨a, rfl⟩
      | none =>
        rcases henc val hp with h | h
        · rw [hmo, hv] at h; exact absurd h (by decide)
        · simp [AddrExpr.ok, hv] at h
    refine ⟨row w (moffsForm w load) [.imm (leBytes 8 a.toBitVec.toNat)], ?_, ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
    · rw [hrows]; simp [moffsRows, hmo, ha]
    · cases w <;> cases load <;> exact .cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil
    · rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; cases w <;> rfl
  · refine placeable_of_one_row _ (row w (if load then (if w == .W8 then .MOV_GPR8_MEMb_1 else .MOV_GPRv_MEMv_1)
        else (if w == .W8 then .MOV_MEMb_GPR8_1 else .MOV_MEMv_GPRv_1)) [.ofReg r, .rmMem m]) fun val => ?_
    rw [hrows, moffsRows, moffsAddr_none val r m hsh]

theorem mov_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (.mov (.reg d) (.regOrMem (.mem m)))) := by
  refine mov_moffs_placeable w d m true _ (fun _ => rfl) fun val hp => ?_
  rw [inScope_mov, isEncodable_mov_rm] at hp
  simp only [moffsOk, RegOrMem.ok, isMem, Bool.and_eq_true, Bool.or_eq_true] at hp
  rcases hp with ⟨-, -, ⟨⟨-, h⟩, -⟩ | h⟩
  · exact Or.inr h
  · exact Or.inl h

theorem mov_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) :
    Placeable (.regular .W64 w (.mov (.mem m) (.regOrMem (.reg s)))) := by
  refine mov_moffs_placeable w s m false _ (fun _ => rfl) fun val hp => ?_
  rw [inScope_mov, isEncodable_mov_rm] at hp
  simp only [moffsOk, RegOrMem.ok, isMem, Bool.and_eq_true, Bool.or_eq_true] at hp
  rcases hp with ⟨-, -, ⟨⟨h, -⟩, -⟩ | h⟩
  · exact Or.inr h
  · exact Or.inl h

/-- `mov r, m` at a 32-bit address size, with a memory operand in scope there, has one row: the
ModRM one at 64 bits with a `67`; an absolute address, the only one with a `moffs` row, is out of
scope there. -/
theorem mov32_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.mov (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_rows32_one _ (some m) (row w (if w == .W8 then .MOV_GPR8_MEMb_1 else .MOV_GPRv_MEMv_1)
    [.ofReg d, .rmMem m]) (fun val => by
      rw [show rows (.regular .W32 w (.mov (.reg d) (.regOrMem (.mem m)))) val =
        rows32 (some m) (movRows val w (.reg d) (.regOrMem (.mem m))) from rfl]
      simp only [movRows, moffsRows_nil32 val d m true hm]) hm

/-- `mov m, r` at a 32-bit address size, like `mov32_rm_placeable`. -/
theorem mov32_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (.mov (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_rows32_one _ (some m) (row w (if w == .W8 then .MOV_MEMb_GPR8_1 else .MOV_MEMv_GPRv_1)
    [.ofReg s, .rmMem m]) (fun val => by
      rw [show rows (.regular .W32 w (.mov (.mem m) (.regOrMem (.reg s)))) val =
        rows32 (some m) (movRows val w (.mem m) (.regOrMem (.reg s))) from rfl]
      simp only [movRows, moffsRows_nil32 val s m false hm]) hm

end KrakenSDM.Spec
