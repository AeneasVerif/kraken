module

public import KrakenSDM.Proofs.Placeable

/-!
# `jcc`

Soundness and completeness of Kraken's `jcc cc l` for every condition, label and placement, in both
encodings (`70+cc rel8` and `0F 80+cc rel32`). The first proved theorems whose instruction has a
label: the encoder writes `relTo l` (the label minus the end of the instruction) valued by Kraken's
own `ConstExpr.value`, and the proofs show the spec's target, `Next_IP` plus the sign-extended
displacement, is the address Kraken resolves `l` to.

The spec's `Instr_Jcc` faults when the target is not canonical. Kraken does not check this, so
soundness uses `SoundFor`'s user-space condition on Kraken's outcome (GAP-1): the target Kraken
reaches is below 2^47. Completeness needs nothing, since where the spec faults its hypothesis is false.
-/

@[expose] public section

namespace KrakenSDM.Spec

-- The spec's forms

/-- The body every generated `J*_RELBR{b,d}_0` form shares: fetch a `size`-bit displacement, move
`Next_IP` past its `n` bytes, and run `Instr_Jcc`. -/
def jccForm (size n : Int) (d : Decode) : M Unit := do
  let operand_size := (64 : Int)
  let cond := (Sliceable.slice d.opcode (0 : Int) (4 : Int))
  let src := (Isa.Sign_Extend (← Mem_Fetch d.ip size) operand_size)
  if (Logic.not (Logic.not d.context.rex2_prefix_present)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write (d.ip + n)
  Instr_Jcc operand_size d.context cond src

/-- Each condition's `rel8` form is `jccForm 8 1`. -/
theorem jcc_form_b (cc : CondCode) : cc.jccForm8.run = jccForm 8 1 := by
  cases cc <;> rfl

/-- Each condition's `rel32` form is `jccForm 32 4`. -/
theorem jcc_form_d (cc : CondCode) : cc.jccForm32.run = jccForm 32 4 := by
  cases cc <;> rfl

/-- Every `jcc rel8` form's encoding, with the condition in the opcode byte. -/
theorem jccForm8_encoding (cc : CondCode) :
    cc.jccForm8.encoding =
      { mandatoryPrefix := none, map := .Map_Legacy_0, opcode := 0x70 + cc.nibble, plusR := false,
        modrm := none, memory := false, operandSize := some 64, default64 := false } := by
  cases cc <;> rfl

/-- Every `jcc rel32` form's encoding, with the condition in the opcode byte. -/
theorem jccForm32_encoding (cc : CondCode) :
    cc.jccForm32.encoding =
      { mandatoryPrefix := none, map := .Map_Legacy_1, opcode := 0x80 + cc.nibble, plusR := false,
        modrm := none, memory := false, operandSize := some 64, default64 := false } := by
  cases cc <;> rfl

-- Canonical targets

/-- `Check_New_RIP`'s canonicality test returns some answer without changing the state, and accepts
low addresses, whatever the paging mode. -/
theorem Is_Canonical_run (σ : St) (h : Inv σ) (a : BitVec 64) :
    ∃ b, (Low a → b = true) ∧
      (Is_Canonical_Wrt_Paging_Mode ⟨64, a⟩ 0 (ignore_LAM := true)).run σ = .ok (b, σ) := by
  obtain ⟨hpg, hpae, hlme⟩ := pg_bits σ h
  simp only [Is_Canonical_Wrt_Paging_Mode, run_bind, CR0, CR4, IA32_EFER, CPUID_LAM, run_get, run_pure,
    Outcome.bind, hpg, hpae, hlme, IsaEq.eq_bits, decide_true, Logic.and_bool, Bool.and_true, Isa.assert,
    ite_true, Logic.not, IsaEq.eq_decide]
  have hp : ((liftM (pure ()) : M Unit).run σ) = .ok ((), σ) := run_lift_ok σ ()
  simp only [hp, Outcome.bind, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, run_bind, run_pure,
    run_get]
  by_cases hla : CR4_Type.LA57 ⟨64, σ.cr4⟩ = Isa.bv 1 0
  · simp only [hla, decide_true, ite_true, run_pure, Bool.and_self]
    exact ⟨_, canonical48_low a, rfl⟩
  · simp only [hla, decide_false, Bool.false_eq_true, ite_false, run_pure, Bool.and_self]
    exact ⟨_, canonical57_low a, rfl⟩

-- Conditions

theorem ofBool_eq_one (b : Bool) : (BitVec.ofBool b = 1#1) = (b = true) := by cases b <;> decide

theorem ofBool_eq_ofBool (a b : Bool) : (BitVec.ofBool a = BitVec.ofBool b) = (a = b) := by
  cases a <;> cases b <;> decide

theorem setWidth_one_lsb {n} (x : BitVec n) : x.setWidth 1 = BitVec.ofBool (x.getLsbD 0) := by
  simpa using BitVec.setWidth_one_ushiftRight x 0

/-- The spec's `Condition_Holds` on the condition nibble of `cc` is Kraken's `CondCode.interp` on
the flags `Rel` relates. -/
theorem Condition_Holds_run (cc : CondCode) (σ : St) :
    (Condition_Holds (Isa.bv 4 cc.nibble)).run σ = .ok (cc.interp (flagsOf σ.rflags), σ) := by
  simp only [Condition_Holds, RFLAGS, RFLAGS_Type.OF, RFLAGS_Type.CF,
    RFLAGS_Type.ZF, RFLAGS_Type.SF, RFLAGS_Type.PF,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl, show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl, IsaEq.eq_bits, decide_eq_true_eq]
  cases cc <;> simp (config := {decide := true}) [CondCode.interp, flagsOf, Isa.bv, Sliceable.slice, Logic.or,
    Logic.not, setWidth_one_lsb, ofBool_eq_one, ofBool_eq_ofBool]
  all_goals cases σ.rflags[7] <;> cases σ.rflags[11] <;> cases σ.rflags[6] <;> rfl

-- Kraken's side

/-- Kraken's `jcc` to a resolved label: jump to the label's address if the condition holds, else
fall through. -/
theorem interp_jcc [Labels] (w : Width) (cc : CondCode) (l : Label) {a : Int64} (ha : label? l = some a)
    (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.jcc cc l)) st p).All post ↔
      if cc.interp st.status then post ⟨st, a⟩ else post ⟨st, p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Effects.All, Kraken.Labels.label!_of_label? ha]
  split <;> rfl

/-- The constant the encoder writes is the label's offset from the end of the instruction. -/
theorem value_relTo [Labels] (l : Label) (p : Std.Rco Int64) :
    (relTo l).value p = (label? l).map (· - p.upper) := by
  simp only [relTo, ConstExpr.value]; cases label? l <;> rfl

-- The spec's step

/-- `jccForm` with the displacement `x` fetched: jump to `Next_IP + x` when the condition holds
(faulting with #GP if that is not canonical), else only advance `Next_IP`. -/
theorem jccForm_run (cc : CondCode) (σ : St) (h : Inv σ) (d : Decode) (size n : Int) (ip : BitVec 64) (w : Nat)
    (x : BitVec w) (hip : d.ip = ⟨64, ip⟩) (hfetch : (Mem_Fetch d.ip size).run σ = .ok (⟨w, x⟩, σ))
    (hrex2 : d.context.rex2_prefix_present = false) (hlock : d.context.lock_prefix_present = false)
    (hcond : Sliceable.slice d.opcode 0 4 = Isa.bv 4 cc.nibble) :
    let nip := ip + BitVec.ofInt 64 n
    let t := nip + x.signExtend 64
    ∃ b, (Low t → b = true) ∧
      (jccForm size n d).run σ =
        if cc.interp (flagsOf σ.rflags) then
          (if b then .ok ((), { σ with nextIp := nip, rip := t, branchTaken := true }) else .exc 13)
        else .ok ((), { σ with nextIp := nip }) := by
  intro nip t
  obtain ⟨b, hb, hc⟩ := Is_Canonical_run { σ with nextIp := nip } (h.congr rfl rfl) t
  refine ⟨b, hb, ?_⟩
  rw [hip] at hfetch
  simp only [jccForm, run_bind, hip, hfetch, Outcome.bind, hrex2, hlock, Logic.not, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, cond_LockPrefix_run, hcond]
  simp only [Instr_Jcc, run_bind, Outcome.bind, Condition_Holds_run]
  have hn : ({ w := 64, v := ip } : Bits) + n = ⟨64, nip⟩ := rfl
  have hx : Isa.Sign_Extend (Isa.Sign_Extend ⟨w, x⟩ 64) 64 = ⟨64, x.signExtend 64⟩ := by
    simp [Isa.Sign_Extend]
  have hcs : (Is_64Bit_Code_Segment σ.cs).run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  have hin : In_64Bit_Mode.run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  rw [hn, run_Next_IP_write]
  simp only [Outcome.bind]
  split
  · simp only [run_bind, run_Next_IP, Outcome.bind, hx, Relative_Branch_Wrap, hin, CS,
      run_get, run_pure, Check_New_RIP, hcs, Bits.add_mk, Logic.or, Bool.true_or, ite_true]
    rw [show nip + x.signExtend 64 = t from rfl, hc]
    cases b
    · rfl
    · simp only [Outcome.bind, Logic.not, Bool.not_true, Bool.false_eq_true, ite_false, run_pure, Branch_Near,
        run_bind, run_RIP_write, run_Branch_Taken_write, ite_true]
  · rfl

-- The encoder's side

/-- The decoder's condition nibble is `cc`'s, in both opcodes. -/
theorem nibble_slice_b (cc : CondCode) :
    Sliceable.slice (Isa.bv 8 (UInt8.ofNat (0x70 + cc.nibble)).toNat) 0 4 = Isa.bv 4 cc.nibble := by
  cases cc <;> rfl

theorem nibble_slice_d (cc : CondCode) :
    Sliceable.slice (Isa.bv 8 (UInt8.ofNat (0x80 + cc.nibble)).toNat) 0 4 = Isa.bv 4 cc.nibble := by
  cases cc <;> rfl

/-- What `encode` gives for `jcc cc l`: `70+cc rel8` or `0F 80+cc rel32`, with `rel` the value of
`relTo l`. -/
theorem encode_jcc (w : Width) (cc : CondCode) (l : Label) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.jcc cc l)) choice val = some e) :
    ∃ rel, val (relTo l) = some rel ∧ e.operandSize = 64 ∧
      ((fitsSigned 8 rel.toInt ∧ e.form.run = jccForm 8 1 ∧ e.ipOffset = 1 ∧
          e.fields.opcode = [UInt8.ofNat (0x70 + cc.nibble)] ∧
          e.bytes = UInt8.ofNat (0x70 + cc.nibble) :: leBytes 1 (rel.toInt % 256).toNat) ∨
       (fitsSigned 32 rel.toInt ∧ e.form.run = jccForm 32 4 ∧ e.ipOffset = 2 ∧
          e.fields.opcode = [0x0F, UInt8.ofNat (0x80 + cc.nibble)] ∧
          e.bytes = 0x0F :: UInt8.ofNat (0x80 + cc.nibble) :: leBytes 4 (rel.toInt % 2 ^ 32).toNat)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_jcc] at hr; simp only [jccRows] at hr
  cases hv : val (relTo l) with
  | none => simp [hv] at hr
  | some rel =>
    simp only [hv] at hr
    refine ⟨rel, rfl, ?_⟩
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · split at hr
      · simp only [List.mem_singleton] at hr
        subst hr
        have hrun := jcc_form_b cc
        simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
          jccForm8_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
        subst hm
        exact ⟨rfl, Or.inl ⟨by assumption, hrun, rfl, by simp, by simp⟩⟩
      · simp at hr
    · split at hr
      · simp only [List.mem_singleton] at hr
        subst hr
        have hrun := jcc_form_d cc
        simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
          jccForm32_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
        subst hm
        exact ⟨rfl, Or.inr ⟨by assumption, hrun, rfl, by simp, by simp⟩⟩
      · simp at hr

/-- The state after a taken `jcc` to `a`. -/
def jccTaken (σ : St) (p : Std.Rco Int64) (a : Int64) : St :=
  { resetStep σ with nextIp := p.upper.toBitVec, rip := a.toBitVec, branchTaken := true }

/-- The state after a `jcc` not taken. -/
def jccNext (σ : St) (p : Std.Rco Int64) : St :=
  { resetStep σ with nextIp := p.upper.toBitVec, rip := p.upper.toBitVec }

/-- The spec's step for a `jcc` encoding whose displacement `x`, fetched at offset `k`, sign-extends to
the label's offset `a - p.upper`. -/
theorem jcc_run_of (cc : CondCode) (e : Enc) (p : Std.Rco Int64) (σ : St) (s : MachineData) (a : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ) (size n : Int) (k w : Nat) (x : BitVec w)
    (hform : e.form.run = jccForm size n) (hk : e.ipOffset = k)
    (hfetch : (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ size).run (resetStep σ) =
      .ok (⟨w, x⟩, resetStep σ))
    (hx : x.signExtend 64 = (a - p.upper).toBitVec)
    (hnip : p.lower.toBitVec + BitVec.ofNat 64 k + BitVec.ofInt 64 n = p.upper.toBitVec)
    (hop : Sliceable.slice (e.decode p.lower.toBitVec σ.ds).opcode 0 4 = Isa.bv 4 cc.nibble) :
    ∃ b, (Low a.toBitVec → b = true) ∧
      Sdm.runAt e p.lower.toBitVec σ = if cc.interp s.status then
        (if b then .ok ((), jccTaken σ p a) else .exc 13) else .ok ((), jccNext σ p) := by
  obtain ⟨b, hb, hj⟩ := jccForm_run cc (resetStep σ) (Inv_resetStep σ hinv) (e.decode p.lower.toBitVec σ.ds) size n
    (p.lower.toBitVec + BitVec.ofNat 64 k) w x (by simp [Enc.decode, hk])
    (by rw [show (e.decode p.lower.toBitVec σ.ds).ip = ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ by
      simp [Enc.decode, hk]]; exact hfetch) rfl rfl hop
  have ht : p.upper.toBitVec + x.signExtend 64 = a.toBitVec := by
    rw [hx, Int64.toBitVec_sub]; bv_omega
  rw [hnip, ht] at hb hj
  refine ⟨b, hb, ?_⟩
  have hfl : flagsOf (resetStep σ).rflags = s.status := hrel.flags
  simp only [Sdm.runAt, step, hform, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hj, hfl]
  split
  · cases b
    · rfl
    · simp only [ite_true, Outcome.bind, run_Branch_Taken, ite_true]; rfl
  · simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, resetStep]
    rfl

/-- `jcc`'s step in the spec, for any encoding: it jumps to the label's address `a` when Kraken's
condition holds (faulting if `a` is not canonical), and falls through otherwise. -/
theorem jcc_step [Labels] (w : Width) (cc : CondCode) (l : Label) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (.jcc cc l)) choice (·.value p) = some e) (s : MachineData) (σ : St)
    (hs : Setting e s p σ) :
    ∃ a b, label? l = some a ∧ (Low a.toBitVec → b = true) ∧
      Sdm.runAt e p.lower.toBitVec σ = if cc.interp s.status then
        (if b then .ok ((), jccTaken σ p a) else .exc 13) else .ok ((), jccNext σ p) := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨rel, hv, _, hcase⟩ := encode_jcc w cc l choice _ e he
  rw [value_relTo] at hv
  cases ha : label? l with
  | none => simp [ha] at hv
  | some a =>
  simp only [ha, Option.map_some, Option.some.injEq] at hv
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hlen := hplaced.len
  rcases hcase with ⟨hfit, hform, hip, hop, hbytes⟩ | ⟨hfit, hform, hip, hop, hbytes⟩
  · have hf := fetch_placed e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrip 1 8
      (by rw [hbytes]; simp [leBytes]) (by decide)
    have htake : (e.bytes.drop 1).take ((8 : Int) / 8).toNat = leBytes 1 (rel.toInt % 256).toNat := by
      rw [hbytes]; simp [leBytes]
    rw [htake, foldr_leBytes1] at hf
    have hs8 := sext 8 (by decide) (by decide) rel hfit
    simp only [show ((2 : Int) ^ 8) = 256 from rfl, show (2 : Nat) ^ 8 = 256 from rfl] at hs8
    obtain ⟨b, hb, hrun⟩ := jcc_run_of cc e p σ s a hinv hrel 8 1 1 8 _ hform hip hf
      (by subst hv; exact hs8)
      (by rw [hlen, hbytes]; simp [leBytes]; bv_omega)
      (by simp only [Enc.decode, hop]; exact nibble_slice_b cc)
    exact ⟨a, b, rfl, hb, hrun⟩
  · have hf := fetch_placed e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrip 2 32
      (by rw [hbytes]; simp [leBytes]) (by decide)
    have htake : (e.bytes.drop 2).take ((32 : Int) / 8).toNat = leBytes 4 (rel.toInt % 2 ^ 32).toNat := by
      rw [hbytes]
      exact List.take_of_length_le (by simp [leBytes])
    rw [htake, foldr_leBytes4] at hf
    have hs32 := sext 32 (by decide) (by decide) rel hfit
    obtain ⟨b, hb, hrun⟩ := jcc_run_of cc e p σ s a hinv hrel 32 4 2 32 _ hform hip hf
      (by subst hv; exact hs32)
      (by rw [hlen, hbytes]; simp [leBytes]; bv_omega)
      (by simp only [Enc.decode, hop]; exact nibble_slice_d cc)
    exact ⟨a, b, rfl, hb, hrun⟩

-- The theorems

theorem jccTaken_ok (σ : St) (s : MachineData) (p : Std.Rco Int64) (a : Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, p.lower⟩ σ) : Inv (jccTaken σ p a) ∧ Rel ⟨s, a⟩ (jccTaken σ p a) :=
  ⟨hinv.congr rfl rfl, { hrel with pc := rfl }⟩

theorem jccNext_ok (σ : St) (s : MachineData) (p : Std.Rco Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, p.lower⟩ σ) : Inv (jccNext σ p) ∧ Rel ⟨s, p.upper⟩ (jccNext σ p) :=
  ⟨hinv.congr rfl rfl, { hrel with pc := rfl }⟩

/-- Kraken's `jcc` to a label is sound with respect to Intel's spec, for any labels and wherever
the instruction is placed: the spec jumps to the address Kraken resolves the label to, exactly
when Kraken's condition holds. `SoundFor`'s user-space condition (GAP-1) rules out the spec's fault
on a non-canonical target. -/
theorem jcc_sound (w : Width) (cc : CondCode) (l : Label) : SoundWrtSDM (.regular .W64 w (.jcc cc l)) := by
  intro _ p choice e he s σ post hs hk
  obtain ⟨a, b, ha, hb, hrun⟩ := jcc_step w cc l p choice e he s σ hs
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  rw [interp_jcc w cc l ha] at hk
  rw [Sdm.run_eq _ _ _ e he p σ hinv hplaced hrel.pc, hrun]
  split
  · rename_i hc
    simp only [hc, ite_true] at hk
    have hpost := hk
    rw [hb hpost.1]
    have := jccTaken_ok σ s p a hinv hrel
    exact ⟨this.1, rfl, _, this.2, hpost.2⟩
  · rename_i hc
    simp only [hc] at hk
    have := jccNext_ok σ s p hinv hrel
    exact ⟨this.1, rfl, _, this.2, hk.2⟩

/-- Kraken's `jcc` to a label is as precise as Intel's spec. -/
theorem jcc_complete (w : Width) (cc : CondCode) (l : Label) : CompleteWrtSDM (.regular .W64 w (.jcc cc l)) := by
  intro _ p choice e he s σ post hs hspec
  obtain ⟨a, b, ha, _, hrun⟩ := jcc_step w cc l p choice e he s σ hs
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  rw [interp_jcc w cc l ha]
  rw [Sdm.run_eq _ _ _ e he p σ hinv hplaced hrel.pc, hrun] at hspec
  split
  · rename_i hc
    simp only [hc, ite_true] at hspec
    cases b
    · exact absurd hspec (by simp [Outcome.All])
    · exact hspec _ (jccTaken_ok σ s p a hinv hrel).2
  · rename_i hc
    simp only [hc] at hspec
    exact hspec _ (jccNext_ok σ s p hinv hrel).2

-- Headline

theorem jcc_matches (w : Width) (cc : CondCode) (l : Label) : MatchesSDM (.regular .W64 w (.jcc cc l)) :=
  MatchesSDM.ofBase (jcc_sound w cc l) fun _ => jcc_complete w cc l

end KrakenSDM.Spec
