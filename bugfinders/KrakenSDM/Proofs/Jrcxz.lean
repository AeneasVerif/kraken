module

public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.String

open Kraken.X64

/-!
# `jrcxz` and `jecxz`

Soundness and completeness of Kraken's `jrcxz l` (`E3 cb`, address size 64) and `jecxz l`
(`67 E3 cb`, address size 32) for every label and placement. The two forms, `JRCXZ_RELBRb` and
`JECXZ_RELBRb_1`, have the same generated code: both pass the decoded address size to
`Instr_JCXZ`, which branches when the low `address_size` bits of `RCX` are zero, through the same
`Relative_Branch_Wrap`/`Check_New_RIP`/`Branch_Near` as `Instr_Jcc` (`Proofs/Jcc.lean`).

As for `jcc`, soundness uses `SoundFor`'s user-space condition on Kraken's outcome for the spec's
fault on a non-canonical target (GAP-1). `jcxz` (address size 16) has no encoding in 64-bit mode
and is out of scope.
-/

@[expose] public section

namespace KrakenSDM.Spec

-- The spec's forms

/-- The body both forms share: fetch an 8-bit displacement, move `Next_IP` past it, and run
`Instr_JCXZ` at the decoded address size. -/
def jrcxzForm (d : Decode) : M Unit := do
  let operand_size := (64 : Int)
  let src := (Isa.Sign_Extend (← Mem_Fetch d.ip (8 : Int)) operand_size)
  if (Logic.not (Logic.not d.context.rex2_prefix_present)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write (d.ip + (1 : Int))
  Instr_JCXZ operand_size d.address_size d.context src

/-- The form for address size `aW a32`. -/
def jrcxzFormName (a32 : Bool) : FormName := if a32 then .JECXZ_RELBRb_1 else .JRCXZ_RELBRb

theorem jrcxz_form (a32 : Bool) : (jrcxzFormName a32).run = jrcxzForm := by
  cases a32 <;> rfl

theorem RCX_run (σ : St) : RCX.run σ = .ok (⟨64, σ.gpr Reg64.rcx.fin⟩, σ) := by
  simp [RCX, gprRead]; rfl

theorem is_zero_rcx (a32 : Bool) (v : BitVec 64) :
    Isa.Is_Zero (Sliceable.slice (⟨64, v⟩ : Bits) (0 : Int) (if a32 then (32 : Int) else 64)) =
      (v.setWidth (aW a32).bits == 0) := by
  cases a32 <;> simp [Isa.Is_Zero, Sliceable.slice_mk, aW, Width.bits] <;> rfl

-- The spec's step

/-- `jrcxzForm` at address size `aW a32` with the displacement `x` fetched: jump to `Next_IP + x`
when the low bits of `RCX` are zero (faulting with #GP if that is not canonical), else only
advance `Next_IP`. -/
theorem jrcxzForm_run (a32 : Bool) (σ : St) (h : Inv σ) (d : Decode) (ip : BitVec 64) (w : Nat) (x : BitVec w)
    (hip : d.ip = ⟨64, ip⟩) (hfetch : (Mem_Fetch d.ip 8).run σ = .ok (⟨w, x⟩, σ))
    (hrex2 : d.context.rex2_prefix_present = false) (hlock : d.context.lock_prefix_present = false)
    (has : d.address_size = if a32 then 32 else 64) :
    let nip := ip + BitVec.ofInt 64 1
    let t := nip + x.signExtend 64
    ∃ b, (Low t → b = true) ∧
      (jrcxzForm d).run σ =
        if (σ.gpr Reg64.rcx.fin).setWidth (aW a32).bits = 0 then
          (if b then .ok ((), { σ with nextIp := nip, rip := t, branchTaken := true }) else .exc 13)
        else .ok ((), { σ with nextIp := nip }) := by
  intro nip t
  obtain ⟨b, hb, hc⟩ := Is_Canonical_run { σ with nextIp := nip } (h.congr rfl rfl) t
  refine ⟨b, hb, ?_⟩
  rw [hip] at hfetch
  simp only [jrcxzForm, run_bind, hip, hfetch, Outcome.bind, hrex2, hlock, Logic.not, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, cond_LockPrefix_run]
  have hn : ({ w := 64, v := ip } : Bits) + (1 : Int) = ⟨64, nip⟩ := rfl
  have hx : Isa.Sign_Extend (Isa.Sign_Extend ⟨w, x⟩ 64) 64 = ⟨64, x.signExtend 64⟩ := by
    simp [Isa.Sign_Extend]
  have hcs : (Is_64Bit_Code_Segment σ.cs).run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  have hin : In_64Bit_Mode.run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  rw [hn, run_Next_IP_write]
  simp only [Outcome.bind, Instr_JCXZ, run_bind, RCX_run, has, is_zero_rcx]
  by_cases hz : (σ.gpr Reg64.rcx.fin).setWidth (aW a32).bits = 0
  · simp only [hz, beq_self_eq_true, ite_true]
    simp only [run_bind, run_Next_IP, Outcome.bind, hx, Relative_Branch_Wrap, hin, CS,
      run_get, run_pure, Check_New_RIP, hcs, Bits.add_mk, Logic.or, Bool.true_or, ite_true]
    rw [show nip + x.signExtend 64 = t from rfl, hc]
    cases b
    · rfl
    · simp only [Outcome.bind, Logic.not, Bool.not_true, Bool.false_eq_true, ite_false, run_pure, Branch_Near,
        run_bind, run_RIP_write, run_Branch_Taken_write, ite_true]
  · simp only [hz, beq_iff_eq, ite_false]
    rfl

-- The encoder's side

/-- What `encode` gives for `jrcxz l` at address size `aW a32`: `E3 cb`, with a `67` at 32 bits,
with `rel` the value of `relTo l`. -/
theorem encode_jrcxz (a32 : Bool) (w : Width) (l : Label) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular (aW a32) w (.jrcxz l)) choice val = some e) :
    ∃ rel, val (relTo l) = rel ∧ fitsSigned 8 rel.toInt ∧ e.form = jrcxzFormName a32 ∧
      e.fields.asz = a32 ∧ e.ipOffset = 1 + a32.toNat ∧
      e.bytes = (if a32 then [0x67] else []) ++ 0xE3 :: leBytes 1 (rel.toInt % 256).toNat := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  generalize hv : val (relTo l) = rel
  refine ⟨rel, rfl, ?_⟩
  cases a32
  · change r ∈ rows (.regular .W64 w (.jrcxz l)) val at hr
    rw [rows_jrcxz, hv] at hr; simp only [jrcxzRows] at hr
    split at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨by assumption, rfl, rfl, rfl, rfl⟩
    · simp at hr
  · change r ∈ rows (.regular .W32 w (.jrcxz l)) val at hr
    rw [rows_jrcxz32, hv] at hr; simp only [jrcxzRows] at hr
    split at hr
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      simp [Row.encode, Row.withAsz, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨by assumption, rfl, rfl, rfl, rfl⟩
    · simp at hr

/-- Kraken's `jrcxz` at address size `aW a32`: to the label if the low bits of `rcx` are zero,
else to the next instruction. -/
theorem interp_jrcxz [Labels] (a32 : Bool) (w : Width) (l : Label) {a : Int64} (ha : label! l = a)
    (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular (aW a32) w (.jrcxz l)) st p).All post ↔
      if (st.regs.get64 .rcx).setWidth (aW a32).bits = 0 then post ⟨st, a⟩ else post ⟨st, p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All, ha]
  rw [Reg64s.get_low]
  split <;> rename_i hc <;> simp only [beq_iff_eq] at hc
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; rfl

/-- The spec's step for `jrcxz l` at address size `aW a32`: `l` resolves to some `a`, and the spec
jumps there (faulting if `a` is not canonical) if the low bits of `RCX` are zero, and falls through
otherwise. -/
theorem jrcxz_step [Labels] (a32 : Bool) (w : Width) (l : Label) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular (aW a32) w (.jrcxz l)) choice (·.interp! p) = some e) (s : MachineData) (σ : St)
    (hs : Setting e s p σ) :
    ∃ a b, label! l = a ∧ (Low a.toBitVec → b = true) ∧
      Sdm.runAtA e p.lower.toBitVec σ = if (s.regs.get64 .rcx).setWidth (aW a32).bits = 0 then
        (if b then .ok ((), jccTaken σ p a) else .exc 13) else .ok ((), jccNext σ p) := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨rel, hv, hfit, hform, hasz, hip, hbytes⟩ := encode_jrcxz a32 w l choice _ e he
  rw [value_relTo] at hv
  generalize label! l = a at hv
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hlen := hplaced.len
  have hf := fetch_placed e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrip (1 + a32.toNat) 8
    (by rw [hbytes]; cases a32 <;> simp [leBytes]) (by cases a32 <;> decide)
  have htake : (e.bytes.drop (1 + a32.toNat)).take ((8 : Int) / 8).toNat = leBytes 1 (rel.toInt % 256).toNat := by
    rw [hbytes]; cases a32 <;> simp [leBytes]
  rw [htake, foldr_leBytes1] at hf
  have hs8 := sext 8 (by decide) (by decide) rel hfit
  simp only [show ((2 : Int) ^ 8) = 256 from rfl, show (2 : Nat) ^ 8 = 256 from rfl] at hs8
  have hd : (e.decodeA p.lower.toBitVec σ.ds).ip = ⟨64, p.lower.toBitVec + BitVec.ofNat 64 (1 + a32.toNat)⟩ := by
    simp [Enc.decodeA, Enc.decode, hip]
  obtain ⟨b, hb, hj⟩ := jrcxzForm_run a32 (resetStep σ) (Inv_resetStep σ hinv) (e.decodeA p.lower.toBitVec σ.ds)
    (p.lower.toBitVec + BitVec.ofNat 64 (1 + a32.toNat)) _ _ hd (by rw [hd]; exact hf) rfl rfl
    (by cases a32 <;> simp [Enc.decodeA, Enc.addressSize, hasz])
  have hnip : p.lower.toBitVec + BitVec.ofNat 64 (1 + a32.toNat) + BitVec.ofInt 64 1 = p.upper.toBitVec := by
    rw [hlen, hbytes]; cases a32 <;> simp [leBytes] <;> bv_omega
  have ht : p.upper.toBitVec + (BitVec.ofNat (8 * ((8 : Int) / 8).toNat) ((rel.toInt % 256).toNat % 256)).signExtend 64 =
      a.toBitVec := by
    change p.upper.toBitVec + (BitVec.ofNat 8 ((rel.toInt % 256).toNat % 256)).signExtend 64 = a.toBitVec
    rw [hs8, ← hv, Int64.toBitVec_sub]; bv_omega
  rw [hnip, ht] at hb hj
  refine ⟨a, b, rfl, hb, ?_⟩
  have hrcx : (resetStep σ).gpr Reg64.rcx.fin = s.regs.get64 .rcx := hrel.gpr .rcx
  simp only [Sdm.runAtA, step, hform, jrcxz_form, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hj, hrcx]
  by_cases hz : (s.regs.get64 .rcx).setWidth (aW a32).bits = 0 <;> simp only [hz, ite_true, ite_false]
  · cases b <;> rfl
  · rfl

-- The theorems

/-- Kraken's `jrcxz` (and `jecxz`, at a 32-bit address size) to a label is sound with respect to
Intel's spec, for any labels and wherever the instruction is placed: the spec jumps to the address
Kraken resolves the label to, exactly when the low bits of `rcx` are zero. `SoundFor`'s user-space
condition (GAP-1) rules out the spec's fault on a non-canonical target. -/
theorem jrcxz_sound (a32 : Bool) (w : Width) (l : Label) : SoundWrtSDM (.regular (aW a32) w (.jrcxz l)) := by
  intro _ p choice e he s σ post hs hk
  obtain ⟨a, b, ha, hb, hrun⟩ := jrcxz_step a32 w l p choice e he s σ hs
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  rw [interp_jrcxz a32 w l ha] at hk
  rw [Sdm.run_eqA _ _ _ e he p σ hinv hplaced hrel.pc (by cases a32 <;> rfl), hrun]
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

/-- Kraken's `jrcxz` and `jecxz` to a label are as precise as Intel's spec. -/
theorem jrcxz_complete (a32 : Bool) (w : Width) (l : Label) : CompleteWrtSDM (.regular (aW a32) w (.jrcxz l)) := by
  intro _ p choice e he s σ post hs hspec
  obtain ⟨a, b, ha, _, hrun⟩ := jrcxz_step a32 w l p choice e he s σ hs
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  rw [interp_jrcxz a32 w l ha]
  rw [Sdm.run_eqA _ _ _ e he p σ hinv hplaced hrel.pc (by cases a32 <;> rfl), hrun] at hspec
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

theorem jrcxz_matches (a32 : Bool) (w : Width) (l : Label) : MatchesSDM (.regular (aW a32) w (.jrcxz l)) :=
  MatchesSDM.ofBase (jrcxz_sound a32 w l) fun _ => jrcxz_complete a32 w l

/-- The one row of `jrcxz` at address size `aW a32`, with a zero displacement. -/
def jrcxzRow₀ (a32 : Bool) : Row := (row0 (jrcxzFormName a32) [.imm [0]]).withAsz a32

/-- `jrcxz` and `jecxz` to any label are placeable, at 2 and 3 bytes: wherever the label is within
8 bits of the end of the instruction. -/
theorem jrcxz_placeable (a32 : Bool) (w : Width) (l : Label) : Placeable (.regular (aW a32) w (.jrcxz l)) := by
  refine placeable_of_row _ (jrcxzRow₀ a32) fun val hp => ?_
  cases a32
  · change (Instr.regular .W64 w (.jrcxz l)).inScope && (Instr.regular .W64 w (.jrcxz l)).isEncodable val = true at hp
    rw [inScope_jrcxz, isEncodable_jrcxz, Bool.true_and] at hp; simp only [decide_eq_true_eq] at hp
    refine ⟨row0 .JRCXZ_RELBRb [.imm (leBytes 1 ((val (relTo l)).toInt % 256).toNat)], ?_, ?_, rfl⟩
    · change _ ∈ rows (.regular .W64 w (.jrcxz l)) val
      rw [rows_jrcxz]; simp [jrcxzRows, hp]
    · exact ⟨rfl, rfl, rfl, .cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil⟩
  · change (Instr.regular .W32 w (.jrcxz l)).inScope && (Instr.regular .W32 w (.jrcxz l)).isEncodable val = true at hp
    rw [inScope_jrcxz32, isEncodable_jrcxz32, Bool.true_and] at hp; simp only [decide_eq_true_eq] at hp
    refine ⟨(row0 .JECXZ_RELBRb_1 [.imm (leBytes 1 ((val (relTo l)).toInt % 256).toNat)]).withAsz true, ?_, ?_, rfl⟩
    · change _ ∈ rows (.regular .W32 w (.jrcxz l)) val
      rw [rows_jrcxz32]; simp [jrcxzRows, hp]
    · exact ⟨rfl, rfl, rfl, .cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil⟩

end KrakenSDM.Spec
