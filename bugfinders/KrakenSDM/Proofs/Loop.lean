module

public import KrakenSDM.Proofs.Jrcxz

open Kraken.X64

/-!
# `loop`, `loope` and `loopne`

Soundness and completeness of Kraken's `loop`, `loope` and `loopne` to a label (`E2 cb`, `E1 cb`,
`E0 cb`) at a 64-bit address size and, with a `67`, at a 32-bit one (`loopl`), for every label and
placement. Each has one form for every address size (`LOOP_RELBRb`, `LOOPE_RELBRb_2`,
`LOOPNE_RELBRb_2`), which runs `Instr_LOOP` at the decoded address size: decrement the low
`address_size` bits of `RCX`, branch if the result is nonzero (and ZF is set, for `loope`, or clear,
for `loopne`), through the same `Relative_Branch_Wrap`/`Check_New_RIP`/`Branch_Near` as `jcc`
(`Proofs/Jcc.lean`), then write the count back with `Write_RCX`, which at 32 bits clears the upper
half of `RCX`, as Kraken's `setReg` does.

`loope`/`loopne`'s decode check reads `Config::MODEP5`, which the environment fixes to false
(`TRUST.md`). As for `jcc`, soundness uses `SoundFor`'s user-space condition on Kraken's outcome for
the spec's fault on a non-canonical target (GAP-1). `loopw` (address size 16) has no encoding in
64-bit mode and is out of scope.
-/

@[expose] public section

namespace KrakenSDM.Spec

-- The spec's forms

/-- The spec's name for the condition of `loop c`. -/
def loopKind : Option ZfCond → Instruction_Loop_Type
  | none => .LOOP
  | some .e => .LOOPE
  | some .ne => .LOOPNE

/-- The body the three forms share (with `Config::MODEP5` false): fetch an 8-bit displacement, move
`Next_IP` past it, and run `Instr_LOOP` at the decoded address size. -/
def loopBody (k : Instruction_Loop_Type) (d : Decode) : M Unit := do
  let src := (Isa.Sign_Extend (← Mem_Fetch d.ip (8 : Int)) (8 : Int))
  if (Logic.not (Logic.not d.context.rex2_prefix_present)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write (d.ip + (1 : Int))
  Instr_LOOP k d.address_size (8 : Int) d.context src

theorem loop_form (c : Option ZfCond) : (loopForm c).run = loopBody (loopKind c) := by
  rcases c with _ | _ | _ <;> rfl


/-- Whether ZF lets `loop c` branch. -/
def zfOk : Option ZfCond → Bool → Bool
  | none, _ => true
  | some .e, z => z
  | some .ne, z => !z

/-- The count `loop` leaves in the low bits of `RCX` (whose value is `x`), at address size `aW a32`. -/
def loopCnt (a32 : Bool) (x : BitVec 64) : BitVec (aW a32).bits := cnt a32 x - 1

/-- `RCX` after `loop` at address size `aW a32`: the count written back, the upper half cleared at 32
bits. -/
def loopRcx (a32 : Bool) (x : BitVec 64) : BitVec 64 := wr (aW a32) x (loopCnt a32 x)

/-- Whether `loop c` branches, with `RCX` equal to `x` and ZF equal to `zf`. -/
def loopTake (c : Option ZfCond) (a32 : Bool) (x : BitVec 64) (zf : Bool) : Bool :=
  (loopCnt a32 x != 0) && zfOk c zf

theorem zf_eq_one (r : BitVec 64) :
    IsaEq.eq (RFLAGS_Type.ZF ⟨64, r⟩) (Isa.bv 1 0x1) = r.getLsbD 6 := by
  simp only [RFLAGS_Type.ZF, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, IsaEq.eq_bits]
  simp (config := {decide := true}) [Isa.bv, Sliceable.slice, setWidth_one_lsb, ofBool_eq_one]

theorem zf_eq_zero (r : BitVec 64) :
    IsaEq.eq (RFLAGS_Type.ZF ⟨64, r⟩) (Isa.bv 1 0x0) = !r.getLsbD 6 := by
  simp only [RFLAGS_Type.ZF, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, IsaEq.eq_bits]
  simp (config := {decide := true}) [Isa.bv, Sliceable.slice, setWidth_one_lsb]
  cases r[6] <;> decide


-- The spec's step

/-- `loopBody` at address size `aW a32` with the displacement `x` fetched: decrement the low bits
of `RCX`; if the count is nonzero and ZF allows it, jump to `Next_IP + x` (faulting with #GP if that
is not canonical); write the count back. -/
theorem loopBody_run (c : Option ZfCond) (a32 : Bool) (σ : St) (h : Inv σ) (d : Decode) (ip : BitVec 64)
    (x : BitVec 8) (hip : d.ip = ⟨64, ip⟩) (hfetch : (Mem_Fetch d.ip 8).run σ = .ok (⟨8, x⟩, σ))
    (hrex2 : d.context.rex2_prefix_present = false) (hlock : d.context.lock_prefix_present = false)
    (has : d.address_size = if a32 then 32 else 64) :
    let nip := ip + BitVec.ofInt 64 1
    let t := nip + x.signExtend 64
    let g := update σ.gpr Reg64.rcx.fin (loopRcx a32 (σ.gpr Reg64.rcx.fin))
    ∃ b, (Low t → b = true) ∧
      (loopBody (loopKind c) d).run σ =
        if loopTake c a32 (σ.gpr Reg64.rcx.fin) (σ.rflags.getLsbD 6) then
          (if b then .ok ((), { σ with nextIp := nip, rip := t, branchTaken := true, gpr := g }) else .exc 13)
        else .ok ((), { σ with nextIp := nip, gpr := g }) := by
  intro nip t g
  obtain ⟨b, hb, hc⟩ := Is_Canonical_run { σ with nextIp := nip } (h.congr rfl rfl) t
  refine ⟨b, hb, ?_⟩
  rw [hip] at hfetch
  simp only [loopBody, run_bind, hip, hfetch, Outcome.bind, hrex2, hlock, Logic.not, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, cond_LockPrefix_run]
  have hn : ({ w := 64, v := ip } : Bits) + (1 : Int) = ⟨64, nip⟩ := rfl
  have hx : Isa.Sign_Extend (Isa.Sign_Extend ⟨8, x⟩ 8) 64 = ⟨64, x.signExtend 64⟩ := by
    simp [Isa.Sign_Extend]
  have hcs : (Is_64Bit_Code_Segment σ.cs).run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  have hin : In_64Bit_Mode.run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  have has' : d.address_size = ((aW a32).bits : Nat) := by rw [has]; cases a32 <;> rfl
  rw [hn, run_Next_IP_write]
  simp only [Outcome.bind, Instr_LOOP, run_bind, RCX_run, has', slice_low]
  have hcnt : ({ w := (aW a32).bits, v := (σ.gpr Reg64.rcx.fin).setWidth (aW a32).bits } : Bits) - (1 : Int) =
      ⟨(aW a32).bits, loopCnt a32 (σ.gpr Reg64.rcx.fin)⟩ := by
    show (⟨_, _ - BitVec.ofInt _ 1⟩ : Bits) = _
    simp [loopCnt, cnt]
  rw [hcnt]
  by_cases hT : loopTake c a32 (σ.gpr Reg64.rcx.fin) (σ.rflags.getLsbD 6) = true
  · simp only [hT, ite_true]
    rcases c with _ | _ | _ <;>
      simp (config := {decide := true}) only [loopKind, IsaEq.eq_decide, ite_true, ite_false, Isa.Is_Zero,
        run_bind, RFLAGS, run_get, run_pure, Outcome.bind, zf_eq_one, zf_eq_zero, Logic.not_bool, Logic.and_bool,
        loopTake, zfOk, Bool.and_true, bne] at hT ⊢ <;> simp only [hT, ite_true] <;>
      simp only [run_bind, run_Next_IP, Outcome.bind, hx, Relative_Branch_Wrap, hin, CS,
        run_get, run_pure, Check_New_RIP, hcs, Bits.add_mk, Logic.or, Bool.true_or, ite_true] <;>
      rw [show nip + x.signExtend 64 = t from rfl, hc] <;>
      cases b <;>
      first
      | rfl
      | (simp only [Outcome.bind, Logic.not, Bool.not_true, Bool.false_eq_true, ite_false, run_pure, Branch_Near,
          run_bind, run_RIP_write, run_Branch_Taken_write, ite_true, Write_RCX_runA]
         rfl)
  · simp only [hT, Bool.false_eq_true, ite_false]
    rcases c with _ | _ | _ <;>
      simp (config := {decide := true}) only [loopKind, IsaEq.eq_decide, ite_true, ite_false, Isa.Is_Zero,
        run_bind, RFLAGS, run_get, run_pure, Outcome.bind, zf_eq_one, zf_eq_zero, Logic.not_bool, Logic.and_bool,
        loopTake, zfOk, Bool.and_true, bne] at hT ⊢ <;> simp only [hT, Bool.false_eq_true, ite_false, Write_RCX_runA] <;> rfl

-- The encoder's side

/-- The opcode byte of `loop c`. -/
def loopOpcode : Option ZfCond → UInt8
  | none => 0xE2
  | some .e => 0xE1
  | some .ne => 0xE0

/-- What `encode` gives for `loop c l` at address size `aW a32`: the opcode and the displacement,
with a `67` at 32 bits, with `rel` the value of `relTo l`. -/
theorem encode_loop (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular (aW a32) w (.loop c l)) choice val = some e) :
    ∃ rel, val (relTo l) = rel ∧ fitsSigned 8 rel.toInt ∧ e.form = loopForm c ∧
      e.fields.asz = a32 ∧ e.ipOffset = 1 + a32.toNat ∧
      e.bytes = (if a32 then [0x67] else []) ++ loopOpcode c :: leBytes 1 (rel.toInt % 256).toNat := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  generalize hv : val (relTo l) = rel
  refine ⟨rel, rfl, ?_⟩
  cases a32
  · change r ∈ rows (.regular .W64 w (.loop c l)) val at hr
    rw [rows_loop, hv] at hr; simp only [jrcxzRows] at hr
    split at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      rcases c with _ | _ | _ <;>
      simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, loopForm,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
      subst hm <;>
      exact ⟨by assumption, rfl, rfl, rfl, rfl⟩
    · simp at hr
  · change r ∈ rows (.regular .W32 w (.loop c l)) val at hr
    rw [rows_loop32, hv] at hr; simp only [jrcxzRows] at hr
    split at hr
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      rcases c with _ | _ | _ <;>
      simp [Row.encode, Row.withAsz, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        loopForm, form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
      subst hm <;>
      exact ⟨by assumption, rfl, rfl, rfl, rfl⟩
    · simp at hr

-- Kraken's side

/-- Kraken's state after `loop` at address size `aW a32`: `RCX` with its count decremented. -/
def loopK (a32 : Bool) (st : MachineData) : MachineData :=
  { st with regs := st.regs.set64 .rcx (loopRcx a32 (st.regs.get64 .rcx)) }

/-- Kraken's `loop c` at address size `aW a32`: decrement the count, and go to the label if it is
nonzero and ZF allows it, else to the next instruction. -/
theorem interp_loop [Labels] (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) {a : Int64}
    (ha : label! l = a) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular (aW a32) w (.loop c l)) st p).All post ↔
      if loopTake c a32 (st.regs.get64 .rcx) st.status.zf then post ⟨loopK a32 st, a⟩
      else post ⟨loopK a32 st, p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All, ha, MachineData.setReg]
  rw [Reg64s.get_low, Reg64s.set_low _ _ _ (aW_wide a32)]
  rcases c with _ | _ | _ <;> cases hT : loopTake _ a32 (st.regs.get64 .rcx) st.status.zf <;>
    simp only [loopTake, zfOk, loopCnt, cnt, Bool.and_true] at hT <;>
    simp only [hT, Bool.and_true, ite_true, ite_false, Bool.false_eq_true] <;> rfl

-- The spec's step

/-- The spec's state after a taken `loop` to `a`, `RCX` set to `v`. -/
def loopTaken (σ : St) (p : Std.Rco Int64) (a : Int64) (v : BitVec 64) : St :=
  { jccTaken σ p a with gpr := update (jccTaken σ p a).gpr Reg64.rcx.fin v }

/-- The spec's state after a `loop` not taken, `RCX` set to `v`. -/
def loopNext (σ : St) (p : Std.Rco Int64) (v : BitVec 64) : St :=
  { jccNext σ p with gpr := update (jccNext σ p).gpr Reg64.rcx.fin v }

/-- The spec's step for `loop c l` at address size `aW a32`: `l` resolves to some `a`; the spec
decrements the count and jumps there (faulting if `a` is not canonical) if the count is nonzero and
ZF allows it, and falls through otherwise. -/
theorem loop_step [Labels] (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) (p : Std.Rco Int64)
    (choice : Nat) (e : Enc) (he : encode (.regular (aW a32) w (.loop c l)) choice (·.interp! p) = some e)
    (s : MachineData) (σ : St) (hs : Setting e s p σ) :
    let v := loopRcx a32 (s.regs.get64 .rcx)
    ∃ a b, label! l = a ∧ (Low a.toBitVec → b = true) ∧
      Sdm.runAtA e p.lower.toBitVec σ = if loopTake c a32 (s.regs.get64 .rcx) s.status.zf then
        (if b then .ok ((), loopTaken σ p a v) else .exc 13) else .ok ((), loopNext σ p v) := by
  intro v
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨rel, hv, hfit, hform, hasz, hip, hbytes⟩ := encode_loop a32 w c l choice _ e he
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
  obtain ⟨b, hb, hj⟩ := loopBody_run c a32 (resetStep σ) (Inv_resetStep σ hinv) (e.decodeA p.lower.toBitVec σ.ds)
    (p.lower.toBitVec + BitVec.ofNat 64 (1 + a32.toNat)) _ hd (by rw [hd]; exact hf) rfl rfl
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
  have hzf : (resetStep σ).rflags.getLsbD 6 = s.status.zf := by rw [← hrel.flags]; rfl
  simp only [Sdm.runAtA, step, hform, loop_form, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hj, hrcx, hzf]
  cases hT : loopTake c a32 (s.regs.get64 .rcx) s.status.zf
  · rfl
  · cases b <;> rfl

theorem loopTaken_ok (a32 : Bool) (σ : St) (s : MachineData) (p : Std.Rco Int64) (a : Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, p.lower⟩ σ) :
    Inv (loopTaken σ p a (loopRcx a32 (s.regs.get64 .rcx))) ∧
      Rel ⟨loopK a32 s, a⟩ (loopTaken σ p a (loopRcx a32 (s.regs.get64 .rcx))) :=
  ⟨hinv.congr rfl rfl, rel_set64 _ _ _ (jccTaken_ok σ s p a hinv hrel).2 .rcx _⟩

theorem loopNext_ok (a32 : Bool) (σ : St) (s : MachineData) (p : Std.Rco Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, p.lower⟩ σ) :
    Inv (loopNext σ p (loopRcx a32 (s.regs.get64 .rcx))) ∧
      Rel ⟨loopK a32 s, p.upper⟩ (loopNext σ p (loopRcx a32 (s.regs.get64 .rcx))) :=
  ⟨hinv.congr rfl rfl, rel_set64 _ _ _ (jccNext_ok σ s p hinv hrel).2 .rcx _⟩

-- The theorems

/-- Kraken's `loop`, `loope` and `loopne` (and `loopl`, at a 32-bit address size) to a label are
sound with respect to Intel's spec, for any labels and wherever the instruction is placed: both
decrement the count alike, and the spec jumps to the address Kraken resolves the label to exactly
when Kraken does. `SoundFor`'s user-space condition (GAP-1) rules out the spec's fault on a
non-canonical target. -/
theorem loop_sound (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) :
    SoundWrtSDM (.regular (aW a32) w (.loop c l)) := by
  intro _ p choice e he s σ post hs hk
  obtain ⟨a, b, ha, hb, hrun⟩ := loop_step a32 w c l p choice e he s σ hs
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  rw [interp_loop a32 w c l ha] at hk
  rw [Sdm.run_eqA _ _ _ e he p σ hinv hplaced hrel.pc (by cases a32 <;> rfl), hrun]
  split
  · rename_i hc
    simp only [hc, ite_true] at hk
    have hpost := hk
    rw [hb hpost.1]
    have := loopTaken_ok a32 σ s p a hinv hrel
    exact ⟨this.1, rfl, _, this.2, hpost.2⟩
  · rename_i hc
    simp only [hc] at hk
    have := loopNext_ok a32 σ s p hinv hrel
    exact ⟨this.1, rfl, _, this.2, hk.2⟩

/-- Kraken's `loop`, `loope` and `loopne` to a label are as precise as Intel's spec. -/
theorem loop_complete (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) :
    CompleteWrtSDM (.regular (aW a32) w (.loop c l)) := by
  intro _ p choice e he s σ post hs hspec
  obtain ⟨a, b, ha, _, hrun⟩ := loop_step a32 w c l p choice e he s σ hs
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  rw [interp_loop a32 w c l ha]
  rw [Sdm.run_eqA _ _ _ e he p σ hinv hplaced hrel.pc (by cases a32 <;> rfl), hrun] at hspec
  split
  · rename_i hc
    simp only [hc, ite_true] at hspec
    cases b
    · exact absurd hspec (by simp [Outcome.All])
    · exact hspec _ (loopTaken_ok a32 σ s p a hinv hrel).2
  · rename_i hc
    simp only [hc] at hspec
    exact hspec _ (loopNext_ok a32 σ s p hinv hrel).2

-- Headline

theorem loop_matches (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) :
    MatchesSDM (.regular (aW a32) w (.loop c l)) :=
  MatchesSDM.ofBase (loop_sound a32 w c l) fun _ => loop_complete a32 w c l

/-- The one row of `loop c` at address size `aW a32`, with a zero displacement. -/
def loopRow₀ (a32 : Bool) (c : Option ZfCond) : Row := (row0 (loopForm c) [.imm [0]]).withAsz a32

/-- `loop`, `loope` and `loopne` to any label are placeable, at 2 and 3 bytes: wherever the label is
within 8 bits of the end of the instruction. -/
theorem loop_placeable (a32 : Bool) (w : Width) (c : Option ZfCond) (l : Label) :
    Placeable (.regular (aW a32) w (.loop c l)) := by
  refine placeable_of_row _ (loopRow₀ a32 c) fun val hp => ?_
  cases a32
  · change (Instr.regular .W64 w (.loop c l)).inScope && (Instr.regular .W64 w (.loop c l)).isEncodable val = true at hp
    rw [inScope_loop, isEncodable_loop, Bool.true_and] at hp; simp only [decide_eq_true_eq] at hp
    refine ⟨row0 (loopForm c) [.imm (leBytes 1 ((val (relTo l)).toInt % 256).toNat)], ?_, ?_, by rcases c with _ | _ | _ <;> rfl⟩
    · change _ ∈ rows (.regular .W64 w (.loop c l)) val
      rw [rows_loop]; simp [jrcxzRows, hp]
    · rcases c with _ | _ | _ <;> exact ⟨rfl, rfl, rfl, .cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil⟩
  · change (Instr.regular .W32 w (.loop c l)).inScope && (Instr.regular .W32 w (.loop c l)).isEncodable val = true at hp
    rw [inScope_loop32, isEncodable_loop32, Bool.true_and] at hp; simp only [decide_eq_true_eq] at hp
    refine ⟨(row0 (loopForm c) [.imm (leBytes 1 ((val (relTo l)).toInt % 256).toNat)]).withAsz true, ?_, ?_,
      by rcases c with _ | _ | _ <;> rfl⟩
    · change _ ∈ rows (.regular .W32 w (.loop c l)) val
      rw [rows_loop32]; simp [jrcxzRows, hp]
    · rcases c with _ | _ | _ <;> exact ⟨rfl, rfl, rfl, .cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil⟩

end KrakenSDM.Spec
