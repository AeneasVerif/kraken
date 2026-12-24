module

public import KrakenSDM.Proofs.AddMem
import all Kraken.Mem

open Kraken.X64

/-!
# `pop`

Soundness and completeness of Kraken's `pop`, at 64 and 16 bits (the sizes the encoder emits).

Into a register, in both encodings (`58+r` and `8F /0`): the spec reads the stack through the null
`SS` after writing `Next_IP`, then writes `RSP` and the register, in that order, as Kraken does: so
`pop rsp` leaves the popped value in `rsp` in both.

Into memory (`8F /0`), for every memory operand an assembler accepts: the store can fault after
the read succeeds (`MemStep`'s `Q`). The spec adds the pop's size to the address when the base is
`rsp` (`base_uses_rsp`); Kraken computes the address after `rsp` moves up (`memAddr_set_rsp`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The state after Intel's `pop` of `v` into the low `w` bits of register `d`, ending at `nip`. -/
def popPost (w : Width) (d : Reg64) (v : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  let g := update σ.gpr Reg64.rsp.fin (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes)
  { σ with
    gpr := update g d.fin (wr w (g d.fin) v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after `pop` of `v` into the low `w` bits of register `d`. -/
def popK (w : Width) (d : Reg64) (v : BitVec w.bits) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨({ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + BitVec.ofNat 64 w.bytes) }).setReg (.low d w) v, pc⟩

theorem pop_rel (w : Width) (hw : Wide w) (d : Reg64) (v : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (popPost w d v σ pc.toBitVec) ∧ Rel (popK w d v s pc) (popPost w d v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, ?_⟩
  refine { hrel with gpr := fun r => ?_, pc := rfl }
  simp only [popK, popPost, MachineData.setReg, update_fin, Reg64s.set_low _ _ w hw, Reg64s.get64_set64, hrel.gpr]

/-- Kraken's `pop r`: the load at `rsp` must succeed; then `rsp` moves up and the register gets the
value. -/
theorem interp_pop_r [Labels] (w : Width) (d : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.pop (.reg (.low d w)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (st.regs.get64 .rsp) w.bytes = some i ∧
      post (popK w d (BitVec.ofInt w.bits i) st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.load_eq, MachineData.set, Kraken.Effects.All]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (st.regs.get64 .rsp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Kraken.Effects.All, Option.some.injEq, exists_eq_left']; rfl

/-- What `encode` gives for `pop r`: 64 or 16 bits, `58+r` or `8F /0`. -/
theorem encode_pop_r (w : Width) (d : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.pop (.reg (.low d w)))) choice val = some e) :
    (w = .W64 ∨ w = .W16) ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ e.fields.rexB = d.num / 8 ∧
    ((e.form = .POP_GPRv_58_0 ∧ e.fields.opcode = setLow [0x58] d.num) ∨
     (e.form = .POP_GPRv_8F ∧ e.fields.modrm = some (3, 0, d.num % 8))) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, popRows] at hr
  cases w <;> simp (config := {decide := true}) only [ite_false, ite_true, List.not_mem_nil, List.mem_cons,
    or_false] at hr
  all_goals
    rcases hr with rfl | rfl <;>
    simp [Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofRm, Place.ofOpReg, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) [setLow] <;> omega

/-- The register a `+r` opcode byte names. -/
theorem opcode_low (d : Reg64) (b : UInt8) :
    Sliceable.slice (Isa.bv 8 (((setLow [b] d.num).getLast?.getD 0).toNat)) (0 : Int) (3 : Int) =
      Isa.bv 3 (d.num % 8) := by
  simp [setLow, Isa.bv, Sliceable.slice_mk]
  apply BitVec.eq_of_toNat_eq; simp

/-- The spec's `Instr_POP` in 64-bit mode: a read at `RSP` through the null `SS`, and `RSP` plus the
size. -/
theorem Instr_POP_run (w : Width) (hw : Wide w) (τ : St) (h : Inv τ) :
    (Instr_POP (w.bits : Int)).run τ =
      ((Logical_Mem_Read (Null_Segment τ.ss) ⟨64, τ.gpr Reg64.rsp.fin⟩ (w.bits : Int)).run τ).bind fun r =>
        .ok ((r.1, ⟨64, τ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes⟩), r.2) := by
  have h64 := In64 τ h.longMode.2 h.cs64
  have hstk : τ.ss.is_stack = true := h.dataSegs.2.2
  simp only [Instr_POP, Pop_Stack, Stack_Address_Size, run_bind, SS, RSP, gprRead, run_get, run_pure, Outcome.bind,
    hstk, Isa.assert, ite_true]
  have hp : ((liftM (pure ()) : M Unit).run τ) = .ok ((), τ) := run_lift_ok τ ()
  have hz : ∀ x : Bits, x.w = 64 → Isa.Zero_Extend (Sliceable.slice x (0 : Int) (64 : Int)) (64 : Int) = x := by
    rintro ⟨_, x⟩ rfl; simp [Isa.Zero_Extend, Sliceable.slice_mk]
  cases w <;> first | exact absurd hw id | skip
  all_goals
    simp (config := {decide := true}) only [Width.bits, IsaEq.eq_decide, ite_true, hp, Outcome.bind, h64, Isa.div,
      run_lift_ok, ite_false]
    rw [hz _ rfl, hz _ rfl, Outcome.bind_assoc]
    rfl

theorem Write_RSP_run (σ : St) (v : BitVec 64) :
    (Write_RSP ⟨64, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rsp.fin v }) := by
  simp [Write_RSP, RSP_write, RSP, gprRead, gprWrite, Merge_GPR]; rfl

/-- The state in which `pop` reads the stack: the start of the step with `Next_IP` written. -/
def popStart (σ : St) (nip : BitVec 64) : St := { resetStep σ with nextIp := nip }

theorem popStart_inv (σ : St) (nip : BitVec 64) (h : Inv σ) : Inv (popStart σ nip) :=
  h.congr rfl rfl

theorem popStart_rel (st : MachineState) (σ : St) (nip : BitVec 64) (h : Rel st σ) : Rel st (popStart σ nip) :=
  { h with }

/-- What `pop r` does once the stack has been read. -/
def popTail (d : Reg64) (rsp : BitVec 64) (n : Nat) (r : Bits) : M Unit := do
  Write_RSP ⟨64, rsp + BitVec.ofNat 64 n⟩
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem popTail_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64) (v : BitVec w.bits) :
    (popTail d (σ.gpr Reg64.rsp.fin) w.bytes ⟨w.bits, v⟩).run (popStart σ nip) = .ok ((), popPost w d v σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [popTail, run_bind, Write_RSP_run, Outcome.bind]
  rw [Write_GPR_run_w { popStart σ nip with gpr := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `pop r` (`58+r`), up to the stack read. -/
theorem POP_58_step (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hop : e.fields.opcode = setLow [0x58] d.num) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.POP_GPRv_58_0 (e.decode pc σ.ds))).run σ =
      ((Logical_Mem_Read (Null_Segment σ.ss) ⟨64, σ.gpr Reg64.rsp.fin⟩ (w.bits : Int)).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))).bind fun r =>
          (popTail d (σ.gpr Reg64.rsp.fin) w.bytes r.1).run r.2 := by
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++
      Sliceable.slice (e.decode pc σ.ds).opcode (0 : Int) (3 : Int) = idx d := by
    simp only [Enc.decode, Enc.context, hop, hb, opcode_low d 0x58, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.POP_GPRv_58_0, hd, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0, nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Instr_POP_run w hw _ (popStart_inv σ _ h)]
  simp only [Outcome.bind_assoc, Outcome.bind, popTail, run_bind]
  rfl

/-- The spec's `pop r/m` (`8F /0`), register form, up to the stack read. -/
theorem POP_8F_step (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 0, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.POP_GPRv_8F (e.decode pc σ.ds))).run σ =
      ((Logical_Mem_Read (Null_Segment σ.ss) ⟨64, σ.gpr Reg64.rsp.fin⟩ (w.bits : Int)).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))).bind fun r =>
          (popTail d (σ.gpr Reg64.rsp.fin) w.bytes r.1).run r.2 := by
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.POP_GPRv_8F, hd, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0, nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Instr_POP_run w hw _ (popStart_inv σ _ h)]
  simp only [Outcome.bind_assoc, Outcome.bind, popTail, run_bind]
  rfl

/-- Kraken's `pop r` matches Intel's spec, at every width the encoder emits (64 and 16 bits), in
both encodings. -/
theorem pop_r_matches (w : Width) (d : Reg64) : MatchesSDM (.regular .W64 w (.pop (.reg (.low d w)))) := by
  refine matches_of_mem _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hw, ho, hlen, hb, hcase⟩ := encode_pop_r w d choice _ e he
  have hw : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrsp : σ.gpr Reg64.rsp.fin = s₀.regs.get64 .rsp := hrel.gpr .rsp
  have hstep : Sdm.runAt e p.lower.toBitVec σ =
      ((Logical_Mem_Read (Null_Segment σ.ss) ⟨64, s₀.regs.get64 .rsp⟩ (w.bits : Int)).run
        (popStart σ p.upper.toBitVec)).bind fun r => (popTail d (σ.gpr Reg64.rsp.fin) w.bytes r.1).run r.2 := by
    rw [← hrsp, ← hu]
    rcases hcase with ⟨hf, hop⟩ | ⟨hf, hrm⟩
    · simp only [Sdm.runAt, hf]; exact POP_58_step w hw d σ hinv _ e hop hb ho
    · simp only [Sdm.runAt, hf]; exact POP_8F_step w hw d σ hinv _ e hrm hb ho
  have hK : ∀ post, (Kraken.run (.regular .W64 w (.pop (.reg (.low d w)))) s₀ p).All post ↔
      ∃ v, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp) w.bytes = some v ∧
        Pick.all false (fun _ => post (popK w d (BitVec.ofInt w.bits v) s₀ p.upper)) :=
    fun post => interp_pop_r w d s₀ p post
  have hT : ∀ v, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp) w.bytes = some v →
      ((popTail d (σ.gpr Reg64.rsp.fin) w.bytes ⟨w.bits, BitVec.ofInt w.bits v⟩).run
        (popStart σ p.upper.toBitVec)).Picks false
        (fun _ => ((), popPost w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec)) ∧
      ∀ _ : Bool, Inv (popPost w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec) ∧
        (popPost w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec).fixed = σ.fixed ∧
        Rel (popK w d (BitVec.ofInt w.bits v) s₀ p.upper) (popPost w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec) := by
    intro v _
    have hr := pop_rel w hw d (BitVec.ofInt w.bits v) s₀ σ p.upper _ hinv hrel
    refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [popTail_run w hw d σ hinv]
    exact Outcome.picks_ok false fun _ => ((), popPost w d (BitVec.ofInt w.bits v) σ p.upper.toBitVec)
  exact ⟨popStart σ p.upper.toBitVec, w, Null_Segment σ.ss, s₀.regs.get64 .rsp, .Memory_Read,
    popTail d (σ.gpr Reg64.rsp.fin) w.bytes, false, _, _, popStart_inv σ _ hinv, popStart_rel _ σ _ hrel,
    ⟨rfl, hinv.dataSegs.2.1⟩, rfl, hstep, hK, hT⟩

theorem pop_r_placeable (w : Width) (d : Reg64) : Placeable (.regular .W64 w (.pop (.reg (.low d w)))) :=
  placeable_of_noMem _ (popRows w (.reg (.low d w))) (fun _ => rfl) (by cases w <;> rows_noMem [popRows])

/-- An encodable memory operand's index is not `rsp`. -/
theorem memFields_idx (val : Val) (wide : Bool) (m : AddrExpr) (f : Nat × Nat × Nat × Nat × List UInt8)
    (h : memFields val wide m = some f) (c : Width) : m.idx ≠ some ⟨.rsp, c⟩ := by
  obtain ⟨base, idx, disp⟩ := m
  rintro rfl
  simp only [memFields] at h
  generalize hv : val disp = d
  simp only [hv] at h
  by_cases hf : fitsSigned 32 d.toInt = true
  · rcases base with _ | _ | _ <;> simp [hf, guard, failure, noBaseFields] at h <;> simp [show (Reg64.rsp != Reg64.rsp) = false from rfl, show (Reg64.rsp == Reg64.rsp) = true from rfl] at h
  · simp [hf, guard, failure] at h

/-- `memAddr` after `rsp` moves up by `n`: moved by `n` exactly when the base is `rsp`. -/
theorem memAddr_set_rsp (regs : Reg64s) (upper : BitVec 64) (m : AddrExpr) (d : Int64) (n : BitVec 64)
    (hidx : ∀ c, m.idx ≠ some ⟨.rsp, c⟩) :
    memAddr (regs.set64 .rsp (regs.get64 .rsp + n)).get64 upper m d =
      if usesRsp m then memAddr regs.get64 upper m d + n else memAddr regs.get64 upper m d := by
  obtain ⟨base, idx, disp⟩ := m
  have hi : ∀ i c, idx = some ⟨i, c⟩ → i ≠ .rsp := fun i c he hr => hidx c (by subst hr; exact he)
  rcases base with _ | b | _ <;> rcases idx with _ | ⟨i, c⟩ <;>
    simp only [memAddr, usesRsp, Reg64s.get64_set64, reduceCtorEq, decide_false, ite_false, Option.some.injEq,
      RegOrRip.reg.injEq, decide_eq_true_eq] <;>
    (try simp only [hi i c rfl, ite_false]) <;>
    (try by_cases hb : b = .rsp) <;> simp only [hb, ite_true, ite_false] <;> ac_rfl

/-- The spec's `pop m` store address at address size `aw`: when the base is `rsp` (`u`), moved up
by the pop's size `n`, within `aw` bits. -/
def popEA (aw : Width) (addr : BitVec 64) (u : Bool) (n : Nat) : BitVec 64 :=
  if u then ((addr + BitVec.ofNat 64 n).setWidth aw.bits).setWidth 64 else addr

@[simp] theorem popEA_W64 (addr : BitVec 64) (u : Bool) (n : Nat) :
    popEA .W64 addr u n = if u then addr + BitVec.ofNat 64 n else addr := by
  simp [popEA, Width.bits]

/-- `memAddr_set_rsp` at address size `aw`: Kraken's address after `rsp` moves up by `n` is the
spec's adjusted one (`popEA`), within `aw` bits. -/
theorem memAddrA_set_rsp (aw : Width) (haw : AddrW aw) (regs : Reg64s) (upper : BitVec 64) (m : AddrExpr)
    (d : Int64) (n : Nat) (hidx : ∀ c, m.idx ≠ some ⟨.rsp, c⟩) :
    memAddrA aw (regs.set64 .rsp (regs.get64 .rsp + BitVec.ofNat 64 n)).get64 upper m d =
      popEA aw (memAddrA aw regs.get64 upper m d) (usesRsp m) n := by
  simp only [memAddrA, popEA]
  rw [memAddr_set_rsp _ _ m d _ hidx]
  cases usesRsp m
  · rfl
  · simp only [ite_true]
    congr 1
    rcases haw with rfl | rfl
    · apply BitVec.eq_of_toNat_eq
      simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add]
      omega
    · simp [Width.bits]


/-- Kraken's state after `pop` of `v` into memory at `A`: `rsp` moves up, then the store. -/
def popMemK (w : Width) (A : BitVec 64) (v : BitVec w.bits) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + BitVec.ofNat 64 w.bytes),
            dmem := Mem.storeInt s.dmem A w.bytes v.toInt }, pc⟩

/-- Kraken's `pop m` at address size `aw`: the load at `rsp` (64 bits wide at either address size)
must succeed, and so must the store at the address computed after `rsp` moves up. -/
theorem interp_pop_m [Labels] (aw : Width) (w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.pop (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (st.regs.get64 .rsp) w.bytes = some i ∧
      (∃ j, Mem.loadInt st.dmem (memAddrA aw (st.regs.set64 .rsp (st.regs.get64 .rsp + BitVec.ofNat 64 w.bytes)).get64
        p.upper.toBitVec m d) w.bytes = some j) ∧
      Pick.all false (fun _ => post (popMemK w (memAddrA aw (st.regs.set64 .rsp (st.regs.get64 .rsp +
        BitVec.ofNat 64 w.bytes)).get64 p.upper.toBitVec m d) (BitVec.ofInt w.bits i) st p.upper)) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.load_eq, MachineData.set, Kraken.Effects.All]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (st.regs.get64 .rsp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store_eq,
      Kraken.Effects.All_require_write_access]
    split
    · rename_i j hj; simp only [Kraken.Effects.All, Pick.all, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
    · rename_i hj; simp [Kraken.Effects.All, hj]


/-- What `pop m` does once the stack has been read, at address size `aw`: the spec's address
adjustment when the base is `rsp` (`u`), the store, and `RSP`. -/
def popMemTail (aw : Width) (seg : Segment) (addr : BitVec 64) (u : Bool) (rsp' : BitVec 64) (r : Bits) :
    M Unit := do
  let pop_rsp_delta := (⟨64, rsp'⟩ : Bits) - (← RSP)
  let pop_ea := if u then Isa.Zero_Extend (Sliceable.slice ((⟨64, addr⟩ : Bits) + pop_rsp_delta) (0 : Int)
    (aw.bits : Int)) (64 : Int) else ⟨64, addr⟩
  Logical_Mem_Write seg pop_ea r
  Write_RSP ⟨64, rsp'⟩
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after Intel's `pop` of `v` into memory at `A`, ending at `nip`. -/
def popMemPost (w : Width) (A : BitVec 64) (v : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes A (wbytes w.bytes v)
    gpr := update σ.gpr Reg64.rsp.fin (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- The spec's `pop m` address: moved up by the pop's size when the base is `rsp` (`popEA`). -/
theorem popMemTail_ea (aw : Width) (σ : St) (seg : Segment) (addr : BitVec 64) (u : Bool) (n : Nat) (r : Bits)
    (rsp : BitVec 64) (hr : σ.gpr Reg64.rsp.fin = rsp) :
    (popMemTail aw seg addr u (rsp + BitVec.ofNat 64 n) r).run σ =
      (do Logical_Mem_Write seg ⟨64, popEA aw addr u n⟩ r
          Write_RSP ⟨64, rsp + BitVec.ofNat 64 n⟩
          unless (← Branch_Taken) do RIP_write (← Next_IP)).run σ := by
  have hd : (⟨64, rsp + BitVec.ofNat 64 n⟩ : Bits) - ⟨64, σ.gpr 4⟩ = ⟨64, BitVec.ofNat 64 n⟩ := by
    rw [show σ.gpr 4 = rsp from hr]
    show (⟨64, rsp + BitVec.ofNat 64 n - rsp.setWidth 64⟩ : Bits) = _
    simp only [BitVec.setWidth_eq]; congr 1; rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  simp only [popMemTail, run_bind, RSP, gprRead, run_get, run_pure, Outcome.bind, hd]
  cases u
  · rfl
  · simp only [ite_true, popEA]
    rw [show (⟨64, addr⟩ : Bits) + (⟨64, BitVec.ofNat 64 n⟩ : Bits) = ⟨64, addr + BitVec.ofNat 64 n⟩ by
      show (⟨64, addr + (BitVec.ofNat 64 n).setWidth 64⟩ : Bits) = _; simp, slice_low]
    simp [Isa.Zero_Extend]


/-- The spec's `pop m` tail stores where Kraken's load succeeds. -/
theorem popMemTail_det (aw : Width) (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (nip : BitVec 64) (seg : Segment) (hseg : NullData seg) (addr : BitVec 64)
    (u : Bool) (j : Int)
    (hload : Mem.loadInt dmem (popEA aw addr u w.bytes) w.bytes = some j)
    (v : BitVec w.bits) :
    ((popMemTail aw seg addr u (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes) ⟨w.bits, v⟩).run
      (popStart σ nip)).Det ((), popMemPost w (popEA aw addr u w.bytes) v σ nip) := by
  rw [popMemTail_ea aw (popStart σ nip) _ _ _ _ _ (σ.gpr Reg64.rsp.fin) rfl]
  simp only [run_bind]
  refine (Logical_Mem_Write_det_w w _ (popStart_inv σ nip h) dmem hm hlow seg hseg _ j hload v).bind_det ?_
  simp only [Write_RSP_run, Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `pop m` tail faults where Kraken's load fails. -/
theorem popMemTail_fault (aw : Width) (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (nip : BitVec 64) (seg : Segment) (hseg : NullData seg) (addr : BitVec 64) (u : Bool)
    (hload : Mem.loadInt dmem (popEA aw addr u w.bytes) w.bytes = none)
    (v : BitVec w.bits) (P : Unit × St → Prop) :
    ¬ ((popMemTail aw seg addr u (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes) ⟨w.bits, v⟩).run
      (popStart σ nip)).All P := by
  rw [popMemTail_ea aw (popStart σ nip) _ _ _ _ _ (σ.gpr Reg64.rsp.fin) rfl]
  simp only [run_bind]
  rw [Outcome.All_bind]
  exact Logical_Mem_Write_fault_w w _ (popStart_inv σ nip h) dmem hm seg hseg _ hload v _

theorem popMem_rel (w : Width) (A : BitVec 64) (v : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A w.bytes = some j) :
    Inv (popMemPost w A v σ pc.toBitVec) ∧ Rel (popMemK w A v s pc) (popMemPost w A v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  refine { hrel with gpr := fun r => ?_, pc := rfl, mem := ?_, memLow := ?_ }
  · simp only [popMemK, popMemPost, update_fin, Reg64s.get64_set64, hg]
  · simp only [popMemPost, popMemK, Mem.storeInt, hm, wbytes_eq_w]
  · simp only [popMemK, Mem.storeInt]
    exact low_storeBytes s.dmem hlow A w.bytes j hload _ (Int.toBytes_length _ _)


/-- The rows of `pop m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem pop_m_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.pop (.mem m))) val) :
    r ∈ (popRows w (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · simp only [instr_eqns] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · simp only [instr_eqns] at hr
    have : (popRows w (.mem m)).map (·.withAsz false) = popRows w (.mem m) := by
      unfold popRows; split <;> rfl
    rw [show (Width.W64 == Width.W32) = false from rfl, this]; exact hr

/-- What `encode` gives for `pop m` at address size `aw`: 64 or 16 bits, `8F /0` with `m` in
`ModRM.r/m`, and a `67` exactly at 32. -/
theorem encode_pop_m {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.pop (.mem m))) choice val = some e) :
    (w = .W64 ∨ w = .W16) ∧ e.form = .POP_MEMv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 0, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := pop_m_rows haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [popRows] at hr
  cases w <;> simp (config := {decide := true}) only [ite_false, ite_true, List.not_mem_nil, List.mem_cons,
    List.map_cons, List.map_nil, or_false] at hr
  all_goals
    subst hr
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 0) trivial m [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, row64, formRow, FormName.digits, form_encoding], rfl⟩) e he
    refine ⟨by simp, by simp [hf, Row.withAsz, row64, formRow],
      by simp (config := {decide := true}) [ho, Row.withAsz, row64, formRow, FormEncoding.sizeFor, form_encoding],
      by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩


/-- The spec's `pop m` (`8F /0`), up to the stack read, at address size `aw` (with a `67` exactly
at 32; the stack read uses the 64-bit `rsp` either way). -/
theorem POP_MEMv_step (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 0, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.POP_MEMv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read (Null_Segment σ.ss) ⟨64, σ.gpr Reg64.rsp.fin⟩ (w.bits : Int)).run (popStart σ nip)).bind
          fun r => (popMemTail aw seg addr u (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes) r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.POP_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false]
  simp only [run_bind, Outcome.bind_assoc, run_Next_IP_write, Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Instr_POP_run w hw _ (popStart_inv σ _ h)]
  simp only [Outcome.bind_assoc, Outcome.bind, popMemTail, run_bind]
  rfl


/-- Kraken's `pop m` matches Intel's spec, at 64 and 16 bits, for every memory operand an assembler
accepts, at either address size, `rsp`-based ones included (both compute the address after `rsp`
moves up, within the address size: `memAddrA_set_rsp`). -/
theorem pop_m_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.pop (.mem m))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_pop_m haw w m choice _ e he
  have hw : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := POP_MEMv_step w hw σ hinv p.lower.toBitVec e md rm hrm ho haw hasz _ _ hEA
  have hrsp : σ.gpr Reg64.rsp.fin = s₀.regs.get64 .rsp := hrel.gpr .rsp
  have hA : memAddrA aw (s₀.regs.set64 .rsp (s₀.regs.get64 .rsp + BitVec.ofNat 64 w.bytes)).get64
      p.upper.toBitVec m d = popEA aw (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) w.bytes :=
    memAddrA_set_rsp aw haw _ _ m d _ (memFields_idx _ _ m _ hm)
  generalize hA' : popEA aw (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) w.bytes = A at hA
  have hK : ∀ post, (Kraken.run (.regular aw w (.pop (.mem m))) s₀ p).All post ↔
      ∃ v, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp) w.bytes = some v ∧
        (∃ j, Mem.loadInt s₀.dmem A w.bytes = some j) ∧
        Pick.all false (fun _ => post (popMemK w A (BitVec.ofInt w.bits v) s₀ p.upper)) := by
    intro post; rw [interp_pop_m aw w m s₀ p d (hd ▸ rfl) post, hA]
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read (Null_Segment σ.ss) ⟨64, s₀.regs.get64 .rsp⟩ (w.bits : Int)).run
        (popStart σ p.upper.toBitVec)).bind fun r =>
        (popMemTail aw seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m)
          (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes) r.1).run r.2 := by
    rw [← hrsp]; simp only [Sdm.runAtA, hform]; exact hstep
  refine ⟨popStart σ p.upper.toBitVec, w, Null_Segment σ.ss, s₀.regs.get64 .rsp, .Memory_Read,
    fun r => popMemTail aw seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m)
      (σ.gpr Reg64.rsp.fin + BitVec.ofNat 64 w.bytes) r,
    ∃ j, Mem.loadInt s₀.dmem A w.bytes = some j, false,
    fun v _ => popMemPost w A (BitVec.ofInt w.bits v) σ p.upper.toBitVec,
    fun v _ => popMemK w A (BitVec.ofInt w.bits v) s₀ p.upper,
    popStart_inv σ _ hinv, popStart_rel _ σ _ hrel, ⟨rfl, hinv.dataSegs.2.1⟩, rfl, hrun, hK,
    fun v _ => ⟨fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩⟩
  · cases hl : Mem.loadInt s₀.dmem A w.bytes with
    | some j => exact absurd ⟨j, hl⟩ hQ
    | none =>
      rw [← hA'] at hl
      exact popMemTail_fault aw w σ hinv s₀.dmem hrel.mem _ seg hseg _ _ hl _ P
  · have hr := popMem_rel w A (BitVec.ofInt w.bits v) s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [← hA'] at hj
    have hdet := popMemTail_det aw w σ hinv s₀.dmem hrel.mem hrel.memLow p.upper.toBitVec seg hseg _ _ j hj
      (BitVec.ofInt w.bits v)
    rw [hA'] at hdet
    exact hdet.all P

theorem pop_m_placeable (w : Width) (hw : w = .W64 ∨ w = .W16) (m : AddrExpr) :
    Placeable (.regular .W64 w (.pop (.mem m))) := by
  rcases hw with rfl | rfl <;> exact placeable_of_one_row _ (row64 _ .POP_MEMv [.rmMem m]) fun _ => rfl

/-- Every `pop` at a 32-bit address size has `MatchesSDM` and `Placeable`: into a memory operand in
scope there (`memInScope32`), at 64 or 16 bits, it has the row at 64 bits with a `67`, and
otherwise none. -/
theorem pop32_proved (w : Width) (dst : Dst w) :
    MatchesSDM (.regular .W32 w (.pop dst)) ∧ Placeable (.regular .W32 w (.pop dst)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.pop dst)) val = rows32 dst.mem? (popRows w dst) := fun _ => rfl
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases dst with r | m
    · cases h
    · refine ⟨pop_m_matches (.inl rfl) w m, ?_⟩
      by_cases hw : (w == .W64 || w == .W16) = true
      · exact placeable_of_one_row _ ((row64 w .POP_MEMv [.rmMem m]).withAsz true) fun val => by
          rw [hrows]; unfold rows32; rw [h]; simp [popRows, hw]
      · exact placeable_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]; simp [popRows, hw]

end KrakenSDM.Spec
