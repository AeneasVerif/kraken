module

public import KrakenSDM.Proofs.Pop
public import KrakenSDM.Proofs.AddImm
import all Kraken.Mem

/-!
# `push`

Soundness and completeness of Kraken's `push`, at 64 and 16 bits (the sizes the encoder emits), from
a register (`50+r` and `FF /6`), an immediate (`6A ib` and `68 iz`, any constant) and memory
(`FF /6`, every memory operand an assembler accepts).

Both sides read the source before `rsp` moves: the spec's form reads it before `Instr_PUSH`, and
Kraken's `Operand.interp` before its continuation. So `push rsp` pushes the old `rsp`, and
`push [rsp + d]` reads at the address the old `rsp` gives.

In 64-bit mode the spec's `Push_Stack` does not go through `Logical_Mem_Write`: it checks that the
new `rsp` is canonical (`#SS` if not), makes a linear address and writes it. Where Kraken's load at
the new `rsp` succeeds that address is low, so the check passes and the write stores Kraken's
bytes (`Push_Stack_det`); where it fails, the spec faults either at the check or at the
translation (`Push_Stack_fault`). The store can fault after a memory source is read (`MemStep`'s
`Q`) or with nothing read (`FaultStep`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Subtracting a byte count from a 64-bit `Bits`. -/
theorem bits64_sub (a : BitVec 64) (n : Nat) : (⟨64, a⟩ : Bits) - (n : Int) = ⟨64, a - BitVec.ofNat 64 n⟩ := by
  show (⟨64, _ - BitVec.ofInt 64 (n : Int)⟩ : Bits) = _
  rw [BitVec.ofInt_natCast]

/-- `Create_Linear_Address` in long mode: the linear address is the one given, whatever the
`UNSPECIFIED` fields. -/
theorem Create_Linear_Address_all (σ : St) (h : Inv σ) (a : BitVec 64) (n : Nat) :
    ((Create_Linear_Address ⟨64, a⟩ ((n : Int) * 8)).run σ).All (fun r => r.2 = σ ∧
      r.1.linear_address = ⟨64, a⟩ ∧ r.1.num_bytes = (n : Int)) := by
  have hlma : IA32_EFER_Type.LMA ⟨64, σ.efer⟩ = Isa.bv 1 1 := by
    simp only [IA32_EFER_Type.LMA, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, bit_eq_one]; exact h.longMode.2
  have h2 : Isa.mod ((n : Int) * 8) 8 = .ok 0 := by simp [Isa.mod]; omega
  have h3 : Isa.div ((n : Int) * 8) 8 = .ok n := by simp [Isa.div]; omega
  simp only [Create_Linear_Address, Create_Translation, run_bind, Isa.assert, h2, h3, CPL, IA32_EFER, DS]
  simp [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, pure, StateT.pure,
    Outcome.bind, Isa.unspec, Isa.unspecBool, Outcome.All, get, getThe, MonadStateOf.get, StateT.get, hlma]

/-- Intel's `Push_Stack` in 64-bit mode of `n` bytes, where Kraken's load at the new `rsp` succeeds: it
stores Kraken's bytes there and returns the new `rsp`. -/
theorem Push_Stack_det (σ : St) (h : Inv σ) (n : Nat) (hn : 0 < n)
    (hA : (IsaEq.eq ((n : Int) * 8) (16 : Int) || IsaEq.eq ((n : Int) * 8) (32 : Int) ||
      IsaEq.eq ((n : Int) * 8) (64 : Int)) = true)
    (rsp : BitVec 64) (i : Int) (hload : Mem.loadInt σ.mem (rsp - BitVec.ofNat 64 n) n = some i)
    (hl : Low (rsp - BitVec.ofNat 64 n)) (hl' : Low (rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 (n - 1)))
    (v : BitVec (8 * n)) :
    ((Push_Stack σ.ss ⟨64, rsp⟩ σ.cs ((n : Int) * 8) ((n : Int) * 8) ⟨8 * n, v⟩).run σ).Det
      (⟨64, rsp - BitVec.ofNat 64 n⟩, { σ with mem := σ.mem.storeBytes (rsp - BitVec.ofNat 64 n) (wbytes n v) }) := by
  have hstk : σ.ss.is_stack = true := h.dataSegs.2.2
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  have hp : ((liftM (pure ()) : M Unit).run σ) = .ok ((), σ) := run_lift_ok σ ()
  have hca := canonical_data_low σ h _ n hn hl hl'
  unfold Push_Stack
  simp only [run_bind, Isa.assert, hA, hstk, ite_true, hp, Outcome.bind, hcs, hdiv, bits64_sub, hca]
  simp only [Logic.not, Bool.not_true, Bool.false_eq_true, ite_false, run_bind]
  refine (Create_Linear_Address_all σ h _ n).bind_of fun q ⟨hq, hla, hnb⟩ => ?_
  obtain ⟨q, τ⟩ := q
  simp only at hq hla hnb
  subst hq
  have hla' : (q.set_translation_cpl (Isa.Unsigned τ.cs.selector.RPL)).linear_address = ⟨64, rsp - BitVec.ofNat 64 n⟩ := hla
  have hnb' : (q.set_translation_cpl (Isa.Unsigned τ.cs.selector.RPL)).num_bytes = (n : Int) := hnb
  simp only [Check_Write_Permission_run τ h, Outcome.bind_ok, hdiv, breakpoint_write_run τ h,
    Translate_Linear_To_Physical_run τ _ _ _ n hla' hnb' i hload]
  rw [Physical_Mem_Write_run τ _ _ n rfl v]
  rfl

/-- Where Kraken's load at the new `rsp` fails, Intel's `Push_Stack` faults: at the canonicality check
or at the translation. -/
theorem Push_Stack_fault (σ : St) (h : Inv σ) (n : Nat) (hn : 0 < n)
    (hA : (IsaEq.eq ((n : Int) * 8) (16 : Int) || IsaEq.eq ((n : Int) * 8) (32 : Int) ||
      IsaEq.eq ((n : Int) * 8) (64 : Int)) = true)
    (rsp : BitVec 64) (hload : Mem.loadInt σ.mem (rsp - BitVec.ofNat 64 n) n = none)
    (v : BitVec (8 * n)) (P : Bits × St → Prop) :
    ¬ ((Push_Stack σ.ss ⟨64, rsp⟩ σ.cs ((n : Int) * 8) ((n : Int) * 8) ⟨8 * n, v⟩).run σ).All P := by
  have hstk : σ.ss.is_stack = true := h.dataSegs.2.2
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  have hp : ((liftM (pure ()) : M Unit).run σ) = .ok ((), σ) := run_lift_ok σ ()
  unfold Push_Stack
  simp only [run_bind, Isa.assert, hA, hstk, ite_true, hp, Outcome.bind, hcs, hdiv, bits64_sub]
  refine (canonical_ro _ _ _ σ).not_all_bind fun r hr => ?_
  obtain ⟨b, τ⟩ := r
  simp only at hr
  subst hr
  cases b
  · simp [Logic.not, Default_Error_Code, Report_Stack_Fault, Isa.raise, Outcome.All]
  · simp only [Logic.not, Bool.not_true, Bool.false_eq_true, ite_false, run_bind]
    refine (Outcome.All.ok (Create_Linear_Address_all τ h _ n)).not_all_bind fun q ⟨hq, hla, hnb⟩ => ?_
    obtain ⟨q, τ'⟩ := q
    simp only at hq hla hnb
    subst hq
    have hla' : (q.set_translation_cpl (Isa.Unsigned τ'.cs.selector.RPL)).linear_address =
      ⟨64, rsp - BitVec.ofNat 64 n⟩ := hla
    have hnb' : (q.set_translation_cpl (Isa.Unsigned τ'.cs.selector.RPL)).num_bytes = (n : Int) := hnb
    simp only [Check_Write_Permission_run τ' h, Outcome.bind_ok, hdiv, breakpoint_write_run τ' h,
      Translate_Linear_To_Physical_fault τ' _ _ _ n hla' hnb' hload]
    exact id


/-- `Push_Stack_det` at a width that can be pushed, where Kraken's load at the new `rsp` succeeds. -/
theorem Push_Stack_det_w (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (hlow : ∀ a, a ∈ σ.mem → Low a)
    (rsp : BitVec 64) (i : Int) (hload : Mem.loadInt σ.mem (rsp - BitVec.ofNat 64 w.bytes) w.bytes = some i)
    (v : BitVec w.bits) :
    ((Push_Stack σ.ss ⟨64, rsp⟩ σ.cs (w.bits : Int) (w.bits : Int) ⟨w.bits, v⟩).run σ).Det
      (⟨64, rsp - BitVec.ofNat 64 w.bytes⟩,
        { σ with mem := σ.mem.storeBytes (rsp - BitVec.ofNat 64 w.bytes) (wbytes w.bytes v) }) := by
  have hpos : 0 < w.bytes := by cases w <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hlow _ _ hpos i hload
  cases w
  · exact absurd hw id
  · exact Push_Stack_det σ h 2 (by decide) rfl rsp i hload hl0 hln v
  · exact Push_Stack_det σ h 4 (by decide) rfl rsp i hload hl0 hln v
  · exact Push_Stack_det σ h 8 (by decide) rfl rsp i hload hl0 hln v

theorem Push_Stack_fault_w (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (rsp : BitVec 64)
    (hload : Mem.loadInt σ.mem (rsp - BitVec.ofNat 64 w.bytes) w.bytes = none) (v : BitVec w.bits)
    (P : Bits × St → Prop) :
    ¬ ((Push_Stack σ.ss ⟨64, rsp⟩ σ.cs (w.bits : Int) (w.bits : Int) ⟨w.bits, v⟩).run σ).All P := by
  cases w
  · exact absurd hw id
  · exact Push_Stack_fault σ h 2 (by decide) rfl rsp hload v P
  · exact Push_Stack_fault σ h 4 (by decide) rfl rsp hload v P
  · exact Push_Stack_fault σ h 8 (by decide) rfl rsp hload v P

/-- What `push` does once its source is read: Intel's `Instr_PUSH` and the end of the step. -/
def pushTail (n : Int) (r : Bits) : M Unit := do
  Instr_PUSH n r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after Intel's `push` of `v` at width `w`, ending at `nip`. -/
def pushPost (w : Width) (v : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 w.bytes) (wbytes w.bytes v)
    gpr := update σ.gpr Reg64.rsp.fin (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 w.bytes)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem RSP_write_run (σ : St) (x : BitVec 64) :
    (RSP_write ⟨64, x⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rsp.fin x }) := by
  simp [RSP_write, gprWrite]; rfl

theorem pushTail_det (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (hlow : ∀ a, a ∈ σ.mem → Low a) (i : Int)
    (hload : Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 w.bytes) w.bytes = some i) (v : BitVec w.bits) :
    ((pushTail (w.bits : Int) ⟨w.bits, v⟩).run (popStart σ nip)).Det ((), pushPost w v σ nip) := by
  simp only [pushTail, Instr_PUSH, run_bind, SS, CS, RSP, gprRead, run_get, run_pure, Outcome.bind]
  rw [Outcome.bind_assoc]
  refine (Push_Stack_det_w w hw (popStart σ nip) (popStart_inv σ nip h) hlow _ i hload v).bind_det ?_
  simp only [RSP_write_run, Outcome.bind, run_Branch_Taken]
  rfl

theorem pushTail_fault (w : Width) (hw : Wide w) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (hload : Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 w.bytes) w.bytes = none) (v : BitVec w.bits)
    (P : Unit × St → Prop) :
    ¬ ((pushTail (w.bits : Int) ⟨w.bits, v⟩).run (popStart σ nip)).All P := by
  simp only [pushTail, Instr_PUSH, run_bind, SS, CS, RSP, gprRead, run_get, run_pure, Outcome.bind]
  rw [Outcome.bind_assoc, Outcome.All_bind]
  exact Push_Stack_fault_w w hw (popStart σ nip) (popStart_inv σ nip h) _ hload v _


/-- Kraken's state after `push` of `v` at width `w`: `rsp` moves down, then the store there. -/
def pushK (w : Width) (v : BitVec w.bits) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 w.bytes),
            dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes v.toInt }, pc⟩

/-- Kraken's store of `push`: it succeeds where the load at the new `rsp` does. -/
theorem push_store_all [Labels] (w : Width) (v : BitVec w.bits) (st : MachineData) (pc : Int64)
    (post : MachineState → Prop) :
    (({ st with regs := st.regs.set64 .rsp (st.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) } : MachineData).store
        (st.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) (w := w) v (fun s => .done ⟨s, pc⟩)).All post ↔
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) ∧
        post (pushK w v st pc) := by
  simp only [MachineData.store, Effects.All_require_write_access]
  split
  · rename_i j hj; simp only [Effects.All, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Effects.All, hj]

theorem interp_push_r [Labels] (w : Width) (d : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.push (.regOrMem (.reg (.low d w))))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) ∧
        post (pushK w (st.regs.get (.low d w)) st p.upper) :=
  push_store_all w _ st p.upper post

theorem push_rel (w : Width) (v : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (j : Int)
    (hload : Mem.loadInt s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) :
    Inv (pushPost w v σ pc.toBitVec) ∧ Rel (pushK w v s pc) (pushPost w v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  refine { hrel with gpr := fun r => ?_, pc := rfl, mem := ?_, memLow := ?_ }
  · simp only [pushK, pushPost, update_fin, Reg64s.get64_set64, hg]
  · simp only [pushPost, pushK, Mem.storeInt, hm, hg, wbytes_eq_w]
  · simp only [pushK, Mem.storeInt]
    exact low_storeBytes s.dmem hlow _ w.bytes j hload _ (Int.toBytes_length _ _)


/-- What `encode` gives for `push r`: 64 or 16 bits, `50+r` or `FF /6`. -/
theorem encode_push_r (w : Width) (d : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.push (.regOrMem (.reg (.low d w))))) choice val = some e) :
    (w = .W64 ∨ w = .W16) ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ e.fields.rexB = d.num / 8 ∧
    ((e.form = .PUSH_GPRv_50_0 ∧ e.fields.opcode = setLow [0x50] d.num) ∨
     (e.form = .PUSH_GPRv_FFr6 ∧ e.fields.modrm = some (3, 6, d.num % 8))) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, pushRows] at hr
  cases w <;> simp (config := {decide := true}) only [ite_false, ite_true, List.not_mem_nil, List.mem_cons,
    or_false] at hr
  all_goals
    rcases hr with rfl | rfl <;>
    simp [Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofRm, Place.ofOpReg, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) [setLow] <;> omega

/-- The spec's `push r` (`50+r`). -/
theorem PUSH_50_step (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hop : e.fields.opcode = setLow [0x50] d.num) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.PUSH_GPRv_50_0 (e.decode pc σ.ds))).run σ =
      (pushTail (w.bits : Int) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++
      Sliceable.slice (e.decode pc σ.ds).opcode (0 : Int) (3 : Int) = idx d := by
    simp only [Enc.decode, Enc.context, hop, hb, opcode_low d 0x50, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.PUSH_GPRv_50_0, hd, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
    Read_GPR_run (resetStep σ) h.longMode.2 h.cs64]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, slice_low]
  simp only [pushTail, run_bind, Outcome.bind_assoc]
  rfl


/-- The spec's `push r/m` (`FF /6`), register form. -/
theorem PUSH_FF_step (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 6, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.PUSH_GPRv_FFr6 (e.decode pc σ.ds))).run σ =
      (pushTail (w.bits : Int) ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.PUSH_GPRv_FFr6, hd, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
    Read_GPR_run (resetStep σ) h.longMode.2 h.cs64]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, slice_low]
  simp only [pushTail, run_bind, Outcome.bind_assoc]
  rfl

/-- The fault-or-push conclusion shared by every `push` whose source is read without a fault. -/
theorem push_fault_step [Labels] (i : Instr) (e : Enc) (w : Width) (hw : Wide w) (v : BitVec w.bits)
    (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hstep : Sdm.runAt e p.lower.toBitVec σ = (pushTail (w.bits : Int) ⟨w.bits, v⟩).run (popStart σ p.upper.toBitVec))
    (hK : ∀ post, (Kraken.run i s₀ p).All post ↔
      (∃ j, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) ∧
        post (pushK w v s₀ p.upper)) :
    FaultStep i e s₀ p σ := by
  have hrsp : σ.gpr Reg64.rsp.fin = s₀.regs.get64 .rsp := hrel.gpr .rsp
  refine ⟨∃ j, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j, false,
    fun _ => pushPost w v σ p.upper.toBitVec, fun _ => pushK w v s₀ p.upper, hK, fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩
  · cases hl : Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes with
    | some j => exact absurd ⟨j, hl⟩ hQ
    | none =>
      rw [← hrsp, ← hrel.mem] at hl
      rw [hstep]
      exact pushTail_fault w hw σ hinv _ hl v P
  · have hr := push_rel w v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [← hrsp, ← hrel.mem] at hj
    rw [hstep]
    exact (pushTail_det w hw σ hinv _ (hrel.mem ▸ hrel.memLow) j hj v).all _

/-- Kraken's `push r` matches Intel's spec, at 64 and 16 bits, in both encodings; `push rsp` pushes
the old `rsp` in both. -/
theorem push_r_matches (w : Width) (d : Reg64) : MatchesSDM (.regular .W64 w (.push (.regOrMem (.reg (.low d w))))) := by
  refine matches_of_fault _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hw, ho, hlen, hb, hcase⟩ := encode_push_r w d choice _ e he
  have hw : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hv : (σ.gpr d.fin).setWidth w.bits = s₀.regs.get (.low d w) := by rw [Reg64s.get_low, hrel.gpr d]
  refine push_fault_step _ e w hw _ s₀ p σ hinv hrel ?_ (interp_push_r w d s₀ p)
  rw [← hv, ← hu]
  rcases hcase with ⟨hf, hop⟩ | ⟨hf, hrm⟩
  · simp only [Sdm.runAt, hf]; exact PUSH_50_step w d σ hinv _ e hop hb ho
  · simp only [Sdm.runAt, hf]; exact PUSH_FF_step w d σ hinv _ e hrm hb ho

theorem push_r_placeable (w : Width) (d : Reg64) : Placeable (.regular .W64 w (.push (.regOrMem (.reg (.low d w))))) :=
  placeable_of_fixed _ literals fun _ _ => by cases w <;> rfl


/-- What `encode` gives for `push imm`: 64 or 16 bits, `6A ib` when the value fits a sign-extended
byte, and `68 iz`. -/
theorem encode_push_i (w : Width) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.push (.imm c))) choice val = some e) :
    (w = .W64 ∨ w = .W16) ∧ ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧
      ((e.form = .PUSH_IMMb ∧
          ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits ∧
          e.bytes.drop e.ipOffset = leBytes 1 (v.toBitVec.setWidth w.bits).toNat) ∨
       (e.form = .PUSH_IMMz ∧
          e.bytes.drop e.ipOffset = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat)) ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, pushRows] at hr
  have hw : w = .W64 ∨ w = .W16 := by cases w <;> simp_all (config := {decide := true})
  refine ⟨hw, ?_⟩
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  cases hv : val c with
  | none => cases w <;> simp_all (config := {decide := true})
  | some v =>
  cases hi : immFields w v with
  | none => cases w <;> simp_all (config := {decide := true})
  | some sf =>
  obtain ⟨short, full⟩ := sf
  obtain ⟨hok, hfull, hshort⟩ := immFields_spec w hw' v short full hi
  refine ⟨v, rfl, hok, ?_⟩
  rcases hw with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [hv, hi, Option.bind_some, ite_false, List.mem_append, List.mem_map,
      Option.mem_toList, List.mem_singleton] at hr
    rcases hr with ⟨s, hs, rfl⟩ | rfl
    · obtain ⟨rfl, hse⟩ := hshort s hs
      simp [Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inl ⟨rfl, hse, by simp [leBytes]⟩, by simp (config := {decide := true}) [leBytes], by simp⟩
    · simp [Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact ⟨rfl, Or.inr ⟨rfl, by simp [hfull]⟩, by simp (config := {decide := true}) [hfull, leBytes], by simp⟩


/-- The spec's `push imm8` (`6A ib`), given the fetch of the immediate. -/
theorem PUSH_IMMb_run (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (ho : e.operandSize = w.bits) (x : BitVec 8)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.PUSH_IMMb (e.decode pc σ.ds))).run σ =
      (pushTail (w.bits : Int) ⟨w.bits, x.signExtend w.bits⟩).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64)) := by
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [step, Form.PUSH_IMMb, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hip, hx]
  simp only [pushTail, run_bind, Outcome.bind_assoc]
  rfl

/-- The spec's `push imm16/32` (`68 iz`), given the fetch of the immediate. -/
theorem PUSH_IMMz_run (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (ho : e.operandSize = w.bits)
    (m : Nat) (x : BitVec m)
    (hfetch : (Mem_Fetch (e.decode pc σ.ds).ip (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨m, x⟩, resetStep σ)) :
    (step (Form.PUSH_IMMz (e.decode pc σ.ds))).run σ =
      (pushTail (w.bits : Int) ⟨w.bits, x.signExtend w.bits⟩).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8))) := by
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (e.decode pc σ.ds).ip + (min (w.bits : Int) 32 / 8) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8)⟩ := rfl
  have hx : Isa.Sign_Extend ⟨m, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  simp only [step, Form.PUSH_IMMz, hos]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Outcome.bind, hfetch, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, hx, run_bind,
    run_lift_ok, hdiv, hip]
  simp only [pushTail, run_bind, Outcome.bind_assoc]
  rfl

theorem interp_push_i [Labels] (w : Width) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.push (.imm c))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) ∧
          post (pushK w (v.toBitVec.truncate w.bits) st p.upper) := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, Effects.All]
  exact push_store_all w _ st p.upper post

/-- Kraken's `push imm` matches Intel's spec, at 64 and 16 bits, for every constant (literal or
label), in both encodings (`6A ib`, `68 iz`). -/
theorem push_i_matches (w : Width) (c : ConstExpr) : MatchesSDM (.regular .W64 w (.push (.imm c))) := by
  refine matches_of_fault _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hw, v, hv, hok, ho, hcase, h15, hle⟩ := encode_push_i w c choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hK : ∀ post, (Kraken.run (.regular .W64 w (.push (.imm c))) s₀ p).All post ↔
      (∃ j, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) ∧
        post (pushK w (v.toBitVec.setWidth w.bits) s₀ p.upper) := fun post => by
    rw [interp_push_i (hv := hv)] <;> exact Iff.rfl
  refine push_fault_step _ e w hw' _ s₀ p σ hinv hrel ?_ hK
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  rcases hcase with ⟨hform, hse, hd⟩ | ⟨hform, hd⟩
  · obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ 1 8 hd (by simp [leBytes]) rfl h15 hle
    have h := PUSH_IMMb_run w σ _ e ho _ hf
    rw [imm_short w _ hse, ← hup] at h
    simp only [Sdm.runAt, hform]; exact h
  · have hz : ((min (w.bits : Int) 32 / 8)).toNat = min w.bytes 4 := by cases w <;> first | exact absurd hw' id | rfl
    have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
      cases w <;> first | exact absurd hw' id | rfl
    have hm : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := hz
    obtain ⟨hf, hup⟩ := fetch_imm e p _ hσ hp' hrip _ (min w.bytes 4) (Isa.Min w.bits 32) hd (by simp [leBytes]) hm h15 hle
    have hx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      rcases hw with rfl | rfl
      · exact imm_full64 v hok
      · exact imm_full16 v
    have h := PUSH_IMMz_run w σ _ e ho _ _ hf
    rw [hx, hz', ← hup] at h
    simp only [Sdm.runAt, hform]; exact h


/-- `push imm` at 64 or 16 bits is placeable with its `68 iz` form, whose length does not depend on
the immediate's value. -/
theorem push_i_placeable (w : Width) (hw : w = .W64 ∨ w = .W16) (c : ConstExpr) :
    Placeable (.regular .W64 w (.push (.imm c))) := by
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨(if w = .W16 then 1 else 0) + 1 + min w.bytes 4, ?_⟩
  intro _ lower hp
  generalize (fun c : ConstExpr => c.value ⟨lower, lower + Int64.ofNat ((if w = .W16 then 1 else 0) + 1 +
    min w.bytes 4)⟩) = val at hp ⊢
  have hok : immOk w (val c) = true := by
    rw [inScope_push, isEncodable_push_imm] at hp
    simp only [Bool.true_and, Bool.and_eq_true] at hp; exact hp.2
  cases hv : val c with
  | none => simp [hv, immOk] at hok
  | some v =>
  rw [hv] at hok
  cases hi : immFields w v with
  | none =>
    exfalso
    unfold immFields at hi
    simp only [immOk] at hok
    rcases hw with rfl | rfl
    · rw [show (Width.W64 == Width.W64) = true from rfl] at hok hi
      simp only [ite_true] at hok hi
      simp [guard, hok] at hi
    · rw [show (Width.W16 == Width.W64) = false from rfl] at hok hi
      simp only [Bool.false_eq_true, ite_false] at hok hi
      simp [guard] at hi; simp [Width.bits] at hok; omega
  | some sf =>
  obtain ⟨short, full⟩ := sf
  obtain ⟨_, hfull, _⟩ := immFields_spec w hw' v short full hi
  let r : Row := row64 w .PUSH_IMMz [.imm full]
  have hrow : r ∈ rows (.regular .W64 w (.push (.imm c))) val := by
    rcases hw with rfl | rfl <;> simp (config := {decide := true}) [instr_eqns, pushRows, hv, hi, r]
  obtain ⟨e, he, he', hlen⟩ : ∃ e, r.encode val false = some e ∧ r.encode val true = some e ∧
      e.bytes.length = (if w = .W16 then 1 else 0) + 1 + min w.bytes 4 := by
    rcases hw with rfl | rfl
    all_goals
      simp (config := {decide := true}) [r, Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits,
        FormEncoding.sizeFor, form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM, hfull,
        leBytes]
  have hmem : e ∈ encodings (.regular .W64 w (.push (.imm c))) val := by
    simp only [encodings, List.mem_flatMap]
    exact ⟨r, hrow, by simp [Row.encodings, he, he']⟩
  obtain ⟨ch, hc⟩ := encode_of_mem hmem
  exact ⟨ch, e, hc, hlen⟩


/-- Kraken's `push m` at address size `aw`: the load of the operand (at the address computed before
`rsp` moves) must succeed, and so must the store at the new `rsp`. -/
theorem interp_push_m [Labels] (aw : Width) (w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.push (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j) ∧
      Pick.all false (fun _ => post (pushK w (BitVec.ofInt w.bits i) st p.upper)) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load,
    Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Effects.All]
  | some i =>
    simp only [Pick.all, Option.some.injEq, exists_eq_left']
    exact push_store_all w _ st p.upper post

/-- The rows of `push m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem push_m_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.push (.regOrMem (.mem m)))) val) :
    r ∈ (pushRows val w (.regOrMem (.mem m))).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · simp only [instr_eqns] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · simp only [instr_eqns] at hr
    have : (pushRows val w (.regOrMem (.mem m))).map (·.withAsz false) = pushRows val w (.regOrMem (.mem m)) := by
      unfold pushRows; split <;> rfl
    rw [show (Width.W64 == Width.W32) = false from rfl, this]; exact hr

/-- What `encode` gives for `push m` at address size `aw`: 64 or 16 bits, `FF /6` with `m` in
`ModRM.r/m`, and a `67` exactly at 32. -/
theorem encode_push_m {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.push (.regOrMem (.mem m)))) choice val = some e) :
    (w = .W64 ∨ w = .W16) ∧ e.form = .PUSH_MEMv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 6, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := push_m_rows haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [pushRows] at hr
  cases w <;> simp (config := {decide := true}) only [ite_false, ite_true, List.not_mem_nil, List.mem_cons,
    List.map_cons, List.map_nil, or_false] at hr
  all_goals
    subst hr
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 6) trivial m [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, row64, formRow, FormName.digits, form_encoding], rfl⟩) e he
    refine ⟨by simp, by simp [hf, Row.withAsz, row64, formRow],
      by simp (config := {decide := true}) [ho, Row.withAsz, row64, formRow, FormEncoding.sizeFor, form_encoding],
      by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩

/-- What `push m` does once the operand has been read: `Next_IP`, then the push. -/
def pushMemTail (n : Int) (nip : BitVec 64) (r : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  pushTail n r

/-- The spec's `push m` (`FF /6`), up to the operand read, which uses the old `rsp`, at address size
`aw` (with a `67` exactly at 32; the push itself uses the 64-bit `rsp` either way). -/
theorem PUSH_MEMv_step (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 6, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.PUSH_MEMv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (pushMemTail (w.bits : Int) nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.PUSH_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  simp only [Outcome.bind_assoc, pushMemTail, pushTail, run_bind]

/-- Kraken's `push m` matches Intel's spec, at 64 and 16 bits, for every memory operand an
assembler accepts, at either address size: both read the operand at the address computed with the
old `rsp` (so `push [rsp + d]` reads above the new top of the stack), and the store at the new
`rsp` (64 bits wide at either address size) can fault after the read succeeds (`MemStep`'s `Q`). -/
theorem push_m_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.push (.regOrMem (.mem m)))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hw, hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_push_m haw w m choice _ e he
  have hw : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := PUSH_MEMv_step w σ p.lower.toBitVec e md rm hrm ho haw hasz _ _ hEA
  have hrsp : σ.gpr Reg64.rsp.fin = s₀.regs.get64 .rsp := hrel.gpr .rsp
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d, .Memory_Read,
    pushMemTail (w.bits : Int) p.upper.toBitVec,
    ∃ j, Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes = some j, false,
    fun v _ => pushPost w (BitVec.ofInt w.bits v) σ p.upper.toBitVec,
    fun v _ => pushK w (BitVec.ofInt w.bits v) s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform]; exact hstep, interp_push_m aw w m s₀ p d (hd ▸ rfl),
    fun v _ => ⟨fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩⟩
  · cases hl : Mem.loadInt s₀.dmem (s₀.regs.get64 .rsp - BitVec.ofNat 64 w.bytes) w.bytes with
    | some j => exact absurd ⟨j, hl⟩ hQ
    | none =>
      rw [← hrsp, ← hrel.mem] at hl
      simp only [pushMemTail, run_bind, run_Next_IP_write, Outcome.bind]
      exact pushTail_fault w hw σ hinv _ hl _ P
  · have hr := push_rel w (BitVec.ofInt w.bits v) s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    rw [← hrsp, ← hrel.mem] at hj
    simp only [pushMemTail, run_bind, run_Next_IP_write, Outcome.bind]
    exact (pushTail_det w hw σ hinv _ (hrel.mem ▸ hrel.memLow) j hj _).all _

theorem push_m_placeable (w : Width) (hw : w = .W64 ∨ w = .W16) (m : AddrExpr) :
    Placeable (.regular .W64 w (.push (.regOrMem (.mem m)))) := by
  rcases hw with rfl | rfl <;> exact placeable_of_one_row _ (row64 _ .PUSH_MEMv [.rmMem m]) fun _ => rfl

/-- Every `push` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there (`memInScope32`), at 64 or 16 bits, it has the row at 64 bits with a `67`, and
otherwise none. -/
theorem push32_proved (w : Width) (src : Operand w) :
    MatchesSDM (.regular .W32 w (.push src)) ∧ Placeable (.regular .W32 w (.push src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.push src)) val = rows32 src.mem? (pushRows val w src) :=
    fun _ => rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with (r | m) | c
    · cases h
    · refine ⟨push_m_matches (.inl rfl) w m, ?_⟩
      by_cases hw : (w == .W64 || w == .W16) = true
      · exact placeable_of_one_row _ ((row64 w .PUSH_MEMv [.rmMem m]).withAsz true) fun val => by
          rw [hrows]; unfold rows32; rw [h]; simp [pushRows, hw]
      · exact placeable_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]; simp [pushRows, hw]
    · cases h

end KrakenSDM.Spec
