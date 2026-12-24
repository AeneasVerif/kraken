module

public import KrakenSDM.Proofs.Cmov
import all Kraken.Mem

open Kraken.X64

/-!
# `mul`

Soundness and completeness of Kraken's `mul` (`F6 /4`, `F7 /4`) at every width, from every
register and every memory operand in scope. At 8 bits `AX` gets `AL * src`; at 16, 32 and 64 bits
`rDX:rAX` gets `rAX * src` (at 32 bits both halves are zero-extended). Both sides leave SF, ZF, AF
and PF undefined (the spec's `UNSPECIFIED`, Kraken's `undefined`): `DetStepAll` and `MemStepAll`
over `Flags4` pair each spec choice with the same Kraken choice.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Intel's MUL at width `w` by `b`, as the spec computes it: `P` is the product of the low `w` bits of
`RAX` and `b`; at 8 bits `AX` gets its low 16 bits, otherwise `rAX` and `rDX` get its low and high
halves (`Merge_GPR`); CF and OF are set when the high half is nonzero. -/
def mulPostW (w : Width) (b : BitVec w.bits) (σ : St) (sf zf af pf : Bool) : St :=
  let P : Int := (((σ.gpr 0).setWidth w.bits).toNat : Int) * b.toNat
  let hi := BitVec.ofInt w.bits (P >>> w.bits)
  { σ with
    gpr := if w = .W8 then update σ.gpr 0 ((σ.gpr 0).replaceLow (BitVec.ofInt 16 P))
      else update (update σ.gpr 0 (wr w (σ.gpr 0) (BitVec.ofInt w.bits P))) 2 (wr w (σ.gpr 2) hi)
    rflags := setStatus σ.rflags (hi != 0) pf af zf sf (hi != 0) }

theorem Instr_MUL_run (w : Width) (b : BitVec w.bits) (σ : St) :
    (Instr_MUL w.bits ⟨w.bits, b⟩).run σ =
      .choose 1 fun sf => .choose 1 fun zf => .choose 1 fun af => .choose 1 fun pf =>
        .ok ((), mulPostW w b σ (sf.getLsbD 0) (zf.getLsbD 0) (af.getLsbD 0) (pf.getLsbD 0)) := by
  cases w
  all_goals
  simp [-Isa.setSlice_mk, Instr_MUL, RAX, RDX, RAX_write, RDX_write, AX_write, gprRead, gprWrite, Merge_GPR,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  all_goals
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl, setSlice_full, Bits.as_mk, Outcome.bind]
  all_goals
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit_ite, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  all_goals (simp [mulPostW, setStatus, wr, gprPartWrite, gprWrite, gprRead, Isa.setSlice_mk, replaceLow16, bne, update]; rfl)


/-- The high half of a `2n`-bit product is nonzero exactly when the low half is not the product. -/
theorem mul_hi_ne_w (n : Nat) (a b : BitVec n) :
    (BitVec.ofInt n (((a.toNat : Int) * b.toNat) >>> n) != 0) =
      (((a * b).toNat : Int) != (a.toNat : Int) * b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt : a.toNat * b.toNat / 2 ^ n < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    exact Nat.mul_lt_mul'' ha hb
  have hs : ((a.toNat : Int) * b.toNat) >>> n = ((a.toNat * b.toNat / 2 ^ n : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow]; simp
  rw [hs, BitVec.ofInt_natCast, BitVec.toNat_mul, ← Int.natCast_mul]
  have key : (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) = 0) ↔ a.toNat * b.toNat / 2 ^ n = 0 := by
    rw [← BitVec.toNat_inj]; simp [Nat.mod_eq_of_lt hlt]
  have key2 : (((a.toNat * b.toNat % 2 ^ n : Nat) : Int) = ((a.toNat * b.toNat : Nat) : Int)) ↔
      a.toNat * b.toNat / 2 ^ n = 0 := by
    rw [Int.ofNat_inj, Nat.div_eq_zero_iff_lt hpos]
    constructor
    · intro h; rw [← h]; exact Nat.mod_lt _ hpos
    · exact Nat.mod_eq_of_lt
  simp only [bne]; congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, key, key2]

theorem ofInt_mul_w {n : Nat} (a b : BitVec n) : BitVec.ofInt n ((a.toNat : Int) * b.toNat) = a * b := by
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp

/-- The state after Intel's MUL at width `w` by `b`, with the step ending at `nip`. -/
def mulStepW (w : Width) (b : BitVec w.bits) (σ : St) (nip : BitVec 64) (f : Flags4) : St :=
  { mulPostW w b σ f.1 f.2.1 f.2.2.1 f.2.2.2 with
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after `mul` at width `w` by `b`, given the values it picks for the undefined
flags (SF, ZF, AF, PF). -/
def mulKW (w : Width) (b : BitVec w.bits) (s : MachineData) (pc : Int64) (f : Flags4) : MachineState :=
  let a := s.regs.get (Reg.low .rax w)
  let v := a * b
  let vn := a.unsigned * b.unsigned
  let s := if w == .W8 then s.setReg (.low .rax .W16) (.ofInt _ vn)
    else (s.setReg (.low .rax w) v).setReg (.low .rdx w) (.ofInt _ (vn >>> w.bits))
  let c := v.unsigned != vn
  ⟨{ s with status := { cf := c, pf := f.2.2.2, af := f.2.2.1, zf := f.2.1, sf := f.1, of := c } }, pc⟩

theorem Inv_flags (σ : St) (h : Inv σ) (g : Fin 32 → BitVec 64) (cf pf af zf sf o : Bool) (nip : BitVec 64) :
    Inv { σ with
      gpr := g
      rflags := setStatus σ.rflags cf pf af zf sf o
      rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 } := by
  exact h.congr rfl (by rw [setStatus_ac])

theorem mulW_rel (w : Width) (b : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64) (f : Flags4)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (mulStepW w b σ pc.toBitVec f) ∧ Rel (mulKW w b s pc f) (mulStepW w b σ pc.toBitVec f) := by
  refine ⟨Inv_flags σ hinv _ _ _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, -, -, hdf, -, -, -, -⟩ := id hrel
  have ha : σ.gpr 0 = s.regs.get64 .rax := hg .rax
  cases w <;> refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
  all_goals first
    | (simp only [mulKW, mulStepW, mulPostW, flagsOf_setStatus, Reg64s.get_low, ← ha, BitVec.unsigned, mul_hi_ne_w]; done)
    | (simp only [mulStepW, mulPostW]; rw [setStatus_df]; exact hdf)
    | skip
  all_goals intro r
  all_goals
    have h0 : (0 : Fin 32) = Reg64.rax.fin := rfl
    have h2 : (2 : Fin 32) = Reg64.rdx.fin := rfl
    simp (config := {decide := true}) only [mulKW, mulStepW, mulPostW, h0, h2, update_fin, MachineData.setReg,
      Reg64s.set_low _ _ .W16 trivial, Reg64s.set_low _ _ .W32 trivial, Reg64s.set_low _ _ .W64 trivial,
      Reg64s.get64_set64, hg, BitVec.unsigned, Reg64s.get_low, ofInt_mul_w, ite_true, ite_false]
  all_goals by_cases hd : r = .rdx <;> by_cases ha : r = .rax <;> simp_all [wr]


/-- The spec form `mul` uses at width `w` with a register (`m = false`) or memory source. -/
def mulForm (w : Width) (m : Bool) : FormName :=
  match w == .W8, m with
  | true, false => .MUL_GPR8 | true, true => .MUL_MEMb | false, false => .MUL_GPRv | false, true => .MUL_MEMv

theorem encode_mul_r (w : Width) (r : Reg w) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.mul (.reg r))) choice val = some e) :
    e.form = mulForm w false ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, 4, (regNum r).1 % 8) ∧ e.fields.rexB = (regNum r).1 / 8 ∧
      ((regNum r).2.1 → e.rex = true) ∧ ((regNum r).2.2 → e.rex = false) := by
  obtain ⟨r', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, mulRows, isMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  cases w <;>
  simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, ite_false, Bool.false_or, Width.beq_eq, decide_true, decide_false, ite_true,
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some, List.singleton_append, Bool.true_or,
      Option.getD_none] at hm
  all_goals
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | (simp; done)


theorem Instr_MUL_step (w : Width) (b : BitVec w.bits) (σ : St) (nip : BitVec 64) :
    (do Next_IP_write ⟨64, nip⟩; Instr_MUL (w.bits : Int) ⟨w.bits, b⟩; unless (← Branch_Taken) do RIP_write (← Next_IP)
      : M Unit).run { σ with branchTaken := false, defaultErrorCode := 0 } =
      choose4 fun sf zf af pf => .ok ((), mulStepW w b σ nip (sf, zf, af, pf)) := by
  simp only [run_bind, run_Next_IP_write, Outcome.bind, Instr_MUL_run]
  rfl

/-- The spec's `mul r8` (`F6 /4`). -/
theorem MUL_GPR8_run (r : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 4, (regNum r).1 % 8)) (hB : e.fields.rexB = (regNum r).1 / 8)
    (hd1 : (regNum r).2.1 → e.rex = true) (hd2 : (regNum r).2.2 → e.rex = false) :
    (step (Form.MUL_GPR8 (e.decode pc σ.ds))).run σ =
      choose4 fun sf zf af pf => .ok ((), mulStepW .W8 (regs.get r) σ (pc + BitVec.ofNat 64 e.ipOffset) (sf, zf, af, pf)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  rw [← Instr_MUL_step]
  simp only [step, Form.MUL_GPR8, hdr, rexflag, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false]
  rw [Read_GPR8_run { σ with branchTaken := false, defaultErrorCode := 0 } hlma hcs r _ hd1 hd2 regs hg]
  rfl

/-- The spec's `mul r` at 16, 32 or 64 bits (`F7 /4`). -/
theorem MUL_GPRv_run_w (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 4, s.num % 8)) (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.MUL_GPRv (e.decode pc σ.ds))).run σ =
      choose4 fun sf zf af pf => .ok ((), mulStepW w ((σ.gpr s.fin).setWidth w.bits) σ
        (pc + BitVec.ofNat 64 e.ipOffset) (sf, zf, af, pf)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  rw [← Instr_MUL_step]
  simp only [step, Form.MUL_GPRv, hdr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false]
  rw [Read_GPR_run { σ with branchTaken := false, defaultErrorCode := 0 } hlma hcs]
  simp only [Outcome.bind, slice_low]
  rfl


theorem interp_mul_r [Labels] (w : Width) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.mul (.reg r))) st p).All post ↔
      ∀ f : Flags4, post (mulKW w (st.regs.get r) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All]
  exact ⟨fun h f => h f.1 f.2.1 f.2.2.1 f.2.2.2, fun h sf zf af pf => h (sf, zf, af, pf)⟩

/-- Kraken's `mul r` matches Intel's spec at every width, for every register an assembler accepts. -/
theorem mul_r_matches (w : Width) (r : Reg w) : MatchesSDM (.regular .W64 w (.mul (.reg r))) := by
  refine matches_of_stepAll Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hf, ho, hlen, hrm, hB, hd1, hd2⟩ := encode_mul_r w r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      choose4 fun sf zf af pf => .ok ((), mulStepW w (s₀.regs.get r) σ p.upper.toBitVec (sf, zf, af, pf)) := by
    simp only [Sdm.runAt, hf, ← hu]
    cases w
    case W8 => exact MUL_GPR8_run r σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2
    all_goals
      cases r with | low q _ => ?_
      simp only [regNum_low_fst] at hrm hB
      rw [Reg64s.get_low, ← hrel.gpr]
      exact MUL_GPRv_run_w _ q σ hinv _ e hrm hB ho
  refine ⟨fun f => mulStepW w (s₀.regs.get r) σ p.upper.toBitVec f, fun f => mulKW w (s₀.regs.get r) s₀ p.upper f,
    ?_, fun f => ?_, fun post => interp_mul_r w r s₀ p post⟩
  · rw [hrun]; exact choose4_picks fun f => ((), mulStepW w (s₀.regs.get r) σ p.upper.toBitVec f)
  · have hr := mulW_rel w (s₀.regs.get r) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩


/-- What `mul m` does once the operand has been read. -/
def mulMemTail (w : Width) (nip : BitVec 64) (r : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Instr_MUL (w.bits : Int) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem mulMemTail_run (w : Width) (σ : St) (nip : BitVec 64) (v : BitVec w.bits) :
    (mulMemTail w nip ⟨w.bits, v⟩).run (resetStep σ) =
      choose4 fun sf zf af pf => .ok ((), mulStepW w v σ nip (sf, zf, af, pf)) :=
  Instr_MUL_step w v σ nip

/-- The spec's `mul m8` (`F6 /4`), up to the operand read. -/
theorem MUL_MEMb_step (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 4, rm)) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MUL_MEMb (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8).bits : Int)).run (resetStep σ)).bind fun r =>
          (mulMemTail .W8 nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MUL_MEMb, hd_as, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  simp only [Outcome.bind_assoc, mulMemTail, run_bind]
  rfl

/-- The spec's `mul m` at 16, 32 or 64 bits (`F7 /4`), up to the operand read. -/
theorem MUL_MEMv_step (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 4, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MUL_MEMv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (mulMemTail w nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MUL_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  simp only [Outcome.bind_assoc, mulMemTail, run_bind]

/-- `mulRows` without a `67` is `mulRows`. -/
theorem mulRows_withAsz_false (w : Width) (src : RegOrMem w) : (mulRows w src).map (·.withAsz false) = mulRows w src := by
  cases w <;> cases src <;> rfl

/-- The rows of `mul m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem mul_m_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.mul (.mem m))) val) : r ∈ (mulRows w (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (.mul (.mem m))) val = rows32 (some m) (mulRows w (.mem m)) from rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [show rows (.regular .W64 w (.mul (.mem m))) val = mulRows w (.mem m) from rfl, ← mulRows_withAsz_false] at hr
    exact hr

theorem encode_mul_m {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.mul (.mem m))) choice val = some e) :
    e.form = mulForm w true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 4, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := mul_m_rows haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [mulRows, isMem, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  cases w <;> simp only [show (Width.W8 == .W8) = true from rfl, show (Width.W16 == .W8) = false from rfl,
    show (Width.W32 == .W8) = false from rfl, show (Width.W64 == .W8) = false from rfl] at he
  all_goals
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 4) trivial m [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e he
    refine ⟨by rw [hf]; rfl, by simp (config := {decide := true}) [ho, Row.withAsz, row, formRow,
      FormEncoding.sizeFor, form_encoding], by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits],
      by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

theorem interp_mul_m [Labels] (aw : Width) (w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.mul (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      ∀ f : Flags4, post (mulKW w (BitVec.ofInt w.bits i) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Kraken.Effects.All, Option.some.injEq, exists_eq_left']
    exact ⟨fun h f => h f.1 f.2.1 f.2.2.1 f.2.2.2, fun h sf zf af pf => h (sf, zf, af, pf)⟩

/-- Kraken's `mul m` matches Intel's spec at every width, for every memory operand in scope, at
either address size. -/
theorem mul_m_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.mul (.mem m))) := by
  refine matches_of_memAllA Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_mul_m haw w m choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ : ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)).run
          (resetStep σ)).bind fun r => (mulMemTail w p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]
    cases w
    case W8 => exact MUL_MEMb_step σ _ e md rm hrm haw hasz _ _ hEA
    all_goals exact MUL_MEMv_step _ σ _ e md rm hrm ho haw hasz _ _ hEA
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d, .Memory_Read,
    mulMemTail w p.upper.toBitVec,
    fun v f => mulStepW w (BitVec.ofInt w.bits v) σ p.upper.toBitVec f,
    fun v f => mulKW w (BitVec.ofInt w.bits v) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_mul_m aw w m s₀ p d (hd ▸ rfl),
    fun v _ => ⟨?_, fun f => ?_⟩⟩
  · rw [mulMemTail_run]
    exact choose4_picks fun f => ((), mulStepW w (BitVec.ofInt w.bits v) σ p.upper.toBitVec f)
  · have hr := mulW_rel w (BitVec.ofInt w.bits v) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩

theorem mul_placeable (w : Width) (src : RegOrMem w) : Placeable (.regular .W64 w (.mul src)) :=
  placeable_of_one_row _ (row w (mulForm w (isMem src)) [.ofRm src]) fun _ => by
    cases w <;> cases src <;> rfl

/-- Every `mul` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there (`memInScope32`), it has the row at 64 bits with a `67`, and otherwise none. -/
theorem mul32_proved (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (.mul src)) ∧ Placeable (.regular .W32 w (.mul src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.mul src)) val = rows32 src.mem? (mulRows w src) := fun _ => rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with r | m
    · cases h
    · exact ⟨mul_m_matches (.inl rfl) w m,
        placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl⟩

end KrakenSDM.Spec
