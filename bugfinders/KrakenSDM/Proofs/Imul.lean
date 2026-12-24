module

public import KrakenSDM.Proofs.Mul
import all Kraken.Mem

open Kraken.X64

/-!
# `imul`

Soundness and completeness of Kraken's one-operand `imul` (`F6 /5`, `F7 /5`) at every width, from
every register and every memory operand in scope: `AX` or `rDX:rAX` gets the signed product of `rAX`
and the source, with CF and OF set when it is not the sign extension of its low half. Both sides
leave SF, ZF, AF and PF undefined, as for `mul`.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem _root_.Int.emod_mul_ediv' (v a b : Int) (ha : 0 < a) (hb : 0 < b) : v % (a * b) / a = v / a % b := by
  have hab : 0 < a * b := Int.mul_pos ha hb
  have h0 : 0 ≤ v % (a * b) := Int.emod_nonneg _ (by omega)
  have h1 : v % (a * b) < a * b := Int.emod_lt_of_pos _ hab
  have hv : v = v % (a * b) + a * (b * (v / (a * b))) := by
    rw [← Int.mul_assoc]; have := Int.emod_add_mul_ediv v (a * b); omega
  conv => rhs; rw [hv]
  rw [Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left]
  refine (Int.emod_eq_of_lt (Int.ediv_nonneg h0 (by omega)) ?_).symm
  exact Int.ediv_lt_of_lt_mul ha (by rw [Int.mul_comm b a]; exact h1)

theorem two_pow_double (n : Nat) : (2 : Int) ^ (n * 2) = 2 ^ n * 2 ^ n := by
  rw [Nat.mul_two, Int.pow_add]

theorem take_ofInt2 (n : Nat) (v : Int) : (BitVec.ofInt (n * 2) v).take n = BitVec.ofInt n v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.toNat_ofInt]
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have hp2 : (0 : Int) < 2 ^ (n * 2) := Int.pow_pos (by decide)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_pow, Int.cast_ofNat_Int, two_pow_double]
  exact Int.emod_emod_of_dvd v (Int.dvd_mul_right _ _)

theorem drop_ofInt2 (n : Nat) (v : Int) :
    ((BitVec.ofInt (n * 2) v).drop n).setWidth n = BitVec.ofInt n (v >>> n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.drop, BitVec.toNat_ofInt, Int.shiftRight_eq_div_pow]
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have hp2 : (0 : Int) < 2 ^ (n * 2) := Int.pow_pos (by decide)
  rw [show n * 2 - n = n by omega, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_pow, Int.cast_ofNat_Int, two_pow_double,
    Int.emod_mul_ediv' _ _ _ hp hp]
  exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

/-- Whether a `2n`-bit product `P` is not the sign extension of its low `n` bits (IMUL's CF and OF). -/
def sxBad (n : Nat) (P : Int) : Bool := !decide ((BitVec.ofInt n P).signExtend (2 * n) = BitVec.ofInt (2 * n) P)

theorem sxBad_mul (n : Nat) (a b : BitVec n) :
    sxBad n (a.toInt * b.toInt) = (a.toInt * b.toInt != (BitVec.ofInt n (a.toInt * b.toInt)).toInt) := by
  have hP : (a.toInt * b.toInt).bmod (2 ^ (2 * n)) = a.toInt * b.toInt := by
    cases n with
    | zero => rw [BitVec.eq_nil a, BitVec.eq_nil b]; decide
    | succ k =>
      have ha1 := BitVec.toInt_lt (x := a); have ha2 := BitVec.le_toInt (x := a)
      have hb1 := BitVec.toInt_lt (x := b); have hb2 := BitVec.le_toInt (x := b)
      simp only [Nat.add_sub_cancel] at ha1 ha2 hb1 hb2
      have hk : ((2 ^ k : Nat) : Int) = 2 ^ k := by rw [Int.natCast_pow]; rfl
      have habs : (a.toInt * b.toInt).natAbs ≤ 2 ^ k * 2 ^ k := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
      have hpow : ((2 ^ (2 * (k + 1)) : Nat) : Int) = 4 * ((2 ^ k * 2 ^ k : Nat) : Int) := by
        rw [show 2 * (k + 1) = k + k + 2 by omega, Nat.pow_add, Nat.pow_add]; push_cast; simp only [Int.mul_comm]
      have hB : 0 < 2 ^ k * 2 ^ k := Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos k)
      apply Int.bmod_eq_of_le <;> rw [hpow] <;> generalize (2 ^ k * 2 ^ k : Nat) = B at * <;> omega
  simp only [sxBad, ← BitVec.toInt_inj, BitVec.toInt_signExtend, BitVec.toInt_ofInt, Int.bmod_bmod,
    show min (2 * n) n = n by omega, hP]
  generalize a.toInt * b.toInt = P
  rw [bne, Bool.not_inj_iff]
  by_cases h : P.bmod (2 ^ n) = P
  · rw [decide_eq_true h, h]; exact (beq_self_eq_true P).symm
  · rw [decide_eq_false h]; exact (beq_eq_false_iff_ne.mpr (Ne.symm h)).symm

/-- Intel's one-operand IMUL at width `w` by `b`, as the spec computes it: `P` is the signed product
of the low `w` bits of `RAX` and `b`; at 8 bits `AX` gets its low 16 bits, otherwise `rAX` and `rDX`
get its low and high halves; CF and OF are `sxBad`. -/
def imul1PostW (w : Width) (b : BitVec w.bits) (σ : St) (sf zf af pf : Bool) : St :=
  let P : Int := ((σ.gpr 0).setWidth w.bits).toInt * b.toInt
  let c := sxBad w.bits P
  { σ with
    gpr := if w = .W8 then update σ.gpr 0 ((σ.gpr 0).replaceLow (BitVec.ofInt 16 P))
      else update (update σ.gpr 0 (wr w (σ.gpr 0) (BitVec.ofInt w.bits P))) 2
        (wr w (σ.gpr 2) (BitVec.ofInt w.bits (P >>> w.bits)))
    rflags := setStatus σ.rflags c pf af zf sf c }

theorem Instr_IMUL_DOUBLE_run (w : Width) (b : BitVec w.bits) (σ : St) :
    (Instr_IMUL_DOUBLE w.bits ⟨w.bits, b⟩).run σ =
      choose4 fun sf zf af pf => .ok ((), imul1PostW w b σ sf zf af pf) := by
  cases w
  all_goals
  simp [-Isa.setSlice_mk, Instr_IMUL_DOUBLE, RAX, RDX, RAX_write, RDX_write, AX_write, gprRead, gprWrite, Merge_GPR,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  all_goals
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl, setSlice_full, Bits.as_mk, Outcome.bind]
  all_goals
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit_ite, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  all_goals (simp [choose4, imul1PostW, sxBad, Isa.Sign_Extend, setStatus, wr, gprPartWrite, gprWrite, gprRead,
    Isa.setSlice_mk, replaceLow16, update, BitVec.toInt_setWidth])

/-- The state after Intel's one-operand IMUL at width `w` by `b`, with the step ending at `nip`. -/
def imul1StepW (w : Width) (b : BitVec w.bits) (σ : St) (nip : BitVec 64) (f : Flags4) : St :=
  { imul1PostW w b σ f.1 f.2.1 f.2.2.1 f.2.2.2 with
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after one-operand `imul` at width `w` by `b`, given the values it picks for the
undefined flags (SF, ZF, AF, PF). -/
def imul1KW (w : Width) (b : BitVec w.bits) (s : MachineData) (pc : Int64) (f : Flags4) : MachineState :=
  let a := s.regs.get (Reg.low .rax w)
  let v := a.toInt * b.toInt
  let s := if w == .W8 then s.setReg (.low .rax .W16) (BitVec.ofInt 16 v)
    else
      let result := BitVec.ofInt (w.bits * 2) v
      (s.setReg (.low .rax w) (result.take w.bits)).setReg (.low .rdx w) ((result.drop w.bits).setWidth _)
  let c := v != (BitVec.ofInt w.bits v).toInt
  ⟨{ s with status := { cf := c, pf := f.2.2.2, af := f.2.2.1, zf := f.2.1, sf := f.1, of := c } }, pc⟩

theorem imul1W_rel (w : Width) (b : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64) (f : Flags4)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (imul1StepW w b σ pc.toBitVec f) ∧ Rel (imul1KW w b s pc f) (imul1StepW w b σ pc.toBitVec f) := by
  refine ⟨Inv_flags σ hinv _ _ _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, -, -, hdf, -, -, -, -⟩ := id hrel
  have ha : σ.gpr 0 = s.regs.get64 .rax := hg .rax
  cases w <;> refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
  all_goals first
    | (simp only [imul1KW, imul1StepW, imul1PostW, flagsOf_setStatus, Reg64s.get_low, ← ha, sxBad_mul]; done)
    | (simp only [imul1StepW, imul1PostW]; rw [setStatus_df]; exact hdf)
    | skip
  all_goals intro r
  all_goals
    have h0 : (0 : Fin 32) = Reg64.rax.fin := rfl
    have h2 : (2 : Fin 32) = Reg64.rdx.fin := rfl
    simp (config := {decide := true}) only [imul1KW, imul1StepW, imul1PostW, h0, h2, update_fin, MachineData.setReg,
      Reg64s.set_low _ _ .W16 trivial, Reg64s.set_low _ _ .W32 trivial, Reg64s.set_low _ _ .W64 trivial,
      Reg64s.get64_set64, hg, Reg64s.get_low, take_ofInt2, drop_ofInt2, ite_true, ite_false]
  all_goals by_cases hd : r = .rdx <;> by_cases ha : r = .rax <;> simp_all [wr]

/-- The spec form `imul` uses at width `w` with a register (`m = false`) or memory source. -/
def imul1Form (w : Width) (m : Bool) : FormName :=
  match w == .W8, m with
  | true, false => .IMUL_GPR8 | true, true => .IMUL_MEMb | false, false => .IMUL_GPRv | false, true => .IMUL_MEMv

theorem encode_imul1_r (w : Width) (r : Reg w) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (.imul1 (.reg r))) choice val = some e) :
    e.form = imul1Form w false ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, 5, (regNum r).1 % 8) ∧ e.fields.rexB = (regNum r).1 / 8 ∧
      ((regNum r).2.1 → e.rex = true) ∧ ((regNum r).2.2 → e.rex = false) := by
  obtain ⟨r', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, imul1Rows, isMem, List.mem_cons, List.not_mem_nil, or_false] at hr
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


theorem Instr_IMUL_DOUBLE_step (w : Width) (b : BitVec w.bits) (σ : St) (nip : BitVec 64) :
    (do Next_IP_write ⟨64, nip⟩; Instr_IMUL_DOUBLE (w.bits : Int) ⟨w.bits, b⟩; unless (← Branch_Taken) do RIP_write (← Next_IP)
      : M Unit).run { σ with branchTaken := false, defaultErrorCode := 0 } =
      choose4 fun sf zf af pf => .ok ((), imul1StepW w b σ nip (sf, zf, af, pf)) := by
  simp only [run_bind, run_Next_IP_write, Outcome.bind, Instr_IMUL_DOUBLE_run]
  rfl

/-- The spec's `imul r8` (`F6 /5`). -/
theorem IMUL_GPR8_run (r : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 5, (regNum r).1 % 8)) (hB : e.fields.rexB = (regNum r).1 / 8)
    (hd1 : (regNum r).2.1 → e.rex = true) (hd2 : (regNum r).2.2 → e.rex = false) :
    (step (Form.IMUL_GPR8 (e.decode pc σ.ds))).run σ =
      choose4 fun sf zf af pf => .ok ((), imul1StepW .W8 (regs.get r) σ (pc + BitVec.ofNat 64 e.ipOffset) (sf, zf, af, pf)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  rw [← Instr_IMUL_DOUBLE_step]
  simp only [step, Form.IMUL_GPR8, hdr, rexflag, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false]
  rw [Read_GPR8_run { σ with branchTaken := false, defaultErrorCode := 0 } hlma hcs r _ hd1 hd2 regs hg]
  rfl

/-- The spec's `imul r` at 16, 32 or 64 bits (`F7 /5`). -/
theorem IMUL_GPRv_run_w (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, 5, s.num % 8)) (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.IMUL_GPRv (e.decode pc σ.ds))).run σ =
      choose4 fun sf zf af pf => .ok ((), imul1StepW w ((σ.gpr s.fin).setWidth w.bits) σ
        (pc + BitVec.ofNat 64 e.ipOffset) (sf, zf, af, pf)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  rw [← Instr_IMUL_DOUBLE_step]
  simp only [step, Form.IMUL_GPRv, hdr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false]
  rw [Read_GPR_run { σ with branchTaken := false, defaultErrorCode := 0 } hlma hcs]
  simp only [Outcome.bind, slice_low]
  rfl


theorem interp_imul1_r [Labels] (w : Width) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.imul1 (.reg r))) st p).All post ↔
      ∀ f : Flags4, post (imul1KW w (st.regs.get r) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All]
  exact ⟨fun h f => h f.1 f.2.1 f.2.2.1 f.2.2.2, fun h sf zf af pf => h (sf, zf, af, pf)⟩

/-- Kraken's `imul r` matches Intel's spec at every width, for every register an assembler accepts. -/
theorem imul1_r_matches (w : Width) (r : Reg w) : MatchesSDM (.regular .W64 w (.imul1 (.reg r))) := by
  refine matches_of_stepAll Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hf, ho, hlen, hrm, hB, hd1, hd2⟩ := encode_imul1_r w r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      choose4 fun sf zf af pf => .ok ((), imul1StepW w (s₀.regs.get r) σ p.upper.toBitVec (sf, zf, af, pf)) := by
    simp only [Sdm.runAt, hf, ← hu]
    cases w
    case W8 => exact IMUL_GPR8_run r σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2
    all_goals
      cases r with | low q _ => ?_
      simp only [regNum_low_fst] at hrm hB
      rw [Reg64s.get_low, ← hrel.gpr]
      exact IMUL_GPRv_run_w _ q σ hinv _ e hrm hB ho
  refine ⟨fun f => imul1StepW w (s₀.regs.get r) σ p.upper.toBitVec f, fun f => imul1KW w (s₀.regs.get r) s₀ p.upper f,
    ?_, fun f => ?_, fun post => interp_imul1_r w r s₀ p post⟩
  · rw [hrun]; exact choose4_picks fun f => ((), imul1StepW w (s₀.regs.get r) σ p.upper.toBitVec f)
  · have hr := imul1W_rel w (s₀.regs.get r) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩


/-- What `imul m` does once the operand has been read. -/
def imul1MemTail (w : Width) (nip : BitVec 64) (r : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Instr_IMUL_DOUBLE (w.bits : Int) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem imul1MemTail_run (w : Width) (σ : St) (nip : BitVec 64) (v : BitVec w.bits) :
    (imul1MemTail w nip ⟨w.bits, v⟩).run (resetStep σ) =
      choose4 fun sf zf af pf => .ok ((), imul1StepW w v σ nip (sf, zf, af, pf)) :=
  Instr_IMUL_DOUBLE_step w v σ nip

/-- The spec's `imul m8` (`F6 /5`), up to the operand read. -/
theorem IMUL_MEMb_step (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 5, rm)) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.IMUL_MEMb (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8).bits : Int)).run (resetStep σ)).bind fun r =>
          (imul1MemTail .W8 nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.IMUL_MEMb, hd_as, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  simp only [Outcome.bind_assoc, imul1MemTail, run_bind]
  rfl

/-- The spec's `imul m` at 16, 32 or 64 bits (`F7 /5`), up to the operand read. -/
theorem IMUL_MEMv_step (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 5, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.IMUL_MEMv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (imul1MemTail w nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.IMUL_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  simp only [Outcome.bind_assoc, imul1MemTail, run_bind]

/-- `imul1Rows` without a `67` is `imul1Rows`. -/
theorem imul1Rows_withAsz_false (w : Width) (src : RegOrMem w) : (imul1Rows w src).map (·.withAsz false) = imul1Rows w src := by
  cases w <;> cases src <;> rfl

/-- The rows of `imul m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem imul1_m_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.imul1 (.mem m))) val) : r ∈ (imul1Rows w (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (.imul1 (.mem m))) val = rows32 (some m) (imul1Rows w (.mem m)) from rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [show rows (.regular .W64 w (.imul1 (.mem m))) val = imul1Rows w (.mem m) from rfl, ← imul1Rows_withAsz_false] at hr
    exact hr

theorem encode_imul1_m {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.imul1 (.mem m))) choice val = some e) :
    e.form = imul1Form w true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 5, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := imul1_m_rows haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [imul1Rows, isMem, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  cases w <;> simp only [show (Width.W8 == .W8) = true from rfl, show (Width.W16 == .W8) = false from rfl,
    show (Width.W32 == .W8) = false from rfl, show (Width.W64 == .W8) = false from rfl] at he
  all_goals
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 5) trivial m [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e he
    refine ⟨by rw [hf]; rfl, by simp (config := {decide := true}) [ho, Row.withAsz, row, formRow,
      FormEncoding.sizeFor, form_encoding], by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits],
      by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

theorem interp_imul1_m [Labels] (aw : Width) (w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.imul1 (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      ∀ f : Flags4, post (imul1KW w (BitVec.ofInt w.bits i) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Kraken.Effects.All, Option.some.injEq, exists_eq_left']
    exact ⟨fun h f => h f.1 f.2.1 f.2.2.1 f.2.2.2, fun h sf zf af pf => h (sf, zf, af, pf)⟩

/-- Kraken's `imul m` matches Intel's spec at every width, for every memory operand in scope, at
either address size. -/
theorem imul1_m_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.imul1 (.mem m))) := by
  refine matches_of_memAllA Flags4 _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_imul1_m haw w m choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ : ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)).run
          (resetStep σ)).bind fun r => (imul1MemTail w p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]
    cases w
    case W8 => exact IMUL_MEMb_step σ _ e md rm hrm haw hasz _ _ hEA
    all_goals exact IMUL_MEMv_step _ σ _ e md rm hrm ho haw hasz _ _ hEA
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d, .Memory_Read,
    imul1MemTail w p.upper.toBitVec,
    fun v f => imul1StepW w (BitVec.ofInt w.bits v) σ p.upper.toBitVec f,
    fun v f => imul1KW w (BitVec.ofInt w.bits v) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_imul1_m aw w m s₀ p d (hd ▸ rfl),
    fun v _ => ⟨?_, fun f => ?_⟩⟩
  · rw [imul1MemTail_run]
    exact choose4_picks fun f => ((), imul1StepW w (BitVec.ofInt w.bits v) σ p.upper.toBitVec f)
  · have hr := imul1W_rel w (BitVec.ofInt w.bits v) s₀ σ p.upper _ f hinv hrel
    exact ⟨hr.1, rfl, hr.2⟩

theorem imul1_placeable (w : Width) (src : RegOrMem w) : Placeable (.regular .W64 w (.imul1 src)) :=
  placeable_of_one_row _ (row w (imul1Form w (isMem src)) [.ofRm src]) fun _ => by
    cases w <;> cases src <;> rfl

/-- Every one-operand `imul` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a
memory operand in scope there (`memInScope32`), it has the row at 64 bits with a `67`, and otherwise
none. -/
theorem imul1_32_proved (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (.imul1 src)) ∧ Placeable (.regular .W32 w (.imul1 src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (.imul1 src)) val = rows32 src.mem? (imul1Rows w src) := fun _ => rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with r | m
    · cases h
    · exact ⟨imul1_m_matches (.inl rfl) w m,
        placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl⟩

end KrakenSDM.Spec
