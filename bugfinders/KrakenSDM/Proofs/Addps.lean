module

public import KrakenSDM.Proofs.Fp
public import KrakenSDM.Proofs.Xmm
import all Kraken.Mem

open Kraken.X64

/-!
# `addps` and `subps`

Soundness and completeness of Kraken's SSE `addps` (`NP 0F 58 /r`) and `subps` (`NP 0F 5C /r`), for
`xmm0` to `xmm15`, from a register or any memory operand.

Kraken applies `sseBinOp` to the four single-precision lanes. The spec runs `FP::Arithmetic` on
each lane, ORs the lanes' exception flags into `MXCSR`, and raises an exception if one is unmasked.
Under `Rel`'s `MXCSR` clause (GAP-12: round to nearest, no `DAZ`, no `FTZ`, every exception masked)
`FP::Arithmetic`'s result is `sseBinOp`'s on every pair of encodings (`FP_Arithmetic_run`, over the
environment's IEEE 754 library, `TRUST.md`), nothing is raised, and only `MXCSR`'s status flags
change (`Check_Exceptions_masked`), which `Rel` does not constrain. The two instructions share
their spec code but for the operation (`psBody`, `psRR`, `psRM`, each equal to the generated code
by `rfl`), so each fact is proved once. The memory operand must be 16-byte aligned on both sides,
as for `paddd`.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem FP_Unpack_run (σ : St) (a : BitVec 32) :
    (FP.Unpack ⟨32, a⟩ 8 false).run σ = .ok ({ bits := a }, σ) := by
  simp [FP.Unpack, IEEE754Context, pfloatOf, PFloatUnpack, Outcome.bind]

/-- A spec operation and the `Float32` operation Kraken uses for it. -/
def FpOp (op : FP.Arithmetic_Op_Type) (f : Float32 → Float32 → Float32) : Prop :=
  (op = .FP_ADD ∧ f = (· + ·)) ∨ (op = .FP_SUB ∧ f = (· - ·))

theorem FP_Arithmetic_run (σ : St) (op : FP.Arithmetic_Op_Type) (f : Float32 → Float32 → Float32) (hop : FpOp op f)
    (a b : BitVec 32) :
    ∃ exc : Bits, exc.w = 6 ∧ (FP.Arithmetic op ⟨32, a⟩ ⟨32, b⟩ false .RNE false true).run σ =
      .ok ((⟨32, sseBinOp f a b⟩, exc), σ) := by
  simp only [FP.Arithmetic, FP.Rounding_Context, IEEE754Context, run_bind]
  simp (config := {decide := true}) only [Isa.assert, Outcome.bind, FP_Unpack_run, IsaEq.eq, ite_true, ite_false,
    run_pure, run_lift_ok, Outcome.pure_eq, UFloatIsNaN, UFloat.isnan, sseBinOp, toFloat32_isNaN]
  by_cases ha : f32IsNaN a = true
  · simp only [ha, ite_true, run_bind, UFloatRound, UFloat.isnan, run_lift_ok, Outcome.bind, MXCSR, run_get, run_pure]
    exact ⟨_, rfl, rfl⟩
  by_cases hb : f32IsNaN b = true
  · simp only [ha, hb, ite_true, ite_false, run_bind, UFloatRound, UFloat.isnan, run_lift_ok, Outcome.bind, MXCSR,
      run_get, run_pure, Bool.false_eq_true]
    exact ⟨_, rfl, rfl⟩
  simp only [Bool.not_eq_true] at ha hb
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨u, hu, hbits⟩ := roundedOp_bits (· + ·) (· + ·) a b ha hb
    simp (config := {decide := true}) only [ha, hb, ite_false, ite_true, run_bind, UFloatAdd, hu, run_lift_ok,
      Outcome.bind, MXCSR, run_get, run_pure, Bool.false_eq_true, UFloat.pack, decide_false]
    simp only [hbits]
    exact ⟨_, rfl, rfl⟩
  · obtain ⟨u, hu, hbits⟩ := roundedOp_bits (· - ·) (· - ·) a b ha hb
    simp (config := {decide := true}) only [ha, hb, ite_false, ite_true, run_bind, UFloatSub, hu, run_lift_ok,
      Outcome.bind, MXCSR, run_get, run_pure, Bool.false_eq_true, UFloat.pack, decide_false]
    simp only [hbits]
    exact ⟨_, rfl, rfl⟩

/-- The exception flags `FP::Arithmetic` computes for one lane. -/
def laneExc (σ : St) (op : FP.Arithmetic_Op_Type) (a b : BitVec 32) : BitVec 6 :=
  match (FP.Arithmetic op ⟨32, a⟩ ⟨32, b⟩ false .RNE false true).run σ with
  | .ok ((_, e), _) => e.v.setWidth 6
  | _ => 0

theorem FP_Arithmetic_lane (σ : St) (op : FP.Arithmetic_Op_Type) (f : Float32 → Float32 → Float32) (hop : FpOp op f)
    (a b : BitVec 32) :
    (FP.Arithmetic op ⟨32, a⟩ ⟨32, b⟩ false .RNE false true).run σ =
      .ok ((⟨32, sseBinOp f a b⟩, ⟨6, laneExc σ op a b⟩), σ) := by
  obtain ⟨⟨w, e⟩, hw, h⟩ := FP_Arithmetic_run σ op f hop a b
  cases hw
  simp only [laneExc, h, BitVec.setWidth_eq]

/-- `MXCSR` fields under `Rel`'s clause: no `DAZ`, no `FTZ`, round to nearest, every exception masked. -/
theorem mxcsr_fields (m : BitVec 32) (h : m.extractLsb' 6 10 = (0x1F80#32).extractLsb' 6 10) :
    MXCSR_Type.DAZ ⟨32, m⟩ = Isa.bv 1 0 ∧ MXCSR_Type.FTZ ⟨32, m⟩ = Isa.bv 1 0 ∧
      MXCSR_Type.UM ⟨32, m⟩ = Isa.bv 1 1 ∧ MXCSR_Type.Exception_Masks ⟨32, m⟩ = Isa.bv 6 0x3f ∧
      MXCSR_Type.RC ⟨32, m⟩ = Isa.bv 2 0 := by
  have key : ∀ (j w : Nat), j + w ≤ 10 →
      (m >>> (6 + j)).setWidth w = ((m.extractLsb' 6 10) >>> j).setWidth w := fun j w hjw => by
    ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
    simp (disch := omega) [show 6 + j + i = 6 + (j + i) by omega]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (⟨1, (m >>> (6 + 0)).setWidth 1⟩ : Bits) = ⟨1, 0#1⟩
    rw [key 0 1 (by omega), h]; decide
  · show (⟨1, (m >>> (6 + 9)).setWidth 1⟩ : Bits) = ⟨1, 0#1⟩
    rw [key 9 1 (by omega), h]; decide
  · show (⟨1, (m >>> (6 + 5)).setWidth 1⟩ : Bits) = ⟨1, 1#1⟩
    rw [key 5 1 (by omega), h]; decide
  · show (⟨6, (m >>> (6 + 1)).setWidth 6⟩ : Bits) = ⟨6, 63#6⟩
    rw [key 1 6 (by omega), h]; decide
  · show (⟨2, (m >>> (6 + 7)).setWidth 2⟩ : Bits) = ⟨2, 0#2⟩
    rw [key 7 2 (by omega), h]; decide

/-- `FP::Check_Exceptions` with every exception masked: the flags are ORed into `MXCSR`'s status
bits, the control bits stay, and nothing is raised. -/
theorem Check_Exceptions_masked (σ : St) (E : BitVec 6) :
    ∃ m' : BitVec 32, m'.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10 ∧
      (FP.Check_Exceptions ⟨6, E⟩ (Isa.bv 6 0x3f)).run σ = .ok ((), { σ with mxcsr := m' }) := by
  have hz : E &&& ~~~(63#6) = 0#6 := by
    rw [show ~~~(63#6) = 0#6 by decide, BitVec.and_zero]
  simp only [FP.Check_Exceptions, MXCSR, MXCSR_write, MXCSR_Type.set_Exception_Flags, MXCSR_Type.Exception_Flags,
    run_bind, run_get, run_pure, Outcome.bind, Sliceable.slice_mk, Isa.setSlice_mk, Bits.as_mk, run_lift_ok,
    run_modify, Logic.and, Logic.not, Bits.and, Bits.same, checked_eq, Isa.bv, Isa.Is_Zero_mk]
  simp only [BitVec.setWidth_eq, hz]
  refine ⟨_, ?_, rfl⟩
  generalize BitVec.setWidth (Int.toNat 6) (Bits.v (Logic.or _ _)) = V
  change BitVec.extractLsb' 6 10 (σ.mxcsr &&& ~~~(BitVec.setWidth 32 (BitVec.allOnes 6) <<< 0) |||
    BitVec.setWidth 32 (V : BitVec 6) <<< 0) = _
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp (disch := omega) [show ¬ (6 + i < 6) by omega]
  intro _; omega

/-- The body of `Instr_ADDPf` and `Instr_SUBPf`, which differ only in the operation they pass to
`FP::Arithmetic`. -/
def psBody (arith : Bits → Bits → Bool → Rounding_Mode → Bool → Bool → M (Bits × FP_Exception_Flags_Type))
    (element_size : Int) (register_size : Int) (src1 : Bits) (src2 : Bits) (context : Instruction_Context)
    (mod : Bits) : M Bits := do
  let elements := (← Isa.div register_size element_size)
  let denormals_are_zeros := (← FP_Get_DAZ element_size)
  let flush_subnormals := (← FP_Get_FTZ element_size)
  let mask_underflow := (IsaEq.eq (← MXCSR).UM (Isa.bv 1 0x1))
  let exception_masks := (← MXCSR).Exception_Masks
  let suppress_all_exceptions := (Logic.and (IsaEq.eq context.evex_b (Isa.bv 1 0x1)) (IsaEq.eq mod (Isa.bv 2 0x3)))
  let rc := (← if (Logic.and (IsaEq.eq context.evex_b (Isa.bv 1 0x1)) (IsaEq.eq mod (Isa.bv 2 0x3))) then (do pure context.evex_LLRC) else (do pure (← MXCSR).RC))
  let rounding_mode := (← FP.Decode_Rounding_Mode rc)
  let mut all_exceptions := (Isa.Zero (6 : Int))
  let mut result := (Isa.Zero register_size)
  for i in Isa.intRange (0 : Int) (elements - (1 : Int)) do
    let op1 := (Sliceable.slice src1 (i * element_size) element_size)
    let op2 := (Sliceable.slice src2 (i * element_size) element_size)
    let (r, exceptions) := (← arith op1 op2 denormals_are_zeros rounding_mode flush_subnormals mask_underflow)
    all_exceptions := (Logic.or all_exceptions exceptions)
    let t0 := (i * element_size)
    let t1 := element_size
    result := Isa.setSlice result t0 t1 r
  let reported_exceptions := (if suppress_all_exceptions then (Isa.Zero (6 : Int)) else all_exceptions)
  FP.Check_Exceptions reported_exceptions exception_masks
  return result

theorem psBody_run (arith : Bits → Bits → Bool → Rounding_Mode → Bool → Bool → M (Bits × FP_Exception_Flags_Type))
    (g : BitVec 32 → BitVec 32 → BitVec 32) (ex : BitVec 32 → BitVec 32 → BitVec 6) (σ : St)
    (hl : ∀ a b, (arith ⟨32, a⟩ ⟨32, b⟩ false .RNE false true).run σ = .ok ((⟨32, g a b⟩, ⟨6, ex a b⟩), σ))
    (hm : σ.mxcsr.extractLsb' 6 10 = (0x1F80#32).extractLsb' 6 10)
    (c : Instruction_Context) (hc : c.evex_b = Isa.bv 1 0) (md : Bits) (x y : BitVec 128) :
    ∃ m' : BitVec 32, m'.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10 ∧
      (psBody arith 32 128 ⟨128, x⟩ ⟨128, y⟩ c md).run σ =
        .ok (⟨128, BitVec.lanesBinOp 32 g x y⟩, { σ with mxcsr := m' }) := by
  obtain ⟨hdaz, hftz, hum, hmask, hrc⟩ := mxcsr_fields _ hm
  simp only [psBody, Isa.intRange, run_bind, FP_Get_DAZ, FP_Get_FTZ, MXCSR, run_get, run_pure, Outcome.bind, hc]
  have hne : (Isa.bv 1 0 == Isa.bv 1 1) = false := by decide
  have hne' : ¬ (Isa.bv 1 0 = Isa.bv 1 1) := by decide
  simp [Isa.div, List.range, List.range.loop, Outcome.bind, Isa.Zero, hdaz, hftz, hum,
    hmask, hrc, FP.Decode_Rounding_Mode, hne, hne', hl, Logic.or, Bits.or, Bits.same]
  generalize (ex _ _ ||| _ ||| _ ||| _) = E
  obtain ⟨m', hm', hce⟩ := Check_Exceptions_masked σ E
  refine ⟨m', hm', ?_⟩
  rw [hce]
  simp only [Outcome.bind, Outcome.ok.injEq, Prod.mk.injEq, Bits.mk_inj, and_true]
  have m1 : (340282366920938463444927863362353627135#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 32) := by decide
  have m2 : (340282366841710300967557013911933812735#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 64) := by decide
  have m3 : (79228162514264337593543950335#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 96) := by decide
  rw [m1, m2, m3, packedBinOp_128_32]
  have sw : ∀ (k : Nat) (z : BitVec 128), (z >>> k).setWidth 32 = z.extractLsb' k 32 := fun k z => by
    ext j hj; simp [BitVec.getElem_extractLsb']
  have sw0 : ∀ (z : BitVec 128), z.setWidth 32 = z.extractLsb' 0 32 := fun z => by
    ext j hj; simp [BitVec.getElem_extractLsb']
  simp only [sw, sw0]
  generalize g (BitVec.extractLsb' 0 32 x) (BitVec.extractLsb' 0 32 y) = D
  generalize g (BitVec.extractLsb' 32 32 x) (BitVec.extractLsb' 32 32 y) = C
  generalize g (BitVec.extractLsb' 64 32 x) (BitVec.extractLsb' 64 32 y) = B
  generalize g (BitVec.extractLsb' 96 32 x) (BitVec.extractLsb' 96 32 y) = A
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hap : ∀ {m n} (u : BitVec m) (v : BitVec n), u.append v = u ++ v := fun _ _ => rfl
  simp only [hap, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h1 : i < 32 <;> by_cases h2 : i < 64 <;> by_cases h3 : i < 96 <;> simp (disch := omega) [h1, h2, h3, hi, Nat.sub_lt_iff_lt_add, Nat.sub_sub] <;> omega

/-- The memory forms `ADDPS_XMMps_MEMps` and `SUBPS_XMMps_MEMps`, over the `Instr_` function they call. -/
def psRM (instr : Int → Int → Bits → Bits → Instruction_Context → Bits → M Bits) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let address_size := d.address_size
  let register_size := (128 : Int)
  let element_size := (32 : Int)
  let disp8n := (1 : Int)
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address address_size context mod rm disp8n ip)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let effective_address := (Handle_RIP_Relative_Address address_size is_rip_relative ea_offset next_ip0)
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_OSZ_Prefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  let src2 := (← Logical_Mem_Read segment effective_address register_size (alignment_type := Memory_Alignment_Type.Explicitly_Aligned))
  Next_IP_write next_ip0
  let result := (← instr element_size register_size src1 src2 context mod)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- The register forms `ADDPS_XMMps_XMMps` and `SUBPS_XMMps_XMMps`, likewise. -/
def psRR (instr : Int → Int → Bits → Bits → Instruction_Context → Bits → M Bits) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let register_size := (128 : Int)
  let element_size := (32 : Int)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let src2 := (← Read_XMM (Calculate_RM mod rm context) register_size)
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_OSZ_Prefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  Next_IP_write ip
  let result := (← instr element_size register_size src1 src2 context mod)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- `addps` or `subps`: Kraken's constructor and `Float32` operation, with the spec's operation and
its register and memory forms. -/
inductive PsOp : (AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) → (Float32 → Float32 → Float32) →
    FP.Arithmetic_Op_Type → FormName → FormName → Prop
  | add : PsOp .addps (· + ·) .FP_ADD .ADDPS_XMMps_XMMps .ADDPS_XMMps_MEMps
  | sub : PsOp .subps (· - ·) .FP_SUB .SUBPS_XMMps_XMMps .SUBPS_XMMps_MEMps

section
variable {k : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128} {f : Float32 → Float32 → Float32}
  {op : FP.Arithmetic_Op_Type} {rr rm : FormName}

theorem PsOp.fpOp (h : PsOp k f op rr rm) : FpOp op f := by
  cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem PsOp.run_rr (h : PsOp k f op rr rm) : rr.run = psRR (psBody (FP.Arithmetic op)) := by cases h <;> rfl
theorem PsOp.run_rm (h : PsOp k f op rr rm) : rm.run = psRM (psBody (FP.Arithmetic op)) := by cases h <;> rfl

/-- Kraken's `addps xmm, xmm` and `subps xmm, xmm`. -/
theorem interp_ps_rr [Labels] (h : PsOp k f op rr rm) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        (BitVec.lanesBinOp 32 (sseBinOp f) (st.zmms.get (.xmm d)) (st.zmms.get (.xmm s))), p.upper⟩ := by
  rw [lanesBinOp_eq_packedBinOp32]; cases h <;> exact Iff.rfl

/-- Kraken's `addps xmm, m128` and `subps xmm, m128`: the address must be 16-byte aligned and the
load must succeed. -/
theorem interp_ps_rm [Labels] (aw : Width) (h : PsOp k f op rr rm) (d : RegMm) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (k (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          (BitVec.lanesBinOp 32 (sseBinOp f) (st.zmms.get (.xmm d)) (BitVec.ofInt 128 i)), p.upper⟩ := by
  simp only [lanesBinOp_eq_packedBinOp32]
  cases h
  all_goals
    simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, isAligned]
    by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
    · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false, true_and]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp_all [Kraken.Effects.All]

/-- What `encode` gives for `addps xmm, xmm` and `subps xmm, xmm`: `0F 58 /r` and `0F 5C /r`, with
no `66` prefix. -/
theorem encode_ps_rr (h : PsOp k f op rr rm) (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = rr ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.osz = false := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases h
  all_goals
    simp only [instr_eqns, psRows] at hr
    by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
      simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hr
    subst hr
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    refine ⟨hd, hs, rfl, ?_⟩
    simp (config := {decide := true})

/-- What `encode` gives for `addps xmm, m128` and `subps xmm, m128`. -/
theorem encode_ps_m {aw : Width} (haw : AddrW aw) (h : PsOp k f op rr rm) (d : RegMm) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.avx aw .W128 (k (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = rm ∧ e.fields.osz = false ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md r b x tail, memFields val wide m = some (md, r, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, r) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  cases h <;>
  · obtain ⟨hd, hform, hasz, hnp, hrest⟩ :=
      encode_sse_memA haw _ rfl _ (fun _ => rfl) _ d m choice val e (fun _ => rfl) rfl he
    exact ⟨hd, hform, hnp rfl, hasz, hrest⟩

end

/-- `σ` with `MXCSR` set to `m`. -/
def withMxcsr (σ : St) (m : BitVec 32) : St := { σ with mxcsr := m }

/-- Changing `MXCSR`'s status flags keeps `Inv` and `Rel`. -/
theorem withMxcsr_rel (st : MachineState) (σ : St) (m : BitVec 32) (hm : m.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10)
    (hinv : Inv σ) (hrel : Rel st σ) : Inv (withMxcsr σ m) ∧ Rel st (withMxcsr σ m) :=
  ⟨hinv.congr rfl rfl, { hrel with mxcsr := hm.trans hrel.mxcsr }⟩

section
variable (arith : Bits → Bits → Bool → Rounding_Mode → Bool → Bool → M (Bits × FP_Exception_Flags_Type))
  (g : BitVec 32 → BitVec 32 → BitVec 32) (ex : St → BitVec 32 → BitVec 32 → BitVec 6)
  (hl : ∀ τ a b, (arith ⟨32, a⟩ ⟨32, b⟩ false .RNE false true).run τ = .ok ((⟨32, g a b⟩, ⟨6, ex τ a b⟩), τ))
include hl

/-- The spec's `addps xmm, xmm` and `subps xmm, xmm`, with `MXCSR`'s control bits at their default:
the packed result is written, and only `MXCSR`'s status flags change otherwise. -/
theorem PS_RR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ)
    (hmx : σ.mxcsr.extractLsb' 6 10 = (0x1F80#32).extractLsb' 6 10) (pc : BitVec 64)
    (e : Enc) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (hosz : e.fields.osz = false) (hrep0 : e.fields.rep = none) :
    ∃ m' : BitVec 32, m'.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10 ∧
      (step (psRR (psBody arith) (e.decode pc σ.ds))).run σ =
        .ok ((), xmmPost d (BitVec.lanesBinOp 32 g ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128))
          (withMxcsr σ m') (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : Calculate_RM (e.decode pc σ.ds).mod (e.decode pc σ.ds).rm (e.decode pc σ.ds).context = xidx s.num := by
    simp only [Enc.decode, hrm, Option.getD_some]
    exact Calculate_RM_reg _ s.num hs (by simp only [Enc.context, hB]) rfl rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have ho : (e.decode pc σ.ds).context.osz_prefix_present = false := hosz
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  obtain ⟨m', hm', hbody⟩ := psBody_run arith g (ex _) (popStart σ (pc + BitVec.ofNat 64 e.ipOffset)) (hl _) hmx
    (e.decode pc σ.ds).context rfl (e.decode pc σ.ds).mod (((resetStep σ).zmm d.fin).setWidth 128)
    (((resetStep σ).zmm s.fin).setWidth 128)
  refine ⟨m', hm', ?_⟩
  simp only [step, psRR, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hrep, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, cond_OSZ_Prefix, ho,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl, hbody]
  simp only [Outcome.bind]
  rw [show ({ popStart σ (pc + BitVec.ofNat 64 e.ipOffset) with mxcsr := m' } : St) =
    popStart (withMxcsr σ m') (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv (withMxcsr σ m') _ (h.congr rfl rfl)) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `addps xmm, m128` and `subps xmm, m128` do after the read. -/
def psMemTail (d : RegMm) (nip : BitVec 64) (c : Instruction_Context) (md : Bits) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← psBody arith 32 128 a v c md
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

omit hl in
/-- The spec's `addps xmm, m128` and `subps xmm, m128`, up to the memory read. -/
theorem PS_M_step (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    (hosz : e.fields.osz = false) (hrep0 : e.fields.rep = none) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (psRM (psBody arith) (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (psMemTail arith d nip (e.decodeA pc σ.ds).context (Isa.bv 2 md) ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run
            r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have ho : (e.decodeA pc σ.ds).context.osz_prefix_present = false := hosz
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, psRM, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hrep, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, cond_OSZ_Prefix, ho,
    Bool.false_eq_true, ite_false, hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, psMemTail]
  rfl

theorem psMemTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ)
    (hmx : σ.mxcsr.extractLsb' 6 10 = (0x1F80#32).extractLsb' 6 10) (nip : BitVec 64)
    (c : Instruction_Context) (hc : c.evex_b = Isa.bv 1 0) (md : Bits) (x v : BitVec 128) :
    ∃ m' : BitVec 32, m'.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10 ∧
      (psMemTail arith d nip c md ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) =
        .ok ((), xmmPost d (BitVec.lanesBinOp 32 g x v) (withMxcsr σ m') nip) := by
  obtain ⟨m', hm', hbody⟩ := psBody_run arith g (ex _) (popStart σ nip) (hl _) hmx c hc md x v
  refine ⟨m', hm', ?_⟩
  simp only [psMemTail, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, hbody]
  simp only [Outcome.bind]
  rw [show ({ popStart σ nip with mxcsr := m' } : St) = popStart (withMxcsr σ m') nip from rfl,
    Write_XMM_run _ (popStart_inv (withMxcsr σ m') _ (h.congr rfl rfl)) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

end

section
variable {k : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128} {f : Float32 → Float32 → Float32}
  {op : FP.Arithmetic_Op_Type} {rr rm : FormName}

/-- Kraken's `addps xmm, xmm` and `subps xmm, xmm` match Intel's spec, for `xmm0` to `xmm15`: both
give `sseBinOp` of the four lanes and keep bits 128 and up of the destination; the spec also sets
`MXCSR` status flags, which Kraken does not have. -/
theorem ps_rr_matches (h : PsOp k f op rr rm) (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ (hi := by cases h <;> rfl) fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB, hosz⟩ := encode_ps_rr h d s choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  obtain ⟨m', hm', hstep⟩ := PS_RR_run (FP.Arithmetic op) (sseBinOp f) (fun τ => laneExc τ op)
    (fun τ a b => FP_Arithmetic_lane τ op f h.fpOp a b) d s hd hs σ hinv hrel.mxcsr p.lower.toBitVec e hrm hR hB hosz
    (by rw [encode_rep he (by cases h <;> rfl), hf]; cases h <;> rfl)
  obtain ⟨hinv', hrel'⟩ := withMxcsr_rel _ σ m' hm' hinv hrel
  generalize hv : BitVec.lanesBinOp 32 (sseBinOp f) (s₀.zmms.get (.xmm d)) (s₀.zmms.get (.xmm s)) = v
  have hr := xmm_rel d v s₀ (withMxcsr σ m') p.upper _ hinv' hrel'
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v (withMxcsr σ m') p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, h.run_rr, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_ps_rr h, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v (withMxcsr σ m') p.upper.toBitVec)

/-- Kraken's `addps xmm, m128` and `subps xmm, m128` match Intel's spec, for `xmm0` to `xmm15` and
every memory operand in scope: both fault (#GP) when the address is not 16-byte aligned, and when it
is unmapped. -/
theorem ps_m_matches {aw : Width} (haw : AddrW aw) (h : PsOp k f op rr rm) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (k (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ (hi := by cases h <;> rfl) fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, hosz, hasz, wide, md, r, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_ps_m haw h d m choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md r b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := PS_M_step (FP.Arithmetic op) d hd σ hinv p.lower.toBitVec e md r hrm hR hosz
    (by rw [encode_rep he (by cases h <;> rfl), hform]; cases h <;> rfl) haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (psMemTail (FP.Arithmetic op) d p.upper.toBitVec (e.decodeA p.lower.toBitVec σ.ds).context (Isa.bv 2 md)
          ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform, h.run_rm]; exact hstep
  have hK := interp_ps_rm aw h d m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (A.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_fault16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    generalize hv : BitVec.lanesBinOp 32 (sseBinOp f) (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i) = v
    obtain ⟨m', hm', htail⟩ := psMemTail_run (FP.Arithmetic op) (sseBinOp f) (fun τ => laneExc τ op)
      (fun τ a b => FP_Arithmetic_lane τ op f h.fpOp a b) d hd σ hinv hrel.mxcsr p.upper.toBitVec
      (e.decodeA p.lower.toBitVec σ.ds).context rfl (Isa.bv 2 md) (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i)
    obtain ⟨hinv', hrel'⟩ := withMxcsr_rel _ σ m' hm' hinv hrel
    have hr := xmm_rel d v s₀ (withMxcsr σ m') p.upper _ hinv' hrel'
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v (withMxcsr σ m') p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (psMemTail (FP.Arithmetic op) d p.upper.toBitVec
          (e.decodeA p.lower.toBitVec σ.ds).context (Isa.bv 2 md) ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v (withMxcsr σ m') p.upper.toBitVec))
        (by rw [htail, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem ps_rr_placeable (h : PsOp k f op rr rm) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 rr [.reg d.num false false, .rmReg s.num false false]) fun _ => by
    cases h <;> simp [instr_eqns, psRows, hd, hs]

theorem ps_m_placeable (h : PsOp k f op rr rm) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (k (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 rm [.reg d.num false false, .rmMem m]) fun _ => by
    cases h <;> simp [instr_eqns, psRows, hd]

end

theorem addps_rr_matches (d s : RegMm) : MatchesSDM (.avx .W64 .W128 (.addps (.avx (.xmm d)) (.avx (.xmm s)))) :=
  ps_rr_matches .add d s
theorem addps_m_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.addps (.avx (.xmm d)) (.mem m))) :=
  ps_m_matches haw .add d m
theorem subps_rr_matches (d s : RegMm) : MatchesSDM (.avx .W64 .W128 (.subps (.avx (.xmm d)) (.avx (.xmm s)))) :=
  ps_rr_matches .sub d s
theorem subps_m_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.subps (.avx (.xmm d)) (.mem m))) :=
  ps_m_matches haw .sub d m

/-- Every `addps` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem addps32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.addps dst src)) ∧ Placeable (.avx .W32 v (.addps dst src)) :=
  sse32_proved (fun dst src => .addps dst src) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) (d.num < 16) (row0 .ADDPS_XMMps_MEMps [.reg d.num false false, .rmMem m])
      (fun _ => rfl) fun _ => addps_m_matches (.inl rfl) d m)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

/-- Every `subps` at a 32-bit address size, as `addps32_proved`. -/
theorem subps32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.subps dst src)) ∧ Placeable (.avx .W32 v (.subps dst src)) :=
  sse32_proved (fun dst src => .subps dst src) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) (d.num < 16) (row0 .SUBPS_XMMps_MEMps [.reg d.num false false, .rmMem m])
      (fun _ => rfl) fun _ => subps_m_matches (.inl rfl) d m)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

end KrakenSDM.Spec
