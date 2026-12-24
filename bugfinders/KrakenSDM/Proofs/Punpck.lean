module

public import KrakenSDM.Proofs.Unpack
import all Kraken.Mem

open Kraken.X64

/-!
# SSE2 `punpckl` and `punpckh`

Soundness and completeness of Kraken's SSE2 `punpckl n xmm, xmm/m128` (`punpcklbw`, `punpcklwd`,
`punpckldq`, `punpcklqdq`: `66 0F 60`/`61`/`62`/`6C /r`) and `punpckh n` (`punpckhbw`, `punpckhwd`,
`punpckhdq`, `punpckhqdq`: `66 0F 68`/`69`/`6A`/`6D /r`), for `xmm0` to `xmm15`, from a register or
any memory operand in scope, at both address sizes.

All sixteen forms share their spec code but for the lane width, the loop (`Instr_UNPCKL_lanes` or
`Instr_UNPCKH_lanes`) and, for the `qdq` forms, a check that the `66` prefix is present
(`punpckCond`): `punpckRR`, `punpckRM`, each equal to the generated code by `rfl`, so each fact is
proved once over `high` and the lane width. The loops are Kraken's `BitVec.unpack`
(`Proofs/Unpack.lean`) of the destination and the source. Both sides keep bits 128 and up of the
destination, and both fault on a memory operand that is not 16-byte aligned (the spec's
`Explicitly_Aligned` #GP, Kraken's `checkAlign`) or is unmapped, as for `pshufb`.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's `punpckl n` (`high` false) or `punpckh n` (`high`). -/
def punpckOp (high : Bool) (n : Width) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) : AvxOperation v :=
  match high with
  | false => .punpckl n dst src
  | true => .punpckh n dst src

/-- What the encoder needs of the forms of `punpckl`/`punpckh`: no `/digit`, a mandatory `66`. -/
theorem punpckForm_ok (high : Bool) (n : Width) (mem : Bool) :
    (punpckForm high n mem).digits = [] ∧ (punpckForm high n mem).encoding.mandatoryPrefix = some 0x66 := by
  cases high <;> cases n <;> cases mem <;> exact ⟨rfl, rfl⟩

/-- The prefix check of the forms of `punpckl n`/`punpckh n`: no `F2`/`F3`, and for `qdq` a `66`. -/
def punpckCond (n : Width) (context : Instruction_Context) : Bool :=
  match n with
  | .W64 => Logic.and (IsaEq.eq context.rep_prefix (0 : Int)) context.osz_prefix_present
  | _ => IsaEq.eq context.rep_prefix (0 : Int)

theorem punpckCond_ok (n : Width) (c : Instruction_Context) (hrep : c.rep_prefix = 0)
    (hosz : c.osz_prefix_present = true) : punpckCond n c = true := by
  cases n <;> simp [punpckCond, hrep, hosz, Logic.and]

/-- The spec's low or high unpack loop. -/
def unpckLanes (high : Bool) (element_size register_size : Int) (src1 src2 : Bits) : M Bits :=
  match high with
  | false => Instr_UNPCKL_lanes element_size register_size src1 src2
  | true => Instr_UNPCKH_lanes element_size register_size src1 src2

theorem unpckLanes_run (high : Bool) (n : Width) (σ : St) (x y : BitVec 128) :
    (unpckLanes high (n.bits : Int) 128 ⟨128, x⟩ ⟨128, y⟩).run σ =
      .ok (⟨128, BitVec.unpack n.toLaneWidth high x y⟩, σ) := by
  cases high
  · exact Instr_UNPCKL_lanes_aw n .W128 σ x y
  · exact Instr_UNPCKH_lanes_aw n .W128 σ x y

/-- The register forms of `punpckl n` (`high` false) and `punpckh n` (`high`). -/
def punpckRR (high : Bool) (n : Width) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let register_size := (128 : Int)
  let element_size := ((n.bits : Nat) : Int)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let src2 := (← Read_XMM (Calculate_RM mod rm context) register_size)
  if (Logic.not (punpckCond n context)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  Next_IP_write ip
  let result := (← unpckLanes high element_size register_size src1 src2)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- The memory forms of `punpckl n` (`high` false) and `punpckh n` (`high`). -/
def punpckRM (high : Bool) (n : Width) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let address_size := d.address_size
  let register_size := (128 : Int)
  let element_size := ((n.bits : Nat) : Int)
  let disp8n := (1 : Int)
  let (ea_offset, segment, next_ip0, is_rip_relative, _base_uses_rsp) := (← Effective_Address address_size context mod rm disp8n ip)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let effective_address := (Handle_RIP_Relative_Address address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (punpckCond n context)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  let src2 := (← Logical_Mem_Read segment effective_address register_size (alignment_type := Memory_Alignment_Type.Explicitly_Aligned))
  Next_IP_write next_ip0
  let result := (← unpckLanes high element_size register_size src1 src2)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

theorem punpckForm_run_rr (high : Bool) (n : Width) (d : Decode) :
    FormName.run (punpckForm high n false) d = punpckRR high n d := by
  cases high <;> cases n <;> rfl

theorem punpckForm_run_rm (high : Bool) (n : Width) (d : Decode) :
    FormName.run (punpckForm high n true) d = punpckRM high n d := by
  cases high <;> cases n <;> rfl

/-! ## Kraken's side -/

/-- Kraken's `punpckl n xmm, xmm`/`punpckh n xmm, xmm`. -/
theorem interp_punpck_rr [Labels] (high : Bool) (n : Width) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (punpckOp high n (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        (BitVec.unpack n.toLaneWidth high (st.zmms.get (.xmm d)) (st.zmms.get (.xmm s))), p.upper⟩ := by
  cases high <;> exact Iff.rfl

/-- Kraken's `punpckl n xmm, m128`/`punpckh n xmm, m128`: the address must be 16-byte aligned and the
load must succeed. -/
theorem interp_punpck_rm [Labels] (high : Bool) (n : Width) (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (punpckOp high n (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          (BitVec.unpack n.toLaneWidth high (st.zmms.get (.xmm d)) (BitVec.ofInt 128 i)), p.upper⟩ := by
  cases high <;>
  · simp only [punpckOp, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, isAligned]
    by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
    · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false, true_and]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp_all [Kraken.Effects.All]

/-! ## The spec's side -/

/-- The spec's `punpckl n xmm, xmm`/`punpckh n xmm, xmm`. -/
theorem PUNPCK_RR_run (high : Bool) (n : Width) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St)
    (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = true)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (FormName.run (punpckForm high n false) (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (BitVec.unpack n.toLaneWidth high ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128))
        σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : Calculate_RM (e.decode pc σ.ds).mod (e.decode pc σ.ds).rm (e.decode pc σ.ds).context = xidx s.num := by
    simp only [Enc.decode, hrm, Option.getD_some]
    exact Calculate_RM_reg _ s.num hs (by simp only [Enc.context, hB]) rfl rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hc := punpckCond_ok n (e.decode pc σ.ds).context hrep hosz
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  rw [punpckForm_run_rr]
  simp only [step, punpckRR, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hc, hrep,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, unpckLanes_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `punpckl n xmm, m128`/`punpckh n xmm, m128` do after the read. -/
def punpckMemTail (high : Bool) (n : Width) (d : RegMm) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← unpckLanes high ((n.bits : Nat) : Int) 128 a v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `punpckl n xmm, m128`/`punpckh n xmm, m128`, up to the memory read. -/
theorem PUNPCK_M_step (high : Bool) (n : Width) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = true) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (FormName.run (punpckForm high n true) (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (punpckMemTail high n d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run r.2 := by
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
  have hc := punpckCond_ok n (e.decodeA pc σ.ds).context hrep hosz
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  rw [punpckForm_run_rm]
  simp only [step, punpckRM, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hc, hrep,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, punpckMemTail]
  rfl

theorem punpckMemTail_run (high : Bool) (n : Width) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (x v : BitVec 128) :
    (punpckMemTail high n d nip ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), xmmPost d (BitVec.unpack n.toLaneWidth high x v) σ nip) := by
  simp only [punpckMemTail, run_bind, Outcome.bind, run_Next_IP_write, unpckLanes_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-! ## The encoder -/

theorem punpck_rows (high : Bool) (n : Width) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) (val : Val) :
    rows (.avx .W64 v (punpckOp high n dst src)) val = punpckRows high n v dst src := by
  cases high <;> rfl

/-- What `encode` gives for `punpckl n xmm, xmm`/`punpckh n xmm, xmm`: `66 0F op /r`. -/
theorem encode_punpck_rr (high : Bool) (n : Width) (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (punpckOp high n (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = punpckForm high n false ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.osz = true := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨hdig, hmp⟩ := punpckForm_ok high n false
  rw [punpck_rows] at hr
  simp only [punpckRows, psRows] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  simp [Row.encode, row0, formRow, hdig, hmp, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm
  refine ⟨hd, hs, rfl, ?_⟩
  simp (config := {decide := true}) <;> omega

/-- What `encode` gives for `punpckl n xmm, m128`/`punpckh n xmm, m128`, at address size `aw`. -/
theorem encode_punpck_m (high : Bool) (n : Width) {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx aw .W128 (punpckOp high n (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = punpckForm high n true ∧ e.fields.asz = (aw == .W32) ∧ e.fields.osz = true ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨hdig, hmp⟩ := punpckForm_ok high n true
  have hv : (punpckOp high n (.avx (.xmm d)) (.mem m)).vex = false := by cases high <;> rfl
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw _ hv (some m) val (by cases high <;> rfl) r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [punpck_rows] at hr₀
  simp only [punpckRows, psRows] at hr₀
  by_cases hd : d.num < 16 <;>
    simp only [hd, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr₀
  subst hr₀
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.reg d.num false false) trivial m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row0, formRow, hdig], rfl⟩) e hm
  exact ⟨hd, hform, by simp [hfl], by simp [hfl, hmp, row0, formRow], wide, md, rm, b, x, tail, hmf,
    by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-! ## Matching the spec -/

/-- Kraken's `punpckl n xmm, xmm`/`punpckh n xmm, xmm` matches Intel's spec, for `xmm0` to `xmm15`:
both interleave the low (or high) lanes of the destination and the source and keep bits 128 and up
of the destination. -/
theorem punpck_rr_matches (high : Bool) (n : Width) (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (punpckOp high n (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by cases high <;> rfl)
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB, hosz⟩ := encode_punpck_rr high n d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by cases high <;> rfl), hf, (punpckForm_ok high n false).2]; rfl
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : BitVec.unpack n.toLaneWidth high (s₀.zmms.get (.xmm d)) (s₀.zmms.get (.xmm s)) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact PUNPCK_RR_run high n d s hd hs σ hinv _ e hrep0 hosz hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_punpck_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- Kraken's `punpckl n xmm, m128`/`punpckh n xmm, m128` matches Intel's spec, for `xmm0` to `xmm15`
and every memory operand in scope: both fault (#GP) when the address is not 16-byte aligned, and when
it is unmapped. -/
theorem punpck_m_matches (high : Bool) (n : Width) {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (punpckOp high n (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by cases high <;> rfl)
  obtain ⟨hd, hform, hasz, hosz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_punpck_m high n haw d m choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by cases high <;> rfl), hform, (punpckForm_ok high n true).2]; rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := PUNPCK_M_step high n d hd σ hinv p.lower.toBitVec e hrep0 hosz md rm hrm hR haw hasz
    _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (punpckMemTail high n d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_punpck_rm high n aw d m s₀ p dp hdp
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
    generalize hv : BitVec.unpack n.toLaneWidth high (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (punpckMemTail high n d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [punpckMemTail_run high n d hd σ hinv _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem punpck_rr_placeable (high : Bool) (n : Width) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (punpckOp high n (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 (punpckForm high n false) [.reg d.num false false, .rmReg s.num false false])
    fun val => by rw [punpck_rows]; simp [punpckRows, psRows, hd, hs]

theorem punpck_m_placeable (high : Bool) (n : Width) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (punpckOp high n (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 (punpckForm high n true) [.reg d.num false false, .rmMem m])
    fun val => by rw [punpck_rows]; simp [punpckRows, psRows, hd]

/-- Every `xmmShape` of `punpckl n`/`punpckh n` at a 64-bit address size. -/
theorem punpck_proved (high : Bool) (n : Width) (dst : AvxDst .W128) (src : AvxRegOrMem .W128)
    (h : xmmShape dst src = true) :
    MatchesSDM (.avx .W64 .W128 (punpckOp high n dst src)) ∧ Placeable (.avx .W64 .W128 (punpckOp high n dst src)) := by
  rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [xmmShape, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact ⟨punpck_rr_matches high n d s, punpck_rr_placeable high n d s h.1 h.2⟩
  · exact ⟨punpck_m_matches high n (.inr rfl) d ms, punpck_m_placeable high n d h.1 ms⟩

/-- Every `punpckl n`/`punpckh n` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem punpck32_proved (high : Bool) (n : Width) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (punpckOp high n dst src)) ∧ Placeable (.avx .W32 v (punpckOp high n dst src)) :=
  sse32_proved (fun dst src => punpckOp high n dst src) (fun _ _ _ => by cases high <;> rfl)
    (fun {v'} _ _ _ hv => by cases high <;> cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => sse32_of_row _ m hs (fun _ => by cases high <;> rfl) (d.num < 16)
      (row0 (punpckForm high n true) [.reg d.num false false, .rmMem m])
      (fun val => by rw [punpck_rows]; rfl) fun _ => punpck_m_matches high n (.inl rfl) d m)
    (fun m _ _ => avx32_no_rows _ (some m) (fun _ => by cases high <;> rfl) fun val => by rw [punpck_rows]; rfl)
    dst src

theorem punpckl_proved (n : Width) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (h : xmmShape dst src = true) :
    MatchesSDM (.avx .W64 .W128 (.punpckl n dst src)) ∧ Placeable (.avx .W64 .W128 (.punpckl n dst src)) :=
  punpck_proved false n dst src h

theorem punpckh_proved (n : Width) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (h : xmmShape dst src = true) :
    MatchesSDM (.avx .W64 .W128 (.punpckh n dst src)) ∧ Placeable (.avx .W64 .W128 (.punpckh n dst src)) :=
  punpck_proved true n dst src h

theorem punpckl32_proved {v : AvxWidth} (n : Width) (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.punpckl n dst src)) ∧ Placeable (.avx .W32 v (.punpckl n dst src)) :=
  punpck32_proved false n dst src

theorem punpckh32_proved {v : AvxWidth} (n : Width) (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.punpckh n dst src)) ∧ Placeable (.avx .W32 v (.punpckh n dst src)) :=
  punpck32_proved true n dst src

end KrakenSDM.Spec
