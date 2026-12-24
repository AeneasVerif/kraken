module

public import KrakenSDM.Proofs.ShiftSpec
public import KrakenSDM.Proofs.Punpck
public import KrakenSDM.Proofs.SseImm
import all Kraken.Mem

open Kraken.X64

/-!
# SSE2 `psll` and `psrl`

Soundness and completeness of Kraken's legacy SSE2 packed logical shifts `psll n` and `psrl n` at
word, doubleword and quadword lanes (`psllw`, `pslld`, `psllq`, `psrlw`, `psrld`, `psrlq`), for
`xmm0` to `xmm15`: by an immediate (`66 0F 71`/`72`/`73 /6` left or `/2` right `ib`, the destination in
`ModRM.r/m`), by an xmm register or by a 128-bit memory operand (`66 0F F1`/`F2`/`F3`, `D1`/`D2`/`D3
/r`, the destination in `ModRM.reg`), at both address sizes.

The eighteen forms share their spec code but for the lane width and the loop (`instrPS`): `psImmF`,
`psRRF`, `psRMF`, each equal to the generated code by `rfl`. The loop is Kraken's `lanesMap` of
`shLane` (`instrPS_aw`): by an immediate the count is its byte, by a register or memory the low 64
bits of the 128-bit count, on both sides. Both sides keep bits 128 and up of the destination, and
both fault on a memory count that is not 16-byte aligned (the spec's `Explicitly_Aligned` #GP,
Kraken's `checkAlign`) or is unmapped.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The spec's forms -/

/-- The immediate forms of `psll n` (`left`) and `psrl n`: the destination in `ModRM.r/m`. -/
def psImmF (left : Bool) (n : Width) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let rm := d.rm
  let register_size := (128 : Int)
  let shift_size := (8 : Int)
  let element_size := ((n.bits : Nat) : Int)
  let src1 := (← Read_XMM (Calculate_RM mod rm context) register_size)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch ip (8 : Int)) shift_size)
  if (Logic.not (IsaEq.eq context.rep_prefix (0 : Int))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  Next_IP_write (ip + (1 : Int))
  let result := (← instrPS left element_size register_size shift_size src1 shift_distance)
  Write_XMM (Calculate_RM mod rm context) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- The register forms of `psll n` (`left`) and `psrl n`: the count in `ModRM.r/m`. -/
def psRRF (left : Bool) (n : Width) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let register_size := (128 : Int)
  let shift_size := (128 : Int)
  let element_size := ((n.bits : Nat) : Int)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let shift_distance := (← Read_XMM (Calculate_RM mod rm context) (128 : Int))
  if (Logic.not (IsaEq.eq context.rep_prefix (0 : Int))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  Next_IP_write ip
  let result := (← instrPS left element_size register_size shift_size src1 shift_distance)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- The memory forms of `psll n` (`left`) and `psrl n`: a 128-bit count in memory. -/
def psRMF (left : Bool) (n : Width) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let address_size := d.address_size
  let register_size := (128 : Int)
  let shift_size := (128 : Int)
  let element_size := ((n.bits : Nat) : Int)
  let disp8n := (1 : Int)
  let (ea_offset, segment, next_ip0, is_rip_relative, _base_uses_rsp) := (← Effective_Address address_size context mod rm disp8n ip)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let effective_address := (Handle_RIP_Relative_Address address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq context.rep_prefix (0 : Int))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  let shift_distance := (← Logical_Mem_Read segment effective_address shift_size (alignment_type := Memory_Alignment_Type.Explicitly_Aligned))
  Next_IP_write next_ip0
  let result := (← instrPS left element_size register_size shift_size src1 shift_distance)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

theorem psForms_run (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (d : Decode) :
    FormName.run f.sseImm d = psImmF left n d ∧ FormName.run f.sseReg d = psRRF left n d ∧
      FormName.run f.sseMem d = psRMF left n d := by
  cases left <;> cases n <;> simp only [pshiftForms, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    exact ⟨rfl, rfl, rfl⟩

/-- What the encoder needs of the SSE forms of a packed shift: a `/digit` on the immediate form,
none on the others, and a mandatory `66` on all three. -/
theorem psForms_ok (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) :
    (∃ k, f.sseImm.digits = [.digit k] ∧ k < 8) ∧ f.sseReg.digits = [] ∧ f.sseMem.digits = [] ∧
      f.sseImm.encoding.mandatoryPrefix = some 0x66 ∧ f.sseReg.encoding.mandatoryPrefix = some 0x66 ∧
      f.sseMem.encoding.mandatoryPrefix = some 0x66 := by
  cases left <;> cases n <;> simp only [pshiftForms, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    exact ⟨⟨_, rfl, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Kraken's side -/

theorem take64_toNat (y : BitVec 128) : shCount 128 y = (y.take 64).toNat := by
  simp [shCount, BitVec.take, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]

theorem sh_shCount_8 (y : BitVec 8) : shCount 8 y = y.toNat := by simp [shCount]

/-- Kraken's `psll n xmm, imm8`/`psrl n xmm, imm8`. -/
theorem interp_ps_imm [Labels] (left : Bool) (n : Width) (d : RegMm) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.imm8 c))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm d)).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat)), p.upper⟩ := by
  rw [← hv]; cases left <;> (simp only [lanesMap_shLane_true, lanesMap_shLane_false]; exact Iff.rfl)

/-- Kraken's `psll n xmm, xmm`/`psrl n xmm, xmm`. -/
theorem sh_interp_ps_rr [Labels] (left : Bool) (n : Width) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.avx (.xmm s))))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm d)).lanesMap n.bits (shLane left n.bits ((st.zmms.get (.xmm s)).take 64).toNat)),
        p.upper⟩ := by
  cases left <;> (simp only [lanesMap_shLane_true, lanesMap_shLane_false]; exact Iff.rfl)

/-- Kraken's `psll n xmm, m128`/`psrl n xmm, m128`: the address must be 16-byte aligned and the load
must succeed. -/
theorem sh_interp_ps_rm [Labels] (left : Bool) (n : Width) (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.mem m)))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          ((st.zmms.get (.xmm d)).lanesMap n.bits (shLane left n.bits ((BitVec.ofInt 128 i).take 64).toNat)),
          p.upper⟩ := by
  cases left <;>
  · simp only [lanesMap_shLane_true, lanesMap_shLane_false]
    simp only [psOp, Bool.false_eq_true, ↓reduceIte, Kraken.run, Instr.interp, AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
      Kraken.Effects.All]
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

theorem instrPS_8 (left : Bool) (n : Width) (hn : shiftLane n = true) (σ : St) (x : BitVec 128) (y : BitVec 8) :
    (instrPS left ((n.bits : Nat) : Int) 128 8 ⟨128, x⟩ ⟨8, y⟩).run σ =
      .ok (⟨128, x.lanesMap n.bits (shLane left n.bits y.toNat)⟩, σ) := by
  rw [← sh_shCount_8]; exact instrPS_aw left n hn .W128 σ 8 x y

theorem instrPS_128 (left : Bool) (n : Width) (hn : shiftLane n = true) (σ : St) (x y : BitVec 128) :
    (instrPS left ((n.bits : Nat) : Int) 128 128 ⟨128, x⟩ ⟨128, y⟩).run σ =
      .ok (⟨128, x.lanesMap n.bits (shLane left n.bits (y.take 64).toNat)⟩, σ) := by
  rw [← take64_toNat]; exact instrPS_aw left n hn .W128 σ 128 x y

/-- The spec's `psll n xmm, imm8`/`psrl n xmm, imm8`. -/
theorem psImm_run (left : Bool) (n : Width) (hn : shiftLane n = true) (d : RegMm) (hd : d.num < 16) (σ : St)
    (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (k : Nat)
    (hrm : e.fields.modrm = some (3, k, d.num % 8)) (hB : e.fields.rexB = d.num / 8) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (psImmF left n (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (((σ.zmm d.fin).setWidth 128).lanesMap n.bits (shLane left n.bits x.toNat))
        σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64)) := by
  have hsr : Calculate_RM (e.decode pc σ.ds).mod (e.decode pc σ.ds).rm (e.decode pc σ.ds).context = xidx d.num := by
    simp only [Enc.decode, hrm, Option.getD_some]
    exact Calculate_RM_reg _ d.num hd (by simp only [Enc.context, hB]) rfl rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hip1 : (⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ : Bits) + (1 : Int) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  simp only [step, psImmF, hsr, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Outcome.bind, hfetch, vpsrld_imm_bits, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, instrPS_8 left n hn, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset + 1#64 } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `psll n xmm, xmm`/`psrl n xmm, xmm`. -/
theorem psRR_run (left : Bool) (n : Width) (hn : shiftLane n = true) (d s : RegMm) (hd : d.num < 16)
    (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (psRRF left n (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (((σ.zmm d.fin).setWidth 128).lanesMap n.bits
        (shLane left n.bits (((σ.zmm s.fin).setWidth 128).take 64).toNat)) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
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
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  simp only [step, psRRF, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, instrPS_128 left n hn, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `psll n xmm, m128`/`psrl n xmm, m128` do after the read. -/
def sh_psMemTail (left : Bool) (n : Width) (d : RegMm) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← instrPS left ((n.bits : Nat) : Int) 128 128 a v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `psll n xmm, m128`/`psrl n xmm, m128`, up to the memory read. -/
theorem psRM_step (left : Bool) (n : Width) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (psRMF left n (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (sh_psMemTail left n d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run r.2 := by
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
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, psRMF, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, sh_psMemTail]
  rfl

theorem sh_psMemTail_run (left : Bool) (n : Width) (hn : shiftLane n = true) (d : RegMm) (hd : d.num < 16) (σ : St)
    (h : Inv σ) (nip : BitVec 64) (x v : BitVec 128) :
    (sh_psMemTail left n d nip ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), xmmPost d (x.lanesMap n.bits (shLane left n.bits (v.take 64).toNat)) σ nip) := by
  simp only [sh_psMemTail, run_bind, Outcome.bind, run_Next_IP_write, instrPS_128 left n hn]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-! ## The encoder -/

/-- What `encode` gives for `psll n xmm, imm8`/`psrl n xmm, imm8`: `66 0F op /k ib`. -/
theorem encode_ps_imm (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (d : RegMm)
    (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.imm8 c))) choice val = some e) :
    ∃ v k, val c = v ∧ d.num < 16 ∧ e.form = f.sseImm ∧ e.fields.modrm = some (3, k, d.num % 8) ∧
      e.fields.rexB = d.num / 8 ∧ e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨⟨k, hdig, hk⟩, -, -, hmp, -, -⟩ := psForms_ok left n hf
  rw [rows_psSh left n hf] at hr
  simp only [sseShiftRows, imm8Place] at hr
  generalize hv : val c = v at hr
  by_cases hd : d.num < 16 <;> by_cases hr8 : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
    simp only [hd, hr8, and_self, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  refine ⟨v, k, rfl, hd, ?_⟩
  simp [Row.encode, row0, formRow, hdig, hmp, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm
  have hL : (if 8 ≤ d.num then some (64 + UInt8.ofNat (d.num / 8)) else none).toList.length ≤ 1 := by
    split <;> simp
  have hO := FormName.opcodeBytes_length f.sseImm
  have hI : (leBytes 1 (v.toInt % 256).toNat).length = 1 := by simp [leBytes]
  generalize (if 8 ≤ d.num then some (64 + UInt8.ofNat (d.num / 8)) else none).toList = L at hL ⊢
  generalize f.sseImm.opcodeBytes = O at hO ⊢
  generalize leBytes 1 (v.toInt % 256).toNat = I at hI ⊢
  generalize (192 + 8 * UInt8.ofNat k + UInt8.ofNat (d.num % 8) : UInt8) = x
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show (102 :: (L ++ (O ++ x :: I))).drop (L.length + (O.length + 1) + 1) = I
    rw [show (102 :: (L ++ (O ++ x :: I))) = (102 :: L ++ O ++ [x]) ++ I by simp]
    exact List.drop_left' (by simp)
  · show (102 :: (L ++ (O ++ x :: I))).length ≤ 15
    simp; omega
  · show L.length + (O.length + 1) + 1 ≤ (102 :: (L ++ (O ++ x :: I))).length
    simp

/-- What `encode` gives for `psll n xmm, xmm`/`psrl n xmm, xmm`: `66 0F op /r`. -/
theorem sh_encode_ps_rr (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (d s : RegMm)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.avx (.xmm s))))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = f.sseReg ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨-, hdig, -, -, hmp, -⟩ := psForms_ok left n hf
  rw [rows_psSh left n hf] at hr
  simp only [sseShiftRows] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_false, false_and, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  subst hr
  simp [Row.encode, row0, formRow, hdig, hmp, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm
  refine ⟨hd, hs, rfl, ?_⟩
  simp (config := {decide := true}) <;> omega

/-- What `encode` gives for `psll n xmm, m128`/`psrl n xmm, m128`, at address size `aw`. -/
theorem sh_encode_ps_m (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) {aw : Width}
    (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx aw .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.mem m)))) choice val = some e) :
    d.num < 16 ∧ e.form = f.sseMem ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨-, -, hdig, -, -, hmp⟩ := psForms_ok left n hf
  have hv : (psOp left n (.avx (.xmm d)) (.regOrMem (.mem m))).vex = false := by cases left <;> rfl
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw _ hv (some m) val (rows_psSh32 left n _ _ _ val) r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [rows_psSh left n hf] at hr₀
  simp only [sseShiftRows] at hr₀
  by_cases hd : d.num < 16 <;>
    simp only [hd, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  subst hr₀
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.reg d.num false false) trivial m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row0, formRow, hdig], rfl⟩) e hm
  exact ⟨hd, hform, by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-! ## Matching the spec -/

/-- Kraken's `psll n xmm, imm8`/`psrl n xmm, imm8` matches Intel's spec, for `xmm0` to `xmm15` and every
constant that fits a byte: both shift each lane by the immediate's low byte (to zero from the lane
width up), and keep bits 128 and up of the destination. -/
theorem ps_imm_matches (left : Bool) (n : Width) (hn : shiftLane n = true) {f : PShift}
    (hf : pshiftForms left n = some f) (d : RegMm) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.imm8 c))) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by cases left <;> rfl)
  obtain ⟨v, k, hv, hd, hform, hrm, hB, hdrop, h15, hle⟩ := encode_ps_imm left n hf d c choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by cases left <;> rfl), hform, (psForms_ok left n hf).2.2.2.1]; rfl
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := psImm_run left n hn d hd σ hinv _ e hrep0 k hrm hB _ hfe
  have hxd : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [imm8_take, ← hup, hxd] at hstep
  generalize hw : (s₀.zmms.get (.xmm d)).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat) = w
    at hstep
  have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d w σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hform, (psForms_run left n hf _).1]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d w σ p.upper.toBitVec)
  · rw [interp_ps_imm (hv := hv), hw] <;> exact Iff.rfl

/-- Kraken's `psll n xmm, xmm`/`psrl n xmm, xmm` matches Intel's spec, for `xmm0` to `xmm15`: both
shift each lane by the low 64 bits of the count register. -/
theorem sh_ps_rr_matches (left : Bool) (n : Width) (hn : shiftLane n = true) {f : PShift}
    (hf : pshiftForms left n = some f) (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.avx (.xmm s))))) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by cases left <;> rfl)
  obtain ⟨hd, hs, hform, hlen, hrm, hR, hB⟩ := sh_encode_ps_rr left n hf d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by cases left <;> rfl), hform, (psForms_ok left n hf).2.2.2.2.1]; rfl
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : (s₀.zmms.get (.xmm d)).lanesMap n.bits
    (shLane left n.bits ((s₀.zmms.get (.xmm s)).take 64).toNat) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hform, (psForms_run left n hf _).2.1, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact psRR_run left n hn d s hd hs σ hinv _ e hrep0 hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [sh_interp_ps_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- Kraken's `psll n xmm, m128`/`psrl n xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every
memory operand in scope: both fault (#GP) when the address is not 16-byte aligned, and when it is
unmapped. -/
theorem sh_ps_m_matches (left : Bool) (n : Width) (hn : shiftLane n = true) {f : PShift}
    (hf : pshiftForms left n = some f) {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.mem m)))) := by
  refine matches_of_faultA _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by cases left <;> rfl)
  obtain ⟨hd, hform, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    sh_encode_ps_m left n hf haw d m choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by cases left <;> rfl), hform, (psForms_ok left n hf).2.2.2.2.2]; rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := psRM_step left n d hd σ hinv p.lower.toBitVec e hrep0 md rm hrm hR haw hasz
    _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (sh_psMemTail left n d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform, (psForms_run left n hf _).2.2]; exact hstep
  have hK := sh_interp_ps_rm left n aw d m s₀ p dp hdp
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
    generalize hv : (s₀.zmms.get (.xmm d)).lanesMap n.bits
      (shLane left n.bits ((BitVec.ofInt 128 i).take 64).toNat) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (sh_psMemTail left n d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [sh_psMemTail_run left n hn d hd σ hinv _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

/-! ## Placement -/

/-- Every row of `psll n xmm, imm8`/`psrl n xmm, imm8` is like the one with immediate 0. -/
theorem ps_imm_placeable (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (d : RegMm)
    (c : ConstExpr) : Placeable (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.imm8 c))) :=
  placeable_of_row _ (row0 f.sseImm [.rmReg d.num false false, .imm (leBytes 1 0)]) fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row _ val hp
    refine ⟨r, hr, ?_, hs⟩
    rw [rows_psSh left n hf] at hr
    simp only [sseShiftRows] at hr
    split at hr
    · rename_i i hi
      obtain ⟨bs, hbs, rfl⟩ : ∃ bs : List UInt8, bs.length = 1 ∧ i = .imm bs := by
        simp only [imm8Place] at hi
        split at hi
        · simp only [Option.some.injEq] at hi; exact ⟨_, by simp [leBytes], hi.symm⟩
        · exact absurd hi (by simp)
      by_cases hd : d.num < 16 <;> simp only [hd, ite_true, ite_false, List.mem_singleton, List.not_mem_nil] at hr
      subst hr
      exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl)
        (.cons (.inr ⟨_, _, rfl, rfl, by rw [hbs]; rfl⟩) .nil)) _⟩
    · exact absurd hr List.not_mem_nil

theorem sh_ps_rr_placeable (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (d s : RegMm)
    (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.avx (.xmm s))))) :=
  placeable_of_one_row _ (row0 f.sseReg [.reg d.num false false, .rmReg s.num false false])
    fun val => by rw [rows_psSh left n hf]; simp [sseShiftRows, hd, hs]

theorem sh_ps_m_placeable (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (d : RegMm)
    (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (psOp left n (.avx (.xmm d)) (.regOrMem (.mem m)))) :=
  placeable_of_one_row _ (row0 f.sseMem [.reg d.num false false, .rmMem m])
    fun val => by rw [rows_psSh left n hf]; simp [sseShiftRows, hd]

theorem pshiftForms_some (left : Bool) (n : Width) (hn : shiftLane n = true) : ∃ f, pshiftForms left n = some f := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> exact ⟨_, rfl⟩

/-- Every `sseShiftProved` shape of `psll n`/`psrl n` at a 64-bit address size. -/
theorem psSh_proved (left : Bool) (n : Width) (hn : shiftLane n = true) (w : AvxWidth) (dst : AvxDst w)
    (c : AvxShiftCount) (h : sseShiftProved w dst c = true) :
    MatchesSDM (.avx .W64 w (psOp left n dst c)) ∧ Placeable (.avx .W64 w (psOp left n dst c)) := by
  obtain ⟨f, hf⟩ := pshiftForms_some left n hn
  rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases c with ((s | s | s) | m) | v <;>
    simp only [sseShiftProved, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact ⟨sh_ps_rr_matches left n hn hf d s, sh_ps_rr_placeable left n hf d s h.1 h.2⟩
  · exact ⟨sh_ps_m_matches left n hn hf (.inr rfl) d m, sh_ps_m_placeable left n hf d h.1 m⟩
  · exact ⟨ps_imm_matches left n hn hf d v, ps_imm_placeable left n hf d v⟩

/-- Every `psll n`/`psrl n` at a 32-bit address size: by a memory count in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem psSh32_proved (left : Bool) (n : Width) (hn : shiftLane n = true) (w : AvxWidth) (dst : AvxDst w)
    (c : AvxShiftCount) :
    MatchesSDM (.avx .W32 w (psOp left n dst c)) ∧ Placeable (.avx .W32 w (psOp left n dst c)) := by
  obtain ⟨f, hf⟩ := pshiftForms_some left n hn
  refine avx32_of_mem _ (psShiftMem? dst c) (rows_psSh32 left n w dst c) fun a ha hs => ?_
  have h32 := rows_psSh32 left n w dst c
  rcases w with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases c with ((s | s | s) | m) | v <;>
    simp only [psShiftMem?, AvxShiftCount.mem?, AvxRegOrMem.mem?, reduceCtorEq, Option.some.injEq] at ha
  all_goals first
    | (rw [← ha] at hs
       exact sse32_of_row _ m hs h32 (d.num < 16) (row0 f.sseMem [.reg d.num false false, .rmMem m])
        (fun val => by rw [rows_psSh left n hf]; rfl) fun _ => sh_ps_m_matches left n hn hf (.inl rfl) d m)
    | exact avx32_no_rows _ _ h32 fun val => by rw [rows_psSh left n hf]; rfl

end KrakenSDM.Spec
