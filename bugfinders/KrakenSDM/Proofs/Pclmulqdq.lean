module

public import KrakenSDM.Proofs.Clmul
import all Kraken.Mem

open Kraken.X64

/-!
# `pclmulqdq`

Soundness and completeness of Kraken's PCLMULQDQ `pclmulqdq xmm, xmm/m128, imm8`
(`66 0F 3A 44 /r ib`), for `xmm0` to `xmm15`, from a register or any memory operand in scope, with
any constant whose value fits a byte, at both address sizes. The spec's `PCLMULQDQ` loop at 128 bits
is Kraken's `clmulQwords` (`Instr_PCLMULQDQ_aw`, `Proofs/Clmul.lean`). Both sides keep bits 128
and up of the destination, and both fault on a memory operand that is not 16-byte aligned (the
spec's `Explicitly_Aligned` #GP, Kraken's `checkAlign`) or is unmapped. The forms are laid out as
`pblendw`'s (`Proofs/SseImm.lean`), with the same prefix check (`pblendwBad`), but make none of the
SSE state checks (`sseImmRRNoFp`, `sseImmMemNoFp`); `Inv` makes those checks pass anyway.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem Instr_PCLMULQDQ_128 (σ : St) (x y : BitVec 128) (imm : BitVec 8) :
    (Instr_PCLMULQDQ 64 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ =
      .ok (⟨128, BitVec.clmulQwords (w := .W128) x y imm⟩, σ) :=
  Instr_PCLMULQDQ_aw .W128 σ x y imm

theorem interp_pclmulqdq_rr [Labels] (d s : RegMm) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.pclmulqdq (.avx (.xmm d)) (.avx (.xmm s)) c)) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm d)).clmulQwords (st.zmms.get (.xmm s)) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]; exact Iff.rfl

theorem interp_pclmulqdq_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v)
    (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.pclmulqdq (.avx (.xmm d)) (.mem m) c)) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
      post ⟨st.setAvxLegacyReg (.xmm d)
          ((st.zmms.get (.xmm d)).clmulQwords (BitVec.ofInt 128 i) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, isAligned]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl
  · simp_all [Kraken.Effects.All]

/-- `sseImmRR` without the SSE state checks (`CR4.OSFXSR`, `CR0.EM`, `CR0.TS`), which the spec's
`PCLMULQDQ` forms do not make. -/
def sseImmRRNoFp (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (d : Decode) : M Unit := do
  let src1 := (← Read_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (128 : Int))
  let src2 := (← Read_XMM (Calculate_RM d.mod d.rm d.context) (128 : Int))
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if bad d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  Next_IP_write (d.ip + (1 : Int))
  let result := (← lanes es (128 : Int) src1 src2 imm8)
  Write_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result
    (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- `sseImmMem` without the SSE state checks, as `sseImmRRNoFp`. -/
def sseImmMemNoFp (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src1 := (← Read_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (128 : Int))
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address :=
    (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if bad d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  let src2 := (← Logical_Mem_Read segment effective_address (128 : Int)
    (alignment_type := Memory_Alignment_Type.Explicitly_Aligned))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← lanes es (128 : Int) src1 src2 imm8)
  Write_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result
    (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem pclmulqdq_form_rr (d : Decode) :
    Form.PCLMULQDQ_XMMdq_XMMdq_IMMb d = sseImmRRNoFp pblendwBad Instr_PCLMULQDQ 64 d := rfl
theorem pclmulqdq_form_mem (d : Decode) :
    Form.PCLMULQDQ_XMMdq_MEMdq_IMMb d = sseImmMemNoFp pblendwBad Instr_PCLMULQDQ 64 d := rfl

/-- The spec's register form of `op xmm, xmm, imm8`, once the prefix check passes. -/
theorem sseImmRRNoFp_run (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (f : BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128)
    (hl : ∀ σ x y imm, (lanes es 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ = .ok (⟨128, f x y imm⟩, σ))
    (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hbad : bad (e.decode pc σ.ds).context = false)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (sseImmRRNoFp bad lanes es (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (f ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128) x)
        σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64)) := by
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
  have hip1 : (⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ : Bits) + (1 : Int) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hτ := Inv_resetStep σ h
  simp only [step, sseImmRRNoFp, hdr, hsr, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hfetch, hbad, Bool.false_eq_true,
    ite_false, cond_REP_Not0, hrep, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false,
    run_Next_IP_write, hl, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset + 1#64 } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's memory form of `op xmm, m128, imm8`, up to the memory read. -/
theorem sseImmMemNoFp_step (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (hbad : bad (e.decodeA pc σ.ds).context = false) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (sseImmMemNoFp bad lanes es (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (sseImmMemTail lanes es d upper ⟨128, (σ.zmm d.fin).setWidth 128⟩ ⟨8, x⟩ r.1).run r.2 := by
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
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  have hτ := Inv_resetStep σ h
  simp only [step, sseImmMemNoFp, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, Read_XMM_run _ hτ d hd, hfetch, hip, hH, hbad, Bool.false_eq_true, ite_false,
    cond_REP_Not0, hrep, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, sseImmMemTail]
  rfl

theorem pclmulqdq_rr_matches (d s : RegMm) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W128 (.pclmulqdq (.avx (.xmm d)) (.avx (.xmm s)) c)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hs, hf, hrm, hR, hB, hosz, hdrop, h15, hle⟩ :=
    encode_sseImm_rr _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) _ d s c choice _ e rfl he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hf]; rfl
  have hbad : pblendwBad (e.decode p.lower.toBitVec σ.ds).context = false := by
    simp only [pblendwBad, Enc.decode, Enc.context, Fields.repByte, hrep0, hosz, Logic.not_bool, Logic.and_bool,
      IsaEq.eq_decide, decide_true, Bool.true_and, Bool.not_true]
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := sseImmRRNoFp_run pblendwBad Instr_PCLMULQDQ 64 (fun x y imm => BitVec.clmulQwords (w := .W128) x y imm)
    Instr_PCLMULQDQ_128 d s hd hs σ hinv _ e hrep0 hbad hrm hR hB _ hfe
  have hxd : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  have hxs : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [imm8_take, ← hup, hxd, hxs] at hstep
  generalize hw : (s₀.zmms.get (.xmm d)).clmulQwords (s₀.zmms.get (.xmm s)) (v.toBitVec.take 8) = w at hstep
  have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d w σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d w σ p.upper.toBitVec)
  · rw [interp_pclmulqdq_rr (hv := hv), hw] <;> exact Iff.rfl

theorem pclmulqdq_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx aw .W128 (.pclmulqdq (.avx (.xmm d)) (.mem m) c)) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hform, hosz, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sseImm_mA haw _ rfl _ (fun _ => rfl) _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) d m c choice _ e (fun _ => rfl) he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hform]; rfl
  have hbad : pblendwBad (e.decodeA p.lower.toBitVec σ.ds).context = false := by
    simp only [pblendwBad, Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0, hosz, Logic.not_bool, Logic.and_bool,
      IsaEq.eq_decide, decide_true, Bool.true_and, Bool.not_true]
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := sseImmMemNoFp_step pblendwBad Instr_PCLMULQDQ 64 d hd σ hinv p.lower.toBitVec e hrep0
    hbad md rm hrm hR haw hasz _ _ _ hEA hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (sseImmMemTail Instr_PCLMULQDQ 64 d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩
          ⟨8, v.toBitVec.take 8⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_pclmulqdq_rm aw d m c s₀ p dp hdp hv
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
    generalize hw : (s₀.zmms.get (.xmm d)).clmulQwords (BitVec.ofInt 128 i) (v.toBitVec.take 8) = w
    have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d w σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) w, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all]
      rw [hw]; rfl
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (sseImmMemTail Instr_PCLMULQDQ 64 d p.upper.toBitVec
          ⟨128, s₀.zmms.get (.xmm d)⟩ ⟨8, v.toBitVec.take 8⟩ r.1).run r.2)
        (b := ((), xmmPost d w σ p.upper.toBitVec))
        (by rw [sseImmMemTail_run _ _ (fun x y imm => BitVec.clmulQwords (w := .W128) x y imm) Instr_PCLMULQDQ_128 d hd σ hinv, hw]; rfl)
      rw [hrun]
      exact hdet.all P

theorem pclmulqdq_rr_placeable (d s : RegMm) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.pclmulqdq (.avx (.xmm d)) (.avx (.xmm s)) c)) :=
  sseImm_placeable .PCLMULQDQ_XMMdq_XMMdq_IMMb .PCLMULQDQ_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_rr _ .PCLMULQDQ_XMMdq_MEMdq_IMMb · d s c)

theorem pclmulqdq_rm_placeable (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.pclmulqdq (.avx (.xmm d)) (.mem m) c)) :=
  sseImm_placeable .PCLMULQDQ_XMMdq_XMMdq_IMMb .PCLMULQDQ_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_m .PCLMULQDQ_XMMdq_XMMdq_IMMb _ · d m c)

/-- Every `pclmulqdq` at a 32-bit address size, as `palignr32_proved`. -/
theorem pclmulqdq32_proved (c : ConstExpr) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.pclmulqdq dst src c)) ∧ Placeable (.avx .W32 v (.pclmulqdq dst src c)) :=
  sse32_proved (fun dst src => .pclmulqdq dst src c) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => ⟨pclmulqdq_rm_matches (.inl rfl) d m c,
      sseImm_placeable32 .PCLMULQDQ_XMMdq_XMMdq_IMMb .PCLMULQDQ_XMMdq_MEMdq_IMMb _ d m c hs fun _ => rfl⟩)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

end KrakenSDM.Spec
