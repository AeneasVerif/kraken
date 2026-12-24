module

public import KrakenSDM.Proofs.Xmm
import all Kraken.Mem

open Kraken.X64

/-!
# `paddd`, `movdqa`, `movaps`, `movups` and `movdqu`

Soundness and completeness of Kraken's SSE2 `paddd` (`66 0F FE /r`), for `xmm0` to `xmm15` (the
registers the legacy encoding reaches), from a register or any memory operand.

Both sides add the four dword lanes (`Instr_PADD_run`: the spec's element loop and Kraken's
`lanesBinOp` agree lane by lane) and keep bits 128 and up of the destination (`xmm_rel`). From
memory both require the 16-byte operand aligned: the spec's read is `Explicitly_Aligned` and
raises #GP, Kraken's `checkAlign` gives `gp_unaligned`; an unmapped operand faults on both sides
(`matches_of_faultA`).

`movdqa` (`66 0F 6F /r`, `66 0F 7F /r`), between registers in both encodings, and to and from any
memory operand in scope: the spec's `MOVA` loop returns its operand (`Instr_MOVA_run`). Both sides
keep bits 128 and up of a register destination, and both fault on a memory operand that is not
16-byte aligned or is unmapped, loading or storing.

`movaps` (`0F 28 /r`, `0F 29 /r`) is `movdqa` without the `66` prefix, with the same alignment
check. `movups` (`0F 10 /r`, `0F 11 /r`) checks no alignment on either side: the spec's access is
`Explicitly_Unaligned` (`Logical_Mem_Read_unaligned`), and Kraken does not pass `checkAlign`; both
fault only on an unmapped operand. The spec's `MOVUP` loop returns its operand (`Instr_MOVUP_run`).
Neither form has a mandatory prefix, so the encoder emits no `66` and the spec's `OSZ_Prefix`
check passes (`encode_sse_memA`).

`movdqu` (`F3 0F 6F /r`, `F3 0F 7F /r`) is `movups` with a mandatory `F3`: the spec's forms check
neither `OSZ_Prefix` nor `REP_Not0`, and its `MOVU` loop is `MOVUP` (`Instr_MOVU_eq`). The memory
forms' encodings come from `encode_sse_mem_repA`.

The memory forms of all five also hold at a 32-bit address size (`67`, `aw = .W32`), where the
encoder emits their 64-bit rows with a `67` for a memory operand in scope there
(`AddrExpr.inScope32`): the memory proofs are stated over the address size (`AddrW aw`), and
`paddd32_proved`, `movdqa32_proved` and the others cover every shape at 32 bits (`sse32_proved`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's `paddd xmm, xmm`. -/
theorem interp_paddd_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.padd .W32 (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        (BitVec.lanesBinOp 32 (· + ·) (st.zmms.get (.xmm d)) (st.zmms.get (.xmm s))), p.upper⟩ := by
  rw [lanesBinOp_eq_packedBinOp32]; exact Iff.rfl

/-- Kraken's `paddd xmm, m128`: the address must be 16-byte aligned and the load must succeed. -/
theorem interp_paddd_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.padd .W32 (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          (BitVec.lanesBinOp 32 (· + ·) (st.zmms.get (.xmm d)) (BitVec.ofInt 128 i)), p.upper⟩ := by
  simp only [lanesBinOp_eq_packedBinOp32]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All]
  simp only [interp_addrA hd, MachineData.loadAvx_eq, isAligned, zeroExtend_memAddr]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · simp_all [Kraken.Effects.All]

/-- The spec's `PADDD` on 128 bits is Kraken's `lanesBinOp`. -/
theorem Instr_PADD_run (σ : St) (x y : BitVec 128) :
    (Instr_PADD 32 128 ⟨128, x⟩ ⟨128, y⟩).run σ = .ok (⟨128, BitVec.lanesBinOp 32 (· + ·) x y⟩, σ) := by
  simp only [Instr_PADD, Isa.intRange, run_bind]
  simp (config := {decide := true}) [Isa.div, List.range, List.range.loop, Outcome.bind, Isa.Zero]
  have m1 : (340282366920938463444927863362353627135#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 32) := by decide
  have m2 : (340282366841710300967557013911933812735#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 64) := by decide
  have m3 : (79228162514264337593543950335#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 96) := by decide
  rw [m1, m2, m3, packedBinOp_128_32]
  have sw : ∀ (k : Nat) (z : BitVec 128), (z >>> k).setWidth 32 = z.extractLsb' k 32 := fun k z => by
    ext j hj; simp [BitVec.getElem_extractLsb']
  have sw0 : ∀ (z : BitVec 128), z.setWidth 32 = z.extractLsb' 0 32 := fun z => by
    ext j hj; simp [BitVec.getElem_extractLsb']
  simp only [sw, sw0]
  generalize BitVec.extractLsb' 0 32 x + BitVec.extractLsb' 0 32 y = D
  generalize BitVec.extractLsb' 32 32 x + BitVec.extractLsb' 32 32 y = C
  generalize BitVec.extractLsb' 64 32 x + BitVec.extractLsb' 64 32 y = B
  generalize BitVec.extractLsb' 96 32 x + BitVec.extractLsb' 96 32 y = A
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hap : ∀ {m n} (u : BitVec m) (v : BitVec n), u.append v = u ++ v := fun _ _ => rfl
  simp only [hap, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h1 : i < 32 <;> by_cases h2 : i < 64 <;> by_cases h3 : i < 96 <;> simp (disch := omega) [h1, h2, h3, hi, Nat.sub_lt_iff_lt_add, Nat.sub_sub] <;> omega


/-- The spec's `paddd xmm, xmm`. -/
theorem PADDD_RR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (Form.PADDD_XMMdq_XMMdq (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (BitVec.lanesBinOp 32 (· + ·) ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128))
        σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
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
  simp only [step, Form.PADDD_XMMdq_XMMdq, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, Instr_PADD_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `paddd xmm, xmm`: `66 0F FE /r`. -/
theorem encode_paddd_rr (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.padd .W32 (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = .PADDD_XMMdq_XMMdq ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, padddRows] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm
  refine ⟨hd, hs, rfl, ?_⟩
  simp (config := {decide := true})

/-- Kraken's `paddd xmm, xmm` matches Intel's spec, for `xmm0` to `xmm15` (the registers the legacy
encoding reaches): both add the four dword lanes and keep bits 128 and up of the destination. -/
theorem paddd_rr_matches (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.padd .W32 (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB⟩ := encode_paddd_rr d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : BitVec.lanesBinOp 32 (· + ·) (s₀.zmms.get (.xmm d)) (s₀.zmms.get (.xmm s)) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact PADDD_RR_run d s hd hs σ hinv _ e hrep0 hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_paddd_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- What `encode` gives for `paddd xmm, m128`: `66 0F FE /r` with a memory operand. -/
theorem encode_paddd_m {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx aw .W128 (.padd .W32 (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = .PADDD_XMMdq_MEMdq ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r, hr', rfl⟩ := avx_rowsA haw _ rfl _ val rfl r hr
  replace hr := hr'
  generalize (aw == .W32) = a at hm ⊢
  simp only [instr_eqns, padddRows] at hr
  by_cases hd : d.num < 16 <;>
    simp only [hd, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.reg d.num false false) trivial m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row0, formRow, FormName.digits, form_encoding], rfl⟩) e hm
  exact ⟨hd, hform, by simp [hfl], wide, md, rm, b, x, tail, hmf, by simp [hfl, Place.regBits],
    by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- What `paddd xmm, m128` does after the read. -/
def padddMemTail (d : RegMm) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PADD 32 128 a v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `paddd xmm, m128`, up to the memory read. -/
theorem PADDD_M_step (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8) {aw : Width}
    (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.PADDD_XMMdq_MEMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (padddMemTail d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run r.2 := by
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
  simp only [step, Form.PADDD_XMMdq_MEMdq, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, padddMemTail]
  rfl

theorem padddMemTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (nip : BitVec 64) (x v : BitVec 128) :
    (padddMemTail d nip ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), xmmPost d (BitVec.lanesBinOp 32 (· + ·) x v) σ nip) := by
  simp only [padddMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PADD_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `paddd xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem paddd_m_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.padd .W32 (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_paddd_m haw d m choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := PADDD_M_step d hd σ hinv p.lower.toBitVec e hrep0 md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (padddMemTail d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_paddd_rm aw d m s₀ p dp hdp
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
    generalize hv : BitVec.lanesBinOp 32 (· + ·) (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (padddMemTail d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [padddMemTail_run d hd σ hinv _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem paddd_rr_placeable (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.padd .W32 (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 .PADDD_XMMdq_XMMdq [.reg d.num false false, .rmReg s.num false false]) fun _ => by
    simp [instr_eqns, padddRows, hd, hs]

theorem paddd_m_placeable (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.padd .W32 (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 .PADDD_XMMdq_MEMdq [.reg d.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, padddRows, hd]

/-- Every `paddd` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem paddd32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.padd .W32 dst src)) ∧ Placeable (.avx .W32 v (.padd .W32 dst src)) :=
  sse32_proved (fun dst src => .padd .W32 dst src) (fun _ _ _ => rfl)
    (fun {v'} dst src _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) (d.num < 16) (row0 .PADDD_XMMdq_MEMdq [.reg d.num false false, .rmMem m])
      (fun _ => by simp [instr_eqns, padddRows]) fun _ => paddd_m_matches (.inl rfl) d m)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

/-! ## `movdqa` -/

/-- The spec's `MOVA` copy loop on 128 bits returns its operand. -/
theorem Instr_MOVA_run (σ : St) (x : BitVec 128) :
    (Instr_MOVA 32 128 ⟨128, x⟩).run σ = .ok (⟨128, x⟩, σ) := by
  simp only [Instr_MOVA, Isa.intRange, run_bind]
  simp (config := {decide := true}) [Isa.div, List.range, List.range.loop, Outcome.bind, Isa.Zero]
  have m1 : (340282366920938463444927863362353627135#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 32) := by decide
  have m2 : (340282366841710300967557013911933812735#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 64) := by decide
  have m3 : (79228162514264337593543950335#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 96) := by decide
  try rw [m1]
  try rw [m2]
  try rw [m3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
  by_cases h1 : i < 32 <;> by_cases h2 : i < 64 <;> by_cases h3 : i < 96 <;>
    simp (disch := omega) [h1, h2, h3, hi, Nat.sub_lt_iff_lt_add, Nat.add_sub_cancel'] <;> omega

/-- Kraken's `movdqa xmm, xmm`. -/
theorem interp_movdqa_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.movdqa (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d) (st.zmms.get (.xmm s)), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `movdqa xmm, m128`: the address must be 16-byte aligned and the load must succeed. -/
theorem interp_movdqa_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movdqa (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩ := by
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

/-- Kraken's `movdqa m128, xmm`: the address must be 16-byte aligned and mapped. -/
theorem interp_movdqa_mr [Labels] (aw : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movdqa (.mem m) (.avx (.xmm s)))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some j) ∧
        post (storeK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.zmms.get (.xmm s)) st p.upper) := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.storeAvx_eq, isAligned]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Kraken.Effects.All_require_write_access]
    cases hl : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · simp_all [Kraken.Effects.All]

/-- The body both register-to-register `movdqa` forms share, reading `src` and writing `dst`. -/
def movdqaRR (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 d.context) then Isa.raise 6
  if (← cond_CR0_EM_1 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_MOVA 32 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem movdqa_form_6F (d : Decode) : Form.MOVDQA_XMMdq_XMMdq_0F6F d =
    movdqaRR (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem movdqa_form_7F (d : Decode) : Form.MOVDQA_XMMdq_XMMdq_0F7F d =
    movdqaRR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `movdqa`, either form, from `XMM s` to `XMM d`. -/
theorem movdqaRR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) :
    (step (movdqaRR (xidx s.num) (xidx d.num) (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d ((σ.zmm s.fin).setWidth 128) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, movdqaRR, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_REP_Not0,
    hrep, bne_self_eq_false, c9, c2, c3, Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVA_run, hvex,
    hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `movdqa xmm, xmm`: `66 0F 6F /r` with the destination in `ModRM.reg`, or
`66 0F 7F /r` with it in `ModRM.r/m`. -/
theorem encode_movdqa_rr (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.movdqa (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧
      ((e.form = .MOVDQA_XMMdq_XMMdq_0F6F ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = .MOVDQA_XMMdq_XMMdq_0F7F ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, SseMov.rows, SseMov.movdqa] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  refine ⟨hd, hs, ?_⟩
  rcases hr with rfl | rfl <;>
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) <;> omega

/-- Kraken's `movdqa xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`: both copy
the low 128 bits and keep bits 128 and up of the destination. -/
theorem movdqa_rr_matches (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.movdqa (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hlen, hf⟩ := encode_movdqa_rr d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := xmm_rel d (s₀.zmms.get (.xmm s)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec) := by
    rw [RegZmms.get_xmm, ← hrel.zmm, ← hu, ← movdqaRR_run d s hd hs σ hinv _ e hrep0]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAt, hf, FormName.run_MOVDQA_XMMdq_XMMdq_0F6F,
        FormName.run_MOVDQA_XMMdq_XMMdq_0F7F, movdqa_form_6F, movdqa_form_7F] <;> congr 3
    all_goals first
      | (simp only [Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [Enc.context, hB]) rfl rfl)
      | simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_movdqa_rr d s s₀ p post⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec)

/-- What `movdqa xmm, m128` does after the read. -/
def movaLoadTail (d : RegMm) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_MOVA 32 128 v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `movdqa xmm, m128`, up to the memory read. -/
theorem MOVDQA_LOAD_step (d : RegMm) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVDQA_XMMdq_MEMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (movaLoadTail d nip r.1).run r.2 := by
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
  simp only [step, Form.MOVDQA_XMMdq_MEMdq, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_REP_Not0, hrep,
    bne_self_eq_false, c9, c2, c3, Bool.false_eq_true, ite_false, hvex, hevex, Logic.or_bool, Bool.or_false,
    Outcome.bind_assoc, movaLoadTail]

theorem movaLoadTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (nip : BitVec 64) (v : BitVec 128) :
    (movaLoadTail d nip ⟨128, v⟩).run (resetStep σ) = .ok ((), xmmPost d v σ nip) := by
  simp only [movaLoadTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOVA_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `movdqa xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem movdqa_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.movdqa (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, hasz, hnp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .MOVDQA_XMMdq_MEMdq d m choice _ e (fun _ => rfl) rfl he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVDQA_LOAD_step d σ hinv p.lower.toBitVec e hrep0 md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (movaLoadTail d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_movdqa_rm aw d m s₀ p dp hdp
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
    have hr := xmm_rel d (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (movaLoadTail d p.upper.toBitVec r.1).run r.2)
        (b := ((), xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec))
        (by rw [movaLoadTail_run d hd σ hinv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

/-- The spec's `movdqa m128, xmm`, up to the store. -/
theorem MOVDQA_STORE_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hR : e.fields.rexR = s.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVDQA_MEMdq_XMMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨128, (σ.zmm s.fin).setWidth 128⟩ .Explicitly_Aligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx s.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVDQA_MEMdq_XMMdq, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_REP_Not0,
    hrep, bne_self_eq_false, c9, c2, c3, Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVA_run,
    stepTail]
  rfl

/-- Kraken's `movdqa m128, xmm` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem movdqa_mr_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : RegMm) :
    MatchesSDM (.avx aw .W128 (.movdqa (.mem m) (.avx (.xmm s)))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hs, hform, hasz, hnp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .MOVDQA_MEMdq_XMMdq s m choice _ e (fun _ => rfl) rfl he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVDQA_STORE_step s hs σ hinv p.lower.toBitVec e hrep0 md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  generalize hv : s₀.zmms.get (.xmm s) = v at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨128, v⟩ .Explicitly_Aligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  refine ⟨A.toNat % 16 = 0 ∧ ∃ j, Mem.loadInt s₀.dmem A 16 = some j, false,
    fun _ => store16Post A v σ p.upper.toBitVec, fun _ => storeK A v s₀ p.upper, fun post => ?_, fun hQ P => ?_,
    fun ⟨hal, j, hj⟩ => ?_⟩
  · rw [interp_movdqa_mr aw m s s₀ p dp hdp post, hA, hv]; simp [Pick.all, and_assoc]
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_fault16 ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv) (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := store16_rel A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det16 ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A hal j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), store16Post A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem movdqa_rr_placeable (d s : RegMm) : Placeable (.avx .W64 .W128 (.movdqa (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_noMem _ (rows (.avx .W64 .W128 (.movdqa (.avx (.xmm d)) (.avx (.xmm s)))) literals) (fun _ => rfl)
    (by simp only [instr_eqns, SseMov.rows]; split <;> rows_noMem)

theorem movdqa_rm_placeable (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.movdqa (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 .MOVDQA_XMMdq_MEMdq [.reg d.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, SseMov.rows, SseMov.movdqa, hd]

theorem movdqa_mr_placeable (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.movdqa (.mem m) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 .MOVDQA_MEMdq_XMMdq [.reg s.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, SseMov.rows, SseMov.movdqa, hs]

/-- An SSE move has rows on xmm registers only. -/
theorem SseMov.rows_wide (f : SseMov) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) (hv : v ≠ .W128) :
    f.rows v dst src = [] := by
  cases v <;> first | exact absurd rfl hv | rfl

/-- Every `movdqa` at a 32-bit address size: a load or store with a memory operand in scope there
(`AddrExpr.inScope32`) and `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem movdqa32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.movdqa dst src)) ∧ Placeable (.avx .W32 v (.movdqa dst src)) :=
  sse32_proved (fun dst src => .movdqa dst src) (fun _ _ _ => rfl) (fun dst src _ hv => SseMov.rows_wide _ dst src hv)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) _ _ (fun _ => rfl) fun _ => movdqa_rm_matches (.inl rfl) d m)
    (fun m s hs => sse32_of_row _ m hs (fun _ => rfl) _ _ (fun _ => rfl) fun _ => movdqa_mr_matches (.inl rfl) m s)
    dst src

/-! ## `movaps` -/

/-- Kraken's `movaps xmm, xmm`. -/
theorem interp_movaps_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.movaps (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d) (st.zmms.get (.xmm s)), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `movaps xmm, m128`: the address must be 16-byte aligned and the load must succeed. -/
theorem interp_movaps_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movaps (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩ := by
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

/-- Kraken's `movaps m128, xmm`: the address must be 16-byte aligned and mapped. -/
theorem interp_movaps_mr [Labels] (aw : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movaps (.mem m) (.avx (.xmm s)))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some j) ∧
        post (storeK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.zmms.get (.xmm s)) st p.upper) := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.storeAvx_eq, isAligned]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Kraken.Effects.All_require_write_access]
    cases hl : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Kraken.Effects.All]
    | some i => simp; rfl
  · simp_all [Kraken.Effects.All]

/-- The body both register-to-register `movaps` forms share, reading `src` and writing `dst`. -/
def movapsRR (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (Logic.not (IsaEq.eq d.context.rep_prefix (0 : Int))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_OSZ_Prefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 d.context) then Isa.raise 6
  if (← cond_CR0_EM_1 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_MOVA 32 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem movaps_form_28 (d : Decode) : Form.MOVAPS_XMMps_XMMps_0F28 d =
    movapsRR (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem movaps_form_29 (d : Decode) : Form.MOVAPS_XMMps_XMMps_0F29 d =
    movapsRR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `movaps`, either form, from `XMM s` to `XMM d`. -/
theorem movapsRR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = false) :
    (step (movapsRR (xidx s.num) (xidx d.num) (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d ((σ.zmm s.fin).setWidth 128) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hosz' : (e.decode pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decode, Enc.context, hosz]
  simp only [step, movapsRR, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_OSZ_Prefix, hosz', c9, c2, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVA_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `movaps xmm, xmm`: `0F 28 /r` with the destination in `ModRM.reg`, or
`0F 29 /r` with it in `ModRM.r/m`. -/
theorem encode_movaps_rr (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.movaps (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧ e.fields.osz = false ∧
      ((e.form = .MOVAPS_XMMps_XMMps_0F28 ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = .MOVAPS_XMMps_XMMps_0F29 ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, SseMov.rows, SseMov.movaps] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  refine ⟨hd, hs, ?_⟩
  rcases hr with rfl | rfl <;>
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) <;> omega

/-- Kraken's `movaps xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`: both copy
the low 128 bits and keep bits 128 and up of the destination. -/
theorem movaps_rr_matches (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.movaps (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hlen, hosz, hf⟩ := encode_movaps_rr d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := xmm_rel d (s₀.zmms.get (.xmm s)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec) := by
    rw [RegZmms.get_xmm, ← hrel.zmm, ← hu, ← movapsRR_run d s hd hs σ hinv _ e hrep0 hosz]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAt, hf, FormName.run_MOVAPS_XMMps_XMMps_0F28,
        FormName.run_MOVAPS_XMMps_XMMps_0F29, movaps_form_28, movaps_form_29] <;> congr 3
    all_goals first
      | (simp only [Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [Enc.context, hB]) rfl rfl)
      | simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_movaps_rr d s s₀ p post⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec)

/-- The spec's `movaps xmm, m128`, up to the memory read. -/
theorem MOVAPS_LOAD_step (d : RegMm) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    (hosz : e.fields.osz = false) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVAPS_XMMps_MEMps (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (movaLoadTail d nip r.1).run r.2 := by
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
  have hosz' : (e.decodeA pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hosz]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVAPS_XMMps_MEMps, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_OSZ_Prefix, hosz', c9, c2, c3,
    Bool.false_eq_true, ite_false, hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, movaLoadTail]

/-- Kraken's `movaps xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem movaps_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.movaps (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, hasz, hnp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .MOVAPS_XMMps_MEMps d m choice _ e (fun _ => rfl) rfl he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hosz := hnp rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVAPS_LOAD_step d σ hinv p.lower.toBitVec e hrep0 md rm hrm hR hosz haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (movaLoadTail d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_movaps_rm aw d m s₀ p dp hdp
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
    have hr := xmm_rel d (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (movaLoadTail d p.upper.toBitVec r.1).run r.2)
        (b := ((), xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec))
        (by rw [movaLoadTail_run d hd σ hinv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

/-- The spec's `movaps m128, xmm`, up to the store. -/
theorem MOVAPS_STORE_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hR : e.fields.rexR = s.num / 8)
    (hosz : e.fields.osz = false) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVAPS_MEMps_XMMps (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨128, (σ.zmm s.fin).setWidth 128⟩ .Explicitly_Aligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx s.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hosz' : (e.decodeA pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hosz]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVAPS_MEMps_XMMps, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_OSZ_Prefix, hosz', c9, c2, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVA_run, stepTail]
  rfl

/-- Kraken's `movaps m128, xmm` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem movaps_mr_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : RegMm) :
    MatchesSDM (.avx aw .W128 (.movaps (.mem m) (.avx (.xmm s)))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hs, hform, hasz, hnp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .MOVAPS_MEMps_XMMps s m choice _ e (fun _ => rfl) rfl he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hosz := hnp rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVAPS_STORE_step s hs σ hinv p.lower.toBitVec e hrep0 md rm hrm hR hosz haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  generalize hv : s₀.zmms.get (.xmm s) = v at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨128, v⟩ .Explicitly_Aligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  refine ⟨A.toNat % 16 = 0 ∧ ∃ j, Mem.loadInt s₀.dmem A 16 = some j, false,
    fun _ => store16Post A v σ p.upper.toBitVec, fun _ => storeK A v s₀ p.upper, fun post => ?_, fun hQ P => ?_,
    fun ⟨hal, j, hj⟩ => ?_⟩
  · rw [interp_movaps_mr aw m s s₀ p dp hdp post, hA, hv]; simp [Pick.all, and_assoc]
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_fault16 ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv) (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := store16_rel A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det16 ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A hal j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), store16Post A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem movaps_rr_placeable (d s : RegMm) : Placeable (.avx .W64 .W128 (.movaps (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_noMem _ (rows (.avx .W64 .W128 (.movaps (.avx (.xmm d)) (.avx (.xmm s)))) literals) (fun _ => rfl)
    (by simp only [instr_eqns, SseMov.rows]; split <;> rows_noMem)

theorem movaps_rm_placeable (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.movaps (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 .MOVAPS_XMMps_MEMps [.reg d.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, SseMov.rows, SseMov.movaps, hd]

theorem movaps_mr_placeable (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.movaps (.mem m) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 .MOVAPS_MEMps_XMMps [.reg s.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, SseMov.rows, SseMov.movaps, hs]

/-- Every `movaps` at a 32-bit address size: a load or store with a memory operand in scope there
(`AddrExpr.inScope32`) and `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem movaps32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.movaps dst src)) ∧ Placeable (.avx .W32 v (.movaps dst src)) :=
  sse32_proved (fun dst src => .movaps dst src) (fun _ _ _ => rfl) (fun dst src _ hv => SseMov.rows_wide _ dst src hv)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) _ _ (fun _ => rfl) fun _ => movaps_rm_matches (.inl rfl) d m)
    (fun m s hs => sse32_of_row _ m hs (fun _ => rfl) _ _ (fun _ => rfl) fun _ => movaps_mr_matches (.inl rfl) m s)
    dst src

/-! ## `movups` -/

/-- The spec's `MOVUP` copy loop on 128 bits returns its operand. -/
theorem Instr_MOVUP_run (σ : St) (x : BitVec 128) :
    (Instr_MOVUP 32 128 ⟨128, x⟩).run σ = .ok (⟨128, x⟩, σ) := by
  simp only [Instr_MOVUP, Isa.intRange, run_bind]
  simp (config := {decide := true}) [Isa.div, List.range, List.range.loop, Outcome.bind, Isa.Zero]
  have m1 : (340282366920938463444927863362353627135#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 32) := by decide
  have m2 : (340282366841710300967557013911933812735#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 64) := by decide
  have m3 : (79228162514264337593543950335#128) = ~~~((BitVec.allOnes 32).setWidth 128 <<< 96) := by decide
  try rw [m1]
  try rw [m2]
  try rw [m3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
  by_cases h1 : i < 32 <;> by_cases h2 : i < 64 <;> by_cases h3 : i < 96 <;>
    simp (disch := omega) [h1, h2, h3, hi, Nat.sub_lt_iff_lt_add, Nat.add_sub_cancel'] <;> omega

/-- What `movups xmm, m128` does after the read. -/
def movuLoadTail (d : RegMm) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_MOVUP 32 128 v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem movuLoadTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (nip : BitVec 64) (v : BitVec 128) :
    (movuLoadTail d nip ⟨128, v⟩).run (resetStep σ) = .ok ((), xmmPost d v σ nip) := by
  simp only [movuLoadTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOVUP_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `movups xmm, xmm`. -/
theorem interp_movups_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.movups (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d) (st.zmms.get (.xmm s)), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `movups xmm, m128`: the load must succeed, at any alignment. -/
theorem interp_movups_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movups (.avx (.xmm d)) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `movups m128, xmm`: the address must be mapped, at any alignment. -/
theorem interp_movups_mr [Labels] (aw : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movups (.mem m) (.avx (.xmm s)))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some j) ∧
        post (storeK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.zmms.get (.xmm s)) st p.upper) := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.storeAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_write_access]
  cases hl : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- The body both register-to-register `movups` forms share, reading `src` and writing `dst`. -/
def movupsRR (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_OSZ_Prefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 d.context) then Isa.raise 6
  if (← cond_CR0_EM_1 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_MOVUP 32 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem movups_form_10 (d : Decode) : Form.MOVUPS_XMMps_XMMps_0F10 d =
    movupsRR (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem movups_form_11 (d : Decode) : Form.MOVUPS_XMMps_XMMps_0F11 d =
    movupsRR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `movups`, either form, from `XMM s` to `XMM d`. -/
theorem movupsRR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = false) :
    (step (movupsRR (xidx s.num) (xidx d.num) (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d ((σ.zmm s.fin).setWidth 128) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hosz' : (e.decode pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decode, Enc.context, hosz]
  simp only [step, movupsRR, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hrep, cond_REP_Not0,
    bne_self_eq_false]
  simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_OSZ_Prefix, hosz', c9, c2, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVUP_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `movups xmm, xmm`: `0F 10 /r` with the destination in `ModRM.reg`, or
`0F 11 /r` with it in `ModRM.r/m`. -/
theorem encode_movups_rr (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.movups (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧ e.fields.osz = false ∧
      ((e.form = .MOVUPS_XMMps_XMMps_0F10 ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = .MOVUPS_XMMps_XMMps_0F11 ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, SseMov.rows, SseMov.movups] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  refine ⟨hd, hs, ?_⟩
  rcases hr with rfl | rfl <;>
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) <;> omega

/-- Kraken's `movups xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`: both copy
the low 128 bits and keep bits 128 and up of the destination. -/
theorem movups_rr_matches (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.movups (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hlen, hosz, hf⟩ := encode_movups_rr d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := xmm_rel d (s₀.zmms.get (.xmm s)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec) := by
    rw [RegZmms.get_xmm, ← hrel.zmm, ← hu, ← movupsRR_run d s hd hs σ hinv _ e hrep0 hosz]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAt, hf, FormName.run_MOVUPS_XMMps_XMMps_0F10,
        FormName.run_MOVUPS_XMMps_XMMps_0F11, movups_form_10, movups_form_11] <;> congr 3
    all_goals first
      | (simp only [Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [Enc.context, hB]) rfl rfl)
      | simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_movups_rr d s s₀ p post⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec)

/-- The spec's `movups xmm, m128`, up to the memory read. -/
theorem MOVUPS_LOAD_step (d : RegMm) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    (hosz : e.fields.osz = false) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVUPS_XMMps_MEMps (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
          (movuLoadTail d nip r.1).run r.2 := by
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
  have hosz' : (e.decodeA pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hosz]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVUPS_XMMps_MEMps, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hrep, cond_REP_Not0,
    bne_self_eq_false]
  simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_OSZ_Prefix, hosz', c9, c2, c3,
    Bool.false_eq_true, ite_false, hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, movuLoadTail]

/-- Kraken's `movups xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: neither checks alignment, and both fault when the address is unmapped. -/
theorem movups_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.movups (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, hasz, hnp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .MOVUPS_XMMps_MEMps d m choice _ e (fun _ => rfl) rfl he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hosz := hnp rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVUPS_LOAD_step d σ hinv p.lower.toBitVec e hrep0 md rm hrm hR hosz haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
        (movuLoadTail d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_movups_rm aw d m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_fault16u ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := xmm_rel d (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel
    refine ⟨True, false, fun _ => xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det16u ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        i hl).bind_det (f := fun r => (movuLoadTail d p.upper.toBitVec r.1).run r.2)
        (b := ((), xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec))
        (by rw [movuLoadTail_run d hd σ hinv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

/-- The spec's `movups m128, xmm`, up to the store. -/
theorem MOVUPS_STORE_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hR : e.fields.rexR = s.num / 8)
    (hosz : e.fields.osz = false) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVUPS_MEMps_XMMps (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨128, (σ.zmm s.fin).setWidth 128⟩ .Explicitly_Unaligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx s.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hosz' : (e.decodeA pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hosz]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVUPS_MEMps_XMMps, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, hrep, cond_REP_Not0,
    bne_self_eq_false]
  simp only [Outcome.bind, run_bind, run_pure, cond_LockPrefix_run, hlock, cond_OSZ_Prefix, hosz', c9, c2, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVUP_run, stepTail]
  rfl

/-- Kraken's `movups m128, xmm` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: neither checks alignment, and both fault when the address is unmapped. -/
theorem movups_mr_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : RegMm) :
    MatchesSDM (.avx aw .W128 (.movups (.mem m) (.avx (.xmm s)))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hs, hform, hasz, hnp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .MOVUPS_MEMps_XMMps s m choice _ e (fun _ => rfl) rfl he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hosz := hnp rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVUPS_STORE_step s hs σ hinv p.lower.toBitVec e hrep0 md rm hrm hR hosz haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  generalize hv : s₀.zmms.get (.xmm s) = v at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨128, v⟩ .Explicitly_Unaligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  refine ⟨∃ j, Mem.loadInt s₀.dmem A 16 = some j, false,
    fun _ => store16Post A v σ p.upper.toBitVec, fun _ => storeK A v s₀ p.upper, fun post => ?_, fun hQ P => ?_,
    fun ⟨j, hj⟩ => ?_⟩
  · rw [interp_movups_mr aw m s s₀ p dp hdp post, hA, hv]; simp [Pick.all]
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_fault16u ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv) (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := store16_rel A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det16u ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), store16Post A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem movups_rr_placeable (d s : RegMm) : Placeable (.avx .W64 .W128 (.movups (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_noMem _ (rows (.avx .W64 .W128 (.movups (.avx (.xmm d)) (.avx (.xmm s)))) literals) (fun _ => rfl)
    (by simp only [instr_eqns, SseMov.rows]; split <;> rows_noMem)

theorem movups_rm_placeable (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.movups (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 .MOVUPS_XMMps_MEMps [.reg d.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, SseMov.rows, SseMov.movups, hd]

theorem movups_mr_placeable (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.movups (.mem m) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 .MOVUPS_MEMps_XMMps [.reg s.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, SseMov.rows, SseMov.movups, hs]

/-- Every `movups` at a 32-bit address size: a load or store with a memory operand in scope there
(`AddrExpr.inScope32`) and `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem movups32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.movups dst src)) ∧ Placeable (.avx .W32 v (.movups dst src)) :=
  sse32_proved (fun dst src => .movups dst src) (fun _ _ _ => rfl) (fun dst src _ hv => SseMov.rows_wide _ dst src hv)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) _ _ (fun _ => rfl) fun _ => movups_rm_matches (.inl rfl) d m)
    (fun m s hs => sse32_of_row _ m hs (fun _ => rfl) _ _ (fun _ => rfl) fun _ => movups_mr_matches (.inl rfl) m s)
    dst src

/-! ## `movdqu` -/

/-- The spec's `MOVU` copy loop is `movups`'s `MOVUP`. -/
theorem Instr_MOVU_eq : Instr_MOVU = Instr_MOVUP := rfl

/-- Kraken's `movdqu xmm, xmm`. -/
theorem interp_movdqu_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.movdqu (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d) (st.zmms.get (.xmm s)), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `movdqu xmm, m128`: the load must succeed, at any alignment. -/
theorem interp_movdqu_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movdqu (.avx (.xmm d)) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩ :=
  interp_movups_rm aw d m st p dp hd post

/-- Kraken's `movdqu m128, xmm`: the address must be mapped, at any alignment. -/
theorem interp_movdqu_mr [Labels] (aw : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.movdqu (.mem m) (.avx (.xmm s)))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some j) ∧
        post (storeK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.zmms.get (.xmm s)) st p.upper) :=
  interp_movups_mr aw m s st p dp hd post

/-- The body both register-to-register `movdqu` forms share, reading `src` and writing `dst`. -/
def movdquRR (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 d.context) then Isa.raise 6
  if (← cond_CR0_EM_1 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_MOVU 32 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem movdqu_form_6F (d : Decode) : Form.MOVDQU_XMMdq_XMMdq_0F6F d =
    movdquRR (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem movdqu_form_7F (d : Decode) : Form.MOVDQU_XMMdq_XMMdq_0F7F d =
    movdquRR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `movdqu`, either form, from `XMM s` to `XMM d`. -/
theorem movdquRR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) :
    (step (movdquRR (xidx s.num) (xidx d.num) (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d ((σ.zmm s.fin).setWidth 128) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, movdquRR, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hlock, c9, c2, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVU_eq, Instr_MOVUP_run, hvex, hevex, Logic.or_bool,
    Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `movdqu xmm, xmm`: `F3 0F 6F /r` with the destination in `ModRM.reg`, or
`F3 0F 7F /r` with it in `ModRM.r/m`. -/
theorem encode_movdqu_rr (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.movdqu (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧
      ((e.form = .MOVDQU_XMMdq_XMMdq_0F6F ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = .MOVDQU_XMMdq_XMMdq_0F7F ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨hd, hs, ?_⟩
  rcases hr with rfl | rfl <;>
    simp [Row.withRep, Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
    subst hm <;> simp (config := {decide := true}) [Fields.pre] <;> omega

/-- Kraken's `movdqu xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`: both copy
the low 128 bits and keep bits 128 and up of the destination. -/
theorem movdqu_rr_matches (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.movdqu (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hlen, hf⟩ := encode_movdqu_rr d s choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := xmm_rel d (s₀.zmms.get (.xmm s)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec) := by
    rw [RegZmms.get_xmm, ← hrel.zmm, ← hu, ← movdquRR_run d s hd hs σ hinv _ e]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAt, hf, FormName.run_MOVDQU_XMMdq_XMMdq_0F6F,
        FormName.run_MOVDQU_XMMdq_XMMdq_0F7F, movdqu_form_6F, movdqu_form_7F] <;> congr 3
    all_goals first
      | (simp only [Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [Enc.context, hB]) rfl rfl)
      | simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_movdqu_rr d s s₀ p post⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d (s₀.zmms.get (.xmm s)) σ p.upper.toBitVec)

/-- `encode_sse_memA` for a row with a mandatory `F2`/`F3` (`rp`): what `encode` gives at address size
`aw` (`AddrW`) for a legacy SSE instruction whose rows at 32 bits are those at 64 with a `67`
(`rows32`), and whose only row at 64 bits, for `r` among `xmm0`..`xmm15`, is form `f` with that
prefix, register `r` in `ModRM.reg` and the memory operand in `ModRM.r/m`. -/
theorem encode_sse_mem_repA {aw : Width} (haw : AddrW aw) {v : AvxWidth} (op : AvxOperation v) (hv : op.vex = false)
    (mm : Option AddrExpr) (h32 : ∀ val, rows (.avx .W32 v op) val = rows32 mm (rows (.avx .W64 v op) val))
    (f : FormName) (rp : RepPrefix) (r : RegMm) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (hrows : ∀ val, rows (.avx .W64 v op) val =
      if r.num < 16 then [(row0 f [.reg r.num false false, .rmMem m]).withRep rp] else [])
    (hdig : f.digits = []) (hnp : f.encoding.mandatoryPrefix ≠ some 0x66)
    (he : encode (.avx aw v op) choice val = some e) :
    r.num < 16 ∧ e.form = f ∧ e.fields.osz = false ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r.num % 8, rm) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw op hv mm val (h32 val) r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [hrows] at hr₀
  by_cases hd : r.num < 16 <;>
    simp only [hd, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  subst hr₀
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_row_repA val wide _ _ _ _ a _ rfl (FormName.opcodeBytes_length _) (.reg r.num false false) trivial m []
      (by have := Bool.toNat_le a; have := Bool.toNat_le ((row0 f [.reg r.num false false, .rmMem m]).withRep rp).base.osz
          simp only [List.length_nil]; omega)
      (Or.inl ⟨by simp [Row.withAsz, Row.withRep, row0, formRow, hdig], rfl⟩) e hm
  exact ⟨hd, hform, by simp [hfl, row0, formRow, Row.withRep, hnp], by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- The spec's `movdqu xmm, m128`, up to the memory read. -/
theorem MOVDQU_LOAD_step (d : RegMm) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVDQU_XMMdq_MEMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
          (movuLoadTail d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVDQU_XMMdq_MEMdq, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hlock, c9, c2, c3,
    Bool.false_eq_true, ite_false, hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, movuLoadTail,
    Instr_MOVU_eq]

/-- Kraken's `movdqu xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: neither checks alignment, and both fault when the address is unmapped. -/
theorem movdqu_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (.movdqu (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, -, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_mem_repA haw _ rfl _ (fun _ => rfl) .MOVDQU_XMMdq_MEMdq .f3 d m choice _ e (fun _ => by simp only [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu]; split <;> rfl)
      rfl (by decide) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVDQU_LOAD_step d σ hinv p.lower.toBitVec e md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
        (movuLoadTail d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_movdqu_rm aw d m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_fault16u ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := xmm_rel d (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel
    refine ⟨True, false, fun _ => xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_det16u ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        i hl).bind_det (f := fun r => (movuLoadTail d p.upper.toBitVec r.1).run r.2)
        (b := ((), xmmPost d (BitVec.ofInt 128 i) σ p.upper.toBitVec))
        (by rw [movuLoadTail_run d hd σ hinv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

/-- The spec's `movdqu m128, xmm`, up to the store. -/
theorem MOVDQU_STORE_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hR : e.fields.rexR = s.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVDQU_MEMdq_XMMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨128, (σ.zmm s.fin).setWidth 128⟩ .Explicitly_Unaligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx s.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.MOVDQU_MEMdq_XMMdq, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hlock, c9, c2, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, Instr_MOVU_eq, Instr_MOVUP_run, stepTail]
  rfl

/-- Kraken's `movdqu m128, xmm` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: neither checks alignment, and both fault when the address is unmapped. -/
theorem movdqu_mr_matches {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : RegMm) :
    MatchesSDM (.avx aw .W128 (.movdqu (.mem m) (.avx (.xmm s)))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hs, hform, -, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sse_mem_repA haw _ rfl _ (fun _ => rfl) .MOVDQU_MEMdq_XMMdq .f3 s m choice _ e (fun _ => by simp only [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu]; split <;> rfl)
      rfl (by decide) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVDQU_STORE_step s hs σ hinv p.lower.toBitVec e md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  generalize hv : s₀.zmms.get (.xmm s) = v at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨128, v⟩ .Explicitly_Unaligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  refine ⟨∃ j, Mem.loadInt s₀.dmem A 16 = some j, false,
    fun _ => store16Post A v σ p.upper.toBitVec, fun _ => storeK A v s₀ p.upper, fun post => ?_, fun hQ P => ?_,
    fun ⟨j, hj⟩ => ?_⟩
  · rw [interp_movdqu_mr aw m s s₀ p dp hdp post, hA, hv]; simp [Pick.all]
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_fault16u ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv) (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := store16_rel A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_det16u ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), store16Post A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem movdqu_rr_placeable (d s : RegMm) : Placeable (.avx .W64 .W128 (.movdqu (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_noMem _ (rows (.avx .W64 .W128 (.movdqu (.avx (.xmm d)) (.avx (.xmm s)))) literals) (fun _ => rfl)
    (by simp only [instr_eqns, movdquRows, SseMov.rows]; split <;> rows_noMem)

theorem movdqu_rm_placeable (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.movdqu (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ ((row0 .MOVDQU_XMMdq_MEMdq [.reg d.num false false, .rmMem m]).withRep .f3) fun _ => by
    simp [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu, hd]

theorem movdqu_mr_placeable (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.movdqu (.mem m) (.avx (.xmm s)))) :=
  placeable_of_one_row _ ((row0 .MOVDQU_MEMdq_XMMdq [.reg s.num false false, .rmMem m]).withRep .f3) fun _ => by
    simp [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu, hs]

/-- Every `movdqu` at a 32-bit address size: a load or store with a memory operand in scope there
(`AddrExpr.inScope32`) and `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem movdqu32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.movdqu dst src)) ∧ Placeable (.avx .W32 v (.movdqu dst src)) :=
  sse32_proved (fun dst src => .movdqu dst src) (fun _ _ _ => rfl) (fun dst src _ hv => by show List.map _ (SseMov.movdqu.rows _ dst src) = []; rw [SseMov.rows_wide _ dst src hv]; rfl)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) (d.num < 16)
      ((row0 .MOVDQU_XMMdq_MEMdq [.reg d.num false false, .rmMem m]).withRep .f3)
      (fun _ => by simp only [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu]; split <;> rfl)
      fun _ => movdqu_rm_matches (.inl rfl) d m)
    (fun m s hs => sse32_of_row _ m hs (fun _ => rfl) (s.num < 16)
      ((row0 .MOVDQU_MEMdq_XMMdq [.reg s.num false false, .rmMem m]).withRep .f3)
      (fun _ => by simp only [instr_eqns, movdquRows, SseMov.rows, SseMov.movdqu]; split <;> rfl)
      fun _ => movdqu_mr_matches (.inl rfl) m s)
    dst src

end KrakenSDM.Spec
