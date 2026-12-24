module

public import KrakenSDM.Proofs.SseImm
import all Kraken.Mem

open Kraken.X64

/-!
# `pshufd` and `pshufb`

Soundness and completeness of Kraken's SSE2 `pshufd xmm, xmm/m128, imm8` (`66 0F 70 /r ib`) and
SSSE3 `pshufb xmm, xmm/m128` (`66 0F 38 00 /r`), for `xmm0` to `xmm15`, from a register or any
memory operand in scope; for `pshufd`, with any constant whose value fits a byte.

The spec's element loops are Kraken's `shuffleDwords` (`Instr_SHUF_run`: dword `i` is the source's
dword numbered by bits `2i` and `2i + 1` of the immediate) and `shuffleBytes` (`Instr_SHUFB_run`:
byte `i` is zero when bit 7 of the mask's byte `i` is set, and otherwise the destination's byte
numbered by its low four bits). Both sides keep bits 128 and up of the destination, and both fault
on a memory operand that is not 16-byte aligned (the spec's `Explicitly_Aligned` #GP, Kraken's
`checkAlign`) or is unmapped. The encoder and the spec-step lemmas of `palignr` (`Proofs/SseImm.lean`)
serve `pshufd`, whose form reads no destination and has no prefix check of its own (`shufLanes`);
`pshufb`'s forms are `paddd`'s with another element loop.

The memory forms also hold at a 32-bit address size (`67`): the proofs are stated over the address
size (`AddrW aw`), and `pshufd32_proved`, `pshufb32_proved` cover every shape there.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## `pshufd` -/

/-- The bits of the lane masks in `Instr_SHUF_lanes` on 128 bits, lane by lane. -/
theorem shufMask_bits (j : Nat) (hj : j < 32) :
    (340282366920938463444927863362353627135#128).getLsbD j = true ∧
    (340282366920938463444927863362353627135#128).getLsbD (32 + j) = false ∧
    (340282366920938463444927863362353627135#128).getLsbD (64 + j) = true ∧
    (340282366920938463444927863362353627135#128).getLsbD (96 + j) = true ∧
    (340282366841710300967557013911933812735#128).getLsbD j = true ∧
    (340282366841710300967557013911933812735#128).getLsbD (32 + j) = true ∧
    (340282366841710300967557013911933812735#128).getLsbD (64 + j) = false ∧
    (340282366841710300967557013911933812735#128).getLsbD (96 + j) = true ∧
    (79228162514264337593543950335#128).getLsbD j = true ∧
    (79228162514264337593543950335#128).getLsbD (32 + j) = true ∧
    (79228162514264337593543950335#128).getLsbD (64 + j) = true ∧
    (79228162514264337593543950335#128).getLsbD (96 + j) = false := by
  obtain _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j := j
  all_goals first | decide | omega

/-- The spec's `SHUF` loop on 128 bits is Kraken's `shuffleDwords`. -/
theorem Instr_SHUF_run (σ : St) (x : BitVec 128) (imm : BitVec 8) :
    (Instr_SHUF_lanes 32 128 ⟨128, x⟩ ⟨8, imm⟩).run σ = .ok (⟨128, x.shuffleDwords (w := .W128) imm⟩, σ) := by
  rw [shuffleDwords_eq_N]
  simp only [Instr_SHUF_lanes, Isa.intRange, run_bind]
  simp (config := {decide := true}) [Isa.div, Isa.mod, Isa.Log2, Isa.Align_Down, List.range, List.range.loop,
    Outcome.bind, Isa.Zero]
  have hk : ∀ (n k : Nat), ((n : Int) >>> k % 4 * 32).toNat = 32 * (n >>> k % 4) := by
    intro n k
    rw [Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have hk0 : ∀ (n : Nat), ((n : Int) % 4 * 32).toNat = 32 * (n >>> 0 % 4) := by
    intro n; simp only [Nat.shiftRight_zero]; omega
  simp only [hk, hk0]
  simp (config := {decide := true}) only [BitVec.shuffleDwordsN, BitVec.ofLaneFn, BitVec.lane, List.range,
    List.range.loop, List.foldl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 32 ∧ i = 32 * k + j := ⟨i / 32, i % 32, Nat.mod_lt _ (by omega), by omega⟩
  obtain _|_|_|_|k := k
  all_goals try omega
  all_goals
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  all_goals
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := shufMask_bits j hj
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.add_sub_cancel_left, m1, m2, m3, m4, m5,
      m6, m7, m8, m9, m10, m11, m12, BitVec.getLsbD_zero]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.sub_zero, Nat.zero_add] at *
    simp only [(decide_eq_false (by omega) : decide (j < 0) = false),
      (decide_eq_true (by omega) : decide (j < 32) = true), (decide_eq_true (by omega) : decide (j < 64) = true),
      (decide_eq_true (by omega) : decide (j < 96) = true), (decide_eq_true (by omega) : decide (j < 128) = true),
      (decide_eq_false (by omega) : decide (32 + j < 0) = false),
      (decide_eq_false (by omega) : decide (32 + j < 32) = false),
      (decide_eq_true (by omega) : decide (32 + j < 64) = true),
      (decide_eq_true (by omega) : decide (32 + j < 96) = true),
      (decide_eq_true (by omega) : decide (32 + j < 128) = true),
      (decide_eq_false (by omega) : decide (64 + j < 0) = false),
      (decide_eq_false (by omega) : decide (64 + j < 32) = false),
      (decide_eq_false (by omega) : decide (64 + j < 64) = false),
      (decide_eq_true (by omega) : decide (64 + j < 96) = true),
      (decide_eq_true (by omega) : decide (64 + j < 128) = true), (by omega : 64 + j - 32 = 32 + j),
      (decide_eq_false (by omega) : decide (96 + j < 0) = false),
      (decide_eq_false (by omega) : decide (96 + j < 32) = false),
      (decide_eq_false (by omega) : decide (96 + j < 64) = false),
      (decide_eq_false (by omega) : decide (96 + j < 96) = false),
      (decide_eq_true (by omega) : decide (96 + j < 128) = true), (by omega : 96 + j - 32 = 64 + j),
      (by omega : 96 + j - 64 = 32 + j), Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]

/-- `Instr_SHUF_lanes` in the shape of `sseImmMemTail`'s element loop, ignoring the destination. -/
def shufLanes (es rs : Int) (_ src imm : Bits) : M Bits := Instr_SHUF_lanes es rs src imm

theorem shufLanes_run (σ : St) (x y : BitVec 128) (imm : BitVec 8) :
    (shufLanes 32 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ = .ok (⟨128, y.shuffleDwords imm⟩, σ) :=
  Instr_SHUF_run σ y imm

theorem interp_pshufd_rr [Labels] (d s : RegMm) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.pshufd (.avx (.xmm d)) (.avx (.xmm s)) c)) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm s)).shuffleDwords (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]; exact Iff.rfl

theorem interp_pshufd_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.pshufd (.avx (.xmm d)) (.mem m) c)) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
      post ⟨st.setAvxLegacyReg (.xmm d) ((BitVec.ofInt 128 i).shuffleDwords (v.toBitVec.take 8)), p.upper⟩ := by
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

/-- The spec's `pshufd xmm, xmm, imm8`. -/
theorem pshufd_rr_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (Form.PSHUFD_XMMdq_XMMdq_IMMb (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (((σ.zmm s.fin).setWidth 128).shuffleDwords x)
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
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  simp only [step, Form.PSHUFD_XMMdq_XMMdq_IMMb, hdr, hsr, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hfetch, cond_REP_Not0, hrep, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, Instr_SHUF_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset + 1#64 } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem pshufd_rr_matches (d s : RegMm) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W128 (.pshufd (.avx (.xmm d)) (.avx (.xmm s)) c)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hs, hf, hrm, hR, hB, -, hdrop, h15, hle⟩ :=
    encode_sseImm_rr _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) _ d s c choice _ e rfl he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hf]; rfl
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := pshufd_rr_run d s hd hs σ hinv _ e hrep0 hrm hR hB _ hfe
  have hxs : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [imm8_take, ← hup, hxs] at hstep
  generalize hw : (s₀.zmms.get (.xmm s)).shuffleDwords (v.toBitVec.take 8) = w at hstep
  have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d w σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d w σ p.upper.toBitVec)
  · rw [interp_pshufd_rr (hv := hv), hw] <;> exact Iff.rfl

/-- The spec's `pshufd xmm, m128, imm8`, up to the memory read. -/
theorem pshufd_mem_step (d : RegMm) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.PSHUFD_XMMdq_MEMdq_IMMb (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (sseImmMemTail shufLanes 32 d upper ⟨128, 0#128⟩ ⟨8, x⟩ r.1).run r.2 := by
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
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, Form.PSHUFD_XMMdq_MEMdq_IMMb, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hip, hH, cond_REP_Not0, hrep, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, sseImmMemTail, shufLanes]

theorem pshufd_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx aw .W128 (.pshufd (.avx (.xmm d)) (.mem m) c)) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hform, -, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sseImm_mA haw _ rfl _ (fun _ => rfl) _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) d m c choice _ e (fun _ => rfl) he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hform]; rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := pshufd_mem_step d σ hinv p.lower.toBitVec e hrep0 md rm hrm hR haw hasz _ _ _ hEA hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (sseImmMemTail shufLanes 32 d p.upper.toBitVec ⟨128, 0#128⟩ ⟨8, v.toBitVec.take 8⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_pshufd_rm aw d m c s₀ p dp hdp hv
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
    generalize hw : (BitVec.ofInt 128 i).shuffleDwords (v.toBitVec.take 8) = w
    have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d w σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) w, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all]
      rw [hw]; rfl
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (sseImmMemTail shufLanes 32 d p.upper.toBitVec
          ⟨128, 0#128⟩ ⟨8, v.toBitVec.take 8⟩ r.1).run r.2)
        (b := ((), xmmPost d w σ p.upper.toBitVec))
        (by rw [sseImmMemTail_run _ _ (fun _ y imm => y.shuffleDwords imm) shufLanes_run d hd σ hinv, hw]; rfl)
      rw [hrun]
      exact hdet.all P

theorem pshufd_rr_placeable (d s : RegMm) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.pshufd (.avx (.xmm d)) (.avx (.xmm s)) c)) :=
  sseImm_placeable .PSHUFD_XMMdq_XMMdq_IMMb .PSHUFD_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_rr _ .PSHUFD_XMMdq_MEMdq_IMMb · d s c)

theorem pshufd_rm_placeable (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.pshufd (.avx (.xmm d)) (.mem m) c)) :=
  sseImm_placeable .PSHUFD_XMMdq_XMMdq_IMMb .PSHUFD_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_m .PSHUFD_XMMdq_XMMdq_IMMb _ · d m c)

/-- Every `pshufd` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem pshufd32_proved (c : ConstExpr) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.pshufd dst src c)) ∧ Placeable (.avx .W32 v (.pshufd dst src c)) :=
  sse32_proved (fun dst src => .pshufd dst src c) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => ⟨pshufd_rm_matches (.inl rfl) d m c,
      sseImm_placeable32 .PSHUFD_XMMdq_XMMdq_IMMb .PSHUFD_XMMdq_MEMdq_IMMb _ d m c hs fun _ => rfl⟩)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

/-! ## `pshufb` -/

/-- A spec loop that sets byte `n` of a 128-bit zero to `r n`, for `n < 16`, is `BitVec.ofLaneFn`. -/
theorem sliceFold_ofLanes (r : Int → Bits) (f : Nat → BitVec 8) (h : ∀ n : Nat, n < 16 → (r n).v.setWidth 8 = f n) :
    (List.range 16).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 8) 8 (r ((0 : Int) + i)))
      (⟨128, 0#128⟩ : Bits) = ⟨128, BitVec.ofLaneFn 128 8 f⟩ := by
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold 128 8 (by decide) 8 rfl r 16
  rw [hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro b hb128
  rw [hb, BitVec.ofLaneFn, getLsbD_laneFold 128 8 (by decide), h (b / 8) (by omega)]

/-- The spec's `SHUFB` loop on 128 bits is Kraken's `shuffleBytes`. -/
theorem Instr_SHUFB_run (σ : St) (x y : BitVec 128) :
    (Instr_SHUFB_lanes 8 128 ⟨128, x⟩ ⟨128, y⟩).run σ = .ok (⟨128, x.shuffleBytes (w := .W128) y⟩, σ) := by
  rw [shuffleBytes_eq_N]
  have hp2 : ∀ (c : Prop) [Decidable c] (s : Bits) (a b : Int) (X Y : Bits),
      (if c then (pure (ForInStep.yield (Isa.setSlice s a b X)) : M (ForInStep Bits))
        else pure (ForInStep.yield (Isa.setSlice s a b Y))) =
        pure (ForInStep.yield (Isa.setSlice s a b (if c then X else Y))) := by
    intro c _ s a b X Y; split <;> rfl
  have d1 : Isa.div 128 128 = .ok 1 := rfl
  have d2 : Isa.div 128 8 = .ok 16 := rfl
  simp only [Instr_SHUFB_lanes, run_bind, d1, d2, hp2]
  simp only [liftM, monadLift, MonadLift.monadLift, run_pure]
  have e1 : ((StateT.lift (Outcome.ok (1 : Int)) : M Int).run σ) = .ok (1, σ) := rfl
  have e2 : ((StateT.lift (Outcome.ok (16 : Int)) : M Int).run σ) = .ok (16, σ) := rfl
  rw [e1]; simp only [Outcome.bind]; rw [e2]; simp only [Outcome.bind]
  have r1' : Isa.intRange 0 (1 - 1) = [0] := rfl
  have r2 : Isa.intRange 0 (16 - 1) = (List.range 16).map (fun i : Nat => (0 : Int) + i) := rfl
  rw [r1', r2]
  simp only [List.forIn_cons, List.forIn_nil, forIn_pure_yield_M]
  rw [show Isa.Zero 128 = (⟨128, 0#128⟩ : Bits) from rfl, sliceFold_ofLanes (fun i : Int =>
      if IsaEq.eq (Sliceable.slice (Sliceable.slice (Sliceable.slice (⟨128, y⟩ : Bits) (0 * 128) 128) (i * 8) 8)
          (8 - 1) 1) (Isa.bv 1 1) = true then Isa.Zero 8
      else Sliceable.slice (Sliceable.slice (⟨128, x⟩ : Bits) (0 * 128) 128)
        (Isa.Unsigned (Sliceable.slice (Sliceable.slice (Sliceable.slice (⟨128, y⟩ : Bits) (0 * 128) 128)
          (i * 8) 8) 0 (Isa.Log2 16)) * 8) 8)
    (fun n => if (y.lane 8 n).msb then 0#8 else x.lane 8 (16 * (n / 16) + (y.lane 8 n).toNat % 16)) ?_]
  · have hs : ∀ v : BitVec 128, Isa.setSlice (⟨128, 0#128⟩ : Bits) (0 * 128) 128 ⟨128, v⟩ = ⟨128, v⟩ := by
      intro v; rw [Isa.setSlice_mk]; congr 1; apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]
    simp only [run_bind, run_pure, Outcome.bind, hs]
    rfl
  intro n hn
  rw [slice_full x, slice_full y]
  have hlog : (Isa.Log2 16).toNat = 4 := rfl
  have hn16 : n / 16 = 0 := Nat.div_eq_of_lt hn
  have h8 : ((n : Int) * 8).toNat = 8 * n := by omega
  have hmsb : (BitVec.lane 8 n y).msb = y.getLsbD (8 * n + 7) := by
    simp [BitVec.lane, BitVec.msb_eq_getLsbD_last]
  have hcond : (({ w := 1, v := BitVec.setWidth 1 (BitVec.setWidth 8 (y >>> (8 * n)) >>> 7) } : Bits) =
      { w := 1, v := 1#1 }) ↔ y.getLsbD (8 * n + 7) = true := by
    simp only [Bits.mk.injEq, heq_eq_eq, true_and]
    constructor
    · intro h; have := congrArg (·.getLsbD 0) h; simpa [Nat.add_comm] using this
    · intro h; ext j hj; have : j = 0 := by omega
      subst this; simpa [Nat.add_comm] using h
  have hc' : IsaEq.eq (Sliceable.slice (Sliceable.slice (⟨128, y⟩ : Bits) ((n : Int) * 8) 8) (8 - 1) 1)
      (Isa.bv 1 1) = y.getLsbD (8 * n + 7) := by
    rw [IsaEq.eq_bits, Bool.eq_iff_iff, decide_eq_true_iff, Sliceable.slice_mk, Sliceable.slice_mk, h8]
    exact hcond
  simp only [hmsb, hn16]
  by_cases hb : y.getLsbD (8 * n + 7) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hc'.trans hb)), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hc']; exact hb)), ite_eq_right_of_eq_false _ _ (eq_false hb)]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [Sliceable.slice_mk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.lane,
      BitVec.getLsbD_extractLsb', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hj, Isa.Unsigned, hlog, h8]
    have e8 : Int.toNat 8 = 8 := rfl
    have e0 : Int.toNat 0 = 0 := rfl
    simp only [e8, e0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hj, decide_true, Bool.true_and,
      Nat.reducePow]
    congr 1
    omega

/-- Kraken's `pshufb xmm, xmm`. -/
theorem interp_pshufb_rr [Labels] (d s : RegMm) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.pshufb (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm d)).shuffleBytes (st.zmms.get (.xmm s))), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `pshufb xmm, m128`: the address must be 16-byte aligned and the load must succeed. -/
theorem interp_pshufb_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.pshufb (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          ((st.zmms.get (.xmm d)).shuffleBytes (BitVec.ofInt 128 i)), p.upper⟩ := by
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

/-- The spec's `pshufb xmm, xmm`. -/
theorem PSHUFB_RR_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (Form.PSHUFB_XMMdq_XMMdq (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (((σ.zmm d.fin).setWidth 128).shuffleBytes ((σ.zmm s.fin).setWidth 128))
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
  simp only [step, Form.PSHUFB_XMMdq_XMMdq, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, Instr_SHUFB_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `pshufb xmm, xmm`: `66 0F 38 00 /r`. -/
theorem encode_pshufb_rr (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (.pshufb (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = .PSHUFB_XMMdq_XMMdq ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, psRows] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm
  refine ⟨hd, hs, rfl, ?_⟩
  simp (config := {decide := true}) <;> omega

/-- Kraken's `pshufb xmm, xmm` matches Intel's spec, for `xmm0` to `xmm15` (the registers the legacy
encoding reaches): both shuffle the destination's bytes by the source's and keep bits 128 and up of the
destination. -/
theorem pshufb_rr_matches (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (.pshufb (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB⟩ := encode_pshufb_rr d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : (s₀.zmms.get (.xmm d)).shuffleBytes (s₀.zmms.get (.xmm s)) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact PSHUFB_RR_run d s hd hs σ hinv _ e hrep0 hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_pshufb_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- What `encode` gives for `pshufb xmm, m128`: `66 0F 38 00 /r` with a memory operand. -/
theorem encode_pshufb_m {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx aw .W128 (.pshufb (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = .PSHUFB_XMMdq_MEMdq ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨hd, hform, hasz, -, hrest⟩ :=
    encode_sse_memA haw _ rfl _ (fun _ => rfl) .PSHUFB_XMMdq_MEMdq d m choice val e (fun _ => rfl) rfl he
  exact ⟨hd, hform, hasz, hrest⟩

/-- What `pshufb xmm, m128` does after the read. -/
def pshufbMemTail (d : RegMm) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_SHUFB_lanes 8 128 a v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `pshufb xmm, m128`, up to the memory read. -/
theorem PSHUFB_M_step (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.PSHUFB_XMMdq_MEMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (pshufbMemTail d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run r.2 := by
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
  simp only [step, Form.PSHUFB_XMMdq_MEMdq, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, pshufbMemTail]
  rfl

theorem pshufbMemTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (nip : BitVec 64) (x v : BitVec 128) :
    (pshufbMemTail d nip ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), xmmPost d (x.shuffleBytes v) σ nip) := by
  simp only [pshufbMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_SHUFB_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `pshufb xmm, m128` matches Intel's spec, for `xmm0` to `xmm15` and every memory operand in
scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem pshufb_m_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) : MatchesSDM (.avx aw .W128 (.pshufb (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hd, hform, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_pshufb_m haw d m choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he]
    first | (rw [hform]; rfl) | (rw [hf]; rfl) | (rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩ <;> rw [hf] <;> rfl)
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := PSHUFB_M_step d hd σ hinv p.lower.toBitVec e hrep0 md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (pshufbMemTail d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_pshufb_rm aw d m s₀ p dp hdp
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
    generalize hv : (s₀.zmms.get (.xmm d)).shuffleBytes (BitVec.ofInt 128 i) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (pshufbMemTail d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [pshufbMemTail_run d hd σ hinv _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem pshufb_rr_placeable (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (.pshufb (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 .PSHUFB_XMMdq_XMMdq [.reg d.num false false, .rmReg s.num false false]) fun _ => by
    simp [instr_eqns, psRows, hd, hs]

theorem pshufb_m_placeable (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (.pshufb (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 .PSHUFB_XMMdq_MEMdq [.reg d.num false false, .rmMem m]) fun _ => by
    simp [instr_eqns, psRows, hd]


/-- Every `pshufb` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem pshufb32_proved {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.pshufb dst src)) ∧ Placeable (.avx .W32 v (.pshufb dst src)) :=
  sse32_proved (fun dst src => .pshufb dst src) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => sse32_of_row _ m hs (fun _ => rfl) (d.num < 16) (row0 .PSHUFB_XMMdq_MEMdq [.reg d.num false false, .rmMem m])
      (fun _ => rfl) fun _ => pshufb_m_matches (.inl rfl) d m)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

end KrakenSDM.Spec
