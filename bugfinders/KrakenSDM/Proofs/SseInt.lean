module

public import KrakenSDM.Proofs.Vpaddd
import all Kraken.Mem

open Kraken.X64

/-!
# `paddb`, `paddw`, `paddq`, `pand`, `pandn`, `por` and `pxor`

Soundness and completeness of Kraken's SSE2 `padd` at byte, word and qword lanes
(`66 0F FC`/`FD`/`D4 /r`) and its bitwise operations `pand`, `pandn`, `por`, `pxor`
(`66 0F DB`/`DF`/`EB`/`EF /r`), for `xmm0` to `xmm15` (the registers the legacy encoding reaches), from
a register or any memory operand in scope, at both address sizes. (`paddd` is `Proofs/Sse.lean`.)

The forms differ only in the spec function computing the result (`SseInt`): `Instr_PADD` with
the lane width, which is Kraken's `lanesBinOp` (`Instr_PADD_run_c`), or `Instr_PAND`, `Instr_PANDN`,
`Instr_POR`, `Instr_PXOR`, Kraken's `&&&`, `~~~a &&& b` (the destination is the complemented operand
on both sides), `|||` and `^^^`. Both sides keep bits 128 and up of the destination (`xmm_rel`); from
memory both require the operand 16-byte aligned (the spec's read is `Explicitly_Aligned`, Kraken's
`checkAlign`) and fault on an unmapped one.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The spec's `PADD` loop is Kraken's `lanesBinOp`, for any lane width `c` and lane count `k`. -/
theorem Instr_PADD_run_c (σ : St) (c k : Nat) (hc : 0 < c) (x y : BitVec (k * c)) :
    (Instr_PADD (c : Int) ((k * c : Nat) : Int) ⟨k * c, x⟩ ⟨k * c, y⟩).run σ =
      .ok (⟨k * c, BitVec.lanesBinOp c (· + ·) x y⟩, σ) := by
  have hk : Isa.div ((k * c : Nat) : Int) (c : Int) = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel _ (by omega)]
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * c : Nat) : Int) = ⟨k * c, 0#(k * c)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_PADD, run_bind, hk, run_lift_ok, Outcome.bind, hr, hz]
  simp only [forIn_pure_yield_M, run_pure, Outcome.bind]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * c) c hc c rfl
    (fun i => Sliceable.slice (⟨k * c, x⟩ : Bits) (i * c) c + Sliceable.slice (⟨k * c, y⟩ : Bits) (i * c) c) k
  have hs : ∀ (z : BitVec (k * c)) (q : Nat),
      Sliceable.slice (⟨k * c, z⟩ : Bits) ((q : Int) * c) c = ⟨c, z.extractLsb' (c * q) c⟩ := by
    intro z q
    rw [Sliceable.slice_mk, show ((q : Int) * c).toNat = c * q by
      rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]]
    simp only [Int.toNat_natCast]
    congr 1
    ext i hi; simp [Nat.add_comm]
  rw [hv]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, getLsbD_packedBinOp c hc _ k _ (Nat.mul_comm _ _)]
  simp only [hj, decide_true, Bool.true_and, show j < c * k by rw [Nat.mul_comm]; exact hj]
  rw [hs x, hs y, Bits.add_mk]
  simp only [BitVec.setWidth_eq]

/-- The register forms of the SSE2 integer operations, over the spec function computing the result. -/
def sseIntRR (instr : Bits → Bits → M Bits) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) (128 : Int))
  let src2 := (← Read_XMM (Calculate_RM mod rm context) (128 : Int))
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
  let result := (← instr src1 src2)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- The memory forms, likewise. -/
def sseIntRM (instr : Bits → Bits → M Bits) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let address_size := d.address_size
  let disp8n := (1 : Int)
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address address_size context mod rm disp8n ip)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) (128 : Int))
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
  let src2 := (← Logical_Mem_Read segment effective_address (128 : Int) (alignment_type := Memory_Alignment_Type.Explicitly_Aligned))
  Next_IP_write next_ip0
  let result := (← instr src1 src2)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- An SSE2 integer operation: Kraken's constructor and its result on (destination, source), with
the spec's function computing it and the register and memory forms. -/
inductive SseInt : (AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) → (BitVec 128 → BitVec 128 → BitVec 128) →
    (Bits → Bits → M Bits) → FormName → FormName → Prop
  | paddb : SseInt (.padd .W8) (BitVec.lanesBinOp 8 (· + ·)) (Instr_PADD 8 128) .PADDB_XMMdq_XMMdq .PADDB_XMMdq_MEMdq
  | paddw : SseInt (.padd .W16) (BitVec.lanesBinOp 16 (· + ·)) (Instr_PADD 16 128) .PADDW_XMMdq_XMMdq .PADDW_XMMdq_MEMdq
  | paddq : SseInt (.padd .W64) (BitVec.lanesBinOp 64 (· + ·)) (Instr_PADD 64 128) .PADDQ_XMMdq_XMMdq .PADDQ_XMMdq_MEMdq
  | pand : SseInt .pand (fun a b => a &&& b) (fun a b => pure (Instr_PAND 128 a b)) .PAND_XMMdq_XMMdq .PAND_XMMdq_MEMdq
  | pandn : SseInt .pandn (fun a b => ~~~a &&& b) (fun a b => pure (Instr_PANDN 128 a b)) .PANDN_XMMdq_XMMdq
      .PANDN_XMMdq_MEMdq
  | por : SseInt .por (fun a b => a ||| b) (fun a b => pure (Instr_POR 128 a b)) .POR_XMMdq_XMMdq .POR_XMMdq_MEMdq
  | pxor : SseInt .pxor (fun a b => a ^^^ b) (fun a b => pure (Instr_PXOR 128 a b)) .PXOR_XMMdq_XMMdq .PXOR_XMMdq_MEMdq

section
variable {k : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128} {f : BitVec 128 → BitVec 128 → BitVec 128}
  {instr : Bits → Bits → M Bits} {rr rm : FormName}

theorem SseInt.run_rr (h : SseInt k f instr rr rm) : rr.run = sseIntRR instr := by cases h <;> rfl
theorem SseInt.run_rm (h : SseInt k f instr rr rm) : rm.run = sseIntRM instr := by cases h <;> rfl

/-- The spec's function gives Kraken's result. -/
theorem SseInt.instr_run (h : SseInt k f instr rr rm) (σ : St) (x y : BitVec 128) :
    (instr ⟨128, x⟩ ⟨128, y⟩).run σ = .ok (⟨128, f x y⟩, σ) := by
  cases h
  · exact Instr_PADD_run_c σ 8 16 (by decide) x y
  · exact Instr_PADD_run_c σ 16 8 (by decide) x y
  · exact Instr_PADD_run_c σ 64 2 (by decide) x y
  all_goals rfl

theorem SseInt.vex (h : SseInt k f instr rr rm) (d : AvxDst .W128) (s : AvxRegOrMem .W128) : (k d s).vex = false := by
  cases h <;> rfl

theorem SseInt.rows (h : SseInt k f instr rr rm) (d : AvxDst .W128) (s : AvxRegOrMem .W128) (val : Val) :
    KrakenSDM.Spec.rows (.avx .W64 .W128 (k d s)) val = psRows rr rm .W128 d s := by
  cases h <;> rfl

theorem SseInt.rows32 (h : SseInt k f instr rr rm) (d : AvxDst .W128) (s : AvxRegOrMem .W128) (val : Val) :
    KrakenSDM.Spec.rows (.avx .W32 .W128 (k d s)) val =
      KrakenSDM.Spec.rows32 (avxMem? d s) (KrakenSDM.Spec.rows (.avx .W64 .W128 (k d s)) val) := by
  cases h <;> rfl

/-- Kraken's operation on registers. -/
theorem interp_sseInt_rr [Labels] (h : SseInt k f instr rr rm) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d) (f (st.zmms.get (.xmm d)) (st.zmms.get (.xmm s))), p.upper⟩ := by
  cases h <;> (try simp only [lanesBinOp_eq_packedBinOp128 .W8, lanesBinOp_eq_packedBinOp128 .W16,
      lanesBinOp_eq_packedBinOp128 .W64]) <;> exact Iff.rfl

/-- Kraken's operation from memory: the address must be 16-byte aligned and the load must succeed. -/
theorem interp_sseInt_rm [Labels] (aw : Width) (h : SseInt k f instr rr rm) (d : RegMm) (m : AddrExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (k (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d) (f (st.zmms.get (.xmm d)) (BitVec.ofInt 128 i)), p.upper⟩ := by
  cases h
  all_goals
    try simp only [lanesBinOp_eq_packedBinOp128 .W8, lanesBinOp_eq_packedBinOp128 .W16,
        lanesBinOp_eq_packedBinOp128 .W64]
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

/-- What `encode` gives on registers: `66 0F op /r`. -/
theorem encode_sseInt_rr (h : SseInt k f instr rr rm) (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = rr ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [h.rows] at hr
  cases h
  all_goals
    simp only [psRows] at hr
    by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
      simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hr
    subst hr
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    refine ⟨hd, hs, rfl, ?_⟩
    first | simp (config := {decide := true}) | (simp (config := {decide := true}) <;> omega)

/-- What `encode` gives from memory. -/
theorem encode_sseInt_m {aw : Width} (haw : AddrW aw) (h : SseInt k f instr rr rm) (d : RegMm) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.avx aw .W128 (k (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = rm ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md r b x tail, memFields val wide m = some (md, r, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, r) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  cases h <;>
  · obtain ⟨hd, hform, hasz, -, hrest⟩ :=
      encode_sse_memA haw _ rfl _ (fun _ => rfl) _ d m choice val e (fun _ => rfl) rfl he
    exact ⟨hd, hform, hasz, hrest⟩

/-- The rep prefix of the encoding is none: the forms' `66` is a mandatory operand-size prefix. -/
theorem SseInt.rep_rr (h : SseInt k f instr rr rm) : RepPrefix.ofMandatory rr.encoding.mandatoryPrefix = none := by
  cases h <;> rfl

theorem SseInt.rep_rm (h : SseInt k f instr rr rm) : RepPrefix.ofMandatory rm.encoding.mandatoryPrefix = none := by
  cases h <;> rfl

/-- The spec's register form. -/
theorem sseIntRR_run (h : SseInt k f instr rr rm) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St)
    (hinv : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (sseIntRR instr (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (f ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128))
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
  have hτ := Inv_resetStep σ hinv
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  simp only [step, sseIntRR, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, h.instr_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv σ _ hinv) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's operation on registers matches Intel's spec, for `xmm0` to `xmm15`. -/
theorem sseInt_rr_matches (h : SseInt k f instr rr rm) (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) := by
  have hl : ∀ d s, (Instr.avx .W64 .W128 (k d s)).legacy = true := fun d s => by
    simp only [Instr.legacy, h.vex d s, Bool.not_false]
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩)
    (by simp only [Instr.addr64, h.vex (.avx (.xmm d)) (.avx (.xmm s)), Bool.not_false])
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB⟩ := encode_sseInt_rr h d s choice _ e he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he (hl _ _), hf, h.rep_rr]
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : f (s₀.zmms.get (.xmm d)) (s₀.zmms.get (.xmm s)) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, h.run_rr, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact sseIntRR_run h d s hd hs σ hinv _ e hrep0 hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_sseInt_rr h, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- What the memory forms do after the read. -/
def sseIntMemTail (instr : Bits → Bits → M Bits) (d : RegMm) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← instr a v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's memory form, up to the memory read. -/
theorem sseIntRM_step (instr : Bits → Bits → M Bits) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ)
    (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8) {aw : Width}
    (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (sseIntRM instr (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (sseIntMemTail instr d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run r.2 := by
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
  simp only [step, sseIntRM, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hrep, IsaEq.eq_decide, decide_true,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, sseIntMemTail]
  rfl

theorem sseIntMemTail_run (h : SseInt k f instr rr rm) (d : RegMm) (hd : d.num < 16) (σ : St) (hinv : Inv σ)
    (nip : BitVec 64) (x v : BitVec 128) :
    (sseIntMemTail instr d nip ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) = .ok ((), xmmPost d (f x v) σ nip) := by
  simp only [sseIntMemTail, run_bind, Outcome.bind, run_Next_IP_write, h.instr_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_run _ (popStart_inv σ _ hinv) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's operation from memory matches Intel's spec, for `xmm0` to `xmm15` and every memory operand
in scope: both fault (#GP) when the address is not 16-byte aligned, and when it is unmapped. -/
theorem sseInt_m_matches {aw : Width} (haw : AddrW aw) (h : SseInt k f instr rr rm) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (k (.avx (.xmm d)) (.mem m))) := by
  have hl : (Instr.avx aw .W128 (k (.avx (.xmm d)) (.mem m))).legacy = true := by
    simp only [Instr.legacy, h.vex (.avx (.xmm d)) (.mem m), Bool.not_false]
  refine matches_of_faultA _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) hl
  obtain ⟨hd, hform, hasz, wide, md, rm', b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sseInt_m haw h d m choice _ e he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he hl, hform, h.rep_rm]
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm' b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := sseIntRM_step instr d hd σ hinv p.lower.toBitVec e hrep0 md rm' hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (sseIntMemTail instr d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform, h.run_rm]; exact hstep
  have hK := interp_sseInt_rm aw h d m s₀ p dp hdp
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
    generalize hv : f (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (sseIntMemTail instr d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [sseIntMemTail_run h d hd σ hinv _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem sseInt_rr_placeable (h : SseInt k f instr rr rm) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (k (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 rr [.reg d.num false false, .rmReg s.num false false]) fun _ => by
    rw [h.rows]; simp [psRows, hd, hs]

theorem sseInt_m_placeable (h : SseInt k f instr rr rm) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (k (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 rm [.reg d.num false false, .rmMem m]) fun _ => by
    rw [h.rows]; simp [psRows, hd]

/-- Every shape at a 32-bit address size: from a memory operand in scope there (`AddrExpr.inScope32`)
into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem sseInt32_of (K : ∀ {v : AvxWidth}, AvxDst v → AvxRegOrMem v → AvxOperation v)
    (h : SseInt (fun d s => K d s) f instr rr rm)
    (h32 : ∀ {v} (dst : AvxDst v) (src : AvxRegOrMem v) val,
      KrakenSDM.Spec.rows (.avx .W32 v (K dst src)) val =
        KrakenSDM.Spec.rows32 (avxMem? dst src) (KrakenSDM.Spec.rows (.avx .W64 v (K dst src)) val))
    (hwide : ∀ {v} (dst : AvxDst v) (src : AvxRegOrMem v) val, v ≠ .W128 →
      KrakenSDM.Spec.rows (.avx .W64 v (K dst src)) val = [])
    {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (K dst src)) ∧ Placeable (.avx .W32 v (K dst src)) :=
  sse32_proved K h32 hwide
    (fun d m hs => sse32_of_row _ m hs (fun _ => h32 _ _ _) (d.num < 16) (row0 rm [.reg d.num false false, .rmMem m])
      (fun val => by rw [h.rows]; rfl)
      fun _ => sseInt_m_matches (.inl rfl) h d m)
    (fun m s _ => avx32_no_rows _ _ (fun _ => h32 _ _ _) fun val => by
      rw [h.rows]; rfl)
    dst src

end

end KrakenSDM.Spec
