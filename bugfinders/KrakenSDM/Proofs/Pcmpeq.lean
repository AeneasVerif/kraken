module

public import KrakenSDM.Proofs.Punpck
import all Kraken.Mem

open Kraken.X64

/-!
# SSE2 `pcmpeqb`, `pcmpeqw`, `pcmpeqd` and SSE4.1 `pcmpeqq`

Soundness and completeness of Kraken's `pcmpeq n xmm, xmm/m128` (`66 0F 74`/`75`/`76 /r`, and
`66 0F 38 29 /r` for quadwords), for `xmm0` to `xmm15`, from a register or any memory operand in
scope, at both address sizes.

The four forms share their spec code but for the lane width and, for `pcmpeqq`, a check that the
`66` prefix is present (`pcmpeqCond`, the same check as `punpckCond`): `pcmpeqRR`, `pcmpeqRM`, each
equal to the generated code by `rfl`. The spec's loop `Instr_PCMPEQ` is Kraken's `lanesBinOp` of
`pcmpeqLane`, all ones where the lanes are equal and zero elsewhere (`Instr_PCMPEQ_run_c`, for any
lane width and lane count, also used by the VEX forms). Both sides keep bits 128 and up of the
destination, and both fault on a memory operand that is not 16-byte aligned (the spec's
`Explicitly_Aligned` #GP, Kraken's `checkAlign`) or is unmapped. The spec checks no `CPUID` feature
for `pcmpeqq` (SSE4.1), as for the other SSE4.1 forms (GAPS.md, GAP-4).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's lane function of `pcmpeq` and `vpcmpeq`: all ones where the lanes are equal. -/
def pcmpeqLane (c : Nat) (x y : BitVec c) : BitVec c := if x == y then BitVec.allOnes c else 0

/-- The spec's lane result of `PCMPEQ` is `pcmpeqLane`. -/
theorem pcmpeq_bits (c : Nat) (a b : BitVec c) :
    (if IsaEq.eq (⟨c, a⟩ : Bits) ⟨c, b⟩ = true then Isa.All_Ones c else Isa.Zero c) = ⟨c, pcmpeqLane c a b⟩ := by
  unfold pcmpeqLane
  by_cases h : a = b
  · subst h
    have ht : IsaEq.eq (⟨c, a⟩ : Bits) ⟨c, a⟩ = true := (decide_eq_true rfl : decide ((⟨c, a⟩ : Bits) = ⟨c, a⟩) = true)
    simp [ht, Isa.All_Ones]
  · have hf : IsaEq.eq (⟨c, a⟩ : Bits) ⟨c, b⟩ = false :=
      (decide_eq_false fun h' => h (by cases h'; rfl) : decide ((⟨c, a⟩ : Bits) = ⟨c, b⟩) = false)
    simp [hf, h, Isa.Zero]

/-- The spec's `PCMPEQ` loop is Kraken's `lanesBinOp` of `pcmpeqLane`, for any lane width `c` and
lane count `k`. -/
theorem Instr_PCMPEQ_run_c (σ : St) (c k : Nat) (hc : 0 < c) (x y : BitVec (k * c)) :
    (Instr_PCMPEQ (c : Int) ((k * c : Nat) : Int) ⟨k * c, x⟩ ⟨k * c, y⟩).run σ =
      .ok (⟨k * c, BitVec.lanesBinOp c (pcmpeqLane c) x y⟩, σ) := by
  have hk : Isa.div ((k * c : Nat) : Int) (c : Int) = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel _ (by omega)]
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * c : Nat) : Int) = ⟨k * c, 0#(k * c)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_PCMPEQ, run_bind, hk, run_lift_ok, Outcome.bind, hr, hz]
  simp only [forIn_pure_yield_M, run_pure, Outcome.bind]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * c) c hc c rfl
    (fun i => if IsaEq.eq (Sliceable.slice (⟨k * c, x⟩ : Bits) (i * c) c) (Sliceable.slice (⟨k * c, y⟩ : Bits) (i * c) c)
      then Isa.All_Ones c else Isa.Zero c) k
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
  rw [hs x, hs y, pcmpeq_bits]
  simp

/-- Kraken's `pcmpeq n` result on 128 bits, as its semantics write it. -/
def pcmpeqV (n : Width) (x y : BitVec 128) : BitVec 128 :=
  BitVec.packedBinOp (simdW := .W128) n.toLaneWidth (fun a b => if a == b then BitVec.allOnes _ else 0) x y
    (by cases n <;> decide)

theorem pcmpeqLanes_run (n : Width) (σ : St) (x y : BitVec 128) :
    (Instr_PCMPEQ (n.bits : Int) 128 ⟨128, x⟩ ⟨128, y⟩).run σ = .ok (⟨128, pcmpeqV n x y⟩, σ) := by
  rw [pcmpeqV, packedBinOp_eq_lanesBinOp]
  cases n
  · exact Instr_PCMPEQ_run_c σ 8 16 (by decide) x y
  · exact Instr_PCMPEQ_run_c σ 16 8 (by decide) x y
  · exact Instr_PCMPEQ_run_c σ 32 4 (by decide) x y
  · exact Instr_PCMPEQ_run_c σ 64 2 (by decide) x y

/-- Kraken's `pcmpeq n`. -/
abbrev pcmpeqK (n : Width) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) : AvxOperation v := .pcmpeq n dst src

/-- The forms of `pcmpeq n` (`pcmpeqRows`), on registers and from memory. -/
def pcmpeqForm : Width → Bool → FormName
  | .W8, false => .PCMPEQB_XMMdq_XMMdq | .W8, true => .PCMPEQB_XMMdq_MEMdq
  | .W16, false => .PCMPEQW_XMMdq_XMMdq | .W16, true => .PCMPEQW_XMMdq_MEMdq
  | .W32, false => .PCMPEQD_XMMdq_XMMdq | .W32, true => .PCMPEQD_XMMdq_MEMdq
  | .W64, false => .PCMPEQQ_XMMdq_XMMdq | .W64, true => .PCMPEQQ_XMMdq_MEMdq

theorem pcmpeqRows_eq (n : Width) : pcmpeqRows n = psRows (pcmpeqForm n false) (pcmpeqForm n true) := by
  cases n <;> rfl

/-- What the encoder needs of the forms of `pcmpeq`: no `/digit`, a mandatory `66`. -/
theorem pcmpeqForm_ok (n : Width) (mem : Bool) :
    (pcmpeqForm n mem).digits = [] ∧ (pcmpeqForm n mem).encoding.mandatoryPrefix = some 0x66 := by
  cases n <;> cases mem <;> exact ⟨rfl, rfl⟩

/-- The prefix check of the forms of `pcmpeq n`: no `F2`/`F3`, and for `pcmpeqq` a `66`. -/
abbrev pcmpeqCond (n : Width) (context : Instruction_Context) : Bool := punpckCond n context

theorem pcmpeqCond_ok (n : Width) (c : Instruction_Context) (hrep : c.rep_prefix = 0)
    (hosz : c.osz_prefix_present = true) : pcmpeqCond n c = true := punpckCond_ok n c hrep hosz

/-- The register forms of `pcmpeq n`. -/
def pcmpeqRR (n : Width) (d : Decode) : M Unit := do
  let ip := d.ip
  let context := d.context
  let mod := d.mod
  let reg := d.reg
  let rm := d.rm
  let register_size := (128 : Int)
  let element_size := ((n.bits : Nat) : Int)
  let src1 := (← Read_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) register_size)
  let src2 := (← Read_XMM (Calculate_RM mod rm context) register_size)
  if (Logic.not (pcmpeqCond n context)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix context) then Isa.raise 6
  if (← cond_REP_Not0 context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 context) then Isa.raise 6
  if (← cond_CR0_EM_1 context) then Isa.raise 6
  if (← cond_CR0_TS_1 context) then Isa.raise 7
  Next_IP_write ip
  let result := (← Instr_PCMPEQ element_size register_size src1 src2)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

/-- The memory forms of `pcmpeq n`. -/
def pcmpeqRM (n : Width) (d : Decode) : M Unit := do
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
  if (Logic.not (pcmpeqCond n context)) then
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
  let result := (← Instr_PCMPEQ element_size register_size src1 src2)
  Write_XMM ((context.rex_r4 ++ context.rex_r3) ++ reg) result (Logic.or context.vex_prefix_present context.evex_prefix_present)

theorem pcmpeqForm_run_rr (n : Width) (d : Decode) :
    FormName.run (pcmpeqForm n false) d = pcmpeqRR n d := by
  cases n <;> rfl

theorem pcmpeqForm_run_rm (n : Width) (d : Decode) :
    FormName.run (pcmpeqForm n true) d = pcmpeqRM n d := by
  cases n <;> rfl

/-! ## Kraken's side -/

/-- Kraken's `pcmpeq n xmm, xmm`. -/
theorem interp_pcmpeq_rr [Labels] (n : Width) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (pcmpeqK n (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        (pcmpeqV n (st.zmms.get (.xmm d)) (st.zmms.get (.xmm s))), p.upper⟩ :=
  Iff.rfl

/-- Kraken's `pcmpeq n xmm, m128`: the address must be 16-byte aligned and the
load must succeed. -/
theorem interp_pcmpeq_rm [Labels] (n : Width) (aw : Width) (d : RegMm) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (pcmpeqK n (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          (pcmpeqV n (st.zmms.get (.xmm d)) (BitVec.ofInt 128 i)), p.upper⟩ := by
  · simp only [pcmpeqK, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, isAligned]
    by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
    · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false, true_and]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
      | none => simp [Kraken.Effects.All]
      | some i => exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
    · simp_all [Kraken.Effects.All]

/-! ## The spec's side -/

/-- The spec's `pcmpeq n xmm, xmm`. -/
theorem PCMPEQ_RR_run (n : Width) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St)
    (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = true)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (FormName.run (pcmpeqForm n false) (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (pcmpeqV n ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128))
        σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : Calculate_RM (e.decode pc σ.ds).mod (e.decode pc σ.ds).rm (e.decode pc σ.ds).context = xidx s.num := by
    simp only [Enc.decode, hrm, Option.getD_some]
    exact Calculate_RM_reg _ s.num hs (by simp only [Enc.context, hB]) rfl rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hc := pcmpeqCond_ok n (e.decode pc σ.ds).context hrep hosz
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  rw [pcmpeqForm_run_rr]
  simp only [step, pcmpeqRR, hdr, hsr, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hc, hrep,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, pcmpeqLanes_run, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `pcmpeq n xmm, m128` do after the read. -/
def pcmpeqMemTail (n : Width) (d : RegMm) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PCMPEQ ((n.bits : Nat) : Int) 128 a v
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `pcmpeq n xmm, m128`, up to the memory read. -/
theorem PCMPEQ_M_step (n : Width) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = true) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (FormName.run (pcmpeqForm n true) (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (pcmpeqMemTail n d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ r.1).run r.2 := by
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
  have hc := pcmpeqCond_ok n (e.decodeA pc σ.ds).context hrep hosz
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  rw [pcmpeqForm_run_rm]
  simp only [step, pcmpeqRM, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, hc, hrep,
    Logic.not_bool, Bool.not_true, Bool.false_eq_true, ite_false, cond_REP_Not0, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, pcmpeqMemTail]
  rfl

theorem pcmpeqMemTail_run (n : Width) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (x v : BitVec 128) :
    (pcmpeqMemTail n d nip ⟨128, x⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), xmmPost d (pcmpeqV n x v) σ nip) := by
  simp only [pcmpeqMemTail, run_bind, Outcome.bind, run_Next_IP_write, pcmpeqLanes_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-! ## The encoder -/

theorem pcmpeq_rows (n : Width) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) (val : Val) :
    rows (.avx .W64 v (pcmpeqK n dst src)) val = pcmpeqRows n v dst src := by
  rfl

/-- What `encode` gives for `pcmpeq n xmm, xmm`: `66 0F op /r`. -/
theorem encode_pcmpeq_rr (n : Width) (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (pcmpeqK n (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = pcmpeqForm n false ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.osz = true := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨hdig, hmp⟩ := pcmpeqForm_ok n false
  rw [pcmpeq_rows] at hr
  simp only [pcmpeqRows_eq, psRows] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  simp [Row.encode, row0, formRow, hdig, hmp, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm
  refine ⟨hd, hs, rfl, ?_⟩
  simp (config := {decide := true}) <;> omega

/-- What `encode` gives for `pcmpeq n xmm, m128`, at address size `aw`. -/
theorem encode_pcmpeq_m (n : Width) {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx aw .W128 (pcmpeqK n (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = pcmpeqForm n true ∧ e.fields.asz = (aw == .W32) ∧ e.fields.osz = true ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨hdig, hmp⟩ := pcmpeqForm_ok n true
  have hv : (pcmpeqK n (.avx (.xmm d)) (.mem m)).vex = false := by rfl
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw _ hv (some m) val (by rfl) r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [pcmpeq_rows] at hr₀
  simp only [pcmpeqRows_eq, psRows] at hr₀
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

/-- Kraken's `pcmpeq n xmm, xmm` matches Intel's spec, for `xmm0` to `xmm15`:
both compare the lanes of the destination and the source for equality and keep bits 128 and up
of the destination. -/
theorem pcmpeq_rr_matches (n : Width) (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (pcmpeqK n (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by rfl)
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB, hosz⟩ := encode_pcmpeq_rr n d s choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by rfl), hf, (pcmpeqForm_ok n false).2]; rfl
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : pcmpeqV n (s₀.zmms.get (.xmm d)) (s₀.zmms.get (.xmm s)) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact PCMPEQ_RR_run n d s hd hs σ hinv _ e hrep0 hosz hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_pcmpeq_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- Kraken's `pcmpeq n xmm, m128` matches Intel's spec, for `xmm0` to `xmm15`
and every memory operand in scope: both fault (#GP) when the address is not 16-byte aligned, and when
it is unmapped. -/
theorem pcmpeq_m_matches (n : Width) {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (pcmpeqK n (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultA _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by rfl)
  obtain ⟨hd, hform, hasz, hosz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_pcmpeq_m n haw d m choice _ e he
  have hrep0 : e.fields.rep = none := by
    rw [encode_rep he (by rfl), hform, (pcmpeqForm_ok n true).2]; rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := PCMPEQ_M_step n d hd σ hinv p.lower.toBitVec e hrep0 hosz md rm hrm hR haw hasz
    _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (pcmpeqMemTail n d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_pcmpeq_rm n aw d m s₀ p dp hdp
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
    generalize hv : pcmpeqV n (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (pcmpeqMemTail n d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [pcmpeqMemTail_run n d hd σ hinv _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem pcmpeq_rr_placeable (n : Width) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (pcmpeqK n (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 (pcmpeqForm n false) [.reg d.num false false, .rmReg s.num false false])
    fun val => by rw [pcmpeq_rows]; simp [pcmpeqRows_eq, psRows, hd, hs]

theorem pcmpeq_m_placeable (n : Width) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (pcmpeqK n (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 (pcmpeqForm n true) [.reg d.num false false, .rmMem m])
    fun val => by rw [pcmpeq_rows]; simp [pcmpeqRows_eq, psRows, hd]

/-- Every `xmmShape` of `pcmpeq n` at a 64-bit address size. -/
theorem pcmpeq_proved (n : Width) (dst : AvxDst .W128) (src : AvxRegOrMem .W128)
    (h : xmmShape dst src = true) :
    MatchesSDM (.avx .W64 .W128 (pcmpeqK n dst src)) ∧ Placeable (.avx .W64 .W128 (pcmpeqK n dst src)) := by
  rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [xmmShape, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact ⟨pcmpeq_rr_matches n d s, pcmpeq_rr_placeable n d s h.1 h.2⟩
  · exact ⟨pcmpeq_m_matches n (.inr rfl) d ms, pcmpeq_m_placeable n d h.1 ms⟩

/-- Every `pcmpeq n` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem pcmpeq32_proved (n : Width) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (pcmpeqK n dst src)) ∧ Placeable (.avx .W32 v (pcmpeqK n dst src)) :=
  sse32_proved (fun dst src => pcmpeqK n dst src) (fun _ _ _ => by rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | (cases n <;> rfl))
    (fun d m hs => sse32_of_row _ m hs (fun _ => by rfl) (d.num < 16)
      (row0 (pcmpeqForm n true) [.reg d.num false false, .rmMem m])
      (fun val => by rw [pcmpeq_rows, pcmpeqRows_eq]; rfl) fun _ => pcmpeq_m_matches n (.inl rfl) d m)
    (fun m _ _ => avx32_no_rows _ (some m) (fun _ => by rfl) fun val => by rw [pcmpeq_rows, pcmpeqRows_eq]; rfl)
    dst src

end KrakenSDM.Spec
