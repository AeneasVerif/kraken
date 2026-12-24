module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.Vshufps

open Kraken.X64

/-!
# `vperm2i128`

Kraken's AVX2 `vperm2i128 dst, src1, src2, imm8` against the spec's VEX forms
(`VEX.256.66.0F3A.W0 46 /r ib`, `VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb` and `..._MEMqq_IMMb`) for `ymm0` to
`ymm15`: `src1` in `VEX.vvvv`, `src2` a register or any 256-bit memory operand in scope, at 64- and
32-bit address size. The spec's `PERM2x128` loop picks each 128-bit half of the result from
`src2 ++ src1` by two bits of the immediate, or zeroes it by a third, which is Kraken's
`permute2Halves` (`Instr_PERM2x128_run`). Both clear the destination above bit 255; neither checks
alignment, and both fault on an unmapped memory operand.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The half of `vperm2i128`'s result that four bits `ctl` of the immediate pick. -/
def pick2 (x y : BitVec 256) (ctl : BitVec 4) : BitVec 128 :=
  if ctl.getLsbD 3 then 0#128
  else match (ctl.extractLsb' 0 2).toNat with
    | 0 => x.lane 128 0 | 1 => x.lane 128 1 | 2 => y.lane 128 0 | _ => y.lane 128 1

theorem permute2Halves_pick2 (x y : BitVec 256) (imm : BitVec 8) :
    x.permute2Halves y imm = .ofBitVec128x2 (pick2 x y (imm.extractLsb' 0 4), pick2 x y (imm.extractLsb' 4 4)) := rfl

/-- Half `i` of the result, as the spec's loop computes it. -/
def p2r (x y : BitVec 256) (imm : BitVec 8) (i : Int) : Bits :=
  if IsaEq.eq (Sliceable.slice (⟨8, imm⟩ : Bits) (i * 4 + 3) 1) (Isa.bv 1 1) = true then Isa.Zero 128
  else Sliceable.slice ((⟨256, y⟩ : Bits) ++ ⟨256, x⟩) (Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) (i * 4) 2) * 128) 128

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : M (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem slice_yx (x y : BitVec 256) (k : Nat) (hk : k < 4) :
    Sliceable.slice ((⟨256, y⟩ : Bits) ++ ⟨256, x⟩) ((k : Int) * 128) 128 =
      ⟨128, match k with | 0 => x.lane 128 0 | 1 => x.lane 128 1 | 2 => y.lane 128 0 | _ => y.lane 128 1⟩ := by
  rw [Bits.append_mk, Sliceable.slice_mk, show ((k : Int) * 128).toNat = 128 * k by omega]
  congr 1
  obtain _|_|_|_|k := k
  all_goals first | omega | skip
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp only [BitVec.lane, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
]
    have ht' : t < 128 := ht
    simp [ht', show t < 256 by omega, show 128 + t < 256 by omega, show ¬ 384 + t < 256 by omega,
      show 384 + t - 256 = 128 + t by omega]

theorem p2r_eq (x y : BitVec 256) (imm : BitVec 8) (q : Nat) (hq : q < 2) :
    p2r x y imm (q : Int) = ⟨128, pick2 x y (imm.extractLsb' (4 * q) 4)⟩ := by
  have hc : IsaEq.eq (Sliceable.slice (⟨8, imm⟩ : Bits) ((q : Int) * 4 + 3) 1) (Isa.bv 1 1) = imm.getLsbD (4 * q + 3) := by
    rw [IsaEq.eq_bits, Sliceable.slice_mk, show ((q : Int) * 4 + 3).toNat = 4 * q + 3 by omega]
    have hv : BitVec.setWidth 1 (imm >>> (4 * q + 3)) = BitVec.ofBool (imm.getLsbD (4 * q + 3)) := by
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      obtain rfl : t = 0 := by omega
      simp
    show decide ((⟨1, BitVec.setWidth 1 (imm >>> (4 * q + 3))⟩ : Bits) = ⟨1, BitVec.ofNat 1 1⟩) = _
    rw [hv]
    cases imm.getLsbD (4 * q + 3) <;> decide
  have hi : Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) ((q : Int) * 4) 2) =
      (((imm.extractLsb' (4 * q) 4).extractLsb' 0 2).toNat : Int) := by
    rw [Sliceable.slice_mk, show ((q : Int) * 4).toNat = 4 * q by omega]
    simp only [Isa.Unsigned]
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
  simp only [p2r, hc, hi, pick2, BitVec.getLsbD_extractLsb']
  by_cases hb : imm.getLsbD (4 * q + 3) = true
  · simp only [hb, ite_true]; rfl
  · generalize hk : (BitVec.extractLsb' 0 2 (BitVec.extractLsb' (4 * q) 4 imm)).toNat = k
    have hk4 : k < 4 := hk ▸ BitVec.isLt _
    simp only [hb, ite_false, Bool.false_eq_true, slice_yx x y k hk4]
    obtain _|_|_|_|k := k <;> first | rfl | omega

theorem Instr_PERM2x128_run (σ : St) (x y : BitVec 256) (imm : BitVec 8) :
    (Instr_PERM2x128 128 256 ⟨256, x⟩ ⟨256, y⟩ ⟨8, imm⟩).run σ =
      .ok (⟨256, x.permute2Halves y imm⟩, σ) := by
  have hd : Isa.div (256 : Int) 128 = .ok 2 := rfl
  have hr : Isa.intRange 0 ((2 : Int) - 1) = (List.range 2).map (fun i : Nat => (0 : Int) + (i : Int)) := rfl
  have hz : Isa.Zero (256 : Int) = ⟨256, 0#256⟩ := rfl
  simp only [Instr_PERM2x128, run_bind, hd, run_lift_ok, Outcome.bind, hr, hz, ite_pure_yield,
    ← apply_ite (Isa.setSlice _ _ _)]
  have hf := forIn_pure_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i s => Isa.setSlice s (i * 128) 128 (p2r x y imm i)) (List.range 2) (⟨256, 0#256⟩ : Bits)
  simp only [p2r] at hf
  rw [hf]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold 256 128 (by decide) 128 rfl (p2r x y imm) 2
  simp only [p2r] at hv
  rw [hv]
  simp only [run_pure, Outcome.bind]
  congr 3
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [hb, permute2Halves_pick2, ofBitVec128x2_eq, BitVec.ofLaneFn, getLsbD_laneFold 256 128 (by decide)]
  have hq : j / 128 < 2 := by omega
  rw [p2r_eq x y imm _ hq]
  simp only [hj, decide_true, Bool.true_and]
  obtain h | h : j / 128 = 0 ∨ j / 128 = 1 := by omega
  · simp [h]
  · simp [h]

/-! ## The spec's forms -/

theorem perm2_check (c : Instruction_Context) (hLL : c.vex_LL = Isa.bv 2 1) (hpp : c.vex_pp = Isa.bv 2 1)
    (hw : c.rex_w = Isa.bv 1 0) :
    Logic.not (Logic.and (Logic.and (IsaEq.eq c.vex_LL (Isa.bv 2 0x1)) (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)))
      (IsaEq.eq c.rex_w (Isa.bv 1 0x0))) = false := by
  rw [hLL, hpp, hw]; decide

theorem perm2_w1 (c : Instruction_Context) (hw : c.rex_w = Isa.bv 1 0) (τ : St) :
    (cond_VEX_W_1 c).run τ = .ok (false, τ) := by
  simp only [cond_VEX_W_1]; rw [hw]; rfl

/-- The register form of `vperm2i128`. -/
def perm2RR (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW .W256 src1)
  let s2 := (← rdW .W256 src2)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x1)) (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) (IsaEq.eq d.context.rex_w (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_PERM2x128 128 256 s1 s2 imm8)
  wrW .W256 dst result true

theorem form_VPERM2I128_RR (d : Decode) : Form.VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb d =
    perm2RR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

theorem perm2RR_run (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num) (h2 : Calculate_RM dc.mod dc.rm dc.context = xidx b.num)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num)
    (hLL : dc.context.vex_LL = Isa.bv 2 1) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hw : dc.context.rex_w = Isa.bv 1 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (perm2RR ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth 256).permute2Halves ((σ.zmm b.fin).setWidth 256)
        x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, perm2RR, hip, hip1, h1, h2, hreg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run .W256 _ hτ a _ (xidx_unsigned_nat _ ha), rdW_run .W256 _ hτ b _ (xidx_unsigned_nat _ hb),
    Outcome.bind, hfetch, perm2_check _ hLL hpp hw]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, perm2_w1 _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show AvxWidth.bits .W256 = 256 from rfl, Instr_PERM2x128_run]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run .W256 _ (popStart_inv σ _ h) hv d _ (xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The memory form of `vperm2i128`. -/
def perm2Mem (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW .W256 src1)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (Logic.and (Logic.and (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x1)) (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) (IsaEq.eq d.context.rex_w (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (256 : Int))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_PERM2x128 128 256 s1 s2 imm8)
  wrW .W256 dst result true

theorem form_VPERM2I128_MEM (d : Decode) : Form.VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb d =
    perm2Mem ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What `vperm2i128` with a memory source does after the read of `v`. -/
def perm2MemTail (dst a imm : Bits) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PERM2x128 128 256 a v imm
  wrW .W256 dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vperm2i128` with a memory source, up to the memory read. -/
theorem perm2Mem_step (a : RegMm) (ha : a.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num)
    (hLL : dc.context.vex_LL = Isa.bv 2 1) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hw : dc.context.rex_w = Isa.bv 1 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (perm2Mem ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (256 : Int)).run (resetStep σ)).bind fun r =>
          (perm2MemTail ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
            ⟨256, (σ.zmm a.fin).setWidth 256⟩ ⟨8, x⟩ upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, perm2Mem, has, hmod, hrm, hip, h1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run .W256 _ hτ a _ (xidx_unsigned_nat _ ha), hfetch,
    perm2_check _ hLL hpp hw]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, perm2_w1 _ hw,
    Bool.false_eq_true, ite_false, Outcome.bind_assoc, perm2MemTail]
  rfl

theorem perm2MemTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hdst : dst = xidx d.num) (nip : BitVec 64) (x v : BitVec 256) (imm : BitVec 8) :
    (perm2MemTail dst ⟨256, x⟩ ⟨8, imm⟩ nip ⟨256, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.permute2Halves v imm).setWidth 512) σ nip) := by
  simp only [perm2MemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PERM2x128_run]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run .W256 _ (popStart_inv σ _ h) hv d dst (by rw [hdst]; exact xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-! ## Encodings -/

theorem perm2FormRR_ok : VexImmForm .VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb false := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem perm2FormM_ok : VexImmForm .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The rows of a register `vperm2i128` (ymm registers 0 to 15). -/
theorem rows_perm2_rr (d a b : RegMm) (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) (val : Val) :
    rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c)) val =
      match imm8Place val c with
      | some q => [vexRow .VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb a.num
          ([.reg d.num false false, .rmReg b.num false false] ++ [q])]
      | none => [] := by
  rw [show rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c)) val =
    vperm2i128Rows val (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c from rfl]
  simp only [vperm2i128Rows]
  cases imm8Place val c with
  | none => rfl
  | some q => simp only [h16, and_self, ↓reduceIte]; rfl

/-- The rows of `vperm2i128` with a memory source (ymm registers 0 to 15). -/
theorem rows_perm2_mem (d a : RegMm) (m : AddrExpr) (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16) (val : Val) :
    rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val =
      match imm8Place val c with
      | some q => [vexRow .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb a.num ([.reg d.num false false, .rmMem m] ++ [q])]
      | none => [] := by
  rw [show rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val =
    vperm2i128Rows val (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c from rfl]
  simp only [vperm2i128Rows]
  cases imm8Place val c with
  | none => rfl
  | some q => simp only [h16, and_self, ↓reduceIte]; rfl

/-- What `encode` gives for a register `vperm2i128`. -/
theorem encode_perm2_rr (d a b : RegMm) (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = .VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb ∧ VexLayout e ∧ e.vexF.vvvv = a.num ∧
      e.vexF.L = 1 ∧ e.vexF.pp = 1 ∧ e.fields.rexW = false ∧
      e.fields.modrm = some (3, d.num % 8, b.num % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_perm2_rr d a b c h16] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := perm2FormRR_ok
  obtain ⟨hd, ha, hb⟩ := h16
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok ha (by simp [Place.ok, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.cons_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp⟩
  simp (config := {decide := true}) [leBytes, Fields.vexBytes]

/-- What `encode` gives for `vperm2i128` with a memory source, at either address size. -/
theorem encode_perm2_memA {ad : Width} (had : AddrW ad) (d a : RegMm) (m : AddrExpr)
    (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb ∧ VexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧
      e.vexF.vvvv = a.num ∧ e.vexF.L = 1 ∧ e.vexF.pp = 1 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val).map
      (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val =
          rows32 (some m) (rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val).map
          (·.withAsz false) =
          rows (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) val := by
        rw [rows_perm2_mem d a m c h16]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  rw [rows_perm2_mem d a m c h16] at hr
  generalize (ad == .W32) = asz at hr ⊢
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  have hf := perm2FormM_ok
  obtain ⟨hd, ha⟩ := h16
  change ((vexRow .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb a.num [.reg d.num false false, .rmMem m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := vexRow_layoutA _ _ _ _ _ asz e hm hf.ok ha (by simp [Place.ok, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, Row.withAsz, vexRow, hf.digits, List.nil_append] at hm
  cases hmf : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, rfl, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, _, rfl,
      by simp, ?_⟩
    have ht := (memFields_tail val wide m md rm b x tail hmf).1
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp [leBytes] <;> omega

/-! ## Kraken's side -/

/-- Kraken's `vperm2i128` on registers. -/
theorem interp_perm2_rr [Labels] (d a b : RegMm) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c)) st p).All post ↔
      post ⟨st.setAvxReg (.ymm d) ((st.zmms.get (.ymm a)).permute2Halves (st.zmms.get (.ymm b)) (v.toBitVec.take 8)),
        p.upper⟩ := by
  rw [← hv]; exact Iff.rfl

/-- Kraken's `vperm2i128` with a memory source: the load must succeed. -/
theorem interp_perm2_mem [Labels] (ad : Width) (d a : RegMm) (m : AddrExpr) (c : ConstExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64}
    (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx ad .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) 32 = some i ∧
        post ⟨st.setAvxReg (.ymm d) ((st.zmms.get (.ymm a)).permute2Halves (BitVec.ofInt 256 i) (v.toBitVec.take 8)),
          p.upper⟩ := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) 32 with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-! ## Matching the spec -/

/-- Kraken's `vperm2i128` on registers matches Intel's spec, for ymm registers 0 to 15 and any constant
that fits a byte. -/
theorem perm2_rr_matches (d a b : RegMm) (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) :
    MatchesSDM (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c)) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_perm2_rr d a b c h16 choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hL, hP, hW, hrm, hR, hB, hdrop, h15, hle⟩ := encode_perm2_rr d a b c h16 choice _ e he
  obtain ⟨hd, ha, hb⟩ := h16
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := perm2RR_run d a b hd ha hb σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hb (by simp only [ctxV, hB]) rfl rfl)
    (by simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeV, ctxV, hL]) (by simp only [Enc.decodeV, ctxV, hP])
    (by simp only [Enc.decodeV, ctxV, hW]; rfl) rfl _ rfl _ hfe
  rw [imm8_take, ← hup] at hstep
  rw [show (σ.zmm a.fin).setWidth 256 = s₀.zmms.get (.ymm a) by rw [hrel.zmm]; exact zmms_get .W256 (.ymm a) _,
    show (σ.zmm b.fin).setWidth 256 = s₀.zmms.get (.ymm b) by rw [hrel.zmm]; exact zmms_get .W256 (.ymm b) _] at hstep
  generalize hw : (s₀.zmms.get (.ymm a)).permute2Halves (s₀.zmms.get (.ymm b)) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set .W256 (.ymm d) w s₀.zmms
  have hr := vex_rel (.ymm d) w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf]
    rw [FormName.run_VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb, form_VPERM2I128_RR]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_perm2_rr (hv := hval), hw] <;> exact Iff.rfl

/-- Kraken's `vperm2i128` with a memory source matches Intel's spec, for ymm registers 0 to 15, every
memory operand in scope and any constant that fits a byte: neither checks alignment, both fault when
the address is unmapped, and otherwise both pick the halves. -/
theorem perm2_mem_matchesA {ad : Width} (had : AddrW ad) (d a : RegMm) (m : AddrExpr)
    (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16) :
    MatchesSDM (.avx ad .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_perm2_memA had d a m c h16 choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hL, hP, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes,
    h15⟩ := encode_perm2_memA had d a m c h16 choice _ e he
  obtain ⟨hd, ha⟩ := h16
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := perm2Mem_step a ha σ hinv hv
    (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some]) (Enc.addressSize_eq e had hasz)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hL]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hP])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]; rfl) rfl _ _ _ _ rfl hEA hup.symm _ hfe
  rw [imm8_take, show (σ.zmm a.fin).setWidth 256 = s₀.zmms.get (.ymm a) by
    rw [hrel.zmm]; exact zmms_get .W256 (.ymm a) _] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, FormName.run_VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb, form_VPERM2I128_MEM, hstep] at hrun
  have hK := interp_perm2_mem ad d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A 32 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_aw .W256 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A hl _
  | some i =>
    generalize hw : (s₀.zmms.get (.ymm a)).permute2Halves (BitVec.ofInt 256 i) (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set .W256 (.ymm d) w s₀.zmms
    have hr := vex_rel (.ymm d) w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.ymm d) w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_det_aw .W256 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
        hseg A i hl
      have ht := perm2MemTail_run d hd σ hinv hv
        (((e.decodeVA e.vexF p.lower.toBitVec σ.ds).context.rex_r4 ++
          (e.decodeVA e.vexF p.lower.toBitVec σ.ds).context.rex_r3) ++ (e.decodeVA e.vexF p.lower.toBitVec σ.ds).reg)
        (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
        p.upper.toBitVec (s₀.zmms.get (.ymm a)) (BitVec.ofInt 256 i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Placement and every shape -/

theorem perm2_rr_placeable (d a b : RegMm) (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) :
    Placeable (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)) c)) :=
  placeable_of_row _ _ (vexImm_row _ c .VPERM2I128_YMMqq_YMMqq_YMMqq_IMMb a.num
    [.reg d.num false false, .rmReg b.num false false] (rows_perm2_rr d a b c h16))

theorem perm2_mem_placeable (d a : RegMm) (m : AddrExpr) (c : ConstExpr) (h16 : d.num < 16 ∧ a.num < 16) :
    Placeable (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m) c)) :=
  placeable_of_row _ _ (vexImm_row _ c .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb a.num [.reg d.num false false, .rmMem m]
    (rows_perm2_mem d a m c h16))

/-- Every `vperm2i128` shape `vperm2i128Proved` admits: ymm registers 0 to 15, the second source a
register or a memory operand in scope. -/
theorem vperm2i128_proved (dst : AvxDst .W256) (a b : AvxRegOrMem .W256) (c : ConstExpr)
    (h : vperm2i128Proved dst a b = true) :
    MatchesSDM (.avx .W64 .W256 (.vperm2i128 dst a b c)) ∧ Placeable (.avx .W64 .W256 (.vperm2i128 dst a b c)) := by
  rcases dst with ⟨_ | d | _⟩ | md <;> rcases a with ⟨_ | x | _⟩ | ma <;> rcases b with ⟨_ | y | _⟩ | mb <;>
    simp only [vperm2i128Proved, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  · have h16 : d.num < 16 ∧ x.num < 16 ∧ y.num < 16 := ⟨h.1.1, h.1.2, h.2⟩
    exact ⟨perm2_rr_matches d x y c h16, perm2_rr_placeable d x y c h16⟩
  · have h16 : d.num < 16 ∧ x.num < 16 := ⟨h.1.1, h.1.2⟩
    exact ⟨perm2_mem_matchesA (.inr rfl) d x mb c h16, perm2_mem_placeable d x mb c h16⟩

/-- `vperm2i128` at a 32-bit address size: with a memory source in scope there (`avxMem3?`) and ymm
registers 0 to 15, the row at 64 bits with a `67`; otherwise none. -/
theorem vperm2i128_32_proved (dst : AvxDst .W256) (a b : AvxRegOrMem .W256) (c : ConstExpr) :
    MatchesSDM (.avx .W32 .W256 (.vperm2i128 dst a b c)) ∧ Placeable (.avx .W32 .W256 (.vperm2i128 dst a b c)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with ⟨_ | d | _⟩ | md <;> rcases a with ⟨_ | x | _⟩ | ma <;> rcases b with ⟨_ | y | _⟩ | mb <;> cases hm
  by_cases h16 : d.num < 16 ∧ x.num < 16
  · exact ⟨perm2_mem_matchesA (.inl rfl) d x m c h16,
      placeable_of_row32 _ (.avx .W64 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm x)) (.mem m) c)) (some m) _
        (fun _ => rfl) rfl (fun _ => rfl) (inScope_of_avxMem3 (.avx (.ymm d)) (.avx (.ymm x)) (.mem m))
        (vexImm_row _ c .VPERM2I128_YMMqq_YMMqq_MEMqq_IMMb x.num [.reg d.num false false, .rmMem m]
          (rows_perm2_mem d x m c h16))⟩
  · refine matches_of_no_rows _ fun val => ?_
    rw [show rows (.avx .W32 .W256 (.vperm2i128 (.avx (.ymm d)) (.avx (.ymm x)) (.mem m) c)) val =
      rows32 (some m) (vperm2i128Rows val (.avx (.ymm d)) (.avx (.ymm x)) (.mem m) c) from rfl]
    have hn : vperm2i128Rows val (.avx (.ymm d)) (.avx (.ymm x)) (.mem m) c = [] := by
      simp only [vperm2i128Rows]
      split <;> simp [h16]
    rw [hn]; unfold rows32; split <;> rfl

end KrakenSDM.Spec
