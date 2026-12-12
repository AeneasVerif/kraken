module

public import KrakenSDM.Proofs.ShiftSpec
public import KrakenSDM.Proofs.Vpermi2
public import KrakenSDM.Proofs.Vpshufb
public import KrakenSDM.Coverage

/-!
# AVX `vpsll` and `vpsrl` (VEX)

Kraken's `vpsll n`/`vpsrl n` (`vshOp`) at word, doubleword and quadword lanes against the spec's VEX
forms, in the shapes the encoder emits with VEX (`vshiftVexShape`: xmm or ymm registers 0 to 15):
by an immediate (`VEX.128/256.66.0F 71/72/73 /6` left or `/2` right `ib`, the destination in
`VEX.vvvv`, the source in `ModRM.r/m`), by an xmm register (`F1/F2/F3` or `D1/D2/D3 /r`, the
destination in `ModRM.reg`, the source in `VEX.vvvv`; the ymm forms read the low 64 bits of the
count register, the xmm forms all 128), or by a 128-bit memory operand (no alignment check). Both
sides shift each lane by the count's low 64 bits (the immediate byte), to zero from the lane width
up (`instrPS_aw`, `shLane`), and clear the destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The forms of a packed shift at a lane width the encoder knows. -/
def vshF (left : Bool) (n : Width) : PShift :=
  (pshiftForms left n).getD ((pshiftForms true .W16).get rfl)

theorem vshF_eq (left : Bool) (n : Width) (hn : shiftLane n = true) : pshiftForms left n = some (vshF left n) := by
  cases left <;> cases n <;> first | rfl | exact absurd hn Bool.false_ne_true

/-- The xmm or ymm form of a pair. -/
def vexSel (p : FormName × FormName) : AvxWidth → FormName
  | .W128 => p.1
  | _ => p.2

/-- The width of the count the VEX register forms read: all of an xmm count at 128 bits, its low
quadword at 256. -/
def vsh_cntS : AvxWidth → Nat
  | .W128 => 128
  | _ => 64

/-- The VEX register forms' read of the count register. -/
def vsh_cntW (aw : AvxWidth) (i : Bits) : M Bits := Read_XMM i (vsh_cntS aw : Int)

/-- The VEX forms by an immediate. -/
def vshVexImm (left : Bool) (n : Width) (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let src1 := (← rdW aw src)
  let shift_distance := (Isa.Sign_Extend (← Mem_Fetch d.ip (8 : Int)) (8 : Int))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← instrPS left (n.bits : Int) (aw.bits : Int) (8 : Int) src1 shift_distance)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The VEX forms by an xmm register. -/
def vshVexReg (left : Bool) (n : Width) (aw : AvxWidth) (dst src cnt : Bits) (d : Decode) : M Unit := do
  let src1 := (← rdW aw src)
  let shift_distance := (← vsh_cntW aw cnt)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← instrPS left (n.bits : Int) (aw.bits : Int) (vsh_cntS aw : Int) src1 shift_distance)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The VEX forms by a 128-bit memory operand. -/
def vshVexMem (left : Bool) (n : Width) (aw : AvxWidth) (dst src : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src1 := (← rdW aw src)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let shift_distance := (← Logical_Mem_Read segment effective_address (128 : Int))
  Next_IP_write next_ip0
  let result := (← instrPS left (n.bits : Int) (aw.bits : Int) (128 : Int) src1 shift_distance)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem vshImmV_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (dc : Decode) : FormName.run (vexSel (vshF left n).vexImm aw) dc = vshVexImm left n aw (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    first | exact absurd rfl hw | skip
  · exact (congrFun FormName.run_VPSRLW_XMMdq_XMMdq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMqq_YMMqq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMdq_XMMdq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMqq_YMMqq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMdq_XMMdq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMqq_YMMqq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMdq_XMMdq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMqq_YMMqq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMdq_XMMdq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMqq_YMMqq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMdq_XMMdq_IMMb dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMqq_YMMqq_IMMb dc).trans rfl

theorem vshRegV_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (dc : Decode) : FormName.run (vexSel (vshF left n).vexReg aw) dc = vshVexReg left n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
      (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    first | exact absurd rfl hw | skip
  · exact (congrFun FormName.run_VPSRLW_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMqq_YMMqq_XMMq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMqq_YMMqq_XMMq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMqq_YMMqq_XMMq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMqq_YMMqq_XMMq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMqq_YMMqq_XMMq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMqq_YMMqq_XMMq dc).trans rfl

theorem vshMemV_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (dc : Decode) : FormName.run (vexSel (vshF left n).vexMem aw) dc = vshVexMem left n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
      (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    first | exact absurd rfl hw | skip
  · exact (congrFun FormName.run_VPSRLW_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLW_YMMqq_YMMqq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLD_YMMqq_YMMqq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSRLQ_YMMqq_YMMqq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLW_YMMqq_YMMqq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLD_YMMqq_YMMqq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSLLQ_YMMqq_YMMqq_MEMdq dc).trans rfl

theorem shCount_8 (x : BitVec 8) : shCount 8 x = x.toNat := rfl
theorem shCount_64 (x : BitVec 64) : shCount 64 x = x.toNat := rfl
theorem shCount_128 (x : BitVec 128) : shCount 128 x = (x.setWidth 64).toNat := rfl

/-- The count a VEX register form reads from register `r`: its low 64 bits. -/
theorem vsh_cntW_run (aw : AvxWidth) (σ : St) (h : Inv σ) (r : RegMm) (idx : Bits) (hu : Isa.Unsigned idx = (r.num : Int)) :
    ∃ y : BitVec (vsh_cntS aw), (vsh_cntW aw idx).run σ = .ok (⟨vsh_cntS aw, y⟩, σ) ∧
      shCount (vsh_cntS aw) y = ((σ.zmm r.fin).setWidth 64).toNat := by
  have h64 := In64 σ h.longMode.2 h.cs64
  cases aw
  · refine ⟨(σ.zmm r.fin).setWidth 128, ?_, ?_⟩
    · exact Read_XMM_idx σ h r idx hu
    · show ((((σ.zmm r.fin).setWidth 128).setWidth 64).toNat) = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
  all_goals
    refine ⟨(σ.zmm r.fin).setWidth 64, ?_, rfl⟩
    simp only [vsh_cntW, vsh_cntS, Read_XMM, XMM, ZMM, run_bind, h64, Outcome.bind, ite_true, run_pure, hu, regIndex_fin,
      run_lift_ok, run_get, Sliceable.slice_mk]
    simp

/-- The spec's VEX packed shift by an immediate on registers. -/
theorem vshVexImm_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode) (dst src : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (hs : Isa.Unsigned src = (s.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (vshVexImm left n aw dst src dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap n.bits (shLane left n.bits x.toNat)).setWidth 512)
        σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, vshVexImm, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ s src hs, Outcome.bind, hfetch, vpsrld_imm_bits, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, instrPS_aw left n hn aw _ 8 _ x, shCount_8]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's VEX packed shift by an xmm register. -/
theorem vshVexReg_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d s c : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dc : Decode) (dst src cnt : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (hs : Isa.Unsigned src = (s.num : Int)) (hc : Isa.Unsigned cnt = (c.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (vshVexReg left n aw dst src cnt dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm s.fin).setWidth aw.bits).lanesMap n.bits
        (shLane left n.bits ((σ.zmm c.fin).setWidth 64).toNat)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  obtain ⟨y, hy, hcy⟩ := vsh_cntW_run aw _ hτ c cnt hc
  simp only [step, vshVexReg, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ s src hs, Outcome.bind, hy, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [instrPS_aw left n hn aw _ (vsh_cntS aw) _ y, hcy]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  have : (resetStep σ).zmm = σ.zmm := rfl
  rw [this]
  rfl

/-- What a VEX packed shift by memory does after the read of the count `v`. -/
def vshVexMemTail (left : Bool) (n : Width) (aw : AvxWidth) (dst : Bits) (nip : BitVec 64) (x v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← instrPS left (n.bits : Int) (aw.bits : Int) (128 : Int) x v
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's VEX packed shift by memory, up to the memory read. -/
theorem vshVexMem_step (left : Bool) (n : Width) (aw : AvxWidth) (a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src : Bits) (ha : Isa.Unsigned src = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (vshVexMem left n aw dst src dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (128 : Int)).run (resetStep σ)).bind
          fun r => (vshVexMemTail left n aw dst nip ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vshVexMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ a src ha, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vshVexMemTail]
  rfl

theorem vshVexMemTail_run (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (d : RegMm) (σ : St)
    (h : Inv σ) (hv : VexOn σ) (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (nip : BitVec 64)
    (x : BitVec aw.bits) (v : BitVec 128) :
    (vshVexMemTail left n aw dst nip ⟨aw.bits, x⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.lanesMap n.bits (shLane left n.bits (v.setWidth 64).toNat)).setWidth 512) σ nip) := by
  simp only [vshVexMemTail, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show ((128 : Int)) = ((128 : Nat) : Int) from rfl, instrPS_aw left n hn aw _ 128 x v, shCount_128]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-! ## Forms and rows -/

/-- The facts about a VEX packed shift form by an immediate the encoder lemmas use. -/
structure ImmVForm (f : FormName) : Prop where
  ok : f.encoding.vexOk = true
  digit : ∃ k, f.digits = [.digit k] ∧ f.encoding.modrm = some (some k)
  memory : f.encoding.memory = false
  w0 : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = false
  pp : ppOf f.encoding.mandatoryPrefix = 1

theorem vshImmV_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512) :
    ImmVForm (vexSel (vshF left n).vexImm aw) := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    first | exact absurd rfl hw | exact ⟨by decide, ⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem vshRegV_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512) :
    VexShufForm (vexSel (vshF left n).vexReg aw) false := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem vshMemV_ok (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512) :
    VexShufForm (vexSel (vshF left n).vexMem aw) true := by
  cases left <;> cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw <;>
    first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem vsh_feature (left : Bool) (n : Width) {ad : Width} {aw : AvxWidth} (d : AvxDst aw) (a : AvxRegOrMem aw)
    (c : AvxShiftCount) :
    ∀ F : Features, (Instr.avx ad aw (vshOp left n d a c)).features ≤ F → ∀ σ, Inv σ F → VexOn σ := by
  cases left
  · exact vex_feature (.vpsrl n d a c) rfl
  · exact vex_feature (.vpsll n d a c) rfl

/-- The VEX rows of a packed shift. -/
theorem vsh_rowsV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (dst : AvxDst aw)
    (src : AvxRegOrMem aw) (c : AvxShiftCount) (hV : vshiftVexShape aw dst src c = true) (val : Val) :
    rows (.avx .W64 aw (vshOp left n dst src c)) val = vexShiftRows (vshF left n) val aw dst src c := by
  rw [rows_vsh left n (vshF_eq left n hn), vshiftRows, if_pos hV]

theorem vshV_shape {aw : AvxWidth} {dst : AvxDst aw} {src : AvxRegOrMem aw} {c : AvxShiftCount}
    (hV : vshiftVexShape aw dst src c = true) :
    aw ≠ .W512 ∧ ∃ d s : AvxReg aw, dst = .avx d ∧ src = .avx s ∧ d.base.num < 16 ∧ s.base.num < 16 ∧
      (∀ x : AvxReg .W128, c = .regOrMem (.avx x) → x.base.num < 16) := by
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (x | x | x) | ms <;>
    simp only [vshiftVexShape, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hV <;>
    refine ⟨by decide, _, _, rfl, rfl, hV.1.1, hV.1.2, fun y hy => ?_⟩ <;> subst hy <;>
    rcases y with y | y | y <;> exact of_decide_eq_true hV.2

theorem vsh_rows_immV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (c : ConstExpr) (val : Val) :
    rows (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) val =
      match imm8Place val c with
      | some i => [vexRow (vexSel (vshF left n).vexImm aw) d.base.num [.rmReg s.base.num false false, i]]
      | none => [] := by
  have hV : vshiftVexShape aw (.avx d) (.avx s) (.imm8 c) = true := by
    rcases aw with _ | _ | _ <;> rcases d with d | d | d <;> rcases s with s | s | s <;>
      first | exact absurd rfl hw | (simp only [vshiftVexShape, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h16.1, h16.2⟩, trivial⟩)
  rw [vsh_rowsV left n hn aw _ _ _ hV]
  rcases aw with _ | _ | _ <;> rcases d with d | d | d <;> rcases s with s | s | s <;>
    first | exact absurd rfl hw | rfl

theorem vsh_rows_regV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (x : AvxReg .W128) (h16 : d.base.num < 16 ∧ s.base.num < 16 ∧ x.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) val =
      [vexRow (vexSel (vshF left n).vexReg aw) s.base.num [.reg d.base.num false false, .rmReg x.base.num false false]] := by
  have hV : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.avx x)) = true := by
    rcases aw with _ | _ | _ <;> rcases d with d | d | d <;> rcases s with s | s | s <;> rcases x with x | x | x <;>
      first | exact absurd rfl hw | (simp only [vshiftVexShape, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h16.1, h16.2.1⟩, h16.2.2⟩)
  rw [vsh_rowsV left n hn aw _ _ _ hV]
  rcases aw with _ | _ | _ <;> rcases d with d | d | d <;> rcases s with s | s | s <;> rcases x with x | x | x <;>
    first | exact absurd rfl hw | (simp only [vexShiftRows, vexShiftRow, vexSel]; rw [if_pos (show x.num < 16 from h16.2.2)]; rfl)

theorem vsh_rows_memV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) val =
      [vexRow (vexSel (vshF left n).vexMem aw) s.base.num [.reg d.base.num false false, .rmMem m]] := by
  have hV : vshiftVexShape aw (.avx d) (.avx s) (.regOrMem (.mem m)) = true := by
    rcases aw with _ | _ | _ <;> rcases d with d | d | d <;> rcases s with s | s | s <;>
      first | exact absurd rfl hw | (simp only [vshiftVexShape, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h16.1, h16.2⟩, trivial⟩)
  rw [vsh_rowsV left n hn aw _ _ _ hV]
  rcases aw with _ | _ | _ <;> rcases d with d | d | d <;> rcases s with s | s | s <;>
    first | exact absurd rfl hw | rfl

/-! ## By an immediate -/

/-- What `encode` gives for a VEX packed shift by an immediate: the destination in `VEX.vvvv`, the
form's `/digit`, the source in `ModRM.r/m`, the immediate byte last. -/
theorem encode_vsh_immV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) choice val = some e) :
    ∃ v k, val c = v ∧ VexLayout e ∧ e.vexF.vvvv = d.base.num ∧ e.vexF.pp = 1 ∧
      e.form = vexSel (vshF left n).vexImm aw ∧ e.fields.modrm = some (3, k, s.base.num % 8) ∧
      e.fields.rexB = s.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vsh_rows_immV left n hn aw hw d s h16 c val] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := vshImmV_ok left n hn aw hw
  obtain ⟨k, hdig, hmod⟩ := hf.digit
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok h16.1 (by simp [Place.ok, h16.2]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  refine ⟨v, k, hv, hl, ?_⟩
  simp only [Row.encode, vexRow, hdig, List.cons_append, List.nil_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨rfl, hf.pp, rfl, rfl, rfl, ?_⟩
  simp (config := {decide := true}) [leBytes, Fields.vexBytes]
  split <;> simp

/-- Kraken's VEX or EVEX packed shift by an immediate on registers. -/
theorem interp_vsh_imm [Labels] (left : Bool) (n : Width) {aw : AvxWidth} (d s : AvxReg aw) (c : ConstExpr)
    (st : MachineData) (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat)),
        p.upper⟩ := by
  rw [← hv]; cases left <;> (simp only [lanesMap_shLane_true, lanesMap_shLane_false]; exact Iff.rfl)

theorem vsh_imm_matchesV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (c : ConstExpr) :
    MatchesSDM (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) := by
  refine matches_of_stepVex _ _ (vsh_feature left n _ _ _)
    (fun p choice e he => by
      obtain ⟨_, _, _, hl, _⟩ := encode_vsh_immV left n hn aw hw d s h16 c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, k, hvc, -, hvv, hpp, hf, hrm, hB, hdrop, h15, hle⟩ :=
    encode_vsh_immV left n hn aw hw d s h16 c choice _ e he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeV e.vexF p.lower.toBitVec σ.ds = dc
  have hstep := vshVexImm_run left n hn aw d.base s.base σ hinv hv dc
    (dc.context.evex_v4 ++ dc.context.vvvv) (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeV, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.1]; exact xidx_unsigned _ h16.1)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_reg _ _ h16.2 (by simp only [ctxV, hB]) rfl rfl]; exact xidx_unsigned _ h16.2)
    (by subst hdc; simp only [Enc.decodeV, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) _
    (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, zmms_get] at hstep
  generalize hw' : (s₀.zmms.get s).lanesMap n.bits (shLane left n.bits (v.toBitVec.take 8).toNat) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, vshImmV_run left n hn aw hw, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vsh_imm (hv := hvc), hw'] <;> exact Iff.rfl

/-! ## By an xmm register -/

theorem encode_vsh_regV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (x : AvxReg .W128) (h16 : d.base.num < 16 ∧ s.base.num < 16 ∧ x.base.num < 16)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) choice val = some e) :
    e.form = vexSel (vshF left n).vexReg aw ∧ VexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.vexF.vvvv = s.base.num ∧
      e.vexF.pp = 1 ∧ e.fields.modrm = some (3, d.base.num % 8, x.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = x.base.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vsh_rows_regV left n hn aw hw d s x h16, List.mem_singleton] at hr
  subst hr
  have hf := vshRegV_ok left n hn aw hw
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok h16.2.1 (by simp [Place.ok, h16.1, h16.2.2]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp [Fields.vexBytes], rfl, hf.pp, rfl, rfl, rfl⟩

theorem take64_get_xmm (z : RegZmms) (x : AvxReg .W128) : (z.get x).take 64 = (z.get512 x.base).setWidth 64 := by
  rw [← zmms_get]
  ext i hi; simp [BitVec.take, BitVec.getLsbD_setWidth]; omega

/-- Kraken's VEX or EVEX packed shift by an xmm register. -/
theorem interp_vsh_reg [Labels] (left : Bool) (n : Width) {aw : AvxWidth} (d s : AvxReg aw) (x : AvxReg .W128)
    (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap n.bits
        (shLane left n.bits ((st.zmms.get512 x.base).setWidth 64).toNat)), p.upper⟩ := by
  rw [← take64_get_xmm]; cases left <;> (simp only [lanesMap_shLane_true, lanesMap_shLane_false]; exact Iff.rfl)

theorem vsh_reg_matchesV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (x : AvxReg .W128) (h16 : d.base.num < 16 ∧ s.base.num < 16 ∧ x.base.num < 16) :
    MatchesSDM (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.avx x)))) := by
  refine matches_of_stepVex _ _ (vsh_feature left n _ _ _)
    (fun p choice e he => (encode_vsh_regV left n hn aw hw d s x h16 choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hpp, hrm, hR, hB⟩ := encode_vsh_regV left n hn aw hw d s x h16 choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hdc : e.decodeV e.vexF p.lower.toBitVec σ.ds = dc
  have hstep := vshVexReg_run left n hn aw d.base s.base x.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some]
        exact xidx_unsigned _ h16.1)
    (by subst hdc; simp only [Enc.decodeV, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2.1]; exact xidx_unsigned _ h16.2.1)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_reg _ _ h16.2.2 (by simp only [ctxV, hB]) rfl rfl]; exact xidx_unsigned _ h16.2.2)
    (by subst hdc; simp only [Enc.decodeV, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get] at hstep
  generalize hw' : (s₀.zmms.get s).lanesMap n.bits
    (shLane left n.bits ((s₀.zmms.get512 x.base).setWidth 64).toNat) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, vshRegV_run left n hn aw hw, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vsh_reg, hw']; exact Iff.rfl

/-! ## By memory -/

/-- Kraken's VEX or EVEX packed shift by a 128-bit memory count, at address size `ad`: it faults
unless the 16 bytes load (no alignment check), and shifts by their low 64 bits. -/
theorem interp_vsh_mem [Labels] (left : Bool) (n : Width) (ad : Width) {aw : AvxWidth} (d s : AvxReg aw)
    (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp)
    (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxReg d ((st.zmms.get s).lanesMap n.bits
          (shLane left n.bits ((BitVec.ofInt 128 i).take 64).toNat)), p.upper⟩ := by
  cases left <;>
  · simp only [lanesMap_shLane_true, lanesMap_shLane_false]
    simp only [vshOp, Bool.false_eq_true, ↓reduceIte, Kraken.run, Instr.interp,
      AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

theorem take64_eq (v : BitVec 128) : v.take 64 = v.setWidth 64 := by
  ext i hi; simp [BitVec.take]

/-- The VEX memory-count shapes at address size `ad`: the VEX row, with a `67` at 32 bits. -/
theorem vsh_rows_memVA {ad : Width} (had : AddrW ad) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (hw : aw ≠ .W512) (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (m : AddrExpr)
    (val : Val) :
    ∀ q ∈ rows (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) val,
      q = (vexRow (vexSel (vshF left n).vexMem aw) s.base.num [.reg d.base.num false false, .rmMem m]).withAsz
        (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_vsh32, vsh_rows_memV left n hn aw hw d s h16 m] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [vsh_rows_memV left n hn aw hw d s h16 m, List.mem_singleton] at hq
    rw [hq]; rfl

theorem vsh_mem_matchesVA {ad : Width} (had : AddrW ad) (left : Bool) (n : Width) (hn : shiftLane n = true)
    (aw : AvxWidth) (hw : aw ≠ .W512) (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx ad aw (vshOp left n (.avx d) (.avx s) (.regOrMem (.mem m)))) := by
  have hf := vshMemV_ok left n hn aw hw
  refine matches_of_faultVexA _ _ (vsh_feature left n _ _ _)
    (fun p choice e he => (encode_vpaddd_mA _ _ d.base s.base h16.1 h16.2 m choice _ e _
      (vsh_rows_memVA had left n hn aw hw d s h16 m _) hf.digits hf.ok hf.modrm hf.memory hf.pp he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpaddd_mA _ _ d.base s.base h16.1 h16.2 m choice _ e _ (vsh_rows_memVA had left n hn aw hw d s h16 m _)
      hf.digits hf.ok hf.modrm hf.memory hf.pp he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeVA e.vexF p.lower.toBitVec σ.ds = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some]
    exact xidx_unsigned _ h16.1
  obtain ⟨seg, hseg, hstep⟩ := vshVexMem_step left n aw s.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2]
        exact xidx_unsigned _ h16.2) md rm
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl)
    _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, vshMemV_run left n hn aw hw, hdc, hstep] at hrun
  have hK := interp_vsh_mem left n ad d s m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW .W128 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl, AvxWidth.bytes])
  | some i =>
    generalize hw' : (s₀.zmms.get s).lanesMap n.bits (shLane left n.bits ((BitVec.ofInt 128 i).take 64).toNat) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw']
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW .W128 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := vshVexMemTail_run left n hn aw d.base σ hinv hv _ hdst p.upper.toBitVec (s₀.zmms.get s)
        (BitVec.ofInt 128 i)
      rw [← take64_eq, hw'] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Every VEX shape -/

theorem vsh_imm_placeableV (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d s : AvxReg aw) (h16 : d.base.num < 16 ∧ s.base.num < 16) (c : ConstExpr) :
    Placeable (.avx .W64 aw (vshOp left n (.avx d) (.avx s) (.imm8 c))) :=
  placeable_of_row _ (vexRow (vexSel (vshF left n).vexImm aw) d.base.num
      [.rmReg s.base.num false false, .imm (leBytes 1 0)]) fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row _ val hp
    refine ⟨r, hr, ?_, hs⟩
    rw [vsh_rows_immV left n hn aw hw d s h16 c val] at hr
    cases h : imm8Place val c with
    | none => rw [h] at hr; exact absurd hr List.not_mem_nil
    | some q =>
      rw [h, List.mem_singleton] at hr
      subst hr
      obtain ⟨v, -, rfl⟩ := imm8Place_some _ _ _ h
      exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl)
        (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil)) _⟩

/-- Every `vpsll n`/`vpsrl n` the encoder emits with VEX. -/
theorem vshV_proved (left : Bool) (n : Width) (hn : shiftLane n = true) (w : AvxWidth) (dst : AvxDst w)
    (src : AvxRegOrMem w) (c : AvxShiftCount) (hV : vshiftVexShape w dst src c = true) :
    MatchesSDM (.avx .W64 w (vshOp left n dst src c)) ∧ Placeable (.avx .W64 w (vshOp left n dst src c)) := by
  obtain ⟨hw, d, s, rfl, rfl, hd, hs, hx⟩ := vshV_shape hV
  rcases c with (x | m) | c
  · have h16 := And.intro hd (And.intro hs (hx x rfl))
    exact ⟨vsh_reg_matchesV left n hn w hw d s x h16,
      placeable_of_one_row _ _ (vsh_rows_regV left n hn w hw d s x h16)⟩
  · exact ⟨vsh_mem_matchesVA (.inr rfl) left n hn w hw d s ⟨hd, hs⟩ m,
      placeable_of_one_row _ _ (vsh_rows_memV left n hn w hw d s ⟨hd, hs⟩ m)⟩
  · exact ⟨vsh_imm_matchesV left n hn w hw d s ⟨hd, hs⟩ c, vsh_imm_placeableV left n hn w hw d s ⟨hd, hs⟩ c⟩

/-- Every `vpsll n`/`vpsrl n` with a memory operand in scope at a 32-bit address size, in the shapes
the encoder emits with VEX (a memory count): the VEX row at 64 bits with a `67`. -/
theorem vshV32_proved (left : Bool) (n : Width) (hn : shiftLane n = true) (w : AvxWidth) (dst : AvxDst w)
    (src : AvxRegOrMem w) (c : AvxShiftCount) (hm : memInScope32 (vshiftMem? dst src c) = true)
    (hV : vshiftVexShape w dst src c = true) :
    MatchesSDM (.avx .W32 w (vshOp left n dst src c)) ∧ Placeable (.avx .W32 w (vshOp left n dst src c)) := by
  obtain ⟨hw, d, s, rfl, rfl, hd, hs, -⟩ := vshV_shape hV
  rcases c with (x | m) | c
  · exact absurd hm Bool.false_ne_true
  · have hm' : m.inScope32 = true := by simpa [vshiftMem?, AvxRegOrMem.mem?, memInScope32] using hm
    exact ⟨vsh_mem_matchesVA (.inl rfl) left n hn w hw d s ⟨hd, hs⟩ m,
      placeable32_of_one_row _ m hm' _ (rows_vsh32 left n w _ _ _) (vsh_rows_memV left n hn w hw d s ⟨hd, hs⟩ m)⟩
  · exact absurd hm Bool.false_ne_true

end KrakenSDM.Spec
