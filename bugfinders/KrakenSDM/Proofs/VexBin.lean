module

public import KrakenSDM.Proofs.Vpshufb
public import KrakenSDM.Proofs.SseInt
import all Kraken.Mem

open Kraken.X64

/-!
# VEX `vpadd` (byte, word, qword lanes), `vpand`, `vpandn`, `vpor` and `vpxor`

Soundness and completeness of Kraken's three-operand vector operations in the shapes they are encoded
with VEX (xmm or ymm, registers 0 to 15): `src1` in `VEX.vvvv`, `src2` a register or any memory operand
in scope, at both address sizes. The forms are laid out as `vpshufb`'s (`Proofs/Vpshufb.lean`) and
differ only in the spec function computing the result (`VexBin`): `Instr_PADD` with the lane width,
which is Kraken's `lanesBinOp` (`Instr_PADD_run_c`), or `Instr_PAND`, `Instr_PANDN`, `Instr_POR`,
`Instr_PXOR`, Kraken's `&&&`, `~~~a &&& b` (`src1` complemented on both sides), `|||` and `^^^`. Neither
side checks alignment; both fault on an unmapped memory operand and clear the destination above the
vector length. (`vpaddd` is `Proofs/Vpaddd.lean`; the EVEX `vpadd` shapes are `Proofs/EvexPadd.lean`.)
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- A VEX three-operand vector operation: Kraken's constructor, its result on (`src1`, `src2`), the
spec's function computing it, and the register and memory forms at each vector length (xmm, ymm). -/
structure VexBin where
  k : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → AvxRegOrMem aw → AvxOperation aw
  f : (aw : AvxWidth) → BitVec aw.bits → BitVec aw.bits → BitVec aw.bits
  instr : AvxWidth → Bits → Bits → M Bits
  rr : AvxWidth → FormName
  rm : AvxWidth → FormName

/-- The VEX register forms, over the spec function. -/
def vexBinRR (instr : AvxWidth → Bits → Bits → M Bits) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) :
    M Unit := do
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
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
  let result := (← instr aw s1 s2)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The VEX memory forms, likewise. -/
def vexBinMem (instr : AvxWidth → Bits → Bits → M Bits) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) :
    M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW aw src1)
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
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← instr aw s1 s2)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What the proofs need of a `VexBin`, each checked per instance. -/
structure VexBin.Ok (O : VexBin) : Prop where
  feat : ∀ aw dst a b, (O.k aw dst a b).features = { avx512 := true }
  interp_rr : ∀ [Labels] (aw : AvxWidth) (d a b : AvxReg aw) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop),
    (Kraken.run (.avx .W64 aw (O.k aw (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d (O.f aw (st.zmms.get a) (st.zmms.get b)), p.upper⟩
  interp_mem : ∀ [Labels] (ad : Width) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64), m.disp.interp! p = dp → ∀ (post : MachineState → Prop),
    (Kraken.run (.avx ad aw (O.k aw (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (O.f aw (st.zmms.get a) (BitVec.ofInt aw.bits i)), p.upper⟩
  instr_run : ∀ aw, aw ≠ .W512 → ∀ (σ : St) (x y : BitVec aw.bits),
    (O.instr aw ⟨aw.bits, x⟩ ⟨aw.bits, y⟩).run σ = .ok (⟨aw.bits, O.f aw x y⟩, σ)
  rr_ok : ∀ aw, aw ≠ .W512 → VexShufForm (O.rr aw) false
  rm_ok : ∀ aw, aw ≠ .W512 → VexShufForm (O.rm aw) true
  rr_run : ∀ aw, aw ≠ .W512 → ∀ dc, FormName.run (O.rr aw) dc =
    vexBinRR O.instr aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc
  rm_run : ∀ aw, aw ≠ .W512 → ∀ dc, FormName.run (O.rm aw) dc =
    vexBinMem O.instr aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc
  rows_rr : ∀ aw, aw ≠ .W512 → ∀ (d a b : AvxReg aw), d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16 →
    ∀ val, rows (.avx .W64 aw (O.k aw (.avx d) (.avx a) (.avx b))) val =
      [vexRow (O.rr aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]]
  rows_m : ∀ aw, aw ≠ .W512 → ∀ (d a : AvxReg aw), d.base.num < 16 ∧ a.base.num < 16 → ∀ m val,
    rows (.avx .W64 aw (O.k aw (.avx d) (.avx a) (.mem m))) val =
      [vexRow (O.rm aw) a.base.num [.reg d.base.num false false, .rmMem m]]
  rows32 : ∀ aw dst a b val, rows (.avx .W32 aw (O.k aw dst a b)) val =
    KrakenSDM.Spec.rows32 (avxMem3? dst a b) (rows (.avx .W64 aw (O.k aw dst a b)) val)

section
variable {O : VexBin}

/-- The spec's VEX register form. -/
theorem vexBinRR_run (hO : O.Ok) (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (vexBinRR O.instr aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((O.f aw ((σ.zmm a.fin).setWidth aw.bits) ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512)
        σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vexBinRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb, Outcome.bind, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [hO.instr_run aw hw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for a VEX register shape: `src1` in `VEX.vvvv`. -/
theorem encode_vexBin_rr (hO : O.Ok) (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (O.k aw (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = O.rr aw ∧ VexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.vexF.vvvv = a.base.num ∧
      e.vexF.pp = 1 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hO.rows_rr aw hw d a b h16, List.mem_singleton] at hr
  subst hr
  have hf := hO.rr_ok aw hw
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok h16.2.1 (by simp [Place.ok, h16.1, h16.2.2]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp [Fields.vexBytes], rfl, hf.pp, rfl, rfl, rfl⟩

/-- Kraken's operation on registers matches Intel's spec in the shapes it encodes with VEX. -/
theorem vexBin_rr_matches (hO : O.Ok) (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    MatchesSDM (.avx .W64 aw (O.k aw (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepVex _ _ (vex_feature _ (hO.feat _ _ _ _))
    (fun p choice e he => (encode_vexBin_rr hO aw hw d a b h16 choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hpp, hrm, hR, hB⟩ := encode_vexBin_rr hO aw hw d a b h16 choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hdc : e.decodeV e.vexF p.lower.toBitVec σ.ds = dc
  have hstep := vexBinRR_run hO aw hw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some]
        exact xidx_unsigned _ h16.1)
    (by subst hdc; simp only [Enc.decodeV, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2.1]; exact xidx_unsigned _ h16.2.1)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_reg _ _ h16.2.2 (by simp only [ctxV, hB]) rfl rfl]; exact xidx_unsigned _ h16.2.2)
    (by subst hdc; simp only [Enc.decodeV, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw' : O.f aw (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, hO.rr_run aw hw, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [hO.interp_rr, hw']; exact Iff.rfl

/-- What the VEX memory forms do after the read of `v`. -/
def vexBinMemTail (instr : AvxWidth → Bits → Bits → M Bits) (aw : AvxWidth) (dst : Bits) (nip : BitVec 64)
    (x v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← instr aw x v
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's VEX memory form, up to the memory read. -/
theorem vexBinMem_step (instr : AvxWidth → Bits → Bits → M Bits) (aw : AvxWidth) (a : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (vexBinMem instr aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (vexBinMemTail instr aw dst nip ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vexBinMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ a src1 ha, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vexBinMemTail]
  rfl

theorem vexBinMemTail_run (hO : O.Ok) (aw : AvxWidth) (hw : aw ≠ .W512) (d : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (nip : BitVec 64) (x v : BitVec aw.bits) :
    (vexBinMemTail O.instr aw dst nip ⟨aw.bits, x⟩ ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((O.f aw x v).setWidth 512) σ nip) := by
  simp only [vexBinMemTail, run_bind, Outcome.bind, run_Next_IP_write, hO.instr_run aw hw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The VEX memory shapes at address size `ad`: the VEX row, with a `67` at 32 bits. -/
theorem vexBin_rows_mVA (hO : O.Ok) {ad : Width} (had : AddrW ad) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d a : AvxReg aw) (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (O.k aw (.avx d) (.avx a) (.mem m))) val,
      q = (vexRow (O.rm aw) a.base.num [.reg d.base.num false false, .rmMem m]).withAsz (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [hO.rows32, hO.rows_m aw hw d a h16 m val] at hq
    unfold KrakenSDM.Spec.rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [hO.rows_m aw hw d a h16 m, List.mem_singleton] at hq
    rw [hq]; rfl

/-- Kraken's operation with a memory source matches Intel's spec in the shapes it encodes with VEX,
for every memory operand in scope: both fault when the vector is not mapped, with no alignment
check. -/
theorem vexBin_mem_matchesVA (hO : O.Ok) {ad : Width} (had : AddrW ad) (aw : AvxWidth) (hw : aw ≠ .W512)
    (d a : AvxReg aw) (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx ad aw (O.k aw (.avx d) (.avx a) (.mem m))) := by
  have hf := hO.rm_ok aw hw
  refine matches_of_faultVexA _ _ (vex_feature _ (hO.feat _ _ _ _))
    (fun p choice e he => (encode_vpaddd_mA _ _ d.base a.base h16.1 h16.2 m choice _ e _
      (vexBin_rows_mVA hO had aw hw d a h16 m _) hf.digits hf.ok hf.modrm hf.memory hf.pp he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpaddd_mA _ _ d.base a.base h16.1 h16.2 m choice _ e _ (vexBin_rows_mVA hO had aw hw d a h16 m _)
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
  obtain ⟨seg, hseg, hstep⟩ := vexBinMem_step O.instr aw a.base σ hinv hv dc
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
  rw [hform, hO.rm_run aw hw, hdc, hstep] at hrun
  have hK := hO.interp_mem ad aw d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw' : O.f aw (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw']
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := vexBinMemTail_run hO aw hw d.base σ hinv hv _ hdst p.upper.toBitVec (s₀.zmms.get a)
        (BitVec.ofInt aw.bits i)
      rw [hw'] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-- Every VEX shape at a 64-bit address size. -/
theorem vexBin_proved (hO : O.Ok) (aw : AvxWidth) (hw : aw ≠ .W512) (d a : AvxReg aw) (b : AvxRegOrMem aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ (match b with | .avx b => b.base.num < 16 | .mem _ => True)) :
    MatchesSDM (.avx .W64 aw (O.k aw (.avx d) (.avx a) b)) ∧ Placeable (.avx .W64 aw (O.k aw (.avx d) (.avx a) b)) := by
  rcases b with b | m
  · exact ⟨vexBin_rr_matches hO aw hw d a b h16, placeable_of_one_row _ _ (hO.rows_rr aw hw d a b h16)⟩
  · exact ⟨vexBin_mem_matchesVA hO (.inr rfl) aw hw d a ⟨h16.1, h16.2.1⟩ m,
      placeable_of_one_row _ _ (hO.rows_m aw hw d a ⟨h16.1, h16.2.1⟩ m)⟩

/-- A VEX memory shape at a 32-bit address size. -/
theorem vexBin32_mem (hO : O.Ok) (aw : AvxWidth) (hw : aw ≠ .W512) (d a : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) (hs : m.inScope32 = true) :
    MatchesSDM (.avx .W32 aw (O.k aw (.avx d) (.avx a) (.mem m))) ∧
      Placeable (.avx .W32 aw (O.k aw (.avx d) (.avx a) (.mem m))) :=
  ⟨vexBin_mem_matchesVA hO (.inl rfl) aw hw d a h16 m,
    placeable32_of_one_row _ m hs _ (fun _ => hO.rows32 _ _ _ _ _) (hO.rows_m aw hw d a h16 m)⟩

end

/-- Kraken's three-operand operation with a memory source, as `interp_vpshufb_mem`. -/
macro "vex_bin_interp_mem " hd:ident O:ident : tactic => `(tactic| (
  simp only [$O:ident]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    Kraken.Effects.All]
  simp only [interp_addrA $hd:ident, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  split
  · simp_all; rfl
  · simp_all [Kraken.Effects.All]))

/-- `vpaddb`: `VEX.128/256.66.0F` (`Avx3Forms.vpaddb`). -/
def VexBin.vpaddb : VexBin where
  k _ dst a b := .vpadd .W8 dst a b
  f aw x y := BitVec.packedBinOp (simdW := aw) .W8 (· + ·) x y (by cases aw <;> decide)
  instr aw a b := Instr_PADD 8 (aw.bits : Int) a b
  rr := byWidth .VPADDB_XMMdq_XMMdq_XMMdq .VPADDB_YMMqq_YMMqq_YMMqq .VPADDB_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPADDB_XMMdq_XMMdq_MEMdq .VPADDB_YMMqq_YMMqq_MEMqq .VPADDB_YMMqq_YMMqq_MEMqq

theorem VexBin.vpaddb_ok : VexBin.vpaddb.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpaddb
  instr_run aw hw σ x y := by
    cases aw
    · exact (Instr_PADD_run_c σ 8 16 (by decide) x y).trans (by simp only [VexBin.vpaddb, packedBinOp_eq_lanesBinOp])
    · exact (Instr_PADD_run_c σ 8 32 (by decide) x y).trans (by simp only [VexBin.vpaddb, packedBinOp_eq_lanesBinOp])
    · exact absurd rfl hw
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPADDB_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPADDB_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPADDB_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPADDB_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show avx3Rows .vpaddb [] aw (.avx d) (.avx a) (.avx b) = _
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpaddb, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
    · simp only [avx3Rows, Avx3Forms.vpaddb, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
    · exact absurd rfl hw
  rows_m aw hw d a h16 m val := by
    show avx3Rows .vpaddb [] aw (.avx d) (.avx a) (.mem m) = _
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpaddb, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
    · simp only [avx3Rows, Avx3Forms.vpaddb, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
    · exact absurd rfl hw
  rows32 _ _ _ _ _ := rfl

/-- `vpaddw`: `VEX.128/256.66.0F` (`Avx3Forms.vpaddw`). -/
def VexBin.vpaddw : VexBin where
  k _ dst a b := .vpadd .W16 dst a b
  f aw x y := BitVec.packedBinOp (simdW := aw) .W16 (· + ·) x y (by cases aw <;> decide)
  instr aw a b := Instr_PADD 16 (aw.bits : Int) a b
  rr := byWidth .VPADDW_XMMdq_XMMdq_XMMdq .VPADDW_YMMqq_YMMqq_YMMqq .VPADDW_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPADDW_XMMdq_XMMdq_MEMdq .VPADDW_YMMqq_YMMqq_MEMqq .VPADDW_YMMqq_YMMqq_MEMqq

theorem VexBin.vpaddw_ok : VexBin.vpaddw.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpaddw
  instr_run aw hw σ x y := by
    cases aw
    · exact (Instr_PADD_run_c σ 16 8 (by decide) x y).trans (by simp only [VexBin.vpaddw, packedBinOp_eq_lanesBinOp])
    · exact (Instr_PADD_run_c σ 16 16 (by decide) x y).trans (by simp only [VexBin.vpaddw, packedBinOp_eq_lanesBinOp])
    · exact absurd rfl hw
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPADDW_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPADDW_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPADDW_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPADDW_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show avx3Rows .vpaddw [] aw (.avx d) (.avx a) (.avx b) = _
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpaddw, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
    · simp only [avx3Rows, Avx3Forms.vpaddw, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
    · exact absurd rfl hw
  rows_m aw hw d a h16 m val := by
    show avx3Rows .vpaddw [] aw (.avx d) (.avx a) (.mem m) = _
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpaddw, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
    · simp only [avx3Rows, Avx3Forms.vpaddw, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
    · exact absurd rfl hw
  rows32 _ _ _ _ _ := rfl

/-- `vpaddq`: `VEX.128/256.66.0F` (`Avx3Forms.vpaddq`). -/
def VexBin.vpaddq : VexBin where
  k _ dst a b := .vpadd .W64 dst a b
  f aw x y := BitVec.packedBinOp (simdW := aw) .W64 (· + ·) x y (by cases aw <;> decide)
  instr aw a b := Instr_PADD 64 (aw.bits : Int) a b
  rr := byWidth .VPADDQ_XMMdq_XMMdq_XMMdq .VPADDQ_YMMqq_YMMqq_YMMqq .VPADDQ_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPADDQ_XMMdq_XMMdq_MEMdq .VPADDQ_YMMqq_YMMqq_MEMqq .VPADDQ_YMMqq_YMMqq_MEMqq

theorem VexBin.vpaddq_ok : VexBin.vpaddq.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpaddq
  instr_run aw hw σ x y := by
    cases aw
    · exact (Instr_PADD_run_c σ 64 2 (by decide) x y).trans (by simp only [VexBin.vpaddq, packedBinOp_eq_lanesBinOp])
    · exact (Instr_PADD_run_c σ 64 4 (by decide) x y).trans (by simp only [VexBin.vpaddq, packedBinOp_eq_lanesBinOp])
    · exact absurd rfl hw
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPADDQ_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPADDQ_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPADDQ_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPADDQ_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show avx3Rows .vpaddq [] aw (.avx d) (.avx a) (.avx b) = _
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpaddq, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
    · simp only [avx3Rows, Avx3Forms.vpaddq, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
    · exact absurd rfl hw
  rows_m aw hw d a h16 m val := by
    show avx3Rows .vpaddq [] aw (.avx d) (.avx a) (.mem m) = _
    cases aw
    · simp only [avx3Rows, Avx3Forms.vpaddq, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
    · simp only [avx3Rows, Avx3Forms.vpaddq, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
    · exact absurd rfl hw
  rows32 _ _ _ _ _ := rfl

/-- `vpand`: `VEX.128/256.66.0F` (`Vex3Forms.vpand`). -/
def VexBin.vpand : VexBin where
  k _ dst a b := .vpand dst a b
  f _ x y := x &&& y
  instr aw a b := pure (Instr_PAND (aw.bits : Int) a b)
  rr := byWidth .VPAND_XMMdq_XMMdq_XMMdq .VPAND_YMMqq_YMMqq_YMMqq .VPAND_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPAND_XMMdq_XMMdq_MEMdq .VPAND_YMMqq_YMMqq_MEMqq .VPAND_YMMqq_YMMqq_MEMqq

theorem VexBin.vpand_ok : VexBin.vpand.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpand
  instr_run aw hw σ x y := by cases aw <;> first | exact absurd rfl hw | rfl
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPAND_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPAND_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPAND_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPAND_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show vex3Rows .vpand aw (.avx d) (.avx a) (.avx b) = _
    cases aw <;> cases d <;> cases a <;> cases b <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows_m aw hw d a h16 m val := by
    show vex3Rows .vpand aw (.avx d) (.avx a) (.mem m) = _
    cases aw <;> cases d <;> cases a <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows32 _ _ _ _ _ := rfl

/-- `vpandn`: `VEX.128/256.66.0F` (`Vex3Forms.vpandn`). -/
def VexBin.vpandn : VexBin where
  k _ dst a b := .vpandn dst a b
  f _ x y := ~~~x &&& y
  instr aw a b := pure (Instr_PANDN (aw.bits : Int) a b)
  rr := byWidth .VPANDN_XMMdq_XMMdq_XMMdq .VPANDN_YMMqq_YMMqq_YMMqq .VPANDN_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPANDN_XMMdq_XMMdq_MEMdq .VPANDN_YMMqq_YMMqq_MEMqq .VPANDN_YMMqq_YMMqq_MEMqq

theorem VexBin.vpandn_ok : VexBin.vpandn.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpandn
  instr_run aw hw σ x y := by cases aw <;> first | exact absurd rfl hw | rfl
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPANDN_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPANDN_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPANDN_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPANDN_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show vex3Rows .vpandn aw (.avx d) (.avx a) (.avx b) = _
    cases aw <;> cases d <;> cases a <;> cases b <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows_m aw hw d a h16 m val := by
    show vex3Rows .vpandn aw (.avx d) (.avx a) (.mem m) = _
    cases aw <;> cases d <;> cases a <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows32 _ _ _ _ _ := rfl

/-- `vpor`: `VEX.128/256.66.0F` (`Vex3Forms.vpor`). -/
def VexBin.vpor : VexBin where
  k _ dst a b := .vpor dst a b
  f _ x y := x ||| y
  instr aw a b := pure (Instr_POR (aw.bits : Int) a b)
  rr := byWidth .VPOR_XMMdq_XMMdq_XMMdq .VPOR_YMMqq_YMMqq_YMMqq .VPOR_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPOR_XMMdq_XMMdq_MEMdq .VPOR_YMMqq_YMMqq_MEMqq .VPOR_YMMqq_YMMqq_MEMqq

theorem VexBin.vpor_ok : VexBin.vpor.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpor
  instr_run aw hw σ x y := by cases aw <;> first | exact absurd rfl hw | rfl
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPOR_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPOR_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPOR_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPOR_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show vex3Rows .vpor aw (.avx d) (.avx a) (.avx b) = _
    cases aw <;> cases d <;> cases a <;> cases b <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows_m aw hw d a h16 m val := by
    show vex3Rows .vpor aw (.avx d) (.avx a) (.mem m) = _
    cases aw <;> cases d <;> cases a <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows32 _ _ _ _ _ := rfl

/-- `vpxor`: `VEX.128/256.66.0F` (`Vex3Forms.vpxor`). -/
def VexBin.vpxor : VexBin where
  k _ dst a b := .vpxor dst a b
  f _ x y := x ^^^ y
  instr aw a b := pure (Instr_PXOR (aw.bits : Int) a b)
  rr := byWidth .VPXOR_XMMdq_XMMdq_XMMdq .VPXOR_YMMqq_YMMqq_YMMqq .VPXOR_YMMqq_YMMqq_YMMqq
  rm := byWidth .VPXOR_XMMdq_XMMdq_MEMdq .VPXOR_YMMqq_YMMqq_MEMqq .VPXOR_YMMqq_YMMqq_MEMqq

theorem VexBin.vpxor_ok : VexBin.vpxor.Ok where
  feat _ _ _ _ := rfl
  interp_rr _ _ _ _ _ _ _ := Iff.rfl
  interp_mem _ _ _ _ _ _ _ _ hd _ := by vex_bin_interp_mem hd VexBin.vpxor
  instr_run aw hw σ x y := by cases aw <;> first | exact absurd rfl hw | rfl
  rr_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by cases aw <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPXOR_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPXOR_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw
    · exact (congrFun FormName.run_VPXOR_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPXOR_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show vex3Rows .vpxor aw (.avx d) (.avx a) (.avx b) = _
    cases aw <;> cases d <;> cases a <;> cases b <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows_m aw hw d a h16 m val := by
    show vex3Rows .vpxor aw (.avx d) (.avx a) (.mem m) = _
    cases aw <;> cases d <;> cases a <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows32 _ _ _ _ _ := rfl

end KrakenSDM.Spec
