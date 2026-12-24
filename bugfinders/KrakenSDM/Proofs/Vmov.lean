module

public import KrakenSDM.Proofs.DecodeVex
public import KrakenSDM.Proofs.SseImm
public import KrakenSDM.Proofs.AddMem
import all Kraken.Mem

open Kraken.X64

/-!
# `vmovdqu` and `vmovups`

Soundness and completeness of Kraken's AVX `vmovdqu` (`VEX.128/256.F3.0F 6F /r`, `7F /r`) and
`vmovups` (`VEX.128/256.0F 10 /r`, `11 /r`; one proof for both, over `VCopy`) for `xmm0`
to `xmm15` and `ymm0` to `ymm15`: between registers (the encoder offers both encodings; the assembler
picks the one that allows a two-byte `C5` prefix), from any memory operand in scope into a register,
and from a register to any memory operand in scope.

The spec's copy loop is Kraken's plain copy (`Instr_MOVU_run`). A VEX write of an xmm register clears
bits 128 and up of the zmm register (`Write_XMM_run_vex`), as does a write of a ymm register above bit
256 (`Write_YMM_run`); Kraken's `setAvx` does the same. Neither side checks alignment; both fault on
an unmapped memory operand. The `vvvv` field is `1111` (`vvvv_ok`), and `VexOn` gives the spec's
`CR4.OSXSAVE` and `XCR0` checks (`vex_conds`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The copy loop of `MOVU`/`MOVUP` (32-bit elements of an `n`-bit source, in order), as a fold. -/
def movuStep {n : Nat} (x : BitVec n) (r : BitVec n) (i : Nat) : BitVec n :=
  (r &&& ~~~((BitVec.allOnes 32).setWidth n <<< (i * 32))) ||| (((x >>> (i * 32)).setWidth 32).setWidth n <<< (i * 32))

theorem movuStep_getLsbD {n : Nat} (x r : BitVec n) (i j : Nat) (hj : j < n) :
    (movuStep x r i).getLsbD j = if i * 32 ≤ j ∧ j < i * 32 + 32 then x.getLsbD j else r.getLsbD j := by
  simp only [movuStep, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
  by_cases h1 : j < i * 32
  · simp [h1, Nat.not_le.mpr h1]
  · by_cases h2 : j - i * 32 < 32
    · have : i * 32 + (j - i * 32) = j := by omega
      simp [h1, h2, this, show i * 32 ≤ j by omega, show j < i * 32 + 32 by omega, show j - i * 32 < n by omega]
    · simp [h1, h2, show ¬ j < i * 32 + 32 by omega]

theorem foldl_movuStep {n : Nat} (x : BitVec n) (k : Nat) (j : Nat) (hj : j < n) :
    ((List.range k).foldl (movuStep x) 0#n).getLsbD j = (decide (j < k * 32) && x.getLsbD j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, movuStep_getLsbD _ _ _ _ hj, ih]
    by_cases h1 : k * 32 ≤ j ∧ j < k * 32 + 32
    · simp [h1, show j < (k + 1) * 32 by omega]
    · simp only [h1, ite_false]
      by_cases h2 : j < k * 32
      · simp [h2, show j < (k + 1) * 32 by omega]
      · simp [h2, show ¬ j < (k + 1) * 32 by omega]

theorem foldl_setSlice_movu {n : Nat} (x : BitVec n) :
    ∀ (l : List Nat) (r : BitVec n),
      l.foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + (i : Int)) * 32) 32
          (Sliceable.slice (⟨n, x⟩ : Bits) (((0 : Int) + (i : Int)) * 32) 32)) ⟨n, r⟩ =
        ⟨n, l.foldl (movuStep x) r⟩
  | [], _ => rfl
  | i :: l, r => by
    simp only [List.foldl_cons]
    rw [← foldl_setSlice_movu x l]
    congr 1
    simp only [Isa.setSlice_mk, Sliceable.slice_mk, movuStep]
    have h1 : (((0 : Int) + (i : Int)) * 32).toNat = i * 32 := by omega
    rw [h1]
    rfl

/-- The spec's `MOVU` copy loop returns its operand, at any width that is a multiple of 32. -/
theorem Instr_MOVU_run (σ : St) (k : Nat) (x : BitVec (k * 32)) :
    (Instr_MOVU 32 ((k * 32 : Nat) : Int) ⟨k * 32, x⟩).run σ = .ok (⟨k * 32, x⟩, σ) := by
  have hk : Isa.div ((k * 32 : Nat) : Int) 32 = .ok (k : Int) := by
    simp only [Isa.div, show (0 ≤ ((k * 32 : Nat) : Int) ∧ (0 : Int) < 32) from ⟨by omega, by decide⟩]
    congr 1; push_cast; simp
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * 32 : Nat) : Int) = ⟨k * 32, 0#(k * 32)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_MOVU, run_bind, hk, run_lift_ok, Outcome.bind, hr, hz]
  simp only [forIn_pure_yield_M, run_pure, Outcome.bind]
  rw [foldl_setSlice_movu]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [foldl_movuStep x k j hj]; simp [hj]

/-- The state after a VEX instruction writes `v`, zero-extended, to vector register `d`, ending at `nip`. -/
def vexPost (d : RegMm) (v : BitVec 512) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    zmm := update σ.zmm d.fin v
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem vex_rel {w : AvxWidth} (r : AvxReg w) (v : w.type) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (V : BitVec 512) (hV : (s.zmms.set r v).get512 r.base = V)
    (hk : ∀ q, q ≠ r.base → (s.zmms.set r v).get512 q = s.zmms.get512 q) :
    Inv (vexPost r.base V σ pc.toBitVec) ∧ Rel ⟨s.setAvxReg r v, pc⟩ (vexPost r.base V σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, { hrel with zmm := fun q => ?_, pc := rfl }⟩
  simp only [vexPost, MachineData.setAvxReg, update, RegMm.fin_inj]
  by_cases hq : q = r.base
  · subst hq; simp [hV]
  · simp [hq, hk q hq, hrel.zmm]

/-- The VEX moves proved here, `vmovdqu` and `vmovups`: their forms run the same code (the spec's
`MOVU` and `MOVUP` loops are the same), and Kraken's semantics are the same, so one proof covers both. -/
inductive VCopy | dqu | ups

/-- The operation, the xmm forms and the ymm forms of a `VCopy`. -/
def VCopy.op : VCopy → {w : AvxWidth} → AvxDst w → AvxRegOrMem w → AvxOperation w
  | .dqu, _, d, s => .vmovdqu d s
  | .ups, _, d, s => .vmovups d s
def VCopy.x : VCopy → VexMov | .dqu => .vmovdqu128 | .ups => .vmovups128
def VCopy.y : VCopy → VexMov | .dqu => .vmovdqu256 | .ups => .vmovups256

/-- On the shapes VEX reaches, the rows are the VEX rows (`vmovups` has EVEX rows elsewhere). -/
theorem VCopy.rows_eq (c : VCopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val)
    (h : VexMov.rows c.x c.y w dst src ≠ []) :
    rows (.avx .W64 w (c.op dst src)) val = VexMov.rows c.x c.y w dst src := by
  cases c
  · change vmovdquRows w dst src = _
    rw [vmovdquRows]
    split
    · rename_i heq; exact absurd heq h
    · rfl
  · change vmovupsRows w dst src = _
    rw [vmovupsRows]
    split
    · rename_i heq; exact absurd heq h
    · rfl

theorem VCopy.run_eq [Labels] (c : VCopy) {a : Width} {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w)
    (st : MachineData) (p : Std.Rco Int64) :
    Kraken.run (.avx a w (c.op dst src)) st p = Kraken.run (.avx a w (.vmovdqu dst src)) st p := by
  cases c <;> rfl

theorem VCopy.run_x_load (c : VCopy) : FormName.run c.x.load = Form.VMOVDQU_XMMdq_MEMdq := by
  cases c
  · exact FormName.run_VMOVDQU_XMMdq_MEMdq
  · exact FormName.run_VMOVUPS_XMMdq_MEMdq
theorem VCopy.run_x_store (c : VCopy) : FormName.run c.x.store = Form.VMOVDQU_MEMdq_XMMdq := by
  cases c
  · exact FormName.run_VMOVDQU_MEMdq_XMMdq
  · exact FormName.run_VMOVUPS_MEMdq_XMMdq
theorem VCopy.run_y_load (c : VCopy) : FormName.run c.y.load = Form.VMOVDQU_YMMqq_MEMqq := by
  cases c
  · exact FormName.run_VMOVDQU_YMMqq_MEMqq
  · exact FormName.run_VMOVUPS_YMMqq_MEMqq
theorem VCopy.run_y_store (c : VCopy) : FormName.run c.y.store = Form.VMOVDQU_MEMqq_YMMqq := by
  cases c
  · exact FormName.run_VMOVDQU_MEMqq_YMMqq
  · exact FormName.run_VMOVUPS_MEMqq_YMMqq
theorem VCopy.run_x_rrLoad (c : VCopy) : FormName.run c.x.rrLoad = Form.VMOVDQU_XMMdq_XMMdq_6F := by
  cases c
  · exact FormName.run_VMOVDQU_XMMdq_XMMdq_6F
  · exact FormName.run_VMOVUPS_XMMdq_XMMdq_10
theorem VCopy.run_x_rrStore (c : VCopy) : FormName.run c.x.rrStore = Form.VMOVDQU_XMMdq_XMMdq_7F := by
  cases c
  · exact FormName.run_VMOVDQU_XMMdq_XMMdq_7F
  · exact FormName.run_VMOVUPS_XMMdq_XMMdq_11
theorem VCopy.run_y_rrLoad (c : VCopy) : FormName.run c.y.rrLoad = Form.VMOVDQU_YMMqq_YMMqq_6F := by
  cases c
  · exact FormName.run_VMOVDQU_YMMqq_YMMqq_6F
  · exact FormName.run_VMOVUPS_YMMqq_YMMqq_10
theorem VCopy.run_y_rrStore (c : VCopy) : FormName.run c.y.rrStore = Form.VMOVDQU_YMMqq_YMMqq_7F := by
  cases c
  · exact FormName.run_VMOVDQU_YMMqq_YMMqq_7F
  · exact FormName.run_VMOVUPS_YMMqq_YMMqq_11

/-- The body both register-to-register `vmovdqu xmm` forms share, reading `src` and writing `dst`. -/
def vmovdquRR128 (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_XMM src 128)
  if (Logic.not (Logic.and (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_MOVU 32 128 v)
  Write_XMM dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem vmovdqu_form_6F (d : Decode) : Form.VMOVDQU_XMMdq_XMMdq_6F d =
    vmovdquRR128 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem vmovdqu_form_7F (d : Decode) : Form.VMOVDQU_XMMdq_XMMdq_7F d =
    vmovdquRR128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The VEX context with `VEX.vvvv` unused (`1111`) passes the forms' `vvvv` check. -/
theorem vvvv_ok : (Logic.not (Logic.and (IsaEq.eq (Logic.not (Sliceable.slice (Isa.bv 4 0) (3 : Int) (1 : Int))) (Isa.bv 1 0x1))
      (IsaEq.eq (Logic.not (Sliceable.slice (Isa.bv 4 0) (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) = false := by decide

/-- The spec's register-to-register `vmovdqu xmm`, either form, from `XMM s` to `XMM d`, for a decode
with a VEX context whose `vvvv` is unused. -/
theorem vmovdquRR128_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (hc : dc.context.vvvv = Isa.bv 4 0) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (vmovdquRR128 (xidx s.num) (xidx d.num) dc)).run σ =
      .ok ((), vexPost d (((σ.zmm s.fin).setWidth 128).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vmovdquRR128, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ s hs, Outcome.bind, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [show (128 : Int) = ((4 * 32 : Nat) : Int) from rfl, Instr_MOVU_run _ 4]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `vmovdqu xmm, xmm`: `VEX.128.F3.0F 6F /r` with the destination in
`ModRM.reg`, or `7F /r` with it in `ModRM.r/m`, laid out as `decodeForm_run_vex` needs. -/
theorem encode_vmov_rr128 (c : VCopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
      ((e.form = c.x.rrLoad ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = c.x.rrStore ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [VCopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])] at hr
  simp only [VexMov.rows, VexMov.rowsRR] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  refine ⟨hd, hs, ?_⟩
  cases c <;>
    simp only [VCopy.x, VexMov.vmovdqu128, VexMov.vmovups128] at hr ⊢ <;>
    rcases hr with rfl | rfl
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]

/-- Kraken's `vmovdqu xmm, xmm`. -/
theorem interp_vmov_rr128 [Labels] (c : VCopy) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxReg (.xmm d) (st.zmms.get (.xmm s)), p.upper⟩ := by
  cases c <;> exact Iff.rfl

theorem vmov_feature (c : VCopy) {a : Width} {aw : AvxWidth} (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx a aw (c.op dst src)).features ≤ F → ∀ σ, Inv σ F → VexOn σ :=
  vex_feature _ (by cases c <;> rfl)

/-- Kraken's `vmovdqu xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`: both copy
the low 128 bits and clear bits 128 and up of the destination. -/
theorem vmov_rr128_matches (c : VCopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_stepVex _ _ (vmov_feature c _ _)
    (fun p choice e he => (encode_vmov_rr128 c d s hd hs choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hs, hlen, -, hvv, hf⟩ := encode_vmov_rr128 c d s hd hs choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.xmm d) (s₀.zmms.get (.xmm s)) s₀ σ p.upper _ hinv hrel
    (((σ.zmm s.fin).setWidth 128).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, RegZmms.get_xmm, hrel.zmm])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hc : (e.decodeV e.vexF p.lower.toBitVec σ.ds).context.vvvv = Isa.bv 4 0 := by
    simp only [Enc.decodeV, ctxV, hvv]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), vexPost d (((σ.zmm s.fin).setWidth 128).setWidth 512) σ p.upper.toBitVec) := by
    rw [← vmovdquRR128_run d s hd hs σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds) hc rfl rfl _
      (by rw [← hu]; rfl)]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAtV, hf, VCopy.run_x_rrLoad, VCopy.run_x_rrStore,
        vmovdqu_form_6F, vmovdqu_form_7F] <;> congr 3
    all_goals first
      | (simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [ctxV, hB]) rfl rfl)
      | simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmov_rr128 c d s s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), vexPost d (((σ.zmm s.fin).setWidth 128).setWidth 512) σ p.upper.toBitVec)

/-- The body both register-to-register `vmovdqu ymm` forms share, reading `src` and writing `dst`. -/
def vmovdquRR256 (src dst : Bits) (d : Decode) : M Unit := do
  let v := (← Read_YMM src)
  if (Logic.not (Logic.and (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (3 : Int) (1 : Int))) (Isa.bv 1 0x1))
      (IsaEq.eq (Logic.not (Sliceable.slice d.context.vvvv (0 : Int) (3 : Int))) (Isa.bv 3 0x7)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_MOVU 32 256 v)
  Write_YMM dst result

theorem vmovdqu_form_6F_256 (d : Decode) : Form.VMOVDQU_YMMqq_YMMqq_6F d =
    vmovdquRR256 (Calculate_RM d.mod d.rm d.context) ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) d := rfl

theorem vmovdqu_form_7F_256 (d : Decode) : Form.VMOVDQU_YMMqq_YMMqq_7F d =
    vmovdquRR256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (Calculate_RM d.mod d.rm d.context) d := rfl

/-- The spec's register-to-register `vmovdqu ymm`, either form, from `YMM s` to `YMM d`. -/
theorem vmovdquRR256_run (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (hc : dc.context.vvvv = Isa.bv 4 0) (hl : dc.context.lock_prefix_present = false)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (vmovdquRR256 (xidx s.num) (xidx d.num) dc)).run σ =
      .ok ((), vexPost d (((σ.zmm s.fin).setWidth 256).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vmovdquRR256, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_YMM_run _ hτ s hs, Outcome.bind, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show (256 : Int) = ((8 * 32 : Nat) : Int) from rfl, Instr_MOVU_run _ 8]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_YMM_run _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem encode_vmov_rr256 (c : VCopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.avx (.ymm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
      ((e.form = c.y.rrLoad ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = c.y.rrStore ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [VCopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])] at hr
  simp only [VexMov.rows, VexMov.rowsRR] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, and_self, and_true, and_false, ite_true, ite_false, List.mem_cons, List.not_mem_nil,
      or_false] at hr
  refine ⟨hd, hs, ?_⟩
  cases c <;>
    simp only [VCopy.y, VexMov.vmovdqu256, VexMov.vmovups256] at hr ⊢ <;>
    rcases hr with rfl | rfl
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]
  · have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl)
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    refine ⟨?_, hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [Fields.vexBytes]

theorem RegZmms.get_ymm (z : RegZmms) (r : RegMm) : z.get (.ymm r) = (z.get512 r).setWidth 256 := by
  simp [RegZmms.get, AvxReg.base, BitVec.take, extractLsb'_zero]

/-- Kraken's `vmovdqu ymm, ymm` matches Intel's spec in both encodings, for `ymm0` to `ymm15`: both copy
the low 256 bits and clear bits 256 and up of the destination. -/
theorem vmov_rr256_matches (c : VCopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.avx (.ymm s)))) := by
  refine matches_of_stepVex _ _ (vmov_feature c _ _)
    (fun p choice e he => (encode_vmov_rr256 c d s hd hs choice _ e he).2.2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hs, hlen, -, hvv, hf⟩ := encode_vmov_rr256 c d s hd hs choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vex_rel (.ymm d) (s₀.zmms.get (.ymm s)) s₀ σ p.upper _ hinv hrel
    (((σ.zmm s.fin).setWidth 256).setWidth 512)
    (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512, RegZmms.get_ymm, hrel.zmm])
    (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
  have hc : (e.decodeV e.vexF p.lower.toBitVec σ.ds).context.vvvv = Isa.bv 4 0 := by
    simp only [Enc.decodeV, ctxV, hvv]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      .ok ((), vexPost d (((σ.zmm s.fin).setWidth 256).setWidth 512) σ p.upper.toBitVec) := by
    rw [← vmovdquRR256_run d s hd hs σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds) hc rfl _
      (by rw [← hu]; rfl)]
    rcases hf with ⟨hf, hrm, hR, hB⟩ | ⟨hf, hrm, hR, hB⟩ <;>
      simp only [Sdm.runAtV, hf, VCopy.run_y_rrLoad, VCopy.run_y_rrStore,
        vmovdqu_form_6F_256, vmovdqu_form_7F_256] <;> congr 3
    all_goals first
      | (simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [ctxV, hB]) rfl rfl)
      | simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => by cases c <;> exact Iff.rfl⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), vexPost d (((σ.zmm s.fin).setWidth 256).setWidth 512) σ p.upper.toBitVec)

/-- What the encoder gives for a VEX row with a register `n` in `ModRM.reg` and memory operand `m` in
`ModRM.r/m`, and `VEX.vvvv` unused. -/
theorem encode_vex_mem_row (val : Val) (wide : Bool) (f : FormName) (n : Nat) (hn : n < 16) (m : AddrExpr)
    (hdig : f.digits = []) (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none)
    (hmem : f.encoding.memory = true) (e : Enc)
    (he : (vexRow f 0 [.reg n false false, .rmMem m]).encode val wide = some e) :
    e.form = f ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, n % 8, rm) ∧ e.fields.rexR = n / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  have hl := vexRow_layout _ _ _ _ _ e he hok (by decide) (by simp [Place.ok, hn]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hmem])
  simp only [Row.encode, vexRow, hdig, List.nil_append] at he
  cases hm : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hm] at he
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hm).1
    simp only [List.foldlM, Place.apply, hm, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at he
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at he
    cases he
    refine ⟨rfl, hl, rfl, md, rm, b, x, tail, rfl, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes
    split <;> simp <;> omega

/-- An `n`-byte unaligned read, for the sizes of the VEX moves (16 and 32 bytes), where Kraken's load
succeeds. -/
theorem Logical_Mem_Read_detNu (n : Nat) (hn : n = 16 ∨ n = 32) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (i : Int)
    (hload : Mem.loadInt st.data.dmem a n = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) .Memory_Read .Explicitly_Unaligned).run σ).Det
      (⟨8 * n, BitVec.ofInt (8 * n) i⟩, σ) := by
  have hn0 : 0 < n := by omega
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a n hn0 i hload
  rw [← hr.mem] at hload
  rw [Logical_Mem_Read_unaligned σ h seg hseg a n hn0 _]
  exact Logical_Mem_Read_det_sz σ h seg hseg a n hn0 (by rcases hn with rfl | rfl <;> decide) .Memory_Read
    (by decide) i hload hl0 hln

theorem Logical_Mem_Read_faultNu (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ ∃ i, Mem.loadInt st.data.dmem a n = some i) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) .Memory_Read .Explicitly_Unaligned).run σ).All P := by
  rw [Logical_Mem_Read_unaligned σ h seg hseg a n hn0 _]
  cases hl : Mem.loadInt st.data.dmem a n with
  | some i => exact absurd ⟨i, hl⟩ hQ
  | none => exact Logical_Mem_Read_fault σ h seg hseg a n hn0 _ (hr.mem ▸ hl) P

theorem Logical_Mem_Write_detNu (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (j : Int)
    (hload : Mem.loadInt st.data.dmem a n = some j) (v : BitVec (8 * n)) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Unaligned).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes n v) }) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a n hn0 j hload
  rw [← hr.mem] at hload
  rw [Logical_Mem_Write_unaligned σ h seg hseg a n hn0 v]
  exact Logical_Mem_Write_det σ h seg hseg a n hn0 j hload hl0 hln v

theorem Logical_Mem_Write_faultNu (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (v : BitVec (8 * n)) (P : Unit × St → Prop)
    (hQ : ¬ ∃ j, Mem.loadInt st.data.dmem a n = some j) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Unaligned).run σ).All P := by
  rw [Logical_Mem_Write_unaligned σ h seg hseg a n hn0 v]
  cases hl : Mem.loadInt st.data.dmem a n with
  | some j => exact absurd ⟨j, hl⟩ hQ
  | none => exact Logical_Mem_Write_fault σ h seg hseg a n hn0 (hr.mem ▸ hl) v P

/-- Kraken's state after an `n`-byte store of `v` at `A`. -/
def storeKN (n : Nat) (A : BitVec 64) (v : BitVec (8 * n)) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with dmem := Mem.storeInt s.dmem A n v.toInt }, pc⟩

/-- The spec's state after an `n`-byte store of `v` at `A`, ending at `nip`. -/
def storeNPost (n : Nat) (A : BitVec 64) (v : BitVec (8 * n)) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes A (wbytes n v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem storeN_rel (n : Nat) (A : BitVec 64) (v : BitVec (8 * n)) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A n = some j) :
    Inv (storeNPost n A v σ pc.toBitVec) ∧ Rel (storeKN n A v s pc) (storeNPost n A v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, { hrel with pc := rfl, mem := ?_, memLow := ?_ }⟩
  · simp only [storeNPost, storeKN, Mem.storeInt, hrel.mem]; exact congrArg _ (wbytes_eq n v)
  · simp only [storeKN, Mem.storeInt]
    exact low_storeBytes s.dmem hrel.memLow A n j hload _ (Int.toBytes_length _ _)

/-- The rows of `vmovdqu` from memory (`load`) or to memory. -/
theorem rows_vmov_load128 (c : VCopy) (d : RegMm) (m : AddrExpr) (val : Val) (hd : d.num < 16) :
    rows (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.mem m))) val =
      if d.num < 16 then [vexRow c.x.load 0 [.reg d.num false false, .rmMem m]] else [] := by
  rw [VCopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsLoad, VexMov.rowsStore, hd])]; rfl
theorem rows_vmov_store128 (c : VCopy) (m : AddrExpr) (s : RegMm) (val : Val) (hs : s.num < 16) :
    rows (.avx .W64 .W128 (c.op (.mem m) (.avx (.xmm s)))) val =
      if s.num < 16 then [vexRow c.x.store 0 [.reg s.num false false, .rmMem m]] else [] := by
  rw [VCopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsLoad, VexMov.rowsStore, hs])]; rfl
theorem rows_vmov_load256 (c : VCopy) (d : RegMm) (m : AddrExpr) (val : Val) (hd : d.num < 16) :
    rows (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.mem m))) val =
      if d.num < 16 then [vexRow c.y.load 0 [.reg d.num false false, .rmMem m]] else [] := by
  rw [VCopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsLoad, VexMov.rowsStore, hd])]; rfl
theorem rows_vmov_store256 (c : VCopy) (m : AddrExpr) (s : RegMm) (val : Val) (hs : s.num < 16) :
    rows (.avx .W64 .W256 (c.op (.mem m) (.avx (.ymm s)))) val =
      if s.num < 16 then [vexRow c.y.store 0 [.reg s.num false false, .rmMem m]] else [] := by
  rw [VCopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsLoad, VexMov.rowsStore, hs])]; rfl

/-- What `encode` gives for an instruction whose only row, for `r` among registers 0 to 15, is VEX
form `f` with `r` in `ModRM.reg` and the memory operand in `ModRM.r/m`. -/
theorem encode_vex_mem (f : FormName) (r : RegMm) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc) (i : Instr)
    (hrows : rows i val = if r.num < 16 then [vexRow f 0 [.reg r.num false false, .rmMem m]] else [])
    (hdig : f.digits = []) (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none)
    (hmem : f.encoding.memory = true) (he : encode i choice val = some e) :
    r.num < 16 ∧ e.form = f ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r.num % 8, rm) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨rw', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hrows] at hr
  by_cases hd : r.num < 16 <;>
    simp only [hd, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  obtain ⟨h1, h2, h3, h4⟩ := encode_vex_mem_row val wide f r.num hd m hdig hok hmod hmem e hm
  exact ⟨hd, h1, h2, h3, wide, h4⟩

/-- The VEX rows of the moves carry no `67`. -/
theorem VexMov.rows_withAsz_false (x y : VexMov) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) :
    (VexMov.rows x y w dst src).map (·.withAsz false) = VexMov.rows x y w dst src := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [VexMov.rows, VexMov.rowsRR, VexMov.rowsLoad, VexMov.rowsStore] <;> (try split) <;> rfl

/-- The rows of `vmovdqu` and `vmovups` at a 32-bit address size: those at 64 bits with a `67`
(`rows32`). -/
theorem VCopy.rows32 (c : VCopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val) :
    rows (.avx .W32 w (c.op dst src)) val =
      KrakenSDM.Spec.rows32 (avxMem? dst src) (rows (.avx .W64 w (c.op dst src)) val) := by
  cases c <;> rfl

/-- The rows of a VEX move at address size `a` (`vmovdqu` only at 32 bits), on a shape VEX reaches:
the VEX rows, with a `67` at 32 bits. -/
theorem vmov_rowsA (c : VCopy) {a : Width} (haw : AddrW a) {w : AvxWidth}
    (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val) (hv : VexMov.rows c.x c.y w dst src ≠ []) (q : Row)
    (hq : q ∈ rows (.avx a w (c.op dst src)) val) :
    q ∈ (VexMov.rows c.x c.y w dst src).map (·.withAsz (a == .W32)) := by
  rcases haw with rfl | rfl
  · rw [VCopy.rows32 c dst src val, VCopy.rows_eq c dst src val hv] at hq; unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [VCopy.rows_eq c dst src val hv] at hq
    show q ∈ (VexMov.rows c.x c.y w dst src).map (·.withAsz false)
    rw [VexMov.rows_withAsz_false]; exact hq

theorem vmov_load128_rowsA (c : VCopy) {a : Width} (haw : AddrW a) (d : RegMm)
    (m : AddrExpr) (val : Val) (hd : d.num < 16) :
    ∀ q ∈ rows (.avx a .W128 (c.op (.avx (.xmm d)) (.mem m))) val,
      q = (vexRow c.x.load 0 [.reg d.num false false, .rmMem m]).withAsz (a == .W32) ∧ d.num < 16 := fun q hq => by
  have := vmov_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsLoad, hd]) q hq
  simp only [VexMov.rows, VexMov.rowsLoad, hd, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hd⟩
theorem vmov_store128_rowsA (c : VCopy) {a : Width} (haw : AddrW a) (m : AddrExpr)
    (s : RegMm) (val : Val) (hs : s.num < 16) :
    ∀ q ∈ rows (.avx a .W128 (c.op (.mem m) (.avx (.xmm s)))) val,
      q = (vexRow c.x.store 0 [.reg s.num false false, .rmMem m]).withAsz (a == .W32) ∧ s.num < 16 := fun q hq => by
  have := vmov_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsStore, hs]) q hq
  simp only [VexMov.rows, VexMov.rowsStore, hs, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hs⟩
theorem vmov_load256_rowsA (c : VCopy) {a : Width} (haw : AddrW a) (d : RegMm)
    (m : AddrExpr) (val : Val) (hd : d.num < 16) :
    ∀ q ∈ rows (.avx a .W256 (c.op (.avx (.ymm d)) (.mem m))) val,
      q = (vexRow c.y.load 0 [.reg d.num false false, .rmMem m]).withAsz (a == .W32) ∧ d.num < 16 := fun q hq => by
  have := vmov_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsLoad, hd]) q hq
  simp only [VexMov.rows, VexMov.rowsLoad, hd, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hd⟩
theorem vmov_store256_rowsA (c : VCopy) {a : Width} (haw : AddrW a) (m : AddrExpr)
    (s : RegMm) (val : Val) (hs : s.num < 16) :
    ∀ q ∈ rows (.avx a .W256 (c.op (.mem m) (.avx (.ymm s)))) val,
      q = (vexRow c.y.store 0 [.reg s.num false false, .rmMem m]).withAsz (a == .W32) ∧ s.num < 16 := fun q hq => by
  have := vmov_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsStore, hs]) q hq
  simp only [VexMov.rows, VexMov.rowsStore, hs, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hs⟩

/-- `encode_vex_mem_row` with a `67` if `a`. -/
theorem encode_vex_mem_rowA (val : Val) (wide : Bool) (f : FormName) (n : Nat) (hn : n < 16) (m : AddrExpr)
    (hdig : f.digits = []) (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none)
    (hmem : f.encoding.memory = true) (a : Bool) (e : Enc)
    (he : ((vexRow f 0 [.reg n false false, .rmMem m]).withAsz a).encode val wide = some e) :
    e.form = f ∧ VexLayoutA e ∧ e.fields.asz = a ∧ e.vexF.vvvv = 0 ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, n % 8, rm) ∧ e.fields.rexR = n / 8 ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨hl, ha⟩ := vexRow_layoutA _ _ _ _ _ a e he hok (by decide) (by simp [Place.ok, hn]) rfl
    (by simp [hdig, hmod, Place.shape, Covers]) (fun _ => by simp [Place.kind, hmem])
  simp only [Row.encode, Row.withAsz, vexRow, hdig, List.nil_append] at he
  cases hm : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hm] at he
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hm).1
    simp only [List.foldlM, Place.apply, hm, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at he
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at he
    cases he
    refine ⟨rfl, hl, ha, rfl, md, rm, b, x, tail, rfl, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp <;> omega

/-- `encode_vex_mem` for an instruction whose rows are the one VEX row with a `67` if `a`. -/
theorem encode_vex_memA (f : FormName) (r : RegMm) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc) (i : Instr)
    (a : Bool) (hrows : ∀ q ∈ rows i val, q = (vexRow f 0 [.reg r.num false false, .rmMem m]).withAsz a ∧ r.num < 16)
    (hdig : f.digits = []) (hok : f.encoding.vexOk = true) (hmod : f.encoding.modrm = some none)
    (hmem : f.encoding.memory = true) (he : encode i choice val = some e) :
    r.num < 16 ∧ e.form = f ∧ VexLayoutA e ∧ e.fields.asz = a ∧ e.vexF.vvvv = 0 ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r.num % 8, rm) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨q, hq, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨rfl, hd⟩ := hrows q hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := encode_vex_mem_rowA val wide f r.num hd m hdig hok hmod hmem a e hm
  exact ⟨hd, h1, h2, h3, h4, wide, h5⟩

/-- What `vmovdqu xmm, mem` does after the read. -/
def vmovLoadTail128 (d : RegMm) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_MOVU 32 128 v
  Write_XMM (xidx d.num) r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vmovLoadTail128_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (nip : BitVec 64)
    (v : BitVec (8 * 16)) :
    (vmovLoadTail128 d nip ⟨8 * 16, v⟩).run (resetStep σ) = .ok ((), vexPost d (v.setWidth 512) σ nip) := by
  simp only [vmovLoadTail128, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show (128 : Int) = ((4 * 32 : Nat) : Int) from rfl, Instr_MOVU_run _ 4]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_XMM_run_vex _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `vmovdqu xmm, mem`, up to the memory read. -/
theorem VMOVDQU_LOAD128_step (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQU_XMMdq_MEMdq dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
          (vmovLoadTail128 d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQU_XMMdq_MEMdq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vmovLoadTail128]

/-- Kraken's `vmovdqu xmm, mem`: the load must succeed, at any alignment. -/
theorem interp_vmov_load128 [Labels] (c : VCopy) (a : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W128 (c.op (.avx (.xmm d)) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩ := by
  rw [VCopy.run_eq]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 16 with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `vmovdqu xmm, mem` matches Intel's spec, for registers 0 to 15 and every memory
operand in scope: neither checks alignment, both fault when the address is unmapped, and both clear the
destination's bits from 128 up. -/
theorem vmov_load128_matchesA (c : VCopy) {a : Width} (haw : AddrW a) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx a .W128 (c.op (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vmov_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.x.load d m choice _ e _ (a == .W32) (vmov_load128_rowsA c haw d m _ hd) (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl)
      (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.x.load d m choice _ e _ (a == .W32) (vmov_load128_rowsA c haw d m _ hd) (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVDQU_LOAD128_step d σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) rfl rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
        (vmovLoadTail128 d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform, VCopy.run_x_load]; exact hstep
  have hK := interp_vmov_load128 c a d m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_faultNu 16 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel)
      seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := vex_rel (.xmm d) (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel ((BitVec.ofInt 128 i).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d ((BitVec.ofInt 128 i).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_detNu 16 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A i hl).bind_det
        (f := fun r => (vmovLoadTail128 d p.upper.toBitVec r.1).run r.2)
        (b := ((), vexPost d ((BitVec.ofInt 128 i).setWidth 512) σ p.upper.toBitVec))
        (by rw [vmovLoadTail128_run d hd σ hinv hv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem vmov_load128_matches (c : VCopy) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.mem m))) :=
  vmov_load128_matchesA c (.inr rfl) d hd m

/-- The spec's `vmovdqu mem, xmm`, up to the store. -/
theorem VMOVDQU_STORE128_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx s.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQU_MEMdq_XMMdq dc)).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨8 * 16, (σ.zmm s.fin).setWidth (8 * 16)⟩ .Explicitly_Unaligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQU_MEMdq_XMMdq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show (128 : Int) = ((4 * 32 : Nat) : Int) from rfl, Instr_MOVU_run _ 4]
  simp only [Outcome.bind, stepTail]
  rfl

/-- Kraken's `vmovdqu mem, xmm`: the address must be mapped, at any alignment. -/
theorem interp_vmov_store128 [Labels] (c : VCopy) (a : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W128 (c.op (.mem m) (.avx (.xmm s)))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 16 = some j) ∧
        post (storeKN 16 (memAddrA a st.regs.get64 p.upper.toBitVec m dp) (st.zmms.get (.xmm s)) st p.upper) := by
  rw [VCopy.run_eq]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.storeAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_write_access]
  cases hl : Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 16 with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `vmovdqu mem, xmm` matches Intel's spec, for registers 0 to 15 and every memory
operand in scope: neither checks alignment, and both fault when the address is unmapped. -/
theorem vmov_store128_matchesA (c : VCopy) {a : Width} (haw : AddrW a) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx a .W128 (c.op (.mem m) (.avx (.xmm s)))) := by
  refine matches_of_faultVexA _ _ (vmov_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.x.store s m choice _ e _ (a == .W32) (vmov_store128_rowsA c haw m s _ hs) (by cases c <;> rfl) (by cases c <;> decide)
      (by cases c <;> rfl) (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hs, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.x.store s m choice _ e _ (a == .W32) (vmov_store128_rowsA c haw m s _ hs) (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVDQU_STORE128_step s hs σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth (8 * 16) = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  generalize hv' : s₀.zmms.get (.xmm s) = v at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨8 * 16, v⟩ .Explicitly_Unaligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtVA, hform, VCopy.run_x_store]; exact hstep
  refine ⟨∃ j, Mem.loadInt s₀.dmem A 16 = some j, false,
    fun _ => storeNPost 16 A v σ p.upper.toBitVec, fun _ => storeKN 16 A v s₀ p.upper, fun post => ?_,
    fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩
  · rw [interp_vmov_store128 c a m s s₀ p dp hdp post, hA, hv']; simp [Pick.all]
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_faultNu 16 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv)
      (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := storeN_rel 16 A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_detNu 16 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), storeNPost 16 A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem vmov_store128_matches (c : VCopy) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (c.op (.mem m) (.avx (.xmm s)))) :=
  vmov_store128_matchesA c (.inr rfl) m s hs

/-- What `vmovdqu ymm, mem` does after the read. -/
def vmovLoadTail256 (d : RegMm) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_MOVU 32 256 v
  Write_YMM (xidx d.num) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vmovLoadTail256_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (nip : BitVec 64)
    (v : BitVec (8 * 32)) :
    (vmovLoadTail256 d nip ⟨8 * 32, v⟩).run (resetStep σ) = .ok ((), vexPost d (v.setWidth 512) σ nip) := by
  simp only [vmovLoadTail256, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show (256 : Int) = ((8 * 32 : Nat) : Int) from rfl, Instr_MOVU_run _ 8]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Write_YMM_run _ (popStart_inv σ _ h) hv d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `vmovdqu ymm, mem`, up to the memory read. -/
theorem VMOVDQU_LOAD256_step (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false) (_hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQU_YMMqq_MEMqq dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 256 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
          (vmovLoadTail256 d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQU_YMMqq_MEMqq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, Outcome.bind_assoc, vmovLoadTail256]

/-- Kraken's `vmovdqu ymm, mem`: the load must succeed, at any alignment. -/
theorem interp_vmov_load256 [Labels] (c : VCopy) (a : Width) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W256 (c.op (.avx (.ymm d)) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 32 = some i ∧
        post ⟨st.setAvxReg (.ymm d) (BitVec.ofInt 256 i), p.upper⟩ := by
  rw [VCopy.run_eq]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 32 with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `vmovdqu ymm, mem` matches Intel's spec, for registers 0 to 15 and every memory
operand in scope: neither checks alignment, both fault when the address is unmapped, and both clear the
destination's bits from 256 up. -/
theorem vmov_load256_matchesA (c : VCopy) {a : Width} (haw : AddrW a) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx a .W256 (c.op (.avx (.ymm d)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vmov_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.y.load d m choice _ e _ (a == .W32) (vmov_load256_rowsA c haw d m _ hd) (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl)
      (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.y.load d m choice _ e _ (a == .W32) (vmov_load256_rowsA c haw d m _ hd) (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVDQU_LOAD256_step d σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) rfl rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 256 .Memory_Read .Explicitly_Unaligned).run (resetStep σ)).bind fun r =>
        (vmovLoadTail256 d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform, VCopy.run_y_load]; exact hstep
  have hK := interp_vmov_load256 c a d m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (∃ i, Mem.loadInt s₀.dmem A 32 = some i) →
      ¬ (Sdm.runAtVA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_faultNu 32 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel)
      seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 32 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := vex_rel (.ymm d) (BitVec.ofInt 256 i) s₀ σ p.upper _ hinv hrel ((BitVec.ofInt 256 i).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d ((BitVec.ofInt 256 i).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.ymm d) (BitVec.ofInt 256 i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · have hdet := (Logical_Mem_Read_detNu 32 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A i hl).bind_det
        (f := fun r => (vmovLoadTail256 d p.upper.toBitVec r.1).run r.2)
        (b := ((), vexPost d ((BitVec.ofInt 256 i).setWidth 512) σ p.upper.toBitVec))
        (by rw [vmovLoadTail256_run d hd σ hinv hv _ _]; rfl)
      rw [hrun]
      exact hdet.all P

theorem vmov_load256_matches (c : VCopy) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.mem m))) :=
  vmov_load256_matchesA c (.inr rfl) d hd m

/-- The spec's `vmovdqu mem, ymm`, up to the store. -/
theorem VMOVDQU_STORE256_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx s.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQU_MEMqq_YMMqq dc)).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨8 * 32, (σ.zmm s.fin).setWidth (8 * 32)⟩ .Explicitly_Unaligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQU_MEMqq_YMMqq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_YMM_run _ hτ s hs, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show (256 : Int) = ((8 * 32 : Nat) : Int) from rfl, Instr_MOVU_run _ 8]
  simp only [Outcome.bind, stepTail]
  rfl

/-- Kraken's `vmovdqu mem, ymm`: the address must be mapped, at any alignment. -/
theorem interp_vmov_store256 [Labels] (c : VCopy) (a : Width) (m : AddrExpr) (s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a .W256 (c.op (.mem m) (.avx (.ymm s)))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 32 = some j) ∧
        post (storeKN 32 (memAddrA a st.regs.get64 p.upper.toBitVec m dp) (st.zmms.get (.ymm s)) st p.upper) := by
  rw [VCopy.run_eq]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.storeAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_write_access]
  cases hl : Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) 32 with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- Kraken's `vmovdqu mem, ymm` matches Intel's spec, for registers 0 to 15 and every memory
operand in scope: neither checks alignment, and both fault when the address is unmapped. -/
theorem vmov_store256_matchesA (c : VCopy) {a : Width} (haw : AddrW a) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx a .W256 (c.op (.mem m) (.avx (.ymm s)))) := by
  refine matches_of_faultVexA _ _ (vmov_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.y.store s m choice _ e _ (a == .W32) (vmov_store256_rowsA c haw m s _ hs) (by cases c <;> rfl) (by cases c <;> decide)
      (by cases c <;> rfl) (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hs, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.y.store s m choice _ e _ (a == .W32) (vmov_store256_rowsA c haw m s _ hs) (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVDQU_STORE256_step s hs σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm s.fin).setWidth (8 * 32) = s₀.zmms.get (.ymm s) := by rw [RegZmms.get_ymm, hrel.zmm]
  rw [hx] at hstep
  generalize hv' : s₀.zmms.get (.ymm s) = v at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨8 * 32, v⟩ .Explicitly_Unaligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtVA, hform, VCopy.run_y_store]; exact hstep
  refine ⟨∃ j, Mem.loadInt s₀.dmem A 32 = some j, false,
    fun _ => storeNPost 32 A v σ p.upper.toBitVec, fun _ => storeKN 32 A v s₀ p.upper, fun post => ?_,
    fun hQ P => ?_, fun ⟨j, hj⟩ => ?_⟩
  · rw [interp_vmov_store256 c a m s s₀ p dp hdp post, hA, hv']; simp [Pick.all]
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_faultNu 32 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv)
      (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := storeN_rel 32 A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_detNu 32 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), storeNPost 32 A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

theorem vmov_store256_matches (c : VCopy) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W256 (c.op (.mem m) (.avx (.ymm s)))) :=
  vmov_store256_matchesA c (.inr rfl) m s hs

/-! ## Placement -/

theorem vmov_rr128_placeable (c : VCopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) := by
  have h := fun val => VCopy.rows_eq c (.avx (.xmm d)) (.avx (.xmm s)) val
    (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])
  refine placeable_of_noMem _ _ h ?_
  simp only [VexMov.rows, VexMov.rowsRR, hd, hs, and_self, ite_true]
  rows_noMem

theorem vmov_rr256_placeable (c : VCopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.avx (.ymm s)))) := by
  have h := fun val => VCopy.rows_eq c (.avx (.ymm d)) (.avx (.ymm s)) val
    (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])
  refine placeable_of_noMem _ _ h ?_
  simp only [VexMov.rows, VexMov.rowsRR, hd, hs, and_self, ite_true]
  rows_noMem

theorem vmov_load128_placeable (c : VCopy) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (vexRow c.x.load 0 [.reg d.num false false, .rmMem m]) fun _ => by
    simp [rows_vmov_load128 c d m _ hd, hd]

theorem vmov_store128_placeable (c : VCopy) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (c.op (.mem m) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (vexRow c.x.store 0 [.reg s.num false false, .rmMem m]) fun _ => by
    simp [rows_vmov_store128 c m s _ hs, hs]

theorem vmov_load256_placeable (c : VCopy) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.mem m))) :=
  placeable_of_one_row _ (vexRow c.y.load 0 [.reg d.num false false, .rmMem m]) fun _ => by
    simp [rows_vmov_load256 c d m _ hd, hd]

theorem vmov_store256_placeable (c : VCopy) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    Placeable (.avx .W64 .W256 (c.op (.mem m) (.avx (.ymm s)))) :=
  placeable_of_one_row _ (vexRow c.y.store 0 [.reg s.num false false, .rmMem m]) fun _ => by
    simp [rows_vmov_store256 c m s _ hs, hs]

end KrakenSDM.Spec
