module

public import KrakenSDM.Proofs.EvexMov
public import KrakenSDM.Coverage
import all Kraken.Mem

/-!
# AVX `vmovaps` and `vmovdqa` (VEX)

Kraken's aligned VEX moves `vmovaps` and `vmovdqa` against the spec's VEX forms, on `xmm0`..`xmm15`
and `ymm0`..`ymm15`: between two registers (both encodings), from memory and to memory, with every
memory operand in scope, at either address size. They are `vmovdqu` (`Proofs/Vmov.lean`) with an
alignment check: the forms read and write memory `Explicitly_Aligned` (#GP unless the address is a
multiple of the vector size), as Kraken's `checkAlign` does (`gp_unaligned`). Their register forms
run the same code as `vmovdqu`'s (the spec's `MOVA` and `MOVU` loops are the same). Kraken's
semantics of both is that of `vmovdqa32` (`ECopy.dqa`, `Proofs/EvexMov.lean`). The EVEX shapes
(zmm, registers 16 to 31) are `ECopy.aps` and `ECopy.dqA` there.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The aligned VEX moves: `vmovaps` and `vmovdqa`. -/
inductive VACopy | aps | dqa

def VACopy.op : VACopy → {w : AvxWidth} → AvxDst w → AvxRegOrMem w → AvxOperation w
  | .aps, _, d, s => .vmovaps d s
  | .dqa, _, d, s => .vmovdqa d s
def VACopy.x : VACopy → VexMov | .aps => .vmovaps128 | .dqa => .vmovdqa128
def VACopy.y : VACopy → VexMov | .aps => .vmovaps256 | .dqa => .vmovdqa256

/-- On the shapes VEX reaches, the rows are the VEX rows. -/
theorem VACopy.rows_eq (c : VACopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) (val : Val)
    (h : VexMov.rows c.x c.y w dst src ≠ []) :
    rows (.avx .W64 w (c.op dst src)) val = VexMov.rows c.x c.y w dst src := by
  cases c
  · change vmovapsRows w dst src = _
    rw [vmovapsRows]
    split
    · rename_i heq; exact absurd heq h
    · rfl
  · change vmovdqaRows w dst src = _
    rw [vmovdqaRows]
    split
    · rename_i heq; exact absurd heq h
    · rfl

/-- Kraken's semantics of both is `vmovdqa32`'s. -/
theorem VACopy.run_eq [Labels] (c : VACopy) {a : Width} {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w)
    (st : MachineData) (p : Std.Rco Int64) :
    Kraken.run (.avx a w (c.op dst src)) st p = Kraken.run (.avx a w (ECopy.op .dqa dst src)) st p := by
  cases c <;> rfl

theorem VACopy.run_x_rrLoad (c : VACopy) : FormName.run c.x.rrLoad = Form.VMOVDQU_XMMdq_XMMdq_6F := by
  cases c
  · exact FormName.run_VMOVAPS_XMMdq_XMMdq_28
  · exact FormName.run_VMOVDQA_XMMdq_XMMdq_6F
theorem VACopy.run_x_rrStore (c : VACopy) : FormName.run c.x.rrStore = Form.VMOVDQU_XMMdq_XMMdq_7F := by
  cases c
  · exact FormName.run_VMOVAPS_XMMdq_XMMdq_29
  · exact FormName.run_VMOVDQA_XMMdq_XMMdq_7F
theorem VACopy.run_y_rrLoad (c : VACopy) : FormName.run c.y.rrLoad = Form.VMOVDQU_YMMqq_YMMqq_6F := by
  cases c
  · exact FormName.run_VMOVAPS_YMMqq_YMMqq_28
  · exact FormName.run_VMOVDQA_YMMqq_YMMqq_6F
theorem VACopy.run_y_rrStore (c : VACopy) : FormName.run c.y.rrStore = Form.VMOVDQU_YMMqq_YMMqq_7F := by
  cases c
  · exact FormName.run_VMOVAPS_YMMqq_YMMqq_29
  · exact FormName.run_VMOVDQA_YMMqq_YMMqq_7F
theorem VACopy.run_x_load (c : VACopy) : FormName.run c.x.load = Form.VMOVDQA_XMMdq_MEMdq := by
  cases c
  · exact FormName.run_VMOVAPS_XMMdq_MEMdq
  · exact FormName.run_VMOVDQA_XMMdq_MEMdq
theorem VACopy.run_x_store (c : VACopy) : FormName.run c.x.store = Form.VMOVDQA_MEMdq_XMMdq := by
  cases c
  · exact FormName.run_VMOVAPS_MEMdq_XMMdq
  · exact FormName.run_VMOVDQA_MEMdq_XMMdq
theorem VACopy.run_y_load (c : VACopy) : FormName.run c.y.load = Form.VMOVDQA_YMMqq_MEMqq := by
  cases c
  · exact FormName.run_VMOVAPS_YMMqq_MEMqq
  · exact FormName.run_VMOVDQA_YMMqq_MEMqq
theorem VACopy.run_y_store (c : VACopy) : FormName.run c.y.store = Form.VMOVDQA_MEMqq_YMMqq := by
  cases c
  · exact FormName.run_VMOVAPS_MEMqq_YMMqq
  · exact FormName.run_VMOVDQA_MEMqq_YMMqq

theorem vmova_feature (c : VACopy) {a : Width} {aw : AvxWidth} (dst : AvxDst aw) (src : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx a aw (c.op dst src)).features ≤ F → ∀ σ, Inv σ F → VexOn σ :=
  vex_feature _ (by cases c <;> rfl)

/-- The spec's `MOVA` loop is `MOVU`'s. -/
theorem Instr_MOVA_runK (σ : St) (k : Nat) (x : BitVec (k * 32)) :
    (Instr_MOVA 32 ((k * 32 : Nat) : Int) ⟨k * 32, x⟩).run σ = .ok (⟨k * 32, x⟩, σ) :=
  Instr_MOVU_run σ k x

/-! ## Between registers -/

theorem encode_vmova_rr128 (c : VACopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
      ((e.form = c.x.rrLoad ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = c.x.rrStore ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [VACopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])] at hr
  simp only [VexMov.rows, VexMov.rowsRR, hd, hs, and_self, ite_true, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  cases c <;>
    simp only [VACopy.x, VexMov.vmovaps128, VexMov.vmovdqa128] at hr ⊢ <;>
    rcases hr with rfl | rfl <;>
    have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm <;>
    subst hm
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem encode_vmova_rr256 (c : VACopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.avx (.ymm s)))) choice val = some e) :
    e.bytes.length = e.ipOffset ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧
      ((e.form = c.y.rrLoad ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
          e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8) ∨
        (e.form = c.y.rrStore ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧
          e.fields.rexR = s.num / 8 ∧ e.fields.rexB = d.num / 8)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [VACopy.rows_eq _ _ _ _ (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])] at hr
  simp only [VexMov.rows, VexMov.rowsRR, hd, hs, and_self, ite_true, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  cases c <;>
    simp only [VACopy.y, VexMov.vmovaps256, VexMov.vmovdqa256] at hr ⊢ <;>
    rcases hr with rfl | rfl <;>
    have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp [Place.ok, hd, hs]) rfl trivial (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM] at hm <;>
    subst hm
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨by simp [Fields.vexBytes], hl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Kraken's aligned move between registers: alignment plays no part. -/
theorem interp_vmova_rr [Labels] (c : VACopy) {aw : AvxWidth} (d s : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (c.op (.avx d) (.avx s))) st p).All post ↔
      post ⟨st.setAvxReg d (st.zmms.get s), p.upper⟩ := by
  cases c <;> exact Iff.rfl

/-- Kraken's `vmovaps`/`vmovdqa xmm, xmm` matches Intel's spec in both encodings, for `xmm0` to `xmm15`. -/
theorem vmova_rr128_matches (c : VACopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_stepVex _ _ (vmova_feature c _ _)
    (fun p choice e he => (encode_vmova_rr128 c d s hd hs choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hlen, -, hvv, hf⟩ := encode_vmova_rr128 c d s hd hs choice _ e he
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
      simp only [Sdm.runAtV, hf, VACopy.run_x_rrLoad, VACopy.run_x_rrStore,
        vmovdqu_form_6F, vmovdqu_form_7F] <;> congr 3
    all_goals first
      | (simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [ctxV, hB]) rfl rfl)
      | simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmova_rr c (.xmm d) (.xmm s) s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), vexPost d (((σ.zmm s.fin).setWidth 128).setWidth 512) σ p.upper.toBitVec)

/-- Kraken's `vmovaps`/`vmovdqa ymm, ymm` matches Intel's spec in both encodings, for `ymm0` to `ymm15`. -/
theorem vmova_rr256_matches (c : VACopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    MatchesSDM (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.avx (.ymm s)))) := by
  refine matches_of_stepVex _ _ (vmova_feature c _ _)
    (fun p choice e he => (encode_vmova_rr256 c d s hd hs choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hlen, -, hvv, hf⟩ := encode_vmova_rr256 c d s hd hs choice _ e he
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
      simp only [Sdm.runAtV, hf, VACopy.run_y_rrLoad, VACopy.run_y_rrStore,
        vmovdqu_form_6F_256, vmovdqu_form_7F_256] <;> congr 3
    all_goals first
      | (simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
         exact Calculate_RM_reg _ _ (by assumption) (by simp only [ctxV, hB]) rfl rfl)
      | simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_vmova_rr c (.ymm d) (.ymm s) s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), vexPost d (((σ.zmm s.fin).setWidth 256).setWidth 512) σ p.upper.toBitVec)

/-! ## Aligned memory accesses -/

/-- An `n`-byte aligned read, for the VEX move sizes, at an aligned address where Kraken's load succeeds. -/
theorem Logical_Mem_Read_detNa (n : Nat) (hn : n = 16 ∨ n = 32) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (hal : a.toNat % n = 0) (i : Int)
    (hload : Mem.loadInt st.data.dmem a n = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) .Memory_Read .Explicitly_Aligned).run σ).Det
      (⟨8 * n, BitVec.ofInt (8 * n) i⟩, σ) := by
  have hn0 : 0 < n := by omega
  rw [Logical_Mem_Read_aligned σ h seg hseg a n hn0 _ hal, ← Logical_Mem_Read_unaligned σ h seg hseg a n hn0 _]
  exact Logical_Mem_Read_detNu n hn st σ h hr seg hseg a i hload

/-- An `n`-byte aligned read faults unless the address is aligned and Kraken's load succeeds. -/
theorem Logical_Mem_Read_faultNa (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ (a.toNat % n = 0 ∧ ∃ i, Mem.loadInt st.data.dmem a n = some i)) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) .Memory_Read .Explicitly_Aligned).run σ).All P := by
  by_cases hal : a.toNat % n = 0
  · rw [Logical_Mem_Read_aligned σ h seg hseg a n hn0 _ hal, ← Logical_Mem_Read_unaligned σ h seg hseg a n hn0 _]
    exact Logical_Mem_Read_faultNu n hn0 st σ h hr seg hseg a P fun hi => hQ ⟨hal, hi⟩
  · exact Logical_Mem_Read_misaligned σ h seg hseg a n hn0 _ hal P

theorem Logical_Mem_Write_detNa (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (hal : a.toNat % n = 0) (j : Int)
    (hload : Mem.loadInt st.data.dmem a n = some j) (v : BitVec (8 * n)) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Aligned).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes n v) }) := by
  rw [Logical_Mem_Write_aligned σ h seg hseg a n hn0 hal v, ← Logical_Mem_Write_unaligned σ h seg hseg a n hn0 v]
  exact Logical_Mem_Write_detNu n hn0 st σ h hr seg hseg a j hload v

theorem Logical_Mem_Write_faultNa (n : Nat) (hn0 : 0 < n) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (v : BitVec (8 * n)) (P : Unit × St → Prop)
    (hQ : ¬ (a.toNat % n = 0 ∧ ∃ j, Mem.loadInt st.data.dmem a n = some j)) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Aligned).run σ).All P := by
  by_cases hal : a.toNat % n = 0
  · rw [Logical_Mem_Write_aligned σ h seg hseg a n hn0 hal v, ← Logical_Mem_Write_unaligned σ h seg hseg a n hn0 v]
    exact Logical_Mem_Write_faultNu n hn0 st σ h hr seg hseg a v P fun hj => hQ ⟨hal, hj⟩
  · exact Logical_Mem_Write_misaligned σ h seg hseg a n hn0 hal v P

/-! ## Rows -/

/-- The rows of an aligned VEX move at address size `a`, on a shape VEX reaches: the VEX rows, with a
`67` at 32 bits. -/
theorem vmova_rowsA (c : VACopy) {a : Width} (haw : AddrW a) {w : AvxWidth} (dst : AvxDst w)
    (src : AvxRegOrMem w) (val : Val) (h : VexMov.rows c.x c.y w dst src ≠ []) (q : Row)
    (hq : q ∈ rows (.avx a w (c.op dst src)) val) :
    q ∈ (VexMov.rows c.x c.y w dst src).map (·.withAsz (a == .W32)) := by
  rcases haw with rfl | rfl
  · have h32 : rows (.avx .W32 w (c.op dst src)) val =
        rows32 (avxMem? dst src) (rows (.avx .W64 w (c.op dst src)) val) := by cases c <;> rfl
    rw [h32, VACopy.rows_eq c dst src val h] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [VACopy.rows_eq c dst src val h] at hq
    show q ∈ (VexMov.rows c.x c.y w dst src).map (·.withAsz false)
    rw [VexMov.rows_withAsz_false]; exact hq

theorem vmova_load128_rowsA (c : VACopy) {a : Width} (haw : AddrW a) (d : RegMm) (m : AddrExpr) (val : Val)
    (hd : d.num < 16) :
    ∀ q ∈ rows (.avx a .W128 (c.op (.avx (.xmm d)) (.mem m))) val,
      q = (vexRow c.x.load 0 [.reg d.num false false, .rmMem m]).withAsz (a == .W32) ∧ d.num < 16 := fun q hq => by
  have := vmova_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsLoad, hd]) q hq
  simp only [VexMov.rows, VexMov.rowsLoad, hd, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hd⟩
theorem vmova_store128_rowsA (c : VACopy) {a : Width} (haw : AddrW a) (m : AddrExpr) (s : RegMm) (val : Val)
    (hs : s.num < 16) :
    ∀ q ∈ rows (.avx a .W128 (c.op (.mem m) (.avx (.xmm s)))) val,
      q = (vexRow c.x.store 0 [.reg s.num false false, .rmMem m]).withAsz (a == .W32) ∧ s.num < 16 := fun q hq => by
  have := vmova_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsStore, hs]) q hq
  simp only [VexMov.rows, VexMov.rowsStore, hs, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hs⟩
theorem vmova_load256_rowsA (c : VACopy) {a : Width} (haw : AddrW a) (d : RegMm) (m : AddrExpr) (val : Val)
    (hd : d.num < 16) :
    ∀ q ∈ rows (.avx a .W256 (c.op (.avx (.ymm d)) (.mem m))) val,
      q = (vexRow c.y.load 0 [.reg d.num false false, .rmMem m]).withAsz (a == .W32) ∧ d.num < 16 := fun q hq => by
  have := vmova_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsLoad, hd]) q hq
  simp only [VexMov.rows, VexMov.rowsLoad, hd, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hd⟩
theorem vmova_store256_rowsA (c : VACopy) {a : Width} (haw : AddrW a) (m : AddrExpr) (s : RegMm) (val : Val)
    (hs : s.num < 16) :
    ∀ q ∈ rows (.avx a .W256 (c.op (.mem m) (.avx (.ymm s)))) val,
      q = (vexRow c.y.store 0 [.reg s.num false false, .rmMem m]).withAsz (a == .W32) ∧ s.num < 16 := fun q hq => by
  have := vmova_rowsA c haw _ _ val (by simp [VexMov.rows, VexMov.rowsStore, hs]) q hq
  simp only [VexMov.rows, VexMov.rowsStore, hs, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at this
  exact ⟨this, hs⟩

/-! ## From memory -/

/-- The spec's aligned `xmm` load (`VMOVDQA_XMMdq_MEMdq`, `VMOVAPS_XMMdq_MEMdq`), up to the memory read. -/
theorem VMOVA_LOAD128_step (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQA_XMMdq_MEMdq dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (vmovLoadTail128 d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQA_XMMdq_MEMdq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, vmovLoadTail128]
  rfl

/-- The spec's aligned `ymm` load, up to the memory read. -/
theorem VMOVA_LOAD256_step (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQA_YMMqq_MEMqq dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 256 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (vmovLoadTail256 d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQA_YMMqq_MEMqq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, Outcome.bind_assoc, vmovLoadTail256]
  rfl

/-- Kraken's aligned load: the address must be aligned to the vector size and the load succeed. -/
theorem interp_vmova_load [Labels] (c : VACopy) (a : Width) {aw : AvxWidth} (d : AvxReg aw) (m : AddrExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a aw (c.op (.avx d) (.mem m))) st p).All post ↔
      (memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.ofInt aw.bits i), p.upper⟩ := by
  rw [VACopy.run_eq, interp_ecopy_load .dqa a d m st p dp hd post]
  simp only [ECopy.align, forall_const]

/-- Kraken's aligned store: the address must be aligned to the vector size and loadable. -/
theorem interp_vmova_store [Labels] (c : VACopy) (a : Width) {aw : AvxWidth} (m : AddrExpr) (s : AvxReg aw)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.value p = some dp) (post : MachineState → Prop) :
    (Kraken.run (.avx a aw (c.op (.mem m) (.avx s))) st p).All post ↔
      ((memAddrA a st.regs.get64 p.upper.toBitVec m dp).toNat % aw.bytes = 0 ∧
        ∃ j, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some j) ∧
        post ⟨{ st with
          dmem := Mem.storeInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) aw.bytes (st.zmms.get s).toInt },
          p.upper⟩ := by
  rw [VACopy.run_eq, interp_ecopy_store .dqa a m s st p dp hd post]
  simp only [ECopy.align, forall_const]

/-- Kraken's `vmovaps`/`vmovdqa xmm, mem` matches Intel's spec, for registers 0 to 15 and every memory
operand in scope: both fault (#GP) unless the address is a multiple of 16, both fault when it is
unmapped, and both clear the destination's bits from 128 up. -/
theorem vmova_load128_matchesA (c : VACopy) {a : Width} (haw : AddrW a) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx a .W128 (c.op (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vmova_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.x.load d m choice _ e _ (a == .W32) (vmova_load128_rowsA c haw d m _ hd)
      (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.x.load d m choice _ e _ (a == .W32) (vmova_load128_rowsA c haw d m _ hd) (by cases c <;> rfl)
      (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVA_LOAD128_step d σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) rfl rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (vmovLoadTail128 d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform, VACopy.run_x_load]; exact hstep
  have hK := interp_vmova_load c a (.xmm d) m s₀ p dp hdp
  rw [hA] at hK
  by_cases hQ : A.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt s₀.dmem A 16 = some i
  · obtain ⟨hal, i, hi⟩ := hQ
    have hr := vex_rel (.xmm d) (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel ((BitVec.ofInt 128 i).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d ((BitVec.ofInt 128 i).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.xmm d) (BitVec.ofInt 128 i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp only [hi, hal, Pick.all, Option.some.injEq, exists_eq_left', true_and, Bool.false_eq_true, ite_false]
    · have hdet := (Logical_Mem_Read_detNa 16 (.inl rfl) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A hal i hi).bind_det
        (f := fun r => (vmovLoadTail128 d p.upper.toBitVec r.1).run r.2)
        (b := ((), vexPost d ((BitVec.ofInt 128 i).setWidth 512) σ p.upper.toBitVec))
        (by rw [vmovLoadTail128_run d hd σ hinv hv _ _]; rfl)
      rw [hrun]
      exact hdet.all P
  · refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]
      simp only [false_and, iff_false, not_and, not_exists]
      intro hal i hi _
      exact hQ ⟨hal, i, hi⟩
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultNa 16 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel)
        seg hseg A _ hQ

/-- Kraken's `vmovaps`/`vmovdqa ymm, mem` matches Intel's spec, as `vmova_load128_matchesA` at 32 bytes. -/
theorem vmova_load256_matchesA (c : VACopy) {a : Width} (haw : AddrW a) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx a .W256 (c.op (.avx (.ymm d)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vmova_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.y.load d m choice _ e _ (a == .W32) (vmova_load256_rowsA c haw d m _ hd)
      (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hd, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.y.load d m choice _ e _ (a == .W32) (vmova_load256_rowsA c haw d m _ hd) (by cases c <;> rfl)
      (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVA_LOAD256_step d σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvv]) rfl _ _ _ rfl hEA
  generalize hA : memAddrA a s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 256 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (vmovLoadTail256 d p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtVA, hform, VACopy.run_y_load]; exact hstep
  have hK := interp_vmova_load c a (.ymm d) m s₀ p dp hdp
  rw [hA] at hK
  by_cases hQ : A.toNat % 32 = 0 ∧ ∃ i, Mem.loadInt s₀.dmem A 32 = some i
  · obtain ⟨hal, i, hi⟩ := hQ
    have hr := vex_rel (.ymm d) (BitVec.ofInt 256 i) s₀ σ p.upper _ hinv hrel ((BitVec.ofInt 256 i).setWidth 512)
      (by simp [RegZmms.set, AvxReg.base, RegZmms.get512_set512])
      (fun q hq => by simp only [AvxReg.base] at hq; simp [RegZmms.set, RegZmms.get512_set512, hq])
    refine ⟨True, false, fun _ => vexPost d ((BitVec.ofInt 256 i).setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.ymm d) (BitVec.ofInt 256 i), p.upper⟩, fun post => ?_,
      fun hQ => absurd trivial hQ, fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp only [hi, hal, Pick.all, Option.some.injEq, exists_eq_left', true_and, Bool.false_eq_true, ite_false]
    · have hdet := (Logical_Mem_Read_detNa 32 (.inr rfl) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv)
        (Rel_resetStep _ σ hrel) seg hseg A hal i hi).bind_det
        (f := fun r => (vmovLoadTail256 d p.upper.toBitVec r.1).run r.2)
        (b := ((), vexPost d ((BitVec.ofInt 256 i).setWidth 512) σ p.upper.toBitVec))
        (by rw [vmovLoadTail256_run d hd σ hinv hv _ _]; rfl)
      rw [hrun]
      exact hdet.all P
  · refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]
      simp only [false_and, iff_false, not_and, not_exists]
      intro hal i hi _
      exact hQ ⟨hal, i, hi⟩
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultNa 32 (by decide) ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel)
        seg hseg A _ hQ

/-! ## To memory -/

/-- The spec's aligned store from `xmm`, up to the store. -/
theorem VMOVA_STORE128_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx s.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQA_MEMdq_XMMdq dc)).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨8 * 16, (σ.zmm s.fin).setWidth (8 * 16)⟩ .Explicitly_Aligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQA_MEMdq_XMMdq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_XMM_run _ hτ s hs, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show (128 : Int) = ((4 * 32 : Nat) : Int) from rfl, Instr_MOVA_runK _ 4]
  simp only [Outcome.bind, stepTail]
  rfl

/-- The spec's aligned store from `ymm`, up to the store. -/
theorem VMOVA_STORE256_step (s : RegMm) (hs : s.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {a : Width}
    (has : dc.address_size = a.bits)
    (hdr : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx s.num) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.VMOVDQA_MEMqq_YMMqq dc)).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨8 * 32, (σ.zmm s.fin).setWidth (8 * 32)⟩ .Explicitly_Aligned).run
          (popStart σ nip)).bind fun r => stepTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, Form.VMOVDQA_MEMqq_YMMqq, has, hmod, hrm, hip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_YMM_run _ hτ s hs, hc, vvvv_ok]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show (256 : Int) = ((8 * 32 : Nat) : Int) from rfl, Instr_MOVA_runK _ 8]
  simp only [Outcome.bind, stepTail]
  rfl

/-- Kraken's `vmovaps`/`vmovdqa mem, xmm` matches Intel's spec, for registers 0 to 15 and every memory
operand in scope: both fault unless the address is a multiple of 16 and mapped, and otherwise store. -/
theorem vmova_store128_matchesA (c : VACopy) {a : Width} (haw : AddrW a) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx a .W128 (c.op (.mem m) (.avx (.xmm s)))) := by
  refine matches_of_faultVexA _ _ (vmova_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.x.store s m choice _ e _ (a == .W32) (vmova_store128_rowsA c haw m s _ hs)
      (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hs, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.x.store s m choice _ e _ (a == .W32) (vmova_store128_rowsA c haw m s _ hs) (by cases c <;> rfl)
      (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVA_STORE128_step s hs σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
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
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨8 * 16, v⟩ .Explicitly_Aligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtVA, hform, VACopy.run_x_store]; exact hstep
  refine ⟨A.toNat % 16 = 0 ∧ ∃ j, Mem.loadInt s₀.dmem A 16 = some j, false,
    fun _ => storeNPost 16 A v σ p.upper.toBitVec, fun _ => storeKN 16 A v s₀ p.upper, fun post => ?_,
    fun hQ P => ?_, fun ⟨hal, j, hj⟩ => ?_⟩
  · rw [interp_vmova_store c a m (.xmm s) s₀ p dp hdp post, hA, hv']; simp [Pick.all]; intros; exact Iff.rfl
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_faultNa 16 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv)
      (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := storeN_rel 16 A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_detNa 16 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A hal j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), storeNPost 16 A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

/-- Kraken's `vmovaps`/`vmovdqa mem, ymm` matches Intel's spec, as `vmova_store128_matchesA` at 32 bytes. -/
theorem vmova_store256_matchesA (c : VACopy) {a : Width} (haw : AddrW a) (m : AddrExpr) (s : RegMm) (hs : s.num < 16) :
    MatchesSDM (.avx a .W256 (c.op (.mem m) (.avx (.ymm s)))) := by
  refine matches_of_faultVexA _ _ (vmova_feature c _ _)
    (fun p choice e he => (encode_vex_memA c.y.store s m choice _ e _ (a == .W32) (vmova_store256_rowsA c haw m s _ hs)
      (by cases c <;> rfl) (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he).2.2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hs, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vex_memA c.y.store s m choice _ e _ (a == .W32) (vmova_store256_rowsA c haw m s _ hs) (by cases c <;> rfl)
      (by cases c <;> decide) (by cases c <;> rfl) (by cases c <;> rfl) he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := VMOVA_STORE256_step s hs σ hinv hv (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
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
      ((Logical_Mem_Write seg ⟨64, A⟩ ⟨8 * 32, v⟩ .Explicitly_Aligned).run (popStart σ p.upper.toBitVec)).bind
        fun r => stepTail.run r.2 := by
    simp only [Sdm.runAtVA, hform, VACopy.run_y_store]; exact hstep
  refine ⟨A.toNat % 32 = 0 ∧ ∃ j, Mem.loadInt s₀.dmem A 32 = some j, false,
    fun _ => storeNPost 32 A v σ p.upper.toBitVec, fun _ => storeKN 32 A v s₀ p.upper, fun post => ?_,
    fun hQ P => ?_, fun ⟨hal, j, hj⟩ => ?_⟩
  · rw [interp_vmova_store c a m (.ymm s) s₀ p dp hdp post, hA, hv']; simp [Pick.all]; intros; exact Iff.rfl
  · rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Write_faultNa 32 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ _ hinv)
      (popStart_rel _ σ _ hrel) seg hseg A v _ hQ
  · have hr := storeN_rel 32 A v s₀ σ p.upper _ hinv hrel j hj
    refine ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
    have hdet := (Logical_Mem_Write_detNa 32 (by decide) ⟨s₀, p.lower⟩ _ (popStart_inv σ p.upper.toBitVec hinv)
      (popStart_rel _ σ _ hrel) seg hseg A hal j hj v).bind_det (f := fun r => stepTail.run r.2)
      (b := ((), storeNPost 32 A v σ p.upper.toBitVec))
      (by simp only [stepTail, run_bind, run_Branch_Taken, Outcome.bind]; rfl)
    rw [hrun]
    exact hdet.all P

/-! ## Placement and coverage -/

theorem vmova_rr128_placeable (c : VACopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (c.op (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_fixed _ literals fun _ _ => by
    have h := fun val => VACopy.rows_eq c (.avx (.xmm d)) (.avx (.xmm s)) val
      (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])
    simp only [encodings, h, VexMov.rows, VexMov.rowsRR, hd, hs, and_self, ite_true]
    cases c <;> rfl

theorem vmova_rr256_placeable (c : VACopy) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W256 (c.op (.avx (.ymm d)) (.avx (.ymm s)))) :=
  placeable_of_fixed _ literals fun _ _ => by
    have h := fun val => VACopy.rows_eq c (.avx (.ymm d)) (.avx (.ymm s)) val
      (by simp [VexMov.rows, VexMov.rowsRR, hd, hs])
    simp only [encodings, h, VexMov.rows, VexMov.rowsRR, hd, hs, and_self, ite_true]
    cases c <;> rfl

/-- The VEX shapes of an aligned move with a memory operand have one row, which does not depend on
the values of the constants. -/
theorem vmova_mem_rows (c : VACopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w)
    (h : VexMov.rows c.x c.y w dst src ≠ []) (hm : (avxMem? dst src).isSome) :
    ∃ r₀, ∀ val, rows (.avx .W64 w (c.op dst src)) val = [r₀] := by
  refine ⟨(VexMov.rows c.x c.y w dst src).headD (vexRow .VZEROUPPER 0 []), fun val => ?_⟩
  rw [VACopy.rows_eq c dst src val h]
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [avxMem?, Option.isSome_none, Bool.false_eq_true, reduceCtorEq] at hm <;>
    simp only [VexMov.rows, VexMov.rowsLoad, VexMov.rowsStore, ne_eq] at h ⊢ <;>
    first | (exact absurd trivial h) | (exact absurd rfl h) | (split <;> simp_all)

/-- Every VEX `vmovaps`/`vmovdqa` shape `vexMovProved` admits, at either vector length. -/
theorem vmova_proved (c : VACopy) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (h : vexMovProved w dst src) :
    MatchesSDM (.avx .W64 w (c.op dst src)) ∧ Placeable (.avx .W64 w (c.op dst src)) := by
  cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
    simp only [vexMovProved, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact ⟨vmova_rr128_matches _ _ _ h.1 h.2, vmova_rr128_placeable _ _ _ h.1 h.2⟩
  · obtain ⟨r₀, hr⟩ := vmova_mem_rows c (.avx (.xmm d)) (.mem ms) (by simp [VexMov.rows, VexMov.rowsLoad, h.1]) rfl
    exact ⟨vmova_load128_matchesA c (.inr rfl) _ h.1 _, placeable_of_one_row _ r₀ hr⟩
  · obtain ⟨r₀, hr⟩ := vmova_mem_rows c (.mem md) (.avx (.xmm s)) (by simp [VexMov.rows, VexMov.rowsStore, h.1]) rfl
    exact ⟨vmova_store128_matchesA c (.inr rfl) _ _ h.1, placeable_of_one_row _ r₀ hr⟩
  · exact ⟨vmova_rr256_matches _ _ _ h.1 h.2, vmova_rr256_placeable _ _ _ h.1 h.2⟩
  · obtain ⟨r₀, hr⟩ := vmova_mem_rows c (.avx (.ymm d)) (.mem ms) (by simp [VexMov.rows, VexMov.rowsLoad, h.1]) rfl
    exact ⟨vmova_load256_matchesA c (.inr rfl) _ h.1 _, placeable_of_one_row _ r₀ hr⟩
  · obtain ⟨r₀, hr⟩ := vmova_mem_rows c (.mem md) (.avx (.ymm s)) (by simp [VexMov.rows, VexMov.rowsStore, h.1]) rfl
    exact ⟨vmova_store256_matchesA c (.inr rfl) _ _ h.1, placeable_of_one_row _ r₀ hr⟩

/-- The `ECopy` move with the same Kraken operation as `c` (its EVEX shapes). -/
def VACopy.e : VACopy → ECopy | .aps => .aps | .dqa => .dqA

theorem VACopy.e_op (c : VACopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) :
    c.e.op dst src = c.op dst src := by cases c <;> rfl

theorem VACopy.e_evex (c : VACopy) {w : AvxWidth} (dst : AvxDst w) (src : AvxRegOrMem w) :
    c.e.Evex dst src ↔ VexMov.rows c.x c.y w dst src = [] := by cases c <;> exact Iff.rfl

/-- Every `vmovaps`/`vmovdqa` shape `evexMovProved` admits: VEX where it reaches, EVEX elsewhere. -/
theorem vmova_all_proved (c : VACopy) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w)
    (h : evexMovProved w dst src) :
    MatchesSDM (.avx .W64 w (c.op dst src)) ∧ Placeable (.avx .W64 w (c.op dst src)) := by
  by_cases hv : VexMov.rows c.x c.y w dst src = []
  · have he := (c.e_evex dst src).mpr hv
    rw [← c.e_op]
    rcases dst with d | md <;> rcases src with s | ms
    · exact ⟨ecopy_rr_matches c.e w d s he, ecopy_rr_placeable c.e w d s he⟩
    · exact ⟨ecopy_load_matches c.e w d ms he, ecopy_load_placeable c.e w d ms he⟩
    · exact ⟨ecopy_store_matches c.e w md s he, ecopy_store_placeable c.e w md s he⟩
    · exact absurd h Bool.false_ne_true
  · refine vmova_proved c w dst src ?_
    cases c <;> cases w <;> rcases dst with (d | d | d) | md <;> rcases src with (s | s | s) | ms <;>
      simp only [VACopy.x, VACopy.y, VexMov.rows, VexMov.rowsRR, VexMov.rowsLoad, VexMov.rowsStore] at hv <;>
      (try split at hv) <;> simp_all [vexMovProved, evexMovProved]

/-- Every `vmovaps`/`vmovdqa` at a 32-bit address size: between a vector register and a memory operand
in scope there, the row at 64 bits (VEX where it reaches, EVEX elsewhere) with a `67`; every other shape
has no rows. -/
theorem vmova32_proved (c : VACopy) (w : AvxWidth) (dst : AvxDst w) (src : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (c.op dst src)) ∧ Placeable (.avx .W32 w (c.op dst src)) := by
  have h32 : ∀ val, rows (.avx .W32 w (c.op dst src)) val =
      rows32 (avxMem? dst src) (rows (.avx .W64 w (c.op dst src)) val) := fun val => by cases c <;> rfl
  refine avx32_of_mem _ (avxMem? dst src) h32 fun a ha hs => ?_
  rcases dst with dr | m <;> rcases src with sr | m'
  · simp [avxMem?] at ha
  · obtain rfl : a = m' := by simpa [avxMem?] using ha.symm
    by_cases hv : VexMov.rows c.x c.y w (.avx dr) (.mem a) = []
    · have he := (c.e_evex (.avx dr) (.mem a)).mpr hv
      rw [← c.e_op]
      exact ⟨ecopy_load_matchesA c.e (.inl rfl) w dr a he, placeable32_of_one_row _ a hs _
        (ECopy.rows32 c.e _ _) fun val => ECopy.rows_load c.e w dr a val he⟩
    · obtain ⟨r₀, hr⟩ := vmova_mem_rows c (.avx dr) (.mem a) hv rfl
      refine ⟨?_, placeable32_of_one_row _ a hs r₀ h32 hr⟩
      cases w <;> rcases dr with d | d | d <;> cases c <;>
        simp [VACopy.x, VACopy.y, VexMov.rows, VexMov.rowsLoad] at hv
      all_goals first
        | exact vmova_load128_matchesA .aps (.inl rfl) d hv a
        | exact vmova_load128_matchesA .dqa (.inl rfl) d hv a
        | exact vmova_load256_matchesA .aps (.inl rfl) d hv a
        | exact vmova_load256_matchesA .dqa (.inl rfl) d hv a
  · obtain rfl : a = m := by simpa [avxMem?] using ha.symm
    by_cases hv : VexMov.rows c.x c.y w (.mem a) (.avx sr) = []
    · have he := (c.e_evex (.mem a) (.avx sr)).mpr hv
      rw [← c.e_op]
      exact ⟨ecopy_store_matchesA c.e (.inl rfl) w a sr he, placeable32_of_one_row _ a hs _
        (ECopy.rows32 c.e _ _) fun val => ECopy.rows_store c.e w a sr val he⟩
    · obtain ⟨r₀, hr⟩ := vmova_mem_rows c (.mem a) (.avx sr) hv rfl
      refine ⟨?_, placeable32_of_one_row _ a hs r₀ h32 hr⟩
      cases w <;> rcases sr with s | s | s <;> cases c <;>
        simp [VACopy.x, VACopy.y, VexMov.rows, VexMov.rowsStore] at hv
      all_goals first
        | exact vmova_store128_matchesA .aps (.inl rfl) a s hv
        | exact vmova_store128_matchesA .dqa (.inl rfl) a s hv
        | exact vmova_store256_matchesA .aps (.inl rfl) a s hv
        | exact vmova_store256_matchesA .dqa (.inl rfl) a s hv
  · simp [avxMem?] at ha

end KrakenSDM.Spec
