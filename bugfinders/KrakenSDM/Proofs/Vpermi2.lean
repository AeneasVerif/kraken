module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.EvexPaddd

open Kraken.X64

/-!
# AVX-512 `vpermi2d` and `vpermi2q` (EVEX)

Kraken's `vpermi2d/q dst, src1, src2` against the spec's EVEX forms
(`EVEX.128/256/512.66.0F38.W0/W1 76 /r`), at every vector length and for all 32 vector registers:
`src1` in `EVEX.vvvv`, `src2` a register or any memory operand in scope (compressed displacement,
`disp8*N`). The destination holds the indices and is overwritten. Kraken never masks: the forms run
with `k0`, for which the spec's masked loop (`Instr_PERMI2_m`) computes every lane, and it is
Kraken's `permute2` (`Instr_PERMI2_m_run`): with `n` lanes, the low `log2 n + 1` bits of an index
pick a lane of the table `src2 ++ src1`. The memory forms read with `Vector_Mem_Read` (no masking).
Both clear the destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The permute loop -/

theorem Bits.append_mk' {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (⟨m, x⟩ : Bits) ++ (⟨n, y⟩ : Bits) = ⟨m + n, x ++ y⟩ := rfl

theorem slice_nat {m : Nat} (x : BitVec m) (k c : Nat) :
    Sliceable.slice (⟨m, x⟩ : Bits) (k : Int) (c : Int) = ⟨c, (x >>> k).setWidth c⟩ := rfl

/-- A lane of `b ++ a`, as `permute2` picks it: below `n` from `a`, from `n` on from `b`. -/
theorem extract_append_lane (c n : Nat) (a b : BitVec (c * n)) (y : Nat) :
    ((b ++ a) >>> (y * c)).setWidth c =
      if n ≤ y then b.extractLsb' (c * (y - n)) c else a.extractLsb' (c * y) c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Nat.mul_comm y c]
  by_cases hn : n ≤ y
  · have h0 := Nat.mul_le_mul_left c hn
    have h1 : ¬ c * y + i < c * n := by omega
    have h2 : c * y + i - c * n = c * (y - n) + i := by rw [Nat.mul_sub]; omega
    simp only [hn, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, h1, ite_false, h2]
  · have h0 := Nat.mul_le_mul_left c (show y + 1 ≤ n by omega)
    have h1 : c * y + i < c * n := by rw [Nat.mul_add] at h0; omega
    simp only [hn, ite_false, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, h1, ite_true]

/-- The lane `permute2` picks for index `x`, through the index reduced modulo `2n`. -/
theorem permute2_pick (c n : Nat) (hn : 0 < n) (a b : BitVec (c * n)) (x : Nat) :
    ((b ++ a) >>> ((x % (2 * n)) * c)).setWidth c =
      if (x / n) % 2 == 1 then b.extractLsb' (c * (x % n)) c else a.extractLsb' (c * (x % n)) c := by
  rw [extract_append_lane c n a b _]
  have hm : x % (2 * n) = x % n + n * (x / n % 2) := by
    rw [Nat.mul_comm 2 n]; exact Nat.mod_mul
  have hlt := Nat.mod_lt x hn
  rcases Nat.mod_two_eq_zero_or_one (x / n) with h | h
  · rw [hm, h]; simp; omega
  · rw [hm, h]; simp

theorem and_two_pow_eq_zero (x L : Nat) : (x &&& 2 ^ L == 0) = !((x / 2 ^ L) % 2 == 1) := by
  have h : x &&& 2 ^ L = if x.testBit L then 2 ^ L else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : L = i
    · subst hi; split <;> simp_all
    · split <;> simp [hi]
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ L) with h2 | h2 <;> simp [h2]

/-- Kraken's `permute2` picks lanes with masks, which at a power-of-two lane count is the index
modulo the lane count, with the next bit up picking the table. -/
theorem permute2_eq_mod {w : Nat} (c L : Nat) (hn : w / c = 2 ^ L) (idx a b : BitVec w) :
    BitVec.permute2N c idx a b = BitVec.ofLaneFn w c fun j =>
      let x := (idx.lane c j).toNat
      if (x / (w / c)) % 2 == 1 then b.lane c (x % (w / c)) else a.lane c (x % (w / c)) := by
  unfold BitVec.permute2N
  simp only [hn, Nat.and_two_pow_sub_one_eq_mod, and_two_pow_eq_zero]
  congr 1; funext j
  split <;> simp_all

/-- With `k0` (all lanes selected) the spec's `PERMI2` loop on `n = 2^L` lanes of `c` bits is Kraken's
`permute2`. -/
theorem Instr_PERMI2_m_run (σ : St) (c n L : Nat) (hc : 0 < c) (hn : n = 2 ^ L) (hn64 : n ≤ 64)
    (idx a b : BitVec (c * n)) (ctx : Instruction_Context) (md : Bits) :
    (Instr_PERMI2_m (c : Int) ((c * n : Nat) : Int) ⟨c * n, idx⟩ (Isa.All_Ones 64) ⟨c * n, a⟩ ⟨c * n, b⟩ ctx md).run σ =
      .ok (⟨c * n, BitVec.permute2N c idx a b⟩, σ) := by
  have hn0 : 0 < n := by rw [hn]; exact Nat.two_pow_pos L
  have hd : Isa.div ((c * n : Nat) : Int) (c : Int) = .ok (n : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel_left _ (by omega)]
  have hlog : Isa.Log2 (n : Int) = (L : Int) := by
    simp only [Isa.Log2, checked_eq, Int.toNat_natCast, hn, Nat.log2_two_pow]
  have hr : Isa.intRange 0 ((n : Int) - 1) = (List.range n).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((c * n : Nat) : Int) = ⟨c * n, 0#(c * n)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hm : ∀ i ∈ List.range n, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  simp only [Instr_PERMI2_m, run_bind, hd, run_lift_ok, Outcome.bind, hlog, hr, hz]
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (c * n) c hc c rfl
    (fun i => Sliceable.slice ((⟨c * n, b⟩ : Bits) ++ ⟨c * n, a⟩)
      (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨c * n, idx⟩ : Bits) (i * c) c) 0 ((L : Int) + 1)) * c) c) n
  rw [hv]
  simp only [run_pure, Outcome.bind]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, permute2_eq_mod c L (by rw [Nat.mul_div_cancel_left _ hc, hn]), BitVec.ofLaneFn,
    getLsbD_laneFold _ c hc _ _ j, Nat.mul_div_cancel_left _ hc]
  simp only [hj, decide_true, Bool.true_and]
  congr 1
  have hq : j / c < n := Nat.div_lt_of_lt_mul hj
  generalize j / c = q at hq
  have hl : ((q : Int) * (c : Int)).toNat = c * q := by
    rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
  have hi : Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨c * n, idx⟩ : Bits) ((q : Int) * c) c) 0 ((L : Int) + 1)) =
      (((idx.lane c q).toNat % (2 * n) : Nat) : Int) := by
    have h2 : 2 * n = 2 ^ (L + 1) := by rw [hn, Nat.pow_succ, Nat.mul_comm]
    have hL : ((L : Int) + 1).toNat = L + 1 := by omega
    simp only [Sliceable.slice_mk, hl, Int.toNat_natCast, Isa.Unsigned, Int.toNat_zero, BitVec.ushiftRight_zero, hL,
      BitVec.toNat_setWidth, BitVec.lane, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, h2]
  rw [hi, ← Int.natCast_mul, Bits.append_mk', slice_nat, BitVec.setWidth_eq, permute2_pick c n hn0]
  rfl

/-! ## `vpermi2d` and `vpermi2q` together

`q` picks the element size: dwords (`vpermi2d`, `EVEX.W0`) or qwords (`vpermi2q`, `EVEX.W1`). -/

/-- The element size of `vpermi2q` (`q`) or `vpermi2d`. -/
def permC (q : Bool) : Nat := if q then 64 else 32

/-- Kraken's `permute2` at the element size `permC q`. -/
theorem permute2N_permC (q : Bool) {aw : AvxWidth} (idx a b : BitVec aw.bits) :
    BitVec.permute2N (permC q) idx a b =
      BitVec.permute2 (if q then .W64 else .W32) idx a b (by cases q <;> cases aw <;> decide) := by
  rw [permute2_eq_N]; cases q <;> rfl

/-- Kraken's `vpermi2q` (`q`) or `vpermi2d`. -/
def permOp (q : Bool) {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) : AvxOperation aw :=
  match q with
  | true => .vpermi2 .W64 d a b
  | false => .vpermi2 .W32 d a b

/-- The encoder's forms of `vpermi2q` (`q`) or `vpermi2d`. -/
def permForms (q : Bool) : Avx3Forms := if q then .vpermi2q else .vpermi2d

/-- The register form at vector length `aw`. -/
def permFormRR (q : Bool) (aw : AvxWidth) : FormName := (permForms q).evexRR aw

/-- The memory form at vector length `aw`. -/
def permFormM (q : Bool) (aw : AvxWidth) : FormName := (permForms q).evexRM aw

theorem Instr_PERMI2_m_aw (q : Bool) (aw : AvxWidth) (σ : St) (idx a b : BitVec aw.bits) (c : Instruction_Context)
    (md : Bits) :
    (Instr_PERMI2_m (permC q : Int) (aw.bits : Int) ⟨aw.bits, idx⟩ (Isa.All_Ones 64) ⟨aw.bits, a⟩ ⟨aw.bits, b⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.permute2N (permC q) idx a b⟩, σ) := by
  cases q <;> cases aw
  · exact Instr_PERMI2_m_run σ 32 4 2 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 32 8 3 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 32 16 4 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 64 2 1 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 64 4 2 (by decide) rfl (by decide) idx a b c md
  · exact Instr_PERMI2_m_run σ 64 8 3 (by decide) rfl (by decide) idx a b c md

/-- The spec's `EVEX.W` check of the form: `#UD` on `W1` for `vpermi2d`, on `W0` for `vpermi2q`. -/
def condW (q : Bool) : Instruction_Context → M Bool := if q then cond_VEX_W_0 else cond_VEX_W_1

theorem condW_run (q : Bool) (σ : St) (c : Instruction_Context) (hw : c.rex_w = Isa.bv 1 q.toNat) :
    (condW q c).run σ = .ok (false, σ) := by
  cases q
  · exact cond_VEX_W_1_run σ c hw
  · simp only [condW, ite_true, cond_VEX_W_0, run_pure]; rw [hw]; rfl

/-! ## Between registers -/

/-- The register-to-register EVEX `vpermi2d`/`vpermi2q` forms: `dst` holds the indices. -/
def evexPermRR (q : Bool) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s2 := (← rdW aw src1)
  let s3 := (← rdW aw src2)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW q d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_PERMI2_m (permC q : Int) (aw.bits : Int) s1 k s2 s3 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem perm_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0) :
    (Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))) = false := by
  rw [hpp, hb]; decide

/-- The spec's register-to-register EVEX `vpermi2d`/`vpermi2q`. -/
theorem evexPermRR_run (q : Bool) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 q.toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (evexPermRR q aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((BitVec.permute2N (permC q) ((σ.zmm d.fin).setWidth aw.bits) ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, evexPermRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, perm_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run q _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PERMI2_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem permFormRR_run (q : Bool) (aw : AvxWidth) (dc : Decode) : FormName.run (permFormRR q aw) dc =
    evexPermRR q aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases q <;> cases aw
  · exact (congrFun FormName.run_VPERMI2D_XMMu32_MASKmskw_XMMu32_XMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2D_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2D_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2Q_XMMu64_MASKmskw_XMMu64_XMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2Q_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2Q_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK dc).trans rfl

/-- What an EVEX `vpermi2d`/`vpermi2q` form needs of its encoding string to be encoded by `evexRow`:
`EvexMovForm` with `EVEX.W` set for `vpermi2q`. -/
structure PermForm (f : FormName) (mem q : Bool) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = []
  modrm : f.encoding.modrm = some none
  memory : f.encoding.memory = mem
  w : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = q

theorem permFormRR_ok (q : Bool) (aw : AvxWidth) : PermForm (permFormRR q aw) false q := by
  cases q <;> cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem rows_perm_rr (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) (val : Val) :
    rows (.avx .W64 aw (permOp q (.avx d) (.avx a) (.avx b))) val =
      [evexRow (permFormRR q aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  cases q
  · exact (show rows (.avx .W64 aw (.vpermi2 .W32 (.avx d) (.avx a) (.avx b))) val = _ from rfl)
  · exact (show rows (.avx .W64 aw (.vpermi2 .W64 (.avx d) (.avx a) (.avx b))) val = _ from rfl)

theorem perm_feature (q : Bool) {ad : Width} {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx ad aw (permOp q d a b)).features ≤ F → ∀ σ, Inv σ F → VexOn σ := by
  cases q
  · exact vex_feature (.vpermi2 .W32 d a b) rfl
  · exact vex_feature (.vpermi2 .W64 d a b) rfl

/-- What `encode` gives for an EVEX `vpermi2d`/`vpermi2q` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_perm_rr (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (permOp q (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = permFormRR q aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = q ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_perm_rr] at hr
  simp only [List.mem_singleton] at hr
  subst hr
  have hf := permFormRR_ok q aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by cases q <;> cases aw <;> rfl⟩

/-- Kraken's `vpermi2d`/`vpermi2q` on registers. -/
theorem interp_perm_rr [Labels] (q : Bool) {aw : AvxWidth} (d a b : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (permOp q (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d (BitVec.permute2N (permC q) (st.zmms.get d) (st.zmms.get a) (st.zmms.get b)), p.upper⟩ := by
  rw [permute2N_permC]; cases q <;> exact Iff.rfl

/-- Kraken's `vpermi2d`/`vpermi2q` on registers matches Intel's spec, for all 32 registers at every
vector length: each lane of the result is the lane of `src2 ++ src1` its index names, and both clear
the destination above the vector length. -/
theorem perm_rr_matches (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) :
    MatchesSDM (.avx .W64 aw (permOp q (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (perm_feature q _ _ _)
    (fun p choice e he => (encode_perm_rr q aw d a b choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_perm_rr q aw d a b choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := evexPermRR_run q aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, hrel.zmm, zmms_get, zmms_get, zmms_get] at hstep
  generalize hw : BitVec.permute2N (permC q) (s₀.zmms.get d) (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, permFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_perm_rr, hw]; try exact Iff.rfl

theorem perm_rr_placeable (q : Bool) (aw : AvxWidth) (d a b : AvxReg aw) :
    Placeable (.avx .W64 aw (permOp q (.avx d) (.avx a) (.avx b))) :=
  placeable_of_one_row _ _ fun val => rows_perm_rr q aw d a b val

/-! ## With a memory source -/

theorem Outcome.bind_ok_id {α} (x : Outcome α) : x.bind Outcome.ok = x := by
  induction x with
  | choose w k ih => simp only [Outcome.bind_choose, ih]
  | _ => rfl

/-- The unmasked vector read of the memory forms (`Vector_Mem_Read`, no broadcast) is one read of the
whole vector. -/
theorem Vector_Mem_Read_aw (q : Bool) (aw : AvxWidth) (seg : Segment) (ea : Bits) (σ : St) :
    (Vector_Mem_Read (aw.bits : Int) (permC q : Int) false seg ea).run σ =
      (Logical_Mem_Read seg ea (((aw.bytes : Nat) : Int) * 8)).run σ := by
  cases q <;> cases aw <;>
    simp (config := {decide := true}) only [Vector_Mem_Read, permC, run_bind, Isa.assert, Isa.div, run_lift_ok,
      AvxWidth.bits, AvxWidth.bytes, ite_true, ite_false, run_pure,
      Outcome.pure_eq, Outcome.bind_ok] <;>
    exact Outcome.bind_ok_id _

/-- The vector read where Kraken's load of the whole vector succeeds returns Kraken's value. -/
theorem Vector_Mem_Read_det_rel (q : Bool) (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (i : Int)
    (hload : Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ((Vector_Mem_Read (aw.bits : Int) (permC q : Int) false seg ⟨64, a⟩).run σ).Det
      (⟨aw.bits, BitVec.ofInt aw.bits i⟩, σ) := by
  rw [Vector_Mem_Read_aw]
  have hn0 : 0 < aw.bytes := by cases aw <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a aw.bytes hn0 i hload
  rw [← hr.mem] at hload
  have := Logical_Mem_Read_det_sz σ h seg hseg a aw.bytes hn0 (by cases aw <;> decide) .Memory_Read (by decide) i
    hload hl0 hln
  cases aw <;> exact this

/-- The vector read faults where Kraken's load of the whole vector fails. -/
theorem Vector_Mem_Read_fault_rel (q : Bool) (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ)
    (hr : Rel st σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (hload : Mem.loadInt st.data.dmem a aw.bytes = none) (P : Bits × St → Prop) :
    ¬ ((Vector_Mem_Read (aw.bits : Int) (permC q : Int) false seg ⟨64, a⟩).run σ).All P := by
  rw [Vector_Mem_Read_aw]
  exact Logical_Mem_Read_faultN aw.bytes (by cases aw <;> decide) st σ h hr seg hseg a P (by simp [hload])

/-- The EVEX `vpermi2d`/`vpermi2q` forms with the second source from memory. -/
def evexPermMem (q : Bool) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (permC q : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let s1 := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s2 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW q d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s3 := (← Vector_Mem_Read (aw.bits : Int) (permC q : Int) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) segment effective_address)
  Next_IP_write next_ip0
  let result := (← Instr_PERMI2_m (permC q : Int) (aw.bits : Int) s1 k s2 s3 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What EVEX `vpermi2d`/`vpermi2q` with a memory source does after the read of `v`. -/
def evexPermMemTail (q : Bool) (aw : AvxWidth) (dst idx a : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) :
    M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PERMI2_m (permC q : Int) (aw.bits : Int) idx (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vpermi2d`/`vpermi2q` with a memory source, up to the memory read. -/
theorem evexPermMem_step (q : Bool) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 q.toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (evexPermMem q aw dst src1 dc)).run σ =
        ((Vector_Mem_Read (aw.bits : Int) (permC q : Int) false seg ⟨64, addr⟩).run (resetStep σ)).bind
          fun r => (evexPermMemTail q aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) = false := by rw [hpp]; decide
  simp only [step, evexPermMem, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run q _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, evexPermMemTail]
  rfl

theorem evexPermMemTail_run (q : Bool) (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (x y v : BitVec aw.bits) :
    (evexPermMemTail q aw dst ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.permute2N (permC q) x y v).setWidth 512) σ nip) := by
  simp only [evexPermMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PERMI2_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem permFormM_ok (q : Bool) (aw : AvxWidth) :
    PermForm (permFormM q aw) true q ∧ (permFormM q aw).encoding.disp8n = aw.bytes := by
  cases q <;> cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem permFormM_run (q : Bool) (aw : AvxWidth) (dc : Decode) : FormName.run (permFormM q aw) dc =
    evexPermMem q aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases q <;> cases aw
  · exact (congrFun FormName.run_VPERMI2D_XMMu32_MASKmskw_XMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2D_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2D_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2Q_XMMu64_MASKmskw_XMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2Q_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMI2Q_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl

theorem rows_perm_mem (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (permOp q (.avx d) (.avx a) (.mem m))) val =
      [evexRow (permFormM q aw) a.base.num [.reg d.base.num false false, .evexMem (permFormM q aw) m]] := by
  cases q
  · exact (show rows (.avx .W64 aw (.vpermi2 .W32 (.avx d) (.avx a) (.mem m))) val = _ from rfl)
  · exact (show rows (.avx .W64 aw (.vpermi2 .W64 (.avx d) (.avx a) (.mem m))) val = _ from rfl)

theorem rows_perm32 (q : Bool) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W32 aw (permOp q dst a b)) val = rows32 (avxMem3? dst a b) (rows (.avx .W64 aw (permOp q dst a b)) val) := by
  cases q
  · exact (show rows (.avx .W32 aw (.vpermi2 .W32 dst a b)) val = _ from rfl)
  · exact (show rows (.avx .W32 aw (.vpermi2 .W64 dst a b)) val = _ from rfl)

/-- The memory shapes at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem perm_rows_memA {ad : Width} (had : AddrW ad) (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (val : Val) (r : Row) (hq : r ∈ rows (.avx ad aw (permOp q (.avx d) (.avx a) (.mem m))) val) :
    r ∈ [evexRow (permFormM q aw) a.base.num [.reg d.base.num false false, .evexMem (permFormM q aw) m]].map
      (·.withAsz (ad == .W32)) := by
  rcases had with rfl | rfl
  · rw [rows_perm32, rows_perm_mem] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · rw [rows_perm_mem] at hq
    simp only [List.mem_singleton, List.map_cons, List.map_nil] at hq ⊢
    rw [hq]; rfl

/-- What `encode` gives for an EVEX `vpermi2d`/`vpermi2q` with a memory source, at address size `ad`
(a `67` at 32 bits). -/
theorem encode_perm_memA {ad : Width} (had : AddrW ad) (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (permOp q (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = permFormM q aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = q ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := perm_rows_memA had q aw d a m val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr'
  subst hr'
  obtain ⟨hf, hn⟩ := permFormM_ok q aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok ha (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn] at hm
  cases hmf : memFieldsN val wide aw.bytes m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, by cases q <;> cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl,
      rfl, hb, _, rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vpermi2d`/`vpermi2q` with a memory source: the load must succeed. -/
theorem interp_perm_mem [Labels] (q : Bool) (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (permOp q (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.permute2N (permC q) (st.zmms.get d) (st.zmms.get a) (BitVec.ofInt aw.bits i)),
          p.upper⟩ := by
  simp only [permute2N_permC]
  cases q <;>
  · simp only [permOp, Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vpermi2d`/`vpermi2q` with a memory source matches Intel's spec, for all 32 registers,
every vector length and every memory operand in scope, at either address size: both fault when the
vector is not mapped, with no alignment check; otherwise both permute. -/
theorem perm_mem_matchesA {ad : Width} (had : AddrW ad) (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) :
    MatchesSDM (.avx ad aw (permOp q (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (perm_feature q _ _ _)
    (fun p choice e he => (encode_perm_memA had q aw d a m choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_perm_memA had q aw d a m choice _ e he
  have ha32 := RegMm.num_lt32 a.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  obtain ⟨seg, hseg, hstep⟩ := evexPermMem_step q aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]) (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, permFormM_run, hdc, hstep] at hrun
  have hK := interp_perm_mem q ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Vector_Mem_Read_fault_rel q aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A hl _
  | some i =>
    generalize hw : BitVec.permute2N (permC q) (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Vector_Mem_Read_det_rel q aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
        hseg A i hl
      have ht := evexPermMemTail_run q aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) hdst
        dc p.upper.toBitVec (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem perm_mem_placeable (q : Bool) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) :
    Placeable (.avx .W64 aw (permOp q (.avx d) (.avx a) (.mem m))) :=
  placeable_of_one_row _ _ fun val => rows_perm_mem q aw d a m val

/-! ## Every shape -/

/-- Every `vpermi2d`/`vpermi2q` shape the encoder accepts at 64-bit addresses. -/
theorem perm_proved (q : Bool) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (permOp q dst a b)) ∧ Placeable (.avx .W64 w (permOp q dst a b)) := by
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at h
  · exact ⟨perm_rr_matches q w d x y, perm_rr_placeable q w d x y⟩
  · exact ⟨perm_mem_matchesA (.inr rfl) q w d x mb, perm_mem_placeable q w d x mb⟩

/-- Every `vpermi2d`/`vpermi2q` at a 32-bit address size: from a memory operand in scope there, the
EVEX row at 64 bits with a `67`; every other shape has no rows. -/
theorem perm32_proved (q : Bool) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (permOp q dst a b)) ∧ Placeable (.avx .W32 w (permOp q dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (rows_perm32 q w dst a b) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  exact ⟨perm_mem_matchesA (.inl rfl) q w d x m,
    placeable32_of_one_row _ m hs _ (rows_perm32 q w _ _ _) (rows_perm_mem q w d x m)⟩

theorem vpermi2q_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpermi2 .W64 dst a b)) ∧ Placeable (.avx .W64 w (.vpermi2 .W64 dst a b)) :=
  perm_proved true w dst a b h

theorem vpermi2d_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpermi2 .W32 dst a b)) ∧ Placeable (.avx .W64 w (.vpermi2 .W32 dst a b)) :=
  perm_proved false w dst a b h

theorem vpermi2q32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpermi2 .W64 dst a b)) ∧ Placeable (.avx .W32 w (.vpermi2 .W64 dst a b)) :=
  perm32_proved true w dst a b

theorem vpermi2d32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpermi2 .W32 dst a b)) ∧ Placeable (.avx .W32 w (.vpermi2 .W32 dst a b)) :=
  perm32_proved false w dst a b

end KrakenSDM.Spec
