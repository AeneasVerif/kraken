module

public import KrakenSDM.Proofs.Shuffle
import all Kraken.Mem

open Kraken.X64

/-!
# `sha256msg1`, `sha256msg2` and `sha256rnds2`

Soundness and completeness of Kraken's SHA instructions (`NP 0F 38 CC /r`, `NP 0F 38 CD /r`,
`NP 0F 38 CB /r`), for `xmm0` to `xmm15`, from a register or any memory operand in scope.

The spec's `Instr_SHA256MSG1`, `Instr_SHA256MSG2` and `Instr_SHA256RNDS2` are Kraken's
`Sha256.msg1`, `Sha256.msg2` and `Sha256.rounds2` (`Instr_SHA256MSG1_eq`, ...): the spec's helpers
`Sigma0`, `Sigma1`, `SHA::S0`, `SHA::S1`, `SHA::Ch` and `SHA::Maj` are Kraken's `σ₀`, `σ₁`, `Σ₀`, `Σ₁`,
`ch` and `maj`, and the rounds agree up to the order of the additions. `sha256rnds2` reads `xmm0` on
both sides. Both sides keep bits 128 and up of the destination, and both fault on a memory operand
that is not 16-byte aligned or is unmapped. The spec's forms raise #UD without `CPUID.SHA`, which
`Inv` provides when the instruction's features (`sha`) are assumed (`matches_of_stepWith`,
`matches_of_faultWith`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The SHA functions -/

theorem Bits.xor_mk {n} (a b : BitVec n) : Logic.xor (⟨n, a⟩ : Bits) ⟨n, b⟩ = ⟨n, a ^^^ b⟩ := by
  simp [Logic.xor, Bits.xor, Bits.same]
theorem Bits.and_mk {n} (a b : BitVec n) : Logic.and (⟨n, a⟩ : Bits) ⟨n, b⟩ = ⟨n, a &&& b⟩ := by
  simp [Logic.and, Bits.and, Bits.same]
theorem Bits.not_mk {n} (a : BitVec n) : Logic.not (⟨n, a⟩ : Bits) = ⟨n, ~~~a⟩ := rfl
theorem Isa.Rotate_Right_mk {n} (a : BitVec n) (k : Int) : Isa.Rotate_Right ⟨n, a⟩ k = ⟨n, a.rotateRight k.toNat⟩ := rfl
theorem Isa.Shift_Right_Logical_mk {n} (a : BitVec n) (k : Int) :
    Isa.Shift_Right_Logical ⟨n, a⟩ k = ⟨n, a >>> k.toNat⟩ := rfl

theorem Sigma0_mk (a : BitVec 32) : Sigma0 ⟨32, a⟩ = ⟨32, Sha256.sigma0 a⟩ := by
  simp [Sigma0, Id.run, Isa.Rotate_Right_mk, Isa.Shift_Right_Logical_mk, Bits.xor_mk, Sha256.sigma0]; rfl
theorem Sigma1_mk (a : BitVec 32) : Sigma1 ⟨32, a⟩ = ⟨32, Sha256.sigma1 a⟩ := by
  simp [Sigma1, Id.run, Isa.Rotate_Right_mk, Isa.Shift_Right_Logical_mk, Bits.xor_mk, Sha256.sigma1]; rfl
theorem SHA.S0_mk (a : BitVec 32) : SHA.S0 ⟨32, a⟩ = ⟨32, Sha256.Sigma0 a⟩ := by
  simp [SHA.S0, Id.run, Isa.Rotate_Right_mk, Bits.xor_mk, Sha256.Sigma0]; rfl
theorem SHA.S1_mk (a : BitVec 32) : SHA.S1 ⟨32, a⟩ = ⟨32, Sha256.Sigma1 a⟩ := by
  simp [SHA.S1, Id.run, Isa.Rotate_Right_mk, Bits.xor_mk, Sha256.Sigma1]; rfl
theorem SHA.Ch_mk (a b c : BitVec 32) : SHA.Ch ⟨32, a⟩ ⟨32, b⟩ ⟨32, c⟩ = ⟨32, Sha256.ch a b c⟩ := by
  simp [SHA.Ch, Id.run, Bits.xor_mk, Bits.and_mk, Bits.not_mk, Sha256.ch]; rfl
theorem SHA.Maj_mk (a b c : BitVec 32) : SHA.Maj ⟨32, a⟩ ⟨32, b⟩ ⟨32, c⟩ = ⟨32, Sha256.maj a b c⟩ := by
  simp [SHA.Maj, Id.run, Bits.xor_mk, Bits.and_mk, Sha256.maj]; rfl

theorem slice32 (x : BitVec 128) (lo : Int) :
    Sliceable.slice (⟨128, x⟩ : Bits) lo 32 = ⟨32, (x >>> lo.toNat).setWidth 32⟩ := rfl

theorem lane32_eq (x : BitVec 128) (i : Nat) : x.lane 32 i = (x >>> (32 * i)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.lane, BitVec.getLsbD_ushiftRight, hj]

theorem ofLanes_congr (w c : Nat) (f g : Nat → BitVec c) (h : ∀ i < w / c, f i = g i) :
    BitVec.ofLanes w c f = BitVec.ofLanes w c g := by
  unfold BitVec.ofLanes
  exact foldl_or_congr (fun i => _) (fun i => _) _ _ fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- Four dwords set from the top down in a 128-bit zero. -/
theorem setSlice4 (a b c d : BitVec 32) :
    Isa.setSlice (Isa.setSlice (Isa.setSlice (Isa.setSlice (Isa.Zero 128) 96 32 ⟨32, a⟩) 64 32 ⟨32, b⟩) 32 32
      ⟨32, c⟩) 0 32 ⟨32, d⟩ = ⟨128, BitVec.ofLanes 128 32 fun | 0 => d | 1 => c | 2 => b | _ => a⟩ := by
  simp only [Isa.Zero, Isa.setSlice_mk]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.ofLanes, getLsbD_laneFold 128 32 (by decide)]
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 32 ∧ i = 32 * k + j := ⟨i / 32, i % 32, Nat.mod_lt _ (by omega), by omega⟩
  have hk : (32 * k + j) / 32 = k := by omega
  have hm : (32 * k + j) % 32 = j := by omega
  rw [hk, hm]
  obtain _|_|_|_|k := k
  all_goals try omega
  all_goals simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  all_goals obtain _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j := j
  all_goals try omega
  all_goals simp (config := {decide := true})

/-- Kraken's `toBitVec32x4` is its four 32-bit lanes. -/
theorem toBitVec32x4_lanes (x : BitVec 128) :
    x.toBitVec32x4 = (x.lane 32 0, x.lane 32 1, x.lane 32 2, x.lane 32 3) := rfl

/-- Kraken's `ofBitVec32x4` is `ofLanes` over the four dwords, lowest first. -/
theorem ofBitVec32x4_ofLanes4 (a b c d : BitVec 32) :
    BitVec.ofBitVec32x4 (a, b, c, d) = BitVec.ofLanes 128 32 fun | 0 => a | 1 => b | 2 => c | _ => d := by
  rw [ofBitVec32x4_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.ofLanes, getLsbD_laneFold 128 32 (by decide)]
  simp only [BitVec.getLsbD_append]
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 32 ∧ i = 32 * k + j := ⟨i / 32, i % 32, Nat.mod_lt _ (by omega), by omega⟩
  have hk : (32 * k + j) / 32 = k := by omega
  have hm : (32 * k + j) % 32 = j := by omega
  rw [hk, hm]
  obtain _|_|_|_|k := k
  all_goals try omega
  all_goals simp only [show 32 * 0 + j = j by omega, show 32 * (0 + 1) + j = j + 32 by omega,
    show 32 * (0 + 1 + 1) + j = j + 64 by omega, show 32 * (0 + 1 + 1 + 1) + j = j + 96 by omega]
  all_goals simp (config := {decide := true}) [hj, show j < 128 by omega, show j + 32 < 128 by omega,
    show j + 64 < 128 by omega, show j + 96 < 128 by omega]
  all_goals (try congr 1) <;> (try omega)

/-- `ofBitVec32x4_ofLanes4` for any argument: Kraken's terms build the tuple with types (`Tuple`,
`Lanes`) that `simp` does not unfold, so the rewrite is stated on a variable. -/
theorem ofBitVec32x4_ofLanes (l : Lanes .W32 .W128) :
    BitVec.ofBitVec32x4 l = BitVec.ofLanes 128 32 fun | 0 => l.1 | 1 => l.2.1 | 2 => l.2.2.1 | _ => l.2.2.2 := by
  obtain ⟨a, b, c, d⟩ := l
  exact ofBitVec32x4_ofLanes4 a b c d

theorem Instr_SHA256MSG1_eq (x y : BitVec 128) :
    Instr_SHA256MSG1 ⟨128, x⟩ ⟨128, y⟩ = ⟨128, Sha256.msg1 x y⟩ := by
  simp only [Instr_SHA256MSG1, Id.run, slice32]
  simp only [show Int.toNat 0 = 0 from rfl, show Int.toNat 32 = 32 from rfl, show Int.toNat 64 = 64 from rfl,
    show Int.toNat 96 = 96 from rfl]
  simp only [pure, Sigma0_mk, Bits.add_mk, setSlice4]
  simp only [Sha256.msg1, toBitVec32x4_lanes, ofBitVec32x4_ofLanes]
  congr 1

theorem Instr_SHA256MSG2_eq (x y : BitVec 128) :
    Instr_SHA256MSG2 ⟨128, x⟩ ⟨128, y⟩ = ⟨128, Sha256.msg2 x y⟩ := by
  simp only [Instr_SHA256MSG2, Id.run, slice32]
  simp only [show Int.toNat 0 = 0 from rfl, show Int.toNat 32 = 32 from rfl, show Int.toNat 64 = 64 from rfl,
    show Int.toNat 96 = 96 from rfl]
  simp only [pure, Sigma1_mk, Bits.add_mk, setSlice4]
  simp only [Sha256.msg2, toBitVec32x4_lanes, ofBitVec32x4_ofLanes]
  congr 1

theorem Instr_SHA256RNDS2_eq (x y z : BitVec 128) :
    Instr_SHA256RNDS2 ⟨128, x⟩ ⟨128, y⟩ ⟨128, z⟩ = ⟨128, Sha256.rounds2 x y z⟩ := by
  simp only [Instr_SHA256RNDS2, Id.run, slice32, Isa.intRange]
  simp (config := {decide := true}) [List.range, List.range.loop]
  simp only [SHA.S0_mk, SHA.S1_mk, SHA.Ch_mk, SHA.Maj_mk, Bits.add_mk, pure, setSlice4]
  simp only [Sha256.rounds2, Sha256.WorkingVars.iteration, toBitVec32x4_lanes, ofBitVec32x4_ofLanes,
    BitVec.zero_add, BitVec.add_zero]
  congr 1
  apply ofLanes_congr
  intro i hi
  obtain _|_|_|_|i := i
  all_goals try omega
  all_goals simp only [lane32_eq, Nat.mul_zero, Nat.mul_one, BitVec.ushiftRight_zero', Nat.reduceMul]
  all_goals ac_nf

/-! ## The instructions -/

/-- The three SHA instructions. -/
inductive ShaOp | msg1 | msg2 | rnds2

/-- Kraken's constructor. -/
def ShaOp.kop : ShaOp → AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128
  | .msg1 => .sha256msg1 | .msg2 => .sha256msg2 | .rnds2 => .sha256rnds2

/-- The register form. -/
def ShaOp.rr : ShaOp → FormName
  | .msg1 => .SHA256MSG1_XMMi32_XMMi32_SHA | .msg2 => .SHA256MSG2_XMMi32_XMMi32_SHA
  | .rnds2 => .SHA256RNDS2_XMMi32_XMMi32_SHA

/-- The memory form. -/
def ShaOp.rm : ShaOp → FormName
  | .msg1 => .SHA256MSG1_XMMi32_MEMi32_SHA | .msg2 => .SHA256MSG2_XMMi32_MEMi32_SHA
  | .rnds2 => .SHA256RNDS2_XMMi32_MEMi32_SHA

/-- Kraken's result from the destination, the source and `xmm0` (read by `sha256rnds2` only). -/
def ShaOp.f : ShaOp → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128
  | .msg1, a, b, _ => Sha256.msg1 a b | .msg2, a, b, _ => Sha256.msg2 a b | .rnds2, a, b, w => Sha256.rounds2 a b w

/-- The spec's element function. -/
def ShaOp.spec : ShaOp → Bits → Bits → Bits → Bits
  | .msg1, a, b, _ => Instr_SHA256MSG1 a b | .msg2, a, b, _ => Instr_SHA256MSG2 a b
  | .rnds2, a, b, w => Instr_SHA256RNDS2 a b w

theorem ShaOp.spec_mk (o : ShaOp) (x y z : BitVec 128) : o.spec ⟨128, x⟩ ⟨128, y⟩ ⟨128, z⟩ = ⟨128, o.f x y z⟩ := by
  cases o
  · exact Instr_SHA256MSG1_eq x y
  · exact Instr_SHA256MSG2_eq x y
  · exact Instr_SHA256RNDS2_eq x y z

theorem ShaOp.rows (o : ShaOp) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) (val : Val) :
    rows (.avx .W64 .W128 (o.kop dst src)) val = psRows o.rr o.rm .W128 dst src := by
  cases o <;> rfl

/-- `CPUID.SHA` holds wherever a SHA instruction may run. -/
theorem sha_feature {aw : Width} (o : ShaOp) (dst : AvxDst .W128) (src : AvxRegOrMem .W128) :
    ∀ F : Features, (Instr.avx aw .W128 (o.kop dst src)).features ≤ F → ∀ σ, Inv σ F → σ.cpuidSha = true :=
  fun _ hF _ h => h.sha (hF.2.1 (by cases o <;> rfl))

/-- The spec reads `xmm0` as the low 128 bits of `ZMM0`. -/
theorem XMM0_run (σ : St) : (XMM 0).run σ = .ok (⟨128, (σ.zmm RegMm.mm0.fin).setWidth 128⟩, σ) := by
  simp only [XMM, ZMM, run_bind, show (0 : Int) = (RegMm.mm0.num : Int) from rfl, regIndex_fin, run_lift_ok,
    run_get, Outcome.bind, run_pure, Sliceable.slice_mk]
  simp [show RegMm.mm0.num = 0 from rfl]

/-- The spec's SHA checks that pass in every setting the encoder produces. -/
theorem sha_checks (σ : St) (hsha : σ.cpuidSha = true) (c : Instruction_Context) :
    («cond_CPUID(SHA)» c).run σ = .ok (false, σ) := by
  simp [«cond_CPUID(SHA)», CPUID_SHA, hsha]

theorem interp_sha_rr [Labels] (o : ShaOp) (d s : RegMm) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (o.kop (.avx (.xmm d)) (.avx (.xmm s)))) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        (o.f (st.zmms.get (.xmm d)) (st.zmms.get (.xmm s)) (st.zmms.get (.xmm .mm0))), p.upper⟩ := by
  cases o <;> simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All,
    ShaOp.kop, ShaOp.f, BitVec.setWidth_eq] <;> rfl

theorem interp_sha_rm [Labels] (aw : Width) (o : ShaOp) (d : RegMm) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (o.kop (.avx (.xmm d)) (.mem m))) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post ⟨st.setAvxLegacyReg (.xmm d)
          (o.f (st.zmms.get (.xmm d)) (BitVec.ofInt 128 i) (st.zmms.get (.xmm .mm0))), p.upper⟩ := by
  cases o <;>
  · simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Kraken.Effects.All, ShaOp.kop, ShaOp.f]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, isAligned]
    by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
    · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false, true_and]
      rw [Kraken.Effects.All_require_read_access]
      cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
      | none => simp [Kraken.Effects.All]
      | some i => simp; rfl
    · simp_all [Kraken.Effects.All]

/-- The spec's SHA register form. -/
theorem sha_rr_run (o : ShaOp) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ)
    (hsha : σ.cpuidSha = true) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = false)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) :
    (step (o.rr.run (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (o.f ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128)
        ((σ.zmm RegMm.mm0.fin).setWidth 128)) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : Calculate_RM (e.decode pc σ.ds).mod (e.decode pc σ.ds).rm (e.decode pc σ.ds).context = xidx s.num := by
    simp only [Enc.decode, hrm, Option.getD_some]
    exact Calculate_RM_reg _ s.num hs (by simp only [Enc.context, hB]) rfl rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hosz' : (e.decode pc σ.ds).context.osz_prefix_present = false := by simp only [Enc.decode, Enc.context, hosz]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  have hx := sha_checks (resetStep σ) hsha (e.decode pc σ.ds).context
  cases o <;>
  · simp only [ShaOp.rr, FormName.run_SHA256MSG1_XMMi32_XMMi32_SHA, FormName.run_SHA256MSG2_XMMi32_XMMi32_SHA,
      FormName.run_SHA256RNDS2_XMMi32_XMMi32_SHA, step, Form.SHA256MSG1_XMMi32_XMMi32_SHA,
      Form.SHA256MSG2_XMMi32_XMMi32_SHA,
      Form.SHA256RNDS2_XMMi32_XMMi32_SHA, hdr, hsr, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
    simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, XMM0_run, Outcome.bind, hrep, hosz', IsaEq.eq_decide,
      decide_true, Logic.not_bool, Logic.and_bool, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true,
      ite_false, cond_REP_Not0, cond_OSZ_Prefix, bne_self_eq_false]
    simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, hx, Bool.false_eq_true,
      ite_false, run_Next_IP_write, hvex, hevex, Logic.or_bool, Bool.or_false]
    simp only [Instr_SHA256MSG1_eq, Instr_SHA256MSG2_eq, Instr_SHA256RNDS2_eq]
    rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
      popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl,
      Write_XMM_run _ (popStart_inv σ _ h) d hd]
    simp only [Outcome.bind, run_Branch_Taken]
    rfl

/-- What `encode` gives for a SHA instruction between registers: `NP 0F 38 op /r`. -/
theorem encode_sha_rr (o : ShaOp) (d s : RegMm) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 .W128 (o.kop (.avx (.xmm d)) (.avx (.xmm s)))) choice val = some e) :
    d.num < 16 ∧ s.num < 16 ∧ e.form = o.rr ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.osz = false := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [ShaOp.rows] at hr
  simp only [psRows] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
    simp only [hd, hs, ite_true, ite_false, Option.toList, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  cases o <;>
  · simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM, ShaOp.rr] at hm
    subst hm
    refine ⟨hd, hs, rfl, ?_⟩
    simp (config := {decide := true})

theorem sha_rr_matches (o : ShaOp) (d s : RegMm) :
    MatchesSDM (.avx .W64 .W128 (o.kop (.avx (.xmm d)) (.avx (.xmm s)))) := by
  refine matches_of_stepWith _ _ (sha_feature o _ _) (hi := by cases o <;> rfl) fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hsha => ⟨?_⟩
  obtain ⟨hd, hs, hf, hlen, hrm, hR, hB, hosz⟩ := encode_sha_rr o d s choice _ e he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he (by cases o <;> rfl), hf]; cases o <;> rfl
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hv : o.f (s₀.zmms.get (.xmm d)) (s₀.zmms.get (.xmm s)) (s₀.zmms.get (.xmm .mm0)) = v
  have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d v σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf, ← hu, ← hv, RegZmms.get_xmm, ← hrel.zmm]
    exact sha_rr_run o d s hd hs σ hinv hsha _ e hrep0 hosz hrm hR hB
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => by rw [interp_sha_rr, hv]; rfl⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d v σ p.upper.toBitVec)

/-- What `encode` gives for a SHA instruction from memory. -/
theorem encode_sha_m {aw : Width} (haw : AddrW aw) (o : ShaOp) (d : RegMm) (m : AddrExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.avx aw .W128 (o.kop (.avx (.xmm d)) (.mem m))) choice val = some e) :
    d.num < 16 ∧ e.form = o.rm ∧ e.fields.osz = false ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md r b x tail, memFields val wide m = some (md, r, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, r) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨hd, hform, hasz, hnp, hrest⟩ :=
    encode_sse_memA haw _ (by cases o <;> rfl) _ (fun _ => by cases o <;> rfl) o.rm d m choice val e
      (fun _ => by cases o <;> rfl) (by cases o <;> rfl) he
  exact ⟨hd, hform, hnp (by cases o <;> simp [ShaOp.rm, form_encoding]), hasz, hrest⟩

/-- What a SHA instruction from memory does after the read. -/
def shaMemTail (o : ShaOp) (d : RegMm) (nip : BitVec 64) (a w v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_XMM (xidx d.num) (o.spec a v w) false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's SHA memory form, up to the memory read. -/
theorem sha_m_step (o : ShaOp) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hsha : σ.cpuidSha = true)
    (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none) (hosz : e.fields.osz = false) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (o.rm.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (shaMemTail o d nip ⟨128, (σ.zmm d.fin).setWidth 128⟩ ⟨128, (σ.zmm RegMm.mm0.fin).setWidth 128⟩
            r.1).run r.2 := by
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
  have hx := sha_checks (resetStep σ) hsha (e.decodeA pc σ.ds).context
  cases o <;>
  · simp only [ShaOp.rm, FormName.run_SHA256MSG1_XMMi32_MEMi32_SHA, FormName.run_SHA256MSG2_XMMi32_MEMi32_SHA,
      FormName.run_SHA256RNDS2_XMMi32_MEMi32_SHA, step, Form.SHA256MSG1_XMMi32_MEMi32_SHA,
      Form.SHA256MSG2_XMMi32_MEMi32_SHA,
      Form.SHA256RNDS2_XMMi32_MEMi32_SHA, hd_as, hd_mod, hd_rm, hd_ip, hdr]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Read_XMM_run _ hτ d hd, XMM0_run, hrep, hosz', IsaEq.eq_decide, decide_true,
      Logic.not_bool, Logic.and_bool, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      cond_REP_Not0, cond_OSZ_Prefix, bne_self_eq_false]
    simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, hx, Bool.false_eq_true,
      ite_false, hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, shaMemTail, ShaOp.spec]
    rfl

theorem shaMemTail_run (o : ShaOp) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (x w v : BitVec 128) :
    (shaMemTail o d nip ⟨128, x⟩ ⟨128, w⟩ ⟨128, v⟩).run (resetStep σ) = .ok ((), xmmPost d (o.f x v w) σ nip) := by
  simp only [shaMemTail, run_bind, Outcome.bind, run_Next_IP_write, ShaOp.spec_mk]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem sha_m_matches {aw : Width} (haw : AddrW aw) (o : ShaOp) (d : RegMm) (m : AddrExpr) :
    MatchesSDM (.avx aw .W128 (o.kop (.avx (.xmm d)) (.mem m))) := by
  refine matches_of_faultWithA _ _ (sha_feature o _ _) (hi := by cases o <;> rfl) fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hsha => ⟨?_⟩
  obtain ⟨hd, hform, hosz, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sha_m haw o d m choice _ e he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he (by cases o <;> rfl), hform]; cases o <;> rfl
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := sha_m_step o d hd σ hinv hsha p.lower.toBitVec e hrep0 hosz md rm hrm hR haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  have hx0 : (σ.zmm RegMm.mm0.fin).setWidth 128 = s₀.zmms.get (.xmm .mm0) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx, hx0] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (shaMemTail o d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩ ⟨128, s₀.zmms.get (.xmm .mm0)⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_sha_rm aw o d m s₀ p dp hdp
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
    generalize hv : o.f (s₀.zmms.get (.xmm d)) (BitVec.ofInt 128 i) (s₀.zmms.get (.xmm .mm0)) = v
    have hr := xmm_rel d v s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d v σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) v, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, hv, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (shaMemTail o d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩
          ⟨128, s₀.zmms.get (.xmm .mm0)⟩ r.1).run r.2)
        (b := ((), xmmPost d v σ p.upper.toBitVec))
        (by rw [shaMemTail_run o d hd σ hinv _ _ _ _, hv]; rfl)
      rw [hrun]
      exact hdet.all P

theorem sha_rr_placeable (o : ShaOp) (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) :
    Placeable (.avx .W64 .W128 (o.kop (.avx (.xmm d)) (.avx (.xmm s)))) :=
  placeable_of_one_row _ (row0 o.rr [.reg d.num false false, .rmReg s.num false false]) fun _ => by
    rw [ShaOp.rows]; simp [psRows, hd, hs]

theorem sha_m_placeable (o : ShaOp) (d : RegMm) (hd : d.num < 16) (m : AddrExpr) :
    Placeable (.avx .W64 .W128 (o.kop (.avx (.xmm d)) (.mem m))) :=
  placeable_of_one_row _ (row0 o.rm [.reg d.num false false, .rmMem m]) fun _ => by
    rw [ShaOp.rows]; simp [psRows, hd]

/-- Every `sha256msg1` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem sha256msg132_proved {v : AvxWidth} (dst : AvxDst .W128) (src : AvxRegOrMem .W128) :
    MatchesSDM (.avx .W32 v (.sha256msg1 dst src)) ∧ Placeable (.avx .W32 v (.sha256msg1 dst src)) := by
  cases v
  case W128 =>
    refine avx32_of_mem _ (avxMem? dst src) (fun _ => rfl) fun a ha hs => ?_
    rcases dst with (d | d | d) | m0 <;> rcases src with (s | s | s) | m <;> cases ha
    all_goals first
      | exact sse32_of_row _ a hs (fun _ => rfl) (d.num < 16)
          (row0 .SHA256MSG1_XMMi32_MEMi32_SHA [.reg d.num false false, .rmMem a]) (fun _ => rfl) fun _ => sha_m_matches (.inl rfl) .msg1 d a
      | exact avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl
  all_goals exact avx32_no_rows _ none (fun _ => rfl) fun _ => rfl

/-- Every `sha256msg2` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem sha256msg232_proved {v : AvxWidth} (dst : AvxDst .W128) (src : AvxRegOrMem .W128) :
    MatchesSDM (.avx .W32 v (.sha256msg2 dst src)) ∧ Placeable (.avx .W32 v (.sha256msg2 dst src)) := by
  cases v
  case W128 =>
    refine avx32_of_mem _ (avxMem? dst src) (fun _ => rfl) fun a ha hs => ?_
    rcases dst with (d | d | d) | m0 <;> rcases src with (s | s | s) | m <;> cases ha
    all_goals first
      | exact sse32_of_row _ a hs (fun _ => rfl) (d.num < 16)
          (row0 .SHA256MSG2_XMMi32_MEMi32_SHA [.reg d.num false false, .rmMem a]) (fun _ => rfl) fun _ => sha_m_matches (.inl rfl) .msg2 d a
      | exact avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl
  all_goals exact avx32_no_rows _ none (fun _ => rfl) fun _ => rfl

/-- Every `sha256rnds2` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem sha256rnds232_proved {v : AvxWidth} (dst : AvxDst .W128) (src : AvxRegOrMem .W128) :
    MatchesSDM (.avx .W32 v (.sha256rnds2 dst src)) ∧ Placeable (.avx .W32 v (.sha256rnds2 dst src)) := by
  cases v
  case W128 =>
    refine avx32_of_mem _ (avxMem? dst src) (fun _ => rfl) fun a ha hs => ?_
    rcases dst with (d | d | d) | m0 <;> rcases src with (s | s | s) | m <;> cases ha
    all_goals first
      | exact sse32_of_row _ a hs (fun _ => rfl) (d.num < 16)
          (row0 .SHA256RNDS2_XMMi32_MEMi32_SHA [.reg d.num false false, .rmMem a]) (fun _ => rfl) fun _ => sha_m_matches (.inl rfl) .rnds2 d a
      | exact avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl
  all_goals exact avx32_no_rows _ none (fun _ => rfl) fun _ => rfl

end KrakenSDM.Spec
