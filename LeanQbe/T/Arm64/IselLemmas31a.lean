module

public import LeanQbe.T.Arm64.IselLemmas30

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3.1a

Weakest-precondition correctness for `armTestOp`, `armSelectOp`, `armAddcOp`, and
`armSubbOp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Bit-test and carry/borrow flag helpers -/

private theorem ite_split {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simp only [hc, ↓reduceIte] at h; exact h⟩
  · exact Or.inr ⟨hc, by simp only [hc, ↓reduceIte] at h; exact h⟩

private theorem bind_some_split {α β : Type} {o : Option α} {f : α → Option β} {r : β}
    (h : (o >>= f) = some r) : ∃ a, o = some a ∧ f a = some r := by
  cases ho : o with
  | none => rw [ho] at h; exact nomatch h
  | some a => rw [ho] at h; exact ⟨a, rfl, h⟩

private theorem getLsbD_one_zero {m : Nat} (hm : 0 < m) : (1#m).getLsbD 0 = true := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hm))]
  rfl

private theorem getLsbD_one_of_pos {m i : Nat} (hm : 0 < m) (hi : 1 ≤ i) :
    (1#m).getLsbD i = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hm))]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hi))

private theorem getRegOrZr_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrZr (.low (.reg r) w) = (regs.getXReg r).toBitVec.setWidth w.bits := by
  cases w <;>
    (simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take]
     apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])

theorem andi_bit0_mask {rc : BitVec 64} {b : Bool}
    (hb : rc.setWidth 8 = BitVec.ofNat 8 b.toNat) :
    rc.setWidth 32 &&& 1#32 = if b then 1#32 else 0#32 := by
  have hb0 := congrArg (fun z => z.getLsbD 0) hb
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] at hb0 ⊢
    cases b <;> simp_all <;> decide
  · have h0 := getLsbD_one_of_pos (m := 32) (by decide) (Nat.pos_of_ne_zero hi0)
    cases b <;> simp [BitVec.getLsbD_and, h0]

theorem ne_of_tstBit0 {rc : BitVec 64} {b : Bool}
    (hb : rc.setWidth 8 = BitVec.ofNat 8 b.toNat) :
    CondCode.NE.interp (StatusFlags.from_result (rc.setWidth 32 &&& 1#32) { c := false, v :=
        false }) = b := by
  rw [andi_bit0_mask hb]; cases b <;> decide


/-! ## 2. `armTestOp`, `armSelectOp`, `armAddcOp`, and `armSubbOp` WP theorems -/

private theorem armAndsReg_wp [Host] (w : RegWidth) (rx ry : XReg) (s : MachineData) :
    _root_.Program.wp
      [ins (.ANDS_s (xzr w) (zr rx w) (sh ry))]
      (fun s' => s' = { s with
        status := StatusFlags.from_result
          ((s.regs.getXReg rx).toBitVec.setWidth w.bits &&&
            (s.regs.getXReg ry).toBitVec.setWidth w.bits)
          { c := false, v := false } })
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;>
      (simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero, Int.toNat_zero,
         BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
       exact hk _ rfl)

private theorem armAndsZero_wp [Host] (w : RegWidth) (s : MachineData) :
    _root_.Program.wp
      [ins (.ANDS_s (xzr w) (xzr w) { reg := xzr w, amount := 0, shift := .LSL })]
      (fun s' => s' = { s with
        status := StatusFlags.from_result (0#w.bits) { c := false, v := false } })
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;>
      (simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero, Int.toNat_zero,
         BitVec.shiftLeft_zero, BitVec.and_self]
       exact hk _ rfl)

private theorem test3264_eq_zero_of_and {n : Nat} (hn' : n = 32 ∨ n = 64)
    (x y : BitVec 64) (va vb : BitVec n)
    (hx : x.setWidth n = va) (hy : y.setWidth n = vb) :
    ((x.setWidth (armWidthOf n).bits &&& y.setWidth (armWidthOf n).bits) ==
      0#(armWidthOf n).bits) = ((va &&& vb) == 0#n) := by
  rcases hn' with rfl | rfl
  · rw [show armWidthOf 32 = .W32 from rfl, RegWidth.bits, MemWidth.bits, hx, hy]
  · rw [show armWidthOf 64 = .W64 from rfl, RegWidth.bits, MemWidth.bits]
    simp only [BitVec.setWidth_eq] at hx hy ⊢; rw [hx, hy]

private theorem armTestRegImm3264_wp [Host] {n : Nat} (hn' : n = 32 ∨ n = 64)
    (rx : XReg) (va vb vimm : BitVec n) (isSwap : Bool) (tst : List Instr) (s : MachineData)
    (hrx17 : rx ≠ .X17)
    (hvals : if isSwap then va = vimm ∧ vb = (s.regs.getXReg rx).toBitVec.setWidth n
      else va = (s.regs.getXReg rx).toBitVec.setWidth n ∧ vb = vimm)
    (hri : (let w := armWidthOf n; let c64 := vimm.setWidth 64
       if armIsValidLogicalImm w c64 then
         some [armIselInsI (.ANDS_i (xzr w) (zr rx w) (.int64 (Int64.ofBitVec c64)))]
       else if vimm == ~~~0#n then
         some [armIselInsI (.ANDS_s (xzr w) (zr rx w) (sh rx))]
       else if vimm == 0#n then
         some [armIselInsI (.ANDS_s (xzr w) (xzr w) { reg := xzr w, amount := 0, shift := .LSL })]
       else do
         let (cb, ry) ← armArgInIns .X17 (.imm vimm)
         some (cb ++ [armIselInsI (.ANDS_s (xzr w) (zr rx w) (sh ry))])) = some tst) :
    _root_.Program.wp (emitClean tst) (fun sx =>
      ∃ (w : RegWidth) (res : BitVec w.bits),
        sx.status = StatusFlags.from_result res { c := false, v := false } ∧
        (res == 0#w.bits) = ((va &&& vb) == 0#n) ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have heqAnd : ((s.regs.getXReg rx).toBitVec.setWidth n &&& vimm) = va &&& vb := by
    cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hvals
    · rw [hvals.1, hvals.2]
    · rw [hvals.1, hvals.2, BitVec.and_comm]
  dsimp only at hri
  have h0 := ite_split hri; clear hri; rcases h0 with ⟨_, hri⟩ | ⟨_, hri⟩
  · rcases Option.some.inj hri with rfl
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armAndsImm_wp (armWidthOf n) rx (vimm.setWidth 64) s) ?_
    rintro sx rfl
    refine ⟨armWidthOf n, _, rfl, ?_, rfl, frame_setStatus _ _⟩
    have hv : (vimm.setWidth 64).setWidth n = vimm := by
      rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
    rw [test3264_eq_zero_of_and hn' _ _ _ _ rfl hv, heqAnd]
  · have h0 := ite_split hri; clear hri; rcases h0 with ⟨hones, hri⟩ | ⟨_, hri⟩
    · have hone : vimm = ~~~0#n := beq_iff_eq.mp hones
      have hand1 : ∀ z : BitVec n, z &&& ~~~0#n = z := fun z => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      have hz0 : (s.regs.getXReg rx).toBitVec.setWidth n &&&
          (s.regs.getXReg rx).toBitVec.setWidth n = va &&& vb := by
        rw [BitVec.and_self, ← heqAnd, hone, hand1]
      rcases Option.some.inj hri with rfl
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armAndsReg_wp (armWidthOf n) rx rx s) ?_
      rintro sx rfl
      refine ⟨armWidthOf n, _, rfl, ?_, rfl, frame_setStatus _ _⟩
      rw [test3264_eq_zero_of_and hn' _ _ _ _ rfl rfl, hz0]
    · have h0 := ite_split hri; clear hri; rcases h0 with ⟨hzeros, hri⟩ | ⟨_, hri⟩
      · have hz : vimm = 0#n := beq_iff_eq.mp hzeros
        rcases Option.some.inj hri with rfl
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armAndsZero_wp (armWidthOf n) s) ?_
        rintro sx rfl
        refine ⟨armWidthOf n, _, rfl, ?_, rfl, frame_setStatus _ _⟩
        rw [← heqAnd, hz, BitVec.and_zero]
        rcases hn' with rfl | rfl <;> rfl
      · have h0 := bind_some_split hri; clear hri; rcases h0 with ⟨⟨cb, ry⟩, hb, hri⟩
        rcases Option.some.inj hri with rfl
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armArgIn_wp hn64 (v := vimm) hb rfl) ?_
        rintro s₁ ⟨hrb₁, hd₁, _, hfr₁⟩
        have hrx₁ : (s₁.regs.getXReg rx).toBitVec.setWidth n =
            (s.regs.getXReg rx).toBitVec.setWidth n := by
          have := hfr₁.1 (.reg rx) (fun h => hrx17 (by simpa using h))
          simpa [get_reg] using congrArg (BitVec.setWidth n) this
        refine armWp_mono (armStatusScratch_after (armAndsReg_wp (armWidthOf n) rx ry s₁)
          hd₁ (hfr₁.weaken (fun _ h => by simp at h ⊢; exact Or.inr h) (fun v => v.elim) rfl)) ?_
        rintro sx ⟨_, hst, hdm, hfr⟩
        refine ⟨armWidthOf n, _, hst, ?_, hdm, hfr⟩
        rw [test3264_eq_zero_of_and hn' _ _ _ _ hrx₁ hrb₁, heqAnd]

private theorem armTestRegImm816_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16)
    (rx : XReg) (va vb vimm : BitVec n) (isSwap : Bool) (tst : List Instr) (s : MachineData)
    (hrx17 : rx ≠ .X17)
    (hvals : if isSwap then va = vimm ∧ vb = (s.regs.getXReg rx).toBitVec.setWidth n
      else va = (s.regs.getXReg rx).toBitVec.setWidth n ∧ vb = vimm)
    (hri : (let c64 := vimm.setWidth 64
       if armIsValidLogicalImm .W32 c64 then
         some [armIselInsI (.ANDS_i (xzr .W32) (zr rx .W32) (.int64 (Int64.ofBitVec c64)))]
       else if vimm == 0#n then
         some [armIselInsI (.ANDS_s (xzr .W32) (xzr .W32)
           { reg := xzr .W32, amount := 0, shift := .LSL })]
       else
         some (armMovImmI .X17 c64 ++
           [armIselInsI (.ANDS_s (xzr .W32) (zr rx .W32) (sh .X17))])) = some tst) :
    _root_.Program.wp (emitClean tst) (fun sx =>
      ∃ (w : RegWidth) (res : BitVec w.bits),
        sx.status = StatusFlags.from_result res { c := false, v := false } ∧
        (res == 0#w.bits) = ((va &&& vb) == 0#n) ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hn32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have heqAnd : ((s.regs.getXReg rx).toBitVec.setWidth n &&& vimm) = va &&& vb := by
    cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hvals
    · rw [hvals.1, hvals.2]
    · rw [hvals.1, hvals.2, BitVec.and_comm]
  dsimp only at hri
  have h0 := ite_split hri; clear hri; rcases h0 with ⟨_, hri⟩ | ⟨_, hri⟩
  · rcases Option.some.inj hri with rfl
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armAndsImm_wp .W32 rx (vimm.setWidth 64) s) ?_
    rintro sx rfl
    refine ⟨.W32, _, rfl, ?_, rfl, frame_setStatus _ _⟩
    have hc32 : (vimm.setWidth 64).setWidth 32 = vimm.setWidth 32 :=
      BitVec.setWidth_setWidth_of_le _ (by decide)
    rw [RegWidth.bits, MemWidth.bits, hc32,
      subword_and_eq_zero hn32 (BitVec.setWidth_setWidth_of_le _ hn32), heqAnd]
  · have h0 := ite_split hri; clear hri; rcases h0 with ⟨hzeros, hri⟩ | ⟨_, hri⟩
    · have hz : vimm = 0#n := beq_iff_eq.mp hzeros
      rcases Option.some.inj hri with rfl
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armAndsZero_wp .W32 s) ?_
      rintro sx rfl
      refine ⟨.W32, _, rfl, ?_, rfl, frame_setStatus _ _⟩
      rw [RegWidth.bits, MemWidth.bits, ← heqAnd, hz, BitVec.and_zero]; simp
    · rcases Option.some.inj hri with rfl
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armMovImm_wp .X17 (vimm.setWidth 64) s) ?_
      rintro s₁ rfl
      refine armWp_mono (armStatusScratch_after (s := s)
        (armAndsReg_wp .W32 rx .X17 (wr s .X17 (vimm.setWidth 64)))
        rfl (frame_wr .X17 _ x17_mem_scratch maskNone)) ?_
      rintro sx ⟨_, hst, hdm, hfr⟩
      refine ⟨.W32, _, hst, ?_, hdm, hfr⟩
      simp only [RegWidth.bits, MemWidth.bits,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrx17.symm, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      rw [subword_and_eq_zero hn32 (BitVec.setWidth_setWidth_of_le _ hn32), heqAnd]

private theorem armTestDirect_wp [Host] {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) {va vb : BitVec n}
    {tst : List Instr} {s : MachineData}
    (ht : armTestDirectIns n pa pb = some tst)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean tst) (fun sx =>
      ∃ (w : RegWidth) (res : BitVec w.bits),
        sx.status = StatusFlags.from_result res { c := false, v := false } ∧
        (res == 0#w.bits) = ((va &&& vb) == 0#n) ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  dsimp only [armTestDirectIns] at ht
  have h0 := ite_split ht; clear ht; rcases h0 with ⟨hn3264, ht⟩ | ⟨hn816, ht⟩
  · have hn' : n = 32 ∨ n = 64 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => cases ht
      | reg rx => cases pb with
        | vec vr => exact vr.elim
        | imm cy =>
          exact armTestRegImm3264_wp hn' rx va vb cy false tst s
            (xreg_ne_scratch_of_not_mem (hga (.reg rx) (by simp [PArg.gprs]))).2
            ⟨(by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2 : _ = va).symm, hpb.symm⟩
            ht
        | gpr r2 => cases r2 with
          | SP => cases ht
          | reg ry =>
            rcases Option.some.inj ht with rfl
            simp only [emitClean_cons, emitClean_nil]
            have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hrb : (s.regs.getXReg ry).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            refine armWp_mono (armAndsReg_wp (armWidthOf n) rx ry s) ?_
            rintro sx rfl
            exact ⟨armWidthOf n, _, rfl, test3264_eq_zero_of_and hn' _ _ _ _ hra hrb,
              rfl, frame_setStatus _ _⟩
    | imm cx => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => cases ht
        | reg ry =>
          exact armTestRegImm3264_wp hn' ry va vb cx true tst s
            (xreg_ne_scratch_of_not_mem (hgb (.reg ry) (by simp [PArg.gprs]))).2
            ⟨hpa.symm, (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2 : _ = vb).symm⟩
            ht
      | imm cy =>
        have h0 := bind_some_split ht; clear ht; rcases h0 with ⟨⟨ca, rx⟩, ha, ht⟩
        have h0 := bind_some_split ht; clear ht; rcases h0 with ⟨⟨cb, ry⟩, hb, ht⟩
        rcases Option.some.inj ht with rfl
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
        refine armWp_mono
          (armStatusScratch_after (armAndsReg_wp (armWidthOf n) rx ry s₂) hd₂ hfr₂) ?_
        rintro sx ⟨_, hst, hdm, hfr⟩
        exact ⟨armWidthOf n, _, hst, test3264_eq_zero_of_and hn' _ _ _ _ hra hrb, hdm, hfr⟩
  · have hn' : n = 8 ∨ n = 16 := by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
    have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
    have hn32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => cases ht
      | reg rx => cases pb with
        | vec vr => exact vr.elim
        | imm cy =>
          exact armTestRegImm816_wp hn' rx va vb cy false tst s
            (xreg_ne_scratch_of_not_mem (hga (.reg rx) (by simp [PArg.gprs]))).2
            ⟨(by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2 : _ = va).symm, hpb.symm⟩
            ht
        | gpr r2 => cases r2 with
          | SP => cases ht
          | reg ry =>
            rcases Option.some.inj ht with rfl
            simp only [emitClean_cons, emitClean_nil]
            have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hrb : (s.regs.getXReg ry).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            have hy16 : ry ≠ .X16 :=
              (xreg_ne_scratch_of_not_mem (hgb (.reg ry) (by simp [PArg.gprs]))).1
            refine armWp_cons (armExt32_wp false hn0 hn32 .X16 rx s va hra) ?_
            rintro s₁ rfl
            refine armWp_mono (armStatusScratch_after (s := s)
              (armAndsReg_wp .W32 .X16 ry (wr s .X16 _))
              rfl (frame_wr .X16 _ x16_mem_scratch maskNone)) ?_
            rintro sx ⟨_, hst, hdm, hfr⟩
            refine ⟨.W32, _, hst, ?_, hdm, hfr⟩
            simp only [RegWidth.bits, MemWidth.bits,
              Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hy16.symm,
              UInt64.toBitVec_ofBitVec, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
              Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
            have hrb' : (BitVec.setWidth 32 (s.regs.getXReg ry).toBitVec).setWidth n = vb := by
              rw [BitVec.setWidth_setWidth_of_le _ hn32, hrb]
            rw [BitVec.and_comm, subword_and_eq_zero hn32 hrb', BitVec.and_comm]
    | imm cx => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => cases ht
        | reg ry =>
          exact armTestRegImm816_wp hn' ry va vb cx true tst s
            (xreg_ne_scratch_of_not_mem (hgb (.reg ry) (by simp [PArg.gprs]))).2
            ⟨hpa.symm, (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2 : _ = vb).symm⟩
            ht
      | imm cy =>
        rcases Option.some.inj ht with rfl
        rw [List.append_assoc, emitClean_append, emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armMovImm_wp .X16 (BitVec.setWidth 64 cx) s) ?_
        rintro s₁ rfl
        refine armWp_append (armMovImm_wp .X17 (BitVec.setWidth 64 cy) _) ?_
        rintro s₂ rfl
        have hfr₂ : armMach.Frame armCondReads s
            (wr (wr s .X16 (BitVec.setWidth 64 cx)) .X17 (BitVec.setWidth 64 cy))
            armScratch [] maskNone :=
          armFrame_scratch_trans (frame_wr .X16 _ x16_mem_scratch maskNone)
            (frame_wr .X17 _ x17_mem_scratch maskNone)
        refine armWp_mono (armStatusScratch_after (s := s)
          (armAndsReg_wp .W32 .X16 .X17 _) rfl hfr₂) ?_
        rintro sx ⟨_, hst, hdm, hfr⟩
        refine ⟨.W32, _, hst, ?_, hdm, hfr⟩
        simp only [RegWidth.bits, MemWidth.bits, Reg64s.getXReg_setXReg_of_ne _ _ _ _
            (by decide : XReg.X17 ≠ .X16), Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        have hwa : (BitVec.setWidth 32 cx).setWidth n = va := by
          rw [BitVec.setWidth_setWidth_of_le _ hn32, BitVec.setWidth_eq, hpa]
        have hcy : cy = vb := hpb
        rw [hcy, subword_and_eq_zero hn32 hwa]

private theorem test_singleBit_eq_zero_iff {n : Nat} (vx : BitVec n) {bit : Nat} (hlt : bit < n) :
    (vx &&& (1#n <<< bit) = 0#n) ↔ vx.getLsbD bit = false := by
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  constructor
  · intro h
    have hb := congrArg (fun z => z.getLsbD bit) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hlt, decide_true,
      Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self,
      getLsbD_one_zero hn0, Bool.and_true, BitVec.getLsbD_zero] at hb
    exact hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero]
    by_cases hib : i = bit
    · subst hib; simp [h]
    · by_cases hlt' : i < bit
      · simp [hlt']
      · have hgt : 1 ≤ i - bit :=
          Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt') (Ne.symm hib))
        simp [hlt', getLsbD_one_of_pos hn0 hgt]

private theorem armTest_finish_wp [Host] (neg : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (pd : PDst Reg Empty ArmCond .bool)
    {va vb : BitVec n} {tst ci : List Instr} {clob : FlagMask} {s : MachineData}
    (hn : n ∈ [8, 16, 32, 64]) (ht : armTestDirectIns n pa pb = some tst)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hfin : (match pd with
      | .gpr (.reg d) => some (tst ++ [armCset64I d (if neg then .ne else .eq)], maskNZCV)
      | .flag cf => if cf == (if neg then .ne else .eq) then some (tst, maskNZCV) else none
      | .gpr .SP | .vec _ => none) = some (ci, clob)) :
    _root_.Program.wp (emitClean ci) (fun sy =>
      (armMach.PDstHolds sy .bool pd
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) ∧
        (∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr sy rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
        (clob ≠ maskNone →
          (if neg then ArmCond.ne else ArmCond.eq).interp sy.status =
            (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
      armMach.mem sy = armMach.mem s ∧
      armMach.Frame armCondReads s sy (pd.gprs ++ armScratch) [] clob) (fun _ _ => False) s := by
  have htst : _root_.Program.wp (emitClean tst) (fun sx =>
      (if neg then ArmCond.ne else ArmCond.eq).interp sx.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n ∧
      sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s :=
    armWp_mono (armTestDirect_wp hn pa pb ht hga hgb hpa hpb)
      fun sx ⟨w, res, hst, hz, hdm, hfr⟩ =>
        ⟨hst ▸ testCond_eq_of_z neg res (va &&& vb) hz, hdm, hfr⟩
  cases pd with
  | vec vr => exact vr.elim
  | flag cf =>
    dsimp only at hfin
    have h0 := ite_split hfin; clear hfin; rcases h0 with ⟨heq, hfin'⟩ | ⟨_, hfin'⟩
    · cases beq_iff_eq.mp heq; rcases Prod.mk.inj (Option.some.inj hfin') with ⟨rfl, rfl⟩
      exact armWp_mono htst fun _ ⟨hcc, hdm, hfr⟩ =>
        ⟨⟨hcc, (fun _ h => nomatch h), fun _ => hcc⟩, hdm, hfr⟩
    · exact nomatch hfin'
  | gpr r => cases r with | SP => exact nomatch hfin | reg d =>
    rcases Option.some.inj hfin with ⟨rfl, rfl⟩
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append htst ?_; rintro sx ⟨hcc, hdm, hfr⟩
    refine armWp_mono (armCset64_wp d (if neg then .ne else .eq) sx) ?_; rintro sy rfl
    have habi : AbiGprHolds (armMach.getGpr (wr sx d
        (BitVec.ofNat 64 ((if neg then ArmCond.ne else ArmCond.eq).interp sx.status).toNat))
        (.reg d)) .bool ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) := by
      simp only [AbiGprHolds, get_wr_same, hcc]
    refine ⟨⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), fun _ => hcc⟩, hdm,
      armFrame_nzcv fun r hr => ?_⟩
    have hne : r ≠ .reg d ∧ r ∉ armScratch :=
      ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
    rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2

private theorem armTest_gprFallback_wp [Host] (neg : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ci : List Instr} {clob : FlagMask} {s : MachineData}
    (hn : n ∈ [8, 16, 32, 64])
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hfb : (armTestDirectIns n pa pb >>= fun tst =>
      some (tst ++ [armCset64I d (if neg then .ne else .eq)], maskNZCV)) = some (ci, clob)) :
    _root_.Program.wp (emitClean ci) (fun sy =>
      (armMach.PDstHolds sy .bool (.gpr (.reg d))
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) ∧
        (∀ rd, (PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool) = .gpr rd →
          AbiGprHolds (armMach.getGpr sy rd) .bool
            ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
        (clob ≠ maskNone →
          (if neg then ArmCond.ne else ArmCond.eq).interp sy.status =
            (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
      armMach.mem sy = armMach.mem s ∧
      armMach.Frame armCondReads s sy
        ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool).gprs ++ armScratch) [] clob)
      (fun _ _ => False) s :=
  by
    have h0 := bind_some_split hfb; clear hfb; rcases h0 with ⟨_, ht, hpair⟩
    exact armTest_finish_wp neg pa pb (.gpr (.reg d)) hn ht hga hgb hpa hpb hpair

private theorem armTest_singleBit_wp [Host] (neg : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d rx : XReg)
    {va vb mask vx : BitVec n} {ci : List Instr} {clob : FlagMask} {s : MachineData}
    (hn : n ∈ [8, 16, 32, 64])
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vx) (hcomm : va &&& vb = vx &&& mask)
    (hmatch : (match if neg then armSingleBit? n mask else none with
      | some 0 => some ([armIselInsI (.ANDS_i (zr d (armWidthOf n))
          (zr rx (armWidthOf n)) (.int64 1))], maskNZCV)
      | some k => some ([armIselInsI (.UBFM (zr d (armWidthOf n))
          (zr rx (armWidthOf n)) k k)], maskNone)
      | none => armTestDirectIns n pa pb >>= fun tst =>
          some (tst ++ [armCset64I d (if neg then .ne else .eq)], maskNZCV)) = some (ci, clob)) :
    _root_.Program.wp (emitClean ci) (fun sy =>
      (armMach.PDstHolds sy .bool (.gpr (.reg d))
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) ∧
        (∀ rd, (PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool) = .gpr rd →
          AbiGprHolds (armMach.getGpr sy rd) .bool
            ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
        (clob ≠ maskNone →
          (if neg then ArmCond.ne else ArmCond.eq).interp sy.status =
            (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
      armMach.mem sy = armMach.mem s ∧
      armMach.Frame armCondReads s sy
        ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool).gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  have hnw := mem_armWidths_le_armWidth hn
  cases neg
  · exact armTest_gprFallback_wp false pa pb d hn hga hgb hpa hpb hmatch
  · simp only [↓reduceIte] at hmatch ⊢
    cases hsb : armSingleBit? n mask with
    | none =>
      rw [hsb] at hmatch; exact armTest_gprFallback_wp true pa pb d hn hga hgb hpa hpb hmatch
    | some bit =>
      rw [hsb] at hmatch
      have hfind : (List.range n).find? (fun k => mask == (1#n <<< k)) = some bit := hsb
      have hlt : bit < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hmask : mask = 1#n <<< bit :=
        beq_iff_eq.mp (@List.find?_some _ (fun k => mask == (1#n <<< k)) _ _ hfind)
      have hbw : bit < (armWidthOf n).bits := Nat.lt_of_lt_of_le hlt hnw
      have hrxBit : ((s.regs.getXReg rx).toBitVec.setWidth (armWidthOf n).bits).getLsbD bit =
          vx.getLsbD bit := by
        rw [← hrx, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]; simp [hlt, hbw]
      have hwant : CmpOp.ne.evalBits (va &&& vb) 0#n = vx.getLsbD bit := by
        rw [hcomm, hmask]
        cases hvb : vx.getLsbD bit <;> simp [CmpOp.evalBits, test_singleBit_eq_zero_iff vx hlt, hvb]
      generalize CmpOp.ne.evalBits (va &&& vb) 0#n = want at hwant ⊢
      cases bit with
      | zero =>
        rcases Option.some.inj hmatch with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_nil]
        have hwpos : 0 < (armWidthOf n).bits := by cases armWidthOf n <;> decide
        have hbit0w : (s.regs.getXReg rx).toBitVec.setWidth (armWidthOf n).bits &&&
            1#(armWidthOf n).bits = BitVec.ofNat (armWidthOf n).bits want.toNat := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases hi0 : i = 0
          · subst hi0; rw [BitVec.getLsbD_and, hrxBit, ← hwant]
            cases want <;> cases armWidthOf n <;> decide
          · have h1i := getLsbD_one_of_pos hwpos (Nat.pos_of_ne_zero hi0)
            have hri : (BitVec.ofNat (armWidthOf n).bits want.toNat).getLsbD i = false := by
              cases want; simp; exact h1i
            simp [BitVec.getLsbD_and, h1i, hri]
        refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
            s' = { wr s d (BitVec.ofNat 64 want.toNat) with
              status := StatusFlags.from_result
                (BitVec.ofNat (armWidthOf n).bits want.toNat) { c := false, v := false } })
          fun {_} _ _ _ _ hk => by
            cases hw : armWidthOf n <;>
              (simp only [t_step_simp, Int64.toInt_one, RegWidth.bits, MemWidth.bits,
                 show BitVec.ofInt 32 1 = 1#32 from rfl, show BitVec.ofInt 64 1 = 1#64 from rfl]
               have h0 := hbit0w; rw [hw] at h0; simp only [RegWidth.bits, MemWidth.bits] at h0
               rw [h0]; cases want <;> exact hk _ (by simp [hw]))) ?_
        rintro sx rfl
        have habi : AbiGprHolds (armMach.getGpr
            { wr s d (BitVec.ofNat 64 want.toNat) with
              status := StatusFlags.from_result
                (BitVec.ofNat (armWidthOf n).bits want.toNat) { c := false, v := false } }
            (.reg d)) .bool want := get_wr_same s d _
        refine ⟨⟨habi.toGprHolds, fun _ h => by cases h; exact habi, fun _ => ?_⟩, rfl,
          armFrame_nzcv fun r hr => get_wr_of_ne s d _ r fun e => hr (e ▸ List.mem_cons_self)⟩
        dsimp only; cases armWidthOf n <;> cases want <;> decide
      | succ k' =>
        rcases Option.some.inj hmatch with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp
          (Q := fun s' => s' = wr s d (BitVec.ofNat 64 want.toNat))
          fun {_} _ _ _ _ hk => by
            cases hw : armWidthOf n <;>
              (simp only [t_step_simp]; rw [hw] at hbw; rw [evalUBFM_bit _ hbw]
               have hrb := hrxBit; rw [hw] at hrb; simp only [RegWidth.bits, MemWidth.bits] at hrb ⊢
               rw [hrb, ← hwant]; cases want <;> exact hk _ (by simp [wr]))) ?_
        rintro sx rfl
        have habi : AbiGprHolds (armMach.getGpr (wr s d (BitVec.ofNat 64 want.toNat)) (.reg d))
            .bool want := by simp only [AbiGprHolds, get_wr_same]
        exact ⟨⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), fun hne => absurd rfl hne⟩,
          rfl, frame_wr d _ List.mem_cons_self maskNone⟩

theorem armTestOp_wp [Host] (neg : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (pd : PDst Reg Empty ArmCond .bool)
    {va vb : BitVec n} {c : List Directive} {clob : FlagMask} {s : MachineData}
    (hc0 : armGpr.testOp n neg pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch)
    (_hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp c (fun s' =>
      (armMach.PDstHolds s' .bool pd
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) ∧
        (∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
        (clob ≠ maskNone →
          (if neg then ArmCond.ne else ArmCond.eq).interp s'.status =
            (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (pd.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  dsimp only [armGpr, armTestOp] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
  dsimp only [armTestOpIns] at hc
  have h0 := ite_split hc; clear hc; rcases h0 with ⟨_, hc⟩ | ⟨hn, hc⟩
  · exact nomatch hc
  replace hn := not_not_eq_true hn
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
  cases pd with
  | vec vr => exact vr.elim
  | flag cf =>
    dsimp only at hc
    have h0 := ite_split hc; clear hc; rcases h0 with ⟨hcond, hc⟩ | ⟨_, hc⟩
    · have h0 := bind_some_split hc; clear hc; rcases h0 with ⟨tst, htst, hpair⟩
      exact armTest_finish_wp neg pa pb (.flag cf) hn htst hga hgb hpa hpb (by simp [hcond, hpair])
    · exact nomatch hc
  | gpr r => cases r with | SP => exact nomatch hc | reg d =>
    cases pa with
    | vec vr => exact vr.elim
    | imm cx => cases pb with
      | vec vr => exact vr.elim
      | imm cy =>
        have hcx : cx = va := hpa; have hcy : cy = vb := hpb
        simp only [hcx, hcy] at hc
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        refine armWp_mono (armMovImm_wp d (BitVec.ofNat 64
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n).toNat) s) ?_
        rintro sx rfl
        have habi : AbiGprHolds (armMach.getGpr (wr s d (BitVec.ofNat 64
            ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n).toNat)) (.reg d))
            .bool ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) := by
          simp only [AbiGprHolds, get_wr_same]
        exact ⟨⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), fun hne => absurd rfl hne⟩,
          rfl, frame_wr d _ List.mem_cons_self maskNone⟩
      | gpr r2 => cases r2 with
        | SP => exact armTest_gprFallback_wp neg (.imm cx) (.gpr .SP) d hn hga hgb hpa hpb hc
        | reg ry =>
          have hry : (s.regs.getXReg ry).toBitVec.setWidth n = vb := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
          have hcx : cx = va := hpa
          exact armTest_singleBit_wp neg (.imm cx) (.gpr (.reg ry)) d ry hn hga hgb hpa hpb hry
            (by rw [hcx, BitVec.and_comm]) hc
    | gpr r1 => cases r1 with
      | SP => exact armTest_gprFallback_wp neg (.gpr .SP) pb d hn hga hgb hpa hpb hc
      | reg rx => cases pb with
        | vec vr => exact vr.elim
        | imm cy =>
          have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
          have hcy : cy = vb := hpb
          exact armTest_singleBit_wp neg (.gpr (.reg rx)) (.imm cy) d rx hn hga hgb hpa hpb hrx
            (by rw [hcy]) hc
        | gpr r2 =>
          exact armTest_gprFallback_wp neg (.gpr (.reg rx)) (.gpr r2) d hn hga hgb hpa hpb hc

theorem getRegOrZr_low_xzr (regs : Reg64s) (w : RegWidth) :
    regs.getRegOrZr (.low .XZR w) = 0#w.bits := by
  cases w <;> rfl

theorem armCsnegDir_wp [Host] (w : RegWidth) (d : XReg) (ra rb : XRegOrXzr) (cnd : ArmCond)
    (s : MachineData) :
    _root_.Program.wp [ins (.CSNEG (zr d w) (.low ra w) (.low rb w) cnd.toKraken)]
      (fun s' => s' = wr s d ((if cnd.interp s.status then s.regs.getRegOrZr (.low ra w)
        else -(s.regs.getRegOrZr (.low rb w))).setWidth 64))
      (fun _ _ => False) s := by
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl

theorem armSelectDir_wp [Host] (op : Nat) (w : RegWidth) (d : XReg)
    (ra rb : XRegOrXzr) (cnd : ArmCond) (s : MachineData) :
    _root_.Program.wp [match op with
        | 0 => ins (.CSEL (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
        | 1 => ins (.CSINC (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
        | _ => ins (.CSINV (zr d w) (.low ra w) (.low rb w) cnd.toKraken)]
      (fun s' => s' = wr s d ((if cnd.interp s.status then s.regs.getRegOrZr (.low ra w)
        else match op with
          | 0 => s.regs.getRegOrZr (.low rb w)
          | 1 => s.regs.getRegOrZr (.low rb w) + 1#w.bits
          | _ => ~~~(s.regs.getRegOrZr (.low rb w))).setWidth 64))
      (fun _ _ => False) s := by
  rcases op with _ | _ | op <;> cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl

private theorem armSelect_zero_op_eq {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (op : Nat) :
    (match op with
      | 0 => 0#(armWidthOf n).bits
      | 1 => 0#(armWidthOf n).bits + 1#(armWidthOf n).bits
      | _ => ~~~0#(armWidthOf n).bits).setWidth n =
    match op with | 0 => 0#n | 1 => 1#n | _ => ~~~0#n := by
  rcases op with _ | _ | _
  · exact BitVec.setWidth_zero _ _
  · rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rfl
  · exact (BitVec.setWidth_not (mem_armWidths_le_armWidth hn)).trans
      (congrArg (~~~·) (BitVec.setWidth_zero _ _))

private theorem armSelect_zero_op_32 (op : Nat) :
    (match op with | 0 => 0#32 | 1 => 0#32 + 1#32 | _ => ~~~0#32) =
    match op with | 0 => 0#32 | 1 => 1#32 | _ => ~~~0#32 := by
  rcases op with _ | _ | _ <;> rfl

private theorem armSelectCondScr_selXzr_wp [Host] {scr₁ : List (Reg × BitVec 64)}
    {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond)
    (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {s s₁ : MachineData}
    (op : Nat) (isSwap : Bool) (ra : XRegOrXzr)
    (hdm₁ : s₁.dmem = s.dmem) (hst₁ : s₁.status = s.status) (hpc : cond.interp s.status = vc)
    (hfr₁ : armMach.Frame armCondReads s s₁ armScratch [] maskNone)
    (hscr₁ : ScrOk armMach armScratch scr₁ s₁)
    (hx16 : (∃ rx, pa = .gpr (.reg rx)) → s₁.regs.getXReg .X16 = s.regs.getXReg .X16)
    (hra : (s₁.regs.getRegOrZr (.low ra (armWidthOf n))).setWidth n = if isSwap then vb else va)
    (himm : (if isSwap then va else vb) = match op with | 0 => 0#n | 1 => 1#n | _ => ~~~0#n) :
    _root_.Program.wp (emitClean [match (generalizing := false) op with
        | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)])
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        (XRegOrSp.reg d ∉ armScratch →
          ScrOk armMach armScratch scr₁ s' ∧
          ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s₁ := by
  have hn64 := mem_armWidths_le_64 hn
  have hclean : emitClean [match (generalizing := false) op with
        | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)] =
      [match (generalizing := false) op with
        | 0 => ins (.CSEL (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | 1 => ins (.CSINC (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | _ => ins (.CSINV (zr d (armWidthOf n)) (.low ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)] := by
    rcases op with _ | _ | _ <;> rfl
  rw [hclean]
  have hcnd : (if isSwap then armNegCond cond else cond).interp s₁.status =
      if isSwap then !vc else vc := by
    rw [hst₁]; cases isSwap <;> simp [armNegCond_interp, hpc]
  refine armWp_mono (armWrDstScr_wp_core hn64 (armSelectDir_wp op (armWidthOf n) d ra .XZR
      (if isSwap then armNegCond cond else cond) s₁) hdm₁ hfr₁ hscr₁ ?_ ?_)
    fun s' ⟨hg, hm, hf, hsc16⟩ =>
      ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun h => (hsc16 hd).2.trans (hx16 h)⟩⟩
  · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
    cases isSwap <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hra ⊢
    all_goals first | rw [hra] | rw [armSelect_zero_op_eq hn op, ← himm]
  · intro hn32; subst hn32
    rw [show armWidthOf 32 = .W32 from rfl, hcnd, getRegOrZr_low_xzr]
    have hra32 : s₁.regs.getRegOrZr (.low ra .W32) = if isSwap then vb else va :=
      (BitVec.setWidth_eq _).symm.trans hra
    cases isSwap <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
        RegWidth.bits, MemWidth.bits] at himm hra32 ⊢
    all_goals first | rw [hra32] | rw [armSelect_zero_op_32 op, ← himm]

private theorem armSelectCondScr_fastImmOne_wp_core [Host] {scr : List (Reg × BitVec 64)}
    {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (ca cb : BitVec n)
    (hpc : cond.interp s.status = vc)
    (hscr : ScrOk armMach armScratch scr s) (hca : ca = va) (hcb : cb = vb)
    (op : Nat) (isSwap : Bool) (tmp : XReg) (htmp : XRegOrSp.reg tmp ∈ armScratch)
    {ca' : List Instr} {ra : XReg} {scr' : List (Reg × BitVec 64)}
    (himm : (if isSwap then va else vb) = match op with | 0 => 0#n | 1 => 1#n | _ => ~~~0#n)
    (ha : armArgInScr scr tmp (if isSwap then .imm cb else .imm ca) = some (ca', ra, scr'))
    (hc_eq : c = ca' ++ [match op with
      | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)])
    (hsce : scrOut = scr') :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx : XReg, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = PArg.gpr (.reg rx)) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  subst hc_eq hsce; rw [emitClean_append]
  have hpa1 : armMach.PArgHolds s (.bits n) (if isSwap then .imm cb else .imm ca)
      (if isSwap then vb else va) := by cases isSwap; exact hca; exact hcb
  refine armWp_append (armArgInScr_wp hn64 htmp ha hpa1 hscr) ?_
  rintro s₁ ⟨hra₁, _, _, hdmem₁, hst₁, hfr₁, hscr₁, _⟩
  have hfrScr : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
    hfr₁.weaken (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact htmp)
      (fun v => v.elim) rfl
  have hra : (s₁.regs.getRegOrZr (.low (.reg ra) (armWidthOf n))).setWidth n =
      if isSwap then vb else va := by
    rw [getRegOrZr_low_reg, BitVec.setWidth_setWidth_of_le _ hnw, hra₁]
  exact armSelectCondScr_selXzr_wp hn cond (.imm ca) d op isSwap (.reg ra)
    hdmem₁ hst₁ hpc hfrScr hscr₁ (fun ⟨_, h⟩ => nomatch h) hra himm

private theorem armSelectPairDir_wp [Host] (op : Nat) (w : RegWidth) (d rx : XReg)
    (cnd : ArmCond) (s : MachineData) :
    _root_.Program.wp (emitClean [match op with
        | 1 => armIselInsI (.CSINC (zr d w) (zr rx w) (zr rx w) cnd.toKraken)
        | 2 => armIselInsI (.CSINV (zr d w) (zr rx w) (zr rx w) cnd.toKraken)
        | _ => armIselInsI (.CSNEG (zr d w) (zr rx w) (zr rx w) cnd.toKraken)])
      (fun s' => s' = wr s d
        ((if cnd.interp s.status then (s.regs.getXReg rx).toBitVec.setWidth w.bits
        else match op with
          | 1 => (s.regs.getXReg rx).toBitVec.setWidth w.bits + 1#w.bits
          | 2 => ~~~((s.regs.getXReg rx).toBitVec.setWidth w.bits)
          | _ => -((s.regs.getXReg rx).toBitVec.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  rcases op with _ | _ | _ | op <;> simp only [emitClean_cons, emitClean_nil]
  · simpa only [getRegOrZr_low_reg] using armCsnegDir_wp w d (.reg rx) (.reg rx) cnd s
  · simpa only [getRegOrZr_low_reg, Nat.zero_add] using
      armSelectDir_wp 1 w d (.reg rx) (.reg rx) cnd s
  · have h := armSelectDir_wp 2 w d (.reg rx) (.reg rx) cnd s
    simp only [getRegOrZr_low_reg] at h
    exact h
  · simpa only [getRegOrZr_low_reg] using armCsnegDir_wp w d (.reg rx) (.reg rx) cnd s

private theorem armSelectPair_op_eq {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (op : Nat)
    (x : BitVec (armWidthOf n).bits) :
    (match op with
      | 1 => x + 1#(armWidthOf n).bits
      | 2 => ~~~x
      | _ => -x).setWidth n =
    match op with | 1 => x.setWidth n + 1#n | 2 => ~~~(x.setWidth n) | _ => -(x.setWidth n) := by
  have hnw := mem_armWidths_le_armWidth hn
  have h1w : (1#(armWidthOf n).bits).setWidth n = 1#n := by
    rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide
  rcases op with _ | _ | _ | _
  · exact BitVec.setWidth_neg_of_le hnw
  · exact (BitVec.setWidth_add _ _ hnw).trans (congrArg _ h1w)
  · exact BitVec.setWidth_not hnw
  · exact BitVec.setWidth_neg_of_le hnw

private theorem armSelectCondScr_fastImmPair_wp_core [Host] {scr : List (Reg × BitVec 64)}
    {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (ca cb : BitVec n)
    (hpc : cond.interp s.status = vc)
    (hscr : ScrOk armMach armScratch scr s) (hca : ca = va) (hcb : cb = vb)
    (op : Nat) (isSwap : Bool) (tmp : XReg) (htmp : XRegOrSp.reg tmp ∈ armScratch)
    {ca' : List Instr} {ra : XReg} {scr' : List (Reg × BitVec 64)}
    (hrel : (if isSwap then va else vb) = match op with
      | 1 => (if isSwap then vb else va) + 1#n
      | 2 => ~~~(if isSwap then vb else va)
      | _ => -(if isSwap then vb else va))
    (ha : armArgInScr scr tmp (if isSwap then .imm cb else .imm ca) = some (ca', ra, scr'))
    (hc_eq : c = ca' ++ [match op with
      | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | 2 => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | _ => armIselInsI (.CSNEG (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)])
    (hsce : scrOut = scr') :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx : XReg, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = PArg.gpr (.reg rx)) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  subst hc_eq hsce; rw [emitClean_append]
  have hpa1 : armMach.PArgHolds s (.bits n) (if isSwap then .imm cb else .imm ca)
      (if isSwap then vb else va) := by cases isSwap; exact hca; exact hcb
  refine armWp_append (armArgInScr_wp hn64 htmp ha hpa1 hscr) ?_
  rintro s₁ ⟨hra₁, _, _, hdmem₁, hst₁, hfr₁, hscr₁, _⟩
  have hfrScr : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
    hfr₁.weaken (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact htmp)
      (fun v => v.elim) rfl
  have hcnd : (if isSwap then armNegCond cond else cond).interp s₁.status =
      if isSwap then !vc else vc := by
    rw [hst₁]; cases isSwap <;> simp [armNegCond_interp, hpc]
  refine armWp_mono (armWrDstScr_wp_core hn64
      (armSelectPairDir_wp op (armWidthOf n) d ra (if isSwap then armNegCond cond else cond) s₁)
      hdmem₁ hfrScr hscr₁ ?_ ?_)
    fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun ⟨_, h⟩ => nomatch h⟩⟩
  · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
    have hrxw : ((s₁.regs.getXReg ra).toBitVec.setWidth (armWidthOf n).bits).setWidth n =
        if isSwap then vb else va := by rw [BitVec.setWidth_setWidth_of_le _ hnw, hra₁]
    cases isSwap <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hrel hrxw ⊢
    all_goals first | rw [hrxw] | rw [armSelectPair_op_eq hn op, hrxw, ← hrel]
  · intro hn32; subst hn32
    rw [show armWidthOf 32 = .W32 from rfl]
    simp only [RegWidth.bits, MemWidth.bits, hcnd]
    cases isSwap <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hrel hra₁ ⊢ <;>
      (rw [hra₁]; try rw [← hrel])

private theorem armSelectCondScr_fallback_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hpc : cond.interp s.status = vc)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hfb : (do
      let (ca, ra, scr1) ← armArgInScr scr .X16 pa
      let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
      some (ca ++ cb ++ [armIselInsI (.CSEL (zr d (armWidthOf n)) (zr ra (armWidthOf n))
        (zr rb (armWidthOf n)) cond.toKraken)], scr2)) = some (c, scrOut)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have h0 := bind_some_split hfb; clear hfb; rcases h0 with ⟨⟨ca, ra, scr1⟩, ha, hfb⟩
  have h0 := bind_some_split hfb; clear hfb; rcases h0 with ⟨⟨cb, rb, scr2⟩, hb, hfb⟩
  rcases Prod.mk.inj (Option.some.inj hfb) with ⟨rfl, rfl⟩
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
  rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂, hscr₂, hx16_2⟩
  refine armWp_mono (armWrDstScr_wp_core hn64
      (armCselDir_wp (armWidthOf n) d ra rb cond.toKraken s₂) hd₂ hfr₂ hscr₂ ?_ ?_)
    fun s' ⟨hg, hm, hf, hsc16⟩ =>
      ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun h => (hsc16 hd).2.trans (hx16_2 h)⟩⟩
  · rw [show cond.toKraken.interp s₂.status = vc from hst₂ ▸ hpc]
    cases vc <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.setWidth_setWidth_of_le _ hn64]
    · rw [BitVec.setWidth_setWidth_of_le _ hnw, hrb]
    · rw [BitVec.setWidth_setWidth_of_le _ hnw, hra]
  · intro hn32; subst hn32
    rw [show cond.toKraken.interp s₂.status = vc from hst₂ ▸ hpc,
      show (armWidthOf 32).bits = 32 from rfl]
    cases vc <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [hrb]
    · rw [hra]

private theorem armSelectCondScr_immImm_cases {scr : List (Reg × BitVec 64)} {n : Nat}
    {cond : ArmCond} {ca cb : BitVec n} {d : XReg} {c : List Instr}
    {scrOut : List (Reg × BitVec 64)}
    (hc : armSelectCondScrIns scr n cond (.imm ca) (.imm cb) d = some (c, scrOut))
    {P : Prop}
    (hEq : ca = cb → c = armMovImmI d (ca.setWidth 64) → scrOut = scr → P)
    (hXzr : ∀ (op : Nat) (flip : Bool),
      (if flip then ca else cb) = (match op with | 0 => 0#n | 1 => 1#n | _ => ~~~0#n) →
      (if flip then cb else ca) = 0#n →
      c = [match op with
        | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (.low .XZR (armWidthOf n))
            (xzr (armWidthOf n)) (if flip then armNegCond cond else cond).toKraken)
        | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (.low .XZR (armWidthOf n))
            (xzr (armWidthOf n)) (if flip then armNegCond cond else cond).toKraken)
        | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (.low .XZR (armWidthOf n))
            (xzr (armWidthOf n)) (if flip then armNegCond cond else cond).toKraken)] →
      scrOut = scr → P)
    (hOne : ∀ (op : Nat) (isSwap : Bool) (tmp : XReg), XRegOrSp.reg tmp ∈ armScratch →
      (if isSwap then ca else cb) = (match op with | 0 => 0#n | 1 => 1#n | _ => ~~~0#n) →
      ∀ ca' ra, armArgInScr scr tmp (if isSwap then .imm cb else .imm ca) = some (ca', ra, scrOut) →
      c = ca' ++ [match op with
        | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)] → P)
    (hPair : ∀ (op : Nat) (isSwap : Bool) (tmp : XReg), XRegOrSp.reg tmp ∈ armScratch →
      (if isSwap then ca else cb) = (match op with
        | 1 => (if isSwap then cb else ca) + 1#n
        | 2 => ~~~(if isSwap then cb else ca)
        | _ => -(if isSwap then cb else ca)) →
      ∀ ca' ra, armArgInScr scr tmp (if isSwap then .imm cb else .imm ca) = some (ca', ra, scrOut) →
      c = ca' ++ [match op with
        | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | 2 => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
        | _ => armIselInsI (.CSNEG (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)] → P)
    (hFb : (do
      let (ca', ra, scr1) ← armArgInScr scr .X16 (.imm ca)
      let (cb', rb, scr2) ← armArgInScr scr1 .X17 (.imm cb)
      some (ca' ++ cb' ++ [armIselInsI (.CSEL (zr d (armWidthOf n)) (zr ra (armWidthOf n))
        (zr rb (armWidthOf n)) cond.toKraken)], scr2)) = some (c, scrOut) → P) : P := by
  dsimp only [armSelectCondScrIns] at hc
  have h := ite_split hc; clear hc; rcases h with ⟨heq, hc⟩ | ⟨_, hc⟩
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩; exact hEq (beq_iff_eq.mp heq) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨h10, hc⟩ | ⟨_, hc⟩
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    obtain ⟨h1, h0⟩ := (Bool.and_eq_true _ _).mp h10
    exact hXzr 1 true (beq_iff_eq.mp h1) (beq_iff_eq.mp h0) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨h01, hc⟩ | ⟨_, hc⟩
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h01
    exact hXzr 1 false (beq_iff_eq.mp h1) (beq_iff_eq.mp h0) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hn10, hc⟩ | ⟨_, hc⟩
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    obtain ⟨hn1, h0⟩ := (Bool.and_eq_true _ _).mp hn10
    exact hXzr 2 true (beq_iff_eq.mp hn1) (beq_iff_eq.mp h0) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨h0n1, hc⟩ | ⟨_, hc⟩
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    obtain ⟨h0, hn1⟩ := (Bool.and_eq_true _ _).mp h0n1
    exact hXzr 2 false (beq_iff_eq.mp hn1) (beq_iff_eq.mp h0) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hneg, hc⟩ | ⟨_, hc⟩
  · have hneg' : ca = -cb := beq_iff_eq.mp hneg
    have h := ite_split hc; clear hc; rcases h with ⟨_, hc⟩ | ⟨_, hc⟩
    · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact hPair 0 true .X17 x17_mem_scratch hneg' cb' rb hb rfl
    · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact hPair 0 false .X16 x16_mem_scratch
        (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hneg', BitVec.neg_neg]) ca' ra ha rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hcb0, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hOne 0 false .X16 x16_mem_scratch (beq_iff_eq.mp hcb0) ca' ra ha rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hcb1, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hOne 1 false .X16 x16_mem_scratch (beq_iff_eq.mp hcb1) ca' ra ha rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hcbn1, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hOne 2 false .X16 x16_mem_scratch (beq_iff_eq.mp hcbn1) ca' ra ha rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hca0, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hOne 0 true .X17 x17_mem_scratch (beq_iff_eq.mp hca0) cb' rb hb rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hca1, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hOne 1 true .X17 x17_mem_scratch (beq_iff_eq.mp hca1) cb' rb hb rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hcan1, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hOne 2 true .X17 x17_mem_scratch (beq_iff_eq.mp hcan1) cb' rb hb rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hinc1, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hPair 1 false .X16 x16_mem_scratch (beq_iff_eq.mp hinc1) ca' ra ha rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hinc2, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    exact hPair 1 true .X17 x17_mem_scratch (beq_iff_eq.mp hinc2) cb' rb hb rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hnot, hc⟩ | ⟨_, hc⟩
  · have hnot1 : cb = ~~~ca := beq_iff_eq.mp hnot
    have h := ite_split hc; clear hc; rcases h with ⟨_, hc⟩ | ⟨_, hc⟩
    · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact hPair 2 true .X17 x17_mem_scratch (by simp [hnot1, BitVec.not_not]) cb' rb hb rfl
    · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact hPair 2 false .X16 x16_mem_scratch hnot1 ca' ra ha rfl
  · exact hFb hc

private theorem armSelectCondScr_immImm_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond) (ca cb : BitVec n) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armSelectCondScrIns scr n cond (.imm ca) (.imm cb) d = some (c, scrOut))
    (hpc : cond.interp s.status = vc) (hscr : ScrOk armMach armScratch scr s)
    (hca : ca = va) (hcb : cb = vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx : XReg, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx)) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  subst hca hcb
  refine armSelectCondScr_immImm_cases hc ?_ ?_ ?_ ?_ ?_
  · rintro heq rfl rfl
    rw [heq]
    refine armWp_mono (armWrDstScr_wp_core hn64 (armMovImm_wp d (cb.setWidth 64) s) rfl hfr0 hscr
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; cases vc <;> rfl)
        (fun hn32 => by subst hn32; cases vc <;> rfl))
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
  · rintro op flip himm h0 rfl rfl
    have hxzr : (s.regs.getRegOrZr (.low .XZR (armWidthOf n))).setWidth n =
        if flip then cb else ca := by
      rw [getRegOrZr_low_xzr, BitVec.setWidth_zero, h0]
    exact armSelectCondScr_selXzr_wp hn cond (.imm ca) d op flip .XZR rfl rfl hpc hfr0 hscr
      (fun ⟨_, h⟩ => nomatch h) hxzr himm
  · rintro op isSwap tmp htmp himm ca' ra ha rfl
    exact armSelectCondScr_fastImmOne_wp_core hn cond d ca cb hpc hscr rfl rfl op isSwap tmp htmp
      himm ha rfl rfl
  · rintro op isSwap tmp htmp hrel ca' ra ha rfl
    exact armSelectCondScr_fastImmPair_wp_core hn cond d ca cb hpc hscr rfl rfl op isSwap tmp htmp
      hrel ha rfl rfl
  · intro hfb
    exact armSelectCondScr_fallback_wp hn cond (.imm ca) (.imm cb) d hpc (fun _ h => nomatch h)
      (fun _ h => nomatch h) hscr rfl rfl hfb

private theorem armSelectCondScr_wp_core [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armSelectCondScrIns scr n cond pa pb d = some (c, scrOut))
    (hpc : cond.interp s.status = vc)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hnw := mem_armWidths_le_armWidth hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  cases pa with
  | vec vr => exact vr.elim
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm cb => exact armSelectCondScr_immImm_wp hn cond ca cb d hc hpc hscr hpa hpb
    | gpr r => cases r with
      | SP => dsimp only [armSelectCondScrIns] at hc; simp [armArgInScr] at hc
      | reg rb =>
        have hrb : (s.regs.getRegOrZr (.low (.reg rb) (armWidthOf n))).setWidth n = vb := by
          rw [getRegOrZr_low_reg, BitVec.setWidth_setWidth_of_le _ hnw]
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
        have hca : ca = va := hpa
        dsimp only [armSelectCondScrIns] at hc
        have h0 := ite_split hc; clear hc; rcases h0 with ⟨hc0, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armSelectCondScr_selXzr_wp hn cond (.imm ca) d 0 true (.reg rb)
            rfl rfl hpc hfr0 hscr (fun _ => rfl) hrb (hca.symm.trans (beq_iff_eq.mp hc0))
        have h0 := ite_split hc; clear hc; rcases h0 with ⟨hc1, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armSelectCondScr_selXzr_wp hn cond (.imm ca) d 1 true (.reg rb)
            rfl rfl hpc hfr0 hscr (fun _ => rfl) hrb (hca.symm.trans (beq_iff_eq.mp hc1))
        have h0 := ite_split hc; clear hc; rcases h0 with ⟨hcn1, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armSelectCondScr_selXzr_wp hn cond (.imm ca) d 2 true (.reg rb)
            rfl rfl hpc hfr0 hscr (fun _ => rfl) hrb (hca.symm.trans (beq_iff_eq.mp hcn1))
        have h0 := bind_some_split hc; clear hc; rcases h0 with ⟨⟨ca', ra', scr'⟩, ha, hc⟩
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
        exact armSelectCondScr_fallback_wp hn cond (.imm ca) (.gpr (.reg rb)) d hpc hga hgb
          hscr hpa hpb (by rw [ha]; dsimp only [armArgInScr]; simp)
  | gpr r => cases r with
    | SP => dsimp only [armSelectCondScrIns] at hc; cases pb <;> simp [armArgInScr] at hc
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr _ =>
        dsimp only [armSelectCondScrIns] at hc
        exact armSelectCondScr_fallback_wp hn cond (.gpr (.reg ra)) _ d hpc hga hgb hscr hpa hpb hc
      | imm cb =>
        have hra : (s.regs.getRegOrZr (.low (.reg ra) (armWidthOf n))).setWidth n = va := by
          rw [getRegOrZr_low_reg, BitVec.setWidth_setWidth_of_le _ hnw]
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
        have hcb : cb = vb := hpb
        dsimp only [armSelectCondScrIns] at hc
        have h0 := ite_split hc; clear hc; rcases h0 with ⟨hc0, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armSelectCondScr_selXzr_wp hn cond (.gpr (.reg ra)) d 0 false (.reg ra)
            rfl rfl hpc hfr0 hscr (fun _ => rfl) hra (hcb.symm.trans (beq_iff_eq.mp hc0))
        have h0 := ite_split hc; clear hc; rcases h0 with ⟨hc1, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armSelectCondScr_selXzr_wp hn cond (.gpr (.reg ra)) d 1 false (.reg ra)
            rfl rfl hpc hfr0 hscr (fun _ => rfl) hra (hcb.symm.trans (beq_iff_eq.mp hc1))
        have h0 := ite_split hc; clear hc; rcases h0 with ⟨hcn1, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armSelectCondScr_selXzr_wp hn cond (.gpr (.reg ra)) d 2 false (.reg ra)
            rfl rfl hpc hfr0 hscr (fun _ => rfl) hra (hcb.symm.trans (beq_iff_eq.mp hcn1))
        have h0 := bind_some_split hc; clear hc; rcases h0 with ⟨⟨cb', rb', scr'⟩, hb, hc⟩
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
        exact armSelectCondScr_fallback_wp hn cond (.gpr (.reg ra)) (.imm cb) d hpc hga hgb
          hscr hpa hpb (by
            have ha' : armArgInScr scr .X16
                (.gpr (.reg ra) : PArg Reg Empty ArmCond (.bits n)) = some ([], ra, scr) := rfl
            rw [ha']; simp only [bind, Option.bind_some, hb]; rfl)

theorem armSelectCondScr_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armSelectCondScrIns scr n cond pa pb d = some (c, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch) (hpc : cond.interp s.status = vc)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s :=
  armWp_mono (armSelectCondScr_wp_core hn cond pa pb d hc hpc hga hgb hscr hpa hpb)
    fun _ ⟨hg, hm, hfr, hsc16⟩ => ⟨hg, hm, hfr, hsc16 hd⟩

private theorem ubfm_bool_shl_gen {m k : Nat} (x : BitVec m) {b : Bool}
    (hx : x.getLsbD 0 = b) (hk : k < m) :
    (if 0 % m ≥ ((m - k) % m) % m then
      ((x >>> (((m - k) % m) % m)).take (0 % m - ((m - k) % m) % m + 1)).zeroExtend m
    else
      ((x.take (0 % m + 1)).zeroExtend m) <<< (m - ((m - k) % m) % m)) =
    if b then 1#m <<< k else 0#m := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.le_refl, ↓reduceIte,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and, Nat.zero_add, Nat.mod_self, Nat.zero_mod, Nat.sub_zero]
    by_cases hi0 : i = 0
    · subst hi0; rw [decide_eq_true (by decide : 0 < 1), Bool.true_and, hx]
      cases b
      · simp
      · simp only [↓reduceIte, getLsbD_one_zero hm0]
    · have hge := Nat.pos_of_ne_zero hi0
      rw [decide_eq_false (Nat.not_lt_of_ge hge), Bool.false_and]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.getLsbD_zero,
        getLsbD_one_of_pos hm0 hge]
  · have hmk : m - k < m := Nat.sub_lt hm0 (Nat.pos_of_ne_zero hk0)
    have hmod : ((m - k) % m) % m = m - k := by rw [Nat.mod_mod, Nat.mod_eq_of_lt hmk]
    have hlt : ¬ (0 ≥ m - k) := Nat.not_le_of_gt (Nat.sub_pos_of_lt hk)
    have hsub : m - (m - k) = k := Nat.sub_sub_self (Nat.le_of_lt hk)
    simp only [Nat.zero_mod, hmod, hlt, ↓reduceIte, hsub, BitVec.take, BitVec.zeroExtend]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases hik : i = k
    · subst hik
      simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self,
        show (0 : Nat) < 1 by decide, decide_true, hx]
      cases b
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, hi, hm0, decide_true, Bool.true_and,
          Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, getLsbD_one_zero hm0]
    · by_cases hlti : i < k
      · cases b <;> simp [hlti]
      · have hge1 : 1 ≤ i - k :=
          Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlti) (Ne.symm hik))
        cases b <;> simp [hlti, Nat.not_lt_of_ge hge1, getLsbD_one_of_pos hm0 hge1]

private theorem evalUBFM_bool_shl {w : RegWidth} (x : w.type) {b : Bool}
    (hx : x.getLsbD 0 = b) {k : Nat} (hk : k < w.bits) :
    evalUBFM (w := w) x ((w.bits - k) % w.bits) 0 = if b then 1#w.bits <<< k else 0#w.bits := by
  cases w <;> exact ubfm_bool_shl_gen x hx hk

private theorem bitvec_neg_one_shl_getLsbD {m k i : Nat} (hk : k < m) (hi : i < m) :
    (-(1#m <<< k)).getLsbD i = decide (k ≤ i) := by
  have hpow : 2 ^ k < 2 ^ m := Nat.pow_lt_pow_right (by decide) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1m : 1 < 2 ^ m := Nat.lt_of_le_of_lt hpos hpow
  have h1k : (1#m <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1m,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  have hsub : ((1#m <<< k) - 1#m).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, h1k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1m,
      ← Nat.sub_add_comm (Nat.le_of_lt h1m), Nat.add_sub_assoc hpos, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hpow)]
  have heq : -(1#m <<< k) = ~~~((1#m <<< k) - 1#m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, BitVec.toNat_not, h1k, hsub,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos m) hpos), Nat.sub_sub, Nat.add_comm 1,
      Nat.sub_add_cancel hpos]
  rw [heq, BitVec.getLsbD_not, BitVec.getLsbD, hsub, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < k
  · rw [decide_eq_true hlt, decide_eq_false (Nat.not_le_of_lt hlt)]; rfl
  · rw [decide_eq_false hlt, decide_eq_true (Nat.le_of_not_lt hlt)]; rfl

private theorem getLsbD_take1_signExtend {m w i : Nat} (x : BitVec m) (hi : i < w) :
    ((x.take 1).signExtend w).getLsbD i = x.getLsbD 0 := by
  simp only [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.take,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.sub_self,
    show (0 : Nat) < 1 by decide, Nat.zero_add]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [Nat.not_lt_of_ge (Nat.pos_of_ne_zero h0)]

private theorem sbfm_bool_neg_shl_gen {m k : Nat} (x : BitVec m) {b : Bool}
    (hx : x.getLsbD 0 = b) (hk : k < m) :
    (if 0 % m ≥ ((m - k) % m) % m then
      ((x >>> (((m - k) % m) % m)).take (0 % m - ((m - k) % m) % m + 1)).signExtend m
    else
      ((x.take (0 % m + 1)).signExtend (m - (m - ((m - k) % m) % m))).zeroExtend m <<<
        (m - ((m - k) % m) % m)) = if b then -(1#m <<< k) else 0#m := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.le_refl, ↓reduceIte,
      BitVec.ushiftRight_zero]
    rw [show 0 - m % m % m + 1 = 1 by simp only [Nat.mod_self, Nat.zero_mod, Nat.sub_zero]]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_take1_signExtend x hi, hx]
    cases b
    · simp
    · simp only [↓reduceIte, bitvec_neg_one_shl_getLsbD hk hi, Nat.zero_le, decide_true]
  · have hmk : m - k < m := Nat.sub_lt hm0 (Nat.pos_of_ne_zero hk0)
    have hmod : ((m - k) % m) % m = m - k := by rw [Nat.mod_mod, Nat.mod_eq_of_lt hmk]
    have hlt : ¬ (0 ≥ m - k) := Nat.not_le_of_gt (Nat.sub_pos_of_lt hk)
    have hsub : m - (m - k) = k := Nat.sub_sub_self (Nat.le_of_lt hk)
    simp only [Nat.zero_mod, hmod, hlt, ↓reduceIte, hsub, BitVec.zeroExtend]
    rw [show 0 + 1 = 1 from rfl, show m - (m - (m - k) % m % m) = m - k by rw [hmod, hsub]]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hlti : i < k
    · simp only [hlti, decide_true, Bool.not_true, Bool.false_and]
      cases b
      · simp
      · simp [bitvec_neg_one_shl_getLsbD hk hi, Nat.not_le_of_gt hlti]
    · have hge : k ≤ i := Nat.le_of_not_lt hlti
      have hlt1 : i - k < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
      have hlt2 : i - k < m - k := Nat.sub_lt_sub_right hge hi
      simp only [hlti, decide_false, Bool.not_false, Bool.true_and, hlt1, decide_true]
      rw [getLsbD_take1_signExtend x hlt2, hx]
      cases b
      · simp
      · simp [bitvec_neg_one_shl_getLsbD hk hi, hge]

private theorem evalSBFM_bool_neg_shl {w : RegWidth} (x : w.type) {b : Bool}
    (hx : x.getLsbD 0 = b) {k : Nat} (hk : k < w.bits) :
    evalSBFM (w := w) x ((w.bits - k) % w.bits) 0 = if b then -(1#w.bits <<< k) else 0#w.bits := by
  cases w <;> exact sbfm_bool_neg_shl_gen x hx hk

private theorem armPow2Shift_spec {n k : Nat} {v : BitVec n} (h : armPow2Shift? v = some k) :
    k < n ∧ v = 1#n <<< k :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),
   beq_iff_eq.mp (@List.find?_some _ (fun k => v == 1#n <<< k) _ _ h)⟩

private theorem shl_trunc_armWidth {n k : Nat} (hn : n ∈ [8, 16, 32, 64]) (hk : k < n) :
    (1#(armWidthOf n).bits <<< k).setWidth n = 1#n <<< k := by
  have hnw := mem_armWidths_le_armWidth hn
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  have hw0 : 0 < (armWidthOf n).bits := Nat.lt_of_lt_of_le hn0 hnw
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, Nat.lt_of_lt_of_le hi hnw,
    decide_true, Bool.true_and]
  by_cases hlt : i < k
  · simp [hlt]
  · by_cases heq : i = k
    · subst heq; simp [getLsbD_one_zero hw0, getLsbD_one_zero hn0]
    · have hgt : 1 ≤ i - k :=
        Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
      simp [hlt, getLsbD_one_of_pos hw0 hgt, getLsbD_one_of_pos hn0 hgt]

private theorem armSelect_wr1_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn64 : n ≤ 64) (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {v : BitVec n} {val64 : BitVec 64} {p : List Directive} {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hwp : _root_.Program.wp p (fun s' => s' = wr s d val64) (fun _ _ => False) s)
    (hv : val64.setWidth n = v) (hv32 : n = 32 → val64 = v.setWidth 64) :
    _root_.Program.wp p (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n v ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scr s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s :=
  armWp_mono hwp fun s' hs' => by
    subst hs'
    refine ⟨⟨⟨hn64, by simpa [get_wr_same] using hv⟩, fun hn32 => by
        simpa [get_wr_same] using hv32 hn32⟩,
      rfl, frame_wr d _ List.mem_cons_self maskNone, fun hd =>
        ⟨scrOk_wr_nonScr hscr hd, fun _ =>
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1⟩⟩

private theorem armSelect_eorWr2_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn64 : n ≤ 64) (ca : BitVec n) (rc d : XReg)
    {v : BitVec n} {val64 : BitVec 64} {ins2 : Instr} {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hwp2 : _root_.Program.wp [Kraken.Directive.instr ins2]
      (fun s' => s' = wr (wr s .X17
        (((s.regs.getXReg rc).toBitVec.setWidth 32 ^^^ 1#32).setWidth 64)) d val64)
      (fun _ _ => False)
      (wr s .X17 (((s.regs.getXReg rc).toBitVec.setWidth 32 ^^^ 1#32).setWidth 64)))
    (hv : val64.setWidth n = v) (hv32 : n = 32 → val64 = v.setWidth 64) :
    _root_.Program.wp (emitClean
        [armIselInsI (.EOR_i (.low (.reg .X17) .W32) (zr rc .W32) (.int64 1)), ins2])
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n v ∧ armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        (XRegOrSp.reg d ∉ armScratch →
          ScrOk armMach armScratch (armKillScr [.reg .X17] scr) s' ∧
          ((∃ rx, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx)) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_cons, emitClean_nil]
  refine armWp_cons (armDirFallsTo_wp fun {_} _ _ _ _ hk' => by
    simp only [t_step_simp, Int64.toInt_one, RegWidth.bits, MemWidth.bits]; exact hk' _ rfl)
    fun s₁ hs₁ => ?_
  subst hs₁
  refine armWp_mono hwp2 fun s₂ hs₂ => ?_
  subst hs₂
  refine ⟨⟨⟨hn64, by simpa [get_wr_same] using hv⟩, fun hn32 => by
      simpa [get_wr_same] using hv32 hn32⟩,
    rfl, armFrame_status_eq (fun r hr => ?_) rfl, fun hd =>
      ⟨scrOk_wr_nonScr (scrOk_wr_kill hscr) hd, fun ⟨_, h⟩ => nomatch h⟩⟩
  have hne : r ≠ XRegOrSp.reg d ∧ r ≠ XRegOrSp.reg .X17 :=
    ⟨fun e => hr (e ▸ List.mem_cons_self),
     (ne_of_not_mem_armScratch fun hm => hr (List.mem_cons_of_mem _ hm)).2⟩
  rw [get_wr_of_ne _ d _ r hne.1, get_wr_of_ne _ .X17 _ r hne.2]

private theorem armSelectBoolGprFast_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (rc : XReg) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hfast : armSelectBoolGprFast? scr n rc pa pb d = some (c, clob, scrOut))
    (hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vc.toNat)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hrc0 : ((s.regs.getXReg rc).toBitVec.setWidth (armWidthOf n).bits).getLsbD 0 = vc := by
    have h0 := congrArg (fun z => z.getLsbD 0) hrc
    simp only [BitVec.getLsbD_setWidth, show (0 : Nat) < 8 by decide, decide_true, Bool.true_and,
      show (0 : Nat) < (armWidthOf n).bits by cases armWidthOf n <;> decide] at h0 ⊢
    rw [h0]; cases vc <;> decide
  dsimp only [armSelectBoolGprFast?] at hfast
  cases pa with
  | vec vr => exact vr.elim
  | gpr _ => exact nomatch hfast
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | gpr _ => exact nomatch hfast
    | imm cb =>
      have hca : ca = va := hpa; have hcb : cb = vb := hpb
      have h0 := ite_split hfast; clear hfast; rcases h0 with ⟨hcb0, hfast⟩ | ⟨_, hfast⟩
      · have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hcb0)
        cases hp : armPow2Shift? ca with
        | some k =>
          rw [hp] at hfast; rcases Option.some.inj hfast with ⟨rfl, rfl, rfl⟩
          rw [emitClean_cons, emitClean_nil]
          obtain ⟨hk, hcaEq⟩ := armPow2Shift_spec hp
          refine armSelect_wr1_wp hn64 (.imm ca) d hscr
            (armDirFallsTo_wp fun {_} _ _ _ _ hk' => by
              simp only [t_step_simp]; rw [evalUBFM_bool_shl _ hrc0 (Nat.lt_of_lt_of_le hk hnw)]
              exact hk' _ rfl)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64]
                cases vc <;> simp [hvb0, ← hca, hcaEq, shl_trunc_armWidth hn hk])
            (fun hn32 => by subst hn32; cases vc <;> simp [hvb0, ← hca, hcaEq, armWidthOf])
        | none =>
          rw [hp] at hfast
          cases hnp : armPow2Shift? (-ca) with
          | none => rw [hnp] at hfast; exact nomatch hfast
          | some k =>
            rw [hnp] at hfast; rcases Option.some.inj hfast with ⟨rfl, rfl, rfl⟩
            rw [emitClean_cons, emitClean_nil]
            obtain ⟨hk, hncaEq⟩ := armPow2Shift_spec hnp
            have hcaEq : ca = -(1#n <<< k) := by rw [← BitVec.neg_neg (x := ca), hncaEq]
            refine armSelect_wr1_wp hn64 (.imm ca) d hscr
              (armDirFallsTo_wp fun {_} _ _ _ _ hk' => by
                simp only [t_step_simp]
                rw [evalSBFM_bool_neg_shl _ hrc0 (Nat.lt_of_lt_of_le hk hnw)]; exact hk' _ rfl)
              (by rw [BitVec.setWidth_setWidth_of_le _ hn64]
                  cases vc <;> simp [hvb0, ← hca, hcaEq, BitVec.setWidth_neg_of_le hnw,
                    shl_trunc_armWidth hn hk])
              (fun hn32 => by subst hn32; cases vc <;> simp [hvb0, ← hca, hcaEq, armWidthOf])
      · have h0 := ite_split hfast; clear hfast; rcases h0 with ⟨hca0, hfast⟩ | ⟨_, hfast⟩
        · have hva0 : va = 0#n := hca.symm.trans (beq_iff_eq.mp hca0)
          have hx17bit : ((((s.regs.getXReg rc).toBitVec.setWidth 32 ^^^ 1#32).setWidth 64).setWidth
              (armWidthOf n).bits).getLsbD 0 = !vc := by
            have h0 := congrArg (fun z => z.getLsbD 0) hrc
            simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, show (0 : Nat) < 8 by decide,
              show (0 : Nat) < 32 by decide, show (0 : Nat) < 64 by decide,
              show (0 : Nat) < (armWidthOf n).bits by cases armWidthOf n <;> decide,
              decide_true, Bool.true_and] at h0 ⊢
            rw [h0]; cases vc <;> decide
          cases hp : armPow2Shift? cb with
          | some k =>
            rw [hp] at hfast
            have h0 := ite_split hfast; clear hfast; rcases h0 with ⟨_, hfast⟩ | ⟨_, hfast⟩
            · exact nomatch hfast
            rcases Option.some.inj hfast with ⟨rfl, rfl, rfl⟩
            obtain ⟨hk, hcbEq⟩ := armPow2Shift_spec hp
            refine armSelect_eorWr2_wp hn64 ca rc d hscr
              (armDirFallsTo_wp fun {_} _ _ _ _ hk' => by
                dsimp only [wr]
                simp only [t_step_simp, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]
                rw [evalUBFM_bool_shl _ hx17bit (Nat.lt_of_lt_of_le hk hnw)]; exact hk' _ rfl)
              (by rw [BitVec.setWidth_setWidth_of_le _ hn64]
                  cases vc <;> simp [hva0, ← hcb, hcbEq, shl_trunc_armWidth hn hk])
              (fun hn32 => by subst hn32; cases vc <;> simp [hva0, ← hcb, hcbEq, armWidthOf])
          | none =>
            rw [hp] at hfast
            cases hnp : armPow2Shift? (-cb) with
            | none => rw [hnp] at hfast; exact nomatch hfast
            | some k =>
              rw [hnp] at hfast
              have h0 := ite_split hfast; clear hfast; rcases h0 with ⟨_, hfast⟩ | ⟨_, hfast⟩
              · exact nomatch hfast
              rcases Option.some.inj hfast with ⟨rfl, rfl, rfl⟩
              obtain ⟨hk, hncbEq⟩ := armPow2Shift_spec hnp
              have hcbEq : cb = -(1#n <<< k) := by rw [← BitVec.neg_neg (x := cb), hncbEq]
              refine armSelect_eorWr2_wp hn64 ca rc d hscr
                (armDirFallsTo_wp fun {_} _ _ _ _ hk' => by
                  dsimp only [wr]
                  simp only [t_step_simp, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]
                  rw [evalSBFM_bool_neg_shl _ hx17bit (Nat.lt_of_lt_of_le hk hnw)]; exact hk' _ rfl)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64]
                    cases vc <;> simp [hva0, ← hcb, hcbEq, BitVec.setWidth_neg_of_le hnw,
                      shl_trunc_armWidth hn hk])
                (fun hn32 => by subst hn32; cases vc <;> simp [hva0, ← hcb, hcbEq, armWidthOf])
        · exact nomatch hfast

private theorem armSelect_copyScr_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (pa xpa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {xv : BitVec n} {ci : List Instr} {cl : FlagMask} {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hci : armCopyBitsIns n xpa d = some (ci, cl))
    (hxp : armMach.PArgHolds s (.bits n) xpa xv) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n xv ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] cl ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scr s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  cases xpa with
  | vec vr => exact vr.elim
  | gpr r => cases r with | SP => simp [armCopyBitsIns] at hci | reg rx =>
    simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = xv := by
      simpa [Machine.PArgHolds, GprHolds, get_reg] using hxp.2
    exact armSelect_wr1_wp hn64 pa d hscr (armMovRegDir_wp (armWidthOf n) d rx s)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
      (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])
  | imm cv =>
    simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hxp; subst hxp
    exact armSelect_wr1_wp hn64 pa d hscr (armMovImm_wp d (cv.setWidth 64) s)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
      (fun hn32 => by subst hn32; rfl)

private theorem armSelectOpScr_wp_core [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (pc : PArg Reg Empty ArmCond .bool) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armSelectOpScrIns scr n pc pa pb d = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (_hgc : ∀ r ∈ pc.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16)))
      (fun _ _ => False) s := by
  dsimp only [armSelectOpScrIns] at hc
  have h0 := ite_split hc; clear hc; rcases h0 with ⟨_, hc⟩ | ⟨hn, hc⟩
  · exact nomatch hc
  replace hn := not_not_eq_true hn
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
  cases pc with
  | vec vr => exact vr.elim
  | imm bv =>
    simp only [Machine.PArgHolds] at hpc; subst hpc
    cases bv <;> (
      dsimp only at hc; rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, hceq⟩; cases hceq)
    · exact armSelect_copyScr_wp hn pa pb d hscr hci hpb
    · exact armSelect_copyScr_wp hn pa pa d hscr hci hpa
  | flag cond =>
    dsimp only at hc
    have h0 := bind_some_split hc; clear hc; rcases h0 with ⟨⟨sel, scr'⟩, hsel, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, hcl⟩; rcases Prod.mk.inj hcl with ⟨rfl, rfl⟩
    exact armSelectCondScr_wp_core hn cond pa pb d hsel hpc hga hgb hscr hpa hpb
  | gpr r => cases r with | SP => exact nomatch hc | reg rc =>
    dsimp only at hc
    have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vc.toNat := by
      simpa [Machine.PArgHolds, GprHolds, get_reg] using hpc
    cases hfast : armSelectBoolGprFast? scr n rc pa pb d with
    | some res =>
      rw [hfast] at hc; rcases Option.some.inj hc with rfl
      exact armSelectBoolGprFast_wp hn rc pa pb d hfast hrc hscr hpa hpb
    | none =>
      rw [hfast] at hc
      have h0 := bind_some_split hc; clear hc; rcases h0 with ⟨⟨sel, scr'⟩, hsel, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, hcl⟩
      rcases Prod.mk.inj hcl with ⟨rfl, rfl⟩
      let st1 := StatusFlags.from_result
        ((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32) { c := false, v := false }
      rw [emitClean_cons]
      refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = { s with status := st1 })
        fun {_} _ _ _ _ hk => by
          simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_one, RegWidth.bits,
            MemWidth.bits]; exact hk _ rfl) ?_
      rintro s₁ rfl
      have hpa₁ : armMach.PArgHolds { s with status := st1 } (.bits n) pa va := by
        cases pa with | vec vr => exact vr.elim | imm _ => exact hpa | gpr _ => exact hpa
      have hpb₁ : armMach.PArgHolds { s with status := st1 } (.bits n) pb vb := by
        cases pb with | vec vr => exact vr.elim | imm _ => exact hpb | gpr _ => exact hpb
      have hscr₁ : ScrOk armMach armScratch scr { s with status := st1 } :=
        scrOk_of_keeps hscr fun r _ => by cases r <;> rfl
      refine armWp_mono
        (armSelectCondScr_wp_core hn .ne pa pb d hsel (ne_of_tstBit0 hrc) hga hgb hscr₁ hpa₁ hpb₁)
        fun s' ⟨hg, hdm, hfr, hsc16⟩ => ⟨hg, hdm, armFrame_nzcv fun r hr => hfr.1 r hr, hsc16⟩

theorem armSelectOpScr_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (pc : PArg Reg Empty ArmCond .bool) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armSelectOpScrIns scr n pc pa pb d = some (c, clob, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ pc.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s :=
  armWp_mono (armSelectOpScr_wp_core pc pa pb d hc hga hgb hgc hscr hpc hpa hpb)
    fun _ ⟨hg, hm, hfr, hsc16⟩ => ⟨hg, hm, hfr, hsc16 hd⟩

theorem armSelectOp_wp [Host] {n : Nat}
    (pc : PArg Reg Empty ArmCond .bool) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSelectOpIns n pc pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ pc.gprs, r ∉ armScratch) (hpc : armMach.PArgHolds s .bool pc vc)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  unfold armSelectOpIns at hc
  rw [Option.map_eq_some_iff] at hc
  rcases hc with ⟨⟨c', clob', scrOut⟩, hc', hpair⟩
  cases hpair
  exact armWp_mono (armSelectOpScr_wp_core pc pa pb d hc' hga hgb hgc (scrOk_nil s) hpc hpa hpb)
    fun _ ⟨hg, hm, hfr, _⟩ => ⟨hg, hm, hfr⟩


end LeanQbe.T.Arm64
