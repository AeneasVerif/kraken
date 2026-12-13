module

public import LeanQbe.T.Arm64.IselLemmas3
public import LeanQbe.T.Arm64.IselNarrowLemmas
public import LeanQbe.T.Arm64.IselCcmpLemmas
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Arm64.IselBitfieldLemmas
import LeanQbe.T.Arm64.IselExtOpsLemmas

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 4

`armMulwOp_wp`, `armFunnelOp_wp`, top-level `armOp_spec`,
`armGprSpec : GprTarget armMach armGpr armScratch`, and `armOp_noLab`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Double-width multiply (`armMulwOp_wp`) and funnel shift (`armFunnelOp_wp`) -/

private theorem armShiftV_wp [Host] (isLeft : Bool) (w : RegWidth) (d ra rb : XReg)
    (s : MachineData) :
    _root_.Program.wp
      [if isLeft then ins (.LSLV (zr d w) (zr ra w) (zr rb w))
       else ins (.LSRV (zr d w) (zr ra w) (zr rb w))]
      (fun s' => s' = wr s d
        ((if isLeft then
            ((s.regs.getXReg ra).toBitVec.setWidth w.bits) <<<
              (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)
          else
            ((s.regs.getXReg ra).toBitVec.setWidth w.bits).ushiftRight
              (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases isLeft
  · cases w <;> exact armDirFallsTo_wp (d := ins (.LSRV (zr d _) (zr ra _) (zr rb _)))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, BitVec.ushiftRight_eq, RegWidth.bits, MemWidth.bits,
          BitVec.setWidth_eq]
        exact hk _ rfl
  · cases w <;> exact armDirFallsTo_wp (d := ins (.LSLV (zr d _) (zr ra _) (zr rb _)))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
        exact hk _ rfl

private theorem armOrrDir_wp [Host] (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.ORR_s (zr d w) (zr ra w) (sh rb))]
      (fun s' => s' = wr s d
        ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) |||
          ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
        RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl

private theorem mul_lt_pow64 (a b : BitVec 32) : a.toNat * b.toNat < 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  calc a.toNat * b.toNat ≤ 2 ^ 32 * b.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt ha)
    _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_left (by decide) |>.mpr hb
    _ = 2 ^ 64 := by decide

private theorem umulw32_lo (a b : BitVec 32) :
    (BitVec.ofInt 64 (a.unsigned * b.unsigned + (0#64).signed)).setWidth 32 = a * b := by
  apply BitVec.eq_of_toNat_eq
  have hlt := mul_lt_pow64 a b
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero, BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul,
    BitVec.ofInt_natCast]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]

private theorem umulw32_hi (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.unsigned * b.unsigned + (0#64).signed)) >>> 32).setWidth 32 =
      BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := mul_lt_pow64 a b
  have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hlt
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero, BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul,
    BitVec.ofInt_natCast]
  simp [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

private theorem umulw64_hi (a b : BitVec 64) :
    (BitVec.ofInt 128 (a.unsigned * b.unsigned)).extractLsb' 64 64 =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul, BitVec.ofInt_natCast]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, show 64 + i < 128 by omega,
    decide_true, Bool.true_and]
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private theorem smulw32_lo (a b : BitVec 32) :
    (BitVec.ofInt 64 (a.signed * b.signed + (0#64).signed)).setWidth 32 = a * b := by
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero]
  have hlhs : (BitVec.ofInt 64 (a.signed * b.signed)).setWidth 32 =
      BitVec.ofInt 32 (a.signed * b.signed) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hnn1 : 0 ≤ a.signed * b.signed % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
    have hnn2 : 0 ≤ a.signed * b.signed % ((2 ^ 32 : Nat) : Int) := Int.emod_nonneg _ (by decide)
    have hdvd := Int.emod_emod_of_dvd (a.signed * b.signed)
      (by decide : ((2 ^ 32 : Nat) : Int) ∣ (2 ^ 64 : Nat))
    have h1 : ((a.signed * b.signed % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 32 : Int) =
        ((a.signed * b.signed % ((2 ^ 32 : Nat) : Int)).toNat : Int) := by omega
    exact Int.ofNat.inj h1
  rw [hlhs, BitVec.signed, BitVec.signed, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem smulw32_hi (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.signed * b.signed + (0#64).signed)) >>> 32).setWidth 32 =
      (BitVec.ofInt (32 + 32) (a.toInt * b.toInt)).extractLsb' 32 32 := by
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, BitVec.signed, Nat.add_comm 32 i]

private theorem fshl_zero {n : Nat} (a b : BitVec n) :
    ((a ++ b) <<< 0).extractLsb' n n = a := by
  simp only [BitVec.shiftLeft_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬(n + i < n) by omega]

private theorem fshr_zero {n : Nat} (a b : BitVec n) :
    ((a ++ b) >>> 0).extractLsb' 0 n = b := by
  simp only [BitVec.ushiftRight_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

private theorem neg_mod_eq {w : RegWidth} (c : BitVec w.bits) (hc : c.toNat % w.bits ≠ 0) :
    ((-c).toNat % w.bits) = w.bits - (c.toNat % w.bits) := by
  have hlt := c.isLt
  have hc0 : c.toNat ≠ 0 := fun h => by simp [h] at hc
  cases w
  · simp only [RegWidth.bits, MemWidth.bits] at hlt hc ⊢
    rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - c.toNat < 2 ^ 32)]
    omega
  · simp only [RegWidth.bits, MemWidth.bits] at hlt hc ⊢
    rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - c.toNat < 2 ^ 64)]
    omega

private theorem and_shiftMask_eq_zero {w : RegWidth} (c : BitVec w.bits) :
    ((c &&& BitVec.ofNat w.bits (w.bits - 1)) == 0#w.bits) = decide (c.toNat % w.bits = 0) := by
  have hk : ∀ {k : Nat} (hk : 2 ^ k = w.bits) (hltw : k ≤ w.bits)
      (hm : ∀ i < w.bits, (BitVec.ofNat w.bits (w.bits - 1)).getLsbD i = decide (i < k)),
      ((c &&& BitVec.ofNat w.bits (w.bits - 1)) = 0#w.bits ↔ c.toNat % w.bits = 0) := by
    intro k hk hltw hm
    have hsw : (c &&& BitVec.ofNat w.bits (w.bits - 1) = 0#w.bits) ↔ c.setWidth k = 0#k := by
      constructor
      · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hlt : i < w.bits := Nat.lt_of_lt_of_le hi hltw
        have hbi := congrArg (fun z => z.getLsbD i) h0
        simp only [BitVec.getLsbD_and, hm i hlt, decide_eq_true hi, Bool.and_true,
          BitVec.getLsbD_zero] at hbi
        simpa [hi] using hbi
      · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_zero]
        by_cases hik : i < k
        · have hbi := congrArg (fun z => z.getLsbD i) h0
          simp only [BitVec.getLsbD_setWidth, hik, decide_true, Bool.true_and,
            BitVec.getLsbD_zero] at hbi
          simp [hbi, hik]
        · simp [hik]
    rw [hsw, ← BitVec.toNat_inj]
    simp [BitVec.toNat_setWidth, hk]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  cases w
  · refine hk (k := 5) rfl (by decide) fun i hi => ?_
    rcases Nat.lt_or_ge i 5 with h5 | h5
    · exact (by revert i h5; decide : ∀ i < 5, (BitVec.ofNat 32 31).getLsbD i = decide (i < 5)) i h5
    · simp only [RegWidth.bits, MemWidth.bits, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        decide_eq_false (by omega : ¬(i < 5))]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) h5))
  · refine hk (k := 6) rfl (by decide) fun i hi => ?_
    rcases Nat.lt_or_ge i 6 with h6 | h6
    · exact (by revert i h6; decide : ∀ i < 6, (BitVec.ofNat 64 63).getLsbD i = decide (i < 6)) i h6
    · simp only [RegWidth.bits, MemWidth.bits, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        decide_eq_false (by omega : ¬(i < 6))]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide) h6))

private theorem armMulwPost_wp {n : Nat} (isSigned : Bool) (hn64 : n ≤ 64)
    (dlo dhi : XReg) (va vb : BitVec n) {s s₃ : MachineData}
    (hlo : (s₃.regs.getXReg dlo).toBitVec.setWidth n = va * vb)
    (hhi : (s₃.regs.getXReg dhi).toBitVec.setWidth n =
      if isSigned then (BitVec.ofInt (n + n) (va.toInt * vb.toInt)).extractLsb' n n
      else BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n))
    (hdm : s₃.dmem = s.dmem) (hst : s₃.status = s.status)
    (hkeep : ∀ r, r ∉ (.reg dlo :: .reg dhi :: armScratch) → get s₃ r = get s r) :
    (∃ rvs : Tup Val [.bits n, .bits n],
      rvs = (va * vb,
        if isSigned then (BitVec.ofInt (n + n) (va.toInt * vb.toInt)).extractLsb' n n
        else BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n), ()) ∧
      TRel (armMach.PDstHolds s₃) (as := [.bits n, .bits n])
        ((PDst.gpr (.reg dlo) : PDst Reg Empty ArmCond (.bits n)), .gpr (.reg dhi), ()) rvs) ∧
    armMach.mem s₃ = armMach.mem s ∧
    armMach.Frame armCondReads s s₃
      (tupDstGprs (ts := [.bits n, .bits n])
        ((PDst.gpr (.reg dlo) : PDst Reg Empty ArmCond (.bits n)), .gpr (.reg dhi), ()) ++
        armScratch)
      [] maskNone :=
  ⟨⟨(_, _, ()), rfl, .cons ⟨hn64, by simpa [Machine.PDstHolds, GprHolds, get_reg] using hlo⟩
    (.cons ⟨hn64, by simpa [Machine.PDstHolds, GprHolds, get_reg] using hhi⟩ .nil)⟩,
    hdm, armFrame_status_eq (fun r hr => hkeep r (by simpa [tupDstGprs, armScratch] using hr)) hst⟩

private theorem xreg_eq_of_bne_false {a b : XReg} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem xreg_bne_self (x : XReg) : (x != x) = false := by cases x <;> rfl

private theorem status_wr (s : MachineData) (r : XReg) (v : BitVec 64) :
    (wr s r v).status = s.status := rfl

private theorem x16_ne_x17 : XReg.X16 ≠ XReg.X17 := by decide

private theorem armMulwOp_wp [Host] (isSigned : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dlo dhi : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armMulwOpIns isSigned n pa pb dlo dhi = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hd : XRegOrSp.reg dlo ∉ armScratch ∧ XRegOrSp.reg dhi ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bits n],
        rvs = (va * vb,
          if isSigned then (BitVec.ofInt (n + n) (va.toInt * vb.toInt)).extractLsb' n n
          else BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n), ()) ∧
        TRel (armMach.PDstHolds s') (as := [.bits n, .bits n])
          ((PDst.gpr (.reg dlo) : PDst Reg Empty ArmCond (.bits n)), .gpr (.reg dhi), ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bits n])
          ((PDst.gpr (.reg dlo) : PDst Reg Empty ArmCond (.bits n)), .gpr (.reg dhi), ()) ++
          armScratch)
        [] clob) (fun _ _ => False) s := by
  dsimp only [armMulwOpIns] at hc; split at hc
  · simp at hc
  · rename_i hok
    have hneq : dlo ≠ dhi := fun h => by
      subst h; have hd : (dlo == dlo) = true := by cases dlo <;> rfl
      simp [hd] at hok
    have hn' : n = 32 ∨ n = 64 := by cases h32 : (n == 32) <;> cases h64 : (n == 64) <;> simp_all
    have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
    have ⟨hdlo16, _⟩ := xreg_ne_scratch_of_not_mem hd.1
    simp only [bind, Option.bind_eq_some_iff] at hc
    rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, htail⟩
    have mulH_wp : ∀ (dst : XReg) (sx : MachineData),
        _root_.Program.wp [Kraken.Directive.instr (if isSigned then
            armIselInsI (.SMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))
            else armIselInsI (.UMULH (zr dst .W64) (zr ra .W64) (zr rb .W64)))]
          (fun s' => s' = wr sx dst
            (if isSigned then
              (BitVec.ofInt 128
                ((sx.regs.getXReg ra).toBitVec.signed *
                  (sx.regs.getXReg rb).toBitVec.signed)).extractLsb' 64 64
             else
              BitVec.ofNat 64
                ((sx.regs.getXReg ra).toBitVec.toNat *
                  (sx.regs.getXReg rb).toBitVec.toNat / 2 ^ 64)))
          (fun _ _ => False) sx := by
      intro dst sx; cases isSigned
      · exact armDirFallsTo_wp (d := ins (.UMULH (zr dst .W64) (zr ra .W64) (zr rb .W64)))
          fun {_} p next jmp Q hk => by
            simp only [t_step_simp, BitVec.setWidth_eq, RegWidth.bits, MemWidth.bits]
            rw [show (64 + 64 : Nat) = 128 from rfl, umulw64_hi]; exact hk _ rfl
      · exact armDirFallsTo_wp (d := ins (.SMULH (zr dst .W64) (zr ra .W64) (zr rb .W64)))
          fun {_} p next jmp Q hk => by
            simp only [t_step_simp, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
    have mulL_wp : ∀ (dst : XReg) (sx : MachineData),
        _root_.Program.wp [ins (.MADD (zr dst .W64) (zr ra .W64) (zr rb .W64) (xzr .W64))]
          (fun s' => s' = wr sx dst ((sx.regs.getXReg ra).toBitVec * (sx.regs.getXReg rb).toBitVec))
          (fun _ _ => False) sx := fun dst sx =>
      armDirFallsTo_wp fun {_} p next jmp Q hk => by
        simp only [t_step_simp, BitVec.add_zero, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
    rcases hn' with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htail
      rcases htail with ⟨rfl, rfl⟩
      simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
      simp only [emitClean_cons, emitClean_nil]
      have hmul64 : _root_.Program.wp [Kraken.Directive.instr (if isSigned then
            armIselInsI (.SMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
            else armIselInsI (.UMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64)))]
          (fun s' => s' = wr s₂ dlo (BitVec.ofInt 64
            (if isSigned then va.signed * vb.signed + (0#64).signed
             else va.unsigned * vb.unsigned + (0#64).signed)))
          (fun _ _ => False) s₂ := by
        cases isSigned
        · exact armDirFallsTo_wp
            (d := ins (.UMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64)))
            fun {_} p next jmp Q hk => by
              simp only [t_step_simp, hra, hrb, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
        · exact armDirFallsTo_wp
            (d := ins (.SMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64)))
            fun {_} p next jmp Q hk => by
              simp only [t_step_simp, hra, hrb, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
      refine armWp_cons hmul64 fun s₃ hs₃ => ?_
      refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
          s' = wr s₃ dhi (((s₃.regs.getXReg dlo).toBitVec >>> 32).setWidth 64))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp]; rw [evalUBFM_32_63]
          simp only [BitVec.setWidth_eq]; exact hk _ rfl)
        fun s₄ hs₄ => ?_
      subst hs₄ hs₃
      refine armMulwPost_wp isSigned hn64 dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
      · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq.symm, Reg64s.getXReg_setXReg_same,
          UInt64.toBitVec_ofBitVec]
        cases isSigned <;> (first | exact umulw32_lo va vb | exact smulw32_lo va vb)
      · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, Reg64s.getXReg_setXReg_same,
          UInt64.toBitVec_ofBitVec, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        cases isSigned <;> (first | exact umulw32_hi va vb | exact smulw32_hi va vb)
      · have hr' : r ≠ .reg dlo ∧ r ≠ .reg dhi ∧ r ∉ armScratch := by simpa using hr
        rw [get_wr_of_ne _ dhi _ r hr'.2.1, get_wr_of_ne s₂ dlo _ r hr'.1]; exact hfr₂.1 r hr'.2.2
    · simp only [show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte] at htail
      split at htail
      · rename_i hfreeH
        rcases Option.some.inj htail with ⟨rfl, rfl⟩
        have ⟨hne1, hne2⟩ : dhi ≠ ra ∧ dhi ≠ rb := by
          simp only [Bool.and_eq_true] at hfreeH
          exact ⟨fun h => by
              subst h; exact Bool.noConfusion ((xreg_bne_self dhi).symm.trans hfreeH.1),
            fun h => by
              subst h; exact Bool.noConfusion ((xreg_bne_self dhi).symm.trans hfreeH.2)⟩
        simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
        simp only [emitClean_cons, emitClean_nil]
        simp only [BitVec.setWidth_eq] at hra hrb
        refine armWp_cons (mulH_wp dhi s₂) fun s₃ hs₃ => ?_
        refine armWp_mono (mulL_wp dlo s₃) fun s₄ hs₄ => ?_
        subst hs₄ hs₃
        refine armMulwPost_wp isSigned hn64 dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
        · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne1, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne2,
            hra, hrb, BitVec.setWidth_eq]
        · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq, Reg64s.getXReg_setXReg_same,
            UInt64.toBitVec_ofBitVec, hra, hrb, BitVec.setWidth_eq]
          cases isSigned <;> rfl
        · have hr' : r ≠ .reg dlo ∧ r ≠ .reg dhi ∧ r ∉ armScratch := by simpa using hr
          rw [get_wr_of_ne _ dlo _ r hr'.1, get_wr_of_ne s₂ dhi _ r hr'.2.1]
          exact hfr₂.1 r hr'.2.2
      · split at htail
        · rename_i hfreeL
          rcases Option.some.inj htail with ⟨rfl, rfl⟩
          have ⟨hne1, hne2⟩ : dlo ≠ ra ∧ dlo ≠ rb := by
            simp only [Bool.and_eq_true] at hfreeL
            exact ⟨fun h => by
                subst h; exact Bool.noConfusion ((xreg_bne_self dlo).symm.trans hfreeL.1),
              fun h => by
                subst h; exact Bool.noConfusion ((xreg_bne_self dlo).symm.trans hfreeL.2)⟩
          simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
          refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
          rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
          simp only [emitClean_cons, emitClean_nil]
          simp only [BitVec.setWidth_eq] at hra hrb
          refine armWp_cons (mulL_wp dlo s₂) fun s₃ hs₃ => ?_
          refine armWp_mono (mulH_wp dhi s₃) fun s₄ hs₄ => ?_
          subst hs₄ hs₃
          refine armMulwPost_wp isSigned hn64 dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
          · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq.symm, Reg64s.getXReg_setXReg_same,
              UInt64.toBitVec_ofBitVec, hra, hrb, BitVec.setWidth_eq]
          · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
              Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne1, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne2,
              hra, hrb, BitVec.setWidth_eq]
            cases isSigned <;> rfl
          · have hr' : r ≠ .reg dlo ∧ r ≠ .reg dhi ∧ r ∉ armScratch := by simpa using hr
            rw [get_wr_of_ne _ dhi _ r hr'.2.1, get_wr_of_ne s₂ dlo _ r hr'.1]
            exact hfr₂.1 r hr'.2.2
        · rename_i hbusyH hbusyL
          rcases Option.some.inj htail with ⟨rfl, rfl⟩
          simp only [Bool.not_eq_true, Bool.and_eq_false_iff] at hbusyH hbusyL
          simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
          refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
          rintro s₂ ⟨hra, hrb, _, hneB, hd₂, hst₂, hfr₂⟩
          simp only [emitClean_cons, emitClean_nil]
          simp only [BitVec.setWidth_eq] at hra hrb
          have hneA : .X16 ≠ ra := by
            rcases hbusyH with h1 | h1 <;> rcases hbusyL with h2 | h2
            · exact absurd ((xreg_eq_of_bne_false h2).trans (xreg_eq_of_bne_false h1).symm) hneq
            · exact fun h =>
                (xreg_ne_scratch_of_not_mem hd.2).1 ((xreg_eq_of_bne_false h1).trans h.symm)
            · exact fun h => hdlo16 ((xreg_eq_of_bne_false h2).trans h.symm)
            · exact absurd ((xreg_eq_of_bne_false h2).trans (xreg_eq_of_bne_false h1).symm) hneq
          refine armWp_cons (mulH_wp .X16 s₂) fun s₃ hs₃ => ?_
          refine armWp_cons (mulL_wp dlo s₃) fun s₄ hs₄ => ?_
          refine armWp_mono (armMovRegDir_wp .W64 dhi .X16 s₄) fun s₅ hs₅ => ?_
          subst hs₅ hs₄ hs₃
          refine armMulwPost_wp isSigned hn64 dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
          · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq.symm, Reg64s.getXReg_setXReg_same,
              UInt64.toBitVec_ofBitVec, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA,
              Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm, hra, hrb, BitVec.setWidth_eq]
          · simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
            rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
              Reg64s.getXReg_setXReg_of_ne _ _ _ _ hdlo16,
              Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, hra, hrb]
            cases isSigned <;> rfl
          · have hr' : r ≠ .reg dlo ∧ r ≠ .reg dhi ∧ r ∉ armScratch := by simpa using hr
            rw [get_wr_of_ne _ dhi _ r hr'.2.1, get_wr_of_ne _ dlo _ r hr'.1,
              get_wr_of_ne s₂ .X16 _ r (ne_of_not_mem_armScratch hr'.2.2).1]
            exact hfr₂.1 r hr'.2.2

private theorem armAndsShiftMask_wp [Host] (w : RegWidth) (rc : XReg) {vc : BitVec w.bits}
    (sx : MachineData) (hrc : (sx.regs.getXReg rc).toBitVec.setWidth w.bits = vc) :
    _root_.Program.wp [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits))]
      (fun s' => ∃ st, s' = { sx with status := st } ∧
        CondCode.EQ.interp st = decide (vc.toNat % w.bits = 0))
      (fun _ _ => False) sx := by
  have hm : (BitVec.ofInt w.bits (Int64.ofNat (w.bits - 1)).toInt) =
      BitVec.ofNat w.bits (w.bits - 1) := by
    cases w <;> decide
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, ConstExpr.interp!, armShiftMaskConst, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq] at hrc hm hk ⊢
      rw [hm, hrc]; exact hk _ ⟨_, rfl, by
        delta CondCode.interp; simpa [StatusFlags.from_result] using and_shiftMask_eq_zero vc⟩

private theorem armFunnelRes_finish {w : RegWidth} (isLeft : Bool)
    (d : XReg) (va vb vc : BitVec w.bits) {s s' : MachineData}
    (hst : CondCode.EQ.interp s'.status = decide (vc.toNat % w.bits = 0))
    (hs0 : CondCode.EQ.interp s'.status = true →
      (s'.regs.getXReg d).toBitVec.setWidth w.bits = if isLeft then va else vb)
    (hs1 : CondCode.EQ.interp s'.status = false → vc.toNat % w.bits ≠ 0 →
      (s'.regs.getXReg d).toBitVec.setWidth w.bits =
        if isLeft then (va <<< (vc.toNat % w.bits)) ||| (vb >>> (w.bits - vc.toNat % w.bits))
        else (va <<< (w.bits - vc.toNat % w.bits)) ||| (vb >>> (vc.toNat % w.bits)))
    (hz32 : w = .W32 → (s'.regs.getXReg d).toBitVec =
      ((s'.regs.getXReg d).toBitVec.setWidth 32).setWidth 64)
    (hdm : s'.dmem = s.dmem)
    (hkeep : ∀ r, r ∉ (.reg d :: armScratch) → get s' r = get s r) :
    GprHoldsZ (armMach.getGpr s' (.reg d)) w.bits
      (if isLeft then ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits
       else ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits) ∧
    armMach.mem s' = armMach.mem s ∧
    armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV := by
  have hw64 : w.bits ≤ 64 := by cases w <;> decide
  have hw_pos : 0 < w.bits := by cases w <;> decide
  have hw_or : w.bits = 32 ∨ w.bits = 64 := by cases w <;> simp [RegWidth.bits, MemWidth.bits]
  have hlow : (s'.regs.getXReg d).toBitVec.setWidth w.bits =
      if isLeft then ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits
      else ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits := by
    by_cases hc0 : vc.toNat % w.bits = 0
    · have hst' : CondCode.EQ.interp s'.status = true := hst.trans (decide_eq_true hc0)
      rw [hs0 hst', hc0]
      cases isLeft
      · exact (fshr_zero va vb).symm
      · exact (fshl_zero va vb).symm
    · have hst' : CondCode.EQ.interp s'.status = false := hst.trans (decide_eq_false hc0)
      rw [hs1 hst' hc0]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf := evalEXTR_fshr hw_or va vb (Nat.mod_lt vc.toNat hw_pos)
        rwa [beq_false_of_ne hc0] at hf
      · exact evalEXTR_fshl hw_or va vb (Nat.mod_lt vc.toNat hw_pos)
  refine ⟨⟨⟨hw64, hlow⟩, fun hw32 => ?_⟩, hdm, armFrame_nzcv hkeep⟩
  cases w with
  | W64 => cases hw32
  | W32 => dsimp only [armMach, get_reg]; rw [hz32 rfl, hlow]

private theorem armFunnelImmImm_wp [Host] (w : RegWidth)
    (isLeft : Bool) (d rc : XReg) (va vb vc : BitVec w.bits) {s s₂ : MachineData}
    (h16 : (s₂.regs.getXReg .X16).toBitVec.setWidth w.bits = va)
    (h17 : (s₂.regs.getXReg .X17).toBitVec.setWidth w.bits = vb)
    (hrc : (s₂.regs.getXReg rc).toBitVec.setWidth w.bits = vc)
    (hd : XRegOrSp.reg d ∉ armScratch) (hrcS : XRegOrSp.reg rc ∉ armScratch)
    (hdm : s₂.dmem = s.dmem) (hkeep : ∀ r, r ∉ armScratch → get s₂ r = get s r) :
    _root_.Program.wp
      (if isLeft then
        [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
         ins (.LSLV (zr .X16 w) (zr .X16 w) (zr rc w)),
         ins (.SUB_s (zr d w) (xzr w) (sh rc)),
         ins (.LSRV (zr .X17 w) (zr .X17 w) (zr d w)),
         ins (.ORR_s (zr d w) (zr .X16 w) (sh .X17)),
         ins (.CSEL (zr d w) (zr .X16 w) (zr d w) .EQ)]
       else
        [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
         ins (.LSRV (zr .X17 w) (zr .X17 w) (zr rc w)),
         ins (.SUB_s (zr d w) (xzr w) (sh rc)),
         ins (.LSLV (zr .X16 w) (zr .X16 w) (zr d w)),
         ins (.ORR_s (zr d w) (zr .X17 w) (sh .X16)),
         ins (.CSEL (zr d w) (zr .X17 w) (zr d w) .EQ)])
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) w.bits
          (if isLeft then ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits
           else ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV)
      (fun _ _ => False) s₂ := by
  have hw64 : w.bits ≤ 64 := by cases w <;> decide
  have ⟨hd16, hd17⟩ := xreg_ne_scratch_of_not_mem hd
  have ⟨hrc16, hrc17⟩ := xreg_ne_scratch_of_not_mem hrcS
  let tMain : XReg := if isLeft then .X16 else .X17
  let tComp : XReg := if isLeft then .X17 else .X16
  have hcode : (if isLeft then
        [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
         ins (.LSLV (zr .X16 w) (zr .X16 w) (zr rc w)),
         ins (.SUB_s (zr d w) (xzr w) (sh rc)),
         ins (.LSRV (zr .X17 w) (zr .X17 w) (zr d w)),
         ins (.ORR_s (zr d w) (zr .X16 w) (sh .X17)),
         ins (.CSEL (zr d w) (zr .X16 w) (zr d w) .EQ)]
       else
        [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
         ins (.LSRV (zr .X17 w) (zr .X17 w) (zr rc w)),
         ins (.SUB_s (zr d w) (xzr w) (sh rc)),
         ins (.LSLV (zr .X16 w) (zr .X16 w) (zr d w)),
         ins (.ORR_s (zr d w) (zr .X17 w) (sh .X16)),
         ins (.CSEL (zr d w) (zr .X17 w) (zr d w) .EQ)]) =
      [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
       if isLeft then ins (.LSLV (zr tMain w) (zr tMain w) (zr rc w))
       else ins (.LSRV (zr tMain w) (zr tMain w) (zr rc w)),
       ins (.SUB_s (zr d w) (xzr w) (sh rc)),
       if !isLeft then ins (.LSLV (zr tComp w) (zr tComp w) (zr d w))
       else ins (.LSRV (zr tComp w) (zr tComp w) (zr d w)),
       ins (.ORR_s (zr d w) (zr tMain w) (sh tComp)),
       ins (.CSEL (zr d w) (zr tMain w) (zr d w) .EQ)] := by
    cases isLeft <;> rfl
  rw [hcode]
  refine armWp_cons (armAndsShiftMask_wp w rc s₂ hrc) fun s₃ ⟨st, hstEq, hst⟩ => ?_
  subst hstEq
  refine armWp_cons (armShiftV_wp isLeft w tMain tMain rc _) fun s₄ hs₄ => ?_
  refine armWp_cons (armSubNegDir_wp w d rc s₄) fun s₅ hs₅ => ?_
  refine armWp_cons (armShiftV_wp (!isLeft) w tComp tComp d s₅) fun s₆ hs₆ => ?_
  refine armWp_cons (armOrrDir_wp w d tMain tComp s₆) fun s₇ hs₇ => ?_
  refine armWp_mono (armCselDir_wp w d tMain d .EQ s₇) fun s₈ hs₈ => ?_
  subst hs₈ hs₇ hs₆ hs₅ hs₄
  refine armFunnelRes_finish isLeft d va vb vc hst
    (fun heq => by
      have hc0 : vc.toNat % w.bits = 0 := decide_eq_true_eq.mp (hst.symm.trans heq)
      change st.z = true at heq
      rw [show CondCode.EQ.interp _ = st.z from rfl, heq]
      cases isLeft
      · simp [tMain, tComp, hc0, BitVec.setWidth_setWidth_of_le _ hw64,
          BitVec.ushiftRight_eq, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17, h17, hrc]
      · simp [tMain, tComp, hc0, BitVec.setWidth_setWidth_of_le _ hw64,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16, h16, hrc])
    (fun hne hc0 => by
      change st.z = false at hne
      rw [show CondCode.EQ.interp _ = st.z from rfl, hne]
      cases isLeft
      · simp only [tMain, tComp, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ x16_ne_x17,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ x16_ne_x17.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrc17.symm,
          h16, h17, hrc, neg_mod_eq vc hc0, BitVec.or_comm]
      · simp only [tMain, tComp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ x16_ne_x17,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ x16_ne_x17.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrc16.symm,
          h16, h17, hrc, neg_mod_eq vc hc0])
    (fun hw => by subst hw; simp [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq])
    hdm fun r hr => ?_
  have hr' : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  have ⟨hr16, hr17⟩ := ne_of_not_mem_armScratch hr'.2
  have hrm : r ≠ .reg tMain := by cases isLeft <;> simp [tMain, hr16, hr17]
  have hrc' : r ≠ .reg tComp := by cases isLeft <;> simp [tComp, hr16, hr17]
  rw [get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ tComp _ r hrc',
    get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ tMain _ r hrm]
  exact hkeep r hr'.2

private theorem armFunnelSubFirst_wp [Host] (w : RegWidth)
    (isLeft : Bool) (d ra rb rc tNeg tMain tOr : XReg)
    (va vb vc : BitVec w.bits) {s s₂ : MachineData}
    (hra : (s₂.regs.getXReg ra).toBitVec.setWidth w.bits = va)
    (hrb : (s₂.regs.getXReg rb).toBitVec.setWidth w.bits = vb)
    (hrc : (s₂.regs.getXReg rc).toBitVec.setWidth w.bits = vc)
    (htNeg : tNeg = .X16 ∨ tNeg = .X17)
    (htMain : tMain = .X16 ∨ tMain = .X17)
    (htOr : tOr = .X16 ∨ tOr = .X17)
    (htMainNeOr : tMain ≠ tOr)
    (hnegA : tNeg ≠ ra) (hnegB : tNeg ≠ rb)
    (horSrc : if isLeft then tOr ≠ ra else tOr ≠ rb)
    (hrcS : XRegOrSp.reg rc ∉ armScratch)
    (hdm : s₂.dmem = s.dmem) (hkeep : ∀ r, r ∉ armScratch → get s₂ r = get s r) :
    _root_.Program.wp
      [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
       ins (.SUB_s (zr tNeg w) (xzr w) (sh rc)),
       if isLeft then ins (.LSRV (zr tOr w) (zr rb w) (zr tNeg w))
       else ins (.LSLV (zr tOr w) (zr ra w) (zr tNeg w)),
       if isLeft then ins (.LSLV (zr tMain w) (zr ra w) (zr rc w))
       else ins (.LSRV (zr tMain w) (zr rb w) (zr rc w)),
       ins (.ORR_s (zr tOr w) (zr tMain w) (sh tOr)),
       ins (.CSEL (zr d w) (zr tMain w) (zr tOr w) .EQ)]
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) w.bits
          (if isLeft then ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits
           else ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV)
      (fun _ _ => False) s₂ := by
  have hw64 : w.bits ≤ 64 := by cases w <;> decide
  have ⟨hrc16, hrc17⟩ := xreg_ne_scratch_of_not_mem hrcS
  have hnegRc : tNeg ≠ rc := by rcases htNeg with rfl | rfl; exact hrc16.symm; exact hrc17.symm
  have horRc : tOr ≠ rc := by rcases htOr with rfl | rfl; exact hrc16.symm; exact hrc17.symm
  have h3 :
      (if isLeft then ins (.LSRV (zr tOr w) (zr rb w) (zr tNeg w))
       else ins (.LSLV (zr tOr w) (zr ra w) (zr tNeg w))) =
      (if !isLeft then ins (.LSLV (zr tOr w) (zr (if isLeft then rb else ra) w) (zr tNeg w))
       else ins (.LSRV (zr tOr w) (zr (if isLeft then rb else ra) w) (zr tNeg w))) := by
    cases isLeft <;> rfl
  have h4 :
      (if isLeft then ins (.LSLV (zr tMain w) (zr ra w) (zr rc w))
       else ins (.LSRV (zr tMain w) (zr rb w) (zr rc w))) =
      (if isLeft then ins (.LSLV (zr tMain w) (zr (if isLeft then ra else rb) w) (zr rc w))
       else ins (.LSRV (zr tMain w) (zr (if isLeft then ra else rb) w) (zr rc w))) := by
    cases isLeft <;> rfl
  rw [h3, h4]
  refine armWp_cons (armAndsShiftMask_wp w rc s₂ hrc) fun s₃ ⟨st, hstEq, hst⟩ => ?_
  subst hstEq
  refine armWp_cons (armSubNegDir_wp w tNeg rc _) fun s₄ hs₄ => ?_
  refine armWp_cons (armShiftV_wp (!isLeft) w tOr (if isLeft then rb else ra) tNeg s₄)
    fun s₅ hs₅ => ?_
  refine armWp_cons (armShiftV_wp isLeft w tMain (if isLeft then ra else rb) rc s₅)
    fun s₆ hs₆ => ?_
  refine armWp_cons (armOrrDir_wp w tOr tMain tOr s₆) fun s₇ hs₇ => ?_
  refine armWp_mono (armCselDir_wp w d tMain tOr .EQ s₇) fun s₈ hs₈ => ?_
  subst hs₈ hs₇ hs₆ hs₅ hs₄
  refine armFunnelRes_finish isLeft d va vb vc hst
    (fun heq => by
      have hc0 : vc.toNat % w.bits = 0 := decide_eq_true_eq.mp (hst.symm.trans heq)
      change st.z = true at heq
      rw [show CondCode.EQ.interp _ = st.z from rfl, heq]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at horSrc
      · simp [hc0, BitVec.setWidth_setWidth_of_le _ hw64, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ htMainNeOr.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horSrc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegB,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horRc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegRc, hrb, hrc]
      · simp [hc0, BitVec.setWidth_setWidth_of_le _ hw64,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ htMainNeOr.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horSrc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegA,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horRc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegRc, hra, hrc])
    (fun hne hc0 => by
      change st.z = false at hne
      rw [show CondCode.EQ.interp _ = st.z from rfl, hne]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at horSrc
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ htMainNeOr,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horSrc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegA,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegB,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegRc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horRc,
          hra, hrb, hrc, neg_mod_eq vc hc0, BitVec.or_comm]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ htMainNeOr,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horSrc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegA,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegB,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegRc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horRc,
          hra, hrb, hrc, neg_mod_eq vc hc0])
    (fun hw => by subst hw; simp [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq])
    hdm fun r hr => ?_
  have hr' : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  have ⟨hr16, hr17⟩ := ne_of_not_mem_armScratch hr'.2
  have hrn : r ≠ .reg tNeg := by rcases htNeg with rfl | rfl <;> assumption
  have hrm : r ≠ .reg tMain := by rcases htMain with rfl | rfl <;> assumption
  have hro : r ≠ .reg tOr := by rcases htOr with rfl | rfl <;> assumption
  rw [get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ tOr _ r hro, get_wr_of_ne _ tMain _ r hrm,
    get_wr_of_ne _ tOr _ r hro, get_wr_of_ne _ tNeg _ r hrn]
  exact hkeep r hr'.2

private theorem armFunnelOp_wp [Host] (isLeft : Bool) {n : Nat}
    (pa pb pc : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb vc : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armFunnelOpIns isLeft n pa pb pc d = some (c, clob))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ pc.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpc : armMach.PArgHolds s (.bits n) pc vc) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n
        (if isLeft then ((va ++ vb) <<< (vc.toNat % n)).extractLsb' n n
         else ((va ++ vb) >>> (vc.toNat % n)).extractLsb' 0 n) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  delta armFunnelOpIns at hc
  by_cases hok : (!(n == 32 || n == 64)) = true
  · rw [ite_eq_left hok] at hc; cases hc
  · rw [ite_eq_right hok] at hc
    have hn' : n = 32 ∨ n = 64 := by cases h32 : (n == 32) <;> cases h64 : (n == 64) <;> simp_all
    have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
    have hn_pos : 0 < n := by rcases hn' with rfl | rfl <;> decide
    simp only [bind, Option.bind_eq_some_iff] at hc
    rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, htail⟩
    cases pc with
    | vec vr => exact vr.elim
    | imm cc =>
      simp only [Machine.PArgHolds] at hpc; subst hpc
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
        have hklt : cc.toNat % n < n := Nat.mod_lt _ hn_pos
        rcases hn' with rfl | rfl
        · refine armWrDst_after_scratch hn64 d
            (armDirFallsTo_wp
              (Q := fun s' => s' = wr s₂ d
                ((((va ++ vb) >>> (cc.toNat % 32)).extractLsb' 0 32).setWidth 64))
              fun {_} p next jmp Q hk => by
                rw [show armWidthOf 32 = .W32 from rfl]; simp only [t_step_simp]
                dsimp only [RegWidth.bits, MemWidth.bits]
                rw [Nat.mod_eq_of_lt hklt, hra, hrb, evalEXTR_fshr (Or.inl rfl) va vb hklt]
                exact hk _ rfl) hd₂ hfr₂
            (by simp) (fun _ => rfl)
        · refine armWrDst_after_scratch hn64 d
            (armDirFallsTo_wp
              (Q := fun s' => s' = wr s₂ d (((va ++ vb) >>> (cc.toNat % 64)).extractLsb' 0 64))
              fun {_} p next jmp Q hk => by
                rw [show armWidthOf 64 = .W64 from rfl]; simp only [t_step_simp]
                dsimp only [RegWidth.bits, MemWidth.bits]
                simp only [BitVec.setWidth_eq] at hra hrb ⊢
                rw [Nat.mod_eq_of_lt hklt, hra, hrb, evalEXTR_fshr (Or.inr rfl) va vb hklt]
                exact hk _ rfl) hd₂ hfr₂
            (by simp) (fun h => by cases h)
      · simp only [↓reduceIte] at htail
        split at htail
        · rename_i hk0; simp only [beq_iff_eq] at hk0
          rcases Option.some.inj htail with ⟨rfl, rfl⟩
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          refine armWp_append (armArgIn_wp hn64 ha hpa) ?_
          rintro s₁ ⟨hra, hd₁, _, hfr₁⟩
          have hfr₁' : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
            hfr₁.weaken
              (fun x hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                subst hr; exact x16_mem_scratch)
              (fun v => v.elim) rfl
          refine armWrDst_after_scratch hn64 d (armMovRegDir_wp (armWidthOf n) d ra s₁)
            hd₁ hfr₁' ?_ ?_
          · rw [hk0, fshl_zero, BitVec.setWidth_setWidth_of_le _ hn64]
            rcases hn' with rfl | rfl
            · exact hra
            · simp only [armWidthOf, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hra ⊢
              exact hra
          · intro hn32; subst hn32
            rw [hk0, fshl_zero]; simpa [armWidthOf] using congrArg (BitVec.setWidth 64) hra
        · rename_i hkn0; simp only [beq_iff_eq] at hkn0
          rcases Option.some.inj htail with ⟨rfl, rfl⟩
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
          rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
          have hklt : cc.toNat % n < n := Nat.mod_lt _ hn_pos
          have hnk : n - cc.toNat % n < n := by omega
          have hne0 : n - cc.toNat % n ≠ 0 := by omega
          have hsub : n - (n - cc.toNat % n) = cc.toNat % n := by omega
          rcases hn' with rfl | rfl
          · refine armWrDst_after_scratch hn64 d
              (armDirFallsTo_wp
                (Q := fun s' => s' = wr s₂ d
                  ((((va ++ vb) <<< (cc.toNat % 32)).extractLsb' 32 32).setWidth 64))
                fun {_} p next jmp Q hk => by
                  rw [show armWidthOf 32 = .W32 from rfl]; simp only [t_step_simp]
                  dsimp only [RegWidth.bits, MemWidth.bits]
                  rw [Nat.mod_eq_of_lt hnk, beq_false_of_ne hne0,
                    ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
                    hsub, hra, hrb, evalEXTR_fshl (Or.inl rfl) va vb hklt]; exact hk _ rfl) hd₂ hfr₂
              (by simp) (fun _ => rfl)
          · refine armWrDst_after_scratch hn64 d
              (armDirFallsTo_wp
                (Q := fun s' => s' = wr s₂ d (((va ++ vb) <<< (cc.toNat % 64)).extractLsb' 64 64))
                fun {_} p next jmp Q hk => by
                  rw [show armWidthOf 64 = .W64 from rfl]; simp only [t_step_simp]
                  dsimp only [RegWidth.bits, MemWidth.bits]
                  simp only [BitVec.setWidth_eq] at hra hrb ⊢
                  rw [Nat.mod_eq_of_lt hnk, beq_false_of_ne hne0,
                    ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
                    hsub, hra, hrb, evalEXTR_fshl (Or.inr rfl) va vb hklt]; exact hk _ rfl) hd₂ hfr₂
              (by simp) (fun h => by cases h)
    | gpr r => cases r with | SP => simp at htail | reg rc =>
      rcases Option.some.inj htail with ⟨rfl, rfl⟩
      have hrcS : XRegOrSp.reg rc ∉ armScratch := hgc (.reg rc) List.mem_cons_self
      have hrc0 : (s.regs.getXReg rc).toBitVec.setWidth n = vc := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hpc.2
      simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, hneA, _, hd₂, _, hfr₂⟩
      have hrc₂ : (s₂.regs.getXReg rc).toBitVec.setWidth n = vc := by
        have h := hfr₂.1 (.reg rc) hrcS
        simpa [get_reg] using (congrArg (BitVec.setWidth n) h).trans hrc0
      have hkeep₂ : ∀ r, r ∉ armScratch → get s₂ r = get s r := fun r hr => hfr₂.1 r hr
      cases pa with
      | vec vr => exact vr.elim
      | imm _ => cases pb with
        | vec vr => exact vr.elim
        | imm _ =>
          simp only [armArgInIns, armArgInScr] at ha hb
          rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
          simp only [emitClean_ite, emitClean_cons, emitClean_nil]
          rcases hn' with rfl | rfl <;>
            exact armFunnelImmImm_wp _ isLeft d rc va vb vc hra hrb hrc₂ hd hrcS hd₂ hkeep₂
        | gpr rb' => cases rb' with | SP => simp [armArgInIns, armArgInScr] at hb | reg x =>
          simp only [armArgInIns, armArgInScr] at hb
          rcases hb with ⟨rfl, rfl⟩
          simp only [emitClean_ite, emitClean_cons, emitClean_nil]
          have hx17 := (xreg_ne_scratch_of_not_mem (hgb (.reg x) List.mem_cons_self)).2
          rcases hn' with rfl | rfl <;>
            · have hsf := armFunnelSubFirst_wp _ isLeft d ra x rc .X17 .X16 .X17 va vb vc
                hra hrb hrc₂ (.inr rfl) (.inl rfl) (.inr rfl) x16_ne_x17 hneA.symm hx17.symm
                (by cases isLeft; exact hx17.symm; exact hneA.symm) hrcS hd₂ hkeep₂
              cases isLeft <;> exact hsf
      | gpr ra' => cases ra' with
      | SP => simp [armArgInIns, armArgInScr] at ha
      | reg xa => cases pb with
        | vec vr => exact vr.elim
        | imm _ =>
          simp only [armArgInIns, armArgInScr] at ha hb
          rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
          simp only [emitClean_ite, emitClean_cons, emitClean_nil]
          have ⟨hxa16, hxa17⟩ := xreg_ne_scratch_of_not_mem (hga (.reg xa) List.mem_cons_self)
          let tMain : XReg := if isLeft then .X16 else .X17
          let tOr : XReg := if isLeft then .X17 else .X16
          have htMain : tMain = .X16 ∨ tMain = .X17 := by
            cases isLeft; exact .inr rfl; exact .inl rfl
          have htOr : tOr = .X16 ∨ tOr = .X17 := by
            cases isLeft; exact .inl rfl; exact .inr rfl
          have hneMO : tMain ≠ tOr := by
            cases isLeft; exact x16_ne_x17.symm; exact x16_ne_x17
          rcases hn' with rfl | rfl <;>
            · have hsf := armFunnelSubFirst_wp _ isLeft d xa .X17 rc .X16 tMain tOr va vb vc
                hra hrb hrc₂ (.inl rfl) htMain htOr hneMO hxa16.symm x16_ne_x17
                (by cases isLeft; exact x16_ne_x17; exact hxa17.symm) hrcS hd₂ hkeep₂
              cases isLeft <;> exact hsf
        | gpr rb' => cases rb' with | SP => simp [armArgInIns, armArgInScr] at hb | reg xb =>
          simp only [armArgInIns, armArgInScr] at hb
          rcases hb with ⟨rfl, rfl⟩
          simp only [emitClean_ite, emitClean_cons, emitClean_nil]
          have hxb17 := (xreg_ne_scratch_of_not_mem (hgb (.reg xb) List.mem_cons_self)).2
          rcases hn' with rfl | rfl <;>
            · have hsf := armFunnelSubFirst_wp _ isLeft d ra xb rc .X17 .X16 .X17 va vb vc
                hra hrb hrc₂ (.inr rfl) (.inl rfl) (.inr rfl) x16_ne_x17 hneA.symm hxb17.symm
                (by cases isLeft; exact hxb17.symm; exact hneA.symm) hrcS hd₂ hkeep₂
              cases isLeft <;> exact hsf

/-! ## 2. Top-level `armOp_spec` and `armGprSpec` -/

private theorem mem_tupArgGprs_head {t : Ty} {ts : List Ty} {r : Reg}
    {pa : PArg Reg Empty ArmCond t} {xs : Tup (PArg Reg Empty ArmCond) ts}
    (hr : r ∈ pa.gprs) : r ∈ tupArgGprs (ts := t :: ts) (pa, xs) := by
  cases pa with
  | gpr _ => exact List.mem_append_left _ hr
  | vec v => exact v.elim
  | imm _ | flag _ => cases hr

private theorem mem_tupArgGprs_tail {t : Ty} {ts : List Ty} {r : Reg}
    {pa : PArg Reg Empty ArmCond t} {xs : Tup (PArg Reg Empty ArmCond) ts}
    (hr : r ∈ tupArgGprs xs) : r ∈ tupArgGprs (ts := t :: ts) (pa, xs) := by
  cases pa with
  | gpr _ => simp [tupArgGprs] at hr ⊢; exact Or.inr hr
  | vec v => exact v.elim
  | imm _ | flag _ => simp [tupArgGprs] at hr ⊢; exact hr

private theorem arg2_gprs {t u : Ty} {pa : PArg Reg Empty ArmCond t} {pb : PArg Reg Empty ArmCond u}
    (h : ∀ r ∈ tupArgGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [t, u]) (pa, pb, ()),
      r ∉ armScratch) :
    (∀ r ∈ pa.gprs, r ∉ armScratch) ∧ (∀ r ∈ pb.gprs, r ∉ armScratch) :=
  ⟨fun _ hr => h _ (mem_tupArgGprs_head (ts := [u]) hr),
   fun _ hr => h _ (mem_tupArgGprs_tail (ts := [u]) (mem_tupArgGprs_head (ts := []) hr))⟩

private theorem arg3_gprs {t u v : Ty}
    {pa : PArg Reg Empty ArmCond t} {pb : PArg Reg Empty ArmCond u} {pc : PArg Reg Empty ArmCond v}
    (h : ∀ r ∈ tupArgGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [t, u, v])
      (pa, pb, pc, ()), r ∉ armScratch) :
    (∀ r ∈ pa.gprs, r ∉ armScratch) ∧ (∀ r ∈ pb.gprs, r ∉ armScratch) ∧
      (∀ r ∈ pc.gprs, r ∉ armScratch) :=
  ⟨fun _ hr => h _ (mem_tupArgGprs_head (ts := [u, v]) hr),
   fun _ hr => h _ (mem_tupArgGprs_tail (ts := [u, v]) (mem_tupArgGprs_head (ts := [v]) hr)),
   fun _ hr => h _ (mem_tupArgGprs_tail (ts := [u, v])
     (mem_tupArgGprs_tail (ts := [v]) (mem_tupArgGprs_head (ts := []) hr)))⟩

private theorem dst1_gpr {t : Ty} {d : XReg}
    (h : ∀ r ∈ tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [t]) ((.gpr (.reg d)), ()),
      r ∉ armScratch) :
    XRegOrSp.reg d ∉ armScratch :=
  h (.reg d) (by simp [tupDstGprs])

private theorem armOp_bool_fallsTo {h : Host} {k : Nat} {sig : List Ty}
    {code : OpCode sig [.bool]} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {vs : Tup Val sig} {P : Tup Val [.bool] → Prop} {s : MachineData} {post : MachineState → Prop}
    {r : XReg} {c : List Instr} {clob : FlagMask}
    (hc : armBoolOpIns code pas r = some (c, clob))
    (hdsts : ∀ x ∈ tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bool])
      (.gpr (.reg r), ()), x ∉ armScratch)
    (hargs : ∀ x ∈ tupArgGprs pas, x ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k (emitClean c)
      (tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bool]) (.gpr (.reg r), ()) ++
        armScratch)
      [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') (.gpr (.reg r), ()) rvs) ∧
        armMach.mem s' = armMach.mem s) post :=
  armFallsTo_of_wp
    (armWp_mono (armBoolOp_wp code pas r hc (dst1_gpr hdsts) hargs hrel hwp)
      fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)

private theorem armOp_fallsTo_bits {h : Host} {k n : Nat} {d : XReg} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {val : BitVec n} {P : Tup Val [.bits n] → Prop}
    {post : MachineState → Prop}
    (hwp : @Program.wp h c (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n val ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s)
    (hP : P (val, ())) :
    armMach.FallsTo armCondReads h k c
      (tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bits n]) (.gpr (.reg d), ()) ++
        armScratch)
      [] clob s (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') (.gpr (.reg d), ()) rvs) ∧
      armMach.mem s' = armMach.mem s) post :=
  armFallsTo_of_wp (armWp_mono hwp fun _ ⟨hg, hm, hfr⟩ =>
    ⟨⟨⟨(val, ()), hP, .cons hg.holds .nil⟩, hm⟩, by simpa [tupDstGprs] using hfr⟩)

private theorem armOp_zero32_fallsTo {h : Host} {k : Nat} {d : XReg} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {val : BitVec 32} {P : Tup Val [.bits 32] → Prop}
    {post : MachineState → Prop}
    (hwp : @Program.wp h c (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) 32 val ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s)
    (hP : P (val, ())) :
    armMach.FallsTo armCondReads h k c (.reg d :: armScratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ armMach.getGpr s' (.reg d) = rv.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armFallsTo_of_wp (armWp_mono hwp fun _ ⟨hg, hm, hfr⟩ =>
    ⟨⟨⟨val, hP, hg.zero32⟩, hm⟩, hfr⟩)

public theorem armOp_spec {h : Host} {k : Nat} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armOp code pas dsts vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  cases code with
  | copy t | declassify t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    · (delta armOpIns at hc; try dsimp only at hc); exact armOp_bool_fallsTo hc hdsts hargs hrel hwp
    · rename_i n
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      delta armOpIns at hc; dsimp only at hc
      by_cases hn : [8, 16, 32, 64].contains n = true
      · rw [ite_eq_left hn] at hc
        simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
        exact armOp_fallsTo_bits (armCopyBits_wp hn _ hc (trel1_inv hrel)) hwp
      · rw [ite_eq_right hn] at hc; cases hc
  | «and» t | «or» t | xor t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    · (delta armOpIns at hc; try dsimp only at hc); exact armOp_bool_fallsTo hc hdsts hargs hrel hwp
    · (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      first
      | exact armOp_fallsTo_bits (armWp_mono (armBinOpFlags_wp _ pa pb _ vh hc hga hgb hpa hpb)
          fun _ ⟨hg, hm, hfr, _⟩ => ⟨hg, hm, hfr⟩) hwp
      | exact armOp_fallsTo_bits (armBinOp_wp _ pa pb _ hc hga hgb hpa hpb) hwp
  | add t | sub t | mul t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    (delta armOpIns at hc; try dsimp only at hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    first
    | exact armOp_fallsTo_bits (armWp_mono (armBinOpFlags_wp _ pa pb _ vh hc hga hgb hpa hpb)
        fun _ ⟨hg, hm, hfr, _⟩ => ⟨hg, hm, hfr⟩) hwp
    | exact armOp_fallsTo_bits (armBinOp_wp _ pa pb _ hc hga hgb hpa hpb) hwp
  | «not» t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    · (delta armOpIns at hc; try dsimp only at hc); exact armOp_bool_fallsTo hc hdsts hargs hrel hwp
    · rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact armOp_fallsTo_bits (armNotOp_wp pa _ hc (trel1_inv hrel)) hwp
  | bitcast t u htu =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try cases u
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rename_i m n; have hmn : m = n := htu; subst hmn
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    delta armOpIns at hc; dsimp only at hc
    by_cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains m) = true
    · rw [ite_eq_left hok] at hc
      simp only [Bool.and_self, List.contains_eq_mem, decide_eq_true_eq] at hok
      exact armOp_fallsTo_bits (armCopyBits_wp hok _ hc (trel1_inv hrel))
        (by dsimp only [OpCode.wp, toBits, ofBits] at hwp; simpa using hwp)
    · rw [ite_eq_right hok] at hc; cases hc
  | zext m n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (delta armOpIns at hc; cases hc)
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    delta armOpIns at hc; dsimp only at hc
    have hmn : m ≤ n := by
      delta armZextOpIns at hc
      by_cases hok : (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n &&
          Nat.ble m n)) = true
      · rw [ite_eq_left hok] at hc; cases hc
      · replace hok := not_not_eq_true hok
        simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
    exact armOp_fallsTo_bits (armZextOp_wp pa _ hc (trel1_inv hrel) hmn) hwp
  | sext m n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (delta armOpIns at hc; cases hc)
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    delta armOpIns at hc; dsimp only at hc
    have hmn : m ≤ n := by
      delta armSextOpIns at hc
      by_cases hok : (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n &&
          Nat.ble m n)) = true
      · rw [ite_eq_left hok] at hc; cases hc
      · replace hok := not_not_eq_true hok
        simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
    exact armOp_fallsTo_bits (armSextOp_wp pa _ hc (trel1_inv hrel) hmn) hwp
  | trunc m n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (delta armOpIns at hc; cases hc)
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    delta armOpIns at hc; dsimp only at hc
    have hnm : n ≤ m := by
      delta armTruncOpIns at hc
      by_cases hok : (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n &&
          Nat.ble n m)) = true
      · rw [ite_eq_left hok] at hc; cases hc
      · replace hok := not_not_eq_true hok
        simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
    exact armOp_fallsTo_bits (armTruncOp_wp pa _ hc (trel1_inv hrel) hnm) hwp
  | ofBool n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
    exact armOp_fallsTo_bits (armOfBoolOp_wp pa _ hc (trel1_inv hrel)) hwp
  | shl t | lshr t | ashr t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    (delta armOpIns at hc; try dsimp only at hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armOp_fallsTo_bits (armShiftOp_wp _ pa pb _ hc hga hgb hpa hpb) hwp
  | neg t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    exact armOp_fallsTo_bits (armNegOp_wp pa _ hc (trel1_inv hrel)) hwp
  | rotl t | rotr t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    (delta armOpIns at hc; try dsimp only at hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armOp_fallsTo_bits (armRotOp_wp _ pa pb _ hc hga hgb hpa hpb) hwp
  | udiv n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    have hdiv := armDivRemOp_wp .udiv pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb
    simp only [armDivEval, beq_false_of_ne hwp.1, Bool.false_eq_true, ↓reduceIte] at hdiv
    exact armOp_fallsTo_bits hdiv hwp.2
  | udiv0 n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    have hdiv := armDivRemOp_wp .udiv pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb
    have heq : armDivEval .udiv va vb = if vb = 0 then 0 else va / vb := by
      by_cases h : vb = 0 <;> simp [armDivEval, h]
    exact armOp_fallsTo_bits (heq ▸ hdiv) hwp
  | sdiv n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    have hb0 : vb ≠ 0 := by
      dsimp only [OpCode.wp, sdivDefined] at hwp
      simp only [Bool.and_eq_true, bne_iff_ne] at hwp; exact hwp.1.1
    have hdiv := armDivRemOp_wp .sdiv pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb
    simp only [armDivEval, beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte] at hdiv
    exact armOp_fallsTo_bits hdiv hwp.2
  | sdiv0 n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    have hdiv := armDivRemOp_wp .sdiv pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb
    have heq : armDivEval .sdiv va vb = if vb = 0 then 0 else va.sdiv vb := by
      by_cases h : vb = 0 <;> simp [armDivEval, h]
    exact armOp_fallsTo_bits (heq ▸ hdiv) hwp
  | urem n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armOp_fallsTo_bits
      (armDivRemOp_wp .urem pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb) hwp.2
  | urem0 n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armOp_fallsTo_bits
      (armDivRemOp_wp .urem pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb) hwp
  | srem n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armOp_fallsTo_bits
      (armDivRemOp_wp .srem pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb) hwp.2
  | srem0 n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armOp_fallsTo_bits
      (armDivRemOp_wp .srem pa pb _ hc (dst1_gpr hdsts) hga hgb hpa hpb) hwp
  | bswap t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rename_i m
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    delta armOpIns at hc; dsimp only at hc
    by_cases hok : (![16, 32, 64].contains m) = true
    · rw [ite_eq_left hok] at hc; cases hc
    · rw [ite_eq_right hok] at hc
      have hm : m = 16 ∨ m = 32 ∨ m = 64 := by cases h : ([16, 32, 64].contains m) <;> simp_all
      rcases hm with rfl | rfl | rfl <;>
        exact armOp_fallsTo_bits (armBswap_wp pa _ hc (trel1_inv hrel)) hwp
  | clz n | cls n | rbit n | ctz n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; (delta armOpIns at hc; try dsimp only at hc)
    refine armOp_fallsTo_bits ?_ hwp
    first
    | exact armBitOp_wp .clz pa _ hc (trel1_inv hrel)
    | exact armBitOp_wp .cls pa _ hc (trel1_inv hrel)
    | exact armBitOp_wp .rbit pa _ hc (trel1_inv hrel)
    | exact armBitOp_wp .ctz pa _ hc (trel1_inv hrel)
  | cmp o t m hm =>
    subst hm; cases t <;> try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    exact armFallsTo_of_wp (armWp_mono (armCmpOp_wp o pa pb dst hc hga hgb hdsts hpa hpb)
      fun _ ⟨hdst, _, hdm, hfr⟩ => ⟨⟨⟨(o.evalBits va vb, ()), hwp, .cons hdst .nil⟩, hdm⟩, hfr⟩)
  | select t =>
    rcases dsts with ⟨⟨r | _⟩ | _ | vr, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
    have ⟨hpc, hpa, hpb⟩ := trel3_inv hrel; have ⟨hgc, hga, hgb⟩ := arg3_gprs hargs
    exact armOp_fallsTo_bits (armSelectOp_wp pc pa pb _ hc hga hgb hgc hpc hpa hpb) hwp
  | addc n =>
    rcases pas with ⟨pa, pb, cin, ⟨⟩⟩; rcases vs with ⟨va, vb, vcin, ⟨⟩⟩
    rcases dsts with ⟨⟨r | _⟩ | _ | ⟨⟩, cout, ⟨⟩⟩ <;>
      try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    have ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; have ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
    exact armFallsTo_of_wp (armWp_mono (armAddcOp_wp pa pb cin _ cout vh hc hga hgb hgc hpa hpb hpc)
      fun _ ⟨⟨rvs, hr, htr⟩, hdm, hfr⟩ => ⟨⟨⟨rvs, hr ▸ hwp, htr⟩, hdm⟩, hfr⟩)
  | subb n =>
    rcases pas with ⟨pa, pb, bin, ⟨⟩⟩; rcases vs with ⟨va, vb, vbin, ⟨⟩⟩
    rcases dsts with ⟨⟨r | _⟩ | _ | ⟨⟩, bout, ⟨⟩⟩ <;>
      try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    have ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; have ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
    exact armFallsTo_of_wp (armWp_mono (armSubbOp_wp pa pb bin _ bout vh hc hga hgb hgc hpa hpb hpc)
      fun _ ⟨⟨rvs, hr, htr⟩, hdm, hfr⟩ => ⟨⟨⟨rvs, hr ▸ hwp, htr⟩, hdm⟩, hfr⟩)
  | umulw n | smulw n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    rcases dsts with ⟨⟨dlo | _⟩ | _ | ⟨⟩, d1, ⟨⟩⟩ <;>
      try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    rcases d1 with ⟨dhi | _⟩ | _ | ⟨⟩ <;>
      try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    (delta armOpIns at hc; try dsimp only at hc)
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
    have hd : XRegOrSp.reg dlo ∉ armScratch ∧ XRegOrSp.reg dhi ∉ armScratch :=
      ⟨hdsts (.reg dlo) (by simp [tupDstGprs]), hdsts (.reg dhi) (by simp [tupDstGprs])⟩
    have hmul := armMulwOp_wp _ pa pb dlo dhi hc hga hgb hd hpa hpb
    first | simp only [Bool.false_eq_true, ↓reduceIte] at hmul | simp only [↓reduceIte] at hmul
    exact armFallsTo_of_wp (armWp_mono hmul
      fun _ ⟨⟨rvs, hr, htr⟩, hdm, hfr⟩ => ⟨⟨⟨rvs, hr ▸ hwp, htr⟩, hdm⟩, hfr⟩)
  | fshl n | fshr n =>
    rcases dsts with ⟨⟨r | _⟩ | _ | ⟨⟩, ⟨⟩⟩ <;>
      try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
    (delta armOpIns at hc; try dsimp only at hc)
    rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
    have ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; have ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
    have hf := armFunnelOp_wp _ pa pb pc _ hc (dst1_gpr hdsts) hga hgb hgc hpa hpb hpc
    first | simp only [↓reduceIte] at hf | simp only [Bool.false_eq_true, ↓reduceIte] at hf
    exact armOp_fallsTo_bits hf hwp
  | prefetch hint =>
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨⟩
    (delta armOpIns at hc; try dsimp only at hc)
    rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca, ra⟩, harg, hsome⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    rcases hsome with ⟨rfl, rfl⟩
    refine armFallsTo_of_wp ?_
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armArgIn_wp (by decide) harg (trel1_inv hrel)) ?_
    rintro s1 ⟨_, hm1, _, hfr1⟩
    refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp, Kraken.Effects.All]
    refine Or.inl ⟨trivial, ⟨⟨(), hwp, .nil⟩, hm1⟩, ?_⟩
    exact hfr1.weaken (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      simp [tupDstGprs, armScratch]) (fun _ hf => hf) (by simp)
  | ternlog _ _ | popcnt _ | blend _ _ _ | mkpair _ _ | unpair _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
  | extractLane _ _ _ | perm128 _ _ | permd _ _
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _
  | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
    (delta armOpIns at hc; try dsimp only at hc); cases hc

private theorem armOp_zero32 {h : Host} {k : Nat} {sig : List Ty} {code : OpCode sig [.bits 32]}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) [.bits 32]}
    {rd : Reg} {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val [.bits 32] → Prop} {s : MachineData} {post : MachineState → Prop}
    (_hz : armGpr.zeroUpper32Op code pas dsts = true)
    (hc_in : armGpr.op code pas dsts vh = some (c, clob))
    (hdst : dsts = (.gpr rd, ()))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hrd : rd ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => (∃ rv : BitVec 32, P (rv, ()) ∧ armMach.getGpr s' rd = rv.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  subst hdst
  cases rd with
  | SP => cases _hz
  | reg d =>
    obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
    have _ := hrd
    cases code with
    | copy _ | declassify _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      exact armOp_zero32_fallsTo (armCopyBits_wp (by decide) d hc (trel1_inv hrel)) hwp
    | bitcast t u htu =>
      cases t <;> try ((delta armOpIns at hc; try dsimp only at hc); cases hc)
      rename_i m
      have hm : m = 32 := htu
      subst hm
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      exact armOp_zero32_fallsTo (armCopyBits_wp (by decide) d hc (trel1_inv hrel))
        (by dsimp only [OpCode.wp, toBits, ofBits] at hwp; simpa using hwp)
    | zext m _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      delta armOpIns at hc; dsimp only at hc
      have hmn : m ≤ 32 := by
        delta armZextOpIns at hc
        by_cases hok : (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains 32 &&
            Nat.ble m 32)) = true
        · rw [ite_eq_left hok] at hc; cases hc
        · replace hok := not_not_eq_true hok
          simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
      exact armOp_zero32_fallsTo (armZextOp_wp pa d hc (trel1_inv hrel) hmn) hwp
    | sext m _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      delta armOpIns at hc; dsimp only at hc
      have hmn : m ≤ 32 := by
        delta armSextOpIns at hc
        by_cases hok : (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains 32 &&
            Nat.ble m 32)) = true
        · rw [ite_eq_left hok] at hc; cases hc
        · replace hok := not_not_eq_true hok
          simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
      exact armOp_zero32_fallsTo (armSextOp_wp pa d hc (trel1_inv hrel) hmn) hwp
    | trunc m _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      delta armOpIns at hc; dsimp only at hc
      have hnm : 32 ≤ m := by
        delta armTruncOpIns at hc
        by_cases hok : (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains 32 &&
            Nat.ble 32 m)) = true
        · rw [ite_eq_left hok] at hc; cases hc
        · replace hok := not_not_eq_true hok
          simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
      exact armOp_zero32_fallsTo (armTruncOp_wp pa d hc (trel1_inv hrel) hnm) hwp
    | ofBool _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      exact armOp_zero32_fallsTo (armOfBoolOp_wp pa d hc (trel1_inv hrel)) hwp
    | «and» _ | «or» _ | xor _ | add _ | sub _ | mul _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      first
      | exact armOp_zero32_fallsTo (armWp_mono (armBinOpFlags_wp _ pa pb d vh hc hga hgb hpa hpb)
          fun _ ⟨hg, hm, hfr, _⟩ => ⟨hg, hm, hfr⟩) hwp
      | exact armOp_zero32_fallsTo (armBinOp_wp _ pa pb d hc hga hgb hpa hpb) hwp
    | «not» _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      exact armOp_zero32_fallsTo (armNotOp_wp pa d hc (trel1_inv hrel)) hwp
    | neg _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      exact armOp_zero32_fallsTo (armNegOp_wp pa d hc (trel1_inv hrel)) hwp
    | shl _ | lshr _ | ashr _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      exact armOp_zero32_fallsTo (armShiftOp_wp _ pa pb d hc hga hgb hpa hpb) hwp
    | rotl _ | rotr _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      exact armOp_zero32_fallsTo (armRotOp_wp _ pa pb d hc hga hgb hpa hpb) hwp
    | udiv _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      have hdiv := armDivRemOp_wp .udiv pa pb d hc hrd hga hgb hpa hpb
      simp only [armDivEval, beq_false_of_ne hwp.1, Bool.false_eq_true, ↓reduceIte] at hdiv
      exact armOp_zero32_fallsTo hdiv hwp.2
    | udiv0 _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      have hdiv := armDivRemOp_wp .udiv pa pb d hc hrd hga hgb hpa hpb
      have heq : armDivEval .udiv va vb = if vb = 0 then 0 else va / vb := by
        by_cases h : vb = 0 <;> simp [armDivEval, h]
      exact armOp_zero32_fallsTo (heq ▸ hdiv) hwp
    | sdiv _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      have hb0 : vb ≠ 0 := by
        dsimp only [OpCode.wp, sdivDefined] at hwp
        simp only [Bool.and_eq_true, bne_iff_ne] at hwp; exact hwp.1.1
      have hdiv := armDivRemOp_wp .sdiv pa pb d hc hrd hga hgb hpa hpb
      simp only [armDivEval, beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte] at hdiv
      exact armOp_zero32_fallsTo hdiv hwp.2
    | sdiv0 _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      have hdiv := armDivRemOp_wp .sdiv pa pb d hc hrd hga hgb hpa hpb
      have heq : armDivEval .sdiv va vb = if vb = 0 then 0 else va.sdiv vb := by
        by_cases h : vb = 0 <;> simp [armDivEval, h]
      exact armOp_zero32_fallsTo (heq ▸ hdiv) hwp
    | urem _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      exact armOp_zero32_fallsTo
        (armDivRemOp_wp .urem pa pb d hc hrd hga hgb hpa hpb) hwp.2
    | urem0 _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      exact armOp_zero32_fallsTo
        (armDivRemOp_wp .urem pa pb d hc hrd hga hgb hpa hpb) hwp
    | srem _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      exact armOp_zero32_fallsTo
        (armDivRemOp_wp .srem pa pb d hc hrd hga hgb hpa hpb) hwp.2
    | srem0 _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga, hgb⟩ := arg2_gprs hargs
      exact armOp_zero32_fallsTo
        (armDivRemOp_wp .srem pa pb d hc hrd hga hgb hpa hpb) hwp
    | bswap _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      exact armOp_zero32_fallsTo (armBswap_wp pa d hc (trel1_inv hrel)) hwp
    | clz _ | cls _ | rbit _ | ctz _ =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      (delta armOpIns at hc; try dsimp only at hc)
      refine armOp_zero32_fallsTo ?_ hwp
      first
      | exact armBitOp_wp .clz pa d hc (trel1_inv hrel)
      | exact armBitOp_wp .cls pa d hc (trel1_inv hrel)
      | exact armBitOp_wp .rbit pa d hc (trel1_inv hrel)
      | exact armBitOp_wp .ctz pa d hc (trel1_inv hrel)
    | select _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
      have ⟨hpc, hpa, hpb⟩ := trel3_inv hrel; have ⟨hgc, hga, hgb⟩ := arg3_gprs hargs
      exact armOp_zero32_fallsTo (armSelectOp_wp pc pa pb d hc hga hgb hgc hpc hpa hpb) hwp
    | fshl _ | fshr _ =>
      (delta armOpIns at hc; try dsimp only at hc)
      rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩
      have ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; have ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
      have hf := armFunnelOp_wp _ pa pb pc d hc hrd hga hgb hgc hpa hpb hpc
      first
      | simp only [↓reduceIte] at hf
      | simp only [Bool.false_eq_true, ↓reduceIte] at hf
      exact armOp_zero32_fallsTo hf hwp
    | cmp _ t _ hm =>
      cases t <;> cases hm <;> (delta armOpIns at hc; try dsimp only at hc) <;> cases hc
    | ternlog _ _ | popcnt _ | blend _ _ _ | shufd _ _ | shufb _ | alignr _ _
    | pcmpMask _ _ | splat _ _ | insertLane _ _ _ | extractLane _ _ _ | perm128 _ _ | permd _ _
    | blendw _ _ | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _
    | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | vfcvt _ _ =>
      (delta armOpIns at hc; try dsimp only at hc); cases hc

/-! ## 2b. `armTestJcc_spec` (`CBZ`/`CBNZ`/`TBZ`/`TBNZ`) -/

private theorem find?_some_prop {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?] at h
    split at h
    · cases h; assumption
    · exact find?_some_prop p h

private theorem bv_and_singleBit_eq_zero {n k : Nat} (hk : k < n) (v : BitVec n) :
    ((v &&& (1#n <<< k)) == 0#n) = !v.getLsbD k := by
  cases hbit : v.getLsbD k
  · have hzero : v &&& (1#n <<< k) = 0#n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [hbit]
      · have hle : i < k ∨ k < i := Nat.lt_or_gt_of_ne hik
        rcases hle with h | h
        · simp [Nat.not_le.mpr h]
        · have hne : i - k ≠ 0 := by omega
          simp [BitVec.getLsbD_one, hne]
    simp [hzero]
  · have hne : v &&& (1#n <<< k) ≠ 0#n := by
      intro heq
      have hg := congrArg (fun z => z.getLsbD k) heq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
        Nat.lt_irrefl, Bool.true_and, Nat.sub_self, BitVec.getLsbD_one,
        Nat.zero_lt_of_ne_zero (by omega : n ≠ 0), Bool.and_true, hbit,
        BitVec.getLsbD_zero] at hg
      cases hg
    simp [hne]

public theorem armTestJcc_spec {h : Host} {k j : Nat} {neg : Bool} {n : Nat} {r : Reg}
    {mask : BitVec n} {l : Sym} {c : List Directive} {clob : FlagMask} {v : BitVec n}
    {s : MachineData} {post : MachineState → Prop}
    (hins : armGpr.testJcc neg n r mask l = some (c, clob))
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (_ : r ∉ armScratch) (hv : GprHolds (armMach.getGpr s r) (.bits n) v)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n = true →
        armMach.Run h j s' post) ∧
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n = false →
        armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post := by
  letI := h
  obtain ⟨⟨insns, cl'⟩, hcins, rfl, rfl⟩ := Option.map_eq_some_iff.mp hins
  dsimp only [armTestJccIns] at hcins
  split at hcins; · simp at hcins
  rename_i hn_mem
  have hn_mem' : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by
    simp only [Bool.not_eq_true'] at hn_mem
    by_cases h8 : n = 8
    · exact Or.inl h8
    · by_cases h16 : n = 16
      · exact Or.inr (Or.inl h16)
      · by_cases h32 : n = 32
        · exact Or.inr (Or.inr (Or.inl h32))
        · by_cases h64 : n = 64
          · exact Or.inr (Or.inr (Or.inr h64))
          · exfalso; simp [h8, h16, h32, h64] at hn_mem
  have hle64 : n ≤ 64 := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> omega
  have hnw : n ≤ (armWidthOf n).bits := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> decide
  cases r with
  | SP => simp at hcins
  | reg x =>
    cases hsb : armSingleBit? n mask with
    | none =>
      simp only [hsb] at hcins
      have hvx : (s.regs.getXReg x).toBitVec.setWidth n = v := by
        simpa [GprHolds, armMach, get_reg, hle64] using hv
      by_cases hlow32 : (n == 64 && mask == BitVec.ofNat n 0xFFFFFFFF) = true
      · simp only [hlow32, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcins
        obtain ⟨rfl, rfl⟩ := hcins
        simp only [Bool.and_eq_true, beq_iff_eq] at hlow32
        rcases hlow32 with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
        have hrun :=
          hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
        have h32eq : (v &&& BitVec.ofNat 64 0xFFFFFFFF == 0#64) = (v.setWidth 32 == 0#32) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          have hmaskBit : ∀ i < 64, (BitVec.ofNat 64 0xFFFFFFFF).getLsbD i = decide (i < 32) := by
            intro i hi
            rw [BitVec.getLsbD]
            simp only [BitVec.toNat_ofNat, show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide,
              Nat.testBit_two_pow_sub_one]
          constructor
          · intro h0
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have hb := congrArg (fun z => z.getLsbD i) h0
            simp only [BitVec.getLsbD_and, hmaskBit i (by omega), hi, decide_true, Bool.and_true,
              BitVec.getLsbD_zero] at hb
            simp [hi, hb]
          · intro h0
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_and, hmaskBit i hi, BitVec.getLsbD_zero]
            by_cases h32 : i < 32
            · have hb := congrArg (fun z => z.getLsbD i) h0
              simp only [BitVec.getLsbD_setWidth, h32, decide_true, Bool.true_and,
                BitVec.getLsbD_zero] at hb
              simp [h32, hb]
            · simp [h32]
        have hv32 : (s.regs.getXReg x).toBitVec.setWidth 32 = v.setWidth 32 := by
          rw [← hvx, BitVec.setWidth_eq]
        have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits
            (v &&& BitVec.ofNat 64 0xFFFFFFFF) 0#64 =
            (if neg then (s.regs.getXReg x).toBitVec.setWidth 32 != 0#32
             else (s.regs.getXReg x).toBitVec.setWidth 32 == 0#32) := by
          rw [hv32]
          cases h0 : (v.setWidth 32 == 0#32) <;> cases neg <;>
            simp only [↓reduceIte, Bool.false_eq_true, CmpOp.evalBits, bne, h0]
          · simp [beq_eq_false_iff_ne.mp (h32eq.trans h0)]
          · simp [beq_eq_false_iff_ne.mp (h32eq.trans h0)]
          · simp [beq_iff_eq.mp (h32eq.trans h0)]
          · simp [beq_iff_eq.mp (h32eq.trans h0)]
        refine eval_cbz_cbnz .W32 neg x l hc hl
          ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
      · simp only [hlow32, Bool.false_eq_true, ↓reduceIte] at hcins
        by_cases hfull : ((n == 32 || n == 64) && mask == ~~~0#n) = true
        · simp only [hfull, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcins
          obtain ⟨rfl, rfl⟩ := hcins
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfull
          rcases hfull with ⟨hn3264, rfl⟩
          simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
          have hrun :=
            hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
          have handAll : v &&& ~~~0#n = v := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
          rcases hn3264 with rfl | rfl
          · rw [show armWidthOf 32 = .W32 from rfl] at hc
            have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& ~~~0#32) 0#32 =
                (if neg then (s.regs.getXReg x).toBitVec.setWidth 32 != 0#32
                 else (s.regs.getXReg x).toBitVec.setWidth 32 == 0#32) := by
              rw [handAll, hvx]
              cases neg <;> (rw [Bool.eq_iff_iff]; simp [CmpOp.evalBits])
            refine eval_cbz_cbnz .W32 neg x l hc hl
              ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
          · rw [show armWidthOf 64 = .W64 from rfl] at hc
            have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& ~~~0#64) 0#64 =
                (if neg then (s.regs.getXReg x).toBitVec.setWidth 64 != 0#64
                 else (s.regs.getXReg x).toBitVec.setWidth 64 == 0#64) := by
              rw [handAll, hvx]
              cases neg <;> (rw [Bool.eq_iff_iff]; simp [CmpOp.evalBits])
            refine eval_cbz_cbnz .W64 neg x l hc hl
              ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hcins; cases hcins
    | some bit =>
      simp only [hsb, Option.some.injEq, Prod.mk.injEq] at hcins
      obtain ⟨rfl, rfl⟩ := hcins
      simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
      have hfind : (List.range n).find? (fun k => mask == (1#n <<< k)) = some bit := hsb
      have hmem := List.mem_of_find?_eq_some hfind
      have hlt : bit < n := List.mem_range.mp hmem
      have hmask : mask = 1#n <<< bit :=
        beq_iff_eq.mp (find?_some_prop (fun k => mask == (1#n <<< k)) hfind)
      have hvx : (s.regs.getXReg x).toBitVec.setWidth n = v := by
        simpa [GprHolds, armMach, get_reg, hle64] using hv
      have hbw : bit < (armWidthOf n).bits := Nat.lt_of_lt_of_le hlt hnw
      have hbit : ((s.regs.getXReg x).toBitVec.setWidth (armWidthOf n).bits).getLsbD bit =
          v.getLsbD bit := by
        rw [← hvx, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        simp [hlt, hbw]
      have hrun :=
        hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
      have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n =
          (if neg then v.getLsbD bit else !v.getLsbD bit) := by
        rw [hmask]
        have h0 : (v &&& (1#n <<< bit) = 0#n) ↔ v.getLsbD bit = false := by
          rw [← beq_iff_eq, bv_and_singleBit_eq_zero hlt v]
          cases v.getLsbD bit <;> simp
        cases hvb : v.getLsbD bit <;> cases neg <;> simp [CmpOp.evalBits, h0, hvb]
      refine eval_tbz_tbnz (armWidthOf n) neg x bit l hbw hc hl
        ⟨fun ht => hrun.1 ?_, fun hf => hrun.2 ?_⟩
      · simpa [hev, hbit] using ht
      · simpa [hev, hbit] using hf

public theorem armOp_zext {h : Host} {k : Nat} {sig : List Ty} {t0 : Ty}
    {code : OpCode sig [t0]} {pas : Tup (PArg Reg Empty ArmCond) sig} {rd : Reg}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val [t0] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hz : armGpr.zeroExtOp code pas (.gpr rd, ()) = true)
    (hc : armGpr.op code pas (.gpr rd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hrd : rd ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armGpr.condReads h k c (rd :: armScratch) [] clob s
      (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
        armMach.mem s' = armMach.mem s) post := by
  by_cases ht : t0 = .bits 32
  · subst ht; cases rd with
    | SP => cases hz
    | reg d =>
      exact (armOp_zero32 (by rfl) hc rfl hargs hrd hrel hwp).conseq
        fun _ ⟨⟨rv, hp, hr⟩, hm⟩ _ => ⟨⟨rv, hp, ⟨by decide, hr⟩⟩, hm⟩
  · exact armOp_zext_non32_fallsTo ht hz hc hargs hrd hrel hwp

public theorem armOpScr_spec {fn} {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opScr? = some fn) (hc : fn scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrel : TRel (armMach.PArgHolds s) pas vs)
    (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  cases hf
  refine armOpScr_spec_aux (fun {c' cl'} hop => ?_)
    (fun {t0 ht rd c' cl'} hdr hz hop => by
      subst ht; cases hdr
      exact armOp_zext hz hop hargs (hdsts rd (by simp [tupDstGprs])) hrel hwp)
    hc hargs hdsts hscr hrel hwp
  by_cases hcmp : ∃ co w, ∃ h1 : sig = [.bits w, .bits w], ∃ h2 : rs = [.bool],
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)
  · rcases hcmp with ⟨co, w, h1, h2, he⟩
    subst h1; subst h2; subst he
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel
    have hga : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by simpa [tupArgGprs] using hr)
    have hgd : ∀ r ∈ pd.gprs, r ∉ armScratch := fun r hr =>
      hdsts r (by simpa [tupDstGprs] using hr)
    cases hlf : armGpr.cmpFlagsOut? co w pa pb pd with
    | none =>
      exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ =>
        ⟨⟨rvs, hp, htr, fun {co' w' pa' pb' pd' lf'} {h1' h2' he'} hpa' hpb' hl' => by
          have hw' : w = w' := Ty.bits.inj (List.cons.inj h1').1
          subst hw'; cases he'; cases hpa'; cases hpb'; rw [hlf] at hl'; cases hl'⟩, hm⟩
    | some lf =>
      rw [tupDstGprs_cons, tupDstGprs_nil, List.append_nil]
      exact (@armCmpFlagsOut_spec h k co w pa pb pd lf vh c' cl' va vb s post hlf hop
        hga hgd hpa hpb).conseq fun s' ⟨hpd, hfc, hm⟩ _ =>
          ⟨⟨(co.evalBits va vb, ()), hwp, .cons hpd .nil,
            fun {co' w' pa' pb' pd' lf'} {h1' h2' he'} hpa' hpb' hl' => by
              have hw' : w = w' := Ty.bits.inj (List.cons.inj h1').1
              subst hw'; cases he'; cases hpa'; cases hpb'
              rw [hlf] at hl'; cases hl'; exact hfc⟩, hm⟩
  · exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ _ =>
      ⟨⟨rvs, hp, htr, fun {co w pa pb pd lf} {h1 h2 he} _ _ _ =>
        absurd ⟨co, w, h1, h2, he⟩ hcmp⟩, hm⟩

private theorem armCmpMem_flags_spec_noWidth {h : Host} {k : Nat} {co : CmpOp} {w : Nat}
    {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {lhsFirst : Bool} {c : List Directive}
    {clob : FlagMask} {va vb : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hfl : armGpr.cmpMemFlagsOut? co pd = some lhsFirst)
    (hc : armGpr.cmpMem co w a pb pd = some (c, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch) (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk armMach armGpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false ∧
        armMach.mem s' = armMach.mem s) post := by
  have hfl' : armCmpMemFlagsOut co w pb pd = some lhsFirst := by
    have hw : [8, 16, 32, 64].contains w = true := by
      rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, _⟩
      delta armCmpMemIns at hci
      rcases Option.map_eq_some_iff.mp hci with ⟨⟨ci', cl'', _, _⟩, hci, _⟩
      delta armCmpMemAddrScrIns at hci
      split at hci
      · cases hci
      · exact not_not_eq_true ‹_›
    have hsp : pb ≠ .gpr .SP := by
      intro h; subst h
      rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, _⟩
      delta armCmpMemIns at hci
      rcases Option.map_eq_some_iff.mp hci with ⟨⟨ci', cl'', _, _⟩, hci, _⟩
      delta armCmpMemAddrScrIns at hci
      split at hci; · cases hci
      rcases Option.bind_eq_some_iff.mp hci with ⟨sc', _, hci'⟩
      split at hci'; · cases hci'
      rcases Option.bind_eq_some_iff.mp hci' with ⟨⟨ci0, cl0⟩, htail, _⟩
      delta armCmpMemTailIns at htail; dsimp +zetaHave only at htail
      split at htail <;>
        (rcases Option.bind_eq_some_iff.mp htail with ⟨ldDir, _, htail'⟩;
         by_cases hsw : armCmpMemSwapped co pd = true
         · rw [ite_eq_left hsw] at htail'
           rcases Option.bind_eq_some_iff.mp htail' with ⟨_, hsq, _⟩
           delta armCmpMemSwapSeq at hsq; cases hsq
         · rw [ite_eq_right hsw] at htail'; cases htail')
    change armCmpMemFlagsOut? co pd = some lhsFirst at hfl
    delta armCmpMemFlagsOut? at hfl
    delta armCmpMemFlagsOut
    have hsgnT : armIsSignedCmp co = true := by
      cases hs : armIsSignedCmp co
      · rw [hs] at hfl; cases hfl
      · rfl
    rw [ite_eq_right (by rw [hsgnT]; decide)] at hfl
    simp only [hw, ↓reduceIte, Bool.false_eq_true, hsgnT, Bool.not_true, Bool.and_false]
    cases pd with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => cases hfl
      | reg _ =>
        cases pb with
        | vec v => exact v.elim
        | imm _ => exact hfl
        | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => exact hfl
    | flag cf =>
      by_cases hcf : (cf == armCmpCond co) = true
      · simp only [hcf, ↓reduceIte] at hfl
        cases pb with
        | vec v => exact v.elim
        | imm _ => simp [hcf, hfl]
        | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => simp [hcf, hfl]
      · simp [hcf] at hfl
  exact armCmpMem_flags_spec hfl' hc hargs hd hload hpb

/-- Verified `armMulAdd` (`MADD`/`MSUB` at `32`/`64` bits) specification. -/
public theorem armMulAdd_spec {h : Host} {k w : Nat} {isSub : Bool} {rn rm ra rd : Reg}
    {c : List Directive} {clob : FlagMask} {vn vm va : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hc : armMulAdd w isSub rn rm ra rd = some (c, clob))
    (hrn : GprHolds (armMach.getGpr s rn) (.bits w) vn)
    (hrm : GprHolds (armMach.getGpr s rm) (.bits w) vm)
    (hra : GprHolds (armMach.getGpr s ra) (.bits w) va) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' =>
        let res : BitVec w := if isSub then va - vn * vm else va + vn * vm
        GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armGpr.zeroUpper32MulAdd = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  dsimp only [armMulAdd, emitCleanPair] at hc
  rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, hpair⟩
  cases hpair
  dsimp only [armMulAddIns] at hci
  split at hci; · cases hci
  rename_i hwNot
  have hw : w = 32 ∨ w = 64 := by
    have h1 : (w == 32 || w == 64) = true := not_not_eq_true hwNot
    simpa [Bool.or_eq_true, beq_iff_eq] using h1
  cases rn with | SP => cases hci | reg n =>
  cases rm with | SP => cases hci | reg m =>
  cases ra with | SP => cases hci | reg a =>
  cases rd with | SP => cases hci | reg d =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hci
  rcases hci with ⟨rfl, rfl⟩
  have hgn : (s.regs.getXReg n).toBitVec.setWidth w = vn := by
    simpa [armMach, get_reg, GprHolds] using hrn.2
  have hgm : (s.regs.getXReg m).toBitVec.setWidth w = vm := by
    simpa [armMach, get_reg, GprHolds] using hrm.2
  have hga : (s.regs.getXReg a).toBitVec.setWidth w = va := by
    simpa [armMach, get_reg, GprHolds] using hra.2
  letI := h
  refine armFallsTo_of_wp ?_
  have mkFr : ∀ v, armMach.Frame armCondReads s (wr s d v) (.reg d :: armScratch) [] maskNone :=
    fun v => ⟨fun r hr => get_wr_of_ne s d v r (fun e => hr (e ▸ List.mem_cons_self)),
      fun v => Empty.elim v, fun _ _ => rfl⟩
  rcases hw with rfl | rfl <;> cases isSub
  · rw [show armWidthOf 32 = .W32 from rfl]
    simp only [emitClean_cons, emitClean_nil, Bool.false_eq_true, ↓reduceIte]
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va + vn * vm).setWidth 64))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hgn, hgm, hga]
          rw [BitVec.add_comm]; exact hk _ rfl) fun s' hs' => by
      subst hs'
      refine ⟨⟨⟨by decide, ?_⟩, fun _ _ => ?_, rfl⟩, mkFr _⟩
      · simp [get_wr_same]
      · simp [get_wr_same]
  · rw [show armWidthOf 32 = .W32 from rfl]
    simp only [emitClean_cons, emitClean_nil, ↓reduceIte]
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va - vn * vm).setWidth 64))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hgn, hgm, hga]
          exact hk _ rfl) fun s' hs' => by
      subst hs'
      refine ⟨⟨⟨by decide, ?_⟩, fun _ _ => ?_, rfl⟩, mkFr _⟩
      · simp [get_wr_same]
      · simp [get_wr_same]
  · rw [show armWidthOf 64 = .W64 from rfl]
    simp only [emitClean_cons, emitClean_nil, Bool.false_eq_true, ↓reduceIte]
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d (va + vn * vm))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits,
            BitVec.setWidth_eq] at hgn hgm hga ⊢
          rw [hgn, hgm, hga, BitVec.add_comm]; exact hk _ rfl) fun s' hs' => by
      subst hs'
      refine ⟨⟨⟨by decide, ?_⟩, fun h32 _ => absurd h32 (by decide), rfl⟩, mkFr _⟩
      simp [get_wr_same]
  · rw [show armWidthOf 64 = .W64 from rfl]
    simp only [emitClean_cons, emitClean_nil, ↓reduceIte]
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d (va - vn * vm))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits,
            BitVec.setWidth_eq] at hgn hgm hga ⊢
          rw [hgn, hgm, hga]; exact hk _ rfl) fun s' hs' => by
      subst hs'
      refine ⟨⟨⟨by decide, ?_⟩, fun h32 _ => absurd h32 (by decide), rfl⟩, mkFr _⟩
      simp [get_wr_same]

private theorem armOfBitfieldOp_eval (op : BitfieldOp) {w : Nat} (x : BitVec w)
    (lsb width : Nat) :
    (armOfBitfieldOp op).eval x lsb width = op.eval x lsb width := by
  cases op
  · dsimp only [armOfBitfieldOp, ArmBitfieldOp.eval, BitfieldOp.eval]
    rw [← take_zeroExtend_eq_and_armLowMask, bitvec_take_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth]
  · rfl
  · dsimp only [armOfBitfieldOp, ArmBitfieldOp.eval, BitfieldOp.eval]
    rw [← take_zeroExtend_eq_and_armLowMask, bitvec_take_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth]

private theorem armAluShift_eval (sh : AluShift) {w : Nat} (v : BitVec w) (k : Nat) :
    (armAluShift sh).eval v k = sh.eval v k := by
  cases sh <;> rfl

private theorem armShiftInvAluHook_spec {fn h k w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : AluShift} {n : Nat} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.shiftInvAlu? = some fn)
    (hc : fn w code ra rb sh n rd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => code.wp (va, ~~~(sh.eval vb n), ()) (fun (res, ()) =>
        GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armGpr.zeroUpper32ShiftInvAlu = true →
          armMach.getGpr s' rd = res.setWidth 64)) ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf
  have hc' : armShiftedInvBitwise? w code ra rb (armAluShift sh) n rd = some (c, clob) := by
    cases code <;> first | cases hc | exact hc
  rw [← armAluShift_eval sh vb n]
  by_cases hw32 : w = 32
  · subst hw32
    exact fun hinf hpost =>
      armShiftedInvBitwise_zero32 h code ra rb (armAluShift sh) n rd c clob hc' s va vb hga hgb
        post hinf fun s' ⟨hwpS, hm, _⟩ hfr =>
          hpost s' ⟨OpCode.wp_mono code _ (fun (res, ()) hres =>
            ⟨AbiGprHolds.toGprHolds ⟨by decide, hres⟩, fun _ _ => hres⟩) hwpS, hm⟩ hfr
  · exact fun hinf hpost =>
      armShiftedInvBitwise_spec h code ra rb (armAluShift sh) n rd c clob hc' s va vb hga hgb
        post hinf fun s' ⟨hwpS, hm, _⟩ hfr =>
          hpost s' ⟨OpCode.wp_mono code _ (fun (res, ()) hres =>
            ⟨hres, fun hw => absurd hw hw32⟩) hwpS, hm⟩ hfr

private theorem armShiftTestHook_spec {fn h k neg w ra rb sh n lhsShift pd c clob va vb s post}
    (hf : armGpr.shiftTest? = some fn)
    (hc : fn neg w ra rb sh n lhsShift pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (lhs &&& rhs) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (lhs &&& rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf
  dsimp only
  rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedTest_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb hga hgb post
      hinf fun s' ⟨hpd, habi, _, hfc, hm⟩ hfr =>
        hpost s' ⟨hpd, fun _ => habi, hfc, hm⟩ hfr

private theorem armShiftCmnZeroHook_spec {fn h k o w ra rb sh n lhsShift pd c clob va vb s post}
    (hf : armGpr.shiftCmnZero? = some fn)
    (hc : fn o w ra rb sh n lhsShift pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    let res := o.evalBits (lhs + rhs) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (lhs + rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf
  dsimp only
  rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedCmnZero_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb hga hgb post
      hinf fun s' ⟨hpd, habi, hfc, hm⟩ hfr =>
        hpost s' ⟨hpd, fun _ => habi, hfc, hm⟩ hfr

private theorem armCmnImmZeroHook_spec {fn h k o w ra imm pd c clob va s post}
    (hf : armGpr.cmnImmZero? = some fn)
    (hc : fn o w ra imm pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va) :
    let res := o.evalBits (va + imm) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (va + imm) 0#w true ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf
  exact fun hinf hpost =>
    armCmnImmZero_spec h ra imm pd c clob hc s va hga post hinf fun s' ⟨hpd, habi, hfc, hm⟩ hfr =>
      hpost s' ⟨hpd, fun _ => habi, hfc, hm⟩ hfr

private theorem armShiftCmnNegEqNeHook_spec
    {fn h k o w ra rb sh n lhsShiftNeg pd c clob va vb s post}
    (ho : o = .eq ∨ o = .ne)
    (hf : armGpr.shiftCmnNegEqNe? = some fn)
    (hc : fn o w ra rb sh n lhsShiftNeg pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShiftNeg then -(sh.eval va n) else va
    let rhs := if lhsShiftNeg then vb else -(sh.eval vb n)
    let res := o.evalBits lhs rhs
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hf
  dsimp only [armShiftCmnNegEqNeHook] at hc
  have hcond : (o == .eq || o == .ne) = true := by rcases ho with rfl | rfl <;> rfl
  simp only [hcond, ↓reduceIte] at hc
  dsimp only
  rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedCmnNeg_eqNe_spec h ho ra rb (armAluShift sh) n lhsShiftNeg pd c clob hc s va vb
      hga hgb post hinf fun s' ⟨hpd, habi, hm⟩ hfr =>
        hpost s' ⟨hpd, fun _ => habi, hm⟩ hfr

/-- Verified AArch64 scalar `GprTarget` specification. -/
public theorem armGprSpec : GprTarget armMach armGpr armScratch where
  negCond_reads := armNegCond_reads; negCond_eval s c := armNegCond_interp c s.status
  clearFlags_spec := @armClearFlags_spec; mov_spec := @armMov_spec; movi_spec := @armMovi_spec
  setcc_spec := @armSetcc_spec; jmp_spec := @armJmp_spec; jcc_spec := @armJcc_spec
  jnzGpr_spec := @armJnzGpr_spec; op_spec := @armOp_spec; load_spec := @armLoad_spec
  store_spec := @armStore_spec
  load_zero32 _ {h k rd a c clob s post v} := @armLoad_zero32 h k rd a c clob v s post
  load_zext _ {h k t rd a c clob v s post} := @armLoad_zext rfl h k t rd a c clob v s post
  op_zero32 := @armOp_zero32
  testOp_spec := fun hc hga hgd hpa hpb =>
    armFallsTo_of_wp (armWp_mono (armTestOp_wp _ _ _ _ hc hga hgd hpa hpb)
      fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1.1, h2⟩, h3⟩)
  loadSext_spec := @armLoadSext_spec
  cmpZeroJcc_spec hcz hc hl _ hv hk := armCmpZeroJcc_spec hcz hc hl hv hk
  testJcc_spec := @armTestJcc_spec; leaArith_spec := @armLeaArith_spec
  leaArith_zero32 := @armLeaArith_zero32; loadZextIdx_spec := @armLoadZextIdx_spec
  loadZextIdx_zero32 _ := @armLoadZextIdx_zero32; loadZextIdx_zext _ := @armLoadZextIdx_zext
  loadSextZextIdx_spec := @armLoadSextZextIdx_spec; storeZextIdx_spec := @armStoreZextIdx_spec
  leaArithZext_spec := @armLeaArithZext_spec; cmpMem_spec := @armCmpMem_spec
  jnzGprInv_spec := @armJnzGprInv_spec; op_boolFlag_spec := @armBoolFlagOut_spec
  op_cmpFlags_spec := @armCmpFlagsOut_spec; op_aluZero_spec := @armAluZeroOut_spec
  testOp_boolFlag_spec := @armTestOp_boolFlag_spec
  testMem_boolFlag_spec := @armTestMem_boolFlag_spec
  cmpMem_flags_spec := @armCmpMem_flags_spec_noWidth
  shiftAlu_spec := @armShiftAlu_spec
  shiftAlu_zero32 _ := @armShiftAlu_zero32; shiftCmp_spec := @armShiftCmp_spec
  shiftCmp_flags_spec := @armShiftCmp_flags_spec; setcc_zext := @armSetcc_zext
  op_zext := @armOp_zext; testOp_zext := @armTestOp_zext; cmpMem_zext := @armCmpMem_zext
  testMem_zext := fun _ {h k w neg a pb rd c} => by simp
  shiftCmp_zext := @armShiftCmp_zext
  mulHi_spec := fun {fn h k isSigned n pa pb rd c clob va vb s post} hf hc => by
    cases hf; exact @armMulHi_spec h k isSigned n pa pb rd c clob va vb s post hc
  storeScr_spec := fun {fn h k scr t pa a c clob scrOut v s post} hf hc => by
    cases hf; exact @armStoreScr_spec h k scr t pa a c clob scrOut v s post hc
  storeZextIdxScr_spec := fun {fn h k scr t pa base idx sc disp c clob scrOut v vb vi s post}
      hf hc => by
    cases hf
    exact @armStoreZextIdxScr_spec h k scr t pa base idx sc disp c clob scrOut v vb vi s post hc
  loadScr_spec := fun {fn h k scr t rd a c clob scrOut v s post} hf hc h1 h2 h3 h4 => by
    cases hf
    exact @armLoadScr_spec h k scr t rd a c clob scrOut v s post hc h1 h2 h3 h4
  loadZextIdxScr_spec := fun {fn h k scr t rd base idx sc disp c clob scrOut v vb vi s post}
      hf hc h1 h2 h3 h4 h5 h6 h7 => by
    cases hf
    exact @armLoadZextIdxScr_spec h k scr t rd base idx sc disp c clob scrOut v vb vi s post
      hc h1 h2 h3 h4 h5 h6 h7
  opScr_spec := @armOpScr_spec
  ccmp_spec := fun {fn h k prevCond isOr co n pa pb dstCond c clob va vb s post}
      hf hc _ hpa hpb => by
    cases hf
    exact @armCcmp_spec h k prevCond isOr co n pa pb dstCond c clob va vb s post hc hpa hpb
  selectNeg_spec := fun {fn h k n pc rx negFirst rd c clob vc vx s post}
      hf hc _ _ _ hpc hrx => by
    cases hf
    exact @armSelectNeg_spec h k n pc rx negFirst rd c clob vc vx s post hc hpc hrx
  cmpZeroMemJcc_spec hf hc hi hl ha hm hk := by
    cases hf; exact armCmpZeroMemJcc_spec hc hi hl ha hm hk
  cmpZeroMemZextIdxJcc_spec hf hc hi hl hrb hri hvb hvi hm hk := by
    cases hf; exact armCmpZeroMemZextIdxJcc_spec hc hi hl hrb hri hvb hvi hm hk
  opZ_spec hf hc hga hgd hargs hwp := by
    cases hf; exact armOpZ_spec hc hga hgd hargs hwp
  opZ_zext _ hf hc hga hgd hargs hwp := by
    cases hf; exact armOpZ_zext hc hga hgd hargs hwp
  bitfield_spec := fun {fn h k op w rn lsb width rd c clob vx s post}
      hf hc _ _ hrn => by
    cases hf
    dsimp only
    rw [← armOfBitfieldOp_eval op vx lsb width]
    exact @armBitfield_spec h k w (armOfBitfieldOp op) rn lsb width rd c clob vx s post hc hrn
  selectExt_spec := fun {fn h k isInv n pc ra rb opFirst rd c clob vc va vb s post}
      hf hc _ _ _ _ hpc hra hrb => by
    cases hf
    cases isInv
    · exact @armSelectInc_spec h k n pc ra rb opFirst rd c clob vc va vb s post hc hpc hra hrb
    · exact @armSelectInv_spec h k n pc ra rb opFirst rd c clob vc va vb s post hc hpc hra hrb
  shiftInvAlu_spec := @armShiftInvAluHook_spec
  shiftTest_spec := @armShiftTestHook_spec
  shiftCmnZero_spec := @armShiftCmnZeroHook_spec
  cmnImmZero_spec := @armCmnImmZeroHook_spec
  shiftCmnNegEqNe_spec := @armShiftCmnNegEqNeHook_spec

/-! ## 3. `armOp_noLab` for downstream `Rega.LabelClean` -/

public theorem armOp_noLab {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (hc : armGpr.op code pas dsts vh = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := emitCleanPair_noLab hc l

public theorem armCmpZeroJcc_noLab {co : CmpOp} {n : Nat} {r : Reg} {l : Sym}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.cmpZeroJcc co n r l = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab

public theorem armTestJcc_noLab {neg : Bool} {n : Nat} {r : Reg} {mask : BitVec n} {l : Sym}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.testJcc neg n r mask l = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab

public theorem armMulAdd_noLab {w : Nat} {isSub : Bool} {rn rm ra rd : Reg}
    {c : List Directive} {clob : FlagMask}
    (hc : armMulAdd w isSub rn rm ra rd = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab

/-! ## 4. `PureB` & `NonPair` Bounds for `armOp*`, `armMulAdd`, and Branch Ops -/

private theorem pairMem_tbnz (w : RegWidth) (neg : Bool) (rx : XReg) (k : Nat) (l : Sym) :
    isPairMemDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false ∧
    isPairMidDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false := by
  cases neg <;> cases w <;> exact ⟨rfl, rfl⟩

public theorem armTestJcc_nonpair {neg : Bool} {n : Nat} {ra : Reg} {imm : BitVec n}
    {l : Sym} {out : List Directive} {cl : FlagMask}
    (h : armTestJcc neg n ra imm l = some (out, cl)) : NonPair out := by
  dsimp only [armTestJcc] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, h1, h2⟩
  cases h2
  dsimp only [armTestJccIns] at h1
  by_cases hn : (![8, 16, 32, 64].contains n) = true
  · simp only [hn, ↓reduceIte] at h1; cases h1
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h1
    cases ra with
    | SP => simp only at h1; cases h1
    | reg rx =>
      cases hs : armSingleBit? n imm with
      | some k =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, _⟩
        exact NonPair.of_emitClean (by simp)
          (fun i hi => by simp at hi; subst hi; exact (pairMem_tbnz (armWidthOf n) neg rx k l).1)
          (pairMem_tbnz (armWidthOf n) neg rx k l).2
      | none =>
        simp only [hs] at h1
        split at h1
        · rcases Option.some.inj h1 with ⟨rfl, _⟩
          exact NonPair.of_emitClean (by simp)
            (fun i hi => by simp at hi; subst hi; cases neg <;> rfl)
            (by cases neg <;> rfl)
        · split at h1
          · rcases Option.some.inj h1 with ⟨rfl, _⟩
            exact NonPair.of_emitClean (by simp)
              (fun i hi => by
                simp at hi; subst hi
                generalize armWidthOf n = rw; cases rw <;> cases neg <;> rfl)
              (by generalize armWidthOf n = rw; cases rw <;> cases neg <;> rfl)
          · cases h1

public theorem armCmpZeroJcc_nonpair {co n r l c cl}
    (h : armCmpZeroJcc co n r l = some (c, cl)) : NonPair c := by
  refine NonPair.of_emitCleanPair h fun ci cl' h' => ?_
  dsimp only [armCmpZeroJccIns] at h'
  split at h'
  · cases h'
  · cases r with
    | SP => cases h'
    | reg x =>
      cases co with
      | slt | sge =>
        dsimp only at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, _⟩
        refine ⟨by simp, fun i hi => ?_, by generalize armWidthOf n = rw; cases rw <;> rfl⟩
        simp at hi; subst hi; generalize armWidthOf n = rw; cases rw <;> rfl
      | eq | ule | ne | ugt =>
        dsimp only at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, _⟩; dsimp only [armCmpZeroCbIns]; split
        · refine ⟨by simp, fun i hi => ?_, by generalize armWidthOf n = rw; cases rw <;> rfl⟩
          simp at hi; subst hi; generalize armWidthOf n = rw; cases rw <;> rfl
        · refine ⟨by simp, fun i hi => ?_, by simp; first | rfl | (split <;> rfl)⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · dsimp only [armExt32I]; first | rfl | (split <;> first | rfl | (split <;> rfl))
          · first | rfl | (split <;> rfl)
      | _ => dsimp only at h'; cases h'

private theorem armCmpZeroZextJcc_nonpair {co n r l c cl}
    (h : armCmpZeroZextJcc true co n r l = some (c, cl)) : NonPair c := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h
  have fb : armCmpZeroJccIns co n r l = some (ci, cl) → NonPair (emitClean ci) := fun hf =>
    armCmpZeroJcc_nonpair (emitCleanPair_eq_some.mpr ⟨ci, hf, rfl⟩)
  dsimp only [armCmpZeroZextJccIns] at hci
  split at hci
  · cases r with
    | SP => exact fb hci
    | reg x =>
      cases co <;> dsimp only at hci <;> first
        | exact fb hci
        | (simp only [Option.some.injEq, Prod.mk.injEq] at hci; obtain ⟨rfl, rfl⟩ := hci
           exact NonPair.of_emitClean (by simp) (fun i hi => by simp at hi; subst hi; rfl) rfl)
  · exact fb hci

private theorem armLoadTailIns_single_notMem {n : Nat} {setup : List Instr} {addr : AddrExpr}
    {li : Instr} {cl : FlagMask} (hn : (n == 8 || n == 16) = true)
    (h : armLoadTailIns (.bits n) (.reg .X17) setup addr = some ([li], cl)) :
    isPairMemDir (.instr li) = false := by
  simp only [armLoadTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨dir, hdir, hl, -⟩ := h
  cases setup with
  | cons _ _ => simp at hl
  | nil =>
    simp only [List.nil_append, List.cons.injEq, and_true] at hl; subst hl
    simp only [Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with rfl | rfl <;> simp only [armLoadDirI] at hdir <;> split at hdir <;>
      (simp only [Option.some.injEq] at hdir; subst hdir; rfl)

/-- `NonPair` bound for `armCmpZeroMemJccTail` (a single `ldrb`/`ldrh` is never pairable). -/
private theorem armCmpZeroMemJccTail_nonpair {co n ld l c cl}
    (hld : (n == 8 || n == 16) = true → ∀ li cl0, ld = some ([li], cl0) →
      isPairMemDir (.instr li) = false)
    (h : emitCleanPair (armCmpZeroMemJccTail co n ld l) = some (c, cl)) : NonPair c := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h
  delta armCmpZeroMemJccTail at hci; dsimp +zetaHave only at hci
  split at hci
  · cases hci
  · rename_i hn
    obtain ⟨⟨lc, cl0⟩, hldEq, hci⟩ := Option.bind_eq_some_iff.mp hci
    rcases lc with _ | ⟨li, _ | _⟩ <;> dsimp only at hci <;> try (cases hci; done)
    obtain ⟨⟨bc, cl'⟩, hbc, hci⟩ := Option.bind_eq_some_iff.mp hci
    simp only [Option.some.injEq, Prod.mk.injEq] at hci; obtain ⟨rfl, rfl⟩ := hci
    have hnp := armCmpZeroZextJcc_nonpair (emitCleanPair_eq_some.mpr ⟨bc, hbc, rfl⟩)
    rw [emitClean_cons]
    refine ⟨List.cons_ne_nil _ _, fun d hd => ?_, fun _ => ?_⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hld (by revert hn; cases (n == 8 || n == 16) <;> decide) _ _ hldEq
      · exact hnp.2.1 d hd
    · rw [List.getLast_cons hnp.1]; exact hnp.2.2 hnp.1

public theorem armCmpZeroMemJcc_nonpair {co n a l c cl}
    (h : armCmpZeroMemJcc co n a l = some (c, cl)) : NonPair c := by
  refine armCmpZeroMemJccTail_nonpair (fun hn li cl0 hld => ?_) h
  obtain ⟨⟨lc, cl', _, _⟩, h', hEq⟩ := Option.map_eq_some_iff.mp hld
  simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
  dsimp only [armLoadAddrScrIns] at h'
  simp only [bind, Option.bind_eq_some_iff] at h'
  obtain ⟨scale, -, h'⟩ := h'
  split at h'; · cases h'
  generalize armSetupAddrScr2 [] none scale a = res at h'
  rcases res with ⟨setup, addr, scr1, sa1⟩
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨⟨_, _⟩, htail, rfl, rfl, -⟩ := h'
  exact armLoadTailIns_single_notMem hn htail

public theorem armCmpZeroMemZextIdxJcc_nonpair {co n rb ri sc disp l c cl}
    (h : armCmpZeroMemZextIdxJcc co n rb ri sc disp l = some (c, cl)) : NonPair c := by
  refine armCmpZeroMemJccTail_nonpair (fun hn li cl0 hld => ?_) h
  obtain ⟨⟨lc, cl', _, _⟩, h', hEq⟩ := Option.map_eq_some_iff.mp hld
  simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
  dsimp only [armLoadZextIdxAddrScrIns] at h'
  simp only [bind, Option.bind_eq_some_iff] at h'
  obtain ⟨scale, -, ⟨setup, addr, scr1, sa1⟩, -, h'⟩ := h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨⟨_, _⟩, htail, rfl, rfl, -⟩ := h'
  exact armLoadTailIns_single_notMem hn htail

public theorem armMulwOpIns_pure {isSigned n pa pb dlo dhi ci cl}
    (h : armMulwOpIns isSigned n pa pb dlo dhi = some (ci, cl)) : PureIns 11 ci := by
  dsimp only [armMulwOpIns] at h; split at h; · cases h
  cases isSigned <;> pure_ins h

public theorem armFunnelOpIns_pure {isLeft n pa pb pc d ci cl}
    (h : armFunnelOpIns isLeft n pa pb pc d = some (ci, cl)) : PureIns 16 ci := by
  delta armFunnelOpIns at h
  split at h
  · cases h
  · cases pc <;> cases isLeft <;> try (apply empty_elim_pure; assumption)
    all_goals try cases ‹Reg›
    all_goals try (cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption))
    all_goals pure_ins h

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | (apply armBoolOpIns_pure; assumption)
      | (apply armBinOpFlagsIns_pure; assumption)
      | (apply armBinOpIns_pure; assumption)
      | (apply armZextOpIns_pure; assumption)
      | (apply armSextOpIns_pure; assumption)
      | (apply armTruncOpIns_pure; assumption)
      | (apply armOfBoolOpIns_pure; assumption)
      | (apply armShiftOpIns_pure; assumption)
      | (apply armRotOpIns_pure; assumption)
      | (apply armDivRemOpIns_pure; assumption)
      | (apply armCmpOpIns_pure; assumption)
      | (apply armSelectOpIns_pure; assumption)
      | (apply armAddcOpIns_pure; assumption)
      | (apply armSubbOpIns_pure; assumption)
      | (apply armMulwOpIns_pure; assumption)
      | (apply armFunnelOpIns_pure; assumption)))

local macro "arm_op_dst1" dsts:ident h:ident : tactic =>
  `(tactic| (
    rcases $dsts:ident with ⟨d, ⟨⟩⟩
    cases d <;> try (apply empty_elim_pure; assumption)
    all_goals try cases ‹Reg›
    all_goals (try dsimp only at $h:ident); pure_ins $h:ident))

private theorem armOpIns_pure {sig rs} {code : OpCode sig rs} {pas dsts vh ci cl}
    (h : armOpIns code pas dsts vh = some (ci, cl)) : PureIns 16 ci := by
  cases code with
  | copy t | declassify t | and t | or t | xor t =>
    cases t <;> (delta armOpIns at h; try dsimp only at h) <;> try cases h
    all_goals arm_op_dst1 dsts h
  | not t | neg t =>
    cases t <;> (delta armOpIns at h; try dsimp only at h) <;> try cases h
    all_goals
      rcases pas with ⟨pa, ⟨⟩⟩; cases pa <;> try (apply empty_elim_pure; assumption)
      all_goals try cases ‹Reg›
      all_goals arm_op_dst1 dsts h
  | bitcast t1 t2 _ =>
    cases t1 <;> cases t2 <;> (delta armOpIns at h; try dsimp only at h) <;> try cases h
    all_goals arm_op_dst1 dsts h
  | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | udiv _ | udiv0 _ | sdiv _ | sdiv0 _
  | urem _ | urem0 _ | srem _ | srem0 _ | clz _ | cls _ | rbit _ | ctz _ | fshl _ | fshr _ =>
    delta armOpIns at h; (try dsimp only at h); arm_op_dst1 dsts h
  | add t | sub t | mul t | shl t | lshr t | ashr t | bswap t | select t =>
    cases t <;> (delta armOpIns at h; try dsimp only at h) <;> try cases h
    all_goals arm_op_dst1 dsts h
  | rotl t | rotr t =>
    cases t <;> (delta armOpIns at h; try dsimp only at h) <;> try cases h
    rcases pas with ⟨_, _, ⟨⟩⟩; arm_op_dst1 dsts h
  | cmp _ t1 _ ht =>
    cases t1 <;> (delta armOpIns at h; try dsimp only at h) <;> try cases h
    cases ht; (try dsimp only at h); pure_ins h
  | addc _ | subb _ =>
    delta armOpIns at h; (try dsimp only at h)
    rcases dsts with ⟨d, _, ⟨⟩⟩; cases d <;> try (apply empty_elim_pure; assumption)
    cases ‹Reg› <;> (try dsimp only at h) <;> pure_ins h
  | umulw _ | smulw _ =>
    delta armOpIns at h; (try dsimp only at h)
    rcases dsts with ⟨d1, d2, ⟨⟩⟩
    cases d1 <;> cases d2 <;> try (apply empty_elim_pure; assumption)
    cases ‹Reg› <;> cases ‹Reg› <;> (try dsimp only at h) <;> pure_ins h
  | prefetch _ =>
    delta armOpIns at h; rcases pas with ⟨_, ⟨⟩⟩; rcases dsts with ⟨⟩; (try dsimp only at h)
    pure_ins h
  | _ => delta armOpIns at h; cases h

private theorem armOpAddrScrFast?_pure {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh res ci cl scr' sa'}
    (h1 : armOpAddrScrFast? scr sa code pas dsts vh = some res)
    (h2 : res = some (ci, cl, scr', sa')) : PureB ci := by
  subst h2
  cases code with
  | add t | sub t | mul t | and t | or t | xor t | select t =>
    cases t <;> try cases h1
    rcases dsts with ⟨d, ⟨⟩⟩; cases d with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => cases h1
      | reg _ =>
        rcases Option.map_eq_some_iff.mp (Option.some.inj h1) with ⟨⟨_, _, _⟩, ha, hb⟩
        simp only [Prod.mk.injEq] at hb; rcases hb with ⟨rfl, _, _, _⟩
        first
        | exact (armBinOpFlagsScrIns_pure ha).emitClean
        | exact (armBinOpScrIns_pure ha).emitClean
        | exact (armSelectOpScrIns_pure ha).emitClean
  | cmp _ t1 _ ht =>
    cases t1 <;> try cases h1
    cases ht
    rcases Option.map_eq_some_iff.mp (Option.some.inj h1) with ⟨⟨_, _, _⟩, ha, hb⟩
    simp only [Prod.mk.injEq] at hb; rcases hb with ⟨rfl, _, _, _⟩
    exact (armCmpOpScrIns_pure ha).emitClean
  | _ => cases h1

public theorem armOpAddrScr_pureB {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl scr' sa'}
    (h : armOpAddrScr scr sa code pas dsts vh = some (ci, cl, scr', sa')) : PureB ci := by
  delta armOpAddrScr at h
  cases hf : armOpAddrScrFast? scr sa code pas dsts vh with
  | some res => rw [hf] at h; exact armOpAddrScrFast?_pure hf h
  | none =>
    rw [hf] at h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _⟩, h1, h2⟩
    simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, _, _⟩
    exact PureB.of_emitCleanPair h1 (fun _ _ => armOpIns_pure)

public theorem armOpScr_pureB {scr sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl scr'}
    (h : armOpScr scr code pas dsts vh = some (ci, cl, scr')) : PureB ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, h1, h2⟩
  simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _, _⟩
  exact armOpAddrScr_pureB h1

public theorem armOp_pureB {sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl}
    (h : armOp code pas dsts vh = some (ci, cl)) : PureB ci :=
  PureB.of_emitCleanPair h (fun _ _ => armOpIns_pure)

public theorem armMulAdd_pureB {w : Nat} {isSub : Bool} {rn rm ra rd : Reg}
    {c : List Directive} {cl : FlagMask}
    (h : armMulAdd w isSub rn rm ra rd = some (c, cl)) : PureB c := by
  dsimp only [armMulAdd, emitCleanPair] at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, cl'⟩, hci, hpair⟩
  cases hpair
  dsimp only [armMulAddIns] at hci
  split at hci; · cases hci
  cases rn <;> cases rm <;> cases ra <;> cases rd <;> try (cases hci; done)
  simp only [Option.some.injEq, Prod.mk.injEq] at hci
  rcases hci with ⟨rfl, rfl⟩
  cases isSub <;> exact (PureIns.single rfl).emitClean (by decide)

public theorem armBitfieldHook_pureB {op : BitfieldOp} {w : Nat} {rn : Reg} {lsb width : Nat}
    {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armBitfieldHook op w rn lsb width rd = some (c, cl)) : PureB c := by
  have hb := armBitfield?_pureB h
  refine ⟨hb.1, fun d hd => ?_⟩
  have h1 := hb.2 d hd
  cases d with
  | instr ins =>
    rcases ins with ⟨_, oper⟩
    cases oper <;> first | contradiction | rfl
  | _ => cases h1

public theorem armSelectExtHook_pureB {isInv : Bool} {n : Nat} {pc : PArg Reg Empty ArmCond .bool}
    {ra rb : Reg} {opFirst : Bool} {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armSelectExtHook isInv n pc ra rb opFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h

public theorem armShiftInvAluHook_pureB {w : Nat} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : AluShift} {n : Nat} {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armShiftInvAluHook w code ra rb sh n rd = some (c, cl)) : PureB c := by
  cases code <;> first | cases h | exact armShiftedInvBitwise_pure h

public theorem armShiftTest_pureB {neg : Bool} {w : Nat} {ra rb : Reg} {sh : AluShift} {n : Nat}
    {lhsShift : Bool} {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {cl : FlagMask}
    (h : armShiftTest neg w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedTest_pure h

public theorem armShiftCmnZero_pureB {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : AluShift} {n : Nat}
    {lhsShift : Bool} {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {cl : FlagMask}
    (h : armShiftCmnZero o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedCmnZero_pure h

public theorem armCmnImmZero_pureB {o : CmpOp} {w : Nat} {ra : Reg} {imm : BitVec w}
    {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {cl : FlagMask}
    (h : armCmnImmZero? o w ra imm pd = some (c, cl)) : PureB c :=
  armCmnImmZero_pure h

public theorem armShiftCmnNegEqNeHook_pureB {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : AluShift}
    {n : Nat} {lhsShiftNeg : Bool} {pd : PDst Reg Empty ArmCond .bool} {c : List Directive}
    {cl : FlagMask}
    (h : armShiftCmnNegEqNeHook o w ra rb sh n lhsShiftNeg pd = some (c, cl)) : PureB c := by
  dsimp only [armShiftCmnNegEqNeHook] at h
  split at h
  · exact armShiftedCmnNeg_pure h
  · cases h

end LeanQbe.T.Arm64
