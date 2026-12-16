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
  apply BitVec.eq_of_toNat_eq; have hlt := mul_lt_pow64 a b
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero, BitVec.unsigned, BitVec.unsigned, ← Int.natCast_mul,
    BitVec.ofInt_natCast]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
private theorem umulw32_hi (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.unsigned * b.unsigned + (0#64).signed)) >>> 32).setWidth 32 =
      BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq; have hlt := mul_lt_pow64 a b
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
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, Nat.add_lt_add_left hi 64,
    decide_true, Bool.true_and]
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
private theorem smulw32_lo (a b : BitVec 32) :
    (BitVec.ofInt 64 (a.signed * b.signed + (0#64).signed)).setWidth 32 = a * b := by
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero]
  have hlhs : (BitVec.ofInt 64 (a.signed * b.signed)).setWidth 32 =
      BitVec.ofInt 32 (a.signed * b.signed) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hnn1 : 0 ≤ a.signed * b.signed % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
    have hnn2 : 0 ≤ a.signed * b.signed % ((2 ^ 32 : Nat) : Int) := Int.emod_nonneg _ (by decide)
    have hdvd := Int.emod_emod_of_dvd (a.signed * b.signed)
      (by decide : ((2 ^ 32 : Nat) : Int) ∣ (2 ^ 64 : Nat))
    have h1 : (((a.signed * b.signed % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 32 : Nat) : Int) =
        (((a.signed * b.signed % ((2 ^ 32 : Nat) : Int)).toNat : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, hdvd, Int.toNat_of_nonneg hnn2]
    exact Int.ofNat.inj h1
  rw [hlhs, BitVec.signed, BitVec.signed, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
private theorem smulw32_hi (a b : BitVec 32) :
    ((BitVec.ofInt 64 (a.signed * b.signed + (0#64).signed)) >>> 32).setWidth 32 =
      (BitVec.ofInt (32 + 32) (a.toInt * b.toInt)).extractLsb' 32 32 := by
  have hzero : (0#64).signed = 0 := by simp [BitVec.signed]
  rw [hzero, Int.add_zero]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, BitVec.signed, Nat.add_comm 32 i]
private theorem fshl_zero {n : Nat} (a b : BitVec n) : ((a ++ b) <<< 0).extractLsb' n n = a := by
  simp only [BitVec.shiftLeft_zero]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, Nat.not_lt.mpr (Nat.le_add_right n i)]
private theorem fshr_zero {n : Nat} (a b : BitVec n) : ((a ++ b) >>> 0).extractLsb' 0 n = b := by
  simp only [BitVec.ushiftRight_zero]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
private theorem sub_mod_of_mul {k q x : Nat} (hx : x < k * q) (hxm : x % k ≠ 0) :
    (k * q - x) % k = k - x % k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; simp at hx
  have hlt : x % k < k := Nat.mod_lt x hk
  have hdiv : x / k < q := Nat.div_lt_of_lt_mul hx
  have hq : k * q = k * (x / k) + (k * (q - 1 - x / k) + k) := by
    rw [← Nat.add_assoc, Nat.add_comm (k * (x / k)), ← Nat.mul_add, ← Nat.mul_add_one,
      Nat.sub_add_cancel (Nat.le_sub_one_of_lt hdiv),
      Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hdiv)]
  have hsub : k * q - x = k * (q - 1 - x / k) + (k - x % k) := by
    calc k * q - x
        = k * (x / k) + (k * (q - 1 - x / k) + k) - (k * (x / k) + x % k) := by
          rw [hq, Nat.div_add_mod]
      _ = k * (q - 1 - x / k) + k - x % k := Nat.add_sub_add_left _ _ _
      _ = k * (q - 1 - x / k) + (k - x % k) := Nat.add_sub_assoc (Nat.le_of_lt hlt) _
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hk (Nat.pos_of_ne_zero hxm))]
private theorem neg_mod_eq {w : RegWidth} (c : BitVec w.bits) (hc : c.toNat % w.bits ≠ 0) :
    ((-c).toNat % w.bits) = w.bits - (c.toNat % w.bits) := by
  have hlt := c.isLt
  have hc0 : c.toNat ≠ 0 := fun h => by simp [h] at hc
  cases w
  · simp only [RegWidth.bits, MemWidth.bits] at hlt hc ⊢
    rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hc0))]
    exact sub_mod_of_mul (k := 32) (q := 2 ^ 27) hlt hc
  · simp only [RegWidth.bits, MemWidth.bits] at hlt hc ⊢
    rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hc0))]
    exact sub_mod_of_mul (k := 64) (q := 2 ^ 58) hlt hc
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
        decide_eq_false (Nat.not_lt.mpr h5)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) h5))
  · refine hk (k := 6) rfl (by decide) fun i hi => ?_
    rcases Nat.lt_or_ge i 6 with h6 | h6
    · exact (by revert i h6; decide : ∀ i < 6, (BitVec.ofNat 64 63).getLsbD i = decide (i < 6)) i h6
    · simp only [RegWidth.bits, MemWidth.bits, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        decide_eq_false (Nat.not_lt.mpr h6)]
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
private def xregOfIdx : Nat → XReg
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
  | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14
  | 15 => .X15 | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19 | 20 => .X20 | 21 => .X21
  | 22 => .X22 | 23 => .X23 | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27 | 28 => .X28
  | 29 => .X29 | _ => .X30
private theorem xregOfIdx_ctorIdx (x : XReg) : xregOfIdx x.ctorIdx = x := by cases x <;> rfl
private theorem xreg_eq_of_bne_false {a b : XReg} (h : (a != b) = false) : a = b := by
  have h1 : (a == b) = true := by
    cases h0 : (a == b) with | false => simp [bne, h0] at h | true => rfl
  have he : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h1
  rw [← xregOfIdx_ctorIdx a, ← xregOfIdx_ctorIdx b, he]
private theorem xreg_bne_self (x : XReg) : (x != x) = false := by
  change (!(x.ctorIdx == x.ctorIdx)) = false; simp
private theorem none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h
private theorem x16_ne_x17 : XReg.X16 ≠ XReg.X17 := by decide
private theorem armMulH_wp [Host] (isSigned : Bool) (dst ra rb : XReg) (sx : MachineData) :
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
  cases isSigned
  · exact armDirFallsTo_wp (d := ins (.UMULH (zr dst .W64) (zr ra .W64) (zr rb .W64)))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, BitVec.setWidth_eq, RegWidth.bits, MemWidth.bits]
        rw [show (64 + 64 : Nat) = 128 from rfl, umulw64_hi]; exact hk _ rfl
  · exact armDirFallsTo_wp (d := ins (.SMULH (zr dst .W64) (zr ra .W64) (zr rb .W64)))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
private theorem armMulL_wp [Host] (dst ra rb : XReg) (sx : MachineData) :
    _root_.Program.wp [ins (.MADD (zr dst .W64) (zr ra .W64) (zr rb .W64) (xzr .W64))]
      (fun s' => s' = wr sx dst ((sx.regs.getXReg ra).toBitVec * (sx.regs.getXReg rb).toBitVec))
      (fun _ _ => False) sx :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    simp only [t_step_simp, BitVec.add_zero, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
private theorem armMulwOpIns_ok {isSigned : Bool} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dlo dhi : XReg} {r : List Instr × FlagMask}
    (hc : armMulwOpIns isSigned n pa pb dlo dhi = some r) : (n = 32 ∨ n = 64) ∧ dlo ≠ dhi := by
  dsimp only [armMulwOpIns] at hc
  by_cases hbad : (!(n == 32 || n == 64) || dlo == dhi) = true
  · rw [ite_eq_left hbad] at hc; exact (none_ne_some hc).elim
  · refine ⟨?_, fun h => by
      subst h; simp [show (dlo == dlo) = true from beq_self_eq_true dlo.ctorIdx] at hbad⟩
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', beq_iff_eq] at hbad
    exact hbad.1
private theorem xreg_ne_of_bne_true {x y : XReg} (h : (x != y) = true) : x ≠ y := fun heq => by
  subst heq; exact Bool.noConfusion ((xreg_bne_self x).symm.trans h)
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
  have ⟨hn', hneq⟩ := armMulwOpIns_ok hc
  have hbeqF : (dlo == dhi) = false := by
    cases h : (dlo == dhi); · rfl
    exact absurd (xreg_eq_of_bne_false (by change (!(dlo == dhi)) = false; rw [h]; rfl)) hneq
  have ⟨hdlo16, _⟩ := xreg_ne_scratch_of_not_mem hd.1
  have hrSplit : ∀ {r : Reg}, r ∉ (.reg dlo :: .reg dhi :: armScratch) →
      r ≠ .reg dlo ∧ r ≠ .reg dhi ∧ r ∉ armScratch := fun hr =>
    ⟨fun e => hr (e ▸ List.mem_cons_self),
     fun e => hr (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self)),
     fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
  rcases hn' with rfl | rfl
  · dsimp only [armMulwOpIns] at hc
    rw [ite_eq_right (by rw [hbeqF]; decide)] at hc
    rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca, ra⟩, ha, hc1⟩
    rcases Option.bind_eq_some_iff.mp hc1 with ⟨⟨cb, rb⟩, hb, htail⟩
    rcases Prod.mk.inj (Option.some.inj htail) with ⟨rfl, rfl⟩
    rw [emitClean_append]
    refine armWp_append (armArgs2_wp (by decide) (by decide) ha hb hpa hpb hga hgb) ?_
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
        simp only [BitVec.setWidth_eq]; exact hk _ rfl) fun s₄ hs₄ => ?_
    subst hs₄ hs₃
    refine armMulwPost_wp isSigned (by decide) dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
    · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq.symm, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec]
      cases isSigned <;> (first | exact umulw32_lo va vb | exact smulw32_lo va vb)
    · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      cases isSigned <;> (first | exact umulw32_hi va vb | exact smulw32_hi va vb)
    · have hr' := hrSplit hr
      rw [get_wr_of_ne _ dhi _ r hr'.2.1, get_wr_of_ne s₂ dlo _ r hr'.1]; exact hfr₂.1 r hr'.2.2
  · dsimp only [armMulwOpIns] at hc
    rw [ite_eq_right (by rw [hbeqF]; decide)] at hc
    rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca, ra⟩, ha, hc1⟩
    rcases Option.bind_eq_some_iff.mp hc1 with ⟨⟨cb, rb⟩, hb, htail⟩
    have hn64 : 64 ≤ 64 := Nat.le_refl 64
    by_cases hfreeH : (dhi != ra && dhi != rb) = true
    · rw [ite_eq_left hfreeH] at htail
      rcases Prod.mk.inj (Option.some.inj htail) with ⟨rfl, rfl⟩
      rw [emitClean_append]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
      rw [BitVec.setWidth_eq] at hra hrb; simp only [emitClean_cons, emitClean_nil]
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hfreeH
      refine armWp_cons (armMulH_wp isSigned dhi ra rb s₂) fun s₃ hs₃ =>
        armWp_mono (armMulL_wp dlo ra rb s₃) fun s₄ hs₄ => ?_
      subst hs₄ hs₃
      refine armMulwPost_wp isSigned hn64 dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
      · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_of_bne_true h1),
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_of_bne_true h2),
          hra, hrb, BitVec.setWidth_eq]
      · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq, Reg64s.getXReg_setXReg_same,
          UInt64.toBitVec_ofBitVec, hra, hrb, BitVec.setWidth_eq]; cases isSigned <;> rfl
      · have hr' := hrSplit hr
        rw [get_wr_of_ne _ dlo _ r hr'.1, get_wr_of_ne s₂ dhi _ r hr'.2.1]; exact hfr₂.1 r hr'.2.2
    · rw [ite_eq_right hfreeH] at htail
      by_cases hfreeL : (dlo != ra && dlo != rb) = true
      · rw [ite_eq_left hfreeL] at htail
        rcases Prod.mk.inj (Option.some.inj htail) with ⟨rfl, rfl⟩
        rw [emitClean_append]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
        rw [BitVec.setWidth_eq] at hra hrb; simp only [emitClean_cons, emitClean_nil]
        have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hfreeL
        refine armWp_cons (armMulL_wp dlo ra rb s₂) fun s₃ hs₃ =>
          armWp_mono (armMulH_wp isSigned dhi ra rb s₃) fun s₄ hs₄ => ?_
        subst hs₄ hs₃
        refine armMulwPost_wp isSigned hn64 dlo dhi va vb ?_ ?_ hd₂ hst₂ fun r hr => ?_
        · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneq.symm, Reg64s.getXReg_setXReg_same,
            UInt64.toBitVec_ofBitVec, hra, hrb, BitVec.setWidth_eq]
        · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_of_bne_true h1),
            Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_of_bne_true h2),
            hra, hrb, BitVec.setWidth_eq]; cases isSigned <;> rfl
        · have hr' := hrSplit hr
          rw [get_wr_of_ne _ dhi _ r hr'.2.1, get_wr_of_ne s₂ dlo _ r hr'.1]; exact hfr₂.1 r hr'.2.2
      · rw [ite_eq_right hfreeL] at htail
        rcases Prod.mk.inj (Option.some.inj htail) with ⟨rfl, rfl⟩
        rw [emitClean_append]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, _, hneB, hd₂, hst₂, hfr₂⟩
        rw [BitVec.setWidth_eq] at hra hrb; simp only [emitClean_cons, emitClean_nil]
        simp only [Bool.not_eq_true, Bool.and_eq_false_iff] at hfreeH hfreeL
        have hneA : .X16 ≠ ra := by
          rcases hfreeH with h1 | h1 <;> rcases hfreeL with h2 | h2
          · exact absurd ((xreg_eq_of_bne_false h2).trans (xreg_eq_of_bne_false h1).symm) hneq
          · exact fun h =>
              (xreg_ne_scratch_of_not_mem hd.2).1 ((xreg_eq_of_bne_false h1).trans h.symm)
          · exact fun h => hdlo16 ((xreg_eq_of_bne_false h2).trans h.symm)
          · exact absurd ((xreg_eq_of_bne_false h2).trans (xreg_eq_of_bne_false h1).symm) hneq
        refine armWp_cons (armMulH_wp isSigned .X16 ra rb s₂) fun s₃ hs₃ =>
          armWp_cons (armMulL_wp dlo ra rb s₃) fun s₄ hs₄ =>
          armWp_mono (armMovRegDir_wp .W64 dhi .X16 s₄) fun s₅ hs₅ => ?_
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
        · have hr' := hrSplit hr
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
      dsimp only [armShiftMaskConst] at hk ⊢
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hrc hm hk ⊢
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
  refine (congrArg (fun p => _root_.Program.wp p _ _ _) (by cases isLeft <;> rfl : _ =
      [ins (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst w.bits)),
       if isLeft then ins (.LSLV (zr tMain w) (zr tMain w) (zr rc w))
       else ins (.LSRV (zr tMain w) (zr tMain w) (zr rc w)),
       ins (.SUB_s (zr d w) (xzr w) (sh rc)),
       if !isLeft then ins (.LSLV (zr tComp w) (zr tComp w) (zr d w))
       else ins (.LSRV (zr tComp w) (zr tComp w) (zr d w)),
       ins (.ORR_s (zr d w) (zr tMain w) (sh tComp)),
       ins (.CSEL (zr d w) (zr tMain w) (zr d w) .EQ)])).mpr ?_
  refine armWp_cons (armAndsShiftMask_wp w rc s₂ hrc) fun s₃ ⟨st, hstEq, hst⟩ => ?_
  subst hstEq
  refine armWp_cons (armShiftV_wp isLeft w tMain tMain rc _) fun s₄ hs₄ =>
    armWp_cons (armSubNegDir_wp w d rc s₄) fun s₅ hs₅ =>
    armWp_cons (armShiftV_wp (!isLeft) w tComp tComp d s₅) fun s₆ hs₆ =>
    armWp_cons (armOrrDir_wp w d tMain tComp s₆) fun s₇ hs₇ =>
    armWp_mono (armCselDir_wp w d tMain d .EQ s₇) fun s₈ hs₈ => ?_
  subst hs₈ hs₇ hs₆ hs₅ hs₄
  refine armFunnelRes_finish isLeft d va vb vc hst
    (fun heq => by
      have hc0 : vc.toNat % w.bits = 0 := decide_eq_true_eq.mp (hst.symm.trans heq)
      change st.z = true at heq; rw [show CondCode.EQ.interp _ = st.z from rfl, heq]
      cases isLeft <;> simp [tMain, tComp, hc0, BitVec.setWidth_setWidth_of_le _ hw64,
        BitVec.ushiftRight_eq, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17, h16, h17, hrc])
    (fun hne hc0 => by
      change st.z = false at hne; rw [show CondCode.EQ.interp _ = st.z from rfl, hne]
      cases isLeft <;> simp only [tMain, tComp, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq,
        BitVec.ushiftRight_eq, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd17,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ x16_ne_x17,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ x16_ne_x17.symm,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrc17.symm,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrc16.symm, h16, h17, hrc, neg_mod_eq vc hc0]
      exact BitVec.or_comm _ _)
    (fun hw => by subst hw; simp [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq])
    hdm fun r hr => ?_
  have hr' : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  have ⟨hr16, hr17⟩ := ne_of_not_mem_armScratch hr'.2
  have hrm : r ≠ .reg tMain := by cases isLeft; exact hr17; exact hr16
  have hrc' : r ≠ .reg tComp := by cases isLeft; exact hr16; exact hr17
  rw [get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ tComp _ r hrc',
    get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ tMain _ r hrm]; exact hkeep r hr'.2
private theorem armFunnelSubFirst_wp [Host] (w : RegWidth)
    (isLeft : Bool) (d ra rb rc tNeg tMain tOr : XReg)
    (va vb vc : BitVec w.bits) {s s₂ : MachineData}
    (hra : (s₂.regs.getXReg ra).toBitVec.setWidth w.bits = va)
    (hrb : (s₂.regs.getXReg rb).toBitVec.setWidth w.bits = vb)
    (hrc : (s₂.regs.getXReg rc).toBitVec.setWidth w.bits = vc)
    (htNeg : tNeg = .X16 ∨ tNeg = .X17) (htMain : tMain = .X16 ∨ tMain = .X17)
    (htOr : tOr = .X16 ∨ tOr = .X17) (htMainNeOr : tMain ≠ tOr)
    (hnegA : tNeg ≠ ra) (hnegB : tNeg ≠ rb) (horSrc : if isLeft then tOr ≠ ra else tOr ≠ rb)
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
  rw [show (if isLeft then ins (.LSRV (zr tOr w) (zr rb w) (zr tNeg w))
        else ins (.LSLV (zr tOr w) (zr ra w) (zr tNeg w))) =
        (if !isLeft then ins (.LSLV (zr tOr w) (zr (if isLeft then rb else ra) w) (zr tNeg w))
        else ins (.LSRV (zr tOr w) (zr (if isLeft then rb else ra) w) (zr tNeg w))) by
      cases isLeft <;> rfl,
    show (if isLeft then ins (.LSLV (zr tMain w) (zr ra w) (zr rc w))
        else ins (.LSRV (zr tMain w) (zr rb w) (zr rc w))) =
        (if isLeft then ins (.LSLV (zr tMain w) (zr (if isLeft then ra else rb) w) (zr rc w))
        else ins (.LSRV (zr tMain w) (zr (if isLeft then ra else rb) w) (zr rc w))) by
      cases isLeft <;> rfl]
  refine armWp_cons (armAndsShiftMask_wp w rc s₂ hrc) fun s₃ ⟨st, hstEq, hst⟩ => ?_
  subst hstEq
  refine armWp_cons (armSubNegDir_wp w tNeg rc _) fun s₄ hs₄ =>
    armWp_cons (armShiftV_wp (!isLeft) w tOr (if isLeft then rb else ra) tNeg s₄) fun s₅ hs₅ =>
    armWp_cons (armShiftV_wp isLeft w tMain (if isLeft then ra else rb) rc s₅) fun s₆ hs₆ =>
    armWp_cons (armOrrDir_wp w tOr tMain tOr s₆) fun s₇ hs₇ =>
    armWp_mono (armCselDir_wp w d tMain tOr .EQ s₇) fun s₈ hs₈ => ?_
  subst hs₈ hs₇ hs₆ hs₅ hs₄
  refine armFunnelRes_finish isLeft d va vb vc hst
    (fun heq => by
      have hc0 : vc.toNat % w.bits = 0 := decide_eq_true_eq.mp (hst.symm.trans heq)
      change st.z = true at heq; rw [show CondCode.EQ.interp _ = st.z from rfl, heq]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at horSrc <;>
        simp [hc0, BitVec.setWidth_setWidth_of_le _ hw64, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ htMainNeOr.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horSrc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegA, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegB,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horRc, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegRc,
          hra, hrb, hrc])
    (fun hne hc0 => by
      change st.z = false at hne; rw [show CondCode.EQ.interp _ = st.z from rfl, hne]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at horSrc <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
          Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ htMainNeOr,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ horSrc,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegA, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegB,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hnegRc, Reg64s.getXReg_setXReg_of_ne _ _ _ _ horRc,
          hra, hrb, hrc, neg_mod_eq vc hc0]
      exact BitVec.or_comm _ _)
    (fun hw => by subst hw; simp [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq])
    hdm fun r hr => ?_
  have hr' : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  have ⟨hr16, hr17⟩ := ne_of_not_mem_armScratch hr'.2
  have hrn : r ≠ .reg tNeg := by rcases htNeg with rfl | rfl <;> assumption
  have hrm : r ≠ .reg tMain := by rcases htMain with rfl | rfl <;> assumption
  have hro : r ≠ .reg tOr := by rcases htOr with rfl | rfl <;> assumption
  rw [get_wr_of_ne _ d _ r hr'.1, get_wr_of_ne _ tOr _ r hro, get_wr_of_ne _ tMain _ r hrm,
    get_wr_of_ne _ tOr _ r hro, get_wr_of_ne _ tNeg _ r hrn]; exact hkeep r hr'.2
private theorem armExtrDir_wp [Host] (isLeft : Bool) (w : RegWidth) (d ra rb : XReg)
    (k : Nat) (hk : k < w.bits) (hne : isLeft = true → k ≠ 0)
    (va vb : BitVec w.bits) {s s₂ : MachineData}
    (hra : (s₂.regs.getXReg ra).toBitVec.setWidth w.bits = va)
    (hrb : (s₂.regs.getXReg rb).toBitVec.setWidth w.bits = vb)
    (hd₂ : s₂.dmem = s.dmem) (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone) :
    _root_.Program.wp
      [ins (.EXTR (zr d w) (zr ra w) (zr rb w) (if isLeft then w.bits - k else k))]
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) w.bits
          (if isLeft then ((va ++ vb) <<< k).extractLsb' w.bits w.bits
           else ((va ++ vb) >>> k).extractLsb' 0 w.bits) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s₂ := by
  have hw64 : w.bits ≤ 64 := by cases w <;> decide
  cases isLeft
  · refine armWrDst_after_scratch hw64 d
      (armDirFallsTo_wp
        (Q := fun s' => s' = wr s₂ d ((((va ++ vb) >>> k).extractLsb' 0 w.bits).setWidth 64))
        fun {_} p next jmp Q hq => by
          cases w <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, t_step_simp, RegWidth.bits, MemWidth.bits,
              BitVec.setWidth_eq] at hra hrb hk ⊢
             rw [Nat.mod_eq_of_lt hk, hra, hrb,
               evalEXTR_fshr (by first | exact Or.inl rfl | exact Or.inr rfl) va vb hk]
             exact hq _ rfl)) hd₂ hfr₂
      (by simp [BitVec.setWidth_setWidth_of_le _ hw64])
      (fun hw => by cases w <;> cases hw; rfl)
  · have hne0 : k ≠ 0 := hne rfl
    have hnk : w.bits - k < w.bits := Nat.sub_lt (by cases w <;> decide) (Nat.pos_of_ne_zero hne0)
    have hnk0 : w.bits - k ≠ 0 := Nat.sub_ne_zero_of_lt hk
    have hsub : w.bits - (w.bits - k) = k := Nat.sub_sub_self (Nat.le_of_lt hk)
    refine armWrDst_after_scratch hw64 d
      (armDirFallsTo_wp
        (Q := fun s' => s' = wr s₂ d ((((va ++ vb) <<< k).extractLsb' w.bits w.bits).setWidth 64))
        fun {_} p next jmp Q hq => by
          cases w <;>
            (simp only [↓reduceIte, t_step_simp, RegWidth.bits, MemWidth.bits,
              BitVec.setWidth_eq] at hra hrb hk hnk hnk0 hsub ⊢
             rw [Nat.mod_eq_of_lt hnk, beq_false_of_ne hnk0,
               ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
               hsub, hra, hrb,
               evalEXTR_fshl (by first | exact Or.inl rfl | exact Or.inr rfl) va vb hk]
             exact hq _ rfl)) hd₂ hfr₂
      (by simp [BitVec.setWidth_setWidth_of_le _ hw64])
      (fun hw => by cases w <;> cases hw; rfl)
private def FunnelGoal [Host] (isLeft : Bool) {n : Nat} (d : XReg) (va vb vc : BitVec n)
    (c : List Instr) (clob : FlagMask) (s : MachineData) : Prop :=
  _root_.Program.wp (emitClean c) (fun s' =>
    GprHoldsZ (armMach.getGpr s' (.reg d)) n
      (if isLeft then ((va ++ vb) <<< (vc.toNat % n)).extractLsb' n n
       else ((va ++ vb) >>> (vc.toNat % n)).extractLsb' 0 n) ∧
    armMach.mem s' = armMach.mem s ∧
    armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s
private theorem armFunnelSubFirst_n_wp [Host] {n : Nat} (hn' : n = 32 ∨ n = 64)
    (isLeft : Bool) (d ra rb rc tNeg tMain tOr : XReg)
    (va vb vc : BitVec n) {s s₂ : MachineData}
    (hra : (s₂.regs.getXReg ra).toBitVec.setWidth n = va)
    (hrb : (s₂.regs.getXReg rb).toBitVec.setWidth n = vb)
    (hrc : (s₂.regs.getXReg rc).toBitVec.setWidth n = vc)
    (htNeg : tNeg = .X16 ∨ tNeg = .X17) (htMain : tMain = .X16 ∨ tMain = .X17)
    (htOr : tOr = .X16 ∨ tOr = .X17) (htMainNeOr : tMain ≠ tOr)
    (hnegA : tNeg ≠ ra) (hnegB : tNeg ≠ rb) (horSrc : if isLeft then tOr ≠ ra else tOr ≠ rb)
    (hrcS : XRegOrSp.reg rc ∉ armScratch)
    (hdm : s₂.dmem = s.dmem) (hkeep : ∀ r, r ∉ armScratch → get s₂ r = get s r) :
    let w := armWidthOf n
    _root_.Program.wp
      (emitClean (if isLeft then
        [armIselInsI (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst n)),
         armIselInsI (.SUB_s (zr tNeg w) (xzr w) (sh rc)),
         armIselInsI (.LSRV (zr tOr w) (zr rb w) (zr tNeg w)),
         armIselInsI (.LSLV (zr tMain w) (zr ra w) (zr rc w)),
         armIselInsI (.ORR_s (zr tOr w) (zr tMain w) (sh tOr)),
         armIselInsI (.CSEL (zr d w) (zr tMain w) (zr tOr w) .EQ)]
       else
        [armIselInsI (.ANDS_i (xzr w) (zr rc w) (armShiftMaskConst n)),
         armIselInsI (.SUB_s (zr tNeg w) (xzr w) (sh rc)),
         armIselInsI (.LSLV (zr tOr w) (zr ra w) (zr tNeg w)),
         armIselInsI (.LSRV (zr tMain w) (zr rb w) (zr rc w)),
         armIselInsI (.ORR_s (zr tOr w) (zr tMain w) (sh tOr)),
         armIselInsI (.CSEL (zr d w) (zr tMain w) (zr tOr w) .EQ)]))
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n
          (if isLeft then ((va ++ vb) <<< (vc.toNat % n)).extractLsb' n n
           else ((va ++ vb) >>> (vc.toNat % n)).extractLsb' 0 n) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV)
      (fun _ _ => False) s₂ := by
  simp only [emitClean_ite, emitClean_cons, emitClean_nil]
  rcases hn' with rfl | rfl <;>
    · have hsf := armFunnelSubFirst_wp _ isLeft d ra rb rc tNeg tMain tOr va vb vc
        hra hrb hrc htNeg htMain htOr htMainNeOr hnegA hnegB horSrc hrcS hdm hkeep
      cases isLeft <;> exact hsf
private theorem armFunnelOpIns_width {isLeft : Bool} {n : Nat}
    {pa pb pc : PArg Reg Empty ArmCond (.bits n)} {d : XReg} {r : List Instr × FlagMask}
    (hc : armFunnelOpIns isLeft n pa pb pc d = some r) : n = 32 ∨ n = 64 := by
  dsimp only [armFunnelOpIns] at hc
  by_cases hok : (!(n == 32 || n == 64)) = true
  · rw [ite_eq_left hok] at hc; exact (none_ne_some hc).elim
  · simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] using hok
private theorem armFunnelOp_wp [Host] (isLeft : Bool) {n : Nat}
    (pa pb pc : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb vc : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armFunnelOpIns isLeft n pa pb pc d = some (c, clob))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ pc.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpc : armMach.PArgHolds s (.bits n) pc vc) :
    FunnelGoal isLeft d va vb vc c clob s := by
  have hn' := armFunnelOpIns_width hc
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hn_pos : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnotBad : (!(n == 32 || n == 64)) ≠ true := by rcases hn' with rfl | rfl <;> decide
  cases pc with
  | vec vr => exact vr.elim
  | imm cc =>
    have hcc : cc = vc := hpc; subst hcc
    dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
    rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca, ra⟩, ha, hc1⟩
    rcases Option.bind_eq_some_iff.mp hc1 with ⟨⟨cb, rb⟩, hb, htail⟩
    have runExtr : ∀ (hk0 : isLeft = true → cc.toNat % n ≠ 0),
        c = ca ++ cb ++ [armIselInsI (.EXTR (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr rb (armWidthOf n)) (if isLeft then n - cc.toNat % n else cc.toNat % n))] →
        clob = maskNone → FunnelGoal isLeft d va vb cc c clob s := by
      rintro hk0 rfl rfl; dsimp only [FunnelGoal]
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
      rcases hn' with rfl | rfl
      · exact armExtrDir_wp isLeft .W32 d ra rb _ (Nat.mod_lt _ hn_pos) hk0 va vb hra hrb hd₂ hfr₂
      · exact armExtrDir_wp isLeft .W64 d ra rb _ (Nat.mod_lt _ hn_pos) hk0 va vb hra hrb hd₂ hfr₂
    cases isLeft
    · rw [ite_eq_right (by decide : false ≠ true)] at htail
      rcases Prod.mk.inj (Option.some.inj htail) with ⟨hce, hcl⟩
      exact runExtr (fun h => by cases h) hce.symm hcl.symm
    · rw [ite_eq_left rfl] at htail; dsimp only at htail
      by_cases hk0 : (cc.toNat % n == 0) = true
      · rw [ite_eq_left hk0] at htail; have hk0' : cc.toNat % n = 0 := beq_iff_eq.mp hk0
        rcases Prod.mk.inj (Option.some.inj htail) with ⟨rfl, rfl⟩
        dsimp only [FunnelGoal]; rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armArgIn_wp hn64 ha hpa) ?_
        rintro s₁ ⟨hra, hd₁, _, hfr₁⟩
        have hfr₁' : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
          hfr₁.weaken (fun x hr => by
            rcases List.mem_cons.mp hr with rfl | h0
            · exact x16_mem_scratch
            · exact (List.not_mem_nil h0).elim) (fun v => v.elim) rfl
        refine armWrDst_after_scratch hn64 d (armMovRegDir_wp (armWidthOf n) d ra s₁) hd₁ hfr₁'
          ?_ ?_
        · rw [hk0', fshl_zero, BitVec.setWidth_setWidth_of_le _ hn64]
          rcases hn' with rfl | rfl
          · exact hra
          · simpa [armWidthOf, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] using hra
        · intro hn32; subst hn32
          rw [hk0', fshl_zero]; simpa [armWidthOf] using congrArg (BitVec.setWidth 64) hra
      · rw [ite_eq_right hk0] at htail
        rcases Prod.mk.inj (Option.some.inj htail) with ⟨hce, hcl⟩
        exact runExtr (fun _ h => hk0 (beq_iff_eq.mpr h)) hce.symm hcl.symm
  | gpr r => cases r with
    | SP =>
      dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨⟨_, _⟩, _, hc1⟩
      rcases Option.bind_eq_some_iff.mp hc1 with ⟨⟨_, _⟩, _, htail⟩; exact (none_ne_some htail).elim
    | reg rc =>
      have hrcS : XRegOrSp.reg rc ∉ armScratch := hgc (.reg rc) List.mem_cons_self
      have hrc0 : (s.regs.getXReg rc).toBitVec.setWidth n = vc := hpc.2
      have hrcStep : ∀ {s₂ : MachineData}, armMach.Frame armCondReads s s₂ armScratch [] maskNone →
          (s₂.regs.getXReg rc).toBitVec.setWidth n = vc := fun hfr =>
        (congrArg (BitVec.setWidth n) (hfr.1 (.reg rc) hrcS)).trans hrc0
      cases pb with
      | vec vr => exact vr.elim
      | gpr rb' => cases rb' with
        | SP =>
          dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
          rcases Option.bind_eq_some_iff.mp hc with ⟨⟨_, _⟩, _, hc1⟩; exact (none_ne_some hc1).elim
        | reg xb =>
          have hxb17 := (xreg_ne_scratch_of_not_mem (hgb (.reg xb) List.mem_cons_self)).2
          cases pa with
          | vec vr => exact vr.elim
          | gpr ra' => cases ra' with
            | SP =>
              dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
              exact (none_ne_some hc).elim
            | reg xa =>
              dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
              rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
              have hxa17 := (xreg_ne_scratch_of_not_mem (hga (.reg xa) List.mem_cons_self)).2
              dsimp only [FunnelGoal]; rw [List.nil_append, List.nil_append]
              exact armFunnelSubFirst_n_wp hn' isLeft d xa xb rc .X17 .X16 .X17 va vb vc
                hpa.2 hpb.2 hrc0 (.inr rfl) (.inl rfl) (.inr rfl) x16_ne_x17 hxa17.symm hxb17.symm
                (by cases isLeft; exact hxb17.symm; exact hxa17.symm) hrcS rfl (fun _ _ => rfl)
          | imm ca =>
            dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
            dsimp only [armArgInIns, armArgInScr, armMovImmScr, armHasScr] at hc
            rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
            have ha : armArgInIns .X16 (.imm ca) = some (armMovImmI .X16 (ca.setWidth 64), .X16) :=
              rfl
            have hb : armArgInIns .X17 (PArg.gpr (.reg xb) : PArg Reg Empty ArmCond (.bits n)) =
                some ([], xb) := rfl
            dsimp only [FunnelGoal]; rw [emitClean_append]
            refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
            rintro s₂ ⟨hra, hrb, hneA, _, hd₂, _, hfr₂⟩
            exact armFunnelSubFirst_n_wp hn' isLeft d .X16 xb rc .X17 .X16 .X17 va vb vc
              hra hrb (hrcStep hfr₂) (.inr rfl) (.inl rfl) (.inr rfl) x16_ne_x17 hneA.symm
              hxb17.symm (by cases isLeft; exact hxb17.symm; exact hneA.symm) hrcS hd₂
              (fun r hr => hfr₂.1 r hr)
      | imm cb =>
        cases pa with
        | vec vr => exact vr.elim
        | imm ca =>
          dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          have ha : armArgInIns .X16 (.imm ca) = some (armMovImmI .X16 (ca.setWidth 64), .X16) :=
            rfl
          have hb : armArgInIns .X17 (.imm cb) = some (armMovImmI .X17 (cb.setWidth 64), .X17) :=
            rfl
          dsimp only [FunnelGoal]; rw [emitClean_append]
          refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
          rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
          simp only [emitClean_ite, emitClean_cons, emitClean_nil]
          rcases hn' with rfl | rfl <;>
            exact armFunnelImmImm_wp _ isLeft d rc va vb vc hra hrb (hrcStep hfr₂) hd hrcS hd₂
              (fun r hr => hfr₂.1 r hr)
        | gpr ra' => cases ra' with
          | SP =>
            dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
            exact (none_ne_some hc).elim
          | reg xa =>
            dsimp only [armFunnelOpIns] at hc; rw [ite_eq_right hnotBad] at hc
            dsimp only [armArgInIns, armArgInScr, armMovImmScr, armHasScr] at hc
            rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
            have ha : armArgInIns .X16 (PArg.gpr (.reg xa) : PArg Reg Empty ArmCond (.bits n)) =
                some ([], xa) := rfl
            have hb : armArgInIns .X17 (.imm cb) = some (armMovImmI .X17 (cb.setWidth 64), .X17) :=
              rfl
            dsimp only [FunnelGoal]; rw [emitClean_append]
            refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
            rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
            have ⟨hxa16, hxa17⟩ := xreg_ne_scratch_of_not_mem (hga (.reg xa) List.mem_cons_self)
            cases isLeft
            · exact armFunnelSubFirst_n_wp hn' false d xa .X17 rc .X16 .X17 .X16 va vb vc
                hra hrb (hrcStep hfr₂) (.inl rfl) (.inr rfl) (.inl rfl) x16_ne_x17.symm
                hxa16.symm x16_ne_x17 x16_ne_x17 hrcS hd₂ (fun r hr => hfr₂.1 r hr)
            · exact armFunnelSubFirst_n_wp hn' true d xa .X17 rc .X16 .X16 .X17 va vb vc
                hra hrb (hrcStep hfr₂) (.inl rfl) (.inl rfl) (.inr rfl) x16_ne_x17
                hxa16.symm x16_ne_x17 hxa17.symm hrcS hd₂ (fun r hr => hfr₂.1 r hr)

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
      r ∉ armScratch) : XRegOrSp.reg d ∉ armScratch := h (.reg d) List.mem_cons_self
private def ArmOpCoreGoal (h : Host) (k : Nat) (c : List Directive) (clob : FlagMask)
    (s : MachineData) (post : MachineState → Prop) {rs : List Ty}
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (P : Tup Val rs → Prop) : Prop :=
  armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
    (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
        (∀ {ht : rs = [.bits 32]} {d : XReg}, dsts = ht ▸ (.gpr (.reg d), ()) →
          armMach.getGpr s' (.reg d) = (ht ▸ rvs).1.setWidth 64)) ∧
      armMach.mem s' = armMach.mem s) post
private theorem armOpCore_bits {h : Host} {k n : Nat} {d : XReg} {c : List Directive}
    {clob : FlagMask} {s : MachineData} {val : BitVec n} {P : Tup Val [.bits n] → Prop}
    {post : MachineState → Prop}
    (hwp : @Program.wp h c (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n val ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s)
    (hP : P (val, ())) : ArmOpCoreGoal h k c clob s post (.gpr (.reg d), ()) P :=
  armFallsTo_of_wp (armWp_mono hwp fun _ hres =>
    ⟨⟨⟨(val, ()), hP, .cons hres.1.holds .nil, fun {ht d'} hd => by
      obtain rfl : n = 32 := Ty.bits.inj (List.cons.inj ht).1
      cases ht; cases hd; exact hres.1.zero32⟩, hres.2.1⟩, hres.2.2⟩)
private theorem armOpCore_bool {h : Host} {k : Nat} {sig : List Ty}
    {code : OpCode sig [.bool]} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {vs : Tup Val sig} {P : Tup Val [.bool] → Prop} {s : MachineData} {post : MachineState → Prop}
    {r : XReg} {c : List Instr} {clob : FlagMask}
    (hc : armBoolOpIns code pas r = some (c, clob))
    (hdsts : ∀ x ∈ tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bool])
      (.gpr (.reg r), ()), x ∉ armScratch)
    (hargs : ∀ x ∈ tupArgGprs pas, x ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    ArmOpCoreGoal h k (emitClean c) clob s post (.gpr (.reg r), ()) P :=
  armFallsTo_of_wp (armWp_mono (armBoolOp_wp code pas r hc (dst1_gpr hdsts) hargs hrel hwp)
    fun _ hp => ⟨⟨⟨hp.1.choose, hp.1.choose_spec.1, hp.1.choose_spec.2,
      fun {ht} => by cases ht⟩, hp.2.1⟩, hp.2.2⟩)
private theorem armOpCore_binFlags {h : Host} {k n : Nat} (bk : ArmBinK)
    {pa pb d vh ci clob s post} {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    (hc : armBinOpFlagsIns bk n pa pb d vh = some (ci, clob))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) (pa, pb, ()) vs) (hwp : P (armBinEval bk vs.1 vs.2.1, ())) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg d), ()) P := by
  letI := h; rcases vs with ⟨va, vb, ⟨⟩⟩; have ⟨hpa, hpb⟩ := trel2_inv hrel
  have ⟨hga, hgb⟩ := arg2_gprs hargs
  exact armOpCore_bits (armWp_mono (armBinOpFlags_wp bk pa pb d vh hc hga hgb hpa hpb)
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩) hwp
private theorem armOpCore_binPlain {h : Host} {k n : Nat} (bk : ArmBinK)
    {pa pb d ci clob s post} {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    (hc : armBinOpIns bk n pa pb d = some (ci, clob))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) (pa, pb, ()) vs) (hwp : P (armBinEval bk vs.1 vs.2.1, ())) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg d), ()) P := by
  letI := h; rcases vs with ⟨va, vb, ⟨⟩⟩; have ⟨hpa, hpb⟩ := trel2_inv hrel
  have ⟨hga, hgb⟩ := arg2_gprs hargs
  exact armOpCore_bits (armBinOp_wp bk pa pb d hc hga hgb hpa hpb) hwp
private theorem armOpCore_copyBits {h : Host} {k n : Nat} {pa d ci clob s post}
    {vs : Tup Val [.bits n]} {P : Tup Val [.bits n] → Prop}
    (hc : (if [8, 16, 32, 64].contains n then armCopyBitsIns n pa d else none) = some (ci, clob))
    (hrel : TRel (armMach.PArgHolds s) (pa, ()) vs) (hwp : P vs) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg d), ()) P := by
  letI := h; rcases vs with ⟨va, ⟨⟩⟩
  by_cases hn : [8, 16, 32, 64].contains n = true
  · rw [ite_eq_left hn] at hc
    exact armOpCore_bits (armCopyBits_wp (by simpa using hn) d hc (trel1_inv hrel)) hwp
  · rw [ite_eq_right hn] at hc; exact (none_ne_some hc).elim
private theorem armOpCore_bswap {h : Host} {k n : Nat} {pa d ci clob s post}
    {vs : Tup Val [.bits n]} {P : Tup Val [.bits n] → Prop}
    (hc : (if ![16, 32, 64].contains n then none else (armArgInIns .X16 pa).bind fun x =>
        some (x.1 ++ [if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr x.2 .W32))
          else if n == 32 then armIselInsI (.REV (zr d .W32) (zr x.2 .W32))
          else armIselInsI (.REV (zr d .W64) (zr x.2 .W64))], maskNone)) = some (ci, clob))
    (hrel : TRel (armMach.PArgHolds s) (pa, ()) vs) (hwp : P (bswapBits vs.1, ())) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg d), ()) P := by
  letI := h; rcases vs with ⟨va, ⟨⟩⟩
  by_cases hok : (![16, 32, 64].contains n) = true
  · rw [ite_eq_left hok] at hc; exact (none_ne_some hc).elim
  · rw [ite_eq_right hok] at hc
    have hm : n = 16 ∨ n = 32 ∨ n = 64 := by
      simpa only [Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem,
        decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] using hok
    rcases hm with rfl | rfl | rfl <;>
      exact armOpCore_bits (armBswap_wp pa d hc (trel1_inv hrel)) hwp
private theorem armOpCore_div {h : Host} {k n : Nat} (dk : ArmDivK)
    {pa pb d ci clob res s post} {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    (hc : armDivRemOpIns dk n pa pb d = some (ci, clob))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs (ts := [.bits n])
      ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]), r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) (pa, pb, ()) vs)
    (hval : P (res, ())) (hres : armDivEval dk vs.1 vs.2.1 = res) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg d), ()) P := by
  letI := h; rcases vs with ⟨va, vb, ⟨⟩⟩; have ⟨hpa, hpb⟩ := trel2_inv hrel
  have ⟨hga, hgb⟩ := arg2_gprs hargs
  exact armOpCore_bits (hres ▸ armDivRemOp_wp dk pa pb d hc (dst1_gpr hdsts) hga hgb hpa hpb) hval
private theorem armOpCore_mulw {h : Host} {k n : Nat} (isSigned : Bool)
    {pa pb dlo dhi ci clob s post} {vs : Tup Val [.bits n, .bits n]}
    {P : Tup Val [.bits n, .bits n] → Prop}
    (hc : armMulwOpIns isSigned n pa pb dlo dhi = some (ci, clob))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs (ts := [.bits n, .bits n])
      ((.gpr (.reg dlo), .gpr (.reg dhi), ()) : Tup (PDst Reg Empty ArmCond) [.bits n, .bits n]),
      r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : P (vs.1 * vs.2.1,
      if isSigned then (BitVec.ofInt (n + n) (vs.1.toInt * vs.2.1.toInt)).extractLsb' n n
      else BitVec.ofNat n (vs.1.toNat * vs.2.1.toNat / 2 ^ n), ())) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg dlo), .gpr (.reg dhi), ()) P := by
  letI := h; rcases vs with ⟨va, vb, ⟨⟩⟩; have ⟨hpa, hpb⟩ := trel2_inv hrel
  have ⟨hga, hgb⟩ := arg2_gprs hargs
  have hd : XRegOrSp.reg dlo ∉ armScratch ∧ XRegOrSp.reg dhi ∉ armScratch :=
    ⟨hdsts (.reg dlo) List.mem_cons_self,
     hdsts (.reg dhi) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  exact armFallsTo_of_wp (armWp_mono (armMulwOp_wp isSigned pa pb dlo dhi hc hga hgb hd hpa hpb)
    fun _ hx => ⟨⟨⟨hx.1.choose, hx.1.choose_spec.1.symm ▸ hwp, hx.1.choose_spec.2,
      fun {ht} => by cases ht⟩, hx.2.1⟩, hx.2.2⟩)
private theorem armOpCore_addcSubb {h : Host} {k n : Nat} {d cout ci clob val cval s post}
    {P : Tup Val [.bits n, .bool] → Prop}
    (hwp : @Program.wp h (emitClean ci) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool], rvs = (val, cval, ()) ∧
        TRel (armMach.PDstHolds s') (as := [.bits n, .bool]) (.gpr (.reg d), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool]) (.gpr (.reg d), cout, ()) ++ armScratch) [] clob)
      (fun _ _ => False) s) (hP : P (val, cval, ())) :
    ArmOpCoreGoal h k (emitClean ci) clob s post (.gpr (.reg d), cout, ()) P :=
  armFallsTo_of_wp (armWp_mono hwp fun _ hx =>
    ⟨⟨⟨hx.1.choose, hx.1.choose_spec.1.symm ▸ hP, hx.1.choose_spec.2,
      fun {ht} => by cases ht⟩, hx.2.1⟩, hx.2.2⟩)
private theorem armOpCore_prefetch {h : Host} {k : Nat} (hint : PrefetchHint)
    {pa : PArg Reg Empty ArmCond (.bits 64)} {ci clob s post} {vs : Tup Val [.bits 64]}
    {P : Tup Val [] → Prop}
    (hc : (armArgInIns .X16 pa).bind (fun x =>
        some (x.1 ++ [armIselInsI (.PRFM (armPrefetchOp hint)
          { base := .low (.reg x.2) .W64, off := .imm { imm := .int64 0, index := none } })],
          maskNone)) = some (ci, clob))
    (hrel : TRel (armMach.PArgHolds s) (pa, ()) vs) (hwp : P ()) :
    ArmOpCoreGoal h k (emitClean ci) clob s post () P := by
  letI := h; rcases vs with ⟨va, ⟨⟩⟩
  rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca, ra⟩, harg, hsome⟩
  rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, rfl⟩
  refine armFallsTo_of_wp ?_; rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgIn_wp (by decide) harg (trel1_inv hrel)) ?_
  rintro s1 ⟨_, hm1, _, hfr1⟩; refine _root_.Program.wp_singleton fun _ _ => ?_
  simp only [t_step_simp]
  refine Or.inl ⟨trivial, ⟨⟨(), hwp, .nil, fun {ht} => by cases ht⟩, hm1⟩,
    hfr1.weaken (fun r hr => by
      rcases List.mem_cons.mp hr with rfl | h0
      · exact x16_mem_scratch
      · exact (List.not_mem_nil h0).elim) (fun _ hf => hf) rfl⟩
private theorem le_of_width_guard {a b : Nat} {c : Bool} {α : Type} {o : Option α} {x : α}
    (h : (if !(c && Nat.ble a b) then none else o) = some x) : a ≤ b := by
  by_cases hok : (!(c && Nat.ble a b)) = true
  · rw [ite_eq_left hok] at h; exact (none_ne_some h).elim
  · exact Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp (not_not_eq_true hok)).2
private theorem armOpIns_zext_le {m n pa d ci clob} (hc : armZextOpIns m n pa d = some (ci, clob)) :
    m ≤ n := le_of_width_guard hc
private theorem armOpIns_sext_le {m n pa d ci clob} (hc : armSextOpIns m n pa d = some (ci, clob)) :
    m ≤ n := le_of_width_guard hc
private theorem armOpIns_trunc_le {m n pa d ci clob}
    (hc : armTruncOpIns m n pa d = some (ci, clob)) : n ≤ m := le_of_width_guard hc
private theorem gprD_bits_core {h : Host} {k n : Nat} {c : List Directive} {clob : FlagMask}
    {s : MachineData} {post : MachineState → Prop} {P : Tup Val [.bits n] → Prop}
    {dsts : Tup (PDst Reg Empty ArmCond) [.bits n]} {f : XReg → Option (List Instr × FlagMask)}
    {ci : List Instr}
    (hc : PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
      (fun r => XRegOrSp.casesOn r f none) (fun _ => none) (fun _ => none) = some (ci, clob))
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hreg : ∀ d, f d = some (ci, clob) →
      (∀ r ∈ tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bits n])
        (.gpr (.reg d), ()), r ∉ armScratch) →
      ArmOpCoreGoal h k c clob s post (.gpr (.reg d), ()) P) :
    ArmOpCoreGoal h k c clob s post dsts P := by
  rcases dsts with ⟨d, ⟨⟩⟩
  cases d with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => exact (none_ne_some hc).elim | reg d => exact hreg d hc hdsts
private theorem gprD_bool_core {h : Host} {k : Nat} {c : List Directive} {clob : FlagMask}
    {s : MachineData} {post : MachineState → Prop} {P : Tup Val [.bool] → Prop}
    {dsts : Tup (PDst Reg Empty ArmCond) [.bool]} {f : XReg → Option (List Instr × FlagMask)}
    {ci : List Instr}
    (hc : PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
      (fun r => XRegOrSp.casesOn r f none) (fun _ => none) (fun _ => none) = some (ci, clob))
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hreg : ∀ d, f d = some (ci, clob) →
      (∀ r ∈ tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bool])
        (.gpr (.reg d), ()), r ∉ armScratch) →
      ArmOpCoreGoal h k c clob s post (.gpr (.reg d), ()) P) :
    ArmOpCoreGoal h k c clob s post dsts P := by
  rcases dsts with ⟨d, ⟨⟩⟩
  cases d with
  | vec v => exact v.elim
  | flag _ => exact (none_ne_some hc).elim
  | gpr r => cases r with | SP => exact (none_ne_some hc).elim | reg d => exact hreg d hc hdsts
private theorem armOp_core {h : Host} {k : Nat} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armOp code pas dsts vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    ArmOpCoreGoal h k c clob s post dsts P := by
  letI := h; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in; clear hc_in
  let M (s' r' : List Ty) (co : OpCode s' r') :=
    ∀ (pas : Tup (PArg Reg Empty ArmCond) s') (dsts : Tup (PDst Reg Empty ArmCond) r')
      (vs : Tup Val s') (P : Tup Val r' → Prop),
      armOpIns co pas dsts vh = some (ci, clob) →
      (∀ r ∈ tupArgGprs pas, r ∉ armScratch) → (∀ r ∈ tupDstGprs dsts, r ∉ armScratch) →
      TRel (armMach.PArgHolds s) pas vs → co.wp vs P →
      ArmOpCoreGoal h k (emitClean ci) clob s post dsts P
  let n0 {s' r' : List Ty} {co : OpCode s' r'}
      (pas : Tup (PArg Reg Empty ArmCond) s') (dsts : Tup (PDst Reg Empty ArmCond) r')
      (vs : Tup Val s') (P : Tup Val r' → Prop) (hc : none = some (ci, clob))
      (_ : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (_ : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
      (_ : TRel (armMach.PArgHolds s) pas vs) (_ : co.wp vs P) :
      ArmOpCoreGoal h k (emitClean ci) clob s post dsts P := (none_ne_some hc).elim
  let n1 {α : Type} {s' r' : α → List Ty} {co : (a : α) → OpCode (s' a) (r' a)} (a : α) :=
    @n0 (s' a) (r' a) (co a)
  let n2 {α β : Type} {s' r' : α → β → List Ty} {co : (a : α) → (b : β) → OpCode (s' a b) (r' a b)}
      (a : α) (b : β) := @n0 (s' a b) (r' a b) (co a b)
  let n3 {α β ε : Type} {s' r' : α → β → ε → List Ty}
      {co : (a : α) → (b : β) → (c : ε) → OpCode (s' a b c) (r' a b c)} (a : α) (b : β) (c : ε) :=
    @n0 (s' a b c) (r' a b c) (co a b c)
  let onCopy (t : Ty) : M [t] [t] (.copy t) :=
    Ty.casesOn (motive := fun t => M [t] [t] (.copy t)) t
      (fun _ _ _ _ hc hargs hdsts hrel hwp => gprD_bool_core hc hdsts fun _ hd hd' =>
        armOpCore_bool (code := .copy .bool) hd hd' hargs hrel hwp)
      (fun _ _ _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd _ =>
        armOpCore_copyBits hd hrel hwp)
      (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
  let onBin (co : (t : Ty) → OpCode [t, t] [t])
      (f : (n : Nat) → PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
        XReg → Option (List Instr × FlagMask))
      (fb? : Option (Tup (PArg Reg Empty ArmCond) [.bool, .bool] → XReg →
        Option (List Instr × FlagMask)))
      (hfb : ∀ pas dsts vs P,
        (Option.casesOn fb? none fun fb =>
          PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask))
            dsts.1 (fun r => XRegOrSp.casesOn r (fb pas) none) (fun _ => none) (fun _ => none)) =
          some (ci, clob) →
        (∀ r ∈ tupArgGprs pas, r ∉ armScratch) → (∀ r ∈ tupDstGprs dsts, r ∉ armScratch) →
        TRel (armMach.PArgHolds s) pas vs → (co .bool).wp vs P →
        ArmOpCoreGoal h k (emitClean ci) clob s post dsts P)
      (hf : ∀ {n pas dsts vs P},
        (PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
          (fun r => XRegOrSp.casesOn r (f n pas.1 pas.2.1) none) (fun _ => none) (fun _ => none)) =
          some (ci, clob) →
        (∀ r ∈ tupArgGprs pas, r ∉ armScratch) → (∀ r ∈ tupDstGprs dsts, r ∉ armScratch) →
        TRel (armMach.PArgHolds s) pas vs → (co (.bits n)).wp vs P →
        ArmOpCoreGoal h k (emitClean ci) clob s post dsts P) (t : Ty) :=
    Ty.casesOn (motive := fun t => ∀ pas dsts vs P,
      (Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t, t] →
          Tup (PDst Reg Empty ArmCond) [t] → Option (List Instr × FlagMask)) t
        (fun pas dsts => Option.casesOn fb? none fun fb =>
          PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
            (fun r => XRegOrSp.casesOn r (fb pas) none) (fun _ => none) (fun _ => none))
        (fun n pas dsts => PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
          (fun r => XRegOrSp.casesOn r (f n pas.1 pas.2.1) none) (fun _ => none) (fun _ => none))
        (fun _ _ _ => none) (fun _ _ _ _ => none) pas dsts = some (ci, clob)) →
      (∀ r ∈ tupArgGprs pas, r ∉ armScratch) → (∀ r ∈ tupDstGprs dsts, r ∉ armScratch) →
      TRel (armMach.PArgHolds s) pas vs → (co t).wp vs P →
      ArmOpCoreGoal h k (emitClean ci) clob s post dsts P) t
      hfb (fun _ _ _ _ _ hc hargs hdsts hrel hwp => hf hc hargs hdsts hrel hwp)
      (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
  let onBinBits (co : (t : Ty) → OpCode [t, t] [t]) (f) (hf) :=
    onBin co f none (fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim) hf
  let onBinBB (co : (t : Ty) → OpCode [t, t] [t]) (f) (fb) (hfb) (hf) :=
    onBin co f (some fb) hfb hf
  refine @OpCode.casesOn M sig rs code onCopy
    (onBinBits .add (fun n pa pb d => armBinOpFlagsIns .add n pa pb d vh)
      fun hc hargs hdsts hrel hwp =>
        gprD_bits_core hc hdsts fun _ hd _ => armOpCore_binFlags .add hd hargs hrel hwp)
    (onBinBits .sub (fun n pa pb d => armBinOpFlagsIns .sub n pa pb d vh)
      fun hc hargs hdsts hrel hwp =>
        gprD_bits_core hc hdsts fun _ hd _ => armOpCore_binFlags .sub hd hargs hrel hwp)
    (onBinBits .mul (armBinOpIns .mul) fun hc hargs hdsts hrel hwp =>
      gprD_bits_core hc hdsts fun _ hd _ => armOpCore_binPlain .mul hd hargs hrel hwp)
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.neg t)) t
      (fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
        armOpCore_bits (armNegOp_wp pas.1 d hd (trel1_inv hrel)) hwp)
      (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim))
    (onBinBB .and (fun n pa pb d => armBinOpFlagsIns .and n pa pb d vh) (armBoolOpIns (.and .bool))
      (fun _ _ _ _ hc hargs hdsts hrel hwp => gprD_bool_core hc hdsts fun _ hd hd' =>
        armOpCore_bool (code := .and .bool) hd hd' hargs hrel hwp)
      (fun hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd _ =>
        armOpCore_binFlags .and hd hargs hrel hwp))
    (onBinBB .or (armBinOpIns .or) (armBoolOpIns (.or .bool))
      (fun _ _ _ _ hc hargs hdsts hrel hwp => gprD_bool_core hc hdsts fun _ hd hd' =>
        armOpCore_bool (code := .or .bool) hd hd' hargs hrel hwp)
      (fun hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd _ =>
        armOpCore_binPlain .or hd hargs hrel hwp))
    (onBinBB .xor (armBinOpIns .xor) (armBoolOpIns (.xor .bool))
      (fun _ _ _ _ hc hargs hdsts hrel hwp => gprD_bool_core hc hdsts fun _ hd hd' =>
        armOpCore_bool (code := .xor .bool) hd hd' hargs hrel hwp)
      (fun hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd _ =>
        armOpCore_binPlain .xor hd hargs hrel hwp))
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.not t)) t
      (fun _ _ _ _ hc hargs hdsts hrel hwp => gprD_bool_core hc hdsts fun _ hd hd' =>
        armOpCore_bool (code := .not .bool) hd hd' hargs hrel hwp)
      (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
        armOpCore_bits (armNotOp_wp pas.1 d hd (trel1_inv hrel)) hwp)
      (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)) n2
    (onBinBits .shl (armShiftOpIns .shl) fun {_ pas _ _ _} hc hargs hdsts hrel hwp =>
      gprD_bits_core hc hdsts fun d hd _ =>
        let ⟨hpa, hpb⟩ := trel2_inv hrel; let ⟨hga, hgb⟩ := arg2_gprs hargs
        armOpCore_bits (armShiftOp_wp .shl pas.1 pas.2.1 d hd hga hgb hpa hpb) hwp)
    (onBinBits .lshr (armShiftOpIns .lshr) fun {_ pas _ _ _} hc hargs hdsts hrel hwp =>
      gprD_bits_core hc hdsts fun d hd _ =>
        let ⟨hpa, hpb⟩ := trel2_inv hrel; let ⟨hga, hgb⟩ := arg2_gprs hargs
        armOpCore_bits (armShiftOp_wp .lshr pas.1 pas.2.1 d hd hga hgb hpa hpb) hwp)
    (onBinBits .ashr (armShiftOpIns .ashr) fun {_ pas _ _ _} hc hargs hdsts hrel hwp =>
      gprD_bits_core hc hdsts fun d hd _ =>
        let ⟨hpa, hpb⟩ := trel2_inv hrel; let ⟨hga, hgb⟩ := arg2_gprs hargs
        armOpCore_bits (armShiftOp_wp .ashr pas.1 pas.2.1 d hd hga hgb hpa hpb) hwp)
    (onBinBits .rotl (armRotOpIns true) fun {_ pas _ _ _} hc hargs hdsts hrel hwp =>
      gprD_bits_core hc hdsts fun d hd _ =>
        let ⟨hpa, hpb⟩ := trel2_inv hrel; let ⟨hga, hgb⟩ := arg2_gprs hargs
        armOpCore_bits (armRotOp_wp true pas.1 pas.2.1 d hd hga hgb hpa hpb) hwp)
    (onBinBits .rotr (armRotOpIns false) fun {_ pas _ _ _} hc hargs hdsts hrel hwp =>
      gprD_bits_core hc hdsts fun d hd _ =>
        let ⟨hpa, hpb⟩ := trel2_inv hrel; let ⟨hga, hgb⟩ := arg2_gprs hargs
        armOpCore_bits (armRotOp_wp false pas.1 pas.2.1 d hd hga hgb hpa hpb) hwp)
    (fun _ pas _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd hd' =>
      let ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; let ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
      armOpCore_bits (by
        have hf := armFunnelOp_wp true pas.1 pas.2.1 pas.2.2.1 d hd (dst1_gpr hd')
          hga hgb hgc hpa hpb hpc
        dsimp only [FunnelGoal] at hf; simp only [↓reduceIte] at hf; exact hf) hwp)
    (fun _ pas _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd hd' =>
      let ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; let ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
      armOpCore_bits (by
        have hf := armFunnelOp_wp false pas.1 pas.2.1 pas.2.2.1 d hd (dst1_gpr hd')
          hga hgb hgc hpa hpb hpc
        dsimp only [FunnelGoal] at hf; simp only [Bool.false_eq_true, ↓reduceIte] at hf
        exact hf) hwp)
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.bswap t)) t
      (fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd _ =>
        armOpCore_bswap hd hrel hwp)
      (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim))
    (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armBitOp_wp .clz pas.1 d hd (trel1_inv hrel)) hwp)
    (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armBitOp_wp .cls pas.1 d hd (trel1_inv hrel)) hwp)
    (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armBitOp_wp .rbit pas.1 d hd (trel1_inv hrel)) hwp)
    (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armBitOp_wp .ctz pas.1 d hd (trel1_inv hrel)) hwp) n1
    (fun o t m hm => by
      subst hm; exact Ty.casesOn (motive := fun t => M [t, t] [t.mask] (.cmp o t t.mask rfl)) t
        (fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
        (fun _ pas dsts vs _ hc hargs hdsts hrel hwp =>
          let ⟨hpa, hpb⟩ := trel2_inv hrel; let ⟨hga, hgb⟩ := arg2_gprs hargs
          armFallsTo_of_wp (armWp_mono
            (armCmpOp_wp o pas.1 pas.2.1 dsts.1 hc hga hgb hdsts hpa hpb) fun _ hx =>
              ⟨⟨⟨(o.evalBits vs.1 vs.2.1, ()), hwp, .cons hx.1 .nil,
                fun {ht} => by cases ht⟩, hx.2.2.1⟩, hx.2.2.2⟩))
        (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
        (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim))
    (fun t => Ty.casesOn (motive := fun t => M [.bool, t, t] [t] (.select t)) t
      (fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ pas _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
        let ⟨hpc, hpa, hpb⟩ := trel3_inv hrel; let ⟨hgc, hga, hgb⟩ := arg3_gprs hargs
        armOpCore_bits (armSelectOp_wp pas.1 pas.2.1 pas.2.2.1 d hd hga hgb hgc hpc hpa hpb) hwp)
      (fun _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
      (fun _ _ _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)) (fun _ _ _ => n0)
    (fun _ _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armZextOp_wp pas.1 d hd (trel1_inv hrel) (armOpIns_zext_le hd)) hwp)
    (fun _ _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armSextOp_wp pas.1 d hd (trel1_inv hrel) (armOpIns_sext_le hd)) hwp)
    (fun _ _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armTruncOp_wp pas.1 d hd (trel1_inv hrel) (armOpIns_trunc_le hd)) hwp)
    (fun _ pas _ _ _ hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun d hd _ =>
      armOpCore_bits (armOfBoolOp_wp pas.1 d hd (trel1_inv hrel)) hwp)
    (fun _ pas dsts _ _ hc hargs _ hrel hwp => by
      rcases dsts with ⟨⟨d | _⟩ | vr, cout, _⟩
      · have ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; have ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
        exact armOpCore_addcSubb
          (armAddcOp_wp pas.1 pas.2.1 pas.2.2.1 d cout vh hc hga hgb hgc hpa hpb hpc) hwp
      · exact (none_ne_some hc).elim
      · exact vr.elim)
    (fun _ pas dsts _ _ hc hargs _ hrel hwp => by
      rcases dsts with ⟨⟨d | _⟩ | vr, cout, _⟩
      · have ⟨hpa, hpb, hpc⟩ := trel3_inv hrel; have ⟨hga, hgb, hgc⟩ := arg3_gprs hargs
        exact armOpCore_addcSubb
          (armSubbOp_wp pas.1 pas.2.1 pas.2.2.1 d cout vh hc hga hgb hgc hpa hpb hpc) hwp
      · exact (none_ne_some hc).elim
      · exact vr.elim)
    (fun _ _ dsts _ _ hc hargs hdsts hrel hwp => by
      rcases dsts with ⟨⟨dlo | _⟩ | vr, ⟨dhi | _⟩ | vr2, _⟩ <;> first
        | exact armOpCore_mulw false hc hargs hdsts hrel hwp
        | exact (none_ne_some hc).elim | exact vr.elim | exact vr2.elim)
    (fun _ _ dsts _ _ hc hargs hdsts hrel hwp => by
      rcases dsts with ⟨⟨dlo | _⟩ | vr, ⟨dhi | _⟩ | vr2, _⟩ <;> first
        | exact armOpCore_mulw true hc hargs hdsts hrel hwp
        | exact (none_ne_some hc).elim | exact vr.elim | exact vr2.elim)
    (fun _ _ _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .udiv hd hargs hd' hrel hwp.2 (by
        simp only [armDivEval, beq_false_of_ne hwp.1, Bool.false_eq_true, ↓reduceIte]))
    (fun _ _ _ vs _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .sdiv hd hargs hd' hrel hwp.2 (by
        have hb0 : vs.2.1 ≠ 0 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hwp.1).1
        simp only [armDivEval, beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]))
    (fun _ _ _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .urem hd hargs hd' hrel hwp.2 rfl)
    (fun _ _ _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .srem hd hargs hd' hrel hwp.2 rfl)
    (fun _ _ _ vs _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .udiv hd hargs hd' hrel hwp
        (by by_cases h0 : vs.2.1 = 0 <;> simp [armDivEval, h0]))
    (fun _ _ _ vs _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .sdiv hd hargs hd' hrel hwp
        (by by_cases h0 : vs.2.1 = 0 <;> simp [armDivEval, h0]))
    (fun _ _ _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .urem hd hargs hd' hrel hwp rfl)
    (fun _ _ _ _ _ hc hargs hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd hd' =>
      armOpCore_div .srem hd hargs hd' hrel hwp rfl) n2 n2
    (fun t u htu => by
      cases t with
      | bits m => cases u with
        | bits n =>
          have hmn : m = n := htu; subst hmn
          exact fun pas dsts vs P hc _ hdsts hrel hwp => gprD_bits_core hc hdsts fun _ hd _ => by
            rw [Bool.and_self] at hd
            exact armOpCore_copyBits hd hrel
              (by dsimp only [OpCode.wp, toBits, ofBits] at hwp; simpa using hwp)
        | _ => exact fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim
      | _ => exact fun _ _ _ _ hc _ _ _ _ => (none_ne_some hc).elim)
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2 (fun hint _ _ _ _ hc _ _ hrel hwp => armOpCore_prefetch hint hc hrel hwp)
    (fun t pas dsts vs P hc hargs hdsts hrel hwp => onCopy t pas dsts vs P hc hargs hdsts hrel hwp)
    pas dsts vs P hc hargs hdsts hrel hwp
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
        armMach.mem s' = armMach.mem s) post :=
  (armOp_core hc_in hargs hdsts hrel hwp).conseq fun _ hx _ =>
    ⟨⟨hx.1.choose, hx.1.choose_spec.1, hx.1.choose_spec.2.1⟩, hx.2⟩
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
  subst hdst
  cases rd with
  | SP => cases _hz
  | reg d =>
    have hdg : ∀ r ∈ tupDstGprs (R := Reg) (V := Empty) (C := ArmCond) (ts := [.bits 32])
        (.gpr (.reg d), ()), r ∉ armScratch := fun r hr => by
      rcases List.mem_cons.mp hr with rfl | h0
      · exact hrd
      · exact False.elim (List.not_mem_nil h0)
    exact (armOp_core hc_in hargs hdg hrel hwp).conseq fun _ hx _ =>
      ⟨⟨hx.1.choose.1, hx.1.choose_spec.1, hx.1.choose_spec.2.2 (ht := rfl) rfl⟩, hx.2⟩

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
      · rcases Nat.lt_or_gt_of_ne hik with h | h
        · simp [Nat.not_le.mpr h]
        · simp [BitVec.getLsbD_one, Nat.sub_ne_zero_of_lt h]
    simp [hzero]
  · have hne : v &&& (1#n <<< k) ≠ 0#n := by
      intro heq
      have hg := congrArg (fun z => z.getLsbD k) heq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
        Nat.lt_irrefl, Bool.true_and, Nat.sub_self, BitVec.getLsbD_one,
        Nat.lt_of_le_of_lt (Nat.zero_le k) hk, Bool.and_true, hbit, BitVec.getLsbD_zero] at hg
      cases hg
    simp [hne]
private theorem bv64_and_low32_eq_zero (v : BitVec 64) :
    (v &&& BitVec.ofNat 64 0xFFFFFFFF == 0#64) = (v.setWidth 32 == 0#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have hmaskBit : ∀ i < 64, (BitVec.ofNat 64 0xFFFFFFFF).getLsbD i = decide (i < 32) := by
    intro i hi; rw [BitVec.getLsbD]
    simp only [BitVec.toNat_ofNat, show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
  constructor
  · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun z => z.getLsbD i) h0
    simp only [BitVec.getLsbD_and, hmaskBit i (Nat.lt_trans hi (by decide)), hi, decide_true,
      Bool.and_true, BitVec.getLsbD_zero] at hb
    simp [hi, hb]
  · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, hmaskBit i hi, BitVec.getLsbD_zero]
    by_cases h32 : i < 32
    · have hb := congrArg (fun z => z.getLsbD i) h0
      simp only [BitVec.getLsbD_setWidth, h32, decide_true, Bool.true_and,
        BitVec.getLsbD_zero] at hb
      simp [h32, hb]
    · simp [h32]
private theorem evalBits_eq_ne_zero {n : Nat} (neg : Bool) (v : BitVec n) :
    (if neg then CmpOp.ne else CmpOp.eq).evalBits v 0#n =
      (if neg then v != 0#n else v == 0#n) := by
  cases neg <;> (dsimp only [CmpOp.evalBits]; rw [Bool.eq_iff_iff]; simp)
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
  by_cases hnBad : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hnBad] at hcins; exact (none_ne_some hcins).elim
  · rw [ite_eq_right hnBad] at hcins
    have hn_mem' : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by
      simpa only [Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false] using hnBad
    have hle64 : n ≤ 64 := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> decide
    have hnw : n ≤ (armWidthOf n).bits := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> decide
    cases r with
    | SP => exact (none_ne_some hcins).elim
    | reg x =>
      have hvx : (s.regs.getXReg x).toBitVec.setWidth n = v := by
        simpa [GprHolds, armMach, get_reg, hle64] using hv
      cases hsb : armSingleBit? n mask with
      | none =>
        rw [hsb] at hcins; dsimp only at hcins
        by_cases hlow32 : (n == 64 && mask == BitVec.ofNat n 0xFFFFFFFF) = true
        · rw [ite_eq_left hlow32] at hcins
          rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
          have ⟨hn64, hmk⟩ := Bool.and_eq_true _ _ |>.mp hlow32
          obtain rfl : n = 64 := beq_iff_eq.mp hn64; obtain rfl := beq_iff_eq.mp hmk
          simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
          have hrun :=
            hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
          have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits
              (v &&& BitVec.ofNat 64 0xFFFFFFFF) 0#64 =
              (if neg then (s.regs.getXReg x).toBitVec.setWidth 32 != 0#32
               else (s.regs.getXReg x).toBitVec.setWidth 32 == 0#32) := by
            rw [evalBits_eq_ne_zero, ← hvx, BitVec.setWidth_eq]
            cases neg <;> simp [bne, bv64_and_low32_eq_zero]
          exact eval_cbz_cbnz .W32 neg x l hc hl
            ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
        · rw [ite_eq_right hlow32] at hcins
          by_cases hfull : ((n == 32 || n == 64) && mask == ~~~0#n) = true
          · rw [ite_eq_left hfull] at hcins
            rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
            have ⟨hn3264, hmk⟩ := Bool.and_eq_true _ _ |>.mp hfull
            obtain rfl := beq_iff_eq.mp hmk
            have hn3264' : n = 32 ∨ n = 64 := by
              simpa only [Bool.or_eq_true, beq_iff_eq] using hn3264
            simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
            have hrun :=
              hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
            have handAll : v &&& ~~~0#n = v := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
            have goFull : ∀ (rw : RegWidth) (hEq : n = rw.bits),
                [ins (if neg then .CBNZ (zr x rw) l else .CBZ (zr x rw) l)].IsInfixAt Host.prog k →
                armMach.Run h k s post := by
              rintro rw rfl hinf
              have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& ~~~0#rw.bits)
                  0#rw.bits = (if neg then (s.regs.getXReg x).toBitVec.setWidth rw.bits != 0#rw.bits
                    else (s.regs.getXReg x).toBitVec.setWidth rw.bits == 0#rw.bits) := by
                rw [handAll, hvx, evalBits_eq_ne_zero]
              exact eval_cbz_cbnz rw neg x l hinf hl
                ⟨fun ht => hrun.1 (hev.trans ht), fun hf => hrun.2 (hev.trans hf)⟩
            rcases hn3264' with rfl | rfl
            · exact goFull .W32 rfl hc
            · exact goFull .W64 rfl hc
          · rw [ite_eq_right hfull] at hcins; exact (none_ne_some hcins).elim
      | some bit =>
        rw [hsb] at hcins
        rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
        have hfind : (List.range n).find? (fun k => mask == (1#n <<< k)) = some bit := hsb
        have hlt : bit < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hmask : mask = 1#n <<< bit :=
          beq_iff_eq.mp (find?_some_prop (fun k => mask == (1#n <<< k)) hfind)
        have hbw : bit < (armWidthOf n).bits := Nat.lt_of_lt_of_le hlt hnw
        have hbit : ((s.regs.getXReg x).toBitVec.setWidth (armWidthOf n).bits).getLsbD bit =
            v.getLsbD bit := by
          rw [← hvx, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]; simp [hlt, hbw]
        have hrun :=
          hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
        have hev : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n =
            (if neg then v.getLsbD bit else !v.getLsbD bit) := by
          rw [hmask, evalBits_eq_ne_zero, bne, bv_and_singleBit_eq_zero hlt v]
          cases neg <;> simp
        refine eval_tbz_tbnz (armWidthOf n) neg x bit l hbw hc hl
          ⟨fun ht => hrun.1 (hev.trans (hbit ▸ ht)), fun hf => hrun.2 (hev.trans (hbit ▸ hf))⟩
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
        fun _ hx _ => ⟨⟨hx.1.choose, hx.1.choose_spec.1, ⟨by decide, hx.1.choose_spec.2⟩⟩, hx.2⟩
  · exact armOp_zext_non32_fallsTo ht hz hc hargs hrd hrel hwp
private theorem opCode_cmp_inj {co co' : CmpOp} {w : Nat}
    (h : OpCode.cmp co (.bits w) .bool rfl = OpCode.cmp co' (.bits w) .bool rfl) : co = co' := by
  cases h; rfl
private theorem armOpScr_spec {fn} {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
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
      subst ht; cases hdr; exact armOp_zext hz hop hargs (hdsts rd List.mem_cons_self) hrel hwp)
    hc hargs hdsts hscr hrel hwp
  by_cases hcmp : ∃ co w, ∃ h1 : sig = [.bits w, .bits w], ∃ h2 : rs = [.bool],
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)
  · rcases hcmp with ⟨co, w, h1, h2, he⟩; subst h1 h2 he
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; have ⟨hga0, hgb0⟩ := arg2_gprs hargs
    have hga : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch :=
      fun r hr => (List.mem_append.mp hr).elim (hga0 r) (hgb0 r)
    have hgd : ∀ r ∈ pd.gprs, r ∉ armScratch := fun r hr => hdsts r (List.mem_append_left _ hr)
    cases hlf : armGpr.cmpFlagsOut? co w pa pb pd with
    | none =>
      exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun _ hx _ =>
        ⟨⟨hx.1.choose, hx.1.choose_spec.1, hx.1.choose_spec.2,
          fun {co' w' pa' pb' pd' lf'} {h1' _ he'} hpa' hpb' hl' => by
            obtain rfl : w = w' := Ty.bits.inj (List.cons.inj h1').1
            obtain rfl : co = co' := opCode_cmp_inj he'
            cases hpa'; cases hpb'; rw [hlf] at hl'; exact (none_ne_some hl').elim⟩, hx.2⟩
    | some lf =>
      rw [tupDstGprs_cons, tupDstGprs_nil, List.append_nil]
      exact (@armCmpFlagsOut_spec h k co w pa pb pd lf vh c' cl' va vb s post hlf hop
        hga hgd hpa hpb).conseq fun _ hx _ =>
          ⟨⟨(co.evalBits va vb, ()), hwp, .cons hx.1 .nil,
            fun {co' w' pa' pb' pd' lf'} {h1' _ he'} hpa' hpb' hl' => by
              obtain rfl : w = w' := Ty.bits.inj (List.cons.inj h1').1
              obtain rfl : co = co' := opCode_cmp_inj he'
              cases hpa'; cases hpb'; rw [hlf] at hl'; cases Option.some.inj hl'; exact hx.2.1⟩,
            hx.2.2⟩
  · exact (armOp_spec hop hargs hdsts hrel hwp).conseq fun _ hx _ =>
      ⟨⟨hx.1.choose, hx.1.choose_spec.1, hx.1.choose_spec.2,
        fun {co w pa pb pd lf} {h1 h2 he} _ _ _ => absurd ⟨co, w, h1, h2, he⟩ hcmp⟩, hx.2⟩
private theorem armCmpMemTailIns_sp_none {co : CmpOp} {w : Nat} {pd : PDst Reg Empty ArmCond .bool}
    {setup : List Instr} {addr : AddrExpr} {ci : List Instr} {cl : FlagMask}
    (ht : armCmpMemTailIns co w setup addr (.gpr .SP) pd = some (ci, cl)) : False := by
  dsimp only [armCmpMemTailIns] at ht
  have hbad : ∀ {ld : Option Instr},
      (ld.bind fun ldDir =>
        if armCmpMemSwapped co pd = true then
          (armCmpMemSwapSeq (armIsSignedCmp co) w (.gpr .SP)).bind fun sq =>
            armCmpSeqFinish (setup ++ [ldDir] ++ sq) (armCmpCond co.swap) pd
        else
          (none : Option (List Instr)).bind fun cmpSeq =>
            armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) (armCmpCond co) pd) =
      some (ci, cl) → False := fun h => by
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h'⟩
    by_cases hsw : armCmpMemSwapped co pd = true
    · rw [ite_eq_left hsw] at h'; rcases Option.bind_eq_some_iff.mp h' with ⟨_, hsq, _⟩
      exact none_ne_some hsq
    · rw [ite_eq_right hsw] at h'; exact none_ne_some h'
  by_cases hnar : ((w == 8 || w == 16) && armIsSignedCmp co) = true
  · rw [ite_eq_left hnar] at ht; exact hbad ht
  · rw [ite_eq_right hnar] at ht; exact hbad ht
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
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci, cl'⟩, hci, _⟩
    dsimp only [armCmpMemIns] at hci
    rcases Option.map_eq_some_iff.mp hci with ⟨⟨ci', cl'', _, _⟩, hci, _⟩
    dsimp only [armCmpMemAddrScrIns] at hci
    have hw : [8, 16, 32, 64].contains w = true := by
      by_cases hbad : (![8, 16, 32, 64].contains w) = true
      · rw [ite_eq_left hbad] at hci; exact (none_ne_some hci).elim
      · exact not_not_eq_true hbad
    rw [ite_eq_right (by rw [hw]; decide)] at hci
    have hsp : pb ≠ .gpr .SP := fun h => by
      subst h
      rcases Option.bind_eq_some_iff.mp hci with ⟨sc', _, hci'⟩
      by_cases hnv : (!armAddrValid sc' a) = true
      · rw [ite_eq_left hnv] at hci'; exact none_ne_some hci'
      · rw [ite_eq_right hnv] at hci'
        rcases Option.bind_eq_some_iff.mp hci' with ⟨⟨_, _⟩, htail, _⟩
        exact armCmpMemTailIns_sp_none htail
    change armCmpMemFlagsOut? co pd = some lhsFirst at hfl
    dsimp only [armCmpMemFlagsOut?] at hfl
    dsimp only [armCmpMemFlagsOut]
    have hsgnT : armIsSignedCmp co = true := by
      cases hs : armIsSignedCmp co
      · rw [hs] at hfl; exact (none_ne_some hfl).elim
      · rfl
    rw [ite_eq_right (by rw [hsgnT]; decide)] at hfl
    rw [ite_eq_right (by rw [hw]; decide), ite_eq_right (by rw [hsgnT]; simp)]
    cases pd with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => exact (none_ne_some hfl).elim
      | reg _ =>
        cases pb with
        | vec v => exact v.elim
        | imm _ => exact hfl
        | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => exact hfl
    | flag cf =>
      dsimp only at hfl ⊢
      by_cases hcf : (cf == armCmpCond co) = true
      · rw [ite_eq_left hcf] at hfl
        cases pb with
        | vec v => exact v.elim
        | imm _ => dsimp only; rw [Bool.true_and, ite_eq_left hcf]; exact hfl
        | gpr r' => cases r' with
          | SP => exact absurd rfl hsp
          | reg _ => dsimp only; rw [Bool.true_and, ite_eq_left hcf]; exact hfl
      · rw [ite_eq_right hcf] at hfl; exact (none_ne_some hfl).elim
  exact armCmpMem_flags_spec hfl' hc hargs hd hload hpb
private theorem armMulAdd_wp [Host] (rw : RegWidth) (isSub : Bool) (n m a d : XReg)
    (vn vm va : BitVec rw.bits) {s : MachineData}
    (hgn : (s.regs.getXReg n).toBitVec.setWidth rw.bits = vn)
    (hgm : (s.regs.getXReg m).toBitVec.setWidth rw.bits = vm)
    (hga : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va) :
    _root_.Program.wp (emitClean [if isSub then
        armIselInsI (.MSUB (zr d rw) (zr n rw) (zr m rw) (zr a rw))
      else armIselInsI (.MADD (zr d rw) (zr n rw) (zr m rw) (zr a rw))])
      (fun s' =>
        (let res : BitVec rw.bits := if isSub then va - vn * vm else va + vn * vm
         GprHolds (armMach.getGpr s' (.reg d)) (.bits rw.bits) res ∧
         (rw.bits = 32 → armGpr.zeroUpper32MulAdd = true →
           armMach.getGpr s' (.reg d) = res.setWidth 64) ∧
         armMach.mem s' = armMach.mem s) ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have finish : ∀ (res : BitVec rw.bits) s', s' = wr s d (res.setWidth 64) →
      (GprHolds (get s' (.reg d)) (.bits rw.bits) res ∧
        (rw.bits = 32 → True → get s' (.reg d) = res.setWidth 64) ∧ s'.dmem = s.dmem) ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone := by
    rintro res _ rfl
    refine ⟨⟨⟨hw64, by cases rw <;> simp [get_wr_same, RegWidth.bits, MemWidth.bits]⟩,
      fun h32 _ => by cases rw <;> (try cases h32); simp [get_wr_same], rfl⟩,
      frame_wr d _ List.mem_cons_self maskNone⟩
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    exact armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va + vn * vm).setWidth 64))
      fun {_} p next jmp Q hk => by
        cases rw <;> (
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hgn hgm hga ⊢
          rw [hgn, hgm, hga, BitVec.add_comm]; exact hk _ rfl)) (finish (va + vn * vm))
  · simp only [↓reduceIte, emitClean_cons, emitClean_nil]
    exact armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va - vn * vm).setWidth 64))
      fun {_} p next jmp Q hk => by
        cases rw <;> (
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hgn hgm hga ⊢
          rw [hgn, hgm, hga]; exact hk _ rfl)) (finish (va - vn * vm))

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
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hc
  dsimp only [armMulAddIns] at hci
  by_cases hwBad : (!(w == 32 || w == 64)) = true
  · rw [ite_eq_left hwBad] at hci; exact (none_ne_some hci).elim
  · rw [ite_eq_right hwBad] at hci
    have hw : w = 32 ∨ w = 64 := by
      simpa only [Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] using hwBad
    cases rn with | SP => exact (none_ne_some hci).elim | reg n =>
    cases rm with | SP => exact (none_ne_some hci).elim | reg m =>
    cases ra with | SP => exact (none_ne_some hci).elim | reg a =>
    cases rd with | SP => exact (none_ne_some hci).elim | reg d =>
    rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
    letI := h
    rcases hw with rfl | rfl
    · exact armFallsTo_of_wp (armMulAdd_wp .W32 isSub n m a d vn vm va hrn.2 hrm.2 hra.2)
    · exact armFallsTo_of_wp (armMulAdd_wp .W64 isSub n m a d vn vm va hrn.2 hrm.2 hra.2)
private theorem armOfBitfieldOp_eval (op : BitfieldOp) {w : Nat} (x : BitVec w) (lsb width : Nat) :
    (armOfBitfieldOp op).eval x lsb width = op.eval x lsb width := by
  cases op <;> try rfl
  all_goals
    dsimp only [armOfBitfieldOp, ArmBitfieldOp.eval, BitfieldOp.eval]
    rw [← take_zeroExtend_eq_and_armLowMask, bitvec_take_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
private theorem armAluShift_eval (sh : AluShift) {w : Nat} (v : BitVec w) (k : Nat) :
    (armAluShift sh).eval v k = sh.eval v k := by cases sh <;> rfl
private theorem armShiftInvAluHook_eq_some {w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb sh n rd c clob} (hc : armShiftInvAluHook w code ra rb sh n rd = some (c, clob)) :
    armShiftedInvBitwise? w code ra rb (armAluShift sh) n rd = some (c, clob) := by
  dsimp only [armShiftInvAluHook] at hc
  cases hop : armInvBitwiseOfOpCode? code with
  | none => rw [hop] at hc; exact (none_ne_some hc).elim
  | some op =>
    rw [hop] at hc
    cases op with | bic | eon => exact (none_ne_some hc).elim | orn => exact hc
private theorem armShiftInvAluHook_spec {fn h k w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb sh n rd c clob va vb s post} (hf : armGpr.shiftInvAlu? = some fn)
    (hc : fn w code ra rb sh n rd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hrb : rb ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hgb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => code.wp (va, ~~~(sh.eval vb n), ()) (fun (res, ()) =>
        GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armGpr.zeroUpper32ShiftInvAlu = true →
          armMach.getGpr s' rd = res.setWidth 64)) ∧ armMach.mem s' = armMach.mem s) post := by
  cases hf; have hc' := armShiftInvAluHook_eq_some hc; rw [← armAluShift_eval sh vb n]
  by_cases hw32 : w = 32
  · subst hw32
    exact fun hinf hpost =>
      armShiftedInvBitwise_zero32 h code ra rb (armAluShift sh) n rd c clob hc' s va vb hga hgb
        post hinf fun s' hx hfr => hpost s' ⟨OpCode.wp_mono code _ (fun _ hres =>
          ⟨AbiGprHolds.toGprHolds ⟨by decide, hres⟩, fun _ _ => hres⟩) hx.1, hx.2.1⟩ hfr
  · exact fun hinf hpost =>
      armShiftedInvBitwise_spec h code ra rb (armAluShift sh) n rd c clob hc' s va vb hga hgb
        post hinf fun s' hx hfr => hpost s' ⟨OpCode.wp_mono code _ (fun _ hres =>
          ⟨hres, fun hw => absurd hw hw32⟩) hx.1, hx.2.1⟩ hfr
private theorem armShiftTestHook_spec {fn h k neg w ra rb sh n lhsShift pd c clob va vb s post}
    (hf : armGpr.shiftTest? = some fn) (hc : fn neg w ra rb sh n lhsShift pd = some (c, clob))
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
  cases hf; dsimp only; rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedTest_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb hga hgb post
      hinf fun s' hx hfr => hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩ hfr
private theorem armShiftCmnZeroHook_spec {fn h k o w ra rb sh n lhsShift pd c clob va vb s post}
    (hf : armGpr.shiftCmnZero? = some fn) (hc : fn o w ra rb sh n lhsShift pd = some (c, clob))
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
  cases hf; dsimp only; rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedCmnZero_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb hga hgb post
      hinf fun s' hx hfr => hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2.1, hx.2.2.2⟩ hfr
private theorem armCmnImmZeroHook_spec {fn h k o w ra imm pd c clob va s post}
    (hf : armGpr.cmnImmZero? = some fn) (hc : fn o w ra imm pd = some (c, clob))
    (_hra : ra ∉ armScratch) (_hpd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hga : GprHolds (armMach.getGpr s ra) (.bits w) va) :
    let res := o.evalBits (va + imm) 0#w
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd res ∧
        (armGpr.zeroExtBoolCmp = true →
          ∀ rd, pd = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (va + imm) 0#w true ∧ armMach.mem s' = armMach.mem s) post := by
  cases hf
  exact fun hinf hpost =>
    armCmnImmZero_spec h ra imm pd c clob hc s va hga post hinf fun s' hx hfr =>
      hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2.1, hx.2.2.2⟩ hfr
private theorem armShiftCmnNegEqNeHook_spec
    {fn h k o w ra rb sh n lhsShiftNeg pd c clob va vb s post}
    (ho : o = .eq ∨ o = .ne) (hf : armGpr.shiftCmnNegEqNe? = some fn)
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
  cases hf; dsimp only [armShiftCmnNegEqNeHook] at hc
  rw [ite_eq_left (by rcases ho with rfl | rfl <;> rfl)] at hc; dsimp only
  rw [← armAluShift_eval sh va n, ← armAluShift_eval sh vb n]
  exact fun hinf hpost =>
    armShiftedCmnNeg_eqNe_spec h ho ra rb (armAluShift sh) n lhsShiftNeg pd c clob hc s va vb
      hga hgb post hinf fun s' hx hfr => hpost s' ⟨hx.1, fun _ => hx.2.1, hx.2.2⟩ hfr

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
      fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.2.2⟩)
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
  mulHi_spec := fun hf hc => by cases hf; exact armMulHi_spec hc
  storeScr_spec := fun hf hc => by cases hf; exact armStoreScr_spec hc
  storeZextIdxScr_spec := fun hf hc => by cases hf; exact armStoreZextIdxScr_spec hc
  loadScr_spec := fun hf hc => by cases hf; exact armLoadScr_spec hc
  loadZextIdxScr_spec := fun hf hc => by cases hf; exact armLoadZextIdxScr_spec hc
  opScr_spec := @armOpScr_spec
  ccmp_spec := fun hf hc _ hpa hpb => by cases hf; exact armCcmp_spec hc hpa hpb
  selectNeg_spec := fun hf hc _ _ _ hpc hrx => by cases hf; exact armSelectNeg_spec hc hpc hrx
  cmpZeroMemJcc_spec hf hc := by cases hf; exact armCmpZeroMemJcc_spec hc
  cmpZeroMemZextIdxJcc_spec hf hc := by cases hf; exact armCmpZeroMemZextIdxJcc_spec hc
  opZ_spec hf hc := by cases hf; exact armOpZ_spec hc
  opZ_zext _ hf hc := by cases hf; exact armOpZ_zext hc
  bitfield_spec := fun {fn h k op w rn lsb width rd c clob vx s post} hf hc _ _ hrn => by
    cases hf; dsimp only; rw [← armOfBitfieldOp_eval op vx lsb width]
    exact @armBitfield_spec h k w (armOfBitfieldOp op) rn lsb width rd c clob vx s post hc hrn
  selectExt_spec := fun {fn h k isInv n pc ra rb opFirst rd c clob vc va vb s post}
      hf hc _ _ _ _ hpc hra hrb => by
    cases hf; cases isInv
    · exact @armSelectInc_spec h k n pc ra rb opFirst rd c clob vc va vb s post hc hpc hra hrb
    · exact @armSelectInv_spec h k n pc ra rb opFirst rd c clob vc va vb s post hc hpc hra hrb
  shiftInvAlu_spec := @armShiftInvAluHook_spec; shiftTest_spec := @armShiftTestHook_spec
  shiftCmnZero_spec := @armShiftCmnZeroHook_spec; cmnImmZero_spec := @armCmnImmZeroHook_spec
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
private theorem pairMem_tbnz (w : RegWidth) (neg : Bool) (rx : XReg) (k : Nat) (l : Sym) :
    isPairMemDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false ∧
    isPairMidDir (.instr (armIselInsI (if neg then .TBNZ (zr rx w) k l else .TBZ (zr rx w) k l))) =
      false := by cases neg <;> cases w <;> exact ⟨rfl, rfl⟩
private theorem nonPair_single {i : Instr} (hm : isPairMemDir (.instr i) = false)
    (hd : isPairMidDir (.instr i) = false) : NonPair (emitClean [i]) :=
  NonPair.of_emitClean (List.cons_ne_nil _ _) (fun _ hi => (List.mem_singleton.mp hi) ▸ hm) hd
public theorem armTestJcc_nonpair {neg : Bool} {n : Nat} {ra : Reg} {imm : BitVec n}
    {l : Sym} {out : List Directive} {cl : FlagMask}
    (h : armTestJcc neg n ra imm l = some (out, cl)) : NonPair out := by
  obtain ⟨ci, h1, rfl⟩ := emitCleanPair_eq_some.mp h
  dsimp only [armTestJccIns] at h1
  by_cases hn : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hn] at h1; exact (none_ne_some h1).elim
  · rw [ite_eq_right hn] at h1
    cases ra with
    | SP => exact (none_ne_some h1).elim
    | reg rx =>
      cases hs : armSingleBit? n imm with
      | some k =>
        rw [hs] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, _⟩
        exact nonPair_single (pairMem_tbnz (armWidthOf n) neg rx k l).1
          (pairMem_tbnz (armWidthOf n) neg rx k l).2
      | none =>
        rw [hs] at h1; dsimp only at h1
        by_cases hlow : (n == 64 && imm == BitVec.ofNat n 0xFFFFFFFF) = true
        · rw [ite_eq_left hlow] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, _⟩
          cases neg <;> exact nonPair_single rfl rfl
        · rw [ite_eq_right hlow] at h1
          by_cases hfull : ((n == 32 || n == 64) && imm == ~~~0#n) = true
          · rw [ite_eq_left hfull] at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, _⟩
            generalize armWidthOf n = rw; cases rw <;> cases neg <;> exact nonPair_single rfl rfl
          · rw [ite_eq_right hfull] at h1; exact (none_ne_some h1).elim
public theorem armCmpZeroJcc_nonpair {co n r l c cl}
    (h : armCmpZeroJcc co n r l = some (c, cl)) : NonPair c := by
  obtain ⟨ci, h', rfl⟩ := emitCleanPair_eq_some.mp h; dsimp only [armCmpZeroJccIns] at h'
  by_cases hn : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hn] at h'; exact (none_ne_some h').elim
  · rw [ite_eq_right hn] at h'
    cases r with
    | SP => exact (none_ne_some h').elim
    | reg x =>
      cases co with
      | slt | sge =>
        rcases Prod.mk.inj (Option.some.inj h') with ⟨rfl, _⟩
        generalize armWidthOf n = rw; cases rw <;> exact nonPair_single rfl rfl
      | eq | ule | ne | ugt =>
        rcases Prod.mk.inj (Option.some.inj h') with ⟨rfl, _⟩; dsimp only [armCmpZeroCbIns]
        by_cases h32 : (n == 32 || n == 64) = true
        · rw [ite_eq_left h32]
          generalize armWidthOf n = rw; cases rw <;> exact nonPair_single rfl rfl
        · rw [ite_eq_right h32]
          refine NonPair.of_emitClean (List.cons_ne_nil _ _) (fun i hi => ?_)
            (by dsimp only [List.getLast]; first | rfl | (split <;> rfl))
          rcases List.mem_cons.mp hi with rfl | hi
          · dsimp only [armExt32I]; first | rfl | (split <;> first | rfl | (split <;> rfl))
          · rcases List.mem_cons.mp hi with rfl | h0
            · first | rfl | (split <;> rfl)
            · exact (List.not_mem_nil h0).elim
      | _ => exact (none_ne_some h').elim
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
private theorem pure16 {n : Nat} {ci : List Instr} (h : PureIns n ci) (hn : n ≤ 16) :
    PureIns 16 ci := PureIns.mono hn h
private theorem pure2_of_1 {ci : List Instr} (h : PureIns 1 ci) : PureIns 2 ci :=
  PureIns.mono (by decide) h
private theorem armMulwOpIns_pure {isSigned n pa pb dlo dhi ci cl}
    (h : armMulwOpIns isSigned n pa pb dlo dhi = some (ci, cl)) : PureIns 11 ci := by
  dsimp only [armMulwOpIns] at h
  by_cases hbad : (!(n == 32 || n == 64) || dlo == dhi) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨cb, rb⟩, hb, ht⟩
    have hca := armArgInIns_pure ha; have hcb := armArgInIns_pure hb
    have hmulH : ∀ dst, isPureInstr (if isSigned then
        armIselInsI (.SMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))
        else armIselInsI (.UMULH (zr dst .W64) (zr ra .W64) (zr rb .W64))) = true := by
      intro _; cases isSigned <;> rfl
    have hmul64 : isPureInstr (if isSigned then
        armIselInsI (.SMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
        else armIselInsI (.UMADDL (zr dlo .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))) = true := by
      cases isSigned <;> rfl
    have mk2 : ∀ {t}, PureIns 2 t → PureIns 11 (ca ++ cb ++ t) := fun hp =>
      PureIns.mono (by decide) (PureIns.append (PureIns.append hca hcb) hp)
    by_cases h32 : (n == 32) = true
    · rw [ite_eq_left h32] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
      exact mk2 (PureIns.cons hmul64 (PureIns.single rfl))
    · rw [ite_eq_right h32] at ht
      by_cases hH : (dhi != ra && dhi != rb) = true
      · rw [ite_eq_left hH] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
        exact mk2 (PureIns.cons (hmulH dhi) (PureIns.single rfl))
      · rw [ite_eq_right hH] at ht
        by_cases hL : (dlo != ra && dlo != rb) = true
        · rw [ite_eq_left hL] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
          exact mk2 (PureIns.cons rfl (PureIns.single (hmulH dhi)))
        · rw [ite_eq_right hL] at ht; rcases Option.some.inj ht with ⟨rfl, rfl⟩
          exact PureIns.mono (by decide) (PureIns.append (PureIns.append hca hcb)
            (PureIns.cons (hmulH .X16) (PureIns.cons rfl (PureIns.single rfl))))
private theorem pure_list6 {a b c d e f : Instr} (h1 : isPureInstr a = true)
    (h2 : isPureInstr b = true) (h3 : isPureInstr c = true)
    (h4 : isPureInstr d = true) (h5 : isPureInstr e = true)
    (h6 : isPureInstr f = true) : PureIns 6 [a, b, c, d, e, f] :=
  PureIns.cons h1 (PureIns.cons h2 (PureIns.cons h3 (PureIns.cons h4 (PureIns.cons h5
    (PureIns.single h6)))))
private theorem armFunnelOpIns_pure {isLeft n pa pb pc d ci cl}
    (h : armFunnelOpIns isLeft n pa pb pc d = some (ci, cl)) : PureIns 16 ci := by
  have hn' := armFunnelOpIns_width h
  have hnotBad : (!(n == 32 || n == 64)) ≠ true := by rcases hn' with rfl | rfl <;> decide
  cases pc with
  | vec vr => exact vr.elim
  | imm cc =>
    dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨cb, rb⟩, hb, ht⟩
    have hca := armArgInIns_pure ha; have hcb := armArgInIns_pure hb
    cases isLeft
    · rcases Prod.mk.inj (Option.some.inj ht) with ⟨rfl, rfl⟩
      exact pure16 (PureIns.append (PureIns.append hca hcb) (PureIns.single rfl)) (by decide)
    · dsimp only at ht
      by_cases hk0 : (cc.toNat % n == 0) = true
      · rw [ite_eq_left hk0] at ht; rcases Prod.mk.inj (Option.some.inj ht) with ⟨rfl, rfl⟩
        exact pure16 (PureIns.append hca (PureIns.single rfl)) (by decide)
      · rw [ite_eq_right hk0] at ht; rcases Prod.mk.inj (Option.some.inj ht) with ⟨rfl, rfl⟩
        exact pure16 (PureIns.append (PureIns.append hca hcb) (PureIns.single rfl)) (by decide)
  | gpr r => cases r with
    | SP =>
      dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h1⟩
      rcases Option.bind_eq_some_iff.mp h1 with ⟨⟨_, _⟩, _, ht⟩; exact (none_ne_some ht).elim
    | reg rc =>
      cases pb with
      | vec vr => exact vr.elim
      | gpr rb' => cases rb' with
        | SP =>
          dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, _, h1⟩; exact (none_ne_some h1).elim
        | reg xb => cases pa with
          | vec vr => exact vr.elim
          | gpr ra' => cases ra' with
            | SP =>
              dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
              exact (none_ne_some h).elim
            | reg xa =>
              dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              cases isLeft <;> exact pure16 (pure_list6 rfl rfl rfl rfl rfl rfl) (by decide)
          | imm ca =>
            dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
            rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
            rw [List.append_nil]
            cases isLeft <;> exact pure16
              (PureIns.append (armMovImmI_pure .X16 _) (pure_list6 rfl rfl rfl rfl rfl rfl))
              (by decide)
      | imm cb => cases pa with
        | vec vr => exact vr.elim
        | imm ca =>
          dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
          cases isLeft <;> exact pure16 (PureIns.append
            (PureIns.append (armMovImmI_pure .X16 _) (armMovImmI_pure .X17 _))
            (pure_list6 rfl rfl rfl rfl rfl rfl)) (by decide)
        | gpr ra' => cases ra' with
          | SP =>
            dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
            exact (none_ne_some h).elim
          | reg xa =>
            dsimp only [armFunnelOpIns] at h; rw [ite_eq_right hnotBad] at h
            rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
            rw [List.nil_append]
            cases isLeft <;> exact pure16
              (PureIns.append (armMovImmI_pure .X17 _) (pure_list6 rfl rfl rfl rfl rfl rfl))
              (by decide)
private theorem armNotNeg_pure {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {isNeg : Bool}
    (h : (if ![8, 16, 32, 64].contains n then none else match pa with
      | .imm v => some (armMovImmI d ((if isNeg then -v else ~~~v).setWidth 64), maskNone)
      | .gpr (.reg rx) =>
        some ([armIselInsI (if isNeg then .SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx)
          else .ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))], maskNone)
      | .gpr .SP => none) = some (ci, cl)) : PureIns 16 ci := by
  by_cases hbad : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    cases pa with
    | vec vr => exact vr.elim
    | imm _ =>
      rcases Option.some.inj h with ⟨rfl, rfl⟩; exact pure16 (armMovImmI_pure d _) (by decide)
    | gpr r => cases r with
      | SP => exact (none_ne_some h).elim
      | reg _ =>
        rcases Option.some.inj h with ⟨rfl, rfl⟩
        exact pure16 (PureIns.single (by cases isNeg <;> rfl)) (by decide)
private theorem armBswap_pure {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask}
    (h : (if ![16, 32, 64].contains n then none else (armArgInIns .X16 pa).bind fun x =>
      some (x.1 ++ [if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr x.2 .W32))
        else if n == 32 then armIselInsI (.REV (zr d .W32) (zr x.2 .W32))
        else armIselInsI (.REV (zr d .W64) (zr x.2 .W64))], maskNone)) = some (ci, cl)) :
    PureIns 16 ci := by
  by_cases hbad : (![16, 32, 64].contains n) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, hs⟩
    rcases Option.some.inj hs with ⟨rfl, rfl⟩
    have hdir : isPureInstr (if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr ra .W32))
        else if n == 32 then armIselInsI (.REV (zr d .W32) (zr ra .W32))
        else armIselInsI (.REV (zr d .W64) (zr ra .W64))) = true := by
      cases (n == 16)
      · cases (n == 32) <;> rfl
      · rfl
    exact pure16 (PureIns.append (armArgInIns_pure ha) (PureIns.single hdir)) (by decide)
private theorem gprD_pure {t : Ty} {α : Type} {pd : PDst Reg Empty ArmCond t}
    {f : XReg → Option α} {x : α} {P : Prop}
    (hc : PDst.casesOn (motive := fun _ _ => Option α) pd
      (fun r => XRegOrSp.casesOn r f none) (fun _ => none) (fun _ => none) = some x)
    (hreg : ∀ d, f d = some x → P) : P := by
  cases pd with
  | vec v => exact v.elim
  | flag _ => exact (none_ne_some hc).elim
  | gpr r => cases r with | SP => exact (none_ne_some hc).elim | reg d => exact hreg d hc
private theorem armBitcnt_pure {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {mk : List Instr × XReg → List Instr} {ci : List Instr} {cl : FlagMask}
    (h : (if !(n == 32 || n == 64) then none else
      armArgInIns .X16 pa >>= fun p => some (p.1 ++ mk p, maskNone)) = some (ci, cl))
    (hmk : ∀ p, PureIns 2 (mk p)) : PureIns 16 ci := by
  by_cases hbad : (!(n == 32 || n == 64)) = true
  · rw [ite_eq_left hbad] at h; exact (none_ne_some h).elim
  · rw [ite_eq_right hbad] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨p, ha, hs⟩
    rcases Option.some.inj hs with ⟨rfl, rfl⟩
    exact pure16 (PureIns.append (armArgInIns_pure ha) (hmk p)) (by decide)
private theorem armOpIns_pure {sig rs} {code : OpCode sig rs} {pas dsts vh ci cl}
    (h : armOpIns code pas dsts vh = some (ci, cl)) : PureIns 16 ci := by
  let M (s r : List Ty) (co : OpCode s r) :=
    ∀ (pas : Tup (PArg Reg Empty ArmCond) s) (dsts : Tup (PDst Reg Empty ArmCond) r),
      armOpIns co pas dsts vh = some (ci, cl) → PureIns 16 ci
  let n0 {γ δ : Type} (_ : γ) (_ : δ) (h : none = some (ci, cl)) : PureIns 16 ci :=
    (none_ne_some h).elim
  let n1 {α : Type} {γ δ : α → Type} (a : α) := @n0 (γ a) (δ a)
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) := @n0 (γ a b) (δ a b)
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε) :=
    @n0 (γ a b c) (δ a b c)
  let onCopy (t : Ty) : M [t] [t] (.copy t) :=
    Ty.casesOn (motive := fun t => M [t] [t] (.copy t)) t
      (fun _ _ h => gprD_pure h fun _ hd => pure16 (armBoolOpIns_pure hd) (by decide))
      (fun n _ _ h => gprD_pure h fun _ hd => by
        by_cases hn : [8, 16, 32, 64].contains n = true
        · rw [ite_eq_left hn] at hd; exact pure16 (armCopyBitsIns_pure hd) (by decide)
        · rw [ite_eq_right hn] at hd; exact (none_ne_some hd).elim)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim)
  let onBin (f : (n : Nat) → PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
        XReg → Option (List Instr × FlagMask))
      (fb? : Option (Tup (PArg Reg Empty ArmCond) [.bool, .bool] → XReg →
        Option (List Instr × FlagMask)))
      (hf : ∀ {n pa pb d}, f n pa pb d = some (ci, cl) → PureIns 16 ci)
      (hfb : ∀ (pas : Tup (PArg Reg Empty ArmCond) [.bool, .bool])
          (dsts : Tup (PDst Reg Empty ArmCond) [.bool]),
        (Option.casesOn fb? none fun fb =>
          PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
            (fun r => XRegOrSp.casesOn r (fb pas) none) (fun _ => none) (fun _ => none)) =
          some (ci, cl) → PureIns 16 ci) (t : Ty) :=
    Ty.casesOn (motive := fun t => ∀ pas dsts,
      (Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t, t] →
          Tup (PDst Reg Empty ArmCond) [t] → Option (List Instr × FlagMask)) t
        (fun pas dsts => Option.casesOn fb? none fun fb =>
          PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
            (fun r => XRegOrSp.casesOn r (fb pas) none) (fun _ => none) (fun _ => none))
        (fun n pas dsts => PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dsts.1
          (fun r => XRegOrSp.casesOn r (f n pas.1 pas.2.1) none) (fun _ => none) (fun _ => none))
        (fun _ _ _ => none) (fun _ _ _ _ => none) pas dsts = some (ci, cl)) → PureIns 16 ci) t
      hfb (fun _ _ _ h => gprD_pure h fun _ hd => hf hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim)
  let onBinBits f hf := onBin f none hf fun _ _ h => (none_ne_some h).elim
  let onBinBB f (fb : Tup (PArg Reg Empty ArmCond) [.bool, .bool] → XReg →
      Option (List Instr × FlagMask)) hf
      (hfb : ∀ {pas d}, fb pas d = some (ci, cl) → PureIns 16 ci) :=
    onBin f (some fb) hf fun _ _ h => gprD_pure h fun _ hd => hfb hd
  exact @OpCode.casesOn M sig rs code onCopy
    (onBinBits (fun n pa pb d => armBinOpFlagsIns .add n pa pb d vh)
      fun hd => pure16 (armBinOpFlagsIns_pure hd) (by decide))
    (onBinBits (fun n pa pb d => armBinOpFlagsIns .sub n pa pb d vh)
      fun hd => pure16 (armBinOpFlagsIns_pure hd) (by decide))
    (onBinBits (armBinOpIns .mul) fun hd => pure16 (armBinOpIns_pure hd) (by decide))
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.neg t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd => armNotNeg_pure (isNeg := true) hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (onBinBB (fun n pa pb d => armBinOpFlagsIns .and n pa pb d vh) (armBoolOpIns (.and .bool))
      (fun hd => pure16 (armBinOpFlagsIns_pure hd) (by decide))
      fun hd => pure16 (armBoolOpIns_pure hd) (by decide))
    (onBinBB (armBinOpIns .or) (armBoolOpIns (.or .bool))
      (fun hd => pure16 (armBinOpIns_pure hd) (by decide))
      fun hd => pure16 (armBoolOpIns_pure hd) (by decide))
    (onBinBB (armBinOpIns .xor) (armBoolOpIns (.xor .bool))
      (fun hd => pure16 (armBinOpIns_pure hd) (by decide))
      fun hd => pure16 (armBoolOpIns_pure hd) (by decide))
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.not t)) t
      (fun _ _ h => gprD_pure h fun _ hd => pure16 (armBoolOpIns_pure hd) (by decide))
      (fun _ _ _ h => gprD_pure h fun _ hd => armNotNeg_pure (isNeg := false) hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim)) n2
    (onBinBits (armShiftOpIns .shl) fun hd => pure16 (armShiftOpIns_pure hd) (by decide))
    (onBinBits (armShiftOpIns .lshr) fun hd => pure16 (armShiftOpIns_pure hd) (by decide))
    (onBinBits (armShiftOpIns .ashr) fun hd => pure16 (armShiftOpIns_pure hd) (by decide))
    (onBinBits (armRotOpIns true) fun hd => pure16 (armRotOpIns_pure hd) (by decide))
    (onBinBits (armRotOpIns false) fun hd => pure16 (armRotOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => armFunnelOpIns_pure hd)
    (fun _ _ _ h => gprD_pure h fun _ hd => armFunnelOpIns_pure hd)
    (fun t => Ty.casesOn (motive := fun t => M [t] [t] (.bswap t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd => armBswap_pure hd)
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => pure2_of_1 (.single rfl))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => pure2_of_1 (.single rfl))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => pure2_of_1 (.single rfl))
    (fun _ _ _ h => gprD_pure h fun _ hd => armBitcnt_pure hd fun _ => .cons rfl (.single rfl)) n1
    (fun o t m hm => by
      subst hm; exact Ty.casesOn (motive := fun t => M [t, t] [t.mask] (.cmp o t t.mask rfl)) t
        (fun _ _ h => (none_ne_some h).elim)
        (fun _ _ _ h => pure16 (armCmpOpIns_pure h) (by decide))
        (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun t => Ty.casesOn (motive := fun t => M [.bool, t, t] [t] (.select t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armSelectOpIns_pure hd) (by decide))
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun _ _ _ => n0)
    (fun _ _ _ _ h => gprD_pure h fun _ hd => pure16 (armZextOpIns_pure hd) (by decide))
    (fun _ _ _ _ h => gprD_pure h fun _ hd => pure16 (armSextOpIns_pure hd) (by decide))
    (fun _ _ _ _ h => gprD_pure h fun _ hd => pure16 (armTruncOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armOfBoolOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armAddcOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armSubbOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => gprD_pure hd fun _ h2 =>
      pure16 (armMulwOpIns_pure h2) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => gprD_pure hd fun _ h2 =>
      pure16 (armMulwOpIns_pure h2) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide))
    (fun _ _ _ h => gprD_pure h fun _ hd => pure16 (armDivRemOpIns_pure hd) (by decide)) n2 n2
    (fun t u _ => by
      cases t with
      | bits m => cases u with
        | bits n => exact fun _ _ h => gprD_pure h (fun _ hd => by
            by_cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n) = true
            · rw [ite_eq_left hok] at hd; exact pure16 (armCopyBitsIns_pure hd) (by decide)
            · rw [ite_eq_right hok] at hd; exact (none_ne_some hd).elim)
        | _ => exact fun _ _ h => (none_ne_some h).elim
      | _ => exact fun _ _ h => (none_ne_some h).elim)
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2
    (fun _ _ _ h => by
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, hs⟩
      rcases Option.some.inj hs with ⟨rfl, rfl⟩
      exact pure16 (PureIns.append (armArgInIns_pure ha) (PureIns.single rfl)) (by decide))
    onCopy pas dsts h
private theorem pureB_of_scrMap {n : Nat} {ci : List Directive} {cl : FlagMask}
    {scr' : List (Reg × BitVec 64)} {sa' sa0 : Option (ScrAddr Reg)}
    {o : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
    (h : some (o.map fun x => (emitClean x.1, x.2.1, x.2.2, sa0)) =
      some (some (ci, cl, scr', sa')))
    (hp : ∀ ins cl0 scr0, o = some (ins, cl0, scr0) → PureIns n ins)
    (hn : n < 2 ^ 64) : PureB ci := by
  rcases Option.map_eq_some_iff.mp (Option.some.inj h) with ⟨⟨ins, cl0, scr0⟩, ho, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact (hp ins cl0 scr0 ho).emitClean hn
private theorem armOpAddrScrFast?_pure {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh res ci cl scr' sa'}
    (h1 : armOpAddrScrFast? scr sa code pas dsts vh = some res)
    (h2 : res = some (ci, cl, scr', sa')) : PureB ci := by
  subst h2
  let M (s r : List Ty) (co : OpCode s r) :=
    ∀ (pas : Tup (PArg Reg Empty ArmCond) s) (dsts : Tup (PDst Reg Empty ArmCond) r),
      armOpAddrScrFast? scr sa co pas dsts vh = some (some (ci, cl, scr', sa')) → PureB ci
  let n0 {γ δ : Type} (_ : γ) (_ : δ) (h : none = some (some (ci, cl, scr', sa'))) : PureB ci :=
    (none_ne_some h).elim
  let n1 {α : Type} {γ δ : α → Type} (a : α) := @n0 (γ a) (δ a)
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) := @n0 (γ a b) (δ a b)
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε) :=
    @n0 (γ a b c) (δ a b c)
  let onBinF := fun {n : Nat} {dsts : Tup (PDst Reg Empty ArmCond) [.bits n]}
      {f : XReg → Option (List Instr × FlagMask × List (Reg × BitVec 64))} {sa0} {nB : Nat}
      (hn : nB < 2 ^ 64) (hp : ∀ d ins cl0 scr0, f d = some (ins, cl0, scr0) → PureIns nB ins)
      (h : PDst.casesOn (motive := fun _ _ => _) dsts.1
        (fun r => XRegOrSp.casesOn r (fun d => some ((f d).map fun x =>
          (emitClean x.1, x.2.1, x.2.2, sa0))) none) (fun _ => none) (fun _ => none) =
        some (some (ci, cl, scr', sa'))) =>
    gprD_pure h fun d hd => pureB_of_scrMap hd (hp d) hn
  exact @OpCode.casesOn M sig rs code n1
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.add t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpFlagsScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.sub t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpFlagsScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.mul t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpScrIns_pure) h) n1 n2) n1
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.and t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpFlagsScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.or t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpScrIns_pure) h) n1 n2)
    (fun t => Ty.casesOn (motive := fun t => M [t, t] [t] (.xor t)) t n0
      (fun _ _ _ h => onBinF (by decide) (fun _ _ _ _ => armBinOpScrIns_pure) h) n1 n2)
    n1 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
    (fun o t m hm => by
      subst hm; exact Ty.casesOn (motive := fun t => M [t, t] [t.mask] (.cmp o t t.mask rfl)) t
        (fun _ _ h => (none_ne_some h).elim)
        (fun _ _ _ h => pureB_of_scrMap h (fun _ _ _ => armCmpOpScrIns_pure) (by decide))
        (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun t => Ty.casesOn (motive := fun t => M [.bool, t, t] [t] (.select t)) t
      (fun _ _ h => (none_ne_some h).elim)
      (fun _ _ _ h => gprD_pure h fun _ hd =>
        pureB_of_scrMap hd (fun _ _ _ => armSelectOpScrIns_pure) (by decide))
      (fun _ _ _ h => (none_ne_some h).elim) (fun _ _ _ _ h => (none_ne_some h).elim))
    (fun _ _ _ => n0) n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => n0)
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2 n1 n1 pas dsts h1
public theorem armOpAddrScr_pureB {scr sa sig rs} {code : OpCode sig rs}
    {pas dsts vh ci cl scr' sa'}
    (h : armOpAddrScr scr sa code pas dsts vh = some (ci, cl, scr', sa')) : PureB ci := by
  delta armOpAddrScr at h; cases hf : armOpAddrScrFast? scr sa code pas dsts vh with
  | some res => rw [hf] at h; exact armOpAddrScrFast?_pure hf h
  | none =>
    rw [hf] at h; rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _⟩, h1, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact PureB.of_emitCleanPair h1 (fun _ _ => armOpIns_pure)
public theorem armOpScr_pureB {scr sig rs} {code : OpCode sig rs} {pas dsts vh ci cl scr'}
    (h : armOpScr scr code pas dsts vh = some (ci, cl, scr')) : PureB ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact armOpAddrScr_pureB h1
public theorem armOp_pureB {sig rs} {code : OpCode sig rs} {pas dsts vh ci cl}
    (h : armOp code pas dsts vh = some (ci, cl)) : PureB ci :=
  PureB.of_emitCleanPair h (fun _ _ => armOpIns_pure)
public theorem armMulAdd_pureB {w isSub rn rm ra rd c cl}
    (h : armMulAdd w isSub rn rm ra rd = some (c, cl)) : PureB c := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp h; dsimp only [armMulAddIns] at hci
  by_cases hwBad : (!(w == 32 || w == 64)) = true
  · rw [ite_eq_left hwBad] at hci; exact (none_ne_some hci).elim
  · rw [ite_eq_right hwBad] at hci
    cases rn with | SP => exact (none_ne_some hci).elim | reg _ =>
    cases rm with | SP => exact (none_ne_some hci).elim | reg _ =>
    cases ra with | SP => exact (none_ne_some hci).elim | reg _ =>
    cases rd with | SP => exact (none_ne_some hci).elim | reg _ =>
    rcases Prod.mk.inj (Option.some.inj hci) with ⟨rfl, rfl⟩
    cases isSub <;> exact (PureIns.single rfl).emitClean (by decide)
public theorem armBitfieldHook_pureB {op w rn lsb width rd c cl}
    (h : armBitfieldHook op w rn lsb width rd = some (c, cl)) : PureB c :=
  BitfieldPureB_imp_PureB (armBitfield?_pureB h)
public theorem armSelectExtHook_pureB {isInv n pc ra rb opFirst rd c cl}
    (h : armSelectExtHook isInv n pc ra rb opFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h
public theorem armShiftInvAluHook_pureB {w} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb sh n rd c cl} (h : armShiftInvAluHook w code ra rb sh n rd = some (c, cl)) : PureB c :=
  armShiftedInvBitwise_pure (armShiftInvAluHook_eq_some h)
public theorem armShiftTest_pureB {neg w ra rb sh n lhsShift pd c cl}
    (h : armShiftTest neg w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedTest_pure h
public theorem armShiftCmnZero_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftCmnZero o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedCmnZero_pure h
public theorem armCmnImmZero_pureB {o w ra imm pd c cl}
    (h : armCmnImmZero? o w ra imm pd = some (c, cl)) : PureB c :=
  armCmnImmZero_pure h
public theorem armShiftCmnNegEqNeHook_pureB {o w ra rb sh n lhsShiftNeg pd c cl}
    (h : armShiftCmnNegEqNeHook o w ra rb sh n lhsShiftNeg pd = some (c, cl)) : PureB c := by
  dsimp only [armShiftCmnNegEqNeHook] at h
  by_cases ho : (o == .eq || o == .ne) = true
  · rw [ite_eq_left ho] at h; exact armShiftedCmnNeg_pure h
  · rw [ite_eq_right ho] at h; exact (none_ne_some h).elim

end LeanQbe.T.Arm64
