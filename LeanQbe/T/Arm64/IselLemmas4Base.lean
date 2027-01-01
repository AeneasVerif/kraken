module

public import LeanQbe.T.Arm64.IselLemmas3
public import LeanQbe.T.Arm64.IselNarrowLemmas
public import LeanQbe.T.Arm64.IselCcmpLemmas
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Arm64.IselBitfieldLemmas
import LeanQbe.T.Arm64.IselExtOpsLemmas

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 4 Base

`armMulwOp_wp`, `armFunnelOp_wp`, `armOp_core`, and `armOp_spec` supporting
`LeanQbe.T.Arm64.IselLemmas4`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64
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
namespace IselLemmas4Base
public theorem none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h
end IselLemmas4Base
open IselLemmas4Base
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
public theorem IselLemmas4Base.armFunnelOpIns_width {isLeft : Bool} {n : Nat}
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
public theorem IselLemmas4Base.arg2_gprs {t u : Ty} {pa : PArg Reg Empty ArmCond t}
    {pb : PArg Reg Empty ArmCond u}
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
public theorem IselLemmas4Base.armOp_zero32 {h : Host} {k : Nat} {sig : List Ty}
    {code : OpCode sig [.bits 32]}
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

end LeanQbe.T.Arm64
