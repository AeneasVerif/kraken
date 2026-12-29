/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SeqCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMulMath

/-!
# Verified SafeGCD Signed MAC Helpers (`.Lsg_mac_step` & `.Lsg_mac_acc`, `0x0862..0x0892`)

Provides:
1. Signed multi-limb integer evaluation `fsSignedVal` (`n` unsigned limbs + 1 signed top limb)
   and exact 64-bit `mul`+`mulhsu`, `mul`+`mulh`, and signed carry-accumulation lemmas.
2. Exact `XyzzRun` specifications for `.Lsg_mac_acc` (`0x0876..0x0892`, `12` pure steps) and
   `.Lsg_mac_step` (`0x0862..0x0892`, `18` steps) returning via `jr x26`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. Signed Multi-Limb Value & Exact 64-Bit Signed MAC Arithmetic -/

/-- Read `n` consecutive 32-bit words from `m : BitVec 10 → BitVec 32` starting at word `base`. -/
noncomputable def memReadWords (m : BitVec 10 → BitVec 32) (base : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => m (BitVec.ofNat 10 base) :: memReadWords m (base + 1) n

theorem memReadWords_length (m : BitVec 10 → BitVec 32) (base n : Nat) :
    (memReadWords m base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => simp [memReadWords, ih]

theorem memReadWords_eq_fsReadWords (fs : XyzzFastState) (base n : Nat) :
    memReadWords fs.mem base n = fsReadWords fs base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => simp [memReadWords, fsReadWords, ih]

/-- Signed little-endian radix-`2^32` evaluation of `n + 1` memory words starting at word `base`:
low `n` words unsigned, top word `base + n` two's-complement signed. -/
noncomputable def memSignedVal (m : BitVec 10 → BitVec 32) (base n : Nat) : Int :=
  (xyzzWordsVal (memReadWords m base n) : Int) +
    (2 ^ (32 * n) : Int) * (m (BitVec.ofNat 10 (base + n))).toInt

theorem memSignedVal_congr {m₁ m₂ : BitVec 10 → BitVec 32} {base n : Nat}
    (h : ∀ i ≤ n, m₁ (BitVec.ofNat 10 (base + i)) = m₂ (BitVec.ofNat 10 (base + i))) :
    memSignedVal m₁ base n = memSignedVal m₂ base n := by
  unfold memSignedVal
  have hlo : memReadWords m₁ base n = memReadWords m₂ base n := by
    induction n generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [memReadWords]
      congr 1
      · exact h 0 (Nat.zero_le _)
      · exact ih fun i hi => by
          rw [show base + 1 + i = base + (i + 1) by omega]; exact h (i + 1) (by omega)
  rw [hlo, h n (Nat.le_refl n)]

theorem memSignedVal_mod_pow32 {m : BitVec 10 → BitVec 32} {base n : Nat} (hn : 1 ≤ n) :
    ((m (BitVec.ofNat 10 base)).toNat : Int) % (2 ^ 30 : Int) =
      memSignedVal m base n % (2 ^ 30 : Int) := by
  unfold memSignedVal
  cases n with
  | zero => omega
  | succ k =>
    rw [memReadWords, xyzzWordsVal, Int.natCast_add, Int.natCast_mul]
    have hd1 : (2 ^ 30 : Int) ∣ ((2 ^ 32 : Nat) : Int) := ⟨4, by decide⟩
    have hd2 : (2 ^ 30 : Int) ∣ (2 ^ (32 * (k + 1)) : Int) :=
      ⟨2 ^ (32 * k + 2), by rw [← Int.pow_add]; congr 1; omega⟩
    rcases Int.dvd_add (Int.dvd_trans hd1 (Int.dvd_mul_right ..))
        (Int.dvd_trans hd2 (Int.dvd_mul_right ..)) with ⟨q, hq⟩
    rw [Int.add_assoc, hq, Int.add_mul_emod_self_left]

private theorem bv64_split_signed (w : BitVec 64) :
    ((w.extractLsb' 0 32).toNat : Int) + (2 ^ 32 : Int) * (w.extractLsb' 32 32).toInt = w.toInt :=
      by
  have hw := w.isLt
  have hlo : (w.extractLsb' 0 32).toNat = w.toNat % 2 ^ 32 := by simp [BitVec.extractLsb']
  have hhiN : (w.extractLsb' 32 32).toNat = w.toNat / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have := (w.extractLsb' 32 32).toInt_eq_toNat_cond
  have := w.toInt_eq_toNat_cond
  omega

private theorem signExtend64_toNat_mod32 (u : BitVec 32) :
    (u.signExtend 64).toNat % 2 ^ 32 = u.toNat := by
  have : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have := (u.signExtend 64).toInt_eq_toNat_cond; have := u.toInt_eq_toNat_cond
  have := (u.signExtend 64).isLt; have := u.isLt; omega

/-- Exact 64-bit `mul` + `mulhsu` product identity for signed `u` and unsigned `x`. -/
theorem mul_mulhsu_exact (u x : BitVec 32) :
    ((u * x).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * x.zeroExtend 64)).toInt =
      u.toInt * (x.toNat : Int) := by
  let w : BitVec 64 := u.signExtend 64 * x.zeroExtend 64
  have hsp := bv64_split_signed w
  have hx := x.isLt
  have hzeN : (x.zeroExtend 64).toNat = x.toNat := by
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  have hlo : w.extractLsb' 0 32 = u * x := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_mul,
      hzeN]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod,
      signExtend64_toNat_mod32 u, Nat.mod_eq_of_lt hx]
  have hwI : w.toInt = u.toInt * (x.toNat : Int) := by
    have hse : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hze : (x.zeroExtend 64).toInt = (x.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, hzeN]; omega
    have hu1 := u.le_toInt; have hu2 := u.toInt_lt
    have := Int.mul_le_mul_of_nonneg_right hu1 (Int.natCast_nonneg x.toNat)
    have := Int.mul_le_mul_of_nonpos_left (by decide : -(2 ^ 31 : Int) ≤ 0)
      (by omega : (x.toNat : Int) ≤ 2 ^ 32)
    have := Int.mul_le_mul_of_nonneg_right (show u.toInt ≤ 2 ^ 31 - 1 by omega)
      (Int.natCast_nonneg x.toNat)
    have := Int.mul_le_mul_of_nonneg_left (show (x.toNat : Int) ≤ 2 ^ 32 - 1 by omega)
      (by decide : (0 : Int) ≤ 2 ^ 31 - 1)
    rw [show w.toInt = ((u.signExtend 64).toInt * (x.zeroExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hse, hze]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hlo, hwI] at hsp; exact hsp

/-- Exact 64-bit `mul` + `mulh` product identity for signed `u` and signed `x`. -/
theorem mul_mulh_exact (u x : BitVec 32) :
    ((u * x).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * x.signExtend 64)).toInt =
      u.toInt * x.toInt := by
  let w : BitVec 64 := u.signExtend 64 * x.signExtend 64
  have hsp := bv64_split_signed w
  have hlo : w.extractLsb' 0 32 = u * x := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_mod,
      signExtend64_toNat_mod32 u, signExtend64_toNat_mod32 x]
  have hwI : w.toInt = u.toInt * x.toInt := by
    have hseU : (u.signExtend 64).toInt = u.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have hseX : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have := u.le_toInt; have := u.toInt_lt; have := x.le_toInt; have := x.toInt_lt
    have : (u.toInt * x.toInt).natAbs ≤ 2 ^ 62 := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (by omega : u.toInt.natAbs ≤ 2 ^ 31)
        (by omega : x.toInt.natAbs ≤ 2 ^ 31)) (by decide)
    rw [show w.toInt = ((u.signExtend 64).toInt * (x.signExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hseU, hseX]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hlo, hwI] at hsp; exact hsp

/-- Exact signed 64-bit MAC accumulation step (`.Lsg_mac_acc`): proves exact low word and
updated signed carry `c' ∈ [-2^30, 2^30 - 1]` whenever total sum lies in `[-2^62, 2^62 - 1]`. -/
theorem sgMacAcc_exact {p0Lo p0Hi p1Lo p1Hi c : BitVec 32} {S : Int}
    (hS : (p0Lo.toNat : Int) + (2 ^ 32 : Int) * p0Hi.toInt +
        ((p1Lo.toNat : Int) + (2 ^ 32 : Int) * p1Hi.toInt) + c.toInt = S)
    (hS_lo : -(2 ^ 62 : Int) ≤ S) (hS_hi : S < (2 ^ 62 : Int)) :
    let lo0 := p0Lo + p1Lo
    let k1 : BitVec 32 := if BitVec.ult lo0 p1Lo then 1#32 else 0#32
    let lo := lo0 + c
    let k2 : BitVec 32 := if BitVec.ult lo c then 1#32 else 0#32
    let c' := c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2
    (lo.toNat : Int) + (2 ^ 32 : Int) * c'.toInt = S ∧
    -(2 ^ 30 : Int) ≤ c'.toInt ∧ c'.toInt < (2 ^ 30 : Int) := by
  dsimp only
  let lo0 := p0Lo + p1Lo
  let k1 : BitVec 32 := if BitVec.ult lo0 p1Lo then 1#32 else 0#32
  let lo := lo0 + c
  let k2 : BitVec 32 := if BitVec.ult lo c then 1#32 else 0#32
  have hcarry : ∀ a b : BitVec 32,
      ((a + b).toNat : Int) +
        (2 ^ 32 : Int) * ((if BitVec.ult (a + b) b then (1#32 : BitVec 32) else 0#32).toNat : Int) =
      (a.toNat : Int) + (b.toNat : Int) := fun a b => by
    have := a.isLt; have := b.isLt; have hadd := BitVec.toNat_add a b
    by_cases hov : a.toNat + b.toNat < 2 ^ 32
    · have hult : BitVec.ult (a + b) b = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hadd, Nat.mod_eq_of_lt hov]; omega
      simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      rw [hadd, Nat.mod_eq_of_lt hov]; omega
    · have hult : BitVec.ult (a + b) b = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hadd]; omega
      simp only [hult, ↓reduceIte, BitVec.toNat_ofNat]; rw [hadd]; omega
  have h1 := hcarry p0Lo p1Lo; have h2 := hcarry lo0 c
  have hc_hi : (c.toNat : Int) + (2 ^ 32 : Int) * (c.sshiftRight 31).toInt = c.toInt := by
    have := c.toInt_eq_toNat_cond; have := c.isLt; have := c.le_toInt; have := c.toInt_lt
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; omega
  let q : Int := (c.sshiftRight 31).toInt + p0Hi.toInt + p1Hi.toInt +
    (k1.toNat : Int) + (k2.toNat : Int)
  have hqS : (lo.toNat : Int) + (2 ^ 32 : Int) * q = S := by
    dsimp only [q, lo, k1, k2, lo0] at h1 h2 ⊢; omega
  have : (0 : Int) ≤ (lo.toNat : Int) ∧ (lo.toNat : Int) < (2 ^ 32 : Int) :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr lo.isLt⟩
  have hqB : -(2 ^ 30 : Int) ≤ q ∧ q < (2 ^ 30 : Int) := by omega
  have hc'I : (c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2).toInt = q := by
    have hk1 : k1.toInt = (k1.toNat : Int) := by dsimp only [k1]; split <;> decide
    have hk2 : k2.toInt = (k2.toNat : Int) := by dsimp only [k2]; split <;> decide
    have hb : ∀ x y : Int, (x.bmod (2 ^ 32) + y).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) := fun x y =>
      by unfold Int.bmod; dsimp only; split <;> omega
    have hbR : ∀ x y : Int, (x + y.bmod (2 ^ 32)).bmod (2 ^ 32) = (x + y).bmod (2 ^ 32) :=
      fun x y =>
      by rw [Int.add_comm, hb, Int.add_comm]
    have hbM : ∀ a b c : Int, (a + b.bmod (2 ^ 32) + c).bmod (2 ^ 32) =
        (a + b + c).bmod (2 ^ 32) := fun a b c => by
      rw [Int.add_assoc, Int.add_comm (b.bmod _), ← Int.add_assoc, hbR]; congr 1; omega
    have hmodEq : (c.sshiftRight 31 + (p0Hi + p1Hi) + k1 + k2).toInt = q.bmod (2 ^ 32) := by
      rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_add, hk1, hk2,
        hb, Int.add_assoc, hb, hbM]
      dsimp only [q]; congr 1; omega
    rw [hmodEq, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hc'I]; exact ⟨hqS, hqB.1, hqB.2⟩

/-! ## 2. Instruction Sequence (`0x0862..0x0892`), Certificate & Traces -/

noncomputable def sgMacPreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x11 0#32), (2, .lw .x14 .x12 0#32)
  , (4, .mul .x15 .x8 .x13), (4, .mulhsu .x3 .x8 .x13)
  , (4, .mul .x13 .x9 .x14), (4, .mulhsu .x4 .x9 .x14) ]

noncomputable def sgMacAccSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x15 .x15 .x13), (2, .addi .x11 .x11 4#32), (4, .sltu .x13 .x15 .x13)
  , (2, .add .x15 .x15 .x5), (2, .addi .x12 .x12 4#32), (4, .sltu .x14 .x15 .x5)
  , (4, .srai .x5 .x5 31), (2, .add .x3 .x3 .x4), (2, .add .x5 .x5 .x3)
  , (2, .add .x5 .x5 .x13), (2, .add .x5 .x5 .x14) ]

noncomputable def sgMacAllSeq : List (Nat × XyzzFastOp) :=
  sgMacPreSteps ++ sgMacAccSteps ++ [(2, .jalr .x0 .x26 0#32)]

private theorem sgMacAllSeq_chk : checkXyzzSeq 0x0862 sgMacAllSeq = true := by decide +kernel

private theorem sgMac_certs :
    checkXyzzBlock 0x0862 sgMacPreSteps = true ∧
    checkXyzzBlock 0x0876 sgMacAccSteps = true ∧
    checkXyzzStep 0x0892 2 (.jalr .x0 .x26 0#32) = true := by
  have h0 : checkXyzzSeq 0x0862 (sgMacAllSeq.drop 0) = true := sgMacAllSeq_chk
  have ⟨bPre, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x0876) h0 rfl
  have ⟨bAcc, r⟩ := checkXyzzSeq_split_drop (n := 11) (pc' := 0x0892) r rfl
  have ⟨sJr, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x26 0#32) (pc' :=
    0x0894) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bPre (by decide), checkXyzzBlock_of_seq bAcc (by decide), sJr⟩

/-- Exact PC trace of `.Lsg_mac_acc` (`0x0876..0x0892`, `12` steps). -/
noncomputable def sgMacAccPcs : List (BitVec 32) := blockPcs 0x0876 sgMacAccSteps ++ [0x0892#32]

/-- Exact observation trace of `.Lsg_mac_acc` (`12` pure `.none` steps). -/
noncomputable def sgMacAccObs : List XyzzObsStepClass :=
  sgMacAccPcs.map fun p => { pc := p, memClass := .none, status := some .stepped }

/-- Exact PC trace of `.Lsg_mac_step` (`0x0862..0x0892`, `18` steps). -/
noncomputable def sgMacStepPcs : List (BitVec 32) :=
  blockPcs 0x0862 sgMacPreSteps ++ sgMacAccPcs

/-- Exact observation trace of `.Lsg_mac_step` (`18` steps, 2 loads from `p1, p2`). -/
noncomputable def sgMacStepObs (p1 p2 : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x0862#32, memClass := classifyXyzzMemAccess (some (false, p1, 4)),
      status := some .stepped }
  , { pc := 0x0864#32, memClass := classifyXyzzMemAccess (some (false, p2, 4)),
      status := some .stepped }
  , ns 0x0866#32, ns 0x086a#32, ns 0x086e#32, ns 0x0872#32 ] ++ sgMacAccObs

/-! ## 3. Exact `XyzzRun` Specifications for `.Lsg_mac_acc` & `.Lsg_mac_step` -/

/-- Exact `12`-step specification for `.Lsg_mac_acc` (`0x0876..0x0892`, returning via `jr x26`). -/
theorem xyzz_sg_mac_acc_spec {fs : XyzzFastState}
    {p0Lo p0Hi p1Lo p1Hi c p1 p2 tgt : BitVec 32} {S : Int} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0876#32)
    (hx15 : fs.getR .x15 = p0Lo) (hx3 : fs.getR .x3 = p0Hi)
    (hx13 : fs.getR .x13 = p1Lo) (hx4 : fs.getR .x4 = p1Hi)
    (hx5 : fs.getR .x5 = c) (hx11 : fs.getR .x11 = p1) (hx12 : fs.getR .x12 = p2)
    (hx26 : fs.getR .x26 = tgt) (hret : ValidRetPc tgt)
    (hS : (p0Lo.toNat : Int) + (2 ^ 32 : Int) * p0Hi.toInt +
        ((p1Lo.toNat : Int) + (2 ^ 32 : Int) * p1Hi.toInt) + c.toInt = S)
    (hS_lo : -(2 ^ 62 : Int) ≤ S) (hS_hi : S < (2 ^ 62 : Int))
    (hclks : clks.length = 12) :
    ∃ fs' : XyzzFastState,
      XyzzRun sgMacAccPcs sgMacAccObs fs clks fs' ∧
      fs'.pc = tgt ∧
      ((fs'.getR .x15).toNat : Int) + (2 ^ 32 : Int) * (fs'.getR .x5).toInt = S ∧
      -(2 ^ 30 : Int) ≤ (fs'.getR .x5).toInt ∧ (fs'.getR .x5).toInt < (2 ^ 30 : Int) ∧
      fs'.getR .x11 = p1 + 4#32 ∧ fs'.getR .x12 = p2 + 4#32 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x6 = fs.getR .x6 ∧ fs'.getR .x7 = fs.getR .x7 ∧
      fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x26 = tgt ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  have hSplit : clks = clks.take 11 ++ [clks[11]'(by omega)] := by
    have h := (List.take_append_drop 11 clks).symm
    rwa [xyzz_drop_split1 clks 11 (by omega),
      show clks.drop (11 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil] at h
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0876#32 at hpc; change r15 = p0Lo at hx15; change r3 = p0Hi at hx3
  change r13 = p1Lo at hx13; change r4 = p1Hi at hx4; change r5 = c at hx5
  change r11 = p1 at hx11; change r12 = p2 at hx12; change r26 = tgt at hx26
  subst pc0 r15 r3 r13 r4 r5 r11 r12 r26
  let fs0 : XyzzFastState :=
    ⟨0x0876#32, ⟨r1, r2, p0Hi, p1Hi, c, r6, r7, r8, r9, r10, p1, p2, p1Lo, r14, p0Lo⟩,
      tgt, r27, m0, f0, f1, f2, f3⟩
  have rB := xyzzRun_block_anyClks 0x0876 sgMacAccSteps (clks.take 11) fs0 rfl
    (by simp [sgMacAccSteps, hclks]) rfl sgMac_certs.2.1
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  let f1 := execXyzzBlock0 sgMacAccSteps fs0
  have rJr := xyzzRun_jr_eq (fs := f1) (r := .x26) (tgt := tgt) (clk := clks[11]'(by omega))
    (execXyzzBlock0_pc sgMacAccSteps 0x0876 fs0 rfl (by decide) (by decide))
    rfl hret sgMac_certs.2.2
  have hfull : XyzzRun sgMacAccPcs sgMacAccObs fs0 clks { f1 with pc := tgt } :=
    xyzzRun_cast (rB.trans rJr) rfl rfl hSplit.symm
  have hAcc := sgMacAcc_exact hS hS_lo hS_hi
  simp only [BitVec.ult_iff_lt] at hAcc
  exact ⟨{ f1 with pc := tgt }, hfull, rfl, hAcc.1, hAcc.2.1, hAcc.2.2,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Exact `18`-step specification for `.Lsg_mac_step` (`0x0862..0x0892`, unsigned limbs `x, y`). -/
theorem xyzz_sg_mac_step_spec {fs : XyzzFastState}
    {u v c p1 p2 tgt : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0862#32)
    (hx8 : fs.getR .x8 = u) (hx9 : fs.getR .x9 = v) (hx5 : fs.getR .x5 = c)
    (hx11 : fs.getR .x11 = p1) (hx12 : fs.getR .x12 = p2) (hx26 : fs.getR .x26 = tgt)
    (hp1Al : p1.toNat % 4 = 0) (hp1Hi : p1.toNat < 0x1000)
    (hp2Al : p2.toNat % 4 = 0) (hp2Hi : p2.toNat < 0x1000)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hcLo : -(2 ^ 30 : Int) ≤ c.toInt) (hcHi : c.toInt < (2 ^ 30 : Int))
    (hret : ValidRetPc tgt) (hclks : clks.length = 18) :
    let x := fs.mem (BitVec.ofNat 10 (p1.toNat / 4))
    let y := fs.mem (BitVec.ofNat 10 (p2.toNat / 4))
    let S : Int := u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) + c.toInt
    ∃ fs' : XyzzFastState,
      XyzzRun sgMacStepPcs (sgMacStepObs p1 p2) fs clks fs' ∧
      fs'.pc = tgt ∧
      ((fs'.getR .x15).toNat : Int) + (2 ^ 32 : Int) * (fs'.getR .x5).toInt = S ∧
      -(2 ^ 30 : Int) ≤ (fs'.getR .x5).toInt ∧ (fs'.getR .x5).toInt < (2 ^ 30 : Int) ∧
      fs'.getR .x11 = p1 + 4#32 ∧ fs'.getR .x12 = p2 + 4#32 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x6 = fs.getR .x6 ∧ fs'.getR .x7 = fs.getR .x7 ∧
      fs'.getR .x8 = u ∧ fs'.getR .x9 = v ∧
      fs'.getR .x10 = fs.getR .x10 ∧ fs'.getR .x26 = tgt ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  intro x y S
  have hEx1 := bv32_aligned_extract hp1Al (off := 0) (by decide) (by omega)
  have hEx2 := bv32_aligned_extract hp2Al (off := 0) (by decide) (by omega)
  have e1 : (p1 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (p1.toNat / 4) := by simpa using hEx1.2.2
  have e2 : (p2 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (p2.toNat / 4) := by simpa using hEx2.2.2
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0862#32 at hpc; change r8 = u at hx8; change r9 = v at hx9; change r5 = c at hx5
  change r11 = p1 at hx11; change r12 = p2 at hx12; change r26 = tgt at hx26
  subst pc0 r8 r9 r5 r11 r12 r26
  let fs0 : XyzzFastState :=
    ⟨0x0862#32, ⟨r1, r2, r3, r4, c, r6, r7, u, v, r10, p1, p2, r13, r14, r15⟩,
      tgt, r27, m0, f0, f1, f2, f3⟩
  have rPre := xyzzRun_block_anyClks 0x0862 sgMacPreSteps (clks.take 6) fs0 rfl
    (by simp [sgMacPreSteps, hclks]) rfl sgMac_certs.1
    ⟨⟨hEx1.1, hEx1.2.1⟩, ⟨hEx2.1, hEx2.2.1⟩, trivial, trivial, trivial, trivial, trivial⟩
  let fs1 := execXyzzBlock0 sgMacPreSteps fs0
  have hObsPre : blockObs0 0x0862 sgMacPreSteps fs0 =
      [ { pc := 0x0862#32, memClass := classifyXyzzMemAccess (some (false, p1, 4)),
          status := some .stepped }
      , { pc := 0x0864#32, memClass := classifyXyzzMemAccess (some (false, p2, 4)),
          status := some .stepped }
      , { pc := 0x0866#32, memClass := .none, status := some .stepped }
      , { pc := 0x086a#32, memClass := .none, status := some .stepped }
      , { pc := 0x086e#32, memClass := .none, status := some .stepped }
      , { pc := 0x0872#32, memClass := .none, status := some .stepped } ] := by
    change [XyzzObsStepClass.mk 0x0862#32 (classifyXyzzMemAccess (some (false, p1 + 0#32, 4))) _,
      XyzzObsStepClass.mk 0x0864#32 (classifyXyzzMemAccess (some (false, p2 + 0#32, 4))) _,
      _, _, _, _] = _
    rw [BitVec.add_zero, BitVec.add_zero]; rfl
  have hS_eq : ((u * x).toNat : Int) +
      (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (u.signExtend 64 * x.zeroExtend 64)).toInt +
      (((v * y).toNat : Int) +
        (2 ^ 32 : Int) * (BitVec.extractLsb' 32 32 (v.signExtend 64 * y.zeroExtend 64)).toInt) +
      c.toInt = S := by rw [mul_mulhsu_exact u x, mul_mulhsu_exact v y]
  have hS_bd : -(2 ^ 62 : Int) ≤ S ∧ S < (2 ^ 62 : Int) := by
    have := x.isLt; have := y.isLt
    have := Nat.mul_le_mul_left u.toInt.natAbs (show x.toNat ≤ 2 ^ 32 - 1 by omega)
    have := Nat.mul_le_mul_left v.toInt.natAbs (show y.toNat ≤ 2 ^ 32 - 1 by omega)
    have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) huv; rw [Nat.add_mul] at h3
    have : (u.toInt * (x.toNat : Int)).natAbs + (v.toInt * (y.toNat : Int)).natAbs ≤
        2 ^ 30 * (2 ^ 32 - 1) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; omega
    dsimp only [S]; omega
  obtain ⟨fs2, rAcc, pc2, hSum, hcLo', hcHi', hp1', hp2', rr1, rr2, rr6, rr7, rr8, rr9, rr10, rr26,
    rr27, ff2, m2⟩ :=
    xyzz_sg_mac_acc_spec (fs := fs1) (c := c) (p1 := p1) (p2 := p2) (tgt := tgt)
      (clks := clks.drop 6)
      (execXyzzBlock0_pc sgMacPreSteps 0x0862 fs0 rfl (by decide) (by decide))
      (by change u * m0 ((p1 + 0#32).extractLsb' 2 10) = u * x; rw [e1])
      (by change Kraken.RISCV.rvMulhsu u (m0 ((p1 + 0#32).extractLsb' 2 10)) = _; rw [e1]; rfl)
      (by change v * m0 ((p2 + 0#32).extractLsb' 2 10) = v * y; rw [e2])
      (by change Kraken.RISCV.rvMulhsu v (m0 ((p2 + 0#32).extractLsb' 2 10)) = _; rw [e2]; rfl)
      rfl rfl rfl rfl hret hS_eq hS_bd.1 hS_bd.2 (by rw [List.length_drop, hclks])
  have h1m : fs1.mem = m0 := rfl
  have h1f0 : fs1.f0 = f0 := rfl; have h1f1 : fs1.f1 = f1 := rfl
  have h1f2 : fs1.f2 = f2 := rfl; have h1f3 : fs1.f3 = f3 := rfl
  rw [h1m] at m2; dsimp only [FifosEq] at ff2; rw [h1f0, h1f1, h1f2, h1f3] at ff2
  exact ⟨fs2,
    xyzzRun_cast (rPre.trans rAcc) rfl (by rw [hObsPre]; rfl) (List.take_append_drop 6 clks),
    pc2, hSum, hcLo', hcHi', hp1', hp2',
    rr1.trans (rfl : fs1.getR .x1 = r1), rr2.trans (rfl : fs1.getR .x2 = r2),
    rr6.trans (rfl : fs1.getR .x6 = r6), rr7.trans (rfl : fs1.getR .x7 = r7),
    rr8.trans (rfl : fs1.getR .x8 = u), rr9.trans (rfl : fs1.getR .x9 = v),
    rr10.trans (rfl : fs1.getR .x10 = r10), rr26,
    rr27.trans (rfl : fs1.getR .x27 = r27), ff2, m2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
