module

public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap


set_option autoImplicit false

namespace BootAndBridge

open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap (CsrId)

@[expose] public section

/-! ==========================================================================
    PILLAR A: Cross-MCU `CRC-16/X-25` (`Zbkc CLMUL` <-> `c5_crc16_hdlc`)
    ========================================================================== -/

/-- Exact 8-bit bit-reversal (SWAR butterfly network; bit `i` maps to bit `7 - i`). -/
def bitrev8 (b : BitVec 8) : BitVec 8 :=
  let x := ((b &&& 0x55#8) <<< 1) ||| ((b &&& 0xAA#8) >>> 1)
  let x := ((x &&& 0x33#8) <<< 2) ||| ((x &&& 0xCC#8) >>> 2)
  (x <<< 4) ||| (x >>> 4)

/-- Exact 16-bit bit-reversal (`bitrev16 x` maps bit `i` to bit `15 - i`). -/
def bitrev16 (x : BitVec 16) : BitVec 16 :=
  let b := ((x &&& 0x5555#16) <<< 1) ||| ((x &&& 0xAAAA#16) >>> 1)
  let b := ((b &&& 0x3333#16) <<< 2) ||| ((b &&& 0xCCCC#16) >>> 2)
  let b := ((b &&& 0x0F0F#16) <<< 4) ||| ((b &&& 0xF0F0#16) >>> 4)
  (b <<< 8) ||| (b >>> 8)

/-- RISC-V Zbkb `rv_brev8` (reverses bits within each of the four 8-bit lanes of a 32-bit word). -/
def rvBrev8 (x : BitVec 32) : BitVec 32 :=
  let b := ((x &&& 0x55555555#32) <<< 1) ||| ((x &&& 0xAAAAAAAA#32) >>> 1)
  let b := ((b &&& 0x33333333#32) <<< 2) ||| ((b &&& 0xCCCCCCCC#32) >>> 2)
  ((b &&& 0x0F0F0F0F#32) <<< 4) ||| ((b &&& 0xF0F0F0F0#32) >>> 4)

/-- Recursive carryless multiply accumulator over `k` low bits of `b`. -/
def clmulLoop : Nat → BitVec 32 → BitVec 32 → BitVec 32
  | 0, _, _ => 0#32
  | k + 1, a, b =>
      let prev := clmulLoop k a b
      if b.getLsbD k then prev ^^^ (a <<< k) else prev

/-- RISC-V Zbkc `rv_clmul` (low 32 bits of carryless polynomial product in `F_2[x]`). -/
def rvClmul (a b : BitVec 32) : BitVec 32 :=
  clmulLoop 32 a b

/-- Reflected HDLC/X-25 polynomial `0x8408` (`c5_tt_boot_mux.c:427`). -/
def hdlcPolyReflected : BitVec 16 := 0x8408#16

/-- Single bit iteration of `c5_crc16_hdlc` (`c5_tt_boot_mux.c:426-430`). -/
def hdlcBitStep (crc : BitVec 16) : BitVec 16 :=
  if crc.getLsbD 0 then (crc >>> 1) ^^^ hdlcPolyReflected else crc >>> 1

/-- Apply `n` reflected HDLC bit steps. -/
def hdlcBitSteps : Nat → BitVec 16 → BitVec 16
  | 0, crc => crc
  | n + 1, crc => hdlcBitSteps n (hdlcBitStep crc)

/-- Single byte update of `c5_crc16_hdlc` (`c5_tt_boot_mux.c:424-431`). -/
def hdlcByteStep (crc : BitVec 16) (b : BitVec 8) : BitVec 16 :=
  hdlcBitSteps 8 (crc ^^^ b.zeroExtend 16)

/-- Inner byte-fold of `c5_crc16_hdlc` (`c5_tt_boot_mux.c:423-432`). -/
def c5Crc16HdlcAux (crc : BitVec 16) : List (BitVec 8) → BitVec 16
  | [] => crc
  | b :: rest => c5Crc16HdlcAux (hdlcByteStep crc b) rest

/-- Verbatim `c5_crc16_hdlc` (`fw/esp32c5_boot/c5_tt_boot_mux.c:418-434`). -/
def c5Crc16Hdlc (bs : List (BitVec 8)) : BitVec 16 :=
  ~~~(c5Crc16HdlcAux 0xFFFF#16 bs)

/-- TTIHP27a `tv_crc16_ccitt_clmul` Barrett constants (`tv0bio.h:592-594`). -/
def tvP16C : BitVec 32 := 0x11021#32
def tvMu16C32 : BitVec 32 := 0x11130#32
def tvMu16C24 : BitVec 32 := 0x00111#32

/-- Single-byte Zbkc CLMUL Barrett tail step (`tv0bio.h:605-609`). -/
def clmulOneByteStep (crc : BitVec 16) (b : BitVec 8) : BitVec 16 :=
  let c32 := crc.zeroExtend 32
  let a := ((c32 >>> 8) ^^^ (rvBrev8 (b.zeroExtend 32) &&& 0xFF#32)) &&& 0xFF#32
  let q := (rvClmul a tvMu16C24 >>> 8) &&& 0xFF#32
  (((c32 <<< 8) ^^^ (rvClmul q tvP16C &&& 0xFFFF#32)) &&& 0xFFFF#32).setWidth 16

/-- Two-byte unrolled Zbkc CLMUL Barrett step (`tv0bio.h:597-604`). -/
def clmulTwoByteStep (crc : BitVec 16) (b0 b1 : BitVec 8) : BitVec 16 :=
  let c32 := crc.zeroExtend 32
  let wRev := ((rvBrev8 (b0.zeroExtend 32) &&& 0xFF#32) <<< 8) |||
              (rvBrev8 (b1.zeroExtend 32) &&& 0xFF#32)
  let a := c32 ^^^ wRev
  let q := (rvClmul a tvMu16C32 >>> 16) &&& 0xFFFF#32
  (rvClmul q tvP16C &&& 0xFFFF#32).setWidth 16

/-- Inner loop of `tv_crc16_ccitt_clmul` (`tv0bio.h:597-609`): 2 bytes at a time, then optional
  odd byte. -/
def ttihp27aCrc16ClmulLoop (crc : BitVec 16) : List (BitVec 8) → BitVec 16
  | [] => crc
  | [b] => clmulOneByteStep crc b
  | b0 :: b1 :: rest => ttihp27aCrc16ClmulLoop (clmulTwoByteStep crc b0 b1) rest

/-- Final reflection + complement epilogue of `tv_crc16_ccitt_clmul` (`tv0bio.h:610-613`). -/
def ttihp27aCrc16ClmulFinish (crc : BitVec 16) : BitVec 16 :=
  let inv := (~~~(crc.zeroExtend 32)) &&& 0xFFFF#32
  let b0 := rvBrev8 ((inv >>> 8) &&& 0xFF#32) &&& 0xFF#32
  let b1 := rvBrev8 (inv &&& 0xFF#32) &&& 0xFF#32
  (b0 ||| (b1 <<< 8)).setWidth 16

/-- Verbatim `tv_crc16_ccitt_clmul` (`tv0bio.h:591-614`). -/
def ttihp27aCrc16Clmul (bs : List (BitVec 8)) : BitVec 16 :=
  ttihp27aCrc16ClmulFinish (ttihp27aCrc16ClmulLoop 0xFFFF#16 bs)

/-! ### Private `F_2`-Linearity & Basis Decomposition Engine (Zero `bv_decide`, `<= std3`) -/

section CrcLinearAlgebra

/-- Expand `x : BitVec w` as XOR of its low `k` basis vectors `1 <<< i`. -/
private def xorBasis {w : Nat} : Nat → BitVec w → BitVec w
  | 0, _ => 0#w
  | k + 1, x => xorBasis k x ^^^ (if x.getLsbD k then (1#w) <<< k else 0#w)

private theorem bool_xor_assoc_comm4 (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bool_and_xor_left (a b m : Bool) :
    ((a ^^ b) && m) = ((a && m) ^^ (b && m)) := by
  cases a <;> cases b <;> cases m <;> rfl

private theorem bool_and_xor_right (m a b : Bool) :
    (m && (a ^^ b)) = ((m && a) ^^ (m && b)) := by
  cases m <;> cases a <;> cases b <;> rfl

private theorem getLsbD_unit_shift {w k i : Nat} (hi : i < w) :
    ((1#w) <<< k).getLsbD i = decide (i = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hik : i = k
  · subst hik
    have hw : 0 < w := by omega
    simp [hi, hw]
  · by_cases hlt : i < k
    · have h1 : ¬ (k ≤ i) := by omega
      simp [hi, h1, hik]
    · have hpos : i - k ≠ 0 := by omega
      have hzero : (1#w).getLsbD (i - k) = false := by
        rw [BitVec.getLsbD_ofNat]
        have h1 : 1 < 2 ^ (i - k) := by
          have : 2 ^ 1 ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1]
      simp [hi, hzero, hik]

private theorem xorBasis_getLsbD {w : Nat} (k : Nat) (x : BitVec w) (i : Nat) (hi : i < w) :
    (xorBasis k x).getLsbD i = (decide (i < k) && x.getLsbD i) := by
  induction k with
  | zero => simp [xorBasis]
  | succ k ih =>
    unfold xorBasis
    rw [BitVec.getLsbD_xor, ih]
    by_cases hlt : i < k
    · have hneq : i ≠ k := by omega
      have hlt' : i < k + 1 := by omega
      cases hx : x.getLsbD k <;> simp [hlt, hlt', hneq, getLsbD_unit_shift hi]
    · by_cases heq : i = k
      · subst heq
        have hnot : ¬ (i < i) := by omega
        have hlt' : i < i + 1 := by omega
        cases hx : x.getLsbD i <;> simp [hnot, hlt', getLsbD_unit_shift hi]
      · have hnot' : ¬ (i < k + 1) := by omega
        cases hx : x.getLsbD k <;> simp [hlt, hnot', heq, getLsbD_unit_shift hi]

private theorem xorBasis_eq_self {w : Nat} (x : BitVec w) : xorBasis w x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [xorBasis_getLsbD w x i hi]
  simp [hi]

private theorem linear_eq_of_basis {w u : Nat} (f g : BitVec w → BitVec u)
    (hf0 : f 0#w = 0#u)
    (hg0 : g 0#w = 0#u)
    (hf_xor : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg_xor : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (hbasis : ∀ i, i < w → f ((1#w) <<< i) = g ((1#w) <<< i)) :
    ∀ x, f x = g x := by
  intro x
  have haux : ∀ k, k ≤ w → f (xorBasis k x) = g (xorBasis k x) := by
    intro k hk
    induction k with
    | zero => simp [xorBasis, hf0, hg0]
    | succ k ih =>
      unfold xorBasis
      rw [hf_xor, hg_xor, ih (by omega)]
      cases x.getLsbD k
      · simp [hf0, hg0]
      · simp [hbasis k (by omega)]
  have := haux w (Nat.le_refl w)
  rwa [xorBasis_eq_self] at this

private theorem bitrev16_getLsbD (x : BitVec 16) (i : Nat) (hi : i < 16) :
    (bitrev16 x).getLsbD i = x.getLsbD (15 - i) := by
  match i with
  | 0 => simp [bitrev16]
  | 1 => simp [bitrev16]
  | 2 => simp [bitrev16]
  | 3 => simp [bitrev16]
  | 4 => simp [bitrev16]
  | 5 => simp [bitrev16]
  | 6 => simp [bitrev16]
  | 7 => simp [bitrev16]
  | 8 => simp [bitrev16]
  | 9 => simp [bitrev16]
  | 10 => simp [bitrev16]
  | 11 => simp [bitrev16]
  | 12 => simp [bitrev16]
  | 13 => simp [bitrev16]
  | 14 => simp [bitrev16]
  | 15 => simp [bitrev16]
  | _ + 16 => omega

private theorem rvBrev8_getLsbD (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (rvBrev8 x).getLsbD i = x.getLsbD ((i / 8) * 8 + (7 - i % 8)) := by
  match i with
  | 0 => simp [rvBrev8] | 1 => simp [rvBrev8] | 2 => simp [rvBrev8] | 3 => simp [rvBrev8]
  | 4 => simp [rvBrev8] | 5 => simp [rvBrev8] | 6 => simp [rvBrev8] | 7 => simp [rvBrev8]
  | 8 => simp [rvBrev8] | 9 => simp [rvBrev8] | 10 => simp [rvBrev8] | 11 => simp [rvBrev8]
  | 12 => simp [rvBrev8] | 13 => simp [rvBrev8] | 14 => simp [rvBrev8] | 15 => simp [rvBrev8]
  | 16 => simp [rvBrev8] | 17 => simp [rvBrev8] | 18 => simp [rvBrev8] | 19 => simp [rvBrev8]
  | 20 => simp [rvBrev8] | 21 => simp [rvBrev8] | 22 => simp [rvBrev8] | 23 => simp [rvBrev8]
  | 24 => simp [rvBrev8] | 25 => simp [rvBrev8] | 26 => simp [rvBrev8] | 27 => simp [rvBrev8]
  | 28 => simp [rvBrev8] | 29 => simp [rvBrev8] | 30 => simp [rvBrev8] | 31 => simp [rvBrev8]
  | _ + 32 => omega

private theorem bitrev16_zero : bitrev16 0#16 = 0#16 := by decide

private theorem bitrev16_xor (x y : BitVec 16) :
    bitrev16 (x ^^^ y) = bitrev16 x ^^^ bitrev16 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bitrev16_getLsbD _ i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    bitrev16_getLsbD x i hi, bitrev16_getLsbD y i hi]

private theorem bitrev16_involutive (x : BitVec 16) : bitrev16 (bitrev16 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h15 : 15 - i < 16 := by omega
  have hback : 15 - (15 - i) = i := by omega
  rw [bitrev16_getLsbD _ i hi, bitrev16_getLsbD x (15 - i) h15, hback]

private theorem bitrev16_ffff : bitrev16 0xFFFF#16 = 0xFFFF#16 := by decide

private theorem rvBrev8_xor (x y : BitVec 32) :
    rvBrev8 (x ^^^ y) = rvBrev8 x ^^^ rvBrev8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rvBrev8_getLsbD _ i hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    rvBrev8_getLsbD x i hi, rvBrev8_getLsbD y i hi]

private theorem clmulLoop_xor_left (k : Nat) (x y p : BitVec 32) :
    clmulLoop k (x ^^^ y) p = clmulLoop k x p ^^^ clmulLoop k y p := by
  induction k with
  | zero => simp [clmulLoop]
  | succ k ih =>
    unfold clmulLoop
    rw [ih]
    cases p.getLsbD k
    · rfl
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi,
        decide_true, Bool.true_and]
      rw [bool_and_xor_right, bool_xor_assoc_comm4]

private theorem rvClmul_xor_left (x y p : BitVec 32) :
    rvClmul (x ^^^ y) p = rvClmul x p ^^^ rvClmul y p :=
  clmulLoop_xor_left 32 x y p

private theorem hdlcBitStep_zero : hdlcBitStep 0#16 = 0#16 := by decide

private theorem hdlcBitStep_xor (x y : BitVec 16) :
    hdlcBitStep (x ^^^ y) = hdlcBitStep x ^^^ hdlcBitStep y := by
  unfold hdlcBitStep
  rw [BitVec.getLsbD_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  cases hx : x.getLsbD 0 <;> cases hy : y.getLsbD 0 <;>
    simp only [Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  · exact Bool.xor_assoc _ _ _
  · rw [Bool.xor_assoc, Bool.xor_comm (y.getLsbD (1 + i)) (hdlcPolyReflected.getLsbD i),
      ← Bool.xor_assoc]
  · rw [bool_xor_assoc_comm4, Bool.xor_self, Bool.xor_false]

private theorem hdlcBitSteps_xor (n : Nat) (x y : BitVec 16) :
    hdlcBitSteps n (x ^^^ y) = hdlcBitSteps n x ^^^ hdlcBitSteps n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp [hdlcBitSteps, hdlcBitStep_xor, ih]

private theorem hdlcByteStep_zero : hdlcByteStep 0#16 0#8 = 0#16 := by decide

private theorem hdlcByteStep_xor (c1 c2 : BitVec 16) (b1 b2 : BitVec 8) :
    hdlcByteStep (c1 ^^^ c2) (b1 ^^^ b2) = hdlcByteStep c1 b1 ^^^ hdlcByteStep c2 b2 := by
  unfold hdlcByteStep
  have h1 : (c1 ^^^ c2) ^^^ (b1 ^^^ b2).zeroExtend 16 =
      (c1 ^^^ b1.zeroExtend 16) ^^^ (c2 ^^^ b2.zeroExtend 16) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi,
      decide_true, Bool.true_and]
    exact bool_xor_assoc_comm4 _ _ _ _
  rw [h1, hdlcBitSteps_xor]

private theorem bv32_zeroExtend16_xor (x y : BitVec 16) :
    (x ^^^ y).zeroExtend 32 = x.zeroExtend 32 ^^^ y.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.zeroExtend, hi]

private theorem bv32_zeroExtend8_xor (x y : BitVec 8) :
    (x ^^^ y).zeroExtend 32 = x.zeroExtend 32 ^^^ y.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.zeroExtend, hi]

private theorem bv32_and_xor (x y m : BitVec 32) :
    (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  exact bool_and_xor_left _ _ _

private theorem bv32_shr_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) >>> n = (x >>> n) ^^^ (y >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv32_shl_xor (x y : BitVec 32) (n : Nat) :
    (x ^^^ y) <<< n = (x <<< n) ^^^ (y <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  exact bool_and_xor_right _ _ _

private theorem bv32_setWidth16_xor (x y : BitVec 32) :
    (x ^^^ y).setWidth 16 = x.setWidth 16 ^^^ y.setWidth 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bv32_xor_assoc_comm4 (a b c d : BitVec 32) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_xor]
  exact bool_xor_assoc_comm4 _ _ _ _

private theorem bv32_disjoint_or_eq_xor (x y : BitVec 32)
    (hdisj : x &&& y = 0#32) : x ||| y = x ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  have h0 := congrArg (fun z => z.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

private theorem clmulOneByteStep_zero : clmulOneByteStep 0#16 0#8 = 0#16 := by decide

private theorem clmulOneByteStep_xor (c1 c2 : BitVec 16) (b1 b2 : BitVec 8) :
    clmulOneByteStep (c1 ^^^ c2) (b1 ^^^ b2) =
      clmulOneByteStep c1 b1 ^^^ clmulOneByteStep c2 b2 := by
  unfold clmulOneByteStep
  simp only [bv32_zeroExtend16_xor, bv32_zeroExtend8_xor, rvBrev8_xor, bv32_shr_xor, bv32_shl_xor]
  rw [bv32_and_xor (rvBrev8 (b1.zeroExtend 32)) (rvBrev8 (b2.zeroExtend 32)) 0xFF#32]
  rw [bv32_xor_assoc_comm4 (c1.zeroExtend 32 >>> 8) (c2.zeroExtend 32 >>> 8)]
  rw [bv32_and_xor _ _ 0xFF#32, rvClmul_xor_left, bv32_shr_xor, bv32_and_xor _ _ 0xFF#32,
    rvClmul_xor_left]
  simp only [bv32_and_xor, bv32_setWidth16_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_xor]
  exact bool_xor_assoc_comm4 _ _ _ _

private theorem clmulTwoByteStep_zero : clmulTwoByteStep 0#16 0#8 0#8 = 0#16 := by decide

private theorem clmulTwoByteStep_xor (c1 c2 : BitVec 16) (x0 y0 x1 y1 : BitVec 8) :
    clmulTwoByteStep (c1 ^^^ c2) (x0 ^^^ y0) (x1 ^^^ y1) =
      clmulTwoByteStep c1 x0 x1 ^^^ clmulTwoByteStep c2 y0 y1 := by
  have hdisj : ∀ (u v : BitVec 32),
      (((u &&& 0xFF#32) <<< 8) &&& (v &&& 0xFF#32)) = 0#32 := by
    intro u v
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and]
    by_cases hlt : i < 8
    · have hge : ¬ (8 ≤ i) := by omega
      simp [hge]
    · have hmask : (0xFF#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        have hpow : 256 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ i)
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 0xFF < 2 ^ i)]
      simp [hmask]
  unfold clmulTwoByteStep
  rw [bv32_disjoint_or_eq_xor _ _ (hdisj _ _),
      bv32_disjoint_or_eq_xor _ _ (hdisj _ _),
      bv32_disjoint_or_eq_xor _ _ (hdisj _ _)]
  simp only [bv32_zeroExtend16_xor, bv32_zeroExtend8_xor, rvBrev8_xor,
    bv32_and_xor, bv32_shl_xor]
  rw [bv32_xor_assoc_comm4 (((rvBrev8 (x0.zeroExtend 32) &&& 0xFF#32) <<< 8))
        (((rvBrev8 (y0.zeroExtend 32) &&& 0xFF#32) <<< 8))]
  rw [bv32_xor_assoc_comm4 (c1.zeroExtend 32) (c2.zeroExtend 32)]
  rw [rvClmul_xor_left, bv32_shr_xor, bv32_and_xor, rvClmul_xor_left, bv32_and_xor,
    bv32_setWidth16_xor]

private theorem clmulOneByteStep_eq_hdlc_on_c_basis :
    ∀ i, i < 16 →
      clmulOneByteStep (1#16 <<< i) 0#8 =
        bitrev16 (hdlcByteStep (bitrev16 (1#16 <<< i)) 0#8) := by
  intro i hi
  match i with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | 12 => decide | 13 => decide | 14 => decide | 15 => decide
  | i + 16 => omega

private theorem clmulOneByteStep_eq_hdlc_on_b_basis :
    ∀ j, j < 8 →
      clmulOneByteStep 0#16 (1#8 <<< j) =
        bitrev16 (hdlcByteStep (bitrev16 0#16) (1#8 <<< j)) := by
  intro j hj
  match j with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | j + 8 => omega

private theorem rvClmul_tvP16C (a : BitVec 32) :
    rvClmul a tvP16C = a ^^^ (a <<< 5) ^^^ (a <<< 12) ^^^ (a <<< 16) := by
  simp [rvClmul, clmulLoop, tvP16C]

private theorem rvClmul_tvMu16C32 (a : BitVec 32) :
    rvClmul a tvMu16C32 = (a <<< 4) ^^^ (a <<< 5) ^^^ (a <<< 8) ^^^ (a <<< 12) ^^^ (a <<< 16) := by
  simp [rvClmul, clmulLoop, tvMu16C32]

private theorem rvClmul_tvMu16C24 (a : BitVec 32) :
    rvClmul a tvMu16C24 = a ^^^ (a <<< 4) ^^^ (a <<< 8) := by
  simp [rvClmul, clmulLoop, tvMu16C24]

private theorem clmulTwoByteStep_eq_two_oneByte_on_c_basis :
    ∀ i, i < 16 →
      clmulTwoByteStep (1#16 <<< i) 0#8 0#8 =
        clmulOneByteStep (clmulOneByteStep (1#16 <<< i) 0#8) 0#8 := by
  intro i hi
  simp only [clmulTwoByteStep, clmulOneByteStep, rvClmul_tvMu16C32, rvClmul_tvMu16C24,
    rvClmul_tvP16C]
  match i with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | 12 => decide | 13 => decide | 14 => decide | 15 => decide
  | i + 16 => omega

private theorem clmulTwoByteStep_eq_two_oneByte_on_b0_basis :
    ∀ j, j < 8 →
      clmulTwoByteStep 0#16 (1#8 <<< j) 0#8 =
        clmulOneByteStep (clmulOneByteStep 0#16 (1#8 <<< j)) 0#8 := by
  intro j hj
  simp only [clmulTwoByteStep, clmulOneByteStep, rvClmul_tvMu16C32, rvClmul_tvMu16C24,
    rvClmul_tvP16C]
  match j with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | j + 8 => omega

private theorem clmulTwoByteStep_eq_two_oneByte_on_b1_basis :
    ∀ j, j < 8 →
      clmulTwoByteStep 0#16 0#8 (1#8 <<< j) =
        clmulOneByteStep (clmulOneByteStep 0#16 0#8) (1#8 <<< j) := by
  intro j hj
  simp only [clmulTwoByteStep, clmulOneByteStep, rvClmul_tvMu16C32, rvClmul_tvMu16C24,
    rvClmul_tvP16C]
  match j with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | j + 8 => omega

private theorem ttihp27aCrc16ClmulFinish_eq_not_bitrev16 (crc : BitVec 16) :
    ttihp27aCrc16ClmulFinish crc = ~~~(bitrev16 crc) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, bitrev16_getLsbD crc i hi]
  simp only [hi, decide_true, Bool.true_and]
  unfold ttihp27aCrc16ClmulFinish
  match i with
  | 0 => simp [rvBrev8] | 1 => simp [rvBrev8] | 2 => simp [rvBrev8] | 3 => simp [rvBrev8]
  | 4 => simp [rvBrev8] | 5 => simp [rvBrev8] | 6 => simp [rvBrev8] | 7 => simp [rvBrev8]
  | 8 => simp [rvBrev8] | 9 => simp [rvBrev8] | 10 => simp [rvBrev8] | 11 => simp [rvBrev8]
  | 12 => simp [rvBrev8] | 13 => simp [rvBrev8] | 14 => simp [rvBrev8] | 15 => simp [rvBrev8]
  | _ + 16 => omega

private theorem hdlcBitStep_eq_zero_iff (d : BitVec 16) :
    hdlcBitStep d = 0#16 → d = 0#16 := by
  intro h
  unfold hdlcBitStep at h
  cases h0 : d.getLsbD 0
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hiz : i = 0
    · subst hiz; simpa using h0
    · have hshr := congrArg (fun z => z.getLsbD (i - 1)) h
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hshr
      have heq : 1 + (i - 1) = i := by omega
      rw [heq] at hshr
      simpa using hshr
  · simp only [h0, ↓reduceIte] at h
    have h15 := congrArg (fun z => z.getLsbD 15) h
    have hshr15 : (d >>> 1).getLsbD 15 = false := by simp
    have hpoly15 : hdlcPolyReflected.getLsbD 15 = true := rfl
    rw [BitVec.getLsbD_xor, hshr15, hpoly15, BitVec.getLsbD_zero] at h15
    exact Bool.noConfusion h15

private theorem hdlcBitSteps_eq_zero (n : Nat) (d : BitVec 16) :
    hdlcBitSteps n d = 0#16 → d = 0#16 := by
  induction n generalizing d with
  | zero => intro h; exact h
  | succ n ih =>
    intro h
    exact hdlcBitStep_eq_zero_iff d (ih (hdlcBitStep d) h)

private theorem hdlcByteStep_injective_crc (c1 c2 : BitVec 16) (b : BitVec 8)
    (h : hdlcByteStep c1 b = hdlcByteStep c2 b) : c1 = c2 := by
  have hxor : hdlcByteStep (c1 ^^^ c2) 0#8 = 0#16 := by
    have := hdlcByteStep_xor c1 c2 b b
    simp only [BitVec.xor_self] at this
    rw [this, h, BitVec.xor_self]
  unfold hdlcByteStep at hxor
  have hzeroExt : (0#8).zeroExtend 16 = 0#16 := rfl
  rw [hzeroExt, BitVec.xor_zero] at hxor
  have hdiff : c1 ^^^ c2 = 0#16 := hdlcBitSteps_eq_zero 8 (c1 ^^^ c2) hxor
  have := congrArg (fun z => z ^^^ c2) hdiff
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this

private theorem c5Crc16HdlcAux_injective_crc (suffix : List (BitVec 8)) :
    ∀ c1 c2, c5Crc16HdlcAux c1 suffix = c5Crc16HdlcAux c2 suffix → c1 = c2 := by
  induction suffix with
  | nil => intro c1 c2 h; exact h
  | cons b rest ih =>
    intro c1 c2 h
    exact hdlcByteStep_injective_crc c1 c2 b (ih _ _ h)

private theorem c5Crc16HdlcAux_append (c : BitVec 16) (xs ys : List (BitVec 8)) :
    c5Crc16HdlcAux c (xs ++ ys) = c5Crc16HdlcAux (c5Crc16HdlcAux c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons x rest ih => exact ih (hdlcByteStep c x)

end CrcLinearAlgebra

/-- **Theorem 1 (Pillar A):** Single-byte `Zbkc CLMUL` Barrett step (`MU16C_24 = 0x00111`,
`P16C = 0x11021`, `rv_brev8`) equals the reflected `c5_crc16_hdlc` byte step for ALL
`crc : BitVec 16` and ALL `b : BitVec 8`. -/
theorem crc16_clmul_single_byte_eq_hdlc (crc : BitVec 16) (b : BitVec 8) :
    clmulOneByteStep crc b = bitrev16 (hdlcByteStep (bitrev16 crc) b) := by
  have hc : clmulOneByteStep crc 0#8 = bitrev16 (hdlcByteStep (bitrev16 crc) 0#8) :=
    linear_eq_of_basis
      (fun c => clmulOneByteStep c 0#8)
      (fun c => bitrev16 (hdlcByteStep (bitrev16 c) 0#8))
      clmulOneByteStep_zero
      (by simp [bitrev16_zero, hdlcByteStep_zero])
      (fun x y => by simpa using clmulOneByteStep_xor x y 0#8 0#8)
      (fun x y => by
        rw [bitrev16_xor]
        have := hdlcByteStep_xor (bitrev16 x) (bitrev16 y) 0#8 0#8
        simp only [BitVec.xor_zero] at this
        rw [this, bitrev16_xor])
      clmulOneByteStep_eq_hdlc_on_c_basis
      crc
  have hb : clmulOneByteStep 0#16 b = bitrev16 (hdlcByteStep (bitrev16 0#16) b) :=
    linear_eq_of_basis
      (fun y => clmulOneByteStep 0#16 y)
      (fun y => bitrev16 (hdlcByteStep (bitrev16 0#16) y))
      clmulOneByteStep_zero
      (by simp [bitrev16_zero, hdlcByteStep_zero])
      (fun x y => by simpa using clmulOneByteStep_xor 0#16 0#16 x y)
      (fun x y => by
        have := hdlcByteStep_xor (bitrev16 0#16) (bitrev16 0#16) x y
        simp only [bitrev16_zero, BitVec.xor_zero] at this
        rw [bitrev16_zero, this, bitrev16_xor])
      clmulOneByteStep_eq_hdlc_on_b_basis
      b
  have hL := clmulOneByteStep_xor crc 0#16 0#8 b
  simp only [BitVec.xor_zero, BitVec.zero_xor] at hL
  have hR := hdlcByteStep_xor (bitrev16 crc) (bitrev16 0#16) 0#8 b
  simp only [bitrev16_zero, BitVec.xor_zero, BitVec.zero_xor] at hR
  rw [hL, hc, hb, bitrev16_zero, ← bitrev16_xor, ← hR]

/-- **Theorem 2 (Pillar A):** Two-byte unrolled `Zbkc CLMUL` Barrett step (`MU16C_32 = 0x11130`,
`P16C = 0x11021`, `rv_brev8`) equals two consecutive reflected `c5_crc16_hdlc` byte steps
for ALL `crc : BitVec 16` and ALL `b0 b1 : BitVec 8`. -/
theorem crc16_clmul_two_byte_eq_hdlc (crc : BitVec 16) (b0 b1 : BitVec 8) :
    clmulTwoByteStep crc b0 b1 =
      bitrev16 (hdlcByteStep (hdlcByteStep (bitrev16 crc) b0) b1) := by
  have hc : clmulTwoByteStep crc 0#8 0#8 =
      clmulOneByteStep (clmulOneByteStep crc 0#8) 0#8 :=
    linear_eq_of_basis
      (fun c => clmulTwoByteStep c 0#8 0#8)
      (fun c => clmulOneByteStep (clmulOneByteStep c 0#8) 0#8)
      clmulTwoByteStep_zero
      (by simp [clmulOneByteStep_zero])
      (fun x y => by simpa using clmulTwoByteStep_xor x y 0#8 0#8 0#8 0#8)
      (fun x y => by
        have h1 := clmulOneByteStep_xor x y 0#8 0#8
        simp only [BitVec.xor_zero] at h1
        rw [h1]
        have h2 := clmulOneByteStep_xor (clmulOneByteStep x 0#8) (clmulOneByteStep y 0#8) 0#8 0#8
        simp only [BitVec.xor_zero] at h2
        exact h2)
      clmulTwoByteStep_eq_two_oneByte_on_c_basis
      crc
  have hb0 : clmulTwoByteStep 0#16 b0 0#8 =
      clmulOneByteStep (clmulOneByteStep 0#16 b0) 0#8 :=
    linear_eq_of_basis
      (fun y => clmulTwoByteStep 0#16 y 0#8)
      (fun y => clmulOneByteStep (clmulOneByteStep 0#16 y) 0#8)
      clmulTwoByteStep_zero
      (by simp [clmulOneByteStep_zero])
      (fun x y => by simpa using clmulTwoByteStep_xor 0#16 0#16 x y 0#8 0#8)
      (fun x y => by
        have h1 := clmulOneByteStep_xor 0#16 0#16 x y
        simp only [BitVec.xor_zero] at h1
        rw [h1]
        have h2 := clmulOneByteStep_xor (clmulOneByteStep 0#16 x) (clmulOneByteStep 0#16 y) 0#8 0#8
        simp only [BitVec.xor_zero] at h2
        exact h2)
      clmulTwoByteStep_eq_two_oneByte_on_b0_basis
      b0
  have hb1 : clmulTwoByteStep 0#16 0#8 b1 =
      clmulOneByteStep (clmulOneByteStep 0#16 0#8) b1 :=
    linear_eq_of_basis
      (fun y => clmulTwoByteStep 0#16 0#8 y)
      (fun y => clmulOneByteStep (clmulOneByteStep 0#16 0#8) y)
      clmulTwoByteStep_zero
      (by simp [clmulOneByteStep_zero])
      (fun x y => by simpa using clmulTwoByteStep_xor 0#16 0#16 0#8 0#8 x y)
      (fun x y => by
        simp only [clmulOneByteStep_zero]
        have h2 := clmulOneByteStep_xor 0#16 0#16 x y
        simp only [BitVec.xor_zero] at h2
        exact h2)
      clmulTwoByteStep_eq_two_oneByte_on_b1_basis
      b1
  have h2eq : clmulTwoByteStep crc b0 b1 = clmulOneByteStep (clmulOneByteStep crc b0) b1 := by
    have hL1 := clmulTwoByteStep_xor crc 0#16 0#8 b0 0#8 b1
    simp only [BitVec.xor_zero, BitVec.zero_xor] at hL1
    have hL2 := clmulTwoByteStep_xor 0#16 0#16 b0 0#8 0#8 b1
    simp only [BitVec.xor_zero, BitVec.zero_xor] at hL2
    rw [hL1, hL2, hc, hb0, hb1]
    simp only [clmulOneByteStep_zero]
    have hR1 := clmulOneByteStep_xor crc 0#16 0#8 b0
    simp only [BitVec.xor_zero, BitVec.zero_xor] at hR1
    have hR2 := clmulOneByteStep_xor (clmulOneByteStep crc 0#8) (clmulOneByteStep 0#16 b0) 0#8 0#8
    simp only [BitVec.xor_zero] at hR2
    have hR3 := clmulOneByteStep_xor (clmulOneByteStep crc b0) 0#16 0#8 b1
    simp only [BitVec.xor_zero, BitVec.zero_xor] at hR3
    rw [← BitVec.xor_assoc, ← hR2, ← hR1, ← hR3]
  rw [h2eq, crc16_clmul_single_byte_eq_hdlc, crc16_clmul_single_byte_eq_hdlc, bitrev16_involutive]

private theorem ttihp27aCrc16ClmulLoop_eq_bitrev_hdlc (bs : List (BitVec 8)) :
    ∀ crc : BitVec 16,
      ttihp27aCrc16ClmulLoop crc bs = bitrev16 (c5Crc16HdlcAux (bitrev16 crc) bs) := by
  match bs with
  | [] =>
    intro crc
    simp [ttihp27aCrc16ClmulLoop, c5Crc16HdlcAux, bitrev16_involutive]
  | [b] =>
    intro crc
    simp [ttihp27aCrc16ClmulLoop, c5Crc16HdlcAux, crc16_clmul_single_byte_eq_hdlc]
  | b0 :: b1 :: rest =>
    intro crc
    unfold ttihp27aCrc16ClmulLoop
    rw [ttihp27aCrc16ClmulLoop_eq_bitrev_hdlc rest, crc16_clmul_two_byte_eq_hdlc,
      bitrev16_involutive]
    rfl

/-- **Theorem 3 (Pillar A):** For EVERY arbitrary byte list `bs : List (BitVec 8)` of ANY
length (empty, odd, even, or multi-kilobyte), ESP32-C5 `c5_crc16_hdlc` and TTIHP27a
`Zbkc CLMUL` `tv_crc16_ccitt_clmul` produce the exact same 16-bit `CRC-16/X-25` FCS! -/
theorem c5_hdlc_eq_ttihp27a_zbkc_clmul (bs : List (BitVec 8)) :
    c5Crc16Hdlc bs = ttihp27aCrc16Clmul bs := by
  unfold c5Crc16Hdlc ttihp27aCrc16Clmul
  rw [ttihp27aCrc16ClmulFinish_eq_not_bitrev16, ttihp27aCrc16ClmulLoop_eq_bitrev_hdlc,
    bitrev16_involutive, bitrev16_ffff]

/-- Standard ASCII `"123456789"` CRC-16/X-25 check vector bytes. -/
def crc16CheckVectorBytes : List (BitVec 8) :=
  [0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8]

/-- **Theorem 4 (Pillar A):** Both `c5Crc16Hdlc` and `ttihp27aCrc16Clmul` evaluate to exact
`0x906E#16` on ASCII `"123456789"`, and to exact `0x0000#16` (`~~~0xFFFF`) on empty `[]`. -/
theorem crc16_x25_standard_check_vector :
    c5Crc16Hdlc crc16CheckVectorBytes = 0x906E#16 ∧
    ttihp27aCrc16Clmul crc16CheckVectorBytes = 0x906E#16 ∧
    c5Crc16Hdlc [] = 0x0000#16 ∧
    ttihp27aCrc16Clmul [] = 0x0000#16 := by
  have hTT : ttihp27aCrc16Clmul crc16CheckVectorBytes = 0x906E#16 := by
    have hs1 : clmulTwoByteStep 0xFFFF#16 0x31#8 0x32#8 = 0xCAB2#16 := by
      simp only [clmulTwoByteStep, rvClmul_tvMu16C32, rvClmul_tvP16C]; decide
    have hs2 : clmulTwoByteStep 0xCAB2#16 0x33#8 0x34#8 = 0xC8D1#16 := by
      simp only [clmulTwoByteStep, rvClmul_tvMu16C32, rvClmul_tvP16C]; decide
    have hs3 : clmulTwoByteStep 0xC8D1#16 0x35#8 0x36#8 = 0xB198#16 := by
      simp only [clmulTwoByteStep, rvClmul_tvMu16C32, rvClmul_tvP16C]; decide
    have hs4 : clmulTwoByteStep 0xB198#16 0x37#8 0x38#8 = 0xA9EF#16 := by
      simp only [clmulTwoByteStep, rvClmul_tvMu16C32, rvClmul_tvP16C]; decide
    have hs5 : clmulOneByteStep 0xA9EF#16 0x39#8 = 0x89F6#16 := by
      simp only [clmulOneByteStep, rvClmul_tvMu16C24, rvClmul_tvP16C]; decide
    simp only [ttihp27aCrc16Clmul, crc16CheckVectorBytes, ttihp27aCrc16ClmulLoop,
      hs1, hs2, hs3, hs4, hs5]
    decide
  refine ⟨?_, hTT, by decide, ?_⟩
  · rw [c5_hdlc_eq_ttihp27a_zbkc_clmul]; exact hTT
  · rw [← c5_hdlc_eq_ttihp27a_zbkc_clmul]; decide

/-- **Theorem 5 (Pillar A):** 100% single-bit error detection across arbitrary-length frames:
flipping ANY single bit `bitIdx < 8` in ANY byte of ANY message strictly changes both
`c5Crc16Hdlc` and `ttihp27aCrc16Clmul`! -/
theorem crc16_x25_single_bit_error_detection
    (pref suff : List (BitVec 8)) (b : BitVec 8) (bitIdx : Nat) (hbit : bitIdx < 8) :
    let bFlip := b ^^^ (1#8 <<< bitIdx)
    c5Crc16Hdlc (pref ++ b :: suff) ≠ c5Crc16Hdlc (pref ++ bFlip :: suff) ∧
    ttihp27aCrc16Clmul (pref ++ b :: suff) ≠ ttihp27aCrc16Clmul (pref ++ bFlip :: suff) := by
  intro bFlip
  have hC5 : c5Crc16Hdlc (pref ++ b :: suff) ≠ c5Crc16Hdlc (pref ++ bFlip :: suff) := by
    intro heq
    unfold c5Crc16Hdlc at heq
    have hnot := congrArg (fun z => ~~~z) heq
    simp only [BitVec.not_not] at hnot
    rw [c5Crc16HdlcAux_append, c5Crc16HdlcAux_append] at hnot
    simp only [c5Crc16HdlcAux] at hnot
    have hstep := c5Crc16HdlcAux_injective_crc suff _ _ hnot
    let c0 := c5Crc16HdlcAux 0xFFFF#16 pref
    have hxor : hdlcByteStep 0#16 (1#8 <<< bitIdx) = 0#16 := by
      have hlin := hdlcByteStep_xor c0 c0 b bFlip
      have hbf : b ^^^ bFlip = 1#8 <<< bitIdx := by
        simp [bFlip, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [BitVec.xor_self, hbf] at hlin
      rw [hlin, hstep, BitVec.xor_self]
    unfold hdlcByteStep at hxor
    rw [BitVec.zero_xor] at hxor
    have hzero := hdlcBitSteps_eq_zero 8 ((1#8 <<< bitIdx).zeroExtend 16) hxor
    have hget := congrArg (fun z => z.getLsbD bitIdx) hzero
    have h16 : bitIdx < 16 := by omega
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, h16, decide_true, Bool.true_and,
      getLsbD_unit_shift hbit, BitVec.getLsbD_zero] at hget
    exact Bool.noConfusion hget
  refine ⟨hC5, ?_⟩
  rw [← c5_hdlc_eq_ttihp27a_zbkc_clmul, ← c5_hdlc_eq_ttihp27a_zbkc_clmul]
  exact hC5

/-! ==========================================================================
    PILLAR B: Rev E `ESP32-C5HF4` <-> `TTIHP27a` Cold-Boot Tile-Mux &
              `2x SN74LVC2G74` `S4-VULN-1` State Machine
    ========================================================================== -/

/-- Exact ESP32-C5HF4 Rev E clocks & UART constants (`c5_tt_boot_mux.h:41-45, 127`). -/
def c5CpuHz : Nat := 240_000_000
def c5XtalHz : Nat := 48_000_000
def c5TtClkHz : Nat := 48_000_000
def c5TtUartDefaultBaud : Nat := 1_000_000
def c5CpuCycPerTtCyc : Nat := c5CpuHz / c5TtClkHz
def c5CpuCycPerUs : Nat := c5CpuHz / 1_000_000

/-- Exact Rev K `ESP32-C5HF4` QFN-48 functional GPIOs (`c5_tt_boot_mux.h:253-274`, closing
  `R1R8-L2`/`R2K8-L1`). -/
-- Pin 9  : C5_XTAL_32K_P (B2: RX8130CE.FOUT via U_FOUT_BUF; B1: Y_C5_32K P)
def c5GpioXtal32kP   : Nat := 0
def c5GpioSdBusSel   : Nat := 1  -- Pin 10 : SD_BUS_SEL_C5 (0=TTIHP27a default, 1=ESP32-C5)
def c5GpioTtSelInc   : Nat := 6  -- Pin 15 : C5_TT_SEL_INC -> U_TT.2 TT_SEL_INC
def c5GpioUart0Cts   : Nat := 7  -- Pin 16 : C5_UART0_CTS <- U_WIFI_LVL Ch3 <- TT_UART_RTS_N
def c5GpioFlCoolPwm  : Nat := 8  -- Pin 17 : C5_FL_COOL_PWM
def c5GpioFlWarmPwm  : Nat := 9  -- Pin 18 : C5_FL_WARM_PWM
def c5GpioSdCsN      : Nat := 10 -- Pin 19 : C5_SD_CS_N
def c5GpioUart0Tx    : Nat := 11 -- Pin 20 : U0TXD -> R_C5_TX_DAMP -> U_WIFI_LVL Ch2 -> TT_UART_RX
def c5GpioUart0Rx    : Nat := 12 -- Pin 21 : U0RXD <- U_WIFI_LVL Ch1 <- TT_UART_TX
def c5GpioUsbDn      : Nat := 13 -- Pin 22 : USB_D-
def c5GpioUsbDp      : Nat := 14 -- Pin 23 : USB_D+
-- Pin 25 : C5_WAKE_TT_N (active-LOW -> U_WIFI_LVL Ch4 -> PCAL6416A P1_7)
def c5GpioWakeTtN    : Nat := 15
-- Pin 33 : C5_TT_SEL_RST (NO WPU! Active-HIGH -> Q_SEL_RST -> TT_SEL_RST_N)
def c5GpioTtSelRst   : Nat := 23
def c5GpioTtLatchClk : Nat := 24 -- Pin 34 : C5_TT_LATCH_CLK -> U_TTLATCH shared 1CLK/2CLK
def c5GpioSdClkEnaD  : Nat := 25 -- Pin 35 : U_TTLATCH 1D (SD_BUS_SEL=0) / C5_SD_CLK (SD_BUS_SEL=1)
def c5GpioSdMosiRstD : Nat := 26 -- Pin 36 : U_TTLATCH 2D (SD_BUS_SEL=0) / C5_SD_MOSI (SD_BUS_SEL=1)
def c5GpioSdMiso     : Nat := 27 -- Pin 37 : C5_SD_MISO
def c5GpioBootN      : Nat := 28 -- Pin 38 : C5_BOOT_N (10k PU + SW_PROG via D_PROG_CC)

/-- Functional Rev K aliases matching `c5_tt_boot_mux.h:276-288`. -/
def c5GpioTtEnaD     : Nat := c5GpioSdClkEnaD
def c5GpioTtRstD     : Nat := c5GpioSdMosiRstD
def c5GpioSdClk      : Nat := c5GpioSdClkEnaD
def c5GpioSdMosi     : Nat := c5GpioSdMosiRstD

/-- All 18 functional Rev K ESP32-C5HF4 GPIOs (`0, 1, 6..15, 23..28`). -/
def c5RevEFunctionalGpios : List Nat :=
  [ c5GpioXtal32kP, c5GpioSdBusSel, c5GpioTtSelInc, c5GpioUart0Cts,
    c5GpioFlCoolPwm, c5GpioFlWarmPwm, c5GpioSdCsN, c5GpioUart0Tx,
    c5GpioUart0Rx, c5GpioUsbDn, c5GpioUsbDp, c5GpioWakeTtN,
    c5GpioTtSelRst, c5GpioTtLatchClk, c5GpioSdClkEnaD, c5GpioSdMosiRstD,
    c5GpioSdMiso, c5GpioBootN ]

/-- Dedicated JTAG-only GPIOs (`GPIO2..5`, `c5_tt_boot_mux.h:255-258`). -/
def c5ReservedJtagGpios : List Nat := [2, 3, 4, 5]

/-- Internal 4 MB flash NC pins on `ESP32-C5HF4` (`GPIO16..22`). -/
def c5InternalFlashNcGpios : List Nat := [16, 17, 18, 19, 20, 21, 22]

/-- Verbatim `c5_pin_is_reserved_jtag_or_flash` (`c5_tt_boot_mux.c`). -/
def c5PinIsReservedJtagOrFlash (pin : Nat) : Bool :=
  (pin ≥ 2 && pin ≤ 5) || (pin ≥ 16 && pin ≤ 22)

/-- Pairwise disjointness check for a list of natural numbers. -/
def listNoDup : List Nat → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && listNoDup xs

/-- **Theorem 6 (Pillar B):** All 18 functional Rev K `ESP32-C5HF4` GPIOs (`GPIO0=32K_P`,
  `GPIO1=SD_BUS_SEL`,
`GPIO6=SEL_INC`, `GPIO7=UART0_CTS`, `GPIO15=WAKE_TT_N`, `GPIO23=SEL_RST`, `GPIO24=LATCH_CLK`,
`GPIO25/26=SD_CLK/MOSI_ENA/RST_D`, `GPIO27=MISO`, `GPIO28=BOOT_N`) are pairwise distinct,
strictly `< 32`, completely disjoint from JTAG (`GPIO2..5`) and C5HF4 internal-flash NC pins
(`GPIO16..22`), and the clock/UART ratios are exact integers (`240M/48M = 5`, `48M/1M = 48`
with `0` remainder — 0.00% baud error with TTIHP27a `UART_CTRL = 48`). -/
theorem c5_reve_gpio_partition_disjoint_and_nc_safe :
    c5RevEFunctionalGpios.length = 18 ∧
    listNoDup c5RevEFunctionalGpios = true ∧
    (∀ p ∈ c5RevEFunctionalGpios, p < 32 ∧ c5PinIsReservedJtagOrFlash p = false) ∧
    (∀ p ∈ c5RevEFunctionalGpios, p ∉ c5ReservedJtagGpios ∧ p ∉ c5InternalFlashNcGpios) ∧
    (∀ p ∈ c5ReservedJtagGpios, c5PinIsReservedJtagOrFlash p = true) ∧
    (∀ p ∈ c5InternalFlashNcGpios, c5PinIsReservedJtagOrFlash p = true) ∧
    c5CpuHz / c5TtClkHz = 5 ∧ c5CpuHz % c5TtClkHz = 0 ∧
    c5CpuHz / 1_000_000 = 240 ∧ c5CpuHz % 1_000_000 = 0 ∧
    c5XtalHz / c5TtUartDefaultBaud = 48 ∧ c5XtalHz % c5TtUartDefaultBaud = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro p hp
    simp only [c5RevEFunctionalGpios, c5GpioXtal32kP, c5GpioSdBusSel, c5GpioTtSelInc,
      c5GpioUart0Cts, c5GpioFlCoolPwm, c5GpioFlWarmPwm, c5GpioSdCsN, c5GpioUart0Tx,
      c5GpioUart0Rx, c5GpioUsbDn, c5GpioUsbDp, c5GpioWakeTtN, c5GpioTtSelRst,
      c5GpioTtLatchClk, c5GpioSdClkEnaD, c5GpioSdMosiRstD, c5GpioSdMiso, c5GpioBootN,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [c5RevEFunctionalGpios, c5GpioXtal32kP, c5GpioSdBusSel, c5GpioTtSelInc,
      c5GpioUart0Cts, c5GpioFlCoolPwm, c5GpioFlWarmPwm, c5GpioSdCsN, c5GpioUart0Tx,
      c5GpioUart0Rx, c5GpioUsbDn, c5GpioUsbDp, c5GpioWakeTtN, c5GpioTtSelRst,
      c5GpioTtLatchClk, c5GpioSdClkEnaD, c5GpioSdMosiRstD, c5GpioSdMiso, c5GpioBootN,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [c5ReservedJtagGpios, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [c5InternalFlashNcGpios, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Timing constants for `Q_SEL_RST` and tile mux (`c5_tt_boot_mux.h:293-298`). -/
def c5TtMaxTileIndex : Nat := 1023
def c5TtS4HardMin48mCyc : Nat := 4
def c5TtS4Default48mCyc : Nat := 8
def c5TtMuxPulseUs : Nat := 2
def c5TtSelRstRiseUs : Nat := 5
def c5TtBootReadyByte : BitVec 8 := 0xAA#8

/-- Formal electrical model of `Q_SEL_RST` NFET inverter + pull-up resistor (`GPIO23 =
  C5_TT_SEL_RST`):
gate driven HIGH (`c5Gpio23 = true`) pulls `TT_SEL_RST_N` LOW (`false`);
gate driven LOW / released (`c5Gpio23 = false`) turns NFET OFF so pull-up drives
`TT_SEL_RST_N` HIGH (`true`). -/
def qSelRstNfetOut (c5Gpio23 : Bool) : Bool := !c5Gpio23

/-- **Theorem 7 (Pillar B):** Exact polarity & RC rise-margin specification of the Rev K
`Q_SEL_RST` NFET inverter (`c5Gpio23 = true ↔ ttSelRstN = false`, involutive, and
`5 us` open-drain pull-up rise margin `≥ 2 us` mux pulse width). -/
theorem c5_q_sel_rst_inverter_polarity (c5Gpio23 : Bool) :
    (qSelRstNfetOut c5Gpio23 = false ↔ c5Gpio23 = true) ∧
    (qSelRstNfetOut c5Gpio23 = true ↔ c5Gpio23 = false) ∧
    qSelRstNfetOut true = false ∧
    qSelRstNfetOut false = true ∧
    c5TtSelRstRiseUs ≥ c5TtMuxPulseUs := by
  cases c5Gpio23 <;> simp [qSelRstNfetOut, c5TtSelRstRiseUs, c5TtMuxPulseUs]

/-- C5 error codes (`c5_tt_boot_mux.h:187-197`). -/
def c5Ok : Int := 0
def c5ErrInval : Int := -1
def c5ErrS4Vuln1 : Int := -9
def c5ErrBootTimeout : Int := -10
def c5ErrNotLatched : Int := -11

/-- Dual `TCA6408ARSVR` I2C expander constants (`c5_tt_boot_mux.h:130-157`). -/
def c5TcaOutAddr : BitVec 8 := 0x20#8
def c5TcaInAddr : BitVec 8 := 0x21#8
def c5TcaBitPeriphRailLatch : BitVec 8 := 0x01#8
def c5TcaBitTouchPwrEnN     : BitVec 8 := 0x02#8
def c5TcaBitTouchRstN       : BitVec 8 := 0x04#8
def c5TcaBitSdPwrEnN        : BitVec 8 := 0x08#8
def c5TcaBitWifiPwrEnN      : BitVec 8 := 0x10#8
def c5TcaBitPsramPwrEnN     : BitVec 8 := 0x20#8
def c5TcaBitFlBoostEn       : BitVec 8 := 0x40#8
def c5TcaBitSdBusSelC5      : BitVec 8 := 0x80#8
def c5TcaOutConfigMask      : BitVec 8 := 0x00#8
def c5TcaOutSafeInit        : BitVec 8 := 0x0B#8
def c5TcaInBitFlMuxSel      : BitVec 8 := 0x80#8
def c5TcaInConfigMask       : BitVec 8 := 0x7F#8
def c5TcaInSafeInit         : BitVec 8 := 0x00#8

/-- Hardware model of Rev J single `SN74LVC74ABQAR` Dual D-FF (shared `SYS_RST_N` POR clear) +
Tiny Tapeout 10-bit tile mux + dual `TCA6408A` expanders. -/
structure C5HwState where
  pinEnaD       : Bool
  pinRstD       : Bool
  latchedEna    : Bool
  latchedRstN   : Bool
  muxCounter    : Nat
  holdSinceEna  : Nat
  holdInReset   : Nat
  ttBootReady   : Bool
  tcaInit       : Bool
  tcaOutShadow  : BitVec 8
  tcaCfgShadow  : BitVec 8
  tcaInOutShadow : BitVec 8
  tcaInCfgShadow : BitVec 8
  selfPoweredOff : Bool
  deriving DecidableEq, Repr

/-- Power-on-reset (`POR RC -> CLR#`) initial hardware state: latches forced `(ENA=0, RST_N=0)`. -/
def c5HwPorInit : C5HwState :=
  { pinEnaD := false
    pinRstD := false
    latchedEna := false
    latchedRstN := false
    muxCounter := 0
    holdSinceEna := 0
    holdInReset := 0
    ttBootReady := false
    tcaInit := false
    tcaOutShadow := 0#8
    tcaCfgShadow := 0xFF#8
    tcaInOutShadow := 0#8
    tcaInCfgShadow := 0xFF#8
    selfPoweredOff := false }

/-- Forbidden `S4-VULN-1` glitch state: `TT_CTRL_ENA = 0` while `TT_RST_N = 1`. -/
def isForbiddenS4State (s : C5HwState) : Prop :=
  s.latchedEna = false ∧ s.latchedRstN = true

/-- Safe `S4-VULN-1` invariant: NEVER in `(ENA=0, RST_N=1)`. -/
def s4SafeState (s : C5HwState) : Prop :=
  ¬ isForbiddenS4State s

/-- Hardware primitive actions executed by `c5_tt_boot_mux.c`. -/
inductive C5HwOp where
  | setPins (enaD rstD : Bool)
  | clockLatch
  | delay48m (cyc : Nat)
  | pulseSelRst
  | pulseSelInc
  deriving DecidableEq, Repr

/-- Single-step semantics on `C5HwState`. -/
def c5HwStep (s : C5HwState) : C5HwOp → C5HwState
  | .setPins e r => { s with pinEnaD := e, pinRstD := r }
  | .clockLatch =>
      { s with
        latchedEna := s.pinEnaD
        latchedRstN := s.pinRstD
        holdSinceEna := if s.pinEnaD && !s.pinRstD then 0 else s.holdSinceEna
        holdInReset := if s.latchedRstN && !s.pinRstD then 0 else s.holdInReset }
  | .delay48m cyc =>
      { s with
        holdSinceEna := if s.latchedEna && !s.latchedRstN then s.holdSinceEna
          + cyc else s.holdSinceEna
        holdInReset := if !s.latchedRstN then s.holdInReset + cyc else s.holdInReset }
  | .pulseSelRst =>
      -- Drives GPIO1=1 -> Q_SEL_RST pulls TT_SEL_RST_N LOW (zeros mux), then GPIO1=0 -> HIGH
      { s with muxCounter := if qSelRstNfetOut true == false then 0 else s.muxCounter }
  | .pulseSelInc =>
      { s with muxCounter := (s.muxCounter + 1) % 1024 }

/-- Execute an operation trace and record every visited state (including start state). -/
def c5RunTrace (s : C5HwState) : List C5HwOp → List C5HwState
  | [] => [s]
  | op :: ops => s :: c5RunTrace (c5HwStep s op) ops

/-- Final state after executing an operation trace. -/
def c5ExecOps (s : C5HwState) : List C5HwOp → C5HwState
  | [] => s
  | op :: ops => c5ExecOps (c5HwStep s op) ops

/-- Verbatim operation schedule of `c5_tt_cold_boot_select_tile` (`c5_tt_boot_mux.c:535-585`). -/
def c5ColdBootOps (s0 : C5HwState) (tileIndex hold48m : Nat) : List C5HwOp :=
  let teardown : List C5HwOp :=
    if s0.latchedEna then
      [ .setPins true false, .clockLatch, .delay48m c5TtS4Default48mCyc ]
    else []
  teardown ++
  [ .setPins false false, .clockLatch, .delay48m c5TtS4Default48mCyc, .pulseSelRst ] ++
  List.replicate tileIndex C5HwOp.pulseSelInc ++
  [ .setPins true false, .clockLatch, .delay48m hold48m, .setPins true true, .clockLatch ]

/-- Result of `c5_tt_cold_boot_select_tile` (`c5_tt_boot_mux.c:508-613`). -/
def c5ColdBootSelectTile (s0 : C5HwState) (tileIndex postEnaHold48m : Nat)
    (rxBootReady : Bool) : Int × C5HwState × List C5HwState :=
  if tileIndex > c5TtMaxTileIndex then
    (c5ErrInval, s0, [s0])
  else if postEnaHold48m != 0 && postEnaHold48m < c5TtS4HardMin48mCyc then
    (c5ErrS4Vuln1, s0, [s0])
  else
    let effHold := if postEnaHold48m == 0 then c5TtS4Default48mCyc else postEnaHold48m
    let ops := c5ColdBootOps s0 tileIndex effHold
    let tr := c5RunTrace s0 ops
    let sFinal := c5ExecOps s0 ops
    if rxBootReady then
      (c5Ok, { sFinal with ttBootReady := true }, tr)
    else
      (c5ErrBootTimeout, { sFinal with ttBootReady := false }, tr)

private theorem c5RunTrace_append (s : C5HwState) (ops1 ops2 : List C5HwOp) :
    ∀ st ∈ c5RunTrace s (ops1 ++ ops2),
      st ∈ c5RunTrace s ops1 ∨ st ∈ c5RunTrace (c5ExecOps s ops1) ops2 := by
  induction ops1 generalizing s with
  | nil =>
    intro st hst
    exact Or.inr hst
  | cons op rest ih =>
    intro st hst
    simp only [List.cons_append, c5RunTrace, List.mem_cons] at hst
    rcases hst with rfl | hrest
    · exact Or.inl (by simp [c5RunTrace])
    · rcases ih (c5HwStep s op) st hrest with h1 | h2
      · exact Or.inl (by simp [c5RunTrace, h1])
      · exact Or.inr h2

private theorem c5ExecOps_append (s : C5HwState) (ops1 ops2 : List C5HwOp) :
    c5ExecOps s (ops1 ++ ops2) = c5ExecOps (c5ExecOps s ops1) ops2 := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (c5HwStep s op)

private theorem c5ExecOps_replicate_inc (n : Nat) (s : C5HwState) (hm : s.muxCounter < 1024) :
    c5ExecOps s (List.replicate n C5HwOp.pulseSelInc) =
      { s with muxCounter := (s.muxCounter + n) % 1024 } := by
  induction n generalizing s with
  | zero =>
    simp [c5ExecOps, Nat.mod_eq_of_lt hm]
  | succ n ih =>
    simp only [List.replicate_succ, c5ExecOps, c5HwStep]
    have hm1 : (s.muxCounter + 1) % 1024 < 1024 := Nat.mod_lt _ (by omega)
    rw [ih _ hm1]
    have hmod : ((s.muxCounter + 1) % 1024 + n) % 1024 = (s.muxCounter + (n + 1)) % 1024 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simp [hmod]

private theorem c5RunTrace_replicate_inc_preserves_latch (n : Nat) (s : C5HwState) :
    ∀ st ∈ c5RunTrace s (List.replicate n C5HwOp.pulseSelInc),
      st.latchedEna = s.latchedEna ∧ st.latchedRstN = s.latchedRstN := by
  induction n generalizing s with
  | zero =>
    intro st hst
    simp only [List.replicate_zero, c5RunTrace, List.mem_singleton] at hst
    subst hst; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro st hst
    simp only [List.replicate_succ, c5RunTrace, List.mem_cons] at hst
    rcases hst with rfl | hrest
    · exact ⟨rfl, rfl⟩
    · exact ih (c5HwStep s .pulseSelInc) st hrest

/-- **Theorem 8 (Pillar B):** Formal `S4-VULN-1` verification of `c5_tt_cold_boot_select_tile`
on the `2x SN74LVC2G74DCUR` latch + 10-bit tile-mux hardware trace model:
- Rejects `tileIndex > 1023` with `C5_ERR_INVAL (-1)` without mutating hardware state,
- Rejects `0 < postEnaHold48m < 4` with `C5_ERR_S4_VULN_1 (-9)` without mutating hardware state,
- From POR `CLR#` `(ENA=0, RST_N=0)` (or ANY safe latch state `s4SafeState s0`),
  valid calls (`tileIndex ≤ 1023`, `postEnaHold48m = 0 ∨ postEnaHold48m ≥ 4`) select exact
  `muxCounter = tileIndex`, hold `(ENA=1, RST_N=0)` for `≥ 4` cycles @ `48 MHz` BEFORE
  latching `(ENA=1, RST_N=1)`, finish in `(ENA=1, RST_N=1)`, and NEVER visit the forbidden
  glitch state `(ENA=0, RST_N=1)` at ANY step of the trace! -/
theorem c5_s4_vuln1_cold_boot_select_safe (s0 : C5HwState) (tileIndex postEnaHold48m : Nat)
    (rxBootReady : Bool) :
    (tileIndex > c5TtMaxTileIndex →
      (c5ColdBootSelectTile s0 tileIndex postEnaHold48m rxBootReady).1 = c5ErrInval ∧
      (c5ColdBootSelectTile s0 tileIndex postEnaHold48m rxBootReady).2.1 = s0) ∧
    (tileIndex ≤ c5TtMaxTileIndex → postEnaHold48m > 0 → postEnaHold48m < c5TtS4HardMin48mCyc →
      (c5ColdBootSelectTile s0 tileIndex postEnaHold48m rxBootReady).1 = c5ErrS4Vuln1 ∧
      (c5ColdBootSelectTile s0 tileIndex postEnaHold48m rxBootReady).2.1 = s0) ∧
    (s4SafeState s0 →
      tileIndex ≤ c5TtMaxTileIndex →
      (postEnaHold48m = 0 ∨ postEnaHold48m ≥ c5TtS4HardMin48mCyc) →
      let res := c5ColdBootSelectTile s0 tileIndex postEnaHold48m rxBootReady
      res.2.1.muxCounter = tileIndex ∧
      res.2.1.latchedEna = true ∧
      res.2.1.latchedRstN = true ∧
      res.2.1.holdSinceEna ≥ c5TtS4HardMin48mCyc ∧
      (rxBootReady = true → res.1 = c5Ok ∧ res.2.1.ttBootReady = true) ∧
      (∀ st ∈ res.2.2, s4SafeState st)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    unfold c5ColdBootSelectTile
    simp [hgt]
  · intro hle hpos hlt
    unfold c5ColdBootSelectTile
    have hnotgt : ¬ (tileIndex > c5TtMaxTileIndex) := by omega
    have hne : (postEnaHold48m != 0) = true := by
      cases postEnaHold48m with
      | zero => omega
      | succ _ => rfl
    have hcond : ((postEnaHold48m != 0) && decide (postEnaHold48m < c5TtS4HardMin48mCyc)) = true
      := by
      simp [hne, hlt]
    simp [hnotgt, hcond]
  · intro hsafe hle hhold
    unfold c5ColdBootSelectTile
    have hnotgt : ¬ (tileIndex > c5TtMaxTileIndex) := by omega
    have hnotbad : ((postEnaHold48m != 0) && decide (postEnaHold48m < c5TtS4HardMin48mCyc)) = false
      := by
      rcases hhold with rfl | hge
      · decide
      · have : ¬ (postEnaHold48m < c5TtS4HardMin48mCyc) := by omega
        simp [this]
    simp only [hnotgt, ↓reduceIte, hnotbad, Bool.false_eq_true]
    let effHold := if postEnaHold48m == 0 then c5TtS4Default48mCyc else postEnaHold48m
    have heffGe : effHold ≥ c5TtS4HardMin48mCyc := by
      rcases hhold with rfl | hge
      · decide
      · cases hzero : (postEnaHold48m == 0)
        · simpa [effHold, hzero] using hge
        · simp [effHold, hzero, c5TtS4Default48mCyc, c5TtS4HardMin48mCyc]
    -- Split c5ColdBootOps into its 4 phases: teardown, resetMux, incPulses, enableAndRelease
    let opsTear : List C5HwOp :=
      if s0.latchedEna then [ .setPins true false, .clockLatch,
        .delay48m c5TtS4Default48mCyc ] else []
    let opsReset : List C5HwOp :=
      [ .setPins false false, .clockLatch, .delay48m c5TtS4Default48mCyc, .pulseSelRst ]
    let opsInc : List C5HwOp := List.replicate tileIndex C5HwOp.pulseSelInc
    let opsEn : List C5HwOp :=
      [ .setPins true false, .clockLatch, .delay48m effHold, .setPins true true, .clockLatch ]
    have hops : c5ColdBootOps s0 tileIndex effHold = opsTear ++ opsReset ++ opsInc ++ opsEn := rfl
    let s1 := c5ExecOps s0 opsTear
    let s2 := c5ExecOps s1 opsReset
    let s3 := c5ExecOps s2 opsInc
    let s4 := c5ExecOps s3 opsEn
    have hs2_fields : s2.latchedEna = false ∧ s2.latchedRstN = false ∧ s2.muxCounter = 0 := by
      simp [s2, opsReset, c5ExecOps, c5HwStep, qSelRstNfetOut]
    have hs3_eq : s3 = { s2 with muxCounter := tileIndex } := by
      have hm0 : s2.muxCounter < 1024 := by rw [hs2_fields.2.2]; omega
      have hrep := c5ExecOps_replicate_inc tileIndex s2 hm0
      have hlt : tileIndex < 1024 := by
        unfold c5TtMaxTileIndex at hle
        omega
      rw [hs2_fields.2.2, Nat.zero_add, Nat.mod_eq_of_lt hlt] at hrep
      exact hrep
    have hs4_fields :
        s4.muxCounter = tileIndex ∧
        s4.latchedEna = true ∧
        s4.latchedRstN = true ∧
        s4.holdSinceEna = effHold := by
      simp [s4, opsEn, hs3_eq, c5ExecOps, c5HwStep]
    have hExecFull : c5ExecOps s0 (c5ColdBootOps s0 tileIndex effHold) = s4 := by
      rw [hops, c5ExecOps_append, c5ExecOps_append, c5ExecOps_append]
    -- Trace safety across all 4 phases
    have hTrTear : ∀ st ∈ c5RunTrace s0 opsTear, s4SafeState st := by
      intro st hst
      cases hEna : s0.latchedEna
      · simp only [opsTear, hEna, Bool.false_eq_true, ↓reduceIte, c5RunTrace,
          List.mem_singleton] at hst
        subst hst; exact hsafe
      · simp only [opsTear, hEna, ↓reduceIte, c5RunTrace, c5HwStep, List.mem_cons,
          List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl | rfl | rfl
        · exact hsafe
        · intro ⟨h1, _⟩; exact Bool.noConfusion h1
        · intro ⟨h1, _⟩; exact Bool.noConfusion h1
        · intro ⟨h1, _⟩; exact Bool.noConfusion h1
    have hs1_safe_rst : s1.latchedRstN = false ∨ s1.latchedEna = false ∧ s1.latchedRstN = false
      := by
      cases hEna : s0.latchedEna
      · have hRst : s0.latchedRstN = false := by
          cases hR : s0.latchedRstN
          · rfl
          · exfalso; exact hsafe ⟨hEna, hR⟩
        exact Or.inl (by simp [s1, opsTear, hEna, c5ExecOps, hRst])
      · exact Or.inl (by simp [s1, opsTear, hEna, c5ExecOps, c5HwStep])
    have hs1_rst_false : s1.latchedRstN = false := by
      rcases hs1_safe_rst with h | ⟨_, h⟩ <;> exact h
    have hTrReset : ∀ st ∈ c5RunTrace s1 opsReset, s4SafeState st := by
      intro st hst
      simp only [opsReset, c5RunTrace, c5HwStep, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl
      · intro ⟨_, h2⟩; exact Bool.noConfusion (h2.symm.trans hs1_rst_false)
      · intro ⟨_, h2⟩; exact Bool.noConfusion (h2.symm.trans hs1_rst_false)
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
    have hTrInc : ∀ st ∈ c5RunTrace s2 opsInc, s4SafeState st := by
      intro st hst
      have ⟨_, hr⟩ := c5RunTrace_replicate_inc_preserves_latch tileIndex s2 st hst
      intro ⟨_, h2⟩
      exact Bool.noConfusion (h2.symm.trans (hr.trans hs2_fields.2.1))
    have hTrEn : ∀ st ∈ c5RunTrace s3 opsEn, s4SafeState st := by
      intro st hst
      simp only [opsEn, hs3_eq, c5RunTrace, c5HwStep, List.mem_cons, List.not_mem_nil,
        or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
      · intro ⟨_, h2⟩; exact Bool.noConfusion (h2.symm.trans hs2_fields.2.1)
      · intro ⟨_, h2⟩; exact Bool.noConfusion (h2.symm.trans hs2_fields.2.1)
      · intro ⟨h1, _⟩; exact Bool.noConfusion h1
      · intro ⟨h1, _⟩; exact Bool.noConfusion h1
      · intro ⟨h1, _⟩; exact Bool.noConfusion h1
      · intro ⟨h1, _⟩; exact Bool.noConfusion h1
    have hTraceSafe : ∀ st ∈ c5RunTrace s0 (c5ColdBootOps s0 tileIndex effHold), s4SafeState st
      := by
      intro st hst
      rw [hops] at hst
      rcases c5RunTrace_append s0 (opsTear ++ opsReset ++ opsInc) opsEn st hst with h123 | h4
      · rcases c5RunTrace_append s0 (opsTear ++ opsReset) opsInc st h123 with h12 | h3
        · rcases c5RunTrace_append s0 opsTear opsReset st h12 with h1 | h2
          · exact hTrTear st h1
          · exact hTrReset st h2
        · rw [c5ExecOps_append] at h3
          exact hTrInc st h3
      · rw [c5ExecOps_append, c5ExecOps_append] at h4
        exact hTrEn st h4
    dsimp only [effHold] at hExecFull hTraceSafe
    cases rxBootReady
    · simp only [Bool.false_eq_true, ↓reduceIte, hExecFull]
      exact ⟨hs4_fields.1, hs4_fields.2.1, hs4_fields.2.2.1,
        by omega, fun h => False.elim h, hTraceSafe⟩
    · simp only [↓reduceIte, hExecFull]
      exact ⟨hs4_fields.1, hs4_fields.2.1, hs4_fields.2.2.1,
        by omega, fun _ => ⟨trivial, trivial⟩, hTraceSafe⟩

/-- Verbatim `c5_tt_safe_deselect_tile` operation schedule (`c5_tt_boot_mux.c:615-631`). -/
def c5SafeDeselectOps (s0 : C5HwState) : List C5HwOp :=
  [ .setPins s0.latchedEna false,
    .clockLatch,
    .delay48m c5TtS4Default48mCyc,
    .setPins false false,
    .clockLatch ]

/-- Verbatim `c5_tt_safe_deselect_tile` model. -/
def c5SafeDeselectTile (s0 : C5HwState) : Int × C5HwState × List C5HwState :=
  let ops := c5SafeDeselectOps s0
  let sF := c5ExecOps s0 ops
  (c5Ok, { sF with ttBootReady := false }, c5RunTrace s0 ops)

/-- Verbatim `c5_tca6408a_init` shadow update (`c5_tt_boot_mux.c:740-775`). -/
def c5TcaInit (s : C5HwState) : C5HwState :=
  { s with
    tcaInit := true
    tcaOutShadow := c5TcaOutSafeInit
    tcaCfgShadow := c5TcaOutConfigMask
    tcaInOutShadow := c5TcaInSafeInit
    tcaInCfgShadow := c5TcaInConfigMask }

/-- Verbatim `c5_power_down_zero_ua` model (`c5_tt_boot_mux.c:850-909`). -/
def c5PowerDownZeroUa (s0 : C5HwState) : Int × C5HwState :=
  if !s0.latchedRstN || !s0.latchedEna || !s0.ttBootReady then
    (c5ErrNotLatched, s0)
  else
    let s1 := if s0.tcaInit then s0 else c5TcaInit s0
    let inOut := s1.tcaInOutShadow &&& (~~~c5TcaInBitFlMuxSel)
    let nextOut := (s1.tcaOutShadow &&& (~~~c5TcaBitSdBusSelC5)) ||| c5TcaBitWifiPwrEnN
    (c5Ok, { s1 with
      tcaInOutShadow := inOut
      tcaOutShadow := nextOut
      selfPoweredOff := true })

/-- **Theorem 9 (Pillar B):** `c5_tt_safe_deselect_tile` ALWAYS sequences
`(1,1) -> (1,0)` with `8 >= 4` cycles @ `48 MHz` hold before `(0,0)` without EVER
visiting `(0,1)`; AND `c5_power_down_zero_ua` refuses (`C5_ERR_NOT_LATCHED = -11`) unless
`(latchedEna = true ∧ latchedRstN = true ∧ ttBootReady = true)`, and when permitted cuts
`TPS22918` (`0x20` P4 `WIFI_PWR_EN_N = 1`), returns SD & FL muxes to TTIHP27a (`0x20` P7 = 0,
`0x21` P7 `FL_MUX_SEL = 0`), while `0x20` P5 is `PSRAM_PWR_EN_N` (zero `CHIP_PU` self-reset!). -/
theorem c5_s4_vuln1_safe_deselect_and_poweroff_guard (s0 : C5HwState) :
    -- Part 1: Safe deselect from any safe state (in particular running (1,1))
    (s4SafeState s0 →
      let d := c5SafeDeselectTile s0
      d.1 = c5Ok ∧
      d.2.1.latchedEna = false ∧
      d.2.1.latchedRstN = false ∧
      d.2.1.holdInReset ≥ c5TtS4Default48mCyc ∧
      d.2.1.ttBootReady = false ∧
      (∀ st ∈ d.2.2, s4SafeState st)) ∧
    -- Part 2: Power-down refuses if NOT safely latched + boot-ready
    ((s0.latchedEna = false ∨ s0.latchedRstN = false ∨ s0.ttBootReady = false) →
      (c5PowerDownZeroUa s0).1 = c5ErrNotLatched ∧
      (c5PowerDownZeroUa s0).2.selfPoweredOff = s0.selfPoweredOff) ∧
    -- Part 3: Power-down when safely latched & ready cuts WIFI_PWR_EN# and returns SD/FL muxes
    (s0.latchedEna = true → s0.latchedRstN = true → s0.ttBootReady = true →
      let p := c5PowerDownZeroUa s0
      p.1 = c5Ok ∧
      p.2.selfPoweredOff = true ∧
      (p.2.tcaOutShadow &&& c5TcaBitWifiPwrEnN) = c5TcaBitWifiPwrEnN ∧
      (p.2.tcaOutShadow &&& c5TcaBitSdBusSelC5) = 0#8 ∧
      (p.2.tcaInOutShadow &&& c5TcaInBitFlMuxSel) = 0#8 ∧
      p.2.latchedEna = true ∧ p.2.latchedRstN = true) ∧
    -- Part 4: Dual TCA6408A Rev E expander defaults & bit definitions
    ((c5TcaBitWifiPwrEnN = (1#8 <<< 4)) ∧
     (c5TcaBitPsramPwrEnN = (1#8 <<< 5)) ∧
     (c5TcaInBitFlMuxSel = (1#8 <<< 7)) ∧
     (c5TcaInSafeInit &&& c5TcaInBitFlMuxSel) = 0#8 ∧
     c5TcaOutSafeInit = (c5TcaBitPeriphRailLatch ||| c5TcaBitTouchPwrEnN ||| c5TcaBitSdPwrEnN) ∧
     c5TcaOutAddr ≠ c5TcaInAddr) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro hsafe
    unfold c5SafeDeselectTile c5SafeDeselectOps
    simp only [c5ExecOps, c5HwStep, c5RunTrace, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨trivial, trivial, trivial, ?_, trivial, ?_⟩
    · simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · intro st hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsafe
      · exact hsafe
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
      · intro ⟨_, h2⟩; exact Bool.noConfusion h2
  · intro hnot
    unfold c5PowerDownZeroUa
    rcases hnot with h | h | h <;> simp [h]
  · intro h1 h2 h3
    unfold c5PowerDownZeroUa
    simp only [h1, h2, h3, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i _hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases c5TcaBitWifiPwrEnN.getLsbD i <;> simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hdisj : (c5TcaBitWifiPwrEnN &&& c5TcaBitSdBusSelC5) = 0#8 := by decide
      have h0 := congrArg (fun z => z.getLsbD i) hdisj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi,
        decide_true, Bool.true_and, BitVec.getLsbD_zero]
      cases hbit : c5TcaBitSdBusSelC5.getLsbD i
      · simp
      · simp_all
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_zero]
      cases c5TcaInBitFlMuxSel.getLsbD i <;> simp
    · cases s0.tcaInit <;> simp [c5TcaInit, h1]
    · cases s0.tcaInit <;> simp [c5TcaInit, h2]

/-- Framed UART0/SPI bridge constants (`c5_tt_boot_mux.h:162-169`). -/
def c5BridgeMagic0 : BitVec 8 := 0x54#8
def c5BridgeMagic1 : BitVec 8 := 0x54#8
def c5BridgeHdrLen : Nat := 6
def c5BridgeCrcLen : Nat := 2
def c5BridgeMaxChunkBytes : Nat := 512
def c5BridgeMaxPayload : Nat := c5BridgeMaxChunkBytes + 8
def c5BridgeMaxFrameBytes : Nat := c5BridgeHdrLen + c5BridgeMaxPayload + c5BridgeCrcLen

/-- Build a framed bridge packet verbatim per `c5_bridge_send_frame`
  (`c5_tt_boot_mux.c:970-984`). -/
def buildBridgeFrame (cmd seq : BitVec 8) (payload : List (BitVec 8)) : List (BitVec 8) :=
  let plen := payload.length
  let lenLo : BitVec 8 := BitVec.ofNat 8 (plen % 256)
  let lenHi : BitVec 8 := BitVec.ofNat 8 (plen / 256)
  let body := [c5BridgeMagic0, c5BridgeMagic1, cmd, seq, lenLo, lenHi] ++ payload
  let crc := c5Crc16Hdlc body
  let crcLo : BitVec 8 := (crc &&& 0xFF#16).setWidth 8
  let crcHi : BitVec 8 := (crc >>> 8).setWidth 8
  body ++ [crcLo, crcHi]

/-- Chunk count calculation verbatim from `c5_bridge_push_book_stream` (`c5_tt_boot_mux.c:1009`). -/
def bridgeTotalChunks (totalLen : Nat) : Nat :=
  (totalLen + c5BridgeMaxChunkBytes - 1) / c5BridgeMaxChunkBytes

/-- **Theorem 10 (Pillar B):** Rev E framed UART packet layout & chunking completeness:
- Exact header/payload/CRC bounds (`6 + 520 + 2 = 528 = C5_BRIDGE_MAX_FRAME_BYTES`),
- Any valid payload (`≤ 520 B`) builds a frame of length `≤ 528 B` whose ESP32-C5 CRC-16
  body FCS equals TTIHP27a's `Zbkc CLMUL` `ttihp27aCrc16Clmul`,
- Chunking (`total_chunks = (total_len + 511) / 512`) satisfies exact covering
  `total_chunks * 512 ≥ total_len` and tightness `(total_chunks - 1) * 512 < total_len`,
  never overflows 32 bits for any book `total_len ≤ 32 MiB` (and in fact any `total_len + 511 <
  2^32`),
  and every `BOOK_BEGIN` (`10 B`), `BOOK_CHUNK` (`6 + n ≤ 518 B`), and `BOOK_COMMIT` (`8 B`)
  fits strictly inside `C5_BRIDGE_MAX_PAYLOAD = 520 B`! -/
theorem c5_bridge_frame_bounds_and_crc_soundness
    (cmd seq : BitVec 8) (payload : List (BitVec 8)) (hplen : payload.length ≤ c5BridgeMaxPayload)
    (totalLen : Nat) (hpos : 0 < totalLen) (hnoovf : totalLen + 511 < 2 ^ 32)
    (chunkN : Nat) (hcn : chunkN ≤ c5BridgeMaxChunkBytes) :
    c5BridgeMaxPayload = 520 ∧
    c5BridgeMaxFrameBytes = 528 ∧
    (buildBridgeFrame cmd seq payload).length = c5BridgeHdrLen + payload.length + c5BridgeCrcLen ∧
    (buildBridgeFrame cmd seq payload).length ≤ c5BridgeMaxFrameBytes ∧
    let body := [c5BridgeMagic0, c5BridgeMagic1, cmd, seq,
                 BitVec.ofNat 8 (payload.length % 256),
                 BitVec.ofNat 8 (payload.length / 256)] ++ payload
    c5Crc16Hdlc body = ttihp27aCrc16Clmul body ∧
    bridgeTotalChunks totalLen * c5BridgeMaxChunkBytes ≥ totalLen ∧
    (bridgeTotalChunks totalLen - 1) * c5BridgeMaxChunkBytes < totalLen ∧
    totalLen + c5BridgeMaxChunkBytes - 1 < 2 ^ 32 ∧
    10 ≤ c5BridgeMaxPayload ∧
    6 + chunkN ≤ c5BridgeMaxPayload ∧
    8 ≤ c5BridgeMaxPayload := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, by decide⟩
  · simp [buildBridgeFrame, c5BridgeHdrLen, c5BridgeCrcLen]; omega
  · simp only [buildBridgeFrame, List.length_append, List.length_cons, List.length_nil]
    unfold c5BridgeMaxFrameBytes c5BridgeHdrLen c5BridgeCrcLen c5BridgeMaxPayload
      c5BridgeMaxChunkBytes at *
    omega
  · exact c5_hdlc_eq_ttihp27a_zbkc_clmul _
  · unfold bridgeTotalChunks c5BridgeMaxChunkBytes; omega
  · unfold bridgeTotalChunks c5BridgeMaxChunkBytes; omega
  · unfold c5BridgeMaxChunkBytes; omega
  · unfold c5BridgeMaxPayload c5BridgeMaxChunkBytes at *; omega


end

end BootAndBridge
