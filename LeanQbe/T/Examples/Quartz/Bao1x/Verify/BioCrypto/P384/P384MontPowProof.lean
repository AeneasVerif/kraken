/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384MontWrapProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CurveMath
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `mont_pow` (`P384MontPowProof`)

Exact machine-code lifting directly over `P384SafeSteps` (368 B = 92 words stack):
- `mont_pow_spec` (`0x6009_0d3c`) — exact 384-bit square-and-multiply matching `montPowSpec`!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Bit-Extraction & `montPowLoop` Structural Lemmas -/

/-- Process `k` bits starting at bit index `lo` (MSB-first: `lo + k - 1` down to `lo`). -/
private def montPowBits (mul : Nat → Nat → Nat) (base exp lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let sq := mul acc acc
    let acc' := if (exp / 2 ^ (lo + k)) % 2 = 1 then mul sq base else sq
    montPowBits mul base exp lo k acc'

private theorem montPowLoop_split (mul : Nat → Nat → Nat) (base exp lo : Nat) :
    ∀ k acc,
      montPowLoop mul base exp (lo + k) acc =
        montPowLoop mul base exp lo (montPowBits mul base exp lo k acc)
  | 0, acc => rfl
  | k + 1, acc => by
    change montPowLoop mul base exp ((lo + k) + 1) acc =
      montPowLoop mul base exp lo (montPowBits mul base exp lo (k + 1) acc)
    rw [montPowLoop, montPowBits]
    exact montPowLoop_split mul base exp lo k _

theorem fe12Val_bit_eq (e : Fe12) {w b : Nat} (hw : w < 12) (hb : b < 32) :
    (fe12Val e / 2 ^ (32 * w + b)) % 2 = ((fe12Words e w).toNat / 2 ^ b) % 2 := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hMod : (fe12Val e / 2 ^ (32 * w)) % 2 ^ 32 = (fe12Words e w).toNat := by
    unfold fe12Val
    have h := limbsVal_div_pow (fun i => if h : i < 12 then e ⟨i, h⟩ else 0#32) 12 w hw
    simpa [fe12Words, hw] using h
  rw [← hMod]
  generalize hN : fe12Val e / 2 ^ (32 * w) = n
  have hDivMod : n = n % 2 ^ 32 + (n / 2 ^ 32) * 2 ^ 32 := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have h2Pow : 2 ^ 32 = 2 ^ b * (2 * 2 ^ (31 - b)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega
  have hR : (n / 2 ^ 32) * 2 ^ 32 = (n / 2 ^ 32 * (2 * 2 ^ (31 - b))) * 2 ^ b := by
    rw [h2Pow]; ac_rfl
  have hDiv : n / 2 ^ b = (n % 2 ^ 32) / 2 ^ b + n / 2 ^ 32 * (2 * 2 ^ (31 - b)) := by
    calc n / 2 ^ b
        = (n % 2 ^ 32 + (n / 2 ^ 32) * 2 ^ 32) / 2 ^ b := by rw [← hDivMod]
      _ = (n % 2 ^ 32 + (n / 2 ^ 32 * (2 * 2 ^ (31 - b))) * 2 ^ b) / 2 ^ b := by rw [hR]
      _ = (n % 2 ^ 32) / 2 ^ b + n / 2 ^ 32 * (2 * 2 ^ (31 - b)) :=
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)
  rw [hDiv]
  have h2 : n / 2 ^ 32 * (2 * 2 ^ (31 - b)) = (n / 2 ^ 32 * 2 ^ (31 - b)) * 2 := by ac_rfl
  rw [h2, Nat.add_mul_mod_self_right]

theorem bv32_srl_and1_eq_zero (v : BitVec 32) {b : Nat} (hb : b < 32) :
    ((v.ushiftRight ((BitVec.ofNat 32 b).toNat % 32) &&& 1#32) == 0#32) =
      ((v.toNat / 2 ^ b) % 2 == 0) := by
  have h1 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt (by omega)
  have hbMod : (BitVec.ofNat 32 b).toNat % 32 = b := by
    rw [BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt hb]
  rw [hbMod]
  have hToNat : (v.ushiftRight b &&& 1#32).toNat = (v.toNat / 2 ^ b) % 2 := by
    change ((v >>> b) &&& 1#32).toNat = (v.toNat / 2 ^ b) % 2
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    change (v.toNat >>> b) &&& 1 = (v.toNat / 2 ^ b) % 2
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  by_cases h0 : (v.toNat / 2 ^ b) % 2 = 0
  · have hEq : (v.ushiftRight b &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [hToNat, h0]; rfl)
    rw [hEq, h0]
    rfl
  · have hNe : (v.ushiftRight b &&& 1#32) ≠ 0#32 := fun he =>
      h0 (by have := congrArg BitVec.toNat he; rw [hToNat] at this; exact this)
    rw [beq_false_of_ne hNe, beq_false_of_ne h0]

/-! ## 2. 36-Word Frame Split/Merge for `mont_pow` (`0x90 = 144 B`) -/

private theorem frame36Pow_split (spB : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : spB.toNat + 144 ≤ 2 ^ 32) :
    (P384Region.word spB 36 ws).asSep =
      (P384Region.word spB 2 ws).asSep ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 (fun i => ws (2 + i))) ⋆
      (fe12Sep (spB + 56#32) (wordsToFe12 (fun i => ws (14 + i))) ⋆
      (P384Region.word (spB + 104#32) 10 (fun i => ws (26 + i))).asSep)) := by
  have h1 := wordRegion_split_add spB 2 34 ws hWrap
  have h2 := wordRegion_split_add (spB + 8#32) 12 22 (fun i => ws (2 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h3 := wordRegion_split_add (spB + 56#32) 12 10 (fun i => ws (14 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  change (P384Region.word spB (2 + 34) ws).asSep = _
  rw [h1, show BitVec.ofNat 32 (4 * 2) = 8#32 from rfl]
  change _ ⋆ (P384Region.word (spB + 8#32) (12 + 22) (fun i => ws (2 + i))).asSep = _
  rw [h2, show spB + 8#32 + BitVec.ofNat 32 (4 * 12) = spB + 56#32 by rw [BitVec.add_assoc]; rfl,
    wordRegion_eq_fe12Sep]
  have hC1 : (P384Region.word (spB + 56#32) 22 (fun i => ws (2 + (12 + i)))).asSep =
      (P384Region.word (spB + 56#32) (12 + 10) (fun i => ws (14 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  rw [hC1, h3,
    show spB + 56#32 + BitVec.ofNat 32 (4 * 12) = spB + 104#32 by rw [BitVec.add_assoc]; rfl,
    wordRegion_eq_fe12Sep]
  have hC2 : (P384Region.word (spB + 104#32) 10 (fun i => ws (14 + (12 + i)))).asSep =
      (P384Region.word (spB + 104#32) 10 (fun i => ws (26 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  rw [hC2]

private theorem frame36Pow_merge_exists {sp : BitVec 32} {wsCal w0 wSv : Nat → BitVec 32}
    {acc tmp : Fe12} {frame : Mem 32 → Prop} {dmem : Mem 32} (hGe : 368 ≤ sp.toNat)
    (hMem : dmem =⋆ stackSep (sp - 144#32) 56 wsCal ⋆
      ((P384Region.word (sp - 144#32) 2 w0).asSep ⋆
      (fe12Sep (sp - 144#32 + 8#32) acc ⋆
      (fe12Sep (sp - 144#32 + 56#32) tmp ⋆
      ((P384Region.word (sp - 144#32 + 104#32) 10 wSv).asSep ⋆ frame))))) :
    ∃ wsSp', dmem =⋆ stackSep sp 92 wsSp' ⋆ frame := by
  let spB := sp - 144#32
  have hWrap : spB.toNat + 144 ≤ 2 ^ 32 := by
    have hSub : spB.toNat = sp.toNat - 144 := bv32_sub_toNat (by omega)
    have := sp.isLt
    omega
  let wFr : Nat → BitVec 32 := fun i =>
    if i < 2 then w0 i
    else if i < 14 then fe12Words acc (i - 2)
    else if i < 26 then fe12Words tmp (i - 14)
    else wSv (i - 26)
  have hFr : (P384Region.word spB 36 wFr).asSep =
      (P384Region.word spB 2 w0).asSep ⋆
      (fe12Sep (spB + 8#32) acc ⋆
      (fe12Sep (spB + 56#32) tmp ⋆
      (P384Region.word (spB + 104#32) 10 wSv).asSep)) := by
    rw [frame36Pow_split spB wFr hWrap]
    have hA : (P384Region.word spB 2 wFr).asSep = (P384Region.word spB 2 w0).asSep :=
      wordRegion_congr (fun i hi => by dsimp only [wFr]; simp only [hi, ↓reduceIte])
    have hB : wordsToFe12 (fun i => wFr (2 + i)) = acc := by
      funext j
      have hj := j.isLt
      unfold wordsToFe12
      dsimp only [wFr]
      simp only [show ¬(2 + j.val < 2) by omega, show 2 + j.val < 14 by omega, ↓reduceIte]
      unfold fe12Words
      simp [show 2 + j.val - 2 = j.val by omega, hj]
    have hC : wordsToFe12 (fun i => wFr (14 + i)) = tmp := by
      funext j
      have hj := j.isLt
      unfold wordsToFe12
      dsimp only [wFr]
      simp only [show ¬(14 + j.val < 2) by omega, show ¬(14 + j.val < 14) by omega,
        show 14 + j.val < 26 by omega, ↓reduceIte]
      unfold fe12Words
      simp [show 14 + j.val - 14 = j.val by omega, hj]
    have hD : (P384Region.word (spB + 104#32) 10 (fun i => wFr (26 + i))).asSep =
        (P384Region.word (spB + 104#32) 10 wSv).asSep :=
      wordRegion_congr (fun i _ => by
        dsimp only [wFr]
        simp only [show ¬(26 + i < 2) by omega, show ¬(26 + i < 14) by omega,
          show ¬(26 + i < 26) by omega, ↓reduceIte]
        congr 1
        omega)
    rw [hA, hB, hC, hD]
  have hAll : dmem =⋆ stackSep spB 56 wsCal ⋆ ((P384Region.word spB 36 wFr).asSep ⋆ frame) := by
    rw [hFr]
    dsimp only [spB]
    fperm
  exact stackSep_merge_exists (nCal := 56) (nFrame := 36) (by omega)
    (by simpa [spB, show BitVec.ofNat 32 (4 * 36) = 144#32 from rfl] using hAll)

/-! ## 3. Straight-Line Traces & Invariant Structure for `mont_pow` -/

private noncomputable abbrev trPowPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d3c#32, 2, .ADDI .sp .sp (.int64 (-0x90))),
    (0x60090d3e#32, 2, .SW .ra ⟨.sp, .int64 0x8c⟩),
    (0x60090d40#32, 2, .SW .s0 ⟨.sp, .int64 0x88⟩),
    (0x60090d42#32, 2, .SW .s1 ⟨.sp, .int64 0x84⟩),
    (0x60090d44#32, 2, .SW .s2 ⟨.sp, .int64 0x80⟩),
    (0x60090d46#32, 2, .SW .s3 ⟨.sp, .int64 0x7c⟩),
    (0x60090d48#32, 2, .SW .s4 ⟨.sp, .int64 0x78⟩),
    (0x60090d4a#32, 2, .SW .s5 ⟨.sp, .int64 0x74⟩),
    (0x60090d4c#32, 2, .SW .s6 ⟨.sp, .int64 0x70⟩),
    (0x60090d4e#32, 2, .SW .s7 ⟨.sp, .int64 0x6c⟩),
    (0x60090d50#32, 2, .SW .s8 ⟨.sp, .int64 0x68⟩),
    (0x60090d52#32, 2, .ADD .s8 .x0 .a4),
    (0x60090d54#32, 2, .ADD .s0 .x0 .a3),
    (0x60090d56#32, 2, .ADD .s3 .x0 .a2),
    (0x60090d58#32, 2, .ADD .s4 .x0 .a1),
    (0x60090d5a#32, 2, .ADD .s2 .x0 .a0),
    (0x60090d5c#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090d5e#32, 4, .ADDI .a2 .x0 (.int64 0x30)),
    (0x60090d62#32, 2, .ADD .a1 .x0 .a5) ]

private noncomputable abbrev trPowInit : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d6c#32, 2, .ADDI .s5 .x0 (.int64 12)),
    (0x60090d6e#32, 2, .ADDI .s6 .x0 (.int64 (-1))) ]

private noncomputable abbrev trPowOutHead : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d74#32, 2, .ADDI .s5 .s5 (.int64 (-1))),
    (0x60090d76#32, 4, .SLLI .a0 .s5 2),
    (0x60090d7a#32, 2, .ADD .a0 .a0 .s3) ]

private noncomputable abbrev trPowSqrArgs : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d86#32, 2, .ADDI .a0 .sp (.int64 0x38)),
    (0x60090d88#32, 2, .ADDI .a1 .sp (.int64 8)),
    (0x60090d8a#32, 2, .ADDI .a2 .sp (.int64 8)),
    (0x60090d8c#32, 2, .ADD .a3 .x0 .s0),
    (0x60090d8e#32, 2, .ADD .a4 .x0 .s8) ]

private noncomputable abbrev trPowCp1Args : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090d98#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090d9a#32, 2, .ADDI .a1 .sp (.int64 0x38)),
    (0x60090d9c#32, 4, .ADDI .a2 .x0 (.int64 0x30)) ]

private noncomputable abbrev trPowBitTest : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090da8#32, 4, .SRL .a0 .s7 .s1),
    (0x60090dac#32, 2, .ANDI .a0 .a0 (.int64 1)) ]

private noncomputable abbrev trPowMulArgs : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090db0#32, 2, .ADDI .a0 .sp (.int64 0x38)),
    (0x60090db2#32, 2, .ADDI .a1 .sp (.int64 8)),
    (0x60090db4#32, 2, .ADD .a2 .x0 .s4),
    (0x60090db6#32, 2, .ADD .a3 .x0 .s0),
    (0x60090db8#32, 2, .ADD .a4 .x0 .s8) ]

private noncomputable abbrev trPowCp2Args : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090dc2#32, 2, .ADDI .a0 .sp (.int64 8)),
    (0x60090dc4#32, 2, .ADDI .a1 .sp (.int64 0x38)),
    (0x60090dc6#32, 4, .ADDI .a2 .x0 (.int64 0x30)) ]

private noncomputable abbrev trPowEpiCp : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090dda#32, 2, .ADDI .a1 .sp (.int64 8)),
    (0x60090ddc#32, 4, .ADDI .a2 .x0 (.int64 0x30)),
    (0x60090de0#32, 2, .ADD .a0 .x0 .s2) ]

private noncomputable abbrev trPowEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090dea#32, 2, .LW .ra ⟨.sp, .int64 0x8c⟩),
    (0x60090dec#32, 2, .LW .s0 ⟨.sp, .int64 0x88⟩),
    (0x60090dee#32, 2, .LW .s1 ⟨.sp, .int64 0x84⟩),
    (0x60090df0#32, 2, .LW .s2 ⟨.sp, .int64 0x80⟩),
    (0x60090df2#32, 2, .LW .s3 ⟨.sp, .int64 0x7c⟩),
    (0x60090df4#32, 2, .LW .s4 ⟨.sp, .int64 0x78⟩),
    (0x60090df6#32, 2, .LW .s5 ⟨.sp, .int64 0x74⟩),
    (0x60090df8#32, 2, .LW .s6 ⟨.sp, .int64 0x70⟩),
    (0x60090dfa#32, 2, .LW .s7 ⟨.sp, .int64 0x6c⟩),
    (0x60090dfc#32, 2, .LW .s8 ⟨.sp, .int64 0x68⟩),
    (0x60090dfe#32, 2, .ADDI .sp .sp (.int64 0x90)) ]

private theorem chk_powPro : p384CheckTrace trPowPro := by decide +kernel
private theorem chk_powInit : p384CheckTrace trPowInit := by decide +kernel
private theorem chk_powOutHead : p384CheckTrace trPowOutHead := by decide +kernel
private theorem chk_powSqrArgs : p384CheckTrace trPowSqrArgs := by decide +kernel
private theorem chk_powCp1Args : p384CheckTrace trPowCp1Args := by decide +kernel
private theorem chk_powBitTest : p384CheckTrace trPowBitTest := by decide +kernel
private theorem chk_powMulArgs : p384CheckTrace trPowMulArgs := by decide +kernel
private theorem chk_powCp2Args : p384CheckTrace trPowCp2Args := by decide +kernel
private theorem chk_powEpiCp : p384CheckTrace trPowEpiCp := by decide +kernel
private theorem chk_powEpi : p384CheckTrace trPowEpi := by decide +kernel

private theorem callee_of_pure {rf0 rf1 : RegFile 32} {regs1 : CryptoRegsV2}
    (hRegs : ∀ r, rf1.get r = (regs1.get r).eval)
    (hCal : p384CalleeOfSym regs1 = p384CalleeOfRf rf0) :
    p384CalleeOfRf rf1 = p384CalleeOfRf rf0 := by
  unfold p384CalleeOfSym at hCal
  unfold p384CalleeOfRf
  rw [hRegs .sp, hRegs .gp, hRegs .tp, hRegs .s0, hRegs .s1, hRegs .s2, hRegs .s3,
      hRegs .s4, hRegs .s5, hRegs .s6, hRegs .s7, hRegs .s8, hRegs .s9, hRegs .s10, hRegs .s11]
  exact hCal

private structure PowInv (spB pM pBase m0inv : BitVec 32) (rf : RegFile 32) : Prop where
  hSp : rf.get .sp = spB
  hS0 : rf.get .s0 = pM
  hS4 : rf.get .s4 = pBase
  hS6 : rf.get .s6 = -1#32
  hS8 : rf.get .s8 = m0inv

/-! ## 4. Single-Bit Step (`0x6009_0d86` → `0x6009_0dd2`) & Inner Loop -/

private theorem mont_pow_bit_step {stI : MachineState 32}
    {spB pBase pM m0inv : BitVec 32} {base exp m acc tmp : Fe12}
    {wsCal : Nat → BitVec 32} {rest : Mem 32 → Prop}
    {mul : Nat → Nat → Nat} {w b : Nat}
    (hw : w < 12) (hb : b < 32)
    (hPcI : stI.pc = p384Pc64 0x60090d86#32)
    (hSpAl : spB.toNat % 4 = 0) (hSpGe : 224 ≤ spB.toNat) (hSpWrap : spB.toNat + 144 ≤ 2 ^ 32)
    (hBaseAl : pBase.toNat % 4 = 0) (hBaseWrap : pBase.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hBaseLt : fe12Val base < fe12Val m) (hAccLt : fe12Val acc < fe12Val m)
    (hMulEq : ∀ x y, x < fe12Val m → y < fe12Val m →
      ciosMontMul x y (fe12Val m) m0inv.toNat = mul x y ∧ mul x y < fe12Val m)
    (hInv : PowInv spB pM pBase m0inv stI.data.regs)
    (hS7 : stI.data.regs.get .s7 = fe12Words exp w)
    (hS1 : stI.data.regs.get .s1 = BitVec.ofNat 32 b)
    (hMemI : stI.data.dmem =⋆ stackSep spB 56 wsCal ⋆
      (fe12Sep (spB + 8#32) acc ⋆ (fe12Sep (spB + 56#32) tmp ⋆
      (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ rest))))) :
    let sq := mul (fe12Val acc) (fe12Val acc)
    let nextVal := if (fe12Val exp / 2 ^ (32 * w + b)) % 2 = 1 then mul sq (fe12Val base) else sq
    ∃ nE stE wsCal' tmp', P384SafeSteps nE stI stE ∧
      stE.pc = p384Pc64 0x60090dd2#32 ∧
      P384AbiPreserved stI.data.regs stE.data.regs ∧
      nextVal < fe12Val m ∧
      stE.data.dmem =⋆ stackSep spB 56 wsCal' ⋆
        (fe12Sep (spB + 8#32) (fe12OfNat nextVal) ⋆ (fe12Sep (spB + 56#32) tmp' ⋆
        (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ rest)))) := by
  intro sq nextVal
  have hAccAl : (spB + 8#32).toNat % 4 = 0 := bv32_add_align4 hSpAl (by decide) (by omega)
  have hAccWrap : (spB + 8#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hTmpWrap : (spB + 56#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  -- Square: `mont_mul(sp+0x38, sp+8, sp+8, s0, s8)`
  obtain ⟨rSq, stSqa, hPSqa, hPcSqa, hRSqa, hOutSqa, hDmSqa⟩ :=
    p384Trace_pure_checkpoint chk_powSqrArgs hPcI
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        (r.get .a3).eval, (r.get .a4).eval, p384CalleeOfSym r))
      (stI.data.regs.X2 + 56#32, stI.data.regs.X2 + 8#32, stI.data.regs.X2 + 8#32,
        0#32 + stI.data.regs.X8, 0#32 + stI.data.regs.X24, p384CalleeOfRf stI.data.regs) rfl
  obtain ⟨stSq, hCallSq, hPcSq, hRaSq, hRSqb, hDmSqb⟩ :=
    p384Step_call_at 0x60090d90#32 PC_MONT_MUL 0 (-0x17e) hPcSqa
  have hAbiSq0 : P384AbiPreserved stI.data.regs stSq.data.regs :=
    p384AbiPreserved_of_calleeEq (by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRSqb)]
      exact callee_of_pure hRSqa (congrArg (fun x => x.2.2.2.2.2) hOutSqa))
  have hSpI : stI.data.regs.X2 = spB := hInv.hSp
  have hS0I : stI.data.regs.X8 = pM := hInv.hS0
  have hS8I : stI.data.regs.X24 = m0inv := hInv.hS8
  obtain ⟨nSq, stA, wsCal1, hSq, hPcA, _, hAbiA, hMemA⟩ :=
    mont_mul_self_spec hPcSq hRaSq (by decide)
      ((hAbiSq0 .sp rfl).trans hInv.hSp) hSpAl hSpGe
      (by
        simpa [hSpI] using (hRSqb .a0 (by decide)).trans
          ((hRSqa .a0).trans (congrArg Prod.fst hOutSqa)))
      (by
        simpa [hSpI] using (hRSqb .a1 (by decide)).trans
          ((hRSqa .a1).trans (congrArg (fun x => x.2.1) hOutSqa)))
      (by
        simpa [hSpI] using (hRSqb .a2 (by decide)).trans
          ((hRSqa .a2).trans (congrArg (fun x => x.2.2.1) hOutSqa)))
      (by
        simpa [hS0I] using (hRSqb .a3 (by decide)).trans
          ((hRSqa .a3).trans (congrArg (fun x => x.2.2.2.1) hOutSqa)))
      (by
        simpa [hS8I] using (hRSqb .a4 (by decide)).trans
          ((hRSqa .a4).trans (congrArg (fun x => x.2.2.2.2.1) hOutSqa)))
      hTmpWrap hAccAl hAccWrap hMAl hMWrap hMInv hAccLt
      (by rw [hDmSqb, hDmSqa]; fperm)
  obtain ⟨hSqEq, hSqLt⟩ := hMulEq (fe12Val acc) (fe12Val acc) hAccLt hAccLt
  rw [hSqEq] at hMemA
  let sqFe : Fe12 := fe12OfNat sq
  have hSqVal : fe12Val sqFe = sq := fe12Val_fe12OfNat_of_lt (Nat.lt_trans hSqLt (fe12Val_lt m))
  have hAbiA0 : P384AbiPreserved stI.data.regs stA.data.regs := hAbiSq0.trans hAbiA
  -- Copy `sqFe` to `acc` (`sp+8`)
  obtain ⟨rC1, stC1a, hPC1a, hPcC1a, hRC1a, hOutC1a, hDmC1a⟩ :=
    p384Trace_pure_checkpoint chk_powCp1Args hPcA
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (stA.data.regs.X2 + 8#32, stA.data.regs.X2 + 56#32, 0#32 + 48#32,
        p384CalleeOfRf stA.data.regs) rfl
  obtain ⟨stC1, hCallC1, hPcC1, hRaC1, hRC1b, hDmC1b⟩ :=
    p384Step_call_at 0x60090da0#32 PC_MEMCPY 0 0x2c2 hPcC1a
  have hAbiC10 : P384AbiPreserved stA.data.regs stC1.data.regs :=
    p384AbiPreserved_of_calleeEq (by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRC1b)]
      exact callee_of_pure hRC1a (congrArg (fun x => x.2.2.2) hOutC1a))
  have hSpA : stA.data.regs.X2 = spB := (hAbiA0 .sp rfl).trans hInv.hSp
  obtain ⟨nC1, stB, hC1, hPcB, _, _, hAbiB, hMemB⟩ :=
    memcpy_fe12_spec hPcC1 hRaC1 (by decide)
      (by
        simpa [hSpA] using (hRC1b .a0 (by decide)).trans
          ((hRC1a .a0).trans (congrArg Prod.fst hOutC1a)))
      (by
        simpa [hSpA] using (hRC1b .a1 (by decide)).trans
          ((hRC1a .a1).trans (congrArg (fun x => x.2.1) hOutC1a)))
      (by
        simpa using (hRC1b .a2 (by decide)).trans
          ((hRC1a .a2).trans (congrArg (fun x => x.2.2.1) hOutC1a)))
      hAccWrap hTmpWrap (by rw [hDmC1b, hDmC1a]; fperm)
  have hAbiB0 : P384AbiPreserved stI.data.regs stB.data.regs :=
    (hAbiA0.trans hAbiC10).trans hAbiB
  -- Bit test `0x6009_0da8`
  obtain ⟨rBt, stBt, hPBt, hPcBt, hRBt, hOutBt, hDmBt⟩ :=
    p384Trace_pure_checkpoint chk_powBitTest hPcB
      (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      ((stB.data.regs.X23.ushiftRight (stB.data.regs.X9.toNat % 32)) &&&
        BitVec.setWidth 32 (1 : Int64).toBitVec,
        p384CalleeOfRf stB.data.regs) rfl
  have hAbiBt0 : P384AbiPreserved stI.data.regs stBt.data.regs :=
    hAbiB0.trans (p384AbiPreserved_of_calleeEq (callee_of_pure hRBt (congrArg Prod.snd hOutBt)))
  have hS7B : stB.data.regs.X23 = fe12Words exp w := (hAbiB0 .s7 rfl).trans hS7
  have hS1B : stB.data.regs.X9 = BitVec.ofNat 32 b := (hAbiB0 .s1 rfl).trans hS1
  have hA0Bt : stBt.data.regs.get .a0 =
      (fe12Words exp w).ushiftRight ((BitVec.ofNat 32 b).toNat % 32) &&& 1#32 := by
    have h1 : (rBt.get .a0).eval =
        (stB.data.regs.X23.ushiftRight (stB.data.regs.X9.toNat % 32)) &&&
          BitVec.setWidth 32 (1 : Int64).toBitVec := congrArg Prod.fst hOutBt
    rw [hRBt .a0, h1, hS7B, hS1B, show BitVec.setWidth 32 (1 : Int64).toBitVec = 1#32 by decide]
  have hBrBit := p384Step_beq_at 0x60090dae#32 2 .a0 .x0 0x24 hPcBt
  have hX0Bt : stBt.data.regs.get .x0 = 0#32 := rfl
  rw [hA0Bt, hX0Bt, bv32_srl_and1_eq_zero (fe12Words exp w) hb,
    ← fe12Val_bit_eq exp hw hb] at hBrBit
  have hBit01 : (fe12Val exp / 2 ^ (32 * w + b)) % 2 = 0 ∨
      (fe12Val exp / 2 ^ (32 * w + b)) % 2 = 1 := by omega
  rcases hBit01 with hb0 | hb1
  · rw [hb0] at hBrBit
    simp only [beq_self_eq_true, ↓reduceIte] at hBrBit
    rw [show 0x60090dae#32 + (0x24 : Int64).toBitVec.setWidth 32 =
      0x60090dd2#32 by decide] at hBrBit
    have hNv : nextVal = sq := by dsimp only [nextVal]; simp [hb0]
    rw [hNv]
    exact ⟨_, ⟨stBt.data, p384Pc64 0x60090dd2#32⟩, wsCal1, sqFe,
      ((((((hPSqa.trans hCallSq).trans hSq).trans hPC1a).trans hCallC1).trans hC1).trans
        hPBt).trans hBrBit,
      rfl, hAbiBt0, hSqLt, by rw [hDmBt]; fperm⟩
  · rw [hb1] at hBrBit
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hBrBit
    rw [show 0x60090dae#32 + BitVec.ofNat 32 2 = 0x60090db0#32 by decide] at hBrBit
    obtain ⟨rMl, stMla, hPMla, hPcMla, hRMla, hOutMla, hDmMla⟩ :=
      p384Trace_pure_checkpoint chk_powMulArgs
        (show (⟨stBt.data, p384Pc64 0x60090db0#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090db0#32 from rfl)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
          (r.get .a3).eval, (r.get .a4).eval, p384CalleeOfSym r))
        (stBt.data.regs.X2 + 56#32, stBt.data.regs.X2 + 8#32, 0#32 + stBt.data.regs.X20,
          0#32 + stBt.data.regs.X8, 0#32 + stBt.data.regs.X24,
          p384CalleeOfRf stBt.data.regs) rfl
    obtain ⟨stMl, hCallMl, hPcMl, hRaMl, hRMlb, hDmMlb⟩ :=
      p384Step_call_at 0x60090dba#32 PC_MONT_MUL 0 (-0x1a8) hPcMla
    have hAbiMl0 : P384AbiPreserved stI.data.regs stMl.data.regs :=
      hAbiBt0.trans (p384AbiPreserved_of_calleeEq (by
        rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRMlb)]
        exact callee_of_pure hRMla (congrArg (fun x => x.2.2.2.2.2) hOutMla)))
    have hSpBt : stBt.data.regs.X2 = spB := (hAbiBt0 .sp rfl).trans hInv.hSp
    have hS4Bt : stBt.data.regs.X20 = pBase := (hAbiBt0 .s4 rfl).trans hInv.hS4
    have hS0Bt : stBt.data.regs.X8 = pM := (hAbiBt0 .s0 rfl).trans hInv.hS0
    have hS8Bt : stBt.data.regs.X24 = m0inv := (hAbiBt0 .s8 rfl).trans hInv.hS8
    obtain ⟨nMl, stM, wsCal2, hMl, hPcM, _, hAbiM, hMemM⟩ :=
      mont_mul_spec hPcMl hRaMl (by decide)
        ((hAbiMl0 .sp rfl).trans hInv.hSp) hSpAl hSpGe
        (by
          simpa [hSpBt] using (hRMlb .a0 (by decide)).trans
            ((hRMla .a0).trans (congrArg Prod.fst hOutMla)))
        (by
          simpa [hSpBt] using (hRMlb .a1 (by decide)).trans
            ((hRMla .a1).trans (congrArg (fun x => x.2.1) hOutMla)))
        (by
          simpa [hS4Bt] using (hRMlb .a2 (by decide)).trans
            ((hRMla .a2).trans (congrArg (fun x => x.2.2.1) hOutMla)))
        (by
          simpa [hS0Bt] using (hRMlb .a3 (by decide)).trans
            ((hRMla .a3).trans (congrArg (fun x => x.2.2.2.1) hOutMla)))
        (by
          simpa [hS8Bt] using (hRMlb .a4 (by decide)).trans
            ((hRMla .a4).trans (congrArg (fun x => x.2.2.2.2.1) hOutMla)))
        hTmpWrap hAccAl hAccWrap hBaseAl hBaseWrap hMAl hMWrap hMInv hBaseLt
        (by rw [hDmMlb, hDmMla, hDmBt]; fperm)
    obtain ⟨hMlEq, hMlLt⟩ := hMulEq (fe12Val sqFe) (fe12Val base)
      (by rw [hSqVal]; exact hSqLt) hBaseLt
    rw [hMlEq, hSqVal] at hMemM
    rw [hSqVal] at hMlLt
    have hAbiM0 : P384AbiPreserved stI.data.regs stM.data.regs := hAbiMl0.trans hAbiM
    obtain ⟨rC2, stC2a, hPC2a, hPcC2a, hRC2a, hOutC2a, hDmC2a⟩ :=
      p384Trace_pure_checkpoint chk_powCp2Args hPcM
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (stM.data.regs.X2 + 8#32, stM.data.regs.X2 + 56#32, 0#32 + 48#32,
          p384CalleeOfRf stM.data.regs) rfl
    obtain ⟨stC2, hCallC2, hPcC2, hRaC2, hRC2b, hDmC2b⟩ :=
      p384Step_call_at 0x60090dca#32 PC_MEMCPY 0 0x298 hPcC2a
    have hAbiC20 : P384AbiPreserved stI.data.regs stC2.data.regs :=
      hAbiM0.trans (p384AbiPreserved_of_calleeEq (by
        rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRC2b)]
        exact callee_of_pure hRC2a (congrArg (fun x => x.2.2.2) hOutC2a)))
    have hSpM : stM.data.regs.X2 = spB := (hAbiM0 .sp rfl).trans hInv.hSp
    obtain ⟨nC2, stC, hC2, hPcC, _, _, hAbiC, hMemC⟩ :=
      memcpy_fe12_spec hPcC2 hRaC2 (by decide)
        (by
          simpa [hSpM] using (hRC2b .a0 (by decide)).trans
            ((hRC2a .a0).trans (congrArg Prod.fst hOutC2a)))
        (by
          simpa [hSpM] using (hRC2b .a1 (by decide)).trans
            ((hRC2a .a1).trans (congrArg (fun x => x.2.1) hOutC2a)))
        (by
          simpa using (hRC2b .a2 (by decide)).trans
            ((hRC2a .a2).trans (congrArg (fun x => x.2.2.1) hOutC2a)))
        hAccWrap hTmpWrap (by rw [hDmC2b, hDmC2a]; fperm)
    have hNv : nextVal = mul sq (fe12Val base) := by dsimp only [nextVal]; simp [hb1]
    rw [hNv]
    exact ⟨_, stC, wsCal2, fe12OfNat (mul sq (fe12Val base)),
      ((((((((((hPSqa.trans hCallSq).trans hSq).trans hPC1a).trans hCallC1).trans hC1).trans
        hPBt).trans hBrBit).trans hPMla).trans hCallMl).trans hMl).trans
        ((hPC2a.trans hCallC2).trans hC2),
      hPcC, hAbiC20.trans hAbiC, hMlLt, by fperm⟩

private theorem mont_pow_inner_loop {spB pBase pM m0inv : BitVec 32}
    {base exp m : Fe12} {rest : Mem 32 → Prop} {mul : Nat → Nat → Nat} {w : Nat}
    (hw : w < 12)
    (hSpAl : spB.toNat % 4 = 0) (hSpGe : 224 ≤ spB.toNat) (hSpWrap : spB.toNat + 144 ≤ 2 ^ 32)
    (hBaseAl : pBase.toNat % 4 = 0) (hBaseWrap : pBase.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hBaseLt : fe12Val base < fe12Val m)
    (hMulEq : ∀ x y, x < fe12Val m → y < fe12Val m →
      ciosMontMul x y (fe12Val m) m0inv.toNat = mul x y ∧ mul x y < fe12Val m) :
    ∀ (rem : Nat), rem < 32 →
      ∀ (stI : MachineState 32) (wsCal : Nat → BitVec 32) (acc tmp : Fe12),
        stI.pc = p384Pc64 0x60090d86#32 →
        PowInv spB pM pBase m0inv stI.data.regs →
        stI.data.regs.get .s7 = fe12Words exp w →
        stI.data.regs.get .s1 = BitVec.ofNat 32 rem →
        fe12Val acc < fe12Val m →
        (stI.data.dmem =⋆ stackSep spB 56 wsCal ⋆
          (fe12Sep (spB + 8#32) acc ⋆ (fe12Sep (spB + 56#32) tmp ⋆
          (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ rest))))) →
        ∃ nI stO wsCal' tmp', P384SafeSteps nI stI stO ∧
          stO.pc = p384Pc64 0x60090d70#32 ∧
          p384CalleeOfRf stO.data.regs = { p384CalleeOfRf stI.data.regs with s1 := -1#32 } ∧
          montPowBits mul (fe12Val base) (fe12Val exp) (32 * w) (rem + 1) (fe12Val acc) <
            fe12Val m ∧
          (stO.data.dmem =⋆ stackSep spB 56 wsCal' ⋆
            (fe12Sep (spB + 8#32)
              (fe12OfNat (montPowBits mul (fe12Val base) (fe12Val exp) (32 * w) (rem + 1)
                (fe12Val acc))) ⋆
            (fe12Sep (spB + 56#32) tmp' ⋆ (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ rest))))) := by
  intro rem
  induction rem with
  | zero =>
    intro _ stI wsCal acc tmp hPcI hInv hS7 hS1 hAccLt hMemI
    obtain ⟨nE, stE, wsCal1, tmp1, hE, hPcE, hAbiE, hNvLt, hMemE⟩ :=
      mont_pow_bit_step hw (by omega) hPcI hSpAl hSpGe hSpWrap hBaseAl hBaseWrap hMAl hMWrap
        hMInv hBaseLt hAccLt hMulEq hInv hS7 hS1 hMemI
    obtain ⟨rD, stD, hPD, hPcD, hRD, hOutD, hDmD⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090dd2#32, 2, .ADDI .s1 .s1 (.int64 (-1)))])
        (by decide +kernel) hPcE (fun r => p384CalleeOfSym r)
        { p384CalleeOfRf stE.data.regs with
          s1 := stE.data.regs.X9 + BitVec.setWidth 32 (-1 : Int64).toBitVec } rfl
    have hCalD : p384CalleeOfRf stD.data.regs =
        { p384CalleeOfRf stI.data.regs with s1 := -1#32 } := by
      have hS1E : stE.data.regs.X9 = 0#32 := (hAbiE .s1 rfl).trans hS1
      have hEq : p384CalleeOfRf stD.data.regs =
          { p384CalleeOfRf stE.data.regs with
            s1 := stE.data.regs.X9 + BitVec.setWidth 32 (-1 : Int64).toBitVec } := by
        unfold p384CalleeOfSym at hOutD
        unfold p384CalleeOfRf
        rw [hRD .sp, hRD .gp, hRD .tp, hRD .s0, hRD .s1, hRD .s2, hRD .s3, hRD .s4, hRD .s5,
            hRD .s6, hRD .s7, hRD .s8, hRD .s9, hRD .s10, hRD .s11]
        exact hOutD
      rw [hEq, hS1E, show BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 by decide,
        p384CalleeOfRf_eq_of_abi hAbiE]
      simp
    have hBrD := p384Step_beq_at 0x60090dd4#32 4 .s1 .s6 (-0x64) hPcD
    have hS1D : stD.data.regs.get .s1 = -1#32 := congrArg P384Callee.s1 hCalD
    have hS6D : stD.data.regs.get .s6 = -1#32 := (congrArg P384Callee.s6 hCalD).trans hInv.hS6
    rw [hS1D, hS6D] at hBrD
    simp only [beq_self_eq_true, ↓reduceIte] at hBrD
    rw [show 0x60090dd4#32 + (-0x64 : Int64).toBitVec.setWidth 32 = 0x60090d70#32 by decide] at hBrD
    exact ⟨_, ⟨stD.data, p384Pc64 0x60090d70#32⟩, wsCal1, tmp1, (hE.trans hPD).trans hBrD,
      rfl, hCalD, hNvLt, by rw [hDmD]; exact hMemE⟩
  | succ rem ih =>
    intro hRem stI wsCal acc tmp hPcI hInv hS7 hS1 hAccLt hMemI
    obtain ⟨nE, stE, wsCal1, tmp1, hE, hPcE, hAbiE, hNvLt, hMemE⟩ :=
      mont_pow_bit_step hw hRem hPcI hSpAl hSpGe hSpWrap hBaseAl hBaseWrap hMAl hMWrap
        hMInv hBaseLt hAccLt hMulEq hInv hS7 hS1 hMemI
    obtain ⟨rD, stD, hPD, hPcD, hRD, hOutD, hDmD⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090dd2#32, 2, .ADDI .s1 .s1 (.int64 (-1)))])
        (by decide +kernel) hPcE (fun r => p384CalleeOfSym r)
        { p384CalleeOfRf stE.data.regs with
          s1 := stE.data.regs.X9 + BitVec.setWidth 32 (-1 : Int64).toBitVec } rfl
    have hCalD : p384CalleeOfRf stD.data.regs =
        { p384CalleeOfRf stI.data.regs with s1 := BitVec.ofNat 32 rem } := by
      have hS1E : stE.data.regs.X9 = BitVec.ofNat 32 (rem + 1) := (hAbiE .s1 rfl).trans hS1
      have hEq : p384CalleeOfRf stD.data.regs =
          { p384CalleeOfRf stE.data.regs with
            s1 := stE.data.regs.X9 + BitVec.setWidth 32 (-1 : Int64).toBitVec } := by
        unfold p384CalleeOfSym at hOutD
        unfold p384CalleeOfRf
        rw [hRD .sp, hRD .gp, hRD .tp, hRD .s0, hRD .s1, hRD .s2, hRD .s3, hRD .s4, hRD .s5,
            hRD .s6, hRD .s7, hRD .s8, hRD .s9, hRD .s10, hRD .s11]
        exact hOutD
      rw [hEq, hS1E, show BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 by decide,
        bv32_ofNat_sub_one (by omega), p384CalleeOfRf_eq_of_abi hAbiE]
    have hBrD := p384Step_beq_at 0x60090dd4#32 4 .s1 .s6 (-0x64) hPcD
    have hS1D : stD.data.regs.get .s1 = BitVec.ofNat 32 rem := congrArg P384Callee.s1 hCalD
    have hS6D : stD.data.regs.get .s6 = -1#32 := (congrArg P384Callee.s6 hCalD).trans hInv.hS6
    have hNeM1 : (BitVec.ofNat 32 rem == (-1#32 : BitVec 32)) = false := by
      apply beq_false_of_ne
      intro he
      have hTN := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hTN
      have hm1 : (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
      omega
    rw [hS1D, hS6D, hNeM1] at hBrD
    simp only [Bool.false_eq_true, ↓reduceIte] at hBrD
    rw [show 0x60090dd4#32 + BitVec.ofNat 32 4 = 0x60090dd8#32 by decide] at hBrD
    obtain ⟨stJ, hJmp, hPcJ, hRegsJ, hDmJ⟩ :=
      p384Step_j_at 0x60090dd8#32 0x60090d86#32 2 (-0x52)
        (show (⟨stD.data, p384Pc64 0x60090dd8#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090dd8#32 from rfl)
    have hInvJ : PowInv spB pM pBase m0inv stJ.data.regs := by
      rw [hRegsJ]
      exact ⟨(congrArg P384Callee.sp hCalD).trans hInv.hSp,
        (congrArg P384Callee.s0 hCalD).trans hInv.hS0,
        (congrArg P384Callee.s4 hCalD).trans hInv.hS4,
        hS6D,
        (congrArg P384Callee.s8 hCalD).trans hInv.hS8⟩
    let nextVal := if (fe12Val exp / 2 ^ (32 * w + (rem + 1))) % 2 = 1 then
      mul (mul (fe12Val acc) (fe12Val acc)) (fe12Val base) else mul (fe12Val acc) (fe12Val acc)
    have hNvFe : fe12Val (fe12OfNat nextVal) = nextVal :=
      fe12Val_fe12OfNat_of_lt (Nat.lt_trans hNvLt (fe12Val_lt m))
    obtain ⟨nRec, stO, wsCal', tmp', hRec, hPcO, hCalO, hLtO, hMemO⟩ :=
      ih (by omega) stJ wsCal1 (fe12OfNat nextVal) tmp1 hPcJ hInvJ
        (by rw [hRegsJ]; exact (congrArg P384Callee.s7 hCalD).trans hS7)
        (by rw [hRegsJ]; exact hS1D) (by rw [hNvFe]; exact hNvLt)
        (by rw [hDmJ, hDmD]; exact hMemE)
    have hCalO' : p384CalleeOfRf stO.data.regs =
        { p384CalleeOfRf stI.data.regs with s1 := -1#32 } := by
      rw [hCalO, hRegsJ, hCalD]
    have hStepBits :
        montPowBits mul (fe12Val base) (fe12Val exp) (32 * w) (rem + 1 + 1) (fe12Val acc) =
        montPowBits mul (fe12Val base) (fe12Val exp) (32 * w) (rem + 1) nextVal := by
      rw [montPowBits]
    rw [hStepBits]
    rw [hNvFe] at hLtO hMemO
    exact ⟨_, stO, wsCal', tmp', (((hE.trans hPD).trans hBrD).trans hJmp).trans hRec,
      hPcO, hCalO', hLtO, hMemO⟩

/-! ## 5. Main Lifting Theorem: `mont_pow_spec` (`0x6009_0d3c`, 368 B = 92 words) -/

/-- Exact RV32IMAC lifting of `mont_pow(out, base, exp, m, m0inv, one_mont)` (`0x6009_0d3c`,
368 B stack) matching `montPowSpec` bit-for-bit over all 384 exponent bits. -/
theorem mont_pow_spec {st0 : MachineState 32}
    {ra sp pOut pBase pExp pM m0inv pOne : BitVec 32}
    {old base exp m oneMont : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    {mul : Nat → Nat → Nat}
    (hPc : st0.pc = p384Pc64 PC_MONT_POW)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 368 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pBase)
    (hA2 : st0.data.regs.get .a2 = pExp) (hA3 : st0.data.regs.get .a3 = pM)
    (hA4 : st0.data.regs.get .a4 = m0inv) (hA5 : st0.data.regs.get .a5 = pOne)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hBaseAl : pBase.toNat % 4 = 0) (hBaseWrap : pBase.toNat + 48 ≤ 2 ^ 32)
    (hExpAl : pExp.toNat % 4 = 0) (hExpWrap : pExp.toNat + 48 ≤ 2 ^ 32)
    (hMAl : pM.toNat % 4 = 0) (hMWrap : pM.toNat + 48 ≤ 2 ^ 32)
    (hOneWrap : pOne.toNat + 48 ≤ 2 ^ 32)
    (hMInv : (fe12Val m * m0inv.toNat + 1) % 2 ^ 32 = 0)
    (hBaseLt : fe12Val base < fe12Val m) (hOneLt : fe12Val oneMont < fe12Val m)
    (hMulEq : ∀ x y, x < fe12Val m → y < fe12Val m →
      ciosMontMul x y (fe12Val m) m0inv.toNat = mul x y ∧ mul x y < fe12Val m)
    (hMem : st0.data.dmem =⋆ stackSep sp 92 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pBase base ⋆
      (fe12Sep pExp exp ⋆ (fe12Sep pM m ⋆ (fe12Sep pOne oneMont ⋆ frame)))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 92 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (montPowSpec mul (fe12Val base) (fe12Val exp) (fe12Val oneMont))) ⋆
        (fe12Sep pBase base ⋆ (fe12Sep pExp exp ⋆ (fe12Sep pM m ⋆
        (fe12Sep pOne oneMont ⋆ frame))))) := by
  let spB : BitVec 32 := sp - 144#32
  have hSpB : spB + 144#32 = sp := BitVec.sub_add_cancel sp 144#32
  have hSpBToNat : spB.toNat = sp.toNat - 144 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 144 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hAccWrap : (spB + 8#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd40 : (spB + 104#32) + 40#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub104 : (spB + 104#32) + (-104#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  have hSvSub96 : (spB + 104#32) + (-96#32 : BitVec 32) = spB + 8#32 := by
    rw [BitVec.add_assoc]; rfl
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit : stackSep sp 92 wsSp =
      stackSep spB 56 wsSp ⋆
      ((P384Region.word spB 2 (fun i => wsSp (56 + i))).asSep ⋆
      (fe12Sep (spB + 8#32) (wordsToFe12 (fun i => wsSp (58 + i))) ⋆
      (fe12Sep (spB + 56#32) (wordsToFe12 (fun i => wsSp (70 + i))) ⋆
      (P384Region.word (spB + 104#32) 10 (fun i => wsSp (82 + i))).asSep))) := by
    change stackSep sp (56 + 36) wsSp = _
    rw [stackSep_split sp 56 36 wsSp (by omega),
      show BitVec.ofNat 32 (4 * 36) = 144#32 from rfl,
      frame36Pow_split spB (fun i => wsSp (56 + i)) hSpBWrap]
    have hA : wordsToFe12 (fun i => wsSp (56 + (2 + i))) =
        wordsToFe12 (fun i => wsSp (58 + i)) := by
      funext j; simp [wordsToFe12, show 56 + (2 + j.val) = 58 + j.val by omega]
    have hB : wordsToFe12 (fun i => wsSp (56 + (14 + i))) =
        wordsToFe12 (fun i => wsSp (70 + i)) := by
      funext j; simp [wordsToFe12, show 56 + (14 + j.val) = 70 + j.val by omega]
    have hC : (P384Region.word (spB + 104#32) 10 (fun i => wsSp (56 + (26 + i)))).asSep =
        (P384Region.word (spB + 104#32) 10 (fun i => wsSp (82 + i))).asSep :=
      wordRegion_congr (fun i _ => by congr 1; omega)
    rw [hA, hB, hC]
  rw [hSpSplit] at hMem
  -- Prologue + `memcpy(sp+8, pOne, 48)`
  let frPro : Mem 32 → Prop :=
    stackSep spB 56 wsSp ⋆
    ((P384Region.word spB 2 (fun i => wsSp (56 + i))).asSep ⋆
    (fe12Sep (spB + 8#32) (wordsToFe12 (fun i => wsSp (58 + i))) ⋆
    (fe12Sep (spB + 56#32) (wordsToFe12 (fun i => wsSp (70 + i))) ⋆
    (fe12Sep pOut old ⋆ (fe12Sep pBase base ⋆
    (fe12Sep pExp exp ⋆ (fe12Sep pM m ⋆ (fe12Sep pOne oneMont ⋆ frame))))))))
  have hMem0 : st0.data.dmem =⋆
      (P384Region.word (spB + 104#32) 10 (fun i => wsSp (82 + i))).asSep ⋆ frPro := by
    dsimp only [frPro]; fperm
  let m0 : P384Mem :=
    { P384Mem.empty with r0 := .word (spB + 104#32) 10 (fun i => wsSp (82 + i)) }
  let cr0 := (((((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp
    (.ptr 0 (spB + 104#32) 40#32)).set .ra (.val ra)).set .a0 (.val pOut)).set
    .a1 (.val pBase)).set .a2 (.val pExp)).set .a3 (.val pM)).set .a4 (.val m0inv)
  let cr0' := cr0.set .a5 (.val pOne)
  have hM0 : (⟨PC_MONT_POW, cr0', m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
          (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
            .sp (.ptr 0 (spB + 104#32) 40#32) rfl (by rw [hSp]; exact hSvAdd40.symm))
          .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pBase) trivial hA1)
        .a2 (.val pExp) trivial hA2) .a3 (.val pM) trivial hA3) .a4 (.val m0inv) trivial hA4)
      .a5 (.val pOne) trivial hA5,
      p384Mem1_matches (bv32_word_valid_of_off (off := 26) (n := 10) (m := 36) hSpBAl hSpBWrap
        (by decide)) hMem0⟩
  let spM104 : BitVec 32 := (spB + 104#32) + (-104#32 : BitVec 32)
  let spM96 : BitVec 32 := (spB + 104#32) + (-96#32 : BitVec 32)
  let c1Raw : P384Callee :=
    { c0 with
      sp := spM104, s0 := 0#32 + pM, s2 := 0#32 + pOut, s3 := 0#32 + pExp,
      s4 := 0#32 + pBase, s8 := 0#32 + m0inv }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_powPro hM0
      (fun regs w => (w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9,
        (regs.get .a0).eval, (regs.get .a1).eval, (regs.get .a2).eval, p384CalleeOfSym regs))
      (c0.s8, c0.s7, c0.s6, c0.s5, c0.s4, c0.s3, c0.s2, c0.s1, c0.s0, ra,
        spM96, 0#32 + pOne, 0#32 + 48#32, c1Raw) rfl
  have hSv0 : wSv 0 = c0.s8 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s7 := congrArg (fun x => x.2.1) hOut1
  have hSv2 : wSv 2 = c0.s6 := congrArg (fun x => x.2.2.1) hOut1
  have hSv3 : wSv 3 = c0.s5 := congrArg (fun x => x.2.2.2.1) hOut1
  have hSv4 : wSv 4 = c0.s4 := congrArg (fun x => x.2.2.2.2.1) hOut1
  have hSv5 : wSv 5 = c0.s3 := congrArg (fun x => x.2.2.2.2.2.1) hOut1
  have hSv6 : wSv 6 = c0.s2 := congrArg (fun x => x.2.2.2.2.2.2.1) hOut1
  have hSv7 : wSv 7 = c0.s1 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hOut1
  have hSv8 : wSv 8 = c0.s0 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hOut1
  have hSv9 : wSv 9 = ra := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hOut1
  have hA0_1a : (regs1.get .a0).eval = spB + 8#32 :=
    (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.1) hOut1).trans hSvSub96
  have hA1_1a : (regs1.get .a1).eval = pOne := by
    simpa using congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.1) hOut1
  have hA2_1a : (regs1.get .a2).eval = 48#32 := by
    simpa using congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.1) hOut1
  have hCal1Eq : p384CalleeOfSym regs1 = c1Raw :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2) hOut1
  obtain ⟨st1, hCallCp0, hPc1, hRa1, hRegs1a, hDmem1a⟩ :=
    p384Step_call_at 0x60090d64#32 PC_MEMCPY 0 0x2fe hPc1a
  obtain ⟨nCp0, st2, hCp0, hPc2, _, _, hAbi2, hMem2⟩ :=
    memcpy_fe12_spec hPc1 hRa1 (by decide)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1a))
      ((hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans hA1_1a))
      ((hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans hA2_1a))
      hAccWrap hOneWrap (by rw [hDmem1a]; dsimp only [frPro] at hMem1a; fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { c0 with sp := spB, s0 := pM, s2 := pOut, s3 := pExp, s4 := pBase, s8 := m0inv } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi2,
      p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM104]
    rw [hSvSub104]
    simp
  -- Loop init `0x6009_0d6c..0x6009_0d70`
  obtain ⟨regs3, st3, hP3, hPc3, hRegs3, hOut3, hDmem3⟩ :=
    p384Trace_pure_checkpoint chk_powInit hPc2
      (fun r => p384CalleeOfSym r)
      { p384CalleeOfRf st2.data.regs with
        s5 := 0#32 + BitVec.setWidth 32 (12 : Int64).toBitVec,
        s6 := 0#32 + BitVec.setWidth 32 (-1 : Int64).toBitVec } rfl
  let cLoopBase : P384Callee :=
    { c0 with
      sp := spB, s0 := pM, s2 := pOut, s3 := pExp, s4 := pBase, s6 := -1#32, s8 := m0inv }
  have hCal3 : p384CalleeOfRf st3.data.regs = { cLoopBase with s5 := 12#32 } := by
    have hEq : p384CalleeOfRf st3.data.regs =
        { p384CalleeOfRf st2.data.regs with
          s5 := 0#32 + BitVec.setWidth 32 (12 : Int64).toBitVec,
          s6 := 0#32 + BitVec.setWidth 32 (-1 : Int64).toBitVec } := by
      unfold p384CalleeOfSym at hOut3
      unfold p384CalleeOfRf
      rw [hRegs3 .sp, hRegs3 .gp, hRegs3 .tp, hRegs3 .s0, hRegs3 .s1, hRegs3 .s2, hRegs3 .s3,
          hRegs3 .s4, hRegs3 .s5, hRegs3 .s6, hRegs3 .s7, hRegs3 .s8, hRegs3 .s9,
          hRegs3 .s10, hRegs3 .s11]
      exact hOut3
    rw [hEq, hCal2, show BitVec.setWidth 32 (12 : Int64).toBitVec = 12#32 by decide,
      show BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 by decide]
    simp [cLoopBase]
  let restTail : Mem 32 → Prop :=
    (P384Region.word spB 2 (fun i => wsSp (56 + i))).asSep ⋆
    ((P384Region.word (spB + 104#32) 10 wSv).asSep ⋆
    (fe12Sep pOut old ⋆ (fe12Sep pOne oneMont ⋆ frame)))
  -- Outer loop (`0x6009_0d70` → `0x6009_0dda`)
  have hOuter : ∀ (wRem : Nat), wRem ≤ 12 →
      ∀ (stW : MachineState 32) (wsCal : Nat → BitVec 32) (acc tmp : Fe12) (s1v s7v : BitVec 32),
        stW.pc = p384Pc64 0x60090d70#32 →
        p384CalleeOfRf stW.data.regs =
          { cLoopBase with s1 := s1v, s5 := BitVec.ofNat 32 wRem, s7 := s7v } →
        fe12Val acc < fe12Val m →
        (stW.data.dmem =⋆ stackSep spB 56 wsCal ⋆
          (fe12Sep (spB + 8#32) acc ⋆ (fe12Sep (spB + 56#32) tmp ⋆
          (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ (fe12Sep pExp exp ⋆ restTail)))))) →
        ∃ nW stEnd wsCal' tmp' s1f s7f, P384SafeSteps nW stW stEnd ∧
          stEnd.pc = p384Pc64 0x60090dda#32 ∧
          p384CalleeOfRf stEnd.data.regs =
            { cLoopBase with s1 := s1f, s5 := 0#32, s7 := s7f } ∧
          (stEnd.data.dmem =⋆ stackSep spB 56 wsCal' ⋆
            (fe12Sep (spB + 8#32)
              (fe12OfNat (montPowLoop mul (fe12Val base) (fe12Val exp) (32 * wRem) (fe12Val acc))) ⋆
            (fe12Sep (spB + 56#32) tmp' ⋆
            (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ (fe12Sep pExp exp ⋆ restTail)))))) := by
    intro wRem
    induction wRem with
    | zero =>
      intro _ stW wsCal acc tmp s1v s7v hPcW hCalW _ hMemW
      have hBr0 := p384Step_beq_at 0x60090d70#32 4 .s5 .x0 0x6a hPcW
      have hS5W : stW.data.regs.get .s5 = 0#32 := congrArg P384Callee.s5 hCalW
      have hX0 : stW.data.regs.get .x0 = 0#32 := rfl
      rw [hS5W, hX0] at hBr0
      simp only [beq_self_eq_true, ↓reduceIte] at hBr0
      rw [show 0x60090d70#32 + (0x6a : Int64).toBitVec.setWidth 32 =
        0x60090dda#32 by decide] at hBr0
      have hId : fe12OfNat (montPowLoop mul (fe12Val base) (fe12Val exp) (32 * 0) (fe12Val acc)) =
          acc := by
        apply fe12Val_injective
        simp [montPowLoop, fe12Val_fe12OfNat_of_lt (fe12Val_lt acc)]
      rw [hId]
      exact ⟨1, ⟨stW.data, p384Pc64 0x60090dda#32⟩, wsCal, tmp, s1v, s7v, hBr0, rfl, hCalW, hMemW⟩
    | succ w ih =>
      intro hwRem stW wsCal acc tmp s1v s7v hPcW hCalW hAccLt hMemW
      have hBrW := p384Step_beq_at 0x60090d70#32 4 .s5 .x0 0x6a hPcW
      have hS5W : stW.data.regs.get .s5 = BitVec.ofNat 32 (w + 1) := congrArg P384Callee.s5 hCalW
      have hX0 : stW.data.regs.get .x0 = 0#32 := rfl
      rw [hS5W, hX0, bv32_ofNat_eq_zero_iff (by omega)] at hBrW
      simp only [show (w + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hBrW
      rw [show 0x60090d70#32 + BitVec.ofNat 32 4 = 0x60090d74#32 by decide] at hBrW
      obtain ⟨rH, stH, hPH, hPcH, hRH, hOutH, hDmH⟩ :=
        p384Trace_pure_checkpoint chk_powOutHead
          (show (⟨stW.data, p384Pc64 0x60090d74#32⟩ : MachineState 32).pc =
            p384Pc64 0x60090d74#32 from rfl)
          (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
          (((stW.data.regs.X21 + BitVec.setWidth 32 (-1 : Int64).toBitVec) <<< 2) +
            stW.data.regs.X19,
            { p384CalleeOfRf stW.data.regs with
              s5 := stW.data.regs.X21 + BitVec.setWidth 32 (-1 : Int64).toBitVec }) rfl
      have hCalH : p384CalleeOfRf stH.data.regs =
          { cLoopBase with s1 := s1v, s5 := BitVec.ofNat 32 w, s7 := s7v } := by
        have hS5W' : stW.data.regs.X21 = BitVec.ofNat 32 (w + 1) := hS5W
        have hEq : p384CalleeOfRf stH.data.regs =
            { p384CalleeOfRf stW.data.regs with
              s5 := stW.data.regs.X21 + BitVec.setWidth 32 (-1 : Int64).toBitVec } := by
          have h := congrArg Prod.snd hOutH
          unfold p384CalleeOfSym at h
          unfold p384CalleeOfRf
          rw [hRH .sp, hRH .gp, hRH .tp, hRH .s0, hRH .s1, hRH .s2, hRH .s3, hRH .s4, hRH .s5,
              hRH .s6, hRH .s7, hRH .s8, hRH .s9, hRH .s10, hRH .s11]
          exact h
        rw [hEq, hS5W', show BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 by decide,
          bv32_ofNat_sub_one (by omega), hCalW]
      have hA0H : stH.data.regs.get .a0 = pExp + BitVec.ofNat 32 (4 * w) := by
        have hS5W' : stW.data.regs.X21 = BitVec.ofNat 32 (w + 1) := hS5W
        have hS3W' : stW.data.regs.X19 = pExp := congrArg P384Callee.s3 hCalW
        have h1 : (rH.get .a0).eval =
            ((stW.data.regs.X21 + BitVec.setWidth 32 (-1 : Int64).toBitVec) <<< 2) +
              stW.data.regs.X19 := congrArg Prod.fst hOutH
        rw [hRH .a0, h1, hS5W', hS3W',
          show BitVec.setWidth 32 (-1 : Int64).toBitVec = -1#32 by decide,
          bv32_ofNat_sub_one (by omega), BitVec.add_comm]
        apply congrArg (pExp + ·)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
        omega
      let offW : BitVec 32 := BitVec.ofNat 32 (4 * w)
      have hOffMod : (4 * w) % 4294967296 = 4 * w := Nat.mod_eq_of_lt (by omega)
      have hOffAl : (4 * w) % 4 = 0 := by omega
      have hOffBnd : 4 * w + 4 ≤ 48 := by omega
      have hOffDiv : (4 * w) / 4 = w := by omega
      let mExp : P384Mem := { P384Mem.empty with r0 := .word pExp 12 (fe12Words exp) }
      let crExp := (CryptoRegsV2.ofRegFile stH.data.regs).set .a0 (.ptr 0 pExp offW)
      let frExp : Mem 32 → Prop :=
        stackSep spB 56 wsCal ⋆ (fe12Sep (spB + 8#32) acc ⋆ (fe12Sep (spB + 56#32) tmp ⋆
        (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ restTail))))
      have hMExp : (⟨0x60090d7c#32, crExp, mExp⟩ : P384SymState).Matches frExp stH :=
        ⟨hPcH, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mExp stH.data.regs)
          .a0 (.ptr 0 pExp offW) rfl hA0H,
          p384Mem1_matches ⟨hExpAl, hExpWrap⟩
            (by rw [hDmH]; dsimp only [frExp]; fperm [fe12Sep] hMemW)⟩
      have hLwExp : p384SymStep ⟨0x60090d7c#32, crExp, mExp⟩ =
          some ⟨0x60090d80#32, crExp.set .s7 (.val (fe12Words exp w)), mExp⟩ := by
        rw [p384SymStep_at 0x60090d7c#32 4 (.LW .s7 ⟨.a0, .int64 0⟩)]
        simp [crExp, mExp, offW, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set,
          P384Mem.get, hOffMod, hOffAl, hOffBnd, hOffDiv]
      obtain ⟨stL, hPL, hML⟩ := p384SymStep_sound hMExp hLwExp
      have hCalL : p384CalleeOfRf stL.data.regs =
          { cLoopBase with s1 := s1v, s5 := BitVec.ofNat 32 w, s7 := fe12Words exp w } := by
        rw [p384CalleeOfRf_eq_of_agree hML.2.1]
        have hS7L : ((crExp.set .s7 (.val (fe12Words exp w))).get .s7).eval = fe12Words exp w := by
          simp [CryptoRegsV2.get_set, RVal.eval]
        have hO : ∀ r : Reg, r ≠ .a0 → r ≠ .s7 →
            ((crExp.set .s7 (.val (fe12Words exp w))).get r).eval = stH.data.regs.get r :=
          fun r h1 h2 => by
          simp [crExp, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2, p384Get_ofRegFile, RVal.eval]
        unfold p384CalleeOfSym
        rw [hO .sp (by decide) (by decide), hO .gp (by decide) (by decide),
            hO .tp (by decide) (by decide), hO .s0 (by decide) (by decide),
            hO .s1 (by decide) (by decide), hO .s2 (by decide) (by decide),
            hO .s3 (by decide) (by decide), hO .s4 (by decide) (by decide),
            hO .s5 (by decide) (by decide), hO .s6 (by decide) (by decide), hS7L,
            hO .s8 (by decide) (by decide), hO .s9 (by decide) (by decide),
            hO .s10 (by decide) (by decide), hO .s11 (by decide) (by decide)]
        exact (congrArg (fun c => { c with s7 := fe12Words exp w }) hCalH)
      obtain ⟨rLi, stLi, hPLi, hPcLi, hRLi, hOutLi, hDmLi⟩ :=
        p384Trace_pure_checkpoint (tr := [(0x60090d80#32, 2, .ADDI .s1 .x0 (.int64 31))])
          (by decide +kernel) hML.1 (fun r => p384CalleeOfSym r)
          { p384CalleeOfRf stL.data.regs with s1 := 0#32 + 31#32 } rfl
      have hCalLi : p384CalleeOfRf stLi.data.regs =
          { cLoopBase with s1 := 31#32, s5 := BitVec.ofNat 32 w, s7 := fe12Words exp w } := by
        have hEq : p384CalleeOfRf stLi.data.regs =
            { p384CalleeOfRf stL.data.regs with s1 := 0#32 + 31#32 } := by
          unfold p384CalleeOfSym at hOutLi
          unfold p384CalleeOfRf
          rw [hRLi .sp, hRLi .gp, hRLi .tp, hRLi .s0, hRLi .s1, hRLi .s2, hRLi .s3, hRLi .s4,
              hRLi .s5, hRLi .s6, hRLi .s7, hRLi .s8, hRLi .s9, hRLi .s10, hRLi .s11]
          exact hOutLi
        rw [hEq, hCalL]
        simp
      have hBrLi := p384Step_beq_at 0x60090d82#32 4 .s1 .s6 (-0x12) hPcLi
      have hS1Li : stLi.data.regs.get .s1 = 31#32 := congrArg P384Callee.s1 hCalLi
      have hS6Li : stLi.data.regs.get .s6 = -1#32 := congrArg P384Callee.s6 hCalLi
      rw [hS1Li, hS6Li] at hBrLi
      simp only [show (31#32 == (-1#32 : BitVec 32)) = false from by decide,
        Bool.false_eq_true, ↓reduceIte] at hBrLi
      rw [show 0x60090d82#32 + BitVec.ofNat 32 4 = 0x60090d86#32 by decide] at hBrLi
      have hMemLi : stLi.data.dmem =⋆ stackSep spB 56 wsCal ⋆
          (fe12Sep (spB + 8#32) acc ⋆ (fe12Sep (spB + 56#32) tmp ⋆
          (fe12Sep pBase base ⋆ (fe12Sep pM m ⋆ (fe12Sep pExp exp ⋆ restTail))))) := by
        rw [hDmLi]
        have hML' := p384Mem1_unmatch hML.2.2
        dsimp only [mExp, frExp] at hML'
        fperm [fe12Sep] hML'
      have hInvLi : PowInv spB pM pBase m0inv stLi.data.regs :=
        ⟨congrArg P384Callee.sp hCalLi, congrArg P384Callee.s0 hCalLi,
         congrArg P384Callee.s4 hCalLi, congrArg P384Callee.s6 hCalLi,
         congrArg P384Callee.s8 hCalLi⟩
      obtain ⟨nIn, stIn, wsCal1, tmp1, hIn, hPcIn, hCalIn, hAcc1Lt, hMemIn⟩ :=
        mont_pow_inner_loop (rest := fe12Sep pExp exp ⋆ restTail) (by omega)
          hSpBAl (by omega) hSpBWrap hBaseAl hBaseWrap hMAl hMWrap hMInv hBaseLt hMulEq
          31 (by decide) ⟨stLi.data, p384Pc64 0x60090d86#32⟩ wsCal acc tmp rfl
          hInvLi (congrArg P384Callee.s7 hCalLi) (congrArg P384Callee.s1 hCalLi) hAccLt hMemLi
      have hCalIn' : p384CalleeOfRf stIn.data.regs =
          { cLoopBase with s1 := -1#32, s5 := BitVec.ofNat 32 w, s7 := fe12Words exp w } := by
        rw [hCalIn, hCalLi]
      let acc1 : Fe12 := fe12OfNat
        (montPowBits mul (fe12Val base) (fe12Val exp) (32 * w) 32 (fe12Val acc))
      have hAcc1Val : fe12Val acc1 =
          montPowBits mul (fe12Val base) (fe12Val exp) (32 * w) 32 (fe12Val acc) :=
        fe12Val_fe12OfNat_of_lt (Nat.lt_trans hAcc1Lt (fe12Val_lt m))
      obtain ⟨nRec, stEnd, wsCal', tmp', s1f, s7f, hRec, hPcEnd, hCalEnd, hMemEnd⟩ :=
        ih (by omega) stIn wsCal1 acc1 tmp1 (-1#32) (fe12Words exp w) hPcIn hCalIn'
          (by rw [hAcc1Val]; exact hAcc1Lt) hMemIn
      have hSplitW : montPowLoop mul (fe12Val base) (fe12Val exp) (32 * (w + 1)) (fe12Val acc) =
          montPowLoop mul (fe12Val base) (fe12Val exp) (32 * w) (fe12Val acc1) := by
        rw [hAcc1Val, show 32 * (w + 1) = 32 * w + 32 by omega]
        exact montPowLoop_split mul (fe12Val base) (fe12Val exp) (32 * w) 32 (fe12Val acc)
      rw [hSplitW]
      exact ⟨_, stEnd, wsCal', tmp', s1f, s7f,
        ((((hBrW.trans hPH).trans hPL).trans hPLi).trans hBrLi).trans (hIn.trans hRec),
        hPcEnd, hCalEnd, hMemEnd⟩
  obtain ⟨nLoop, st4, wsCal4, tmp4, s1f, s7f, hLoop, hPc4, hCal4, hMem4⟩ :=
    hOuter 12 (by omega) st3 wsSp oneMont (wordsToFe12 (fun i => wsSp (70 + i))) c0.s1 c0.s7
      hPc3 hCal3 hOneLt (by rw [hDmem3]; dsimp only [restTail]; fperm)
  -- Epilogue (`0x6009_0dda`: `memcpy(pOut, sp+8, 48)` + restore `ra, s0..s8` + `ret`)
  let resFe : Fe12 := fe12OfNat (montPowSpec mul (fe12Val base) (fe12Val exp) (fe12Val oneMont))
  obtain ⟨rEc, stEca, hPEca, hPcEca, hREca, hOutEca, hDmEca⟩ :=
    p384Trace_pure_checkpoint chk_powEpiCp hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (0#32 + st4.data.regs.X18, st4.data.regs.X2 + 8#32, 0#32 + 48#32,
        p384CalleeOfRf st4.data.regs) rfl
  obtain ⟨stEc, hCallEc, hPcEc, hRaEc, hREcb, hDmEcb⟩ :=
    p384Step_call_at 0x60090de2#32 PC_MEMCPY 0 0x280 hPcEca
  have hCalEc : p384CalleeOfRf stEc.data.regs = p384CalleeOfRf st4.data.regs := by
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hREcb)]
    exact callee_of_pure hREca (congrArg (fun x => x.2.2.2) hOutEca)
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  have hS2_4 : st4.data.regs.X18 = pOut := congrArg P384Callee.s2 hCal4
  obtain ⟨nEc, st5, hEc, hPc5, _, _, hAbi5, hMem5⟩ :=
    memcpy_fe12_spec hPcEc hRaEc (by decide)
      (by
        simpa [hS2_4] using (hREcb .a0 (by decide)).trans
          ((hREca .a0).trans (congrArg Prod.fst hOutEca)))
      (by
        simpa [hSp4] using (hREcb .a1 (by decide)).trans
          ((hREca .a1).trans (congrArg (fun x => x.2.1) hOutEca)))
      (by
        simpa using (hREcb .a2 (by decide)).trans
          ((hREca .a2).trans (congrArg (fun x => x.2.2.1) hOutEca)))
      hOutWrap hAccWrap (by rw [hDmEcb, hDmEca]; dsimp only [restTail] at hMem4; fperm)
  have hCal5 : p384CalleeOfRf st5.data.regs =
      { cLoopBase with s1 := s1f, s5 := 0#32, s7 := s7f } := by
    rw [p384CalleeOfRf_eq_of_abi hAbi5, hCalEc, hCal4]
  let frEpi : Mem 32 → Prop :=
    stackSep spB 56 wsCal4 ⋆ ((P384Region.word spB 2 (fun i => wsSp (56 + i))).asSep ⋆
    (fe12Sep (spB + 8#32) resFe ⋆ (fe12Sep (spB + 56#32) tmp4 ⋆
    (fe12Sep pOut resFe ⋆ (fe12Sep pBase base ⋆
    (fe12Sep pExp exp ⋆ (fe12Sep pM m ⋆ (fe12Sep pOne oneMont ⋆ frame))))))))
  let m5 : P384Mem := { P384Mem.empty with r0 := .word (spB + 104#32) 10 wSv }
  let cr5 := (CryptoRegsV2.ofRegFile st5.data.regs).set .sp (.ptr 0 (spB + 104#32) (-104#32))
  have hSp5 : st5.data.regs.get .sp = spB := congrArg P384Callee.sp hCal5
  have hM5 : (⟨0x60090dea#32, cr5, m5⟩ : P384SymState).Matches frEpi st5 :=
    ⟨hPc5, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m5 st5.data.regs)
      .sp (.ptr 0 (spB + 104#32) (-104#32)) rfl (by rw [hSp5]; exact hSvSub104.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 26) (n := 10) (m := 36) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frEpi, resFe]; fperm)⟩
  let spP40 : BitVec 32 := (spB + 104#32) + ((-104#32 : BitVec 32) + 144#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf st5.data.regs with
      sp := spP40, s0 := wSv 8, s1 := wSv 7, s2 := wSv 6, s3 := wSv 5, s4 := wSv 4,
      s5 := wSv 3, s6 := wSv 2, s7 := wSv 1, s8 := wSv 0 }
  obtain ⟨regs6, wSv6, st6, hP6, hPc6, hAg6, hMem6, hOut6⟩ :=
    p384Trace_mem1_checkpoint chk_powEpi hM5
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 9, cFExp) rfl
  have hRa6 : st6.data.regs.get .ra = ra :=
    (hAg6 .ra).1.trans ((congrArg Prod.fst hOut6).trans hSv9)
  have hRet := p384Step_ret_at 0x60090e00#32 2 hPc6 hRa6 hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs st6.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCal6 : p384CalleeOfSym regs6 = cFExp := congrArg Prod.snd hOut6
    rw [p384CalleeOfRf_eq_of_agree hAg6, hCal6]
    dsimp only [cFExp, spP40]
    rw [hCal5, hSv0, hSv1, hSv2, hSv3, hSv4, hSv5, hSv6, hSv7, hSv8,
      show ((-104#32 : BitVec 32) + 144#32) = 40#32 from rfl, hSvAdd40]
    simp [cLoopBase, c0, p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMemF⟩ :=
    frame36Pow_merge_exists (sp := sp) (wsCal := wsCal4) (w0 := fun i => wsSp (56 + i))
      (wSv := wSv6) (acc := resFe) (tmp := tmp4) (dmem := st6.data.dmem)
      (frame := fe12Sep pOut resFe ⋆ (fe12Sep pBase base ⋆
        (fe12Sep pExp exp ⋆ (fe12Sep pM m ⋆ (fe12Sep pOne oneMont ⋆ frame))))) hSpGe
      (by dsimp only [frEpi, spB] at hMem6 ⊢; fperm)
  exact ⟨_, ⟨st6.data, p384Pc64 ra⟩, wsSp',
    ((((((((hP1a.trans hCallCp0).trans hCp0).trans hP3).trans hLoop).trans hPEca).trans
      hCallEc).trans hEc).trans hP6).trans hRet,
    rfl, hRa6, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
