/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384ByteStepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384BeBytesProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for `parse_der_int` & `parse_der_sig` (`P384DerProof`)

Exact machine-code lifting directly over `P384SafeSteps` for strict canonical X.690 / RFC 5480
ASN.1 DER ECDSA `(r, s)` decoding:
1. `parse_der_int_spec` (`0x6009_0104`, 144 B = 36 words stack) — exact `parseDerIntSpec`,
   with Rust non-null niche encoding (`pOut + 48 = 0#32` for `Err`, non-zero slice pointer
   for `Ok`).
2. `parse_der_sig_spec` (`0x6009_0218`, 352 B = 88 words stack) — exact `parseDerSigSpec`,
   writing `tag = 0#32` + `(r, s)` at `pOut + 4` for `Ok` and `tag = 1#32` for `Err`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Pure List / `parseDerIntSpec` Decomposition Lemmas -/

private theorem range_map_cons {n : Nat} {bs : Nat → UInt8} (h : 0 < n) :
    (List.range n).map bs = bs 0 :: (List.range (n - 1)).map (fun i => bs (1 + i)) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp, Nat.add_comm]

private theorem range_map_cons2 {n : Nat} {bs : Nat → UInt8} (h : 2 ≤ n) :
    (List.range n).map bs = bs 0 :: bs 1 :: (List.range (n - 2)).map (fun i => bs (2 + i)) := by
  rw [range_map_cons (by omega), range_map_cons (by omega), show n - 1 - 1 = n - 2 by omega]
  congr 2
  exact List.map_congr_left (fun i _ => by
      congr 1
      omega)

private theorem range_map_take {n k : Nat} {bs : Nat → UInt8} (hk : k ≤ n) :
    ((List.range n).map bs).take k = (List.range k).map bs := by
  have hL := list_range_map_add k (n - k) bs
  rw [show k + (n - k) = n by omega] at hL
  have hLen : ((List.range k).map bs).length = k := by simp
  rw [hL, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem range_map_drop {n k : Nat} {bs : Nat → UInt8} (hk : k ≤ n) :
    ((List.range n).map bs).drop k = (List.range (n - k)).map (fun i => bs (k + i)) := by
  have hL := list_range_map_add k (n - k) bs
  rw [show k + (n - k) = n by omega] at hL
  have hLen : ((List.range k).map bs).length = k := by simp
  rw [hL, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
    List.nil_append]

private theorem parseDerIntSpec_none_of_lt2 {inLen : Nat} {bs : Nat → UInt8} (h : inLen < 2) :
    parseDerIntSpec ((List.range inLen).map bs) = none := by
  cases inLen with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    rfl

private theorem parseDerIntSpec_header_bad {inLen : Nat} {bs : Nat → UInt8} (h2 : 2 ≤ inLen)
    (hBad : bs 0 ≠ 0x02 ∨ (bs 1).toNat = 0 ∨ (bs 1).toNat > 49 ∨ inLen - 2 < (bs 1).toNat) :
    parseDerIntSpec ((List.range inLen).map bs) = none := by
  rw [range_map_cons2 h2]
  unfold parseDerIntSpec
  simp [hBad]

private theorem parseDerIntSpec_header_ok {inLen : Nat} {bs : Nat → UInt8}
    (h2 : 2 ≤ inLen) (hTag : bs 0 = 0x02) (hLen1 : 1 ≤ (bs 1).toNat) (hLen49 : (bs 1).toNat ≤ 49)
    (hInBnd : 2 + (bs 1).toNat ≤ inLen) :
    parseDerIntSpec ((List.range inLen).map bs) =
      if (bs 2 &&& 0x80) ≠ 0 then none
      else match stripDerSignByte (bs 2) ((List.range ((bs 1).toNat - 1)).map (fun i =>
        bs (2 + (1 + i)))) with
      | none => none
      | some valBytes =>
        if valBytes.length > 48 then none
        else let v := beBytesVal valBytes
          if v = 0 ∨ n384 ≤ v then none
          else some (v, (List.range (inLen - (2 + (bs 1).toNat))).map (fun i =>
            bs (2 + (bs 1).toNat + i))) := by
  rw [range_map_cons2 h2]
  unfold parseDerIntSpec
  dsimp only
  have hNotBad : ¬(bs 0 ≠ 0x02 ∨ (bs 1).toNat = 0 ∨ (bs 1).toNat > 49 ∨
      ((List.range (inLen - 2)).map (fun i => bs (2 + i))).length < (bs 1).toNat) := by
    simp [hTag]
    omega
  simp only [hNotBad, ↓reduceIte]
  rw [range_map_take (n := inLen - 2) (k := (bs 1).toNat) (by omega),
    range_map_drop (n := inLen - 2) (k := (bs 1).toNat) (by omega),
    range_map_cons (n := (bs 1).toNat) (by omega),
    show (List.range (inLen - 2 - (bs 1).toNat)).map (fun i => bs (2 + ((bs 1).toNat + i))) =
      (List.range (inLen - (2 + (bs 1).toNat))).map (fun i => bs (2 + (bs 1).toNat + i)) by
      rw [show inLen - 2 - (bs 1).toNat = inLen - (2 + (bs 1).toNat) by omega]
      exact List.map_congr_left (fun i _ => by
          congr 1
          omega)]
  rfl

private theorem parseDerIntSpec_of_val {inLen valOff valLen : Nat} {bs : Nat → UInt8}
    (h2 : 2 ≤ inLen) (hTag : bs 0 = 0x02) (hLen1 : 1 ≤ (bs 1).toNat) (hLen49 : (bs 1).toNat ≤ 49)
    (hInBnd : 2 + (bs 1).toNat ≤ inLen) (hB0Msb : (bs 2 &&& 0x80) = 0)
    (hStrip :
      (bs 2 ≠ 0x00 ∧ valOff = 2 ∧ valLen = (bs 1).toNat) ∨
      (bs 2 = 0x00 ∧ 2 ≤ (bs 1).toNat ∧ (bs 3 &&& 0x80) ≠ 0 ∧ valOff = 3 ∧
        valLen = (bs 1).toNat - 1)) :
    parseDerIntSpec ((List.range inLen).map bs) =
      if valLen > 48 then none
      else let v := beBytesVal ((List.range valLen).map (fun i => bs (valOff + i)))
        if v = 0 ∨ n384 ≤ v then none
        else some (v, (List.range (inLen - (2 + (bs 1).toNat))).map (fun i =>
          bs (2 + (bs 1).toNat + i))) := by
  rw [parseDerIntSpec_header_ok h2 hTag hLen1 hLen49 hInBnd]
  simp only [hB0Msb, ne_eq, not_true_eq_false, ↓reduceIte]
  rcases hStrip with ⟨hNe0, rfl, rfl⟩ | ⟨hEq0, hGe2, hB1Msb, rfl, rfl⟩
  · unfold stripDerSignByte
    simp only [hNe0, ↓reduceIte]
    rw [show bs 2 :: (List.range ((bs 1).toNat - 1)).map (fun i => bs (2 + (1 + i))) =
      (List.range (bs 1).toNat).map (fun i => bs (2 + i)) by rw [range_map_cons (n :=
        (bs 1).toNat) (by omega)]]
    simp only [List.length_map, List.length_range]
  · unfold stripDerSignByte
    simp only [hEq0, ↓reduceIte]
    rw [range_map_cons (n := (bs 1).toNat - 1) (by omega)]
    simp only [show 2 + (1 + 0) = 3 from rfl, hB1Msb, ↓reduceIte]
    rw [show bs 3 :: (List.range ((bs 1).toNat - 1 - 1)).map (fun i => bs (2 + (1 + (1 + i)))) =
      (List.range ((bs 1).toNat - 1)).map (fun i => bs (3 + i)) by
      rw [range_map_cons (n := (bs 1).toNat - 1) (by omega)]
      simp only [Nat.add_zero]
      congr 1
      exact List.map_congr_left (fun i _ => by
          congr 1
          omega)]
    simp only [List.length_map, List.length_range]

private theorem parseDerIntSpec_b0_neg {inLen : Nat} {bs : Nat → UInt8}
    (h2 : 2 ≤ inLen) (hTag : bs 0 = 0x02) (hLen1 : 1 ≤ (bs 1).toNat) (hLen49 : (bs 1).toNat ≤ 49)
    (hInBnd : 2 + (bs 1).toNat ≤ inLen) (hNeg : (bs 2 &&& 0x80) ≠ 0) :
    parseDerIntSpec ((List.range inLen).map bs) = none := by
  rw [parseDerIntSpec_header_ok h2 hTag hLen1 hLen49 hInBnd]
  simp [hNeg]

private theorem parseDerIntSpec_b0_zero_bad {inLen : Nat} {bs : Nat → UInt8}
    (h2 : 2 ≤ inLen) (hTag : bs 0 = 0x02) (hLen1 : 1 ≤ (bs 1).toNat) (hLen49 : (bs 1).toNat ≤ 49)
    (hInBnd : 2 + (bs 1).toNat ≤ inLen) (hB0 : bs 2 = 0x00)
    (hBad : (bs 1).toNat = 1 ∨ (2 ≤ (bs 1).toNat ∧ (bs 3 &&& 0x80) = 0)) :
    parseDerIntSpec ((List.range inLen).map bs) = none := by
  rw [parseDerIntSpec_header_ok h2 hTag hLen1 hLen49 hInBnd]
  have hB0Msb : (bs 2 &&& 0x80) = 0 := by
    rw [hB0]
    decide
  simp only [hB0Msb, ne_eq, not_true_eq_false, ↓reduceIte]
  unfold stripDerSignByte
  simp only [hB0, ↓reduceIte]
  rcases hBad with h1 | ⟨hGe2, hB1⟩
  · rw [h1]
    rfl
  · rw [range_map_cons (n := (bs 1).toNat - 1) (by omega)]
    simp [hB1]

/-! ## 2. Helpers, Traces & Shared Epilogue for `parse_der_int` (`0x6009_0104`, 144 B stack) -/

private noncomputable abbrev trDiPro1 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090104#32, 2, .ADDI .sp .sp (.int64 (-128))),
    (0x60090106#32, 2, .SW .ra ⟨.sp, .int64 124⟩),
    (0x60090108#32, 2, .SW .s0 ⟨.sp, .int64 120⟩),
    (0x6009010a#32, 2, .SW .s1 ⟨.sp, .int64 116⟩),
    (0x6009010c#32, 2, .SW .s2 ⟨.sp, .int64 112⟩),
    (0x6009010e#32, 2, .SW .s3 ⟨.sp, .int64 108⟩),
    (0x60090110#32, 2, .SW .s4 ⟨.sp, .int64 104⟩),
    (0x60090112#32, 2, .SW .s5 ⟨.sp, .int64 100⟩) ]

private noncomputable abbrev trDiPro2 : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090114#32, 2, .ADD .s1 .x0 .a1),
    (0x60090116#32, 2, .ADDI .a1 .x0 (.int64 1)),
    (0x60090118#32, 2, .ADD .s0 .x0 .a0) ]

private noncomputable abbrev trDiEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x600901ea#32, 2, .LW .ra ⟨.sp, .int64 124⟩),
    (0x600901ec#32, 2, .LW .s0 ⟨.sp, .int64 120⟩),
    (0x600901ee#32, 2, .LW .s1 ⟨.sp, .int64 116⟩),
    (0x600901f0#32, 2, .LW .s2 ⟨.sp, .int64 112⟩),
    (0x600901f2#32, 2, .LW .s3 ⟨.sp, .int64 108⟩),
    (0x600901f4#32, 2, .LW .s4 ⟨.sp, .int64 104⟩),
    (0x600901f6#32, 2, .LW .s5 ⟨.sp, .int64 100⟩),
    (0x600901f8#32, 2, .ADDI .sp .sp (.int64 128)) ]

private theorem chk_diPro1 : p384CheckTrace trDiPro1 := by decide +kernel
private theorem chk_diPro2 : p384CheckTrace trDiPro2 := by decide +kernel
private theorem chk_diEpi : p384CheckTrace trDiEpi := by decide +kernel

private theorem callee_eq_sym {r1 r2 : RegFile 32} {sr : CryptoRegsV2} {c : P384Callee}
    (hAbi : P384AbiPreserved r1 r2) (hR : ∀ reg, r1.get reg = (sr.get reg).eval)
    (hOut : p384CalleeOfSym sr = c) : p384CalleeOfRf r2 = c := by
  rw [p384CalleeOfRf_eq_of_abi hAbi]
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]
  exact hOut

private theorem callee_eq_of_eq {r1 r2 : RegFile 32} (hR : ∀ r, r2.get r = r1.get r) :
    p384CalleeOfRf r2 = p384CalleeOfRf r1 := by
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]

private theorem callee_eq_of_ne {r1 r2 : RegFile 32} {rd : Reg}
    (hRd : p384IsCalleeSaved rd = false) (hR : ∀ r, r ≠ rd → r2.get r = r1.get r) :
    p384CalleeOfRf r2 = p384CalleeOfRf r1 :=
  p384CalleeOfRf_eq_of_abi fun r hr => hR r fun heq => by
    subst heq
    rw [hRd] at hr
    cases hr

private theorem callee_upd_s4 {r1 r2 : RegFile 32} {v : BitVec 32}
    (hS4 : r2.get .s4 = v) (hR : ∀ r, r ≠ .s4 → r2.get r = r1.get r) :
    p384CalleeOfRf r2 = { p384CalleeOfRf r1 with s4 := v } := by
  unfold p384CalleeOfRf
  rw [hR .sp (by decide), hR .gp (by decide), hR .tp (by decide), hR .s0 (by decide),
      hR .s1 (by decide), hR .s2 (by decide), hR .s3 (by decide), hS4, hR .s5 (by decide),
      hR .s6 (by decide), hR .s7 (by decide), hR .s8 (by decide), hR .s9 (by decide),
      hR .s10 (by decide), hR .s11 (by decide)]

private theorem callee_of_rf_s0_s5 {rf0 rf1 : RegFile 32}
    {spV s0V s1V s2V s3V s4V s5V : BitVec 32}
    (h : p384CalleeOfRf rf1 =
      { p384CalleeOfRf rf0 with
          sp := spV, s0 := s0V, s1 := s1V, s2 := s2V, s3 := s3V, s4 := s4V, s5 := s5V }) :
    p384CalleeOfRf rf1 =
      { p384CalleeOfRf rf0 with
          sp := spV, s0 := rf1.get .s0, s1 := rf1.get .s1, s2 := rf1.get .s2,
          s3 := rf1.get .s3, s4 := rf1.get .s4, s5 := rf1.get .s5 } := by
  rw [h, show rf1.get .s0 = s0V from congrArg P384Callee.s0 h,
    show rf1.get .s1 = s1V from congrArg P384Callee.s1 h,
    show rf1.get .s2 = s2V from congrArg P384Callee.s2 h,
    show rf1.get .s3 = s3V from congrArg P384Callee.s3 h,
    show rf1.get .s4 = s4V from congrArg P384Callee.s4 h,
    show rf1.get .s5 = s5V from congrArg P384Callee.s5 h]

private theorem p384Step_sw_off {st0 : MachineState 32} {pc base v w0 : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {frame : Mem 32 → Prop}
    (hBreg : breg ≠ .x0) (hNe : rs2 ≠ breg)
    (hDec : p384FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩)) (hSafe : p384PcSafe pc)
    (hPc : st0.pc = p384Pc64 pc) (hBase : st0.data.regs.get breg =
      base) (hVal : st0.data.regs.get rs2 = v)
    (hAl : (base + imm.toBitVec.setWidth 32).toNat % 4 = 0)
    (hWrap : (base + imm.toBitVec.setWidth 32).toNat + 4 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆ (P384Region.word (base + imm.toBitVec.setWidth 32) 1 (fun _ =>
      w0)).asSep ⋆ frame) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧ st1.pc = p384Pc64 (pc + BitVec.ofNat 32 sz) ∧
      (∀ r, st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem =⋆ (P384Region.word (base + imm.toBitVec.setWidth 32) 1 (fun _ => v)).asSep ⋆
        frame := by
  let imm32 := imm.toBitVec.setWidth 32
  let target := base + imm32
  let m0 : P384Mem := { P384Mem.empty with r0 := .word target 1 (fun _ => w0) }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set breg (.ptr 0 target (-imm32))
  have hSub : target + (-imm32) = base := by
    dsimp only [target]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg]
    omega
  have hM0 : (⟨pc, cr0, m0⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      breg (.ptr 0 target (-imm32)) rfl (by
          rw [hBase]
          exact hSub.symm), p384Mem1_matches ⟨hAl, hWrap⟩ hMem⟩
  have hGetB : cr0.get breg = .ptr 0 target (-imm32) := by
    rw [CryptoRegsV2.get_set]
    simp [hBreg]
  have hGetV : (cr0.get rs2).eval = v := by
    rw [CryptoRegsV2.get_set]
    simp [Ne.symm hNe, p384Get_ofRegFile, RVal.eval, hVal]
  have hEff0 : (-imm32) + imm32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  let r' : P384Region := .word target 1 (fun j => if j == 0 then v else w0)
  have hStep : p384SymStep ⟨pc, cr0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, cr0, m0.set 0 r'⟩ := by
    rw [p384SymStep_at pc sz (.SW rs2 ⟨breg, .int64 imm⟩) cr0 m0 hSafe hDec]
    simp only [p384SymOp, p384SymAlu, p384SymMem, hGetB, m0, P384Mem.get]
    change (if ((-imm32 + imm32).toNat % 4 == 0 && ((-imm32 + imm32).toNat + 4).ble (4 * 1)) = true
      then some (⟨pc + BitVec.ofNat 32 sz, cr0, m0.set 0 (.word target 1
        (fun j => if j == (-imm32 +
          imm32).toNat / 4 then (cr0.get rs2).eval else w0))⟩ : P384SymState)
      else none) = _
    rw [hEff0, hGetV]
    rfl
  obtain ⟨st1, hS1, hM1⟩ := p384SymStep_sound hM0 hStep
  have hMem1 := p384Mem1_unmatch hM1.2.2
  rw [wordRegion_congr (base := target) (n := 1) (ws2 := fun _ => v) (fun i hi => by
      rw [show i = 0 by omega]
      rfl)] at hMem1
  refine ⟨st1, hS1, hM1.1, fun r => ?_, hMem1⟩
  have h := (hM1.2.1 r).1
  by_cases hb : r = breg
  · subst hb
    rw [hGetB] at h
    simpa [RVal.eval, hSub, hBase] using h
  · rw [CryptoRegsV2.get_set] at h
    simp [Ne.symm hb, p384Get_ofRegFile, RVal.eval] at h
    exact h

private theorem parse_der_int_epilogue {st0 stE : MachineState 32}
    {ra sp : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s0) (hSv6 : wSv 6 = ra)
    (hPcE : stE.pc = p384Pc64 0x600901ea#32) (hSpE : stE.data.regs.get .sp = sp - 128#32)
    (hCalRest : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 128#32, s0 := stE.data.regs.get .s0, s1 := stE.data.regs.get .s1,
        s2 := stE.data.regs.get .s2, s3 := stE.data.regs.get .s3,
        s4 := stE.data.regs.get .s4, s5 := stE.data.regs.get .s5 })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 128#32) 4 wsCal ⋆
      ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 128#32) + 4#32) 2 valsE ⋆
      ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆ frame)))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧ stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆
        frame := by
  let spB : BitVec 32 := sp - 128#32
  have hSpB : spB + 128#32 = sp := BitVec.sub_add_cancel sp 128#32
  have hSpBToNat : spB.toNat = sp.toNat - 128 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 128 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd28 : (spB + 100#32) + 28#32 = sp := by
    rw [BitVec.add_assoc]
    exact hSpB
  have hSvSub100 : (spB + 100#32) + (-100#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 4 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 2 valsE ⋆
      frame))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 100#32) 7 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 100#32) (-100#32))
  have hME : (⟨0x600901ea#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 100#32) (-100#32)) rfl (by
          rw [hSpE]
          exact hSvSub100.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 25) (n := 7) (m := 32) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frEpi, spB]
          fperm)⟩
  let spP28 : BitVec 32 := (spB + 100#32) + ((-100#32 : BitVec 32) + 128#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with
      sp := spP28, s0 := wSv 5, s1 := wSv 4, s2 := wSv 3, s3 := wSv 2, s4 := wSv 1, s5 := wSv 0 }
  obtain ⟨_, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_diEpi hME (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r))
      (wSv 6, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
      (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv6)
  have hRet := p384Step_ret_at 0x600901fa#32 2 hPcF hRaF hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    rw [p384CalleeOfRf_eq_of_agree hAgF,
      show p384CalleeOfSym _ = cFExp from congrArg Prod.snd hOutF]
    dsimp only [cFExp, spP28]
    rw [hCalRest, hSv0, hSv1, hSv2, hSv3, hSv4, hSv5,
      show ((-100#32 : BitVec 32) + 128#32) = 28#32 from rfl, hSvAdd28]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 4) (nPad := 1) (nSlots := 2) (nSave := 7)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE) (frame := frame)
      (dmem := stF.data.dmem) (by omega)
      (by dsimp only [frEpi, spB] at hMemF ⊢
          rw [show BitVec.ofNat 32 (4 * (1 + 12 * 2 + 7)) = 128#32 from rfl,
            show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
            show BitVec.ofNat 32 (4 * (1 + 12 * 2)) = 100#32 from rfl]
          fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp', hPF.trans hRet, rfl, hRaF, hAbiF, hMerged⟩

private theorem parse_der_int_err {st0 stE : MachineState 32}
    {ra sp pOut s1v s2v s3v s4v s5v : BitVec 32} {oldV : Fe12} {oldPtr oldLen : BitVec 32}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 56 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s0) (hSv6 : wSv 6 = ra)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 128#32, s0 := pOut, s1 := s1v, s2 := s2v, s3 := s3v, s4 := s4v, s5 := s5v })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 128#32) 4 wsCal ⋆
      ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 128#32) + 4#32) 2 valsE ⋆
      ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆
      (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ frame))))))) :
    ∃ n stF wsSp', P384SafeSteps n ⟨stE.data, p384Pc64 0x600901e6#32⟩ stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
      ∃ vOut lenOut, stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆
        (fe12Sep pOut vOut ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => 0#32)).asSep ⋆
        ((P384Region.word (pOut + 52#32) 1 (fun _ => lenOut)).asSep ⋆ frame))) := by
  obtain ⟨st1, hSw, hPc1, hR1, hMem1⟩ :=
    p384Step_sw_off (st0 := ⟨stE.data, p384Pc64 0x600901e6#32⟩) (pc := 0x600901e6#32)
      (base := pOut) (v := 0#32) (w0 := oldPtr) (sz := 4) (rs2 := .x0) (breg := .s0) (imm := 48)
      (frame := stackSep (sp - 128#32) 4 wsCal ⋆ ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆
        (fe12Arr ((sp - 128#32) + 4#32) 2 valsE ⋆
          ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆
        (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆
          frame))))))
      (by decide) (by decide) (by decide +kernel) (by decide) rfl
      (congrArg P384Callee.s0 hCalE) rfl
      (by
        change (pOut + 48#32).toNat % 4 = 0
        exact bv32_add_align4 hOutAl (by decide) (by omega))
      (by
        change (pOut + 48#32).toNat + 4 ≤ 2 ^ 32
        rw [bv32_add_toNat_of_le (by omega)]
        omega)
      (by fperm)
  have hCal1 := (callee_eq_of_eq hR1).trans hCalE
  obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_der_int_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6
      (by simpa using hPc1) (congrArg P384Callee.sp hCal1) (callee_of_rf_s0_s5 hCal1) (by fperm)
  exact ⟨_, stF, wsSp', hSw.trans hE, hPcF, hRaF, hAbiF, oldV, oldLen, by fperm⟩

/-! ## 3. Copy + Range-Check Tail (`0x6009_0164..0x6009_01ea`) for `parse_der_int` -/

private theorem bv32_pad_addr (base : BitVec 32) {k : Nat} (hk : k ≤ 48) :
    (base - BitVec.ofNat 32 k) + 48#32 = base + BitVec.ofNat 32 (48 - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add,
    show (BitVec.ofNat 32 k).toNat = k by simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)],
    show (BitVec.ofNat 32 (48 - k)).toNat = 48 - k by
      simp [Nat.mod_eq_of_lt (by omega : 48 - k < 2 ^ 32)],
    show (48#32 : BitVec 32).toNat = 48 from rfl]
  omega

private theorem byteRegion_split3 (base : BitVec 32) (n off len : Nat) (bs : Nat → UInt8)
    (hBnd : off + len ≤ n) (hWrap : base.toNat + n < 2 ^ 32) :
    (P384Region.byte base n bs).asSep =
      (P384Region.byte base off bs).asSep ⋆
      ((P384Region.byte (base + BitVec.ofNat 32 off) len (fun i => bs (off + i))).asSep ⋆
      (P384Region.byte (base + BitVec.ofNat 32 (off + len)) (n - (off + len))
        (fun i => bs (off + len + i))).asSep) := by
  have hOffNat : (BitVec.ofNat 32 off).toNat = off := by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hLenNat : (BitVec.ofNat 32 len).toNat = len := by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hSumNat : (BitVec.ofNat 32 (off + len)).toNat = off + len := by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have h1 := byteRegion_split base n off bs (by omega) (by omega)
  have hOffAdd : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, hOffNat, Nat.mod_eq_of_lt (by omega)]
  have h2 := byteRegion_split (base + BitVec.ofNat 32 off) (n - off) len (fun i => bs (off + i))
    (by omega) (by
      rw [hOffAdd]
      omega)
  rw [h1, h2, show (base + BitVec.ofNat 32 off) + BitVec.ofNat 32 len = base +
    BitVec.ofNat 32 (off + len) by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hOffNat, hLenNat, hSumNat, Nat.mod_eq_of_lt (by omega)],
      show n - off - len = n - (off + len) by omega]
  congr 1
  congr 1
  exact byteRegion_congr (fun i _ => by
      congr 1
      omega)

private theorem buf48_to_arr2 (spB : BitVec 32) (bufBs : Nat → UInt8) (vFe : Fe12) :
    ∃ vals : Nat → Fe12, fe12Arr (spB + 4#32) 2 vals =
      (P384Region.byte (spB + 4#32) 48 bufBs).asSep ⋆
      (fe12Sep (spB + 52#32) vFe ⋆ (P384Region.word 0#32 0 (fun _ => 0#32)).asSep) := by
  let vals : Nat → Fe12 := fun j => if j = 0 then wordsToFe12 (bytesToWords bufBs) else vFe
  refine ⟨vals, ?_⟩
  change fe12Sep (spB + 4#32) (vals 0) ⋆ (fe12Sep ((spB + 4#32) + 48#32) (vals 1) ⋆
    (P384Region.word 0#32 0 (fun _ => 0#32)).asSep) = _
  rw [show (spB + 4#32) + 48#32 = spB + 52#32 from (BitVec.add_assoc ..).trans rfl]
  simp only [vals, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  rw [fe12Sep_eq_bytes]
  congr 1
  exact byteRegion_congr (fun i hi => by
    unfold wordsToBytes
    rw [show fe12Words (wordsToFe12 (bytesToWords bufBs)) (i / 4) =
      bytesToWords bufBs (i / 4) by
        unfold fe12Words wordsToFe12
        simp [show i / 4 < 12 by omega]]
    exact wordsToBytes_bytesToWords bufBs i)

private theorem parse_der_int_ok_write {st0 st6 : MachineState 32}
    {ra sp pOut pIn restPtr restLen : BitVec 32}
    {inLen valOff valLen : Nat} {oldV vFe : Fe12} {oldPtr oldLen : BitVec 32}
    {bs bufBs : Nat → UInt8} {wsCal1 wPad0 wSv : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 56 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s0) (hSv6 : wSv 6 = ra)
    (hPc6 : st6.pc = p384Pc64 0x600901be#32)
    (hCal6 : p384CalleeOfRf st6.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 128#32, s0 := pOut, s1 := (sp - 128#32) + 4#32, s2 := restPtr, s3 := restLen,
        s4 := BitVec.ofNat 32 valLen, s5 := pIn + BitVec.ofNat 32 valOff })
    (hMem6 : st6.data.dmem =⋆ stackSep (sp - 128#32) 4 wsCal1 ⋆
      (fe12Sep ((sp - 128#32) + 52#32) vFe ⋆
        ((P384Region.byte ((sp - 128#32) + 4#32) 48 bufBs).asSep ⋆
      ((P384Region.byte pIn inLen bs).asSep ⋆ ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆
      ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
        ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆
      (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆
        frame))))))))))) :
    ∃ n stF wsSp', P384SafeSteps n st6 stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut vFe ⋆
        ((P384Region.word (pOut + 48#32) 1 (fun _ => restPtr)).asSep ⋆
        ((P384Region.word (pOut + 52#32) 1 (fun _ => restLen)).asSep ⋆
        ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  let spB : BitVec 32 := sp - 128#32
  have hSpBToNat : spB.toNat = sp.toNat - 128 := bv32_sub_toNat (by omega)
  have hSpBWrap : spB.toNat + 128 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  obtain ⟨vals4, hArr4⟩ := buf48_to_arr2 spB bufBs vFe
  obtain ⟨st6c, hC6, hPc6c, hRa6c, hA0_6c, hA1_6c, hA2_6c, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call3 (tr := [(0x600901be#32, 2, .ADDI .a1 .sp (.int64 52)),
      (0x600901c0#32, 4, .ADDI .a2 .x0 (.int64 48)), (0x600901c4#32, 2, .ADD .a0 .x0 .s0)])
      (by decide +kernel) hPc6 (pcCall := 0x600901c6#32) (target := PC_MEMCPY) (hi := 1) (lo :=
        -356)
      (vA0 := 0#32 + st6.data.regs.X8) (vA1 := st6.data.regs.X2 + 52#32) (vA2 := 0#32 + 48#32) rfl
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  have hS0_6 : st6.data.regs.X8 = pOut := congrArg P384Callee.s0 hCal6
  obtain ⟨_, st7, hCp2, hPc7, _, _, hAbi7, hMem7⟩ :=
    memcpy_fe12_spec (xDst := oldV) (xSrc := vFe)
      (frame := stackSep spB 4 wsCal1 ⋆ ((P384Region.byte (spB + 4#32) 48 bufBs).asSep ⋆
        ((P384Region.byte pIn inLen bs).asSep ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
        ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
          ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆
        ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
        ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆
          frame)))))))))
      hPc6c hRa6c (by decide) (by simpa [hS0_6] using hA0_6c) (by simpa [hSp6] using hA1_6c)
      (by simpa using hA2_6c) (by omega) (by
        rw [bv32_add_toNat_of_le (by omega)]
        omega)
      (by
        rw [hDm6c]
        dsimp only [spB] at hMem6 ⊢
        fperm)
  have hCal7 := (p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7)).trans hCal6
  let stkF : Mem 32 → Prop :=
    stackSep spB 4 wsCal1 ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 2 vals4 ⋆
    ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆ (fe12Sep pOut vFe ⋆
    ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))))
  obtain ⟨st7b, hSw1, hPc7b, hR7b, hMem7b⟩ :=
    p384Step_sw_off (pc := 0x600901ce#32) (base := pOut) (v := restPtr) (w0 := oldPtr) (sz := 4)
      (rs2 := .s2) (breg := .s0) (imm := 48)
      (frame := (P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ stkF)
      (by decide) (by decide) (by decide +kernel) (by decide) hPc7
      (congrArg P384Callee.s0 hCal7) (congrArg P384Callee.s2 hCal7)
      (by
        change (pOut + 48#32).toNat % 4 = 0
        exact bv32_add_align4 hOutAl (by decide) (by omega))
      (by
        change (pOut + 48#32).toNat + 4 ≤ 2 ^ 32
        rw [bv32_add_toNat_of_le (by omega)]
        omega)
      (by
        dsimp only [stkF]
        rw [hArr4]
        fperm)
  obtain ⟨st8a, hSw2, hPc8a, hR8a, hMem8a⟩ :=
    p384Step_sw_off (pc := 0x600901d2#32) (base := pOut) (v := restLen) (w0 := oldLen) (sz := 4)
      (rs2 := .s3) (breg := .s0) (imm := 52)
      (frame := (P384Region.word (pOut + 48#32) 1 (fun _ => restPtr)).asSep ⋆ stkF)
      (by decide) (by decide) (by decide +kernel) (by decide) (by simpa using hPc7b)
      ((hR7b .s0).trans (congrArg P384Callee.s0 hCal7))
        ((hR7b .s3).trans (congrArg P384Callee.s3 hCal7))
      (by
        change (pOut + 52#32).toNat % 4 = 0
        exact bv32_add_align4 hOutAl (by decide) (by omega))
      (by
        change (pOut + 52#32).toNat + 4 ≤ 2 ^ 32
        rw [bv32_add_toNat_of_le (by omega)]
        omega)
      (by fperm)
  obtain ⟨st8, hJmp, hPc8, hR8, hDm8⟩ :=
      p384Step_j_at 0x600901d6#32 0x600901ea#32 2 20 (by simpa using hPc8a)
  have hCal8 : p384CalleeOfRf st8.data.regs = p384CalleeOfRf st7.data.regs := by
    rw [hR8]
    exact (callee_eq_of_eq hR8a).trans (callee_eq_of_eq hR7b)
  have hCal8' := hCal8.trans hCal7
  obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_der_int_epilogue (valsE := vals4)
      (frame := fe12Sep pOut vFe ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => restPtr)).asSep ⋆
        ((P384Region.word (pOut + 52#32) 1 (fun _ => restLen)).asSep ⋆
        ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))
      hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hPc8
      (congrArg P384Callee.sp hCal8') (callee_of_rf_s0_s5 hCal8')
      (by
        rw [hDm8]
        dsimp only [stkF] at hMem8a
        fperm)
  exact ⟨_, stF, wsSp', (hC6.trans hCp2).trans (((hSw1.trans hSw2).trans hJmp).trans hE),
    hPcF, hRaF, hAbiF, hMemF⟩

private theorem parse_der_int_range_ok {st0 st4 : MachineState 32}
    {ra sp pOut pIn restPtr restLen : BitVec 32}
    {inLen valOff valLen vNat : Nat} {oldV : Fe12} {oldPtr oldLen : BitVec 32}
    {bs bufBs : Nat → UInt8} {wsCal1 wPad0 wSv : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 56 ≤ 2 ^ 32)
    (hVLtR : vNat < R384)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s0) (hSv6 : wSv 6 = ra)
    (hPc4 : st4.pc = p384Pc64 0x6009019e#32)
    (hCal4 : p384CalleeOfRf st4.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 128#32, s0 := pOut, s1 := (sp - 128#32) + 4#32, s2 := restPtr, s3 := restLen,
        s4 := BitVec.ofNat 32 valLen, s5 := pIn + BitVec.ofNat 32 valOff })
    (hMem4 : st4.data.dmem =⋆ stackSep (sp - 128#32) 4 wsCal1 ⋆
      (fe12Sep ((sp - 128#32) + 52#32) (fe12OfNat vNat) ⋆
      ((P384Region.byte ((sp - 128#32) + 4#32) 48 bufBs).asSep ⋆
      ((P384Region.byte pIn inLen bs).asSep ⋆ ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆
      ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
        ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆
      (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆
        frame))))))))))) :
    ∃ n stF wsSp', P384SafeSteps n st4 stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      if vNat = 0 ∨ n384 ≤ vNat then
        ∃ vOut lenOut, stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut vOut ⋆
          ((P384Region.word (pOut + 48#32) 1 (fun _ => 0#32)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => lenOut)).asSep ⋆
          ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))
      else
        stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut (fe12OfNat vNat) ⋆
          ((P384Region.word (pOut + 48#32) 1 (fun _ => restPtr)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => restLen)).asSep ⋆
          ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  let spB : BitVec 32 := sp - 128#32
  have hSpBToNat : spB.toNat = sp.toNat - 128 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 128 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hVAl : (spB + 52#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hVWrap : (spB + 52#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  let vFe : Fe12 := fe12OfNat vNat
  have hVFeVal : fe12Val vFe = vNat := fe12Val_fe12OfNat_of_lt hVLtR
  obtain ⟨vals4, hArr4⟩ := buf48_to_arr2 spB bufBs vFe
  let tailF : Mem 32 → Prop :=
    stackSep spB 4 wsCal1 ⋆ ((P384Region.byte (spB + 4#32) 48 bufBs).asSep ⋆
    ((P384Region.byte pIn inLen bs).asSep ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
    ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
      ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆
    (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
    ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ frame))))))))
  -- `is_zero(spB + 52)`
  obtain ⟨st4c, hC4, hPc4c, hRa4c, hA0_4, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call1 (tr := [(0x6009019e#32, 2, .ADDI .a0 .sp (.int64 52))])
      (by decide +kernel) hPc4 (pcCall := 0x600901a0#32) (target := PC_IS_ZERO)
      (hi := 1) (lo := -1570) (vA0 := st4.data.regs.X2 + 52#32) rfl
  have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
  obtain ⟨_, st5, hIz, hPc5, _, hA0_5, hAbi5, hMem5⟩ :=
    is_zero_spec (a := vFe) (frame := P384RodataSep ⋆ tailF) hPc4c hRa4c (by decide)
      (by simpa [hSp4] using hA0_4) hVAl hVWrap (by
        rw [hDm4c]
        dsimp only [spB, vFe, tailF] at hMem4 ⊢
        fperm)
  rw [hVFeVal] at hA0_5
  have hCal5 := (p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5)).trans hCal4
  have hBrIz := p384Step_bne_at 0x600901a8#32 2 .a0 .x0 62 hPc5
  have hX0_5 : st5.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_5, hX0_5] at hBrIz
  by_cases hV0 : vNat = 0
  · simp only [hV0, true_or, show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBrIz ⊢
    rw [show 0x600901a8#32 + (62 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by decide] at hBrIz
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_int_err (stE := st5) (valsE := vals4)
        (frame := (P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal5
        (by
          rw [hArr4]
          dsimp only [spB, tailF] at hMem5 ⊢
          fperm)
    exact ⟨_, stF, wsSp', ((hC4.trans hIz).trans hBrIz).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hV0, false_or]
    simp only [hV0, show (0#32 != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte] at hBrIz
    rw [show 0x600901a8#32 + BitVec.ofNat 32 2 = 0x600901aa#32 by decide] at hBrIz
    -- `ge(spB + 52, RO_N)`
    obtain ⟨st5c, hC5, hPc5c, hRa5c, hA0_5c, hA1_5c, hAbi5c, hDm5c⟩ :=
      p384Pure_then_call2 (tr := [(0x600901aa#32, 4, .LUI .a1 (.int64 393361)),
        (0x600901ae#32, 4, .ADDI .a1 .a1 (.int64 168)), (0x600901b2#32, 2,
          .ADDI .a0 .sp (.int64 52))])
        (by decide +kernel) (st0 := ⟨st5.data, p384Pc64 0x600901aa#32⟩) rfl
        (pcCall := 0x600901b4#32) (target := PC_GE) (hi := 0) (lo := 1564)
        (vA0 := st5.data.regs.X2 + 52#32) (vA1 := RO_N) rfl
    have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
    obtain ⟨roRest, hRo⟩ := rodata_pull_N
    obtain ⟨_, st6, hGe, hPc6, _, hA0_6, hAbi6, hMem6⟩ :=
      ge_spec (a := vFe) (b := N_FE) (frame := roRest ⋆ tailF) hPc5c hRa5c (by decide)
        (by simpa [hSp5] using hA0_5c) hA1_5c hVAl hVWrap (by decide) (by decide)
        (by
          rw [hDm5c]
          rw [hRo] at hMem5
          fperm)
    rw [hVFeVal, fe12Val_N] at hA0_6
    have hCal6 := (p384CalleeOfRf_eq_of_abi (hAbi5c.trans hAbi6)).trans hCal5
    have hBrGe := p384Step_bne_at 0x600901bc#32 2 .a0 .x0 42 hPc6
    have hX0_6 : st6.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_6, hX0_6] at hBrGe
    by_cases hGeN : n384 ≤ vNat
    · simp only [hGeN, show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBrGe ⊢
      rw [show 0x600901bc#32 + (42 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by decide] at hBrGe
      obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_der_int_err (stE := st6) (valsE := vals4)
          (frame := (P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal6
          (by
            rw [hArr4, hRo]
            dsimp only [spB, tailF] at hMem6 ⊢
            fperm)
      exact ⟨_, stF, wsSp',
        ((((hC4.trans hIz).trans hBrIz).trans (hC5.trans hGe)).trans hBrGe).trans hE,
        hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hGeN, show (0#32 != 0#32) = false by decide, Bool.false_eq_true,
        ↓reduceIte] at hBrGe ⊢
      rw [show 0x600901bc#32 + BitVec.ofNat 32 2 = 0x600901be#32 by decide] at hBrGe
      obtain ⟨_, stF, wsSp', hOk, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_der_int_ok_write (st6 := ⟨st6.data, p384Pc64 0x600901be#32⟩) (vFe := vFe)
          (bufBs := bufBs) (wsCal1 := wsCal1)
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 rfl hCal6
          (by
            rw [hRo]
            dsimp only [spB, tailF] at hMem6 ⊢
            fperm)
      exact ⟨_, stF, wsSp',
        ((((hC4.trans hIz).trans hBrIz).trans (hC5.trans hGe)).trans hBrGe).trans hOk,
        hPcF, hRaF, hAbiF, hMemF⟩

private theorem parse_der_int_copy_check {st0 stC : MachineState 32}
    {ra sp pOut pIn restPtr restLen : BitVec 32}
    {inLen valOff valLen : Nat} {oldV : Fe12} {oldPtr oldLen : BitVec 32}
    {bs : Nat → UInt8} {wsCal wPad0 wSv : Nat → BitVec 32} {valsC : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 56 ≤ 2 ^ 32)
    (hInWrap : pIn.toNat + inLen < 2 ^ 32) (hValBnd : valOff +
      valLen ≤ inLen) (hVal49 : valLen ≤ 49)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s0) (hSv6 : wSv 6 = ra)
    (hPcC : stC.pc = p384Pc64 0x60090164#32)
    (hCalC : p384CalleeOfRf stC.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 128#32, s0 := pOut, s1 := pIn, s2 := restPtr, s3 := restLen,
        s4 := BitVec.ofNat 32 valLen, s5 := pIn + BitVec.ofNat 32 valOff })
    (hMemC : stC.data.dmem =⋆ stackSep (sp - 128#32) 4 wsCal ⋆
      ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 128#32) + 4#32) 2 valsC ⋆
      ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆
      (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆
      ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))))))) :
    let v := beBytesVal ((List.range valLen).map (fun i => bs (valOff + i)))
    ∃ n stF wsSp', P384SafeSteps n stC stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      if valLen > 48 ∨ v = 0 ∨ n384 ≤ v then
        ∃ vOut lenOut, stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut vOut ⋆
          ((P384Region.word (pOut + 48#32) 1 (fun _ => 0#32)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => lenOut)).asSep ⋆
          ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))
      else
        stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut (fe12OfNat v) ⋆
          ((P384Region.word (pOut + 48#32) 1 (fun _ => restPtr)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => restLen)).asSep ⋆
          ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  dsimp only
  let spB : BitVec 32 := sp - 128#32
  have hSpBToNat : spB.toNat = sp.toNat - 128 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 128 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hBufWrap : (spB + 4#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hVAl : (spB + 52#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hVWrap : (spB + 52#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  -- `0x6009_0164: li a0, 48; bltu a0, s4, +126`
  obtain ⟨_, st0a, hP0a, hPc0a, hR0a, hOut0a, hDm0a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x60090164#32, 4, .ADDI .a0 .x0 (.int64 48))])
      (by decide +kernel) hPcC (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (0#32 + 48#32, p384CalleeOfRf stC.data.regs) rfl
  have hCal0a := (callee_eq_sym (fun _ _ => rfl) hR0a (congrArg Prod.snd hOut0a)).trans hCalC
  have hA0_0a : st0a.data.regs.get .a0 = 48#32 := by
    simpa using (hR0a .a0).trans (congrArg Prod.fst hOut0a)
  have hBr48 := p384Step_bltu_at 0x60090168#32 4 .a0 .s4 126 hPc0a
  rw [hA0_0a, show st0a.data.regs.get .s4 = BitVec.ofNat 32 valLen from
    congrArg P384Callee.s4 hCal0a,
    show (48#32 : BitVec 32).ult (BitVec.ofNat 32 valLen) = decide (valLen > 48) by
      have hV : (BitVec.ofNat 32 valLen).toNat = valLen := by rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.ult, hV]
      rfl] at hBr48
  by_cases hGt48 : valLen > 48
  · simp only [hGt48, true_or, ↓reduceIte] at hBr48 ⊢
    rw [show 0x60090168#32 + (126 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by decide] at hBr48
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_int_err (stE := st0a) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
        (P384RodataSep ⋆ frame))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal0a
        (by
          rw [hDm0a]
          exact hMemC)
    exact ⟨_, stF, wsSp', (hP0a.trans hBr48).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hGt48, false_or] at hBr48 ⊢
    rw [show 0x60090168#32 + BitVec.ofNat 32 4 = 0x6009016c#32 by decide] at hBr48
    have hValLe48 : valLen ≤ 48 := by omega
    -- `memset(spB + 4, 0, 48)` (also sets `s1 = spB + 4`)
    let c1Raw : P384Callee := { p384CalleeOfRf st0a.data.regs with s1 := st0a.data.regs.X2 + 4#32 }
    obtain ⟨_, st1a, hP1a, hPc1a, hR1a, hOut1a, hDm1a⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x6009016c#32, 2, .ADDI .a0 .sp (.int64 4)),
        (0x6009016e#32, 4, .ADDI .a2 .x0 (.int64 48)), (0x60090172#32, 2, .ADDI .a1 .x0 (.int64 0)),
        (0x60090174#32, 2, .ADDI .s1 .sp (.int64 4))]) (by decide +kernel)
        (st0 := ⟨st0a.data, p384Pc64 0x6009016c#32⟩) rfl
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (st0a.data.regs.X2 + 4#32, 0#32 + 0#32, 0#32 + 48#32, c1Raw) rfl
    obtain ⟨st1c, hCallMs, hPc1c, hRa1c, hR1c,
        hDm1c⟩ := p384Step_call_at 0x60090176#32 PC_MEMSET 1 (-254) hPc1a
    have hSp0a : st0a.data.regs.X2 = spB := congrArg P384Callee.sp hCal0a
    have hCal1c : p384CalleeOfRf st1c.data.regs =
        { p384CalleeOfRf st0.data.regs with
          sp := spB, s0 := pOut, s1 := spB + 4#32, s2 := restPtr, s3 := restLen,
          s4 := BitVec.ofNat 32 valLen, s5 := pIn + BitVec.ofNat 32 valOff } := by
      rw [callee_eq_sym (p384AbiPreserved_of_ne_ra hR1c) hR1a (congrArg (fun q => q.2.2.2) hOut1a)]
      dsimp only [c1Raw]
      rw [hCal0a, hSp0a]
    have hArr2 : fe12Arr (spB + 4#32) 2 valsC =
        (P384Region.byte (spB + 4#32) 48 (wordsToBytes (fe12Words (valsC 0)))).asSep ⋆
        (fe12Sep (spB + 52#32) (valsC 1) ⋆ (P384Region.word 0#32 0 (fun _ => 0#32)).asSep) := by
      unfold fe12Arr
      rw [show (spB + 4#32) + 48#32 = spB + 52#32 from (BitVec.add_assoc ..).trans rfl,
        fe12Sep_eq_bytes]
      rfl
    let restOut : Mem 32 → Prop :=
      stackSep spB 4 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
        ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
      ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆ (fe12Sep pOut oldV ⋆
      ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆ frame)))))))
    obtain ⟨_, st2, hMs, hPc2, _, _, hAbi2, hMem2⟩ :=
      memset_spec (n := 48) (bs0 := wordsToBytes (fe12Words (valsC 0)))
        (frame := fe12Sep (spB + 52#32) (valsC 1) ⋆ ((P384Region.byte pIn inLen bs).asSep ⋆
          restOut))
        hPc1c hRa1c (by decide)
        (by simpa [hSp0a] using
          ((hR1c .a0 (by decide)).trans ((hR1a .a0).trans (congrArg Prod.fst hOut1a))))
        (by simpa using ((hR1c .a1 (by decide)).trans ((hR1a .a1).trans (congrArg (fun q =>
          q.2.1) hOut1a))))
        (by simpa using ((hR1c .a2 (by decide)).trans ((hR1a .a2).trans (congrArg (fun q =>
          q.2.2.1) hOut1a))))
        (by decide) hBufWrap
        (by
          rw [hDm1c, hDm1a, hDm0a]
          dsimp only [spB] at hMemC ⊢
          rw [hArr2] at hMemC
          dsimp only [restOut]
          fperm)
    have hCal2 := (p384CalleeOfRf_eq_of_abi hAbi2).trans hCal1c
    -- `memcpy((spB + 4) - valLen + 48, pIn + valOff, valLen)`
    obtain ⟨st2c, hC2, hPc2c, hRa2c, hA0_2, hA1_2, hA2_2, hAbi2c, hDm2c⟩ :=
      p384Pure_then_call3 (tr := [(0x6009017e#32, 4, .SUB .a0 .s1 .s4),
        (0x60090182#32, 4, .ADDI .a0 .a0 (.int64 48)), (0x60090186#32, 2, .ADD .a1 .x0 .s5),
        (0x60090188#32, 2, .ADD .a2 .x0 .s4)]) (by decide +kernel) hPc2
        (pcCall := 0x6009018a#32) (target := PC_MEMCPY) (hi := 1) (lo := -296)
        (vA0 := (st2.data.regs.X9 - st2.data.regs.X20) + 48#32)
        (vA1 := 0#32 + st2.data.regs.X21) (vA2 := 0#32 + st2.data.regs.X20) rfl
    have hS1_2 : st2.data.regs.X9 = spB + 4#32 := congrArg P384Callee.s1 hCal2
    have hS4_2 : st2.data.regs.X20 = BitVec.ofNat 32 valLen := congrArg P384Callee.s4 hCal2
    have hS5_2 : st2.data.regs.X21 = pIn + BitVec.ofNat 32 valOff := congrArg P384Callee.s5 hCal2
    have hBufSplit := byteRegion_split (spB + 4#32) 48 (48 - valLen) (fun _ =>
        (0 : UInt8)) (by omega) hBufWrap
    rw [show 48 - (48 - valLen) = valLen by omega] at hBufSplit
    have hInSplit := byteRegion_split3 pIn inLen valOff valLen bs hValBnd hInWrap
    obtain ⟨_, st3, hCp, hPc3, _, _, hAbi3, hMem3⟩ :=
      memcpy_spec (dst := (spB + 4#32) + BitVec.ofNat 32 (48 - valLen))
        (n := valLen) (bsDst := fun _ => (0 : UInt8)) (bsSrc := fun i => bs (valOff + i))
        (frame := (P384Region.byte (spB + 4#32) (48 - valLen) (fun _ => (0 : UInt8))).asSep ⋆
          ((P384Region.byte pIn valOff bs).asSep ⋆
          ((P384Region.byte (pIn + BitVec.ofNat 32 (valOff + valLen)) (inLen - (valOff + valLen))
            (fun i => bs (valOff + valLen + i))).asSep ⋆ (fe12Sep (spB + 52#32) (valsC 1) ⋆
              restOut))))
        hPc2c hRa2c (by decide) (by
            rw [hA0_2, hS1_2, hS4_2]
            exact bv32_pad_addr (spB + 4#32) hValLe48)
        (by simpa [hS5_2] using hA1_2) (by simpa [hS4_2] using hA2_2) (by omega)
        (by
          have hK : (BitVec.ofNat 32 (48 - valLen)).toNat = 48 - valLen := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hB : (spB + 4#32).toNat = spB.toNat + 4 := bv32_add_toNat_of_le (by omega)
          rw [BitVec.toNat_add, hK, hB, Nat.mod_eq_of_lt (by omega)]
          omega)
        (by
          have hO : (BitVec.ofNat 32 valOff).toNat = valOff := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
          omega)
        (by
            rw [hDm2c]
            rw [show UInt8.ofBitVec ((0#32 : BitVec 32).setWidth 8) = (0 : UInt8) from rfl,
              hBufSplit, hInSplit] at hMem2
            fperm)
    let bufBs : Nat → UInt8 := fun i => if i < 48 - valLen then 0 else bs (valOff + (i - (48 -
        valLen)))
    have hBufMerge : (P384Region.byte (spB + 4#32) 48 bufBs).asSep =
        (P384Region.byte (spB + 4#32) (48 - valLen) (fun _ => (0 : UInt8))).asSep ⋆
        (P384Region.byte ((spB + 4#32) + BitVec.ofNat 32 (48 - valLen)) valLen (fun i =>
          bs (valOff + i))).asSep := by
      have hSp := byteRegion_split (spB + 4#32) 48 (48 - valLen) bufBs (by omega) hBufWrap
      rw [show 48 - (48 - valLen) = valLen by omega] at hSp
      rw [hSp]
      rw [byteRegion_congr (base := spB + 4#32) (n := 48 - valLen) (bs2 := fun _ => (0 : UInt8))
            (fun i hi => by simp [bufBs, hi]),
          byteRegion_congr (base := (spB + 4#32) + BitVec.ofNat 32 (48 - valLen)) (n := valLen)
            (bs2 := fun i => bs (valOff + i)) (fun i _ => by
              simp [bufBs, show ¬(48 - valLen + i < 48 - valLen) by omega,
                show 48 - valLen + i - (48 - valLen) = i by omega])]
    have hCal3 := (p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3)).trans hCal2
    -- `fe_from_be_bytes(spB + 52, spB + 4)`
    obtain ⟨st3c, hC3, hPc3c, hRa3c, hA0_3, hA1_3, hAbi3c, hDm3c⟩ :=
      p384Pure_then_call2 (tr := [(0x60090192#32, 2, .ADDI .a0 .sp (.int64 52)),
        (0x60090194#32, 2, .ADDI .a1 .sp (.int64 4))]) (by decide +kernel) hPc3
        (pcCall := 0x60090196#32) (target := PC_FE_FROM_BE_BYTES) (hi := 0) (lo := 334)
        (vA0 := st3.data.regs.X2 + 52#32) (vA1 := st3.data.regs.X2 + 4#32) rfl
    have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
    obtain ⟨_, st4, wsCal1, hBe, hPc4, _, hAbi4, hMem4⟩ :=
      fe_from_be_bytes_spec (old := valsC 1) (bs := bufBs) (wsSp := wsCal)
        (frame := (P384Region.byte pIn inLen bs).asSep ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
          ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
            ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆
          (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆
            frame))))))))
        hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
        (by simpa [hSp3] using hA0_3) (by simpa [hSp3] using hA1_3) hVAl hVWrap hBufWrap
        (by
          rw [hDm3c, hBufMerge, hInSplit]
          dsimp only [restOut] at hMem3
          fperm)
    have hBufValEq : beBytesVal ((List.range 48).map bufBs) =
        beBytesVal ((List.range valLen).map (fun i => bs (valOff + i))) :=
      beBytesVal_pad48 hValLe48 (fun i hi => by simp [bufBs, hi])
        (fun i _ => by simp [bufBs, show ¬(48 - valLen + i < 48 - valLen) by omega])
    rw [hBufValEq] at hMem4
    have hCal4 := (p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4)).trans hCal3
    have hVLtR : beBytesVal ((List.range valLen).map (fun i => bs (valOff + i))) < R384 := by
      have h1 := beBytesVal_lt ((List.range valLen).map (fun i => bs (valOff + i)))
      simp only [List.length_map, List.length_range] at h1
      have h3 : (256 : Nat) ^ 48 = R384 := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        exact congrArg (2 ^ ·) (by decide : 8 * 48 = 384)
      exact Nat.lt_of_lt_of_le h1 (h3 ▸ Nat.pow_le_pow_right (by decide) hValLe48)
    obtain ⟨_, stF, wsSp', hR, hPcF, hRaF, hAbiF, hResF⟩ :=
      parse_der_int_range_ok (st4 := st4) (bufBs := bufBs) (wsCal1 := wsCal1)
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hVLtR hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6
        hPc4 hCal4 (by
            dsimp only [spB] at hMem4 ⊢
            exact hMem4)
    exact ⟨_, stF, wsSp',
      ((((hP0a.trans hBr48).trans ((hP1a.trans hCallMs).trans hMs)).trans (hC2.trans hCp)).trans
        (hC3.trans hBe)).trans hR, hPcF, hRaF, hAbiF, hResF⟩

/-! ## 4. Main Lifting Theorem: `parse_der_int_spec` (`0x6009_0104`, 144 B = 36 words) -/

private theorem parse_der_int_body {st0 st4 : MachineState 32} {ra sp pOut pIn : BitVec 32}
    {inLen : Nat} {oldV : Fe12} {oldPtr oldLen : BitVec 32}
    {bs : Nat → UInt8} {wsSp wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 56 ≤ 2 ^ 32)
    (hInWrap : pIn.toNat + inLen < 2 ^ 32)
    (hTag : bs 0 = 0x02) (hLenRng : 1 ≤ (bs 1).toNat ∧ (bs 1).toNat ≤ 49)
    (hInGe : 2 + (bs 1).toNat ≤ inLen)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s5)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s4)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s3)
    (hSv3 : wSv 3 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv4 : wSv 4 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv5 : wSv 5 = (p384CalleeOfRf st0.data.regs).s0) (hSv6 : wSv 6 = ra)
    (hPc4 : st4.pc = p384Pc64 0x60090140#32)
    (hCal4 : p384CalleeOfRf st4.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 128#32, s0 := pOut, s1 := pIn, s4 := (bs 1).toBitVec.zeroExtend 32 })
    (hA0_4 : st4.data.regs.get .a0 = BitVec.ofNat 32 (2 + (bs 1).toNat))
    (hA2_4 : st4.data.regs.get .a2 = BitVec.ofNat 32 inLen)
    (hMem4 : st4.data.dmem =⋆ stackSep (sp - 128#32) 4 wsSp ⋆
      ((P384Region.word (sp - 128#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 128#32) + 4#32) 2 vals0 ⋆
      ((P384Region.word ((sp - 128#32) + 100#32) 7 wSv).asSep ⋆
      (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆
      ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))))))) :
    ∃ n stF wsSp', P384SafeSteps n st4 stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      match parseDerIntSpec ((List.range inLen).map bs) with
      | none =>
        ∃ vOut lenOut, stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut vOut ⋆
          ((P384Region.word (pOut + 48#32) 1 (fun _ => 0#32)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => lenOut)).asSep ⋆
          ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))
      | some (v, rest) =>
        ∃ k, k ≤ inLen ∧ rest = (List.range (inLen - k)).map (fun i => bs (k + i)) ∧
          stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut (fe12OfNat v) ⋆
            ((P384Region.word (pOut + 48#32) 1 (fun _ => pIn + BitVec.ofNat 32 k)).asSep ⋆
            ((P384Region.word (pOut + 52#32) 1 (fun _ => BitVec.ofNat 32 (inLen - k))).asSep ⋆
            ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  let spB : BitVec 32 := sp - 128#32
  let c0 := p384CalleeOfRf st0.data.regs
  have hLenEqBv : (bs 1).toBitVec.zeroExtend 32 = BitVec.ofNat 32 (bs 1).toNat :=
    BitVec.eq_of_toNat_eq (by rw [u8_zeroExtend_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)])
  let frByte : Mem 32 → Prop :=
    stackSep spB 4 wsSp ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 2 vals0 ⋆
    ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆ (fe12Sep pOut oldV ⋆
    ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
    ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆ frame)))))))
  obtain ⟨_, st5a, hP5a, hPc5a, hR5a, hOut5a, hDm5a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x60090140#32, 4, .LUI .a3 (.int64 393361)),
      (0x60090144#32, 4, .ADDI .a3 .a3 (.int64 244)), (0x60090148#32, 2, .ADD .a1 .x0 .s1)])
      (by decide +kernel) hPc4
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (st4.data.regs.X10, 0#32 + st4.data.regs.X9, st4.data.regs.X12,
        p384CalleeOfRf st4.data.regs) rfl
  obtain ⟨st5c, hCallSl, hPc5c, hRa5c, hR5c, hDm5c⟩ :=
    p384Step_call_at 0x6009014a#32 PC_SLICE_RANGE_FROM_INDEX 1 (-284) hPc5a
  have hCal5c := (callee_eq_sym (p384AbiPreserved_of_ne_ra hR5c) hR5a (congrArg (fun q =>
      q.2.2.2) hOut5a)).trans hCal4
  have hS1_4 : st4.data.regs.X9 = pIn := congrArg P384Callee.s1 hCal4
  obtain ⟨_, st5, hSl, hPc5, _, hA0_5, hA1_5, _, hAbi5, hDm5⟩ :=
    slice_range_from_index_spec hPc5c hRa5c (by decide)
      ((hR5c .a0 (by decide)).trans ((hR5a .a0).trans ((congrArg Prod.fst hOut5a).trans hA0_4)))
      (by simpa [hS1_4] using ((hR5c .a1 (by decide)).trans ((hR5a .a1).trans (congrArg (fun q =>
        q.2.1) hOut5a))))
      ((hR5c .a2 (by decide)).trans ((hR5a .a2).trans ((congrArg (fun q =>
        q.2.2.1) hOut5a).trans hA2_4)))
      (by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega)
  have hCal5 := (p384CalleeOfRf_eq_of_abi hAbi5).trans hCal5c
  let restPtr := pIn + BitVec.ofNat 32 (2 + (bs 1).toNat)
  let restLen := BitVec.ofNat 32 (inLen - (2 + (bs 1).toNat))
  rw [show BitVec.ofNat 32 inLen - BitVec.ofNat 32 (2 + (bs 1).toNat) = restLen by
    apply BitVec.eq_of_toNat_eq
    have hA : (BitVec.ofNat 32 inLen).toNat = inLen := by rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [bv32_sub_toNat (by
        rw [hA]
        omega), hA]
    simp [restLen, Nat.mod_eq_of_lt (by omega : inLen - (2 + (bs 1).toNat) < 2 ^ 32)]] at hA1_5
  let c5bRaw : P384Callee := { p384CalleeOfRf st5.data.regs with s2 := 0#32 + st5.data.regs.X10 }
  obtain ⟨_, st5b, hP5b, hPc5b, hR5b, hOut5b, hDm5b⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x60090152#32, 2, .ADD .s2 .x0 .a0)])
      (by decide +kernel) hPc5 (fun r => ((r.get .a1).eval, p384CalleeOfSym r)) (st5.data.regs.X11,
        c5bRaw) rfl
  have hCal5b : p384CalleeOfRf st5b.data.regs =
      { c0 with
        sp := spB, s0 := pOut, s1 := pIn, s2 := restPtr,
        s4 := (bs 1).toBitVec.zeroExtend 32 } := by
    rw [callee_eq_sym (fun _ _ => rfl) hR5b (congrArg Prod.snd hOut5b)]
    dsimp only [c5bRaw, spB, c0]
    rw [hCal5, show st5.data.regs.X10 = restPtr from hA0_5]
    simp
  have hA1_5b : st5b.data.regs.get .a1 = restLen :=
      (hR5b .a1).trans ((congrArg Prod.fst hOut5b).trans hA1_5)
  obtain ⟨st6, hLd2, hPc6, hA0_6, hR6, hMem6⟩ :=
    p384Step_lb_byte (st0 := st5b) (pc := 0x60090154#32) (base := pIn) (sz := 4) (n := inLen)
      (rd := .a0) (breg := .s1) (imm := 2) (bs := bs) (frame := frByte)
      (by decide) (by decide) (by decide +kernel) (by decide) hPc5b
      (congrArg P384Callee.s1 hCal5b) (by omega) (by
          simp
          omega)
      (by
        rw [hDm5b, hDm5, hDm5c, hDm5a]
        dsimp only [frByte, spB]
        fperm)
  have hCal6 := (callee_eq_of_ne rfl hR6).trans hCal5b
  have hA1_6 : st6.data.regs.get .a1 = restLen := (hR6 .a1 (by decide)).trans hA1_5b
  have hBrNeg := p384Step_blt_at 0x60090158#32 4 .a0 .x0 142 (by simpa using hPc6)
  have hX0_6 : st6.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_6, hX0_6, show ((2 : Int64).toBitVec.setWidth 32).toNat = 2 from rfl,
    u8_signExtend_slt_zero] at hBrNeg
  by_cases hB0Neg : (bs 2 &&& 0x80) ≠ 0
  · rw [parseDerIntSpec_b0_neg (by omega) hTag hLenRng.1 hLenRng.2 (by omega) hB0Neg]
    rw [decide_eq_true hB0Neg] at hBrNeg
    simp only [↓reduceIte] at hBrNeg
    rw [show 0x60090158#32 + (142 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by decide] at hBrNeg
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_int_err (stE := st6) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
        (P384RodataSep ⋆ frame))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal6
        (by
          dsimp only [spB, frByte] at hMem6 ⊢
          fperm)
    exact ⟨_, stF, wsSp',
      (((hP5a.trans hCallSl).trans hSl).trans ((hP5b.trans hLd2).trans hBrNeg)).trans hE,
      hPcF, hRaF, hAbiF, hMemF⟩
  · have hB0Msb : (bs 2 &&& 0x80) = 0 := Classical.not_not.mp hB0Neg
    rw [decide_eq_false hB0Neg] at hBrNeg
    simp only [Bool.false_eq_true, ↓reduceIte] at hBrNeg
    rw [show 0x60090158#32 + BitVec.ofNat 32 4 = 0x6009015c#32 by decide] at hBrNeg
    let c7Raw : P384Callee :=
      { p384CalleeOfRf st6.data.regs with
        s3 := 0#32 + st6.data.regs.X11,
        s5 := st6.data.regs.X9 + 2#32 }
    obtain ⟨_, st7, hP7, hPc7, hR7, hOut7, hDm7⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x6009015c#32, 2, .ADD .s3 .x0 .a1),
        (0x6009015e#32, 4, .ADDI .s5 .s1 (.int64 2))]) (by decide +kernel)
        (st0 := ⟨st6.data, p384Pc64 0x6009015c#32⟩) rfl
        (fun r => ((r.get .a0).eval, p384CalleeOfSym r)) (st6.data.regs.X10, c7Raw) rfl
    have hCal7 : p384CalleeOfRf st7.data.regs =
        { c0 with sp := spB, s0 := pOut, s1 := pIn, s2 := restPtr, s3 := restLen,
                  s4 := BitVec.ofNat 32 (bs 1).toNat, s5 := pIn + 2#32 } := by
      rw [callee_eq_sym (fun _ _ => rfl) hR7 (congrArg Prod.snd hOut7)]
      dsimp only [c7Raw]
      rw [hCal6, hLenEqBv, show st6.data.regs.X11 = restLen from hA1_6,
        show st6.data.regs.X9 = pIn from congrArg P384Callee.s1 hCal6]
      simp
    have hA0_7 : st7.data.regs.get .a0 = (bs 2).toBitVec.signExtend 32 := by
      have h6 : st6.data.regs.get .a0 = (bs 2).toBitVec.signExtend 32 := by simpa using hA0_6
      exact ((hR7 .a0).trans (congrArg Prod.fst hOut7)).trans h6
    -- Shared finish for `parse_der_int_copy_check`
    have hCopyFinish : ∀ (valOff valLen : Nat) (stC : MachineState 32) (nPre : Nat),
        P384SafeSteps nPre st4 stC → valOff + valLen ≤ inLen → valLen ≤ 49 →
        stC.pc = p384Pc64 0x60090164#32 →
        p384CalleeOfRf stC.data.regs =
          { c0 with sp := spB, s0 := pOut, s1 := pIn, s2 := restPtr, s3 := restLen,
                    s4 := BitVec.ofNat 32 valLen, s5 := pIn + BitVec.ofNat 32 valOff } →
        (stC.data.dmem =⋆ (P384Region.byte pIn inLen bs).asSep ⋆ frByte) →
        ((bs 2 ≠ 0x00 ∧ valOff = 2 ∧ valLen = (bs 1).toNat) ∨
         (bs 2 = 0x00 ∧ 2 ≤ (bs 1).toNat ∧ (bs 3 &&& 0x80) ≠ 0 ∧ valOff = 3 ∧
           valLen = (bs 1).toNat - 1)) →
        ∃ n stF wsSp', P384SafeSteps n st4 stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
          P384AbiPreserved st0.data.regs stF.data.regs ∧
          match parseDerIntSpec ((List.range inLen).map bs) with
          | none =>
            ∃ vOut lenOut, stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut vOut ⋆
              ((P384Region.word (pOut + 48#32) 1 (fun _ => 0#32)).asSep ⋆
              ((P384Region.word (pOut + 52#32) 1 (fun _ => lenOut)).asSep ⋆
              ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))
          | some (v, rest) =>
            ∃ k, k ≤ inLen ∧ rest = (List.range (inLen - k)).map (fun i => bs (k + i)) ∧
              stF.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut (fe12OfNat v) ⋆
                ((P384Region.word (pOut + 48#32) 1 (fun _ => pIn + BitVec.ofNat 32 k)).asSep ⋆
                ((P384Region.word (pOut + 52#32) 1 (fun _ => BitVec.ofNat 32 (inLen - k))).asSep ⋆
                ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
      intro valOff valLen stC nPre hPre hVB hV49 hPcC hCalC hMemC hStrip
      obtain ⟨_, stF, wsSp', hC, hPcF, hRaF, hAbiF, hResF⟩ :=
        parse_der_int_copy_check (stC := stC) (valOff := valOff) (valLen := valLen)
          (restPtr := restPtr) (restLen := restLen) hSp hSpAl hSpGe hRaAl hOutAl hOutWrap
          (by omega) hVB hV49 hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hPcC hCalC
          (by
            dsimp only [spB, frByte] at hMemC ⊢
            fperm)
      rw [parseDerIntSpec_of_val (valOff := valOff) (valLen := valLen)
        (by omega) hTag hLenRng.1 hLenRng.2 (by omega) hB0Msb hStrip]
      by_cases hGt : valLen > 48
      · simp only [hGt, true_or, ↓reduceIte] at hResF ⊢
        exact ⟨_, stF, wsSp', hPre.trans hC, hPcF, hRaF, hAbiF, hResF⟩
      · simp only [hGt, false_or, ↓reduceIte] at hResF ⊢
        by_cases hRng : beBytesVal ((List.range valLen).map (fun i => bs (valOff + i))) = 0 ∨
            n384 ≤ beBytesVal ((List.range valLen).map (fun i => bs (valOff + i)))
        · simp only [hRng, ↓reduceIte] at hResF ⊢
          exact ⟨_, stF, wsSp', hPre.trans hC, hPcF, hRaF, hAbiF, hResF⟩
        · simp only [hRng, ↓reduceIte] at hResF ⊢
          exact ⟨_, stF, wsSp', hPre.trans hC, hPcF, hRaF, hAbiF, 2 + (bs 1).toNat, by omega, rfl,
            hResF⟩
    have hBrZ0 := p384Step_beq_at 0x60090162#32 2 .a0 .x0 118 hPc7
    have hX0_7 : st7.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_7, hX0_7, u8_signExtend_eq_zero] at hBrZ0
    by_cases hB0Zero : bs 2 = 0x00
    · simp only [hB0Zero, decide_true, ↓reduceIte] at hBrZ0
      rw [show 0x60090162#32 + (118 : Int64).toBitVec.setWidth 32 = 0x600901d8#32 by
        decide] at hBrZ0
      obtain ⟨_, st8, hP8, hPc8, hR8, hOut8, hDm8⟩ :=
        p384Trace_pure_checkpoint (tr := [(0x600901d8#32, 2, .ADDI .a0 .x0 (.int64 1))])
          (by decide +kernel) (st0 := ⟨st7.data, p384Pc64 0x600901d8#32⟩) rfl
          (fun r => ((r.get .a0).eval, p384CalleeOfSym r)) (0#32 + 1#32,
            p384CalleeOfRf st7.data.regs) rfl
      have hCal8 := (callee_eq_sym (fun _ _ => rfl) hR8 (congrArg Prod.snd hOut8)).trans hCal7
      have hA0_8 : st8.data.regs.get .a0 = 1#32 := by
        simpa using (hR8 .a0).trans (congrArg Prod.fst hOut8)
      have hBrLen1 := p384Step_beq_at 0x600901da#32 4 .s4 .a0 12 hPc8
      rw [show st8.data.regs.get .s4 = BitVec.ofNat 32 (bs 1).toNat from
        congrArg P384Callee.s4 hCal8, hA0_8,
        show (BitVec.ofNat 32 (bs 1).toNat == 1#32) = decide ((bs 1).toNat = 1) by
          by_cases h1 : (bs 1).toNat = 1
          · rw [h1]
            decide
          · simp only [h1, decide_false, beq_eq_false_iff_ne]
            intro hEq
            have hN := congrArg BitVec.toNat hEq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hN
            exact h1 hN] at hBrLen1
      by_cases hLen1 : (bs 1).toNat = 1
      · rw [parseDerIntSpec_b0_zero_bad (by omega) hTag hLenRng.1 hLenRng.2 (by omega) hB0Zero
          (Or.inl hLen1)]
        simp only [hLen1, decide_true, ↓reduceIte] at hBrLen1
        rw [show 0x600901da#32 + (12 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by
          decide] at hBrLen1
        obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
          parse_der_int_err (stE := st8) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
            (P384RodataSep ⋆ frame))
            hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal8
            (by
              rw [hDm8, hDm7]
              dsimp only [spB, frByte] at hMem6 ⊢
              fperm)
        exact ⟨_, stF, wsSp',
          ((((hP5a.trans hCallSl).trans hSl).trans ((hP5b.trans hLd2).trans hBrNeg)).trans
            ((hP7.trans hBrZ0).trans (hP8.trans hBrLen1))).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
      · simp only [hLen1, decide_false, Bool.false_eq_true, ↓reduceIte] at hBrLen1
        rw [show 0x600901da#32 + BitVec.ofNat 32 4 = 0x600901de#32 by decide] at hBrLen1
        obtain ⟨st9, hLd3, hPc9, hA0_9, hR9, hMem9⟩ :=
          p384Step_lb_byte (st0 := ⟨st8.data, p384Pc64 0x600901de#32⟩) (pc := 0x600901de#32)
            (base := pIn) (sz := 4) (n := inLen) (rd := .a0) (breg := .s1) (imm := 3) (bs := bs)
            (frame := frByte) (by decide) (by decide) (by decide +kernel) (by decide) rfl
            (congrArg P384Callee.s1 hCal8) (by omega) (by
                simp
                omega) (by
                    rw [hDm8, hDm7]
                    exact hMem6)
        have hCal9 := (callee_eq_of_ne rfl hR9).trans hCal8
        have hBrB1 := p384Step_blt_at 0x600901e2#32 4 .a0 .x0 26 (by simpa using hPc9)
        have hX0_9 : st9.data.regs.get .x0 = 0#32 := rfl
        rw [hA0_9, hX0_9, show ((3 : Int64).toBitVec.setWidth 32).toNat = 3 from rfl,
          u8_signExtend_slt_zero] at hBrB1
        by_cases hB1Msb : (bs 3 &&& 0x80) ≠ 0
        · rw [decide_eq_true hB1Msb] at hBrB1
          simp only [↓reduceIte] at hBrB1
          rw [show 0x600901e2#32 + (26 : Int64).toBitVec.setWidth 32 = 0x600901fc#32 by
            decide] at hBrB1
          obtain ⟨_, st10a, hP10a, hPc10a, hR10a, hOut10a, hDm10a⟩ :=
            p384Trace_pure_checkpoint (tr := [(0x600901fc#32, 4, .LUI .a3 (.int64 393361)),
              (0x60090200#32, 4, .ADDI .a3 .a3 (.int64 260)), (0x60090204#32, 2,
                .ADDI .a0 .x0 (.int64 1)),
              (0x60090206#32, 2, .ADD .a1 .x0 .s5), (0x60090208#32, 2, .ADD .a2 .x0 .s4)])
              (by decide +kernel) (st0 := ⟨st9.data, p384Pc64 0x600901fc#32⟩) rfl
              (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
              (0#32 + 1#32, 0#32 + st9.data.regs.X21, 0#32 + st9.data.regs.X20,
                p384CalleeOfRf st9.data.regs) rfl
          obtain ⟨st10c, hCallSl2, hPc10c, hRa10c, hR10c, hDm10c⟩ :=
            p384Step_call_at 0x6009020a#32 PC_SLICE_RANGE_FROM_INDEX 1 (-476) hPc10a
          have hCal10c := (callee_eq_sym (p384AbiPreserved_of_ne_ra hR10c) hR10a (congrArg (fun q =>
              q.2.2.2) hOut10a)).trans hCal9
          have hS5_9 : st9.data.regs.X21 = pIn + 2#32 := congrArg P384Callee.s5 hCal9
          have hS4_9 : st9.data.regs.X20 = BitVec.ofNat 32 (bs 1).toNat :=
              congrArg P384Callee.s4 hCal9
          obtain ⟨_, st10, hSl2, hPc10, _, hA0_10, hA1_10, _, hAbi10, hDm10⟩ :=
            slice_range_from_index_spec hPc10c hRa10c (by decide)
              (by simpa using
                ((hR10c .a0 (by decide)).trans ((hR10a .a0).trans (congrArg Prod.fst hOut10a))))
              (by simpa [hS5_9] using
                ((hR10c .a1 (by decide)).trans ((hR10a .a1).trans (congrArg (fun q =>
                  q.2.1) hOut10a))))
              (by simpa [hS4_9] using
                ((hR10c .a2 (by decide)).trans ((hR10a .a2).trans (congrArg (fun q =>
                  q.2.2.1) hOut10a))))
              (by have hN : (BitVec.ofNat 32 (bs 1).toNat).toNat = (bs 1).toNat := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  rw [hN]
                  change 1 ≤ (bs 1).toNat
                  omega)
          have hCal10 := (p384CalleeOfRf_eq_of_abi hAbi10).trans hCal10c
          let c11Raw : P384Callee :=
            { p384CalleeOfRf st10.data.regs with
              s5 := 0#32 + st10.data.regs.X10,
              s4 := 0#32 + st10.data.regs.X11 }
          obtain ⟨_, st11a, hP11a, hPc11a, hR11a, hOut11a, hDm11a⟩ :=
            p384Trace_pure_checkpoint (tr := [(0x60090212#32, 2, .ADD .s5 .x0 .a0),
              (0x60090214#32, 2, .ADD .s4 .x0 .a1)]) (by decide +kernel) hPc10
              (fun r => p384CalleeOfSym r) c11Raw rfl
          obtain ⟨st11, hJmpC, hPc11, hR11,
              hDm11⟩ := p384Step_j_at 0x60090216#32 0x60090164#32 2 (-178) hPc11a
          have hCal11 : p384CalleeOfRf st11.data.regs =
              { c0 with sp := spB, s0 := pOut, s1 := pIn, s2 := restPtr, s3 := restLen,
                        s4 := BitVec.ofNat 32 ((bs 1).toNat - 1), s5 := pIn + 3#32 } := by
            rw [hR11, callee_eq_sym (fun _ _ => rfl) hR11a hOut11a]
            dsimp only [c11Raw]
            rw [hCal10, show st10.data.regs.X10 = pIn + 3#32 by
              rw [show st10.data.regs.X10 = _ from hA0_10, BitVec.add_assoc]
              rfl,
              show st10.data.regs.X11 = BitVec.ofNat 32 ((bs 1).toNat - 1) by
                rw [show st10.data.regs.X11 = _ from hA1_10]
                apply BitVec.eq_of_toNat_eq
                have hN : (BitVec.ofNat 32 (bs 1).toNat).toNat = (bs 1).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                rw [bv32_sub_toNat (by
                    rw [hN]
                    change 1 ≤ (bs 1).toNat
                    omega), hN]
                simp [Nat.mod_eq_of_lt (by omega : (bs 1).toNat - 1 < 2 ^ 32)]]
            simp
          exact hCopyFinish 3 ((bs 1).toNat - 1) st11 _
            ((((((hP5a.trans hCallSl).trans hSl).trans ((hP5b.trans hLd2).trans hBrNeg)).trans
              ((hP7.trans hBrZ0).trans (hP8.trans hBrLen1))).trans
              ((hLd3.trans hBrB1).trans ((hP10a.trans hCallSl2).trans hSl2))).trans (hP11a.trans
                hJmpC))
            (by omega) (by omega) hPc11 hCal11 (by
              rw [hDm11, hDm11a, hDm10, hDm10c, hDm10a]
              exact hMem9)
            (Or.inr ⟨hB0Zero, by omega, hB1Msb, rfl, rfl⟩)
        · rw [decide_eq_false hB1Msb] at hBrB1
          simp only [Bool.false_eq_true, ↓reduceIte] at hBrB1
          rw [show 0x600901e2#32 + BitVec.ofNat 32 4 = 0x600901e6#32 by decide] at hBrB1
          rw [parseDerIntSpec_b0_zero_bad (by omega) hTag hLenRng.1 hLenRng.2 (by omega)
            hB0Zero (Or.inr ⟨by omega, Classical.not_not.mp hB1Msb⟩)]
          obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
            parse_der_int_err (stE := st9) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
              (P384RodataSep ⋆ frame))
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal9
              (by
                dsimp only [spB, frByte] at hMem9 ⊢
                fperm)
          exact ⟨_, stF, wsSp',
            ((((hP5a.trans hCallSl).trans hSl).trans ((hP5b.trans hLd2).trans hBrNeg)).trans
              ((hP7.trans hBrZ0).trans (hP8.trans hBrLen1))).trans ((hLd3.trans hBrB1).trans hE),
            hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hB0Zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hBrZ0
      rw [show 0x60090162#32 + BitVec.ofNat 32 2 = 0x60090164#32 by decide] at hBrZ0
      exact hCopyFinish 2 (bs 1).toNat ⟨st7.data, p384Pc64 0x60090164#32⟩ _
        ((((hP5a.trans hCallSl).trans hSl).trans ((hP5b.trans hLd2).trans hBrNeg)).trans (hP7.trans
          hBrZ0))
        (by omega) hLenRng.2 rfl hCal7 (by
          rw [hDm7]
          exact hMem6) (Or.inl ⟨hB0Zero, rfl, rfl⟩)

/-- Exact RV32IMAC lifting of `parse_der_int(out, input_ptr, input_len)` (`0x6009_0104`,
144 B = 36 words stack) matching `parseDerIntSpec` across all valid and invalid inputs! -/
theorem parse_der_int_spec {st0 : MachineState 32} {ra sp pOut pIn : BitVec 32}
    {inLen : Nat} {oldV : Fe12} {oldPtr oldLen : BitVec 32}
    {bs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_PARSE_DER_INT)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 144 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pIn)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 inLen)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 56 ≤ 2 ^ 32)
    (hInNz : 0 < pIn.toNat) (hInWrap : pIn.toNat + inLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 36 wsSp ⋆
      (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
      ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆
      ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧ st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      match parseDerIntSpec ((List.range inLen).map bs) with
      | none =>
        ∃ vOut lenOut, st1.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut vOut ⋆
          ((P384Region.word (pOut + 48#32) 1 (fun _ => 0#32)).asSep ⋆
          ((P384Region.word (pOut + 52#32) 1 (fun _ => lenOut)).asSep ⋆
          ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))
      | some (v, rest) =>
        ∃ k, k ≤ inLen ∧ rest = (List.range (inLen - k)).map (fun i => bs (k + i)) ∧
          st1.data.dmem =⋆ stackSep sp 36 wsSp' ⋆ (fe12Sep pOut (fe12OfNat v) ⋆
            ((P384Region.word (pOut + 48#32) 1 (fun _ => pIn + BitVec.ofNat 32 k)).asSep ⋆
            ((P384Region.word (pOut + 52#32) 1 (fun _ => BitVec.ofNat 32 (inLen - k))).asSep ⋆
            ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  let spB : BitVec 32 := sp - 128#32
  have hSpB : spB + 128#32 = sp := BitVec.sub_add_cancel sp 128#32
  have hSpBToNat : spB.toNat = sp.toNat - 128 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 128 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd28 : (spB + 100#32) + 28#32 = sp := by
    rw [BitVec.add_assoc]
    exact hSpB
  have hSvSub100 : (spB + 100#32) + (-100#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 4 1 2 7 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (4 + (1 + 12 * 2 + 7)) = 36 from rfl,
    show BitVec.ofNat 32 (4 * (1 + 12 * 2 + 7)) = 128#32 from rfl,
    show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
      show BitVec.ofNat 32 (4 * (1 + 12 * 2)) = 100#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (4 + 1 + 12 * j + i))
  let wPad0 : Nat → BitVec 32 := fun i => wsSp (4 + i)
  let frPro : Mem 32 → Prop :=
    stackSep spB 4 wsSp ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 2 vals0 ⋆
    (fe12Sep pOut oldV ⋆ ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
    ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆
    ((P384Region.byte pIn inLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
  let m0 : P384Mem :=
      { P384Mem.empty with
        r0 := .word (spB + 100#32) 7 (fun i =>
        wsSp (4 + 1 + 12 * 2 + i)) }
  let cr0 := ((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB +
      100#32) 28#32)).set .ra (.val ra)
  have hM0 : (⟨PC_PARSE_DER_INT, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      .sp (.ptr 0 (spB + 100#32) 28#32) rfl (by
          rw [hSp]
          exact hSvAdd28.symm)) .ra (.val ra) trivial hRa,
      p384Mem1_matches (bv32_word_valid_of_off (off := 25) (n := 7) (m := 32) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frPro, vals0, wPad0, spB]
          fperm)⟩
  let spM100 : BitVec 32 := (spB + 100#32) + (-100#32 : BitVec 32)
  obtain ⟨_, wSv, st0b, hP0b, hPc0b, hAg0b, hMem0b, hOut0b⟩ :=
    p384Trace_mem1_checkpoint chk_diPro1 hM0
      (fun r w => (w 0, w 1, w 2, w 3, w 4, w 5, w 6, (r.get .a0).eval, (r.get .a1).eval,
        (r.get .a2).eval, p384CalleeOfSym r))
      (c0.s5, c0.s4, c0.s3, c0.s2, c0.s1, c0.s0, ra,
        st0.data.regs.X10, st0.data.regs.X11, st0.data.regs.X12, { c0 with sp := spM100 }) rfl
  have hSv0 : wSv 0 = c0.s5 := congrArg Prod.fst hOut0b
  have hSv1 : wSv 1 = c0.s4 := congrArg (fun q => q.2.1) hOut0b
  have hSv2 : wSv 2 = c0.s3 := congrArg (fun q => q.2.2.1) hOut0b
  have hSv3 : wSv 3 = c0.s2 := congrArg (fun q => q.2.2.2.1) hOut0b
  have hSv4 : wSv 4 = c0.s1 := congrArg (fun q => q.2.2.2.2.1) hOut0b
  have hSv5 : wSv 5 = c0.s0 := congrArg (fun q => q.2.2.2.2.2.1) hOut0b
  have hSv6 : wSv 6 = ra := congrArg (fun q => q.2.2.2.2.2.2.1) hOut0b
  have hA0_0b : st0b.data.regs.X10 = pOut := (hAg0b .a0).1.trans ((congrArg (fun q =>
      q.2.2.2.2.2.2.2.1) hOut0b).trans hA0)
  have hA1_0b : st0b.data.regs.X11 = pIn := (hAg0b .a1).1.trans ((congrArg (fun q =>
      q.2.2.2.2.2.2.2.2.1) hOut0b).trans hA1)
  have hA2_0b : st0b.data.regs.X12 = BitVec.ofNat 32 inLen :=
    (hAg0b .a2).1.trans ((congrArg (fun q => q.2.2.2.2.2.2.2.2.2.1) hOut0b).trans hA2)
  have hCal0b : p384CalleeOfRf st0b.data.regs = { c0 with sp := spB } := by
    rw [p384CalleeOfRf_eq_of_agree hAg0b,
      show p384CalleeOfSym _ = { c0 with sp := spM100 } from congrArg (fun q =>
        q.2.2.2.2.2.2.2.2.2.2) hOut0b]
    dsimp only [spM100]
    rw [hSvSub100]
  let c1Raw : P384Callee :=
    { p384CalleeOfRf st0b.data.regs with
      s0 := 0#32 + st0b.data.regs.X10,
      s1 := 0#32 + st0b.data.regs.X11 }
  obtain ⟨_, st1, hP1b, hPc1, hR1, hOut1, hDm1⟩ :=
    p384Trace_pure_checkpoint chk_diPro2 hPc0b
      (fun r => ((r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r)) (0#32 + 1#32,
        st0b.data.regs.X12, c1Raw) rfl
  have hP1 := hP0b.trans hP1b
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pOut, s1 := pIn } := by
    rw [callee_eq_sym (fun _ _ => rfl) hR1 (congrArg (fun q => q.2.2) hOut1)]
    dsimp only [c1Raw]
    rw [hCal0b, hA0_0b, hA1_0b]
    simp
  have hA1_1 : st1.data.regs.get .a1 = 1#32 := by
    simpa using (hR1 .a1).trans (congrArg Prod.fst hOut1)
  have hA2_1 : st1.data.regs.get .a2 = BitVec.ofNat 32 inLen := (hR1 .a2).trans ((congrArg (fun q =>
      q.2.1) hOut1).trans hA2_0b)
  let frByte : Mem 32 → Prop :=
    stackSep spB 4 wsSp ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 2 vals0 ⋆
    ((P384Region.word (spB + 100#32) 7 wSv).asSep ⋆ (fe12Sep pOut oldV ⋆
    ((P384Region.word (pOut + 48#32) 1 (fun _ => oldPtr)).asSep ⋆
    ((P384Region.word (pOut + 52#32) 1 (fun _ => oldLen)).asSep ⋆ (P384RodataSep ⋆ frame)))))))
  have hMem1 : st1.data.dmem =⋆ (P384Region.byte pIn inLen bs).asSep ⋆ frByte := by
    rw [hDm1]
    dsimp only [frPro, frByte] at hMem0b ⊢
    fperm
  -- Check 1: `inLen < 2`
  have hBr2 := p384Step_bgeu_at 0x6009011a#32 4 .a1 .a2 204 hPc1
  rw [hA1_1, hA2_1, show (!((1#32 : BitVec 32).ult (BitVec.ofNat 32 inLen))) = decide (inLen < 2) by
    have hN : (BitVec.ofNat 32 inLen).toNat = inLen := by rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.ult, hN]
    by_cases h : inLen < 2
    · simp only [h, decide_true, Bool.not_eq_true', decide_eq_false_iff_not]
      change ¬(1 < inLen)
      omega
    · simp only [h, decide_false, Bool.not_eq_false', decide_eq_true_eq]
      change 1 < inLen
      omega] at hBr2
  by_cases hLt2 : inLen < 2
  · rw [parseDerIntSpec_none_of_lt2 hLt2]
    simp only [hLt2, decide_true, ↓reduceIte] at hBr2
    rw [show 0x6009011a#32 + (204 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by decide] at hBr2
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_int_err (stE := st1) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
        (P384RodataSep ⋆ frame))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal1
        (by
          dsimp only [spB, frByte] at hMem1 ⊢
          fperm)
    exact ⟨_, stF, wsSp', (hP1.trans hBr2).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hLt2, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr2
    rw [show 0x6009011a#32 + BitVec.ofNat 32 4 = 0x6009011e#32 by decide] at hBr2
    -- Check 2: `bs 0 == 0x02`
    obtain ⟨st2a, hLd0, hPc2a, hA0_2a, hR2a, hMem2a⟩ :=
      p384Step_lbu_byte (st0 := ⟨st1.data, p384Pc64 0x6009011e#32⟩) (pc := 0x6009011e#32)
        (base := pIn) (sz := 4) (n := inLen) (rd := .a0) (breg := .s1) (imm := 0) (bs := bs)
        (frame := frByte) (by decide) (by decide) (by decide +kernel) (by decide) rfl
        (congrArg P384Callee.s1 hCal1) (by omega) (by
            simp
            omega) hMem1
    obtain ⟨_, st2, hP2b, hPc2, hR2, hOut2, hDm2⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x60090122#32, 2, .ADDI .a1 .x0 (.int64 2))])
        (by decide +kernel) (by simpa using hPc2a)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (st2a.data.regs.X10, 0#32 + 2#32, st2a.data.regs.X12, p384CalleeOfRf st2a.data.regs) rfl
    have hCal2 := (callee_eq_sym (fun _ _ => rfl) hR2 (congrArg (fun q => q.2.2.2) hOut2)).trans
      ((callee_eq_of_ne rfl hR2a).trans hCal1)
    have hA0_2 : st2.data.regs.get .a0 = (bs 0).toBitVec.zeroExtend 32 := by
      have h2a : st2a.data.regs.get .a0 = (bs 0).toBitVec.zeroExtend 32 := by simpa using hA0_2a
      exact ((hR2 .a0).trans (congrArg Prod.fst hOut2)).trans h2a
    have hA1_2 : st2.data.regs.get .a1 = 2#32 := by simpa using (hR2 .a1).trans (congrArg (fun q =>
        q.2.1) hOut2)
    have hA2_2 : st2.data.regs.get .a2 = BitVec.ofNat 32 inLen :=
      ((hR2 .a2).trans (congrArg (fun q =>
        q.2.2.1) hOut2)).trans ((hR2a .a2 (by decide)).trans hA2_1)
    have hBrTag := p384Step_bne_at 0x60090124#32 4 .a0 .a1 194 hPc2
    rw [hA0_2, hA1_2, show ((bs 0).toBitVec.zeroExtend 32 != 2#32) = decide (bs 0 ≠ 0x02) by
      by_cases hT : bs 0 = 0x02
      · rw [hT]
        decide
      · simp only [hT, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro hEq
        have hN := congrArg BitVec.toNat hEq
        rw [u8_zeroExtend_toNat] at hN
        exact hT (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hN))] at hBrTag
    by_cases hTag : bs 0 = 0x02
    · simp only [hTag, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hBrTag
      rw [show 0x60090124#32 + BitVec.ofNat 32 4 = 0x60090128#32 by decide] at hBrTag
      -- Check 3: `len = (bs 1).toNat` in `1..49`
      obtain ⟨st3a, hLd1, hPc3a, hS4_3a, hR3a, hMem3a⟩ :=
        p384Step_lbu_byte (st0 := ⟨st2.data, p384Pc64 0x60090128#32⟩) (pc := 0x60090128#32)
          (base := pIn) (sz := 4) (n := inLen) (rd := .s4) (breg := .s1) (imm := 1) (bs := bs)
          (frame := frByte) (by decide) (by decide) (by decide +kernel) (by decide) rfl
          (congrArg P384Callee.s1 hCal2) (by omega) (by
              simp
              omega) (by
                  rw [hDm2]
                  exact hMem2a)
      obtain ⟨_, st3, hP3b, hPc3, hR3, hOut3, hDm3⟩ :=
        p384Trace_pure_checkpoint (tr := [(0x6009012c#32, 4, .ADDI .a0 .s4 (.int64 (-50))),
          (0x60090130#32, 4, .ADDI .a1 .x0 (.int64 (-50)))]) (by decide +kernel) (by simpa using
            hPc3a)
          (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
          (st3a.data.regs.X20 + (-50 : Int64).toBitVec.setWidth 32,
            0#32 + (-50 : Int64).toBitVec.setWidth 32, st3a.data.regs.X12,
              p384CalleeOfRf st3a.data.regs) rfl
      have hS4_3a' : st3a.data.regs.get .s4 = (bs 1).toBitVec.zeroExtend 32 := by simpa using hS4_3a
      have hCal3 : p384CalleeOfRf st3.data.regs =
          { c0 with sp := spB, s0 := pOut, s1 := pIn, s4 := (bs 1).toBitVec.zeroExtend 32 } := by
        rw [callee_eq_sym (fun _ _ => rfl) hR3 (congrArg (fun q => q.2.2.2) hOut3),
          callee_upd_s4 hS4_3a' hR3a, hCal2]
      have hA0_3 : st3.data.regs.get .a0 = (bs 1).toBitVec.zeroExtend 32 +
          (-50 : Int64).toBitVec.setWidth 32 :=
        ((hR3 .a0).trans (congrArg Prod.fst hOut3)).trans (congrArg (· + _) hS4_3a')
      have hA1_3 : st3.data.regs.get .a1 = (-50 : Int64).toBitVec.setWidth 32 := by
        simpa using (hR3 .a1).trans (congrArg (fun q => q.2.1) hOut3)
      have hA2_3 : st3.data.regs.get .a2 = BitVec.ofNat 32 inLen :=
        ((hR3 .a2).trans (congrArg (fun q =>
          q.2.2.1) hOut3)).trans ((hR3a .a2 (by decide)).trans hA2_2)
      have hBrLen := p384Step_bgeu_at 0x60090134#32 4 .a1 .a0 178 hPc3
      rw [hA1_3, hA0_3, u8_der_len_check] at hBrLen
      by_cases hLenRng : 1 ≤ (bs 1).toNat ∧ (bs 1).toNat ≤ 49
      · simp only [hLenRng, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hBrLen
        rw [show 0x60090134#32 + BitVec.ofNat 32 4 = 0x60090138#32 by decide] at hBrLen
        -- Check 4: `inLen < 2 + len`
        obtain ⟨_, st4, hP4, hPc4, hR4, hOut4, hDm4⟩ :=
          p384Trace_pure_checkpoint (tr := [(0x60090138#32, 4, .ADDI .a0 .s4 (.int64 2))])
            (by decide +kernel) (st0 := ⟨st3.data, p384Pc64 0x60090138#32⟩) rfl
            (fun r => ((r.get .a0).eval, (r.get .a2).eval, p384CalleeOfSym r))
            (st3.data.regs.X20 + 2#32, st3.data.regs.X12, p384CalleeOfRf st3.data.regs) rfl
        have hCal4 := (callee_eq_sym (fun _ _ => rfl) hR4 (congrArg (fun q =>
            q.2.2) hOut4)).trans hCal3
        have hLenEqBv : (bs 1).toBitVec.zeroExtend 32 = BitVec.ofNat 32 (bs 1).toNat :=
          BitVec.eq_of_toNat_eq (by rw [u8_zeroExtend_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)])
        have hA0_4 : st4.data.regs.get .a0 = BitVec.ofNat 32 (2 + (bs 1).toNat) := by
          have h1 := ((hR4 .a0).trans (congrArg Prod.fst hOut4)).trans
            (congrArg (· + 2#32) ((congrArg P384Callee.s4 hCal3).trans hLenEqBv))
          rw [h1]
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : (bs 1).toNat < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 2 + (bs 1).toNat < 2 ^ 32), Nat.add_comm]
        have hA2_4 : st4.data.regs.get .a2 = BitVec.ofNat 32 inLen :=
          (hR4 .a2).trans ((congrArg (fun q => q.2.1) hOut4).trans hA2_3)
        have hBrBnd := p384Step_bltu_at 0x6009013c#32 4 .a2 .a0 170 hPc4
        rw [hA2_4, hA0_4, show (BitVec.ofNat 32 inLen).ult (BitVec.ofNat 32 (2 + (bs 1).toNat)) =
            decide (inLen < 2 + (bs 1).toNat) by
          rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]] at hBrBnd
        by_cases hInBnd : inLen < 2 + (bs 1).toNat
        · rw [parseDerIntSpec_header_bad (by omega) (Or.inr (Or.inr (Or.inr (by omega))))]
          simp only [hInBnd, decide_true, ↓reduceIte] at hBrBnd
          rw [show 0x6009013c#32 + (170 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by
            decide] at hBrBnd
          obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
            parse_der_int_err (stE := st4) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
              (P384RodataSep ⋆ frame))
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal4
              (by
                rw [hDm4, hDm3]
                dsimp only [spB, frByte] at hMem3a ⊢
                fperm)
          exact ⟨_, stF, wsSp',
            (((((((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans
              (hLd1.trans hP3b)).trans hBrLen).trans hP4).trans hBrBnd).trans hE, hPcF, hRaF, hAbiF,
                hMemF⟩
        · simp only [hInBnd, decide_false, Bool.false_eq_true, ↓reduceIte] at hBrBnd
          rw [show 0x6009013c#32 + BitVec.ofNat 32 4 = 0x60090140#32 by decide] at hBrBnd
          obtain ⟨_, stF, wsSp', hB, hPcF, hRaF, hAbiF, hResF⟩ :=
            parse_der_int_body (st0 := st0) (st4 := ⟨st4.data, p384Pc64 0x60090140#32⟩)
              (ra := ra) (sp := sp) (pOut := pOut) (pIn := pIn) (inLen := inLen)
              (oldV := oldV) (oldPtr := oldPtr) (oldLen := oldLen) (bs := bs)
              (wsSp := wsSp) (wPad0 := wPad0) (wSv := wSv) (vals0 := vals0) (frame := frame)
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hInWrap hTag hLenRng (by omega)
              hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 rfl hCal4 hA0_4 hA2_4
              (by
                rw [hDm4, hDm3]
                dsimp only [spB, frByte] at hMem3a ⊢
                fperm)
          exact ⟨_, stF, wsSp',
            (((((((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans
              (hLd1.trans hP3b)).trans hBrLen).trans hP4).trans hBrBnd).trans hB, hPcF, hRaF, hAbiF,
                hResF⟩
      · rw [parseDerIntSpec_header_bad (by omega) (Or.inr (by omega))]
        simp only [hLenRng, decide_false, Bool.not_false, ↓reduceIte] at hBrLen
        rw [show 0x60090134#32 + (178 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by
          decide] at hBrLen
        obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
          parse_der_int_err (stE := st3) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
            (P384RodataSep ⋆ frame))
            hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal3
            (by
              rw [hDm3]
              dsimp only [spB, frByte] at hMem3a ⊢
              fperm)
        exact ⟨_, stF, wsSp',
          (((((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans
            (hLd1.trans hP3b)).trans hBrLen).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
    · rw [parseDerIntSpec_header_bad (by omega) (Or.inl hTag)]
      simp only [hTag, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBrTag
      rw [show 0x60090124#32 + (194 : Int64).toBitVec.setWidth 32 = 0x600901e6#32 by
        decide] at hBrTag
      obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_der_int_err (stE := st2) (frame := (P384Region.byte pIn inLen bs).asSep ⋆
          (P384RodataSep ⋆ frame))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hSv4 hSv5 hSv6 hCal2
          (by
            rw [hDm2]
            dsimp only [spB, frByte] at hMem2a ⊢
            fperm)
      exact ⟨_, stF, wsSp', (((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans hE,
        hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
