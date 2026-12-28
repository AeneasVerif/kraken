/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeSub
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure Conditional Negation Subroutine (`fe_cneg_p`)

Exact machine-code proof over `BlockStep` (`CtReach` / `byteStepCT` / `CtProfile.bao1x`)
for `fe_cneg_p` (`0x67c..0x6d0`, 37 steps, 100% pure):
computes `feCnegP (s.eval st) neg` for BOTH stack and `.rodata` (`tbl_2x4`) sources, alias-safe.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

noncomputable def feCnegPBodySpecs : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x8 .x0 .x12⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 4 }⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 4 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 8 }⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 8 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 12 }⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.ADD .x13 .x13 .x12⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 12 }⟩)
  , (2, ⟨.LW .x15 { base := .x11, offset := .int64 16 }⟩)
  , (4, ⟨.SLTU .x14 .x13 .x12⟩)
  , (2, ⟨.XOR .x15 .x15 .x8⟩)
  , (2, ⟨.ADD .x15 .x15 .x14⟩)
  , (2, ⟨.SW .x15 { base := .x10, offset := .int64 16 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 20 }⟩)
  , (4, ⟨.SLTU .x14 .x15 .x14⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.ADD .x13 .x13 .x14⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 20 }⟩)
  , (2, ⟨.LW .x15 { base := .x11, offset := .int64 24 }⟩)
  , (4, ⟨.SLTU .x14 .x13 .x14⟩)
  , (2, ⟨.ADD .x14 .x14 .x12⟩)
  , (2, ⟨.XOR .x15 .x15 .x8⟩)
  , (2, ⟨.ADD .x15 .x15 .x14⟩)
  , (2, ⟨.SW .x15 { base := .x10, offset := .int64 24 }⟩)
  , (4, ⟨.SLTU .x14 .x15 .x14⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 28 }⟩)
  , (2, ⟨.SUB .x12 .x12 .x14⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SUB .x13 .x13 .x12⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 28 }⟩) ]

theorem feCnegP_body_ok : checkHalfSpecs 0x67c feCnegPBodySpecs = true := by decide +kernel
theorem feCnegP_ret_ok :
    checkHalfSpecs 0x6ce [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem feCnegP_body_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x67c feCnegPBodySpecs) = true := by decide +kernel
private theorem feCnegP_ret_pure : checkPcsValidPureFast [0x6ce] = true := by decide +kernel

/-- Exact 8-limb bitwise conditional negation identity for `fe_cneg_p` (`neg ∈ {false, true}`),
in flat free-variable form to prevent nested `let`-expansion. -/
theorem feCnegP_limbs_arith {x0 x1 x2 x3 x4 x5 x6 x7
    a2 m o0 o1 o2 o3 c3 o4 c4 o5 c5 d6 o6 c6 d7 o7 : BitVec 32} {neg : Bool}
    (hlt : evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] < p256)
    (ha2 : a2 = if neg then 1#32 else 0#32)
    (hm : m = 0#32 - a2)
    (ho0 : o0 = x0 ^^^ m) (ho1 : o1 = x1 ^^^ m) (ho2 : o2 = x2 ^^^ m)
    (ho3 : o3 = (x3 ^^^ m) + a2)
    (hc3 : c3 = if BitVec.ult o3 a2 then 1#32 else 0#32)
    (ho4 : o4 = (x4 ^^^ m) + c3)
    (hc4 : c4 = if BitVec.ult o4 c3 then 1#32 else 0#32)
    (ho5 : o5 = (x5 ^^^ m) + c4)
    (hc5 : c5 = if BitVec.ult o5 c4 then 1#32 else 0#32)
    (hd6 : d6 = c5 + a2)
    (ho6 : o6 = (x6 ^^^ m) + d6)
    (hc6 : c6 = if BitVec.ult o6 d6 then 1#32 else 0#32)
    (hd7 : d7 = a2 - c6)
    (ho7 : o7 = (x7 ^^^ m) - d7) :
    evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] =
      feCnegP (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7]) neg := by
  have hp := p256_formula
  cases neg
  · have hult0 : ∀ w : BitVec 32, BitVec.ult w 0#32 = false := fun w => by simp [BitVec.ult]
    subst ha2 hm ho0 ho1 ho2 ho3 hc3 ho4 hc4 ho5 hc5 hd6 ho6 hc6 hd7 ho7
    simp [feCnegP, hult0]
  · have ha2' : a2 = 1#32 := by simpa using ha2
    have hm' : m = BitVec.allOnes 32 := by
      rw [hm, ha2']
      decide
    have hnot : ∀ w : BitVec 32, (w ^^^ m).toNat = 2 ^ 32 - 1 - w.toNat := fun w => by
      rw [hm', BitVec.xor_allOnes, BitVec.toNat_not]
    have h3 : c3.toNat ≤ 1 ∧ o3.toNat + 2 ^ 32 * c3.toNat = (x3 ^^^ m).toNat + 1 := by
      rw [hc3, ho3, ha2']
      simpa using adc32_spec (x3 ^^^ m) 1#32
    have h4 : c4.toNat ≤ 1 ∧ o4.toNat + 2 ^ 32 * c4.toNat = (x4 ^^^ m).toNat + c3.toNat := by
      rw [hc4, ho4]
      exact adc32_spec (x4 ^^^ m) c3
    have h5 : c5.toNat ≤ 1 ∧ o5.toNat + 2 ^ 32 * c5.toNat = (x5 ^^^ m).toNat + c4.toNat := by
      rw [hc5, ho5]
      exact adc32_spec (x5 ^^^ m) c4
    have hc5le := h5.1
    have hd6n : d6.toNat = c5.toNat + 1 := by
      rw [hd6, ha2']
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h6 : c6.toNat ≤ 1 ∧ o6.toNat + 2 ^ 32 * c6.toNat = (x6 ^^^ m).toNat + d6.toNat := by
      rw [hc6, ho6]
      exact adc32_spec (x6 ^^^ m) d6
    have hc6le := h6.1
    have hd7n : d7.toNat = 1 - c6.toNat := by
      rw [hd7, ha2']
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have h7 : (if BitVec.ult (x7 ^^^ m) d7 then 1#32 else 0#32).toNat ≤ 1 ∧
        o7.toNat + d7.toNat =
          (x7 ^^^ m).toNat + 2 ^ 32 * (if BitVec.ult (x7 ^^^ m) d7 then 1#32 else 0#32).toNat := by
      rw [ho7]
      exact sbb32_spec (x7 ^^^ m) d7
    have ho0n : o0.toNat = 2 ^ 32 - 1 - x0.toNat := by rw [ho0, hnot]
    have ho1n : o1.toNat = 2 ^ 32 - 1 - x1.toNat := by rw [ho1, hnot]
    have ho2n : o2.toNat = 2 ^ 32 - 1 - x2.toNat := by rw [ho2, hnot]
    have h3n := hnot x3
    have h4n := hnot x4
    have h5n := hnot x5
    have h6n := hnot x6
    have h7n := hnot x7
    have := x0.isLt
    have := x1.isLt
    have := x2.isLt
    have := x3.isLt
    have := x4.isLt
    have := x5.isLt
    have := x6.isLt
    have := x7.isLt
    have := o3.isLt
    have := o4.isLt
    have := o5.isLt
    have := o6.isLt
    have := o7.isLt
    simp only [feCnegP, ↓reduceIte, evalWords32, LimbGrind.evalRadix, List.map] at hlt ⊢
    lia

/-- Exact secret-independent PC trace of `fe_cneg_p` (37 steps). -/
noncomputable def feCnegPPcs : List (BitVec 32) :=
  (blockPcs 0x67c feCnegPBodySpecs).map (BitVec.ofNat 32) ++ [0x6ce#32]

theorem feCnegPPcs_length : feCnegPPcs.length = 37 := by decide

private noncomputable def feCnegPLoSpec (off : Int64) : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 off }⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 off }⟩) ]

private theorem execPureBlock_feCnegPLo (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc dst : Nat) (s : MemSrc) (i : Fin 8) (off : Int64) (m xi oi : BitVec 32)
    (hdst : dst + 8 ≤ 65) (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i.val))
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = s.baseAddr) (hm : regs.get .x8 = m)
    (hxi : s.word st i = xi) (hoi : xi ^^^ m = oi) :
    ∃ r' L',
      execPureBlock regs st pc (feCnegPLoSpec off) =
        some (r', stackSet st ⟨dst + i.val, by omega⟩ oi, L') ∧
      (∀ r : Reg, r ≠ .x13 → r'.get r = regs.get r) := by
  have hl := execPureOp_lw_memSrc regs st pc 2 .x13 .x11 s i off ha1 hoff
  rw [hxi] at hl
  simp only [feCnegPLoSpec, execPureBlock]
  rw [hl]
  dsimp only
  simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, hm, hoi, ha0,
    ne_eq, reduceCtorEq, not_false_eq_true,
    stackAddr_bounds dst i.val off hoff (by omega), and_self, ↓reduceDIte,
    stackAddr_idx dst i.val off hoff (by omega)]
  refine ⟨_, _, rfl, fun r h13 => ?_⟩
  rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13)]

/-- Unified pure `CtReach` spec for `fe_cneg_p(a0=dst, a1=src, a2=neg)` (`0x67c..0x6ce`, 37 steps)
for ANY stack or `.rodata` source `s : MemSrc` with `s.noAlias dst`. -/
theorem feCnegP_mem_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst raPc : Nat} {s : MemSrc} {neg : Bool}
    (hdst : dst + 8 ≤ 65) (halias : s.noAlias dst) (hlt : s.eval st < p256)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = s.baseAddr)
    (ha2 : regs.get .x12 = if neg then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs = feCnegP (s.eval st) neg ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = feCnegPPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x67c⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L := by
  have hbytes : instrsBytes feCnegPBodySpecs = 0x52 := by decide
  obtain ⟨a2v, ha2v⟩ : ∃ v, (if neg then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ v, 0#32 - a2v = v := ⟨_, rfl⟩
  obtain ⟨x0, hx0w⟩ : ∃ v, s.word st ⟨0, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x1, hx1w⟩ : ∃ v, s.word st ⟨1, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x2, hx2w⟩ : ∃ v, s.word st ⟨2, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x3, hx3w⟩ : ∃ v, s.word st ⟨3, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x4, hx4w⟩ : ∃ v, s.word st ⟨4, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x5, hx5w⟩ : ∃ v, s.word st ⟨5, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x6, hx6w⟩ : ∃ v, s.word st ⟨6, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨x7, hx7w⟩ : ∃ v, s.word st ⟨7, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨o0, ho0⟩ : ∃ v, x0 ^^^ m = v := ⟨_, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ v, x1 ^^^ m = v := ⟨_, rfl⟩
  obtain ⟨o2, ho2⟩ : ∃ v, x2 ^^^ m = v := ⟨_, rfl⟩
  obtain ⟨o3, ho3⟩ : ∃ v, (x3 ^^^ m) + a2v = v := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ v, (if BitVec.ult o3 a2v then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨o4, ho4⟩ : ∃ v, (x4 ^^^ m) + c3 = v := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ v, (if BitVec.ult o4 c3 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨o5, ho5⟩ : ∃ v, (x5 ^^^ m) + c4 = v := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ v, (if BitVec.ult o5 c4 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨d6, hd6⟩ : ∃ v, c5 + a2v = v := ⟨_, rfl⟩
  obtain ⟨o6, ho6⟩ : ∃ v, (x6 ^^^ m) + d6 = v := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ v, (if BitVec.ult o6 d6 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨d7, hd7⟩ : ∃ v, a2v - c6 = v := ⟨_, rfl⟩
  obtain ⟨o7, ho7⟩ : ∃ v, (x7 ^^^ m) - d7 = v := ⟨_, rfl⟩
  let st0 := stackSet st ⟨dst + 0, by omega⟩ o0
  let st1 := stackSet st0 ⟨dst + 1, by omega⟩ o1
  let st2 := stackSet st1 ⟨dst + 2, by omega⟩ o2
  let st3 := stackSet st2 ⟨dst + 3, by omega⟩ o3
  let st4 := stackSet st3 ⟨dst + 4, by omega⟩ o4
  let st5 := stackSet st4 ⟨dst + 5, by omega⟩ o5
  let st6 := stackSet st5 ⟨dst + 6, by omega⟩ o6
  let st7 := stackSet st6 ⟨dst + 7, by omega⟩ o7
  have hw1 : s.word st0 ⟨1, by decide⟩ = x1 :=
    (MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0).trans hx1w
  have hw2 : s.word st1 ⟨2, by decide⟩ = x2 := by
    rw [MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o1,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0, hx2w]
  have hw3 : s.word st2 ⟨3, by decide⟩ = x3 := by
    rw [MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o2,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o1,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0, hx3w]
  have hw4 : s.word st3 ⟨4, by decide⟩ = x4 := by
    rw [MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o3,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o2,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o1,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0, hx4w]
  have hw5 : s.word st4 ⟨5, by decide⟩ = x5 := by
    rw [MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o4,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o3,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o2,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o1,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0, hx5w]
  have hw6 : s.word st5 ⟨6, by decide⟩ = x6 := by
    rw [MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o5,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o4,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o3,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o2,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o1,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0, hx6w]
  have hw7 : s.word st6 ⟨7, by decide⟩ = x7 := by
    rw [MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o6,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o5,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o4,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o3,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o2,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o1,
        MemSrc.word_stackSet_of_lt halias (by omega) (by decide) (by decide) o0, hx7w]
  let bSub : List (Nat × Instr) := [(4, ⟨.SUB .x8 .x0 .x12⟩)]
  let b3 : List (Nat × Instr) :=
    [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 12 }⟩)
    , (2, ⟨.XOR .x13 .x13 .x8⟩)
    , (2, ⟨.ADD .x13 .x13 .x12⟩)
    , (2, ⟨.SW .x13 { base := .x10, offset := .int64 12 }⟩) ]
  let b4 : List (Nat × Instr) :=
    [ (2, ⟨.LW .x15 { base := .x11, offset := .int64 16 }⟩)
    , (4, ⟨.SLTU .x14 .x13 .x12⟩)
    , (2, ⟨.XOR .x15 .x15 .x8⟩)
    , (2, ⟨.ADD .x15 .x15 .x14⟩)
    , (2, ⟨.SW .x15 { base := .x10, offset := .int64 16 }⟩) ]
  let b5 : List (Nat × Instr) :=
    [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 20 }⟩)
    , (4, ⟨.SLTU .x14 .x15 .x14⟩)
    , (2, ⟨.XOR .x13 .x13 .x8⟩)
    , (2, ⟨.ADD .x13 .x13 .x14⟩)
    , (2, ⟨.SW .x13 { base := .x10, offset := .int64 20 }⟩) ]
  let b6 : List (Nat × Instr) :=
    [ (2, ⟨.LW .x15 { base := .x11, offset := .int64 24 }⟩)
    , (4, ⟨.SLTU .x14 .x13 .x14⟩)
    , (2, ⟨.ADD .x14 .x14 .x12⟩)
    , (2, ⟨.XOR .x15 .x15 .x8⟩)
    , (2, ⟨.ADD .x15 .x15 .x14⟩)
    , (2, ⟨.SW .x15 { base := .x10, offset := .int64 24 }⟩) ]
  let b7 : List (Nat × Instr) :=
    [ (4, ⟨.SLTU .x14 .x15 .x14⟩)
    , (2, ⟨.LW .x13 { base := .x11, offset := .int64 28 }⟩)
    , (2, ⟨.SUB .x12 .x12 .x14⟩)
    , (2, ⟨.XOR .x13 .x13 .x8⟩)
    , (2, ⟨.SUB .x13 .x13 .x12⟩)
    , (2, ⟨.SW .x13 { base := .x10, offset := .int64 28 }⟩) ]
  have ha2_eq : regs.get .x12 = a2v := ha2.trans ha2v
  have hxSub : execPureBlock regs st 0x67c bSub =
      some (regs.set .x8 m, st, [.fetch 0x67c#32 4]) := by
    simp only [bSub, execPureBlock, execPureOp, RegFile.get_x0, ha2_eq, hm, List.append_nil]
  let rSub := regs.set .x8 m
  have hrSub8 : rSub.get .x8 = m := RegFile.get_set_same regs (by decide) m
  have hrSubP : ∀ r : Reg, r ≠ .x8 → rSub.get r = regs.get r := fun r h =>
    RegFile.get_set_of_ne regs (Ne.symm h) m
  obtain ⟨r0, L0, hx0, hp0⟩ := execPureBlock_feCnegPLo rSub st 0x680 dst s
    ⟨0, by decide⟩ 0 m x0 o0 hdst rfl
    (by rw [hrSubP .x10 (by decide), ha0]) (by rw [hrSubP .x11 (by decide), ha1]) hrSub8 hx0w ho0
  obtain ⟨r1, L1, hx1, hp1⟩ := execPureBlock_feCnegPLo r0 st0 0x686 dst s ⟨1, by decide⟩ 4 m x1 o1
    hdst rfl
    (by rw [hp0 .x10 (by decide), hrSubP .x10 (by decide), ha0])
    (by rw [hp0 .x11 (by decide), hrSubP .x11 (by decide), ha1])
    (by rw [hp0 .x8 (by decide), hrSub8]) hw1 ho1
  obtain ⟨r2, L2, hx2, hp2⟩ := execPureBlock_feCnegPLo r1 st1 0x68c dst s ⟨2, by decide⟩ 8 m
    x2 o2 hdst rfl
    (by rw [hp1 .x10 (by decide), hp0 .x10 (by decide), hrSubP .x10 (by decide), ha0])
    (by rw [hp1 .x11 (by decide), hp0 .x11 (by decide), hrSubP .x11 (by decide), ha1])
    (by rw [hp1 .x8 (by decide), hp0 .x8 (by decide), hrSub8]) hw2 ho2
  have hp2all : ∀ r : Reg, r ≠ .x8 → r ≠ .x13 → r2.get r = regs.get r := fun r h8 h13 => by
    rw [hp2 r h13, hp1 r h13, hp0 r h13, hrSubP r h8]
  have hr2_8 : r2.get .x8 = m := by
    rw [hp2 .x8 (by decide), hp1 .x8 (by decide), hp0 .x8 (by decide), hrSub8]
  have hrun3 : ∃ r3 L3,
      execPureBlock r2 st2 0x692 b3 = some (r3, st3, L3) ∧
      r3.get .x13 = o3 ∧ (∀ r : Reg, r ≠ .x13 → r3.get r = r2.get r) := by
    have hl := execPureOp_lw_memSrc r2 st2 0x692 2 .x13 .x11 s ⟨3, by decide⟩ 12
      (by rw [hp2all .x11 (by decide) (by decide), ha1]) rfl
    rw [hw3] at hl
    have ha2_2 : r2.get .x12 = a2v := by rw [hp2all .x12 (by decide) (by decide), ha2_eq]
    have ha0_2 : r2.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) := by
      rw [hp2all .x10 (by decide) (by decide), ha0]
    simp only [b3, execPureBlock]
    rw [hl]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, hr2_8, ha2_2, ha0_2, ho3,
      ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 3 12 rfl (by omega), and_self, ↓reduceDIte,
      stackAddr_idx dst 3 12 rfl (by omega)]
    refine ⟨_, _, rfl, RegFile.get_set_same _ (by decide) _, fun r h13 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r3, L3, hx3, hr3_13, hp3⟩ := hrun3
  have hrun4 : ∃ r4 L4,
      execPureBlock r3 st3 0x69a b4 = some (r4, st4, L4) ∧
      r4.get .x15 = o4 ∧ r4.get .x14 = c3 ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r4.get r = r3.get r) := by
    have hl := execPureOp_lw_memSrc r3 st3 0x69a 2 .x15 .x11 s ⟨4, by decide⟩ 16
      (by rw [hp3 .x11 (by decide), hp2all .x11 (by decide) (by decide), ha1]) rfl
    rw [hw4] at hl
    have ha2_3 : r3.get .x12 = a2v := by
      rw [hp3 .x12 (by decide), hp2all .x12 (by decide) (by decide), ha2_eq]
    have hm_3 : r3.get .x8 = m := by rw [hp3 .x8 (by decide), hr2_8]
    have ha0_3 : r3.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) := by
      rw [hp3 .x10 (by decide), hp2all .x10 (by decide) (by decide), ha0]
    simp only [b4, execPureBlock]
    rw [hl]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, hr3_13, ha2_3, hm_3, ha0_3,
      hc3, ho4, ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 4 16 rfl (by omega), and_self, ↓reduceDIte,
      stackAddr_idx dst 4 16 rfl (by omega)]
    refine ⟨_, _, rfl, RegFile.get_set_same _ (by decide) _, ?_, fun r h14 h15 => ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    · rw [RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h15),
        RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨r4, L4, hx4, hr4_15, hr4_14, hp4⟩ := hrun4
  have hrun5 : ∃ r5 L5,
      execPureBlock r4 st4 0x6a6 b5 = some (r5, st5, L5) ∧
      r5.get .x13 = o5 ∧ r5.get .x14 = c4 ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r5.get r = r4.get r) := by
    have hl := execPureOp_lw_memSrc r4 st4 0x6a6 2 .x13 .x11 s ⟨5, by decide⟩ 20
      (by rw [hp4 .x11 (by decide) (by decide), hp3 .x11 (by decide),
          hp2all .x11 (by decide) (by decide), ha1]) rfl
    rw [hw5] at hl
    have hm_4 : r4.get .x8 = m := by
      rw [hp4 .x8 (by decide) (by decide), hp3 .x8 (by decide), hr2_8]
    have ha0_4 : r4.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) := by
      rw [hp4 .x10 (by decide) (by decide), hp3 .x10 (by decide),
          hp2all .x10 (by decide) (by decide), ha0]
    simp only [b5, execPureBlock]
    rw [hl]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, hr4_15, hr4_14, hm_4, ha0_4,
      hc4, ho5, ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 5 20 rfl (by omega), and_self, ↓reduceDIte,
      stackAddr_idx dst 5 20 rfl (by omega)]
    refine ⟨_, _, rfl, RegFile.get_set_same _ (by decide) _, ?_, fun r h13 h14 => ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    · rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13),
        RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r5, L5, hx5, hr5_13, hr5_14, hp5⟩ := hrun5
  have hrun6 : ∃ r6 L6,
      execPureBlock r5 st5 0x6b2 b6 = some (r6, st6, L6) ∧
      r6.get .x15 = o6 ∧ r6.get .x14 = d6 ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r6.get r = r5.get r) := by
    have hl := execPureOp_lw_memSrc r5 st5 0x6b2 2 .x15 .x11 s ⟨6, by decide⟩ 24
      (by rw [hp5 .x11 (by decide) (by decide), hp4 .x11 (by decide) (by decide),
          hp3 .x11 (by decide), hp2all .x11 (by decide) (by decide), ha1]) rfl
    rw [hw6] at hl
    have ha2_5 : r5.get .x12 = a2v := by
      rw [hp5 .x12 (by decide) (by decide), hp4 .x12 (by decide) (by decide),
          hp3 .x12 (by decide), hp2all .x12 (by decide) (by decide), ha2_eq]
    have hm_5 : r5.get .x8 = m := by
      rw [hp5 .x8 (by decide) (by decide), hp4 .x8 (by decide) (by decide),
          hp3 .x8 (by decide), hr2_8]
    have ha0_5 : r5.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) := by
      rw [hp5 .x10 (by decide) (by decide), hp4 .x10 (by decide) (by decide),
          hp3 .x10 (by decide), hp2all .x10 (by decide) (by decide), ha0]
    simp only [b6, execPureBlock]
    rw [hl]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, hr5_13, hr5_14, ha2_5,
      hm_5, ha0_5, hc5, hd6, ho6, ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 6 24 rfl (by omega), and_self, ↓reduceDIte,
      stackAddr_idx dst 6 24 rfl (by omega)]
    refine ⟨_, _, rfl, RegFile.get_set_same _ (by decide) _, ?_, fun r h14 h15 => ?_⟩
    · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    · rw [RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h15),
        RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h14),
        RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨r6, L6, hx6, hr6_15, hr6_14, hp6⟩ := hrun6
  have hrun7 : ∃ regs₁ L7,
      execPureBlock r6 st6 0x6c0 b7 = some (regs₁, st7, L7) ∧
      (∀ r : Reg, r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → regs₁.get r = r6.get r) := by
    have ha1_6 : r6.get .x11 = s.baseAddr := by
      rw [hp6 .x11 (by decide) (by decide), hp5 .x11 (by decide) (by decide),
          hp4 .x11 (by decide) (by decide), hp3 .x11 (by decide),
          hp2all .x11 (by decide) (by decide), ha1]
    have ha2_6 : r6.get .x12 = a2v := by
      rw [hp6 .x12 (by decide) (by decide), hp5 .x12 (by decide) (by decide),
          hp4 .x12 (by decide) (by decide), hp3 .x12 (by decide),
          hp2all .x12 (by decide) (by decide), ha2_eq]
    have hm_6 : r6.get .x8 = m := by
      rw [hp6 .x8 (by decide) (by decide), hp5 .x8 (by decide) (by decide),
          hp4 .x8 (by decide) (by decide), hp3 .x8 (by decide), hr2_8]
    have ha0_6 : r6.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) := by
      rw [hp6 .x10 (by decide) (by decide), hp5 .x10 (by decide) (by decide),
          hp4 .x10 (by decide) (by decide), hp3 .x10 (by decide),
          hp2all .x10 (by decide) (by decide), ha0]
    have hl := execPureOp_lw_memSrc (r6.set .x14 c6) st6 0x6c4 2 .x13 .x11 s ⟨7, by decide⟩ 28
      (by rw [RegFile.get_set_of_ne _ (by decide), ha1_6]) rfl
    rw [hw7] at hl
    have hstep0 : execPureOp r6 st6 0x6c0 4 (.SLTU .x14 .x15 .x14) =
        some (r6.set .x14 c6, st6, [.fetch 0x6c0#32 4]) := by
      simp only [execPureOp, hr6_15, hr6_14, hc6]
    simp only [b7, execPureBlock]
    rw [hstep0]
    dsimp only
    rw [hl]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, ha2_6, hm_6, ha0_6,
      hd7, ho7, ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 7 28 rfl (by omega), and_self, ↓reduceDIte,
      stackAddr_idx dst 7 28 rfl (by omega)]
    refine ⟨_, _, rfl, fun r h12 h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h12), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h14)]
  obtain ⟨regs₁, L7, hx7, hp7⟩ := hrun7
  have ha01 := execPureBlock_append_at (by decide) hxSub hx0
  have ha02 := execPureBlock_append_at (by decide) ha01 hx1
  have ha03 := execPureBlock_append_at (by decide) ha02 hx2
  have ha04 := execPureBlock_append_at (by decide) ha03 hx3
  have ha05 := execPureBlock_append_at (by decide) ha04 hx4
  have ha06 := execPureBlock_append_at (by decide) ha05 hx5
  have ha07 := execPureBlock_append_at (by decide) ha06 hx6
  have ha08 := execPureBlock_append_at (by decide) ha07 hx7
  have hspecEq : feCnegPBodySpecs =
      (((((((bSub ++ feCnegPLoSpec 0) ++ feCnegPLoSpec 4) ++ feCnegPLoSpec 8) ++ b3) ++ b4) ++
        b5) ++ b6) ++ b7 := rfl
  have hexBody : execPureBlock regs st 0x67c feCnegPBodySpecs =
      some (regs₁, stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7],
        ((((((([.fetch 0x67c#32 4] ++ L0) ++ L1) ++ L2) ++ L3) ++ L4) ++ L5) ++ L6) ++ L7) := by
    have hstEq : st7 = stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7] :=
      stackSet8_eq_writeSlice st dst hdst o0 o1 o2 o3 o4 o5 o6 o7
    rw [hspecEq, ← hstEq]
    exact ha08
  have hpres : ∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      rw [hp7 _ (by decide) (by decide) (by decide), hp6 _ (by decide) (by decide),
          hp5 _ (by decide) (by decide), hp4 _ (by decide) (by decide),
          hp3 _ (by decide), hp2all _ (by decide) (by decide)]
  let Lbody := ((((((([.fetch 0x67c#32 4] ++ L0) ++ L1) ++ L2) ++ L3) ++ L4) ++ L5) ++ L6) ++ L7
  have hleak := execPureBlock_leak_spec (by rw [hbytes]; decide) feCnegP_body_pcs_pure hexBody
  have hctBody := ctReach_cast
    (ctReach_of_execPureBlock (csrs := csrs) (by decide) (by rw [hbytes]; decide)
      feCnegP_body_ok hexBody)
    rfl (by rw [show 0x67c + instrsBytes feCnegPBodySpecs = 0x6ce by rw [hbytes]]) rfl
  have hfdRet := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feCnegP_ret_ok).1
  have hra1 : regs₁.get .x1 = BitVec.ofNat 32 raPc := by
    rw [hpres .x1 (Or.inr (Or.inl rfl)), hra]
  have hctRet := ctReach_cast
    (ct_step_jr
      (d := ⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7]), csrs⟩)
      (by decide)
      (by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]
        exact hraEv)
      hfdRet hra1)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hXeq : s.eval st = evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] := by
    rw [MemSrc.eval_eq_8, hx0w, hx1w, hx2w, hx3w, hx4w, hx5w, hx6w, hx7w]
  refine ⟨regs₁, [o0, o1, o2, o3, o4, o5, o6, o7],
    Lbody ++ [.fetch 0x6ce#32 2, .jalr (BitVec.ofNat 32 raPc)], rfl, ?_, hpres, ?_, ?_,
    hctBody.trans hctRet⟩
  · rw [hXeq]
    exact feCnegP_limbs_arith (hXeq ▸ hlt) ha2v.symm hm.symm ho0.symm ho1.symm ho2.symm ho3.symm
      hc3.symm ho4.symm hc4.symm ho5.symm hc5.symm hd6.symm ho6.symm hc6.symm hd7.symm ho7.symm
  · rw [checkLeakValidPure_append, hleak.1]
    have hretPure : checkLeakValidPure [.fetch 0x6ce#32 2, .jalr (BitVec.ofNat 32 raPc)] = true :=
      checkLeakValidPure_of_fetch_mem feCnegP_ret_pure (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    simp [hretPure]
  · rw [fetchPcsOfLeak_append, hleak.2.1]
    rfl

/-- Pure `CtReach` spec for `fe_cneg_p(a0=dst, a1=src, a2=neg)` (`0x67c..0x6ce`, 37 steps) when
`src` is in stack (`dst = src ∨ dst + 8 ≤ src ∨ src + 8 ≤ dst`). -/
theorem feCnegP_stack_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst src raPc : Nat} {neg : Bool}
    (hdst : dst + 8 ≤ 65) (hsrc : src + 8 ≤ 65)
    (halias : dst = src ∨ dst + 8 ≤ src ∨ src + 8 ≤ dst)
    (hlt : evalStack8 st src hsrc < p256)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (ha2 : regs.get .x12 = if neg then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs = feCnegP (evalStack8 st src hsrc) neg ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = feCnegPPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x67c⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L := by
  simpa only [MemSrc.eval_stack] using
    feCnegP_mem_ct (s := .stack src hsrc) hdst halias hlt hraLt hraEv ha0 ha1 ha2 hra

/-- Pure `CtReach` spec for `fe_cneg_p(a0=dst, a1=rodataSrc, a2=neg)` (`0x67c..0x6ce`, 37 steps)
when `src` is in `.rodata` (`0x0adc + 4 * ridx`, `ridx + 8 ≤ 264`). -/
theorem feCnegP_rodata_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst ridx raPc : Nat} {neg : Bool}
    (hdst : dst + 8 ≤ 65) (hridx : ridx + 8 ≤ 264)
    (hlt : evalWords32 (List.ofFn fun i : Fin 8 =>
      xyzzKgRodataWords[ridx + i.val]'(by rw [xyzzKgRodataWords_length]; omega)) < p256)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0adc#32 + BitVec.ofNat 32 (4 * ridx))
    (ha2 : regs.get .x12 = if neg then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs = feCnegP (evalWords32 (List.ofFn fun i : Fin 8 =>
        xyzzKgRodataWords[ridx + i.val]'(by rw [xyzzKgRodataWords_length]; omega))) neg ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = feCnegPPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x67c⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L :=
  feCnegP_mem_ct (s := .rodata ridx hridx) hdst trivial hlt hraLt hraEv ha0 ha1 ha2 hra

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
