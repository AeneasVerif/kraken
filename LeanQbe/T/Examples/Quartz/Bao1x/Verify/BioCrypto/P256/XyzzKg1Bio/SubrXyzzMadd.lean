/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrXyzzDbl
import Kraken.RISCV.Regs

/-!
# XYZZ Mixed Addition (`xyzz_madd`, `0x00d2..0x015c`)

Exact constant-time `XyzzExec` specification for `xyzz_madd(a0 = isHi)`:
calls `get_col`, stashes `(y2_ptr, neg, skip_yz, ra)` in FIFO1 (`x17`), conditionally negates
`y2`, computes the Montgomery-domain XYZZ mixed addition `xyzzMaddMont`, and skips the final
`Y`/`ZZZ` tail iff `skip_yz = (!isHi && j == 0)` (public loop-counter predicate).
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

/-! ## 1. Algebraic Equivalence with `xyzzMaddMont` -/

/-- `xyzz_madd` computes `X3 = ((R^2 - HHH) - Q) - Q` and `U2 = ZZ * x2`, matching `xyzzMaddMont`
on every component mod `p256`. -/
theorem xyzzMadd_seq_eq_xyzzMaddMont (X Y ZZ ZZZ x2 y2 : Nat) :
    let u2 := montMul ZZ x2
    let h := fpSub u2 X
    let s2 := montMul y2 ZZZ
    let r := fpSub s2 Y
    let hh := montSqr h
    let hhh := montMul h hh
    let zz3 := montMul ZZ hh
    let q := montMul hh X
    let x3 := fpSub (fpSub (fpSub (montSqr r) hhh) q) q
    let zzz3 := montMul ZZZ hhh
    let y3 := fpSub (montMul r (fpSub q x3)) (montMul Y hhh)
    (⟨x3, y3, zz3, zzz3⟩ : XyzzPt) = xyzzMaddMont ⟨X, Y, ZZ, ZZZ⟩ x2 y2 := by
  dsimp only [xyzzMaddMont]
  refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    exact eq_of_toFpD_eq (Nat.mod_lt _ p256_pos') (Nat.mod_lt _ p256_pos')
      (by simp only [toFpD_add, toFpD_sub, toFpD_montMul, toFpD_montSqr]; grobner)

/-! ## 2. Instruction Specs, Static Checks & PC Trace (`0x00d2..0x015c`) -/

noncomputable def maddPre1 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 64)⟩),
   (2, ⟨.ADD .x12 .x0 .x14⟩)]
noncomputable def maddPre2 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def maddPre4 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 96)⟩)]
noncomputable def maddPre5 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 32)⟩)]
noncomputable def maddPre6 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 128)⟩)]
noncomputable def maddPre7 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre8 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 64)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre9 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def maddPre10 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 160)⟩)]
noncomputable def maddPre11 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def maddPre12 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre13 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre14 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 96)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def maddPre15 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩),
   (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def maddPre16 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def maddPre17 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def maddPre18 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x11 .x2 (.int64 160)⟩), (2, ⟨.ADD .x12 .x0 .x10⟩)]

private theorem madd_checks_1 :
    checkHalfSpecs 0xd2 [(2, ⟨.ADD .x5 .x0 .x1⟩)] = true ∧
    checkHalfSpecs 0xd4 [(2, ⟨.JAL .x1 (.int64 (-204))⟩)] = true ∧
    checkHalfSpecs 0xd6 [(4, ⟨.ADDI .x12 .x14 (.int64 32)⟩)] = true ∧
    checkBioIoOp 0xda 2 (.ADD .x17 .x0 .x12) = true ∧
    checkBioIoOp 0xdc 2 (.ADD .x17 .x0 .x15) = true ∧
    checkBioIoOp 0xde 2 (.ADD .x17 .x0 .x13) = true ∧
    checkBioIoOp 0xe0 2 (.ADD .x17 .x0 .x5) = true ∧
    checkHalfSpecs 0xe2 maddPre1 = true ∧
      checkHalfSpecs 0xe8 [(2, ⟨.JAL .x1 (.int64 340)⟩)] = true ∧
    checkHalfSpecs 0xea maddPre2 = true ∧
      checkHalfSpecs 0xee [(2, ⟨.JAL .x1 (.int64 1230)⟩)] = true ∧
    checkHalfSpecs 0xf0 [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩)] = true ∧
    checkBioIoOp 0xf2 2 (.ADD .x11 .x0 .x17) = true ∧
    checkBioIoOp 0xf4 2 (.ADD .x12 .x0 .x17) = true ∧
    checkHalfSpecs 0xf6 [(2, ⟨.JAL .x1 (.int64 1414)⟩)] = true ∧
    checkHalfSpecs 0xf8 maddPre4 = true ∧
      checkHalfSpecs 0xfc [(2, ⟨.JAL .x1 (.int64 318)⟩)] = true ∧
    checkHalfSpecs 0xfe maddPre5 = true ∧
      checkHalfSpecs 0x102 [(2, ⟨.JAL .x1 (.int64 1210)⟩)] = true := by
  decide +kernel

private theorem madd_checks_2 :
    checkHalfSpecs 0x104 maddPre6 = true ∧
      checkHalfSpecs 0x108 [(2, ⟨.JAL .x1 (.int64 300)⟩)] = true ∧
    checkHalfSpecs 0x10a maddPre7 = true ∧
      checkHalfSpecs 0x10e [(2, ⟨.JAL .x1 (.int64 300)⟩)] = true ∧
    checkHalfSpecs 0x110 maddPre8 = true ∧
      checkHalfSpecs 0x114 [(2, ⟨.JAL .x1 (.int64 294)⟩)] = true ∧
    checkHalfSpecs 0x116 maddPre9 = true ∧
      checkHalfSpecs 0x11a [(2, ⟨.JAL .x1 (.int64 288)⟩)] = true ∧
    checkHalfSpecs 0x11c maddPre10 = true ∧
      checkHalfSpecs 0x120 [(2, ⟨.JAL .x1 (.int64 276)⟩)] = true ∧
    checkHalfSpecs 0x122 maddPre11 = true ∧
      checkHalfSpecs 0x126 [(2, ⟨.JAL .x1 (.int64 1174)⟩)] = true ∧
    checkHalfSpecs 0x128 maddPre12 = true ∧
      checkHalfSpecs 0x12c [(2, ⟨.JAL .x1 (.int64 1168)⟩)] = true ∧
    checkHalfSpecs 0x12e maddPre13 = true ∧
      checkHalfSpecs 0x132 [(2, ⟨.JAL .x1 (.int64 1162)⟩)] = true := by
  decide +kernel

private theorem madd_checks_3 :
    checkBioIoOp 0x134 2 (.ADD .x13 .x0 .x17) = true ∧
    checkHalfSpecs 0x136 [(2, ⟨.BNE .x13 .x0 (.int64 34)⟩)] = true ∧
    checkHalfSpecs 0x138 maddPre14 = true ∧
      checkHalfSpecs 0x13c [(2, ⟨.JAL .x1 (.int64 254)⟩)] = true ∧
    checkHalfSpecs 0x13e maddPre15 = true ∧
      checkHalfSpecs 0x144 [(2, ⟨.JAL .x1 (.int64 1144)⟩)] = true ∧
    checkHalfSpecs 0x146 maddPre16 = true ∧
      checkHalfSpecs 0x14a [(2, ⟨.JAL .x1 (.int64 240)⟩)] = true ∧
    checkHalfSpecs 0x14c maddPre17 = true ∧
      checkHalfSpecs 0x150 [(2, ⟨.JAL .x1 (.int64 234)⟩)] = true ∧
    checkHalfSpecs 0x152 maddPre18 = true ∧
      checkHalfSpecs 0x156 [(2, ⟨.JAL .x1 (.int64 1126)⟩)] = true ∧
    checkBioIoOp 0x158 2 (.ADD .x1 .x0 .x17) = true ∧
    checkHalfSpecs 0x15a [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem madd_pcs_pure_1 :
    checkPcsValidPureFast [0xd2] = true ∧ checkPcsValidPureFast [0xd4] = true ∧
    checkPcsValidPureFast [0xd6] = true ∧
    checkPcsValidPureFast (blockPcs 0xe2 maddPre1) = true ∧ checkPcsValidPureFast [0xe8] = true ∧
    checkPcsValidPureFast (blockPcs 0xea maddPre2) = true ∧ checkPcsValidPureFast [0xee] = true ∧
    checkPcsValidPureFast [0xf0] = true ∧ checkPcsValidPureFast [0xf6] = true ∧
    checkPcsValidPureFast (blockPcs 0xf8 maddPre4) = true ∧ checkPcsValidPureFast [0xfc] = true ∧
    checkPcsValidPureFast (blockPcs 0xfe maddPre5) = true ∧ checkPcsValidPureFast [0x102] = true :=
      by
  decide +kernel

private theorem madd_pcs_pure_2 :
    checkPcsValidPureFast (blockPcs 0x104 maddPre6) = true ∧ checkPcsValidPureFast [0x108] = true ∧
    checkPcsValidPureFast (blockPcs 0x10a maddPre7) = true ∧ checkPcsValidPureFast [0x10e] = true ∧
    checkPcsValidPureFast (blockPcs 0x110 maddPre8) = true ∧ checkPcsValidPureFast [0x114] = true ∧
    checkPcsValidPureFast (blockPcs 0x116 maddPre9) = true ∧ checkPcsValidPureFast [0x11a] = true ∧
    checkPcsValidPureFast (blockPcs 0x11c maddPre10) = true ∧ checkPcsValidPureFast [0x120] = true ∧
    checkPcsValidPureFast (blockPcs 0x122 maddPre11) = true ∧ checkPcsValidPureFast [0x126] = true ∧
    checkPcsValidPureFast (blockPcs 0x128 maddPre12) = true ∧ checkPcsValidPureFast [0x12c] = true ∧
    checkPcsValidPureFast (blockPcs 0x12e maddPre13) = true ∧
      checkPcsValidPureFast [0x132] = true := by
  decide +kernel

private theorem madd_pcs_pure_3 :
    checkPcsValidPureFast [0x136] = true ∧
    checkPcsValidPureFast (blockPcs 0x138 maddPre14) = true ∧ checkPcsValidPureFast [0x13c] = true ∧
    checkPcsValidPureFast (blockPcs 0x13e maddPre15) = true ∧ checkPcsValidPureFast [0x144] = true ∧
    checkPcsValidPureFast (blockPcs 0x146 maddPre16) = true ∧ checkPcsValidPureFast [0x14a] = true ∧
    checkPcsValidPureFast (blockPcs 0x14c maddPre17) = true ∧ checkPcsValidPureFast [0x150] = true ∧
    checkPcsValidPureFast (blockPcs 0x152 maddPre18) = true ∧ checkPcsValidPureFast [0x156] = true ∧
    checkPcsValidPureFast [0x15a] = true := by decide +kernel

/-- PC trace of `xyzz_madd` part 1 (`0xe2..0x104`: calls 1..5). -/
noncomputable def xyzzMaddPart1Pcs : List (BitVec 32) :=
  (((blockPcs 0xe2 maddPre1).map (BitVec.ofNat 32) ++ [0xe8#32]) ++ feMulPcs) ++
  (((blockPcs 0xea maddPre2).map (BitVec.ofNat 32) ++ [0xee#32]) ++ feSubPcs) ++
  [0xf0#32, 0xf2#32, 0xf4#32] ++ ([0xf6#32] ++ feCnegPPcs) ++
  (((blockPcs 0xf8 maddPre4).map (BitVec.ofNat 32) ++ [0xfc#32]) ++ feMulIpPcs) ++
  (((blockPcs 0xfe maddPre5).map (BitVec.ofNat 32) ++ [0x102#32]) ++ feSubPcs)

/-- PC trace of `xyzz_madd` part 2 (`0x104..0x134`: calls 6..13). -/
noncomputable def xyzzMaddPart2Pcs : List (BitVec 32) :=
  (((blockPcs 0x104 maddPre6).map (BitVec.ofNat 32) ++ [0x108#32]) ++ feSqrPcs) ++
  (((blockPcs 0x10a maddPre7).map (BitVec.ofNat 32) ++ [0x10e#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x110 maddPre8).map (BitVec.ofNat 32) ++ [0x114#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x116 maddPre9).map (BitVec.ofNat 32) ++ [0x11a#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x11c maddPre10).map (BitVec.ofNat 32) ++ [0x120#32]) ++ feSqrPcs) ++
  (((blockPcs 0x122 maddPre11).map (BitVec.ofNat 32) ++ [0x126#32]) ++ feSubPcs) ++
  (((blockPcs 0x128 maddPre12).map (BitVec.ofNat 32) ++ [0x12c#32]) ++ feSubPcs) ++
  (((blockPcs 0x12e maddPre13).map (BitVec.ofNat 32) ++ [0x132#32]) ++ feSubPcs)

/-- PC trace of `xyzz_madd` tail (`0x138..0x158`: calls 14..18, executed iff `skipYz = false`). -/
noncomputable def xyzzMaddTailPcs : List (BitVec 32) :=
  (((blockPcs 0x138 maddPre14).map (BitVec.ofNat 32) ++ [0x13c#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x13e maddPre15).map (BitVec.ofNat 32) ++ [0x144#32]) ++ feSubPcs) ++
  (((blockPcs 0x146 maddPre16).map (BitVec.ofNat 32) ++ [0x14a#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x14c maddPre17).map (BitVec.ofNat 32) ++ [0x150#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x152 maddPre18).map (BitVec.ofNat 32) ++ [0x156#32]) ++ feSubPcs)

/-- Exact PC trace of `xyzz_madd` parameterized solely by public `skipYz : Bool`! -/
noncomputable def xyzzMaddPcs (skipYz : Bool) : List (BitVec 32) :=
  [0xd2#32, 0xd4#32] ++ getColPcs ++ [0xd6#32, 0xda#32, 0xdc#32, 0xde#32, 0xe0#32] ++
  xyzzMaddPart1Pcs ++ xyzzMaddPart2Pcs ++ [0x134#32, 0x136#32] ++
  (if skipYz then [] else xyzzMaddTailPcs) ++ [0x158#32, 0x15a#32]

theorem xyzzMaddPart1Pcs_length : xyzzMaddPart1Pcs.length = 1763 := by
  simp only [xyzzMaddPart1Pcs, List.length_append, List.length_map, blockPcs_length,
    List.length_cons, List.length_nil, feMulPcs_length, feSubPcs_length, feCnegPPcs_length,
    feMulIpPcs_length, maddPre1, maddPre2, maddPre4, maddPre5]

theorem xyzzMaddPart2Pcs_length : xyzzMaddPart2Pcs.length = 4131 := by
  simp only [xyzzMaddPart2Pcs, List.length_append, List.length_map, blockPcs_length,
    List.length_cons, List.length_nil, feSqrPcs_length, feMulIpPcs_length, feSubPcs_length,
    maddPre6, maddPre7, maddPre8, maddPre9, maddPre10, maddPre11, maddPre12, maddPre13]

theorem xyzzMaddTailPcs_length : xyzzMaddTailPcs.length = 2496 := by
  simp only [xyzzMaddTailPcs, List.length_append, List.length_map, blockPcs_length,
    List.length_cons, List.length_nil, feMulIpPcs_length, feSubPcs_length,
    maddPre14, maddPre15, maddPre16, maddPre17, maddPre18]

theorem xyzzMaddPcs_length (skipYz : Bool) :
    (xyzzMaddPcs skipYz).length = if skipYz then 5957 else 8453 := by
  unfold xyzzMaddPcs
  cases skipYz <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    repeat rw [List.length_append]
    rw [getColPcs_length, xyzzMaddPart1Pcs_length, xyzzMaddPart2Pcs_length]
    try rw [xyzzMaddTailPcs_length]
    decide)

/-! ## 3. Part 1 (`0xe2..0x104`), Part 2 (`0x104..0x134`), Tail (`0x138..0x158`), & Full Exec -/

private theorem evalStack8_mod_eq (st : Fin 65 → BitVec 32) (s : Nat) (h : s + 8 ≤ 65) :
    evalStack8 st s h % p256 = slotMod st s h := rfl

local macro "madd_pre" pre:ident : tactic =>
  `(tactic| (
    simp only [$pre:ident, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, ne_eq, reduceCtorEq,
      not_false_eq_true, *]
    exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same, MemSrc.baseAddr, *]⟩))

local macro "m_sub" dst:term "," s1:term "," s2:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:term ","
    f2:term : term =>
  `(xyzz_call_feSub (dst := $dst) (s1 := .stack $s1 (by omega)) (s2 := .stack $s2 (by omega))
      (pcJal := $jal) (imm := $imm) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) $k $p $j $q (by decide) $rel (by madd_pre $pre) $f0 $f2)

local macro "m_sqr" dst:term "," src:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:term ","
    f2:term : term =>
  `(xyzz_call_feSqr (dst := $dst) (src := $src) (pcJal := $jal) (imm := $imm)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k $p $j $q (by decide) $rel (by madd_pre $pre) $f0 $f2)

local macro "m_mulip" dst:term "," s2:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:term ","
    f2:term : term =>
  `(xyzz_call_feMulIp (dst := $dst) (s2 := .stack $s2 (by omega)) (pcJal := $jal) (imm := $imm)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k $p $j $q (by decide) $rel (by madd_pre $pre) $f0 $f2)

private theorem xyzzMadd_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi neg : Bool} {idx : Fin 8} {restF1 : List (BitVec 32)}
    (hxOff : tbl2x4WordOff isHi idx + 8 ≤ 264) (hyOff : tbl2x4WordOff isHi idx + 8 + 8 ≤ 264)
    (hrel : XyzzRel c₀ sh₀ regs st 0xe2) (hsp : regs.get .x2 = 0x0efc#32)
    (ha4 : regs.get .x14 = (MemSrc.rodata (tbl2x4WordOff isHi idx) hxOff).baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries =
      (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr ::
      (if neg then 1#32 else 0#32) :: restF1) :
    let x2M := evalWords32 (tbl2x4XWords isHi idx)
    let y2M := evalWords32 (tbl2x4YWords isHi idx)
    let y2S := if neg then fpOpp y2M else y2M
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 1763 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzMaddPart1Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x104 ∧ r₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 0 (by omega) = slotMod st 0 (by omega) ∧
      slotMod st₁ 8 (by omega) = slotMod st 8 (by omega) ∧
      slotMod st₁ 16 (by omega) = slotMod st 16 (by omega) ∧
      slotMod st₁ 24 (by omega) = slotMod st 24 (by omega) ∧
      slotMod st₁ 32 (by omega) =
        fpSub (montMul (slotMod st 16 (by omega)) x2M) (slotMod st 0 (by omega)) ∧
      slotMod st₁ 40 (by omega) =
        fpSub (montMul y2S (slotMod st 24 (by omega))) (slotMod st 8 (by omega)) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = restF1 ∧
      (sh₁.fifos.get 2).entries = [] ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  obtain ⟨_, _, _, _, _, _, _, k1, j1, k2, j2, kf0, kp1, kp2, j3, k4, j4, k5, j5⟩ := madd_checks_1
  obtain ⟨_, _, _, p1, q1, p2, q2, pf0, q3, p4, q4, p5, q5⟩ := madd_pcs_pure_1
  have htbl := tbl2x4_entry_spec isHi idx
  let sX : MemSrc := .rodata (tbl2x4WordOff isHi idx) hxOff
  let sY : MemSrc := .rodata (tbl2x4WordOff isHi idx + 8) hyOff
  obtain ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, a0_1, m1, d1, hi1, f0_1, f2_1, ho1⟩ :=
    xyzz_call_feMul (dst := 32) (src1 := 16) (s2 := sX) (pcJal := 0xe8) (imm := 340)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      k1 p1 j1 q1 (by decide) hrel (by dsimp only [sX]; madd_pre maddPre1) hf0 hf2
  obtain ⟨c2, sh2, r2, st2, e2, rel2, sp2, _, m2, d2, hi2, f0_2, f2_2, ho2⟩ :=
    m_sub 32, 32, 0, 0xee, 1230, k2, p2, j2, q2, rel1, maddPre2, f0_1, f2_1
  have hxF0 : execPureBlock r2 st2 0xf0 [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩)] =
      some (r2.set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 40)), st2, [.fetch 0xf0#32 2]) := by
    simp only [execPureBlock, execPureOp, sp2, List.append_nil]
    rfl
  obtain ⟨c2a, sh2a, e2a, rel2a, fif2a⟩ := xyzz_exec_pureBlock (pcEnd := 0xf2) rel2
    (by decide) (by decide) (by decide) (by decide) kf0 pf0 hxF0
  have hf1_2a : (sh2a.fifos.get 1).entries =
      sY.baseAddr :: (if neg then 1#32 else 0#32) :: restF1 := by
    rw [fif2a, ho2 1 (by decide) (by decide), ho1 1 (by decide) (by decide), hf1]
  obtain ⟨c2b, sh2b, e2b, rel2b, hf1_2b, ho2b⟩ :=
    xyzz_fifoPop_ex (fid := 1) kp1 (by decide) (by decide) (by decide) rel2a hf1_2a
  obtain ⟨c2c, sh2c, e2c, rel2c, hf1_2c, ho2c⟩ :=
    xyzz_fifoPop_ex (fid := 1) kp2 (by decide) (by decide) (by decide) rel2b hf1_2b
  have hsYeval : sY.eval st2 = evalWords32 (tbl2x4YWords isHi idx) :=
    memSrc_eval_tbl2x4Y st2 isHi idx hyOff
  have hsYlt : sY.eval st2 < p256 := by
    rw [hsYeval]
    exact htbl.2.2.1
  obtain ⟨c3, sh3, r3, st3, e3, rel3, sp3, _, m3, d3, hi3, fif3⟩ :=
    xyzz_call_feCnegP_jal (dst := 40) (s := sY) (neg := neg) (pcJal := 0xf6) (imm := 1414)
      (by omega) (by trivial) hsYlt (by decide) (by decide) j3 q3 (by decide) rel2c
      (by simp [RegFile.get_set_of_ne, sp2]) (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same]) (by simp [RegFile.get_set_same])
  obtain ⟨c4, sh4, r4, st4, _, e4, rel4, sp4, a0_4, m4, d4, hi4, f0_4, f2_4, ho4⟩ :=
    m_mulip 40, 24, 0xfc, 318, k4, p4, j4, q4, rel3, maddPre4,
      (by rw [fif3, ho2c 0 (by decide), ho2b 0 (by decide), fif2a, f0_2]),
      (by rw [fif3, ho2c 2 (by decide), ho2b 2 (by decide), fif2a, f2_2])
  obtain ⟨c5, sh5, r5, st5, e5, rel5, sp5, _, m5, d5, hi5, f0_5, f2_5, ho5⟩ :=
    m_sub 40, 40, 8, 0x102, 1210, k5, p5, j5, q5, rel4, maddPre5, f0_4, f2_4
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m2 m4 m5
  have hsXeval : sX.eval st % p256 = evalWords32 (tbl2x4XWords isHi idx) := by
    rw [memSrc_eval_tbl2x4X st isHi idx hxOff, Nat.mod_eq_of_lt htbl.1]
  rw [hsXeval] at m1
  rw [hsYeval] at m3
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec e1 e2) e2a) (xyzz_one_exec e2b))
      (xyzz_one_exec e2c)) e3) e4) e5
  refine ⟨c5, sh5, r5, st5, _,
    fun clks hcl => by
      simpa only [xyzzMaddPart1Pcs, blockPcs, List.map, List.nil_append, List.append_nil,
        List.append_assoc, List.cons_append] using hExAll clks hcl,
    rel5, sp5, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi5 i hi, hi4 i hi, hi3 i hi, hi2 i hi, hi1 i hi],
    f0_5, by rw [ho5 1 (by decide) (by decide), ho4 1 (by decide) (by decide), fif3, hf1_2c],
    f2_5, by rw [ho5 3 (by decide) (by decide), ho4 3 (by decide) (by decide), fif3,
      ho2c 3 (by decide), ho2b 3 (by decide), fif2a, ho2 3 (by decide) (by decide),
      ho1 3 (by decide) (by decide)]⟩ <;>
    simp (discharger := omega) only [d5, d4, d3, d2, d1, m5, m4, m3, m2, m1]

private theorem xyzzMadd_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x104) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let X := slotMod st 0 (by omega)
    let Y := slotMod st 8 (by omega)
    let ZZ := slotMod st 16 (by omega)
    let ZZZ := slotMod st 24 (by omega)
    let h := slotMod st 32 (by omega)
    let r := slotMod st 40 (by omega)
    let hh := montSqr h
    let hhh := montMul h hh
    let zz3 := montMul ZZ hh
    let q := montMul hh X
    let x3 := fpSub (fpSub (fpSub (montSqr r) hhh) q) q
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 4131 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzMaddPart2Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x134 ∧ r₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 0 (by omega) = x3 ∧
      slotMod st₁ 8 (by omega) = Y ∧
      slotMod st₁ 16 (by omega) = zz3 ∧
      slotMod st₁ 24 (by omega) = ZZZ ∧
      slotMod st₁ 32 (by omega) = hhh ∧
      slotMod st₁ 40 (by omega) = r ∧
      slotMod st₁ 48 (by omega) = q ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨k6, j6, k7, j7, k8, j8, k9, j9, k10, j10, k11, j11, k12, j12, k13, j13⟩ := madd_checks_2
  obtain ⟨p6, q6, p7, q7, p8, q8, p9, q9, p10, q10, p11, q11, p12, q12, p13, q13⟩ :=
    madd_pcs_pure_2
  obtain ⟨c6, sh6, r6, st6, _, e6, rel6, sp6, _, m6, d6, hi6, f0_6, f2_6, ho6⟩ :=
    m_sqr 48, 32, 0x108, 300, k6, p6, j6, q6, hrel, maddPre6, hf0, hf2
  obtain ⟨c7, sh7, r7, st7, _, e7, rel7, sp7, _, m7, d7, hi7, f0_7, f2_7, ho7⟩ :=
    m_mulip 32, 48, 0x10e, 300, k7, p7, j7, q7, rel6, maddPre7, f0_6, f2_6
  obtain ⟨c8, sh8, r8, st8, _, e8, rel8, sp8, _, m8, d8, hi8, f0_8, f2_8, ho8⟩ :=
    m_mulip 16, 48, 0x114, 294, k8, p8, j8, q8, rel7, maddPre8, f0_7, f2_7
  obtain ⟨c9, sh9, r9, st9, _, e9, rel9, sp9, _, m9, d9, hi9, f0_9, f2_9, ho9⟩ :=
    m_mulip 48, 0, 0x11a, 288, k9, p9, j9, q9, rel8, maddPre9, f0_8, f2_8
  obtain ⟨c10, sh10, r10, st10, _, e10, rel10, sp10, a0_10, m10, d10, hi10, f0_10, f2_10, ho10⟩ :=
    m_sqr 0, 40, 0x120, 276, k10, p10, j10, q10, rel9, maddPre10, f0_9, f2_9
  obtain ⟨c11, sh11, r11, st11, e11, rel11, sp11, a0_11, m11, d11, hi11, f0_11, f2_11, ho11⟩ :=
    m_sub 0, 0, 32, 0x126, 1174, k11, p11, j11, q11, rel10, maddPre11, f0_10, f2_10
  obtain ⟨c12, sh12, r12, st12, e12, rel12, sp12, a0_12, m12, d12, hi12, f0_12, f2_12, ho12⟩ :=
    m_sub 0, 0, 48, 0x12c, 1168, k12, p12, j12, q12, rel11, maddPre12, f0_11, f2_11
  obtain ⟨c13, sh13, r13, st13, e13, rel13, sp13, _, m13, d13, hi13, f0_13, f2_13, ho13⟩ :=
    m_sub 0, 0, 48, 0x132, 1162, k13, p13, j13, q13, rel12, maddPre13, f0_12, f2_12
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m7 m8 m9 m11 m12 m13
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec e6 e7) e8) e9) e10) e11) e12) e13
  refine ⟨c13, sh13, r13, st13, _,
    fun clks hcl => by simpa only [xyzzMaddPart2Pcs, List.append_assoc] using hExAll clks hcl,
    rel13, sp13, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi13 i hi, hi12 i hi, hi11 i hi, hi10 i hi, hi9 i hi, hi8 i hi,
      hi7 i hi, hi6 i hi],
    f0_13, f2_13, fun fid h0 h2 => by rw [ho13 fid h0 h2, ho12 fid h0 h2, ho11 fid h0 h2,
      ho10 fid h0 h2, ho9 fid h0 h2, ho8 fid h0 h2, ho7 fid h0 h2, ho6 fid h0 h2]⟩ <;>
    simp (discharger := omega) only [d13, d12, d11, d10, d9, d8, d7, d6,
      m13, m12, m11, m10, m9, m8, m7, m6]

private theorem xyzzMadd_tail {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x138) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let X3 := slotMod st 0 (by omega)
    let Y := slotMod st 8 (by omega)
    let ZZ3 := slotMod st 16 (by omega)
    let ZZZ := slotMod st 24 (by omega)
    let hhh := slotMod st 32 (by omega)
    let r := slotMod st 40 (by omega)
    let q := slotMod st 48 (by omega)
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 2496 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzMaddTailPcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x158 ∧ r₁.get .x2 = 0x0efc#32 ∧
      stackXyzzPt st₁ =
        ⟨X3, fpSub (montMul r (fpSub q X3)) (montMul Y hhh), ZZ3, montMul ZZZ hhh⟩ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨_, _, k14, j14, k15, j15, k16, j16, k17, j17, k18, j18, _⟩ := madd_checks_3
  obtain ⟨_, p14, q14, p15, q15, p16, q16, p17, q17, p18, q18, _⟩ := madd_pcs_pure_3
  obtain ⟨c14, sh14, r14, st14, _, e14, rel14, sp14, _, m14, d14, hi14, f0_14, f2_14, ho14⟩ :=
    m_mulip 24, 32, 0x13c, 254, k14, p14, j14, q14, hrel, maddPre14, hf0, hf2
  obtain ⟨c15, sh15, r15, st15, e15, rel15, sp15, _, m15, d15, hi15, f0_15, f2_15, ho15⟩ :=
    m_sub 48, 48, 0, 0x144, 1144, k15, p15, j15, q15, rel14, maddPre15, f0_14, f2_14
  obtain ⟨c16, sh16, r16, st16, _, e16, rel16, sp16, _, m16, d16, hi16, f0_16, f2_16, ho16⟩ :=
    m_mulip 40, 48, 0x14a, 240, k16, p16, j16, q16, rel15, maddPre16, f0_15, f2_15
  obtain ⟨c17, sh17, r17, st17, _, e17, rel17, sp17, a0_17, m17, d17, hi17, f0_17, f2_17, ho17⟩ :=
    m_mulip 8, 32, 0x150, 234, k17, p17, j17, q17, rel16, maddPre17, f0_16, f2_16
  obtain ⟨c18, sh18, r18, st18, e18, rel18, sp18, _, m18, d18, hi18, f0_18, f2_18, ho18⟩ :=
    m_sub 8, 40, 8, 0x156, 1126, k18, p18, j18, q18, rel17, maddPre18, f0_17, f2_17
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m14 m15 m16 m17 m18
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e14 e15) e16) e17) e18
  refine ⟨c18, sh18, r18, st18, _,
    fun clks hcl => by simpa only [xyzzMaddTailPcs, List.append_assoc] using hExAll clks hcl,
    rel18, sp18, ?_,
    fun i hi => by rw [hi18 i hi, hi17 i hi, hi16 i hi, hi15 i hi, hi14 i hi],
    f0_18, f2_18, fun fid h0 h2 => by rw [ho18 fid h0 h2, ho17 fid h0 h2, ho16 fid h0 h2,
      ho15 fid h0 h2, ho14 fid h0 h2]⟩
  unfold stackXyzzPt
  refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (discharger := omega) only [d18, d17, d16, d15, d14, m18, m17, m16, m15, m14]

/-- Full `XyzzExec` spec for `xyzz_madd(a0 = isHi)` (`0x00d2..0x015c`, secret-independent PC trace
`xyzzMaddPcs (!isHi && decide (j = 0))`): updates `(X, Y, ZZ, ZZZ)` to
`xyzzMaddMont (stackXyzzPt st) x2M y2S` when `skipYz = false`, or updates `(X, ZZ)` to its
`(.X, .ZZ)` components when `skipYz = true`. -/
theorem xyzzMadd_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi : Bool} {j raPc : Nat}
    (hj : j < 32) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0xd2)
    (hsp : regs.get .x2 = 0x0efc#32)
    (ha0 : regs.get .x10 = if isHi then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hjSt : st ⟨56, by omega⟩ = BitVec.ofNat 32 j)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let B := evalStack8 st 57 (by omega)
    let bits := combColBits B isHi j
    let idx := combColIdx bits
    let neg := combColNeg bits
    let skipYz := !isHi && decide (j = 0)
    let x2M := evalWords32 (tbl2x4XWords isHi idx)
    let y2M := evalWords32 (tbl2x4YWords isHi idx)
    let y2S := if neg then fpOpp y2M else y2M
    let outPt := xyzzMaddMont (stackXyzzPt st) x2M y2S
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = (if skipYz then 5957 else 8453) →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops (xyzzMaddPcs skipYz)) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ raPc ∧
      (if skipYz then
        slotMod st₁ 0 (by omega) = outPt.X ∧ slotMod st₁ 16 (by omega) = outPt.ZZ
       else stackXyzzPt st₁ = outPt) ∧
      regs₁.get .x2 = 0x0efc#32 ∧ regs₁.get .x1 = BitVec.ofNat 32 raPc ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  obtain ⟨hD2, hD4, hD6, hDa, hDc, hDe, hE0, _⟩ := madd_checks_1
  obtain ⟨h134, h136, _, _, _, _, _, _, _, _, _, _, h158, h15a⟩ := madd_checks_3
  obtain ⟨pD2, pD4, pD6, _⟩ := madd_pcs_pure_1
  obtain ⟨p136, _, _, _, _, _, _, _, _, _, _, p15a⟩ := madd_pcs_pure_3
  let B := evalStack8 st 57 (by omega)
  let bits := combColBits B isHi j
  let idx := combColIdx bits
  let neg := combColNeg bits
  let skipYz := !isHi && decide (j = 0)
  have hxOff : tbl2x4WordOff isHi idx + 8 ≤ 264 := by
    unfold tbl2x4WordOff
    have := idx.isLt
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hyOff : tbl2x4WordOff isHi idx + 8 + 8 ≤ 264 := by
    unfold tbl2x4WordOff
    have := idx.isLt
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hxD2 : execPureBlock regs st 0xd2 [(2, ⟨.ADD .x5 .x0 .x1⟩)] =
      some (regs.set .x5 (BitVec.ofNat 32 raPc), st, [.fetch 0xd2#32 2]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add, hra, List.append_nil]
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hD2 pD2 hD4 pD4 (by decide) hrel₀ _ hxD2
  obtain ⟨cB, shB, rB, eB, relB, hB14, hB15, hB13, hBpr, fifB⟩ :=
    getCol_exec (isHi := isHi) (j := j) (raPc := 0xd6) hj (by decide) (by decide) relA
      (by simp [RegFile.get_set_of_ne, hsp]) (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_same]) hjSt
  have ha2eq : (MemSrc.rodata (tbl2x4WordOff isHi idx) hxOff).baseAddr +
      (32 : Int64).toBitVec.setWidth 32 =
      (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr := by
    simp only [MemSrc.baseAddr, show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * tbl2x4WordOff isHi idx + 32 = 4 * (tbl2x4WordOff isHi idx + 8) by omega]
  have hxD6 : execPureBlock rB st 0xd6 [(4, ⟨.ADDI .x12 .x14 (.int64 32)⟩)] =
      some (rB.set .x12 (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr, st,
        [.fetch 0xd6#32 4]) := by
    simp only [execPureBlock, execPureOp, List.append_nil]
    rw [hB14, ha2eq]
  obtain ⟨cC, shC, eC, relC, fifC⟩ := xyzz_exec_pureBlock (pcEnd := 0xda) relB
    (by decide) (by decide) (by decide) (by decide) hD6 pD6 hxD6
  have hf1C : (shC.fifos.get 1).entries = [] := by rw [fifC, fifB, fifA, hf1]
  obtain ⟨cD1, shD1, eD1, relD1, hf1D1, hoD1⟩ :=
    xyzz_fifoPush_ex (fid := 1) hDa (by decide) (by decide) relC (by simp [hf1C, bioFifoDepth])
  obtain ⟨cD2, shD2, eD2, relD2, hf1D2, hoD2⟩ := xyzz_fifoPush_ex (fid := 1) hDc
    (by decide) (by decide) relD1 (by simp [hf1D1, hf1C, bioFifoDepth])
  obtain ⟨cD3, shD3, eD3, relD3, hf1D3, hoD3⟩ := xyzz_fifoPush_ex (fid := 1) hDe
    (by decide) (by decide) relD2 (by simp [hf1D2, hf1D1, hf1C, bioFifoDepth])
  obtain ⟨cD4, shD4, eD4, relD4, hf1D4, hoD4⟩ := xyzz_fifoPush_ex (fid := 1) hE0
    (by decide) (by decide) relD3 (by simp [hf1D3, hf1D2, hf1D1, hf1C, bioFifoDepth])
  have hf1D4_eq : (shD4.fifos.get 1).entries =
      [(MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr,
       if neg then 1#32 else 0#32,
       if skipYz then 1#32 else 0#32,
       BitVec.ofNat 32 raPc] := by
    rw [hf1D4, hf1D3, hf1D2, hf1D1, hf1C]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, List.nil_append, List.cons_append]
    rw [hB15, hB13, hBpr .x5 (by simp)]
    simp [RegFile.get_set_of_ne, RegFile.get_set_same, neg, skipYz, bits, B]
  have hspD4 : (rB.set .x12 (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr).get .x2 =
      0x0efc#32 := by
    rw [RegFile.get_set_of_ne _ (by decide), hBpr .x2 (by simp)]
    simp [RegFile.get_set_of_ne, hsp]
  have ha4D4 : (rB.set .x12 (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) hyOff).baseAddr).get .x14 =
      (MemSrc.rodata (tbl2x4WordOff isHi idx) hxOff).baseAddr := by
    rw [RegFile.get_set_of_ne _ (by decide), hB14]
  obtain ⟨cE, shE, rE, stE, _, eE, relE, spE, hE0, hE8, hE16, hE24, hE32, hE40, hEhi,
    f0E, f1E, f2E, f3E⟩ :=
    xyzzMadd_part1 hxOff hyOff relD4 hspD4 ha4D4
      (by rw [hoD4 0 (by decide), hoD3 0 (by decide), hoD2 0 (by decide), hoD1 0 (by decide),
        fifC, fifB, fifA, hf0])
      (by rw [hoD4 2 (by decide), hoD3 2 (by decide), hoD2 2 (by decide), hoD1 2 (by decide),
        fifC, fifB, fifA, hf2]) hf1D4_eq
  obtain ⟨cF, shF, rF, stF, _, eF, relF, spF, hF0, hF8, hF16, hF24, hF32, hF40, hF48, hFhi,
    f0F, f2F, hoF⟩ := xyzzMadd_part2 relE spE f0E f2E
  have hf1F : (shF.fifos.get 1).entries =
      (if skipYz then 1#32 else 0#32) :: [BitVec.ofNat 32 raPc] := by
    rw [hoF 1 (by decide) (by decide), f1E]
  obtain ⟨cG, shG, eG, relG, hf1G, hoG⟩ :=
    xyzz_fifoPop_ex (fid := 1) h134 (by decide) (by decide) (by decide) relF hf1F
  have hfd136 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) h136).1
  have htaken : decide ((rF.set .x13 (if skipYz then 1#32 else 0#32)).get .x13 ≠
      (rF.set .x13 (if skipYz then 1#32 else 0#32)).get .x0) = skipYz := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
    cases skipYz <;> decide
  have hbr := ct_step_branch
    (d := ⟨rF.set .x13 (if skipYz then 1#32 else 0#32), mkXyzzKgMem stF, {}⟩)
    (tgt := 0x158) (taken := skipYz) (by decide) (by decide) (by decide) hfd136
    (Or.inr (Or.inl ⟨.x13, .x0, 34, rfl, htaken, by decide⟩))
  have hbrP : checkLeakValidPure [.fetch 0x136#32 2, .branch skipYz] = true :=
    checkLeakValidPure_of_fetch_mem p136 fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · decide
      · rcases List.mem_singleton.mp he with rfl
        trivial
  have hExPre :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec eA eB) eC) (xyzz_one_exec eD1))
      (xyzz_one_exec eD2)) (xyzz_one_exec eD3)) (xyzz_one_exec eD4)) eE) eF) (xyzz_one_exec eG)
  have hAlg := xyzzMadd_seq_eq_xyzzMaddMont (slotMod st 0 (by omega)) (slotMod st 8 (by omega))
    (slotMod st 16 (by omega)) (slotMod st 24 (by omega)) (evalWords32 (tbl2x4XWords isHi idx))
    (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
     else evalWords32 (tbl2x4YWords isHi idx))
  by_cases hsk : skipYz = true
  · have hbr' : CtReach _ ⟨⟨rF.set .x13 (if skipYz then 1#32 else 0#32),
        mkXyzzKgMem stF, {}⟩, Int64.ofNat 0x158⟩ _ := ctReach_cast hbr rfl (by simp [hsk]) rfl
    obtain ⟨cH, shH, eH, relH, fifH⟩ := xyzzExec_of_ctReach relG hbr' hbrP (by decide) (by decide)
    obtain ⟨cJ, shJ, eJ, relJ, hf1J, hoJ⟩ :=
      xyzz_fifoPop_ex (fid := 1) h158 (by decide) (by decide) (by decide) relH (by rw [fifH, hf1G])
    obtain ⟨cK, shK, eK, relK, fifK⟩ := xyzz_exec_ret (pc := 0x15a) (by decide) (by decide)
      hraLt hraEv h15a p15a relJ (by simp [RegFile.get_set_same])
    have hXZZ : slotMod stF 0 (by omega) =
        (xyzzMaddMont (stackXyzzPt st) (evalWords32 (tbl2x4XWords isHi idx))
          (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
           else evalWords32 (tbl2x4YWords isHi idx))).X ∧
        slotMod stF 16 (by omega) =
        (xyzzMaddMont (stackXyzzPt st) (evalWords32 (tbl2x4XWords isHi idx))
          (if neg then fpOpp (evalWords32 (tbl2x4YWords isHi idx))
           else evalWords32 (tbl2x4YWords isHi idx))).ZZ := by
      have hX := congrArg XyzzPt.X hAlg
      have hZZ := congrArg XyzzPt.ZZ hAlg
      dsimp only at hX hZZ
      exact ⟨by rw [hF0, hE0, hE32, hE40]; exact hX, by rw [hF16, hE16, hE32]; exact hZZ⟩
    have eH' : ∀ clks : List (BitVec 30), clks.length = 1 →
        XyzzExec cG shG clks cH shH [] [0x136#32] := fun clks hcl => by
      simpa only [fetchPcsOfLeak] using eH clks (by simpa [fetchPcsOfLeak] using hcl)
    have hExAll :=
      xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec hExPre eH') (xyzz_one_exec eJ)) eK
    have hsk' : (!isHi && decide (j = 0)) = true := hsk
    exact ⟨cK, shK, (rF.set .x13 (if skipYz then 1#32 else 0#32)).set .x1 (BitVec.ofNat 32 raPc),
      stF, _,
      fun clks hcl => by
        rw [hsk'] at hcl ⊢
        simpa only [xyzzMaddPcs, ↓reduceIte, blockPcs, List.map,
          List.nil_append, List.append_nil, List.append_assoc,
          List.cons_append] using hExAll clks hcl,
      relK, by rw [hsk']; simpa only [↓reduceIte] using hXZZ,
      by simp [RegFile.get_set_of_ne, spF], by simp [RegFile.get_set_same],
      fun i hi => by rw [hFhi i hi, hEhi i hi],
      by rw [fifK, hoJ 0 (by decide), fifH, hoG 0 (by decide), f0F],
      by rw [fifK, hf1J],
      by rw [fifK, hoJ 2 (by decide), fifH, hoG 2 (by decide), f2F],
      by rw [fifK, hoJ 3 (by decide), fifH, hoG 3 (by decide), hoF 3 (by decide) (by decide),
        f3E, hoD4 3 (by decide), hoD3 3 (by decide), hoD2 3 (by decide), hoD1 3 (by decide),
        fifC, fifB, fifA]⟩
  · have hskF : skipYz = false := Bool.eq_false_iff.mpr hsk
    have hsk' : (!isHi && decide (j = 0)) = false := hskF
    have hbr' : CtReach _ ⟨⟨rF.set .x13 (if skipYz then 1#32 else 0#32),
        mkXyzzKgMem stF, {}⟩, Int64.ofNat 0x138⟩ _ := ctReach_cast hbr rfl (by simp [hskF]) rfl
    obtain ⟨cH, shH, eH, relH, fifH⟩ := xyzzExec_of_ctReach relG hbr' hbrP (by decide) (by decide)
    obtain ⟨cI, shI, rI, stI, _, eI, relI, spI, hIPt, hIhi, f0I, f2I, hoI⟩ :=
      xyzzMadd_tail relH (by simp [RegFile.get_set_of_ne, spF])
        (by rw [fifH, hoG 0 (by decide), f0F]) (by rw [fifH, hoG 2 (by decide), f2F])
    obtain ⟨cJ, shJ, eJ, relJ, hf1J, hoJ⟩ := xyzz_fifoPop_ex (fid := 1) h158
      (by decide) (by decide) (by decide) relI (by rw [hoI 1 (by decide) (by decide), fifH, hf1G])
    obtain ⟨cK, shK, eK, relK, fifK⟩ := xyzz_exec_ret (pc := 0x15a) (by decide) (by decide)
      hraLt hraEv h15a p15a relJ (by simp [RegFile.get_set_same])
    have eH' : ∀ clks : List (BitVec 30), clks.length = 1 →
        XyzzExec cG shG clks cH shH [] [0x136#32] := fun clks hcl => by
      simpa only [fetchPcsOfLeak] using eH clks (by simpa [fetchPcsOfLeak] using hcl)
    have hExAll :=
      xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec hExPre eH') eI)
        (xyzz_one_exec eJ)) eK
    exact ⟨cK, shK, rI.set .x1 (BitVec.ofNat 32 raPc), stI, _,
      fun clks hcl => by
        rw [hsk'] at hcl ⊢
        simpa only [xyzzMaddPcs, Bool.false_eq_true, ↓reduceIte, blockPcs, List.map,
          List.nil_append, List.append_nil, List.append_assoc,
          List.cons_append] using hExAll clks hcl,
      relK, by
        rw [hsk']; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hIPt, hF0, hF8, hF16, hF24, hF32, hF40, hF48, hE0, hE8, hE16, hE24, hE32, hE40]
        exact hAlg,
      by simp [RegFile.get_set_of_ne, spI], by simp [RegFile.get_set_same],
      fun i hi => by rw [hIhi i hi, hFhi i hi, hEhi i hi],
      by rw [fifK, hoJ 0 (by decide), f0I], by rw [fifK, hf1J],
      by rw [fifK, hoJ 2 (by decide), f2I],
      by rw [fifK, hoJ 3 (by decide), hoI 3 (by decide) (by decide), fifH, hoG 3 (by decide),
        hoF 3 (by decide) (by decide), f3E, hoD4 3 (by decide), hoD3 3 (by decide),
        hoD2 3 (by decide), hoD1 3 (by decide), fifC, fifB, fifA]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
