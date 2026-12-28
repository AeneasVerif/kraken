/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.XyzzCallKit
import Kraken.RISCV.Regs

/-!
# XYZZ Point Doubling (`xyzz_dbl`, `0x54..0xd2`)

Exact 7,968-step 100% constant-time `XyzzExec` specification for `xyzz_dbl` (`0x54..0xd2`,
18 field calls), proving the updated 4-slot XYZZ tuple `(X, Y, ZZ, ZZZ)` equals `xyzzDblMont`
mod `p256` while preserving `sp`, `ra`, `st[56..64]` (`j, B`), and all FIFOs.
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

/-! ## 1. Algebraic Equivalence with `xyzzDblMont` -/

/-- `xyzz_dbl` computes `M = (X + ZZ) * (3*(X - ZZ))` and `X3 = (M^2 - S) - S`, matching
`xyzzDblMont` on every component mod `p256`. -/
theorem xyzzDbl_seq_eq_xyzzDblMont (X Y ZZ ZZZ : Nat) :
    let u := fpAdd Y Y
    let v := montSqr u
    let w := montMul u v
    let zzz3 := montMul ZZZ w
    let yw := montMul Y w
    let xPzz := fpAdd X ZZ
    let xMzz := fpSub X ZZ
    let zz3 := montMul ZZ v
    let s := montMul v X
    let xMzz2 := fpAdd xMzz xMzz
    let xMzz3 := fpAdd xMzz xMzz2
    let m := montMul xPzz xMzz3
    let m2 := montSqr m
    let x3a := fpSub m2 s
    let x3 := fpSub x3a s
    let sMx3 := fpSub s x3
    let ms := montMul sMx3 m
    let y3 := fpSub ms yw
    (⟨x3, y3, zz3, zzz3⟩ : XyzzPt) = xyzzDblMont ⟨X, Y, ZZ, ZZZ⟩ := by
  dsimp only [xyzzDblMont]
  refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    exact eq_of_toFpD_eq (Nat.mod_lt _ p256_pos') (Nat.mod_lt _ p256_pos')
      (by simp only [toFpD_add, toFpD_sub, toFpD_montMul, toFpD_montSqr]; grobner)

/-! ## 2. Instruction Specs, Static Checks & PC Trace (`0x54..0xd2`) -/

noncomputable def dblPre1 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 32)⟩),
   (2, ⟨.ADD .x12 .x0 .x11⟩)]
noncomputable def dblPre2 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 128)⟩)]
noncomputable def dblPre3 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre4 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 96)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def dblPre5 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def dblPre6 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADD .x11 .x0 .x2⟩),
   (2, ⟨.ADDI .x12 .x2 (.int64 64)⟩)]
noncomputable def dblPre7 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x11 .x0 .x2⟩),
   (2, ⟨.ADDI .x12 .x2 (.int64 64)⟩)]
noncomputable def dblPre8 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 64)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre9 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def dblPre10 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 192)⟩),
   (2, ⟨.ADD .x12 .x0 .x11⟩)]
noncomputable def dblPre11 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 192)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩),
   (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def dblPre12 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 128)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 192)⟩)]
noncomputable def dblPre13 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 128)⟩)]
noncomputable def dblPre14 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x2⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre15 : List (Nat × Instr) :=
  [(2, ⟨.ADD .x11 .x0 .x2⟩), (2, ⟨.ADDI .x12 .x2 (.int64 160)⟩)]
noncomputable def dblPre16 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 160)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩),
   (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def dblPre17 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x12 .x2 (.int64 128)⟩)]
noncomputable def dblPre18 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 32)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 160)⟩),
   (2, ⟨.ADD .x12 .x0 .x10⟩)]

private theorem dbl_checks_1 :
    checkBioIoOp 0x54 2 (.ADD .x17 .x0 .x1) = true ∧
    checkHalfSpecs 0x56 dblPre1 = true ∧
      checkHalfSpecs 0x5c [(2, ⟨.JAL .x1 (.int64 1312)⟩)] = true ∧
    checkHalfSpecs 0x5e dblPre2 = true ∧ checkHalfSpecs 0x62 [(2, ⟨.JAL .x1 (.int64 466)⟩)] = true ∧
    checkHalfSpecs 0x64 dblPre3 = true ∧ checkHalfSpecs 0x68 [(2, ⟨.JAL .x1 (.int64 466)⟩)] = true ∧
    checkHalfSpecs 0x6a dblPre4 = true ∧ checkHalfSpecs 0x6e [(2, ⟨.JAL .x1 (.int64 460)⟩)] = true ∧
    checkHalfSpecs 0x70 dblPre5 = true ∧ checkHalfSpecs 0x74 [(2, ⟨.JAL .x1 (.int64 454)⟩)] = true ∧
    checkHalfSpecs 0x76 dblPre6 = true ∧
      checkHalfSpecs 0x7c [(2, ⟨.JAL .x1 (.int64 1280)⟩)] = true ∧
    checkHalfSpecs 0x7e dblPre7 = true ∧
      checkHalfSpecs 0x84 [(2, ⟨.JAL .x1 (.int64 1336)⟩)] = true ∧
    checkHalfSpecs 0x86 dblPre8 = true ∧ checkHalfSpecs 0x8a [(2, ⟨.JAL .x1 (.int64 432)⟩)] = true ∧
    checkHalfSpecs 0x8c dblPre9 = true ∧
      checkHalfSpecs 0x90 [(2, ⟨.JAL .x1 (.int64 426)⟩)] = true := by
  decide +kernel

private theorem dbl_checks_2 :
    checkHalfSpecs 0x92 dblPre10 = true ∧
      checkHalfSpecs 0x98 [(2, ⟨.JAL .x1 (.int64 1252)⟩)] = true ∧
    checkHalfSpecs 0x9a dblPre11 = true ∧
      checkHalfSpecs 0xa0 [(2, ⟨.JAL .x1 (.int64 1244)⟩)] = true ∧
    checkHalfSpecs 0xa2 dblPre12 = true ∧
      checkHalfSpecs 0xa6 [(2, ⟨.JAL .x1 (.int64 404)⟩)] = true ∧
    checkHalfSpecs 0xa8 dblPre13 = true ∧
      checkHalfSpecs 0xac [(2, ⟨.JAL .x1 (.int64 392)⟩)] = true ∧
    checkHalfSpecs 0xae dblPre14 = true ∧
      checkHalfSpecs 0xb2 [(2, ⟨.JAL .x1 (.int64 1290)⟩)] = true ∧
    checkHalfSpecs 0xb4 dblPre15 = true ∧
      checkHalfSpecs 0xb8 [(2, ⟨.JAL .x1 (.int64 1284)⟩)] = true ∧
    checkHalfSpecs 0xba dblPre16 = true ∧
      checkHalfSpecs 0xc0 [(2, ⟨.JAL .x1 (.int64 1276)⟩)] = true ∧
    checkHalfSpecs 0xc2 dblPre17 = true ∧
      checkHalfSpecs 0xc4 [(2, ⟨.JAL .x1 (.int64 374)⟩)] = true ∧
    checkHalfSpecs 0xc6 dblPre18 = true ∧
      checkHalfSpecs 0xcc [(2, ⟨.JAL .x1 (.int64 1264)⟩)] = true ∧
    checkBioIoOp 0xce 2 (.ADD .x1 .x0 .x17) = true ∧
    checkHalfSpecs 0xd0 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem dbl_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x56 dblPre1) = true ∧ checkPcsValidPureFast [0x5c] = true ∧
    checkPcsValidPureFast (blockPcs 0x5e dblPre2) = true ∧ checkPcsValidPureFast [0x62] = true ∧
    checkPcsValidPureFast (blockPcs 0x64 dblPre3) = true ∧ checkPcsValidPureFast [0x68] = true ∧
    checkPcsValidPureFast (blockPcs 0x6a dblPre4) = true ∧ checkPcsValidPureFast [0x6e] = true ∧
    checkPcsValidPureFast (blockPcs 0x70 dblPre5) = true ∧ checkPcsValidPureFast [0x74] = true ∧
    checkPcsValidPureFast (blockPcs 0x76 dblPre6) = true ∧ checkPcsValidPureFast [0x7c] = true ∧
    checkPcsValidPureFast (blockPcs 0x7e dblPre7) = true ∧ checkPcsValidPureFast [0x84] = true ∧
    checkPcsValidPureFast (blockPcs 0x86 dblPre8) = true ∧ checkPcsValidPureFast [0x8a] = true ∧
    checkPcsValidPureFast (blockPcs 0x8c dblPre9) = true ∧ checkPcsValidPureFast [0x90] = true ∧
    checkPcsValidPureFast (blockPcs 0x92 dblPre10) = true ∧ checkPcsValidPureFast [0x98] = true ∧
    checkPcsValidPureFast (blockPcs 0x9a dblPre11) = true ∧ checkPcsValidPureFast [0xa0] = true ∧
    checkPcsValidPureFast (blockPcs 0xa2 dblPre12) = true ∧ checkPcsValidPureFast [0xa6] = true ∧
    checkPcsValidPureFast (blockPcs 0xa8 dblPre13) = true ∧ checkPcsValidPureFast [0xac] = true ∧
    checkPcsValidPureFast (blockPcs 0xae dblPre14) = true ∧ checkPcsValidPureFast [0xb2] = true ∧
    checkPcsValidPureFast (blockPcs 0xb4 dblPre15) = true ∧ checkPcsValidPureFast [0xb8] = true ∧
    checkPcsValidPureFast (blockPcs 0xba dblPre16) = true ∧ checkPcsValidPureFast [0xc0] = true ∧
    checkPcsValidPureFast (blockPcs 0xc2 dblPre17) = true ∧ checkPcsValidPureFast [0xc4] = true ∧
    checkPcsValidPureFast (blockPcs 0xc6 dblPre18) = true ∧ checkPcsValidPureFast [0xcc] = true ∧
    checkPcsValidPureFast [0xd0] = true := by decide +kernel

/-- Secret-independent PC trace of `xyzz_dbl` part 1 (`0x56..0x92`, 5,010 steps). -/
noncomputable def xyzzDblPart1Pcs : List (BitVec 32) :=
  (((blockPcs 0x56 dblPre1).map (BitVec.ofNat 32) ++ [0x5c#32]) ++ feAddPcs) ++
  (((blockPcs 0x5e dblPre2).map (BitVec.ofNat 32) ++ [0x62#32]) ++ feSqrPcs) ++
  (((blockPcs 0x64 dblPre3).map (BitVec.ofNat 32) ++ [0x68#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x6a dblPre4).map (BitVec.ofNat 32) ++ [0x6e#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x70 dblPre5).map (BitVec.ofNat 32) ++ [0x74#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x76 dblPre6).map (BitVec.ofNat 32) ++ [0x7c#32]) ++ feAddPcs) ++
  (((blockPcs 0x7e dblPre7).map (BitVec.ofNat 32) ++ [0x84#32]) ++ feSubPcs) ++
  (((blockPcs 0x86 dblPre8).map (BitVec.ofNat 32) ++ [0x8a#32]) ++ feMulIpPcs) ++
  (((blockPcs 0x8c dblPre9).map (BitVec.ofNat 32) ++ [0x90#32]) ++ feMulIpPcs)

/-- Secret-independent PC trace of `xyzz_dbl` part 2 (`0x92..0xce`, 2,955 steps). -/
noncomputable def xyzzDblPart2Pcs : List (BitVec 32) :=
  (((blockPcs 0x92 dblPre10).map (BitVec.ofNat 32) ++ [0x98#32]) ++ feAddPcs) ++
  (((blockPcs 0x9a dblPre11).map (BitVec.ofNat 32) ++ [0xa0#32]) ++ feAddPcs) ++
  (((blockPcs 0xa2 dblPre12).map (BitVec.ofNat 32) ++ [0xa6#32]) ++ feMulIpPcs) ++
  (((blockPcs 0xa8 dblPre13).map (BitVec.ofNat 32) ++ [0xac#32]) ++ feSqrPcs) ++
  (((blockPcs 0xae dblPre14).map (BitVec.ofNat 32) ++ [0xb2#32]) ++ feSubPcs) ++
  (((blockPcs 0xb4 dblPre15).map (BitVec.ofNat 32) ++ [0xb8#32]) ++ feSubPcs) ++
  (((blockPcs 0xba dblPre16).map (BitVec.ofNat 32) ++ [0xc0#32]) ++ feSubPcs) ++
  (((blockPcs 0xc2 dblPre17).map (BitVec.ofNat 32) ++ [0xc4#32]) ++ feMulIpPcs) ++
  (((blockPcs 0xc6 dblPre18).map (BitVec.ofNat 32) ++ [0xcc#32]) ++ feSubPcs)

/-- Exact secret-independent PC trace of `xyzz_dbl` (`0x54..0xd2`, 7,968 steps). -/
noncomputable def xyzzDblPcs : List (BitVec 32) :=
  [0x54#32] ++ xyzzDblPart1Pcs ++ xyzzDblPart2Pcs ++ [0xce#32, 0xd0#32]

theorem xyzzDblPcs_length : xyzzDblPcs.length = 7968 := by
  simp only [xyzzDblPcs, xyzzDblPart1Pcs, xyzzDblPart2Pcs, List.length_append, List.length_map,
    blockPcs_length, List.length_cons, List.length_nil, feAddPcs_length, feSubPcs_length,
    feMulIpPcs_length, feSqrPcs_length, dblPre1, dblPre2, dblPre3, dblPre4, dblPre5, dblPre6,
    dblPre7, dblPre8, dblPre9, dblPre10, dblPre11, dblPre12, dblPre13, dblPre14, dblPre15,
    dblPre16, dblPre17, dblPre18]

/-! ## 3. Part 1 (`0x56..0x92`), Part 2 (`0x92..0xce`), and Full `xyzzDbl_exec` -/

private theorem evalStack8_mod_eq (st : Fin 65 → BitVec 32) (s : Nat) (h : s + 8 ≤ 65) :
    evalStack8 st s h % p256 = slotMod st s h := rfl

local macro "dbl_pre" pre:ident : tactic =>
  `(tactic| (
    simp only [$pre:ident, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, ne_eq, reduceCtorEq,
      not_false_eq_true, *]
    exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same, MemSrc.baseAddr, *]⟩))

local macro "c_add" dst:term "," s1:term "," s2:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feAdd (dst := $dst) (src1 := $s1) (src2 := $s2) (pcJal := $jal) (imm := $imm)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k $p $j $q (by decide) $rel (by dbl_pre $pre) $f0 $f2)

local macro "c_sub" dst:term "," s1:term "," s2:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feSub (dst := $dst) (s1 := .stack $s1 (by omega)) (s2 := .stack $s2 (by omega))
      (pcJal := $jal) (imm := $imm) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) $k $p $j $q (by decide) $rel (by dbl_pre $pre) $f0 $f2)

local macro "c_sqr" dst:term "," src:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feSqr (dst := $dst) (src := $src) (pcJal := $jal) (imm := $imm)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k $p $j $q (by decide) $rel (by dbl_pre $pre) $f0 $f2)

local macro "c_mulip" dst:term "," s2:term "," jal:term "," imm:term ","
    k:ident "," p:ident "," j:ident "," q:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feMulIp (dst := $dst) (s2 := .stack $s2 (by omega)) (pcJal := $jal) (imm := $imm)
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k $p $j $q (by decide) $rel (by dbl_pre $pre) $f0 $f2)

private theorem xyzzDbl_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x56) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let X := slotMod st 0 (by omega)
    let Y := slotMod st 8 (by omega)
    let ZZ := slotMod st 16 (by omega)
    let ZZZ := slotMod st 24 (by omega)
    let u := fpAdd Y Y
    let v := montSqr u
    let w := montMul u v
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 5010 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzDblPart1Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0x92 ∧ r₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 8 (by omega) = montMul Y w ∧
      slotMod st₁ 16 (by omega) = montMul ZZ v ∧
      slotMod st₁ 24 (by omega) = montMul ZZZ w ∧
      slotMod st₁ 32 (by omega) = fpAdd X ZZ ∧
      slotMod st₁ 40 (by omega) = montMul v X ∧
      slotMod st₁ 48 (by omega) = fpSub X ZZ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨_, k1, j1, k2, j2, k3, j3, k4, j4, k5, j5, k6, j6, k7, j7, k8, j8, k9, j9⟩ :=
    dbl_checks_1
  obtain ⟨p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6, p7, q7, p8, q8, p9, q9, _⟩ :=
    dbl_pcs_pure
  obtain ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, _, m1, d1, hi1, f0_1, f2_1, ho1⟩ :=
    c_add 32, 8, 8, 0x5c, 1312, k1, p1, j1, q1, hrel, dblPre1, hf0, hf2
  obtain ⟨c2, sh2, r2, st2, _, e2, rel2, sp2, _, m2, d2, hi2, f0_2, f2_2, ho2⟩ :=
    c_sqr 40, 32, 0x62, 466, k2, p2, j2, q2, rel1, dblPre2, f0_1, f2_1
  obtain ⟨c3, sh3, r3, st3, _, e3, rel3, sp3, _, m3, d3, hi3, f0_3, f2_3, ho3⟩ :=
    c_mulip 32, 40, 0x68, 466, k3, p3, j3, q3, rel2, dblPre3, f0_2, f2_2
  obtain ⟨c4, sh4, r4, st4, _, e4, rel4, sp4, _, m4, d4, hi4, f0_4, f2_4, ho4⟩ :=
    c_mulip 24, 32, 0x6e, 460, k4, p4, j4, q4, rel3, dblPre4, f0_3, f2_3
  obtain ⟨c5, sh5, r5, st5, _, e5, rel5, sp5, _, m5, d5, hi5, f0_5, f2_5, ho5⟩ :=
    c_mulip 8, 32, 0x74, 454, k5, p5, j5, q5, rel4, dblPre5, f0_4, f2_4
  obtain ⟨c6, sh6, r6, st6, _, e6, rel6, sp6, _, m6, d6, hi6, f0_6, f2_6, ho6⟩ :=
    c_add 32, 0, 16, 0x7c, 1280, k6, p6, j6, q6, rel5, dblPre6, f0_5, f2_5
  obtain ⟨c7, sh7, r7, st7, e7, rel7, sp7, _, m7, d7, hi7, f0_7, f2_7, ho7⟩ :=
    c_sub 48, 0, 16, 0x84, 1336, k7, p7, j7, q7, rel6, dblPre7, f0_6, f2_6
  obtain ⟨c8, sh8, r8, st8, _, e8, rel8, sp8, _, m8, d8, hi8, f0_8, f2_8, ho8⟩ :=
    c_mulip 16, 40, 0x8a, 432, k8, p8, j8, q8, rel7, dblPre8, f0_7, f2_7
  obtain ⟨c9, sh9, r9, st9, _, e9, rel9, sp9, _, m9, d9, hi9, f0_9, f2_9, ho9⟩ :=
    c_mulip 40, 0, 0x90, 426, k9, p9, j9, q9, rel8, dblPre9, f0_8, f2_8
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m3 m4 m5 m7 m8 m9
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e1 e2) e3) e4) e5) e6) e7) e8) e9
  refine ⟨c9, sh9, r9, st9, _,
    fun clks hcl => by simpa only [xyzzDblPart1Pcs, List.append_assoc] using hExAll clks hcl,
    rel9, sp9, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi9 i hi, hi8 i hi, hi7 i hi, hi6 i hi, hi5 i hi, hi4 i hi, hi3 i hi,
      hi2 i hi, hi1 i hi],
    f0_9, f2_9, fun fid h0 h2 => by rw [ho9 fid h0 h2, ho8 fid h0 h2, ho7 fid h0 h2,
      ho6 fid h0 h2, ho5 fid h0 h2, ho4 fid h0 h2, ho3 fid h0 h2, ho2 fid h0 h2, ho1 fid h0 h2]⟩ <;>
    simp (discharger := omega) only [d9, d8, d7, d6, d5, d4, d3, d2, d1, m9, m8, m7, m6, m5, m4,
      m3, m2, m1]

private theorem xyzzDbl_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel : XyzzRel c₀ sh₀ regs st 0x92) (hsp : regs.get .x2 = 0x0efc#32)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    let yw := slotMod st 8 (by omega)
    let zz3 := slotMod st 16 (by omega)
    let zzz3 := slotMod st 24 (by omega)
    let xPzz := slotMod st 32 (by omega)
    let s := slotMod st 40 (by omega)
    let xMzz := slotMod st 48 (by omega)
    let m := montMul xPzz (fpAdd xMzz (fpAdd xMzz xMzz))
    let x3 := fpSub (fpSub (montSqr m) s) s
    let y3 := fpSub (montMul (fpSub s x3) m) yw
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 2955 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzDblPart2Pcs) ∧
      XyzzRel c₁ sh₁ r₁ st₁ 0xce ∧ r₁.get .x2 = 0x0efc#32 ∧
      stackXyzzPt st₁ = ⟨x3, y3, zz3, zzz3⟩ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨k10, j10, k11, j11, k12, j12, k13, j13, k14, j14, k15, j15, k16, j16, k17, j17,
    k18, j18, _⟩ := dbl_checks_2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    p10, q10, p11, q11, p12, q12, p13, q13, p14, q14, p15, q15, p16, q16, p17, q17,
    p18, q18, _⟩ := dbl_pcs_pure
  obtain ⟨c10, sh10, r10, st10, _, e10, rel10, sp10, _, m10, d10, hi10, f0_10, f2_10, ho10⟩ :=
    c_add 0, 48, 48, 0x98, 1252, k10, p10, j10, q10, hrel, dblPre10, hf0, hf2
  obtain ⟨c11, sh11, r11, st11, _, e11, rel11, sp11, _, m11, d11, hi11, f0_11, f2_11, ho11⟩ :=
    c_add 48, 48, 0, 0xa0, 1244, k11, p11, j11, q11, rel10, dblPre11, f0_10, f2_10
  obtain ⟨c12, sh12, r12, st12, _, e12, rel12, sp12, _, m12, d12, hi12, f0_12, f2_12, ho12⟩ :=
    c_mulip 32, 48, 0xa6, 404, k12, p12, j12, q12, rel11, dblPre12, f0_11, f2_11
  obtain ⟨c13, sh13, r13, st13, _, e13, rel13, sp13, a0_13, m13, d13, hi13, f0_13, f2_13, ho13⟩ :=
    c_sqr 0, 32, 0xac, 392, k13, p13, j13, q13, rel12, dblPre13, f0_12, f2_12
  obtain ⟨c14, sh14, r14, st14, e14, rel14, sp14, a0_14, m14, d14, hi14, f0_14, f2_14, ho14⟩ :=
    c_sub 0, 0, 40, 0xb2, 1290, k14, p14, j14, q14, rel13, dblPre14, f0_13, f2_13
  obtain ⟨c15, sh15, r15, st15, e15, rel15, sp15, _, m15, d15, hi15, f0_15, f2_15, ho15⟩ :=
    c_sub 0, 0, 40, 0xb8, 1284, k15, p15, j15, q15, rel14, dblPre15, f0_14, f2_14
  obtain ⟨c16, sh16, r16, st16, e16, rel16, sp16, a0_16, m16, d16, hi16, f0_16, f2_16, ho16⟩ :=
    c_sub 40, 40, 0, 0xc0, 1276, k16, p16, j16, q16, rel15, dblPre16, f0_15, f2_15
  obtain ⟨c17, sh17, r17, st17, _, e17, rel17, sp17, _, m17, d17, hi17, f0_17, f2_17, ho17⟩ :=
    c_mulip 40, 32, 0xc4, 374, k17, p17, j17, q17, rel16, dblPre17, f0_16, f2_16
  obtain ⟨c18, sh18, r18, st18, e18, rel18, sp18, _, m18, d18, hi18, f0_18, f2_18, ho18⟩ :=
    c_sub 8, 40, 8, 0xcc, 1264, k18, p18, j18, q18, rel17, dblPre18, f0_17, f2_17
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m12 m14 m15 m16 m17 m18
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e10 e11) e12) e13) e14) e15) e16) e17) e18
  refine ⟨c18, sh18, r18, st18, _,
    fun clks hcl => by simpa only [xyzzDblPart2Pcs, List.append_assoc] using hExAll clks hcl,
    rel18, sp18, ?_,
    fun i hi => by rw [hi18 i hi, hi17 i hi, hi16 i hi, hi15 i hi, hi14 i hi, hi13 i hi,
      hi12 i hi, hi11 i hi, hi10 i hi],
    f0_18, f2_18, fun fid h0 h2 => by rw [ho18 fid h0 h2, ho17 fid h0 h2, ho16 fid h0 h2,
      ho15 fid h0 h2, ho14 fid h0 h2, ho13 fid h0 h2, ho12 fid h0 h2, ho11 fid h0 h2,
      ho10 fid h0 h2]⟩
  unfold stackXyzzPt
  refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (discharger := omega) only [d18, d17, d16, d15, d14, d13, d12, d11, d10,
      m18, m17, m16, m15, m14, m13, m12, m11, m10]

/-- Full `XyzzExec` spec for `xyzz_dbl` (`0x54..0xd2`, 7,968 steps, 100% constant-time):
replaces `(X, Y, ZZ, ZZZ)` with `xyzzDblMont (stackXyzzPt st)` mod `p256`, preserving `sp`, `ra`,
`st[56..64]` (`j, B`), and all FIFOs. -/
theorem xyzzDbl_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {raPc : Nat}
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x54)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 7968 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops xyzzDblPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ raPc ∧
      stackXyzzPt st₁ = xyzzDblMont (stackXyzzPt st) ∧
      regs₁.get .x2 = 0x0efc#32 ∧ regs₁.get .x1 = BitVec.ofNat 32 raPc ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  obtain ⟨h54, _⟩ := dbl_checks_1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hce, hd0⟩ := dbl_checks_2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pd0⟩ := dbl_pcs_pure
  obtain ⟨cA, shA, eA, relA, hf1A, hoA⟩ := xyzz_fifoPush_ex (fid := 1) h54 (by decide)
    (by decide) hrel₀ (by simp [hf1, bioFifoDepth])
  obtain ⟨cB, shB, rB, stB, _, eB, relB, hBsp, hB8, hB16, hB24, hB32, hB40, hB48,
    hBhi, hf0B, hf2B, hoB⟩ := xyzzDbl_part1 relA hsp (by rw [hoA 0 (by decide), hf0])
      (by rw [hoA 2 (by decide), hf2])
  obtain ⟨cC, shC, rC, stC, _, eC, relC, hCsp, hCPt, hChi, hf0C, hf2C, hoC⟩ :=
    xyzzDbl_part2 relB hBsp hf0B hf2B
  have hf1C : (shC.fifos.get 1).entries = [BitVec.ofNat 32 raPc] := by
    rw [hoC 1 (by decide) (by decide), hoB 1 (by decide) (by decide), hf1A, hf1, hra]
    rfl
  obtain ⟨cD, shD, eD, relD, hf1D, hoD⟩ := xyzz_fifoPop_ex (fid := 1)
    hce (by decide) (by decide) (by decide) relC hf1C
  obtain ⟨cE, shE, eE, relE, fifE⟩ := xyzz_exec_ret (pc := 0xd0) (by decide) (by decide) hraLt hraEv
    hd0 pd0 relD (by simp [RegFile.get_set_same])
  have hPtEq : stackXyzzPt stC = xyzzDblMont (stackXyzzPt st) := by
    rw [hCPt, hB8, hB16, hB24, hB32, hB40, hB48]
    exact xyzzDbl_seq_eq_xyzzDblMont (slotMod st 0 _) (slotMod st 8 _)
      (slotMod st 16 _) (slotMod st 24 _)
  have hExAll :=
    xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
      (xyzz_one_exec eA) eB) eC) (xyzz_one_exec eD)) eE
  exact ⟨cE, shE, rC.set .x1 (BitVec.ofNat 32 raPc), stC, _,
    fun clks hcl => by
      simpa only [xyzzDblPcs, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
        using hExAll clks hcl,
    relE, hPtEq,
    by simp [RegFile.get_set_of_ne, hCsp], by simp [RegFile.get_set_same],
    fun i hi => by rw [hChi i hi, hBhi i hi],
    by rw [fifE, hoD 0 (by decide), hf0C], by rw [fifE, hf1D],
    by rw [fifE, hoD 2 (by decide), hf2C],
    by rw [fifE, hoD 3 (by decide), hoC 3 (by decide) (by decide),
        hoB 3 (by decide) (by decide), hoA 3 (by decide)]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
