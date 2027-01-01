/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MainPhase1Prologue
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrGetCol
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.XyzzCallKit
import Kraken.RISCV.Regs

/-!
# Phase-1 Step-0 `xyzz_mmadd` (`0x78a..0x808`, 5,417 Steps)

Exact constant-time `XyzzExec` specification **`p1_mmadd_exec`** for the Step-0 comb
`xyzz_mmadd` initialization (`0x78a -> 0x808`, 5,417 steps), computing
`xyzzToMont (xyzzMmadd x1 y1 x2 y2)` into `(X, Y, ZZ, ZZZ)` from `tbl_2x4` at column `j = 31`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `j = 31` Positive-Sign Lemma & `xyzz_mmadd` Montgomery Equivalence -/

theorem combColNeg_hi31_false_of_lt {k' : Nat} (hk' : k' < 2 ^ 256) :
    combColNeg (combColBits (combBits 256 k') true 31) = false := by
  unfold combColNeg combColBits combBits
  simp only [↓reduceIte, Nat.shiftRight_eq_div_pow]
  have hdiv : (k' / 2 + 2 ^ 255) / 2 ^ 255 = 1 := by omega
  have h1 : 256 - 1 = 255 := rfl
  have h2 : 192 + 32 + 31 = 255 := rfl
  rw [h1, h2, hdiv]
  have hb2 : ((k' / 2 + 2 ^ 255) / 2 ^ (128 + 32 + 31)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb1 : ((k' / 2 + 2 ^ 255) / 2 ^ (64 + 32 + 31)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb0 : ((k' / 2 + 2 ^ 255) / 2 ^ (32 + 31)) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize ((k' / 2 + 2 ^ 255) / 2 ^ (128 + 32 + 31)) % 2 = b2 at hb2 ⊢
  generalize ((k' / 2 + 2 ^ 255) / 2 ^ (64 + 32 + 31)) % 2 = b1 at hb1 ⊢
  generalize ((k' / 2 + 2 ^ 255) / 2 ^ (32 + 31)) % 2 = b0 at hb0 ⊢
  clear hk' hdiv h1 h2
  simp only [beq_eq_false_iff_ne]
  omega

private theorem toFpD_toMont (x : Nat) : toFpD (toMont x) = toFpD x * toFpD p256R := by
  apply Fin.ext
  simp only [toFpD, toMont, Fin.val_mul, Nat.mul_mod, Nat.mod_mod]

private theorem toFpD_R_mul_RInv : toFpD p256R * toFpD p256RInv = 1 := by
  apply Fin.ext
  have h1 : (p256R * p256RInv) % p256 = 1 := p256R_mul_RInv
  have h2 : (1 : Fin p256).val = 1 := by decide
  rw [h2]
  simpa [toFpD, Fin.val_mul, Nat.mul_mod] using h1

private theorem toFpD_fpMul (a b : Nat) : toFpD (fpMul a b) = toFpD a * toFpD b := by
  apply Fin.ext
  simp [toFpD, fpMul, Fin.val_mul, Nat.mul_mod]

private theorem toFpD_fpSqr (a : Nat) : toFpD (fpSqr a) = toFpD a * toFpD a :=
  toFpD_fpMul a a

theorem mmadd_seq_eq_xyzzToMont (x1 y1 x2 y2 : Nat) :
    let x1M := toMont x1
    let y1M := toMont y1
    let x2M := toMont x2
    let y2M := toMont y2
    let t0 := fpSub x2M x1M
    let t1 := fpSub y2M y1M
    let zz := montSqr t0
    let zzz := montMul t0 zz
    let t2 := montMul zz x1M
    let x3 := fpSub (fpSub (fpSub (montSqr t1) zzz) t2) t2
    let t2' := fpSub t2 x3
    let t1' := montMul t1 t2'
    let yTmp := montMul zzz y1M
    let y3 := fpSub t1' yTmp
    (⟨x3, y3, zz, zzz⟩ : XyzzPt) = xyzzToMont (xyzzMmadd x1 y1 x2 y2) := by
  dsimp only
  have _ := toFpD_R_mul_RInv
  unfold xyzzToMont xyzzMmadd
  dsimp only
  refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    exact eq_of_toFpD_eq (Nat.mod_lt _ p256_pos') (Nat.mod_lt _ p256_pos')
      (by
        simp only [toFpD_add, toFpD_sub, toFpD_montMul, toFpD_montSqr, toFpD_toMont,
          toFpD_fpMul, toFpD_fpSqr]
        grobner)

/-! ## 2. Instruction Specs, Static Checks & PC Traces (`0x78a..0x808`) -/

noncomputable
def mmPre3 : List (Nat × Instr) := [(2, ⟨.ADDI .x10 .x2 (.int64 0xa0)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩)]
noncomputable def mmPre4 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 0x40)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0x80)⟩)]
noncomputable def mmPre5 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 0x60)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0x80)⟩),
   (2, ⟨.ADDI .x12 .x2 (.int64 0x40)⟩)]
noncomputable def mmPre6 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 0xc0)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0x40)⟩)]
noncomputable
def mmPre7 : List (Nat × Instr) := [(2, ⟨.ADD .x10 .x0 .x2⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0xa0)⟩)]
noncomputable
def mmPre8 : List (Nat × Instr) := [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 0x60)⟩)]
noncomputable
def mmPre9 : List (Nat × Instr) := [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 0xc0)⟩)]
noncomputable
def mmPre10 : List (Nat × Instr) := [(2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADDI .x12 .x2 (.int64 0xc0)⟩)]
noncomputable def mmPre11 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 0xc0)⟩), (2, ⟨.ADD .x11 .x0 .x10⟩), (2, ⟨.ADD .x12 .x0 .x2⟩)]
noncomputable def mmPre12 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 0xa0)⟩), (2, ⟨.ADDI .x12 .x2 (.int64 0xc0)⟩)]
noncomputable def mmPre13 : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x10 .x2 (.int64 0x20)⟩), (2, ⟨.ADDI .x11 .x2 (.int64 0x60)⟩)]
noncomputable
def mmPre14 : List (Nat × Instr) := [(2, ⟨.ADDI .x11 .x2 (.int64 0xa0)⟩), (2, ⟨.ADD .x12 .x0 .x10⟩)]

private theorem mm_checks_1 :
    checkHalfSpecs 0x78a [(2, ⟨.ADDI .x10 .x0 (.int64 1)⟩)] = true ∧
    checkHalfSpecs 0x78c [(2, ⟨.JAL .x1 (.int64 (-1924))⟩)] = true ∧
    checkBioIoOp 0x78e 2 (.ADD (fifoReg 1) .x0 .x14) = true ∧
    checkHalfSpecs 0x790 [(2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)] = true ∧
    checkHalfSpecs 0x792 [(2, ⟨.JAL .x1 (.int64 (-1930))⟩)] = true ∧
    checkBioIoOp 0x794 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x796 [(2, ⟨.ADD .x11 .x0 .x14⟩), (4, ⟨.ADDI .x13 .x14 (.int64 32)⟩)] = true ∧
    checkBioIoOp 0x79c 2 (.ADD (fifoReg 1) .x0 .x13) = true ∧
    checkBioIoOp 0x79e 2 (.ADD (fifoReg 1) .x0 .x15) = true ∧
    checkHalfSpecs 0x7a0 [(4, ⟨.ADDI .x13 .x12 (.int64 32)⟩)] = true ∧
    checkBioIoOp 0x7a4 2 (.ADD (fifoReg 1) .x0 .x13) = true ∧
    checkBioIoOp 0x7a6 2 (.ADD (fifoReg 1) .x0 .x12) = true ∧
    checkBioIoOp 0x7a8 2 (.ADD (fifoReg 1) .x0 .x13) = true := by decide +kernel

private theorem mm_checks_2 :
    checkHalfSpecs 0x7aa [(2, ⟨.ADDI .x10 .x2 (.int64 0x80)⟩)] = true ∧
    checkHalfSpecs 0x7ac [(2, ⟨.JAL .x1 (.int64 (-496))⟩)] = true ∧
    checkHalfSpecs 0x7ae [(2, ⟨.ADDI .x10 .x2 (.int64 0xa0)⟩)] = true ∧
    checkBioIoOp 0x7b0 2 (.ADD .x11 .x0 (fifoReg 1)) = true ∧
    checkBioIoOp 0x7b2 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x7b4 [(2, ⟨.JAL .x1 (.int64 (-312))⟩)] = true ∧
    checkHalfSpecs 0x7b6 mmPre3 = true ∧
    checkBioIoOp 0x7ba 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x7bc [(2, ⟨.JAL .x1 (.int64 (-512))⟩)] = true ∧
    checkHalfSpecs 0x7be mmPre4 = true ∧
    checkHalfSpecs 0x7c2 [(2, ⟨.JAL .x1 (.int64 (-1422))⟩)] = true ∧
    checkHalfSpecs 0x7c4 mmPre5 = true ∧
    checkHalfSpecs 0x7ca [(2, ⟨.JAL .x1 (.int64 (-1422))⟩)] = true := by decide +kernel

private theorem mm_checks_3 :
    checkHalfSpecs 0x7cc mmPre6 = true ∧
    checkBioIoOp 0x7d0 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x7d2 [(2, ⟨.JAL .x1 (.int64 (-1430))⟩)] = true ∧
    checkHalfSpecs 0x7d4 mmPre7 = true ∧
    checkHalfSpecs 0x7d8 [(2, ⟨.JAL .x1 (.int64 (-1444))⟩)] = true ∧
    checkHalfSpecs 0x7da mmPre8 = true ∧
    checkHalfSpecs 0x7de [(2, ⟨.JAL .x1 (.int64 (-546))⟩)] = true ∧
    checkHalfSpecs 0x7e0 mmPre9 = true ∧
    checkHalfSpecs 0x7e4 [(2, ⟨.JAL .x1 (.int64 (-552))⟩)] = true ∧
    checkHalfSpecs 0x7e6 mmPre10 = true ∧
    checkHalfSpecs 0x7ea [(2, ⟨.JAL .x1 (.int64 (-558))⟩)] = true := by decide +kernel

private theorem mm_checks_4 :
    checkHalfSpecs 0x7ec mmPre11 = true ∧
    checkHalfSpecs 0x7f2 [(2, ⟨.JAL .x1 (.int64 (-566))⟩)] = true ∧
    checkHalfSpecs 0x7f4 mmPre12 = true ∧
    checkHalfSpecs 0x7f8 [(2, ⟨.JAL .x1 (.int64 (-1470))⟩)] = true ∧
    checkHalfSpecs 0x7fa mmPre13 = true ∧
    checkBioIoOp 0x7fe 2 (.ADD .x12 .x0 (fifoReg 1)) = true ∧
    checkHalfSpecs 0x800 [(2, ⟨.JAL .x1 (.int64 (-1476))⟩)] = true ∧
    checkHalfSpecs 0x802 mmPre14 = true ∧
    checkHalfSpecs 0x806 [(2, ⟨.JAL .x1 (.int64 (-586))⟩)] = true := by decide +kernel

private theorem mm_pcs_pure_1 :
    checkPcsValidPureFast [0x78a, 0x78c, 0x790, 0x792, 0x796, 0x798, 0x7a0, 0x7aa, 0x7ac, 0x7ae,
      0x7b4, 0x7b6, 0x7b8, 0x7bc, 0x7be, 0x7c0, 0x7c2, 0x7c4, 0x7c6, 0x7c8, 0x7ca] = true := by
  decide +kernel

private theorem mm_pcs_pure_2 :
    checkPcsValidPureFast [0x7cc, 0x7ce, 0x7d2, 0x7d4, 0x7d6, 0x7d8, 0x7da, 0x7dc, 0x7de, 0x7e0,
      0x7e2, 0x7e4, 0x7e6, 0x7e8, 0x7ea, 0x7ec, 0x7ee, 0x7f0, 0x7f2, 0x7f4, 0x7f6, 0x7f8, 0x7fa,
      0x7fc, 0x800, 0x802, 0x804, 0x806] = true := by decide +kernel

theorem checkHalfSpecs_nil (pc : Nat) : checkHalfSpecs pc [] = true := by
  unfold checkHalfSpecs
  cases p256_1core_xyzz_kg.textHalfwords.drop (pc / 2) <;> rfl

theorem xyzz_exec_cast {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {n n' : Nat} {ops : List BioIoOp} {pcs pcs' : List (BitVec 32)}
    (h : ∀ clks : List (BitVec 30), clks.length = n → XyzzExec c₀ sh₀ clks c₁ sh₁ ops pcs)
    (hn : n' = n) (hp : pcs = pcs') :
    ∀ clks : List (BitVec 30), clks.length = n' → XyzzExec c₀ sh₀ clks c₁ sh₁ ops pcs' :=
  fun clks hcl => hp ▸ h clks (hcl.trans hn)

theorem pure_sublist {xs ys : List Nat}
    (h : checkPcsValidPureFast ys = true)
    (hsub : xs.all (fun x => ys.contains x) = true) :
    checkPcsValidPureFast xs = true := by
  rw [checkPcsValidPureFast, List.all_eq_true] at h ⊢
  rw [List.all_eq_true] at hsub
  exact fun x hx => h x (List.contains_iff_mem.mp (hsub x hx))

noncomputable def mmaddPart1aPcs : List (BitVec 32) :=
  [0x78a#32, 0x78c#32] ++ getColPcs ++ [0x78e#32, 0x790#32, 0x792#32] ++ getColPcs ++
  [0x794#32, 0x796#32, 0x798#32, 0x79c#32, 0x79e#32, 0x7a0#32, 0x7a4#32, 0x7a6#32, 0x7a8#32]

noncomputable def mmaddPart1bPcs : List (BitVec 32) :=
  [0x7aa#32, 0x7ac#32] ++ feSubPcs ++
  [0x7ae#32, 0x7b0#32, 0x7b2#32, 0x7b4#32] ++ feCnegPPcs ++
  [0x7b6#32, 0x7b8#32, 0x7ba#32, 0x7bc#32] ++ feSubPcs ++
  [0x7be#32, 0x7c0#32, 0x7c2#32] ++ feSqrPcs ++
  [0x7c4#32, 0x7c6#32, 0x7c8#32, 0x7ca#32] ++ feMulPcs

noncomputable def mmaddPart1Pcs : List (BitVec 32) := mmaddPart1aPcs ++ mmaddPart1bPcs

noncomputable def mmaddPart2Pcs : List (BitVec 32) :=
  [0x7cc#32, 0x7ce#32, 0x7d0#32, 0x7d2#32] ++ feMulPcs ++
  [0x7d4#32, 0x7d6#32, 0x7d8#32] ++ feSqrPcs ++
  [0x7da#32, 0x7dc#32, 0x7de#32] ++ feSubPcs ++
  [0x7e0#32, 0x7e2#32, 0x7e4#32] ++ feSubPcs ++
  [0x7e6#32, 0x7e8#32, 0x7ea#32] ++ feSubPcs ++
  [0x7ec#32, 0x7ee#32, 0x7f0#32, 0x7f2#32] ++ feSubPcs ++
  [0x7f4#32, 0x7f6#32, 0x7f8#32] ++ feMulIpPcs ++
  [0x7fa#32, 0x7fc#32, 0x7fe#32, 0x800#32] ++ feMulPcs ++
  [0x802#32, 0x804#32, 0x806#32] ++ feSubPcs

noncomputable def p1MmaddPcs : List (BitVec 32) := mmaddPart1Pcs ++ mmaddPart2Pcs

theorem mmaddPart1aPcs_length : mmaddPart1aPcs.length = 118 := by
  simp only [mmaddPart1aPcs, List.length_append, List.length_cons, List.length_nil,
    getColPcs_length]

theorem mmaddPart1bPcs_length : mmaddPart1bPcs.length = 1764 := by
  simp only [mmaddPart1bPcs, List.length_append, List.length_cons, List.length_nil,
    feSubPcs_length, feCnegPPcs_length, feSqrPcs_length, feMulPcs_length]

theorem mmaddPart1Pcs_length : mmaddPart1Pcs.length = 1882 := by
  simp only [mmaddPart1Pcs, List.length_append, mmaddPart1aPcs_length, mmaddPart1bPcs_length]

theorem mmaddPart2Pcs_length : mmaddPart2Pcs.length = 3534 := by
  simp only [mmaddPart2Pcs, List.length_append, List.length_cons, List.length_nil,
    feMulPcs_length, feSqrPcs_length, feSubPcs_length, feMulIpPcs_length]

theorem p1MmaddPcs_length : p1MmaddPcs.length = 5416 := by
  simp only [p1MmaddPcs, List.length_append, mmaddPart1Pcs_length, mmaddPart2Pcs_length]

/-! ## 3. Step-0 `xyzz_mmadd` Part 1 (`0x78a..0x7cc`) & Part 2 (`0x7cc..0x808`) -/

private noncomputable def tblXSrc (isHi : Bool) (idx : Fin 8) : MemSrc :=
  .rodata (tbl2x4WordOff isHi idx) (by
    unfold tbl2x4WordOff; have := idx.isLt
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)

private noncomputable def tblYSrc (isHi : Bool) (idx : Fin 8) : MemSrc :=
  .rodata (tbl2x4WordOff isHi idx + 8) (by
    unfold tbl2x4WordOff; have := idx.isLt
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)

private theorem tblX_add32 (isHi : Bool) (idx : Fin 8) :
    (tblXSrc isHi idx).baseAddr + 32#32 = (tblYSrc isHi idx).baseAddr := by
  simp only [tblXSrc, tblYSrc, MemSrc.baseAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold tbl2x4WordOff
  have := idx.isLt
  cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem evalStack8_mod_eq (st : Fin 65 → BitVec 32) (s : Nat) (h : s + 8 ≤ 65) :
    evalStack8 st s h % p256 = slotMod st s h := rfl

local macro "mm_pre" pre:ident : tactic =>
  `(tactic| (
    simp only [$pre:ident, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, ne_eq, reduceCtorEq,
      not_false_eq_true, *]
    exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same, MemSrc.baseAddr, *]⟩))

local macro "mm_sub" dst:term "," s1:term "," s2:term "," pc0:term "," jal:term "," imm:term ","
    k:ident "," j:ident "," hp:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feSub (dst := $dst) (s1 := .stack $s1 (by decide)) (s2 := .stack $s2 (by decide))
      (pc0 := $pc0) (pcJal := $jal) (imm := $imm) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) $k (pure_sublist $hp (by decide)) $j (pure_sublist $hp (by decide))
      (by decide) $rel (by mm_pre $pre) $f0 $f2)

local macro "mm_sqr" dst:term "," src:term "," pc0:term "," jal:term "," imm:term ","
    k:ident "," j:ident "," hp:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feSqr (dst := $dst) (src := $src) (pc0 := $pc0) (pcJal := $jal) (imm := $imm)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k (pure_sublist $hp (by decide)) $j (pure_sublist $hp (by decide))
      (by decide) $rel (by mm_pre $pre) $f0 $f2)

local macro "mm_mulip" dst:term "," s2:term "," pc0:term "," jal:term "," imm:term ","
    k:ident "," j:ident "," hp:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feMulIp (dst := $dst) (s2 := .stack $s2 (by decide)) (pc0 := $pc0) (pcJal := $jal)
      (imm := $imm) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      $k (pure_sublist $hp (by decide)) $j (pure_sublist $hp (by decide))
      (by decide) $rel (by mm_pre $pre) $f0 $f2)

local macro "mm_mul" dst:term "," s1:term "," s2:term "," pc0:term "," jal:term "," imm:term ","
    k:ident "," j:ident "," hp:ident "," rel:ident "," pre:ident "," f0:ident ","
    f2:ident : term =>
  `(xyzz_call_feMul (dst := $dst) (src1 := $s1) (s2 := .stack $s2 (by decide)) (pc0 := $pc0)
      (pcJal := $jal) (imm := $imm) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) $k (pure_sublist $hp (by decide)) $j (pure_sublist $hp (by decide))
      (by decide) $rel (by mm_pre $pre) $f0 $f2)

private theorem mmadd_part1a {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x78a)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hj : st ⟨56, by decide⟩ = BitVec.ofNat 32 31)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let B := evalStack8 st 57 (by decide)
    let idx1 := combColIdx (combColBits B true 31)
    let idx2 := combColIdx (combColBits B false 31)
    let neg2 := combColNeg (combColBits B false 31)
    let sX1 := tblXSrc true idx1
    let sY1 := tblYSrc true idx1
    let sX2 := tblXSrc false idx2
    let sY2 := tblYSrc false idx2
    ∃ c₁ sh₁ regs₁ ops,
      (∀ clks : List (BitVec 30), clks.length = mmaddPart1aPcs.length →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops mmaddPart1aPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st 0x7aa ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      regs₁.get .x11 = sX2.baseAddr ∧
      regs₁.get .x12 = sX1.baseAddr ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries =
        [sY2.baseAddr, (if neg2 then 1#32 else 0#32), sY1.baseAddr, sX1.baseAddr, sY1.baseAddr] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  obtain ⟨k8a, j8c, k8e, k90, j92, k94, k96, k9c, k9e, ka0, ka4, ka6, ka8⟩ := mm_checks_1
  have hp1 := mm_pcs_pure_1
  let B := evalStack8 st 57 (by decide)
  let idx1 := combColIdx (combColBits B true 31)
  let idx2 := combColIdx (combColBits B false 31)
  let neg2 := combColNeg (combColBits B false 31)
  let sX1 := tblXSrc true idx1
  let sY1 := tblYSrc true idx1
  let sX2 := tblXSrc false idx2
  let sY2 := tblYSrc false idx2
  have h32i : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  obtain ⟨cA, shA, eA, relA, fA⟩ := xyzz_setup_and_jal (pc0 := 0x78a) (pcJal := 0x78c)
    (tgt := 0x8) (imm := -1924) (r1 := regs.set .x10 1#32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k8a (pure_sublist hp1 (by decide)) j8c (pure_sublist hp1 (by decide)) (by decide) hrel₀
    [.fetch 0x78a#32 2] (by simp [execPureBlock, execPureOp, RegFile.get_x0])
  obtain ⟨cB, shB, rB, eB, relB, hB14, _, _, hBpres, fB⟩ :=
    getCol_exec (isHi := true) (j := 31) (raPc := 0x78e) (by decide) (by decide) (by decide)
      relA (by simp [RegFile.get_set_of_ne, hsp])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_same]) hj
  have hB14' : rB.get .x14 = sX1.baseAddr := hB14
  obtain ⟨cC, shC, eC, relC, hf1C, hoC⟩ :=
    xyzz_fifoPush_ex (fid := 1) k8e (by decide) (by decide) relB
      (by simp [fB, fA, hf1, bioFifoDepth])
  obtain ⟨cD, shD, eD, relD, fD⟩ := xyzz_setup_and_jal (pc0 := 0x790) (pcJal := 0x792)
    (tgt := 0x8) (imm := -1930) (r1 := rB.set .x10 0#32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    k90 (pure_sublist hp1 (by decide)) j92 (pure_sublist hp1 (by decide))
    (by decide) relC [.fetch 0x790#32 2] (by simp [execPureBlock, execPureOp, RegFile.get_x0])
  have hBsp : rB.get .x2 = 0x0efc#32 := by
    rw [hBpres .x2 (by simp)]
    simp [RegFile.get_set_of_ne, hsp]
  obtain ⟨cE, shE, rE, eE, relE, hE14, hE15, _, hEpres, fE⟩ :=
    getCol_exec (isHi := false) (j := 31) (raPc := 0x794) (by decide) (by decide) (by decide)
      relD (by simp [RegFile.get_set_of_ne, hBsp])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_same]) hj
  have hE14' : rE.get .x14 = sX2.baseAddr := hE14
  have hEsp : rE.get .x2 = 0x0efc#32 := by
    rw [hEpres .x2 (by simp)]
    simp [RegFile.get_set_of_ne, hBsp]
  obtain ⟨cF, shF, eF, relF, hf1F, hoF⟩ := xyzz_fifoPop_ex (fid := 1) k94
    (by decide) (by decide) (by decide) relE (by rw [fE, fD, hf1C, fB, fA, hf1, hB14']; rfl)
  let rF := rE.set .x12 sX1.baseAddr
  have hx96 : execPureBlock rF st 0x796
      [(2, ⟨.ADD .x11 .x0 .x14⟩), (4, ⟨.ADDI .x13 .x14 (.int64 32)⟩)] =
      some ((rF.set .x11 sX2.baseAddr).set .x13 sY2.baseAddr, st,
        [.fetch 0x796#32 2, .fetch 0x798#32 4]) := by
    simp only [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add,
      RegFile.get_set_of_ne, rF, hE14', h32i, tblX_add32, ne_eq, reduceCtorEq, not_false_eq_true,
      List.append_nil, List.cons_append, List.nil_append, sX2, sY2]
  obtain ⟨cG, shG, eG, relG, fG⟩ := xyzz_exec_pureBlock (pcEnd := 0x79c) relF
    (by decide) (by decide) (by decide) (by decide) k96 (pure_sublist hp1 (by decide)) hx96
  obtain ⟨cH, shH, eH, relH, hf1H, hoH⟩ :=
    xyzz_fifoPush_ex (fid := 1) k9c (by decide) (by decide) relG (by simp [fG, hf1F, bioFifoDepth])
  obtain ⟨cI, shI, eI, relI, hf1I, hoI⟩ := xyzz_fifoPush_ex (fid := 1) k9e
    (by decide) (by decide) relH (by simp [hf1H, fG, hf1F, bioFifoDepth])
  let rG := (rF.set .x11 sX2.baseAddr).set .x13 sY2.baseAddr
  have hxA0 : execPureBlock rG st 0x7a0 [(4, ⟨.ADDI .x13 .x12 (.int64 32)⟩)] =
      some (rG.set .x13 sY1.baseAddr, st, [.fetch 0x7a0#32 4]) := by
    simp only [execPureBlock, execPureOp, rG, rF, RegFile.get_set_of_ne, RegFile.get_set_same,
      h32i, tblX_add32, ne_eq, reduceCtorEq, not_false_eq_true, List.append_nil, sX1, sY1]
  obtain ⟨cJ, shJ, eJ, relJ, fJ⟩ := xyzz_exec_pureBlock (pcEnd := 0x7a4) relI
    (by decide) (by decide) (by decide) (by decide) ka0 (pure_sublist hp1 (by decide)) hxA0
  obtain ⟨cK, shK, eK, relK, hf1K, hoK⟩ := xyzz_fifoPush_ex (fid := 1) ka4
    (by decide) (by decide) relJ (by simp [fJ, hf1I, hf1H, fG, hf1F, bioFifoDepth])
  obtain ⟨cL, shL, eL, relL, hf1L, hoL⟩ := xyzz_fifoPush_ex (fid := 1) ka6
    (by decide) (by decide) relK (by simp [hf1K, fJ, hf1I, hf1H, fG, hf1F, bioFifoDepth])
  obtain ⟨cM, shM, eM, relM, hf1M, hoM⟩ := xyzz_fifoPush_ex (fid := 1) ka8
    (by decide) (by decide) relL (by simp [hf1L, hf1K, fJ, hf1I, hf1H, fG, hf1F, bioFifoDepth])
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec eA eB) (xyzz_one_exec eC)) eD) eE) (xyzz_one_exec eF)) eG)
    (xyzz_one_exec eH)) (xyzz_one_exec eI)) eJ) (xyzz_one_exec eK)) (xyzz_one_exec eL))
    (xyzz_one_exec eM)
  have hEx := xyzz_exec_cast eAll (n' := mmaddPart1aPcs.length) (pcs' := mmaddPart1aPcs)
    (by simp only [mmaddPart1aPcs_length, List.length_cons, List.length_nil])
    (by simp only [mmaddPart1aPcs, List.append_assoc, List.cons_append, List.nil_append,
      blockPcs, List.map_cons, List.map_nil])
  exact ⟨cM, shM, rG.set .x13 sY1.baseAddr, _, hEx, relM,
    by simp [rG, rF, RegFile.get_set_of_ne, hEsp],
    by simp only [rG, rF, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true]; rfl,
    by simp only [rG, rF, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
      not_false_eq_true]; rfl,
    by rw [hoM 0 (by decide), hoL 0 (by decide), hoK 0 (by decide), fJ, hoI 0 (by decide),
      hoH 0 (by decide), fG, hoF 0 (by decide), fE, fD, hoC 0 (by decide), fB, fA, hf0],
    by
      rw [hf1M, hf1L, hf1K, fJ, hf1I, hf1H, fG, hf1F]
      simp only [rG, rF, RegFile.get_set_same, RegFile.get_set_of_ne, hE15, ne_eq,
        reduceCtorEq, not_false_eq_true, List.nil_append, List.cons_append]; rfl,
    by rw [hoM 2 (by decide), hoL 2 (by decide), hoK 2 (by decide), fJ, hoI 2 (by decide),
      hoH 2 (by decide), fG, hoF 2 (by decide), fE, fD, hoC 2 (by decide), fB, fA, hf2],
    by rw [hoM 3 (by decide), hoL 3 (by decide), hoK 3 (by decide), fJ, hoI 3 (by decide),
      hoH 3 (by decide), fG, hoF 3 (by decide), fE, fD, hoC 3 (by decide), fB, fA]⟩

private theorem mmadd_part1b {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {idx1 idx2 : Fin 8} {neg2 : Bool}
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x7aa)
    (hsp : regs.get .x2 = 0x0efc#32)
    (h11 : regs.get .x11 = (tblXSrc false idx2).baseAddr)
    (h12 : regs.get .x12 = (tblXSrc true idx1).baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries =
      [(tblYSrc false idx2).baseAddr, (if neg2 then 1#32 else 0#32),
       (tblYSrc true idx1).baseAddr, (tblXSrc true idx1).baseAddr, (tblYSrc true idx1).baseAddr])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let x1M := evalWords32 (tbl2x4XWords true idx1)
    let y1M := evalWords32 (tbl2x4YWords true idx1)
    let x2M := evalWords32 (tbl2x4XWords false idx2)
    let y2S := if neg2 then fpOpp (evalWords32 (tbl2x4YWords false idx2))
               else evalWords32 (tbl2x4YWords false idx2)
    let h := fpSub x2M x1M
    let r := fpSub y2S y1M
    let hh := montSqr h
    let hhh := montMul h hh
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = mmaddPart1bPcs.length →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops mmaddPart1bPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x7cc ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 32 (by decide) = h ∧
      slotMod st₁ 40 (by decide) = r ∧
      slotMod st₁ 16 (by decide) = hh ∧
      slotMod st₁ 24 (by decide) = hhh ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [(tblXSrc true idx1).baseAddr, (tblYSrc true idx1).baseAddr] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  obtain ⟨k1, j1, kae, kb0, kb2, j2, k3, kba, j3, k4, j4, k5, j5⟩ := mm_checks_2
  have hp1 := mm_pcs_pure_1
  have htbl1 := tbl2x4_entry_spec true idx1
  have htbl2 := tbl2x4_entry_spec false idx2
  let sX1 := tblXSrc true idx1
  let sY1 := tblYSrc true idx1
  let sX2 := tblXSrc false idx2
  let sY2 := tblYSrc false idx2
  have h80i : (0x80 : Int64).toBitVec.setWidth 32 = 0x80#32 := by decide
  obtain ⟨c1, sh1, r1, st1, e1, rel1, sp1, _, m1, d1, hi1, f0_1, f2_1, ho1⟩ :=
    xyzz_call_feSub (dst := 32) (s1 := sX2) (s2 := sX1) (pc0 := 0x7aa) (pcJal := 0x7ac)
      (imm := -496) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      k1 (pure_sublist hp1 (by decide)) j1 (pure_sublist hp1 (by decide)) (by decide) hrel₀
      (by
        simp only [execPureBlock, execPureOp, hsp, h80i, List.append_nil]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp], by simp [RegFile.get_set_same],
          by simp [RegFile.get_set_of_ne, h11, sX2], by simp [RegFile.get_set_of_ne, h12, sX1]⟩)
      hf0 hf2
  have hxAE : execPureBlock r1 st1 0x7ae [(2, ⟨.ADDI .x10 .x2 (.int64 0xa0)⟩)] =
      some (r1.set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 40)), st1, [.fetch 0x7ae#32 2]) := by
    simp only [execPureBlock, execPureOp, sp1, List.append_nil]
    rfl
  obtain ⟨c1a, sh1a, e1a, rel1a, f1a⟩ := xyzz_exec_pureBlock (pcEnd := 0x7b0) rel1
    (by decide) (by decide) (by decide) (by decide) kae (pure_sublist hp1 (by decide)) hxAE
  obtain ⟨c1b, sh1b, e1b, rel1b, hf1_1b, ho1b⟩ := xyzz_fifoPop_ex (fid := 1) kb0
    (by decide) (by decide) (by decide) rel1a (by rw [f1a, ho1 1 (by decide) (by decide), hf1])
  obtain ⟨c1c, sh1c, e1c, rel1c, hf1_1c, ho1c⟩ :=
    xyzz_fifoPop_ex (fid := 1) kb2 (by decide) (by decide) (by decide) rel1b hf1_1b
  have hsY2ev : sY2.eval st1 = evalWords32 (tbl2x4YWords false idx2) :=
    memSrc_eval_tbl2x4Y st1 false idx2 _
  obtain ⟨c2, sh2, r2, st2, e2, rel2, sp2, _, m2, d2, hi2, f2⟩ :=
    xyzz_call_feCnegP_jal (dst := 40) (s := sY2) (neg := neg2) (pcJal := 0x7b4) (imm := -312)
      (by decide) (by trivial) (by rw [hsY2ev]; exact htbl2.2.2.1) (by decide) (by decide)
      j2 (pure_sublist hp1 (by decide)) (by decide) rel1c
      (by simp [RegFile.get_set_of_ne, sp1]) (by simp [RegFile.get_set_of_ne, RegFile.get_set_same])
      (by simp [RegFile.get_set_of_ne, RegFile.get_set_same, sY2]) (by simp [RegFile.get_set_same])
  have hxB6 : execPureBlock r2 st2 0x7b6 mmPre3 =
      some ((r2.set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 40))).set .x11
        (0x0efc#32 + BitVec.ofNat 32 (4 * 40)), st2, [.fetch 0x7b6#32 2, .fetch 0x7b8#32 2]) := by
    simp only [mmPre3, execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add,
      sp2, List.append_nil, List.cons_append]
    rfl
  obtain ⟨c2a, sh2a, e2a, rel2a, f2a⟩ := xyzz_exec_pureBlock (pcEnd := 0x7ba) rel2
    (by decide) (by decide) (by decide) (by decide) k3 (pure_sublist hp1 (by decide)) hxB6
  obtain ⟨c2b, sh2b, e2b, rel2b, hf1_2b, ho2b⟩ :=
    xyzz_fifoPop_ex (fid := 1) kba (by decide) (by decide) (by decide) rel2a
      (by rw [f2a, f2, hf1_1c])
  obtain ⟨c3, sh3, r3, st3, e3, rel3, sp3, _, m3, d3, hi3, f0_3, f2_3, ho3⟩ :=
    xyzz_call_feSub (dst := 40) (s1 := .stack 40 (by decide)) (s2 := sY1)
      (pc0 := 0x7bc) (pcJal := 0x7bc) (setup := []) (imm := -512)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (checkHalfSpecs_nil 0x7bc) rfl j3 (pure_sublist hp1 (by decide)) (by decide) rel2b
      (by
        simp only [execPureBlock]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp2],
          by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
          by simp [RegFile.get_set_of_ne, RegFile.get_set_same, MemSrc.baseAddr],
          by simp [RegFile.get_set_same, sY1]⟩)
      (by rw [ho2b 0 (by decide), f2a, f2, ho1c 0 (by decide), ho1b 0 (by decide), f1a, f0_1])
      (by rw [ho2b 2 (by decide), f2a, f2, ho1c 2 (by decide), ho1b 2 (by decide), f1a, f2_1])
  obtain ⟨c4, sh4, r4, st4, _, e4, rel4, sp4, _, m4, d4, hi4, f0_4, f2_4, ho4⟩ :=
    mm_sqr 16, 32, 0x7be, 0x7c2, -1422, k4, j4, hp1, rel3, mmPre4, f0_3, f2_3
  obtain ⟨c5, sh5, r5, st5, _, e5, rel5, sp5, _, m5, d5, hi5, f0_5, f2_5, ho5⟩ :=
    mm_mul 24, 32, 16, 0x7c4, 0x7ca, -1422, k5, j5, hp1, rel4, mmPre5, f0_4, f2_4
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m3 m5
  dsimp only [sX1, sX2, sY1, sY2, tblXSrc, tblYSrc] at m1 m2 m3
  rw [memSrc_eval_tbl2x4X st false idx2, memSrc_eval_tbl2x4X st true idx1,
    Nat.mod_eq_of_lt htbl2.1, Nat.mod_eq_of_lt htbl1.1] at m1
  rw [memSrc_eval_tbl2x4Y st1 false idx2 _] at m2
  rw [memSrc_eval_tbl2x4Y st2 true idx1 _, Nat.mod_eq_of_lt htbl1.2.2.1] at m3
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec e1 e1a) (xyzz_one_exec e1b))
    (xyzz_one_exec e1c)) e2) e2a) (xyzz_one_exec e2b)) e3) (xyzz_seq_exec e4 e5)
  have hEx := xyzz_exec_cast eAll (n' := mmaddPart1bPcs.length) (pcs' := mmaddPart1bPcs)
    (by simp only [mmaddPart1bPcs_length, List.length_cons, List.length_nil, mmPre3, mmPre4,
      mmPre5])
    (by simp only [mmaddPart1bPcs, List.append_assoc, List.cons_append, List.nil_append, blockPcs,
      List.map_cons, List.map_nil, mmPre3, mmPre4, mmPre5])
  refine ⟨c5, sh5, r5, st5, _, hEx, rel5, sp5, ?_, ?_, ?_, ?_,
    fun i hi => by rw [hi5 i hi, hi4 i hi, hi3 i hi, hi2 i hi, hi1 i hi],
    f0_5,
    by rw [ho5 1 (by decide) (by decide), ho4 1 (by decide) (by decide),
      ho3 1 (by decide) (by decide), hf1_2b],
    f2_5,
    by rw [ho5 3 (by decide) (by decide), ho4 3 (by decide) (by decide),
      ho3 3 (by decide) (by decide), ho2b 3 (by decide), f2a, f2, ho1c 3 (by decide),
      ho1b 3 (by decide), f1a, ho1 3 (by decide) (by decide)]⟩ <;>
    simp (discharger := omega) only [d5, d4, d3, d2, m5, m4, m3, m2, m1]

private theorem mmadd_part1 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x78a)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hj : st ⟨56, by decide⟩ = BitVec.ofNat 32 31)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let B := evalStack8 st 57 (by decide)
    let idx1 := combColIdx (combColBits B true 31)
    let idx2 := combColIdx (combColBits B false 31)
    let neg2 := combColNeg (combColBits B false 31)
    let x1M := evalWords32 (tbl2x4XWords true idx1)
    let y1M := evalWords32 (tbl2x4YWords true idx1)
    let x2M := evalWords32 (tbl2x4XWords false idx2)
    let y2S := if neg2 then fpOpp (evalWords32 (tbl2x4YWords false idx2))
               else evalWords32 (tbl2x4YWords false idx2)
    let h := fpSub x2M x1M
    let r := fpSub y2S y1M
    let hh := montSqr h
    let hhh := montMul h hh
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 1882 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops mmaddPart1Pcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x7cc ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      slotMod st₁ 32 (by decide) = h ∧
      slotMod st₁ 40 (by decide) = r ∧
      slotMod st₁ 16 (by decide) = hh ∧
      slotMod st₁ 24 (by decide) = hhh ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [(tblXSrc true idx1).baseAddr, (tblYSrc true idx1).baseAddr] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  obtain ⟨cA, shA, rA, _, eA, relA, spA, h11A, h12A, f0A, f1A, f2A, f3A⟩ :=
    mmadd_part1a hrel₀ hsp hj hf0 hf1 hf2
  obtain ⟨cB, shB, rB, stB, _, eB, relB, spB, h32, h40, h16, h24, hiB, f0B, f1B, f2B, f3B⟩ :=
    mmadd_part1b (idx1 := combColIdx (combColBits (evalStack8 st 57 (by decide)) true 31))
      (idx2 := combColIdx (combColBits (evalStack8 st 57 (by decide)) false 31))
      (neg2 := combColNeg (combColBits (evalStack8 st 57 (by decide)) false 31))
      relA spA h11A h12A f0A f1A f2A
  exact ⟨cB, shB, rB, stB, _,
    xyzz_exec_cast (xyzz_seq_exec eA eB) (by rw [mmaddPart1aPcs_length, mmaddPart1bPcs_length]) rfl,
    relB, spB, h32, h40, h16, h24, hiB, f0B, f1B, f2B, f3B.trans f3A⟩

private theorem mmadd_part2 {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {idx1 : Fin 8} {h r : Nat}
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x7cc)
    (hsp : regs.get .x2 = 0x0efc#32)
    (_h32 : slotMod st 32 (by decide) = h) (h40 : slotMod st 40 (by decide) = r)
    (h16 : slotMod st 16 (by decide) = montSqr h)
    (h24 : slotMod st 24 (by decide) = montMul h (montSqr h))
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries =
      [(tblXSrc true idx1).baseAddr, (tblYSrc true idx1).baseAddr])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let x1M := evalWords32 (tbl2x4XWords true idx1)
    let y1M := evalWords32 (tbl2x4YWords true idx1)
    let zz := montSqr h
    let zzz := montMul h zz
    let t2 := montMul zz x1M
    let x3 := fpSub (fpSub (fpSub (montSqr r) zzz) t2) t2
    let y3 := fpSub (montMul r (fpSub t2 x3)) (montMul zzz y1M)
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 3534 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops mmaddPart2Pcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x808 ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      stackXyzzPt st₁ = ⟨x3, y3, zz, zzz⟩ ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  obtain ⟨k6, kd0, j6, k7, j7, k8, j8, k9, j9, k10, j10⟩ := mm_checks_3
  obtain ⟨k11, j11, k12, j12, k13, kfe, j13, k14, j14⟩ := mm_checks_4
  have hp2 := mm_pcs_pure_2
  have htbl1 := tbl2x4_entry_spec true idx1
  let sX1 := tblXSrc true idx1
  let sY1 := tblYSrc true idx1
  have hxCC : execPureBlock regs st 0x7cc mmPre6 =
      some ((regs.set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 48))).set .x11
        (0x0efc#32 + BitVec.ofNat 32 (4 * 16)), st, [.fetch 0x7cc#32 2, .fetch 0x7ce#32 2]) := by
    simp only [mmPre6, execPureBlock, execPureOp, RegFile.get_set_of_ne, hsp, ne_eq, reduceCtorEq,
      not_false_eq_true, List.append_nil, List.cons_append, List.nil_append]
    rfl
  obtain ⟨c6a, sh6a, e6a, rel6a, f6a⟩ := xyzz_exec_pureBlock (pcEnd := 0x7d0) hrel₀
    (by decide) (by decide) (by decide) (by decide) k6 (pure_sublist hp2 (by decide)) hxCC
  obtain ⟨c6b, sh6b, e6b, rel6b, hf1_6b, ho6b⟩ :=
    xyzz_fifoPop_ex (fid := 1) kd0 (by decide) (by decide) (by decide) rel6a (by rw [f6a, hf1])
  obtain ⟨c6, sh6, r6, st6, _, e6, rel6, sp6, _, m6, d6, hi6, f0_6, f2_6, ho6⟩ :=
    xyzz_call_feMul (dst := 48) (src1 := 16) (s2 := sX1) (pc0 := 0x7d2) (pcJal := 0x7d2)
      (setup := []) (imm := -1430) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (checkHalfSpecs_nil 0x7d2) rfl j6 (pure_sublist hp2 (by decide))
      (by decide) rel6b
      (by
        simp only [execPureBlock]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hsp],
          by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
          by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
          by simp [RegFile.get_set_same, sX1]⟩)
      (by rw [ho6b 0 (by decide), f6a, hf0]) (by rw [ho6b 2 (by decide), f6a, hf2])
  obtain ⟨c7, sh7, r7, st7, _, e7, rel7, sp7, a0_7, m7, d7, hi7, f0_7, f2_7, ho7⟩ :=
    mm_sqr 0, 40, 0x7d4, 0x7d8, -1444, k7, j7, hp2, rel6, mmPre7, f0_6, f2_6
  obtain ⟨c8, sh8, r8, st8, e8, rel8, sp8, a0_8, m8, d8, hi8, f0_8, f2_8, ho8⟩ :=
    mm_sub 0, 0, 24, 0x7da, 0x7de, -546, k8, j8, hp2, rel7, mmPre8, f0_7, f2_7
  obtain ⟨c9, sh9, r9, st9, e9, rel9, sp9, a0_9, m9, d9, hi9, f0_9, f2_9, ho9⟩ :=
    mm_sub 0, 0, 48, 0x7e0, 0x7e4, -552, k9, j9, hp2, rel8, mmPre9, f0_8, f2_8
  obtain ⟨c10, sh10, r10, st10, e10, rel10, sp10, _, m10, d10, hi10, f0_10, f2_10, ho10⟩ :=
    mm_sub 0, 0, 48, 0x7e6, 0x7ea, -558, k10, j10, hp2, rel9, mmPre10, f0_9, f2_9
  obtain ⟨c11, sh11, r11, st11, e11, rel11, sp11, _, m11, d11, hi11, f0_11, f2_11, ho11⟩ :=
    mm_sub 48, 48, 0, 0x7ec, 0x7f2, -566, k11, j11, hp2, rel10, mmPre11, f0_10, f2_10
  obtain ⟨c12, sh12, r12, st12, _, e12, rel12, sp12, _, m12, d12, hi12, f0_12, f2_12, ho12⟩ :=
    mm_mulip 40, 48, 0x7f4, 0x7f8, -1470, k12, j12, hp2, rel11, mmPre12, f0_11, f2_11
  have hxFA : execPureBlock r12 st12 0x7fa mmPre13 =
      some ((r12.set .x10 (0x0efc#32 + BitVec.ofNat 32 (4 * 8))).set .x11
        (0x0efc#32 + BitVec.ofNat 32 (4 * 24)), st12, [.fetch 0x7fa#32 2, .fetch 0x7fc#32 2]) := by
    simp only [mmPre13, execPureBlock, execPureOp, RegFile.get_set_of_ne, sp12, ne_eq, reduceCtorEq,
      not_false_eq_true, List.append_nil, List.cons_append, List.nil_append]
    rfl
  obtain ⟨c13a, sh13a, e13a, rel13a, f13a⟩ := xyzz_exec_pureBlock (pcEnd := 0x7fe) rel12
    (by decide) (by decide) (by decide) (by decide) k13 (pure_sublist hp2 (by decide)) hxFA
  have hf1_13a : (sh13a.fifos.get 1).entries = [sY1.baseAddr] := by
    rw [f13a, ho12 1 (by decide) (by decide), ho11 1 (by decide) (by decide),
      ho10 1 (by decide) (by decide), ho9 1 (by decide) (by decide),
      ho8 1 (by decide) (by decide), ho7 1 (by decide) (by decide),
      ho6 1 (by decide) (by decide), hf1_6b]
  obtain ⟨c13b, sh13b, e13b, rel13b, hf1_13b, ho13b⟩ :=
    xyzz_fifoPop_ex (fid := 1) kfe (by decide) (by decide) (by decide) rel13a hf1_13a
  obtain ⟨c13, sh13, r13, st13, _, e13, rel13, sp13, a0_13, m13, d13, hi13, f0_13, f2_13, ho13⟩ :=
    xyzz_call_feMul (dst := 8) (src1 := 24) (s2 := sY1) (pc0 := 0x800) (pcJal := 0x800)
      (setup := []) (imm := -1476) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (checkHalfSpecs_nil 0x800) rfl j13 (pure_sublist hp2 (by decide))
      (by decide) rel13b
      (by
        simp only [execPureBlock]
        exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, sp12],
          by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
          by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
          by simp [RegFile.get_set_same]⟩)
      (by rw [ho13b 0 (by decide), f13a, f0_12]) (by rw [ho13b 2 (by decide), f13a, f2_12])
  obtain ⟨c14, sh14, r14, st14, e14, rel14, sp14, _, m14, d14, hi14, f0_14, f2_14, ho14⟩ :=
    mm_sub 8, 40, 8, 0x802, 0x806, -586, k14, j14, hp2, rel13, mmPre14, f0_13, f2_13
  simp only [MemSrc.eval_stack, evalStack8_mod_eq] at m8 m9 m10 m11 m12 m14
  dsimp only [sX1, sY1, tblXSrc, tblYSrc] at m6 m13
  rw [memSrc_eval_tbl2x4X st true idx1, Nat.mod_eq_of_lt htbl1.1] at m6
  rw [memSrc_eval_tbl2x4Y st12 true idx1 _, Nat.mod_eq_of_lt htbl1.2.2.1] at m13
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    e6a (xyzz_one_exec e6b)) e6) e7) e8) e9) e10) e11) e12)
    (xyzz_seq_exec e13a (xyzz_one_exec e13b))) e13) e14
  have hEx := xyzz_exec_cast eAll (n' := 3534) (pcs' := mmaddPart2Pcs)
    (by simp only [List.length_cons, List.length_nil, mmPre6, mmPre7, mmPre8,
      mmPre9, mmPre10, mmPre11, mmPre12, mmPre13, mmPre14])
    (by simp only [mmaddPart2Pcs, List.append_assoc, List.cons_append, List.nil_append, blockPcs,
      List.map_cons, List.map_nil, mmPre6, mmPre7, mmPre8, mmPre9, mmPre10, mmPre11, mmPre12,
      mmPre13, mmPre14])
  refine ⟨c14, sh14, r14, st14, _, hEx, rel14, sp14, ?_,
    fun i hi => by rw [hi14 i hi, hi13 i hi, hi12 i hi, hi11 i hi, hi10 i hi, hi9 i hi, hi8 i hi,
      hi7 i hi, hi6 i hi],
    f0_14, by rw [ho14 1 (by decide) (by decide), ho13 1 (by decide) (by decide), hf1_13b], f2_14,
    by rw [ho14 3 (by decide) (by decide), ho13 3 (by decide) (by decide), ho13b 3 (by decide),
      f13a, ho12 3 (by decide) (by decide), ho11 3 (by decide) (by decide),
      ho10 3 (by decide) (by decide), ho9 3 (by decide) (by decide),
      ho8 3 (by decide) (by decide), ho7 3 (by decide) (by decide),
      ho6 3 (by decide) (by decide), ho6b 3 (by decide), f6a]⟩
  unfold stackXyzzPt
  refine (XyzzPt.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (discharger := omega) only [d14, d13, d12, d11, d10, d9, d8, d7, d6,
      m14, m13, m12, m11, m10, m9, m8, m7, m6, h16, h24, h40]

theorem feCnegP_lt_of_lt {y : Nat} (hy0 : 0 < y) (hylt : y < p256) (neg : Bool) :
    feCnegP y neg < p256 := by
  cases neg
  · simpa only [feCnegP, Bool.false_eq_true, ↓reduceIte] using hylt
  · exact ((feCnegP_spec hylt true).2.1 hy0).2

theorem if_fpOpp_eq_of_feCnegP {y target : Nat} (hy0 : 0 < y) (hylt : y < p256) (neg : Bool)
    (heq : feCnegP y neg = target) :
    (if neg = true then fpOpp y else y) = target := by
  rw [← feCnegP_mod_eq hylt neg, Nat.mod_eq_of_lt (feCnegP_lt_of_lt hy0 hylt neg)]
  exact heq

private theorem mmadd_part1_rew {a b c d x1M y1M x2M y2S x1 y1 x2 y2 : Nat}
    (ha : a = fpSub x2M x1M) (hb : b = fpSub y2S y1M)
    (hc : c = montSqr (fpSub x2M x1M))
    (hd : d = montMul (fpSub x2M x1M) (montSqr (fpSub x2M x1M)))
    (hx1 : x1M = toMont x1) (hy1 : y1M = toMont y1)
    (hx2 : x2M = toMont x2) (hy2 : y2S = toMont y2) :
    a = fpSub (toMont x2) (toMont x1) ∧ b = fpSub (toMont y2) (toMont y1) ∧
    c = montSqr (fpSub (toMont x2) (toMont x1)) ∧
    d = montMul (fpSub (toMont x2) (toMont x1)) (montSqr (fpSub (toMont x2) (toMont x1))) := by
  subst hx1 hy1 hx2 hy2
  exact ⟨ha, hb, hc, hd⟩

private theorem mmadd_part2_to_xyzzToMont {st : Fin 65 → BitVec 32} {x1 y1 x2 y2 x1M y1M : Nat}
    (hx1 : x1M = toMont x1) (hy1 : y1M = toMont y1)
    (hpt : stackXyzzPt st =
      let h := fpSub (toMont x2) (toMont x1)
      let r := fpSub (toMont y2) (toMont y1)
      let zz := montSqr h
      let zzz := montMul h zz
      let t2 := montMul zz x1M
      let x3 := fpSub (fpSub (fpSub (montSqr r) zzz) t2) t2
      let y3 := fpSub (montMul r (fpSub t2 x3)) (montMul zzz y1M)
      ⟨x3, y3, zz, zzz⟩) :
    stackXyzzPt st = xyzzToMont (xyzzMmadd x1 y1 x2 y2) := by
  subst hx1 hy1
  exact hpt.trans (mmadd_seq_eq_xyzzToMont x1 y1 x2 y2)

private theorem p1_mmadd_exec_aux {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} (B : Nat)
    (hneg1 : combColNeg (combColBits B true 31) = false)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x78a)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hj : st ⟨56, by decide⟩ = BitVec.ofNat 32 31)
    (hB : evalStack8 st 57 (by decide) = B)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops x1 y1 x2 y2,
      (∀ clks : List (BitVec 30), clks.length = 5416 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops p1MmaddPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x808 ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      p256AffZMul (combSliceHi B 0 32 31) G_aff = .pt x1 y1 ∧
      p256AffZMul (combSliceLo B 0 32 31) G_aff = .pt x2 y2 ∧
      stackXyzzPt st₁ = xyzzToMont (xyzzMmadd x1 y1 x2 y2) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  have hL1 := tbl2x4_lookup_spec B true 31
  have hL2 := tbl2x4_lookup_spec B false 31
  dsimp only at hL1 hL2
  obtain ⟨_, _, x1, y1, _, _, hx1Eq, hy1Eq, haff1⟩ := hL1
  obtain ⟨_, _, x2, y2, _, _, hx2Eq, hy2Eq, haff2⟩ := hL2
  have hy1M : evalWords32 (tbl2x4YWords true (combColIdx (combColBits B true 31))) = toMont y1 := by
    rw [hneg1] at hy1Eq
    simpa only [feCnegP, Bool.false_eq_true, ↓reduceIte] using hy1Eq
  have hy2M : (if combColNeg (combColBits B false 31) = true then
      fpOpp (evalWords32 (tbl2x4YWords false (combColIdx (combColBits B false 31))))
    else evalWords32 (tbl2x4YWords false (combColIdx (combColBits B false 31)))) = toMont y2 := by
    have htb := tbl2x4_entry_spec false (combColIdx (combColBits B false 31))
    exact if_fpOpp_eq_of_feCnegP htb.2.1 htb.2.2.1 _ hy2Eq
  obtain ⟨c1, sh1, r1, st1, _, e1, rel1, sp1, h32, h40, h16, h24, hi1, f0_1, f1_1, f2_1, f3_1⟩ :=
    mmadd_part1 hrel₀ hsp hj hf0 hf1 hf2
  rw [hB] at h32 h40 h16 h24
  obtain ⟨h32', h40', h16', h24'⟩ := mmadd_part1_rew h32 h40 h16 h24 hx1Eq hy1M hx2Eq hy2M
  have hf1_1' : (sh1.fifos.get 1).entries =
      [(tblXSrc true (combColIdx (combColBits B true 31))).baseAddr,
       (tblYSrc true (combColIdx (combColBits B true 31))).baseAddr] := by
    rw [f1_1]
    simp only [tblXSrc, tblYSrc, MemSrc.baseAddr, hB]
  obtain ⟨c2, sh2, r2, st2, _, e2, rel2, sp2, hpt2, hi2, f0_2, f1_2, f2_2, f3_2⟩ :=
    mmadd_part2 (idx1 := combColIdx (combColBits B true 31))
      (h := fpSub (toMont x2) (toMont x1)) (r := fpSub (toMont y2) (toMont y1))
      rel1 sp1 h32' h40' h16' h24' f0_1 hf1_1' f2_1
  have hStep0 : stackXyzzPt st2 = xyzzToMont (xyzzMmadd x1 y1 x2 y2) :=
    mmadd_part2_to_xyzzToMont hx1Eq hy1M hpt2
  have eAll := xyzz_exec_cast (xyzz_seq_exec e1 e2) (n' := 5416) (pcs' := p1MmaddPcs)
    (by decide) rfl
  exact ⟨c2, sh2, r2, st2, _, x1, y1, x2, y2, eAll, rel2, sp2,
    haff1, haff2, hStep0, fun i hi => (hi2 i hi).trans (hi1 i hi), f0_2, f1_2, f2_2,
      f3_2.trans f3_1⟩

/-- Combined Step-0 `xyzz_mmadd` spec (`0x78a -> 0x808`, 5,416 steps). -/
theorem p1_mmadd_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {k' : Nat}
    (hk' : k' < 2 ^ 256)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x78a)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hj : st ⟨56, by decide⟩ = BitVec.ofNat 32 31)
    (hB : evalStack8 st 57 (by decide) = combBits 256 k')
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let B := combBits 256 k'
    ∃ c₁ sh₁ regs₁ st₁ ops x1 y1 x2 y2,
      (∀ clks : List (BitVec 30), clks.length = 5416 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops p1MmaddPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x808 ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      p256AffZMul (combSliceHi B 0 32 31) G_aff = .pt x1 y1 ∧
      p256AffZMul (combSliceLo B 0 32 31) G_aff = .pt x2 y2 ∧
      stackXyzzPt st₁ = xyzzToMont (xyzzMmadd x1 y1 x2 y2) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 :=
  p1_mmadd_exec_aux (combBits 256 k') (combColNeg_hi31_false_of_lt hk') hrel₀ hsp hj hB hf0 hf1 hf2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
