/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.SharedC12Step
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Core 1 / Core 2 Straight-Line Checker & `comb3c_extract` Loop Step (`SharedC12SubrsA`)

O(N) halfword-stream `checkHalfwordsBlock` → `checkStraightLineBlock`, `evalAluOp_step_ex`
(O(1) opaque `RegFile` step avoiding `31^k` struct-update blowup), `comb3c_extract` fetch
certificate (relocatable at `C1:0x07d0` and `C2:0x0700`), and `combExtract_loop_step`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-- Opaque 1-step `evalAluOp` existential (prevents `31^k` `RegFile.set` struct-update blowup). -/
theorem evalAluOp_step_ex {op : Operation} {r : RegFile 32} {rd : Reg} {v : BitVec 32}
    (hrd : rd ≠ .x0) (h : evalAluOp op r = some (r.set rd v)) :
    ∃ r', evalAluOp op r = some r' ∧ r'.get rd = v ∧ ∀ x, x ≠ rd → r'.get x = r.get x :=
  ⟨r.set rd v, h, RegFile.get_set_same r hrd v, fun _ hx => RegFile.get_set_of_ne r hx.symm v⟩

/-- Exact bit extraction of bit `b` from a 3-word slice `sl` (`0 ≤ b < 96`). -/
noncomputable def sliceBit (sl : List (BitVec 32)) (b : Nat) : BitVec 32 :=
  let w := sl[b / 32]?.getD 0#32
  (w.ushiftRight (b % 32)) &&& 1#32

/-- 4-bit signed `2×4` comb accumulator computed by `comb3c_extract` over `k` steps from `pos`. -/
noncomputable def combExtractAcc (sl : List (BitVec 32)) (stride : Nat) :
    Nat → Nat → BitVec 32 → BitVec 32
  | 0, _, acc => acc
  | k + 1, pos, acc =>
    combExtractAcc sl stride k (pos - stride) ((acc <<< 1) ||| sliceBit sl pos)

/-- Exact decoded instruction sequences for `comb3c_extract` (56 B, relocatable at any base). -/
noncomputable def combExtractPrologue : List (Nat × Operation) :=
  [ (2, .ADDI .x8 .x0 (.int64 0))
  , (2, .ADDI .x9 .x0 (.int64 4))
  , (4, .ADD .x13 .x12 .x12)
  , (2, .ADD .x13 .x13 .x12)
  , (2, .ADD .x11 .x11 .x13) ]

noncomputable def combExtractLoopPre : List (Nat × Operation) :=
  [ (4, .SRLI .x13 .x11 5)
  , (2, .SLLI .x13 .x13 2)
  , (2, .ADD .x13 .x13 .x10) ]

noncomputable def combExtractLoopPost : List (Nat × Operation) :=
  [ (4, .SRL .x14 .x14 .x11)
  , (2, .ANDI .x14 .x14 (.int64 1))
  , (2, .SLLI .x8 .x8 1)
  , (2, .OR .x8 .x8 .x14)
  , (2, .SUB .x11 .x11 .x12)
  , (2, .ADDI .x9 .x9 (.int64 (-1))) ]

noncomputable def combExtractEpilogue : List (Nat × Operation) :=
  [ (4, .SRLI .x15 .x8 3)
  , (2, .ADDI .x15 .x15 (.int64 (-1)))
  , (4, .XOR .x12 .x8 .x15)
  , (2, .ANDI .x12 .x12 (.int64 7))
  , (2, .ADD .x7 .x0 .x15) ]

/-- Fast O(N) straight-line block checker over `wordsToHalfwords ws` starting at halfword `k`. -/
noncomputable def checkHalfwordsBlock (hws : List (BitVec 16)) :
    Nat → List (Nat × Operation) → Bool
  | _, [] => true
  | k, (2, op) :: rest =>
    if hk : k < hws.length then
      let lo := hws[k]'hk
      !(lo.extractLsb' 0 2 == 3#2) &&
        decide (decode16 .RV32 lo = some ⟨op⟩) &&
        checkHalfwordsBlock hws (k + 1) rest
    else false
  | k, (4, op) :: rest =>
    if hk : k + 1 < hws.length then
      let lo := hws[k]'(by omega)
      let hi := hws[k + 1]'hk
      (lo.extractLsb' 0 2 == 3#2) &&
        decide (decode32 .RV32 (hi ++ lo) = some ⟨op⟩) &&
        checkHalfwordsBlock hws (k + 2) rest
    else false
  | _, _ => false

theorem int64_ofNat_setWidth32 {n : Nat} (_hn : n < 2 ^ 32) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat % 2 ^ 32 = n % 2 ^ 32
  simp only [BitVec.toNat_ofNat]
  omega

theorem int64_nextPc_ofNat {n sz : Nat} (h : n + sz < 2 ^ 32) :
    Int64.ofBitVec (((Int64.ofNat n).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (n + sz) := by
  rw [int64_ofNat_setWidth32 (by omega)]
  have hAdd : BitVec.ofNat 32 n + BitVec.ofNat 32 sz = BitVec.ofNat 32 (n + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hAdd]
  apply congrArg Int64.ofBitVec
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h64 : 2 ^ 64 = 18446744073709551616 := rfl
  have h32 : 2 ^ 32 = 4294967296 := rfl
  omega

theorem int64_neg1_setWidth32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by wnf_omega
theorem int64_one_setWidth32 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by wnf_omega
theorem int64_seven_setWidth32 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by wnf_omega

theorem aluListEndPc_ofNat (ops : List (Nat × Operation)) (n : Nat)
    (h : n + (ops.map Prod.fst).sum < 2 ^ 32) :
    aluListEndPc (Int64.ofNat n) ops = Int64.ofNat (n + (ops.map Prod.fst).sum) := by
  induction ops generalizing n with
  | nil => simp [aluListEndPc]
  | cons hd rest ih =>
    rcases hd with ⟨sz, op⟩
    simp only [List.map_cons, List.sum_cons] at h ⊢
    simp only [aluListEndPc, int64_nextPc_ofNat (by omega : n + sz < 2 ^ 32)]
    rw [ih (n + sz) (by omega), Nat.add_assoc]

/-- Soundness of O(N) `checkHalfwordsBlock` → `checkStraightLineBlock` on `wordsToByteArray ws`. -/
theorem checkStraightLineBlock_of_words {ws : List (BitVec 32)} {baseAddr : BitVec 32}
    {k : Nat} {ops : List (Nat × Operation)}
    (hfit : baseAddr.toNat + 4 * ws.length < 2 ^ 32)
    (hal : baseAddr.toNat % 2 = 0)
    (hchk : checkHalfwordsBlock (wordsToHalfwords ws) k ops = true) :
    checkStraightLineBlock Config.rv32imc (wordsToByteArray ws) baseAddr
      (Int64.ofNat (baseAddr.toNat + 2 * k)) (ops.map fun p => (p.1, ⟨p.2⟩)) = true := by
  induction ops generalizing k with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, op⟩
    match sz with
    | 2 =>
      simp only [checkHalfwordsBlock] at hchk
      split at hchk
      · rename_i hk
        have hk2 : k < 2 * ws.length := by rwa [wordsToHalfwords_length] at hk
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
        have hfd := fetchDecode_of_words_16 (ws := ws) (baseAddr := baseAddr) (k := k)
          (by omega) hal hk2 hchk.1
        simp only [List.map_cons, checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hfd, ?_⟩
        rw [int64_nextPc_ofNat (by omega),
          show baseAddr.toNat + 2 * k + 2 = baseAddr.toNat + 2 * (k + 1) by omega]
        exact ih hchk.2
      · cases hchk
    | 4 =>
      simp only [checkHalfwordsBlock] at hchk
      split at hchk
      · rename_i hk
        have hk2 : k + 1 < 2 * ws.length := by rwa [wordsToHalfwords_length] at hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hfd := fetchDecode_of_words_32 (ws := ws) (baseAddr := baseAddr) (k := k)
          (by omega) hal hk2 hchk.1
        simp only [List.map_cons, checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hfd, ?_⟩
        rw [int64_nextPc_ofNat (by omega),
          show baseAddr.toNat + 2 * k + 4 = baseAddr.toNat + 2 * (k + 2) by omega]
        exact ih hchk.2
      · cases hchk
    | 0 | 1 | 3 | _ + 5 => simp [checkHalfwordsBlock] at hchk

theorem evalAluOp_slli (rd rs1 : Reg) (sh : Nat) (h : sh < 32) (r : RegFile 32) :
    evalAluOp (.SLLI rd rs1 sh) r = some (r.set rd (r.get rs1 <<< sh)) := by
  simp only [evalAluOp, h, ↓reduceIte]

theorem evalAluOp_srli (rd rs1 : Reg) (sh : Nat) (h : sh < 32) (r : RegFile 32) :
    evalAluOp (.SRLI rd rs1 sh) r = some (r.set rd ((r.get rs1).ushiftRight sh)) := by
  simp only [evalAluOp, h, ↓reduceIte]

theorem evalAluList_cons_some {sz : Nat} {op : Operation}
    {rest : List (Nat × Operation)} {r r1 : RegFile 32}
    (h : evalAluOp op r = some r1) :
    evalAluList ((sz, op) :: rest) r = evalAluList rest r1 := by
  simp only [evalAluList, h]

theorem combExtractAcc_step (sl : List (BitVec 32)) (stride : Nat) :
    ∀ (m p : Nat) (acc : BitVec 32),
      combExtractAcc sl stride (m + 1) p acc =
        (combExtractAcc sl stride m p acc <<< 1) ||| sliceBit sl (p - m * stride)
  | 0, p, acc => by simp [combExtractAcc]
  | j + 1, p, acc => by
    have hsub : p - stride - j * stride = p - (j + 1) * stride := by
      rw [Nat.sub_sub, Nat.add_comm, ← Nat.succ_mul]
    change combExtractAcc sl stride (j + 1) (p - stride) ((acc <<< 1) ||| sliceBit sl p) =
      (combExtractAcc sl stride j (p - stride) ((acc <<< 1) ||| sliceBit sl p) <<< 1) |||
        sliceBit sl (p - (j + 1) * stride)
    rw [combExtractAcc_step sl stride j (p - stride) ((acc <<< 1) ||| sliceBit sl p), hsub]

private theorem combExtract_hws_ok :
    sharedCombExtractWords.length = 14 ∧
    checkHalfwordsBlock (wordsToHalfwords sharedCombExtractWords) 0 combExtractPrologue = true ∧
    checkHalfwordsBlock (wordsToHalfwords sharedCombExtractWords) 6 combExtractLoopPre = true ∧
    (let hw := (wordsToHalfwords sharedCombExtractWords)[10]'(by decide +kernel)
      (hw.extractLsb' 0 2 == 3#2) = false ∧
      decode16 .RV32 hw = some ⟨.LW .x14 { base := .x13, offset := .int64 0 }⟩) ∧
    checkHalfwordsBlock (wordsToHalfwords sharedCombExtractWords) 11 combExtractLoopPost = true ∧
    (let hw := (wordsToHalfwords sharedCombExtractWords)[18]'(by decide +kernel)
      (hw.extractLsb' 0 2 == 3#2) = false ∧
      decode16 .RV32 hw = some ⟨.BNE .x9 .x0 (.int64 (-24))⟩) ∧
    checkHalfwordsBlock (wordsToHalfwords sharedCombExtractWords) 19 combExtractEpilogue = true ∧
    (let hw := (wordsToHalfwords sharedCombExtractWords)[26]'(by decide +kernel)
      (hw.extractLsb' 0 2 == 3#2) = false ∧
      decode16 .RV32 hw = some ⟨.JALR .x0 .x1 (.int64 0)⟩) := by
  decide +kernel

/-- Decidable check that `sharedCombExtractImg` at `baseAddr` matches every decoded instruction
of `comb3c_extract` (verified ONCE in O(N) for BOTH Core 1 `0x07d0` and Core 2 `0x0700`!). -/
theorem combExtract_fetch_ok (baseAddr : BitVec 32)
    (hb : baseAddr = 0x07d0#32 ∨ baseAddr = 0x0700#32) :
    checkStraightLineBlock Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat baseAddr.toNat) (combExtractPrologue.map fun p => (p.1, ⟨p.2⟩)) = true ∧
    checkStraightLineBlock Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat (baseAddr.toNat + 12)) (combExtractLoopPre.map fun p => (p.1, ⟨p.2⟩)) = true ∧
    fetchDecode Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat (baseAddr.toNat + 20)) =
        some (2, ⟨.LW .x14 { base := .x13, offset := .int64 0 }⟩) ∧
    checkStraightLineBlock Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat (baseAddr.toNat + 22)) (combExtractLoopPost.map fun p => (p.1, ⟨p.2⟩)) = true ∧
    fetchDecode Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat (baseAddr.toNat + 36)) = some (2, ⟨.BNE .x9 .x0 (.int64 (-24))⟩) ∧
    checkStraightLineBlock Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat (baseAddr.toNat + 38)) (combExtractEpilogue.map fun p => (p.1, ⟨p.2⟩)) = true ∧
    fetchDecode Config.rv32imc sharedCombExtractImg baseAddr
      (Int64.ofNat (baseAddr.toNat + 52)) = some (2, ⟨.JALR .x0 .x1 (.int64 0)⟩) := by
  obtain ⟨hlen, hPro, hPre, hLw, hPost, hBne, hEpi, hRet⟩ := combExtract_hws_ok
  have hfit : baseAddr.toNat + 4 * sharedCombExtractWords.length < 2 ^ 32 := by
    rw [hlen]; rcases hb with rfl | rfl <;> decide
  have hal : baseAddr.toNat % 2 = 0 := by rcases hb with rfl | rfl <;> decide
  unfold sharedCombExtractImg
  exact ⟨Nat.add_zero baseAddr.toNat ▸ checkStraightLineBlock_of_words (k := 0) hfit hal hPro,
    checkStraightLineBlock_of_words (k := 6) hfit hal hPre,
    fetchDecode_of_words_16 (k := 10) (by omega) hal (by
      rw [hlen]
      omega) hLw,
    checkStraightLineBlock_of_words (k := 11) hfit hal hPost,
    fetchDecode_of_words_16 (k := 18) (by omega) hal (by
      rw [hlen]
      omega) hBne,
    checkStraightLineBlock_of_words (k := 19) hfit hal hEpi,
    fetchDecode_of_words_16 (k := 26) (by omega) hal (by
      rw [hlen]
      omega) hRet⟩

private theorem int64_sub24_setWidth32 {n : Nat} (hn0 : 24 ≤ n) (hn : n < 2 ^ 32) :
    (Int64.ofNat n + (-24 : Int64)).toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 24) := by
  have hneg : (-24 : Int64).toBitVec = BitVec.ofNat 64 (2 ^ 64 - 24) := by wnf_omega
  have hnat : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Int64.toBitVec_add, hnat, hneg, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  have h64 : 2 ^ 64 = 18446744073709551616 := rfl
  have h32 : 2 ^ 32 = 4294967296 := rfl
  omega

private theorem combExtract_loopPre_eval {regs : RegFile 32} {slAddr : BitVec 32} {pos : Nat}
    (hposLt : pos < 96) (hx10 : regs.get .x10 = slAddr)
    (hx11 : regs.get .x11 = BitVec.ofNat 32 pos) :
    let v13 := slAddr + BitVec.ofNat 32 (4 * (pos / 32))
    ∃ r1, evalAluList combExtractLoopPre regs = some r1 ∧
      r1.get .x13 = v13 ∧ ∀ r : Reg, r ≠ .x13 → r1.get r = regs.get r := by
  let v13a := (BitVec.ofNat 32 pos).ushiftRight 5
  let v13b := v13a <<< 2
  let v13 := slAddr + BitVec.ofNat 32 (4 * (pos / 32))
  have hv13 : v13b + slAddr = v13 := by
    dsimp only [v13b, v13a, v13]
    rw [BitVec.add_comm]
    refine congrArg (slAddr + ·) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    change ((pos % 2 ^ 32 / 2 ^ 5) * 2 ^ 2) % 2 ^ 32 = (4 * (pos / 32)) % 2 ^ 32
    omega
  obtain ⟨r1a, h1, g1s, g1n⟩ := evalAluOp_step_ex (op := .SRLI .x13 .x11 5) (r := regs)
    (rd := .x13) (v := v13a) (by decide) (by rw [evalAluOp_srli _ _ 5 (by decide), hx11])
  obtain ⟨r1b, h2, g2s, g2n⟩ := evalAluOp_step_ex (op := .SLLI .x13 .x13 2) (r := r1a)
    (rd := .x13) (v := v13b) (by decide) (by rw [evalAluOp_slli _ _ 2 (by decide), g1s])
  obtain ⟨r1, h3, g3s, g3n⟩ := evalAluOp_step_ex (op := .ADD .x13 .x13 .x10) (r := r1b)
    (rd := .x13) (v := v13) (by decide) (by
      dsimp only [evalAluOp]
      rw [g2s, g2n .x10 (by decide), g1n .x10 (by decide), hx10, hv13])
  refine ⟨r1, ?_, g3s, fun r hr => by rw [g3n r hr, g2n r hr, g1n r hr]⟩
  rw [combExtractLoopPre, evalAluList_cons_some h1, evalAluList_cons_some h2,
    evalAluList_cons_some h3]
  rfl

private theorem combExtract_loopPost_eval {r2 : RegFile 32} {sl : List (BitVec 32)}
    {bitPos stride k : Nat} (_hk4 : k < 4) (_hposLt : bitPos + k * stride < 96)
    (hwIdxLt : (bitPos + k * stride) / 32 < sl.length)
    (h14 : r2.get .x14 = sl[(bitPos + k * stride) / 32]'hwIdxLt)
    (h11 : r2.get .x11 = BitVec.ofNat 32 (bitPos + k * stride))
    (h12 : r2.get .x12 = BitVec.ofNat 32 stride)
    (h9 : r2.get .x9 = BitVec.ofNat 32 (k + 1)) :
    ∃ r3, evalAluList combExtractLoopPost r2 = some r3 ∧
      r3.get .x9 = BitVec.ofNat 32 k ∧
      (0 < k → r3.get .x11 = BitVec.ofNat 32 (bitPos + (k - 1) * stride)) ∧
      r3.get .x8 = ((r2.get .x8 <<< 1) ||| sliceBit sl (bitPos + k * stride)) ∧
      ∀ r : Reg, r ≠ .x9 → r ≠ .x11 → r ≠ .x8 → r ≠ .x14 → r3.get r = r2.get r := by
  let pos := bitPos + k * stride
  let v14a := (sl[pos / 32]'hwIdxLt).ushiftRight (pos % 32)
  let v14b := sliceBit sl pos
  let v8a := r2.get .x8 <<< 1
  let v8b := v8a ||| v14b
  let v11 := BitVec.ofNat 32 pos - BitVec.ofNat 32 stride
  let v9 := BitVec.ofNat 32 k
  obtain ⟨r3a, h1, g1s, g1n⟩ := evalAluOp_step_ex (op := .SRL .x14 .x14 .x11) (r := r2)
    (rd := .x14) (v := v14a) (by decide) (by
      dsimp only [evalAluOp]
      rw [h14, h11, show (BitVec.ofNat 32 pos).toNat % 32 = pos % 32 by
        simp only [BitVec.toNat_ofNat]
        omega])
  obtain ⟨r3b, h2, g2s, g2n⟩ := evalAluOp_step_ex (op := .ANDI .x14 .x14 (.int64 1)) (r := r3a)
    (rd := .x14) (v := v14b) (by decide) (by
      dsimp only [evalAluOp]
      rw [g1s, int64_one_setWidth32]
      dsimp only [v14a, v14b, sliceBit]
      rw [List.getElem?_eq_getElem hwIdxLt]
      rfl)
  obtain ⟨r3c, h3, g3s, g3n⟩ := evalAluOp_step_ex (op := .SLLI .x8 .x8 1) (r := r3b)
    (rd := .x8) (v := v8a) (by decide) (by
      rw [evalAluOp_slli _ _ 1 (by decide), g2n .x8 (by decide), g1n .x8 (by decide)])
  obtain ⟨r3d, h4, g4s, g4n⟩ := evalAluOp_step_ex (op := .OR .x8 .x8 .x14) (r := r3c)
    (rd := .x8) (v := v8b) (by decide) (by
      dsimp only [evalAluOp]
      rw [g3s, g3n .x14 (by decide), g2s])
  obtain ⟨r3e, h5, g5s, g5n⟩ := evalAluOp_step_ex (op := .SUB .x11 .x11 .x12) (r := r3d)
    (rd := .x11) (v := v11) (by decide) (by
      dsimp only [evalAluOp]
      rw [g4n .x11 (by decide), g3n .x11 (by decide), g2n .x11 (by decide), g1n .x11 (by decide),
        h11, g4n .x12 (by decide), g3n .x12 (by decide), g2n .x12 (by decide), g1n .x12 (by decide),
        h12])
  have hv9 : BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = v9 := by
    dsimp only [v9]
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 4294967295 := rfl
    have h32 : (2 ^ 32 : Nat) = 4294967296 := rfl
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h32]
    omega
  obtain ⟨r3, h6, g6s, g6n⟩ := evalAluOp_step_ex (op := .ADDI .x9 .x9 (.int64 (-1))) (r := r3e)
    (rd := .x9) (v := v9) (by decide) (by
      dsimp only [evalAluOp]
      rw [g5n .x9 (by decide), g4n .x9 (by decide), g3n .x9 (by decide), g2n .x9 (by decide),
        g1n .x9 (by decide), h9, int64_neg1_setWidth32, hv9])
  refine ⟨r3, ?_, g6s, fun hk0 => ?_, by rw [g6n .x8 (by decide), g5n .x8 (by decide), g4s],
    fun r h9' h11' h8' h14' => by
      rw [g6n r h9', g5n r h11', g4n r h8', g3n r h8', g2n r h14', g1n r h14']⟩
  · rw [combExtractLoopPost, evalAluList_cons_some h1, evalAluList_cons_some h2,
      evalAluList_cons_some h3, evalAluList_cons_some h4, evalAluList_cons_some h5,
      evalAluList_cons_some h6]
    rfl
  · rw [g6n .x11 (by decide), g5s]
    dsimp only [v11, pos]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hksub : bitPos + (k - 1) * stride + stride = bitPos + k * stride := by
      rw [Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk0]
    omega

private theorem bv32_ofNat_bne_zero_of_lt {k : Nat} (hk : k < 4) :
    (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
  cases k with
  | zero => decide
  | succ m =>
    rw [decide_eq_true (Nat.succ_ne_zero m), bne_iff_ne]
    intro hEq
    have hN := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat] at hN
    omega

private theorem if_decide_ne_zero_nat {n k : Nat} :
    (if decide (k ≠ 0) = true then Int64.ofNat (n + 12) else Int64.ofNat (n + 38)) =
      Int64.ofNat (n + if k = 0 then 38 else 12) := by
  cases k <;> simp

theorem combExtract_loop_step {baseAddr : BitVec 32}
    (hb : baseAddr = 0x07d0#32 ∨ baseAddr = 0x0700#32)
    {sl : List (BitVec 32)} {slAddr : BitVec 32} {R : Mem 32 → Prop}
    {bitPos stride k : Nat} {md : MachineData 32}
    (hk4 : k < 4) (hlen : sl.length = 3) (haddrAl : slAddr.toNat % 4 = 0)
    (hmem : md.dmem =⋆ Eq ((words32ToBytes sl).At slAddr) ⋆ R)
    (hposLt : bitPos + k * stride < 96)
    (hx10 : md.regs.get .x10 = slAddr)
    (hx12 : md.regs.get .x12 = BitVec.ofNat 32 stride)
    (hx9 : md.regs.get .x9 = BitVec.ofNat 32 (k + 1))
    (hpos : md.regs.get .x11 = BitVec.ofNat 32 (bitPos + k * stride)) :
    let stepL : LeakTrace 32 :=
      aluListLeak (Int64.ofNat (baseAddr.toNat + 12)) combExtractLoopPre ++
      [LeakEvent.fetch (BitVec.ofNat 32 (baseAddr.toNat + 20)) 2,
       LeakEvent.load (slAddr + BitVec.ofNat 32 (4 * ((bitPos + k * stride) / 32))) .W32] ++
      aluListLeak (Int64.ofNat (baseAddr.toNat + 22)) combExtractLoopPost ++
      [LeakEvent.fetch (BitVec.ofNat 32 (baseAddr.toNat + 36)) 2,
       LeakEvent.branch (decide (k ≠ 0))]
    let nextPc := Int64.ofNat (baseAddr.toNat + (if k = 0 then 38 else 12))
    ∃ r3,
      CtReach sharedCombExtractImg baseAddr
        ⟨md, Int64.ofNat (baseAddr.toNat + 12)⟩ ⟨{ md with regs := r3 }, nextPc⟩ stepL ∧
      r3.get .x10 = slAddr ∧ r3.get .x12 = BitVec.ofNat 32 stride ∧
      r3.get .x9 = BitVec.ofNat 32 k ∧
      (0 < k → r3.get .x11 = BitVec.ofNat 32 (bitPos + (k - 1) * stride)) ∧
      r3.get .x8 = ((md.regs.get .x8 <<< 1) ||| sliceBit sl (bitPos + k * stride)) ∧
      r3.get .x5 = md.regs.get .x5 ∧ r3.get .x2 = md.regs.get .x2 ∧
      r3.get .x1 = md.regs.get .x1 := by
  have ⟨_, hPre, hLw, hPost, hBne, _, _⟩ := combExtract_fetch_ok baseAddr hb
  have hBaseLo : baseAddr.toNat + 56 < 2 ^ 32 := by rcases hb with rfl | rfl <;> decide
  have hBaseEven : baseAddr.toNat % 2 = 0 := by rcases hb with rfl | rfl <;> decide
  have hwIdxLt : (bitPos + k * stride) / 32 < sl.length := by
    rw [hlen]
    omega
  obtain ⟨r1, hPreEq, hr1_13, hr1_ne⟩ := combExtract_loopPre_eval hposLt hx10 hpos
  have hS1 := CtReach.step_aluList hPre hPreEq
  rw [aluListEndPc_ofNat combExtractLoopPre (baseAddr.toNat + 12)
    (by
      simp [combExtractLoopPre]
      omega),
    show baseAddr.toNat + 12 + (combExtractLoopPre.map Prod.fst).sum = baseAddr.toNat + 20 by
      simp [combExtractLoopPre]] at hS1
  have hLwAddr : r1.get .x13 + (0 : Int64).toBitVec.setWidth 32 =
      slAddr + BitVec.ofNat 32 (4 * ((bitPos + k * stride) / 32)) := by
    rw [hr1_13, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hS2 := CtReach.step_lw_words (d := { md with regs := r1 }) hLw hmem hwIdxLt
    (by
      rw [hlen]
      omega) haddrAl hLwAddr
  rw [int64_nextPc_ofNat (by omega : baseAddr.toNat + 20 + 2 < 2 ^ 32),
    show baseAddr.toNat + 20 + 2 = baseAddr.toNat + 22 by omega,
    int64_ofNat_setWidth32 (by omega : baseAddr.toNat + 20 < 2 ^ 32)] at hS2
  obtain ⟨r2, hr2_eq⟩ : ∃ r2, r2 = r1.set .x14 (sl[(bitPos + k * stride) / 32]'hwIdxLt) :=
    ⟨_, rfl⟩
  rw [← hr2_eq] at hS2
  have h2_14 : r2.get .x14 = sl[(bitPos + k * stride) / 32]'hwIdxLt :=
    hr2_eq ▸ RegFile.get_set_same r1 (by decide) _
  have h2_ne : ∀ r : Reg, r ≠ .x14 → r2.get r = r1.get r := fun r hr =>
    hr2_eq ▸ RegFile.get_set_of_ne r1 hr.symm _
  obtain ⟨r3, hPostEq, hr9, hr11, hr8, hr3_ne⟩ := combExtract_loopPost_eval hk4 hposLt hwIdxLt
    h2_14 ((h2_ne .x11 (by decide)).trans ((hr1_ne .x11 (by decide)).trans hpos))
    ((h2_ne .x12 (by decide)).trans ((hr1_ne .x12 (by decide)).trans hx12))
    ((h2_ne .x9 (by decide)).trans ((hr1_ne .x9 (by decide)).trans hx9))
  have hS3 := CtReach.step_aluList (d := { md with regs := r2 }) hPost hPostEq
  rw [aluListEndPc_ofNat combExtractLoopPost (baseAddr.toNat + 22)
    (by
      simp [combExtractLoopPost]
      omega),
    show baseAddr.toNat + 22 + (combExtractLoopPost.map Prod.fst).sum = baseAddr.toNat + 36 by
      simp [combExtractLoopPost]] at hS3
  have hSub36 : (Int64.ofNat (baseAddr.toNat + 36) + (-24 : Int64)).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (baseAddr.toNat + 12) := by
    simpa [show baseAddr.toNat + 36 - 24 = baseAddr.toNat + 12 by omega] using
      int64_sub24_setWidth32 (n := baseAddr.toNat + 36) (by omega) (by omega)
  have hS4 := CtReach.step_bne (d := { md with regs := r3 }) hBne (by
    rw [hSub36]
    simp only [BitVec.toNat_ofNat]
    omega)
  have hTaken : (r3.get .x9 != r3.get .x0) = decide (k ≠ 0) := by
    rw [hr9, show r3.get .x0 = 0#32 from rfl]
    exact bv32_ofNat_bne_zero_of_lt hk4
  have hTgt12 : Int64.ofBitVec
      (((Int64.ofNat (baseAddr.toNat + 36) + (-24 : Int64)).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat (baseAddr.toNat + 12) := by
    rw [hSub36]
    apply congrArg Int64.ofBitVec
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    have h64 : 2 ^ 64 = 18446744073709551616 := rfl
    have h32 : 2 ^ 32 = 4294967296 := rfl
    omega
  have hNextEq : (if decide (k ≠ 0) = true then Int64.ofNat (baseAddr.toNat + 12)
      else Int64.ofNat (baseAddr.toNat + 38)) =
      Int64.ofNat (baseAddr.toNat + if k = 0 then 38 else 12) :=
    if_decide_ne_zero_nat
  dsimp only at hS4
  rw [hTaken, hTgt12, int64_nextPc_ofNat (by omega : baseAddr.toNat + 36 + 2 < 2 ^ 32),
    show baseAddr.toNat + 36 + 2 = baseAddr.toNat + 38 by omega,
    int64_ofNat_setWidth32 (by omega : baseAddr.toNat + 36 < 2 ^ 32), hNextEq] at hS4
  have hPres : ∀ r : Reg, r ≠ .x9 → r ≠ .x11 → r ≠ .x8 → r ≠ .x14 → r ≠ .x13 →
      r3.get r = md.regs.get r := fun r h9' h11' h8' h14' h13' =>
    (hr3_ne r h9' h11' h8' h14').trans ((h2_ne r h14').trans (hr1_ne r h13'))
  rw [h2_ne .x8 (by decide), hr1_ne .x8 (by decide)] at hr8
  exact ⟨r3, ((hS1.trans hS2).trans hS3).trans hS4,
    (hPres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10,
    (hPres .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12,
    hr9, hr11, hr8,
    hPres .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
    hPres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hPres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
