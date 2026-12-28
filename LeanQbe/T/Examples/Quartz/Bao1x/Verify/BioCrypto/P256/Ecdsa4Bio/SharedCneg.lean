/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.SharedFieldOps
import Kraken.SeparationTactics
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared P-256 `fe_cneg_p` & `lut8_cneg` Verified Once for All 4 Cores (`Ecdsa4Bio.SharedCneg`)

Verifies `fe_cneg_p` (`+0x00`, 84 B) and `lut8_cneg` (`+0x54`, 36 B) in relocatable
`sharedCnegLutImg` (identical across all 4 cores `p256_4core_c{0,1,2,3}` at `cnegLutBase cid`),
natively on `BioKrakenKit v2` (`Kraken.RISCV.CTByteSem` with `CtProfile.bao1x` +
`Kraken.SeparationMem` + `P256FieldMath.feCnegP_spec`), including the `O1_LUT8` uniform-PC
constant-time theorem `fetchPcsOfLeak_lut8CnegLeak`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem u32_sub_borrow_int' (x y : BitVec 32) :
    let b : BitVec 32 := if x.ult y then 1#32 else 0#32
    ((x - y).toNat : Int) - (2 ^ 32 : Int) * (b.toNat : Int) = (x.toNat : Int) - (y.toNat : Int) ∧
    b.toNat ≤ 1 := by
  have hx := x.isLt; have hy := y.isLt
  have hsub : (x - y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 := BitVec.toNat_sub x y
  dsimp only
  by_cases h : x.toNat < y.toNat
  · have hlt : x.ult y = true := by rw [BitVec.ult_iff_toNat_lt]; exact h
    rw [hlt]; simp only [↓reduceIte, BitVec.toNat_ofNat]; omega
  · have hlt : x.ult y = false := by
      cases hu : x.ult y
      · rfl
      · exfalso; exact h (BitVec.ult_iff_toNat_lt.mp hu)
    rw [hlt]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

private theorem u32_add_carry_right (a b : BitVec 32) :
    let c : BitVec 32 := if (a + b).ult b then 1#32 else 0#32
    (a + b).toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat ∧ c.toNat ≤ 1 := by
  have h := u32_add_carry_spec b a
  rw [BitVec.add_comm b a, Nat.add_comm b.toNat a.toNat] at h
  exact h

/-- Exact 8-limb conditional negation matching `fe_cneg_p` (`FAST_CNEG_P`). -/
def feCnegPWords (xs : List (BitVec 32)) (neg : Bool) : List (BitVec 32) :=
  let a2 : BitVec 32 := if neg then 1#32 else 0#32
  let m : BitVec 32 := 0#32 - a2
  let y0 := xs.getD 0 0#32 ^^^ m
  let y1 := xs.getD 1 0#32 ^^^ m
  let y2 := xs.getD 2 0#32 ^^^ m
  let y3 := (xs.getD 3 0#32 ^^^ m) + a2
  let c4 : BitVec 32 := if y3.ult a2 then 1#32 else 0#32
  let y4 := (xs.getD 4 0#32 ^^^ m) + c4
  let c5 : BitVec 32 := if y4.ult c4 then 1#32 else 0#32
  let y5 := (xs.getD 5 0#32 ^^^ m) + c5
  let c6 : BitVec 32 := if y5.ult c5 then 1#32 else 0#32
  let t6 := c6 + a2
  let y6 := (xs.getD 6 0#32 ^^^ m) + t6
  let c7 : BitVec 32 := if y6.ult t6 then 1#32 else 0#32
  let d7 := a2 - c7
  let y7 := (xs.getD 7 0#32 ^^^ m) - d7
  [y0, y1, y2, y3, y4, y5, y6, y7]

private theorem u32_xor_allOnes_toNat (x : BitVec 32) :
    (x ^^^ 0xFFFFFFFF#32).toNat = 2 ^ 32 - 1 - x.toNat := by
  have h : x ^^^ 0xFFFFFFFF#32 = ~~~x := by wnf_bv
  rw [h, BitVec.toNat_not]

/-- Exact mathematical theorem: for `evalWords32 xs < p256`, `evalWords32 (feCnegPWords xs neg) =
`feCnegP (evalWords32 xs) neg`. -/
theorem evalWords32_feCnegPWords {xs : List (BitVec 32)} (hxLen : xs.length = 8)
    (hxLt : evalWords32 xs < p256) (neg : Bool) :
    evalWords32 (feCnegPWords xs neg) = feCnegP (evalWords32 xs) neg := by
  match xs, hxLen with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    cases neg
    · simp only [feCnegPWords, feCnegP, Bool.false_eq_true, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        show (0#32 : BitVec 32) - 0#32 = 0#32 from rfl, BitVec.xor_zero, BitVec.add_zero,
        BitVec.sub_zero, show ∀ w : BitVec 32, w.ult 0#32 = false from fun w => by
          cases hu : w.ult 0#32
          · rfl
          · have := BitVec.ult_iff_toNat_lt.mp hu; simp at this]
    · unfold feCnegPWords feCnegP
      simp only [↓reduceIte, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      have hm : (0#32 : BitVec 32) - 1#32 = 0xFFFFFFFF#32 := rfl
      rw [hm]
      generalize hn0d : x0 ^^^ 0xFFFFFFFF#32 = n0
      generalize hn1d : x1 ^^^ 0xFFFFFFFF#32 = n1
      generalize hn2d : x2 ^^^ 0xFFFFFFFF#32 = n2
      generalize hn3d : x3 ^^^ 0xFFFFFFFF#32 = n3
      generalize hn4d : x4 ^^^ 0xFFFFFFFF#32 = n4
      generalize hn5d : x5 ^^^ 0xFFFFFFFF#32 = n5
      generalize hn6d : x6 ^^^ 0xFFFFFFFF#32 = n6
      generalize hn7d : x7 ^^^ 0xFFFFFFFF#32 = n7
      let y3 := n3 + 1#32; let c4 : BitVec 32 := if y3.ult 1#32 then 1#32 else 0#32
      let y4 := n4 + c4; let c5 : BitVec 32 := if y4.ult c4 then 1#32 else 0#32
      let y5 := n5 + c5; let c6 : BitVec 32 := if y5.ult c5 then 1#32 else 0#32
      let t6 := c6 + 1#32; let y6 := n6 + t6; let c7 : BitVec 32 := if y6.ult t6 then 1#32 else 0#32
      let d7 := 1#32 - c7; let y7 := n7 - d7
      have hn0 : (n0.toNat : Int) = (2 ^ 32 : Int) - 1 - x0.toNat := by
        rw [← hn0d]; have := u32_xor_allOnes_toNat x0; have := x0.isLt; omega
      have hn1 : (n1.toNat : Int) = (2 ^ 32 : Int) - 1 - x1.toNat := by
        rw [← hn1d]; have := u32_xor_allOnes_toNat x1; have := x1.isLt; omega
      have hn2 : (n2.toNat : Int) = (2 ^ 32 : Int) - 1 - x2.toNat := by
        rw [← hn2d]; have := u32_xor_allOnes_toNat x2; have := x2.isLt; omega
      have hn3 : (n3.toNat : Int) = (2 ^ 32 : Int) - 1 - x3.toNat := by
        rw [← hn3d]; have := u32_xor_allOnes_toNat x3; have := x3.isLt; omega
      have hn4 : (n4.toNat : Int) = (2 ^ 32 : Int) - 1 - x4.toNat := by
        rw [← hn4d]; have := u32_xor_allOnes_toNat x4; have := x4.isLt; omega
      have hn5 : (n5.toNat : Int) = (2 ^ 32 : Int) - 1 - x5.toNat := by
        rw [← hn5d]; have := u32_xor_allOnes_toNat x5; have := x5.isLt; omega
      have hn6 : (n6.toNat : Int) = (2 ^ 32 : Int) - 1 - x6.toNat := by
        rw [← hn6d]; have := u32_xor_allOnes_toNat x6; have := x6.isLt; omega
      have hn7 : (n7.toNat : Int) = (2 ^ 32 : Int) - 1 - x7.toNat := by
        rw [← hn7d]; have := u32_xor_allOnes_toNat x7; have := x7.isLt; omega
      have ⟨h3, hc4⟩ := u32_add_carry_right n3 1#32
      have e3 : (y3.toNat : Int) + (2 ^ 32 : Int) * c4.toNat = n3.toNat + 1 := by exact_mod_cast h3
      have ⟨h4, hc5⟩ := u32_add_carry_right n4 c4
      have e4 : (y4.toNat : Int) + (2 ^ 32 : Int) * c5.toNat = n4.toNat + c4.toNat := by
        exact_mod_cast h4
      have ⟨h5, hc6⟩ := u32_add_carry_right n5 c5
      have e5 : (y5.toNat : Int) + (2 ^ 32 : Int) * c6.toNat = n5.toNat + c5.toNat := by
        exact_mod_cast h5
      have hc6' : c6.toNat ≤ 1 := hc6
      have ht6 : t6.toNat = c6.toNat + 1 := by
        dsimp only [t6]
        rw [BitVec.toNat_add]
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have ⟨h6, hc7⟩ := u32_add_carry_right n6 t6
      have e6 : (y6.toNat : Int) + (2 ^ 32 : Int) * c7.toNat = n6.toNat + c6.toNat + 1 := by
        have h6' : y6.toNat + 2 ^ 32 * c7.toNat = n6.toNat + (c6.toNat + 1) := by rwa [← ht6]
        exact_mod_cast h6'
      have hc7' : c7.toNat ≤ 1 := hc7
      have hd7 : (d7.toNat : Int) = 1 - c7.toNat := by
        dsimp only [d7]
        have hsub := BitVec.toNat_sub 1#32 c7
        simp only [BitVec.toNat_ofNat] at hsub
        omega
      let b7 : BitVec 32 := if n7.ult d7 then 1#32 else 0#32
      have ⟨h7, hb7⟩ := u32_sub_borrow_int' n7 d7
      change (y7.toNat : Int) - (2 ^ 32 : Int) * (b7.toNat : Int) =
        (n7.toNat : Int) - (d7.toNat : Int) at h7
      have htot : (evalWords32 [n0, n1, n2, y3, y4, y5, y6, y7] : Int) -
          (2 ^ 256 : Int) * b7.toNat =
          ((2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 : Nat) : Int) -
          (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] : Int) := by
        have hP : ((2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 : Nat) : Int) =
            (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 + (2 ^ 32 : Int) ^ 3 -
              1 := by
          decide
        rw [hP]
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
          Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
        omega
      have hYlt : evalWords32 [n0, n1, n2, y3, y4, y5, y6, y7] < 2 ^ 256 := evalWords32_8_lt rfl
      have hPf := p256_formula
      have hPlt := p256_lt_pow256
      rw [← hPf] at htot
      have hb01 : b7.toNat = 0 ∨ b7.toNat = 1 := by
        have : b7.toNat ≤ 1 := hb7; omega
      clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 h3 h4 h5 h6 h7 e3 e4 e5 e6 hd7 ht6 hc4 hc5 hc6 hc6' hc7
        hc7' hb7
        hn0d hn1d hn2d hn3d hn4d hn5d hn6d hn7d hPf
      have hb0 : b7.toNat = 0 := by rcases hb01 with h | h <;> omega
      rw [hb0] at htot
      change evalWords32 [n0, n1, n2, y3, y4, y5, y6, y7] = _
      omega

/-- Exact 36-instruction straight-line body of `fe_cneg_p` (`+0x00..+0x52`, 82 B). -/
def feCnegPBodyInsns : List (Nat × Instr) :=
  [ (4, ⟨.SUB .s0 .x0 .a2⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 12⟩⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.ADD .a3 .a3 .a2⟩), (2,
    ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩)
  , (2, ⟨.LW .a5 ⟨.a1, .int64 16⟩⟩), (4, ⟨.SLTU .a4 .a3 .a2⟩), (2, ⟨.XOR .a5 .a5 .s0⟩), (2,
    ⟨.ADD .a5 .a5 .a4⟩), (2, ⟨.SW .a5 ⟨.a0, .int64 16⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 20⟩⟩), (4, ⟨.SLTU .a4 .a5 .a4⟩), (2, ⟨.XOR .a3 .a3 .s0⟩), (2,
    ⟨.ADD .a3 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 20⟩⟩)
  , (2, ⟨.LW .a5 ⟨.a1, .int64 24⟩⟩), (4, ⟨.SLTU .a4 .a3 .a4⟩), (2, ⟨.ADD .a4 .a4 .a2⟩), (2,
    ⟨.XOR .a5 .a5 .s0⟩), (2, ⟨.ADD .a5 .a5 .a4⟩), (2, ⟨.SW .a5 ⟨.a0, .int64 24⟩⟩)
  , (4, ⟨.SLTU .a4 .a5 .a4⟩), (2, ⟨.LW .a3 ⟨.a1, .int64 28⟩⟩), (2, ⟨.SUB .a2 .a2 .a4⟩), (2,
    ⟨.XOR .a3 .a3 .s0⟩), (2, ⟨.SUB .a3 .a3 .a2⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 28⟩⟩) ]

/-- `lut8_cneg` prologue (`+0x54..+0x5a`) and 4-word copy body (`+0x5a..+0x70`). -/
def lut8PrologueInsns : List (Nat × Instr) :=
  [ (2, ⟨.SLLI .a2 .a2 6⟩), (2, ⟨.ADD .a1 .a1 .a2⟩), (2, ⟨.ADDI .a4 .x0 (.int64 2)⟩) ]

noncomputable def lut8CopyBodyInsns : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 8⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 12⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 12⟩⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 16)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 16)⟩), (2,
    ⟨.ADDI .a4 .a4 (.int64 (-1))⟩) ]

private theorem cnegLut_streams_ok :
    checkHalfInsnStream (wordsToHalfwords sharedCnegLutWords) feCnegPBodyInsns = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedCnegLutWords).drop 41) [(2,
      ⟨.JALR .x0 .ra (.int64 0)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedCnegLutWords).drop 42) lut8PrologueInsns = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedCnegLutWords).drop 45) lut8CopyBodyInsns = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedCnegLutWords).drop 56) [(2,
      ⟨.BNE .a4 .x0 (.int64 (-22))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedCnegLutWords).drop 57) [(4,
      ⟨.ANDI .a2 .t2 (.int64 1)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedCnegLutWords).drop 59) [(2,
      ⟨.JAL .x0 (.int64 (-118))⟩)] = true := by
  decide +kernel

/-- Exact public `CtProfile.bao1x` leakage trace of `fe_cneg_p(a0, a1, neg)` at `base`, returning to
`ra`. -/
def feCnegPLeak (base a0 a1 ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch base 4
  , .fetch (base + 4#32) 2, .load a1 .W32, .fetch (base + 6#32) 2, .fetch (base + 8#32) 2,
    .store a0 .W32
  , .fetch (base + 10#32) 2, .load (a1 + 4#32) .W32, .fetch (base + 12#32) 2,
    .fetch (base + 14#32) 2, .store (a0 + 4#32) .W32
  , .fetch (base + 16#32) 2, .load (a1 + 8#32) .W32, .fetch (base + 18#32) 2,
    .fetch (base + 20#32) 2, .store (a0 + 8#32) .W32
  , .fetch (base + 22#32) 2, .load (a1 + 12#32) .W32, .fetch (base + 24#32) 2,
    .fetch (base + 26#32) 2, .fetch (base + 28#32) 2, .store (a0 + 12#32) .W32
  , .fetch (base + 30#32) 2, .load (a1 + 16#32) .W32, .fetch (base + 32#32) 4,
    .fetch (base + 36#32) 2, .fetch (base + 38#32) 2, .fetch (base + 40#32) 2,
      .store (a0 + 16#32) .W32
  , .fetch (base + 42#32) 2, .load (a1 + 20#32) .W32, .fetch (base + 44#32) 4,
    .fetch (base + 48#32) 2, .fetch (base + 50#32) 2, .fetch (base + 52#32) 2,
      .store (a0 + 20#32) .W32
  , .fetch (base + 54#32) 2, .load (a1 + 24#32) .W32, .fetch (base + 56#32) 4,
    .fetch (base + 60#32) 2, .fetch (base + 62#32) 2, .fetch (base + 64#32) 2,
      .fetch (base + 66#32) 2, .store (a0 + 24#32) .W32
  , .fetch (base + 68#32) 4, .fetch (base + 72#32) 2, .load (a1 + 28#32) .W32,
    .fetch (base + 74#32) 2, .fetch (base + 76#32) 2, .fetch (base + 78#32) 2,
      .fetch (base + 80#32) 2, .store (a0 + 28#32) .W32
  , .fetch (base + 82#32) 2, .jalr ra ]

/-- Exact `CtProfile.bao1x` leakage of `lut8_cneg(a0, tbl, idx, t2)` at `base` returning to `ra`. -/
def lut8CnegLeak (base a0 tbl : BitVec 32) (idx : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  let src := tbl + BitVec.ofNat 32 (64 * idx)
  [ .fetch (base + 84#32) 2, .fetch (base + 86#32) 2, .fetch (base + 88#32) 2
  , .fetch (base + 90#32) 2, .load src .W32, .fetch (base + 92#32) 2, .store a0 .W32
  , .fetch (base + 94#32) 2, .load (src + 4#32) .W32, .fetch (base + 96#32) 2,
    .store (a0 + 4#32) .W32
  , .fetch (base + 98#32) 2, .load (src + 8#32) .W32, .fetch (base + 100#32) 2,
    .store (a0 + 8#32) .W32
  , .fetch (base + 102#32) 2, .load (src + 12#32) .W32, .fetch (base + 104#32) 2,
    .store (a0 + 12#32) .W32
  , .fetch (base + 106#32) 2, .fetch (base + 108#32) 2, .fetch (base + 110#32) 2
  , .fetch (base + 112#32) 2, .branch true
  , .fetch (base + 90#32) 2, .load (src + 16#32) .W32, .fetch (base + 92#32) 2,
    .store (a0 + 16#32) .W32
  , .fetch (base + 94#32) 2, .load (src + 20#32) .W32, .fetch (base + 96#32) 2,
    .store (a0 + 20#32) .W32
  , .fetch (base + 98#32) 2, .load (src + 24#32) .W32, .fetch (base + 100#32) 2,
    .store (a0 + 24#32) .W32
  , .fetch (base + 102#32) 2, .load (src + 28#32) .W32, .fetch (base + 104#32) 2,
    .store (a0 + 28#32) .W32
  , .fetch (base + 106#32) 2, .fetch (base + 108#32) 2, .fetch (base + 110#32) 2
  , .fetch (base + 112#32) 2, .branch false
  , .fetch (base + 114#32) 4, .fetch (base + 118#32) 2, .jump ] ++
  feCnegPLeak base (a0 + 32#32) (src + 32#32) ra

/-- **O1_LUT8 Uniform-PC Constant-Time Certificate:** `fetchPcsOfLeak (lut8CnegLeak ...)` is 100%
independent of the secret table index `idx` and secret sign bit `t2`! -/
theorem fetchPcsOfLeak_lut8CnegLeak (base a0 tbl : BitVec 32) (idx₁ idx₂ : Nat) (ra : BitVec 32) :
    fetchPcsOfLeak (lut8CnegLeak base a0 tbl idx₁ ra) =
      fetchPcsOfLeak (lut8CnegLeak base a0 tbl idx₂ ra) := by
  simp only [lut8CnegLeak, feCnegPLeak, fetchPcsOfLeak_append, fetchPcsOfLeak]

private theorem list_drop_eq_cons_getD' {α : Type} (xs : List α) (d : α) (n : Nat)
    (hn : n < xs.length) : xs.drop n = xs.getD n d :: xs.drop (n + 1) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x rest ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m (by simp at hn; omega)

private theorem aliasSafeSrc_cell {a0 ptr : BitVec 32} {old src : List (BitVec 32)}
    {R : Mem 32 → Prop} {dm : Mem 32} {pfx : List (BitVec 32)} {i : Nat}
    (hlenO : old.length = 8) (hlenS : src.length = 8) (hpfx : pfx.length ≤ i) (hi : i < 8)
    (hsrc : AliasSafeSrc a0 ptr old src R)
    (hdm : dm =⋆ WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ R) :
    ∃ R' : Mem 32 → Prop,
      dm =⋆ Eq ((UInt32.ofBitVec (src.getD i 0#32)).At (ptr + BitVec.ofNat 32 (4 * i))) ⋆ R' := by
  rcases hsrc with ⟨rfl, rfl⟩ | ⟨Rx, hRx⟩
  · have hlen : (pfx ++ src.drop pfx.length).length = 8 := by simp [hlenS]; omega
    have hW := words8In_of_wordsAt hlen hdm
    have hget : (pfx ++ src.drop pfx.length).getD i 0#32 = src.getD i 0#32 := by
      simp only [List.getD, List.getElem?_append_right hpfx, List.getElem?_drop]
      rw [show pfx.length + (i - pfx.length) = i by omega]
    rw [← hget]; exact hW.2 i hi
  · have hstep : dm =⋆ WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ (WordsAt ptr src ⋆ Rx) :=
      Std.ExtHashMap.sep_mono (fun _ h => h) hRx hdm
    have hW := words8In_of_wordsAt hlenS (R := WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ Rx)
      (by ecancel)
    exact hW.2 i hi

private theorem wordsAt_update_next {dm : Mem 32} {a0 w : BitVec 32}
    {pfx old : List (BitVec 32)} {R : Mem 32 → Prop}
    (hlenO : old.length = 8) (hlt : pfx.length < 8)
    (hdm : dm =⋆ WordsAt a0 (pfx ++ old.drop pfx.length) ⋆ R) :
    ∃ R' : Mem 32 → Prop,
      (dm =⋆ Eq ((UInt32.ofBitVec (old.getD pfx.length 0#32)).At
        (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆ R') ∧
      ∀ dm' : Mem 32,
        (dm' =⋆ Eq ((UInt32.ofBitVec w).At (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆ R') →
        dm' =⋆ WordsAt a0 ((pfx ++ [w]) ++ old.drop (pfx.length + 1)) ⋆ R := by
  have hdrop : old.drop pfx.length = old.getD pfx.length 0#32 :: old.drop (pfx.length + 1) :=
    list_drop_eq_cons_getD' old 0#32 pfx.length (by omega)
  have hL : WordsAt a0 (pfx ++ old.drop pfx.length) =
      WordsAt a0 pfx ⋆
        (Eq ((UInt32.ofBitVec (old.getD pfx.length 0#32)).At
          (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆
        WordsAt (a0 + BitVec.ofNat 32 (4 * pfx.length) + 4#32) (old.drop (pfx.length + 1))) := by
    rw [hdrop, wordsAt_append a0 pfx _ (by simp; omega), WordsAt]
  have hR : WordsAt a0 ((pfx ++ [w]) ++ old.drop (pfx.length + 1)) =
      WordsAt a0 pfx ⋆
        (Eq ((UInt32.ofBitVec w).At (a0 + BitVec.ofNat 32 (4 * pfx.length))) ⋆
        WordsAt (a0 + BitVec.ofNat 32 (4 * pfx.length) + 4#32) (old.drop (pfx.length + 1))) := by
    rw [List.append_assoc, wordsAt_append a0 pfx _ (by simp; omega), List.singleton_append, WordsAt]
  rw [hL] at hdm
  refine ⟨WordsAt a0 pfx ⋆ WordsAt (a0 + BitVec.ofNat 32 (4 * pfx.length) + 4#32)
      (old.drop (pfx.length + 1)) ⋆ R, by ecancel, fun dm' hdm' => ?_⟩
  rw [hR]; ecancel

/-- **Shared `fe_cneg_p` (`cnegLutBase cid + 0x00`) CT Theorem (Verified ONCE for ALL 4 Cores!):**
Relocatable across arbitrary even `base` (`cnegLutBase cid`), arbitrary aliasing (`AliasSafeSrc`),
constant-time (`feCnegPLeak base a0 a1 ra`), computes `feCnegPWords xs neg`, preserves `a0`, `a1`,
`ra`, `sp`, `s1`, `gp`, `tp`, `t0`, `t1`, `t2`, `x26`, `x27`. -/
theorem fe_cneg_p_ct {base a0 a1 ra : BitVec 32} {old xs : List (BitVec 32)} {R : Mem 32 → Prop}
    {neg : Bool} {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (hfit : base.toNat + 120 ≤ 2 ^ 32) (hbaseEven : base.toNat % 2 = 0)
    (holdLen : old.length = 8) (hxLen : xs.length = 8)
    (ha0 : rf0.get .a0 = a0) (ha1 : rf0.get .a1 = a1)
    (ha2 : rf0.get .a2 = if neg then 1#32 else 0#32) (hra : rf0.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 old ⋆ R) (hx : AliasSafeSrc a0 a1 old xs R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCnegLutImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a0 (feCnegPWords xs neg) ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .a1 = a1 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ feCnegPLeak base a0 a1 ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 0⟩, tr0⟩ := by
  have hfit' : base.toNat + 4 * sharedCnegLutWords.length ≤ 2 ^ 32 := by
    rw [sharedCnegLutWords_length]; omega
  have hbodyChk := checkStraightLineBlock_of_halfStream (h0 :=
    0) hfit' hbaseEven cnegLut_streams_ok.1
  have hretFd := fetchDecode_of_halfStream_single (h0 := 41) hfit' hbaseEven cnegLut_streams_ok.2.1
  let a2v : BitVec 32 := if neg then 1#32 else 0#32
  let m : BitVec 32 := 0#32 - a2v
  let x0 := xs.getD 0 0#32; let x1 := xs.getD 1 0#32; let x2 := xs.getD 2 0#32; let x3 :=
    xs.getD 3 0#32
  let x4 := xs.getD 4 0#32; let x5 := xs.getD 5 0#32; let x6 := xs.getD 6 0#32; let x7 :=
    xs.getD 7 0#32
  let y0 := x0 ^^^ m; let y1 := x1 ^^^ m; let y2 := x2 ^^^ m
  let y3 := (x3 ^^^ m) + a2v; let c4 : BitVec 32 := if y3.ult a2v then 1#32 else 0#32
  let y4 := (x4 ^^^ m) + c4; let c5 : BitVec 32 := if y4.ult c4 then 1#32 else 0#32
  let y5 := (x5 ^^^ m) + c5; let c6 : BitVec 32 := if y5.ult c5 then 1#32 else 0#32
  let t6 := c6 + a2v; let y6 := (x6 ^^^ m) + t6; let c7 : BitVec 32 :=
    if y6.ult t6 then 1#32 else 0#32
  let d7 := a2v - c7; let y7 := (x7 ^^^ m) - d7
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have h8i : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
  have h12i : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
  have h16i : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
  have h20i : (20 : Int64).toBitVec.setWidth 32 = 20#32 := rfl
  have h24i : (24 : Int64).toBitVec.setWidth 32 = 24#32 := rfl
  have h28i : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
    (Q := fun st =>
      st.ms.pc = pcAt base 82 ∧
      (st.ms.data.dmem =⋆ WordsAt a0 [y0, y1, y2, y3, y4, y5, y6, y7] ⋆ R) ∧
      st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .a1 = a1 ∧
      (∀ r : Reg, r ≠ .s0 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
        st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ (feCnegPLeak base a0 a1 ra).take 52) ?_) ?_
  · unfold feCnegPBodyInsns
    refine sl_sub (v := m) (by rw [RegFile.get_x0, ha2]) fun r0 hr0 => ?_
    have hdm0 : dm0 =⋆ WordsAt a0 ([] ++ old.drop 0) ⋆ R := by simpa using hmem
    obtain ⟨Rx0, hRx0⟩ := aliasSafeSrc_cell (i := 0) holdLen hxLen (by decide) (by decide) hx hdm0
    obtain ⟨Rw0, hRw0, hUpd0⟩ := wordsAt_update_next (pfx := []) (w := y0) holdLen (by decide) hdm0
    refine sl_lw (a := a1) (v := x0) (R := Rx0)
      (by rw [hr0, RegFile.get_set_of_ne _ (by decide), ha1, h0i, BitVec.add_zero])
      (by rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at hRx0; exact hRx0)
      hal1 fun r1 hr1 => ?_
    refine sl_xor (v := y0) (by rw [hr1, RegFile.get_set_same _ (by decide),
      RegFile.get_set_of_ne _ (by decide),
      hr0, RegFile.get_set_same _ (by decide)]) fun r2 hr2 => ?_
    refine sl_sw (a := a0) (val := y0) (old := old.getD 0 0#32) (R := Rw0)
      (by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
        hr0, RegFile.get_set_of_ne _ (by decide), ha0, h0i, BitVec.add_zero])
      (by rw [hr2, RegFile.get_set_same _ (by decide)]) (by simpa using hRw0) hal0 fun dm1 hdm1 =>
        ?_
    have hdm1W : dm1 =⋆ WordsAt a0 ([y0] ++ old.drop 1) ⋆ R := hUpd0 dm1 (by simpa using hdm1)
    clear hdm0 hRx0 hRw0 hUpd0 hdm1
    obtain ⟨Rx1, hRx1⟩ := aliasSafeSrc_cell (i := 1) holdLen hxLen (by simp) (by decide) hx hdm1W
    obtain ⟨Rw1, hRw1, hUpd1⟩ := wordsAt_update_next (pfx := [y0]) (w := y1) holdLen (by simp) hdm1W
    refine sl_lw (a := a1 + 4#32) (v := x1) (R := Rx1)
      (by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
        hr0, RegFile.get_set_of_ne _ (by decide), ha1, h4i])
      hRx1 (isAligned_w32_add hal1 4 (by decide)) fun r3 hr3 => ?_
    refine sl_xor (v := y1) (by rw [hr3, RegFile.get_set_same _ (by decide),
      RegFile.get_set_of_ne _ (by decide),
      hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
      hr0, RegFile.get_set_same _ (by decide)]) fun r4 hr4 => ?_
    refine sl_sw (a := a0 + 4#32) (val := y1) (old := old.getD 1 0#32) (R := Rw1)
      (by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
        hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
        hr0, RegFile.get_set_of_ne _ (by decide), ha0, h4i])
      (by rw [hr4, RegFile.get_set_same _ (by decide)]) (by simpa using hRw1)
      (isAligned_w32_add hal0 4 (by decide)) fun dm2 hdm2 => ?_
    have hdm2W : dm2 =⋆ WordsAt a0 ([y0, y1] ++ old.drop 2) ⋆ R := hUpd1 dm2 (by simpa using hdm2)
    have hr4o : ∀ r, r ≠ .s0 → r ≠ .a3 → r4.get r = rf0.get r := fun r hs0 h3 => by
      rw [hr4, RegFile.get_set_of_ne _ h3.symm, hr3, RegFile.get_set_of_ne _ h3.symm,
        hr2, RegFile.get_set_of_ne _ h3.symm, hr1, RegFile.get_set_of_ne _ h3.symm,
        hr0, RegFile.get_set_of_ne _ hs0.symm]
    have hr4s0 : r4.get .s0 = m := by
      rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_of_ne _ (by decide),
        hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide),
        hr0, RegFile.get_set_same _ (by decide)]
    clear hdm1W hRx1 hRw1 hUpd1 hdm2 hr0 hr1 hr2 hr3 hr4
    obtain ⟨Rx2, hRx2⟩ := aliasSafeSrc_cell (i := 2) holdLen hxLen (by simp) (by decide) hx hdm2W
    obtain ⟨Rw2, hRw2, hUpd2⟩ := wordsAt_update_next (pfx := [y0,
      y1]) (w := y2) holdLen (by simp) hdm2W
    refine sl_lw (a := a1 + 8#32) (v := x2) (R := Rx2)
      (by rw [hr4o .a1 (by decide) (by decide), ha1, h8i]) hRx2
      (isAligned_w32_add hal1 8 (by decide)) fun r5 hr5 => ?_
    refine sl_xor (v := y2) (by rw [hr5, RegFile.get_set_same _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hr4s0]) fun r6 hr6 => ?_
    refine sl_sw (a := a0 + 8#32) (val := y2) (old := old.getD 2 0#32) (R := Rw2)
      (by rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
        hr4o .a0 (by decide) (by decide), ha0, h8i])
      (by rw [hr6, RegFile.get_set_same _ (by decide)]) (by simpa using hRw2)
      (isAligned_w32_add hal0 8 (by decide)) fun dm3 hdm3 => ?_
    have hdm3W : dm3 =⋆ WordsAt a0 ([y0, y1,
      y2] ++ old.drop 3) ⋆ R := hUpd2 dm3 (by simpa using hdm3)
    clear hdm2W hRx2 hRw2 hUpd2 hdm3
    obtain ⟨Rx3, hRx3⟩ := aliasSafeSrc_cell (i := 3) holdLen hxLen (by simp) (by decide) hx hdm3W
    obtain ⟨Rw3, hRw3, hUpd3⟩ := wordsAt_update_next (pfx := [y0, y1,
      y2]) (w := y3) holdLen (by simp) hdm3W
    refine sl_lw (a := a1 + 12#32) (v := x3) (R := Rx3)
      (by rw [hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
        hr4o .a1 (by decide) (by decide), ha1, h12i]) hRx3
      (isAligned_w32_add hal1 12 (by decide)) fun r7 hr7 => ?_
    refine sl_xor (v := x3 ^^^ m) (by
      rw [hr7, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr6, RegFile.get_set_of_ne _ (by decide), hr5, RegFile.get_set_of_ne _ (by decide),
          hr4s0]) fun r8 hr8 => ?_
    refine sl_add (v := y3) (by
      rw [hr8, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
        hr5, RegFile.get_set_of_ne _ (by decide), hr4o .a2 (by decide) (by decide),
          ha2]) fun r9 hr9 => ?_
    refine sl_sw (a := a0 + 12#32) (val := y3) (old := old.getD 3 0#32) (R := Rw3)
      (by rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
        hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
        hr5, RegFile.get_set_of_ne _ (by decide), hr4o .a0 (by decide) (by decide), ha0, h12i])
      (by rw [hr9, RegFile.get_set_same _ (by decide)]) (by simpa using hRw3)
      (isAligned_w32_add hal0 12 (by decide)) fun dm4 hdm4 => ?_
    have hdm4W : dm4 =⋆ WordsAt a0 ([y0, y1, y2,
      y3] ++ old.drop 4) ⋆ R := hUpd3 dm4 (by simpa using hdm4)
    have hr9o : ∀ r, r ≠ .s0 → r ≠ .a3 → r9.get r = rf0.get r := fun r hs0 h3 => by
      rw [hr9, RegFile.get_set_of_ne _ h3.symm, hr8, RegFile.get_set_of_ne _ h3.symm,
        hr7, RegFile.get_set_of_ne _ h3.symm, hr6, RegFile.get_set_of_ne _ h3.symm,
        hr5, RegFile.get_set_of_ne _ h3.symm, hr4o r hs0 h3]
    have hr9s0 : r9.get .s0 = m := by
      rw [hr9, RegFile.get_set_of_ne _ (by decide), hr8, RegFile.get_set_of_ne _ (by decide),
        hr7, RegFile.get_set_of_ne _ (by decide), hr6, RegFile.get_set_of_ne _ (by decide),
        hr5, RegFile.get_set_of_ne _ (by decide), hr4s0]
    have hr9a3 : r9.get .a3 = y3 := by rw [hr9, RegFile.get_set_same _ (by decide)]
    clear hdm3W hRx3 hRw3 hUpd3 hdm4 hr4o hr4s0 hr5 hr6 hr7 hr8 hr9
    obtain ⟨Rx4, hRx4⟩ := aliasSafeSrc_cell (i := 4) holdLen hxLen (by simp) (by decide) hx hdm4W
    obtain ⟨Rw4, hRw4, hUpd4⟩ := wordsAt_update_next (pfx := [y0, y1, y2,
      y3]) (w := y4) holdLen (by simp) hdm4W
    refine sl_lw (a := a1 + 16#32) (v := x4) (R := Rx4)
      (by rw [hr9o .a1 (by decide) (by decide), ha1, h16i]) hRx4
      (isAligned_w32_add hal1 16 (by decide)) fun r10 hr10 => ?_
    refine sl_sltu (v := c4) (by
      rw [hr10, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr9a3, hr9o .a2 (by decide) (by decide), ha2]) fun r11 hr11 => ?_
    refine sl_xor (v := x4 ^^^ m) (by
      rw [hr11, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr10, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr9s0]) fun r12 hr12 => ?_
    refine sl_add (v := y4) (by
      rw [hr12, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr11, RegFile.get_set_same _ (by decide)]) fun r13 hr13 => ?_
    refine sl_sw (a := a0 + 16#32) (val := y4) (old := old.getD 4 0#32) (R := Rw4)
      (by rw [hr13, RegFile.get_set_of_ne _ (by decide), hr12, RegFile.get_set_of_ne _ (by decide),
        hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_of_ne _ (by decide),
        hr9o .a0 (by decide) (by decide), ha0, h16i])
      (by rw [hr13, RegFile.get_set_same _ (by decide)]) (by simpa using hRw4)
      (isAligned_w32_add hal0 16 (by decide)) fun dm5 hdm5 => ?_
    have hdm5W : dm5 =⋆ WordsAt a0 ([y0, y1, y2, y3,
      y4] ++ old.drop 5) ⋆ R := hUpd4 dm5 (by simpa using hdm5)
    have hr13o : ∀ r, r ≠ .s0 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r13.get r = rf0.get r :=
      fun r hs0 h3 h4 h5 => by
        rw [hr13, RegFile.get_set_of_ne _ h5.symm, hr12, RegFile.get_set_of_ne _ h5.symm,
          hr11, RegFile.get_set_of_ne _ h4.symm, hr10, RegFile.get_set_of_ne _ h5.symm,
            hr9o r hs0 h3]
    have hr13s0 : r13.get .s0 = m := by
      rw [hr13, RegFile.get_set_of_ne _ (by decide), hr12, RegFile.get_set_of_ne _ (by decide),
        hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_of_ne _ (by decide), hr9s0]
    have hr13a4 : r13.get .a4 = c4 := by
      rw [hr13, RegFile.get_set_of_ne _ (by decide), hr12, RegFile.get_set_of_ne _ (by decide),
        hr11, RegFile.get_set_same _ (by decide)]
    have hr13a5 : r13.get .a5 = y4 := by rw [hr13, RegFile.get_set_same _ (by decide)]
    clear hdm4W hRx4 hRw4 hUpd4 hdm5 hr9o hr9s0 hr9a3 hr10 hr11 hr12 hr13
    obtain ⟨Rx5, hRx5⟩ := aliasSafeSrc_cell (i := 5) holdLen hxLen (by simp) (by decide) hx hdm5W
    obtain ⟨Rw5, hRw5, hUpd5⟩ := wordsAt_update_next (pfx := [y0, y1, y2, y3,
      y4]) (w := y5) holdLen (by simp) hdm5W
    refine sl_lw (a := a1 + 20#32) (v := x5) (R := Rx5)
      (by rw [hr13o .a1 (by decide) (by decide) (by decide) (by decide), ha1, h20i])
      hRx5 (isAligned_w32_add hal1 20 (by decide)) fun r14 hr14 => ?_
    refine sl_sltu (v := c5) (by
      rw [hr14, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr13a5,
        hr13a4]) fun r15 hr15 => ?_
    refine sl_xor (v := x5 ^^^ m) (by
      rw [hr15, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr14, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr13s0]) fun r16 hr16 => ?_
    refine sl_add (v := y5) (by
      rw [hr16, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr15, RegFile.get_set_same _ (by decide)]) fun r17 hr17 => ?_
    refine sl_sw (a := a0 + 20#32) (val := y5) (old := old.getD 5 0#32) (R := Rw5)
      (by rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
        hr15, RegFile.get_set_of_ne _ (by decide), hr14, RegFile.get_set_of_ne _ (by decide),
        hr13o .a0 (by decide) (by decide) (by decide) (by decide), ha0, h20i])
      (by rw [hr17, RegFile.get_set_same _ (by decide)]) (by simpa using hRw5)
      (isAligned_w32_add hal0 20 (by decide)) fun dm6 hdm6 => ?_
    have hdm6W : dm6 =⋆ WordsAt a0 ([y0, y1, y2, y3, y4,
      y5] ++ old.drop 6) ⋆ R := hUpd5 dm6 (by simpa using hdm6)
    have hr17o : ∀ r, r ≠ .s0 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r17.get r = rf0.get r :=
      fun r hs0 h3 h4 h5 => by
        rw [hr17, RegFile.get_set_of_ne _ h3.symm, hr16, RegFile.get_set_of_ne _ h3.symm,
          hr15, RegFile.get_set_of_ne _ h4.symm, hr14, RegFile.get_set_of_ne _ h3.symm,
            hr13o r hs0 h3 h4 h5]
    have hr17s0 : r17.get .s0 = m := by
      rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
        hr15, RegFile.get_set_of_ne _ (by decide), hr14, RegFile.get_set_of_ne _ (by decide),
          hr13s0]
    have hr17a4 : r17.get .a4 = c5 := by
      rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16, RegFile.get_set_of_ne _ (by decide),
        hr15, RegFile.get_set_same _ (by decide)]
    have hr17a3 : r17.get .a3 = y5 := by rw [hr17, RegFile.get_set_same _ (by decide)]
    clear hdm5W hRx5 hRw5 hUpd5 hdm6 hr13o hr13s0 hr13a4 hr13a5 hr14 hr15 hr16 hr17
    obtain ⟨Rx6, hRx6⟩ := aliasSafeSrc_cell (i := 6) holdLen hxLen (by simp) (by decide) hx hdm6W
    obtain ⟨Rw6, hRw6, hUpd6⟩ := wordsAt_update_next (pfx := [y0, y1, y2, y3, y4,
      y5]) (w := y6) holdLen (by simp) hdm6W
    refine sl_lw (a := a1 + 24#32) (v := x6) (R := Rx6)
      (by rw [hr17o .a1 (by decide) (by decide) (by decide) (by decide), ha1, h24i])
      hRx6 (isAligned_w32_add hal1 24 (by decide)) fun r18 hr18 => ?_
    refine sl_sltu (v := c6) (by
      rw [hr18, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr17a3,
        hr17a4]) fun r19 hr19 => ?_
    refine sl_add (v := t6) (by
      rw [hr19, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr18, RegFile.get_set_of_ne _ (by decide),
          hr17o .a2 (by decide) (by decide) (by decide) (by decide), ha2]) fun r20 hr20 => ?_
    refine sl_xor (v := x6 ^^^ m) (by
      rw [hr20, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr19, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr18, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hr17s0]) fun r21 hr21 => ?_
    refine sl_add (v := y6) (by
      rw [hr21, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_same _ (by decide)]) fun r22 hr22 => ?_
    refine sl_sw (a := a0 + 24#32) (val := y6) (old := old.getD 6 0#32) (R := Rw6)
      (by rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_of_ne _ (by decide), hr19, RegFile.get_set_of_ne _ (by decide),
        hr18, RegFile.get_set_of_ne _ (by decide),
        hr17o .a0 (by decide) (by decide) (by decide) (by decide), ha0, h24i])
      (by rw [hr22, RegFile.get_set_same _ (by decide)]) (by simpa using hRw6)
      (isAligned_w32_add hal0 24 (by decide)) fun dm7 hdm7 => ?_
    have hdm7W : dm7 =⋆ WordsAt a0 ([y0, y1, y2, y3, y4, y5,
      y6] ++ old.drop 7) ⋆ R := hUpd6 dm7 (by simpa using hdm7)
    have hr22o : ∀ r, r ≠ .s0 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r22.get r = rf0.get r :=
      fun r hs0 h3 h4 h5 => by
        rw [hr22, RegFile.get_set_of_ne _ h5.symm, hr21, RegFile.get_set_of_ne _ h5.symm,
          hr20, RegFile.get_set_of_ne _ h4.symm, hr19, RegFile.get_set_of_ne _ h4.symm,
          hr18, RegFile.get_set_of_ne _ h5.symm, hr17o r hs0 h3 h4 h5]
    have hr22s0 : r22.get .s0 = m := by
      rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_of_ne _ (by decide), hr19, RegFile.get_set_of_ne _ (by decide),
        hr18, RegFile.get_set_of_ne _ (by decide), hr17s0]
    have hr22a4 : r22.get .a4 = t6 := by
      rw [hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_same _ (by decide)]
    have hr22a5 : r22.get .a5 = y6 := by rw [hr22, RegFile.get_set_same _ (by decide)]
    clear hdm6W hRx6 hRw6 hUpd6 hdm7 hr17o hr17s0 hr17a4 hr17a3 hr18 hr19 hr20 hr21 hr22
    obtain ⟨Rx7, hRx7⟩ := aliasSafeSrc_cell (i := 7) holdLen hxLen (by simp) (by decide) hx hdm7W
    obtain ⟨Rw7, hRw7, hUpd7⟩ := wordsAt_update_next (pfx := [y0, y1, y2, y3, y4, y5,
      y6]) (w := y7) holdLen (by simp) hdm7W
    refine sl_sltu (v := c7) (by rw [hr22a5, hr22a4]) fun r23 hr23 => ?_
    refine sl_lw (a := a1 + 28#32) (v := x7) (R := Rx7)
      (by rw [hr23, RegFile.get_set_of_ne _ (by decide),
        hr22o .a1 (by decide) (by decide) (by decide) (by decide), ha1, h28i])
      hRx7 (isAligned_w32_add hal1 28 (by decide)) fun r24 hr24 => ?_
    refine sl_sub (v := d7) (by
      rw [hr24, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr23, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        hr22o .a2 (by decide) (by decide) (by decide) (by decide), ha2]) fun r25 hr25 => ?_
    refine sl_xor (v := x7 ^^^ m) (by
      rw [hr25, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr24, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr23, RegFile.get_set_of_ne _ (by decide), hr22s0]) fun r26 hr26 => ?_
    refine sl_sub (v := y7) (by
      rw [hr26, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr25, RegFile.get_set_same _ (by decide)]) fun r27 hr27 => ?_
    refine sl_sw (a := a0 + 28#32) (val := y7) (old := old.getD 7 0#32) (R := Rw7)
      (by rw [hr27, RegFile.get_set_of_ne _ (by decide), hr26, RegFile.get_set_of_ne _ (by decide),
        hr25, RegFile.get_set_of_ne _ (by decide), hr24, RegFile.get_set_of_ne _ (by decide),
        hr23, RegFile.get_set_of_ne _ (by decide),
        hr22o .a0 (by decide) (by decide) (by decide) (by decide), ha0, h28i])
      (by rw [hr27, RegFile.get_set_same _ (by decide)]) (by simpa using hRw7)
      (isAligned_w32_add hal0 28 (by decide)) fun dm8 hdm8 => ?_
    have hdm8W : dm8 =⋆ WordsAt a0 [y0, y1, y2, y3, y4, y5, y6, y7] ⋆ R := by
      have h1 := hUpd7 dm8 (by simpa using hdm8)
      rw [List.drop_eq_nil_of_le (by simp [holdLen]), List.append_nil] at h1
      exact h1
    have hr27o : ∀ r, r ≠ .s0 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r27.get r = rf0.get r :=
      fun r hs0 h2 h3 h4 h5 => by
        rw [hr27, RegFile.get_set_of_ne _ h3.symm, hr26, RegFile.get_set_of_ne _ h3.symm,
          hr25, RegFile.get_set_of_ne _ h2.symm, hr24, RegFile.get_set_of_ne _ h3.symm,
          hr23, RegFile.get_set_of_ne _ h4.symm, hr22o r hs0 h3 h4 h5]
    refine execStraightLineCT_nil ⟨rfl, hdm8W,
      (hr27o .a0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0,
      (hr27o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha1,
      hr27o, ?_⟩
    simp only [feCnegPLeak, BitVec.add_zero, List.take, List.append_assoc, List.cons_append,
      List.nil_append]
  · rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩ ⟨rfl, hdm1, ha0_1, ha1_1, hoth1, htr1⟩
    dsimp only at hdm1 ha0_1 ha1_1 hoth1 htr1
    refine byteStepCT_jr_done hretFd
      ((hoth1 .ra (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra) hraEven ?_
    refine ⟨rfl, hdm1, ha0_1, ha1_1, hoth1, ?_⟩
    rw [htr1]
    simp only [feCnegPLeak, List.take, List.append_assoc, List.cons_append, List.nil_append]

/-- **Shared `lut8_cneg` (`cnegLutBase cid + 0x54`) CT Theorem (Verified ONCE for ALL 4 Cores!):**
Copies `xs` (8 words) from `tbl + 64 * idx` to `a0`, and conditionally negates `ys` (8 words) from
`tbl + 64 * idx + 32` into `a0 + 32` using `t2.getLsbD 0`, returning `a0_out = a0 + 32` with
`fetchPcsOfLeak` completely independent of `idx` and `t2`! -/
theorem lut8_cneg_ct {base a0 tbl ra t2Val : BitVec 32} {idx : Nat}
    {oldX oldY xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (hfit : base.toNat + 120 ≤ 2 ^ 32) (hbaseEven : base.toNat % 2 = 0)
    (_hidxLt : idx < 8)
    (hoxLen : oldX.length = 8) (hoyLen : oldY.length = 8)
    (hxLen : xs.length = 8) (hyLen : ys.length = 8)
    (ha0 : rf0.get .a0 = a0) (ha1 : rf0.get .a1 = tbl)
    (ha2 : rf0.get .a2 = BitVec.ofNat 32 idx) (ht2 : rf0.get .t2 = t2Val)
    (hra : rf0.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (haltbl : isAligned .W32 tbl = true)
    (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 oldX ⋆ WordsAt (a0 + 32#32) oldY ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) xs ⋆
      WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ys ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCnegLutImg base)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a0 xs ⋆
          WordsAt (a0 + 32#32) (feCnegPWords ys (t2Val.getLsbD 0)) ⋆
          WordsAt (tbl + BitVec.ofNat 32 (64 * idx)) xs ⋆
          WordsAt (tbl + BitVec.ofNat 32 (64 * idx) + 32#32) ys ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 + 32#32 ∧
        (∀ r : Reg, r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 →
          st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ lut8CnegLeak base a0 tbl idx ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt base 84⟩, tr0⟩ := by
  have hfit' : base.toNat + 4 * sharedCnegLutWords.length ≤ 2 ^ 32 := by
    rw [sharedCnegLutWords_length]; omega
  have hproChk := checkStraightLineBlock_of_halfStream (h0 :=
    42) hfit' hbaseEven cnegLut_streams_ok.2.2.1
  have hcpyChk := checkStraightLineBlock_of_halfStream (h0 :=
    45) hfit' hbaseEven cnegLut_streams_ok.2.2.2.1
  have hbneFd := fetchDecode_of_halfStream_single (h0 :=
    56) hfit' hbaseEven cnegLut_streams_ok.2.2.2.2.1
  have handChk := checkStraightLineBlock_of_halfStream (h0 :=
    57) hfit' hbaseEven cnegLut_streams_ok.2.2.2.2.2.1
  have hjalFd := fetchDecode_of_halfStream_single (h0 :=
    59) hfit' hbaseEven cnegLut_streams_ok.2.2.2.2.2.2
  let src := tbl + BitVec.ofNat 32 (64 * idx)
  have hshl6 : BitVec.ofNat 32 idx <<< 6 = BitVec.ofNat 32 (64 * idx) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have halSrc : isAligned .W32 src = true := isAligned_w32_add haltbl (64 * idx) (by omega)
  let cell (v a : BitVec 32) : Mem 32 → Prop := Eq ((UInt32.ofBitVec v).At a)
  match oldX, hoxLen, xs, hxLen with
  | [ox0, ox1, ox2, ox3, ox4, ox5, ox6, ox7], _, [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    let R0 := WordsAt (a0 + 32#32) oldY ⋆ WordsAt (src + 32#32) ys ⋆ R
    have hmem0 : dm0 =⋆ WordsAt a0 [ox0, ox1, ox2, ox3, ox4, ox5, ox6, ox7] ⋆
        WordsAt src [x0, x1, x2, x3, x4, x5, x6, x7] ⋆ R0 := by
      dsimp only [R0, src]
      ecancel
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hproChk
      (Q := fun st =>
        st.ms.pc = pcAt base 90 ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .a1 = src ∧ st.ms.data.regs.get .a4 =
          2#32 ∧
        (∀ r, r ≠ .a1 → r ≠ .a2 → r ≠ .a4 → st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ [.fetch (base + 84#32) 2, .fetch (base + 86#32) 2,
          .fetch (base + 88#32) 2]) ?_) ?_
    · unfold lut8PrologueInsns
      refine sl_slli (by decide) (v := BitVec.ofNat 32 (64 * idx)) (by rw [ha2,
        hshl6]) fun r1 hr1 => ?_
      refine sl_add (v := src) (by rw [hr1, RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), ha1]) fun r2 hr2 => ?_
      refine sl_addi (v := 2#32) (by rw [RegFile.get_x0, BitVec.zero_add]; rfl) fun r3 hr3 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_of_ne _ (by decide),
          hr1, RegFile.get_set_of_ne _ (by decide), ha0],
        by rw [hr3, RegFile.get_set_of_ne _ (by decide), hr2, RegFile.get_set_same _ (by decide)],
        by rw [hr3, RegFile.get_set_same _ (by decide)],
        fun r h1 h2 h4 => by rw [hr3, RegFile.get_set_of_ne _ h4.symm, hr2,
          RegFile.get_set_of_ne _ h1.symm, hr1, RegFile.get_set_of_ne _ h2.symm], ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · rintro ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩ ⟨rfl, rfl, h1a0, h1a1, h1a4, h1o, h1tr⟩
      dsimp only at h1a0 h1a1 h1a4 h1o h1tr
      have hCopy4 : ∀ {dstP srcP rem o0 o1 o2 o3 v0 v1 v2 v3 : BitVec 32}
          {Rf : Mem 32 → Prop} {rfI : RegFile 32} {dmI : Mem 32} {csrsI : CsrFile 32}
            {trI : LeakTrace 32},
          rfI.get .a0 = dstP → rfI.get .a1 = srcP → rfI.get .a4 = rem →
          isAligned .W32 dstP = true → isAligned .W32 srcP = true →
          (dmI =⋆ cell o0 dstP ⋆ cell o1 (dstP + 4#32) ⋆ cell o2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆
            cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆ cell v3 (srcP + 12#32) ⋆
              Rf) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCnegLutImg base)
            (fun st =>
              st.ms.pc = pcAt base 112 ∧
              (st.ms.data.dmem =⋆ cell v0 dstP ⋆ cell v1 (dstP + 4#32) ⋆ cell v2 (dstP + 8#32) ⋆
                cell v3 (dstP + 12#32) ⋆
                cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
                  cell v3 (srcP + 12#32) ⋆ Rf) ∧
              st.ms.data.regs.get .a0 = dstP + 16#32 ∧ st.ms.data.regs.get .a1 = srcP + 16#32 ∧
              st.ms.data.regs.get .a4 = rem + (-1#32) ∧
              (∀ r, r ≠ .a0 → r ≠ .a1 → r ≠ .a3 → r ≠ .a4 → st.ms.data.regs.get r = rfI.get r) ∧
              st.leak = trI ++
                [ .fetch (base + 90#32) 2, .load srcP .W32, .fetch (base + 92#32) 2,
                  .store dstP .W32
                , .fetch (base + 94#32) 2, .load (srcP + 4#32) .W32, .fetch (base + 96#32) 2,
                  .store (dstP + 4#32) .W32
                , .fetch (base + 98#32) 2, .load (srcP + 8#32) .W32, .fetch (base + 100#32) 2,
                  .store (dstP + 8#32) .W32
                , .fetch (base + 102#32) 2, .load (srcP + 12#32) .W32, .fetch (base + 104#32) 2,
                  .store (dstP + 12#32) .W32
                , .fetch (base + 106#32) 2, .fetch (base + 108#32) 2, .fetch (base + 110#32) 2 ])
            ⟨⟨⟨rfI, dmI, csrsI⟩, pcAt base 90⟩, trI⟩ := by
        intro dstP srcP rem o0 o1 o2 o3 v0 v1 v2 v3 Rf rfI dmI csrsI trI hda hsa hrm halD halS hdmI
        refine straightLineBlock_sound (cfg := Config.rv32imc) hcpyChk ?_
        unfold lut8CopyBodyInsns
        have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
        have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
        have h8i : (8 : Int64).toBitVec.setWidth 32 = 8#32 := rfl
        have h12i : (12 : Int64).toBitVec.setWidth 32 = 12#32 := rfl
        have h16i : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
        have hm1i : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := rfl
        refine sl_lw (a := srcP) (v := v0) (R := cell o0 dstP ⋆ cell o1 (dstP + 4#32) ⋆
          cell o2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by
            rw [hsa, h0i, BitVec.add_zero]) (by
            dsimp only [cell] at hdmI ⊢; ecancel) halS fun q1 hq1 => ?_
        refine sl_sw (a := dstP) (val := v0) (old := o0) (R := cell o1 (dstP + 4#32) ⋆
          cell o2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by rw [hq1, RegFile.get_set_of_ne _ (by decide), hda, h0i, BitVec.add_zero])
          (by
            rw [hq1, RegFile.get_set_same _ (by decide)]) (by
            dsimp only [cell] at hdmI ⊢; ecancel) halD fun d1 hd1 => ?_
        clear hdmI
        refine sl_lw (a := srcP + 4#32) (v := v1) (R := cell v0 dstP ⋆ cell o1 (dstP + 4#32) ⋆
          cell o2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v0 srcP ⋆ cell v2 (srcP + 8#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by
            rw [hq1, RegFile.get_set_of_ne _ (by decide), hsa,
            h4i]) (by dsimp only [cell] at hd1 ⊢; ecancel)
          (isAligned_w32_add halS 4 (by decide)) fun q2 hq2 => ?_
        refine sl_sw (a := dstP + 4#32) (val := v1) (old := o1) (R := cell v0 dstP ⋆
          cell o2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by rw [hq2, RegFile.get_set_of_ne _ (by decide), hq1,
            RegFile.get_set_of_ne _ (by decide), hda, h4i])
          (by rw [hq2, RegFile.get_set_same _ (by decide)]) (by dsimp only [cell] at hd1 ⊢; ecancel)
          (isAligned_w32_add halD 4 (by decide)) fun d2 hd2 => ?_
        clear hd1
        refine sl_lw (a := srcP + 8#32) (v := v2) (R := cell v0 dstP ⋆ cell v1 (dstP + 4#32) ⋆
          cell o2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by rw [hq2, RegFile.get_set_of_ne _ (by decide), hq1,
            RegFile.get_set_of_ne _ (by decide), hsa, h8i])
          (by
            dsimp only [cell] at hd2 ⊢; ecancel) (isAligned_w32_add halS 8 (by
            decide)) fun q3 hq3 => ?_
        refine sl_sw (a := dstP + 8#32) (val := v2) (old := o2) (R := cell v0 dstP ⋆
          cell v1 (dstP + 4#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by rw [hq3, RegFile.get_set_of_ne _ (by decide), hq2,
            RegFile.get_set_of_ne _ (by decide),
            hq1, RegFile.get_set_of_ne _ (by decide), hda, h8i])
          (by rw [hq3, RegFile.get_set_same _ (by decide)]) (by dsimp only [cell] at hd2 ⊢; ecancel)
          (isAligned_w32_add halD 8 (by decide)) fun d3 hd3 => ?_
        clear hd2
        refine sl_lw (a := srcP + 12#32) (v := v3) (R := cell v0 dstP ⋆ cell v1 (dstP + 4#32) ⋆
          cell v2 (dstP + 8#32) ⋆
            cell o3 (dstP + 12#32) ⋆ cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
              Rf)
          (by rw [hq3, RegFile.get_set_of_ne _ (by decide), hq2,
            RegFile.get_set_of_ne _ (by decide),
            hq1, RegFile.get_set_of_ne _ (by decide), hsa, h12i])
          (by
            dsimp only [cell] at hd3 ⊢; ecancel) (isAligned_w32_add halS 12 (by
            decide)) fun q4 hq4 => ?_
        refine sl_sw (a := dstP + 12#32) (val := v3) (old := o3) (R := cell v0 dstP ⋆
          cell v1 (dstP + 4#32) ⋆
            cell v2 (dstP + 8#32) ⋆ cell v0 srcP ⋆ cell v1 (srcP + 4#32) ⋆ cell v2 (srcP + 8#32) ⋆
              cell v3 (srcP + 12#32) ⋆ Rf)
          (by rw [hq4, RegFile.get_set_of_ne _ (by decide), hq3,
            RegFile.get_set_of_ne _ (by decide),
            hq2, RegFile.get_set_of_ne _ (by decide), hq1, RegFile.get_set_of_ne _ (by decide),
              hda, h12i])
          (by rw [hq4, RegFile.get_set_same _ (by decide)]) (by dsimp only [cell] at hd3 ⊢; ecancel)
          (isAligned_w32_add halD 12 (by decide)) fun d4 hd4 => ?_
        clear hd3
        have hq4o : ∀ r, r ≠ .a3 → q4.get r = rfI.get r := fun r h3 => by
          rw [hq4, RegFile.get_set_of_ne _ h3.symm, hq3, RegFile.get_set_of_ne _ h3.symm,
            hq2, RegFile.get_set_of_ne _ h3.symm, hq1, RegFile.get_set_of_ne _ h3.symm]
        refine sl_addi (v := dstP + 16#32) (by rw [hq4o .a0 (by decide), hda,
          h16i]) fun q5 hq5 => ?_
        refine sl_addi (v := srcP + 16#32) (by rw [hq5, RegFile.get_set_of_ne _ (by decide),
          hq4o .a1 (by decide), hsa, h16i]) fun q6 hq6 => ?_
        refine sl_addi (v := rem + (-1#32)) (by
          rw [hq6, RegFile.get_set_of_ne _ (by decide), hq5, RegFile.get_set_of_ne _ (by decide),
            hq4o .a4 (by decide), hrm, hm1i]) fun q7 hq7 => ?_
        refine execStraightLineCT_nil ⟨rfl, by dsimp only [cell] at hd4 ⊢; ecancel,
          by rw [hq7, RegFile.get_set_of_ne _ (by decide), hq6,
            RegFile.get_set_of_ne _ (by decide), hq5, RegFile.get_set_same _ (by decide)],
          by rw [hq7, RegFile.get_set_of_ne _ (by decide), hq6, RegFile.get_set_same _ (by decide)],
          by rw [hq7, RegFile.get_set_same _ (by decide)],
          fun r h0 h1 h3 h4 => by
            rw [hq7, RegFile.get_set_of_ne _ h4.symm, hq6, RegFile.get_set_of_ne _ h1.symm,
              hq5, RegFile.get_set_of_ne _ h0.symm, hq4o r h3], ?_⟩
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hWords8 : ∀ p w0 w1 w2 w3 w4 w5 w6 w7,
          WordsAt p [w0, w1, w2, w3, w4, w5, w6, w7] =
            (cell w0 p ⋆ cell w1 (p + 4#32) ⋆ cell w2 (p + 8#32) ⋆ cell w3 (p + 12#32)) ⋆
            (cell w4 (p + 16#32) ⋆ cell w5 (p + 16#32 + 4#32) ⋆
              cell w6 (p + 16#32 + 8#32) ⋆ cell w7 (p + 16#32 + 12#32)) ⋆
            WordsAt (p + 32#32) [] := by
        intro p w0 w1 w2 w3 w4 w5 w6 w7
        simp only [WordsAt, cell, BitVec.add_assoc,
          show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
          show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
          show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl,
          show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
          show (8#32 : BitVec 32) + 4#32 = 12#32 from rfl,
          show (12#32 : BitVec 32) + 4#32 = 16#32 from rfl,
          show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
          show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl,
          show (28#32 : BitVec 32) + 4#32 = 32#32 from rfl]
        funext m
        apply propext
        constructor <;> (intro h; ecancel)
      rw [hWords8 a0, hWords8 src] at hmem0
      let R1 : Mem 32 → Prop := WordsAt (a0 + 32#32) [] ⋆ WordsAt (src + 32#32) [] ⋆ R0
      refine eventually_trans _ _ _ _ (hCopy4 h1a0 h1a1 h1a4 hal0 halSrc
        (Rf := cell ox4 (a0 + 16#32) ⋆ cell ox5 (a0 + 16#32 + 4#32) ⋆ cell ox6 (a0 + 16#32 + 8#32) ⋆
          cell ox7 (a0 + 16#32 + 12#32) ⋆ cell x4 (src + 16#32) ⋆ cell x5 (src + 16#32 + 4#32) ⋆
          cell x6 (src + 16#32 + 8#32) ⋆ cell x7 (src + 16#32 + 12#32) ⋆ R1)
        (by dsimp only [R1]; ecancel)) ?_
      rintro ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩ ⟨rfl, h2dm, h2a0, h2a1, h2a4, h2o, h2tr⟩
      dsimp only at h2dm h2a0 h2a1 h2a4 h2o h2tr
      have hbaseEv90 : (base + BitVec.ofNat 32 90).toNat % 2 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hbaseEv0 : (base + BitVec.ofNat 32 0).toNat % 2 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      refine byteStepCT_bne_step hbneFd (tgtOff := 90) (by rw [BitVec.add_assoc]; rfl) hbaseEv90
        (fun _ => ?_) (fun heq => by rw [h2a4, RegFile.get_x0] at heq; exact absurd heq (by decide))
      refine eventually_trans _ _ _ _ (hCopy4 h2a0 h2a1 h2a4
        (isAligned_w32_add hal0 16 (by decide)) (isAligned_w32_add halSrc 16 (by decide))
        (Rf := cell x0 a0 ⋆ cell x1 (a0 + 4#32) ⋆ cell x2 (a0 + 8#32) ⋆ cell x3 (a0 + 12#32) ⋆
          cell x0 src ⋆ cell x1 (src + 4#32) ⋆ cell x2 (src + 8#32) ⋆ cell x3 (src + 12#32) ⋆ R1)
        (by ecancel)) ?_
      rintro ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩ ⟨rfl, h3dm, h3a0, h3a1, h3a4, h3o, h3tr⟩
      dsimp only at h3dm h3a0 h3a1 h3a4 h3o h3tr
      refine byteStepCT_bne_step hbneFd (tgtOff := 90) (by rw [BitVec.add_assoc]; rfl) hbaseEv90
        (fun hne => by rw [h3a4, RegFile.get_x0] at hne; exact absurd (by decide) hne) (fun _ => ?_)
      have ha0_32 : a0 + 16#32 + 16#32 = a0 + 32#32 := by rw [BitVec.add_assoc]; rfl
      have hsrc_32 : src + 16#32 + 16#32 = src + 32#32 := by rw [BitVec.add_assoc]; rfl
      rw [ha0_32] at h3a0
      rw [hsrc_32] at h3a1
      have h3t2 : rf3.get .t2 = t2Val := by
        rw [h3o .t2 (by decide) (by decide) (by decide) (by decide),
          h2o .t2 (by decide) (by decide) (by decide) (by decide),
          h1o .t2 (by decide) (by decide) (by decide), ht2]
      have hAnd1 : t2Val &&& (1 : Int64).toBitVec.setWidth 32 =
          if t2Val.getLsbD 0 then 1#32 else 0#32 := by
        show t2Val &&& 1#32 = if t2Val.getLsbD 0 then 1#32 else 0#32
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [BitVec.getLsbD_and]
        cases i with
        | zero => cases hb : t2Val.getLsbD 0 <;> simp
        | succ n =>
          have h1 : (1#32 : BitVec 32).getLsbD (n + 1) = false := by
            simp [BitVec.getLsbD, Nat.testBit_succ]
          cases t2Val.getLsbD 0 <;> simp [h1]
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) handChk
        (Q := fun st =>
          st.ms.pc = pcAt base 118 ∧ st.ms.data.dmem = dm3 ∧
          st.ms.data.regs.get .a0 = a0 + 32#32 ∧ st.ms.data.regs.get .a1 = src + 32#32 ∧
          st.ms.data.regs.get .a2 = (if t2Val.getLsbD 0 then 1#32 else 0#32) ∧
          (∀ r, r ≠ .a0 → r ≠ .a1 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → st.ms.data.regs.get r =
            rf0.get r) ∧
          st.leak = tr3 ++ [.fetch (base + 112#32) 2, .branch false,
            .fetch (base + 114#32) 4]) ?_) ?_
      · refine sl_andi (v := if t2Val.getLsbD 0 then 1#32 else 0#32) (by rw [h3t2,
          hAnd1]) fun q8 hq8 => ?_
        refine execStraightLineCT_nil ⟨rfl, rfl,
          by rw [hq8, RegFile.get_set_of_ne _ (by decide), h3a0],
          by rw [hq8, RegFile.get_set_of_ne _ (by decide), h3a1],
          by rw [hq8, RegFile.get_set_same _ (by decide)],
          fun r h0 h1 h2 h3 h4 => by
            rw [hq8, RegFile.get_set_of_ne _ h2.symm, h3o r h0 h1 h3 h4,
              h2o r h0 h1 h3 h4, h1o r h1 h2 h4], ?_⟩
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · rintro ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩ ⟨rfl, rfl, h4a0, h4a1, h4a2, h4o, h4tr⟩
        dsimp only at h4a0 h4a1 h4a2 h4o h4tr
        refine byteStepCT_jal_step hjalFd (tgtOff := 0) (by rw [BitVec.add_assoc]; rfl) hbaseEv0 ?_
        have hdm4' : dm4 =⋆ WordsAt (a0 + 32#32) oldY ⋆
            (WordsAt (src + 32#32) ys ⋆ WordsAt a0 [x0, x1, x2, x3, x4, x5, x6, x7] ⋆
              WordsAt src [x0, x1, x2, x3, x4, x5, x6, x7] ⋆ R) := by
          rw [hWords8 a0, hWords8 src]
          dsimp only [R1, R0] at h3dm
          ecancel
        refine eventually_trans _ _ _ _
          (fe_cneg_p_ct (base := base) (a0 := a0 + 32#32) (a1 := src + 32#32) (ra := ra)
            (old := oldY) (xs := ys) (neg := t2Val.getLsbD 0) hfit hbaseEven hoyLen hyLen
            (by rw [RegFile.get_set_of_ne _ (by decide), h4a0])
            (by rw [RegFile.get_set_of_ne _ (by decide), h4a1])
            (by rw [RegFile.get_set_of_ne _ (by decide), h4a2])
            (by
              rw [RegFile.get_set_of_ne _ (by decide),
                h4o .ra (by decide) (by decide) (by decide) (by decide) (by decide), hra])
            (isAligned_w32_add hal0 32 (by decide)) (isAligned_w32_add halSrc 32 (by decide))
            hraEven hdm4'
            (Or.inr ⟨WordsAt a0 [x0, x1, x2, x3, x4, x5, x6, x7] ⋆
              WordsAt src [x0, x1, x2, x3, x4, x5, x6, x7] ⋆ R, fun _ h => by ecancel⟩)) ?_
        rintro stOut ⟨hpcOut, hdmOut, ha0Out, _, hothOut, htrOut⟩
        refine .done _ ⟨hpcOut, by dsimp only [src] at hdmOut; ecancel, ha0Out,
          fun r hs0 h0 h1 h2 h3 h4 h5 => ?_, ?_⟩
        · rw [hothOut r hs0 h2 h3 h4 h5]
          by_cases hx0 : r = .x0
          · subst hx0
            rw [RegFile.get_x0, RegFile.get_x0]
          · rw [RegFile.get_set_of_ne _ (Ne.symm hx0), h4o r h0 h1 h2 h3 h4]
        · rw [htrOut, h4tr, h3tr, h2tr, h1tr]
          simp only [lut8CnegLeak, src, BitVec.add_assoc,
            show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
            show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
            show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl,
            List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
