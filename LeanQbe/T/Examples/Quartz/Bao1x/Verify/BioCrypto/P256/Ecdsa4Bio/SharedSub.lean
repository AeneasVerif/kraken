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
# Shared P-256 `fe_sub` (`0x00c0`) Verified Once for All 4 Cores (`Ecdsa4Bio.SharedSub`)

Verifies `fe_sub(a0=out, a1=x, a2=y)` (`0x00c0`, 162 B in `sharedFieldImg`, 100% identical across
all 4 cores `p256_4core_c{0,1,2,3}`), natively on `BioKrakenKit v2` (`Kraken.RISCV.CTByteSem` with
`CtProfile.bao1x` + `Kraken.SeparationMem` + `P256FieldMath.feLazySub_spec`).
Uses read-only `Words8In` for both inputs (arbitrary aliasing with `a0`, `a1`, `a2`), factors the
7-instruction `LAZY_SUB_REG` macro into a single reusable `sl_lazySubLimb` lemma, and tail-jumps
to `lazy_fold_sub_reg_ct`.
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

private theorem sharedField_fit'' :
    (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
  rw [sharedFieldWords_length]; decide

/-- Exact 1-limb subtract-with-borrow `(u, bout)` matching `LAZY_SUB_REG`. -/
def sbb1 (x y bin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if x.ult bin then 1#32 else 0#32
  let t := x - bin
  let b2 : BitVec 32 := if t.ult y then 1#32 else 0#32
  (t - y, b2 + b1)

private theorem u32_sub_borrow_int (x y : BitVec 32) :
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

theorem sbb1_spec (x y bin : BitVec 32) (hbin : bin.toNat ≤ 1) :
    let p := sbb1 x y bin
    ((p.1.toNat : Int) - (2 ^ 32 : Int) * (p.2.toNat : Int) =
      (x.toNat : Int) - (y.toNat : Int) - (bin.toNat : Int)) ∧ p.2.toNat ≤ 1 := by
  have hx := x.isLt; have hy := y.isLt; have hb := bin.isLt
  have ⟨h1, hb1⟩ := u32_sub_borrow_int x bin
  have ⟨h2, hb2⟩ := u32_sub_borrow_int (x - bin) y
  dsimp only [sbb1] at h1 h2 hb1 hb2 ⊢
  let b1 : BitVec 32 := if x.ult bin then 1#32 else 0#32
  let b2 : BitVec 32 := if (x - bin).ult y then 1#32 else 0#32
  have hnotboth : b2.toNat + b1.toNat ≤ 1 := by
    have hb1' : b1.toNat ≤ 1 := hb1
    have hb2' : b2.toNat ≤ 1 := hb2
    by_cases h1t : b1.toNat = 0
    · omega
    · have hb1eq : b1.toNat = 1 := by omega
      have hxb : x.toNat < bin.toNat := by
        by_cases h : x.toNat < bin.toNat
        · exact h
        · have hf : x.ult bin = false := by
            cases hu : x.ult bin
            · rfl
            · exact absurd (BitVec.ult_iff_toNat_lt.mp hu) h
          have : b1.toNat = 0 := by simp [b1, hf]
          omega
      have h1' : ((x - bin).toNat : Int) - (2 ^ 32 : Int) * (b1.toNat : Int) =
        (x.toNat : Int) - (bin.toNat : Int) := h1
      have htx : (x - bin).toNat = 2 ^ 32 - 1 := by omega
      have hlt2 : ((x - bin).ult y) = false := by
        cases hu : (x - bin).ult y
        · rfl
        · have := BitVec.ult_iff_toNat_lt.mp hu; omega
      have hb2eq : b2.toNat = 0 := by simp [b2, hlt2]
      omega
  have hadd : (b2 + b1).toNat = b2.toNat + b1.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  change ((x - bin - y).toNat : Int) - (2 ^ 32 : Int) * ((b2 + b1).toNat : Int) = _ ∧
    (b2 + b1).toNat ≤ 1
  rw [hadd]; dsimp only [b1, b2] at h1 h2 hnotboth ⊢; omega

/-- Exact 8-limb ripple subtraction + lazy fold matching `fe_sub`. -/
def feSubWords (xs ys : List (BitVec 32)) : List (BitVec 32) :=
  let (u0, b0) := sbb1 (xs.getD 0 0#32) (ys.getD 0 0#32) 0#32
  let (u1, b1) := sbb1 (xs.getD 1 0#32) (ys.getD 1 0#32) b0
  let (u2, b2) := sbb1 (xs.getD 2 0#32) (ys.getD 2 0#32) b1
  let (u3, b3) := sbb1 (xs.getD 3 0#32) (ys.getD 3 0#32) b2
  let (u4, b4) := sbb1 (xs.getD 4 0#32) (ys.getD 4 0#32) b3
  let (u5, b5) := sbb1 (xs.getD 5 0#32) (ys.getD 5 0#32) b4
  let (u6, b6) := sbb1 (xs.getD 6 0#32) (ys.getD 6 0#32) b5
  let (u7, b7) := sbb1 (xs.getD 7 0#32) (ys.getD 7 0#32) b6
  let z : BitVec 32 := if u7.ult b7 then 1#32 else 0#32
  lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)

/-- Exact mathematical theorem: `evalWords32 (feSubWords xs ys) = feLazySub (evalWords32 xs)
(evalWords32 ys)`. -/
theorem evalWords32_feSubWords {xs ys : List (BitVec 32)} (hx : xs.length = 8) (hy : ys.length =
  8) :
    evalWords32 (feSubWords xs ys) = feLazySub (evalWords32 xs) (evalWords32 ys) ∧
    evalWords32 (feSubWords xs ys) < 2 ^ 256 ∧
    ((evalWords32 (feSubWords xs ys) : Int) % (p256 : Int) =
      ((evalWords32 xs : Int) - (evalWords32 ys : Int)) % (p256 : Int)) := by
  match xs, hx, ys, hy with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _, [y0, y1, y2, y3, y4, y5, y6, y7], _ =>
    rcases p0 : sbb1 x0 y0 0#32 with ⟨u0, b0⟩
    have ⟨h0, hb0⟩ := sbb1_spec x0 y0 0#32 (by decide); rw [p0] at h0 hb0
    rcases p1 : sbb1 x1 y1 b0 with ⟨u1, b1⟩
    have ⟨h1, hb1⟩ := sbb1_spec x1 y1 b0 hb0; rw [p1] at h1 hb1
    rcases p2 : sbb1 x2 y2 b1 with ⟨u2, b2⟩
    have ⟨h2, hb2⟩ := sbb1_spec x2 y2 b1 hb1; rw [p2] at h2 hb2
    rcases p3 : sbb1 x3 y3 b2 with ⟨u3, b3⟩
    have ⟨h3, hb3⟩ := sbb1_spec x3 y3 b2 hb2; rw [p3] at h3 hb3
    rcases p4 : sbb1 x4 y4 b3 with ⟨u4, b4⟩
    have ⟨h4, hb4⟩ := sbb1_spec x4 y4 b3 hb3; rw [p4] at h4 hb4
    rcases p5 : sbb1 x5 y5 b4 with ⟨u5, b5⟩
    have ⟨h5, hb5⟩ := sbb1_spec x5 y5 b4 hb4; rw [p5] at h5 hb5
    rcases p6 : sbb1 x6 y6 b5 with ⟨u6, b6⟩
    have ⟨h6, hb6⟩ := sbb1_spec x6 y6 b5 hb5; rw [p6] at h6 hb6
    rcases p7 : sbb1 x7 y7 b6 with ⟨u7, b7⟩
    have ⟨h7, hb7⟩ := sbb1_spec x7 y7 b6 hb6; rw [p7] at h7 hb7
    let z : BitVec 32 := if u7.ult b7 then 1#32 else 0#32
    have hzc : z.toNat ≤ 1 := by dsimp only [z]; cases u7.ult b7 <;> decide
    have hkNat : (b7 + z).toNat = b7.toNat + z.toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hb7 hzc)
        (by decide))
    have hXlt : evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hYlt : evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hUlt : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hdiff : (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] : Int) -
        (2 ^ 256 : Int) * (b7.toNat : Int) =
        (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] : Int) -
        (evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7] : Int) := by
      have e0 : (u0.toNat : Int) - (2 ^ 32 : Int) * b0.toNat = x0.toNat - y0.toNat := by
        simpa using h0
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
        Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      rw [show (2 ^ 256 : Int) = (2 ^ 32 : Int) ^ 8 by rw [← Int.pow_mul]]
      generalize (2 ^ 32 : Int) = B at e0 h1 h2 h3 h4 h5 h6 h7 ⊢
      grobner
    have hBeq : (if evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] <
        evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7] then 1 else 0) = b7.toNat := by
      have h01 : b7.toNat = 0 ∨ b7.toNat = 1 := by omega
      rcases h01 with hb0' | hb1'
      · rw [hb0'] at hdiff ⊢
        have hge : evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7] ≤
            evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] := by omega
        simp [Nat.not_lt.mpr hge]
      · rw [hb1'] at hdiff ⊢
        have hlt : evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] <
            evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7] := by omega
        simp [hlt]
    have hUeq : (if evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] <
        evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]
        then evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] + 2 ^ 256 -
          evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]
        else evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] -
          evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := by
      by_cases hlt : evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7] <
          evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7] <;> simp only [hlt,
            ↓reduceIte] at hBeq ⊢ <;> omega
    have hU7eq : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] / 2 ^ 224 = u7.toNat := by
      have hlo : evalWords32 [u0, u1, u2, u3, u4, u5, u6] < 2 ^ 224 :=
        evalWords32_lt_pow [u0, u1, u2, u3, u4, u5, u6]
      have hsp := evalWords32_append [u0, u1, u2, u3, u4, u5, u6] [u7]
      rw [show [u0, u1, u2, u3, u4, u5, u6] ++ [u7] = [u0, u1, u2, u3, u4, u5, u6, u7] from rfl,
          show [u0, u1, u2, u3, u4, u5, u6].length = 7 from rfl,
          show 32 * 7 = 224 from rfl,
          show evalWords32 [u7] = u7.toNat from by simp [evalWords32_cons, evalWords32_nil]] at hsp
      rw [hsp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlo,
        Nat.zero_add]
    have hZeq : (if u7.toNat < b7.toNat then 1 else 0) = z.toNat := by
      dsimp only [z]
      by_cases hlt : u7.toNat < b7.toNat
      · have hu : u7.ult b7 = true := BitVec.ult_iff_toNat_lt.mpr hlt
        simp [hlt, hu]
      · have hu : u7.ult b7 = false := by
          cases h' : u7.ult b7
          · rfl
          · exact absurd (BitVec.ult_iff_toNat_lt.mp h') hlt
        simp [hlt, hu]
    have hKeq : feLazySubK (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7])
        (evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) = (b7 + z).toNat := by
      dsimp only [feLazySubK]; rw [hBeq, hUeq, hU7eq, hZeq, hkNat]
    have hkle2 : (b7 + z).toNat ≤ 2 := by
      rw [hkNat]; exact Nat.add_le_add hb7 hzc
    have hEq : evalWords32 (feSubWords [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5,
      y6, y7]) =
        feLazySub (evalWords32 [x0, x1, x2, x3, x4, x5, x6, x7])
          (evalWords32 [y0, y1, y2, y3, y4, y5, y6, y7]) := by
      have hFold : feSubWords [x0, x1, x2, x3, x4, x5, x6, x7] [y0, y1, y2, y3, y4, y5, y6, y7] =
          lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z) := by
        simp only [feSubWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, p0, p1, p2, p3, p4, p5, p6, p7, z]
      have hSubMod := evalWords32_lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z) (by omega)
      have hResLt : evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) < 2 ^ 256 :=
        evalWords32_8_lt rfl
      have hDlt := p256Delta_lt_pow224
      rw [hFold]; dsimp only [feLazySub]; rw [hUeq, hKeq]
      have hKdLt : (b7 + z).toNat * p256Delta < 2 ^ 256 := by
        have h224 : 2 * 2 ^ 224 < 2 ^ 256 := by decide
        have h1 : (b7 + z).toNat * p256Delta ≤ 2 * p256Delta := Nat.mul_le_mul_right _ hkle2
        omega
      have hq : (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) +
          (b7 + z).toNat * p256Delta) / 2 ^ 256 ≤ 1 := by omega
      have hdiv := Nat.mod_add_div
        (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) + (b7 +
          z).toNat * p256Delta) (2 ^ 256)
      rw [hSubMod] at hdiv
      have h01 : (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) +
          (b7 + z).toNat * p256Delta) / 2 ^ 256 = 0 ∨
          (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) +
          (b7 + z).toNat * p256Delta) / 2 ^ 256 = 1 := by omega
      rcases h01 with hq0 | hq1
      · rw [hq0, Nat.mul_zero, Nat.add_zero] at hdiv
        have hrew : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 * 2 ^ 256 -
            (b7 + z).toNat * p256Delta =
            evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) + 2 ^ 256 * 2 := by
              omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hResLt]
      · rw [hq1, Nat.mul_one] at hdiv
        have hrew : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 * 2 ^ 256 -
            (b7 + z).toNat * p256Delta =
            evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 (b7 + z)) + 2 ^ 256 * 1 := by
              omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hResLt]
    have hSpec := feLazySub_spec hXlt hYlt
    exact ⟨hEq, by rw [hEq]; exact hSpec.2.1, by rw [hEq]; exact hSpec.2.2.2⟩

/-- 7-instruction `LAZY_SUB_REG reg, off` block (`20 B`). -/
def feSubLimbInsns (reg : Reg) (off : Int64) : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 off⟩⟩)
  , (2, ⟨.LW .a4 ⟨.a2, .int64 off⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩)
  , (2, ⟨.SUB .a3 .a3 .a5⟩)
  , (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB reg .a3 .a4⟩)
  , (2, ⟨.ADD .a5 .a5 .t0⟩) ]

/-- Exact 56-instruction straight-line prefix of `fe_sub` (`0x00c0..0x0160`, 160 B). -/
noncomputable def feSubBodyInsns : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩)
  , (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (4, ⟨.SUB .s0 .a3 .a4⟩) ] ++
  feSubLimbInsns .s1 4 ++ feSubLimbInsns .gp 8 ++ feSubLimbInsns .tp 12 ++
  feSubLimbInsns .x26 16 ++ feSubLimbInsns .x27 20 ++
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 24⟩⟩)
  , (2, ⟨.LW .a4 ⟨.a2, .int64 24⟩⟩)
  , (4, ⟨.SLTU .t0 .a3 .a5⟩)
  , (2, ⟨.SUB .a3 .a3 .a5⟩)
  , (4, ⟨.SLTU .a5 .a3 .a4⟩)
  , (2, ⟨.SUB .a3 .a3 .a4⟩)
  , (2, ⟨.ADD .t1 .x0 .a3⟩)
  , (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.LW .a1 ⟨.a1, .int64 28⟩⟩)
  , (2, ⟨.LW .a2 ⟨.a2, .int64 28⟩⟩)
  , (4, ⟨.SLTU .a4 .a1 .a5⟩)
  , (2, ⟨.SUB .a1 .a1 .a5⟩)
  , (4, ⟨.SLTU .a5 .a1 .a2⟩)
  , (4, ⟨.SUB .a2 .a1 .a2⟩)
  , (2, ⟨.ADD .a5 .a5 .a4⟩)
  , (4, ⟨.SLTU .a4 .a2 .a5⟩)
  , (2, ⟨.ADD .a1 .x0 .t1⟩)
  , (2, ⟨.ADD .a5 .a5 .a4⟩) ]

private theorem feSub_streams_ok :
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 92) feSubBodyInsns = true ∧
    checkHalfInsnStream ((wordsToHalfwords sharedFieldWords).drop 172)
      [(2, ⟨.JAL .x0 (.int64 (-344))⟩)] = true := by
  decide +kernel

/-- Exact `CtProfile.bao1x` leakage of 1 `LAZY_SUB_REG` limb at `pc0`, offset `off`. -/
def feSubLimbLeak (pc0 a1 a2 off : BitVec 32) : LeakTrace 32 :=
  [ .fetch pc0 2, .load (a1 + off) .W32, .fetch (pc0 + 2#32) 2, .load (a2 + off) .W32
  , .fetch (pc0 + 4#32) 4, .fetch (pc0 + 8#32) 2, .fetch (pc0 + 10#32) 4
  , .fetch (pc0 + 14#32) 4, .fetch (pc0 + 18#32) 2 ]

/-- Exact public `CtProfile.bao1x` leakage trace of `fe_sub(a0, a1, a2)` returning to `ra`. -/
def feSubLeak (a0 a1 a2 ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x00c0#32 2, .load a1 .W32, .fetch 0x00c2#32 2, .load a2 .W32
  , .fetch 0x00c4#32 4, .fetch 0x00c8#32 4 ] ++
  feSubLimbLeak 0x00cc#32 a1 a2 4#32 ++ feSubLimbLeak 0x00e0#32 a1 a2 8#32 ++
  feSubLimbLeak 0x00f4#32 a1 a2 12#32 ++ feSubLimbLeak 0x0108#32 a1 a2 16#32 ++
  feSubLimbLeak 0x011c#32 a1 a2 20#32 ++
  [ .fetch 0x0130#32 2, .load (a1 + 24#32) .W32, .fetch 0x0132#32 2, .load (a2 + 24#32) .W32
  , .fetch 0x0134#32 4, .fetch 0x0138#32 2, .fetch 0x013a#32 4, .fetch 0x013e#32 2
  , .fetch 0x0140#32 2, .fetch 0x0142#32 2
  , .fetch 0x0144#32 2, .load (a1 + 28#32) .W32, .fetch 0x0146#32 2, .load (a2 + 28#32) .W32
  , .fetch 0x0148#32 4, .fetch 0x014c#32 2, .fetch 0x014e#32 4, .fetch 0x0152#32 4
  , .fetch 0x0156#32 2, .fetch 0x0158#32 4, .fetch 0x015c#32 2, .fetch 0x015e#32 2
  , .fetch 0x0160#32 2, .jump ] ++
  lazyFoldSubLeak a0 ra

/-- Reusable 7-instruction `LAZY_SUB_REG` stepper: steps one limb in `O(1)` proof size! -/
private theorem sl_lazySubLimb {reg : Reg} {off : Int64} {rest : List (Nat × Instr)}
    {base : BitVec 32} {pcOff : Nat} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    {a1 a2 x y bin u bout : BitVec 32} {Rx Ry : Mem 32 → Prop}
    (hreg : reg ≠ .x0 ∧ reg ≠ .a1 ∧ reg ≠ .a2 ∧ reg ≠ .a3 ∧ reg ≠ .a4 ∧ reg ≠ .a5 ∧ reg ≠ .t0)
    (hsbb : sbb1 x y bin = (u, bout))
    (ha1 : rf.get .a1 = a1) (ha2 : rf.get .a2 = a2) (ha5 : rf.get .a5 = bin)
    (hmx : dm =⋆ Eq ((UInt32.ofBitVec x).At (a1 + off.toBitVec.setWidth 32)) ⋆ Rx)
    (hmy : dm =⋆ Eq ((UInt32.ofBitVec y).At (a2 + off.toBitVec.setWidth 32)) ⋆ Ry)
    (hal1 : isAligned .W32 (a1 + off.toBitVec.setWidth 32) = true)
    (hal2 : isAligned .W32 (a2 + off.toBitVec.setWidth 32) = true)
    (hcont : ∀ rf' : RegFile 32,
      rf'.get reg = u → rf'.get .a5 = bout →
      (∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → r ≠ reg → rf'.get r = rf.get r) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (pcOff + 20)⟩,
          tr ++ [ .fetch (base + BitVec.ofNat 32 pcOff) 2,
            .load (a1 + off.toBitVec.setWidth 32) .W32
                , .fetch (base + BitVec.ofNat 32 (pcOff + 2)) 2,
                  .load (a2 + off.toBitVec.setWidth 32) .W32
                , .fetch (base + BitVec.ofNat 32 (pcOff + 4)) 4,
                  .fetch (base + BitVec.ofNat 32 (pcOff + 8)) 2
                , .fetch (base + BitVec.ofNat 32 (pcOff + 10)) 4,
                  .fetch (base + BitVec.ofNat 32 (pcOff + 14)) 4
                , .fetch (base + BitVec.ofNat 32 (pcOff + 18)) 2 ]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base pcOff⟩, tr⟩ (feSubLimbInsns reg off ++ rest) Q := by
  have ⟨hreg0, _, _, _, _, hreg5, hregt0⟩ := hreg
  unfold sbb1 at hsbb
  have huEq : x - bin - y = u := congrArg Prod.fst hsbb
  have hbEq : (if (x - bin).ult y then 1#32 else 0#32) + (if x.ult bin then 1#32 else 0#32) =
    bout :=
    congrArg Prod.snd hsbb
  unfold feSubLimbInsns; dsimp only [List.cons_append, List.nil_append]
  refine sl_lw (v := x) (R := Rx) (by rw [ha1]) hmx hal1 fun r1 hr1 => ?_
  refine sl_lw (v := y) (R := Ry) (by rw [hr1, RegFile.get_set_of_ne _ (by decide),
    ha2]) hmy hal2 fun r2 hr2 => ?_
  have hr2a3 : r2.get .a3 = x := by rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1,
    RegFile.get_set_same _ (by decide)]
  have hr2a4 : r2.get .a4 = y := by rw [hr2, RegFile.get_set_same _ (by decide)]
  have hr2a5 : r2.get .a5 = bin := by
    rw [hr2, RegFile.get_set_of_ne _ (by decide), hr1, RegFile.get_set_of_ne _ (by decide), ha5]
  refine sl_sltu (v := if x.ult bin then 1#32 else 0#32) (by rw [hr2a3, hr2a5]) fun r3 hr3 => ?_
  refine sl_sub (v := x - bin) (by
    rw [hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr2a3,
      hr2a5]) fun r4 hr4 => ?_
  refine sl_sltu (v := if (x - bin).ult y then 1#32 else 0#32) (by
    rw [hr4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr3, RegFile.get_set_of_ne _ (by decide), hr2a4]) fun r5 hr5 => ?_
  refine sl_sub (v := u) (by
    rw [hr5, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr4, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr3, RegFile.get_set_of_ne _ (by decide), hr2a4, huEq]) fun r6 hr6 => ?_
  refine sl_add (v := bout) (by
    rw [hr6, RegFile.get_set_of_ne _ hreg5, RegFile.get_set_of_ne _ hregt0,
      hr5, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
      hr4, RegFile.get_set_of_ne _ (by decide), hr3, RegFile.get_set_same _ (by decide),
        hbEq]) fun r7 hr7 => ?_
  simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
  exact hcont r7 (by rw [hr7, RegFile.get_set_of_ne _ hreg5.symm, hr6,
    RegFile.get_set_same _ hreg0])
    (by rw [hr7, RegFile.get_set_same _ (by decide)]) fun r h3 h4 h5 ht0 hrg => by
      rw [hr7, RegFile.get_set_of_ne _ h5.symm, hr6, RegFile.get_set_of_ne _ hrg.symm,
        hr5, RegFile.get_set_of_ne _ h5.symm, hr4, RegFile.get_set_of_ne _ h3.symm,
        hr3, RegFile.get_set_of_ne _ ht0.symm, hr2, RegFile.get_set_of_ne _ h4.symm,
        hr1, RegFile.get_set_of_ne _ h3.symm]

/-- **Shared `fe_sub` (`0x00c0`) CT Theorem (Verified ONCE for ALL 4 Cores!):**
For ANY 8-limb inputs `xs, ys` read via `Words8In` (arbitrary aliasing with `a0`, `a1`, `a2`!),
`fe_sub` runs in constant time (`feSubLeak a0 a1 a2 ra`), writes `feSubWords xs ys` (equal to
`feLazySub (evalWords32 xs) (evalWords32 ys) < 2^256` and `≡ X - Y (mod p256)`) into `WordsAt a0`,
preserves `a0`, `ra`, `sp`, `t2`, and returns via `ret`. -/
theorem fe_sub_ct {a0 a1 a2 ra : BitVec 32} {old xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    {rf0 : RegFile 32} {dm0 : Mem 32} {csrs0 : CsrFile 32} {tr0 : LeakTrace 32}
    (holdLen : old.length = 8)
    (ha0 : rf0.get .a0 = a0) (ha1 : rf0.get .a1 = a1) (ha2 : rf0.get .a2 = a2)
    (hra : rf0.get .ra = ra)
    (hal0 : isAligned .W32 a0 = true) (hal1 : isAligned .W32 a1 = true)
    (hal2 : isAligned .W32 a2 = true) (hraEven : ra.getLsbD 0 = false)
    (hmem : dm0 =⋆ WordsAt a0 old ⋆ R)
    (hx : Words8In dm0 a1 xs) (hy : Words8In dm0 a2 ys) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a0 (feSubWords xs ys) ⋆ R) ∧
        st.ms.data.regs.get .a0 = a0 ∧
        (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t2 → st.ms.data.regs.get r = rf0.get r) ∧
        st.leak = tr0 ++ feSubLeak a0 a1 a2 ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 184⟩, tr0⟩ := by
  have hbodyChk := checkStraightLineBlock_of_halfStream (h0 := 92) sharedField_fit'' (by decide)
    feSub_streams_ok.1
  have hjalFd := fetchDecode_of_halfStream_single (h0 := 172) sharedField_fit'' (by decide)
    feSub_streams_ok.2
  rcases hp0 : sbb1 (xs.getD 0 0#32) (ys.getD 0 0#32) 0#32 with ⟨u0, b0⟩
  rcases hp1 : sbb1 (xs.getD 1 0#32) (ys.getD 1 0#32) b0 with ⟨u1, b1⟩
  rcases hp2 : sbb1 (xs.getD 2 0#32) (ys.getD 2 0#32) b1 with ⟨u2, b2⟩
  rcases hp3 : sbb1 (xs.getD 3 0#32) (ys.getD 3 0#32) b2 with ⟨u3, b3⟩
  rcases hp4 : sbb1 (xs.getD 4 0#32) (ys.getD 4 0#32) b3 with ⟨u4, b4⟩
  rcases hp5 : sbb1 (xs.getD 5 0#32) (ys.getD 5 0#32) b4 with ⟨u5, b5⟩
  rcases hp6 : sbb1 (xs.getD 6 0#32) (ys.getD 6 0#32) b5 with ⟨u6, b6⟩
  rcases hp7 : sbb1 (xs.getD 7 0#32) (ys.getD 7 0#32) b6 with ⟨u7, b7⟩
  let zBit : BitVec 32 := if u7.ult b7 then 1#32 else 0#32
  let kFold : BitVec 32 := b7 + zBit
  have hu0Eq : xs.getD 0 0#32 - ys.getD 0 0#32 = u0 ∧
      (if (xs.getD 0 0#32).ult (ys.getD 0 0#32) then 1#32 else 0#32) = b0 := by
    unfold sbb1 at hp0
    have hlt0 : (xs.getD 0 0#32).ult 0#32 = false := by
      cases hu : (xs.getD 0 0#32).ult 0#32
      · rfl
      · have := BitVec.ult_iff_toNat_lt.mp hu; simp at this
    simp only [hlt0, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.add_zero] at hp0
    exact ⟨congrArg Prod.fst hp0, congrArg Prod.snd hp0⟩
  obtain ⟨Rx0, hRx0⟩ := hx.2 0 (by decide); obtain ⟨Ry0, hRy0⟩ := hy.2 0 (by decide)
  obtain ⟨Rx1, hRx1⟩ := hx.2 1 (by decide); obtain ⟨Ry1, hRy1⟩ := hy.2 1 (by decide)
  obtain ⟨Rx2, hRx2⟩ := hx.2 2 (by decide); obtain ⟨Ry2, hRy2⟩ := hy.2 2 (by decide)
  obtain ⟨Rx3, hRx3⟩ := hx.2 3 (by decide); obtain ⟨Ry3, hRy3⟩ := hy.2 3 (by decide)
  obtain ⟨Rx4, hRx4⟩ := hx.2 4 (by decide); obtain ⟨Ry4, hRy4⟩ := hy.2 4 (by decide)
  obtain ⟨Rx5, hRx5⟩ := hx.2 5 (by decide); obtain ⟨Ry5, hRy5⟩ := hy.2 5 (by decide)
  obtain ⟨Rx6, hRx6⟩ := hx.2 6 (by decide); obtain ⟨Ry6, hRy6⟩ := hy.2 6 (by decide)
  obtain ⟨Rx7, hRx7⟩ := hx.2 7 (by decide); obtain ⟨Ry7, hRy7⟩ := hy.2 7 (by decide)
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x0008#32 344 ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .a5 = kFold ∧
      st.ms.data.regs.get .s0 = u0 ∧ st.ms.data.regs.get .s1 = u1 ∧
      st.ms.data.regs.get .gp = u2 ∧ st.ms.data.regs.get .tp = u3 ∧
      st.ms.data.regs.get .x26 = u4 ∧ st.ms.data.regs.get .x27 = u5 ∧
      st.ms.data.regs.get .a1 = u6 ∧ st.ms.data.regs.get .a2 = u7 ∧
      (∀ r : Reg, r = .ra ∨ r = .sp ∨ r = .t2 → st.ms.data.regs.get r = rf0.get r) ∧
      st.leak = tr0 ++ (feSubLeak a0 a1 a2 ra).take 73) ?_) ?_
  · unfold feSubBodyInsns; dsimp only [List.cons_append, List.nil_append]
    refine sl_lw (a := a1) (v := xs.getD 0 0#32) (R := Rx0)
      (by rw [ha1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
      (by simpa using hRx0) hal1 fun r1 hr1 => ?_
    refine sl_lw (a := a2) (v := ys.getD 0 0#32) (R := Ry0)
      (by rw [hr1, RegFile.get_set_of_ne _ (by decide), ha2,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero])
      (by simpa using hRy0) hal2 fun r2 hr2 => ?_
    refine sl_sltu (v := b0) (by
      rw [hr2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr1, RegFile.get_set_same _ (by decide), hu0Eq.2]) fun r3 hr3 => ?_
    refine sl_sub (v := u0) (by
      rw [hr3, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr2, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr1, RegFile.get_set_same _ (by decide), hu0Eq.1]) fun r4 hr4 => ?_
    have hr4o : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .s0 → r4.get r = rf0.get r :=
      fun r h3 h4 h5 hs0 => by
        rw [hr4, RegFile.get_set_of_ne _ hs0.symm, hr3, RegFile.get_set_of_ne _ h5.symm,
          hr2, RegFile.get_set_of_ne _ h4.symm, hr1, RegFile.get_set_of_ne _ h3.symm]
    have hr4s0 : r4.get .s0 = u0 := by rw [hr4, RegFile.get_set_same _ (by decide)]
    have hr4a5 : r4.get .a5 = b0 := by rw [hr4, RegFile.get_set_of_ne _ (by decide), hr3,
      RegFile.get_set_same _ (by decide)]
    clear hr1 hr2 hr3 hr4
    refine sl_lazySubLimb (reg := .s1) (off := 4)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hp1
      ((hr4o .a1 (by decide) (by decide) (by decide) (by decide)).trans ha1)
      ((hr4o .a2 (by decide) (by decide) (by decide) (by decide)).trans ha2) hr4a5
      (by simpa using hRx1) (by simpa using hRy1)
      (isAligned_w32_add hal1 4 (by decide)) (isAligned_w32_add hal2 4 (by decide))
      fun r5 hr5s1 hr5a5 hr5o => ?_
    refine sl_lazySubLimb (reg := .gp) (off := 8)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hp2
      ((hr5o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr4o .a1 (by decide) (by decide) (by decide) (by decide)).trans ha1))
      ((hr5o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr4o .a2 (by decide) (by decide) (by decide) (by decide)).trans ha2)) hr5a5
      (by simpa using hRx2) (by simpa using hRy2)
      (isAligned_w32_add hal1 8 (by decide)) (isAligned_w32_add hal2 8 (by decide))
      fun r6 hr6gp hr6a5 hr6o => ?_
    refine sl_lazySubLimb (reg := .tp) (off := 12)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hp3
      ((hr6o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr5o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr4o .a1 (by decide) (by decide) (by decide) (by decide)).trans ha1)))
      ((hr6o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr5o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr4o .a2 (by decide) (by decide) (by decide) (by decide)).trans ha2))) hr6a5
      (by simpa using hRx3) (by simpa using hRy3)
      (isAligned_w32_add hal1 12 (by decide)) (isAligned_w32_add hal2 12 (by decide))
      fun r7 hr7tp hr7a5 hr7o => ?_
    refine sl_lazySubLimb (reg := .x26) (off := 16)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hp4
      ((hr7o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr5o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hr4o .a1 (by decide) (by decide) (by decide) (by decide)).trans ha1))))
      ((hr7o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr6o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr5o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hr4o .a2 (by decide) (by decide) (by decide) (by decide)).trans ha2)))) hr7a5
      (by simpa using hRx4) (by simpa using hRy4)
      (isAligned_w32_add hal1 16 (by decide)) (isAligned_w32_add hal2 16 (by decide))
      fun r8 hr8_26 hr8a5 hr8o => ?_
    refine sl_lazySubLimb (reg := .x27) (off := 20)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ hp5
      ((hr8o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr7o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr6o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hr5o .a1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hr4o .a1 (by decide) (by decide) (by decide) (by decide)).trans ha1)))))
      ((hr8o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr7o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr6o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hr5o .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hr4o .a2 (by decide) (by decide) (by decide) (by decide)).trans ha2))))) hr8a5
      (by simpa using hRx5) (by simpa using hRy5)
      (isAligned_w32_add hal1 20 (by decide)) (isAligned_w32_add hal2 20 (by decide))
      fun r9 hr9_27 hr9a5 hr9o => ?_
    have hr9keep : ∀ r, r = .a0 ∨ r = .a1 ∨ r = .a2 ∨ r = .ra ∨ r = .sp ∨ r = .t2 →
        r9.get r = rf0.get r := fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hr9o _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hr8o _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hr7o _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hr6o _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                ((hr5o _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (hr4o _ (by decide) (by decide) (by decide) (by decide))))))
    have hr9s0 : r9.get .s0 = u0 := by
      rw [hr9o .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr8o .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr7o .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr6o .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr5o .s0 (by decide) (by decide) (by decide) (by decide) (by decide), hr4s0]
    have hr9s1 : r9.get .s1 = u1 := by
      rw [hr9o .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr8o .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr7o .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr6o .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hr5s1]
    have hr9gp : r9.get .gp = u2 := by
      rw [hr9o .gp (by decide) (by decide) (by decide) (by decide) (by decide),
        hr8o .gp (by decide) (by decide) (by decide) (by decide) (by decide),
        hr7o .gp (by decide) (by decide) (by decide) (by decide) (by decide), hr6gp]
    have hr9tp : r9.get .tp = u3 := by
      rw [hr9o .tp (by decide) (by decide) (by decide) (by decide) (by decide),
        hr8o .tp (by decide) (by decide) (by decide) (by decide) (by decide), hr7tp]
    have hr9_26 : r9.get .x26 = u4 := by
      rw [hr9o .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hr8_26]
    clear hr4o hr4s0 hr4a5 hr5s1 hr5a5 hr5o hr6gp hr6a5 hr6o hr7tp hr7a5 hr7o hr8_26 hr8a5 hr8o hr9o
    unfold sbb1 at hp6
    have hu6Eq : xs.getD 6 0#32 - b5 - ys.getD 6 0#32 = u6 := congrArg Prod.fst hp6
    have hb6Eq : (if (xs.getD 6 0#32 - b5).ult (ys.getD 6 0#32) then 1#32 else 0#32) +
        (if (xs.getD 6 0#32).ult b5 then 1#32 else 0#32) = b6 := congrArg Prod.snd hp6
    refine sl_lw (a := a1 + 24#32) (v := xs.getD 6 0#32) (R := Rx6)
      (by rw [hr9keep .a1 (by simp), ha1]; rfl) (by simpa using hRx6)
      (isAligned_w32_add hal1 24 (by decide)) fun r10 hr10 => ?_
    refine sl_lw (a := a2 + 24#32) (v := ys.getD 6 0#32) (R := Ry6)
      (by rw [hr10, RegFile.get_set_of_ne _ (by decide), hr9keep .a2 (by simp), ha2]; rfl)
      (by simpa using hRy6) (isAligned_w32_add hal2 24 (by decide)) fun r11 hr11 => ?_
    have hr11a3 : r11.get .a3 = xs.getD 6 0#32 := by
      rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_same _ (by decide)]
    have hr11a4 : r11.get .a4 = ys.getD 6 0#32 := by rw [hr11, RegFile.get_set_same _ (by decide)]
    have hr11a5 : r11.get .a5 = b5 := by
      rw [hr11, RegFile.get_set_of_ne _ (by decide), hr10, RegFile.get_set_of_ne _ (by decide),
        hr9a5]
    refine sl_sltu (v := if (xs.getD 6 0#32).ult b5 then 1#32 else 0#32)
      (by rw [hr11a3, hr11a5]) fun r12 hr12 => ?_
    refine sl_sub (v := xs.getD 6 0#32 - b5) (by
      rw [hr12, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr11a3, hr11a5]) fun r13 hr13 => ?_
    refine sl_sltu (v := if (xs.getD 6 0#32 - b5).ult (ys.getD 6 0#32) then 1#32 else 0#32) (by
      rw [hr13, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr12, RegFile.get_set_of_ne _ (by decide), hr11a4]) fun r14 hr14 => ?_
    refine sl_sub (v := u6) (by
      rw [hr14, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr13, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr12, RegFile.get_set_of_ne _ (by decide), hr11a4, hu6Eq]) fun r15 hr15 => ?_
    refine sl_add (v := u6) (by
      rw [RegFile.get_x0, BitVec.zero_add, hr15,
        RegFile.get_set_same _ (by decide)]) fun r16 hr16 => ?_
    refine sl_add (v := b6) (by
      rw [hr16, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr15, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr14, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr13, RegFile.get_set_of_ne _ (by decide), hr12, RegFile.get_set_same _ (by decide),
          hb6Eq]) fun r17 hr17 => ?_
    have hr17o : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → r ≠ .t1 → r17.get r = r9.get r :=
      fun r h3 h4 h5 ht0 ht1 => by
        rw [hr17, RegFile.get_set_of_ne _ h5.symm, hr16, RegFile.get_set_of_ne _ ht1.symm,
          hr15, RegFile.get_set_of_ne _ h3.symm, hr14, RegFile.get_set_of_ne _ h5.symm,
          hr13, RegFile.get_set_of_ne _ h3.symm, hr12, RegFile.get_set_of_ne _ ht0.symm,
          hr11, RegFile.get_set_of_ne _ h4.symm, hr10, RegFile.get_set_of_ne _ h3.symm]
    have hr17t1 : r17.get .t1 = u6 := by rw [hr17, RegFile.get_set_of_ne _ (by decide), hr16,
      RegFile.get_set_same _ (by decide)]
    have hr17a5 : r17.get .a5 = b6 := by rw [hr17, RegFile.get_set_same _ (by decide)]
    clear hr10 hr11 hr11a3 hr11a4 hr11a5 hr12 hr13 hr14 hr15 hr16 hr17
    unfold sbb1 at hp7
    have hu7Eq : xs.getD 7 0#32 - b6 - ys.getD 7 0#32 = u7 := congrArg Prod.fst hp7
    have hb7Eq : (if (xs.getD 7 0#32 - b6).ult (ys.getD 7 0#32) then 1#32 else 0#32) +
        (if (xs.getD 7 0#32).ult b6 then 1#32 else 0#32) = b7 := congrArg Prod.snd hp7
    refine sl_lw (a := a1 + 28#32) (v := xs.getD 7 0#32) (R := Rx7)
      (by
        rw [hr17o .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr9keep .a1 (by simp), ha1]; rfl) (by simpa using hRx7)
      (isAligned_w32_add hal1 28 (by decide)) fun r18 hr18 => ?_
    refine sl_lw (a := a2 + 28#32) (v := ys.getD 7 0#32) (R := Ry7)
      (by rw [hr18, RegFile.get_set_of_ne _ (by decide),
        hr17o .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hr9keep .a2 (by simp), ha2]; rfl) (by simpa using hRy7)
      (isAligned_w32_add hal2 28 (by decide)) fun r19 hr19 => ?_
    have hr19a1 : r19.get .a1 = xs.getD 7 0#32 := by
      rw [hr19, RegFile.get_set_of_ne _ (by decide), hr18, RegFile.get_set_same _ (by decide)]
    have hr19a2 : r19.get .a2 = ys.getD 7 0#32 := by rw [hr19, RegFile.get_set_same _ (by decide)]
    have hr19a5 : r19.get .a5 = b6 := by
      rw [hr19, RegFile.get_set_of_ne _ (by decide), hr18, RegFile.get_set_of_ne _ (by decide),
        hr17a5]
    refine sl_sltu (v := if (xs.getD 7 0#32).ult b6 then 1#32 else 0#32)
      (by rw [hr19a1, hr19a5]) fun r20 hr20 => ?_
    refine sl_sub (v := xs.getD 7 0#32 - b6) (by
      rw [hr20, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr19a1, hr19a5]) fun r21 hr21 => ?_
    refine sl_sltu (v := if (xs.getD 7 0#32 - b6).ult (ys.getD 7 0#32) then 1#32 else 0#32) (by
      rw [hr21, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_of_ne _ (by decide), hr19a2]) fun r22 hr22 => ?_
    refine sl_sub (v := u7) (by
      rw [hr22, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr21, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_of_ne _ (by decide), hr19a2, hu7Eq]) fun r23 hr23 => ?_
    refine sl_add (v := b7) (by
      rw [hr23, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr22, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr21, RegFile.get_set_of_ne _ (by decide), hr20, RegFile.get_set_same _ (by decide),
          hb7Eq]) fun r24 hr24 => ?_
    refine sl_sltu (v := zBit) (by
      rw [hr24, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr23, RegFile.get_set_same _ (by decide)]) fun r25 hr25 => ?_
    refine sl_add (v := u6) (by
      rw [RegFile.get_x0, BitVec.zero_add, hr25, RegFile.get_set_of_ne _ (by decide),
        hr24, RegFile.get_set_of_ne _ (by decide), hr23, RegFile.get_set_of_ne _ (by decide),
        hr22, RegFile.get_set_of_ne _ (by decide), hr21, RegFile.get_set_of_ne _ (by decide),
        hr20, RegFile.get_set_of_ne _ (by decide), hr19, RegFile.get_set_of_ne _ (by decide),
        hr18, RegFile.get_set_of_ne _ (by decide), hr17t1]) fun r26 hr26 => ?_
    refine sl_add (v := kFold) (by
      rw [hr26, RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr25, RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hr24, RegFile.get_set_same _ (by decide)]) fun r27 hr27 => ?_
    have hr27o : ∀ r, r ≠ .a1 → r ≠ .a2 → r ≠ .a4 → r ≠ .a5 → r27.get r = r17.get r :=
      fun r h1 h2 h4 h5 => by
        rw [hr27, RegFile.get_set_of_ne _ h5.symm, hr26, RegFile.get_set_of_ne _ h1.symm,
          hr25, RegFile.get_set_of_ne _ h4.symm, hr24, RegFile.get_set_of_ne _ h5.symm,
          hr23, RegFile.get_set_of_ne _ h2.symm, hr22, RegFile.get_set_of_ne _ h5.symm,
          hr21, RegFile.get_set_of_ne _ h1.symm, hr20, RegFile.get_set_of_ne _ h4.symm,
          hr19, RegFile.get_set_of_ne _ h2.symm, hr18, RegFile.get_set_of_ne _ h1.symm]
    refine execStraightLineCT_nil ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr27o .a0 (by decide) (by decide) (by decide) (by decide),
        hr17o .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
          hr9keep .a0 (by simp), ha0]
    · rw [hr27, RegFile.get_set_same _ (by decide)]
    · rw [hr27o .s0 (by decide) (by decide) (by decide) (by decide),
        hr17o .s0 (by decide) (by decide) (by decide) (by decide) (by decide), hr9s0]
    · rw [hr27o .s1 (by decide) (by decide) (by decide) (by decide),
        hr17o .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hr9s1]
    · rw [hr27o .gp (by decide) (by decide) (by decide) (by decide),
        hr17o .gp (by decide) (by decide) (by decide) (by decide) (by decide), hr9gp]
    · rw [hr27o .tp (by decide) (by decide) (by decide) (by decide),
        hr17o .tp (by decide) (by decide) (by decide) (by decide) (by decide), hr9tp]
    · rw [hr27o .x26 (by decide) (by decide) (by decide) (by decide),
        hr17o .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hr9_26]
    · rw [hr27o .x27 (by decide) (by decide) (by decide) (by decide),
        hr17o .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hr9_27]
    · rw [hr27, RegFile.get_set_of_ne _ (by decide), hr26, RegFile.get_set_same _ (by decide)]
    · rw [hr27, RegFile.get_set_of_ne _ (by decide), hr26, RegFile.get_set_of_ne _ (by decide),
        hr25, RegFile.get_set_of_ne _ (by decide), hr24, RegFile.get_set_of_ne _ (by decide),
        hr23, RegFile.get_set_same _ (by decide)]
    · intro r hr; rcases hr with rfl | rfl | rfl <;> (
        rw [hr27o _ (by decide) (by decide) (by decide) (by decide),
          hr17o _ (by decide) (by decide) (by decide) (by decide) (by decide), hr9keep _ (by simp)])
    · simp only [feSubLeak, feSubLimbLeak, List.take, List.append_assoc, List.cons_append,
        List.nil_append]; rfl
  · rintro ⟨⟨⟨rfF, dmF, csrsF⟩, pcF⟩, trF⟩
      ⟨rfl, rfl, hFa0, hFk, hFs0, hFs1, hFgp, hFtp, hF26, hF27, hFa1, hFa2, hFoth, hFtr⟩
    dsimp only at hFa0 hFk hFs0 hFs1 hFgp hFtp hF26 hF27 hFa1 hFa2 hFoth hFtr
    refine byteStepCT_jal_step hjalFd (tgtOff := 0) (by decide) (by decide) ?_
    refine eventually_trans _ _ _ _
      (lazy_fold_sub_reg_ct (a0 := a0) (ra := ra) (k := kFold) (old := old) holdLen
        (by rw [RegFile.get_set_of_ne _ (by decide), hFa0])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFoth .ra (Or.inl rfl), hra])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFk])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFs0])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFs1])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFgp])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFtp])
        (by rw [RegFile.get_set_of_ne _ (by decide), hF26])
        (by rw [RegFile.get_set_of_ne _ (by decide), hF27])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFa1])
        (by rw [RegFile.get_set_of_ne _ (by decide), hFa2])
        hal0 hraEven hmem) ?_
    rintro stOut ⟨hpcOut, hdmOut, ha0Out, hothOut, htrOut⟩
    have hOutEq : lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7 kFold = feSubWords xs ys := by
      simp only [feSubWords, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, kFold, zBit]
    rw [hOutEq] at hdmOut
    refine .done _ ⟨hpcOut, hdmOut, ha0Out, fun r hr => ?_, ?_⟩
    · rcases hr with rfl | rfl | rfl <;> (
        rw [hothOut _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), RegFile.get_set_of_ne _ (by decide)]
        exact hFoth _ (by simp))
    · rw [htrOut, hFtr]
      simp only [feSubLeak, feSubLimbLeak, List.take, List.append_assoc, List.cons_append,
        List.nil_append]
      rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
