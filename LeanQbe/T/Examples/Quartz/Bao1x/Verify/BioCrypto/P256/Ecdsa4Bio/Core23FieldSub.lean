/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldSubrs
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Shared Core 2 & 3 Lazy `fe_sub` (`Ecdsa4Bio.Core23FieldSub`)

Verifies `fe_sub` (`0x00c0`) in `sharedFieldImg` (`0x0008..0x01c0`, identical in `p256_4core_c2`
and `p256_4core_c3`), linking directly to `P256FieldMath.feLazySub_spec` with alias-safe
`Words8In` preconditions and lifting to `SeqCore.CoreIoExec` for Cores 2 and 3.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

/-! ## 1. Pure Limb Subtraction Bridge to `feLazySub` -/

/-- Single limb subtract with incoming borrow `b ∈ {0, 1}` matching `fe_sub`. -/
noncomputable def feSubLimb (a x b : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if a.ult b then 1#32 else 0#32
  let ab := a - b
  let b2 : BitVec 32 := if ab.ult x then 1#32 else 0#32
  (ab - x, b2 + b1)

theorem feSubLimb_spec (a x b : BitVec 32) (hb : b.toNat ≤ 1) :
    (feSubLimb a x b).1.toNat + x.toNat + b.toNat =
      a.toNat + 2 ^ 32 * (feSubLimb a x b).2.toNat ∧
    (feSubLimb a x b).2.toNat ≤ 1 := by
  dsimp only [feSubLimb]
  have ⟨h1, hb1⟩ := u32_sub_borrow_spec a b
  have ⟨h2, hb2⟩ := u32_sub_borrow_spec (a - b) x
  generalize (if a.ult b then 1#32 else 0#32) = b1 at h1 hb1 ⊢
  generalize (if (a - b).ult x then 1#32 else 0#32) = b2 at h2 hb2 ⊢
  have hltA := a.isLt
  have hltX := x.isLt
  have hltD := (a - b - x).isLt
  have hb12 : b2.toNat + b1.toNat ≤ 1 := by omega
  have hadd : (b2 + b1).toNat = b2.toNat + b1.toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hadd]
  exact ⟨by omega, hb12⟩

/-- Full 8-limb ripple-borrow subtraction returning `(diffLimbs, borrowOut)`. -/
noncomputable def feSub8Words : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
  List (BitVec 32) × BitVec 32
  | a :: ar, x :: xr, b =>
    let (d, b') := feSubLimb a x b
    let (dr, bf) := feSub8Words ar xr b'
    (d :: dr, bf)
  | _, _, b => ([], b)

theorem feSub8Words_spec (xs ys : List (BitVec 32)) (b : BitVec 32)
    (hx : xs.length = 8) (hy : ys.length = 8) (hb : b.toNat ≤ 1) :
    (feSub8Words xs ys b).1.length = 8 ∧
    (feSub8Words xs ys b).2.toNat ≤ 1 ∧
    evalWords32 (feSub8Words xs ys b).1 + evalWords32 ys + b.toNat =
      evalWords32 xs + 2 ^ 256 * (feSub8Words xs ys b).2.toNat := by
  suffices hgen : ∀ (n : Nat) (xs ys : List (BitVec 32)) (b : BitVec 32),
      xs.length = n → ys.length = n → b.toNat ≤ 1 →
      (feSub8Words xs ys b).1.length = n ∧
      (feSub8Words xs ys b).2.toNat ≤ 1 ∧
      evalWords32 (feSub8Words xs ys b).1 + evalWords32 ys + b.toNat =
        evalWords32 xs + 2 ^ (32 * n) * (feSub8Words xs ys b).2.toNat from hgen 8 xs ys b hx hy hb
  intro n
  induction n with
  | zero =>
    intro xs ys b hx hy hb
    match xs, ys, hx, hy with
    | [], [], _, _ =>
      simp only [feSub8Words, evalWords32_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
        Nat.one_mul, Nat.zero_add]
      exact ⟨trivial, hb, trivial⟩
  | succ k ih =>
    intro xs ys b hx hy hb
    cases xs with
    | nil => simp at hx
    | cons a ar =>
      cases ys with
      | nil => simp at hy
      | cons x xr =>
        have hxr : ar.length = k := by simp at hx; omega
        have hyr : xr.length = k := by simp at hy; omega
        have ⟨h1, hb1⟩ := feSubLimb_spec a x b hb
        have ⟨hlen, hbf, heval⟩ := ih ar xr (feSubLimb a x b).2 hxr hyr hb1
        simp only [feSub8Words, List.length_cons, evalWords32_cons]
        refine ⟨by omega, hbf, ?_⟩
        have hpow : 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        rw [hpow, Nat.mul_assoc]
        omega

theorem feSub_eq_feLazySub (xs ys : List (BitVec 32)) (hx : xs.length = 8) (hy : ys.length = 8) :
    let (us, b) := feSub8Words xs ys 0#32
    let u7 := us.getD 7 0#32
    let z : BitVec 32 := if u7.ult b then 1#32 else 0#32
    let k := b + z
    evalWords32 (lazyFoldSubWords (us.getD 0 0#32) (us.getD 1 0#32) (us.getD 2 0#32)
      (us.getD 3 0#32) (us.getD 4 0#32) (us.getD 5 0#32) (us.getD 6 0#32) u7 k) =
      feLazySub (evalWords32 xs) (evalWords32 ys) := by
  have ⟨hlen, hb, heval⟩ := feSub8Words_spec xs ys 0#32 hx hy (by decide)
  generalize hus : feSub8Words xs ys 0#32 = pair at hlen hb heval ⊢
  rcases pair with ⟨us, b⟩
  match us, hlen with
  | [u0, u1, u2, u3, u4, u5, u6, u7], _ =>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at heval ⊢
    have hltU : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hltX : evalWords32 xs < 2 ^ 256 := evalWords32_8_lt hx
    have hltY : evalWords32 ys < 2 ^ 256 := evalWords32_8_lt hy
    have hlo : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] / 2 ^ 224 = u7.toNat := by
      have h7 : evalWords32 [u0, u1, u2, u3, u4, u5, u6] < 2 ^ 224 := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        have := u0.isLt; have := u1.isLt; have := u2.isLt; have := u3.isLt
        have := u4.isLt; have := u5.isLt; have := u6.isLt
        omega
      have heq : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] =
          evalWords32 [u0, u1, u2, u3, u4, u5, u6] + 2 ^ 224 * u7.toNat := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        omega
      rw [heq]; omega
    have hsubEq : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + evalWords32 ys =
        evalWords32 xs + 2 ^ 256 * b.toNat := by simpa using heval
    have hbVal : b.toNat = if evalWords32 xs < evalWords32 ys then 1 else 0 := by
      by_cases h : evalWords32 xs < evalWords32 ys <;> simp [h] <;> omega
    have huVal : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] =
        if evalWords32 xs < evalWords32 ys then evalWords32 xs + 2 ^ 256 - evalWords32 ys
        else evalWords32 xs - evalWords32 ys := by
      by_cases h : evalWords32 xs < evalWords32 ys <;> simp [h] at hbVal ⊢ <;> omega
    have hzz : (if u7.ult b then 1#32 else 0#32).toNat = if u7.toNat < b.toNat then 1 else 0 := by
      simp only [BitVec.ult, decide_eq_true_eq]
      split <;> rfl
    have hkNat : (b + if u7.ult b then 1#32 else 0#32).toNat =
        feLazySubK (evalWords32 xs) (evalWords32 ys) := by
      rw [BitVec.toNat_add, hzz]
      dsimp only [feLazySubK]
      rw [← huVal, hlo, ← hbVal]
      have : (if u7.toNat < b.toNat then 1 else 0) ≤ 1 := by split <;> omega
      omega
    have hkLe2 : (b + if u7.ult b then 1#32 else 0#32).toNat ≤ 2 := by
      rw [hkNat]
      exact (feLazySub_spec hltX hltY).1
    have hfold := evalWords32_lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7
      (b + if u7.ult b then 1#32 else 0#32) (by omega)
    have hltOut : evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7
        (b + if u7.ult b then 1#32 else 0#32)) < 2 ^ 256 := evalWords32_8_lt rfl
    have hdelta := p256Delta_lt_pow224
    have hle : (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta ≤ 2 * 2 ^ 256 := by
      have hmul : (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta ≤ 2 * p256Delta :=
        Nat.mul_le_mul_right p256Delta hkLe2
      omega
    dsimp only [feLazySub]
    rw [← huVal, ← hkNat]
    have h1 : (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7
        (b + if u7.ult b then 1#32 else 0#32)) +
        (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta) % 2 ^ 256 =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] := hfold
    have h2 : (evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7
        (b + if u7.ult b then 1#32 else 0#32)) +
        (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta +
        (2 * 2 ^ 256 - (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta)) % 2 ^ 256 =
        (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] +
          (2 * 2 ^ 256 - (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta)) % 2 ^ 256 := by
      omega
    have h3 : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] +
        (2 * 2 ^ 256 - (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta) =
        evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 * 2 ^ 256 -
        (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta := by omega
    have h4 : evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7
        (b + if u7.ult b then 1#32 else 0#32)) +
        (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta +
        (2 * 2 ^ 256 - (b + if u7.ult b then 1#32 else 0#32).toNat * p256Delta) =
        evalWords32 (lazyFoldSubWords u0 u1 u2 u3 u4 u5 u6 u7
        (b + if u7.ult b then 1#32 else 0#32)) + 2 ^ 256 * 2 := by omega
    rw [← h3, ← h2, h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltOut]

/-! ## 2. Exact `byteStepCT` Spec for `fe_sub` (`0x00c0`) -/

/-- Constant-time leakage trace of `feSubBody` (`0x00c0..0x0160`). -/
noncomputable def feSubBodyLeak (xPtr yPtr : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x00c0#32 2, .load xPtr .W32, .fetch 0x00c2#32 2, .load yPtr .W32
  , .fetch 0x00c4#32 4, .fetch 0x00c8#32 4
  , .fetch 0x00cc#32 2, .load (xPtr + 4#32) .W32, .fetch 0x00ce#32 2, .load (yPtr + 4#32) .W32
  , .fetch 0x00d0#32 4, .fetch 0x00d4#32 2, .fetch 0x00d6#32 4, .fetch 0x00da#32 4,
    .fetch 0x00de#32 2
  , .fetch 0x00e0#32 2, .load (xPtr + 8#32) .W32, .fetch 0x00e2#32 2, .load (yPtr + 8#32) .W32
  , .fetch 0x00e4#32 4, .fetch 0x00e8#32 2, .fetch 0x00ea#32 4, .fetch 0x00ee#32 4,
    .fetch 0x00f2#32 2
  , .fetch 0x00f4#32 2, .load (xPtr + 12#32) .W32, .fetch 0x00f6#32 2, .load (yPtr + 12#32) .W32
  , .fetch 0x00f8#32 4, .fetch 0x00fc#32 2, .fetch 0x00fe#32 4, .fetch 0x0102#32 4,
    .fetch 0x0106#32 2
  , .fetch 0x0108#32 2, .load (xPtr + 16#32) .W32, .fetch 0x010a#32 2, .load (yPtr + 16#32) .W32
  , .fetch 0x010c#32 4, .fetch 0x0110#32 2, .fetch 0x0112#32 4, .fetch 0x0116#32 4,
    .fetch 0x011a#32 2
  , .fetch 0x011c#32 2, .load (xPtr + 20#32) .W32, .fetch 0x011e#32 2, .load (yPtr + 20#32) .W32
  , .fetch 0x0120#32 4, .fetch 0x0124#32 2, .fetch 0x0126#32 4, .fetch 0x012a#32 4,
    .fetch 0x012e#32 2
  , .fetch 0x0130#32 2, .load (xPtr + 24#32) .W32, .fetch 0x0132#32 2, .load (yPtr + 24#32) .W32
  , .fetch 0x0134#32 4, .fetch 0x0138#32 2, .fetch 0x013a#32 4, .fetch 0x013e#32 2,
    .fetch 0x0140#32 2
  , .fetch 0x0142#32 2
  , .fetch 0x0144#32 2, .load (xPtr + 28#32) .W32, .fetch 0x0146#32 2, .load (yPtr + 28#32) .W32
  , .fetch 0x0148#32 4, .fetch 0x014c#32 2, .fetch 0x014e#32 4, .fetch 0x0152#32 4,
    .fetch 0x0156#32 2
  , .fetch 0x0158#32 4, .fetch 0x015c#32 2, .fetch 0x015e#32 2 ]

/-- Full constant-time leakage trace of `fe_sub(outPtr, xPtr, yPtr)` returning to `ra`. -/
noncomputable def feSubLeak (outPtr xPtr yPtr ra : BitVec 32) : LeakTrace 32 :=
  feSubBodyLeak xPtr yPtr ++ [.fetch 0x0160#32 2, .jump] ++ lazyFoldSubLeak outPtr ra

/-- Helper for 1 standard 7-insn `LAZY_SUB_REG` block (`s1`, `gp`, `tp`, `x26`, `x27`). -/
private theorem feSubStep_mid {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off : Nat} {tr : LeakTrace 32} {dst : Reg} {imm : Int64}
    {xPtr yPtr xi yi bIn : BitVec 32} {Rx Ry : Mem 32 → Prop}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    (hdst : dst ≠ .x0 ∧ dst ≠ .a1 ∧ dst ≠ .a2 ∧ dst ≠ .a3 ∧ dst ≠ .a4 ∧ dst ≠ .a5 ∧ dst ≠ .t0)
    (ha1 : rf.get .a1 = xPtr) (ha2 : rf.get .a2 = yPtr) (ha5 : rf.get .a5 = bIn)
    (hxMem : dm =⋆ Eq ((UInt32.ofBitVec xi).At (xPtr + imm.toBitVec.setWidth 32)) ⋆ Rx)
    (hyMem : dm =⋆ Eq ((UInt32.ofBitVec yi).At (yPtr + imm.toBitVec.setWidth 32)) ⋆ Ry)
    (hxAl : isAligned .W32 (xPtr + imm.toBitVec.setWidth 32) = true)
    (hyAl : isAligned .W32 (yPtr + imm.toBitVec.setWidth 32) = true)
    (hk : ∀ rf' : RegFile 32,
      (rf'.get dst = (feSubLimb xi yi bIn).1 ∧
       rf'.get .a5 = (feSubLimb xi yi bIn).2 ∧
       (∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .t0 → r ≠ .a5 → r ≠ dst → rf'.get r = rf.get r)) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + 20)⟩,
          tr ++
          [ .fetch (base + BitVec.ofNat 32 off) 2, .load (xPtr + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 2)) 2,
            .load (yPtr + imm.toBitVec.setWidth 32) .W32
          , .fetch (base + BitVec.ofNat 32 (off + 4)) 4, .fetch (base + BitVec.ofNat 32 (off + 8)) 2
          , .fetch (base + BitVec.ofNat 32 (off + 10)) 4,
            .fetch (base + BitVec.ofNat 32 (off + 14)) 4
          , .fetch (base + BitVec.ofNat 32 (off + 18)) 2 ]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ([ (2, ⟨.LW .a3 ⟨.a1, .int64 imm⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 imm⟩⟩)
       , (4, ⟨.SLTU .t0 .a3 .a5⟩), (2, ⟨.SUB .a3 .a3 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a4⟩)
       , (4, ⟨.SUB dst .a3 .a4⟩), (2, ⟨.ADD .a5 .a5 .t0⟩) ] ++ rest) Q := by
  let b1 : BitVec 32 := if xi.ult bIn then 1#32 else 0#32
  let ab := xi - bIn
  let b2 : BitVec 32 := if ab.ult yi then 1#32 else 0#32
  let d := ab - yi
  let bOut := b2 + b1
  rcases hdst with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hdt0⟩
  refine sl_lw (v := xi) (by rw [ha1]; exact hxMem) (by rw [ha1]; exact hxAl) fun r1 hr1 => ?_
  refine sl_lw (v := yi) (by rw [hr1]; rget_simp; rw [ha2]; exact hyMem)
    (by rw [hr1]; rget_simp; rw [ha2]; exact hyAl) fun r2 hr2 => ?_
  refine sl_sltu (v := b1) (by rw [hr2, hr1]; rget_simp; rw [ha5]) fun r3 hr3 => ?_
  refine sl_sub (v := ab) (by rw [hr3, hr2, hr1]; rget_simp; rw [ha5]) fun r4 hr4 => ?_
  refine sl_sltu (v := b2) (by rw [hr4, hr3, hr2]; rget_simp; rfl) fun r5 hr5 => ?_
  refine sl_sub (v := d) (by rw [hr5, hr4, hr3, hr2]; rget_simp; rfl) fun r6 hr6 => ?_
  refine sl_add (v := bOut) (by
    rw [hr6, hr5, hr4, hr3]
    rw [RegFile.get_set_of_ne _ hd5, RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ hdt0, RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]) fun r7 hr7 => ?_
  have h1 : rf.get .a1 + imm.toBitVec.setWidth 32 = xPtr + imm.toBitVec.setWidth 32 := by rw [ha1]
  have h2 : r1.get .a2 + imm.toBitVec.setWidth 32 = yPtr + imm.toBitVec.setWidth 32 := by
    rw [hr1]; rget_simp; rw [ha2]
  have hlk : (((((((tr ++ [.fetch (base + BitVec.ofNat 32 off) 2,
        .load (rf.get .a1 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2)) 2,
          .load (r1.get .a2 + imm.toBitVec.setWidth 32) .W32]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 4)) 2]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 4 + 2)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 4 + 2 + 4)) 4]) ++
        [.fetch (base + BitVec.ofNat 32 (off + 2 + 2 + 4 + 2 + 4 + 4)) 2]) =
      tr ++
      [ .fetch (base + BitVec.ofNat 32 off) 2, .load (xPtr + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 2)) 2, .load (yPtr + imm.toBitVec.setWidth 32) .W32
      , .fetch (base + BitVec.ofNat 32 (off + 4)) 4, .fetch (base + BitVec.ofNat 32 (off + 8)) 2
      , .fetch (base + BitVec.ofNat 32 (off + 10)) 4, .fetch (base + BitVec.ofNat 32 (off + 14)) 4
      , .fetch (base + BitVec.ofNat 32 (off + 18)) 2 ] := by
    rw [h1, h2]
    simp only [Nat.add_assoc, List.append_assoc, List.cons_append, List.nil_append]
  have hpcEq : off + 2 + 2 + 4 + 2 + 4 + 4 + 2 = off + 20 := by omega
  rw [hlk, hpcEq]
  refine hk r7 ⟨?_, ?_, ?_⟩
  · rw [hr7, hr6, RegFile.get_set_of_ne _ hd5.symm, RegFile.get_set_same _ hd0]; rfl
  · rw [hr7]; rget_simp; rfl
  · intro r h3 h4 ht h5 hd
    rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ hd.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h3.symm,
      RegFile.get_set_of_ne _ ht.symm, RegFile.get_set_of_ne _ h4.symm,
      RegFile.get_set_of_ne _ h3.symm]

/-- **`fe_sub` (`0x00c0`) Exact CT & Separation Spec (Alias-Safe):**
Reads all 8 limbs of `xs` and `ys` before storing `res` at `outPtr`, so `Words8In` suffices for
every aliasing pattern (`out=x=y`, `out=x`, `out=y`, disjoint). -/
theorem feSub_ct {outPtr xPtr yPtr ra : BitVec 32}
    {oldWs xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    (hoAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true) (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = outPtr) (ha1 : rf0.get .a1 = xPtr)
    (ha2 : rf0.get .a2 = yPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ R)
    (hxIn : Words8In dm0 xPtr xs) (hyIn : Words8In dm0 yPtr ys) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ res : List (BitVec 32), res.length = 8 ∧
          evalWords32 res = feLazySub (evalWords32 xs) (evalWords32 ys) ∧
          (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ R)) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ feSubLeak outPtr xPtr yPtr ra)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x0008#32 0xb8⟩, tr0⟩ := by
  rcases hxIn with ⟨hxLen, hxAt⟩
  rcases hyIn with ⟨hyLen, hyAt⟩
  match xs, ys, hxLen, hyLen with
  | [x0, x1, x2, x3, x4, x5, x6, x7], [y0, y1, y2, y3, y4, y5, y6, y7], _, _ =>
    have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
      rw [sharedFieldWords_length]; decide
    have hbodyChk : checkStraightLineBlock Config.rv32imc sharedFieldImg 0x0008#32
        (pcAt 0x0008#32 0xb8) feSubBody = true :=
      checkStraightLineBlock_of_halfStream (h0 := 92) hfit (by decide)
        (checkHalfInsnStream_append_left feSub_stream_ok)
    have hjFold : fetchDecode Config.rv32imc sharedFieldImg 0x0008#32 (pcAt 0x0008#32 0x158) =
        some (2, ⟨.JAL .x0 (.int64 (-344))⟩) :=
      fetchDecode_of_halfStream_single (h0 := 172) hfit (by decide) (by decide +kernel)
    obtain ⟨Rx0, hx0M⟩ := hxAt 0 (by decide)
    obtain ⟨Rx1, hx1M⟩ := hxAt 1 (by decide)
    obtain ⟨Rx2, hx2M⟩ := hxAt 2 (by decide)
    obtain ⟨Rx3, hx3M⟩ := hxAt 3 (by decide)
    obtain ⟨Rx4, hx4M⟩ := hxAt 4 (by decide)
    obtain ⟨Rx5, hx5M⟩ := hxAt 5 (by decide)
    obtain ⟨Rx6, hx6M⟩ := hxAt 6 (by decide)
    obtain ⟨Rx7, hx7M⟩ := hxAt 7 (by decide)
    obtain ⟨Ry0, hy0M⟩ := hyAt 0 (by decide)
    obtain ⟨Ry1, hy1M⟩ := hyAt 1 (by decide)
    obtain ⟨Ry2, hy2M⟩ := hyAt 2 (by decide)
    obtain ⟨Ry3, hy3M⟩ := hyAt 3 (by decide)
    obtain ⟨Ry4, hy4M⟩ := hyAt 4 (by decide)
    obtain ⟨Ry5, hy5M⟩ := hyAt 5 (by decide)
    obtain ⟨Ry6, hy6M⟩ := hyAt 6 (by decide)
    obtain ⟨Ry7, hy7M⟩ := hyAt 7 (by decide)
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
      at hx0M hx1M hx2M hx3M hx4M hx5M hx6M hx7M hy0M hy1M hy2M hy3M hy4M hy5M hy6M hy7M
    have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    rw [show xPtr + BitVec.ofNat 32 (4 * 0) = xPtr by rw [BitVec.add_zero]] at hx0M
    rw [show yPtr + BitVec.ofNat 32 (4 * 0) = yPtr by rw [BitVec.add_zero]] at hy0M
    let p0 := feSubLimb x0 y0 0#32
    let p1 := feSubLimb x1 y1 p0.2
    let p2 := feSubLimb x2 y2 p1.2
    let p3 := feSubLimb x3 y3 p2.2
    let p4 := feSubLimb x4 y4 p3.2
    let p5 := feSubLimb x5 y5 p4.2
    let p6 := feSubLimb x6 y6 p5.2
    let p7 := feSubLimb x7 y7 p6.2
    have hp0Eq : p0.1 = x0 - y0 ∧ p0.2 = if x0.ult y0 then 1#32 else 0#32 := by
      dsimp only [p0, feSubLimb]
      have h0u : x0.ult 0#32 = false := by simp [BitVec.ult]
      rw [h0u, BitVec.sub_zero]
      exact ⟨rfl, by simp [BitVec.add_zero]⟩
    let z7 : BitVec 32 := if p7.1.ult p7.2 then 1#32 else 0#32
    let k7 := p7.2 + z7
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hbodyChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x0008#32 0x158 ∧ st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.get .s0 = p0.1 ∧ st.ms.data.regs.get .s1 = p1.1 ∧
        st.ms.data.regs.get .gp = p2.1 ∧ st.ms.data.regs.get .tp = p3.1 ∧
        st.ms.data.regs.get .x26 = p4.1 ∧ st.ms.data.regs.get .x27 = p5.1 ∧
        st.ms.data.regs.get .a1 = p6.1 ∧ st.ms.data.regs.get .a2 = p7.1 ∧
        st.ms.data.regs.get .a5 = k7 ∧ st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
        st.leak = tr0 ++ feSubBodyLeak xPtr yPtr) ?_) ?_
    · unfold feSubBody
      refine sl_lw (v := x0) (by rw [ha1, h0Eq]; exact hx0M)
        (by rw [ha1, h0Eq]; exact hxAl) fun r1 hr1 => ?_
      refine sl_lw (v := y0) (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact hy0M)
        (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact hyAl) fun r2 hr2 => ?_
      refine sl_sltu (v := p0.2) (by rw [hr2, hr1]; rget_simp; exact hp0Eq.2.symm) fun r3 hr3 => ?_
      refine sl_sub (v := p0.1)
        (by rw [hr3, hr2, hr1]; rget_simp; exact hp0Eq.1.symm) fun r4 hr4 => ?_
      have hr4k : r4.get .a0 = outPtr ∧ r4.get .a1 = xPtr ∧ r4.get .a2 = yPtr ∧
          r4.get .s0 = p0.1 ∧ r4.get .a5 = p0.2 ∧ r4.get .sp = rf0.get .sp ∧ r4.get .ra = ra := by
        rw [hr4, hr3, hr2, hr1]; rget_simp
        exact ⟨ha0, ha1, ha2, trivial, trivial, trivial, hra⟩
      clear hr2 hr3 hr4
      refine feSubStep_mid (dst := .s1) (imm := 4) (by decide) hr4k.2.1 hr4k.2.2.1 hr4k.2.2.2.2.1
        hx1M hy1M (isAligned_w32_add hxAl 4 (by decide)) (isAligned_w32_add hyAl 4 (by decide))
        fun r5 ⟨hs1, ha5_5, hpr5⟩ => ?_
      refine feSubStep_mid (dst := .gp) (imm := 8) (by decide)
        (by rw [hpr5 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.1])
        (by rw [hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.2.1])
        ha5_5 hx2M hy2M (isAligned_w32_add hxAl 8 (by decide)) (isAligned_w32_add hyAl 8
          (by decide))
        fun r6 ⟨hgp, ha5_6, hpr6⟩ => ?_
      refine feSubStep_mid (dst := .tp) (imm := 12) (by decide)
        (by rw [hpr6 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr5 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.1])
        (by rw [hpr6 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.2.1])
        ha5_6 hx3M hy3M (isAligned_w32_add hxAl 12 (by decide)) (isAligned_w32_add hyAl 12
          (by decide))
        fun r7 ⟨htp, ha5_7, hpr7⟩ => ?_
      refine feSubStep_mid (dst := .x26) (imm := 16) (by decide)
        (by rw [hpr7 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr6 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr5 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.1])
        (by rw [hpr7 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr6 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.2.1])
        ha5_7 hx4M hy4M (isAligned_w32_add hxAl 16 (by decide)) (isAligned_w32_add hyAl 16
          (by decide))
        fun r8 ⟨h26, ha5_8, hpr8⟩ => ?_
      refine feSubStep_mid (dst := .x27) (imm := 20) (by decide)
        (by rw [hpr8 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr7 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr6 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr5 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.1])
        (by rw [hpr8 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr7 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr6 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
                hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.2.1])
        ha5_8 hx5M hy5M (isAligned_w32_add hxAl 20 (by decide)) (isAligned_w32_add hyAl 20
          (by decide))
        fun r9 ⟨h27, ha5_9, hpr9⟩ => ?_
      have hr9k : r9.get .a0 = outPtr ∧ r9.get .a1 = xPtr ∧ r9.get .a2 = yPtr ∧
          r9.get .s0 = p0.1 ∧ r9.get .s1 = p1.1 ∧ r9.get .gp = p2.1 ∧ r9.get .tp = p3.1 ∧
          r9.get .x26 = p4.1 ∧ r9.get .x27 = p5.1 ∧ r9.get .a5 = p5.2 ∧
          r9.get .sp = rf0.get .sp ∧ r9.get .ra = ra := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h27, ha5_9, ?_, ?_⟩
        · rw [hpr9 .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .a0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr5 .a0 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.1]
        · rw [hpr9 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr5 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.1]
        · rw [hpr9 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.2.1]
        · rw [hpr9 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr5 .s0 (by decide) (by decide) (by decide) (by decide) (by decide), hr4k.2.2.2.1]
        · rw [hpr9 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hs1]
        · rw [hpr9 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .gp (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
        · rw [hpr9 .tp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp]
        · rw [hpr9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h26]
        · rw [hpr9 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr5 .sp (by decide) (by decide) (by decide) (by decide)
                (by decide), hr4k.2.2.2.2.2.1]
        · rw [hpr9 .ra (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr8 .ra (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr7 .ra (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr6 .ra (by decide) (by decide) (by decide) (by decide) (by decide),
              hpr5 .ra (by decide) (by decide) (by decide) (by decide)
                (by decide), hr4k.2.2.2.2.2.2]
      clear hpr5 hpr6 hpr7 hpr8 hpr9 hs1 hgp htp h26 h27 ha5_5 ha5_6 ha5_7 ha5_8 ha5_9 hr4k
      let b6a : BitVec 32 := if x6.ult p5.2 then 1#32 else 0#32
      let ab6 := x6 - p5.2
      let b6b : BitVec 32 := if ab6.ult y6 then 1#32 else 0#32
      refine sl_lw (v := x6) (by rw [hr9k.2.1]; exact hx6M)
        (by rw [hr9k.2.1]; exact isAligned_w32_add hxAl 24 (by decide)) fun r10 hr10 => ?_
      refine sl_lw (v := y6) (by rw [hr10]; rget_simp; rw [hr9k.2.2.1]; exact hy6M)
        (by
          rw [hr10]; rget_simp; rw [hr9k.2.2.1]; exact isAligned_w32_add hyAl 24
            (by decide)) fun r11 hr11 => ?_
      refine sl_sltu (v := b6a)
        (by rw [hr11, hr10]; rget_simp; rw [hr9k.2.2.2.2.2.2.2.2.2.1]) fun r12 hr12 => ?_
      refine sl_sub (v := ab6)
        (by rw [hr12, hr11, hr10]; rget_simp; rw [hr9k.2.2.2.2.2.2.2.2.2.1]) fun r13 hr13 => ?_
      refine sl_sltu (v := b6b) (by rw [hr13, hr12, hr11]; rget_simp; rfl) fun r14 hr14 => ?_
      refine sl_sub (v := p6.1) (by rw [hr14, hr13, hr12, hr11]; rget_simp; rfl) fun r15 hr15 => ?_
      refine sl_add (v := p6.1) (by rw [hr15]; rget_simp) fun r16 hr16 => ?_
      refine sl_add (v := p6.2)
        (by rw [hr16, hr15, hr14, hr13, hr12]; rget_simp; rfl) fun r17 hr17 => ?_
      let b7a : BitVec 32 := if x7.ult p6.2 then 1#32 else 0#32
      let ab7 := x7 - p6.2
      let b7b : BitVec 32 := if ab7.ult y7 then 1#32 else 0#32
      have h17_a1 : r17.get .a1 = xPtr := by
        rw [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10]; rget_simp; exact hr9k.2.1
      have h17_a2 : r17.get .a2 = yPtr := by
        rw [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10]; rget_simp; exact hr9k.2.2.1
      refine sl_lw (v := x7) (by rw [h17_a1]; exact hx7M)
        (by rw [h17_a1]; exact isAligned_w32_add hxAl 28 (by decide)) fun r18 hr18 => ?_
      refine sl_lw (v := y7) (by rw [hr18]; rget_simp; rw [h17_a2]; exact hy7M)
        (by
          rw [hr18]; rget_simp; rw [h17_a2]; exact isAligned_w32_add hyAl 28
            (by decide)) fun r19 hr19 => ?_
      refine sl_sltu (v := b7a) (by rw [hr19, hr18, hr17]; rget_simp; rfl) fun r20 hr20 => ?_
      refine sl_sub (v := ab7) (by rw [hr20, hr19, hr18, hr17]; rget_simp; rfl) fun r21 hr21 => ?_
      refine sl_sltu (v := b7b) (by rw [hr21, hr20, hr19]; rget_simp; rfl) fun r22 hr22 => ?_
      refine sl_sub (v := p7.1) (by rw [hr22, hr21, hr20, hr19]; rget_simp; rfl) fun r23 hr23 => ?_
      refine sl_add (v := p7.2) (by rw [hr23, hr22, hr21, hr20]; rget_simp; rfl) fun r24 hr24 => ?_
      refine sl_sltu (v := z7) (by rw [hr24, hr23]; rget_simp; rfl) fun r25 hr25 => ?_
      refine sl_add (v := p6.1)
        (by
          rw [hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17,
            hr16]; rget_simp) fun r26 hr26 => ?_
      refine sl_add (v := k7) (by rw [hr26, hr25, hr24]; rget_simp; rfl) fun r27 hr27 => ?_
      have hpr10_27 : ∀ r : Reg, r ∈ [Reg.s0, .s1, .gp, .tp, .x26, .x27, .a0, .sp, .ra] →
          r27.get r = r9.get r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hr16, hr15,
            hr14, hr13, hr12, hr11, hr10]; rget_simp)
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hpr10_27 .s0 (by simp)]; exact hr9k.2.2.2.1),
        (by rw [hpr10_27 .s1 (by simp)]; exact hr9k.2.2.2.2.1),
        (by rw [hpr10_27 .gp (by simp)]; exact hr9k.2.2.2.2.2.1),
        (by rw [hpr10_27 .tp (by simp)]; exact hr9k.2.2.2.2.2.2.1),
        (by rw [hpr10_27 .x26 (by simp)]; exact hr9k.2.2.2.2.2.2.2.1),
        (by rw [hpr10_27 .x27 (by simp)]; exact hr9k.2.2.2.2.2.2.2.2.1),
        (by rw [hr27, hr26]; rget_simp),
        (by rw [hr27, hr26, hr25, hr24, hr23]; rget_simp),
        (by rw [hr27]; rget_simp),
        (by rw [hpr10_27 .a0 (by simp)]; exact hr9k.1),
        (by rw [hpr10_27 .sp (by simp)]; exact hr9k.2.2.2.2.2.2.2.2.2.2.1),
        (by rw [hpr10_27 .ra (by simp)]; exact hr9k.2.2.2.2.2.2.2.2.2.2.2), ?_⟩
      have hha1 : rf0.get .a1 + (0 : Int64).toBitVec.setWidth 32 = xPtr := by rw [ha1, h0Eq]
      have hha2 : r1.get .a2 + (0 : Int64).toBitVec.setWidth 32 = yPtr := by
        rw [hr1]; rget_simp; rw [ha2, h0Eq]
      have h10a1 : r9.get .a1 + (24 : Int64).toBitVec.setWidth 32 = xPtr + 24#32 := by
        rw [hr9k.2.1]; rfl
      have h10a2 : r10.get .a2 + (24 : Int64).toBitVec.setWidth 32 = yPtr + 24#32 := by
        rw [hr10]; rget_simp; rw [hr9k.2.2.1]; rfl
      have h18a1 : r17.get .a1 + (28 : Int64).toBitVec.setWidth 32 = xPtr + 28#32 := by
        rw [h17_a1]; rfl
      have h18a2 : r18.get .a2 + (28 : Int64).toBitVec.setWidth 32 = yPtr + 28#32 := by
        rw [hr18]; rget_simp; rw [h17_a2]; rfl
      rw [hha1, hha2, h10a1, h10a2, h18a1, h18a2]
      simp only [feSubBodyLeak, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · rintro ⟨⟨⟨rfF, dmF, csF⟩, pcF⟩, trF⟩
        ⟨rfl, hdmF, hs0, hs1, hgp, htp, h26, h27, ha1F, ha2F, ha5F, ha0F, hspF, hraF, htrF⟩
      subst hdmF
      refine byteStepCT_jal_step hjFold (tgtOff := 0) (by decide) (by decide) ?_
      rw [RegFile.set_x0]
      refine eventually_trans _ _ _ _
        (lazyFoldSub_ct hoAl hraEven holdLen rfF dmF csF _ ha0F hraF hmem) ?_
      rintro stF ⟨hpcF, hmemF, ha0', hsp', hra', htr'⟩
      refine .done _ ⟨hpcF, ?_, ha0', hspF ▸ hsp', hra', ?_⟩
      · refine ⟨lazyFoldSubWords p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 k7, rfl, ?_, ?_⟩
        · exact feSub_eq_feLazySub [x0, x1, x2, x3, x4, x5, x6, x7]
            [y0, y1, y2, y3, y4, y5, y6, y7] rfl rfl
        · rwa [hs0, hs1, hgp, htp, h26, h27, ha1F, ha2F, ha5F] at hmemF
      · dsimp only at htr' htrF ⊢
        rw [htr', htrF]
        simp only [feSubLeak, List.append_assoc, List.cons_append, List.nil_append]
        rfl

/-! ## 3. Lifted `CoreIoExec` Contract for Core 2 and Core 3 -/

theorem feSubLeak_fetchPure (outPtr xPtr yPtr ra : BitVec 32) :
    ∀ pc ∈ fetchPcsOfLeak (feSubLeak outPtr xPtr yPtr ra),
      BioFetchPureAt sharedFieldImg 0x0008#32 pc := by
  have hfit : (0x0008#32 : BitVec 32).toNat + 4 * sharedFieldWords.length ≤ 2 ^ 32 := by
    rw [sharedFieldWords_length]; decide
  have h1 := bioFetchPureAt_of_halfStream (h0 := 92) hfit (by decide) feSub_stream_ok
  have h2 := bioFetchPureAt_of_halfStream (h0 := 0) hfit (by decide)
    (by simpa only [List.drop_zero] using lazyFoldSub_stream_ok)
  intro pc hm
  simp only [feSubLeak, feSubBodyLeak, lazyFoldSubLeak, fetchPcsOfLeak,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1 _ (by decide)
    | exact h2 _ (by decide)

/-- Constant PC trace of `fe_sub` (independent of all limb values and pointers!). -/
noncomputable def feSubPcs : List (BitVec 32) := fetchPcsOfLeak (feSubLeak 0#32 0#32 0#32 0#32)

theorem fetchPcsOfLeak_feSubLeak (o x y ra : BitVec 32) :
    fetchPcsOfLeak (feSubLeak o x y ra) = feSubPcs := by
  simp only [feSubPcs, feSubLeak, feSubBodyLeak, lazyFoldSubLeak, fetchPcsOfLeak,
    List.cons_append, List.nil_append]

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `fe_sub` (`0x00c0`).** -/
theorem feSub_io {cid : CoreId} {img : ByteArray} {outPtr xPtr yPtr ra : BitVec 32}
    {oldWs xs ys : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hsub : SubImageAt img sharedFieldImg 0#32 0x0008#32)
    (hrel₀ : BioKrakenRelScratch cid img 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0x0008#32 0xb8)
    (hoAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true) (hraEven : ra.getLsbD 0 = false)
    (holdLen : oldWs.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = xPtr)
    (ha2 : ks₀.data.regs.get .a2 = yPtr) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt outPtr oldWs ⋆ R)
    (hxIn : Words8In ks₀.data.dmem xPtr xs) (hyIn : Words8In ks₀.data.dmem yPtr ys) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (res : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = feSubPcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] feSubPcs) ∧
      BioKrakenRelScratch cid img 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      res.length = 8 ∧
      evalWords32 res = feLazySub (evalWords32 xs) (evalWords32 ys) ∧
      (ks'.data.dmem =⋆ WordsAt outPtr res ⋆ R) ∧
      ks'.data.regs.get .a0 = outPtr ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hev := feSub_ct hoAl hxAl hyAl hraEven holdLen
    ks₀.data.regs ks₀.data.dmem ks₀.data.csrs [] ha0 ha1 ha2 hra hmem hxIn hyIn
  have hks : (⟨⟨⟨ks₀.data.regs, ks₀.data.dmem, ks₀.data.csrs⟩, pcAt 0x0008#32 0xb8⟩, []⟩ :
      MachineStateCT 32) = ⟨ks₀, []⟩ := by
    cases ks₀ with | mk d pc => cases d; dsimp only at hpc₀; rw [hpc₀]
  rw [hks] at hev
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
    (∃ res : List (BitVec 32), res.length = 8 ∧
      evalWords32 res = feLazySub (evalWords32 xs) (evalWords32 ys) ∧
      (ms.data.dmem =⋆ WordsAt outPtr res ⋆ R)) ∧
    ms.data.regs.get .a0 = outPtr ∧
    ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧
    ms.data.regs.get .ra = ra ∧
    L = feSubLeak outPtr xPtr yPtr ra
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedFieldImg 0x0008#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt sharedFieldImg 0x0008#32 pc) ∧ P st.ms L)
      ⟨ks₀, []⟩ :=
    eventually_trans _ _ _ _ hev fun st h => .done _
      ⟨feSubLeak outPtr xPtr yPtr ra, h.2.2.2.2.2, feSubLeak_fetchPure outPtr xPtr yPtr ra,
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, rfl⟩⟩
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', ⟨res, hrl, hre, hrm⟩, ha0', hsp', hra', rfl⟩,
    hdom', hoff'⟩ := coreIoExec_of_eventually_subimage_fetchPure (P := P) hsub hrel₀ hlocal₀ hev'
  rw [fetchPcsOfLeak_feSubLeak] at hExec
  exact ⟨core', shared', ks', res, hExec, hrel', hpc', hrl, hre, hrm, ha0', hsp', hra', hdom',
    hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
