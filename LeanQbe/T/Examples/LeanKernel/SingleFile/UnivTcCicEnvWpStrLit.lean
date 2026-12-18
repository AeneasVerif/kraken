/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `lk_str_lit_to_ctor`, `lk_nat_sub`, & `lk_expr_instantiate_lparams` Ext WPs
(`SingleFile/UnivTcCicEnvWpStrLit`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) completion of `[P0-6]`:

1. **Real Compiled FrameCalc WP #2 (`lk_str_lit_to_ctor`, `Env/WhnfLit.lean:393-557`)**:
   - Exact Lean `4.38.0` UTF-8 decoder matching `Env.Spec.lkUtf8CodePoints`, backward list fold
     matching `Env.Spec.lkStrLitToCtorPure`, and zero-leak OOM cleanup via `LkFreshRcOk` +
     `lk_dec_ext_core_wp` over `LkTwoZoneExtInv`.
2. **Real Compiled `LkTwoZoneExtInv` Bridges**:
   - `lk_nat_sub_ext_wp` (`lkNatSubSpec ∨ lkNatSubTwoZoneExtSpec`) over `LkTwoZoneExtInv`.
   - `lk_expr_instantiate_lparams_ext_wp` (`lkExprInstantiateLParamsSpec ∨ fastExtSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpStrLit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpStrLit leaked arch imports: {arch.toList}"

/-! ## 1. Pure UTF-8 Step Lemmas, Packed ASCII Constants, & Sub-`Expr` Extractors -/

private theorem bv32_u8_mask_eq (b : UInt8) (mask val : UInt8) :
    ((b.toBitVec.setWidth 32 &&& mask.toBitVec.setWidth 32) = val.toBitVec.setWidth 32) ↔
    ((b &&& mask) == val) = true := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have hbv : (b &&& mask).toBitVec = val.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toBitVec_and] at ht ⊢
      have hb := b.toBitVec.isLt; have hm := mask.toBitVec.isLt; have hv := val.toBitVec.isLt
      rw [Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : mask.toBitVec.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : val.toBitVec.toNat < 2 ^ 32)] at ht
      exact ht
    cases b; cases mask; cases val
    exact congrArg UInt8.ofBitVec hbv
  · intro h; subst h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toBitVec_and]
    have hb := b.toBitVec.isLt; have hm := mask.toBitVec.isLt
    have ha : (b.toBitVec.toNat &&& mask.toBitVec.toNat) < 2 ^ 8 :=
      Nat.lt_of_le_of_lt Nat.and_le_left hb
    rw [Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : mask.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (b.toBitVec.toNat &&& mask.toBitVec.toNat) < 2 ^ 32)]

private theorem bv64_u8_zext (b : UInt8) :
    (b.toBitVec.setWidth 32).setWidth 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toBitVec.isLt
  have hbn : b.toNat = b.toBitVec.toNat := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 64),
    hbn, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 64)]

private theorem bv64_u8_and_zext (b mask : UInt8) :
    ((b.toBitVec.setWidth 32 &&& mask.toBitVec.setWidth 32).setWidth 64) =
      BitVec.ofNat 64 (b &&& mask).toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toBitVec.isLt; have hm := mask.toBitVec.isLt
  have ha : (b.toBitVec.toNat &&& mask.toBitVec.toNat) < 2 ^ 8 :=
    Nat.lt_of_le_of_lt Nat.and_le_left hb
  have hbn : b.toNat = b.toBitVec.toNat := rfl
  have hmn : mask.toNat = mask.toBitVec.toNat := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, UInt8.toNat_and]
  rw [Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : mask.toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (b.toBitVec.toNat &&& mask.toBitVec.toNat) < 2 ^ 64),
    hbn, hmn, Nat.mod_eq_of_lt (by omega : (b.toBitVec.toNat &&& mask.toBitVec.toNat) < 2 ^ 64)]

private theorem bv64_utf8_2 (b0 b1 : UInt8) :
    (((b0.toBitVec.setWidth 32 &&& (0x1F : BitVec 32)).setWidth 64 <<< (6 : BitVec 64)) |||
     (b1.toBitVec.setWidth 32 &&& (0x3F : BitVec 32)).setWidth 64) =
    BitVec.ofNat 64 ((((b0 &&& 0x1F).toNat) <<< 6) ||| (b1 &&& 0x3F).toNat) := by
  rw [show (0x1F : BitVec 32) = (0x1F : UInt8).toBitVec.setWidth 32 by decide,
    show (0x3F : BitVec 32) = (0x3F : UInt8).toBitVec.setWidth 32 by decide,
    bv64_u8_and_zext, bv64_u8_and_zext]
  apply BitVec.eq_of_toNat_eq
  have h0 : (b0 &&& 0x1F).toNat < 256 := (b0 &&& 0x1F).toBitVec.isLt
  have h1 : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
  have hsh : ((b0 &&& 0x1F).toNat <<< 6) < 2 ^ 14 := by rw [Nat.shiftLeft_eq]; omega
  have hor : (((b0 &&& 0x1F).toNat <<< 6) ||| (b1 &&& 0x3F).toNat) < 2 ^ 14 :=
    Nat.or_lt_two_pow hsh (by omega)
  simp only [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (6 : BitVec 64).toNat = 6 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_utf8_3 (b0 b1 b2 : UInt8) :
    ((((b0.toBitVec.setWidth 32 &&& (0x0F : BitVec 32)).setWidth 64 <<< (12 : BitVec 64)) |||
      ((b1.toBitVec.setWidth 32 &&& (0x3F : BitVec 32)).setWidth 64 <<< (6 : BitVec 64))) |||
     (b2.toBitVec.setWidth 32 &&& (0x3F : BitVec 32)).setWidth 64) =
    BitVec.ofNat 64 ((((b0 &&& 0x0F).toNat) <<< 12) ||| (((b1 &&& 0x3F).toNat) <<< 6) |||
      (b2 &&& 0x3F).toNat) := by
  rw [show (0x0F : BitVec 32) = (0x0F : UInt8).toBitVec.setWidth 32 by decide,
    show (0x3F : BitVec 32) = (0x3F : UInt8).toBitVec.setWidth 32 by decide,
    bv64_u8_and_zext, bv64_u8_and_zext, bv64_u8_and_zext]
  apply BitVec.eq_of_toNat_eq
  have h0 : (b0 &&& 0x0F).toNat < 256 := (b0 &&& 0x0F).toBitVec.isLt
  have h1 : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
  have h2 : (b2 &&& 0x3F).toNat < 256 := (b2 &&& 0x3F).toBitVec.isLt
  have hs0 : ((b0 &&& 0x0F).toNat <<< 12) < 2 ^ 20 := by rw [Nat.shiftLeft_eq]; omega
  have hs1 : ((b1 &&& 0x3F).toNat <<< 6) < 2 ^ 20 := by rw [Nat.shiftLeft_eq]; omega
  have ho01 : (((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6)) < 2 ^ 20 :=
    Nat.or_lt_two_pow hs0 hs1
  have ho : ((((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6)) |||
      (b2 &&& 0x3F).toNat) < 2 ^ 20 := Nat.or_lt_two_pow ho01 (by omega)
  simp only [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (12 : BitVec 64).toNat = 12 from rfl, show (6 : BitVec 64).toNat = 6 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_utf8_4 (b0 b1 b2 b3 : UInt8) :
    (((((b0.toBitVec.setWidth 32 &&& (0x07 : BitVec 32)).setWidth 64 <<< (18 : BitVec 64)) |||
       ((b1.toBitVec.setWidth 32 &&& (0x3F : BitVec 32)).setWidth 64 <<< (12 : BitVec 64))) |||
      ((b2.toBitVec.setWidth 32 &&& (0x3F : BitVec 32)).setWidth 64 <<< (6 : BitVec 64))) |||
     (b3.toBitVec.setWidth 32 &&& (0x3F : BitVec 32)).setWidth 64) =
    BitVec.ofNat 64 ((((b0 &&& 0x07).toNat) <<< 18) ||| (((b1 &&& 0x3F).toNat) <<< 12) |||
      (((b2 &&& 0x3F).toNat) <<< 6) ||| (b3 &&& 0x3F).toNat) := by
  rw [show (0x07 : BitVec 32) = (0x07 : UInt8).toBitVec.setWidth 32 by decide,
    show (0x3F : BitVec 32) = (0x3F : UInt8).toBitVec.setWidth 32 by decide,
    bv64_u8_and_zext, bv64_u8_and_zext, bv64_u8_and_zext, bv64_u8_and_zext]
  apply BitVec.eq_of_toNat_eq
  have h0 : (b0 &&& 0x07).toNat < 256 := (b0 &&& 0x07).toBitVec.isLt
  have h1 : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
  have h2 : (b2 &&& 0x3F).toNat < 256 := (b2 &&& 0x3F).toBitVec.isLt
  have h3 : (b3 &&& 0x3F).toNat < 256 := (b3 &&& 0x3F).toBitVec.isLt
  have hs0 : ((b0 &&& 0x07).toNat <<< 18) < 2 ^ 26 := by rw [Nat.shiftLeft_eq]; omega
  have hs1 : ((b1 &&& 0x3F).toNat <<< 12) < 2 ^ 26 := by rw [Nat.shiftLeft_eq]; omega
  have hs2 : ((b2 &&& 0x3F).toNat <<< 6) < 2 ^ 26 := by rw [Nat.shiftLeft_eq]; omega
  have ho01 := Nat.or_lt_two_pow hs0 hs1
  have ho012 := Nat.or_lt_two_pow ho01 hs2
  have ho := Nat.or_lt_two_pow ho012 (show (b3 &&& 0x3F).toNat < 2 ^ 26 by omega)
  simp only [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (18 : BitVec 64).toNat = 18 from rfl, show (12 : BitVec 64).toNat = 12 from rfl,
    show (6 : BitVec 64).toNat = 6 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem lkUtf8CodePoints_bound :
    ∀ (bs : List UInt8), ∀ c ∈ lkUtf8CodePoints bs, c ≤ 0x10FFFF := by
  intro bs
  induction hn : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    cases bs with
    | nil => intro _ hc; simp [lkUtf8CodePoints] at hc
    | cons b0 rest =>
      intro c hc; unfold lkUtf8CodePoints at hc
      have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
      have hlenR : rest.length < n := by simp at hn; omega
      split at hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · exact ih rest.length hlenR rest rfl c hc'
      · split at hc
        · cases rest with
          | nil => simp at hc; subst hc; omega
          | cons b1 r1 =>
            simp only at hc; split at hc
            · rcases List.mem_cons.mp hc with rfl | hc'
              · have h0 : (b0 &&& 0x1F).toNat < 256 := (b0 &&& 0x1F).toBitVec.isLt
                have h1 : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
                have hs : ((b0 &&& 0x1F).toNat <<< 6) < 2 ^ 14 := by rw [Nat.shiftLeft_eq]; omega
                have ho := Nat.or_lt_two_pow hs (show (b1 &&& 0x3F).toNat < 2 ^ 14 by omega)
                omega
              · exact ih r1.length (by simp at hn; omega) r1 rfl c hc'
            · rcases List.mem_cons.mp hc with rfl | hc'
              · omega
              · exact ih (b1 :: r1).length hlenR (b1 :: r1) rfl c hc'
        · split at hc
          · cases rest with
            | nil =>
              rcases List.mem_cons.mp hc with rfl | hc'
              · omega
              · exact ih 0 hlenR [] rfl c hc'
            | cons b1 r1 =>
              cases r1 with
              | nil =>
                rcases List.mem_cons.mp hc with rfl | hc'
                · omega
                · exact ih 1 hlenR [b1] rfl c hc'
              | cons b2 r2 =>
                simp only at hc; split at hc
                · rcases List.mem_cons.mp hc with rfl | hc'
                  · have h0 : (b0 &&& 0x0F).toNat < 16 := by
                      have : (b0 &&& 0x0F).toNat ≤ (0x0F : UInt8).toNat := by
                        rw [UInt8.toNat_and]; exact Nat.and_le_right
                      exact Nat.lt_of_le_of_lt this (by decide)
                    have h1 : (b1 &&& 0x3F).toNat < 64 := by
                      have : (b1 &&& 0x3F).toNat ≤ (0x3F : UInt8).toNat := by
                        rw [UInt8.toNat_and]; exact Nat.and_le_right
                      exact Nat.lt_of_le_of_lt this (by decide)
                    have h2 : (b2 &&& 0x3F).toNat < 64 := by
                      have : (b2 &&& 0x3F).toNat ≤ (0x3F : UInt8).toNat := by
                        rw [UInt8.toNat_and]; exact Nat.and_le_right
                      exact Nat.lt_of_le_of_lt this (by decide)
                    have hs0 : ((b0 &&& 0x0F).toNat <<< 12) < 2 ^ 16 := by
                      rw [Nat.shiftLeft_eq]; omega
                    have hs1 : ((b1 &&& 0x3F).toNat <<< 6) < 2 ^ 16 := by
                      rw [Nat.shiftLeft_eq]; omega
                    have ho1 := Nat.or_lt_two_pow hs0 hs1
                    have ho2 : ((((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6)) |||
                        (b2 &&& 0x3F).toNat) < 2 ^ 16 := Nat.or_lt_two_pow ho1 (by omega)
                    omega
                  · exact ih r2.length (by simp at hn; omega) r2 rfl c hc'
                · rcases List.mem_cons.mp hc with rfl | hc'
                  · omega
                  · exact ih (b1 :: b2 :: r2).length hlenR (b1 :: b2 :: r2) rfl c hc'
          · split at hc
            · cases rest with
              | nil =>
                rcases List.mem_cons.mp hc with rfl | hc'
                · omega
                · exact ih 0 hlenR [] rfl c hc'
              | cons b1 r1 =>
                cases r1 with
                | nil =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · omega
                  · exact ih 1 hlenR [b1] rfl c hc'
                | cons b2 r2 =>
                  cases r2 with
                  | nil =>
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · omega
                    · exact ih 2 hlenR [b1, b2] rfl c hc'
                  | cons b3 r3 =>
                    simp only at hc; split at hc
                    · rename_i hcond
                      rcases List.mem_cons.mp hc with rfl | hc'
                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
                      · exact ih r3.length (by simp at hn; omega) r3 rfl c hc'
                    · rcases List.mem_cons.mp hc with rfl | hc'
                      · omega
                      · exact ih (b1 :: b2 :: b3 :: r3).length hlenR
                          (b1 :: b2 :: b3 :: r3) rfl c hc'
            · rcases List.mem_cons.mp hc with rfl | hc'
              · omega
              · exact ih rest.length hlenR rest rfl c hc'

private theorem lkUtf8CodePoints_len_le : ∀ (bs : List UInt8),
    (lkUtf8CodePoints bs).length ≤ bs.length := by
  intro bs
  induction hn : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    cases bs with
    | nil => simp [lkUtf8CodePoints]
    | cons b0 rest =>
      unfold lkUtf8CodePoints
      have hlenR : rest.length < n := by simp at hn; omega
      have hsub : ∀ (ys : List UInt8), ys.length < n →
          (lkUtf8CodePoints ys).length ≤ ys.length := fun ys hy => ih ys.length hy ys rfl
      split
      · simp only [List.length_cons]; have := hsub rest hlenR; omega
      · split
        · cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at hn ⊢; omega
          | cons b1 r1 =>
            simp only [List.length_cons] at hn ⊢
            split
            · simp only [List.length_cons]; have := hsub r1 (by omega); omega
            · simp only [List.length_cons]
              have := hsub (b1 :: r1) (by simp only [List.length_cons]; omega)
              simp only [List.length_cons] at this; omega
        · split
          · cases rest with
            | nil => simp only [lkUtf8CodePoints, List.length_cons, List.length_nil] at hn ⊢; omega
            | cons b1 r1 =>
              cases r1 with
              | nil =>
                simp only [List.length_cons, List.length_nil] at hn ⊢
                have := hsub [b1] (by simp; omega)
                simp only [List.length_cons, List.length_nil] at this; omega
              | cons b2 r2 =>
                simp only [List.length_cons] at hn ⊢
                split
                · simp only [List.length_cons]; have := hsub r2 (by omega); omega
                · simp only [List.length_cons]
                  have := hsub (b1 :: b2 :: r2) (by simp only [List.length_cons]; omega)
                  simp only [List.length_cons] at this; omega
          · split
            · cases rest with
              | nil =>
                simp only [lkUtf8CodePoints, List.length_cons, List.length_nil] at hn ⊢; omega
              | cons b1 r1 =>
                cases r1 with
                | nil =>
                  simp only [List.length_cons, List.length_nil] at hn ⊢
                  have := hsub [b1] (by simp; omega)
                  simp only [List.length_cons, List.length_nil] at this; omega
                | cons b2 r2 =>
                  cases r2 with
                  | nil =>
                    simp only [List.length_cons, List.length_nil] at hn ⊢
                    have := hsub [b1, b2] (by simp; omega)
                    simp only [List.length_cons, List.length_nil] at this; omega
                  | cons b3 r3 =>
                    simp only [List.length_cons] at hn ⊢
                    split
                    · simp only [List.length_cons]; have := hsub r3 (by omega); omega
                    · simp only [List.length_cons]
                      have := hsub (b1 :: b2 :: b3 :: r3) (by simp only [List.length_cons]; omega)
                      simp only [List.length_cons] at this; omega
            · simp only [List.length_cons]; have := hsub rest hlenR; omega

private theorem lkUtf8CodePoints_cons (b0 : UInt8) (rest : List UInt8) :
    lkUtf8CodePoints (b0 :: rest) =
      if (b0 &&& 0x80) == 0 then
        b0.toNat :: lkUtf8CodePoints rest
      else if (b0 &&& 0xE0) == 0xC0 then
        match rest with
        | b1 :: r1 =>
          let c := (((b0 &&& 0x1F).toNat) <<< 6) ||| (b1 &&& 0x3F).toNat
          if (b1 &&& 0xC0) == 0x80 && 0x80 ≤ c then c :: lkUtf8CodePoints r1
          else b0.toNat :: lkUtf8CodePoints (b1 :: r1)
        | [] => [b0.toNat]
      else if (b0 &&& 0xF0) == 0xE0 then
        match rest with
        | b1 :: b2 :: r2 =>
          let c := (((b0 &&& 0x0F).toNat) <<< 12) ||| (((b1 &&& 0x3F).toNat) <<< 6) |||
            (b2 &&& 0x3F).toNat
          if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 &&
              0x800 ≤ c && (c < 0xD800 || 0xDFFF < c) then
            c :: lkUtf8CodePoints r2
          else b0.toNat :: lkUtf8CodePoints (b1 :: b2 :: r2)
        | rest' => b0.toNat :: lkUtf8CodePoints rest'
      else if (b0 &&& 0xF8) == 0xF0 then
        match rest with
        | b1 :: b2 :: b3 :: r3 =>
          let c := (((b0 &&& 0x07).toNat) <<< 18) ||| (((b1 &&& 0x3F).toNat) <<< 12) |||
            (((b2 &&& 0x3F).toNat) <<< 6) ||| (b3 &&& 0x3F).toNat
          if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 &&
              0x10000 ≤ c && c ≤ 0x10FFFF then
            c :: lkUtf8CodePoints r3
          else b0.toNat :: lkUtf8CodePoints (b1 :: b2 :: b3 :: r3)
        | rest' => b0.toNat :: lkUtf8CodePoints rest'
      else b0.toNat :: lkUtf8CodePoints rest := by
  conv => lhs; unfold lkUtf8CodePoints
  rfl

private theorem lkAsciiPacked_char :
    lkAsciiPackedBytes 4 0x0000000072616843#64 = "Char".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
private theorem lkAsciiPacked_list :
    lkAsciiPackedBytes 4 0x000000007473694C#64 = "List".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
private theorem lkAsciiPacked_nil :
    lkAsciiPackedBytes 3 0x00000000006C696E#64 = "nil".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
private theorem lkAsciiPacked_cons :
    lkAsciiPackedBytes 4 0x00000000736E6F63#64 = "cons".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
private theorem lkAsciiPacked_ofNat :
    lkAsciiPackedBytes 5 0x00000074614E666F#64 = "ofNat".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
private theorem lkAsciiPacked_string :
    lkAsciiPackedBytes 6 0x0000676E69727453#64 = "String".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
private theorem lkAsciiPacked_ofList :
    lkAsciiPackedBytes 6 0x00007473694C666F#64 = "ofList".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

-- Cast-free structural sub-`Expr` extractors for `lk_str_lit_to_ctor.body`
private abbrev SLetBool (b : Bool) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bool]) _ k => k (b, ())
  | e => e
private abbrev SLet32 (v : BitVec 32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 32]) _ k => k (v, ())
  | e => e
private abbrev SLet64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (v, ())
  | e => e
private abbrev SCall0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := []) _ _ k => k ()
  | e => e
private abbrev SCall32 (v : BitVec 32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 32]) _ _ k => k (v, ())
  | e => e
private abbrev SCall64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 64]) _ _ k => k (v, ())
  | e => e
private abbrev SJnzTL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e
private abbrev SJnzEL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ f => f
  | e => e
private abbrev SGrpE1 (J : Cont [Ty.bits 64]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) _ entry => entry (J, ())
  | e => e
private abbrev SGrpE2 (J : Cont [Ty.bits 64, Ty.bits 64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) _ entry => entry (J, ())
  | e => e
private abbrev SGrpB0_1 (J : Cont [Ty.bits 64]) (a : BitVec 64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bs _ => match bs (J, ()) with | .cons b .nil => b (a, ())
  | e => e
private abbrev SGrpB0_2 (J : Cont [Ty.bits 64, Ty.bits 64]) (a b : BitVec 64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bs _ =>
    match bs (J, ()) with | .cons blk .nil => blk (a, b, ())
  | e => e

private abbrev SFL (e : Expr Val Cont [i64]) : Expr Val Cont [i64] := SJnzEL (SLetBool false e)
private abbrev STL (e : Expr Val Cont [i64]) : Expr Val Cont [i64] := SJnzTL (SLetBool true e)

/-- Extracted UTF-8 decode loop (`group#72 [[i64, i64]]`, `J72_0(ncp, i)`). -/
private abbrev strLitUtf8LoopExpr (rt lit_expr lit s sz blen raw : BitVec 64)
    (J7 : Cont [Ty.bits 64]) (J17 : Cont [Ty.bits 64, Ty.bits 64]) : Expr Val Cont [i64] :=
  let e0 := lk_str_lit_to_ctor.body Val Cont (rt, lit_expr, ())
  let e1 := SFL (SCall32 9#32 e0)
  let e2 := SFL (SCall32 1#32 (SCall64 lit e1))
  let e3 := SCall64 sz (SCall64 s e2)
  let e4 := SGrpB0_1 J7 blen e3
  let e5 := STL (SGrpE2 J17 e4)
  let e6 := SFL e5
  SFL (SCall64 raw (SLet64 0#64 e6))

private abbrev SGrpE0 (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ entry => entry (J, ())
  | e => e

private abbrev SGrpB0_0 (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bs _ => match bs (J, ()) with | .cons b .nil => b ()
  | e => e

/-- Extracted 3-byte / 4-byte UTF-8 decoder block (`block J187_0`). -/
private abbrev strLitUtf8_34Expr (rt lit_expr lit s sz blen raw ncp i : BitVec 64)
    (b0 : UInt8) (J7 : Cont [Ty.bits 64]) (J17 J72 J85 J137 : Cont [Ty.bits 64, Ty.bits 64])
    (J187 : Cont []) : Expr Val Cont [i64] :=
  let u0 := strLitUtf8LoopExpr rt lit_expr lit s sz blen raw J7 J17
  let u1 := STL (SGrpB0_2 J72 ncp i u0)
  let u2 := SLet64 ((b0.toBitVec.setWidth 32).setWidth 64)
    (SCall32 (b0.toBitVec.setWidth 32) u1)
  let e85 := SGrpE2 J85 u2
  let e137 := SGrpE2 J137 (SJnzEL (SLetBool false (SLet32 0#32 e85)))
  SGrpB0_0 J187 e137

/-- Extracted 4-byte UTF-8 decoder block (`block J247_0`). -/
private abbrev strLitUtf8_4Expr (rt lit_expr lit s sz blen raw ncp i : BitVec 64)
    (b0 : UInt8) (J7 : Cont [Ty.bits 64]) (J17 J72 J85 J137 J197 : Cont [Ty.bits 64, Ty.bits 64])
    (J187 J247 : Cont []) : Expr Val Cont [i64] :=
  let e34 := strLitUtf8_34Expr rt lit_expr lit s sz blen raw ncp i b0 J7 J17 J72 J85 J137 J187
  SGrpB0_0 J247 (SGrpE2 J197 e34)

/-- Extracted post-UTF-8 block (`block J17_0(cps, ncp)`, lines 460-557). -/
private abbrev strLitAfterUtf8Expr (rt lit_expr lit s sz blen cps ncp : BitVec 64)
    (J7 : Cont [Ty.bits 64]) (J17 : Cont [Ty.bits 64, Ty.bits 64]) : Expr Val Cont [i64] :=
  let e0 := lk_str_lit_to_ctor.body Val Cont (rt, lit_expr, ())
  let e1 := SFL (SCall32 9#32 e0)
  let e2 := SFL (SCall32 1#32 (SCall64 lit e1))
  let e3 := SCall64 sz (SCall64 s e2)
  let e4 := SGrpB0_1 J7 blen e3
  SGrpB0_2 J17 cps ncp e4

/-- Extracted backward fold loop (`group#98 [[i64, i64, i32]]`, `J98_0(acc, k, oom)`). -/
private abbrev strLitFoldLoopExpr (rt lit_expr lit s sz blen cps ncp
    l0s char_c nil_c acc0 cons_c cons_char ofnat_c : BitVec 64)
    (J7 : Cont [Ty.bits 64]) (J17 : Cont [Ty.bits 64, Ty.bits 64])
    (J40 : Cont [Ty.bits 64]) : Expr Val Cont [i64] :=
  let a0 := strLitAfterUtf8Expr rt lit_expr lit s sz blen cps ncp J7 J17
  let a1 := SFL (SCall64 l0s (SCall64 1#64 (SCall64 1#64 a0)))
  let a2 := SFL (SCall64 char_c (SCall64 1#64 a1))
  let a3 := SFL (SCall64 nil_c (SCall0 a2))
  let a4 := SFL (SCall64 acc0 (SCall0 a3))
  let a5 := STL (SGrpE1 J40 a4)
  let a6 := SFL (SCall64 cons_c a5)
  let a7 := SFL (SCall64 cons_char a6)
  SFL (SCall64 ofnat_c (SCall64 1#64 a7))

/-! ## 2. Real Compiled FrameCalc WP for `lk_str_lit_to_ctor` (`Env/WhnfLit.lean:393-557`) -/

private theorem lk_string_byte_at_from_bytes {s : BitVec 64} {bs : List UInt8}
    {i : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hi : i.toNat < bs.length) (hlen : bs.length < 2 ^ 64)
    (hm : (bytes (s + 32#64) bs ⋆ R) m)
    (hQ : Q ((bs[i.toNat]'hi).toBitVec.setWidth 32, ()) m) :
    lkStringByteAtSpec (s, i, ()) m Q X := by
  have hlenT : (bs.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
  have h1 : bytes (s + 32#64) bs =
      (bytes (s + 32#64) (bs.take i.toNat) ⋆
       bytes (s + 32#64 + BitVec.ofNat 64 i.toNat) (bs.drop i.toNat)) := by
    have hsp := bytes_append_split (s + 32#64) (bs.take i.toNat) (bs.drop i.toNat)
      i.toNat hlenT (by rw [List.take_append_drop]; omega)
    rwa [List.take_append_drop] at hsp
  rw [h1] at hm
  have hdrop : bs.drop i.toNat = (bs[i.toNat]'hi) :: bs.drop (i.toNat + 1) :=
    List.drop_eq_getElem_cons hi
  rw [hdrop] at hm
  have hcons : bytes (s + 32#64 + BitVec.ofNat 64 i.toNat)
      ((bs[i.toNat]'hi) :: bs.drop (i.toNat + 1)) =
      (cell (t := i8) (s + 32#64 + BitVec.ofNat 64 i.toNat) (bs[i.toNat]'hi).toBitVec ⋆
       bytes (s + 32#64 + BitVec.ofNat 64 i.toNat + 1#64) (bs.drop (i.toNat + 1))) := by
    have hc : cell (t := i8) (s + 32#64 + BitVec.ofNat 64 i.toNat) (bs[i.toNat]'hi).toBitVec =
        bytes (s + 32#64 + BitVec.ofNat 64 i.toNat) [bs[i.toNat]'hi] := by
      rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]; simp
    have hlen' : (bs.drop (i.toNat + 1)).length + 1 ≤ 2 ^ 64 := by simp; omega
    rw [show (bs[i.toNat]'hi) :: bs.drop (i.toNat + 1) =
        [bs[i.toNat]'hi] ++ bs.drop (i.toNat + 1) from rfl,
      bytes_append_split _ [bs[i.toNat]'hi] (bs.drop (i.toNat + 1)) 1 rfl hlen', ← hc]
  rw [hcons, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm
  exact ⟨(bs[i.toNat]'hi).toBitVec, _, by fperm hm, hQ⟩

private theorem list_set_eq_take_cons_drop {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      xs.set i v = xs.take i ++ v :: xs.drop (i + 1)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_eq_take_cons_drop xs i v (Nat.lt_of_succ_lt_succ h))

private theorem array64_write_idx {base : BitVec 64} {ws : List (BitVec 64)}
    {idx : BitVec 64} {v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hidx : idx.toNat < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (array64 base ws ⋆ R) m) :
    ∃ old, (cell64 (base + idx * 8#64) old ⋆
      (array64 base (ws.take idx.toNat) ⋆
       array64 (base + BitVec.ofNat 64 (8 * idx.toNat) + 8#64)
         (ws.drop (idx.toNat + 1)) ⋆ R)) m ∧
    ∀ m', (cell64 (base + idx * 8#64) v ⋆
      (array64 base (ws.take idx.toNat) ⋆
       array64 (base + BitVec.ofNat 64 (8 * idx.toNat) + 8#64)
         (ws.drop (idx.toNat + 1)) ⋆ R)) m' →
      (array64 base (ws.set idx.toNat v) ⋆ R) m' := by
  have hmul : base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hmul]
  rw [array64_focus base ws hidx] at hm
  refine ⟨ws[idx.toNat]'hidx, by fperm hm, fun m' hm' => ?_⟩
  have hset := list_set_eq_take_cons_drop ws idx.toNat v hidx
  rw [hset, array64_append, array64_cons]
  have hlenT : (ws.take idx.toNat).length = idx.toNat := List.length_take_of_le (by omega)
  rw [hlenT]
  fperm hm'

private theorem array64_read_idx {base : BitVec 64} {ws : List (BitVec 64)}
    {idx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hidx : idx.toNat < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + idx * 8#64) = some (ws[idx.toNat]'hidx) := by
  have hmul : base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hmul]
  exact loadVal_array64 hidx hm

private theorem wp_fwd_join_s {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem bv64_ule_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  unfold BitVec.ule
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Sub-theorem 1a: 4-byte UTF-8 decoder branch (`block J247_0`). -/
private theorem lk_str_lit_utf8_4_wp {Γ : Env}
    (hByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    {rt lit_expr lit s sz blen raw ncp i : BitVec 64} {bs : List UInt8} {b0 : UInt8}
    {Rb : Mem 64 → Prop} {J7 : Cont [Ty.bits 64]}
    {J17 J72 J85 J137 J197 : Cont [Ty.bits 64, Ty.bits 64]} {J187 J247 : Cont []}
    {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hblen : blen.toNat = bs.length) (hblenMax : bs.length ≤ 0x01000000)
    (hilt : i.toNat < bs.length) (hiDrop : bs.drop i.toNat = b0 :: bs.drop (i.toNat + 1))
    (hmB : (bytes (s + 32#64) bs ⋆ Rb) m1)
    (h1 : ¬ ((b0 &&& 0x80) == 0) = true) (h2m : ¬ ((b0 &&& 0xE0) == 0xC0) = true)
    (h3m : ¬ ((b0 &&& 0xF0) == 0xE0) = true)
    (hJ197 : ∀ cp adv, adv.toNat ≥ 1 → i.toNat + adv.toNat ≤ bs.length →
      (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
        cp :: (lkUtf8CodePoints (bs.drop (i.toNat + adv.toNat))).map (BitVec.ofNat 64) →
      J197 (cp, adv, ()) m1) :
    wp Γ Q X (strLitUtf8_4Expr rt lit_expr lit s sz blen raw ncp i b0 J7 J17 J72 J85 J137 J197
      J187 J247) m1 := by
  have hlt64 : bs.length < 2 ^ 64 := by omega
  let Putf (p : Tup Val [i64, i64]) (m' : Mem 64) : Prop :=
    m' = m1 ∧ p.2.1.toNat ≥ 1 ∧ i.toNat + p.2.1.toNat ≤ bs.length ∧
    (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
      p.1 :: (lkUtf8CodePoints (bs.drop (i.toNat + p.2.1.toNat))).map (BitVec.ofNat 64)
  have hOk : ∀ (cp adv : BitVec 64), adv.toNat ≥ 1 → i.toNat + adv.toNat ≤ bs.length →
      (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
        cp :: (lkUtf8CodePoints (bs.drop (i.toNat + adv.toNat))).map (BitVec.ofNat 64) →
      Putf (cp, adv, ()) m1 := fun _ _ ha1 haLe hcp => ⟨rfl, ha1, haLe, hcp⟩
  have hFb : (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
      BitVec.ofNat 64 b0.toNat ::
      (lkUtf8CodePoints (bs.drop (i.toNat + 1))).map (BitVec.ofNat 64) →
      Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := fun hEq =>
    hOk _ 1#64 (by simp) (by simp; omega) (by rw [bv64_u8_zext]; exact hEq)
  dsimp only [strLitUtf8_4Expr, strLitUtf8_34Expr, strLitUtf8LoopExpr, SFL, STL, SLetBool,
    SLet32, SLet64, SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
    SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  refine wp_join_group Putf (fun _ ⟨cp, adv, ⟨⟩⟩ m' ⟨hmEq, ha1, haLe, hcp⟩ => by
    subst hmEq; exact hJ197 cp adv ha1 haLe hcp) fun J257 hJ257 => ?_
  have h4byte := bv32_u8_mask_eq b0 0xF8 0xF0
  by_cases h4m : (b0 &&& 0xF8) == 0xF0
  · have heq4 : (b0.toBitVec.setWidth 32 &&& (0xF8 : BitVec 32)) = (0xF0 : BitVec 32) :=
      h4byte.mpr h4m
    by_cases hi3 : i.toNat + 3 < bs.length
    · have hult3 : (i + 3#64).ult blen = true := by
        unfold BitVec.ult; rw [hblen, BitVec.toNat_add,
          show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_true hi3
      have hi1N : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hi2N : (i + 2#64).toNat = i.toNat + 2 := by
        rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hi3N : (i + 3#64).toNat = i.toNat + 3 := by
        rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
        refine lk_string_byte_at_from_bytes (i := i + 1#64) (by omega) hlt64 hmB ?_
        generalize hb1g : bs[(i + 1#64).toNat]'(by omega) = b1
        have hb1Eq : bs[i.toNat + 1]'(by omega) = b1 := by simpa [hi1N] using hb1g
        apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
        refine lk_string_byte_at_from_bytes (i := i + 2#64) (by omega) hlt64 hmB ?_
        generalize hb2g : bs[(i + 2#64).toNat]'(by omega) = b2
        have hb2Eq : bs[i.toNat + 2]'(by omega) = b2 := by simpa [hi2N] using hb2g
        apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
        refine lk_string_byte_at_from_bytes (i := i + 3#64) (by omega) hlt64 hmB ?_
        generalize hb3g : bs[(i + 3#64).toNat]'(by omega) = b3
        have hb3Eq : bs[i.toNat + 3]'hi3 = b3 := by simpa [hi3N] using hb3g
        have hd1 : bs.drop (i.toNat + 1) = b1 :: b2 :: b3 :: bs.drop (i.toNat + 4) := by
          rw [List.drop_eq_getElem_cons (by omega : i.toNat + 1 < bs.length), hb1Eq,
            List.drop_eq_getElem_cons (by omega : i.toNat + 2 < bs.length), hb2Eq,
            List.drop_eq_getElem_cons hi3, hb3Eq]
        have hb1c := bv32_u8_mask_eq b1 0xC0 0x80
        have hb2c := bv32_u8_mask_eq b2 0xC0 0x80
        have hb3c := bv32_u8_mask_eq b3 0xC0 0x80
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group Putf (fun _ p m' hp => by
            sym => fsteps_nogrp; ftactic => exact hp) fun Jc4 hJc4 => ?_
          by_cases h123 : ((b1 &&& 0xC0) == 0x80) && ((b2 &&& 0xC0) == 0x80) &&
              ((b3 &&& 0xC0) == 0x80)
          · have ⟨h12', h3c⟩ := Bool.and_eq_true_iff.mp h123
            have ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp h12'
            have heq1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
              hb1c.mpr h1c
            have heq2c : (b2.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
              hb2c.mpr h2c
            have heq3c : (b3.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
              hb3c.mpr h3c
            let c4 := (((b0 &&& 0x07).toNat) <<< 18) ||| (((b1 &&& 0x3F).toNat) <<< 12) |||
              (((b2 &&& 0x3F).toNat) <<< 6) ||| (b3 &&& 0x3F).toNat
            have hc4Lt : c4 < 2 ^ 26 := by
              have h0' : (b0 &&& 0x07).toNat < 256 := (b0 &&& 0x07).toBitVec.isLt
              have h1' : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
              have h2' : (b2 &&& 0x3F).toNat < 256 := (b2 &&& 0x3F).toBitVec.isLt
              have h3' : (b3 &&& 0x3F).toNat < 256 := (b3 &&& 0x3F).toBitVec.isLt
              exact Nat.or_lt_two_pow (Nat.or_lt_two_pow
                (Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega)
                  (by rw [Nat.shiftLeft_eq]; omega))
                (by rw [Nat.shiftLeft_eq]; omega)) (by omega)
            have hc4Eq := bv64_utf8_4 b0 b1 b2 b3
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_group Putf (fun _ p m' hp => by
                sym => fsteps_nogrp; ftactic => exact hp) fun Jc4b hJc4b => ?_
              by_cases hok4 : 0x10000 ≤ c4 ∧ c4 ≤ 0x10FFFF
              · have hgeT : (0x10000#64 : BitVec 64).ule (BitVec.ofNat 64 c4) = true := by
                  rw [show (0x10000#64 : BitVec 64) = BitVec.ofNat 64 0x10000 from rfl,
                    bv64_ule_ofNat (by decide) (by omega), decide_eq_true hok4.1]
                have hleT : (BitVec.ofNat 64 c4).ule 0x10FFFF#64 = true := by
                  rw [show (0x10FFFF#64 : BitVec 64) = BitVec.ofNat 64 0x10FFFF from rfl,
                    bv64_ule_ofNat (by omega) (by decide), decide_eq_true hok4.2]
                rw [← hc4Eq] at hgeT hleT
                sym => fsteps_nogrp; ftactic =>
                  refine hOk _ 4#64 (by simp) (by simp; omega) ?_
                  rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m,
                    ite_eq_right h3m, ite_eq_left h4m]
                  dsimp only; rw [h1c, h2c, h3c]
                  have hcond4 : ((((true && true) && true) && decide (0x10000 ≤ c4)) &&
                      decide (c4 ≤ 0x10FFFF)) = true := by
                    simp only [hok4.1, hok4.2, decide_true, Bool.and_self]
                  rw [hcond4]; simp only [↓reduceIte, List.map_cons]
                  exact congrArg (· :: _) hc4Eq.symm
              · have hFb4b : Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := hFb (by
                  rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m,
                    ite_eq_right h3m, ite_eq_left h4m]
                  have hf : (decide (0x10000 ≤ c4) && decide (c4 ≤ 0x10FFFF)) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    by_cases ha : 0x10000 ≤ c4
                    · right; exact fun hb => hok4 ⟨ha, hb⟩
                    · left; exact ha
                  dsimp only; rw [h1c, h2c, h3c]
                  have hf2 : ((((true && true) && true) && decide (0x10000 ≤ c4)) &&
                      decide (c4 ≤ 0x10FFFF)) = false := by
                    simpa [Bool.and_assoc] using hf
                  rw [hf2]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ← hd1])
                by_cases ha : 0x10000 ≤ c4
                · have hgeT : (0x10000#64 : BitVec 64).ule (BitVec.ofNat 64 c4) = true := by
                    rw [show (0x10000#64 : BitVec 64) = BitVec.ofNat 64 0x10000 from rfl,
                      bv64_ule_ofNat (by decide) (by omega), decide_eq_true ha]
                  have hleF : (BitVec.ofNat 64 c4).ule 0x10FFFF#64 = false := by
                    rw [show (0x10FFFF#64 : BitVec 64) = BitVec.ofNat 64 0x10FFFF from rfl,
                      bv64_ule_ofNat (by omega) (by decide),
                      decide_eq_false fun hb => hok4 ⟨ha, hb⟩]
                  rw [← hc4Eq] at hgeT hleF
                  sym => fsteps_nogrp; ftactic => exact hFb4b
                · have hgeF : (0x10000#64 : BitVec 64).ule (BitVec.ofNat 64 c4) = false := by
                    rw [show (0x10000#64 : BitVec 64) = BitVec.ofNat 64 0x10000 from rfl,
                      bv64_ule_ofNat (by decide) (by omega), decide_eq_false ha]
                  rw [← hc4Eq] at hgeF
                  sym => fsteps_nogrp; ftactic => exact hFb4b
          · have hFb4c : Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := hFb (by
              rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m,
                ite_eq_right h3m, ite_eq_left h4m]
              have hf : (((b1 &&& 0xC0) == 0x80) && ((b2 &&& 0xC0) == 0x80) &&
                  ((b3 &&& 0xC0) == 0x80)) = false := Bool.eq_false_iff.mpr h123
              dsimp only
              rw [show ((((b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80) &&
                  (b3 &&& 0xC0) == 0x80) && _ && _) = false by rw [hf]; rfl]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ← hd1])
            by_cases h1c : (b1 &&& 0xC0) == 0x80
            · have heq1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
                hb1c.mpr h1c
              by_cases h2c : (b2 &&& 0xC0) == 0x80
              · have heq2c : (b2.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) =
                    (0x80 : BitVec 32) := hb2c.mpr h2c
                have hne3c : (b3.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) ≠
                    (0x80 : BitVec 32) :=
                  fun h => h123 (by rw [h1c, h2c, hb3c.mp h]; rfl)
                sym => fsteps_nogrp; ftactic => exact hFb4c
              · have hne2c : (b2.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) ≠
                    (0x80 : BitVec 32) :=
                  fun h => h2c (hb2c.mp h)
                sym => fsteps_nogrp; ftactic => exact hFb4c
            · have hne1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) ≠ (0x80 : BitVec 32) :=
                fun h => h1c (hb1c.mp h)
              sym => fsteps_nogrp; ftactic => exact hFb4c
    · have hult3 : (i + 3#64).ult blen = false := by
        unfold BitVec.ult; rw [hblen, BitVec.toNat_add,
          show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false hi3
      have hshort : (bs.drop (i.toNat + 1)).length < 3 := by simp; omega
      sym => fsteps_nogrp; ftactic =>
        refine hFb ?_
        rw [hiDrop, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m, ite_eq_right h3m,
          ite_eq_left h4m]
        cases hd : bs.drop (i.toNat + 1) with
        | nil => simp [lkUtf8CodePoints]
        | cons x xs =>
          cases xs with
          | nil => simp
          | cons y ys =>
            cases ys with
            | nil => simp
            | cons _ _ =>
              rw [hd] at hshort
              simp only [List.length_cons] at hshort; omega
  · have hne4 : (b0.toBitVec.setWidth 32 &&& (0xF8 : BitVec 32)) ≠ (0xF0 : BitVec 32) :=
      fun h => h4m (h4byte.mp h)
    sym => fsteps_nogrp; ftactic =>
      refine hFb ?_
      rw [hiDrop, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m, ite_eq_right h3m,
        ite_eq_right h4m, List.map_cons]

/-- Sub-theorem 1b: 3-byte + 4-byte UTF-8 decoder block (`block J187_0`). -/
private theorem lk_str_lit_utf8_34_wp {Γ : Env}
    (hByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    {rt lit_expr lit s sz blen raw ncp i : BitVec 64} {bs : List UInt8} {b0 : UInt8}
    {Rb : Mem 64 → Prop} {J7 : Cont [Ty.bits 64]}
    {J17 J72 J85 J137 : Cont [Ty.bits 64, Ty.bits 64]} {J187 : Cont []}
    {Q : Post [i64]} {X : XPost} {m1 : Mem 64}
    (hblen : blen.toNat = bs.length) (hblenMax : bs.length ≤ 0x01000000)
    (hilt : i.toNat < bs.length) (hiDrop : bs.drop i.toNat = b0 :: bs.drop (i.toNat + 1))
    (hmB : (bytes (s + 32#64) bs ⋆ Rb) m1)
    (h1 : ¬ ((b0 &&& 0x80) == 0) = true) (h2m : ¬ ((b0 &&& 0xE0) == 0xC0) = true)
    (hJ137 : ∀ cp adv, adv.toNat ≥ 1 → i.toNat + adv.toNat ≤ bs.length →
      (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
        cp :: (lkUtf8CodePoints (bs.drop (i.toNat + adv.toNat))).map (BitVec.ofNat 64) →
      J137 (cp, adv, ()) m1) :
    wp Γ Q X (strLitUtf8_34Expr rt lit_expr lit s sz blen raw ncp i b0 J7 J17 J72 J85 J137 J187)
      m1 := by
  have hlt64 : bs.length < 2 ^ 64 := by omega
  let Putf (p : Tup Val [i64, i64]) (m' : Mem 64) : Prop :=
    m' = m1 ∧ p.2.1.toNat ≥ 1 ∧ i.toNat + p.2.1.toNat ≤ bs.length ∧
    (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
      p.1 :: (lkUtf8CodePoints (bs.drop (i.toNat + p.2.1.toNat))).map (BitVec.ofNat 64)
  have hOk : ∀ (cp adv : BitVec 64), adv.toNat ≥ 1 → i.toNat + adv.toNat ≤ bs.length →
      (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
        cp :: (lkUtf8CodePoints (bs.drop (i.toNat + adv.toNat))).map (BitVec.ofNat 64) →
      Putf (cp, adv, ()) m1 := fun _ _ ha1 haLe hcp => ⟨rfl, ha1, haLe, hcp⟩
  have hFb : (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
      BitVec.ofNat 64 b0.toNat ::
      (lkUtf8CodePoints (bs.drop (i.toNat + 1))).map (BitVec.ofNat 64) →
      Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := fun hEq =>
    hOk _ 1#64 (by simp) (by simp; omega) (by rw [bv64_u8_zext]; exact hEq)
  dsimp only [strLitUtf8_34Expr, strLitUtf8LoopExpr, SFL, STL, SLetBool, SLet32, SLet64,
    SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1,
    SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  refine wp_join_group Putf (fun _ ⟨cp, adv, ⟨⟩⟩ m' ⟨hmEq, ha1, haLe, hcp⟩ => by
    subst hmEq; exact hJ137 cp adv ha1 haLe hcp) fun J197 hJ197 => ?_
  refine wp_join_group (fun _ m' => m' = m1 ∧
      (¬ ((b0 &&& 0xF0) == 0xE0) = true ∨ (bs.drop (i.toNat + 1)).length < 2))
    (fun J247 () m' ⟨hmEq, hbr⟩ => by
      subst hmEq
      rcases hbr with h3n | hshort
      · have hSub := lk_str_lit_utf8_4_wp (Q := Q) (X := X) (rt := rt) (lit_expr := lit_expr)
          (lit := lit) (sz := sz) (raw := raw) (ncp := ncp) (J7 := J7) (J17 := J17) (J72 := J72)
          (J85 := J85) (J137 := J137) (J197 := J197) (J187 := J187) (J247 := J247)
          hByte hblen hblenMax hilt hiDrop hmB h1 h2m h3n
          (fun cp adv ha1 haLe hcp => hJ197 (cp, adv, ()) m' ⟨rfl, ha1, haLe, hcp⟩)
        dsimp only [strLitUtf8_4Expr, strLitUtf8_34Expr, strLitUtf8LoopExpr, SFL, STL, SLetBool,
          SLet32, SLet64, SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
          SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body,
          Blocks.get] at hSub
        exact hSub
      · by_cases h3m : (b0 &&& 0xF0) == 0xE0
        · have heq3 : (b0.toBitVec.setWidth 32 &&& (0xF0 : BitVec 32)) = (0xE0 : BitVec 32) :=
            (bv32_u8_mask_eq b0 0xF0 0xE0).mpr h3m
          have h4n : (b0.toBitVec.setWidth 32 &&& (0xF8 : BitVec 32)) ≠ (0xF0 : BitVec 32) := by
            intro hc; have h1' := congrArg (· &&& (0xF0 : BitVec 32)) hc
            rw [BitVec.and_assoc,
              show ((0xF8 : BitVec 32) &&& (0xF0 : BitVec 32)) = (0xF0 : BitVec 32) by decide,
              heq3] at h1'
            exact absurd h1' (by decide)
          refine wp_join_group Putf (fun _ p m' hp => by
            sym => fsteps_nogrp; ftactic => exact hp) fun J257 hJ257 => ?_
          sym => fsteps_nogrp; ftactic =>
            refine hFb ?_
            rw [hiDrop, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m, ite_eq_left h3m]
            cases hd : bs.drop (i.toNat + 1) with
            | nil => simp [lkUtf8CodePoints]
            | cons x xs =>
              cases xs with
              | nil => simp
              | cons _ _ =>
                rw [hd] at hshort
                simp only [List.length_cons] at hshort; omega
        · have hSub := lk_str_lit_utf8_4_wp (Q := Q) (X := X) (rt := rt) (lit_expr := lit_expr)
            (lit := lit) (sz := sz) (raw := raw) (ncp := ncp) (J7 := J7) (J17 := J17) (J72 := J72)
            (J85 := J85) (J137 := J137) (J197 := J197) (J187 := J187) (J247 := J247)
            hByte hblen hblenMax hilt hiDrop hmB h1 h2m h3m
            (fun cp adv ha1 haLe hcp => hJ197 (cp, adv, ()) m' ⟨rfl, ha1, haLe, hcp⟩)
          dsimp only [strLitUtf8_4Expr, strLitUtf8_34Expr, strLitUtf8LoopExpr, SFL, STL, SLetBool,
            SLet32, SLet64, SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
            SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body,
            Blocks.get] at hSub
          exact hSub)
    fun J247 hJ247 => ?_
  have h3byte := bv32_u8_mask_eq b0 0xF0 0xE0
  by_cases h3m : (b0 &&& 0xF0) == 0xE0
  · have heq3 : (b0.toBitVec.setWidth 32 &&& (0xF0 : BitVec 32)) = (0xE0 : BitVec 32) :=
      h3byte.mpr h3m
    by_cases hi2 : i.toNat + 2 < bs.length
    · have hult2 : (i + 2#64).ult blen = true := by
        unfold BitVec.ult; rw [hblen, BitVec.toNat_add,
          show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_true hi2
      have hi1N : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hi2N : (i + 2#64).toNat = i.toNat + 2 := by
        rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      clear hJ247
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
        refine lk_string_byte_at_from_bytes (i := i + 1#64) (by omega) hlt64 hmB ?_
        generalize hb1g : bs[(i + 1#64).toNat]'(by omega) = b1
        have hb1Eq : bs[i.toNat + 1]'(by omega) = b1 := by simpa [hi1N] using hb1g
        apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
        refine lk_string_byte_at_from_bytes (i := i + 2#64) (by omega) hlt64 hmB ?_
        generalize hb2g : bs[(i + 2#64).toNat]'(by omega) = b2
        have hb2Eq : bs[i.toNat + 2]'hi2 = b2 := by simpa [hi2N] using hb2g
        have hd1 : bs.drop (i.toNat + 1) = b1 :: b2 :: bs.drop (i.toNat + 3) := by
          rw [List.drop_eq_getElem_cons (by omega : i.toNat + 1 < bs.length), hb1Eq,
            List.drop_eq_getElem_cons hi2, hb2Eq]
        have hb1c := bv32_u8_mask_eq b1 0xC0 0x80
        have hb2c := bv32_u8_mask_eq b2 0xC0 0x80
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group Putf (fun _ p m' hp => by
            sym => fsteps_nogrp; ftactic => exact hp) fun Jc3 hJc3 => ?_
          by_cases h12c : ((b1 &&& 0xC0) == 0x80) && ((b2 &&& 0xC0) == 0x80)
          · have ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp h12c
            have heq1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
              hb1c.mpr h1c
            have heq2c : (b2.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
              hb2c.mpr h2c
            let c3 := (((b0 &&& 0x0F).toNat) <<< 12) ||| (((b1 &&& 0x3F).toNat) <<< 6) |||
              (b2 &&& 0x3F).toNat
            have hc3Lt : c3 < 2 ^ 20 := by
              have h0' : (b0 &&& 0x0F).toNat < 256 := (b0 &&& 0x0F).toBitVec.isLt
              have h1' : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
              have h2' : (b2 &&& 0x3F).toNat < 256 := (b2 &&& 0x3F).toBitVec.isLt
              exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega)
                (by rw [Nat.shiftLeft_eq]; omega)) (by omega)
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_group Putf (fun _ p m' hp => by
                sym => fsteps_nogrp; ftactic => exact hp) fun Jc3b hJc3b => ?_
              have hc3Eq := bv64_utf8_3 b0 b1 b2
              by_cases hok3 : 0x800 ≤ c3 ∧ (c3 < 0xD800 ∨ 0xDFFF < c3)
              · have hgeT : (0x800#64 : BitVec 64).ule (BitVec.ofNat 64 c3) = true := by
                  rw [show (0x800#64 : BitVec 64) = BitVec.ofNat 64 0x800 from rfl,
                    bv64_ule_ofNat (by decide) (by omega), decide_eq_true hok3.1]
                have hltT0 : (BitVec.ofNat 64 c3).ult 0x800#64 = false := by
                  rw [show (0x800#64 : BitVec 64) = BitVec.ofNat 64 0x800 from rfl,
                    bv64_ult_ofNat (by omega) (by decide), decide_eq_false (by omega)]
                rw [← hc3Eq] at hgeT hltT0
                rcases hok3.2 with hlo | hhi
                · have hltD : (BitVec.ofNat 64 c3).ult 0xD800#64 = true := by
                    rw [show (0xD800#64 : BitVec 64) = BitVec.ofNat 64 0xD800 from rfl,
                      bv64_ult_ofNat (by omega) (by decide), decide_eq_true hlo]
                  rw [← hc3Eq] at hltD
                  sym => fsteps_nogrp; ftactic =>
                    refine hOk _ 3#64 (by simp) (by simp; omega) ?_
                    rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1,
                      ite_eq_right h2m, ite_eq_left h3m]
                    dsimp only; rw [h1c, h2c]
                    have hcond3 : (((true && true) && decide (0x800 ≤ c3)) &&
                        (decide (c3 < 0xD800) || decide (0xDFFF < c3))) = true := by
                      simp only [hok3.1, hlo, decide_true, Bool.true_or, Bool.and_self]
                    rw [hcond3]; simp only [↓reduceIte, List.map_cons]
                    exact congrArg (· :: _) hc3Eq.symm
                · have hltD : (BitVec.ofNat 64 c3).ult 0xD800#64 = false := by
                    rw [show (0xD800#64 : BitVec 64) = BitVec.ofNat 64 0xD800 from rfl,
                      bv64_ult_ofNat (by omega) (by decide), decide_eq_false (by omega)]
                  have hgtD : (0xDFFF#64 : BitVec 64).ult (BitVec.ofNat 64 c3) = true := by
                    rw [show (0xDFFF#64 : BitVec 64) = BitVec.ofNat 64 0xDFFF from rfl,
                      bv64_ult_ofNat (by decide) (by omega), decide_eq_true hhi]
                  rw [← hc3Eq] at hltD hgtD
                  sym => fsteps_nogrp; ftactic =>
                    refine hOk _ 3#64 (by simp) (by simp; omega) ?_
                    rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1,
                      ite_eq_right h2m, ite_eq_left h3m]
                    dsimp only; rw [h1c, h2c]
                    have hcond3 : (((true && true) && decide (0x800 ≤ c3)) &&
                        (decide (c3 < 0xD800) || decide (0xDFFF < c3))) = true := by
                      simp only [hok3.1, hhi, decide_true, Bool.or_true, Bool.and_self]
                    rw [hcond3]; simp only [↓reduceIte, List.map_cons]
                    exact congrArg (· :: _) hc3Eq.symm
              · have hFb3 : Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := hFb (by
                  rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m,
                    ite_eq_left h3m]
                  have hf : (decide (0x800 ≤ c3) &&
                      (decide (c3 < 0xD800) || decide (0xDFFF < c3))) = false := by
                    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                      decide_eq_false_iff_not]
                    by_cases ha : 0x800 ≤ c3
                    · right; exact ⟨fun h => hok3 ⟨ha, Or.inl h⟩, fun h => hok3 ⟨ha, Or.inr h⟩⟩
                    · left; exact ha
                  dsimp only; rw [h1c, h2c]
                  have hf2 : (((true && true) && decide (0x800 ≤ c3)) &&
                      (decide (c3 < 0xD800) || decide (0xDFFF < c3))) = false := by
                    simpa [Bool.and_assoc] using hf
                  rw [hf2]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ← hd1])
                by_cases ha : 0x800 ≤ c3
                · have hgeT : (0x800#64 : BitVec 64).ule (BitVec.ofNat 64 c3) = true := by
                    rw [show (0x800#64 : BitVec 64) = BitVec.ofNat 64 0x800 from rfl,
                      bv64_ule_ofNat (by decide) (by omega), decide_eq_true ha]
                  have hltD : (BitVec.ofNat 64 c3).ult 0xD800#64 = false := by
                    rw [show (0xD800#64 : BitVec 64) = BitVec.ofNat 64 0xD800 from rfl,
                      bv64_ult_ofNat (by omega) (by decide),
                      decide_eq_false fun h => hok3 ⟨ha, Or.inl h⟩]
                  have hgtD : (0xDFFF#64 : BitVec 64).ult (BitVec.ofNat 64 c3) = false := by
                    rw [show (0xDFFF#64 : BitVec 64) = BitVec.ofNat 64 0xDFFF from rfl,
                      bv64_ult_ofNat (by decide) (by omega),
                      decide_eq_false fun h => hok3 ⟨ha, Or.inr h⟩]
                  rw [← hc3Eq] at hgeT hltD hgtD
                  sym => fsteps_nogrp; ftactic => exact hFb3
                · have hgeF : (0x800#64 : BitVec 64).ule (BitVec.ofNat 64 c3) = false := by
                    rw [show (0x800#64 : BitVec 64) = BitVec.ofNat 64 0x800 from rfl,
                      bv64_ule_ofNat (by decide) (by omega), decide_eq_false ha]
                  have hltT0 : (BitVec.ofNat 64 c3).ult 0x800#64 = true := by
                    rw [show (0x800#64 : BitVec 64) = BitVec.ofNat 64 0x800 from rfl,
                      bv64_ult_ofNat (by omega) (by decide), decide_eq_true (by omega)]
                  rw [← hc3Eq] at hgeF hltT0
                  sym => fsteps_nogrp; ftactic => exact hFb3
          · have hFb3 : Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := hFb (by
              rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_right h2m,
                ite_eq_left h3m]
              have hf : (((b1 &&& 0xC0) == 0x80) && ((b2 &&& 0xC0) == 0x80)) = false :=
                Bool.eq_false_iff.mpr h12c
              dsimp only
              rw [show ((b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 && _ && _) = false by
                rw [hf]; rfl]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ← hd1])
            by_cases h1c : (b1 &&& 0xC0) == 0x80
            · have heq1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) = (0x80 : BitVec 32) :=
                hb1c.mpr h1c
              have hne2c : (b2.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) ≠ (0x80 : BitVec 32) :=
                fun h => h12c (by rw [h1c, hb2c.mp h]; rfl)
              sym => fsteps_nogrp; ftactic => exact hFb3
            · have hne1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) ≠ (0x80 : BitVec 32) :=
                fun h => h1c (hb1c.mp h)
              sym => fsteps_nogrp; ftactic => exact hFb3
    · have hult2 : (i + 2#64).ult blen = false := by
        unfold BitVec.ult; rw [hblen, BitVec.toNat_add,
          show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false hi2
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, Or.inr (by simp; omega)⟩
  · have hne3 : (b0.toBitVec.setWidth 32 &&& (0xF0 : BitVec 32)) ≠ (0xE0 : BitVec 32) :=
      fun h => h3m (h3byte.mp h)
    sym => fsteps_nogrp; ftactic => exact ⟨rfl, Or.inl h3m⟩

/-- Sub-theorem 1: UTF-8 decode loop (`while (i < blen)`) filling `array64 raw` with
`(lkUtf8CodePoints bs).map (BitVec.ofNat 64)`. -/
private theorem lk_str_lit_utf8_loop_wp {Γ : Env}
    (hByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    {rt lit_expr lit s sz blen raw : BitVec 64}
    {bs : List UInt8} {ws0 : List (BitVec 64)} {R : Mem 64 → Prop}
    {J7 : Cont [Ty.bits 64]} {J17 : Cont [Ty.bits 64, Ty.bits 64]}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hblen : blen.toNat = bs.length) (hblenMax : bs.length ≤ 0x01000000)
    (hwsLen : ws0.length = bs.length)
    (hBytes : ∀ (ws : List (BitVec 64)) (m' : Mem 64), (array64 raw ws ⋆ R) m' →
      ∃ Rb, (bytes (s + 32#64) bs ⋆ Rb) m')
    (hm : (array64 raw ws0 ⋆ R) m)
    (hJ17 : ∀ (ws : List (BitVec 64)) (m' : Mem 64),
      ws.length = bs.length →
      ws.take (lkUtf8CodePoints bs).length = (lkUtf8CodePoints bs).map (BitVec.ofNat 64) →
      (array64 raw ws ⋆ R) m' →
      J17 (raw, BitVec.ofNat 64 (lkUtf8CodePoints bs).length, ()) m') :
    wp Γ Q X (strLitUtf8LoopExpr rt lit_expr lit s sz blen raw J7 J17) m := by
  dsimp only [strLitUtf8LoopExpr, SFL, STL, SLetBool, SLet32, SLet64, SCall0, SCall32, SCall64,
    SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1, SGrpB0_2,
    lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun st => (st.1, st.2.1, ()))
    (fun st => bs.length - st.2.1.toNat)
    (fun st =>
      st.2.1.toNat ≤ bs.length ∧ st.1.toNat ≤ st.2.1.toNat ∧ st.2.2.length = bs.length ∧
      (lkUtf8CodePoints bs).map (BitVec.ofNat 64) =
        st.2.2.take st.1.toNat ++ (lkUtf8CodePoints (bs.drop st.2.1.toNat)).map (BitVec.ofNat 64))
    (fun st => array64 raw st.2.2) R
    (fun _L hL => hL (0#64, 0#64, ws0) m
      ⟨Nat.zero_le _, Nat.le_refl _, hwsLen, by simp⟩ hm)
    fun _L ⟨ncp, i, ws⟩ m1 ⟨hiLe, hncpLe, hwsL, hAcc⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hiLe hncpLe hwsL hAcc hm1 ⊢
  by_cases hilt : i.toNat < bs.length
  · have hult : i.ult blen = true := by unfold BitVec.ult; rw [hblen]; exact decide_eq_true hilt
    have hlt64 : bs.length < 2 ^ 64 := by omega
    obtain ⟨Rb, hmB⟩ := hBytes ws m1 hm1
    have hiDrop : bs.drop i.toNat = (bs[i.toNat]'hilt) :: bs.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hilt
    have hStepDone : ∀ (cp adv : BitVec 64),
        adv.toNat ≥ 1 → i.toNat + adv.toNat ≤ bs.length →
        (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
          cp :: (lkUtf8CodePoints (bs.drop (i.toNat + adv.toNat))).map (BitVec.ofNat 64) →
        wp Γ Q X
          (Expr.let_ (Op.mk (.add i64) (Arg.var i, Arg.var adv, ())) fun p1 =>
           Expr.let_ (Op.mk (.mul i64) (Arg.var ncp, Arg.imm 8, ())) fun p2 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var raw, Arg.var p2.fst, ())) fun p3 =>
           Expr.store (t := i64) (Arg.var cp) (Arg.var p3.fst)
             (Expr.let_ (Op.mk (.add i64) (Arg.var ncp, Arg.imm 1, ())) fun p4 =>
              Expr.jump _L (Arg.var p4.fst, Arg.var p1.fst, ()))) m1 := by
      intro cp adv hadv1 hadvLe hcpEq
      have hncpLt : ncp.toNat < ws.length := by omega
      have hfit8 : 8 * ws.length < 2 ^ 64 := by omega
      obtain ⟨old, hmSp, hUpd⟩ := array64_write_idx (v := cp) hncpLt hfit8 hm1
      clear hm1
      sym => fsteps_nogrp; ftactic =>
        rename_i m2 hm2
        have hm2' := hUpd m2 (by fperm hm2)
        have hiN : (i + adv).toNat = i.toNat + adv.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hncpN : (ncp + (1 : BitVec 64)).toNat = ncp.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ih (ncp + (1 : BitVec 64), i + adv, ws.set ncp.toNat cp) m2
          (by dsimp only; rw [hiN]; omega)
          ⟨by dsimp only; rw [hiN]; omega, by dsimp only; rw [hncpN, hiN]; omega,
            by simp [hwsL], ?_⟩
          hm2'
        dsimp only; rw [hncpN, hiN]; rw [hcpEq] at hAcc
        have htk : (ws.set ncp.toNat cp).take (ncp.toNat + 1) = ws.take ncp.toNat ++ [cp] := by
          rw [list_set_eq_take_cons_drop ws ncp.toNat cp hncpLt, List.take_append]
          have hlenT : (ws.take ncp.toNat).length = ncp.toNat := List.length_take_of_le (by omega)
          rw [hlenT, show ncp.toNat + 1 - ncp.toNat = 1 by omega,
            List.take_of_length_le (by rw [hlenT]; omega)]
          rfl
        rw [htk, List.append_assoc, List.singleton_append]; exact hAcc
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
      refine lk_string_byte_at_from_bytes hilt hlt64 hmB ?_
      generalize hb0 : bs[i.toNat]'hilt = b0
      rw [hb0] at hiDrop
      let Putf (p : Tup Val [i64, i64]) (m' : Mem 64) : Prop :=
        m' = m1 ∧ p.2.1.toNat ≥ 1 ∧ i.toNat + p.2.1.toNat ≤ bs.length ∧
        (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
          p.1 :: (lkUtf8CodePoints (bs.drop (i.toNat + p.2.1.toNat))).map (BitVec.ofNat 64)
      have hOk : ∀ (cp adv : BitVec 64), adv.toNat ≥ 1 → i.toNat + adv.toNat ≤ bs.length →
          (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
            cp :: (lkUtf8CodePoints (bs.drop (i.toNat + adv.toNat))).map (BitVec.ofNat 64) →
          Putf (cp, adv, ()) m1 := fun _ _ ha1 haLe hcp => ⟨rfl, ha1, haLe, hcp⟩
      have hFb : (lkUtf8CodePoints (bs.drop i.toNat)).map (BitVec.ofNat 64) =
          BitVec.ofNat 64 b0.toNat ::
          (lkUtf8CodePoints (bs.drop (i.toNat + 1))).map (BitVec.ofNat 64) →
          Putf ((b0.toBitVec.setWidth 32).setWidth 64, 1#64, ()) m1 := fun hEq =>
        hOk _ 1#64 (by simp) (by simp; omega) (by rw [bv64_u8_zext]; exact hEq)
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group Putf
          (fun _ ⟨cp, adv, ⟨⟩⟩ m' ⟨hmEq, ha1, haLe, hcpEq⟩ => by
            subst hmEq; exact hStepDone cp adv ha1 haLe hcpEq)
          fun J85 hJ85 => ?_
        have hb0_1 := bv32_u8_mask_eq b0 0x80 0x00
        by_cases h1 : (b0 &&& 0x80) == 0
        · have heq0 : (b0.toBitVec.setWidth 32 &&& (0x80 : BitVec 32)) = (0 : BitVec 32) :=
            hb0_1.mpr h1
          sym => fsteps_nogrp; ftactic =>
            refine hFb ?_
            rw [hiDrop, lkUtf8CodePoints_cons, ite_eq_left h1, List.map_cons]
        · have hne0 : (b0.toBitVec.setWidth 32 &&& (0x80 : BitVec 32)) ≠ (0 : BitVec 32) :=
            fun h => h1 (hb0_1.mp h)
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group Putf (fun _ p m' hp => by
              sym => fsteps_nogrp; ftactic => exact hp) fun J137 hJ137 => ?_
            refine wp_join_group (fun _ m' => m' = m1 ∧
                (¬ ((b0 &&& 0xE0) == 0xC0) = true ∨ bs.drop (i.toNat + 1) = []))
              (fun J187 () m' ⟨hmEq, hbr⟩ => by
                subst hmEq
                rcases hbr with h2n | hnil
                · have hSub := lk_str_lit_utf8_34_wp (Q := Q) (X := X) (rt := rt)
                    (lit_expr := lit_expr) (lit := lit) (sz := sz) (raw := raw) (ncp := ncp)
                    (J7 := J7) (J17 := J17) (J72 := _L) (J85 := J85) (J137 := J137) (J187 := J187)
                    hByte hblen hblenMax hilt hiDrop hmB h1 h2n
                    (fun cp adv ha1 haLe hcp => hJ137 (cp, adv, ()) m' ⟨rfl, ha1, haLe, hcp⟩)
                  dsimp only [strLitUtf8_34Expr, strLitUtf8LoopExpr, SFL, STL, SLetBool, SLet32,
                    SLet64, SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
                    SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body,
                    Blocks.get] at hSub
                  exact hSub
                · by_cases h2m : (b0 &&& 0xE0) == 0xC0
                  · have heq2 : (b0.toBitVec.setWidth 32 &&& (0xE0 : BitVec 32)) =
                        (0xC0 : BitVec 32) := (bv32_u8_mask_eq b0 0xE0 0xC0).mpr h2m
                    have h3n : (b0.toBitVec.setWidth 32 &&& (0xF0 : BitVec 32)) ≠
                        (0xE0 : BitVec 32) := by
                      intro hc; have h1' := congrArg (· &&& (0xE0 : BitVec 32)) hc
                      rw [BitVec.and_assoc,
                        show ((0xF0 : BitVec 32) &&& (0xE0 : BitVec 32)) = (0xE0 : BitVec 32) by
                          decide, heq2] at h1'
                      exact absurd h1' (by decide)
                    have h4n : (b0.toBitVec.setWidth 32 &&& (0xF8 : BitVec 32)) ≠
                        (0xF0 : BitVec 32) := by
                      intro hc; have h1' := congrArg (· &&& (0xE0 : BitVec 32)) hc
                      rw [BitVec.and_assoc,
                        show ((0xF8 : BitVec 32) &&& (0xE0 : BitVec 32)) = (0xE0 : BitVec 32) by
                          decide, heq2] at h1'
                      exact absurd h1' (by decide)
                    refine wp_join_group Putf (fun _ p m' hp => by
                      sym => fsteps_nogrp; ftactic => exact hp) fun J197 hJ197 => ?_
                    refine wp_fwd_join_s fun J247 hJ247 => ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group Putf (fun _ p m' hp => by
                        sym => fsteps_nogrp; ftactic => exact hp) fun J257 hJ257 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine hFb ?_
                        rw [hiDrop, hnil, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_left h2m]
                        simp [lkUtf8CodePoints]
                  · have hSub := lk_str_lit_utf8_34_wp (Q := Q) (X := X) (rt := rt)
                      (lit_expr := lit_expr) (lit := lit) (sz := sz) (raw := raw) (ncp := ncp)
                      (J7 := J7) (J17 := J17) (J72 := _L) (J85 := J85) (J137 := J137) (J187 := J187)
                      hByte hblen hblenMax hilt hiDrop hmB h1 h2m
                      (fun cp adv ha1 haLe hcp => hJ137 (cp, adv, ()) m' ⟨rfl, ha1, haLe, hcp⟩)
                    dsimp only [strLitUtf8_34Expr, strLitUtf8LoopExpr, SFL, STL, SLetBool, SLet32,
                      SLet64, SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
                      SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body,
                      Blocks.get] at hSub
                    exact hSub)
              fun J187 hJ187 => ?_
            have h2byte := bv32_u8_mask_eq b0 0xE0 0xC0
            by_cases h2m : (b0 &&& 0xE0) == 0xC0
            · have heq2 : (b0.toBitVec.setWidth 32 &&& (0xE0 : BitVec 32)) = (0xC0 : BitVec 32) :=
                h2byte.mpr h2m
              by_cases hi1 : i.toNat + 1 < bs.length
              · have hult1 : (i + 1#64).ult blen = true := by
                  unfold BitVec.ult; rw [hblen, BitVec.toNat_add,
                    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
                  exact decide_eq_true hi1
                have hi1N : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                clear hJ187
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hByte; dsimp only [vals, Arg.val]
                  refine lk_string_byte_at_from_bytes (i := i + 1#64) (by omega) hlt64 hmB ?_
                  generalize hb1g : bs[(i + 1#64).toNat]'(by omega) = b1
                  have hb1Eq : bs[i.toNat + 1]'hi1 = b1 := by simpa [hi1N] using hb1g
                  have hd1 : bs.drop (i.toNat + 1) = b1 :: bs.drop (i.toNat + 2) := by
                    rw [List.drop_eq_getElem_cons hi1, hb1Eq]
                  have hb1c := bv32_u8_mask_eq b1 0xC0 0x80
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group Putf (fun _ p m' hp => by
                      sym => fsteps_nogrp; ftactic => exact hp) fun Jc2 hJc2 => ?_
                    by_cases h1c : (b1 &&& 0xC0) == 0x80
                    · have heq1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) =
                          (0x80 : BitVec 32) := hb1c.mpr h1c
                      let c2 := (((b0 &&& 0x1F).toNat) <<< 6) ||| (b1 &&& 0x3F).toNat
                      have hc2Lt : c2 < 2 ^ 14 := by
                        have h0' : (b0 &&& 0x1F).toNat < 256 := (b0 &&& 0x1F).toBitVec.isLt
                        have h1' : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toBitVec.isLt
                        exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group Putf (fun _ p m' hp => by
                          sym => fsteps_nogrp; ftactic => exact hp) fun Jc2b hJc2b => ?_
                        have hbv2 := bv64_utf8_2 b0 b1
                        by_cases hge2 : 0x80 ≤ c2
                        · have hule2 : (0x80#64 : BitVec 64).ule (BitVec.ofNat 64 c2) = true := by
                            rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl,
                              bv64_ule_ofNat (by decide) (by omega), decide_eq_true hge2]
                          have hult2 : (BitVec.ofNat 64 c2).ult 0x80#64 = false := by
                            rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl,
                              bv64_ult_ofNat (by omega) (by decide), decide_eq_false (by omega)]
                          rw [← hbv2] at hule2 hult2
                          sym => fsteps_nogrp; ftactic =>
                            refine hOk _ 2#64 (by simp) (by simp; omega) ?_
                            rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1,
                              ite_eq_left h2m]
                            dsimp only; rw [h1c, decide_eq_true hge2]
                            simp only [Bool.and_self, ↓reduceIte, List.map_cons]
                            exact congrArg (· :: _) hbv2.symm
                        · have hule2 : (0x80#64 : BitVec 64).ule (BitVec.ofNat 64 c2) = false := by
                            rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl,
                              bv64_ule_ofNat (by decide) (by omega), decide_eq_false hge2]
                          have hult2 : (BitVec.ofNat 64 c2).ult 0x80#64 = true := by
                            rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl,
                              bv64_ult_ofNat (by omega) (by decide), decide_eq_true (by omega)]
                          rw [← hbv2] at hule2 hult2
                          sym => fsteps_nogrp; ftactic =>
                            refine hFb ?_
                            rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1,
                              ite_eq_left h2m]
                            dsimp only; rw [h1c, decide_eq_false hge2]
                            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                              List.map_cons, ← hd1]
                    · have hne1c : (b1.toBitVec.setWidth 32 &&& (0xC0 : BitVec 32)) ≠
                          (0x80 : BitVec 32) := fun h => h1c (hb1c.mp h)
                      sym => fsteps_nogrp; ftactic =>
                        refine hFb ?_
                        rw [hiDrop, hd1, lkUtf8CodePoints_cons, ite_eq_right h1, ite_eq_left h2m]
                        dsimp only; rw [Bool.eq_false_iff.mpr h1c]
                        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                          List.map_cons, ← hd1]
              · have hult1 : (i + 1#64).ult blen = false := by
                  unfold BitVec.ult; rw [hblen, BitVec.toNat_add,
                    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
                  exact decide_eq_false hi1
                sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, Or.inr (List.drop_eq_nil_of_le (by omega))⟩
            · have hne2 : (b0.toBitVec.setWidth 32 &&& (0xE0 : BitVec 32)) ≠ (0xC0 : BitVec 32) :=
                fun h => h2m (h2byte.mp h)
              sym => fsteps_nogrp; ftactic => exact ⟨rfl, Or.inl h2m⟩
  · have hult : i.ult blen = false := by unfold BitVec.ult; rw [hblen]; exact decide_eq_false hilt
    have hdropNil : bs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropNil, lkUtf8CodePoints, List.map_nil, List.append_nil] at hAcc
    have hncpEq : ncp.toNat = (lkUtf8CodePoints bs).length := by
      have hlen := congrArg List.length hAcc
      rw [List.length_map, List.length_take_of_le (by omega)] at hlen; exact hlen.symm
    have hncpBv : ncp = BitVec.ofNat 64 (lkUtf8CodePoints bs).length := by
      apply BitVec.eq_of_toNat_eq
      rw [hncpEq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (lkUtf8CodePoints_len_le bs) (by omega))]
    sym => fsteps_nogrp; ftactic =>
      rw [hncpBv]
      exact hJ17 ws m1 hwsL (by rw [← hncpEq]; exact hAcc.symm) hm1

private theorem lkUtf8CodePoints_pos_of_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
    0 < (lkUtf8CodePoints bs).length := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b0 rest =>
    rw [lkUtf8CodePoints_cons]
    split
    · simp
    · split
      · cases rest with
        | nil => simp
        | cons b1 r1 => dsimp only; split <;> simp
      · split
        · cases rest with
          | nil => simp
          | cons b1 r1 =>
            cases r1 with
            | nil => simp
            | cons b2 r2 => dsimp only; split <;> simp
        · split
          · cases rest with
            | nil => simp
            | cons b1 r1 =>
              cases r1 with
              | nil => simp
              | cons b2 r2 =>
                cases r2 with
                | nil => simp
                | cons b3 r3 => dsimp only; split <;> simp
          · simp

private theorem lkBox_small_liveNat {H : LkHeapMap} {n : Nat} (hle : n ≤ lkMaxSmallNat) :
    LiveNatIn H (lkBox (BitVec.ofNat 64 n)) n := by
  refine Or.inl (Or.inl ⟨hle, ?_⟩); unfold lkBox; rfl

private theorem isTaggedScalar_lkBox (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  have h0 : ((n <<< (1 : Nat)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
    have : (n.toNat * 2 ^ 1) % 2 ^ 64 % 2 = (n.toNat * 2) % 2 := by omega
    omega
  rw [BitVec.and_or_distrib_right, h0]
  decide

/-- Sub-theorem 2: backward list-fold loop (`while (k > 0 && oom == 0)`) plus post-loop cleanup
(`Env/WhnfLit.lean:511-544`), preserving `LkFreshRcOk` and freeing `cps`. -/
private theorem lk_str_lit_fold_loop_wp {Γ : Env}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    {rt lit_expr lit s sz blen cps ncp l0s char_c nil_c acc0 cons_c cons_char ofnat_c : BitVec 64}
    {bs : List UInt8} {ws : List (BitVec 64)} {capRaw : Nat}
    {H0 H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
    {J7 : Cont [Ty.bits 64]} {J17 : Cont [Ty.bits 64, Ty.bits 64]}
    {J40 : Cont [Ty.bits 64]} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hblen : bs.length ≤ 0x01000000) (hwsLen : ws.length = bs.length)
    (hcapGe : 8 * bs.length ≤ capRaw) (hcapPos : 0 < capRaw) (hcapFit : cps.toNat + capRaw < 2 ^ 64)
    (hcps0 : cps ≠ 0#64) (hextNone : ext cps = none) (hExtFr : LkExtFramed ext F)
    (hmpz0 : LkHeapMpzBounded H0) (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o)
    (hncpEq : ncp.toNat = (lkUtf8CodePoints bs).length) (hncpPos : 0 < ncp.toNat)
    (hwsTake : ws.take ncp.toNat = (lkUtf8CodePoints bs).map (BitVec.ofNat 64))
    (hFr : LkFreshRcOk H0 H [acc0, ofnat_c, cons_char])
    (hacc0 : LiveExprIn H acc0
      (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") [])))
    (hcons : LiveExprIn H cons_char
      (.app (.const (lkStrName2 "List" "cons") [.zero]) (.const (lkStrName1 "Char") [])))
    (hofnat : LiveExprIn H ofnat_c (.const (lkStrName2 "Char" "ofNat") []))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
      array64 cps ws ⋆ region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
      F) m)
    (hRet0 : ∀ H' m', LkFreshRcOk H0 H' [] →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (0#64, ()) m')
    (hJ40 : ∀ acc H' m', LkFreshRcOk H0 H' [acc] →
      LiveExprIn H' acc
        ((lkUtf8CodePoints bs).foldr
          (fun cp a => .app (.app (.app (.const (lkStrName2 "List" "cons") [.zero])
            (.const (lkStrName1 "Char") []))
            (.app (.const (lkStrName2 "Char" "ofNat") []) (.lit (.natVal cp)))) a)
          (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → J40 (acc, ()) m') :
    wp Γ Q X (strLitFoldLoopExpr rt lit_expr lit s sz blen cps ncp
      l0s char_c nil_c acc0 cons_c cons_char ofnat_c J7 J17 J40) m := by
  let charC := LkExpr.const (lkStrName1 "Char") []
  let nilC := LkExpr.app (.const (lkStrName2 "List" "nil") [.zero]) charC
  let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero]) charC
  let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
  let foldStep : Nat → LkExpr → LkExpr :=
    fun cp a => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) a
  let Fbuf : Mem 64 → Prop :=
    array64 cps ws ⋆ region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆ F
  have hncpLe : ncp.toNat ≤ bs.length := hncpEq ▸ lkUtf8CodePoints_len_le bs
  have hExtFr1 : LkExtFramed (AllocMap.insert ext cps capRaw) Fbuf :=
    lkExtFramed_insert (P := array64 cps ws ⋆
        region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length))
      (fun _ h => sep_mem_of_left h (fun _ => mem_dom_of_array64_pos (by omega))) hExtFr
  have hFreeCps : ∀ (H' : LkHeapMap) (m' : Mem 64),
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m' →
      ∀ (Q0 : Post []) (X0 : XPost),
      (∀ m2, (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m2 → Q0 () m2) →
      c0MheapFreeSpec (rt, cps, ()) m' Q0 X0 := by
    intro H' m' hm' Q0 X0 hQ0
    have hreg : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
        region cps capRaw ⋆ F) m' := by
      have hR1 := sep_mono (P' := region cps (8 * bs.length))
        (fun _ ha => by rw [← hwsLen]; exact array64_to_region (by rw [hwsLen]; omega) ha)
        (by fperm hm' : (array64 cps ws ⋆
          (region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
           LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ F)) m')
      have hMrg : ((region cps (8 * bs.length) ⋆
          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length)) ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ F)) m' := by
        fperm hR1
      rw [region_merge_eq (a := cps) (n1 := 8 * bs.length) (n2 := capRaw - 8 * bs.length)
        (n := capRaw) (by omega) (by omega)] at hMrg; fperm hMrg
    have herase : (AllocMap.insert ext cps capRaw).erase cps = ext := by
      funext q; by_cases hqp : q = cps
      · subst hqp; simp [AllocMap.erase, hextNone]
      · simp [AllocMap.erase, AllocMap.insert, hqp]
    exact lkTwoZoneExt_free_buf hcps0 hcapPos (AllocMap.insert_self ext cps capRaw)
      (herase.symm ▸ hExtFr) hreg (fun m2 hm2 => hQ0 m2 (herase ▸ hm2))
  dsimp only [strLitFoldLoopExpr, strLitAfterUtf8Expr, SFL, STL, SLetBool, SLet32, SLet64,
    SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1,
    SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  refine wp_while_record (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × LkHeapMap)
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => st.2.1.toNat)
    (fun st =>
      st.2.1.toNat ≤ ncp.toNat ∧ LkFreshRcOk H0 st.2.2.2 [st.1, ofnat_c, cons_char] ∧
      (st.2.2.1 = 0#32 →
        LiveExprIn st.2.2.2 cons_char consC ∧ LiveExprIn st.2.2.2 ofnat_c ofNatC ∧
        LiveExprIn st.2.2.2 st.1
          (((lkUtf8CodePoints bs).drop st.2.1.toNat).foldr foldStep nilC) ∧
        (st.2.1.toNat < ncp.toNat →
          (∃ q, LkFreshHasChild H0 st.2.2.2 q ofnat_c) ∧
          (∃ q, LkFreshHasChild H0 st.2.2.2 q cons_char))))
    (fun st => LkTwoZoneExtInv rt st.2.2.2 LkPersistMap.empty (AllocMap.insert ext cps capRaw))
    Fbuf
    (fun _L hL => hL (acc0, ncp, 0#32, H) m
      ⟨Nat.le_refl _, hFr, fun _ =>
        ⟨hcons, hofnat, by dsimp only; rw [hncpEq, List.drop_length]; exact hacc0,
          fun h => by dsimp only at h; omega⟩⟩ (by dsimp only [Fbuf]; fperm hm))
    fun _L ⟨acc, k, oom, Hc⟩ m1 ⟨hkLe, hFrc, hOkC⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hkLe hFrc hOkC hm1 ⊢
  refine wp_join_group (fun _ ml => ml = m1 ∧ ¬ (0 < k.toNat ∧ oom = 0#32))
    (fun _ _ ml ⟨hmEq, hneg⟩ => by
      subst hmEq
      by_cases hoom0 : oom = 0#32
      · subst hoom0
        have hk0 : k.toNat = 0 := by
          have hnot : ¬ (0 < k.toNat) := fun h => hneg ⟨h, rfl⟩
          omega
        obtain ⟨_, _, haccLive, hPar⟩ := hOkC rfl
        obtain ⟨⟨qOf, hParOf⟩, ⟨qCo, hParCo⟩⟩ := hPar (by change k.toNat < ncp.toNat; omega)
        have hFrc1 : LkFreshRcOk H0 Hc (ofnat_c :: [acc, cons_char]) :=
          lkFreshRcOk_perm hFrc fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_shared_step hFrc1 (Or.inr ⟨qOf, hParOf⟩) hExtFr1 hm1
          fun _ H1 m2 hle1 hFr1 hm2 => ?_
        have hFr1p : LkFreshRcOk H0 H1 (cons_char :: [acc]) :=
          lkFreshRcOk_perm hFr1 fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_shared_step hFr1p
          (Or.inr ⟨qCo, lkFreshHasChild_mono hle1 hParCo⟩) hExtFr1 hm2
          fun _ H2 m3 hle2 hFr2 hm3 => ?_
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine hFreeCps H2 m3 hm3 _ _ fun m4 hm4 => ?_
        sym => fsteps_nogrp; ftactic =>
          rw [hk0, List.drop_zero] at haccLive
          exact hJ40 acc H2 m4 hFr2 (liveExprIn_mono (hle1.trans hle2) haccLive) hm4
      · have hFrc1 : LkFreshRcOk H0 Hc (ofnat_c :: [acc, cons_char]) :=
          lkFreshRcOk_perm hFrc fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_step hFrc1 hExtFr1 hm1 fun _ H1 m2 hFr1 hm2 => ?_
        have hFr1p : LkFreshRcOk H0 H1 (cons_char :: [acc]) :=
          lkFreshRcOk_perm hFr1 fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_step hFr1p hExtFr1 hm2 fun _ H2 m3 hFr2 hm3 => ?_
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine hFreeCps H2 m3 hm3 _ _ fun m4 hm4 => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun _ ml => ∃ H3, LkFreshRcOk H0 H3 [] ∧
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ F) ml)
            (fun _ _ ml ⟨H3, hFr3, hm3'⟩ => by
              sym => fsteps_nogrp; ftactic => exact hRet0 H3 ml hFr3 hm3')
            fun Jret hJret => ?_
          by_cases hacc0' : acc = 0#64
          · subst hacc0'
            sym => fsteps_nogrp; ftactic =>
              exact ⟨H2, lkFreshRcOk_drop_scalar (Or.inl rfl) hFr2, hm4⟩
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              exact lkTwoZoneExt_fresh_dec_step hFr2 hExtFr hm4 fun _ H3 m5 hFr3 hm5 =>
                hJret () m5 ⟨H3, hFr3, hm5⟩)
    fun Jexit hJexit => ?_
  by_cases hcont : 0 < k.toNat ∧ oom = 0#32
  · rcases hcont with ⟨hkPos, rfl⟩
    obtain ⟨hconsC, hofnatC, haccLive, _⟩ := hOkC rfl
    have hgt0 : (0#64 : BitVec 64).ult k = true := by
      unfold BitVec.ult; exact decide_eq_true hkPos
    have hkSubN : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hk1LtWs : (k - 1#64).toNat < ws.length := by omega
    have hk1LtCp : k.toNat - 1 < (lkUtf8CodePoints bs).length := by omega
    have hload : loadVal m1 i64 (cps + (k - 1#64) * 8#64) = some (ws[(k - 1#64).toNat]'hk1LtWs) :=
      array64_read_idx hk1LtWs (by omega)
        (by fperm hm1 : (array64 cps ws ⋆
          (LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
           region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆ F)) m1)
    let cp := (lkUtf8CodePoints bs)[k.toNat - 1]'hk1LtCp
    have hwsVal : ws[(k - 1#64).toNat]'hk1LtWs = BitVec.ofNat 64 cp := by
      have h1 : (ws.take ncp.toNat)[k.toNat - 1]'(by
          rw [List.length_take_of_le (by omega)]; omega) =
          ws[k.toNat - 1]'(by omega) := List.getElem_take
      have h2 := congrArg (fun l => l[k.toNat - 1]?) hwsTake
      rw [List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; omega),
        List.getElem?_map, List.getElem?_eq_getElem hk1LtCp, h1] at h2
      injection h2 with h2'; simpa [hkSubN, cp] using h2'
    have hcpBound : cp ≤ 0x10FFFF := lkUtf8CodePoints_bound bs cp (List.getElem_mem hk1LtCp)
    have hcpSmall : cp ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
    have hdropStep : (lkUtf8CodePoints bs).drop (k.toNat - 1) =
        cp :: (lkUtf8CodePoints bs).drop k.toNat := by
      rw [List.drop_eq_getElem_cons hk1LtCp, show k.toNat - 1 + 1 = k.toNat by omega]
    sym => fsteps_nogrp; ftactic =>
      refine ⟨ws[(k - 1#64).toNat]'hk1LtWs, hload, ?_⟩
      apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
      apply wp_call_of_spec; apply hLitNat; dsimp only [vals, Arg.val]
      rw [hwsVal]
      have hFrBox : LkFreshRcOk H0 Hc (lkBox (BitVec.ofNat 64 cp) :: [acc, ofnat_c, cons_char]) :=
        lkFreshRcOk_add_scalar (Or.inr (isTaggedScalar_lkBox _)) hFrc
      refine lkFresh_litMkNat_step hExtFr1 hFrBox (lkBox_small_liveNat hcpSmall) hm1
        fun nlit H1 m2 hres1 => ?_; dsimp only
      let Pbody (p : Tup Val [i64, i32]) (ml : Mem 64) : Prop :=
        ∃ Hx, LkFreshRcOk H0 Hx [p.1, ofnat_c, cons_char] ∧
          (LkTwoZoneExtInv rt Hx LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) ml ∧
          (p.2.1 = 0#32 →
            LiveExprIn Hx cons_char consC ∧ LiveExprIn Hx ofnat_c ofNatC ∧
            LiveExprIn Hx p.1 (((lkUtf8CodePoints bs).drop (k.toNat - 1)).foldr foldStep nilC) ∧
            (∃ q, LkFreshHasChild H0 Hx q ofnat_c) ∧ (∃ q, LkFreshHasChild H0 Hx q cons_char))
      have hPoom : ∀ acc' H' m', LkFreshRcOk H0 H' [acc', ofnat_c, cons_char] →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m' →
          Pbody (acc', 1#32, ()) m' := fun acc' H' m' hF' hm' =>
        ⟨H', hF', hm', fun h => by dsimp only at h; exact absurd h (by decide)⟩
      refine wp_join_group (fun p m3 => ∃ H2,
          ((p.1 = 0#64 ∧ LkFreshRcOk H0 H2 [acc, ofnat_c, cons_char] ∧
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m3) ∨
           (p.1 ≠ 0#64 ∧ Hc ⊆_heap H2 ∧ LkFreshRcOk H0 H2 [p.1, acc, ofnat_c, cons_char] ∧
            LiveExprIn H2 p.1 (.lit (.natVal cp)) ∧
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty
              (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m3)))
        (fun _ ⟨ne, ⟨⟩⟩ m3 ⟨H2, hneCase⟩ => by
          refine wp_join_group Pbody
            (fun _ ⟨acc', oom', ⟨⟩⟩ ml ⟨Hx, hFx, hmx, hOkx⟩ => by
              exact ih (acc', k - 1#64, oom', Hx) ml (by dsimp only; omega)
                ⟨by dsimp only; omega, hFx, fun ho => by
                  dsimp only at ho ⊢; obtain ⟨hc, hof, ha, hpo, hpc⟩ := hOkx ho
                  exact ⟨hc, hof, hkSubN ▸ ha, fun _ => ⟨hpo, hpc⟩⟩⟩ hmx)
            fun Jb0 hJb0 => ?_
          rcases hneCase with ⟨rfl, hFr2, hm3⟩ | ⟨hne0, hle2, hFr2, hneLive, hm3⟩
          · sym => fsteps_nogrp; ftactic => exact hPoom acc H2 m3 hFr2 hm3
          · have hcons2 := liveExprIn_mono hle2 hconsC
            have hofnat2 := liveExprIn_mono hle2 hofnatC
            have hacc2 := liveExprIn_mono hle2 haccLive
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              have hFr2p : LkFreshRcOk H0 H2 (ofnat_c :: [ne, acc, cons_char]) :=
                lkFreshRcOk_perm hFr2 fun q => by simp only [List.count_cons]; omega
              refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr2p hm3
                fun m4 hFr3 hm4 => ?_
              have hle3 : H2 ⊆_heap LkHeapMap.incAtN H2 ofnat_c 1 :=
                lkHeapLe_of_incAtN H2 ofnat_c 1
              have hFr3p : LkFreshRcOk H0 (LkHeapMap.incAtN H2 ofnat_c 1)
                  (ofnat_c :: ne :: [acc, ofnat_c, cons_char]) :=
                lkFreshRcOk_perm hFr3 fun q => by simp only [List.count_cons]; omega
              apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
              refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr3p) hFr3p
                (liveExprIn_mono hle3 hofnat2) (liveExprIn_mono hle3 hneLive) hm4
                fun ch H4 m5 hres4 => ?_; dsimp only
              refine wp_join_group Pbody (fun _ p ml hp => by exact hJb0 p ml hp) fun Jb1 hJb1 => ?_
              rcases hres4 with ⟨rfl, hFr4, hm5⟩ | ⟨hch0, hle4, hFr4, hchLive, hChOfnat, _, hm5⟩
              · sym => fsteps_nogrp; ftactic => exact hPoom acc H4 m5 hFr4 hm5
              · have hle24 := hle3.trans hle4
                have hcons4 := liveExprIn_mono hle24 hcons2
                have hofnat4 := liveExprIn_mono hle24 hofnat2
                have hacc4 := liveExprIn_mono hle24 hacc2
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  have hFr4p : LkFreshRcOk H0 H4 (cons_char :: [ch, acc, ofnat_c]) :=
                    lkFreshRcOk_perm hFr4 fun q => by simp only [List.count_cons]; omega
                  refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr4p hm5
                    fun m6 hFr5 hm6 => ?_
                  have hle5 : H4 ⊆_heap LkHeapMap.incAtN H4 cons_char 1 :=
                    lkHeapLe_of_incAtN H4 cons_char 1
                  have hFr5p : LkFreshRcOk H0 (LkHeapMap.incAtN H4 cons_char 1)
                      (cons_char :: ch :: [acc, ofnat_c, cons_char]) :=
                    lkFreshRcOk_perm hFr5 fun q => by simp only [List.count_cons]; omega
                  apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                  refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr5p) hFr5p
                    (liveExprIn_mono hle5 hcons4) (liveExprIn_mono hle5 hchLive) hm6
                    fun cc H6 m7 hres6 => ?_; dsimp only
                  refine wp_join_group Pbody (fun _ p ml hp => by exact hJb1 p ml hp)
                    fun Jb2 hJb2 => ?_
                  rcases hres6 with ⟨rfl, hFr6, hm7⟩ | ⟨hcc0, hle6, hFr6, hccLive, hChCons, _, hm7⟩
                  · sym => fsteps_nogrp; ftactic => exact hPoom acc H6 m7 hFr6 hm7
                  · have hle46 := hle5.trans hle6
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                      refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr6) hFr6
                        hccLive (liveExprIn_mono hle46 hacc4) hm7 fun acc' H7 m8 hres7 => ?_
                      dsimp only
                      refine wp_join_group (fun p ml => Pbody (acc', p.1, ()) ml)
                        (fun _ ⟨oom', ⟨⟩⟩ ml hp => by exact hJb2 (acc', oom', ()) ml hp)
                        fun Jb3 hJb3 => ?_
                      rcases hres7 with ⟨rfl, hFr7, hm8⟩ |
                          ⟨hacc'0, hle7, hFr7, hacc'Live, _, _, hm8⟩
                      · sym => fsteps_nogrp; ftactic =>
                          exact hPoom 0#64 H7 m8 (lkFreshRcOk_add_scalar (Or.inl rfl) hFr7) hm8
                      · have hle47 := hle46.trans hle7
                        sym => fsteps_nogrp; ftactic =>
                          exact ⟨H7, hFr7, hm8, fun _ =>
                            ⟨liveExprIn_mono hle47 hcons4, liveExprIn_mono hle47 hofnat4,
                              by rw [hdropStep, List.foldr_cons]; exact hacc'Live,
                              ⟨ch, lkFreshHasChild_mono hle47 hChOfnat⟩,
                              ⟨cc, lkFreshHasChild_mono hle7 hChCons⟩⟩⟩)
        fun Jne hJne => ?_
      rcases hres1 with ⟨rfl, hFr1, hm2⟩ | ⟨hnlit0, hle1, hFr1, hlit1, hm2⟩
      · sym => fsteps_nogrp; ftactic => exact ⟨H1, Or.inl ⟨rfl, hFr1, hm2⟩⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkLit; dsimp only [vals, Arg.val]
          refine lkFresh_exprMkLit_step hExtFr1
            (lkFreshRcOk_to_mpzBounded hmpz0 hFr1) hFr1 hlit1 hm2
            fun ne H2 m3 hres2 => ?_; dsimp only
          rcases hres2 with ⟨rfl, hFr2, hm3⟩ | ⟨hne0, hle2, hFr2, hne2, hm3⟩
          · exact hJne (0#64, ()) m3 ⟨H2, Or.inl ⟨rfl, hFr2, hm3⟩⟩
          · exact hJne (ne, ()) m3 ⟨H2, Or.inr ⟨hne0, hle1.trans hle2, hFr2, hne2, hm3⟩⟩
  · by_cases hkPos : 0 < k.toNat
    · have hgt0 : (0#64 : BitVec 64).ult k = true := by
        unfold BitVec.ult; exact decide_eq_true hkPos
      have hoomNe : oom ≠ 0#32 := fun h => hcont ⟨hkPos, h⟩
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, hcont⟩
    · have hgt0 : (0#64 : BitVec 64).ult k = false := by
        unfold BitVec.ult; exact decide_eq_false hkPos
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, hcont⟩

/-- Sub-theorem 3: post-UTF-8 block (`block J17_0(cps, ncp)`, `Env/WhnfLit.lean:460-557`),
building `String.ofList [Char.ofNat cp_0, ...]` over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
private theorem lk_str_lit_after_utf8_wp {Γ : Env}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec) (hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsExtSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hC1 : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec)
    (hC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec)
    {rt lit_expr lit s sz blen cps ncp : BitVec 64}
    {bs : List UInt8} {H0 : LkHeapMap} {ext ext1 : AllocMap} {F F1 : Mem 64 → Prop}
    {J7 : Cont [Ty.bits 64]} {J17 : Cont [Ty.bits 64, Ty.bits 64]}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hExtFr : LkExtFramed ext F) (hmpz0 : LkHeapMpzBounded H0)
    (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o)
    (hcpsCase :
      (bs = [] ∧ cps = 0#64 ∧ ncp = 0#64 ∧ ext1 = ext ∧ F1 = F) ∨
      (∃ capRaw ws, bs ≠ [] ∧ bs.length ≤ 0x01000000 ∧ ws.length = bs.length ∧
        8 * bs.length ≤ capRaw ∧ 0 < capRaw ∧ cps.toNat + capRaw < 2 ^ 64 ∧
        cps ≠ 0#64 ∧ ext cps = none ∧ ncp.toNat = (lkUtf8CodePoints bs).length ∧
        ws.take ncp.toNat = (lkUtf8CodePoints bs).map (BitVec.ofNat 64) ∧
        ext1 = AllocMap.insert ext cps capRaw ∧
        F1 = (array64 cps ws ⋆
          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆ F)))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆ F1) m)
    (hQ : ∀ r H' m', LkFreshRcOk H0 H' (if r = 0#64 then [] else [r]) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkStrLitToCtorPure bs)) → Q (r, ()) m') :
    wp Γ Q X (strLitAfterUtf8Expr rt lit_expr lit s sz blen cps ncp J7 J17) m := by
  have hExtFr1 : LkExtFramed ext1 F1 := by
    rcases hcpsCase with ⟨_, _, _, rfl, rfl⟩ |
        ⟨capRaw, ws, hne, _, hwsL, _, _, _, _, _, _, _, rfl, rfl⟩
    · exact hExtFr
    · have hpos : 0 < ws.length := by
        rw [hwsL]; cases bs with | nil => exact absurd rfl hne | cons _ _ => simp
      exact lkExtFramed_insert (P := array64 cps ws ⋆
          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length))
        (fun _ h => sep_mem_of_left h (fun _ => mem_dom_of_array64_pos hpos)) hExtFr
  have hFreeCpsOpt : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkFreshRcOk H0 H' [] →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ F1) m' →
      wp Γ Q X
        (Expr.group (sig := [[]]) (fun _ => .cons (fun _ => Expr.ret (Arg.imm 0, ())) .nil)
          fun g => Expr.let_ (Op.mk (.ne i64) (Arg.var cps, Arg.imm 0, ())) fun b =>
            Expr.jnz (Arg.var b.fst)
              (Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (Arg.var rt, Arg.var cps, ())
                fun _ => Expr.jump g.fst ())
              (Expr.jump g.fst ())) m' := by
    intro H' m' hFr' hm'
    refine wp_join_group (fun _ ml => (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) ml)
      (fun _ _ ml hml => by
        sym => fsteps_nogrp; ftactic =>
          exact hQ 0#64 H' ml (by simpa using hFr') hml (fun h => absurd rfl h))
      fun Jret hJret => ?_
    rcases hcpsCase with ⟨_, rfl, _, rfl, rfl⟩ |
        ⟨capRaw, ws, _, hblen, hwsL, hcapGe, hcapPos, hcapFit, hcps0, hextNone, _, _, rfl, rfl⟩
    · sym => fsteps_nogrp; ftactic => exact hm'
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        have hreg : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
            region cps capRaw ⋆ F) m' := by
          have hR1 := sep_mono (P' := region cps (8 * bs.length))
            (fun _ ha => by rw [← hwsL]; exact array64_to_region (by rw [hwsL]; omega) ha)
            (by fperm hm' : (array64 cps ws ⋆
              (region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
               LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ F)) m')
          have hMrg : ((region cps (8 * bs.length) ⋆
              region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length)) ⋆
              (LkTwoZoneExtInv rt H' LkPersistMap.empty
                (AllocMap.insert ext cps capRaw) ⋆ F)) m' := by
            fperm hR1
          rw [region_merge_eq (a := cps) (n1 := 8 * bs.length) (n2 := capRaw - 8 * bs.length)
            (n := capRaw) (by omega) (by omega)] at hMrg; fperm hMrg
        have herase : (AllocMap.insert ext cps capRaw).erase cps = ext := by
          funext q; by_cases hqp : q = cps
          · subst hqp; simp [AllocMap.erase, hextNone]
          · simp [AllocMap.erase, AllocMap.insert, hqp]
        exact lkTwoZoneExt_free_buf hcps0 hcapPos (AllocMap.insert_self ext cps capRaw)
          (herase.symm ▸ hExtFr) hreg (fun m2 hm2 => hJret () m2 (herase ▸ hm2))
  have hFr0 := lkFreshRcOk_init hm
  let charC := LkExpr.const (lkStrName1 "Char") []
  let nilC := LkExpr.app (.const (lkStrName2 "List" "nil") [.zero]) charC
  let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero]) charC
  let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
  let foldStep : Nat → LkExpr → LkExpr :=
    fun cp a => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) a
  have hCharEq : LkExpr.const (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x0000000072616843#64)) [] = charC := by
    show LkExpr.const (.str .anonymous (lkAsciiPackedBytes 4 0x0000000072616843#64)) [] = _
    rw [lkAsciiPacked_char]; rfl
  have hListNilEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x000000007473694C#64))
      (lkAsciiPackedBytes (3#64).toNat 0x00000000006C696E#64)) [.zero] =
      .const (lkStrName2 "List" "nil") [.zero] := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 _))
      (lkAsciiPackedBytes 3 _)) _ = _
    rw [lkAsciiPacked_list, lkAsciiPacked_nil]; rfl
  have hListConsEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x000000007473694C#64))
      (lkAsciiPackedBytes (4#64).toNat 0x00000000736E6F63#64)) [.zero] =
      .const (lkStrName2 "List" "cons") [.zero] := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 _))
      (lkAsciiPackedBytes 4 _)) _ = _
    rw [lkAsciiPacked_list, lkAsciiPacked_cons]; rfl
  have hOfNatEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x0000000072616843#64))
      (lkAsciiPackedBytes (5#64).toNat 0x00000074614E666F#64)) [] = ofNatC := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 _))
      (lkAsciiPackedBytes 5 _)) _ = _
    rw [lkAsciiPacked_char, lkAsciiPacked_ofNat]; rfl
  have hOfListEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (6#64).toNat 0x0000676E69727453#64))
      (lkAsciiPackedBytes (6#64).toNat 0x00007473694C666F#64)) [] =
      .const (lkStrName2 "String" "ofList") [] := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 6 _))
      (lkAsciiPackedBytes 6 _)) _ = _
    rw [lkAsciiPacked_string, lkAsciiPacked_ofList]; rfl
  have hDb0 : ∀ u ∈ ([LkLevel.zero] : List LkLevel), u.DepthBounded := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu
    simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]
  dsimp only [strLitAfterUtf8Expr, SFL, STL, SLetBool, SLet32, SLet64, SCall0, SCall32, SCall64,
    SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1, SGrpB0_2,
    lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  apply wp_call_of_spec; apply hLZero; dsimp only [vals, Arg.val, lkLevelZeroSpec]
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val]
  have hFr0' : LkFreshRcOk H0 H0 (1#64 :: 1#64 :: []) :=
    lkFreshRcOk_add_scalar (Or.inr (by decide)) (lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr0)
  refine lkFresh_listCons_step (P := fun H u p => LkLevel.Realizes H LkPersistMap.empty u p)
    (fun hle h => liveLevelIn_mono hle h) hExtFr1 hFr0' (x := .zero) (xs := []) rfl rfl hm
    fun l0s H1 m1 hres1 => ?_; dsimp only
  rcases hres1 with ⟨rfl, hFr1, hm1⟩ | ⟨hl0s0, hle1, hFr1, hl0sLive, hm1⟩
  · sym => fsteps_nogrp; ftactic => exact hFreeCpsOpt H1 m1 hFr1 hm1
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
      apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val]
      have hFr1' : LkFreshRcOk H0 H1 (1#64 :: [l0s]) :=
        lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr1
      refine lkFresh_mkConstStr1_step (us := []) (by decide) hExtFr1 hcs0 hFr1' rfl
        (fun _ h => nomatch h) hm1 fun char_c H2 m2 hres2 => ?_; dsimp only
      rcases hres2 with ⟨rfl, hFr2, hm2⟩ | ⟨hchar0, hle2, hFr2, hcharLive, hm2⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkTwoZoneExt_fresh_dec_step hFr2 hExtFr1 hm2 fun _ H3 m3 hFr3 hm3 =>
            hFreeCpsOpt H3 m3 hFr3 hm3
      · have hcharLive' : LiveExprIn H2 char_c charC := hCharEq ▸ hcharLive
        have hl0s2 := lkListRealizes_mono hle2.to_lkHeapMono
          (fun _ _ h => liveLevelIn_mono hle2 h) hl0sLive
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          have hFr2p : LkFreshRcOk H0 H2 (l0s :: [char_c]) :=
            lkFreshRcOk_perm hFr2 fun q => by simp only [List.count_cons]; omega
          refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr2p hm2 fun m3 hFr3 hm3 => ?_
          have hle3 : H2 ⊆_heap LkHeapMap.incAtN H2 l0s 1 := lkHeapLe_of_incAtN H2 l0s 1
          apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
          have hl0s3 := lkListRealizes_mono hle3.to_lkHeapMono
            (fun _ _ h => liveLevelIn_mono hle3 h) hl0s2
          refine lkFresh_mkConstStr2_step (us := [.zero]) (by decide) (by decide) hExtFr1 hcs0
            hFr3 hl0s3 hDb0 hm3 fun nil_c H4 m4 hres4 => ?_; dsimp only
          rcases hres4 with ⟨rfl, hFr4, hm4⟩ | ⟨hnil0, hle4, hFr4, hnilLive, hChL0s, hm4⟩
          · sym => fsteps_nogrp; ftactic =>
              have hFr4p : LkFreshRcOk H0 H4 (char_c :: [l0s]) :=
                lkFreshRcOk_perm hFr4 fun q => by simp only [List.count_cons]; omega
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkTwoZoneExt_fresh_dec_step hFr4p hExtFr1 hm4 fun _ H5 m5 hFr5 hm5 => ?_
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              exact lkTwoZoneExt_fresh_dec_step hFr5 hExtFr1 hm5 fun _ H6 m6 hFr6 hm6 =>
                hFreeCpsOpt H6 m6 hFr6 hm6
          · have hnilLive' : LiveExprIn H4 nil_c (.const (lkStrName2 "List" "nil") [.zero]) :=
              hListNilEq ▸ hnilLive
            have hle24 := hle3.trans hle4
            have hchar4 := liveExprIn_mono hle24 hcharLive'
            have hl0s4 := lkListRealizes_mono hle4.to_lkHeapMono
              (fun _ _ h => liveLevelIn_mono hle4 h) hl0s3
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              have hFr4p : LkFreshRcOk H0 H4 (char_c :: [nil_c, l0s]) :=
                lkFreshRcOk_perm hFr4 fun q => by simp only [List.count_cons]; omega
              refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr4p hm4 fun m5 hFr5 hm5 => ?_
              have hle5 : H4 ⊆_heap LkHeapMap.incAtN H4 char_c 1 := lkHeapLe_of_incAtN H4 char_c 1
              have hFr5p : LkFreshRcOk H0 (LkHeapMap.incAtN H4 char_c 1)
                  (nil_c :: char_c :: [char_c, l0s]) :=
                lkFreshRcOk_perm hFr5 fun q => by simp only [List.count_cons]; omega
              apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
              refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr5p) hFr5p
                (liveExprIn_mono hle5 hnilLive') (liveExprIn_mono hle5 hchar4) hm5
                fun acc0 H6 m6 hres6 => ?_; dsimp only
              rcases hres6 with ⟨rfl, hFr6, hm6⟩ | ⟨hacc00, hle6, hFr6, hacc0Live, _, hChChar, hm6⟩
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine lkTwoZoneExt_fresh_dec_step hFr6 hExtFr1 hm6 fun _ H7 m7 hFr7 hm7 => ?_
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  exact lkTwoZoneExt_fresh_dec_step hFr7 hExtFr1 hm7 fun _ H8 m8 hFr8 hm8 =>
                    hFreeCpsOpt H8 m8 hFr8 hm8
              · have hle46 := hle5.trans hle6
                have hchar6 := liveExprIn_mono hle46 hchar4
                have hl0s6 := lkListRealizes_mono hle46.to_lkHeapMono
                  (fun _ _ h => liveLevelIn_mono hle46 h) hl0s4
                have hChL0s6 := lkFreshHasChild_mono hle46 hChL0s
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun p ml => ∃ Hx, LkFreshRcOk H0 Hx [p.1] ∧
                      LiveExprIn Hx p.1 ((lkUtf8CodePoints bs).foldr foldStep nilC) ∧
                      (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext ⋆ F) ml)
                    (fun _ ⟨accF, ⟨⟩⟩ ml ⟨Hx, hFrx, haccF, hml⟩ => by
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
                        apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
                        have hFrx' : LkFreshRcOk H0 Hx (1#64 :: [accF]) :=
                          lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrx
                        refine lkFresh_mkConstStr2_step (us := []) (by decide) (by decide) hExtFr
                          hcs0 hFrx' rfl (fun _ h => nomatch h) hml fun oflist Hy my hresY => ?_
                        dsimp only
                        rcases hresY with ⟨rfl, hFry, hmy⟩ | ⟨hofl0, hley, hFry, hoflLive, _, hmy⟩
                        · sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            exact lkTwoZoneExt_fresh_dec_step hFry hExtFr hmy
                              fun _ Hz mz hFrz hmz =>
                              hQ 0#64 Hz mz (by simpa using hFrz) hmz (fun h => absurd rfl h)
                        · have hoflLive' : LiveExprIn Hy oflist
                              (.const (lkStrName2 "String" "ofList") []) := hOfListEq ▸ hoflLive
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                            refine lkFresh_exprMkApp_step hExtFr (lkFreshRcOk_to_csSzWf hcs0 hFry)
                              hFry hoflLive' (liveExprIn_mono hley haccF) hmy
                              fun res Hz mz hresZ => ?_; dsimp only
                            rcases hresZ with ⟨rfl, hFrz, hmz⟩ | ⟨hr0, _, hFrz, hresLive, _, _, hmz⟩
                            · exact hQ 0#64 Hz mz (by simpa using hFrz) hmz (fun h => absurd rfl h)
                            · exact hQ res Hz mz (by rw [ite_eq_right hr0]; exact hFrz) hmz
                                (fun _ => hresLive))
                    fun J40 hJ40 => ?_
                  rcases hcpsCase with ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                      ⟨capRaw, ws, hne, hblen, hwsL, hcapGe, hcapPos, hcapFit, hcps0, hextNone,
                       hncpEq, hwsTake, rfl, rfl⟩
                  · have hgt0 : (0#64 : BitVec 64).ult 0#64 = false := rfl
                    sym => fsteps_nogrp; ftactic =>
                      have hFr6p : LkFreshRcOk H0 H6 (char_c :: [acc0, l0s]) :=
                        lkFreshRcOk_perm hFr6 fun q => by simp only [List.count_cons]; omega
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkTwoZoneExt_fresh_dec_shared_step hFr6p (Or.inr ⟨acc0, hChChar⟩)
                        hExtFr hm6 fun _ H7 m7 hle7 hFr7 hm7 => ?_
                      have hFr7p : LkFreshRcOk H0 H7 (l0s :: [acc0]) :=
                        lkFreshRcOk_perm hFr7 fun q => by simp only [List.count_cons]; omega
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkTwoZoneExt_fresh_dec_shared_step hFr7p
                        (Or.inr ⟨nil_c, lkFreshHasChild_mono hle7 hChL0s6⟩) hExtFr hm7
                        fun _ H8 m8 hle8 hFr8 hm8 => ?_
                      refine wp_join_group (fun _ ml => ml = m8)
                        (fun _ _ ml hmEq => by
                          subst hmEq
                          exact hJ40 (acc0, ()) ml
                            ⟨H8, hFr8,
                              by simp only [lkUtf8CodePoints, List.foldr_nil]
                                 exact liveExprIn_mono (hle7.trans hle8) hacc0Live,
                              hm8⟩)
                        fun Jfree hJfree => ?_
                      sym => fsteps_nogrp; ftactic => exact rfl
                  · have hncpPos : 0 < ncp.toNat := hncpEq ▸ lkUtf8CodePoints_pos_of_ne_nil hne
                    have hgt0 : (0#64 : BitVec 64).ult ncp = true := by
                      unfold BitVec.ult; exact decide_eq_true hncpPos
                    have hFreeCps1 : ∀ (Hx : LkHeapMap) (mx : Mem 64),
                        LkFreshRcOk H0 Hx [] →
                        (LkTwoZoneExtInv rt Hx LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
                          array64 cps ws ⋆
                          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                          F) mx →
                        c0MheapFreeSpec (rt, cps, ()) mx
                          (fun _ mz => Q (0#64, ()) mz) X := by
                      intro Hx mx hFrx hmx
                      have hreg : (LkTwoZoneExtInv rt Hx LkPersistMap.empty
                          (AllocMap.insert ext cps capRaw) ⋆ region cps capRaw ⋆ F) mx := by
                        have hR1 := sep_mono (P' := region cps (8 * bs.length))
                          (fun _ ha => by
                            rw [← hwsL]; exact array64_to_region (by rw [hwsL]; omega) ha)
                          (by fperm hmx : (array64 cps ws ⋆
                            (region (cps + BitVec.ofNat 64 (8 * bs.length))
                              (capRaw - 8 * bs.length) ⋆
                             LkTwoZoneExtInv rt Hx LkPersistMap.empty
                               (AllocMap.insert ext cps capRaw) ⋆ F)) mx)
                        have hMrg : ((region cps (8 * bs.length) ⋆
                            region (cps + BitVec.ofNat 64 (8 * bs.length))
                              (capRaw - 8 * bs.length)) ⋆
                            (LkTwoZoneExtInv rt Hx LkPersistMap.empty
                              (AllocMap.insert ext cps capRaw) ⋆ F)) mx := by fperm hR1
                        rw [region_merge_eq (a := cps) (n1 := 8 * bs.length)
                          (n2 := capRaw - 8 * bs.length) (n := capRaw)
                          (by omega) (by omega)] at hMrg
                        fperm hMrg
                      have herase : (AllocMap.insert ext cps capRaw).erase cps = ext := by
                        funext q; by_cases hqp : q = cps
                        · subst hqp; simp [AllocMap.erase, hextNone]
                        · simp [AllocMap.erase, AllocMap.insert, hqp]
                      exact lkTwoZoneExt_free_buf hcps0 hcapPos
                        (AllocMap.insert_self ext cps capRaw)
                        (herase.symm ▸ hExtFr) hreg fun mz hmz =>
                          hQ 0#64 Hx mz (by simpa using hFrx) (herase ▸ hmz) (fun h => absurd rfl h)
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
                      have hFr6p : LkFreshRcOk H0 H6 (l0s :: [acc0, char_c]) :=
                        lkFreshRcOk_perm hFr6 fun q => by simp only [List.count_cons]; omega
                      refine lkFresh_mkConstStr2_step (us := [.zero]) (by decide) (by decide)
                        hExtFr1 hcs0 hFr6p hl0s6 hDb0 hm6 fun cons_c H7 m7 hres7 => ?_; dsimp only
                      rcases hres7 with ⟨rfl, hFr7, hm7⟩ | ⟨hcons0, hle7, hFr7, hconsLive, _, hm7⟩
                      · sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkTwoZoneExt_fresh_dec_step hFr7 hExtFr1 hm7
                            fun _ H8 m8 hFr8 hm8 => ?_
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkTwoZoneExt_fresh_dec_step hFr8 hExtFr1 hm8
                            fun _ H9 m9 hFr9 hm9 => ?_
                          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                          exact hFreeCps1 H9 m9 hFr9 (by fperm hm9)
                      · have hconsLive' : LiveExprIn H7 cons_c
                            (.const (lkStrName2 "List" "cons") [.zero]) := hListConsEq ▸ hconsLive
                        have hFr7p : LkFreshRcOk H0 H7 (cons_c :: char_c :: [acc0]) :=
                          lkFreshRcOk_perm hFr7 fun q => by simp only [List.count_cons]; omega
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                          refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr7p)
                            hFr7p hconsLive' (liveExprIn_mono hle7 hchar6) hm7
                            fun cons_char H8 m8 hres8 => ?_; dsimp only
                          rcases hres8 with ⟨rfl, hFr8, hm8⟩ |
                              ⟨hcc0, hle8, hFr8, hconsCharLive, _, _, hm8⟩
                          · sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine lkTwoZoneExt_fresh_dec_step hFr8 hExtFr1 hm8
                                fun _ H9 m9 hFr9 hm9 => ?_
                              apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                              exact hFreeCps1 H9 m9 hFr9 (by fperm hm9)
                          · sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hNil
                              dsimp only [vals, Arg.val, lkListNilSpec]
                              apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
                              have hFr8' : LkFreshRcOk H0 H8 (1#64 :: [cons_char, acc0]) :=
                                lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr8
                              refine lkFresh_mkConstStr2_step (us := []) (by decide) (by decide)
                                hExtFr1 hcs0 hFr8' rfl (fun _ h => nomatch h) hm8
                                fun ofnat_c H9 m9 hres9 => ?_; dsimp only
                              rcases hres9 with ⟨rfl, hFr9, hm9⟩ |
                                  ⟨hof0, hle9, hFr9, hofnatLive, _, hm9⟩
                              · sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkTwoZoneExt_fresh_dec_step hFr9 hExtFr1 hm9
                                    fun _ H10 m10 hFr10 hm10 => ?_
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkTwoZoneExt_fresh_dec_step hFr10 hExtFr1 hm10
                                    fun _ H11 m11 hFr11 hm11 => ?_
                                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                                  exact hFreeCps1 H11 m11 hFr11 (by fperm hm11)
                              · have hofnatLive' : LiveExprIn H9 ofnat_c ofNatC :=
                                  hOfNatEq ▸ hofnatLive
                                have hFr9p : LkFreshRcOk H0 H9 [acc0, ofnat_c, cons_char] :=
                                  lkFreshRcOk_perm hFr9 fun q => by
                                    simp only [List.count_cons]; omega
                                sym => fsteps_nogrp; ftactic =>
                                  have hSub := lk_str_lit_fold_loop_wp (Q := Q) (X := X)
                                    (rt := rt) (lit_expr := lit_expr) (lit := lit) (s := s)
                                    (sz := sz) (blen := blen) (cps := cps) (ncp := ncp)
                                    (l0s := l0s) (char_c := char_c) (nil_c := nil_c) (acc0 := acc0)
                                    (cons_c := cons_c) (cons_char := cons_char) (ofnat_c := ofnat_c)
                                    (J7 := J7) (J17 := J17) (J40 := J40)
                                    hBox hInc hDec hFree hLitNat hMkLit hMkApp
                                    hblen hwsL hcapGe hcapPos hcapFit hcps0 hextNone hExtFr hmpz0
                                    hcs0 hncpEq hncpPos hwsTake hFr9p
                                    (liveExprIn_mono ((hle7.trans hle8).trans hle9) hacc0Live)
                                    (liveExprIn_mono hle9 hconsCharLive) hofnatLive' (by fperm hm9)
                                    (fun H' m' hFr' hm' =>
                                      hQ 0#64 H' m' (by simpa using hFr') hm'
                                        (fun h => absurd rfl h))
                                    (fun acc H' m' hFr' hacc' hm' =>
                                      hJ40 (acc, ()) m' ⟨H', hFr', hacc', hm'⟩)
                                  dsimp only [strLitFoldLoopExpr, strLitAfterUtf8Expr, SFL, STL,
                                    SLetBool, SLet32, SLet64, SCall0, SCall32, SCall64, SJnzTL,
                                    SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1, SGrpB0_2,
                                    lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get] at hSub
                                  exact hSub

private theorem lkHeapObjsMem_ext1 {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → ∃ R, (o.atPtr p ⋆ R) m
  | [], _, _, _, hmem, _, _ => nomatch hmem
  | a :: rest, p, o, m, hmem, hp, hm => by
    unfold lkHeapObjsMem at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hp] at hm; exact ⟨_, hm⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 hmem' hp h2
      have hcomb : (o.atPtr p ⋆ (R ⋆ fun mx => mx = m1)) m := by
        have h0 : ((fun mx => mx = m1) ⋆ (o.atPtr p ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
        fperm h0
      exact ⟨_, hcomb⟩

private theorem liveExpr_objTag_from_ext {rt e : BitVec 64} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (he : LiveExprIn H e eE) :
    ∃ (tag : BitVec 8),
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧ isTaggedScalar e = false ∧
        hdr.tag = tag) ∧
      (tag.toNat = 9 → ∃ lit l, LiveLitIn H lit l ∧ eE = .lit l ∧
        ∃ R, (cell64 (e + 8#64) lit ⋆ R) m) := by
  obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  have extractCtor : ∀ {p : BitVec 64} {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
      t < 256 →
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ isTaggedScalar p = false ∧
        hdr.tag = BitVec.ofNat 8 t) ∧
      (∀ (v : BitVec 64) (rest : List (BitVec 64)), objs = v :: rest →
        ∃ R, (cell64 (p + 8#64) v ⋆ R) m) := by
    intro p t objs sc hc ht
    rcases hc with ⟨_, hns, ⟨o, hp, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp hObjs
      obtain ⟨Ro, hRo⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, hp⟩) hp hO
      have hcomb : (o.atPtr p ⋆ (Ro ⋆ Eq mR)) m := by
        have h0 : ((o.atPtr p ⋆ Ro) ⋆ Eq mR) m := sep_iff.mpr ⟨mO, mR, hu, hd, hRo, rfl⟩
        fperm h0
      have hwfP := hwfO p o hp; rw [hpay] at hwfP
      have htgBv : o.hdr.tag = BitVec.ofNat 8 t := by
        apply BitVec.eq_of_toNat_eq; rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
      dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay] at hcomb
      refine ⟨⟨o.hdr, _, by fperm hcomb, hns, htgBv⟩, fun v rest hob => ?_⟩
      subst hob; dsimp only [LkObjPayload.atPtr, array64] at hcomb
      exact ⟨_, by fperm hcomb⟩
    · cases hp
  cases eE with
  | lit l =>
    rcases he with ⟨lit, hc, hl⟩
    obtain ⟨h1, h2⟩ := extractCtor hc (by decide)
    exact ⟨9#8, h1, fun _ => ⟨lit, l, hl, rfl, h2 lit [] rfl⟩⟩
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨0#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨1#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨2#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | sort _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨3#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | const _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨4#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | app _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨5#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨6#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨7#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact ⟨8#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨10#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨11#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩

private theorem liveLit_objTag_from_ext {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hl : LiveLitIn H lit l) :
    ∃ (tag : BitVec 8),
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr lit hdr ⋆ R) m ∧ isTaggedScalar lit = false ∧
        hdr.tag = tag) ∧
      (tag.toNat = 1 → ∃ s bs, LiveStrIn H s bs ∧ l = .strVal bs ∧
        ∃ R, (cell64 (lit + 8#64) s ⋆ R) m) := by
  obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  have extractCtor : ∀ {p : BitVec 64} {t : Nat} {v : BitVec 64},
      LkTwoZoneCtor H LkPersistMap.empty p t [v] [] → t < 256 →
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ isTaggedScalar p = false ∧
        hdr.tag = BitVec.ofNat 8 t) ∧
      ∃ R, (cell64 (p + 8#64) v ⋆ R) m := by
    intro p t v hc ht
    rcases hc with ⟨_, hns, ⟨o, hp, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp hObjs
      obtain ⟨Ro, hRo⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, hp⟩) hp hO
      have hcomb : (o.atPtr p ⋆ (Ro ⋆ Eq mR)) m := by
        have h0 : ((o.atPtr p ⋆ Ro) ⋆ Eq mR) m := sep_iff.mpr ⟨mO, mR, hu, hd, hRo, rfl⟩
        fperm h0
      have htgBv : o.hdr.tag = BitVec.ofNat 8 t := by
        apply BitVec.eq_of_toNat_eq; rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
      dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay] at hcomb
      dsimp only [LkObjPayload.atPtr, array64] at hcomb
      exact ⟨⟨o.hdr, _, by fperm hcomb, hns, htgBv⟩, _, by fperm hcomb⟩
    · cases hp
  cases l with
  | natVal _ =>
    rcases hl with ⟨_, hc, _⟩; obtain ⟨h1, _⟩ := extractCtor hc (by decide)
    exact ⟨0#8, h1, fun h => by cases h⟩
  | strVal bs =>
    rcases hl with ⟨s, hc, hs⟩; obtain ⟨h1, h2⟩ := extractCtor hc (by decide)
    exact ⟨1#8, h1, fun _ => ⟨s, bs, hs, rfl, h2⟩⟩

public section

/-- Real compiled FrameCalc specification for `lk_str_lit_to_ctor(rt, lit_expr)` over
`LkTwoZoneExtInv`, proving exact Lean `4.38.0` UTF-8 decoding + `String.ofList` list construction
and full `LkFreshRcOk` heap/OOM safety (`H ⊆_heap H'` on both success and OOM). -/
@[expose] def lkStrLitToCtorLiveSpec : Spec [i64, i64] [i64] :=
  fun (rt, lit_expr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (eE : LkExpr) (ext : AllocMap) (F : Mem 64 → Prop),
      LkHeapMpzBounded H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveExprIn H lit_expr eE ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkFreshRcOk H H' (if r = 0#64 then [] else [r]) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ bs, eE = .lit (.strVal bs) ∧ LiveExprIn H' r (lkStrLitToCtorPure bs)) →
        Q (r, ()) m'

/-- Real compiled FrameCalc WP soundness theorem for `lk_str_lit_to_ctor.body`
(`Env/WhnfLit.lean:393-557`) against `lkStrLitToCtorLiveSpec`. -/
theorem lk_str_lit_to_ctor_live_wp {Γ : Env}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec) (hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsExtSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hC1 : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec)
    (hC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec) :
    ∀ xs m Q X, lkStrLitToCtorLiveSpec xs m Q X → Func.wp Γ lk_str_lit_to_ctor.body xs m Q X := by
  rintro ⟨rt, lit_expr, ⟨⟩⟩ m Q X ⟨H, eE, ext, F, hmpz, hcs, he, hExtFr, hm, hQ⟩
  unfold Func.wp lk_str_lit_to_ctor lk_str_lit_to_ctor_body
  have hFr0 := lkFreshRcOk_init hm
  obtain ⟨tagE, ⟨hdrE, Re, hmHdrE, hnsE, htagE⟩, hIsLit⟩ := liveExpr_objTag_from_ext hm he
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hnsE])]
  refine ⟨hdrE, Re, hmHdrE, ?_⟩
  by_cases htg9 : tagE = 9#8
  · subst htg9
    have h9 : hdrE.tag.setWidth 32 = 9#32 := by rw [htagE]; rfl
    obtain ⟨lit, l, hl, rfl, Rlit, hmLit⟩ := hIsLit rfl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨lit, Rlit, by simpa using hmLit, ?_⟩
      obtain ⟨tagL, ⟨hdrL, Rl, hmHdrL, hnsL, htagL⟩, hIsStr⟩ := liveLit_objTag_from_ext hm hl
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by simp [hnsL])]
      refine ⟨hdrL, Rl, hmHdrL, ?_⟩
      by_cases htg1 : tagL = 1#8
      · subst htg1
        have h1 : hdrL.tag.setWidth 32 = 1#32 := by rw [htagL]; rfl
        obtain ⟨s, bs, hs, rfl, Rs, hmS⟩ := hIsStr rfl
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨s, Rs, by simpa using hmS, ?_⟩
          obtain ⟨addrsS, _, _, hdomS, hwfOS, hObjsS⟩ := lkTwoZoneExt_objs_mem hm
          obtain ⟨hfitS, Rsz, hmStr⟩ := lkHeapObjsMem_to_stringMemAt hdomS hwfOS hObjsS hs
          apply wp_call_of_spec; apply hStrSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
          refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hmStr, ?_⟩
          refine wp_join_group
            (fun p ml => ml = m ∧ p.1 = BitVec.ofNat 64 bs.length)
            (fun J7 ⟨blen, ⟨⟩⟩ ml ⟨hmEq, hblenEq⟩ => by
              subst hmEq; subst hblenEq
              have hblenN : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine wp_join_group
                (fun p ml =>
                  ∃ ext1 F1,
                    ((bs = [] ∧ p.1 = 0#64 ∧ p.2.1 = 0#64 ∧ ext1 = ext ∧ F1 = F) ∨
                     (∃ capRaw ws, bs ≠ [] ∧ bs.length ≤ 0x01000000 ∧ ws.length = bs.length ∧
                       8 * bs.length ≤ capRaw ∧ 0 < capRaw ∧ p.1.toNat + capRaw < 2 ^ 64 ∧
                       p.1 ≠ 0#64 ∧ ext p.1 = none ∧ p.2.1.toNat = (lkUtf8CodePoints bs).length ∧
                       ws.take p.2.1.toNat = (lkUtf8CodePoints bs).map (BitVec.ofNat 64) ∧
                       ext1 = AllocMap.insert ext p.1 capRaw ∧
                       F1 = (array64 p.1 ws ⋆
                         region (p.1 + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                         F))) ∧
                    (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ F1) ml)
                (fun J17 ⟨cps, ncp, ⟨⟩⟩ ml ⟨ext1, F1, hcpsCase, hml⟩ => by
                  have hSub := lk_str_lit_after_utf8_wp (Q := Q) (X := X) (rt := rt)
                    (lit_expr := lit_expr) (lit := lit) (s := s)
                    (sz := BitVec.ofNat 64 (bs.length + 1)) (blen := BitVec.ofNat 64 bs.length)
                    (cps := cps) (ncp := ncp) (J7 := J7) (J17 := J17)
                    hBox hInc hDec hFree hNil hLZero hCons hLitNat hMkLit hMkApp hC1 hC2
                    hExtFr hmpz hcs hcpsCase hml
                    (fun r H' m' hFr' hm' hr => hQ r H' m' hFr' hm' fun hr0 => ⟨bs, rfl, hr hr0⟩)
                  dsimp only [strLitAfterUtf8Expr, SFL, STL, SLetBool, SLet32, SLet64, SCall0,
                    SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1,
                    SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get] at hSub
                  exact hSub)
                fun J17 hJ17 => ?_
              by_cases hbsNil : bs = []
              · subst hbsNil
                have hgt0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 0) = false := rfl
                sym => fsteps_nogrp; ftactic => exact ⟨ext, F, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hm⟩
              · have hbsPos : 0 < bs.length := by
                  cases bs with | nil => exact absurd rfl hbsNil | cons _ _ => simp
                have hgt0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = true := by
                  unfold BitVec.ult; rw [hblenN]; exact decide_eq_true hbsPos
                by_cases hmax : bs.length ≤ 0x01000000
                · have hgtMax :
                      (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = false := by
                    unfold BitVec.ult
                    rw [hblenN, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
                    exact decide_eq_false (by omega)
                  have hshlN :
                      (BitVec.ofNat 64 bs.length <<< (3 : BitVec 64)).toNat = 8 * bs.length := by
                    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hblenN,
                      show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
                    refine lkTwoZoneExt_malloc_buf hm fun raw m1 hresM => ?_; dsimp only
                    rcases hresM with ⟨rfl, hm1⟩ |
                        ⟨capRaw, hraw0, _, hcapGe0, _, hcap16, _, hcapFit, hextNone, _, hm1⟩
                    · sym => fsteps_nogrp; ftactic =>
                        exact hQ 0#64 H m1 (by simpa using hFr0) hm1 (fun h => absurd rfl h)
                    · have hcapGe : 8 * bs.length ≤ capRaw := hshlN ▸ hcapGe0
                      have hsp : (region raw (8 * bs.length) ⋆
                          (region (raw + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                           LkTwoZoneExtInv rt H LkPersistMap.empty
                             (AllocMap.insert ext raw capRaw) ⋆ F)) m1 := by
                        have h1 := sep_mono
                          (fun _ hr => by
                            rw [← region_merge_eq (a := raw) (n1 := 8 * bs.length)
                              (n2 := capRaw - 8 * bs.length) (n := capRaw)
                              (by omega) (by omega)] at hr; exact hr)
                          (by fperm hm1 : (region raw capRaw ⋆
                            (LkTwoZoneExtInv rt H LkPersistMap.empty
                              (AllocMap.insert ext raw capRaw) ⋆ F)) m1)
                        fperm h1
                      obtain ⟨mArr, mRest, hu1, hd1, hmReg, hmRest⟩ := sep_iff.mp hsp
                      obtain ⟨ws0, hws0L, hmArr⟩ := region_to_array64 bs.length (by omega) hmReg
                      have hmLoop : (array64 raw ws0 ⋆
                          (region (raw + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                           LkTwoZoneExtInv rt H LkPersistMap.empty
                             (AllocMap.insert ext raw capRaw) ⋆ F)) m1 :=
                        sep_iff.mpr ⟨mArr, mRest, hu1, hd1, hmArr, hmRest⟩
                      sym => fsteps_nogrp; ftactic =>
                        have hSub := lk_str_lit_utf8_loop_wp (Q := Q) (X := X) (rt := rt)
                          (lit_expr := lit_expr) (lit := lit) (s := s)
                          (sz := BitVec.ofNat 64 (bs.length + 1))
                          (blen := BitVec.ofNat 64 bs.length) (raw := raw)
                          (J7 := J7) (J17 := J17) hByte hblenN hmax hws0L
                          (fun ws ml hml => by
                            obtain ⟨addrs', _, _, hdom', hwfO', hObjs'⟩ :=
                              lkTwoZoneExt_objs_mem (by fperm hml :
                                (LkTwoZoneExtInv rt H LkPersistMap.empty
                                  (AllocMap.insert ext raw capRaw) ⋆
                                  (array64 raw ws ⋆
                                   region (raw + BitVec.ofNat 64 (8 * bs.length))
                                     (capRaw - 8 * bs.length) ⋆ F)) ml)
                            obtain ⟨_, R', hS'⟩ :=
                              lkHeapObjsMem_to_stringMemAt hdom' hwfO' hObjs' hs
                            exact ⟨_, by fperm hS'⟩)
                          hmLoop
                          (fun ws ml hwsL hTake hml => by
                            have hncpN : (BitVec.ofNat 64 (lkUtf8CodePoints bs).length).toNat =
                                (lkUtf8CodePoints bs).length := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                (Nat.lt_of_le_of_lt (lkUtf8CodePoints_len_le bs) (by omega))]
                            exact hJ17 (raw, BitVec.ofNat 64 (lkUtf8CodePoints bs).length, ()) ml
                              ⟨AllocMap.insert ext raw capRaw,
                               array64 raw ws ⋆
                                 region (raw + BitVec.ofNat 64 (8 * bs.length))
                                   (capRaw - 8 * bs.length) ⋆ F,
                               Or.inr ⟨capRaw, ws, hbsNil, hmax, hwsL, hcapGe, by omega,
                                 hcapFit, hraw0, hextNone, hncpN, hncpN.symm ▸ hTake, rfl, rfl⟩,
                               by fperm hml⟩)
                        dsimp only [strLitUtf8LoopExpr, SFL, STL, SLetBool, SLet32, SLet64,
                          SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
                          SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor,
                          lk_str_lit_to_ctor_body, Blocks.get] at hSub
                        exact hSub
                · have hgtMax :
                      (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = true := by
                    unfold BitVec.ult
                    rw [hblenN, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
                    exact decide_eq_true (by omega)
                  sym => fsteps_nogrp; ftactic =>
                    exact hQ 0#64 H ml (by simpa using hFr0) hm (fun h => absurd rfl h))
            fun J7 hJ7 => ?_
          have hszPos : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (bs.length + 1)) = true := by
            unfold BitVec.ult
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true (by omega)
          have hsub1 : BitVec.ofNat 64 (bs.length + 1) - 1#64 = BitVec.ofNat 64 bs.length := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by
              simp only [BitVec.le_def, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)]
            simp only [BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
          sym => fsteps_nogrp; ftactic => exact ⟨rfl, hsub1⟩
      · have hne1 : hdrL.tag.setWidth 32 ≠ 1#32 := fun h => htg1 (by
          rw [htagL] at h; apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_setWidth, show (1#32 : BitVec 32).toNat = 1 from rfl] at ht
          have hlt := tagL.isLt; rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht)
        sym => fsteps_nogrp; ftactic =>
          exact hQ 0#64 H m (by simpa using hFr0) hm (fun h => absurd rfl h)
  · have hne9 : hdrE.tag.setWidth 32 ≠ 9#32 := fun h => htg9 (by
      rw [htagE] at h; apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, show (9#32 : BitVec 32).toNat = 9 from rfl] at ht
      have hlt := tagE.isLt; rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht)
    sym => fsteps_nogrp; ftactic =>
      exact hQ 0#64 H m (by simpa using hFr0) hm (fun h => absurd rfl h)

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkStrLitToCtorLiveSpec
#assert_std3 lk_str_lit_to_ctor_live_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpStrLit
