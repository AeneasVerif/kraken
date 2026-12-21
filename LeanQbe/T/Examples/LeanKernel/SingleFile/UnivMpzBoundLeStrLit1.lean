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
# Wave-E6 Inclusive-MPZ `lk_str_lit_to_ctor` UTF-8 Loop (`SingleFile/UnivMpzBoundLeStrLit1`)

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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit1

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
    throwError "SingleFile.UnivMpzBoundLeStrLit1 leaked arch imports: {arch.toList}"

/-! ## 1. Pure UTF-8 Step Lemmas, Packed ASCII Constants, & Sub-`Expr` Extractors -/

public section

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

theorem lkUtf8CodePoints_bound :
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

theorem lkUtf8CodePoints_len_le : ∀ (bs : List UInt8),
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

theorem lkAsciiPacked_char :
    lkAsciiPackedBytes 4 0x0000000072616843#64 = "Char".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
theorem lkAsciiPacked_list :
    lkAsciiPackedBytes 4 0x000000007473694C#64 = "List".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
theorem lkAsciiPacked_nil :
    lkAsciiPackedBytes 3 0x00000000006C696E#64 = "nil".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
theorem lkAsciiPacked_cons :
    lkAsciiPackedBytes 4 0x00000000736E6F63#64 = "cons".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
theorem lkAsciiPacked_ofNat :
    lkAsciiPackedBytes 5 0x00000074614E666F#64 = "ofNat".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
theorem lkAsciiPacked_string :
    lkAsciiPackedBytes 6 0x0000676E69727453#64 = "String".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide
theorem lkAsciiPacked_ofList :
    lkAsciiPackedBytes 6 0x00007473694C666F#64 = "ofList".toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]; decide

-- Cast-free structural sub-`Expr` extractors for `lk_str_lit_to_ctor.body`
abbrev SLetBool (b : Bool) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bool]) _ k => k (b, ())
  | e => e
abbrev SLet32 (v : BitVec 32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 32]) _ k => k (v, ())
  | e => e
abbrev SLet64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (v, ())
  | e => e
abbrev SCall0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := []) _ _ k => k ()
  | e => e
abbrev SCall32 (v : BitVec 32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 32]) _ _ k => k (v, ())
  | e => e
abbrev SCall64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 64]) _ _ k => k (v, ())
  | e => e
abbrev SJnzTL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e
abbrev SJnzEL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ f => f
  | e => e
abbrev SGrpE1 (J : Cont [Ty.bits 64]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) _ entry => entry (J, ())
  | e => e
abbrev SGrpE2 (J : Cont [Ty.bits 64, Ty.bits 64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) _ entry => entry (J, ())
  | e => e
abbrev SGrpB0_1 (J : Cont [Ty.bits 64]) (a : BitVec 64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bs _ => match bs (J, ()) with | .cons b .nil => b (a, ())
  | e => e
abbrev SGrpB0_2 (J : Cont [Ty.bits 64, Ty.bits 64]) (a b : BitVec 64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bs _ =>
    match bs (J, ()) with | .cons blk .nil => blk (a, b, ())
  | e => e

abbrev SFL (e : Expr Val Cont [i64]) : Expr Val Cont [i64] := SJnzEL (SLetBool false e)
abbrev STL (e : Expr Val Cont [i64]) : Expr Val Cont [i64] := SJnzTL (SLetBool true e)

/-- Extracted UTF-8 decode loop (`group#72 [[i64, i64]]`, `J72_0(ncp, i)`). -/
abbrev strLitUtf8LoopExpr (rt lit_expr lit s sz blen raw : BitVec 64)
    (J7 : Cont [Ty.bits 64]) (J17 : Cont [Ty.bits 64, Ty.bits 64]) : Expr Val Cont [i64] :=
  let e0 := lk_str_lit_to_ctor.body Val Cont (rt, lit_expr, ())
  let e1 := SFL (SCall32 9#32 e0)
  let e2 := SFL (SCall32 1#32 (SCall64 lit e1))
  let e3 := SCall64 sz (SCall64 s e2)
  let e4 := SGrpB0_1 J7 blen e3
  let e5 := STL (SGrpE2 J17 e4)
  let e6 := SFL e5
  SFL (SCall64 raw (SLet64 0#64 e6))

abbrev SGrpE0 (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ entry => entry (J, ())
  | e => e

abbrev SGrpB0_0 (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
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
abbrev strLitAfterUtf8Expr (rt lit_expr lit s sz blen cps ncp : BitVec 64)
    (J7 : Cont [Ty.bits 64]) (J17 : Cont [Ty.bits 64, Ty.bits 64]) : Expr Val Cont [i64] :=
  let e0 := lk_str_lit_to_ctor.body Val Cont (rt, lit_expr, ())
  let e1 := SFL (SCall32 9#32 e0)
  let e2 := SFL (SCall32 1#32 (SCall64 lit e1))
  let e3 := SCall64 sz (SCall64 s e2)
  let e4 := SGrpB0_1 J7 blen e3
  SGrpB0_2 J17 cps ncp e4

/-- Extracted backward fold loop (`group#98 [[i64, i64, i32]]`, `J98_0(acc, k, oom)`). -/
abbrev strLitFoldLoopExpr (rt lit_expr lit s sz blen cps ncp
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

theorem array64_read_idx {base : BitVec 64} {ws : List (BitVec 64)}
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
theorem lk_str_lit_utf8_loop_wp {Γ : Env}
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

theorem lkUtf8CodePoints_pos_of_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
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

theorem lkBox_small_liveNat {H : LkHeapMap} {n : Nat} (hle : n ≤ lkMaxSmallNat) :
    LiveNatIn H (lkBox (BitVec.ofNat 64 n)) n := by
  refine Or.inl (Or.inl ⟨hle, ?_⟩); unfold lkBox; rfl

theorem isTaggedScalar_lkBox (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  have h0 : ((n <<< (1 : Nat)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
    have : (n.toNat * 2 ^ 1) % 2 ^ 64 % 2 = (n.toNat * 2) % 2 := by omega
    omega
  rw [BitVec.and_or_distrib_right, h0]
  decide


end

#assert_std3 lkUtf8CodePoints_bound
#assert_std3 lkUtf8CodePoints_len_le
#assert_std3 lkAsciiPacked_char
#assert_std3 lkAsciiPacked_list
#assert_std3 lkAsciiPacked_nil
#assert_std3 lkAsciiPacked_cons
#assert_std3 lkAsciiPacked_ofNat
#assert_std3 lkAsciiPacked_string
#assert_std3 lkAsciiPacked_ofList
#assert_std3 SLetBool
#assert_std3 SLet32
#assert_std3 SLet64
#assert_std3 SCall0
#assert_std3 SCall32
#assert_std3 SCall64
#assert_std3 SJnzTL
#assert_std3 SJnzEL
#assert_std3 SGrpE1
#assert_std3 SGrpE2
#assert_std3 SGrpB0_1
#assert_std3 SGrpB0_2
#assert_std3 SFL
#assert_std3 STL
#assert_std3 strLitUtf8LoopExpr
#assert_std3 SGrpE0
#assert_std3 SGrpB0_0
#assert_std3 strLitAfterUtf8Expr
#assert_std3 strLitFoldLoopExpr
#assert_std3 array64_read_idx
#assert_std3 lk_str_lit_utf8_loop_wp
#assert_std3 lkUtf8CodePoints_pos_of_ne_nil
#assert_std3 lkBox_small_liveNat
#assert_std3 isTaggedScalar_lkBox

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit1
