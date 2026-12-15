/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Examples.BoringSsl.DirectCtx
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.Sha512.Ctx
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Decoupled Crypto-Primitive Function Slices for BoringSSL Shards (`S0..S8d`)

Strictly architecture-free (`0` X64, `0` Arm64, `0` `BoringSsl.{Types..FullMod,Proofs*,Cert*}`
imports, `<= std3`) partition of the 8 immutable BoringSSL cryptographic primitive modules
(`HmacHkdf`, `Sha384`, `AesGcm`, `ChaChaPoly`, `X25519`, `Sha512`, `Ed25519`, `P256Ecc`) into
slices `s0_hkdf..s8d_p256` with precomputed X64 (`natExt0..natExt8d`) and Arm64
(`armExt0..armExt8d`) callee-bound tables.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages.CryptoCommon

open LeanQbe.T
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Examples.Crypto.X25519

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslStages.CryptoCommon"
  checkEnvNoX64OrVll "BoringSslStages.CryptoCommon"
  let env ← getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "LeanQbe.T.Examples.BoringSsl." &&
       s != "LeanQbe.T.Examples.BoringSsl.DirectCtx" then
      throwError "CryptoCommon must not import BoringSsl module `{s}`"
end

@[expose] def extAfter (fs : List Fn) (bs : List Nat)
    (prev : List (SigEntry × Nat)) : List (SigEntry × Nat) :=
  (List.zipWith (fun f b => (f.sig, b)) fs bs).reverse ++ prev

/-! ## 1. Immutable Crypto Primitive Slices (`s0_hkdf..s8c_edB`) -/

@[expose] def cryptoSha512ExtraFns : List Fn :=
  [ LeanQbe.T.Examples.Crypto.Sha512.sha512InitIvFn
  , LeanQbe.T.Examples.Crypto.Sha512.sha512MemzeroFn
  , LeanQbe.T.Examples.Crypto.Sha512.sha512CopyBytesFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.opensslCleanseFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxStoreBeNFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxInitFn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxUpdate208Fn
  , LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxFinal208Fn ]

@[expose] def cryptoEd25519ExtraFns : List Fn :=
  LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod.fns.drop 7

@[expose] def s0_hkdf : List Fn := bsslHmacHkdfFns
@[expose] def s1_sha384a : List Fn := boringSha384Fns.take 12
@[expose] def s2_sha384b : List Fn := boringSha384Fns.drop 12
@[expose] def s3_aesA : List Fn := aesGcmBsslFns.take 5
@[expose] def s4_aesCore : List Fn := [aesEncrypt4BlocksRoundsFn]
@[expose] def s5_aesB : List Fn := (aesGcmBsslFns.drop 6).take 11
@[expose] def s6_aesC : List Fn := aesGcmBsslFns.drop 17
@[expose] def s7_chacha : List Fn := chaChaPolyBsslFns
@[expose] def s8_x25519 : List Fn := x25519BsslFns
@[expose] def s8b_sha512_edA : List Fn := cryptoSha512ExtraFns ++ cryptoEd25519ExtraFns.take 10
@[expose] def s8c_edB : List Fn := cryptoEd25519ExtraFns.drop 10
@[expose] def s8d_p256 : List Fn := LeanQbe.T.Examples.FiatCrypto.P256Ecc.p256BsslFns

/-! ## 2. X64 Crypto-Base Stack Bounds (`natBnd0..natBnd8d`, `natExt0..natExt8d`) -/

@[expose] def natBnd0 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 152, 216, 296, 216, 344, 392, 392, 344, 504, 536, 520, 520, 536]
@[expose] def natBnd1 : List Nat :=
  [0, 168, 232, 232, 0, 0, 0, 0, 0, 0, 312, 232]
@[expose] def natBnd2 : List Nat :=
  [312, 360, 360, 472, 504, 504, 16, 328, 232, 392, 488, 520]
@[expose] def natBnd3 : List Nat :=
  [200, 184, 40, 232, 280]
@[expose] def natBnd4 : List Nat :=
  [232]
@[expose] def natBnd5 : List Nat :=
  [248, 248, 56, 0, 0, 0, 72, 152, 312, 232, 424]
@[expose] def natBnd6 : List Nat :=
  [424, 424, 424, 24, 0, 0, 1384, 1400, 1640, 1656, 1448, 1704]
@[expose] def natBnd7 : List Nat :=
  [0, 0, 0, 56, 40, 0, 8, 120, 184, 24, 72, 136, 120, 152, 264, 264, 24, 0, 360, 376, 424]
@[expose] def natBnd8 : List Nat :=
  [24, 104, 120, 136, 40, 24, 24, 0, 248, 600, 616, 616, 632, 648, 664]
@[expose] def natBnd8b : List Nat :=
  [0, 0, 0, 16, 0, 16, 312, 248, 264, 440, 344, 360, 520, 760, 632, 648, 648, 136]
@[expose] def natBnd8c : List Nat :=
  [136, 664, 664, 360, 376, 152, 456, 776, 536, 152]
@[expose] def natBnd8d : List Nat :=
  [104, 72, 40, 40, 40, 24, 104, 184, 72, 200, 344, 472, 488, 168, 0, 0, 0, 472, 520, 520,
   1448, 552, 1480]

@[expose] def natExt0 : List (SigEntry × Nat) := []
@[expose] def natExt1 : List (SigEntry × Nat) := extAfter s0_hkdf natBnd0 natExt0
@[expose] def natExt2 : List (SigEntry × Nat) := extAfter s1_sha384a natBnd1 natExt1
@[expose] def natExt3 : List (SigEntry × Nat) := extAfter s2_sha384b natBnd2 natExt2
@[expose] def natExt4 : List (SigEntry × Nat) := extAfter s3_aesA natBnd3 natExt3
@[expose] def natExt5 : List (SigEntry × Nat) := extAfter s4_aesCore natBnd4 natExt4
@[expose] def natExt6 : List (SigEntry × Nat) := extAfter s5_aesB natBnd5 natExt5
@[expose] def natExt7 : List (SigEntry × Nat) := extAfter s6_aesC natBnd6 natExt6
@[expose] def natExt8 : List (SigEntry × Nat) := extAfter s7_chacha natBnd7 natExt7
@[expose] def natExt9 : List (SigEntry × Nat) := extAfter s8_x25519 natBnd8 natExt8
@[expose] def natExt8b : List (SigEntry × Nat) := extAfter s8b_sha512_edA natBnd8b natExt9
@[expose] def natExt8c : List (SigEntry × Nat) := extAfter s8c_edB natBnd8c natExt8b
@[expose] def natExt8d : List (SigEntry × Nat) := extAfter s8d_p256 natBnd8d natExt8c

/-! ## 3. Arm64 Crypto-Base Stack Bounds (`armBnd0..armBnd8d`, `armExt0..armExt8d`) -/

@[expose] def armBnd0 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 80, 144, 224, 144, 272, 320, 320, 272, 432, 464, 448, 448, 464]
@[expose] def armBnd1 : List Nat :=
  [0, 96, 160, 160, 0, 0, 0, 0, 0, 0, 240, 160]
@[expose] def armBnd2 : List Nat :=
  [240, 288, 288, 400, 432, 432, 16, 256, 160, 320, 416, 448]
@[expose] def armBnd3 : List Nat :=
  [128, 112, 0, 160, 208]
@[expose] def armBnd4 : List Nat :=
  [160]
@[expose] def armBnd5 : List Nat :=
  [176, 176, 0, 0, 0, 0, 16, 96, 240, 176, 352]
@[expose] def armBnd6 : List Nat :=
  [352, 352, 352, 0, 0, 0, 1296, 1328, 1552, 1584, 1376, 1632]
@[expose] def armBnd7 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 64, 128, 0, 48, 112, 64, 128, 208, 208, 0, 0, 304, 320, 368]
@[expose] def armBnd8 : List Nat :=
  [0, 16, 32, 16, 16, 0, 0, 0, 144, 496, 512, 512, 528, 544, 560]
@[expose] def armBnd8b : List Nat :=
  [0, 0, 0, 16, 0, 16, 240, 176, 144, 320, 224, 256, 400, 560, 528, 544, 544, 48]
@[expose] def armBnd8c : List Nat :=
  [64, 560, 560, 240, 272, 64, 336, 576, 416, 80]
@[expose] def armBnd8d : List Nat :=
  [32, 0, 0, 0, 0, 0, 32, 112, 32, 128, 272, 400, 416, 96, 0, 0, 0, 400, 448, 448, 1376,
   480, 1408]

@[expose] def armExt0 : List (SigEntry × Nat) := []
@[expose] def armExt1 : List (SigEntry × Nat) := extAfter s0_hkdf armBnd0 armExt0
@[expose] def armExt2 : List (SigEntry × Nat) := extAfter s1_sha384a armBnd1 armExt1
@[expose] def armExt3 : List (SigEntry × Nat) := extAfter s2_sha384b armBnd2 armExt2
@[expose] def armExt4 : List (SigEntry × Nat) := extAfter s3_aesA armBnd3 armExt3
@[expose] def armExt5 : List (SigEntry × Nat) := extAfter s4_aesCore armBnd4 armExt4
@[expose] def armExt6 : List (SigEntry × Nat) := extAfter s5_aesB armBnd5 armExt5
@[expose] def armExt7 : List (SigEntry × Nat) := extAfter s6_aesC armBnd6 armExt6
@[expose] def armExt8 : List (SigEntry × Nat) := extAfter s7_chacha armBnd7 armExt7
@[expose] def armExt9 : List (SigEntry × Nat) := extAfter s8_x25519 armBnd8 armExt8
@[expose] def armExt8b : List (SigEntry × Nat) := extAfter s8b_sha512_edA armBnd8b armExt9
@[expose] def armExt8c : List (SigEntry × Nat) := extAfter s8c_edB armBnd8c armExt8b
@[expose] def armExt8d : List (SigEntry × Nat) := extAfter s8d_p256 armBnd8d armExt8c

/-! ## 4. Shared Split & Bound-Flattening Lemmas (`<= std3`) -/

private theorem aes5_eq : (aesGcmBsslFns.drop 5).take 1 = [aesEncrypt4BlocksRoundsFn] := rfl

theorem aesGcm_split :
    aesGcmBsslFns = s3_aesA ++ s4_aesCore ++ s5_aesB ++ s6_aesC := by
  have h1 : aesGcmBsslFns = aesGcmBsslFns.take 5 ++ aesGcmBsslFns.drop 5 :=
    (List.take_append_drop 5 aesGcmBsslFns).symm
  have h2 : aesGcmBsslFns.drop 5 =
      (aesGcmBsslFns.drop 5).take 1 ++ (aesGcmBsslFns.drop 5).drop 1 :=
    (List.take_append_drop 1 (aesGcmBsslFns.drop 5)).symm
  have h3 : (aesGcmBsslFns.drop 5).drop 1 =
      (aesGcmBsslFns.drop 6).take 11 ++ aesGcmBsslFns.drop 17 := by
    rw [List.drop_drop, Nat.add_comm 1 5]
    rw [← List.drop_drop (i := 11) (j := 6)]
    exact (List.take_append_drop 11 (aesGcmBsslFns.drop 6)).symm
  rw [h1, h2, aes5_eq, h3]
  simp only [s3_aesA, s4_aesCore, s5_aesB, s6_aesC, List.append_assoc]

theorem bsslTargetsBounded_flatten (targets : List Sym) (b : Nat)
    {xs : List (List (Sym × Nat))}
    (h : ∀ x ∈ xs, bsslTargetsBounded targets b x = true) :
    bsslTargetsBounded targets b xs.flatten = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatten_cons, bsslTargetsBounded, List.all_append, Bool.and_eq_true]
    exact ⟨h hd List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem bounds_le_of_all {bs : List (Sym × Nat)} {maxB : Nat}
    (h : bs.all (fun q => Nat.ble q.2 maxB) = true) :
    ∀ p ∈ bs, p.2 ≤ maxB :=
  fun p hp => Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

theorem compile_singleton_eq (I : Isa) (extIn : List (SigEntry × Nat))
    (f : Fn) (h : I.Hints) (rc c : List I.Directive) (b : Nat) (ht : f.tables = [])
    (hl : Rega.lowerFn I h f.ext f f.tables = .ok rc)
    (hc : checkAndBoundExtGen I I.frame.raBytes [] 0 bsslDirectCtx.indBudget
      extIn h f.ext f.tables = some b)
    (hp : I.postPair rc = c) :
    compileModuleGenDirectAux bsslDirectCtx I I.frame.raBytes extIn [] 0 [f] [h] =
      .ok (c, [(f.name, b)]) := by
  dsimp only [compileModuleGenDirectAux]
  rw [ht] at hl hc ⊢
  simp only [bsslDirectCtx, CompileCtx.roInd, checkTablesIn, List.isEmpty_nil, List.all_nil,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, List.append_nil] at hc ⊢
  rw [hl, hc]; dsimp only; rw [hp]

#assert_std3 aesGcm_split
#assert_std3 bsslTargetsBounded_flatten
#assert_std3 bounds_le_of_all
#assert_std3 compile_singleton_eq

end LeanQbeTest.T.BoringSslStages.CryptoCommon
