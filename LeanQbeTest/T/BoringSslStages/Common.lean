/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Program
public import LeanQbe.T.Examples.Crypto.Sha384.Program
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.AesBitsliced.Program
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Cert
public import LeanQbe.T.Examples.BoringSsl.CertNative
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arch-Free Function Slices & Chained `extCallees` Tables for BoringSSL TLS 1.3 Shards

Strictly architecture-free (`0` X64 and `0` Arm64 imports, `<= std3`) partition of
`bsslTls13NativeMod.fns` (`224` fns into `15` parallel chunks) and `bsslTls13ArmPureMod.fns`
(`191` fns into `14` parallel chunks), isolating `aes_encrypt_4blocks_rounds` as singleton slice 4.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BoringSslStages.Common

open LeanQbe.T
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Examples.Crypto.AesGcm
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.ServerHandshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbe.T.Examples.BoringSsl.CertNative

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslStages.Common"
  checkEnvNoX64OrVll "BoringSslStages.Common"
end

@[expose] def bsslArmPurePred (f : Fn) : Bool :=
  !bsslRelocDependentNames.contains f.name

@[expose] def extAfter (fs : List Fn) (bs : List Nat)
    (prev : List (SigEntry × Nat)) : List (SigEntry × Nat) :=
  (List.zipWith (fun f b => (f.sig, b)) fs bs).reverse ++ prev

/-! ## 1. Common `0..109` Slices (`HmacHkdf`, `Sha384`, `AesGcm`, `ChaChaPoly`, `X25519`) -/

@[expose] def s0_hkdf : List Fn := bsslHmacHkdfFns
@[expose] def s1_sha384a : List Fn := boringSha384Fns.take 12
@[expose] def s2_sha384b : List Fn := boringSha384Fns.drop 12
@[expose] def s3_aesA : List Fn := aesGcmBsslFns.take 5
@[expose] def s4_aesCore : List Fn := [aesEncrypt4BlocksRoundsFn]
@[expose] def s5_aesB : List Fn := (aesGcmBsslFns.drop 6).take 11
@[expose] def s6_aesC : List Fn := aesGcmBsslFns.drop 17
@[expose] def s7_chacha : List Fn := chaChaPolyBsslFns
@[expose] def s8_x25519 : List Fn := x25519BsslFns
@[expose] def s8b_sha512_edA : List Fn := bsslSha512ExtraFns ++ bsslEd25519ExtraFns.take 10
@[expose] def s8c_edB : List Fn := bsslEd25519ExtraFns.drop 10

/-! ## 2. Native Tail Slices -/

@[expose] def nat_s9 : List Fn := bssl_lc_core_fns
@[expose] def nat_s10 : List Fn := bssl_lc_evp_fns.take 20
@[expose] def nat_s11 : List Fn := bssl_lc_evp_fns.drop 20
@[expose] def nat_s12 : List Fn := bssl_rec_fns ++ bssl_hs_prim_fns ++ bssl_hs_enc_fns
@[expose] def nat_s12b : List Fn := bssl_asym_fns
@[expose] def nat_s13 : List Fn := bssl_hs_fsm_fns.take 17
@[expose] def nat_s14 : List Fn := bssl_hs_fsm_fns.drop 17
@[expose] def nat_s15 : List Fn := bssl_wire_fns
@[expose] def nat_s16 : List Fn := bssl_srv_ch_fns ++ bssl_srv_flight_fns
@[expose] def nat_s17 : List Fn := bssl_srv_fsm_fns ++
  [bsslNativeExpectFlightFn, bsslNativeExpectFlightIndFn,
   bsslNativeExpectFnAddrFn, bsslNativeHsProbeFn]

@[expose] def natSlices : List (List Fn) :=
  [s0_hkdf, s1_sha384a, s2_sha384b, s3_aesA, s4_aesCore, s5_aesB, s6_aesC,
   s7_chacha, s8_x25519, s8b_sha512_edA, s8c_edB, nat_s9, nat_s10, nat_s11,
   nat_s12, nat_s12b, nat_s13, nat_s14, nat_s15, nat_s16, nat_s17]

/-! ## 3. ArmPure Tail Slices -/

@[expose] def arm_s9 : List Fn := bssl_lc_core_fns.filter bsslArmPurePred
@[expose] def arm_s10 : List Fn := (bssl_lc_evp_fns.filter bsslArmPurePred).take 15
@[expose] def arm_s11 : List Fn := (bssl_lc_evp_fns.filter bsslArmPurePred).drop 15
@[expose] def arm_s12 : List Fn :=
  (bssl_rec_fns ++ bssl_hs_prim_fns ++ bssl_hs_enc_fns).filter bsslArmPurePred
@[expose] def arm_s12b : List Fn := bssl_asym_fns.filter bsslArmPurePred
@[expose] def arm_s13 : List Fn := bssl_hs_fsm_fns.filter bsslArmPurePred
@[expose] def arm_s14 : List Fn := bssl_wire_fns.filter bsslArmPurePred
@[expose] def arm_s15 : List Fn :=
  (bssl_srv_ch_fns ++ bssl_srv_flight_fns ++ bssl_srv_fsm_fns).filter bsslArmPurePred ++
    [bsslNativeExpectFlightFn, bsslNativeExpectFnAddrFn]

@[expose] def armSlices : List (List Fn) :=
  [s0_hkdf, s1_sha384a, s2_sha384b, s3_aesA, s4_aesCore, s5_aesB, s6_aesC,
   s7_chacha, s8_x25519, s8b_sha512_edA, s8c_edB, arm_s9, arm_s10, arm_s11,
   arm_s12, arm_s12b, arm_s13, arm_s14, arm_s15]

/-! ## 4. X64 Stack-Bound Hints & Precomputed `natExt0..14` -/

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
@[expose] def natBnd9 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 48, 32, 0, 48, 64, 64, 64, 0]
@[expose] def natBnd10 : List Nat :=
  [16, 808, 712, 32, 1144, 1048, 0, 0, 48, 64, 64, 64, 16, 48, 1480, 1496, 1752, 1768, 456, 472]
@[expose] def natBnd11 : List Nat :=
  [0, 0, 0, 0, 0, 0, 32, 32, 48, 0, 0, 0, 2808, 16, 8224, 8224, 8448, 8560]
@[expose] def natBnd12 : List Nat :=
  [16, 8256, 8208, 48, 24736, 24736, 1784, 2920, 2920, 1880, 3016,
   8320, 8336, 8336, 8528, 8528, 8528, 8272, 9824, 8224]
@[expose] def natBnd12b : List Nat :=
  [0, 48, 1416, 2264, 2136, 0, 64, 304, 2344]
@[expose] def natBnd13 : List Nat :=
  [0, 0, 0, 0, 0, 0, 2424, 8480, 112, 48, 0, 8240, 8544, 8240, 8560, 8592, 8688]
@[expose] def natBnd14 : List Nat :=
  [8272, 8256, 8704, 9872, 8240, 8240, 8544, 9904, 9968, 10016, 0, 0, 0, 8256, 8208, 8256]
@[expose] def natBnd15 : List Nat :=
  [0, 0, 0, 0, 8240, 8304, 8320, 24800, 24864, 24752, 24768, 24848, 24880]
@[expose] def natBnd16 : List Nat :=
  [0, 0, 0, 48, 64, 144, 224, 256, 80, 0, 0, 8256, 24800, 24864, 24864, 24880,
   8560, 8560, 24960]
@[expose] def natBnd17 : List Nat :=
  [0, 0, 8256, 8240, 8624, 25024, 9872, 24784, 25072, 0, 432, 16, 8240, 8208, 8304]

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
@[expose] def natExt10 : List (SigEntry × Nat) := extAfter nat_s9 natBnd9 natExt8c
@[expose] def natExt11 : List (SigEntry × Nat) := extAfter nat_s10 natBnd10 natExt10
@[expose] def natExt12 : List (SigEntry × Nat) := extAfter nat_s11 natBnd11 natExt11
@[expose] def natExt12b : List (SigEntry × Nat) := extAfter nat_s12 natBnd12 natExt12
@[expose] def natExt13 : List (SigEntry × Nat) := extAfter nat_s12b natBnd12b natExt12b
@[expose] def natExt14 : List (SigEntry × Nat) := extAfter nat_s13 natBnd13 natExt13
@[expose] def natExt15 : List (SigEntry × Nat) := extAfter nat_s14 natBnd14 natExt14
@[expose] def natExt16 : List (SigEntry × Nat) := extAfter nat_s15 natBnd15 natExt15
@[expose] def natExt17 : List (SigEntry × Nat) := extAfter nat_s16 natBnd16 natExt16

/-! ## 5. ArmPure Stack-Bound Hints & Precomputed `armExt0..15` -/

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
@[expose] def armBnd9 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 48, 32, 0, 48, 64, 64, 64, 0]
@[expose] def armBnd10 : List Nat :=
  [16, 736, 640, 32, 1072, 976, 48, 64, 64, 64, 16, 48, 1392, 1424, 1664]
@[expose] def armBnd11 : List Nat :=
  [1696, 400, 416, 0, 0, 0, 32, 32, 48, 0, 0, 2736, 16, 8224, 8448, 8560]
@[expose] def armBnd12 : List Nat :=
  [16, 8208, 48, 24736, 24720, 1696, 1792, 8224]
@[expose] def armBnd12b : List Nat :=
  [0, 48, 1344, 2192, 2064, 0, 64, 304, 2272]
@[expose] def armBnd13 : List Nat :=
  [0, 0, 0, 0, 0, 0, 2352, 8480, 112, 48, 0, 8240, 8240, 8272, 8256, 8688,
   8240, 8240, 0, 8208, 8256]
@[expose] def armBnd14 : List Nat :=
  [0, 0, 0, 0, 8240, 8304, 8320, 24800, 24864, 24752]
@[expose] def armBnd15 : List Nat :=
  [0, 0, 0, 48, 64, 144, 224, 256, 96, 0, 0, 8256, 24800, 24864, 24864,
   0, 0, 8256, 8240, 16, 8208]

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
@[expose] def armExt10 : List (SigEntry × Nat) := extAfter arm_s9 armBnd9 armExt8c
@[expose] def armExt11 : List (SigEntry × Nat) := extAfter arm_s10 armBnd10 armExt10
@[expose] def armExt12 : List (SigEntry × Nat) := extAfter arm_s11 armBnd11 armExt11
@[expose] def armExt12b : List (SigEntry × Nat) := extAfter arm_s12 armBnd12 armExt12
@[expose] def armExt13 : List (SigEntry × Nat) := extAfter arm_s12b armBnd12b armExt12b
@[expose] def armExt14 : List (SigEntry × Nat) := extAfter arm_s13 armBnd13 armExt13
@[expose] def armExt15 : List (SigEntry × Nat) := extAfter arm_s14 armBnd14 armExt14

/-! ## 6. Partition Equivalence Proofs (`<= std3`) -/

private theorem aes5_eq : (aesGcmBsslFns.drop 5).take 1 = [aesEncrypt4BlocksRoundsFn] := rfl

private theorem aesGcm_split :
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

theorem natMod_fns_split :
    bsslTls13NativeMod.fns = natSlices.flatten := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns,
    bsslCryptoBaseFns, bsslC0ppFns, natSlices,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [← List.take_append_drop 12 boringSha384Fns]
  rw [aesGcm_split]
  rw [← List.take_append_drop 10 bsslEd25519ExtraFns]
  rw [← List.take_append_drop 20 bssl_lc_evp_fns]
  rw [← List.take_append_drop 17 bssl_hs_fsm_fns]
  simp only [s0_hkdf, s1_sha384a, s2_sha384b, s3_aesA, s4_aesCore, s5_aesB, s6_aesC,
    s7_chacha, s8_x25519, s8b_sha512_edA, s8c_edB, nat_s9, nat_s10, nat_s11, nat_s12,
    nat_s12b, nat_s13, nat_s14, nat_s15, nat_s16, nat_s17, List.append_assoc]

private theorem filt_hkdf : s0_hkdf.filter bsslArmPurePred = s0_hkdf := rfl
private theorem filt_sha384a : s1_sha384a.filter bsslArmPurePred = s1_sha384a := rfl
private theorem filt_sha384b : s2_sha384b.filter bsslArmPurePred = s2_sha384b := rfl
private theorem filt_aesA : s3_aesA.filter bsslArmPurePred = s3_aesA := rfl
private theorem filt_aesCore : s4_aesCore.filter bsslArmPurePred = s4_aesCore := rfl
private theorem filt_aesB : s5_aesB.filter bsslArmPurePred = s5_aesB := rfl
private theorem filt_aesC : s6_aesC.filter bsslArmPurePred = s6_aesC := rfl
private theorem filt_chacha : s7_chacha.filter bsslArmPurePred = s7_chacha := rfl
private theorem filt_x25519 : s8_x25519.filter bsslArmPurePred = s8_x25519 := rfl
private theorem filt_sha512 : bsslSha512ExtraFns.filter bsslArmPurePred = bsslSha512ExtraFns := rfl
private theorem filt_edA :
    (bsslEd25519ExtraFns.take 10).filter bsslArmPurePred = bsslEd25519ExtraFns.take 10 := rfl
private theorem filt_edB :
    (bsslEd25519ExtraFns.drop 10).filter bsslArmPurePred = bsslEd25519ExtraFns.drop 10 := rfl

theorem armPureMod_fns_split :
    bsslTls13ArmPureMod.fns = armSlices.flatten := by
  have fc0 : bsslC0ppFns.filter bsslArmPurePred =
      arm_s9 ++ arm_s10 ++ arm_s11 ++ arm_s12 ++ arm_s12b ++ arm_s13 ++ arm_s14 ++
        (bssl_srv_ch_fns ++ bssl_srv_flight_fns ++ bssl_srv_fsm_fns).filter bsslArmPurePred := by
    dsimp only [bsslC0ppFns]
    simp only [arm_s9, arm_s10, arm_s11, arm_s12, arm_s12b, arm_s13, arm_s14,
      List.filter_append, List.take_append_drop, List.append_assoc]
  have fbase : bsslCryptoBaseFns.filter bsslArmPurePred =
      s0_hkdf ++ s1_sha384a ++ s2_sha384b ++ s3_aesA ++ s4_aesCore ++
        s5_aesB ++ s6_aesC ++ s7_chacha ++ s8_x25519 ++ s8b_sha512_edA ++ s8c_edB := by
    dsimp only [bsslCryptoBaseFns]
    rw [← List.take_append_drop 12 boringSha384Fns, aesGcm_split,
      ← List.take_append_drop 10 bsslEd25519ExtraFns]
    simp only [List.filter_append]
    rw [show bsslHmacHkdfFns.filter bsslArmPurePred = s0_hkdf from filt_hkdf]
    rw [show (boringSha384Fns.take 12).filter bsslArmPurePred = s1_sha384a from filt_sha384a]
    rw [show (boringSha384Fns.drop 12).filter bsslArmPurePred = s2_sha384b from filt_sha384b]
    rw [filt_aesA, filt_aesCore, filt_aesB, filt_aesC]
    rw [show chaChaPolyBsslFns.filter bsslArmPurePred = s7_chacha from filt_chacha]
    rw [show x25519BsslFns.filter bsslArmPurePred = s8_x25519 from filt_x25519]
    rw [filt_sha512, filt_edA, filt_edB]
    simp only [s8b_sha512_edA, s8c_edB, List.append_assoc]
  simp only [bsslTls13ArmPureMod, bsslTls13FullMod, bsslTls13FullFns, armSlices,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have hp : (fun f : Fn => !bsslRelocDependentNames.contains f.name) = bsslArmPurePred := rfl
  rw [hp, List.filter_append, fbase, fc0]
  simp only [arm_s15, List.append_assoc]

theorem natSlice_len : natSlices.length = 21 := rfl
theorem armSlice_len : armSlices.length = 19 := rfl

theorem bsslTargetsBounded_flatten (targets : List Sym) (b : Nat)
    {xs : List (List (Sym × Nat))}
    (h : ∀ x ∈ xs, bsslTargetsBounded targets b x = true) :
    bsslTargetsBounded targets b xs.flatten = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatten_cons, bsslTargetsBounded, List.all_append, Bool.and_eq_true]
    exact ⟨h hd List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

#assert_std3 natMod_fns_split
#assert_std3 armPureMod_fns_split
#assert_std3 bsslTargetsBounded_flatten

end LeanQbeTest.T.BoringSslStages.Common
