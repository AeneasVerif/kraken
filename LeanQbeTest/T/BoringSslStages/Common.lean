/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslStages.CryptoCommon
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arch-Free Tail Slices & Chained `extCallees` Tables for BoringSSL TLS 1.3 Shards

Strictly architecture-free (`0` X64 and `0` Arm64 imports, `<= std3`) continuation of
`CryptoCommon` partitioning the C++0 TLS 1.3 tail (`nat_s9..nat_s17`) of `bsslTls13NativeMod.fns`
with unified 1:1 X64 and Arm64 shard parity (`25` chunks total).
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
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.ServerHandshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbeTest.T.BoringSslStages.CryptoCommon

export LeanQbeTest.T.BoringSslStages.CryptoCommon (
  extAfter s0_hkdf s1_sha384a s2_sha384b s3_aesA s4_aesCore s5_aesB s6_aesC
  s7_chacha s8_x25519 s8b_sha512_edA s8c_edB s8d_p256
  natBnd0 natBnd1 natBnd2 natBnd3 natBnd4 natBnd5 natBnd6 natBnd7 natBnd8 natBnd8b natBnd8c
  natBnd8d
  natExt0 natExt1 natExt2 natExt3 natExt4 natExt5 natExt6 natExt7 natExt8 natExt9 natExt8b
  natExt8c natExt8d
  armBnd0 armBnd1 armBnd2 armBnd3 armBnd4 armBnd5 armBnd6 armBnd7 armBnd8 armBnd8b armBnd8c
  armBnd8d
  armExt0 armExt1 armExt2 armExt3 armExt4 armExt5 armExt6 armExt7 armExt8 armExt9 armExt8b
  armExt8c armExt8d
  aesGcm_split bsslTargetsBounded_flatten
)

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslStages.Common"
  checkEnvNoX64OrVll "BoringSslStages.Common"
end

/-! ## 1. Native Tail Slices (`nat_s9..nat_s17`, Shared by X64 & Arm64) -/

@[expose] def nat_s9 : List Fn := bssl_lc_core_fns
@[expose] def nat_s10 : List Fn := bssl_lc_evp_fns.take 20
@[expose] def nat_s11 : List Fn := bssl_lc_evp_fns.drop 20
@[expose] def nat_s12 : List Fn := bssl_rec_fns ++ bssl_hs_prim_fns ++ bssl_hs_enc_fns
@[expose] def nat_s12b : List Fn := bssl_asym_fns.take 14
@[expose] def nat_s12c : List Fn := (bssl_asym_fns.drop 14).take 1
@[expose] def nat_s12d : List Fn := bssl_asym_fns.drop 15
@[expose] def nat_s13 : List Fn := bssl_hs_fsm_fns.take 24
@[expose] def nat_s14 : List Fn := bssl_hs_fsm_fns.drop 24
@[expose] def nat_s15 : List Fn := bssl_wire_fns.take 14
@[expose] def nat_s15b : List Fn := bssl_wire_fns.drop 14
@[expose] def nat_s16 : List Fn := bssl_srv_ch_fns ++ bssl_srv_flight_fns
@[expose] def nat_s17 : List Fn := bssl_srv_fsm_fns ++ bsslNativeWrapperFns

@[expose] def natSlices : List (List Fn) :=
  [s0_hkdf, s1_sha384a, s2_sha384b, s3_aesA, s4_aesCore, s5_aesB, s6_aesC,
   s7_chacha, s8_x25519, s8b_sha512_edA, s8c_edB, s8d_p256, nat_s9, nat_s10, nat_s11,
   nat_s12, nat_s12b, nat_s12c, nat_s12d, nat_s13, nat_s14, nat_s15, nat_s15b,
   nat_s16, nat_s17]

/-! ## 2. X64 Tail Stack-Bound Hints & Precomputed `natExt10..17` -/

@[expose] def natBnd9 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 48, 32, 0, 16, 48, 16, 112, 128, 128, 128, 80,
   96, 96, 112, 80]
@[expose] def natBnd10 : List Nat :=
  [16, 808, 712, 32, 1144, 1048, 0, 0, 48, 64, 64, 64, 16, 48, 1480, 1496, 1752, 1768, 456, 472]
@[expose] def natBnd11 : List Nat :=
  [0, 0, 0, 0, 0, 0, 32, 32, 48, 48, 0, 0, 0, 0, 2536, 16, 8224, 8224, 8448, 8560]
@[expose] def natBnd12 : List Nat :=
  [16, 0, 8240, 8208, 48, 24752, 25040, 24768, 0, 1800, 2648, 2648, 1896, 2744, 8352, 8368,
   8368, 8528, 8528, 8528, 8272, 9824, 8224]
@[expose] def natBnd12b : List Nat :=
  [0, 48, 1432, 2280, 2120, 0, 64, 0, 0, 0, 32, 128, 64, 0]
@[expose] def natBnd12c : List Nat :=
  [336]
@[expose] def natBnd12d : List Nat :=
  [688, 336, 752, 2344, 2344, 2360, 448]
@[expose] def natBnd13 : List Nat :=
  [0, 0, 0, 0, 0, 0, 2536, 24832, 8480, 64, 176, 64, 0, 8240, 8272, 8544, 8576, 8208, 8256,
   8560, 8592, 64, 8624, 8656]
@[expose] def natBnd14 : List Nat :=
  [8720, 8752, 64, 8352, 8384, 8352, 8384, 8416, 8704, 8736, 9888, 8208, 8208, 9904, 10032,
   10064, 24896, 0, 0, 0, 8224, 8288, 8208, 8256, 16]
@[expose] def natBnd15 : List Nat :=
  [0, 0, 0, 0, 8240, 32, 32, 24848, 24784, 1496, 8352, 0, 0, 24912]
@[expose] def natBnd15b : List Nat :=
  [24832, 25168, 24768, 24880, 96, 24960, 25104, 25248]
@[expose] def natBnd16 : List Nat :=
  [0, 0, 0, 48, 128, 304, 384, 480, 512, 112, 0, 0, 8256, 24816, 24880, 24880, 24896, 8560,
   8560, 1496, 24976]
@[expose] def natBnd17 : List Nat :=
  [0, 0, 8256, 24848, 8624, 25088, 25136, 24912, 25152, 25200, 25280, 0, 8336, 16, 8240,
   8208, 8304, 32, 32, 64, 16, 1816]

@[expose] def natExt10 : List (SigEntry × Nat) := extAfter nat_s9 natBnd9 natExt8d
@[expose] def natExt11 : List (SigEntry × Nat) := extAfter nat_s10 natBnd10 natExt10
@[expose] def natExt12 : List (SigEntry × Nat) := extAfter nat_s11 natBnd11 natExt11
@[expose] def natExt12b : List (SigEntry × Nat) := extAfter nat_s12 natBnd12 natExt12
@[expose] def natExt12c : List (SigEntry × Nat) := extAfter nat_s12b natBnd12b natExt12b
@[expose] def natExt12d : List (SigEntry × Nat) := extAfter nat_s12c natBnd12c natExt12c
@[expose] def natExt13 : List (SigEntry × Nat) := extAfter nat_s12d natBnd12d natExt12d
@[expose] def natExt14 : List (SigEntry × Nat) := extAfter nat_s13 natBnd13 natExt13
@[expose] def natExt15 : List (SigEntry × Nat) := extAfter nat_s14 natBnd14 natExt14
@[expose] def natExt15b : List (SigEntry × Nat) := extAfter nat_s15 natBnd15 natExt15
@[expose] def natExt16 : List (SigEntry × Nat) := extAfter nat_s15b natBnd15b natExt15b
@[expose] def natExt17 : List (SigEntry × Nat) := extAfter nat_s16 natBnd16 natExt16

/-! ## 3. Arm64 Tail Stack-Bound Hints & Precomputed `armExt10..17` (1:1 Parity with X64) -/

@[expose] def armBnd9 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 48, 32, 0, 16, 32, 16, 96, 112, 112, 112, 64,
   80, 80, 96, 64]
@[expose] def armBnd10 : List Nat :=
  [16, 736, 640, 32, 1072, 976, 0, 0, 48, 64, 64, 64, 16, 48, 1392, 1424, 1664, 1696, 400, 416]
@[expose] def armBnd11 : List Nat :=
  [0, 0, 0, 0, 0, 0, 32, 32, 48, 48, 0, 0, 0, 0, 2464, 16, 8224, 8224, 8448, 8560]
@[expose] def armBnd12 : List Nat :=
  [16, 0, 8240, 8208, 48, 24736, 25040, 24752, 0, 1728, 2576, 2576, 1824, 2672, 8352, 8368,
   8368, 8528, 8528, 8528, 8272, 9824, 8224]
@[expose] def armBnd12b : List Nat :=
  [0, 48, 1360, 2208, 2048, 0, 64, 0, 0, 0, 32, 128, 48, 0]
@[expose] def armBnd12c : List Nat :=
  [336]
@[expose] def armBnd12d : List Nat :=
  [688, 336, 752, 2272, 2272, 2288, 448]
@[expose] def armBnd13 : List Nat :=
  [0, 0, 0, 0, 0, 0, 2464, 24800, 8480, 64, 176, 64, 0, 8240, 8272, 8544, 8576, 8208, 8256,
   8560, 8592, 64, 8624, 8656]
@[expose] def armBnd14 : List Nat :=
  [8704, 8736, 64, 8336, 8368, 8352, 8384, 8416, 8704, 8736, 9904, 8208, 8208, 9920, 10048,
   10080, 24864, 0, 0, 0, 8224, 8288, 8208, 8256, 16]
@[expose] def armBnd15 : List Nat :=
  [0, 0, 0, 0, 8240, 32, 32, 24816, 24768, 1424, 8352, 0, 0, 24880]
@[expose] def armBnd15b : List Nat :=
  [24832, 25168, 24752, 24848, 96, 24928, 25104, 25248]
@[expose] def armBnd16 : List Nat :=
  [0, 0, 0, 48, 128, 288, 368, 464, 496, 112, 0, 0, 8256, 24800, 24864, 24864, 24880, 8560,
   8560, 1424, 24960]
@[expose] def armBnd17 : List Nat :=
  [0, 0, 8256, 24816, 8624, 25088, 25136, 24880, 25136, 25200, 25280, 0, 8336, 16, 8240,
   8208, 8304, 32, 32, 64, 16, 1744]

@[expose] def armExt10 : List (SigEntry × Nat) := extAfter nat_s9 armBnd9 armExt8d
@[expose] def armExt11 : List (SigEntry × Nat) := extAfter nat_s10 armBnd10 armExt10
@[expose] def armExt12 : List (SigEntry × Nat) := extAfter nat_s11 armBnd11 armExt11
@[expose] def armExt12b : List (SigEntry × Nat) := extAfter nat_s12 armBnd12 armExt12
@[expose] def armExt12c : List (SigEntry × Nat) := extAfter nat_s12b armBnd12b armExt12b
@[expose] def armExt12d : List (SigEntry × Nat) := extAfter nat_s12c armBnd12c armExt12c
@[expose] def armExt13 : List (SigEntry × Nat) := extAfter nat_s12d armBnd12d armExt12d
@[expose] def armExt14 : List (SigEntry × Nat) := extAfter nat_s13 armBnd13 armExt13
@[expose] def armExt15 : List (SigEntry × Nat) := extAfter nat_s14 armBnd14 armExt14
@[expose] def armExt15b : List (SigEntry × Nat) := extAfter nat_s15 armBnd15 armExt15
@[expose] def armExt16 : List (SigEntry × Nat) := extAfter nat_s15b armBnd15b armExt15b
@[expose] def armExt17 : List (SigEntry × Nat) := extAfter nat_s16 armBnd16 armExt16

/-! ## 4. Partition Equivalence Proof (`<= std3`) -/

private theorem asym_split :
    bssl_asym_fns = nat_s12b ++ nat_s12c ++ nat_s12d := by
  have h1 := (List.take_append_drop 14 bssl_asym_fns).symm
  have h2 := (List.take_append_drop 1 (bssl_asym_fns.drop 14)).symm
  rw [List.drop_drop, show 14 + 1 = 15 from rfl] at h2
  rw [h2] at h1
  simpa only [nat_s12b, nat_s12c, nat_s12d, List.append_assoc] using h1

theorem natMod_fns_split :
    bsslTls13NativeMod.fns = natSlices.flatten := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns,
    bsslCryptoBaseFns, bsslC0ppFns, natSlices,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [← List.take_append_drop 12 boringSha384Fns]
  rw [aesGcm_split]
  rw [← List.take_append_drop 10 bsslEd25519ExtraFns]
  rw [← List.take_append_drop 20 bssl_lc_evp_fns]
  rw [asym_split]
  rw [← List.take_append_drop 24 bssl_hs_fsm_fns]
  rw [← List.take_append_drop 14 bssl_wire_fns]
  simp only [s0_hkdf, s1_sha384a, s2_sha384b, s3_aesA, s4_aesCore, s5_aesB, s6_aesC,
    s7_chacha, s8_x25519, s8b_sha512_edA, s8c_edB, s8d_p256, nat_s9, nat_s10, nat_s11, nat_s12,
    nat_s12b, nat_s12c, nat_s12d, nat_s13, nat_s14, nat_s15, nat_s15b, nat_s16, nat_s17,
    cryptoSha512ExtraFns, cryptoEd25519ExtraFns, bsslSha512ExtraFns, bsslEd25519ExtraFns,
    List.append_assoc]

theorem natSlice_len : natSlices.length = 25 := rfl

#assert_std3 natMod_fns_split

end LeanQbeTest.T.BoringSslStages.Common
