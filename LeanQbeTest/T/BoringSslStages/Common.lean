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
with unified 1:1 X64 and Arm64 shard parity (`21` chunks total).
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
  s7_chacha s8_x25519 s8b_sha512_edA s8c_edB
  natBnd0 natBnd1 natBnd2 natBnd3 natBnd4 natBnd5 natBnd6 natBnd7 natBnd8 natBnd8b natBnd8c
  natExt0 natExt1 natExt2 natExt3 natExt4 natExt5 natExt6 natExt7 natExt8 natExt9 natExt8b natExt8c
  armBnd0 armBnd1 armBnd2 armBnd3 armBnd4 armBnd5 armBnd6 armBnd7 armBnd8 armBnd8b armBnd8c
  armExt0 armExt1 armExt2 armExt3 armExt4 armExt5 armExt6 armExt7 armExt8 armExt9 armExt8b armExt8c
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

/-! ## 2. X64 Tail Stack-Bound Hints & Precomputed `natExt10..17` -/

@[expose] def natBnd9 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 48, 32, 0, 48, 64, 64, 64, 0]
@[expose] def natBnd10 : List Nat :=
  [16, 808, 712, 32, 1144, 1048, 0, 0, 48, 64, 64, 64, 16, 48, 1480, 1496, 1752, 1768, 456, 472]
@[expose] def natBnd11 : List Nat :=
  [0, 0, 0, 0, 0, 0, 32, 32, 48, 0, 0, 0, 2808, 16, 8224, 8224, 8448, 8560]
@[expose] def natBnd12 : List Nat :=
  [16, 8256, 8208, 48, 24752, 24720, 24768, 0, 1800, 2920, 2920, 1896, 3016,
   8368, 8384, 8384, 8528, 8528, 8528, 8272, 9824, 8224]
@[expose] def natBnd12b : List Nat :=
  [0, 48, 1416, 2264, 2136, 0, 64, 0, 32, 224, 496, 560, 2328, 2328]
@[expose] def natBnd13 : List Nat :=
  [0, 0, 0, 0, 0, 0, 2472, 8480, 112, 48, 0, 8240, 8544, 8240, 8560, 64, 8608]
@[expose] def natBnd14 : List Nat :=
  [8704, 8336, 8256, 8704, 9872, 8240, 8240, 8544, 9904, 9968, 10016, 0, 0, 0,
   8288, 8208, 8256, 16]
@[expose] def natBnd15 : List Nat :=
  [0, 0, 0, 0, 8240, 24816, 8320, 8320, 24816, 24912, 24768, 24800, 24880, 24928]
@[expose] def natBnd16 : List Nat :=
  [0, 0, 0, 48, 64, 240, 320, 368, 80, 0, 0, 8256, 24816, 24880, 24880, 24896,
   8560, 8560, 24976]
@[expose] def natBnd17 : List Nat :=
  [0, 0, 8256, 8240, 8624, 25072, 9872, 24784, 25136, 0, 688, 16, 8240, 8208, 8304]

@[expose] def natExt10 : List (SigEntry × Nat) := extAfter nat_s9 natBnd9 natExt8c
@[expose] def natExt11 : List (SigEntry × Nat) := extAfter nat_s10 natBnd10 natExt10
@[expose] def natExt12 : List (SigEntry × Nat) := extAfter nat_s11 natBnd11 natExt11
@[expose] def natExt12b : List (SigEntry × Nat) := extAfter nat_s12 natBnd12 natExt12
@[expose] def natExt13 : List (SigEntry × Nat) := extAfter nat_s12b natBnd12b natExt12b
@[expose] def natExt14 : List (SigEntry × Nat) := extAfter nat_s13 natBnd13 natExt13
@[expose] def natExt15 : List (SigEntry × Nat) := extAfter nat_s14 natBnd14 natExt14
@[expose] def natExt16 : List (SigEntry × Nat) := extAfter nat_s15 natBnd15 natExt15
@[expose] def natExt17 : List (SigEntry × Nat) := extAfter nat_s16 natBnd16 natExt16

/-! ## 3. Arm64 Tail Stack-Bound Hints & Precomputed `armExt10..17` (1:1 Parity with X64) -/

@[expose] def armBnd9 : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 48, 32, 0, 48, 64, 64, 64, 0]
@[expose] def armBnd10 : List Nat :=
  [16, 736, 640, 32, 1072, 976, 0, 0, 48, 64, 64, 64, 16, 48, 1392, 1424, 1664, 1696, 400, 416]
@[expose] def armBnd11 : List Nat :=
  [0, 0, 0, 0, 0, 0, 32, 32, 48, 0, 0, 0, 2736, 16, 8224, 8224, 8448, 8560]
@[expose] def armBnd12 : List Nat :=
  [16, 8256, 8208, 48, 24752, 24736, 24768, 0, 1728, 2848, 2848, 1824, 2944,
   8368, 8384, 8384, 8528, 8528, 8528, 8272, 9824, 8224]
@[expose] def armBnd12b : List Nat :=
  [0, 48, 1344, 2192, 2064, 0, 64, 0, 32, 224, 480, 544, 2256, 2256]
@[expose] def armBnd13 : List Nat :=
  [0, 0, 0, 0, 0, 0, 2400, 8480, 112, 48, 0, 8240, 8544, 8240, 8560, 64, 8608]
@[expose] def armBnd14 : List Nat :=
  [8704, 8320, 8256, 8688, 9872, 8240, 8240, 8544, 9904, 9968, 10016, 0, 0, 0,
   8288, 8208, 8256, 16]
@[expose] def armBnd15 : List Nat :=
  [0, 0, 0, 0, 8240, 24816, 8320, 8320, 24816, 24912, 24768, 24800, 24880, 24928]
@[expose] def armBnd16 : List Nat :=
  [0, 0, 0, 48, 64, 224, 304, 352, 96, 0, 0, 8256, 24816, 24880, 24880, 24896,
   8560, 8560, 24976]
@[expose] def armBnd17 : List Nat :=
  [0, 0, 8256, 8240, 8624, 25072, 9872, 24800, 25136, 0, 656, 16, 8240, 8208, 8304]

@[expose] def armExt10 : List (SigEntry × Nat) := extAfter nat_s9 armBnd9 armExt8c
@[expose] def armExt11 : List (SigEntry × Nat) := extAfter nat_s10 armBnd10 armExt10
@[expose] def armExt12 : List (SigEntry × Nat) := extAfter nat_s11 armBnd11 armExt11
@[expose] def armExt12b : List (SigEntry × Nat) := extAfter nat_s12 armBnd12 armExt12
@[expose] def armExt13 : List (SigEntry × Nat) := extAfter nat_s12b armBnd12b armExt12b
@[expose] def armExt14 : List (SigEntry × Nat) := extAfter nat_s13 armBnd13 armExt13
@[expose] def armExt15 : List (SigEntry × Nat) := extAfter nat_s14 armBnd14 armExt14
@[expose] def armExt16 : List (SigEntry × Nat) := extAfter nat_s15 armBnd15 armExt15
@[expose] def armExt17 : List (SigEntry × Nat) := extAfter nat_s16 armBnd16 armExt16

/-! ## 4. Partition Equivalence Proof (`<= std3`) -/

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
    nat_s12b, nat_s13, nat_s14, nat_s15, nat_s16, nat_s17,
    cryptoSha512ExtraFns, cryptoEd25519ExtraFns, bsslSha512ExtraFns, bsslEd25519ExtraFns,
    List.append_assoc]

theorem natSlice_len : natSlices.length = 21 := rfl

#assert_std3 natMod_fns_split

end LeanQbeTest.T.BoringSslStages.Common
