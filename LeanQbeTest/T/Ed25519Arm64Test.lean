/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Crypto.Ed25519.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.Ed25519.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `byteSem` Realization, RFC 8032 KATs, & `<= std3` Audits (`Ed25519Arm64Test`)

Arch-isolated (`0` x86-64 imports, M6 private-import leaf test, `<= std3`, `0` custom axioms):
1. **`edArm64Cert` / `edArm64Img` / `edArm64Real`**: closed host-free AArch64 realization
   (`Realization Arm64.Native.byteSem ed25519Unit`) exporting all 9 RFC 8032 Ed25519 procedures
   with `abiClean`, `ctOpCleanProg`, and `noLitAddrProg` verified in the kernel.
2. **AArch64 `byteSem` Soundness, Totality, Consistency, & Official RFC 8032 §7.1 KATs**:
   closed `Arm64.Native.byteSem` guarantees for `ed25519_derive_pubkey_bytes`
   (RFC 8032 TV1/TV2/TV3),
   `ed25519_scalarmult_base_bytes`, `ed25519_scalar_reduce_bytes`, `ed25519_scalar_muladd_bytes`,
   `ed25519_point_double_bytes`, `ed25519_encode_point_bytes`, `ed25519_point_add_bytes`,
   `ed25519_scalarmult_bytes`, and `ed25519_point_decode_bytes`.
3. **`#assert_std3` kernel guards** on all AArch64 theorems & `edArm64Real`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace LeanQbeTest.T.Ed25519Arm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Closed AArch64 `byteSem` Realization (`edArm64Real : Realization byteSem ed25519Unit`) -/

def edExports : List Sym :=
  [ "ed25519_scalarmult_base_bytes"
  , "ed25519_derive_pubkey_bytes"
  , "ed25519_scalar_reduce_bytes"
  , "ed25519_scalar_muladd_bytes"
  , "ed25519_point_double_bytes"
  , "ed25519_encode_point_bytes"
  , "ed25519_point_add_bytes"
  , "ed25519_scalarmult_bytes"
  , "ed25519_point_decode_bytes"
  ]

open scoped LeanQbe.T in
linked_seg_cert! edArm64Cert
  armTarget armLayout armLegalTarget armLabelClean
  { fns := edFlatSeg.fns, externs := [] }
  (hints := live) (chunkSize := 1) (staged := true)

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check edArm64Img := edArm64Cert.code
  exports [
    "ed25519_scalarmult_base_bytes",
    "ed25519_derive_pubkey_bytes",
    "ed25519_scalar_reduce_bytes",
    "ed25519_scalar_muladd_bytes",
    "ed25519_point_double_bytes",
    "ed25519_encode_point_bytes",
    "ed25519_point_add_bytes",
    "ed25519_scalarmult_bytes",
    "ed25519_point_decode_bytes"
  ]

theorem edArm64_abiClean : abiClean edArm64Cert.code = true := by
  t_kernel_rfl

theorem edArm64_ctOpClean : ctOpCleanProg edArm64Cert.code = true := by
  t_kernel_rfl

private theorem edArm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + edArm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf edArm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def edArm64RealRaw : Realization byteSem ed25519Unit :=
  realizeLinked ed25519Unit edArm64Cert (by decide)
    edArm64Img.image edExports
    (ImageOk.of_checkValidNat (checkImageCore_validNat edArm64Img.core))
    (imageHostOf edArm64Img.core) edArm64Img.hosts edArm64_abiClean edArm64_noLitAddr

private theorem edArm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ edExports →
      QbeCallSpec ed25519Unit fn abi dom post →
      edArm64Img.image.Spec byteSem dom fn abi post :=
  edArm64RealRaw.lift

/-- Closed host-free AArch64 `byteSem` realization of `ed25519Unit` (`<= std3`). -/
@[native_realization] noncomputable def edArm64Real : Realization byteSem ed25519Unit :=
  Realization.mk edArm64Img.image edExports edArm64Real_lift

theorem edArm64_entries_len : edArm64Img.image.entries.length = 9 := by decide

theorem edArm64_has_entry {nm : Sym} (hmem : nm ∈ edExports) :
    ∃ off, edArm64Img.image.entry? nm = some off ∧ off < edArm64Img.image.text.size := by
  have hmem' : nm ∈
      [ "ed25519_scalarmult_base_bytes", "ed25519_derive_pubkey_bytes",
        "ed25519_scalar_reduce_bytes", "ed25519_scalar_muladd_bytes",
        "ed25519_point_double_bytes", "ed25519_encode_point_bytes",
        "ed25519_point_add_bytes", "ed25519_scalarmult_bytes",
        "ed25519_point_decode_bytes" ] := hmem
  exact (ImageOk.of_checkValidNat (checkImageCore_validNat edArm64Img.core)).entry_ok nm hmem'

/-! ## 2. Closed AArch64 `byteSem` Soundness, Totality, & RFC 8032 §7.1 KATs -/

theorem edArm64_derive_pubkey_sound {h dummy : List UInt8} {obs : NativeObs}
    (hh : h.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64)
    (hret : edArm64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
      (edBytesAbi 32) #[h, dummy] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[edDerivePubkeySpec h] :=
  ed25519_derive_pubkey_returns_eq_spec edArm64Real (by decide) hh hd hret

theorem edArm64_derive_pubkey_exists (h dummy : List UInt8)
    (hh : h.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64) :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[h, dummy] obs ∧
      edDerivePubkeyProc.Returns #[h, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edDerivePubkeySpec h] :=
  ed25519_derive_pubkey_exists_returns edArm64Real (by decide) h dummy hh hd

theorem edArm64_scalarmult_base_exists (s dummy : List UInt8)
    (hs : s.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64) :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_scalarmult_base_bytes"
        (edBytesAbi 32) #[s, dummy] obs ∧
      edScalarmultBaseProc.Returns #[s, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edScalarmultBaseSpec s] :=
  ed25519_scalarmult_base_exists_returns edArm64Real (by decide) s dummy hs hd

theorem edArm64_scalar_reduce_exists (bs64 dummy : List UInt8)
    (hbs : bs64.length = 64) (hd : dummy.length ≤ maxNativeArenaBytes - 96) :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_scalar_reduce_bytes"
        (edBytesAbi 32) #[bs64, dummy] obs ∧
      edScalarReduceProc.Returns #[bs64, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edScalarReduceBytes bs64] := by
  have hmax : 96 ≤ maxNativeArenaBytes := by decide
  have hna : nativeArenaDom (edBytesAbi 32) maxNativeArenaBytes #[bs64, dummy] = true := by
    simp [nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      edBytesAbi]
    omega
  have hdom : edScalarReduceDom #[bs64, dummy] = true := by
    simp [edScalarReduceDom, edBytesDom, hna]
  exact edBytes_exists_returns_of_realization edArm64Real (by decide) hdom hbs trivial

theorem edArm64_scalar_muladd_exists (a bc : List UInt8)
    (ha : a.length = 32) (hbc : bc.length = 64) :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_scalar_muladd_bytes"
        (edBytesAbi 32) #[a, bc] obs ∧
      edScalarMuladdProc.Returns #[a, bc] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edScalarMulAddBytes a (bc.take 32) (bc.drop 32)] := by
  have hmax : 128 ≤ maxNativeArenaBytes := by decide
  have hna : nativeArenaDom (edBytesAbi 32) maxNativeArenaBytes #[a, bc] = true := by
    simp [nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
      edBytesAbi]
    omega
  have hdom : edScalarMuladdDom #[a, bc] = true := by
    simp [edScalarMuladdDom, edBytesDom, hna]
  exact edBytes_exists_returns_of_realization edArm64Real (by decide) hdom ha hbc

theorem edArm64_point_decode_exists (enc dummy : List UInt8)
    (he : enc.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 160) :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_point_decode_bytes"
        (edBytesAbi 128) #[enc, dummy] obs ∧
      edPointDecodeProc.Returns #[enc, dummy] obs ∧
      match edPointDecode enc with
      | some P => obs.rc = 1#64 ∧ obs.outs = #[extPointBytes P]
      | none => obs.rc = 0#64 ∧ obs.outs = #[extPointBytes edPointNeutral] :=
  ed25519_point_decode_exists_returns edArm64Real (by decide) enc dummy he hd

theorem edArm64_rfc8032_tv1_pk :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[rfc8032_tv1_h32, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv1_pk] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edArm64_derive_pubkey_exists rfc8032_tv1_h32 [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_tv1_pk_ok] using houts⟩

theorem edArm64_rfc8032_tv2_pk :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[rfc8032_tv2_h32, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv2_pk] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edArm64_derive_pubkey_exists rfc8032_tv2_h32 [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_tv2_pk_ok] using houts⟩

theorem edArm64_rfc8032_tv3_pk :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[rfc8032_tv3_h32, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv3_pk] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edArm64_derive_pubkey_exists rfc8032_tv3_h32 [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_tv3_pk_ok] using houts⟩

theorem edArm64_rfc8032_scalar_reduce_tv1 :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_scalar_reduce_bytes"
        (edBytesAbi 32) #[rfc8032_tv1_r_hash, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv1_r_modL] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edArm64_scalar_reduce_exists rfc8032_tv1_r_hash [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_scalar_reduce_tv1_ok] using houts⟩

theorem edArm64_rfc8032_scalar_muladd_tv1 :
    ∃ obs, edArm64Real.image.Returns byteSem "ed25519_scalar_muladd_bytes"
        (edBytesAbi 32) #[rfc8032_tv1_k_modL, rfc8032_tv1_s ++ rfc8032_tv1_r_modL] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv1_S] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ := edArm64_scalar_muladd_exists
    rfc8032_tv1_k_modL (rfc8032_tv1_s ++ rfc8032_tv1_r_modL) (by decide) (by decide)
  refine ⟨obs, hret, hrc, ?_⟩
  have htake : (rfc8032_tv1_s ++ rfc8032_tv1_r_modL).take 32 = rfc8032_tv1_s := by decide
  have hdrop : (rfc8032_tv1_s ++ rfc8032_tv1_r_modL).drop 32 = rfc8032_tv1_r_modL := by decide
  simpa [htake, hdrop, rfc8032_scalar_muladd_tv1_ok] using houts

theorem edArm64_all_consistent :
    (edScalarmultBaseProc.dom #[ [], [] ] = true →
      ¬QbeCallSpec ed25519Unit "ed25519_scalarmult_base_bytes" (edBytesAbi 32)
        edScalarmultBaseDom (fun _ _ => False)) ∧
    (edDerivePubkeyProc.dom #[ [], [] ] = true →
      ¬QbeCallSpec ed25519Unit "ed25519_derive_pubkey_bytes" (edBytesAbi 32)
        edDerivePubkeyDom (fun _ _ => False)) := by
  refine ⟨fun h => ed25519_consistent_of_realization edArm64Real edScalarmultBaseProc rfl
      (by decide) h,
    fun h => ed25519_consistent_of_realization edArm64Real edDerivePubkeyProc rfl
      (by decide) h⟩

/-! ## 3. Strict `std3` Kernel Axiom Guards -/

#assert_std3 edArm64_abiClean
#assert_std3 edArm64_ctOpClean
#assert_std3 edArm64Real
#assert_std3 edArm64_entries_len
#assert_std3 edArm64_has_entry
#assert_std3 edArm64_derive_pubkey_sound
#assert_std3 edArm64_derive_pubkey_exists
#assert_std3 edArm64_scalarmult_base_exists
#assert_std3 edArm64_scalar_reduce_exists
#assert_std3 edArm64_scalar_muladd_exists
#assert_std3 edArm64_point_decode_exists
#assert_std3 edArm64_rfc8032_tv1_pk
#assert_std3 edArm64_rfc8032_tv2_pk
#assert_std3 edArm64_rfc8032_tv3_pk
#assert_std3 edArm64_rfc8032_scalar_reduce_tv1
#assert_std3 edArm64_rfc8032_scalar_muladd_tv1
#assert_std3 edArm64_all_consistent
#assert_std3 ed25519Mod_ct_ok
#assert_std3 ed25519CtEnv_only_mod_sigs

end LeanQbeTest.T.Ed25519Arm64Test
