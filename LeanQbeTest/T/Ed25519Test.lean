/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.PrintC
import LeanQbe.T.Examples.Crypto.Ed25519.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSeg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Examples.Crypto.Ed25519.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints

/-!
# Closed x86-64 `byteSem` Realization, RFC 8032 KATs, UBSan & Benchmarks (`Ed25519Test`)

Arch-isolated (`0` AArch64 imports, M6 private-import leaf test, `<= std3`, `0` custom axioms):
1. **`edX64Cert` / `edX64Img` / `edX64Real`**: closed host-free x86-64 realization
   (`Realization Amd64.Native.byteSem ed25519Unit`) exporting all 9 RFC 8032 Ed25519 entry points
   with `abiClean`, `ctOpCleanProg`, and `noBareRelLabelProg` verified in the kernel.
2. **`#assert_std3` & `Lean.collectAxioms` guards** across `edX64Real`, x86-64 soundness/totality
   theorems, `Proofs`/`ProofsCT`/`Cert` specs, and RFC 8032 KATs.
3. **Official RFC 8032 §7.1 Vectors** verified across:
   - Pure mathematical `Spec` (`#guard`),
   - Verified fuel-free `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`, `runFastInterpPacked`),
   - `PrintC` ISO C99 compiled with
     `clang -std=c99 -fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all`
     (UBSan) & `clang -O3`,
   - Native LeanQbe x86-64 assembly (`toATTAligned` of `compileModuleFlat`),
   plus invalid-length/off-curve rejection, unaligned buffers, 64-round differential fuzzing,
   and pinned x86-64 `lfence; rdtsc` cycles/op benchmarks across all 9 operations.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace LeanQbeTest.T.Ed25519Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.PrintC
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

/-! ## 1. Closed x86-64 `byteSem` Realization (`edX64Real : Realization byteSem ed25519Unit`) -/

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
linked_seg_cert! edX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean
  { fns := edFlatSeg.fns, externs := [] }
  (hints := live) (chunkSize := 1) (staged := true)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image edX64Img := edX64Cert.code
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

theorem edX64_abiClean : abiClean edX64Cert.code = true := by
  t_kernel_rfl

theorem edX64_ctOpClean : ctOpCleanProg edX64Cert.code = true := by
  t_kernel_rfl

private theorem edX64_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + edX64Img.text.size < 2 ^ 64 →
      noBareRelLabelProg (edX64Img.hostOf base).prog = true := by
  intro base hfit
  change noBareRelLabelProg (x64V2HostOfCheck edX64Img.check base).prog = true
  rw [(checkImage_loaded edX64Img.check base hfit).1]
  t_kernel_rfl

private noncomputable def edX64RealRaw : Realization byteSem ed25519Unit :=
  realizeLinked ed25519Unit edX64Cert (by decide)
    edX64Img edExports (ImageOk.of_checkValidNat edX64Img.valid)
    edX64Img.hostOf edX64Img.loaded edX64_abiClean edX64_noBareRelLabel

private theorem edX64Real_lift :
    ∀ {fn abi dom post}, fn ∈ edExports →
      QbeCallSpec ed25519Unit fn abi dom post →
      edX64Img.Spec byteSem dom fn abi post :=
  edX64RealRaw.lift

/-- Closed host-free x86-64 `byteSem` realization of `ed25519Unit` (`<= std3`). -/
@[native_realization] noncomputable def edX64Real : Realization byteSem ed25519Unit :=
  Realization.mk edX64Img edExports edX64Real_lift

theorem edX64_entries_len : edX64Img.entries.length = 9 := by decide

theorem edX64_has_entry {nm : Sym} (hmem : nm ∈ edExports) :
    ∃ off, edX64Img.entry? nm = some off ∧ off < edX64Img.text.size := by
  have hmem' : nm ∈
      [ "ed25519_scalarmult_base_bytes", "ed25519_derive_pubkey_bytes",
        "ed25519_scalar_reduce_bytes", "ed25519_scalar_muladd_bytes",
        "ed25519_point_double_bytes", "ed25519_encode_point_bytes",
        "ed25519_point_add_bytes", "ed25519_scalarmult_bytes",
        "ed25519_point_decode_bytes" ] := hmem
  exact (ImageOk.of_checkValidNat edX64Img.valid).entry_ok nm hmem'

theorem edX64_derive_pubkey_sound {h dummy : List UInt8} {obs : NativeObs}
    (hh : h.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64)
    (hret : edX64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
      (edBytesAbi 32) #[h, dummy] obs) :
    obs.rc = 1#64 ∧ obs.outs = #[edDerivePubkeySpec h] :=
  ed25519_derive_pubkey_returns_eq_spec edX64Real (by decide) hh hd hret

theorem edX64_derive_pubkey_exists (h dummy : List UInt8)
    (hh : h.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64) :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[h, dummy] obs ∧
      edDerivePubkeyProc.Returns #[h, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edDerivePubkeySpec h] :=
  ed25519_derive_pubkey_exists_returns edX64Real (by decide) h dummy hh hd

theorem edX64_scalarmult_base_exists (s dummy : List UInt8)
    (hs : s.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 64) :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_scalarmult_base_bytes"
        (edBytesAbi 32) #[s, dummy] obs ∧
      edScalarmultBaseProc.Returns #[s, dummy] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[edScalarmultBaseSpec s] :=
  ed25519_scalarmult_base_exists_returns edX64Real (by decide) s dummy hs hd

theorem edX64_scalar_reduce_exists (bs64 dummy : List UInt8)
    (hbs : bs64.length = 64) (hd : dummy.length ≤ maxNativeArenaBytes - 96) :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_scalar_reduce_bytes"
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
  exact edBytes_exists_returns_of_realization edX64Real (by decide) hdom hbs trivial

theorem edX64_scalar_muladd_exists (a bc : List UInt8)
    (ha : a.length = 32) (hbc : bc.length = 64) :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_scalar_muladd_bytes"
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
  exact edBytes_exists_returns_of_realization edX64Real (by decide) hdom ha hbc

theorem edX64_point_decode_exists (enc dummy : List UInt8)
    (he : enc.length = 32) (hd : dummy.length ≤ maxNativeArenaBytes - 160) :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_point_decode_bytes"
        (edBytesAbi 128) #[enc, dummy] obs ∧
      edPointDecodeProc.Returns #[enc, dummy] obs ∧
      match edPointDecode enc with
      | some P => obs.rc = 1#64 ∧ obs.outs = #[extPointBytes P]
      | none => obs.rc = 0#64 ∧ obs.outs = #[extPointBytes edPointNeutral] :=
  ed25519_point_decode_exists_returns edX64Real (by decide) enc dummy he hd

theorem edX64_rfc8032_tv1_pk :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[rfc8032_tv1_h32, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv1_pk] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edX64_derive_pubkey_exists rfc8032_tv1_h32 [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_tv1_pk_ok] using houts⟩

theorem edX64_rfc8032_tv2_pk :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[rfc8032_tv2_h32, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv2_pk] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edX64_derive_pubkey_exists rfc8032_tv2_h32 [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_tv2_pk_ok] using houts⟩

theorem edX64_rfc8032_tv3_pk :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_derive_pubkey_bytes"
        (edBytesAbi 32) #[rfc8032_tv3_h32, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv3_pk] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edX64_derive_pubkey_exists rfc8032_tv3_h32 [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_tv3_pk_ok] using houts⟩

theorem edX64_rfc8032_scalar_reduce_tv1 :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_scalar_reduce_bytes"
        (edBytesAbi 32) #[rfc8032_tv1_r_hash, []] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv1_r_modL] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ :=
    edX64_scalar_reduce_exists rfc8032_tv1_r_hash [] (by decide) (by decide)
  exact ⟨obs, hret, hrc, by simpa [rfc8032_scalar_reduce_tv1_ok] using houts⟩

theorem edX64_rfc8032_scalar_muladd_tv1 :
    ∃ obs, edX64Real.image.Returns byteSem "ed25519_scalar_muladd_bytes"
        (edBytesAbi 32) #[rfc8032_tv1_k_modL, rfc8032_tv1_s ++ rfc8032_tv1_r_modL] obs ∧
      obs.rc = 1#64 ∧ obs.outs = #[rfc8032_tv1_S] := by
  obtain ⟨obs, hret, _, hrc, houts⟩ := edX64_scalar_muladd_exists
    rfc8032_tv1_k_modL (rfc8032_tv1_s ++ rfc8032_tv1_r_modL) (by decide) (by decide)
  have htake : (rfc8032_tv1_s ++ rfc8032_tv1_r_modL).take 32 = rfc8032_tv1_s := by decide
  have hdrop : (rfc8032_tv1_s ++ rfc8032_tv1_r_modL).drop 32 = rfc8032_tv1_r_modL := by decide
  exact ⟨obs, hret, hrc, by simpa [htake, hdrop, rfc8032_scalar_muladd_tv1_ok] using houts⟩

theorem edX64_all_consistent :
    (edScalarmultBaseProc.dom #[ [], [] ] = true →
      ¬QbeCallSpec ed25519Unit "ed25519_scalarmult_base_bytes" (edBytesAbi 32)
        edScalarmultBaseDom (fun _ _ => False)) ∧
    (edDerivePubkeyProc.dom #[ [], [] ] = true →
      ¬QbeCallSpec ed25519Unit "ed25519_derive_pubkey_bytes" (edBytesAbi 32)
        edDerivePubkeyDom (fun _ _ => False)) := by
  refine ⟨fun h => ed25519_consistent_of_realization edX64Real edScalarmultBaseProc rfl
      (by decide) h,
    fun h => ed25519_consistent_of_realization edX64Real edDerivePubkeyProc rfl
      (by decide) h⟩

/-! ## 2. `#assert_std3` & `collectAxioms` Kernel Audits -/

#assert_std3 edX64_abiClean
#assert_std3 edX64_ctOpClean
#assert_std3 edX64Real
#assert_std3 edX64_entries_len
#assert_std3 edX64_has_entry
#assert_std3 edX64_derive_pubkey_sound
#assert_std3 edX64_derive_pubkey_exists
#assert_std3 edX64_scalarmult_base_exists
#assert_std3 edX64_scalar_reduce_exists
#assert_std3 edX64_scalar_muladd_exists
#assert_std3 edX64_point_decode_exists
#assert_std3 edX64_rfc8032_tv1_pk
#assert_std3 edX64_rfc8032_tv2_pk
#assert_std3 edX64_rfc8032_tv3_pk
#assert_std3 edX64_rfc8032_scalar_reduce_tv1
#assert_std3 edX64_rfc8032_scalar_muladd_tv1
#assert_std3 edX64_all_consistent

run_meta do
  for thm in
      [ ``ed25519Mod_ok
      , ``ed25519Mod_doitSafe
      , ``ed25519PointAdd_correct
      , ``ed25519PointDouble_correct
      , ``ed25519EncodePoint_correct
      , ``ed25519PointDecode_correct
      , ``ed25519Scalarmult_correct
      , ``ed25519ScalarmultBase_correct
      , ``ed25519DerivePubkey_correct
      , ``ed25519ScalarReduce_correct
      , ``ed25519ScalarMuladd_correct
      , ``ed25519PointAdd_ct
      , ``ed25519PointDouble_ct
      , ``ed25519EncodePoint_ct
      , ``ed25519PointDecode_ct
      , ``ed25519Scalarmult_wp_and_ct
      , ``ed25519ScalarmultBase_ct
      , ``ed25519DerivePubkey_ct
      , ``ed25519ScalarReduce_ct
      , ``ed25519ScalarMuladd_ct
      , ``rfc8032_tv1_pk_ok
      , ``rfc8032_tv2_pk_ok
      , ``rfc8032_tv3_pk_ok
      , ``rfc8032_scalar_reduce_tv1_ok
      , ``rfc8032_scalar_muladd_tv1_ok
      ] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

/-! ## 3. Pure `Spec` `#guard` KATs & `PrintC` Sanity Checks -/

meta section

private def natToLeBytes (n : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)

private def zero32 : List UInt8 := List.replicate 32 0
private def one32 : List UInt8 := 1 :: List.replicate 31 0
private def two32 : List UInt8 := 2 :: List.replicate 31 0
private def edL32 : List UInt8 := natToLeBytes edL

#guard edScalarmultBaseSpec zero32 == edPointEncode edPointNeutral
#guard edScalarmultBaseSpec one32 == edPointEncode edPointBase
#guard edScalarmultBaseSpec two32 == edPointEncode (edPointDouble edPointBase)
#guard edScalarmultBaseSpec edL32 == edPointEncode edPointNeutral
#guard edScalarmultBaseSpec rfc8032_tv1_s == rfc8032_tv1_pk
#guard edScalarmultBaseSpec rfc8032_tv2_s == rfc8032_tv2_pk
#guard edScalarmultBaseSpec rfc8032_tv3_s == rfc8032_tv3_pk
#guard edPointDecode (edPointEncode edPointBase) == some edPointBase
#guard edPointDecode (edPointEncode edPointNeutral) == some edPointNeutral
#guard edPointDecode (1 :: List.replicate 30 0 ++ [0x80]) == none
#guard edPointDecode (0xed :: List.replicate 30 0xff ++ [0x7f]) == none

#guard (ppTModule ed25519Mod).isOk && (ppTHeader ed25519Mod).isOk
#guard (ppTModulePrefixed "ub_" "ub_" ed25519Mod).isOk
#guard (ppTModulePrefixed "c3_" "c3_" ed25519Mod).isOk

/-! ## 4. Verified Fuel-Free `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) Runtime KATs -/

private def runFiTrue (V : Verified6) (pp : PackedProg)
    (hPreOf : ∀ bs1 bs2 n, edBytesFiPre (fun _ _ => True) bs1 bs2 n → V.Pre bs1 bs2 n)
    (bs1 bs2 : List UInt8) (n : Nat) : Lean.MetaM (UInt64 × List UInt8) := do
  let ba1 : ByteArray := ⟨bs1.toArray⟩
  let ba2 : ByteArray := ⟨bs2.toArray⟩
  if h : ba1.size ≤ maxNativeArenaBytes ∧ ba2.size ≤ maxNativeArenaBytes ∧
      n ≤ maxNativeArenaBytes ∧ ba1.size + ba2.size + n < 2 ^ 32 then
    have hPre : V.Pre ba1.data.toList ba2.data.toList n :=
      hPreOf _ _ _ ⟨by simpa using h.1, by simpa using h.2.1, h.2.2.1, trivial⟩
    have hFit : ba1.size + ba2.size + n < USize.size :=
      Nat.lt_of_lt_of_le h.2.2.2 USize.le_size
    let r := runFastInterpPacked V pp ba1 ba2 n hPre hFit
    pure (r.1, r.2.data.toList)
  else
    throwError "FastInterp true bounds exceeded"

private def runFiPt (V : Verified6) (pp : PackedProg)
    (extraB : List UInt8 → List UInt8 → Bool)
    (hPreOf : ∀ bs1 bs2 n,
      edBytesFiPre (fun a b => extraB a b = true) bs1 bs2 n → V.Pre bs1 bs2 n)
    (bs1 bs2 : List UInt8) (n : Nat) : Lean.MetaM (UInt64 × List UInt8) := do
  let ba1 : ByteArray := ⟨bs1.toArray⟩
  let ba2 : ByteArray := ⟨bs2.toArray⟩
  if h : ba1.size ≤ maxNativeArenaBytes ∧ ba2.size ≤ maxNativeArenaBytes ∧
      n ≤ maxNativeArenaBytes ∧ ba1.size + ba2.size + n < 2 ^ 32 ∧
      extraB ba1.data.toList ba2.data.toList = true then
    have hPre : V.Pre ba1.data.toList ba2.data.toList n :=
      hPreOf _ _ _ ⟨by simpa using h.1, by simpa using h.2.1, h.2.2.1, h.2.2.2.2⟩
    have hFit : ba1.size + ba2.size + n < USize.size :=
      Nat.lt_of_lt_of_le h.2.2.2.1 USize.le_size
    let r := runFastInterpPacked V pp ba1 ba2 n hPre hFit
    pure (r.1, r.2.data.toList)
  else
    throwError "FastInterp point bounds/precondition exceeded"

private def assertFiEq (label : String) (got : UInt64 × List UInt8)
    (expRc : UInt64) (expOut : Option (List UInt8)) : Lean.MetaM Unit := do
  unless got.1 == expRc do
    throwError "FastInterp '{label}': got rc={got.1}, expected rc={expRc}"
  if let some want := expOut then
    unless got.2 == want do
      throwError "FastInterp '{label}': output bytes mismatch"

run_meta do
  match hC : FastInterp.compile ed25519Mod with
  | .error e => throwError "FastInterp.compile ed25519Mod failed: {repr e}"
  | .ok P =>
    let Psa := slotAlloc P
    let Pfuse := fuse Psa
    let Vsb := edVerified6From (by unfold ed25519Mod; simp [ed25519ScalarmultBaseBytesFn])
      edScalarmultBase_spec6At hC Psa rfl Pfuse rfl
    let Vdk := edVerified6From (by unfold ed25519Mod; simp [ed25519DerivePubkeyBytesFn])
      edDerivePubkey_spec6At hC Psa rfl Pfuse rfl
    let Vsr := edVerified6From (by unfold ed25519Mod; simp [ed25519ScalarReduceBytesFn])
      edScalarReduce_spec6At hC Psa rfl Pfuse rfl
    let Vsm := edVerified6From (by unfold ed25519Mod; simp [ed25519ScalarMuladdBytesFn])
      edScalarMuladd_spec6At hC Psa rfl Pfuse rfl
    let Vpd := edVerified6From (by unfold ed25519Mod; simp [ed25519PointDoubleBytesFn])
      edPointDouble_spec6At hC Psa rfl Pfuse rfl
    let Vep := edVerified6From (by unfold ed25519Mod; simp [ed25519EncodePointBytesFn])
      edEncodePoint_spec6At hC Psa rfl Pfuse rfl
    let Vpa := edVerified6From (by unfold ed25519Mod; simp [ed25519PointAddBytesFn])
      edPointAdd_spec6At hC Psa rfl Pfuse rfl
    let Vpm := edVerified6From (by unfold ed25519Mod; simp [ed25519ScalarmultBytesFn])
      edScalarmult_spec6At hC Psa rfl Pfuse rfl
    let Vdc := edVerified6From (by unfold ed25519Mod; simp [ed25519PointDecodeBytesFn])
      edPointDecode_spec6At hC Psa rfl Pfuse rfl
    let psb := Vsb.pack64; let pdk := Vdk.pack64; let psr := Vsr.pack64
    let psm := Vsm.pack64; let ppd := Vpd.pack64; let pep := Vep.pack64
    let ppa := Vpa.pack64; let ppm := Vpm.pack64; let pdc := Vdc.pack64
    unless [checkPacked Vsb.P psb, checkPacked Vdk.P pdk, checkPacked Vsr.P psr,
            checkPacked Vsm.P psm, checkPacked Vpd.P ppd, checkPacked Vep.P pep,
            checkPacked Vpa.P ppa, checkPacked Vpm.P ppm, checkPacked Vdc.P pdc].all id do
      throwError "checkPacked failed on ed25519Mod"
    -- Derive pubkey: RFC 8032 TV1/TV2/TV3 + invalid lengths
    assertFiEq "TV1 derive_pubkey"
      (← runFiTrue Vdk pdk (fun _ _ _ h => h) rfc8032_tv1_h32 [] 32) 1 (some rfc8032_tv1_pk)
    assertFiEq "TV2 derive_pubkey"
      (← runFiTrue Vdk pdk (fun _ _ _ h => h) rfc8032_tv2_h32 [] 32) 1 (some rfc8032_tv2_pk)
    assertFiEq "TV3 derive_pubkey"
      (← runFiTrue Vdk pdk (fun _ _ _ h => h) rfc8032_tv3_h32 [] 32) 1 (some rfc8032_tv3_pk)
    assertFiEq "bad derive_pubkey len31"
      (← runFiTrue Vdk pdk (fun _ _ _ h => h) (List.replicate 31 7) [] 32) 0 (some zero32)
    -- Scalarmult base: 0*B, 1*B, 2*B, L*B, TV1/TV2/TV3
    let idEnc := edPointEncode edPointNeutral
    let bEnc := edPointEncode edPointBase
    let b2Enc := edPointEncode (edPointDouble edPointBase)
    assertFiEq "0*B" (← runFiTrue Vsb psb (fun _ _ _ h => h) zero32 [] 32) 1 (some idEnc)
    assertFiEq "1*B" (← runFiTrue Vsb psb (fun _ _ _ h => h) one32 [] 32) 1 (some bEnc)
    assertFiEq "2*B" (← runFiTrue Vsb psb (fun _ _ _ h => h) two32 [] 32) 1 (some b2Enc)
    assertFiEq "L*B" (← runFiTrue Vsb psb (fun _ _ _ h => h) edL32 [] 32) 1 (some idEnc)
    assertFiEq "TV1 scalarmult_base"
      (← runFiTrue Vsb psb (fun _ _ _ h => h) rfc8032_tv1_s [] 32) 1 (some rfc8032_tv1_pk)
    assertFiEq "TV2 scalarmult_base"
      (← runFiTrue Vsb psb (fun _ _ _ h => h) rfc8032_tv2_s [] 32) 1 (some rfc8032_tv2_pk)
    assertFiEq "TV3 scalarmult_base"
      (← runFiTrue Vsb psb (fun _ _ _ h => h) rfc8032_tv3_s [] 32) 1 (some rfc8032_tv3_pk)
    assertFiEq "bad scalarmult_base len33"
      (← runFiTrue Vsb psb (fun _ _ _ h => h) (List.replicate 33 1) [] 32) 0 none
    -- Point decode (valid + non-canonical y=p + negative zero + off-curve + bad len)
    let base128 := extPointBytes edPointBase
    let id128 := extPointBytes edPointNeutral
    assertFiEq "decode Id" (← runFiTrue Vdc pdc (fun _ _ _ h => h) idEnc [] 128) 1 (some id128)
    assertFiEq "decode B" (← runFiTrue Vdc pdc (fun _ _ _ h => h) bEnc [] 128) 1 (some base128)
    assertFiEq "decode TV1_pk"
      (← runFiTrue Vdc pdc (fun _ _ _ h => h) rfc8032_tv1_pk [] 128) 1
      (edPointDecode rfc8032_tv1_pk |>.map extPointBytes)
    assertFiEq "decode bad y=p"
      (← runFiTrue Vdc pdc (fun _ _ _ h => h) (0xed :: List.replicate 30 0xff ++ [0x7f]) [] 128)
      0 (some id128)
    assertFiEq "decode bad x=0 sign=1"
      (← runFiTrue Vdc pdc (fun _ _ _ h => h) (1 :: List.replicate 30 0 ++ [0x80]) [] 128)
      0 (some id128)
    assertFiEq "decode bad off-curve"
      (← runFiTrue Vdc pdc (fun _ _ _ h => h) (2 :: List.replicate 31 0) [] 128)
      0 (some id128)
    assertFiEq "decode bad len31"
      (← runFiTrue Vdc pdc (fun _ _ _ h => h) (List.replicate 31 0) [] 128) 0 none
    -- Point double, encode, add, scalarmult
    let hPt1 : ∀ bs1 bs2 n,
        edBytesFiPre (fun a _ => pointBytesArgOkB a = true) bs1 bs2 n →
        Vpd.Pre bs1 bs2 n := fun _ _ _ ⟨h0, h1, hn, hex⟩ => ⟨h0, h1, hn, pointBytesArgOk_of_B hex⟩
    let hEp : ∀ bs1 bs2 n,
        edBytesFiPre (fun a _ => pointBytesArgOkB a = true) bs1 bs2 n →
        Vep.Pre bs1 bs2 n := hPt1
    let hPa : ∀ bs1 bs2 n,
        edBytesFiPre (fun a b => (pointBytesArgOkB a && pointBytesArgOkB b) = true) bs1 bs2 n →
        Vpa.Pre bs1 bs2 n := fun _ _ _ ⟨h0, h1, hn, hex⟩ => by
      dsimp only at hex
      rw [Bool.and_eq_true] at hex
      exact ⟨h0, h1, hn, pointBytesArgOk_of_B hex.1, pointBytesArgOk_of_B hex.2⟩
    let hPm : ∀ bs1 bs2 n,
        edBytesFiPre (fun _ b => pointBytesArgOkB b = true) bs1 bs2 n →
        Vpm.Pre bs1 bs2 n := fun _ _ _ ⟨h0, h1, hn, hex⟩ => ⟨h0, h1, hn, pointBytesArgOk_of_B hex⟩
    let rDbl ← runFiPt Vpd ppd (fun a _ => pointBytesArgOkB a) hPt1 base128 [] 128
    let rAdd ← runFiPt Vpa ppa (fun a b => pointBytesArgOkB a && pointBytesArgOkB b)
      hPa base128 base128 128
    let rMul2 ← runFiPt Vpm ppm (fun _ b => pointBytesArgOkB b) hPm two32 base128 128
    let rMulL ← runFiPt Vpm ppm (fun _ b => pointBytesArgOkB b) hPm edL32 base128 128
    assertFiEq "point_double(B)" rDbl 1 (some (extPointBytes (edPointDouble edPointBase)))
    assertFiEq "point_add(B,B)" rAdd 1 (some (extPointBytes (edPointAdd edPointBase edPointBase)))
    assertFiEq "scalarmult(2,B)" rMul2 1 (some (extPointBytes (edScalarmult 2 edPointBase)))
    assertFiEq "scalarmult(L,B)" rMulL 1 (some (extPointBytes (edScalarmult edL edPointBase)))
    assertFiEq "encode(double(B))"
      (← runFiPt Vep pep (fun a _ => pointBytesArgOkB a) hEp rDbl.2 [] 32) 1 (some b2Enc)
    assertFiEq "encode(add(B,B))"
      (← runFiPt Vep pep (fun a _ => pointBytesArgOkB a) hEp rAdd.2 [] 32) 1 (some b2Enc)
    assertFiEq "encode(2*B)"
      (← runFiPt Vep pep (fun a _ => pointBytesArgOkB a) hEp rMul2.2 [] 32) 1 (some b2Enc)
    assertFiEq "encode(L*B)"
      (← runFiPt Vep pep (fun a _ => pointBytesArgOkB a) hEp rMulL.2 [] 32) 1 (some idEnc)
    -- Scalar mod L arithmetic: reduce & muladd
    assertFiEq "TV1 scalar_reduce"
      (← runFiTrue Vsr psr (fun _ _ _ h => h) rfc8032_tv1_r_hash [] 32)
      1 (some rfc8032_tv1_r_modL)
    assertFiEq "TV2 scalar_reduce"
      (← runFiTrue Vsr psr (fun _ _ _ h => h) rfc8032_tv2_r_hash [] 32)
      1 (some rfc8032_tv2_r_modL)
    assertFiEq "L scalar_reduce"
      (← runFiTrue Vsr psr (fun _ _ _ h => h) (edL32 ++ zero32) [] 32) 1 (some zero32)
    assertFiEq "bad scalar_reduce len63"
      (← runFiTrue Vsr psr (fun _ _ _ h => h) (List.replicate 63 1) [] 32) 0 none
    assertFiEq "TV1 scalar_muladd"
      (← runFiTrue Vsm psm (fun _ _ _ h => h)
        rfc8032_tv1_k_modL (rfc8032_tv1_s ++ rfc8032_tv1_r_modL) 32) 1 (some rfc8032_tv1_S)
    assertFiEq "TV2 scalar_muladd"
      (← runFiTrue Vsm psm (fun _ _ _ h => h)
        rfc8032_tv2_k_modL (rfc8032_tv2_s ++ rfc8032_tv2_r_modL) 32) 1 (some rfc8032_tv2_S)
    assertFiEq "bad scalar_muladd len63"
      (← runFiTrue Vsm psm (fun _ _ _ h => h) zero32 (List.replicate 63 0) 32) 0 none

/-! ## 5. Native x86-64 + `PrintC` UBSan + `clang -O3` Parity & Pinned Cycles/Op Benchmark -/

private def edHarnessHdrC : String :=
  "#define _GNU_SOURCE\n" ++
  "#include <sched.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#define DECL_ED(pfx) \\\n" ++
  "  void pfx##ed25519_point_add(uint64_t,uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_point_double(uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_encode_point(uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_point_decode(uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_scalarmult(uint64_t,uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_scalarmult_base(uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_derive_pubkey(uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_scalar_reduce(uint64_t,uint64_t); \\\n" ++
  "  void pfx##ed25519_scalar_muladd(uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_scalarmult_base_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_derive_pubkey_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_point_double_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_encode_point_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_scalar_reduce_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_point_add_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_scalarmult_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_point_decode_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t); \\\n" ++
  "  uint64_t pfx##ed25519_scalar_muladd_bytes( \\\n" ++
  "    uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "DECL_ED() DECL_ED(ub_) DECL_ED(c3_)\n" ++
  "static int hex_val(char c) {\n" ++
  "  if (c >= '0' && c <= '9') return c - '0';\n" ++
  "  if (c >= 'a' && c <= 'f') return c - 'a' + 10;\n" ++
  "  if (c >= 'A' && c <= 'F') return c - 'A' + 10;\n" ++
  "  return 0;\n" ++
  "}\n" ++
  "static size_t unhex(const char *s, uint8_t *out) {\n" ++
  "  size_t n = strlen(s) / 2;\n" ++
  "  for (size_t i = 0; i < n; i++)\n" ++
  "    out[i] = (uint8_t)((hex_val(s[2*i]) << 4) | hex_val(s[2*i+1]));\n" ++
  "  return n;\n" ++
  "}\n" ++
  "static inline uint64_t rdtsc_begin(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"lfence\\n\\trdtsc\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "}\n" ++
  "static inline uint64_t rdtsc_end(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"rdtscp\\n\\tlfence\"\n" ++
  "    : \"=a\"(lo), \"=d\"(hi) :: \"rcx\", \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n" ++
  "}\n" ++
  "static int cmp_u64(const void *a, const void *b) {\n" ++
  "  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;\n" ++
  "  return (x > y) - (x < y);\n" ++
  "}\n"

private def edHarnessKatsC : String :=
  "typedef uint64_t (*ed_bytes_fn)(\n" ++
  "  uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "static int cmp_3ways(ed_bytes_fn f1, ed_bytes_fn f2, ed_bytes_fn f3,\n" ++
  "    const uint8_t *i0, size_t n0, const uint8_t *i1, size_t n1,\n" ++
  "    size_t outn, uint64_t exp_rc, const uint8_t *exp_out) {\n" ++
  "  uint8_t b0[256]={0}, b1[256]={0}, o1[256]={0}, o2[256]={0}, o3[256]={0};\n" ++
  "  uint8_t *p0 = b0 + 3, *p1 = b1 + 5, *q1 = o1 + 1, *q2 = o2 + 3, *q3 = o3 + 7;\n" ++
  "  if (n0 > 0) memcpy(p0, i0, n0); if (n1 > 0) memcpy(p1, i1, n1);\n" ++
  "  uint64_t r1 = f1((uint64_t)p0,n0,(uint64_t)p1,n1,(uint64_t)q1,outn);\n" ++
  "  uint64_t r2 = f2((uint64_t)p0,n0,(uint64_t)p1,n1,(uint64_t)q2,outn);\n" ++
  "  uint64_t r3 = f3((uint64_t)p0,n0,(uint64_t)p1,n1,(uint64_t)q3,outn);\n" ++
  "  if (r1 != exp_rc || r2 != exp_rc || r3 != exp_rc) return 0;\n" ++
  "  if (memcmp(q1, q2, outn) != 0 || memcmp(q1, q3, outn) != 0) return 0;\n" ++
  "  if (exp_out && memcmp(q1, exp_out, outn) != 0) return 0;\n" ++
  "  return 1;\n" ++
  "}\n" ++
  "static int run_all_kats(void) {\n" ++
  "  uint8_t h1[32],s1[32],pk1[32],rh1[64],r1[32],k1[32],S1[32];\n" ++
  "  uint8_t h2[32],s2[32],pk2[32],rh2[64],r2[32],k2[32],S2[32];\n" ++
  "  uint8_t h3[32],s3[32],pk3[32],sr1[64],sr2[64];\n" ++
  "  unhex(\"357c83864f2833cb427a2ef1c00a013cfdff2768d980c0a3a520f006904de90f\", h1);\n" ++
  "  unhex(\"307c83864f2833cb427a2ef1c00a013cfdff2768d980c0a3a520f006904de94f\", s1);\n" ++
  "  unhex(\"d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a\", pk1);\n" ++
  "  unhex(\"b6b19cd8e0426f5983fa112d89a143aa97dab8bc5deb8d5b6253c928b65272f4\"\n" ++
  "        \"044098c2a990039cde5b6a4818df0bfb6e40dc5dee54248032962323e701352d\", rh1);\n" ++
  "  unhex(\"f38907308c893deaf244787db4af53682249107418afc2edc58f75ac58a07404\", r1);\n" ++
  "  unhex(\"86eabc8e4c96193d290504e7c600df6cf8d8256131ec2c138a3e7e162e525404\", k1);\n" ++
  "  unhex(\"5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b\", S1);\n" ++
  "  unhex(\"6ebd9ed75882d52815a97585caf4790a7f6c6b3b7f821c5e259a24b02e502e11\", h2);\n" ++
  "  unhex(\"68bd9ed75882d52815a97585caf4790a7f6c6b3b7f821c5e259a24b02e502e51\", s2);\n" ++
  "  unhex(\"3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c\", pk2);\n" ++
  "  unhex(\"d3ed2599eb78018fb16df36634c8cc5c5925536d258f8d676a750a5f62bf0ce3\"\n" ++
  "        \"96d4e16dc701d63e8b001bcb902f27b75bca8583c34deaf31a373cdf12d0714f\", rh2);\n" ++
  "  unhex(\"8fbfff709903dbcc23af59ab09657ea6697185a1b5072a52c83a5d9edb2e3308\", r2);\n" ++
  "  unhex(\"b376577bd8d2f8126988cfeb185170fb810eafc8a14e0b11104552f607e35c03\", k2);\n" ++
  "  unhex(\"085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00\", S2);\n" ++
  "  unhex(\"909a8b755ed902849023a55b15c23d11ba4d7f4ec5c2f51b1325a181991ea99c\", h3);\n" ++
  "  unhex(\"909a8b755ed902849023a55b15c23d11ba4d7f4ec5c2f51b1325a181991ea95c\", s3);\n" ++
  "  unhex(\"fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025\", pk3);\n" ++
  "  memcpy(sr1, s1, 32); memcpy(sr1+32, r1, 32);\n" ++
  "  memcpy(sr2, s2, 32); memcpy(sr2+32, r2, 32);\n" ++
  "  if (!cmp_3ways(ed25519_derive_pubkey_bytes,ub_ed25519_derive_pubkey_bytes,\n" ++
  "    c3_ed25519_derive_pubkey_bytes, h1,32,h1,0,32,1,pk1)) return 1;\n" ++
  "  if (!cmp_3ways(ed25519_derive_pubkey_bytes,ub_ed25519_derive_pubkey_bytes,\n" ++
  "    c3_ed25519_derive_pubkey_bytes, h2,32,h2,0,32,1,pk2)) return 2;\n" ++
  "  if (!cmp_3ways(ed25519_derive_pubkey_bytes,ub_ed25519_derive_pubkey_bytes,\n" ++
  "    c3_ed25519_derive_pubkey_bytes, h3,32,h3,0,32,1,pk3)) return 3;\n" ++
  "  if (!cmp_3ways(ed25519_scalarmult_base_bytes,ub_ed25519_scalarmult_base_bytes,\n" ++
  "    c3_ed25519_scalarmult_base_bytes, s1,32,s1,0,32,1,pk1)) return 4;\n" ++
  "  if (!cmp_3ways(ed25519_scalarmult_base_bytes,ub_ed25519_scalarmult_base_bytes,\n" ++
  "    c3_ed25519_scalarmult_base_bytes, s2,32,s2,0,32,1,pk2)) return 5;\n" ++
  "  if (!cmp_3ways(ed25519_scalarmult_base_bytes,ub_ed25519_scalarmult_base_bytes,\n" ++
  "    c3_ed25519_scalarmult_base_bytes, s3,32,s3,0,32,1,pk3)) return 6;\n" ++
  "  if (!cmp_3ways(ed25519_scalar_reduce_bytes,ub_ed25519_scalar_reduce_bytes,\n" ++
  "    c3_ed25519_scalar_reduce_bytes, rh1,64,rh1,0,32,1,r1)) return 7;\n" ++
  "  if (!cmp_3ways(ed25519_scalar_reduce_bytes,ub_ed25519_scalar_reduce_bytes,\n" ++
  "    c3_ed25519_scalar_reduce_bytes, rh2,64,rh2,0,32,1,r2)) return 8;\n" ++
  "  if (!cmp_3ways(ed25519_scalar_muladd_bytes,ub_ed25519_scalar_muladd_bytes,\n" ++
  "    c3_ed25519_scalar_muladd_bytes, k1,32,sr1,64,32,1,S1)) return 9;\n" ++
  "  if (!cmp_3ways(ed25519_scalar_muladd_bytes,ub_ed25519_scalar_muladd_bytes,\n" ++
  "    c3_ed25519_scalar_muladd_bytes, k2,32,sr2,64,32,1,S2)) return 10;\n" ++
  "  uint8_t enc_B[32], enc_2B[32], enc_id[32];\n" ++
  "  unhex(\"5866666666666666666666666666666666666666666666666666666666666666\", enc_B);\n" ++
  "  unhex(\"c9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022\", enc_2B);\n" ++
  "  memset(enc_id, 0, 32); enc_id[0] = 1;\n" ++
  "  uint8_t ptB[128], pt2B[128], pt2B_add[128], pt_out[128];\n" ++
  "  if (ed25519_point_decode_bytes((uint64_t)enc_B,32,(uint64_t)enc_B,0,\n" ++
  "    (uint64_t)ptB,128) != 1) return 11;\n" ++
  "  if (!cmp_3ways(ed25519_point_decode_bytes,ub_ed25519_point_decode_bytes,\n" ++
  "    c3_ed25519_point_decode_bytes, enc_B,32,enc_B,0,128,1,ptB)) return 12;\n" ++
  "  if (!cmp_3ways(ed25519_encode_point_bytes,ub_ed25519_encode_point_bytes,\n" ++
  "    c3_ed25519_encode_point_bytes, ptB,128,ptB,0,32,1,enc_B)) return 13;\n" ++
  "  if (!cmp_3ways(ed25519_point_double_bytes,ub_ed25519_point_double_bytes,\n" ++
  "    c3_ed25519_point_double_bytes, ptB,128,ptB,0,128,1,NULL)) return 14;\n" ++
  "  ed25519_point_double_bytes((uint64_t)ptB,128,(uint64_t)ptB,0,(uint64_t)pt2B,128);\n" ++
  "  if (!cmp_3ways(ed25519_encode_point_bytes,ub_ed25519_encode_point_bytes,\n" ++
  "    c3_ed25519_encode_point_bytes, pt2B,128,pt2B,0,32,1,enc_2B)) return 15;\n" ++
  "  if (!cmp_3ways(ed25519_point_add_bytes,ub_ed25519_point_add_bytes,\n" ++
  "    c3_ed25519_point_add_bytes, ptB,128,ptB,128,128,1,NULL)) return 16;\n" ++
  "  ed25519_point_add_bytes((uint64_t)ptB,128,(uint64_t)ptB,128,(uint64_t)pt2B_add,128);\n" ++
  "  if (!cmp_3ways(ed25519_encode_point_bytes,ub_ed25519_encode_point_bytes,\n" ++
  "    c3_ed25519_encode_point_bytes, pt2B_add,128,pt2B_add,0,32,1,enc_2B)) return 24;\n" ++
  "  uint8_t two[32]={2}; uint8_t pt2B_mul[128];\n" ++
  "  if (!cmp_3ways(ed25519_scalarmult_bytes,ub_ed25519_scalarmult_bytes,\n" ++
  "    c3_ed25519_scalarmult_bytes, two,32,ptB,128,128,1,NULL)) return 17;\n" ++
  "  ed25519_scalarmult_bytes((uint64_t)two,32,(uint64_t)ptB,128,(uint64_t)pt2B_mul,128);\n" ++
  "  if (!cmp_3ways(ed25519_encode_point_bytes,ub_ed25519_encode_point_bytes,\n" ++
  "    c3_ed25519_encode_point_bytes, pt2B_mul,128,pt2B_mul,0,32,1,enc_2B)) return 25;\n" ++
  "  uint8_t bad_y[32], neg0[32]={1}, offc[32]={2}; memset(bad_y, 0xff, 32);\n" ++
  "  bad_y[0] = 0xed; bad_y[31] = 0x7f; neg0[31] = 0x80;\n" ++
  "  if (!cmp_3ways(ed25519_point_decode_bytes,ub_ed25519_point_decode_bytes,\n" ++
  "    c3_ed25519_point_decode_bytes, bad_y,32,bad_y,0,128,0,NULL)) return 18;\n" ++
  "  if (!cmp_3ways(ed25519_point_decode_bytes,ub_ed25519_point_decode_bytes,\n" ++
  "    c3_ed25519_point_decode_bytes, neg0,32,neg0,0,128,0,NULL)) return 19;\n" ++
  "  if (!cmp_3ways(ed25519_point_decode_bytes,ub_ed25519_point_decode_bytes,\n" ++
  "    c3_ed25519_point_decode_bytes, offc,32,offc,0,128,0,NULL)) return 20;\n" ++
  "  if (!cmp_3ways(ed25519_derive_pubkey_bytes,ub_ed25519_derive_pubkey_bytes,\n" ++
  "    c3_ed25519_derive_pubkey_bytes, h1,31,h1,0,32,0,NULL)) return 21;\n" ++
  "  if (!cmp_3ways(ed25519_scalar_reduce_bytes,ub_ed25519_scalar_reduce_bytes,\n" ++
  "    c3_ed25519_scalar_reduce_bytes, rh1,63,rh1,0,32,0,NULL)) return 22;\n" ++
  "  if (!cmp_3ways(ed25519_scalar_muladd_bytes,ub_ed25519_scalar_muladd_bytes,\n" ++
  "    c3_ed25519_scalar_muladd_bytes, k1,32,sr1,63,32,0,NULL)) return 23;\n" ++
  "  uint64_t rng = 0x9e3779b97f4a7c15ULL;\n" ++
  "  uint8_t rb[128], ptA[128];\n" ++
  "  for (int it = 0; it < 64; it++) {\n" ++
  "    for (int j = 0; j < 128; j++) {\n" ++
  "      rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;\n" ++
  "      rb[j] = (uint8_t)((rng * 0x2545F4914F6CDD1DULL) >> 56);\n" ++
  "    }\n" ++
  "    if (!cmp_3ways(ed25519_derive_pubkey_bytes,ub_ed25519_derive_pubkey_bytes,\n" ++
  "      c3_ed25519_derive_pubkey_bytes, rb,32,rb,0,32,1,NULL)) return 30;\n" ++
  "    if (!cmp_3ways(ed25519_scalarmult_base_bytes,ub_ed25519_scalarmult_base_bytes,\n" ++
  "      c3_ed25519_scalarmult_base_bytes, rb,32,rb,0,32,1,NULL)) return 31;\n" ++
  "    if (!cmp_3ways(ed25519_scalar_reduce_bytes,ub_ed25519_scalar_reduce_bytes,\n" ++
  "      c3_ed25519_scalar_reduce_bytes, rb,64,rb,0,32,1,NULL)) return 32;\n" ++
  "    if (!cmp_3ways(ed25519_scalar_muladd_bytes,ub_ed25519_scalar_muladd_bytes,\n" ++
  "      c3_ed25519_scalar_muladd_bytes, rb,32,rb+32,64,32,1,NULL)) return 33;\n" ++
  "    ed25519_scalarmult_bytes((uint64_t)rb,32,(uint64_t)ptB,128,(uint64_t)ptA,128);\n" ++
  "    if (!cmp_3ways(ed25519_point_double_bytes,ub_ed25519_point_double_bytes,\n" ++
  "      c3_ed25519_point_double_bytes, ptA,128,ptA,0,128,1,NULL)) return 34;\n" ++
  "    if (!cmp_3ways(ed25519_point_add_bytes,ub_ed25519_point_add_bytes,\n" ++
  "      c3_ed25519_point_add_bytes, ptA,128,pt2B,128,128,1,NULL)) return 35;\n" ++
  "    if (!cmp_3ways(ed25519_encode_point_bytes,ub_ed25519_encode_point_bytes,\n" ++
  "      c3_ed25519_encode_point_bytes, ptA,128,ptA,0,32,1,NULL)) return 36;\n" ++
  "    uint64_t drc = ed25519_point_decode_bytes((uint64_t)rb,32,(uint64_t)rb,0,\n" ++
  "      (uint64_t)pt_out,128);\n" ++
  "    if (!cmp_3ways(ed25519_point_decode_bytes,ub_ed25519_point_decode_bytes,\n" ++
  "      c3_ed25519_point_decode_bytes, rb,32,rb,0,128,drc,pt_out)) return 37;\n" ++
  "  }\n" ++
  "  return 0;\n" ++
  "}\n"

private def edHarnessBenchC : String :=
  "#define BENCH_OP(idx, niters, stmt_q, stmt_c) \\\n" ++
  "  for (int tr = 0; tr < TRIALS; tr++) { \\\n" ++
  "    uint64_t t0 = rdtsc_begin(); \\\n" ++
  "    for (int i = 0; i < (niters); i++) { stmt_q; } \\\n" ++
  "    tq[idx][tr] = rdtsc_end() - t0; \\\n" ++
  "    t0 = rdtsc_begin(); \\\n" ++
  "    for (int i = 0; i < (niters); i++) { stmt_c; } \\\n" ++
  "    tc[idx][tr] = rdtsc_end() - t0; \\\n" ++
  "  }\n" ++
  "int main(void) {\n" ++
  "  cpu_set_t mask; CPU_ZERO(&mask); CPU_SET(0, &mask);\n" ++
  "  (void)sched_setaffinity(0, sizeof(mask), &mask);\n" ++
  "  int rc = run_all_kats();\n" ++
  "  if (rc != 0) { fprintf(stderr, \"KAT/fuzz failure rc=%d\\n\", rc); return rc; }\n" ++
  "  uint8_t h32[32]={0x35}, s32[32]={0x30}, pk[32]={0}, pk_c[32]={0};\n" ++
  "  uint8_t sc64[64]={0xb6}, k32[32]={0x86}, a32[32]={0x30}, r32[32]={0xf3};\n" ++
  "  uint8_t encB[32]; memset(encB, 0x66, 32); encB[0] = 0x58;\n" ++
  "  uint64_t ptA[16]={0}, ptB[16]={0}, ptO[16]={0};\n" ++
  "  ed25519_point_decode((uint64_t)ptB, (uint64_t)encB);\n" ++
  "  ed25519_point_double((uint64_t)ptA, (uint64_t)ptB);\n" ++
  "  const int TRIALS = 9;\n" ++
  "  uint64_t tq[9][9], tc[9][9];\n" ++
  "  for (int w = 0; w < 16; w++) {\n" ++
  "    ed25519_derive_pubkey((uint64_t)pk, (uint64_t)h32);\n" ++
  "    c3_ed25519_derive_pubkey((uint64_t)pk_c, (uint64_t)h32);\n" ++
  "    ed25519_point_add((uint64_t)ptO, (uint64_t)ptA, (uint64_t)ptB);\n" ++
  "  }\n" ++
  "  BENCH_OP(0, 64, { ed25519_derive_pubkey((uint64_t)pk,(uint64_t)h32); h32[0]^=pk[0]; },\n" ++
  "    { c3_ed25519_derive_pubkey((uint64_t)pk_c,(uint64_t)h32); h32[0]^=pk_c[0]; })\n" ++
  "  BENCH_OP(1, 64, { ed25519_scalarmult_base((uint64_t)pk,(uint64_t)s32); s32[0]^=pk[0]; },\n" ++
  "    { c3_ed25519_scalarmult_base((uint64_t)pk_c,(uint64_t)s32); s32[0]^=pk_c[0]; })\n" ++
  "  BENCH_OP(2, 32, { ed25519_scalarmult((uint64_t)ptO,(uint64_t)s32,(uint64_t)ptB); " ++
  "s32[0]^=(uint8_t)ptO[0]; },\n" ++
  "    { c3_ed25519_scalarmult((uint64_t)ptO,(uint64_t)s32,(uint64_t)ptB); " ++
  "s32[0]^=(uint8_t)ptO[0]; })\n" ++
  "  BENCH_OP(3, 512, { ed25519_point_add((uint64_t)ptO,(uint64_t)ptA,(uint64_t)ptB); " ++
  "ptA[0]^=ptO[0]&1; },\n" ++
  "    { c3_ed25519_point_add((uint64_t)ptO,(uint64_t)ptA,(uint64_t)ptB); " ++
  "ptA[0]^=ptO[0]&1; })\n" ++
  "  BENCH_OP(4, 512, { ed25519_point_double((uint64_t)ptO,(uint64_t)ptA); " ++
  "ptA[0]^=ptO[0]&1; },\n" ++
  "    { c3_ed25519_point_double((uint64_t)ptO,(uint64_t)ptA); ptA[0]^=ptO[0]&1; })\n" ++
  "  BENCH_OP(5, 256, { ed25519_encode_point((uint64_t)pk,(uint64_t)ptB); " ++
  "ptB[0]^=pk[0]&1; },\n" ++
  "    { c3_ed25519_encode_point((uint64_t)pk_c,(uint64_t)ptB); ptB[0]^=pk_c[0]&1; })\n" ++
  "  BENCH_OP(6, 256, { ed25519_point_decode((uint64_t)ptO,(uint64_t)encB); " ++
  "encB[1]^=(uint8_t)(ptO[0]&1); },\n" ++
  "    { c3_ed25519_point_decode((uint64_t)ptO,(uint64_t)encB); " ++
  "encB[1]^=(uint8_t)(ptO[0]&1); })\n" ++
  "  BENCH_OP(7, 1024, { ed25519_scalar_reduce((uint64_t)r32,(uint64_t)sc64); " ++
  "sc64[0]^=r32[0]; },\n" ++
  "    { c3_ed25519_scalar_reduce((uint64_t)r32,(uint64_t)sc64); sc64[0]^=r32[0]; })\n" ++
  "  BENCH_OP(8, 1024, { ed25519_scalar_muladd((uint64_t)r32,(uint64_t)k32," ++
  "(uint64_t)a32,(uint64_t)s32); s32[0]^=r32[0]; },\n" ++
  "    { c3_ed25519_scalar_muladd((uint64_t)r32,(uint64_t)k32," ++
  "(uint64_t)a32,(uint64_t)s32); s32[0]^=r32[0]; })\n" ++
  "  const char *nms[9] = {\"derive_pubkey\",\"scalarmult_base\",\"scalarmult\"," ++
  "\"point_add\",\"point_double\",\"encode_point\",\"point_decode\"," ++
  "\"scalar_reduce\",\"scalar_muladd\"};\n" ++
  "  const double its[9] = {64,64,32,512,512,256,256,1024,1024};\n" ++
  "  for (int j = 0; j < 9; j++) {\n" ++
  "    qsort(tq[j], TRIALS, 8, cmp_u64); qsort(tc[j], TRIALS, 8, cmp_u64);\n" ++
  "    printf(\"BENCH ed25519_%s LeanQbe=%.0f cyc | clang-O3=%.0f cyc (%.2fx)\\n\",\n" ++
  "      nms[j], tq[j][4]/its[j], tc[j][4]/its[j], (double)tq[j][4]/(double)tc[j][4]);\n" ++
  "  }\n" ++
  "  return (pk[0]==0xff && ptO[0]==0xff && r32[0]==0xff) ? 99 : 0;\n" ++
  "}\n"

private def runCmdChecked (label cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed ({out.exitCode}): {out.stderr}"
  return out.stdout

#eval show IO Unit from do
  let ubSrc ← match ppTModulePrefixed "ub_" "ub_" ed25519Mod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModulePrefixed ub_ failed: {e}"
  let c3Src ← match ppTModulePrefixed "c3_" "c3_" ed25519Mod with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"ppTModulePrefixed c3_ failed: {e}"
  let flatFns := edFlatSeg.flatFns
  let hints := flatFns.map fun f =>
    spillHintsFn x64Target.toIsa (midStageFlat x64LegalTarget (earlyOptFlat f)).toFn
  let x64Code ← match compileModuleFlat x64Target.toIsa x64LegalTarget
      x64Target.frame.raBytes [] [] 0 flatFns hints with
    | .ok (p, _) => pure p
    | .error e => throw <| IO.userError s!"compileModuleFlat x64 failed: {e}"
  let asmSrc := ".text\n" ++
    String.join (flatFns.map fun f => s!".globl {f.name}\n") ++
    LeanQbe.T.Amd64.toATTAligned x64Code ++ "\n"
  let appClang := (← IO.appDir) / "clang"
  let clangCmd := if (← appClang.pathExists) then appClang.toString else "clang"
  let gccInc := (← runCmdChecked "cc include" "cc" #["--print-file-name=include"])
    |>.trimAscii.toString
  IO.FS.withTempDir fun dir => do
    let asmPath := dir / "leanqbe_ed25519.s"
    let ubPath  := dir / "ubsan_ed25519.c"
    let c3Path  := dir / "o3_ed25519.c"
    let drvPath := dir / "driver.c"
    let ubObj   := dir / "ubsan_ed25519.o"
    let c3Obj   := dir / "o3_ed25519.o"
    let binPath := dir / "ed25519_kat_bench"
    IO.FS.writeFile asmPath asmSrc
    IO.FS.writeFile ubPath ubSrc
    IO.FS.writeFile c3Path c3Src
    IO.FS.writeFile drvPath (edHarnessHdrC ++ edHarnessKatsC ++ edHarnessBenchC)
    discard <| runCmdChecked "clang UBSan compile" "timeout"
      #["30", clangCmd, "-isystem", gccInc, "-std=c99", "-O1",
        "-fsanitize=undefined,signed-integer-overflow,shift", "-fsanitize-trap=all",
        "-ILeanQbe/T/Runtime", "-c", ubPath.toString, "-o", ubObj.toString]
    discard <| runCmdChecked "clang -O3 compile" "timeout"
      #["30", clangCmd, "-isystem", gccInc, "-std=c99", "-O3",
        "-ILeanQbe/T/Runtime", "-c", c3Path.toString, "-o", c3Obj.toString]
    discard <| runCmdChecked "cc link+UBSan" "timeout"
      #["30", "cc", "-O2", "-fsanitize=undefined,signed-integer-overflow,shift",
        "-fno-sanitize-recover=all", "-o", binPath.toString, drvPath.toString,
        asmPath.toString, ubObj.toString, c3Obj.toString]
    let benchOut ← runCmdChecked "native x86-64 KAT+UBSan+bench" "timeout"
      #["60", binPath.toString]
    IO.println benchOut.trimAscii.toString

end

end LeanQbeTest.T.Ed25519Test
