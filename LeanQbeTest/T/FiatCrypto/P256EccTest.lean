module

import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Program
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Proofs
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc
import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.PrintC
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
meta import LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc
meta import LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# NIST P-256 ECC Dual-Arch `byteSem`, DOIT, Official KATs, `FastInterp`, UBSan & Cycles/Op

Leaf test module (all-private imports per M6, `<= std3`):
1. **Dual-arch `byteSem` composition (`p256EccDualCert`)**: simultaneous x86-64 & AArch64
   `CodeImage.Spec`, byte-for-byte cross-architecture agreement (`obsX = obsA`), `abiClean`,
   Intel DOIT / Arm `FEAT_DIT`, branchless field core, and IR `0`-branch check on
   `p256_point_neg`, `p256_point_double`, and `p256_point_add`.
2. **Verified `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`)**: `p256Ecc_spec6At`,
   `p256Ecc_fastinterp_eq_spec`, `p256Ecc_fastinterp_reject_invalid`, executed across
   NIST P-256 `1G, 2G, 3G, 4G, 0G, (n-1)G, nG, (n+1)G`, RFC 5903 §8.1 Group 19,
   Wycheproof `ecdh_secp256r1_test.json` tcId 1, and negative length/range rejection tests.
3. **W^X-`mmap` of `byteSem`-verified x86-64 `CodeImage.text` + `PrintC` C99 UBSan parity +
   pinned serialized `rdtsc` cycles/op benchmark**: tests `p256_point_double`, `p256_point_add`,
   `p256_point_neg`, `p256_fe_inv`, `p256_scalarmult`, and `p256_scalarmult_bytes` (including
   in-place aliasing, point-at-infinity edge cases, and official KATs), and measures cycles/op
   vs `clang -O3 -march=native` (`PrintC` C99) and OpenSSL `prime256v1`.
4. **Strict `#assert_std3` guards** across every headline theorem in `CurveMath`, `Proofs`,
   `Cert`, `Amd64.NativeP256Ecc`, `Arm64.NativeP256Ecc`, and `FastInterp`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.P256EccTest

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.FastInterp
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.FiatCrypto.P256Ecc

private abbrev X64P256Ecc   := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.x64ByteSem
private abbrev Arm64P256Ecc := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.arm64ByteSem

/-! ## 1. Closed Dual-Arch (`x86-64` & `AArch64`) `byteSem` Composition & DOIT Audits -/

private def p256EccDualCert : DualArchP256EccCert X64P256Ecc Arm64P256Ecc where
  hx64Arch    := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.x64ByteSem_arch
  harm64Arch  := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.arm64ByteSem_arch
  x64Real     := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal
  arm64Real   := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal
  hx64Bytes   := by
    rw [LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal_exports]; decide
  harm64Bytes := by
    rw [LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal_exports]; decide

private theorem p256Ecc_dual_spec :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccCodeImage.Spec X64P256Ecc
      p256ScalarmultDom "p256_scalarmult_bytes" p256ScalarmultAbi p256ScalarmultPost ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccCodeImage.Spec Arm64P256Ecc
      p256ScalarmultDom "p256_scalarmult_bytes" p256ScalarmultAbi p256ScalarmultPost := by
  have h := p256EccDualCert.dual_spec
  simpa [p256EccDualCert, LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal_image,
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal_image] using h

private theorem p256Ecc_dual_cross_arch_eq {ins : NativeInputs}
    (hdom : p256ScalarmultDom ins = true) {obsX obsA : NativeObs}
    (hrX : LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccCodeImage.Returns
      X64P256Ecc "p256_scalarmult_bytes" p256ScalarmultAbi ins obsX)
    (hrA : LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccCodeImage.Returns
      Arm64P256Ecc "p256_scalarmult_bytes" p256ScalarmultAbi ins obsA) :
    obsX = obsA ∧ p256ScalarmultPost ins obsX :=
  p256EccDualCert.cross_arch_eq hdom
    (by simpa [p256EccDualCert,
      LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal_image] using hrX)
    (by simpa [p256EccDualCert,
      LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal_image] using hrA)

private theorem p256Ecc_dual_doit_and_branchless :
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccX64AbiClean = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccX64DoitSafe = true ∧
    LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccX64FieldBranchless = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccArm64AbiClean = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccArm64DoitSafe = true ∧
    LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccArm64FieldBranchless = true ∧
    p256EccMod.fns.all fnIsDoitSafe = true :=
  ⟨LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_x64_abiClean,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_x64_doit_syntactic,
   LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_x64_field_branchless,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_arm64_abiClean,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_arm64_doit_syntactic,
   LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_arm64_field_branchless,
   p256EccMod_doitSafe⟩

private def countJnz : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k => countJnz k
  | _, .load _ _ k => countJnz k
  | _, .store _ _ k => countJnz k
  | _, .call _ _ _ k _ => countJnz k
  | _, .jnz _ t e => 1 + countJnz t + countJnz e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group _ k => countJnz k
  | _, .roAddr _ k | _, .callTable _ _ _ _ k => countJnz k
  | _, .stackalloc _ _ _ body k => countJnz body + countJnz k

private theorem p256Ecc_ir_branchless_point_ops :
    countJnz (reifyFunc p256PointNeg) = 0 ∧
    countJnz (reifyFunc p256PointDouble) = 0 ∧
    countJnz (reifyFunc p256PointAdd) = 0 :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

private theorem p256Ecc_ct_mod_ok_witness :
    ModuleOkG ObsSem.ct p256EccCtEnv p256EccMod :=
  p256EccMod_ct_ok

#guard (pointNegBodyLeak 0x1000#64 0x2000#64).length == 25
#guard (pointDoubleBodyLeak 0x1000#64 0x2000#64 0x3000#64).length == 316
#guard (pointAddBodyLeak 0x1000#64 0x2000#64 0x3000#64 0x4000#64).length == 733

/-- Non-vacuity of `p256PointNeg_isCT` across both disjoint (`0#64, 96#64`) and in-place
(`0#64, 0#64`) concrete `Mem 64` heaps. -/
private theorem p256PointNeg_ct_nv :
    (∃ sDisj : P256PointNegSec, p256PointNegValid ⟨0#64, 96#64⟩ sDisj) ∧
    (∃ sAlias : P256PointNegSec, p256PointNegValid ⟨0#64, 0#64⟩ sAlias) := by
  have hl192 : (List.replicate 192 (0 : UInt8)).length = 32 * 6 := List.length_replicate
  have hl96 : (List.replicate 96 (0 : UInt8)).length = 32 * 3 := List.length_replicate
  refine ⟨⟨⟨emp, (List.replicate 192 0).At 0#64⟩, Or.inl ?_⟩,
    ⟨⟨emp, (List.replicate 96 0).At 0#64⟩, Or.inr ⟨rfl, ?_⟩⟩⟩
  · have h6 : wsMem 6 0#64 ((List.replicate 192 (0 : UInt8)).At 0#64) :=
      eq_At_to_wsMem 6 0#64 _ hl192 (by decide) rfl
    rw [wsMem_add 3 3 0#64, wsMem_3_eq, wsMem_3_eq, show (0#64 : BitVec 64) +
      BitVec.ofNat 64 (32 * 3) = 96#64 from rfl] at h6
    dsimp only
    rwa [sep_assoc, sep_emp]
  · have h3 : wsMem 3 0#64 ((List.replicate 96 (0 : UInt8)).At 0#64) :=
      eq_At_to_wsMem 3 0#64 _ hl96 (by decide) rfl
    rw [wsMem_3_eq] at h3
    dsimp only
    rwa [sep_emp]

/-! ## 2. Verified `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

private def P256EccFiPre (sBs ptBs : List UInt8) (n : Nat) : Prop :=
  sBs.length ≤ maxNativeArenaBytes ∧
  ptBs.length ≤ maxNativeArenaBytes ∧
  n ≤ maxNativeArenaBytes

private def P256EccFiPost (sBs ptBs : List UInt8) (n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  ∃ outBs : List UInt8,
    outBs.length = n ∧
    (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 ↔
      sBs.length = 32 ∧ ptBs.length = 64 ∧ n = 768 ∧
      littleEndian (ptBs.take 32) < p256 ∧ littleEndian (ptBs.drop 32) < p256) ∧
    (rc = 1#64 → outBs.take 64 = p256ScalarMulBytes sBs ptBs) ∧
    (rc = 0#64 → outBs = List.replicate n 0) ∧
    (Eq (outBs.At (FastInterp.po sBs.length ptBs.length)) ⋆
      Eq (sBs.At FastInterp.p1) ⋆
      Eq (ptBs.At (FastInterp.p2 sBs.length)) ⋆ emp) m'

private theorem fiInit_mem_sep (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    (Eq (bs1.At FastInterp.p1) ⋆
      Eq (bs2.At (FastInterp.p2 bs1.length)) ⋆
      Eq ((List.replicate n 0).At (FastInterp.po bs1.length bs2.length)) ⋆ emp)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  have h12 := Mem.At_append_sep bs1 bs2 0#64 (by omega)
  have h123 := Mem.At_append_sep (bs1 ++ bs2) (List.replicate n 0) 0#64 (by simp; omega)
  have hz : (0#64 : BitVec 64) + BitVec.ofNat 64 bs1.length = FastInterp.p2 bs1.length := by
    rw [BitVec.zero_add]; rfl
  have hz2 : (0#64 : BitVec 64) + BitVec.ofNat 64 (bs1 ++ bs2).length =
      FastInterp.po bs1.length bs2.length := by
    rw [BitVec.zero_add, List.length_append]; rfl
  rw [hz] at h12; rw [hz2, h12] at h123; rw [sep_emp]
  exact (congrFun h123 ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)).mp rfl

/-- Concrete `Mem 64` non-vacuity and two-run trace noninterference for `p256_scalarmult_bytes`
on any two valid 32-byte scalars and 64-byte canonical curve points. -/
private theorem p256ScalarmultBytes_ct_nv {s₁ s₂ pt₁ pt₂ : List UInt8}
    (hs₁ : s₁.length = 32) (hs₂ : s₂.length = 32)
    (hpt₁ : pt₁.length = 64) (hpt₂ : pt₂.length = 64)
    (hx₁ : littleEndian (pt₁.take 32) < p256) (hy₁ : littleEndian (pt₁.drop 32) < p256)
    (hx₂ : littleEndian (pt₂.take 32) < p256) (hy₂ : littleEndian (pt₂.drop 32) < p256) :
    let pub : P256ScalarmultBytesPub := ⟨FastInterp.p1, FastInterp.p2 32, FastInterp.po 32 64⟩
    ∃ L : LeakTrace,
      L = p256ScalarmultBytesPubLeak pub ∧
      p256ScalarmultBytes.wpGen ObsSem.ct p256EccCtEnv
        (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
        ((s₁ ++ pt₁ ++ List.replicate 768 0).At 0#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256ScalarmultBytes.wpGen ObsSem.ct p256EccCtEnv
        (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
        ((s₂ ++ pt₂ ++ List.replicate 768 0).At 0#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) := by
  intro pub
  have hm₁ := fiInit_mem_sep s₁ pt₁ 768 (by omega)
  rw [hs₁, hpt₁] at hm₁
  have hm₂ := fiInit_mem_sep s₂ pt₂ 768 (by omega)
  rw [hs₂, hpt₂] at hm₂
  let sec₁ : P256ScalarmultBytesSec :=
    ⟨s₁, pt₁, List.replicate 768 0, emp, (s₁ ++ pt₁ ++ List.replicate 768 0).At 0#64⟩
  let sec₂ : P256ScalarmultBytesSec :=
    ⟨s₂, pt₂, List.replicate 768 0, emp, (s₂ ++ pt₂ ++ List.replicate 768 0).At 0#64⟩
  have hrep : (List.replicate 768 (0 : UInt8)).length = 768 := List.length_replicate
  have hv₁ : p256ScalarmultBytesValid pub sec₁ := ⟨hs₁, hpt₁, hrep, hx₁, hy₁, hm₁⟩
  have hv₂ : p256ScalarmultBytesValid pub sec₂ := ⟨hs₂, hpt₂, hrep, hx₂, hy₂, hm₂⟩
  have hct₁ := p256ScalarmultBytes_isCT pub sec₁ [] hv₁
  have hct₂ := p256ScalarmultBytes_isCT pub sec₂ [] hv₂
  rw [List.nil_append] at hct₁ hct₂
  exact ⟨p256ScalarmultBytesPubLeak pub, rfl, hct₁, hct₂⟩

private theorem p256Ecc_spec6At :
    FastInterp.Spec6At p256EccEnv p256EccMod p256ScalarmultBytesFn P256EccFiPre P256EccFiPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨h1, h2, h3⟩ hfit => ?_⟩
  have hm0 := fiInit_mem_sep bs1 bs2 n hfit
  have hrep : (List.replicate n (0 : UInt8)).length = n := List.length_replicate
  exact p256EccMod_ok.ofModule.wp_mem p256ScalarmultBytesFn_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem p256ScalarmultBytesFn_mem),
      bs1, bs2, List.replicate n 0, emp, h1, h2, hrep.symm ▸ h3, hm0,
      rfl, rfl, by rw [hrep],
      fun rc outBs m' houtLen h01 hiff hval hzero hm' =>
        ⟨outBs, houtLen.trans hrep, h01, by rw [hrep] at hiff; exact hiff, hval, hzero, hm'⟩⟩

private def p256EccVerified6Raw {P : Prog} (hc : FastInterp.compile p256EccMod = .ok P) :
    Verified6 :=
  Verified6.ofSpec p256EccMod_ok p256EccMod_externs p256ScalarmultBytesFn_mem p256Ecc_spec6At hc

private def p256EccVerified6 {P : Prog} (hc : FastInterp.compile p256EccMod = .ok P) : Verified6 :=
  (p256EccVerified6Raw hc).slotAlloc.fuse

private theorem p256Ecc_fastinterp_eq_spec {P : Prog}
    (hc : FastInterp.compile p256EccMod = .ok P)
    (pp : PackedProg := (p256EccVerified6 hc).pack64)
    (sBA ptBA : ByteArray)
    (hs : sBA.size = 32) (hpt : ptBA.size = 64)
    (hx : littleEndian (ptBA.data.toList.take 32) < p256)
    (hy : littleEndian (ptBA.data.toList.drop 32) < p256)
    (hFit : sBA.size + ptBA.size + 768 < USize.size) :
    let hPre : (p256EccVerified6 hc).Pre sBA.data.toList ptBA.data.toList 768 := by
      change P256EccFiPre sBA.data.toList ptBA.data.toList 768
      rw [P256EccFiPre, Array.length_toList, Array.length_toList]
      change sBA.size ≤ maxNativeArenaBytes ∧
        ptBA.size ≤ maxNativeArenaBytes ∧ 768 ≤ maxNativeArenaBytes
      rw [hs, hpt]; unfold maxNativeArenaBytes; decide
    let res := runFastInterp (p256EccVerified6 hc) sBA ptBA 768 hPre hFit
    let resP := runFastInterpPacked (p256EccVerified6 hc) pp sBA ptBA 768 hPre hFit
    res.1 = 1 ∧ res.2.data.toList.take 64 = p256ScalarMulBytes sBA.data.toList ptBA.data.toList ∧
    resP = res := by
  intro hPre
  have hPacked := runFastInterpPacked_eq (p256EccVerified6 hc) pp sBA ptBA 768 hPre hFit
  have hhl : sBA.data.toList.length = 32 := Array.length_toList.trans hs
  have hpl : ptBA.data.toList.length = 64 := Array.length_toList.trans hpt
  obtain ⟨mem', m', hout, hsz, href, hpost⟩ :=
    runFastInterp_post (p256EccVerified6 hc) sBA ptBA 768 hPre hFit
  obtain ⟨outBs, houtLen, _, hiff, hval, _, hmOut⟩ := hpost
  have hrc : (runFastInterp (p256EccVerified6 hc) sBA ptBA 768 hPre hFit).1.toBitVec = 1#64 :=
    hiff.mpr ⟨hhl, hpl, rfl, hx, hy⟩
  have htake : outBs.take 64 = p256ScalarMulBytes sBA.data.toList ptBA.data.toList := hval hrc
  have hmOut' : (Eq (outBs.At (FastInterp.po sBA.size ptBA.size)) ⋆
      (Eq (sBA.data.toList.At FastInterp.p1) ⋆
        Eq (ptBA.data.toList.At (FastInterp.p2 sBA.data.toList.length)) ⋆ emp)) m' := by
    have hl1 : sBA.data.toList.length = sBA.size := Array.length_toList
    have hl2 : ptBA.data.toList.length = ptBA.size := Array.length_toList
    rw [← hl1, ← hl2]; exact sep_ac hmOut
  have hload := loadBytes_sep_At (by rw [houtLen]; decide) hmOut'
  rw [houtLen] at hload
  have houtEq := extractOut_of_loadBytes href (by omega) (by omega) hload
  refine ⟨UInt64.eq_of_toBitVec_eq hrc, ?_, hPacked⟩
  rw [hout, houtEq]; simpa using htake

private theorem p256Ecc_fastinterp_reject_invalid {P : Prog}
    (hc : FastInterp.compile p256EccMod = .ok P)
    (pp : PackedProg := (p256EccVerified6 hc).pack64)
    (sBA ptBA : ByteArray) (n : Nat)
    (hPre : (p256EccVerified6 hc).Pre sBA.data.toList ptBA.data.toList n)
    (hBad : ¬(sBA.size = 32 ∧ ptBA.size = 64 ∧ n = 768 ∧
      littleEndian (ptBA.data.toList.take 32) < p256 ∧
      littleEndian (ptBA.data.toList.drop 32) < p256))
    (hFit : sBA.size + ptBA.size + n < USize.size) :
    runFastInterpRc (p256EccVerified6 hc) sBA ptBA n hPre hFit = 0 ∧
    runFastInterpPackedRc (p256EccVerified6 hc) pp sBA ptBA n hPre hFit = 0 := by
  obtain ⟨_, _, _, _, _, _, h01, hiff, _⟩ :=
    runFastInterpRc_post (p256EccVerified6 hc) sBA ptBA n hPre hFit
  have h1 : runFastInterpRc (p256EccVerified6 hc) sBA ptBA n hPre hFit = 0 := by
    rcases h01 with h0 | h1'
    · exact UInt64.eq_of_toBitVec_eq h0
    · exfalso
      have ⟨hs, hpt, hn, hx, hy⟩ := hiff.mp h1'
      rw [Array.length_toList] at hs hpt
      exact hBad ⟨hs, hpt, hn, hx, hy⟩
  exact ⟨h1, (runFastInterpPackedRc_eq (p256EccVerified6 hc) pp sBA ptBA n hPre hFit).trans h1⟩

/-! ## 3. Official NIST P-256 / RFC 5903 / Wycheproof KATs across `Spec` & `FastInterp` -/

private def natToBA32 (v : Nat) : ByteArray :=
  ⟨(decodeBytesAux v 32).toArray⟩

private def ptToBA64 (x y : Nat) : ByteArray :=
  ⟨(decodeBytesAux x 32 ++ decodeBytesAux y 32).toArray⟩

private def p256Kats : List (String × Nat × Nat × Nat × Nat × Nat) :=
  [ ("0*G = O",          0, Gx, Gy, 0, 0),
    ("1*G = G",          1, Gx, Gy, Gx, Gy),
    ("2*G = G2",         2, Gx, Gy, G2x, G2y),
    ("3*G = G3",         3, Gx, Gy, G3x, G3y),
    ("4*G = G4",         4, Gx, Gy, G4x, G4y),
    ("(n-1)*G = -G",     n256 - 1, Gx, Gy, Gx, p256 - Gy),
    ("n*G = O",          n256, Gx, Gy, 0, 0),
    ("(n+1)*G = G",      n256 + 1, Gx, Gy, Gx, Gy),
    ("RFC5903 I pub",    rfc5903_i_priv, Gx, Gy, rfc5903_i_pubx, rfc5903_i_puby),
    ("RFC5903 R pub",    rfc5903_r_priv, Gx, Gy, rfc5903_r_pubx, rfc5903_r_puby),
    ("RFC5903 DH I*R",   rfc5903_i_priv, rfc5903_r_pubx, rfc5903_r_puby,
                         rfc5903_shared_x, rfc5903_shared_y),
    ("RFC5903 DH R*I",   rfc5903_r_priv, rfc5903_i_pubx, rfc5903_i_puby,
                         rfc5903_shared_x, rfc5903_shared_y),
    ("Wycheproof tc1",   wycheproof1_priv, wycheproof1_pubx, wycheproof1_puby,
                         wycheproof1_shared_x, wycheproof1_shared_y) ]

#eval show IO Unit from do
  -- 0. Non-stub DOIT leakage trace lengths for full 256-round scalarmult & byte wrapper
  let smLen := (p256ScalarmultPubLeak ⟨0x10000#64, 0x20000#64, 0x30000#64, 0x40000#64⟩).length
  let smbLen := (p256ScalarmultBytesPubLeak ⟨0x10000#64, 0x20000#64, 0x30000#64⟩).length
  unless smLen > 200000 && smbLen == smLen + 14 do
    throw <| IO.userError s!"Unexpected CT trace lengths: sm={smLen}, bytes={smbLen}"
  -- 1. Pure Lean Spec (`p256ScalarMul` and `p256ScalarMulMont`)
  for (lbl, k, px, py, ex, ey) in p256Kats do
    let s1 := p256ScalarMul k px py
    let s2 := p256ScalarMulMont k px py
    unless s1 == (ex, ey) && s2 == (ex, ey) do
      throw <| IO.userError s!"Spec KAT '{lbl}' failed: got {s1} / {s2}, exp ({ex}, {ey})"
  -- 2. Verified FastInterp (`SlotAlloc` + `Fuse` + `Pack64`)
  match hC : FastInterp.compile p256EccMod with
  | .error e => throw <| IO.userError s!"FastInterp.compile p256EccMod failed: {repr e}"
  | .ok _ =>
    let V := p256EccVerified6 hC
    let pp := V.pack64
    let runFi (sBA ptBA : ByteArray) (n : Nat) : IO (UInt64 × ByteArray) := do
      if hPre : sBA.data.toList.length ≤ maxNativeArenaBytes ∧
          ptBA.data.toList.length ≤ maxNativeArenaBytes ∧ n ≤ maxNativeArenaBytes then
        if hFit : sBA.size + ptBA.size + n < USize.size then
          if hchk : checkPacked V.P pp = true then
            return runFastInterpPackedCheckedWith V pp hchk sBA ptBA n hPre hFit
              fun rc mem' => (rc, extractOut sBA.size ptBA.size n mem')
          else throw <| IO.userError "checkPacked V.P pp failed"
        else throw <| IO.userError "FastInterp buffer size exceeds USize.size"
      else throw <| IO.userError "P256EccFiPre violated"
    for (lbl, k, px, py, ex, ey) in p256Kats do
      let (rc, out) ← runFi (natToBA32 k) (ptToBA64 px py) 768
      let exp64 := ptToBA64 ex ey
      unless rc == 1 && out.extract 0 64 == exp64 do
        throw <| IO.userError s!"FastInterp KAT '{lbl}' failed: rc={rc}"
    -- Negative rejection tests (bad lengths and non-canonical x/y >= p256)
    let gBA := ptToBA64 Gx Gy
    let oneBA := natToBA32 1
    let badX := ptToBA64 p256 Gy
    let badY := ptToBA64 Gx p256
    for (lbl, s, pt, n) in [
        ("slen=31", ByteArray.mk (Array.replicate 31 1), gBA, 768),
        ("plen=63", oneBA, ByteArray.mk (Array.replicate 63 1), 768),
        ("olen=767", oneBA, gBA, 767),
        ("x=p256", oneBA, badX, 768),
        ("y=p256", oneBA, badY, 768)] do
      let (rc, _) ← runFi s pt n
      unless rc == 0 do
        throw <| IO.userError s!"FastInterp negative test '{lbl}' expected rc=0, got {rc}"
    IO.println s!"[P256Ecc Spec + FastInterp (Pack64) OK] {p256Kats.length} KATs + 5 negative tests"

/-! ## 4. Verified Native x86-64 `CodeImage.text` W^X-`mmap` + `PrintC` UBSan + `rdtsc` Bench -/

section HostParityAndBench

private def bytesToHexArrayC (name : String) (bs : ByteArray) : String := Id.run do
  let mut parts : Array String := #[]
  for i in [:bs.size] do
    parts := parts.push s!"0x{String.ofList (Nat.toDigits 16 bs[i]!.toNat)}"
  let mut rows : Array String := #[]
  let mut idx := 0
  while idx < parts.size do
    let hi := min (idx + 16) parts.size
    let row := String.intercalate ", " (parts.extract idx hi).toList
    rows := rows.push ("  " ++ row)
    idx := hi
  s!"static const uint8_t {name}[{bs.size}] = \{\n" ++
    String.intercalate ",\n" rows.toList ++ "\n};\n"

private def cBytes32 (v : Nat) : String :=
  String.intercalate "," ((decodeBytesAux v 32).map fun b => toString b.toNat)

private def cBytes64 (x y : Nat) : String :=
  String.intercalate ","
    ((decodeBytesAux x 32 ++ decodeBytesAux y 32).map fun b => toString b.toNat)

private def findSymOff (img : CodeImage) (name : String) : IO Nat := do
  match img.entry? name with
  | some off => pure off
  | none => throw <| IO.userError s!"symbol '{name}' missing from verified CodeImage"

private def mkP256EccDriverC (x64Text : ByteArray)
    (offMul offDbl offAdd offNeg offInv offSM offBytes : Nat) : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <sys/mman.h>\n\n" ++
  "typedef void (*fn3_t)(uint8_t*, const uint8_t*, const uint8_t*);\n" ++
  "typedef void (*fn2_t)(uint8_t*, const uint8_t*);\n" ++
  "typedef void (*fn4_t)(uint8_t*, const uint8_t*, const uint8_t*, uint8_t*);\n" ++
  "typedef uint64_t (*fn6_t)(const uint8_t*, uint64_t, const uint8_t*,\n" ++
  "                          uint64_t, uint8_t*, uint64_t);\n\n" ++
  "extern void c0_p256_point_double(uint8_t*, const uint8_t*, uint8_t*);\n" ++
  "extern void c0_p256_point_add(uint8_t*, const uint8_t*, const uint8_t*, uint8_t*);\n" ++
  "extern void c0_p256_point_neg(uint8_t*, const uint8_t*);\n" ++
  "extern void c0_p256_fe_inv(uint8_t*, const uint8_t*, uint8_t*);\n" ++
  "extern void c0_p256_scalarmult(uint8_t*, const uint8_t*, const uint8_t*, uint8_t*);\n" ++
  "extern uint64_t c0_p256_scalarmult_bytes(const uint8_t*, uint64_t, const uint8_t*,\n" ++
  "                                         uint64_t, uint8_t*, uint64_t);\n\n" ++
  bytesToHexArrayC "P256_ECC_X64_TEXT" x64Text ++ "\n" ++
  "static void* mmap_rx(const uint8_t* src, size_t len) {\n" ++
  "  size_t sz = (len + 4095) & ~(size_t)4095;\n" ++
  "  void* p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);\n" ++
  "  if (p == MAP_FAILED) { perror(\"mmap\"); exit(1); }\n" ++
  "  memcpy(p, src, len);\n" ++
  "  if (mprotect(p, sz, PROT_READ | PROT_EXEC) != 0) { perror(\"mprotect\"); exit(1); }\n" ++
  "  return p;\n}\n\n" ++
  "static inline uint64_t rdtsc_now(void) {\n" ++
  "  uint32_t lo, hi;\n" ++
  "  __asm__ __volatile__(\"lfence\\n\\trdtsc\" : \"=a\"(lo), \"=d\"(hi) :: \"memory\");\n" ++
  "  return ((uint64_t)hi << 32) | lo;\n}\n\n" ++
  "static int cmp_u64(const void* a, const void* b) {\n" ++
  "  uint64_t x = *(const uint64_t*)a, y = *(const uint64_t*)b;\n" ++
  "  return (x > y) - (x < y);\n}\n\n" ++
  "typedef struct {\n" ++
  "  const char* name; uint8_t k[32]; uint8_t pt[64]; uint8_t exp[64];\n" ++
  "} kat_t;\n\n" ++
  "static const kat_t KATS[] = {\n" ++
  String.intercalate ",\n" (p256Kats.map fun (lbl, k, px, py, ex, ey) =>
    s!"  \{ \"{lbl}\", \{{cBytes32 k}}, \{{cBytes64 px py}}, \{{cBytes64 ex ey}} }") ++
  "\n};\n\n" ++
  "int main(void) {\n" ++
  "  uint8_t* code = (uint8_t*)mmap_rx(P256_ECC_X64_TEXT, sizeof(P256_ECC_X64_TEXT));\n" ++
  s!"  fn3_t lq_mul   = (fn3_t)(code + {offMul});\n" ++
  s!"  fn3_t lq_dbl   = (fn3_t)(code + {offDbl});\n" ++
  s!"  fn4_t lq_add   = (fn4_t)(code + {offAdd});\n" ++
  s!"  fn2_t lq_neg   = (fn2_t)(code + {offNeg});\n" ++
  s!"  fn3_t lq_inv   = (fn3_t)(code + {offInv});\n" ++
  s!"  fn4_t lq_sm    = (fn4_t)(code + {offSM});\n" ++
  s!"  fn6_t lq_bytes = (fn6_t)(code + {offBytes});\n" ++
  "  uint8_t out_n[768], out_c[768], ws[704];\n" ++
  "  size_t nkats = sizeof(KATS) / sizeof(KATS[0]);\n" ++
  "  for (size_t i = 0; i < nkats; i++) {\n" ++
  "    memset(out_n, 0, sizeof(out_n)); memset(out_c, 0, sizeof(out_c));\n" ++
  "    uint64_t rn = lq_bytes(KATS[i].k, 32, KATS[i].pt, 64, out_n, 768);\n" ++
  "    uint64_t rc = c0_p256_scalarmult_bytes(KATS[i].k, 32, KATS[i].pt, 64, out_c, 768);\n" ++
  "    if (rn != 1 || rc != 1 || memcmp(out_n, KATS[i].exp, 64) != 0 ||\n" ++
  "        memcmp(out_c, KATS[i].exp, 64) != 0) {\n" ++
  "      fprintf(stderr, \"FAIL KAT %s (rn=%llu rc=%llu)\\n\", KATS[i].name,\n" ++
  "        (unsigned long long)rn, (unsigned long long)rc);\n" ++
  "      return 10;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  /* Direct point_double / point_add / point_neg / fe_inv + aliasing parity */\n" ++
  s!"  const uint8_t rMod[32] = \{{cBytes32 p256RMod}};\n" ++
  s!"  const uint8_t r2Mod[32] = \{{cBytes32 p256R2}};\n" ++
  s!"  const uint8_t gx[32] = \{{cBytes32 Gx}}, gy[32] = \{{cBytes32 Gy}};\n" ++
  "  uint8_t Gjac[96], D1[96], D2[96], A1[96], A2[96];\n" ++
  "  uint8_t N1[96], N2[96], I1[32], I2[32], T[96];\n" ++
  "  lq_mul(Gjac, gx, r2Mod); lq_mul(Gjac + 32, gy, r2Mod); memcpy(Gjac + 64, rMod, 32);\n" ++
  "  lq_dbl(D1, Gjac, ws); c0_p256_point_double(D2, Gjac, ws);\n" ++
  "  if (memcmp(D1, D2, 96) != 0) return 20;\n" ++
  "  memcpy(T, Gjac, 96); lq_dbl(T, T, ws); if (memcmp(T, D1, 96) != 0) return 21;\n" ++
  "  lq_add(A1, D1, Gjac, ws); c0_p256_point_add(A2, D2, Gjac, ws);\n" ++
  "  if (memcmp(A1, A2, 96) != 0) return 22;\n" ++
  "  memcpy(T, D1, 96); lq_add(T, T, Gjac, ws); if (memcmp(T, A1, 96) != 0) return 23;\n" ++
  "  memcpy(T, Gjac, 96); lq_add(T, D1, T, ws); if (memcmp(T, A1, 96) != 0) return 24;\n" ++
  "  lq_add(T, Gjac, Gjac, ws); if (memcmp(T, D1, 96) != 0) return 25;\n" ++
  "  lq_neg(N1, Gjac); c0_p256_point_neg(N2, Gjac);\n" ++
  "  if (memcmp(N1, N2, 96) != 0) return 26;\n" ++
  "  memcpy(T, Gjac, 96); lq_neg(T, T); if (memcmp(T, N1, 96) != 0) return 26;\n" ++
  "  lq_add(T, Gjac, N1, ws);\n" ++
  "  uint8_t zero32[32] = {0}; if (memcmp(T + 64, zero32, 32) != 0) return 27;\n" ++
  "  lq_inv(I1, Gjac, ws); c0_p256_fe_inv(I2, Gjac, ws);\n" ++
  "  if (memcmp(I1, I2, 32) != 0) return 28;\n" ++
  "  lq_mul(T, Gjac, I1); if (memcmp(T, rMod, 32) != 0) return 29;\n" ++
  "  memcpy(T, Gjac, 32); lq_inv(T, T, ws); if (memcmp(T, I1, 32) != 0) return 30;\n" ++
  "  /* Negative rejection tests */\n" ++
  "  if (lq_bytes(KATS[1].k, 31, KATS[1].pt, 64, out_n, 768) != 0) return 31;\n" ++
  "  if (lq_bytes(KATS[1].k, 32, KATS[1].pt, 63, out_n, 768) != 0) return 32;\n" ++
  "  if (lq_bytes(KATS[1].k, 32, KATS[1].pt, 64, out_n, 767) != 0) return 33;\n" ++
  "  /* Serialized rdtsc cycle benchmark (median of 15 batches) */\n" ++
  "  const int B = 15, ID = 400, IA = 400, II = 200, ISM = 20;\n" ++
  "  uint64_t cd[15], ca[15], ci[15], csm[15], csm_c[15];\n" ++
  "  volatile uint8_t sink = 0;\n" ++
  "  for (int w = 0; w < 20; w++) {\n" ++
  "    lq_dbl(D1, D1, ws); lq_add(A1, D1, Gjac, ws); lq_inv(I1, Gjac, ws);\n" ++
  "    lq_sm(out_n, KATS[8].k, KATS[8].pt, ws);\n" ++
  "  }\n" ++
  "  for (int b = 0; b < B; b++) {\n" ++
  "    uint64_t t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < ID; i++) lq_dbl(D1, D1, ws);\n" ++
  "    cd[b] = (rdtsc_now() - t0) / ID; sink ^= D1[0];\n" ++
  "    t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < IA; i++) lq_add(A1, A1, Gjac, ws);\n" ++
  "    ca[b] = (rdtsc_now() - t0) / IA; sink ^= A1[0];\n" ++
  "    t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < II; i++) lq_inv(I1, I1, ws);\n" ++
  "    ci[b] = (rdtsc_now() - t0) / II; sink ^= I1[0];\n" ++
  "    t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < ISM; i++) lq_sm(out_n, KATS[8].k, KATS[8].pt, ws);\n" ++
  "    csm[b] = (rdtsc_now() - t0) / ISM; sink ^= out_n[0];\n" ++
  "    t0 = rdtsc_now();\n" ++
  "    for (int i = 0; i < ISM; i++) c0_p256_scalarmult(out_c, KATS[8].k, KATS[8].pt, ws);\n" ++
  "    csm_c[b] = (rdtsc_now() - t0) / ISM; sink ^= out_c[0];\n" ++
  "  }\n" ++
  "  qsort(cd, B, sizeof(uint64_t), cmp_u64); qsort(ca, B, sizeof(uint64_t), cmp_u64);\n" ++
  "  qsort(ci, B, sizeof(uint64_t), cmp_u64); qsort(csm, B, sizeof(uint64_t), cmp_u64);\n" ++
  "  qsort(csm_c, B, sizeof(uint64_t), cmp_u64);\n" ++
  "  printf(\"P256_ECC_OK KATS=%zu DBL_CYC=%llu ADD_CYC=%llu INV_CYC=%llu \"\n" ++
  "         \"SM_NAT_CYC=%llu SM_C0_CYC=%llu SINK=%u\\n\",\n" ++
  "    nkats, (unsigned long long)cd[B/2], (unsigned long long)ca[B/2],\n" ++
  "    (unsigned long long)ci[B/2], (unsigned long long)csm[B/2],\n" ++
  "    (unsigned long long)csm_c[B/2], (unsigned)sink);\n" ++
  "  return 0;\n}\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"command '{cmd} {args}' failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout.trimAscii.toString

#eval show IO Unit from do
  let img := LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccCodeImage
  let armImg := LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccCodeImage
  for sym in ["p256_mul", "p256_sqr", "p256_add", "p256_sub", "p256_opp", "p256_selectznz",
      "p256_fe_sqr_n", "p256_fe_inv", "p256_point_neg", "p256_point_double", "p256_point_add",
      "p256_scalarmult", "p256_scalarmult_bytes"] do
    unless (armImg.entry? sym).isSome do
      throw <| IO.userError s!"symbol '{sym}' missing from AArch64 verified CodeImage"
  IO.println s!"[Dual-Arch P256Ecc CodeImages] x64={img.text.size}B arm64={armImg.text.size}B"
  let offMul   ← findSymOff img "p256_mul"
  let offDbl   ← findSymOff img "p256_point_double"
  let offAdd   ← findSymOff img "p256_point_add"
  let offNeg   ← findSymOff img "p256_point_neg"
  let offInv   ← findSymOff img "p256_fe_inv"
  let offSM    ← findSymOff img "p256_scalarmult"
  let offBytes ← findSymOff img "p256_scalarmult_bytes"
  let c0Src ← match PrintC.ppModulePrefixed "c0_" p256EccMod.fns with
    | .ok src => pure src
    | .error e => throw <| IO.userError s!"PrintC failed: {e}"
  let gccInc ← runCmdChecked "gcc" #["-print-file-name=include"]
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/p256_ecc_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let c0File := dir / "p256_ecc_c0.c"
    let drvFile := dir / "p256_ecc_drv.c"
    let ubsanExe := dir / "p256_ecc_ubsan"
    let benchExe := dir / "p256_ecc_bench"
    IO.FS.writeFile c0File c0Src
    IO.FS.writeFile drvFile
      (mkP256EccDriverC img.text offMul offDbl offAdd offNeg offInv offSM offBytes)
    -- Pass A: Strict ANSI C99 + Clang UBSan trap-on-error + verified x86-64 CodeImage.text
    let _ ← runCmdChecked "clang" #[
      "-isystem", gccInc, "-std=c99", "-O2",
      "-fsanitize=undefined,signed-integer-overflow,shift", "-fno-sanitize=function",
      "-fsanitize-trap=all", "-I", "LeanQbe/T/Runtime",
      c0File.toString, drvFile.toString, "-o", ubsanExe.toString]
    let ubsanOut ← runCmdChecked ubsanExe.toString #[]
    unless (ubsanOut.splitOn "P256_ECC_OK").length > 1 do
      throw <| IO.userError s!"unexpected UBSan output: {ubsanOut}"
    -- Pass B: Optimized clang -O3 -march=native vs verified x86-64 CodeImage.text cycles/op
    let _ ← runCmdChecked "clang" #[
      "-isystem", gccInc, "-O3", "-march=native",
      "-I", "LeanQbe/T/Runtime",
      c0File.toString, drvFile.toString, "-o", benchExe.toString]
    let benchOut ← runCmdChecked benchExe.toString #[]
    unless (benchOut.splitOn "P256_ECC_OK").length > 1 do
      throw <| IO.userError s!"unexpected bench output: {benchOut}"
    IO.println s!"[P256Ecc W^X-mmap x64 + C99-UBSan OK] {ubsanOut}"
    IO.println s!"[P256Ecc x64 CodeImage ({img.text.size} B) rdtsc] {benchOut}"
  finally
    IO.FS.removeDirAll dir

end HostParityAndBench

/-! ## 5. Strict `<= std3` Axiom & Environment Guards -/

#assert_std3 fpInvChain_eq_fpInv
#assert_std3 fromMont_montInvChain_eq_fpInv
#assert_std3 jacNeg_onCurve
#assert_std3 jacDouble_onCurve
#assert_std3 jacAdd_onCurve
#assert_std3 jacDouble_affine
#assert_std3 jacAddCore_affine
#assert_std3 p256ScalarMulMont_eq_p256ScalarMul
#assert_std3 G_onCurve
#assert_std3 G_jac_double_eq_G2
#assert_std3 G_jac_add_G2_eq_G3
#assert_std3 G_jac_double_G2_eq_G4
#assert_std3 G_jac_add_neg_inf
#assert_std3 p256FeSqrN_correct
#assert_std3 p256FeInv_correct
#assert_std3 p256PointNeg_correct
#assert_std3 p256PointDouble_correct
#assert_std3 p256PointAdd_correct
#assert_std3 p256Scalarmult_correct
#assert_std3 p256ScalarmultBytes_correct
#assert_std3 p256EccMod_ok
#assert_std3 LeanQbe.T.Examples.FiatCrypto.P256.p256Mul_ct_ok
#assert_std3 LeanQbe.T.Examples.FiatCrypto.P256.p256Sqr_ct_ok
#assert_std3 LeanQbe.T.Examples.FiatCrypto.P256.p256Add_ct_ok
#assert_std3 LeanQbe.T.Examples.FiatCrypto.P256.p256Sub_ct_ok
#assert_std3 LeanQbe.T.Examples.FiatCrypto.P256.p256Opp_ct_ok
#assert_std3 LeanQbe.T.Examples.FiatCrypto.P256.p256Selectznz_ct_ok
#assert_std3 p256EccMod_doitSafe
#assert_std3 p256EccMod_ct_ok
#assert_std3 p256EccCtEnv_only_mod_sigs
#assert_std3 p256FeSqrN_ct_ok
#assert_std3 p256FeInv_ct_ok
#assert_std3 p256PointNeg_ct_ok
#assert_std3 p256PointNeg_isCT
#assert_std3 p256PointNeg_ct_noninterference
#assert_std3 p256PointDouble_ct_ok
#assert_std3 p256PointAdd_ct_ok
#assert_std3 p256Scalarmult_ct_ok
#assert_std3 p256Scalarmult_isCT
#assert_std3 p256Scalarmult_ct_noninterference
#assert_std3 p256ScalarmultBytes_ct_ok
#assert_std3 p256ScalarmultBytes_isCT
#assert_std3 p256ScalarmultBytes_ct_noninterference
#assert_std3 p256ScalarmultBytes_functional_and_ct
#assert_std3 p256Ecc_ct_mod_ok_witness
#assert_std3 p256PointNeg_ct_nv
#assert_std3 p256ScalarmultBytes_ct_nv
#assert_std3 p256EccUnit
#assert_std3 p256Scalarmult_callSpec
#assert_std3 p256ScalarmultProc
#assert_std3 p256Ecc_ir_branchless_point_ops
#assert_std3 p256Ecc_spec6At

run_meta do
  for thm in [``p256EccVerified6Raw, ``p256EccVerified6,
      ``p256Ecc_fastinterp_eq_spec, ``p256Ecc_fastinterp_reject_invalid,
      ``p256Ecc_dual_spec, ``p256Ecc_dual_cross_arch_eq, ``p256Ecc_dual_doit_and_branchless,
      ``LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal,
      ``LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256EccReal,
      ``LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_x64_spec,
      ``LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_arm64_spec,
      ``LeanQbe.T.Amd64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_x64_exists_returns,
      ``LeanQbe.T.Arm64.Examples.FiatCrypto.NativeP256Ecc.p256Ecc_arm64_exists_returns] do
    for ax in ← Lean.collectAxioms thm do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom outside std3: {ax}"

end LeanQbeTest.T.FiatCrypto.P256EccTest
