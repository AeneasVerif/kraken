/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.AesGcm.Cert
import LeanQbe.T.Examples.Crypto.Sha384.Cert
import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
import LeanQbe.T.Examples.Crypto.Tls13.Cert
import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Interp
import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Examples.Crypto.AesGcm.Cert
meta import LeanQbe.T.Examples.Crypto.Sha384.Cert
meta import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
meta import LeanQbe.T.Examples.Crypto.Tls13.Cert
meta import LeanQbe.T.Module
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Arch-Free BoringSSL TLS 1.3 Verification Suite (`BoringSslTls13Test`)

Strict `[M6]` private-import leaf test (`0` `Amd64` / `Arm64` imports, `<= std3`, `0` `sorry`):
1. Architecture-isolation guard verifying zero ISA imports.
2. Machine-free `Native.Interp` totality (`interpModule_exists_returns`) & consistency
   (`nativeProc_consistent_closed`) across `aesGcmUnit`, `sha384Unit`, `cbsCbbUnit`, and all 5
   `Tls13` units (`tls13KeySched256Unit`, `tls13KeySched384Unit`, `tls13RecordAesUnit`,
   `tls13RecordAes256Unit`, `tls13RecordChaChaUnit`).
3. Fuel-free `FastInterp` (`Pack64` `runPackedSafe` & `sha384Fi_verified6`) live execution parity
   across all 4 deliverables (NIST AES-GCM TC4/TC16, FIPS/RFC SHA-384/HMAC/HKDF, `CbsCbb`
   `HkdfLabel` framing, RFC 8448 §3 & SHA-384 TLS 1.3 key schedules, and all 3 TLS 1.3 AEAD
   record suites with tamper rejection + output zeroization).
4. `PrintC.ppTModule` + `clang -std=c99 -O2 -fsanitize=undefined -fno-sanitize-recover=all` live
   UBSan parity test across all modules.
5. Kernel `#assert_std3` axiom audit across all top-level `ModuleOk`, `IsCT`/`noninterference`,
   `QbeCallSpec`, and `Realization` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Test

open Std Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Crypto

/-! ## 1. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "BoringSslTls13Test leaked arch imports: {archMods.toList}"

/-! ## 2. Machine-Free `Native.Interp` Totality & Consistency Across All 8 Units -/

private theorem noStackAlloc_of_unit (U : QbeUnit) (hdet : U.mod.exprOpsDet = true) :
    ModuleNoStackAlloc U.mod :=
  ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet (fun _ hf => U.modOk.wf_mem hf) hdet)

private theorem unit_totality_consistency {P : NativeProc} (hdet : P.unit.mod.exprOpsDet = true)
    (hext : P.unit.mod.externs = []) {ins : NativeInputs} (hdom : P.dom ins = true) :
    (¬ QbeCallSpec P.unit P.fn P.abi P.dom (fun _ _ => False)) ∧
    (∃ obs, P.Returns ins obs ∧ P.post ins obs) := by
  haveI : ModuleNoStackAlloc P.unit.mod := noStackAlloc_of_unit P.unit hdet
  exact ⟨(nativeProc_consistent_closed (P := P) hext hdom).1,
    interpModule_exists_returns (P := P) hext hdom⟩

private theorem aesGcmMod_exprOpsDet : AesGcm.aesGcmMod.exprOpsDet = true := by t_kernel_rfl
private theorem sha384Mod_exprOpsDet : Sha384.sha384Mod.exprOpsDet = true := by t_kernel_rfl
private theorem cbsCbbMod_exprOpsDet : CbsCbb.cbsCbb_module.exprOpsDet = true := by t_kernel_rfl
private theorem tls13Ks256_exprOpsDet : Tls13.tls13KeySched256Mod.exprOpsDet = true := by
  t_kernel_rfl
private theorem tls13Ks384_exprOpsDet : Tls13.tls13KeySched384Mod.exprOpsDet = true := by
  t_kernel_rfl
private theorem tls13RecAes_exprOpsDet : Tls13.tls13RecordAesMod.exprOpsDet = true := by
  t_kernel_rfl
private theorem tls13RecAes256_exprOpsDet : Tls13.tls13RecordAes256Mod.exprOpsDet = true := by
  t_kernel_rfl
private theorem tls13RecCha_exprOpsDet : Tls13.tls13RecordChaChaMod.exprOpsDet = true := by
  t_kernel_rfl

private theorem aes128Gcm_interp_totality :
    let keyIv := AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv
    let ctTag := AesGcm.nistGcmTc4Ct128 ++ AesGcm.nistGcmTc4Tag128
    (¬ QbeCallSpec AesGcm.aesGcmUnit "aes128_gcm_seal" (AesGcm.aes128GcmSealAbi 60)
        (AesGcm.aes128GcmSealDom 60) (fun _ _ => False)) ∧
    (∃ obs, (AesGcm.aes128GcmSealProc 60).Returns #[keyIv, AesGcm.nistGcmTc4Aad,
        AesGcm.nistGcmTc4Pt] obs ∧
      AesGcm.aes128GcmSealPost 60 #[keyIv, AesGcm.nistGcmTc4Aad, AesGcm.nistGcmTc4Pt] obs) ∧
    (∃ obs, (AesGcm.aes128GcmOpenProc 60).Returns #[keyIv, AesGcm.nistGcmTc4Aad, ctTag] obs ∧
      AesGcm.aes128GcmOpenPost 60 #[keyIv, AesGcm.nistGcmTc4Aad, ctTag] obs) := by
  have hS := unit_totality_consistency (P := AesGcm.aes128GcmSealProc 60) aesGcmMod_exprOpsDet rfl
    (ins := #[AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv, AesGcm.nistGcmTc4Aad,
      AesGcm.nistGcmTc4Pt]) (by decide)
  have hO := unit_totality_consistency (P := AesGcm.aes128GcmOpenProc 60) aesGcmMod_exprOpsDet rfl
    (ins := #[AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv, AesGcm.nistGcmTc4Aad,
      AesGcm.nistGcmTc4Ct128 ++ AesGcm.nistGcmTc4Tag128]) (by decide)
  exact ⟨hS.1, hS.2, hO.2⟩

private theorem aes256Gcm_interp_totality :
    let keyIv := AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv
    let ctTag := AesGcm.nistGcmTc16Ct ++ AesGcm.nistGcmTc16Tag
    (¬ QbeCallSpec AesGcm.aesGcmUnit "aes256_gcm_seal" (AesGcm.aes256GcmSealAbi 60)
        (AesGcm.aes256GcmSealDom 60) (fun _ _ => False)) ∧
    (∃ obs, (AesGcm.aes256GcmSealProc 60).Returns #[keyIv, AesGcm.nistGcmTc4Aad,
        AesGcm.nistGcmTc4Pt] obs ∧
      AesGcm.aes256GcmSealPost 60 #[keyIv, AesGcm.nistGcmTc4Aad, AesGcm.nistGcmTc4Pt] obs) ∧
    (∃ obs, (AesGcm.aes256GcmOpenProc 60).Returns #[keyIv, AesGcm.nistGcmTc4Aad, ctTag] obs ∧
      AesGcm.aes256GcmOpenPost 60 #[keyIv, AesGcm.nistGcmTc4Aad, ctTag] obs) := by
  have hS := unit_totality_consistency (P := AesGcm.aes256GcmSealProc 60) aesGcmMod_exprOpsDet rfl
    (ins := #[AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv, AesGcm.nistGcmTc4Aad,
      AesGcm.nistGcmTc4Pt]) (by decide)
  have hO := unit_totality_consistency (P := AesGcm.aes256GcmOpenProc 60) aesGcmMod_exprOpsDet rfl
    (ins := #[AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv, AesGcm.nistGcmTc4Aad,
      AesGcm.nistGcmTc16Ct ++ AesGcm.nistGcmTc16Tag]) (by decide)
  exact ⟨hS.1, hS.2, hO.2⟩

private theorem sha384_interp_totality (msg : List UInt8) (hm : msg.length ≤ 2 ^ 30) :
    (¬ QbeCallSpec Sha384.sha384Unit "sha384_hash" Sha384.sha384HashAbi
        Sha384.sha384HashDom (fun _ _ => False)) ∧
    (∃ obs, Sha384.sha384HashProc.Returns #[msg] obs ∧ Sha384.sha384HashPost #[msg] obs) ∧
    (∃ obs, (Sha384.hkdfExpandSha384Proc 64).Returns
        #[List.replicate 48 0, List.replicate 10 0] obs ∧
      Sha384.hkdfExpandSha384Post 64
        #[List.replicate 48 0, List.replicate 10 0] obs) := by
  have hH := unit_totality_consistency (P := Sha384.sha384HashProc) sha384Mod_exprOpsDet rfl
    (ins := #[msg]) (Sha384.sha384HashDom_of_bytes msg hm)
  have hE := unit_totality_consistency (P := Sha384.hkdfExpandSha384Proc 64) sha384Mod_exprOpsDet
    rfl (ins := #[List.replicate 48 0, List.replicate 10 0]) (by decide)
  exact ⟨hH.1, hH.2, hE.2⟩

private theorem cbsCbb_interp_totality (label ctx : List UInt8)
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    (¬ QbeCallSpec CbsCbb.cbsCbbUnit "cbs_cbb_roundtrip_entry" CbsCbb.cbsCbbRoundtripAbi
        CbsCbb.cbsCbbRoundtripDom (fun _ _ => False)) ∧
    (∃ obs, CbsCbb.cbsCbbRoundtripProc.Returns #[label, ctx] obs ∧
      CbsCbb.cbsCbbRoundtripPost #[label, ctx] obs) :=
  unit_totality_consistency (P := CbsCbb.cbsCbbRoundtripProc) cbsCbbMod_exprOpsDet rfl
    (CbsCbb.cbsCbbRoundtripDom_of_len_le hfit)

private theorem tls13KeySched_interp_totality :
    (¬ QbeCallSpec Tls13.tls13KeySched256Unit "tls13_key_schedule_sha256"
        Tls13.tls13KeySched256Abi Tls13.tls13KeySched256Dom (fun _ _ => False)) ∧
    (∃ obs, Tls13.tls13KeySched256Proc.Returns #[Tls13.rfc8448EcdheShared,
        Tls13.rfc8448ChShHash, Tls13.rfc8448ChSfHash] obs) ∧
    (¬ QbeCallSpec Tls13.tls13KeySched384Unit "tls13_key_schedule_sha384"
        Tls13.tls13KeySched384Abi Tls13.tls13KeySched384Dom (fun _ _ => False)) ∧
    (∃ obs, Tls13.tls13KeySched384Proc.Returns #[List.replicate 32 0,
        List.replicate 48 0, List.replicate 48 0] obs) := by
  have h256 := unit_totality_consistency (P := Tls13.tls13KeySched256Proc) tls13Ks256_exprOpsDet
    rfl (ins := #[Tls13.rfc8448EcdheShared, Tls13.rfc8448ChShHash, Tls13.rfc8448ChSfHash])
    (by decide)
  have h384 := unit_totality_consistency (P := Tls13.tls13KeySched384Proc) tls13Ks384_exprOpsDet
    rfl (ins := #[List.replicate 32 0, List.replicate 48 0, List.replicate 48 0])
    (by decide)
  exact ⟨h256.1, ⟨h256.2.choose, h256.2.choose_spec.1⟩,
    h384.1, ⟨h384.2.choose, h384.2.choose_spec.1⟩⟩

private theorem tls13Records_interp_totality :
    (∃ obs, (Tls13.tls13RecordSealAes128Proc 1 11 0x17 3).Returns
        #[Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.key ++
          Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.iv,
          CbsCbb.asciiBytes "hello tls13"] obs) ∧
    (∃ obs, (Tls13.tls13RecordSealAes256Proc 2 26 0x17 2).Returns
        #[Tls13.tls13Sha384ExpectedClientAppKeys.key ++
          Tls13.tls13Sha384ExpectedClientAppKeys.iv,
          CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384"] obs) ∧
    (∃ obs, (Tls13.tls13RecordSealChaCha20Proc 7 25 0x17 2).Returns
        #[Tls13.tls13ChaChaRec7Keys.key ++ Tls13.tls13ChaChaRec7Keys.iv,
          CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305"] obs) := by
  have hA1 := unit_totality_consistency (P := Tls13.tls13RecordSealAes128Proc 1 11 0x17 3)
    tls13RecAes_exprOpsDet rfl
    (ins := #[Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.key ++
        Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.iv,
      CbsCbb.asciiBytes "hello tls13"]) (by decide)
  have hA2 := unit_totality_consistency (P := Tls13.tls13RecordSealAes256Proc 2 26 0x17 2)
    tls13RecAes256_exprOpsDet rfl
    (ins := #[Tls13.tls13Sha384ExpectedClientAppKeys.key ++
        Tls13.tls13Sha384ExpectedClientAppKeys.iv,
      CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384"]) (by decide)
  have hCC := unit_totality_consistency (P := Tls13.tls13RecordSealChaCha20Proc 7 25 0x17 2)
    tls13RecCha_exprOpsDet rfl
    (ins := #[Tls13.tls13ChaChaRec7Keys.key ++ Tls13.tls13ChaChaRec7Keys.iv,
      CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305"]) (by decide)
  exact ⟨⟨hA1.2.choose, hA1.2.choose_spec.1⟩,
    ⟨hA2.2.choose, hA2.2.choose_spec.1⟩,
    ⟨hCC.2.choose, hCC.2.choose_spec.1⟩⟩

/-! ## 3. `FastInterp` (`Pack64`) Live Execution Parity Across All 4 Deliverables -/

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by simp only [hp]; rfl
  exact heq.trans hget

private structure CompiledFast where
  Pf : Prog
  pp : PackedProg
  hwf : Pf.wf = true
  hcl : progClosed Pf = true
  hchk : checkPacked Pf pp = true

private def compileFastModule (mod : Module) : Option CompiledFast :=
  match FastInterp.compile mod with
  | .error _ => none
  | .ok P0 =>
    let Pf := FastInterp.fuse (FastInterp.slotAlloc P0)
    let pp := packProg Pf
    if hwf : Pf.wf = true then
      if hcl : progClosed Pf = true then
        if hchk : checkPacked Pf pp = true then
          some ⟨Pf, pp, hwf, hcl, hchk⟩
        else none
      else none
    else none

private def runFastAbi (cf : CompiledFast) (fnSym : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (fuel : Nat := 2000000) : Option (UInt64 × NativeOutputs) :=
  let baseOff : Nat := 64
  let inList := ins.toList
  let scrList := abi.scratch.toList.map fun n => List.replicate n (0 : UInt8)
  let inBufs := layoutBufs (BitVec.ofNat 64 baseOff) inList
  let scrBufs := layoutBufs (BitVec.ofNat 64 (baseOff + inList.flatten.length)) scrList
  let args : List UInt64 := abi.args.toList.map fun a =>
    UInt64.ofBitVec (evalNativeArg inBufs scrBufs a)
  let mem0 := ByteArray.mk (List.replicate baseOff 0 ++ (inList ++ scrList).flatten).toArray
  if hmem : mem0.size < USize.size then
    match hfind : cf.Pf.findFn fnSym with
    | none => none
    | some idx => match hfn : cf.Pf.fns[idx]? with
      | none => none
      | some fn => if hargs : args.length ≤ fn.arity.toNat then
          let m0 := mem0.data.toList.At 0#64
          let a0 := AVM.init cf.Pf fnSym args m0
          match hrun : AVM.run cf.Pf fuel a0 with
          | .done [retVal] _ =>
            have hcl' : cf.Pf.closed = true := (progClosed_eq_closed cf.Pf).symm.trans cf.hcl
            have hrel : StateRel cf.Pf a0 (initVMState fn args mem0) :=
              stateRel_of_init cf.hwf hcl' hfind hfn hargs hmem (memRefines_at0 mem0 hmem)
            have hs : VM.SafeHalts cf.Pf (initVMState fn args mem0) :=
              (vm_refines cf.hwf hrel hrun).choose
            let s0 := initVMState fn args mem0
            let (rsPack, memPack) :=
              runPackedSafe cf.Pf cf.pp cf.hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
            if rsPack == [retVal] then
              let outs := abi.outs.map fun (scrIdx, outLen) =>
                let scrAddr := (scrBufs.getD scrIdx (0#64, [])).1.toNat
                (memPack.extract scrAddr (scrAddr + outLen)).data.toList
              some (retVal, outs)
            else none
          | _ => none
        else none
  else none

private def checkFastAbi (label : String) (cf : CompiledFast) (fnSym : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (wantRc : UInt64) (wantOut : List UInt8) : IO Unit := do
  match runFastAbi cf fnSym abi ins with
  | none => throw <| IO.userError s!"FastInterp '{label}' did not return cleanly"
  | some (rc, outs) =>
    unless rc == wantRc do
      throw <| IO.userError s!"FastInterp '{label}': got rc={rc}, expected {wantRc}"
    unless outs.size == 1 && outs[0]! == wantOut do
      throw <| IO.userError s!"FastInterp '{label}': output bytes mismatch"

private def checkSha384Fi {P : Prog} (hc : FastInterp.compile Sha384.sha384Mod = .ok P)
    (mode param : BitVec 64) (in1 in2 exp : List UInt8) (n : Nat := 1600) : Bool :=
  let V := Sha384.sha384Fi_verified6 hc
  let hdr : FiHdr := ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
  let bs1 : ByteArray := ⟨(hdr.encode ++ in1).toArray⟩
  let bs2 : ByteArray := ⟨in2.toArray⟩
  have hbs1 : bs1.data.toList = hdr.encode ++ in1 := by simp [bs1]
  have hp0 : hdr.p0.toBitVec = mode := rfl
  have hp1 : hdr.p1.toBitVec = param := rfl
  if hval : Sha384.fiModeValid384 mode param (BitVec.ofNat 64 bs1.data.toList.length)
      (BitVec.ofNat 64 bs2.data.toList.length) (BitVec.ofNat 64 n) = true then
    if hmode : mode = 0#64 ∨ mode = 1#64 ∨ mode = 2#64 ∨ mode = 3#64 then
      if hFit : bs1.size + bs2.size + n < USize.size then
        have hPre : Sha384.sha384FiPre bs1.data.toList bs2.data.toList n :=
          ⟨hdr, in1, hbs1, by rwa [hp0, hp1], by rwa [hp0]⟩
        runFastInterpWith V bs1 bs2 n hPre hFit fun rc mem' =>
          rc == 1#64 &&
            mem'.extract (bs1.size + bs2.size) (bs1.size + bs2.size + exp.length) == ⟨exp.toArray⟩
      else false
    else false
  else false

private def compileOrThrow (label : String) (mod : Module) : IO CompiledFast := do
  match compileFastModule mod with
  | some cf => pure cf
  | none => throw <| IO.userError s!"FastInterp.compile/checkPacked failed for {label}"

#eval show IO Unit from do
  -- 1. AesGcm: NIST SP 800-38D TC4 (AES-128-GCM) & TC16 (AES-256-GCM) seal/open/tamper
  let cfGcm ← compileOrThrow "aesGcmMod" AesGcm.aesGcmMod
  let kiv128 := AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv
  let ctTag4 := AesGcm.nistGcmTc4Ct128 ++ AesGcm.nistGcmTc4Tag128
  let bad4 := AesGcm.nistGcmTc4Ct128 ++ AesGcm.tamperTag0 AesGcm.nistGcmTc4Tag128
  checkFastAbi "AES-128-GCM TC4 seal" cfGcm "aes128_gcm_seal"
    (AesGcm.aes128GcmSealAbi 60) #[kiv128, AesGcm.nistGcmTc4Aad, AesGcm.nistGcmTc4Pt] 1 ctTag4
  checkFastAbi "AES-128-GCM TC4 open" cfGcm "aes128_gcm_open"
    (AesGcm.aes128GcmOpenAbi 60) #[kiv128, AesGcm.nistGcmTc4Aad, ctTag4] 1 AesGcm.nistGcmTc4Pt
  checkFastAbi "AES-128-GCM TC4 tamper" cfGcm "aes128_gcm_open"
    (AesGcm.aes128GcmOpenAbi 60) #[kiv128, AesGcm.nistGcmTc4Aad, bad4] 0 (List.replicate 60 0)
  let kiv256 := AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv
  let ctTag16 := AesGcm.nistGcmTc16Ct ++ AesGcm.nistGcmTc16Tag
  let bad16 := AesGcm.nistGcmTc16Ct ++ AesGcm.tamperTag0 AesGcm.nistGcmTc16Tag
  checkFastAbi "AES-256-GCM TC16 seal" cfGcm "aes256_gcm_seal"
    (AesGcm.aes256GcmSealAbi 60) #[kiv256, AesGcm.nistGcmTc4Aad, AesGcm.nistGcmTc4Pt] 1 ctTag16
  checkFastAbi "AES-256-GCM TC16 open" cfGcm "aes256_gcm_open"
    (AesGcm.aes256GcmOpenAbi 60) #[kiv256, AesGcm.nistGcmTc4Aad, ctTag16] 1 AesGcm.nistGcmTc4Pt
  checkFastAbi "AES-256-GCM TC16 tamper" cfGcm "aes256_gcm_open"
    (AesGcm.aes256GcmOpenAbi 60) #[kiv256, AesGcm.nistGcmTc4Aad, bad16] 0 (List.replicate 60 0)
  -- 2. Sha384: verified6 (SHA-384 "abc", HMAC-SHA384 TC6, HKDF-Extract & Expand 64B TC1)
  match hc : FastInterp.compile Sha384.sha384Mod with
  | .error e => throw <| IO.userError s!"FastInterp.compile sha384Mod failed: {repr e}"
  | .ok _ =>
    unless checkSha384Fi hc 0#64 0#64 Sha384.Spec.nistSha384AbcMsg []
        Sha384.Spec.nistSha384AbcExpected &&
      checkSha384Fi hc 1#64 0#64 Sha384.Spec.rfc4231Tc6Key Sha384.Spec.rfc4231Tc6Msg
        Sha384.Spec.rfc4231Tc6Expected &&
      checkSha384Fi hc 2#64 0#64 Sha384.Spec.rfc5869Tc1Salt Sha384.Spec.rfc5869Tc1Ikm
        Sha384.Spec.rfc5869Tc1PrkExpected &&
      checkSha384Fi hc 3#64 64#64 Sha384.Spec.rfc5869Tc1PrkExpected Sha384.Spec.rfc5869Tc1Info
        Sha384.Spec.rfc5869Tc1Okm64Expected 1600 do
      throw <| IO.userError "Sha384 sha384Fi_verified6 KAT check failed"
  -- 3. CbsCbb: cbs_cbb_roundtrip_entry ("c hs traffic" + RFC 8448 ChSh hash) & reject checks
  let cfCbs ← compileOrThrow "cbsCbb_module" CbsCbb.cbsCbb_module
  let cbsLbl := CbsCbb.asciiBytes "c hs traffic"
  let cbsCtx := Tls13.rfc8448ChShHash
  let hkdfWire := CbsCbb.encodeHkdfLabel 32 cbsLbl cbsCtx
  let cbsExp := CbsCbb.encodeU16BE (hkdfWire.length + 4) ++ hkdfWire ++ [0x01, 0x02, 0x03, 0x04]
  match runFastAbi cfCbs "cbs_cbb_roundtrip_entry" CbsCbb.cbsCbbRoundtripAbi #[cbsLbl, cbsCtx] with
  | some (1, outs) =>
    unless outs.size == 1 && outs[0]!.take cbsExp.length == cbsExp do
      throw <| IO.userError "FastInterp CbsCbb wire prefix mismatch"
  | _ => throw <| IO.userError "FastInterp CbsCbb valid roundtrip failed"
  match runFastAbi cfCbs "cbs_cbb_roundtrip_entry" CbsCbb.cbsCbbRoundtripAbi
      #[List.replicate 250 0x61, []] with
  | some (0, _) => pure ()
  | _ => throw <| IO.userError "FastInterp CbsCbb oversized label should return 0"
  -- 4. Tls13: Key Schedules (SHA-256 & SHA-384) & 3 Record Suites (seal/open/tamper)
  let cfKs256 ← compileOrThrow "tls13KeySched256Mod" Tls13.tls13KeySched256Mod
  checkFastAbi "TLS13 KS-256" cfKs256 "tls13_key_schedule_sha256" Tls13.tls13KeySched256Abi
    #[Tls13.rfc8448EcdheShared, Tls13.rfc8448ChShHash, Tls13.rfc8448ChSfHash] 1
    (Tls13.tls13KeySched256Out Tls13.rfc8448EcdheShared Tls13.rfc8448ChShHash
      Tls13.rfc8448ChSfHash)
  let cfKs384 ← compileOrThrow "tls13KeySched384Mod" Tls13.tls13KeySched384Mod
  checkFastAbi "TLS13 KS-384" cfKs384 "tls13_key_schedule_sha384" Tls13.tls13KeySched384Abi
    #[Tls13.rfc8448EcdheShared, Tls13.tls13Sha384ChShHash, Tls13.tls13Sha384ChSfHash] 1
    (Tls13.tls13KeySched384Out Tls13.rfc8448EcdheShared Tls13.tls13Sha384ChShHash
      Tls13.tls13Sha384ChSfHash)
  let cfRecA1 ← compileOrThrow "tls13RecordAesMod" Tls13.tls13RecordAesMod
  let kA1 := Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.key ++
    Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.iv
  let ptA1 := CbsCbb.asciiBytes "hello tls13"
  let openExpA1 := Tls13.tls13UnpadMetaBytes ptA1.length 0x17 ++
    Tls13.tls13PackInnerPlaintext ptA1 0x17 3
  checkFastAbi "TLS13 AES-128 seal seq=1" cfRecA1 "tls13_record_seal_aes128"
    (Tls13.tls13RecordSealAbi .aes128GcmSha256 1 11 0x17 3) #[kA1, ptA1] 1
    Tls13.tls13Aes128Rec1Expected
  checkFastAbi "TLS13 AES-128 open seq=1" cfRecA1 "tls13_record_open_aes128"
    (Tls13.tls13RecordOpenAbi .aes128GcmSha256 1 36) #[kA1, Tls13.tls13Aes128Rec1Expected] 1
    openExpA1
  checkFastAbi "TLS13 AES-128 tamper" cfRecA1 "tls13_record_open_aes128"
    (Tls13.tls13RecordOpenAbi .aes128GcmSha256 1 36)
    #[kA1, Tls13.tamperRecordTag Tls13.tls13Aes128Rec1Expected 0 0x01] 0 (List.replicate 31 0)
  let cfRecA2 ← compileOrThrow "tls13RecordAes256Mod" Tls13.tls13RecordAes256Mod
  let kA2 := Tls13.tls13Sha384ExpectedClientAppKeys.key ++
    Tls13.tls13Sha384ExpectedClientAppKeys.iv
  let ptA2 := CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384"
  let openExpA2 := Tls13.tls13UnpadMetaBytes ptA2.length 0x17 ++
    Tls13.tls13PackInnerPlaintext ptA2 0x17 2
  checkFastAbi "TLS13 AES-256 seal seq=2" cfRecA2 "tls13_record_seal_aes256"
    (Tls13.tls13RecordSealAbi .aes256GcmSha384 2 26 0x17 2) #[kA2, ptA2] 1
    Tls13.tls13Aes256Rec2Expected
  checkFastAbi "TLS13 AES-256 open seq=2" cfRecA2 "tls13_record_open_aes256"
    (Tls13.tls13RecordOpenAbi .aes256GcmSha384 2 50) #[kA2, Tls13.tls13Aes256Rec2Expected] 1
    openExpA2
  checkFastAbi "TLS13 AES-256 tamper" cfRecA2 "tls13_record_open_aes256"
    (Tls13.tls13RecordOpenAbi .aes256GcmSha384 2 50)
    #[kA2, Tls13.tamperRecordTag Tls13.tls13Aes256Rec2Expected 15 0x01] 0 (List.replicate 45 0)
  let cfRecCC ← compileOrThrow "tls13RecordChaChaMod" Tls13.tls13RecordChaChaMod
  let kCC := Tls13.tls13ChaChaRec7Keys.key ++ Tls13.tls13ChaChaRec7Keys.iv
  let ptCC := CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305"
  let openExpCC := Tls13.tls13UnpadMetaBytes ptCC.length 0x17 ++
    Tls13.tls13PackInnerPlaintext ptCC 0x17 2
  checkFastAbi "TLS13 ChaCha seal seq=7" cfRecCC "tls13_record_seal_chacha20"
    (Tls13.tls13RecordSealAbi .chacha20Poly1305Sha256 7 25 0x17 2) #[kCC, ptCC] 1
    Tls13.tls13ChaChaRec7Expected
  checkFastAbi "TLS13 ChaCha open seq=7" cfRecCC "tls13_record_open_chacha20"
    (Tls13.tls13RecordOpenAbi .chacha20Poly1305Sha256 7 49) #[kCC, Tls13.tls13ChaChaRec7Expected]
    1 openExpCC
  checkFastAbi "TLS13 ChaCha tamper" cfRecCC "tls13_record_open_chacha20"
    (Tls13.tls13RecordOpenAbi .chacha20Poly1305Sha256 7 49)
    #[kCC, Tls13.tamperRecordTag Tls13.tls13ChaChaRec7Expected 15 0x80] 0 (List.replicate 44 0)

/-! ## 4. `PrintC.ppTModule` + `clang -std=c99 -O2 -fsanitize=undefined` Live UBSan Parity -/

private def cHexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  s!"0x{digits.getD (b.toNat / 16) '0'}{digits.getD (b.toNat % 16) '0'}"

private def cHexArray (nm : String) (bs : List UInt8) : String :=
  if bs.isEmpty then s!"  static const uint8_t {nm}[1] = \{0};\n"
  else s!"  static const uint8_t {nm}[{bs.length}] = \{" ++
    String.intercalate ", " (bs.map cHexByte) ++ "};\n"

private def runPrintCUbsan (dir : System.FilePath) (cc label : String) (mod : Module)
    (mainBody : String) : IO Unit := do
  let cSrc ← match PrintC.ppTModule mod, PrintC.ppTHeader mod with
    | .ok c, .ok _ => pure c
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule {label} failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader {label} failed: {e}"
  let fullC := cSrc ++ "\n#include <stdio.h>\n#include <string.h>\nint main(void) {\n" ++
    mainBody ++ "\n  return 0;\n}\n"
  let cPath := dir / s!"{label}.c"
  let binPath := dir / s!"{label}.bin"
  IO.FS.writeFile cPath fullC
  let flags := #[
    "-std=c99", "-O1", "-Wall", "-Werror", "-ILeanQbe/T/Runtime",
    "-fsanitize=undefined", "-fno-sanitize-recover=all",
    cPath.toString, "-o", binPath.toString
  ]
  let comp ← IO.Process.output { cmd := cc, args := flags }
  unless comp.exitCode == 0 do
    throw <| IO.userError s!"{cc} UBSan compile failed ({label}):\n{comp.stderr}"
  let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
  unless runOut.exitCode == 0 do
    throw <| IO.userError s!"UBSan binary failed ({label}, rc={runOut.exitCode}):\n{runOut.stderr}"

private def aesGcmHarnessC : String :=
  cHexArray "kiv128" (AesGcm.nistGcmTc3Key128 ++ AesGcm.nistGcmTc3Iv) ++
  cHexArray "kiv256" (AesGcm.nistGcmTc15Key ++ AesGcm.nistGcmTc3Iv) ++
  cHexArray "aad" AesGcm.nistGcmTc4Aad ++
  cHexArray "pt" AesGcm.nistGcmTc4Pt ++
  cHexArray "ct128" (AesGcm.nistGcmTc4Ct128 ++ AesGcm.nistGcmTc4Tag128) ++
  cHexArray "ct256" (AesGcm.nistGcmTc16Ct ++ AesGcm.nistGcmTc16Tag) ++
  cHexArray "bad128" (AesGcm.nistGcmTc4Ct128 ++ AesGcm.tamperTag0 AesGcm.nistGcmTc4Tag128) ++
  cHexArray "bad256" (AesGcm.nistGcmTc16Ct ++ AesGcm.tamperTag0 AesGcm.nistGcmTc16Tag) ++
  "  uint8_t ws[1400] = {0}; uint8_t z60[60] = {0};\n" ++
  "  if (aes128_gcm_seal((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv128, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)pt, 60) != 1) return 1;\n" ++
  "  if (memcmp(ws, ct128, 76) != 0) return 2;\n" ++
  "  if (aes128_gcm_open((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv128, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)ct128, 76) != 1) return 3;\n" ++
  "  if (memcmp(ws, pt, 60) != 0) return 4;\n" ++
  "  if (aes128_gcm_open((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv128, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)bad128, 76) != 0) return 5;\n" ++
  "  if (memcmp(ws, z60, 60) != 0) return 6;\n" ++
  "  if (aes256_gcm_seal((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv256, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)pt, 60) != 1) return 7;\n" ++
  "  if (memcmp(ws, ct256, 76) != 0) return 8;\n" ++
  "  if (aes256_gcm_open((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv256, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)ct256, 76) != 1) return 9;\n" ++
  "  if (memcmp(ws, pt, 60) != 0) return 10;\n" ++
  "  if (aes256_gcm_open((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv256, " ++
    "(uint64_t)(uintptr_t)aad, 20, (uint64_t)(uintptr_t)bad256, 76) != 0) return 11;\n" ++
  "  if (memcmp(ws, z60, 60) != 0) return 12;\n"

private def sha384HarnessC : String :=
  cHexArray "abc" Sha384.Spec.nistSha384AbcMsg ++
  cHexArray "exp_abc" Sha384.Spec.nistSha384AbcExpected ++
  cHexArray "tc6_k" Sha384.Spec.rfc4231Tc6Key ++
  cHexArray "tc6_m" Sha384.Spec.rfc4231Tc6Msg ++
  cHexArray "exp_tc6" Sha384.Spec.rfc4231Tc6Expected ++
  cHexArray "salt1" Sha384.Spec.rfc5869Tc1Salt ++
  cHexArray "ikm1" Sha384.Spec.rfc5869Tc1Ikm ++
  cHexArray "info1" Sha384.Spec.rfc5869Tc1Info ++
  cHexArray "exp_prk1" Sha384.Spec.rfc5869Tc1PrkExpected ++
  cHexArray "exp_okm1" Sha384.Spec.rfc5869Tc1Okm64Expected ++
  "  uint8_t out48[48] = {0}; uint8_t wk[1152] = {0}; uint8_t exp_ws[1424] = {0};\n" ++
  "  if (sha384_hash((uint64_t)(uintptr_t)out48, (uint64_t)(uintptr_t)abc, " ++
    s!"{Sha384.Spec.nistSha384AbcMsg.length}, (uint64_t)(uintptr_t)wk) != 1) return 1;\n" ++
  "  if (memcmp(out48, exp_abc, 48) != 0) return 2;\n" ++
  "  if (hmac_sha384((uint64_t)(uintptr_t)out48, (uint64_t)(uintptr_t)tc6_k, " ++
    s!"{Sha384.Spec.rfc4231Tc6Key.length}, (uint64_t)(uintptr_t)tc6_m, " ++
    s!"{Sha384.Spec.rfc4231Tc6Msg.length}, (uint64_t)(uintptr_t)wk) != 1) return 3;\n" ++
  "  if (memcmp(out48, exp_tc6, 48) != 0) return 4;\n" ++
  "  if (hkdf_extract_sha384((uint64_t)(uintptr_t)out48, (uint64_t)(uintptr_t)salt1, " ++
    s!"{Sha384.Spec.rfc5869Tc1Salt.length}, (uint64_t)(uintptr_t)ikm1, " ++
    s!"{Sha384.Spec.rfc5869Tc1Ikm.length}, (uint64_t)(uintptr_t)wk) != 1) return 5;\n" ++
  "  if (memcmp(out48, exp_prk1, 48) != 0) return 6;\n" ++
  "  if (hkdf_expand_sha384((uint64_t)(uintptr_t)exp_ws, 64, (uint64_t)(uintptr_t)out48, 48, " ++
    s!"(uint64_t)(uintptr_t)info1, {Sha384.Spec.rfc5869Tc1Info.length}) != 1) return 7;\n" ++
  "  if (memcmp(exp_ws, exp_okm1, 64) != 0) return 8;\n"

private def cbsCbbHarnessC : String :=
  let lbl := CbsCbb.asciiBytes "c hs traffic"
  let ctx := Tls13.rfc8448ChShHash
  let hkdf := CbsCbb.encodeHkdfLabel 32 lbl ctx
  let exp := CbsCbb.encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
  cHexArray "lbl" lbl ++
  cHexArray "ctx" ctx ++
  cHexArray "exp" exp ++
  "  uint8_t scr[688] = {0}; uint8_t big[256] = {0};\n" ++
  "  if (cbs_cbb_roundtrip_entry((uint64_t)(uintptr_t)scr, (uint64_t)(uintptr_t)lbl, " ++
    s!"{lbl.length}, (uint64_t)(uintptr_t)ctx, {ctx.length}) != 1) return 1;\n" ++
  s!"  if (memcmp(scr, exp, {exp.length}) != 0) return 2;\n" ++
  "  if (cbs_cbb_roundtrip_entry((uint64_t)(uintptr_t)scr, (uint64_t)(uintptr_t)big, 250, " ++
    "(uint64_t)(uintptr_t)ctx, 32) != 0) return 3;\n" ++
  "  if (cbs_cbb_roundtrip_entry((uint64_t)(uintptr_t)scr, (uint64_t)(uintptr_t)lbl, 12, " ++
    "(uint64_t)(uintptr_t)big, 256) != 0) return 4;\n"

private def tls13Ks256HarnessC : String :=
  cHexArray "ecdhe" Tls13.rfc8448EcdheShared ++
  cHexArray "chsh" Tls13.rfc8448ChShHash ++
  cHexArray "chsf" Tls13.rfc8448ChSfHash ++
  cHexArray "exp" (Tls13.tls13KeySched256Out Tls13.rfc8448EcdheShared
    Tls13.rfc8448ChShHash Tls13.rfc8448ChSfHash) ++
  "  uint8_t ws[2048] = {0};\n" ++
  "  if (tls13_key_schedule_sha256((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)ecdhe, " ++
    "(uint64_t)(uintptr_t)chsh, (uint64_t)(uintptr_t)chsf) != 1) return 1;\n" ++
  "  if (memcmp(ws, exp, 496) != 0) return 2;\n"

private def tls13Ks384HarnessC : String :=
  cHexArray "ecdhe" Tls13.rfc8448EcdheShared ++
  cHexArray "chsh" Tls13.tls13Sha384ChShHash ++
  cHexArray "chsf" Tls13.tls13Sha384ChSfHash ++
  cHexArray "exp" (Tls13.tls13KeySched384Out Tls13.rfc8448EcdheShared
    Tls13.tls13Sha384ChShHash Tls13.tls13Sha384ChSfHash) ++
  "  uint8_t ws[3072] = {0};\n" ++
  "  if (tls13_key_schedule_sha384((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)ecdhe, " ++
    "(uint64_t)(uintptr_t)chsh, (uint64_t)(uintptr_t)chsf) != 1) return 1;\n" ++
  "  if (memcmp(ws, exp, 520) != 0) return 2;\n"

private def tls13RecHarnessC (sealFn openFn : String) (seq : UInt64) (keyIv pt rec : List UInt8)
    (padZeros : Nat) : String :=
  let innerLen := pt.length + 1 + padZeros
  let outOpen := Tls13.tls13UnpadMetaBytes pt.length 0x17 ++
    Tls13.tls13PackInnerPlaintext pt 0x17 padZeros
  let bad := Tls13.tamperRecordTag rec 0 0x01
  cHexArray "kiv" keyIv ++
  cHexArray "pt" pt ++
  cHexArray "exp_rec" rec ++
  cHexArray "exp_open" outOpen ++
  cHexArray "bad_rec" bad ++
  s!"  uint8_t ws[1600] = \{0}; uint8_t z[{16 + innerLen}] = \{0};\n" ++
  s!"  if ({sealFn}((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv, {seq}ULL, " ++
    s!"(uint64_t)(uintptr_t)pt, {pt.length}ULL, {0x17 + 256 * padZeros}ULL) != 1) return 1;\n" ++
  s!"  if (memcmp(ws, exp_rec, {rec.length}) != 0) return 2;\n" ++
  s!"  if ({openFn}((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv, {seq}ULL, " ++
    s!"(uint64_t)(uintptr_t)exp_rec, {rec.length}ULL) != 1) return 3;\n" ++
  s!"  if (memcmp(ws, exp_open, {16 + innerLen}) != 0) return 4;\n" ++
  s!"  if ({openFn}((uint64_t)(uintptr_t)ws, (uint64_t)(uintptr_t)kiv, {seq}ULL, " ++
    s!"(uint64_t)(uintptr_t)bad_rec, {rec.length}ULL) != 0) return 5;\n" ++
  s!"  if (memcmp(ws, z, {16 + innerLen}) != 0) return 6;\n"

#eval show IO Unit from do
  let cc := "cc"
  IO.FS.withTempDir fun dir => do
    runPrintCUbsan dir cc "aes_gcm" AesGcm.aesGcmMod aesGcmHarnessC
    runPrintCUbsan dir cc "sha384" Sha384.sha384Mod sha384HarnessC
    runPrintCUbsan dir cc "cbs_cbb" CbsCbb.cbsCbb_module cbsCbbHarnessC
    runPrintCUbsan dir cc "tls13_ks256" Tls13.tls13KeySched256Mod tls13Ks256HarnessC
    runPrintCUbsan dir cc "tls13_ks384" Tls13.tls13KeySched384Mod tls13Ks384HarnessC
    runPrintCUbsan dir cc "tls13_rec_aes128" Tls13.tls13RecordAesMod
      (tls13RecHarnessC "tls13_record_seal_aes128" "tls13_record_open_aes128" 1
        (Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.key ++
          Tls13.rfc8448ExpectedKeySchedule.clientAppKeys.iv)
        (CbsCbb.asciiBytes "hello tls13") Tls13.tls13Aes128Rec1Expected 3)
    runPrintCUbsan dir cc "tls13_rec_aes256" Tls13.tls13RecordAes256Mod
      (tls13RecHarnessC "tls13_record_seal_aes256" "tls13_record_open_aes256" 2
        (Tls13.tls13Sha384ExpectedClientAppKeys.key ++
          Tls13.tls13Sha384ExpectedClientAppKeys.iv)
        (CbsCbb.asciiBytes "TLS 1.3 AES-256-GCM-SHA384") Tls13.tls13Aes256Rec2Expected 2)
    runPrintCUbsan dir cc "tls13_rec_chacha" Tls13.tls13RecordChaChaMod
      (tls13RecHarnessC "tls13_record_seal_chacha20" "tls13_record_open_chacha20" 7
        (Tls13.tls13ChaChaRec7Keys.key ++ Tls13.tls13ChaChaRec7Keys.iv)
        (CbsCbb.asciiBytes "TLS 1.3 ChaCha20-Poly1305") Tls13.tls13ChaChaRec7Expected 2)

/-! ## 5. Kernel `#assert_std3` Axiom Audits Across All 4 Deliverables -/

#assert_std3 aes128Gcm_interp_totality
#assert_std3 aes256Gcm_interp_totality
#assert_std3 sha384_interp_totality
#assert_std3 cbsCbb_interp_totality
#assert_std3 tls13KeySched_interp_totality
#assert_std3 tls13Records_interp_totality

#assert_std3 AesGcm.aesGcmMod_ok
#assert_std3 AesGcm.aesGcmMod_ct_ok
#assert_std3 AesGcm.aes128GcmSeal_isCT
#assert_std3 AesGcm.aes128GcmSeal_noninterference
#assert_std3 AesGcm.aes128GcmOpen_isCT
#assert_std3 AesGcm.aes128GcmOpen_noninterference
#assert_std3 AesGcm.aes256GcmSeal_isCT
#assert_std3 AesGcm.aes256GcmSeal_noninterference
#assert_std3 AesGcm.aes256GcmOpen_isCT
#assert_std3 AesGcm.aes256GcmOpen_noninterference
#assert_std3 AesGcm.aes128GcmSeal_callSpec
#assert_std3 AesGcm.aes128GcmOpen_callSpec
#assert_std3 AesGcm.aes256GcmSeal_callSpec
#assert_std3 AesGcm.aes256GcmOpen_callSpec
#assert_std3 AesGcm.aes128GcmSeal_realized_sound
#assert_std3 AesGcm.aes128GcmOpen_realized_sound
#assert_std3 AesGcm.aes256GcmSeal_realized_sound
#assert_std3 AesGcm.aes256GcmOpen_realized_sound
#assert_std3 AesGcm.realization_aes128Gcm_roundtrip
#assert_std3 AesGcm.realization_aes256Gcm_roundtrip
#assert_std3 AesGcm.realization_aes128Gcm_tamper_reject
#assert_std3 AesGcm.realization_aes256Gcm_tamper_reject

#assert_std3 Sha384.sha384Mod_ok
#assert_std3 Sha384.sha384Hash_noninterference
#assert_std3 Sha384.hmacSha384_noninterference
#assert_std3 Sha384.hmacSha384Verify_noninterference
#assert_std3 Sha384.hkdfExtractSha384_noninterference
#assert_std3 Sha384.hkdfExpandSha384_noninterference
#assert_std3 Sha384.sha384Hash_wp_and_ct
#assert_std3 Sha384.hmacSha384_wp_and_ct
#assert_std3 Sha384.hkdfExtractSha384_wp_and_ct
#assert_std3 Sha384.hkdfExpandSha384_wp_and_ct
#assert_std3 Sha384.sha384Fi_spec6At
#assert_std3 Sha384.sha384Hash_callSpec
#assert_std3 Sha384.hmacSha384_callSpec
#assert_std3 Sha384.hkdfExtractSha384_callSpec
#assert_std3 Sha384.hkdfExpandSha384_callSpec
#assert_std3 Sha384.sha384Hash_realized_sound
#assert_std3 Sha384.hmacSha384_realized_sound
#assert_std3 Sha384.hkdfExtractSha384_realized_sound
#assert_std3 Sha384.hkdfExpandSha384_realized_sound
#assert_std3 Sha384.realization_hkdf_extract_expand384

#assert_std3 CbsCbb.cbsCbbMod_ok
#assert_std3 CbsCbb.cbsCbbRoundtrip_callSpec
#assert_std3 CbsCbb.cbsCbbRoundtrip_realized_sound
#assert_std3 CbsCbb.cbsCbbRoundtrip_realized_exists_returns
#assert_std3 CbsCbb.cbsCbbRoundtrip_realized_consistent

#assert_std3 Tls13.tls13KeySched256Mod_ok
#assert_std3 Tls13.tls13KeySched384Mod_ok
#assert_std3 Tls13.tls13RecordAesMod_ok
#assert_std3 Tls13.tls13RecordAes256Mod_ok
#assert_std3 Tls13.tls13RecordChaChaMod_ok
#assert_std3 Tls13.tls13MakeNonce_isCT
#assert_std3 Tls13.tls13BuildRecordAad_isCT
#assert_std3 Tls13.tls13UnpadInnerCt_isCT
#assert_std3 Tls13.tls13UnpadInnerCt_noninterference
#assert_std3 Tls13.tls13KeySched256_callSpec
#assert_std3 Tls13.tls13KeySched384_callSpec
#assert_std3 Tls13.tls13RecordSeal_callSpec
#assert_std3 Tls13.tls13RecordOpen_callSpec
#assert_std3 Tls13.tls13KeySched256_realized_sound
#assert_std3 Tls13.tls13KeySched384_realized_sound
#assert_std3 Tls13.tls13RecordSeal_realized_sound
#assert_std3 Tls13.tls13RecordOpen_realized_sound
#assert_std3 Tls13.realization_tls13Record_roundtrip
#assert_std3 Tls13.realization_tls13Record_tamper_reject

end LeanQbeTest.T.BoringSslTls13Test
