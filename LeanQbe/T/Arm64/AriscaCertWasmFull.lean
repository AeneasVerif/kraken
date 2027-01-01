/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Arm64.AriscaCert
public import LeanQbe.T.Examples.Arisca.Build.CertWasmKit
public import LeanQbe.T.Examples.Arisca.Build.Arm64.WasmFullWrappers
import LeanQbe.T.MainLinkReuseElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Src.Module

/-!
# Whole-Module AAPCS64 Arm64 `LinkedCert` for Track-1B Full Wasm-ARiSCA (`Arm64.AriscaCertWasmFull`)

Instantiates `Arisca.Build.CertWasmKit` over `ariscaArm64Cert` and `Build.Arm64.WasmFullWrappers`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmFull

open Std Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbe.T.Arm64.AriscaCert
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build.CertWasmKit

@[expose] def wasmGuestStackBoundArm64 : Nat := wasmGuestStackBound
@[expose] def ariscaArm64WasmFullExt : List (SigEntry × Nat) := ariscaWasmFullExt

eval_raw_callees! ariscaArm64RawCallees armLegalTarget ariscaFns

private theorem ariscaArm64_raw_chk :
    checkRawCallsCover armLegalTarget ariscaFns ariscaArm64RawCallees = true := by t_kernel_rfl

theorem ariscaArm64_raw_cov :
    CalleesCover armLegalTarget (chunksFns ariscaArm64Cert.chunks) ariscaArm64RawCallees :=
  arisca_raw_cov_of_chk ariscaArm64Cert ariscaArm64_raw_chk

theorem ariscaArm64_relink_agree :
    checkChunksExtAgreeOn ariscaArm64RawCallees ariscaArm64Cert.chunks [] = true := by t_kernel_rfl

theorem ariscaArm64_relink_chk :
    checkChunksExt ariscaArm64WasmFullExt
      (relinkChunkListCover ariscaArm64Cert.chunks [] ariscaArm64RawCallees
        ariscaArm64_raw_cov ariscaArm64_relink_agree) = true := by t_kernel_rfl

@[expose] noncomputable def ariscaArm64Relinked :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      ariscaModule ariscaArm64WasmFullExt [] 0 2048 :=
  mkAriscaRelinked ariscaArm64Cert ariscaArm64RawCallees
    ariscaArm64_raw_cov ariscaArm64_relink_agree ariscaArm64_relink_chk

theorem ariscaArm64Relinked_preserves_code_bounds :
    ariscaArm64Relinked.code = ariscaArm64Cert.code ∧
      ariscaArm64Relinked.bounds = ariscaArm64Cert.bounds :=
  ariscaRelinked_preserves_code_bounds ariscaArm64Cert ariscaArm64RawCallees
    ariscaArm64_raw_cov ariscaArm64_relink_agree ariscaArm64_relink_chk

noncomputable abbrev ariscaArm64FullWrapperCert :=
  LeanQbe.T.Examples.Arisca.Build.Arm64.WasmFullWrappers.wrapperLC

theorem ariscaArm64WasmFull_link_chk :
    checkLinkList armLayout ariscaArm64WasmFullExt
      (ariscaArm64Relinked.chunks ++ ariscaArm64FullWrapperCert.chunks) = true := by t_kernel_rfl

@[expose] noncomputable def ariscaArm64WasmFullCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      hostAriscaFullMod ariscaArm64WasmFullExt [] 0 32768 :=
  ariscaArm64Relinked.append ariscaArm64FullWrapperCert rfl ariscaArm64WasmFull_link_chk

theorem ariscaArm64WasmFull_code_eq :
    ariscaArm64WasmFullCert.code = ariscaArm64Cert.code ++ ariscaArm64FullWrapperCert.code :=
  linkedCert_code_eq_of_chunks ariscaArm64Cert ariscaArm64Relinked ariscaArm64FullWrapperCert
    ariscaArm64WasmFullCert rfl ariscaArm64Relinked_preserves_code_bounds.1

theorem ariscaArm64WasmFull_bounds_len : ariscaArm64WasmFullCert.bounds.length = 47 :=
  ariscaArm64WasmFullCert.bounds_length

theorem ariscaArm64WasmFull_legalSigAll : LegalSigAll armLegalTarget hostAriscaFullMod.fns :=
  hostAriscaFullMod_legalSigAll rfl rfl rfl

theorem ariscaArm64WasmFull_aig_bound_le :
    ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig" ≤ 32768 :=
  ariscaArm64WasmFullCert.bound_le_max "arisca_full_solve_and_check_aig"

theorem ariscaArm64WasmFull_bytes_bound_le :
    ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  ariscaArm64WasmFullCert.bound_le_max "arisca_full_solve_and_check_bytes"

section Generic
variable [hh : Host]

theorem ariscaArm64WasmFull_linked_scc_chunks_fnSpec
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk armTarget armLegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk armTarget armLegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    wasmFullDualEntriesSpec ariscaArm64WasmFullCert hh :=
  linked_scc_chunks_full_fnSpec hdec haux hwf hname hmem hft guestChunks hacyc hsub hchkExt
    hcalls hnd hcEntry hfEntry hbound (by decide) ariscaArm64WasmFullCert hh k_g k_h hc_g hc_h hu
    rfl rfl rfl

theorem ariscaArm64WasmFull_linked_certScc_fnSpec
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    wasmFullDualEntriesSpec ariscaArm64WasmFullCert hh :=
  linked_certScc_full_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound
    (by decide) ariscaArm64WasmFullCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

theorem ariscaArm64WasmFull_bytes_eventually
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk armTarget armLegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk armTarget armLegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaArm64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = bytesDescPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = vmCtx)
    (hx2 : (s.regs.getXReg .X2).toBitVec = fuel)
    (hx3 : (s.regs.getXReg .X3).toBitVec = workPtr)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workLen)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) :
    Eventually (step1 Host.exe)
      (wasmFullBytesPost arm64BenchAbi bytesDescPtr vmCtx workPtr workLen aigPtr aigLen spec
        aigBytes memBase memLen memCap R s ra
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") Rext)
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  wasmFull_bytes_eventually_of_fnSpec arm64BenchAbi hh
    (ariscaArm64WasmFull_linked_scc_chunks_fnSpec hdec haux hwf hname hmem hft guestChunks hacyc
      hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu).2.2
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hx0 hx1 hx2 hx3 hx4 ⟨hra, hsp⟩ hmemS

end Generic

end LeanQbe.T.Arm64.AriscaCertWasmFull
