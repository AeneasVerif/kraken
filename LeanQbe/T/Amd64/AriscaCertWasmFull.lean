/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Amd64.AriscaCert
public import LeanQbe.T.Examples.Arisca.Build.CertWasmKit
public import LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers
import LeanQbe.T.MainLinkReuseElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Src.Module

/-!
# Whole-Module SysV x86-64 `LinkedCert` for Track-1B Full Wasm-ARiSCA (`Amd64.AriscaCertWasmFull`)

Instantiates `Arisca.Build.CertWasmKit` over `ariscaX64Cert` and `Build.Amd64.WasmFullWrappers`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmFull

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.T.Amd64.AriscaCert
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build.CertWasmKit

@[expose] def wasmGuestStackBoundX64 : Nat := wasmGuestStackBound
@[expose] def ariscaX64WasmFullExt : List (SigEntry × Nat) := ariscaWasmFullExt

eval_raw_callees! ariscaX64RawCallees x64LegalTarget ariscaFns

private theorem ariscaX64_raw_chk :
    checkRawCallsCover x64LegalTarget ariscaFns ariscaX64RawCallees = true := by t_kernel_rfl

theorem ariscaX64_raw_cov :
    CalleesCover x64LegalTarget (chunksFns ariscaX64Cert.chunks) ariscaX64RawCallees :=
  arisca_raw_cov_of_chk ariscaX64Cert ariscaX64_raw_chk

theorem ariscaX64_relink_agree :
    checkChunksExtAgreeOn ariscaX64RawCallees ariscaX64Cert.chunks [] = true := by t_kernel_rfl

theorem ariscaX64_relink_chk :
    checkChunksExt ariscaX64WasmFullExt
      (relinkChunkListCover ariscaX64Cert.chunks [] ariscaX64RawCallees
        ariscaX64_raw_cov ariscaX64_relink_agree) = true := by t_kernel_rfl

@[expose] noncomputable def ariscaX64Relinked :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ariscaModule ariscaX64WasmFullExt [] 0 2048 :=
  mkAriscaRelinked ariscaX64Cert ariscaX64RawCallees
    ariscaX64_raw_cov ariscaX64_relink_agree ariscaX64_relink_chk

theorem ariscaX64Relinked_preserves_code_bounds :
    ariscaX64Relinked.code = ariscaX64Cert.code ∧
      ariscaX64Relinked.bounds = ariscaX64Cert.bounds :=
  ariscaRelinked_preserves_code_bounds ariscaX64Cert ariscaX64RawCallees
    ariscaX64_raw_cov ariscaX64_relink_agree ariscaX64_relink_chk

noncomputable abbrev ariscaX64FullWrapperCert :=
  LeanQbe.T.Examples.Arisca.Build.Amd64.WasmFullWrappers.wrapperLC

theorem ariscaX64WasmFull_link_chk :
    checkLinkList x64Layout ariscaX64WasmFullExt
      (ariscaX64Relinked.chunks ++ ariscaX64FullWrapperCert.chunks) = true := by t_kernel_rfl

@[expose] noncomputable def ariscaX64WasmFullCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      hostAriscaFullMod ariscaX64WasmFullExt [] 0 32768 :=
  ariscaX64Relinked.append ariscaX64FullWrapperCert rfl ariscaX64WasmFull_link_chk

theorem ariscaX64WasmFull_code_eq :
    ariscaX64WasmFullCert.code = ariscaX64Cert.code ++ ariscaX64FullWrapperCert.code :=
  linkedCert_code_eq_of_chunks ariscaX64Cert ariscaX64Relinked ariscaX64FullWrapperCert
    ariscaX64WasmFullCert rfl ariscaX64Relinked_preserves_code_bounds.1

theorem ariscaX64WasmFull_bounds_len : ariscaX64WasmFullCert.bounds.length = 47 :=
  ariscaX64WasmFullCert.bounds_length

theorem ariscaX64WasmFull_legalSigAll : LegalSigAll x64LegalTarget hostAriscaFullMod.fns :=
  hostAriscaFullMod_legalSigAll rfl rfl rfl

theorem ariscaX64WasmFull_aig_bound_le :
    ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig" ≤ 32768 :=
  ariscaX64WasmFullCert.bound_le_max "arisca_full_solve_and_check_aig"

theorem ariscaX64WasmFull_bytes_bound_le :
    ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  ariscaX64WasmFullCert.bound_le_max "arisca_full_solve_and_check_bytes"

section Generic
variable [hh : Host]

theorem ariscaX64WasmFull_linked_scc_chunks_fnSpec
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk x64Target x64LegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk x64Target x64LegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    wasmFullDualEntriesSpec ariscaX64WasmFullCert hh :=
  linked_scc_chunks_full_fnSpec hdec haux hwf hname hmem hft guestChunks hacyc hsub hchkExt
    hcalls hnd hcEntry hfEntry hbound (by decide) ariscaX64WasmFullCert hh k_g k_h hc_g hc_h hu
    rfl rfl rfl

theorem ariscaX64WasmFull_linked_certScc_fnSpec
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    wasmFullDualEntriesSpec ariscaX64WasmFullCert hh :=
  linked_certScc_full_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound
    (by decide) ariscaX64WasmFullCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

theorem ariscaX64WasmFull_bytes_eventually
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk x64Target x64LegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk x64Target x64LegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt Host.prog k_g)
    (hc_h : ariscaX64WasmFullCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : MachineData) (ra : Int64) (Rext : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = bytesDescPtr) (hrsi : s.regs.get64 .rsi = vmCtx)
    (hrdx : s.regs.get64 .rdx = fuel) (hrcx : s.regs.get64 .rcx = workPtr)
    (hr8 : s.regs.get64 .r8 = workLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ Rext) :
    Eventually (step1 Host.exe)
      (wasmFullBytesPost x64BenchAbi bytesDescPtr vmCtx workPtr workLen aigPtr aigLen spec
        aigBytes memBase memLen memCap R s ra
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") Rext)
      ⟨s, Labels.label! "arisca_full_solve_and_check_bytes"⟩ :=
  wasmFull_bytes_eventually_of_fnSpec x64BenchAbi hh
    (ariscaX64WasmFull_linked_scc_chunks_fnSpec hdec haux hwf hname hmem hft guestChunks hacyc
      hsub hchkExt hcalls hnd hcEntry hfEntry hbound k_g k_h hc_g hc_h hu).2.2
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hrdi hrsi hrdx hrcx hr8 hsp hmemS

end Generic

end LeanQbe.T.Amd64.AriscaCertWasmFull
