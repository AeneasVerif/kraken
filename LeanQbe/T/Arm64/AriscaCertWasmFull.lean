/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Arm64.AriscaCert
public import LeanQbe.T.Arm64.AriscaCertBounds
public import LeanQbe.T.MainLinkReuseCover
public import LeanQbe.T.Examples.Arisca.WasmFull.Link
import LeanQbe.T.MainCertElab
import LeanQbe.T.MainLinkReuseElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AriscaCertBounds
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# Whole-Module AAPCS64 Arm64 `LinkedCert` for Track-1B Full Wasm-ARiSCA (`Arm64.AriscaCertWasmFull`)

Reuses the frozen 45-function `ariscaArm64Cert` (`AriscaCertS0`..`S4`, zero edits / zero
recompilation) via `MainLinkReuseCover.relinkLinkedCertCover` (`CompiledChunk.relinkCover`),
compiles only the `2` Track-1B host wrappers (`fullHostFns`, `maxBound := 32768`,
`wasmGuestStackBound := 30720`), appends them into `ariscaArm64WasmFullCert` (`47` fns), and
exports dual-entry `FnSpec` + concrete Kraken AArch64 `Eventually` guest-linking soundness theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Arm64 Kraken
open LeanQbe.T.Arm64.AriscaCert
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof
open LeanQbe.T.Examples.Arisca.WasmFull

/-! ## 1. Relink Frozen `ariscaArm64Cert` (`0` `AriscaCertS*` Edits) & Compile 2 Wrappers -/

/-- Uniform native hardware stack budget allocated for the Wasm guest entry (`30 KiB`, leaving
`2 KiB` for the `2` host wrapper frames inside `maxBound = 32768`). -/
@[expose] def wasmGuestStackBoundArm64 : Nat := 30720

/-- External callee table of `ariscaArm64WasmFullCert` (single Wasm guest entry). -/
@[expose] def ariscaArm64WasmFullExt : List (SigEntry × Nat) :=
  [(wasmGuestExtern.sig, wasmGuestStackBoundArm64)]

eval_raw_callees! ariscaArm64RawCallees armLegalTarget ariscaFns

private theorem ariscaArm64_raw_chk :
    checkRawCallsCover armLegalTarget ariscaFns ariscaArm64RawCallees = true := by
  t_kernel_rfl

theorem ariscaArm64_raw_cov :
    CalleesCover armLegalTarget (chunksFns ariscaArm64Cert.chunks) ariscaArm64RawCallees := by
  rw [← ariscaArm64Cert.fns_eq]
  exact calleesCover_of_checkRaw ariscaModule_wf ariscaArm64_raw_chk

theorem ariscaArm64_relink_agree :
    checkChunksExtAgreeOn ariscaArm64RawCallees ariscaArm64Cert.chunks [] = true := by
  t_kernel_rfl

theorem ariscaArm64_relink_chk :
    checkChunksExt ariscaArm64WasmFullExt
      (relinkChunkListCover ariscaArm64Cert.chunks [] ariscaArm64RawCallees
        ariscaArm64_raw_cov ariscaArm64_relink_agree) = true := by
  t_kernel_rfl

/-- Frozen 45-fn `ariscaArm64Cert` relinked under `ariscaArm64WasmFullExt` via
`MainLinkReuseCover.relinkLinkedCertCover`, preserving `code` and `bounds` verbatim. -/
@[expose] noncomputable def ariscaArm64Relinked :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      ariscaModule ariscaArm64WasmFullExt [] 0 2048 :=
  relinkLinkedCertCover ariscaArm64Cert rfl [] ariscaArm64RawCallees
    ariscaArm64_raw_cov ariscaArm64_relink_agree ariscaArm64_relink_chk

theorem ariscaArm64Relinked_preserves_code_bounds :
    ariscaArm64Relinked.code = ariscaArm64Cert.code ∧
      ariscaArm64Relinked.bounds = ariscaArm64Cert.bounds :=
  ⟨relinkLinkedCertCover_code _ _ _ _ _ _ _, relinkLinkedCertCover_bounds _ _ _ _ _ _ _⟩

compile_linked_chunks! ariscaArm64FullWrapperCert
  armTarget armLayout armLegalTarget armLabelClean
  ({ fns := fullHostFns } : Module) 2
  (maxBound := 32768)
  (ext := (wasmGuestExtern.sig, 30720) :: ariscaArm64AllExt)
  (pruneExt := true)

theorem ariscaArm64WasmFull_link_chk :
    checkLinkList armLayout ariscaArm64WasmFullExt
      (ariscaArm64Relinked.chunks ++ ariscaArm64FullWrapperCert.chunks) = true := by
  t_kernel_rfl

/-- Full 47-function AAPCS64 Arm64 `LinkedCert` for `hostAriscaFullMod` (`maxBound := 32768`),
assembled with zero recompilation of `AriscaCertS0`..`S4`. -/
@[expose] noncomputable def ariscaArm64WasmFullCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      hostAriscaFullMod ariscaArm64WasmFullExt [] 0 32768 :=
  ariscaArm64Relinked.append ariscaArm64FullWrapperCert rfl ariscaArm64WasmFull_link_chk

/-! ## 2. Standalone Certificate, Code-Preservation & Stack-Bound Theorems -/

private theorem chunksCode_append_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksCode (cs₁ ++ cs₂) = chunksCode cs₁ ++ chunksCode cs₂
  | [], _ => rfl
  | _ :: cs₁, cs₂ => by
      simp only [List.cons_append, chunksCode, chunksCode_append_eq cs₁ cs₂, List.append_assoc]

theorem ariscaArm64WasmFull_code_eq :
    ariscaArm64WasmFullCert.code = ariscaArm64Cert.code ++ ariscaArm64FullWrapperCert.code := by
  have h1 : ariscaArm64WasmFullCert.code =
      ariscaArm64Relinked.code ++ ariscaArm64FullWrapperCert.code := by
    dsimp only [ariscaArm64WasmFullCert, LinkedCert.append, LinkedCert.code, LinkedCert.compiled,
      linkCompiledList]
    exact chunksCode_append_eq ariscaArm64Relinked.chunks ariscaArm64FullWrapperCert.chunks
  rw [h1, ariscaArm64Relinked_preserves_code_bounds.1]

theorem ariscaArm64WasmFull_bounds_len : ariscaArm64WasmFullCert.bounds.length = 47 := by
  exact ariscaArm64WasmFullCert.bounds_length

theorem ariscaArm64WasmFull_legalSigAll : LegalSigAll armLegalTarget hostAriscaFullMod.fns :=
  hostAriscaFullMod_legalSigAll rfl rfl rfl

theorem ariscaArm64WasmFull_aig_bound_le :
    ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig" ≤ 32768 :=
  ariscaArm64WasmFullCert.bound_le_max "arisca_full_solve_and_check_aig"

theorem ariscaArm64WasmFull_bytes_bound_le :
    ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  ariscaArm64WasmFullCert.bound_le_max "arisca_full_solve_and_check_bytes"

/-! ## 3. Guest-Linked AAPCS64 Arm64 `FnSpec` & Kraken `Eventually` Soundness Theorems -/

section Generic
variable [hh : Host]

/-- Multi-chunk `MainLinkScc` AAPCS64 Arm64 `FnSpec` composition linking ANY `.acyc` compiled Wasm
guest (`cEntry.bound "arisca_wasm_solve_aig" ≤ 30720`) with `ariscaArm64WasmFullCert` on any shared
AArch64 host `[hh : Host]` (`IsInfixAt` + `Host.LabelsUnique`). -/
theorem ariscaArm64WasmFull_linked_scc_chunks_fnSpec
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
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
    (armTarget.Defined hh "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined hh "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  linked_scc_chunks_full_fnSpec hdec hwf hname hmem hft guestChunks hacyc hsub hchkExt hcalls hnd
    hcEntry hfEntry hbound (by decide) ariscaArm64WasmFullCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- `LinkedCertScc` AAPCS64 Arm64 `FnSpec` composition linking ANY `.acyc` `LinkedCertScc` guest
(`guestCert.bound "arisca_wasm_solve_aig" ≤ 30720`) with `ariscaArm64WasmFullCert` on any shared
AArch64 host `[hh : Host]` (e.g. a live `.so` host bridged by `LinkedCertScc.code_infix_of_prog`).
-/
theorem ariscaArm64WasmFull_linked_certScc_fnSpec
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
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
    (armTarget.Defined hh "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined hh "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  linked_certScc_full_fnSpec hdec hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound
    (by decide) ariscaArm64WasmFullCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Closed concrete AAPCS64 Arm64 Kraken `Eventually` soundness theorem for
`"arisca_full_solve_and_check_bytes"` (`X0..X4 → X0`, `spec ∈ {0, 1, 2}`): preserves
`WasmMemInv` over `(arBytesDescMem ⋆ bytes ⋆ region ⋆ R)` on all Wasm outcomes, and
`X0 = 20#64 → spec.toNat ≤ 2 ∧ ∃ g, parseAig ... = some g ∧ ariscaCircuitProp ... g`. -/
theorem ariscaArm64WasmFull_bytes_eventually
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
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
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m',
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
              (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext))
      ⟨s, Labels.label "arisca_full_solve_and_check_bytes"⟩ := by
  have hspPre := arm64BenchAbi.raReg_spEntry_of_stackPre ⟨hra, hsp⟩
  have hmemEntry : (armTarget.mach.mem s =⋆ Eq m ⋆
      armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) := by
    dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds, get]
    simp only [region_zero, Std.ExtHashMap.sep_emp]
    exact hmemS
  have hEv := linked_full_bytes_sound hdec hwf hname hmem hft guestChunks hacyc hsub hchkExt hcalls
    hnd hcEntry hfEntry hbound (by decide) ariscaArm64WasmFullCert hh k_g k_h hc_g hc_h hu
    rfl rfl rfl bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes
    memBase memLen memCap R haigLen hmemPre s ra Rext
    (arm64BenchAbi.argsIn_5 hx0 hx1 hx2 hx3 hx4) hspPre.1 hspPre.2 hmemEntry
  refine eventually_weaken _ _ _ _ ?_ hEv
  rintro st ⟨hpc, ret, m', h20, hinv, hrets, hrest, hm'⟩
  have hx0r : (st.data.regs.getXReg .X0).toBitVec = ret := arm64BenchAbi.retGpr_eq_of_retsIn hrets
  have hmOut : (st.data.dmem =⋆ Eq m' ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext) := by
    dsimp only [Target.Exit, armTarget, armFrame, get] at hm'
    simp only [Nat.add_zero] at hm'
    exact hm'
  exact ⟨hpc, fun r hr => arm64BenchAbi.calleeSavedOk_of_restored hrest r hr,
    arm64BenchAbi.spRestored_of_restored hrest, m', by rw [hx0r]; exact h20, hinv, hmOut⟩

end Generic

end LeanQbe.T.Arm64.AriscaCertWasmFull
