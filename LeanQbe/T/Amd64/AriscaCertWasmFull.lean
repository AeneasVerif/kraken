/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Amd64.AriscaCert
public import LeanQbe.T.Amd64.AriscaCertBounds
public import LeanQbe.T.MainLinkReuseCover
public import LeanQbe.T.Examples.Arisca.WasmFull.Link
import LeanQbe.T.MainCertElab
import LeanQbe.T.MainLinkReuseElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AriscaCertBounds
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# Whole-Module SysV x86-64 `LinkedCert` for Track-1B Full Wasm-ARiSCA (`Amd64.AriscaCertWasmFull`)

Reuses the frozen 45-function `ariscaX64Cert` (`AriscaCertS0`..`S4`, zero edits / zero
recompilation) via `MainLinkReuseCover.relinkLinkedCertCover` (`CompiledChunk.relinkCover`),
compiles only the `2` Track-1B host wrappers (`fullHostFns`, `maxBound := 32768`,
`wasmGuestStackBound := 30720`), appends them into `ariscaX64WasmFullCert` (`47` fns), and
exports dual-entry `FnSpec` + concrete Kraken x64 `Eventually` guest-linking soundness theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64 Kraken
open LeanQbe.T.Amd64.AriscaCert
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof
open LeanQbe.T.Examples.Arisca.WasmFull

/-! ## 1. Relink Frozen `ariscaX64Cert` (`0` `AriscaCertS*` Edits) & Compile 2 Wrappers -/

/-- Uniform native hardware stack budget allocated for the Wasm guest entry (`30 KiB`, leaving
`2 KiB` for the `2` host wrapper frames inside `maxBound = 32768`). -/
@[expose] def wasmGuestStackBoundX64 : Nat := 30720

/-- External callee table of `ariscaX64WasmFullCert` (single Wasm guest entry). -/
@[expose] def ariscaX64WasmFullExt : List (SigEntry × Nat) :=
  [(wasmGuestExtern.sig, wasmGuestStackBoundX64)]

eval_raw_callees! ariscaX64RawCallees x64LegalTarget ariscaFns

private theorem ariscaX64_raw_chk :
    checkRawCallsCover x64LegalTarget ariscaFns ariscaX64RawCallees = true := by
  t_kernel_rfl

theorem ariscaX64_raw_cov :
    CalleesCover x64LegalTarget (chunksFns ariscaX64Cert.chunks) ariscaX64RawCallees := by
  rw [← ariscaX64Cert.fns_eq]
  exact calleesCover_of_checkRaw ariscaModule_wf ariscaX64_raw_chk

theorem ariscaX64_relink_agree :
    checkChunksExtAgreeOn ariscaX64RawCallees ariscaX64Cert.chunks [] = true := by
  t_kernel_rfl

theorem ariscaX64_relink_chk :
    checkChunksExt ariscaX64WasmFullExt
      (relinkChunkListCover ariscaX64Cert.chunks [] ariscaX64RawCallees
        ariscaX64_raw_cov ariscaX64_relink_agree) = true := by
  t_kernel_rfl

/-- Frozen 45-fn `ariscaX64Cert` relinked under `ariscaX64WasmFullExt` via
`MainLinkReuseCover.relinkLinkedCertCover`, preserving `code` and `bounds` verbatim. -/
@[expose] noncomputable def ariscaX64Relinked :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ariscaModule ariscaX64WasmFullExt [] 0 2048 :=
  relinkLinkedCertCover ariscaX64Cert rfl [] ariscaX64RawCallees
    ariscaX64_raw_cov ariscaX64_relink_agree ariscaX64_relink_chk

theorem ariscaX64Relinked_preserves_code_bounds :
    ariscaX64Relinked.code = ariscaX64Cert.code ∧
      ariscaX64Relinked.bounds = ariscaX64Cert.bounds :=
  ⟨relinkLinkedCertCover_code _ _ _ _ _ _ _, relinkLinkedCertCover_bounds _ _ _ _ _ _ _⟩

compile_linked_chunks! ariscaX64FullWrapperCert
  x64Target x64Layout x64LegalTarget x64LabelClean
  ({ fns := fullHostFns } : Module) 2
  (maxBound := 32768)
  (ext := (wasmGuestExtern.sig, 30720) :: ariscaX64AllExt)
  (pruneExt := true)

theorem ariscaX64WasmFull_link_chk :
    checkLinkList x64Layout ariscaX64WasmFullExt
      (ariscaX64Relinked.chunks ++ ariscaX64FullWrapperCert.chunks) = true := by
  t_kernel_rfl

/-- Full 47-function SysV x86-64 `LinkedCert` for `hostAriscaFullMod` (`maxBound := 32768`),
assembled with zero recompilation of `AriscaCertS0`..`S4`. -/
@[expose] noncomputable def ariscaX64WasmFullCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      hostAriscaFullMod ariscaX64WasmFullExt [] 0 32768 :=
  ariscaX64Relinked.append ariscaX64FullWrapperCert rfl ariscaX64WasmFull_link_chk

/-! ## 2. Standalone Certificate, Code-Preservation & Stack-Bound Theorems -/

private theorem chunksCode_append_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksCode (cs₁ ++ cs₂) = chunksCode cs₁ ++ chunksCode cs₂
  | [], _ => rfl
  | _ :: cs₁, cs₂ => by
      simp only [List.cons_append, chunksCode, chunksCode_append_eq cs₁ cs₂, List.append_assoc]

theorem ariscaX64WasmFull_code_eq :
    ariscaX64WasmFullCert.code = ariscaX64Cert.code ++ ariscaX64FullWrapperCert.code := by
  have h1 : ariscaX64WasmFullCert.code =
      ariscaX64Relinked.code ++ ariscaX64FullWrapperCert.code := by
    dsimp only [ariscaX64WasmFullCert, LinkedCert.append, LinkedCert.code, LinkedCert.compiled,
      linkCompiledList]
    exact chunksCode_append_eq ariscaX64Relinked.chunks ariscaX64FullWrapperCert.chunks
  rw [h1, ariscaX64Relinked_preserves_code_bounds.1]

theorem ariscaX64WasmFull_bounds_len : ariscaX64WasmFullCert.bounds.length = 47 := by
  exact ariscaX64WasmFullCert.bounds_length

theorem ariscaX64WasmFull_legalSigAll : LegalSigAll x64LegalTarget hostAriscaFullMod.fns :=
  hostAriscaFullMod_legalSigAll rfl rfl rfl

theorem ariscaX64WasmFull_aig_bound_le :
    ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig" ≤ 32768 :=
  ariscaX64WasmFullCert.bound_le_max "arisca_full_solve_and_check_aig"

theorem ariscaX64WasmFull_bytes_bound_le :
    ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" ≤ 32768 :=
  ariscaX64WasmFullCert.bound_le_max "arisca_full_solve_and_check_bytes"

/-! ## 3. Guest-Linked SysV x86-64 `FnSpec` & Kraken `Eventually` Soundness Theorems -/

section Generic
variable [hh : Host]

/-- Multi-chunk `MainLinkScc` SysV x86-64 `FnSpec` composition linking ANY `.acyc` compiled Wasm
guest (`cEntry.bound "arisca_wasm_solve_aig" ≤ 30720`) with `ariscaX64WasmFullCert` on any shared
x64 host `[hh : Host]` (`IsInfixAt` + `Host.LabelsUnique`). -/
theorem ariscaX64WasmFull_linked_scc_chunks_fnSpec
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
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
    (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  linked_scc_chunks_full_fnSpec hdec hwf hname hmem hft guestChunks hacyc hsub hchkExt hcalls hnd
    hcEntry hfEntry hbound (by decide) ariscaX64WasmFullCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- `LinkedCertScc` SysV x86-64 `FnSpec` composition linking ANY `.acyc` `LinkedCertScc` guest
(`guestCert.bound "arisca_wasm_solve_aig" ≤ 30720`) with `ariscaX64WasmFullCert` on any shared
x64 host `[hh : Host]` (e.g. a live `.so` host bridged by `LinkedCertScc.code_infix_of_prog`). -/
theorem ariscaX64WasmFull_linked_certScc_fnSpec
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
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
    (x64Target.Defined hh "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined hh "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  linked_certScc_full_fnSpec hdec hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound
    (by decide) ariscaX64WasmFullCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Closed concrete SysV x86-64 Kraken `Eventually` soundness theorem for
`"arisca_full_solve_and_check_bytes"` (`rdi..r8 → rax`, `spec ∈ {0, 1, 2}`): preserves
`WasmMemInv` over `(arBytesDescMem ⋆ bytes ⋆ region ⋆ R)` on all Wasm outcomes, and
`rax = 20#64 → spec.toNat ≤ 2 ∧ ∃ g, parseAig ... = some g ∧ ariscaCircuitProp ... g`. -/
theorem ariscaX64WasmFull_bytes_eventually
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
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
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m',
          (st.data.regs.get64 .rax = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes"))
              (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes" + 8) ⋆ Rext))
      ⟨s, Labels.label "arisca_full_solve_and_check_bytes"⟩ := by
  have hEv := linked_full_bytes_sound hdec hwf hname hmem hft guestChunks hacyc hsub hchkExt hcalls
    hnd hcEntry hfEntry hbound (by decide) ariscaX64WasmFullCert hh k_g k_h hc_g hc_h hu
    rfl rfl rfl bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes
    memBase memLen memCap R haigLen hmemPre s ra Rext
    (x64BenchAbi.argsIn_5 hrdi hrsi hrdx hrcx hr8) trivial hsp hmemS
  refine eventually_weaken _ _ _ _ ?_ hEv
  rintro st ⟨hpc, ret, m', h20, hinv, hrets, hrest, hm'⟩
  have hrax : st.data.regs.get64 .rax = ret := x64BenchAbi.retGpr_eq_of_retsIn hrets
  exact ⟨hpc, fun r hr => hrest.1 r hr, hrest.2, m', by rw [hrax]; exact h20, hinv, hm'⟩

end Generic

end LeanQbe.T.Amd64.AriscaCertWasmFull
