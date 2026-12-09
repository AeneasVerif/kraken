/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.Proof
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.MainCertScc
import LeanQbe.T.Wasm.GuestLinkKit

/-!
# Target-Generic Direct `T.FnSpec` Linking for Full Track-1B ARiSCA (`Arisca.WasmFull.Link`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`, `0` `sorry`)
direct `T.FnSpec` linking theorems composing:
1. ANY binary `.wasm` guest accepted by `LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm` (exporting
   `"arisca_wasm_solve_aig" : [.i32, .i32, .i32] → [.i32]`), compiled as an acyclic `LinkedCert`,
   a multi-chunk `.acyc` `List (Chunk T lt [] 0)`, or a `LinkedCertScc` in any topological order
   of `(lowerModule wm).fns`, and
2. `hostAriscaFullMod` (`47` fns: `ariscaModule ++ fullHostFns`),

directly at the `LeanQbe.T.Target.FnSpec` level via `Wasm.GuestLinkKit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink LeanQbe.T.Wasm.GuestLinkKit
open LeanQbe.T.LinkScc
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Proofs.Full

public section

/-! ## 1. Target-Generic `LegalSigAll` & Host Entry Certificate Lift -/

private theorem hostAriscaFullMod_basicTys :
    hostAriscaFullMod.fns.all
      (fun f => f.as.all isWasmHostBasicTy && f.rs.all isWasmHostBasicTy) = true := by
  decide

/-- Every function in `hostAriscaFullMod.fns` (`47` fns) has its signature fixed by `lt.legalSig`
on any target whose `legalTys` preserves `[i8, i32, i64]` (`x64LegalTarget`, `armLegalTarget`). -/
theorem hostAriscaFullMod_legalSigAll {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    LegalSigAll lt hostAriscaFullMod.fns := by
  intro f hf
  have hall := (List.all_eq_true.mp hostAriscaFullMod_basicTys) f hf
  simp only [Bool.and_eq_true] at hall
  exact ⟨legalSig_eq_of_all_wasmHostBasic h8 h32 h64 f.as hall.1,
    legalSig_eq_of_all_wasmHostBasic h8 h32 h64 f.rs hall.2⟩

private theorem hostAriscaFullMod_len : hostAriscaFullMod.fns.length = 47 := rfl

private theorem fullEnv_wasm_row :
    ∀ xs m Q X,
      fullEnv "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X :=
  fun _ _ _ _ h =>
    let ⟨mb, ml, mc, R, hi, hp⟩ :=
      env_ofTable_elim_exact (e := fullSpecTable[47]'(by decide))
        (List.getElem_mem _) fullSpecTable_nodup h
    ⟨mb, ml, mc, R, hi, hp⟩

private theorem hostCert_entries_of_guestFnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {guestBound maxBH : Nat}
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_h : Nat)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmI32x3GuestSpec guestBound 0) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  let f45 := hostAriscaFullMod.fns[45]'(by rw [hostAriscaFullMod_len]; decide)
  let f46 := hostAriscaFullMod.fns[46]'(by rw [hostAriscaFullMod_len]; decide)
  have hAig := wasmHost_linkedCert_entry_fnSpec hostAriscaFullMod fullEnv "arisca_wasm_solve_aig"
    hostAriscaFullMod_ok rfl fullEnv_noExit fullEnv_wasm_row (entryFn := f45) (List.getElem_mem _)
    ariscaFullSolveAndCheckAigSpec (fullEnv_row_at 45 _)
    (by change lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64]
        simp [LegalTarget.legalSig, h64])
    (by change lt.legalSig [i64] = [i64]; simp [LegalTarget.legalSig, h64])
    hostCert h k_h hc_h hu h32 h64 hguest
  have hBytes := wasmHost_linkedCert_entry_fnSpec hostAriscaFullMod fullEnv "arisca_wasm_solve_aig"
    hostAriscaFullMod_ok rfl fullEnv_noExit fullEnv_wasm_row (entryFn := f46) (List.getElem_mem _)
    ariscaFullSolveAndCheckBytesSpec (fullEnv_row_at 46 _)
    (by change lt.legalSig [i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64]
        simp [LegalTarget.legalSig, h64])
    (by change lt.legalSig [i64] = [i64]; simp [LegalTarget.legalSig, h64])
    hostCert h k_h hc_h hu h32 h64 hguest
  exact ⟨hAig, hBytes⟩

/-! ## 2. Multi-Chunk `.acyc` Embedding of `WasmSandboxEnv` into `semChunks` -/

/-- Any validated Wasm module's `WasmSandboxEnv` embeds into `semChunks` across any sequence of
`.acyc` chunks whose functions come from `(lowerModule wm).fns` and pass `checkChunksCalls`. -/
theorem wasmSandboxEnv_le_semChunks {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env)
    (hacyc : ∀ c ∈ chunks, ∃ cc, c = .acyc cc)
    (hcalls : checkChunksCalls [] extSigs chunks = true)
    (hsub : ∀ f ∈ sccChunksFns chunks, f ∈ (lowerModule wm).fns)
    (hprev : ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀)
    (i : Nat) :
    Env.le
      (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
      (semChunks extSigs Γ₀ chunks) :=
  HostGuestLink.wasmSandboxEnv_le_semChunks hv haux chunks extSigs Γ₀ hacyc hcalls hsub hprev i

/-- Any validated Wasm module's `WasmSandboxEnv` embeds into `semChunks` across `.acyc` chunks
containing `Fn.renorm`-materialized copies of `(lowerModule wm).fns`. -/
theorem wasmSandboxEnv_le_semChunks_renorm {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env)
    (hacyc : ∀ c ∈ chunks, ∃ cc, c = .acyc cc)
    (hcalls : checkChunksCalls [] extSigs chunks = true)
    (hsub : ∀ f ∈ sccChunksFns chunks, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    (hprev : ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀)
    (i : Nat) :
    Env.le
      (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
      (semChunks extSigs Γ₀ chunks) :=
  HostGuestLink.wasmSandboxEnv_le_semChunks_renorm hv haux chunks extSigs Γ₀ hacyc hcalls hsub
    hprev i

/-! ## 3. Target-Generic Linked Single-Call Soundness Theorems (`<= std3`) -/

/-- **Target-generic `T.FnSpec` composition theorem (acyclic `LinkedCert` form).** -/
theorem linked_full_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacycG : topoMod.checkAcyclic = true)
    (hextG : topoMod.externs = []) (hexitG : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  let _ := h8
  obtain ⟨hval, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact hostCert_entries_of_guestFnSpec hostCert h k_h hc_h hu h32 h64
    (wasmGuest_linkedCert_fnSpec_of_validate hval haux (fun f hf => hqm ▸ hsub f hf)
      hacycG hextG hexitG hwf hname hmem hft hmemTopo guestCert hbound hbound64 h k_g hc_g hu
      h32 h64)

/-- **Target-generic multi-chunk `MainLinkScc.linkChunks_fnSpec` composition theorem.** -/
theorem linked_scc_chunks_full_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  let _ := h8
  obtain ⟨hval, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact hostCert_entries_of_guestFnSpec hostCert h k_h hc_h hu h32 h64
    (Target.FnSpec.mono_stack T
      (wasmGuest_scc_chunks_fnSpec_core hval haux hwf hname hmem hft guestChunks hacyc
        (fun f hf => ⟨f, hqm ▸ hsub f hf, .inl rfl⟩) hchkExt hcalls hnd hcEntry hfEntry
        (.inl rfl) h32 h64 h k_g hc_g hu)
      hbound hbound64)

/-- **`LinkedCertScc` direct-validated `Fn.renorm` composition theorem.** -/
theorem linked_certScc_full_fnSpec_of_validate_renorm
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  let _ := h8
  hostCert_entries_of_guestFnSpec hostCert h k_h hc_h hu h32 h64
    (wasmGuest_certScc_fnSpec_core hval haux
      (fun f hf => let ⟨g, hg, hfg⟩ := hsub f hf; ⟨g, hg, .inr hfg⟩)
      hwf hname hmem hft hmemTopo (.inr rfl) guestCert hacyc hbound hbound64 h k_g hc_g hu
      h32 h64)

/-- **`LinkedCertScc` guest composition theorem.** -/
theorem linked_certScc_full_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  let _ := h8
  obtain ⟨hval, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact hostCert_entries_of_guestFnSpec hostCert h k_h hc_h hu h32 h64
    (wasmGuest_certScc_fnSpec_core hval haux (fun f hf => ⟨f, hqm ▸ hsub f hf, .inl rfl⟩)
      hwf hname hmem hft hmemTopo (.inl rfl) guestCert hacyc hbound hbound64 h k_g hc_g hu
      h32 h64)

/-- Machine-level single-call `Eventually` soundness extractor from any `T.FnSpec` for
`"arisca_full_solve_and_check_bytes"` (`5` args, `spec ∈ {0, 1, 2}`). -/
theorem linked_full_bytes_sound_of_fnSpec {T : Target} {h : T.mach.Host} {bound : Nat}
    (hBytes : T.FnSpec h "arisca_full_solve_and_check_bytes"
      ariscaFullSolveAndCheckBytesSpec bound 0)
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra bound ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) bound ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "arisca_full_solve_and_check_bytes")) := by
  let Q : Post [i64] := fun ⟨ret, ()⟩ m' =>
    (ret = 20#64 → spec.toNat ≤ 2 ∧
      ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
    (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
      WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
          bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m')
  have hspec : ariscaFullSolveAndCheckBytesSpec
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) m Q (fun _ _ _ _ => False) :=
    ⟨aigPtr, aigLen, spec, aigBytes, memBase, memLen, memCap, R, haigLen, hmemPre,
      fun ret m' h20 hmem' => ⟨h20, hmem'⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (hBytes _ _ _ _ hspec s ra Rext hargs hra hspE hmemS)
  rintro st (⟨hpc, ⟨ret, _⟩, m', hQ, hrets, hrest, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, ret, m', hQ.1, hQ.2, hrets, hrest, hm'⟩
  · exact False.elim hx

/-- Closed machine-level single-call soundness corollary (`MainLinkScc` multi-chunk form). -/
theorem linked_full_bytes_sound
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆
      T.Entry (T.mach.getGpr s T.frame.sp) ra
        (hostCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp)
              (hostCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "arisca_full_solve_and_check_bytes")) :=
  linked_full_bytes_sound_of_fnSpec
    (linked_scc_chunks_full_fnSpec hdec haux hwf hname hmem hft guestChunks hacyc hsub hchkExt
      hcalls hnd hcEntry hfEntry hbound hbound64 hostCert h k_g k_h hc_g hc_h hu h8 h32 h64).2.2
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hargs hra hspE hmemS

end

end LeanQbe.T.Examples.Arisca.WasmFull
