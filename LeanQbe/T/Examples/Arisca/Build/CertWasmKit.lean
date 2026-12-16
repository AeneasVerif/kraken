/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.MainLinkReuseCover
public import LeanQbe.T.Examples.Arisca.WasmFull.Link
public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

/-!
# Target-Parametric `AriscaCertWasm*` Kit (`Arisca.Build.CertWasmKit`)

Arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) shared relinking,
`LinkedCert` assembly, and `BenchAbi`-parameterized `FnSpec` / `Eventually` combinators factoring
the dual-arch wrapper boilerplate across `LeanQbe.T.{Amd64,Arm64}.AriscaCertWasm{Full,Guest}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.CertWasmKit

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.WasmFull

/-! ## 1. Shared Wasm-Full Host Relinking & `LinkedCert` Helpers -/

/-- Uniform native hardware stack budget allocated for the Wasm guest entry (`30 KiB`, leaving
`2 KiB` for the `2` host wrapper frames inside `maxBound = 32768`). -/
@[expose] def wasmGuestStackBound : Nat := 30720

/-- External callee table of `arisca*WasmFullCert` (single Wasm guest entry). -/
@[expose] def ariscaWasmFullExt : List (SigEntry × Nat) :=
  [(wasmGuestExtern.sig, wasmGuestStackBound)]

theorem arisca_raw_cov_of_chk {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    (baseCert : LinkedCert T L lt hcl ariscaModule [] [] 0 2048)
    {rawCallees : List SigEntry}
    (hchk : checkRawCallsCover lt ariscaFns rawCallees = true) :
    CalleesCover lt (chunksFns baseCert.chunks) rawCallees := by
  rw [← baseCert.fns_eq]
  exact calleesCover_of_checkRaw ariscaModule_wf hchk

@[expose] noncomputable def mkAriscaRelinked {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {ext : List (SigEntry × Nat)}
    (baseCert : LinkedCert T L lt hcl ariscaModule [] [] 0 2048)
    (rawCallees : List SigEntry)
    (hcov : CalleesCover lt (chunksFns baseCert.chunks) rawCallees)
    (hagree : checkChunksExtAgreeOn rawCallees baseCert.chunks [] = true)
    (hchk : checkChunksExt ext
      (relinkChunkListCover baseCert.chunks [] rawCallees hcov hagree) = true) :
    LinkedCert T L lt hcl ariscaModule ext [] 0 2048 :=
  relinkLinkedCertCover baseCert rfl [] rawCallees hcov hagree hchk

theorem mkAriscaRelinked_chunks {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {ext : List (SigEntry × Nat)}
    (baseCert : LinkedCert T L lt hcl ariscaModule [] [] 0 2048)
    (rawCallees : List SigEntry)
    (hcov : CalleesCover lt (chunksFns baseCert.chunks) rawCallees)
    (hagree : checkChunksExtAgreeOn rawCallees baseCert.chunks [] = true)
    (hchk : checkChunksExt ext
      (relinkChunkListCover baseCert.chunks [] rawCallees hcov hagree) = true) :
    (mkAriscaRelinked baseCert rawCallees hcov hagree hchk).chunks =
      relinkChunkListCover baseCert.chunks [] rawCallees hcov hagree :=
  relinkLinkedCertCover_chunks _ _ _ _ _ _ _

theorem ariscaRelinked_preserves_code_bounds {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {ext : List (SigEntry × Nat)}
    (baseCert : LinkedCert T L lt hcl ariscaModule [] [] 0 2048)
    (rawCallees : List SigEntry)
    (hcov : CalleesCover lt (chunksFns baseCert.chunks) rawCallees)
    (hagree : checkChunksExtAgreeOn rawCallees baseCert.chunks [] = true)
    (hchk : checkChunksExt ext
      (relinkChunkListCover baseCert.chunks [] rawCallees hcov hagree) = true) :
    (mkAriscaRelinked baseCert rawCallees hcov hagree hchk).code = baseCert.code ∧
      (mkAriscaRelinked baseCert rawCallees hcov hagree hchk).bounds = baseCert.bounds :=
  ⟨relinkLinkedCertCover_code _ _ _ _ _ _ _, relinkLinkedCertCover_bounds _ _ _ _ _ _ _⟩

theorem linkedCert_code_eq_of_chunks {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {mB mR mW mF : Module} {eB eR eW eF : List (SigEntry × Nat)} {bB bR bW bF : Nat}
    (baseCert : LinkedCert T L lt hcl mB eB [] 0 bB)
    (relinked : LinkedCert T L lt hcl mR eR [] 0 bR)
    (wrapperCert : LinkedCert T L lt hcl mW eW [] 0 bW)
    (fullCert : LinkedCert T L lt hcl mF eF [] 0 bF)
    (hchunks : fullCert.chunks = relinked.chunks ++ wrapperCert.chunks)
    (hcode : relinked.code = baseCert.code) :
    fullCert.code = baseCert.code ++ wrapperCert.code := by
  have h1 : fullCert.code = relinked.code ++ wrapperCert.code := by
    dsimp only [LinkedCert.code, LinkedCert.compiled, linkCompiledList]
    rw [hchunks]
    exact SegChunks.chunksCode_append relinked.chunks wrapperCert.chunks
  rw [h1, hcode]

/-! ## 2. `BenchAbi`-Parametric Dual-Entry `FnSpec` & `Eventually` Lifts -/

/-- Reducible dual-entry (`_aig` + `_bytes`) `Defined ∧ FnSpec` conjunction for `hostCert`. -/
@[expose, reducible] def wasmFullDualEntriesSpec {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {guestBound maxBH : Nat}
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : T.mach.Host) : Prop :=
  (T.Defined hh "arisca_full_solve_and_check_aig" ∧
    T.FnSpec hh "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
      (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
  (T.Defined hh "arisca_full_solve_and_check_bytes" ∧
    T.FnSpec hh "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
      (hostCert.bound "arisca_full_solve_and_check_bytes") 0)

/-- Reducible machine-state postcondition for `"arisca_full_solve_and_check_bytes"`, unifying
definitionally with concrete Kraken x86-64 and AArch64 `Eventually` statements via `BenchAbi`. -/
@[expose, reducible] def wasmFullBytesPost (A : BenchAbi)
    (bytesDescPtr vmCtx workPtr workLen aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (b : Nat) (Rext : Mem 64 → Prop) (st : A.T.mach.State) : Prop :=
  A.T.mach.pc st = ra ∧
  A.calleeSavedOk s (A.T.mach.data st) ∧
  A.spRestored s (A.T.mach.data st) ∧
  ∃ m',
    (A.retGpr (A.T.mach.data st) = 20#64 → spec.toNat ≤ 2 ∧
      ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
        ariscaCircuitProp (spec.setWidth 32) g) ∧
    (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
      WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
          bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
    (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆ A.exitFrame s b ⋆ Rext)

/-- Lift any `A.T.FnSpec` for `"arisca_full_solve_and_check_bytes"` to machine-level `Eventually`
soundness with full `WasmMemInv`, callee-saved register, and stack-frame preservation. -/
theorem wasmFull_bytes_eventually_of_fnSpec (A : BenchAbi) (hh : A.T.mach.Host) {b : Nat}
    (hBytes : A.T.FnSpec hh "arisca_full_solve_and_check_bytes"
      ariscaFullSolveAndCheckBytesSpec b 0)
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (Rext : Mem 64 → Prop)
    (ha0 : A.argAt 0 s = bytesDescPtr) (ha1 : A.argAt 1 s = vmCtx)
    (ha2 : A.argAt 2 s = fuel) (ha3 : A.argAt 3 s = workPtr)
    (ha4 : A.argAt 4 s = workLen)
    (hsp : A.stackPre s ra)
    (hmemS : (A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra b ⋆ Rext)) :
    Eventually (A.T.mach.step hh)
      (wasmFullBytesPost A bytesDescPtr vmCtx workPtr workLen aigPtr aigLen spec
        aigBytes memBase memLen memCap R s ra b Rext)
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_full_solve_and_check_bytes")) := by
  have hspec : ariscaFullSolveAndCheckBytesSpec
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) m
      (fun ⟨ret, ()⟩ m' =>
        (ret = 20#64 → spec.toNat ≤ 2 ∧
          ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
            ariscaCircuitProp (spec.setWidth 32) g) ∧
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap
            (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
              bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m'))
      (fun _ _ _ _ => False) :=
    ⟨aigPtr, aigLen, spec, aigBytes, memBase, memLen, memCap, R, haigLen, hmemPre,
      fun _ _ h20 hmem' => ⟨h20, hmem'⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns A hh hBytes hspec s ra Rext (A.argsIn_5 ha0 ha1 ha2 ha3 ha4) hsp hmemS)
  rintro st ⟨hpc, hcs, hsp', ⟨ret, ⟨⟩⟩, m', ⟨h20, hinv⟩, hrets, hm'⟩
  exact ⟨hpc, hcs, hsp', m', by rw [A.retGpr_eq_of_retsIn hrets]; exact h20, hinv, hm'⟩

end LeanQbe.T.Examples.Arisca.Build.CertWasmKit
