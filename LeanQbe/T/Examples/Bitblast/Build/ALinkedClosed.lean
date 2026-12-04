/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
public import LeanQbe.T.BenchmarkCertKit
import LeanQbe.T.Logic.MemLemmas

/-!
# Target-Generic Closed Guest + Native Host Linking (`Bitblast.Build.ALinkedClosed`)

Arch-free (`0` `Kissat` imports, `0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports,
`<= std3`) certificate-composition combinators parameterizing `baNativeHostMod` over any
materialized Wasm guest `LinkedCertScc` satisfying `guestCert.bound "arisca_wasm_solve_aig" ≤ 30720`
(so dual-arch `pr-e4a-wasm-cert` certificates plug straight in):
1. `baClosedCertOf`: metadata-only `LinkedCertScc.append` composing `guestCert` (`ext₀ = []`) and
   `hostCert : LinkedCert ... baNativeHostMod [(wasmGuestExtern.sig, 30720)] [] 0 maxBH` into a
   single self-contained `LinkedCertScc T L lt hcl (baClosedMod pkg) [] [] 0`
   `(Nat.max 30720 maxBH) []`.
2. `baClosed_certScc_fnSpec` & `baClosed_certScc_self_fnSpec`: `T.Defined` + `T.FnSpec` for
   `"bv_solve_bytes_arisca_native"` against `bvSolveBytesAriscaNativeSpec` (`bound ≤ maxBH`).
3. `baClosed_unsat_eventually` & `baClosed_unsat_eventually_of_abi`: machine-level single-call
   `Eventually` UNSAT extractors preserving host memory and scratch regions across Wasm execution.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.ALinkedClosed

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.Wasm LeanQbe.T.LinkScc
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-- Canonical Wasm guest stack-frame budget (`30,720 B` inside `32,768 B` host headroom). -/
@[expose] def wasmGuestMaxBound : Nat := 30720

private theorem sccChunksCode_map_acyc {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (cs : List (CompiledChunk T lt exits nX)) :
    sccChunksCode (cs.map Chunk.acyc) = chunksCode cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hs : sccChunksCode (List.map Chunk.acyc (c :: rest)) =
        c.compiled.code ++ sccChunksCode (List.map Chunk.acyc rest) := rfl
    change _ = c.compiled.code ++ chunksCode rest
    rw [hs, ih]

/-- Composes a closed Wasm guest `LinkedCertScc` (`bound ≤ 30720`) with a `LinkedCert` for
`baNativeHostMod` (`[(wasmGuestExtern.sig, 30720)]`) into a closed `LinkedCertScc` for
`baClosedMod pkg` (`ext₀ = []`, `extSigs = []`). -/
@[expose] noncomputable def baClosedCertOf {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH : Nat} (pkg : AriscaWasmGuestPkg)
    (guestCert : LinkedCertScc T L lt hcl pkg.topoMod [] [] 0 maxBG [])
    (hostCert : LinkedCert T L lt hcl baNativeHostMod
      [(wasmGuestExtern.sig, wasmGuestMaxBound)] [] 0 maxBH)
    (hdisj : !([(wasmGuestExtern.sig, wasmGuestMaxBound)].any (fun p =>
      (baNativeHostMod.fns.map Fn.name).any (fun nm => nm == p.1.1))) = true)
    (hcallsH : checkChunksCalls [] (baNativeHostMod.externs.map Extern.sig)
      (hostCert.chunks.map Chunk.acyc) = true)
    (hchk : checkLinkSccList L [] (guestCert.chunks ++ hostCert.chunks.map Chunk.acyc) = true)
    (hcalls : checkChunksCalls [] [] (guestCert.chunks ++ hostCert.chunks.map Chunk.acyc) = true) :
    LinkedCertScc T L lt hcl (baClosedMod pkg) [] [] 0 (Nat.max maxBG maxBH) [] :=
  let hostScc := LinkedCertScc.ofLinkedCert hostCert hdisj hcallsH
  guestCert.append hostScc rfl hchk hcalls

/-- Target-generic `FnSpec` bridge specialized to `guestBound ≤ 30720` (`baNativeHostMod`). -/
theorem baClosed_certScc_fnSpec {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} (pkg : AriscaWasmGuestPkg)
    (guestCert : LinkedCertScc T L lt hcl pkg.topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (_hle : guestBound ≤ wasmGuestMaxBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baNativeHostMod [(wasmGuestExtern.sig, guestBound)] []
      0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "bv_solve_bytes_arisca_native" ∧
      T.FnSpec h "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec
        (hostCert.bound "bv_solve_bytes_arisca_native") 0 :=
  linked_certScc_bv_arisca_native_fnSpec pkg guestCert hacyc hbound hbound64 hostCert h
    k_g k_h hc_g hc_h hu h8 h32 h64

/-- Self-contained `FnSpec` theorem on `closedCert.host` for `baClosedCertOf`. -/
theorem baClosed_certScc_self_fnSpec {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH : Nat} (pkg : AriscaWasmGuestPkg)
    (guestCert : LinkedCertScc T L lt hcl pkg.topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestMaxBound)
    (hbound64 : wasmGuestMaxBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baNativeHostMod
      [(wasmGuestExtern.sig, wasmGuestMaxBound)] [] 0 maxBH)
    (hdisj : !([(wasmGuestExtern.sig, wasmGuestMaxBound)].any (fun p =>
      (baNativeHostMod.fns.map Fn.name).any (fun nm => nm == p.1.1))) = true)
    (hcallsH : checkChunksCalls [] (baNativeHostMod.externs.map Extern.sig)
      (hostCert.chunks.map Chunk.acyc) = true)
    (hchk : checkLinkSccList L [] (guestCert.chunks ++ hostCert.chunks.map Chunk.acyc) = true)
    (hcalls : checkChunksCalls [] [] (guestCert.chunks ++ hostCert.chunks.map Chunk.acyc) = true)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    let closedCert := baClosedCertOf pkg guestCert hostCert hdisj hcallsH hchk hcalls
    T.Defined closedCert.host "bv_solve_bytes_arisca_native" ∧
      T.FnSpec closedCert.host "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec
        (hostCert.bound "bv_solve_bytes_arisca_native") 0 := by
  dsimp only
  let closedCert := baClosedCertOf pkg guestCert hostCert hdisj hcallsH hchk hcalls
  have hprog : T.mach.prog closedCert.host = guestCert.code ++ hostCert.code := by
    have hp := closedCert.prog_host
    simp only [List.map_nil, List.append_nil] at hp
    change T.mach.prog closedCert.host =
      sccChunksCode (guestCert.chunks ++ hostCert.chunks.map Chunk.acyc) at hp
    rw [sccChunksCode_append, sccChunksCode_map_acyc] at hp
    exact hp
  have hc_g : guestCert.code.IsInfixAt (T.mach.prog closedCert.host) 0 :=
    ⟨hostCert.code, by rw [hprog]; rfl⟩
  have hc_h : hostCert.code.IsInfixAt (T.mach.prog closedCert.host) guestCert.code.length :=
    ⟨[], by rw [hprog, List.drop_left, List.append_nil]⟩
  exact baClosed_certScc_fnSpec pkg guestCert hacyc hbound (Nat.le_refl _) hbound64 hostCert
    closedCert.host 0 guestCert.code.length hc_g hc_h closedCert.labelsUnique h8 h32 h64

/-- Machine-level single-call `Eventually` UNSAT extractor from any `T.FnSpec` for
`"bv_solve_bytes_arisca_native"` (`6` args: `progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap`).
-/
theorem baClosed_unsat_eventually {T : Target} {h : T.mach.Host} {bound : Nat}
    (hBv : T.FnSpec h "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec bound 0)
    (progPtr progLen wmemPtr wmemCap workPtr workCap : BitVec 64)
    (progBytes : List UInt8) (R : Mem 64 → Prop) {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
      region workPtr workCap.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra bound ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
            BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
            region workPtr workCap.toNat ⋆ R) m' ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) bound ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "bv_solve_bytes_arisca_native")) := by
  let Q : Post [i64] := fun ⟨ret, ()⟩ m' =>
    (ret = 20#64 → ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
      BVProg.parse progBytes = some prog → prog.Unsat) ∧
    (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
      region workPtr workCap.toNat ⋆ R) m'
  have hspec : bvSolveBytesAriscaNativeSpec
      (progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap, ()) m Q
      (fun _ _ _ _ => False) :=
    ⟨progBytes, R, hplen, hm, fun ret m' h20 hm' => ⟨h20, hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (hBv _ _ _ _ hspec s ra Rext hargs hra hspE hmemS)
  rintro st (⟨hpc, ⟨ret, _⟩, m', hQ, hrets, hrest, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, ret, m', hQ.1, hQ.2, hrets, hrest, hm'⟩
  · exact False.elim hx

/-- Target-generic `BenchAbi` lift of `baClosed_unsat_eventually` projecting directly to
`A.retGpr`, `A.calleeSavedOk`, `A.spRestored`, and `A.exitFrame`. -/
theorem baClosed_unsat_eventually_of_abi (A : BenchAbi) (hh : A.T.mach.Host) {bound : Nat}
    (hBv : A.T.FnSpec hh "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec bound 0)
    (progPtr progLen wmemPtr wmemCap workPtr workCap : BitVec 64)
    (progBytes : List UInt8) (R : Mem 64 → Prop) {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
      region workPtr workCap.toNat ⋆ R) m)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (Rext : Mem 64 → Prop)
    (ha0 : A.argAt 0 s = progPtr) (ha1 : A.argAt 1 s = progLen) (ha2 : A.argAt 2 s = wmemPtr)
    (ha3 : A.argAt 3 s = wmemCap) (ha4 : A.argAt 4 s = workPtr) (ha5 : A.argAt 5 s = workCap)
    (hsp : A.stackPre s ra)
    (hmemS : (Eq m ⋆ A.entryFrame s ra bound ⋆ Rext) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
            BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
            region workPtr workCap.toNat ⋆ R) m' ∧
          (Eq m' ⋆ A.exitFrame s bound ⋆ Rext) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes_arisca_native")) := by
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmemE : (Eq m ⋆ A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra bound ⋆ Rext)
      (A.T.mach.mem s) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmemS
  have hargs := A.argsIn_6 ha0 ha1 ha2 ha3 ha4 ha5
  refine eventually_weaken _ _ _ _ ?_
    (baClosed_unsat_eventually hBv progPtr progLen wmemPtr wmemCap workPtr workCap progBytes R
      hplen hm s ra Rext hargs hra hspE hmemE)
  rintro st ⟨hpc, ret, m', hunsat, hmPost, hrets, hrest, hm'⟩
  have hret : A.retGpr (A.T.mach.data st) = ret := A.retGpr_eq_of_retsIn hrets
  exact ⟨hpc, A.calleeSavedOk_of_restored hrest, A.spRestored_of_restored hrest,
    fun h20 => hunsat (hret ▸ h20), m', hmPost,
    sep_mono_mid (fun _ he => A.exitFrame_of_exit he) hm'⟩

end LeanQbe.T.Examples.Bitblast.Build.ALinkedClosed
