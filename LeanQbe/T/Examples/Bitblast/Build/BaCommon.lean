/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.MainLinkReuseCover
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Target-Generic Helpers for `Bitblast + ARiSCA + WasmFull` (`BaCommon`)

Arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports) shared helpers for
`ALinked` (`relinkChunkListCover_hints`), `BitblastAriscaCert` (`ba_linked_certScc_fnSpec_gen`,
`ba_unsat_eventually_of_abi`), and parametric termination/frame non-vacuity (`nvHostMem`,
`nvHostMem_sep`, `ba_unsat_nv_of_abi` / `ba_terminates_nv_of_abi`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.BaCommon

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull

/-- `relinkChunkListCover` preserves `chunksHints` verbatim. -/
theorem relinkChunkListCover_hints {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} (chunks : List (CompiledChunk T lt exits nX))
    (acc : List (SigEntry × Nat)) (S : List SigEntry)
    (hcov : CalleesCover lt (chunksFns chunks) S)
    (hagree : checkChunksExtAgreeOn S chunks acc = true) :
    chunksHints (relinkChunkListCover chunks acc S hcov hagree) = chunksHints chunks := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [relinkChunkListCover, chunksHints]
    rw [CompiledChunk.relinkCover_hints, ih]

/-- Target-generic `bv_solve_bytes_arisca` `FnSpec` discharging `baHostMod_ok` via
`Bitblast.Proofs.AriscaFull.linked_certScc_bv_arisca_fnSpec`. -/
theorem ba_linked_certScc_fnSpec_gen {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baHostMod [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8])
    (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "bv_solve_bytes_arisca" ∧
      T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (hostCert.bound "bv_solve_bytes_arisca") 0 :=
  linked_certScc_bv_arisca_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound hbound64 hostCert h k_g k_h hc_g hc_h hu h8 h32 h64

/-- Target-generic `bv_solve_bytes_arisca` `FnSpec` over a `validateModule`-checked,
`Fn.renorm`-materialized Wasm guest (`0` `decodeNormalizeAndLowerWasm` and `0` `ModuleOk`
hypotheses). -/
theorem ba_linked_certScc_fnSpec_of_validate_renorm {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    {wm : Wasm.WModule} {topoMod : Module}
    (hval : Wasm.validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (Wasm.lowerModule wm).fns, f = Fn.renorm g)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hmemTopo : Fn.renorm (Wasm.lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baHostMod [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8])
    (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "bv_solve_bytes_arisca" ∧
      T.FnSpec h "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec
        (hostCert.bound "bv_solve_bytes_arisca") 0 :=
  linked_certScc_bv_arisca_fnSpec_of_validate_renorm hval haux hsub hwf hname hmem hft hmemTopo
    guestCert hacyc hbound hbound64 hostCert h k_g k_h hc_g hc_h hu h8 h32 h64

/-- Target-generic `BenchAbi` lift of `linked_bv_arisca_unsat_of_fnSpec` projecting directly to
`A.retGpr`, `A.calleeSavedOk`, `A.spRestored`, and `A.exitFrame`. -/
theorem ba_unsat_eventually_of_abi (A : BenchAbi) (hh : A.T.mach.Host) {bound : Nat}
    (hBv : A.T.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec bound 0)
    (progPtr progLen vmCtx fuel workPtr workCap : BitVec 64) (progBytes : List UInt8)
    (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (hplen : progLen.toNat = progBytes.length)
    (hwmem : Wasm.WasmMemInv true vmCtx memBase memLen memCap
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (Rext : Mem 64 → Prop)
    (ha0 : A.argAt 0 s = progPtr) (ha1 : A.argAt 1 s = progLen) (ha2 : A.argAt 2 s = vmCtx)
    (ha3 : A.argAt 3 s = fuel) (ha4 : A.argAt 4 s = workPtr) (ha5 : A.argAt 5 s = workCap)
    (hsp : A.stackPre s ra)
    (hmemS : (Eq m ⋆ A.entryFrame s ra bound ⋆ Rext) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
            Bitblast.Ref.BVProg.parse progBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen',
            memLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true vmCtx memBase memLen' memCap
              (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') ∧
          (Eq m' ⋆ A.exitFrame s bound ⋆ Rext) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes_arisca")) := by
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmemE : (Eq m ⋆ A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra bound ⋆ Rext)
      (A.T.mach.mem s) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmemS
  have hargs := A.argsIn_6 ha0 ha1 ha2 ha3 ha4 ha5
  refine eventually_weaken _ _ _ _ ?_
    (linked_bv_arisca_unsat_of_fnSpec hBv progPtr progLen vmCtx fuel workPtr workCap progBytes
      memBase memLen memCap R hplen hwmem s ra Rext hargs hra hspE hmemE)
  rintro st ⟨hpc, ret, m', hunsat, hwmem', hrets, hrest, hm'⟩
  have hret : A.retGpr (A.T.mach.data st) = ret := A.retGpr_eq_of_retsIn hrets
  exact ⟨hpc, A.calleeSavedOk_of_restored hrest, A.spRestored_of_restored hrest,
    fun h20 => hunsat (hret ▸ h20), m', hwmem',
    sep_mono_mid (fun _ he => A.exitFrame_of_exit he) hm'⟩

/-- Byte representation of `AriscaFull.nvMem` starting at `nvVmCtx` (`0x100000#64`). -/
@[expose] def nvMemBytes : List UInt8 :=
  bytesN 8 [nvMemBase, nvMemLen, nvMemCap] ++ nvMiterProgBytes ++ List.replicate 4096 0

theorem nvMemBytes_at_eq : nvMemBytes.At nvVmCtx = nvMem := rfl

theorem nvMemBytes_len : nvMemBytes.length = 4216 := by
  unfold nvMemBytes
  rw [List.length_append, List.length_append, bytesN_length, List.length_replicate]
  have h2 : nvMiterProgBytes.length = 96 := rfl
  rw [h2]
  decide

/-- Combined `Mem 64` slab placing a `b`-byte zeroed stack + `extra` entry trailer at
`sp0 - b` (`0x20008#64` on x64 / `0x20000#64` on Arm64) and `nvMem` at `nvVmCtx` (`0x100000#64`),
proven via symbolic `Mem.At_append_sep` with zero large-list kernel evaluation. -/
@[expose] def nvHostMem (sp0 : BitVec 64) (b : Nat) (extra : List UInt8) : Mem 64 :=
  ((stackZeros b ++ extra) ++
    List.replicate (nvVmCtx.toNat - (sp0.toNat + extra.length)) 0 ++ nvMemBytes).At
    (sp0 - BitVec.ofNat 64 b)

theorem nvHostMem_sep (sp0 : BitVec 64) (b : Nat) (extra : List UInt8)
    (hb : b ≤ sp0.toNat) (hfit : sp0.toNat + extra.length ≤ nvVmCtx.toNat) :
    (Eq nvMem ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ Eq (extra.At sp0)) ⋆
      Eq ((List.replicate (nvVmCtx.toNat - (sp0.toNat + extra.length)) 0).At
        (sp0 + BitVec.ofNat 64 extra.length)))
      (nvHostMem sp0 b extra) := by
  let gap := List.replicate (nvVmCtx.toNat - (sp0.toNat + extra.length)) (0 : UInt8)
  have hzs : (stackZeros b).length = b := stackZeros_length b
  have hgap : gap.length = nvVmCtx.toNat - (sp0.toNat + extra.length) := List.length_replicate
  have hnv : nvMemBytes.length = 4216 := nvMemBytes_len
  have hbase : nvVmCtx.toNat = 1048576 := rfl
  have hlen1 : (stackZeros b).length + (extra ++ (gap ++ nvMemBytes)).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, List.length_append, hgap, hnv]
    omega
  have hlen2 : extra.length + (gap ++ nvMemBytes).length ≤ 2 ^ 64 := by
    rw [List.length_append, hgap, hnv]
    omega
  have hlen3 : gap.length + nvMemBytes.length ≤ 2 ^ 64 := by
    rw [hgap, hnv]
    omega
  have hsp : (sp0 - BitVec.ofNat 64 b) + BitVec.ofNat 64 b = sp0 := BitVec.sub_add_cancel _ _
  have hnvAddr : (sp0 + BitVec.ofNat 64 extra.length) + BitVec.ofNat 64 gap.length = nvVmCtx := by
    rw [hgap]
    apply BitVec.eq_of_toNat_eq
    have hex : sp0.toNat + extra.length < 2 ^ 64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hs1 := Mem.At_append_sep (stackZeros b) (extra ++ (gap ++ nvMemBytes))
    (sp0 - BitVec.ofNat 64 b) hlen1
  rw [hzs, hsp] at hs1
  have hs2 := Mem.At_append_sep extra (gap ++ nvMemBytes) sp0 hlen2
  have hs3 := Mem.At_append_sep gap nvMemBytes (sp0 + BitVec.ofNat 64 extra.length) hlen3
  rw [hnvAddr, nvMemBytes_at_eq] at hs3
  have hcast :
      (Eq ((stackZeros b).At (sp0 - BitVec.ofNat 64 b)) ⋆ Eq (extra.At sp0) ⋆
        Eq (gap.At (sp0 + BitVec.ofNat 64 extra.length)) ⋆ Eq nvMem)
        (nvHostMem sp0 b extra) := by
    refine sep_cast (show Eq (nvHostMem sp0 b extra) (nvHostMem sp0 b extra) from rfl) ?_
    change Eq (((stackZeros b ++ extra) ++ gap ++ nvMemBytes).At (sp0 - BitVec.ofNat 64 b)) = _
    rw [List.append_assoc, List.append_assoc, hs1, hs2, hs3]
    ac_rfl
  have hcast' :
      (Eq nvMem ⋆ (Eq ((stackZeros b).At (sp0 - BitVec.ofNat 64 b)) ⋆ Eq (extra.At sp0)) ⋆
        Eq (gap.At (sp0 + BitVec.ofNat 64 extra.length))) (nvHostMem sp0 b extra) :=
    sep_cast hcast (by ac_rfl)
  exact sep_mono_mid (fun _ => sep_mono fun _ hreg => ⟨stackZeros b, hzs, hreg.symm⟩) hcast'

/-- Generic `BenchAbi` parametric termination + frame + static `nvMiterProgBytes` UNSAT witness
lifting `nvMiterProgBytes_unsat` + `nvMem_ok` + `linked_bv_arisca_unsat_of_fnSpec`. Does NOT
assert `ret = 20#64` (since `bvSolveBytesAriscaSpec` is soundness-only over an abstract guest). -/
theorem ba_unsat_nv_of_abi (A : BenchAbi) (hh : A.T.mach.Host) {bound : Nat}
    (hBv : A.T.FnSpec hh "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec bound 0)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (Rext : Mem 64 → Prop)
    (ha0 : A.argAt 0 s = nvProgPtr) (ha1 : A.argAt 1 s = nvProgLen) (ha2 : A.argAt 2 s = nvVmCtx)
    (ha3 : A.argAt 3 s = nvFuel) (ha4 : A.argAt 4 s = nvWorkPtr) (ha5 : A.argAt 5 s = nvWorkCap)
    (hsp : A.stackPre s ra)
    (hmemS : (Eq nvMem ⋆ A.entryFrame s ra bound ⋆ Rext) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (∀ prog : Std.Tactic.BVDecide.BVLogicalExpr,
          Bitblast.Ref.BVProg.parse nvMiterProgBytes = some prog → prog.Unsat) ∧
        ∃ m',
          (∃ memLen',
            nvMemLen.toNat ≤ memLen'.toNat ∧
            Wasm.WasmMemInv true nvVmCtx nvMemBase memLen' nvMemCap
              (bytes nvProgPtr nvMiterProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆ emp) m') ∧
          (Eq m' ⋆ A.exitFrame s bound ⋆ Rext) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "bv_solve_bytes_arisca")) := by
  have hplen : nvProgLen.toNat = nvMiterProgBytes.length := rfl
  refine eventually_weaken _ _ _ _ ?_
    (ba_unsat_eventually_of_abi A hh hBv nvProgPtr nvProgLen nvVmCtx nvFuel nvWorkPtr nvWorkCap
      nvMiterProgBytes nvMemBase nvMemLen nvMemCap emp hplen nvMem_ok s ra Rext
      ha0 ha1 ha2 ha3 ha4 ha5 hsp hmemS)
  rintro st ⟨hpc, hcs, hspR, _, m', hwmem', hm'⟩
  exact ⟨hpc, hcs, hspR, nvMiterProgBytes_unsat, m', hwmem', hm'⟩

/-- Honest-name alias for `ba_unsat_nv_of_abi` (termination + frame; no `ret = 20#64` verdict). -/
abbrev ba_terminates_nv_of_abi := @ba_unsat_nv_of_abi

end LeanQbe.T.Examples.Bitblast.Build.BaCommon
