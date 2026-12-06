/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail0
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail1
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail2
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail3
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
public import LeanQbe.T.Amd64.KissatAbi
meta import Lean

/-!
# SysV x64 Linked Certificate & UNSAT Soundness for `Vibesat` (`Vibesat.Link.Amd64`)

Reuses all frozen `Kissat` leaf `SegChunks` (`Float64..Walk`, `0` Kissat recompilation)
plus the 4 compiled `Vibesat` tail slices (`Tail0..Tail3`), certifies linking with
external guest bound `vibesatX64GuestBound = 1048` (`vibesat_solve_bytes` bound `1864 <= 2048`),
and discharges `vibesat_{x64_linked_*_fnSpec, x64_solve_bytes_unsat, x64_unsat_correct,
x64_run_unsat}` strictly within standard axioms (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build.Amd64
open LeanQbe.T.Examples.Vibesat.Link.Common

public section

/-- Concrete SysV x64 stack-frame upper bound required for `vibesat_wasm_xorgauss`. -/
@[expose] def vibesatX64GuestBound : Nat := 1048

/-- Host extern table expecting `vibesat_wasm_xorgauss` bounded by `vibesatX64GuestBound`. -/
@[expose] def vibesatX64HostExt : List (SigEntry × Nat) :=
  [(vibesatWasmExtSig, vibesatX64GuestBound)]

/-- Frozen `Kissat` leaf `SegChunks` (`Float64..Walk`, excluding `Kissat.Search`). -/
@[expose] noncomputable def vibesatX64LeafSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  Full.allSegChunks.dropLast

/-- Compiled `Vibesat` tail `SegChunks` (`XorGaussWasm` + `Vibesat.Src.Search`). -/
@[expose] noncomputable def vibesatX64TailSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [Tail0.cert, Tail1.cert, Tail2.cert, Tail3.cert]

/-- Full ordered `SegChunks` sequence covering `vibesatHostInlMod`. -/
@[expose] noncomputable def vibesatX64Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  vibesatX64LeafSegs ++ vibesatX64TailSegs

/-- Flattened `CompiledChunk` list for `vibesatX64HostCert`. -/
@[expose] noncomputable def vibesatX64Chunks :
    List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  SegChunks.allChunks vibesatX64Segs

end

private noncomputable def leafFnsX64 : List Fn :=
  SegChunks.allFns vibesatX64LeafSegs

private noncomputable def linkCheckBoolX64 : Bool :=
  checkLinkList x64Layout vibesatX64HostExt vibesatX64Chunks

open Lean Elab Command Meta in
run_cmd do
  let addEq (rawName : Name) (lhsName : Name) (rhsExpr : _root_.Lean.Expr) :
      CommandElabM Unit := do
    let ty ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEq (mkConst lhsName) rhsExpr
    let pf ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEqRefl rhsExpr
    liftCoreM <| Lean.addDecl (.thmDecl {
      name := rawName, levelParams := [], type := ty, value := pf
    })
  addEq `LeanQbe.T.Examples.Vibesat.Link.Amd64.leafFnsX64_eq
    ``leafFnsX64 (mkConst ``vibesatLeafInlFns)
  addEq `LeanQbe.T.Examples.Vibesat.Link.Amd64.linkCheckBoolX64_eq
    ``linkCheckBoolX64 (mkConst ``Bool.true)

private theorem inlineFnsPlan_nil_plan (cands fs : List Fn) :
    inlineFnsPlan [] cands fs = fs.map (fun f => (Fn.inline [] f).renorm) := by
  induction fs generalizing cands with
  | nil => rfl
  | cons f fs ih => simp [inlineFnsPlan, selectPlanCands, planFor, ih]

private theorem vibesatX64_tail_fns_eq :
    SegChunks.allFns vibesatX64TailSegs = vibesatTailInlFns := by
  have h1 : TailInl.inl.fns = vibesatTailInlFns := by
    rw [TailInl.inl.inl_eq]
    exact inlineFnsPlan_nil_plan [] TailInl.tailSrcFns
  rw [← h1, TailInl.inl_fns_split_eq]
  rfl

public theorem vibesatX64_fns_eq : vibesatHostInlMod.fns = chunksFns vibesatX64Chunks := by
  rw [vibesatHostInlMod_fns_eq, ← leafFnsX64_eq, ← vibesatX64_tail_fns_eq]
  rw [vibesatX64Chunks, ← SegChunks.allFns_eq_chunksFns, vibesatX64Segs, SegChunks.allFns_append]
  rfl

public theorem vibesatX64_supportsAll :
    ∀ f ∈ vibesatHostInlMod.fns, Func.supportsSource x64LegalTarget f.earlyOpt.body = true := by
  intro f hf
  rw [vibesatX64_fns_eq, vibesatX64Chunks, ← SegChunks.allFns_eq_chunksFns] at hf
  exact SegChunks.supportsAll_allFns vibesatX64Segs f hf

public theorem vibesatX64_linkCheck :
    checkLinkList x64Layout vibesatX64HostExt vibesatX64Chunks = true :=
  linkCheckBoolX64_eq

/-- Certified SysV x64 linked host certificate for `vibesatHostInlMod`. -/
@[expose] public noncomputable def vibesatX64HostCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      vibesatHostInlMod vibesatX64HostExt [] 0 2048 :=
  { chunks := vibesatX64Chunks
    linkCheck := vibesatX64_linkCheck
    fns_eq := vibesatX64_fns_eq
    supportsAll := vibesatX64_supportsAll
    maxBound_le := SegChunks.maxBound_allChunks vibesatX64Segs }

private noncomputable def solveBytesBoundValX64 : Nat :=
  vibesatX64HostCert.bound "vibesat_solve_bytes"

open Lean Elab Command Meta in
run_cmd do
  let ty ← liftCoreM <| Meta.MetaM.run' <|
    Meta.mkEq (mkConst ``solveBytesBoundValX64) (mkNatLit 1864)
  let pf ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEqRefl (mkNatLit 1864)
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := `LeanQbe.T.Examples.Vibesat.Link.Amd64.solveBytesBoundValX64_eq
    levelParams := [], type := ty, value := pf
  })

/-- Exact SysV x64 frame stack bound for `vibesat_solve_bytes` (`1864` bytes). -/
public theorem vibesat_x64_solve_bytes_bound :
    vibesatX64HostCert.bound "vibesat_solve_bytes" = 1864 :=
  solveBytesBoundValX64_eq

/-- SysV x64 `vibesat_solve_bytes` fits inside `x64KissatAbi.maxStack` (`1864 <= 2048`). -/
public theorem vibesat_x64_solve_bytes_bound_le :
    vibesatX64HostCert.bound "vibesat_solve_bytes" ≤ x64KissatAbi.maxStack := by
  have hge := x64KissatAbi.maxStack_ge
  have hbd := vibesat_x64_solve_bytes_bound
  omega

/-- SysV x64 host `FnSpec` given an external guest `FnSpec` satisfying `vibesatWasmExternSpec`. -/
public theorem vibesat_x64_hostCert_solve_bytes_fnSpec
    (h : x64Target.mach.Host) (k_h : Nat)
    (hc_h : vibesatX64HostCert.code.IsInfixAt (x64Target.mach.prog h) k_h)
    (hu : x64Target.LabelsUnique h)
    (hguest : x64Target.FnSpec h "vibesat_wasm_xorgauss"
      Vibesat.Spec.vibesatWasmExternSpec vibesatX64GuestBound 0) :
    x64Target.Defined h "vibesat_solve_bytes" ∧
      x64Target.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_hostCert_solve_bytes_fnSpec vibesatX64HostCert h k_h hc_h hu rfl rfl hguest

/-- SysV x64 linked `FnSpec` for acyclic `sccChunks` lowered from any valid Wasm guest. -/
public theorem vibesat_x64_linked_scc_chunks_fnSpec
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (guestChunks : List (Chunk x64Target x64LegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = Chunk.acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hext : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk x64Target x64LegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : Wasm.lowerFn wm wf ∈ cEntry.fns)
    (hble : cEntry.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (h : x64Target.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (x64Target.mach.prog h) k_g)
    (hc_h : vibesatX64HostCert.code.IsInfixAt (x64Target.mach.prog h) k_h)
    (hu : x64Target.LabelsUnique h) :
    x64Target.Defined h "vibesat_solve_bytes" ∧
      x64Target.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_linked_scc_chunks_fnSpec hdec haux hwf hnm hmem hty guestChunks hacyc hsub hext hcalls
    hnd hcEntry hfEntry hble (by decide) vibesatX64HostCert h k_g k_h hc_g hc_h hu rfl rfl

/-- SysV x64 linked `FnSpec` from an acyclic guest `LinkedCertScc`. -/
public theorem vibesat_x64_linked_certScc_fnSpec
    {maxBG : Nat} {cfg : Wasm.WNormConfig} {bs : ByteArray}
    {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hfEntry : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (h : x64Target.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (x64Target.mach.prog h) k_g)
    (hc_h : vibesatX64HostCert.code.IsInfixAt (x64Target.mach.prog h) k_h)
    (hu : x64Target.LabelsUnique h) :
    x64Target.Defined h "vibesat_solve_bytes" ∧
      x64Target.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_linked_certScc_fnSpec hdec haux hsub hwf hnm hmem hty hfEntry guestCert hacyc hble
    (by decide) vibesatX64HostCert h k_g k_h hc_g hc_h hu rfl rfl

/-- SysV x64 linked `FnSpec` from an acyclic guest `LinkedCert`. -/
public theorem vibesat_x64_linked_fnSpec
    {maxBG : Nat} {cfg : Wasm.WNormConfig} {bs : ByteArray}
    {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hfEntry : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (h : x64Target.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (x64Target.mach.prog h) k_g)
    (hc_h : vibesatX64HostCert.code.IsInfixAt (x64Target.mach.prog h) k_h)
    (hu : x64Target.LabelsUnique h) :
    x64Target.Defined h "vibesat_solve_bytes" ∧
      x64Target.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry guestCert hble
    (by decide) vibesatX64HostCert h k_g k_h hc_g hc_h hu rfl rfl

/-- Closed SysV x64 host `FnSpec` combining `guestCert` and `vibesatX64HostCert`. -/
public theorem vibesat_x64_closed_linked_fnSpec
    {maxBG : Nat} {cfg : Wasm.WNormConfig} {bs : ByteArray}
    {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hfEntry : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let h := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    x64Target.Defined h "vibesat_solve_bytes" ∧
      x64Target.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_closed_linked_fnSpec x64Layout x64LabelClean hdec haux hsub hacyc hext hexits hwf hnm
    hmem hty hfEntry guestCert hble (by decide) vibesatX64HostCert hsmall hndG hokG hdisj rfl rfl

/-- End-to-end SysV x64 Kraken UNSAT theorem over arbitrary valid DIMACS bytes. -/
public theorem vibesat_x64_solve_bytes_unsat
    {maxBG : Nat} {cfg : Wasm.WNormConfig} {bs : ByteArray}
    {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hfEntry : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : x64Target.mach.MData) (ra : x64Target.mach.Addr) (R : Mem 64 → Prop)
    (hargs : x64KissatAbi.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : x64KissatAbi.stackPre s ra)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      x64KissatAbi.entryFrame s ra (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ R)
      (x64Target.mach.mem s)) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    Eventually (x64Target.mach.step hh) (fun st =>
      x64Target.mach.pc st = ra ∧
        (x64KissatAbi.retGpr (x64Target.mach.data st) = 0#64 ∨
         x64KissatAbi.retGpr (x64Target.mach.data st) = 10#64 ∨
         x64KissatAbi.retGpr (x64Target.mach.data st) = 20#64) ∧
        (x64KissatAbi.retGpr (x64Target.mach.data st) = 20#64 →
          ∃ cnf, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (x64KissatAbi.retGpr (x64Target.mach.data st) = 10#64 →
          ∃ cnf α, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        x64KissatAbi.calleeSpOk s (x64Target.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          x64KissatAbi.exitFrame s (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ R)
          (x64Target.mach.mem (x64Target.mach.data st)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesat_solve_bytes_unsat_of_fnspec x64KissatAbi
    (vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall)
    (vibesat_x64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      guestCert hble hsmall hndG hokG hdisj).2
    cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre

/-- Simplified SysV x64 UNSAT soundness theorem matching `Kissat.unsat_correct` shape. -/
public theorem vibesat_x64_unsat_correct
    {maxBG : Nat} {cfg : Wasm.WNormConfig} {bs : ByteArray}
    {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hfEntry : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : x64Target.mach.MData) (ra : x64Target.mach.Addr) (R : Mem 64 → Prop)
    (hargs : x64KissatAbi.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : x64KissatAbi.stackPre s ra)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      x64KissatAbi.entryFrame s ra (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ R)
      (x64Target.mach.mem s)) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    Eventually (x64Target.mach.step hh) (fun st =>
      x64Target.mach.pc st = ra ∧
        (x64KissatAbi.retGpr (x64Target.mach.data st) = 0#64 ∨
         x64KissatAbi.retGpr (x64Target.mach.data st) = 10#64 ∨
         x64KissatAbi.retGpr (x64Target.mach.data st) = 20#64) ∧
        (x64KissatAbi.retGpr (x64Target.mach.data st) = 20#64 →
          ∃ cnf, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (x64KissatAbi.retGpr (x64Target.mach.data st) = 10#64 →
          ∃ cnf α, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesat_unsat_correct_of_fnspec x64KissatAbi
    (vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall)
    (vibesat_x64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      guestCert hble hsmall hndG hokG hdisj).2
    cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre

/-- Top-level SysV x64 UNSAT run witness theorem matching `Kissat.run_unsat` shape. -/
public theorem vibesat_x64_run_unsat
    {maxBG : Nat} {cfg : Wasm.WNormConfig} {bs : ByteArray}
    {wm : Wasm.WModule} {qm topoMod : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (hfEntry : Wasm.lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    let b := vibesatX64HostCert.bound "vibesat_solve_bytes"
    Eventually (x64KissatAbi.T.mach.step hh) (fun st =>
      x64KissatAbi.T.mach.pc st = x64KissatAbi.init.ra0 ∧
        x64KissatAbi.T.mach.getGpr (x64KissatAbi.T.mach.data st) x64KissatAbi.init.ret0 = 20#64 ∧
        ((fun m' => Kissat.Spec.nvM6UnsatCnf.Unsat ∧
            (bytes Kissat.Spec.nvM6CnfPtr Kissat.Spec.nvM6UnsatBytes ⋆
              region Kissat.Spec.nvM6UnsatWorkPtr Kissat.Spec.m6NvWorkLen ⋆
              Std.ExtHashMap.emp) m') ⋆
          x64KissatAbi.T.Exit x64KissatAbi.init.sp0 b ⋆ Std.ExtHashMap.emp)
          (x64KissatAbi.T.mach.mem (x64KissatAbi.T.mach.data st)))
      (x64KissatAbi.T.mach.mkState
        (x64KissatAbi.init.initState b
          (Kissat.Spec.m6NvPayload Kissat.Spec.nvM6UnsatBytes)
          (as := [i64, i64, i64, i64, i64])
          (Kissat.Spec.nvM6CnfPtr,
           BitVec.ofNat 64 Kissat.Spec.nvM6UnsatBytes.length,
           Kissat.Spec.nvM6UnsatWorkPtr,
           BitVec.ofNat 64 Kissat.Spec.m6NvWorkLen, 16#64, ()))
        (x64KissatAbi.T.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesat_run_unsat_of_fnspec x64KissatAbi
    (vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall)
    (vibesat_x64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      guestCert hble hsmall hndG hokG hdisj).2
    vibesat_x64_solve_bytes_bound_le

end LeanQbe.T.Examples.Vibesat.Link.Amd64
