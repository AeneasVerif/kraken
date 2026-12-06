/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail0
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail1
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail2
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail3
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Arm64.KissatAbi
meta import Lean

/-!
# AAPCS64 Arm64 Linked Certificate & UNSAT Soundness for `Vibesat` (`Vibesat.Link.Arm64`)

Reuses all frozen `Kissat` leaf `SegChunks` (`Float64..Walk`, `0` Kissat recompilation)
plus the 4 compiled `Vibesat` tail slices (`Tail0..Tail3`), certifies linking with
external guest bound `vibesatArm64GuestBound = 864` (`vibesat_solve_bytes` bound `1648 <= 2048`),
and discharges `vibesat_{arm64_linked_*_fnSpec, arm64_solve_bytes_unsat, arm64_unsat_correct,
arm64_run_unsat}` strictly within standard axioms (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build.Arm64
open LeanQbe.T.Examples.Vibesat.Link.Common

public section

/-- Concrete AAPCS64 Arm64 stack-frame upper bound required for `vibesat_wasm_xorgauss`. -/
@[expose] def vibesatArm64GuestBound : Nat := 864

/-- Host extern table expecting `vibesat_wasm_xorgauss` bounded by `vibesatArm64GuestBound`. -/
@[expose] def vibesatArm64HostExt : List (SigEntry × Nat) :=
  [(vibesatWasmExtSig, vibesatArm64GuestBound)]

/-- Frozen `Kissat` leaf `SegChunks` (`Float64..Walk`, excluding `Kissat.Search`). -/
@[expose] noncomputable def vibesatArm64LeafSegs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  Full.allSegChunks.dropLast

/-- Compiled `Vibesat` tail `SegChunks` (`XorGaussWasm` + `Vibesat.Src.Search`). -/
@[expose] noncomputable def vibesatArm64TailSegs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [Tail0.cert, Tail1.cert, Tail2.cert, Tail3.cert]

/-- Full ordered `SegChunks` sequence covering `vibesatHostInlMod`. -/
@[expose] noncomputable def vibesatArm64Segs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  vibesatArm64LeafSegs ++ vibesatArm64TailSegs

/-- Flattened `CompiledChunk` list for `vibesatArm64HostCert`. -/
@[expose] noncomputable def vibesatArm64Chunks :
    List (CompiledChunk armTarget armLegalTarget [] 0) :=
  SegChunks.allChunks vibesatArm64Segs

end

private noncomputable def leafFnsArm64 : List Fn :=
  SegChunks.allFns vibesatArm64LeafSegs

private noncomputable def linkCheckBoolArm64 : Bool :=
  checkLinkList armLayout vibesatArm64HostExt vibesatArm64Chunks

open Lean Elab Command Meta in
run_cmd do
  let addEq (rawName : Name) (lhsName : Name) (rhsExpr : _root_.Lean.Expr) :
      CommandElabM Unit := do
    let ty ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEq (mkConst lhsName) rhsExpr
    let pf ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEqRefl rhsExpr
    liftCoreM <| Lean.addDecl (.thmDecl {
      name := rawName, levelParams := [], type := ty, value := pf
    })
  addEq `LeanQbe.T.Examples.Vibesat.Link.Arm64.leafFnsArm64_eq
    ``leafFnsArm64 (mkConst ``vibesatLeafInlFns)
  addEq `LeanQbe.T.Examples.Vibesat.Link.Arm64.linkCheckBoolArm64_eq
    ``linkCheckBoolArm64 (mkConst ``Bool.true)

private theorem inlineFnsPlan_nil_plan (cands fs : List Fn) :
    inlineFnsPlan [] cands fs = fs.map (fun f => (Fn.inline [] f).renorm) := by
  induction fs generalizing cands with
  | nil => rfl
  | cons f fs ih => simp [inlineFnsPlan, selectPlanCands, planFor, ih]

private theorem vibesatArm64_tail_fns_eq :
    SegChunks.allFns vibesatArm64TailSegs = vibesatTailInlFns := by
  have h1 : TailInl.inl.fns = vibesatTailInlFns := by
    rw [TailInl.inl.inl_eq]
    exact inlineFnsPlan_nil_plan [] TailInl.tailSrcFns
  rw [← h1, TailInl.inl_fns_split_eq]
  rfl

public theorem vibesatArm64_fns_eq : vibesatHostInlMod.fns = chunksFns vibesatArm64Chunks := by
  rw [vibesatHostInlMod_fns_eq, ← leafFnsArm64_eq, ← vibesatArm64_tail_fns_eq]
  rw [vibesatArm64Chunks, ← SegChunks.allFns_eq_chunksFns, vibesatArm64Segs,
    SegChunks.allFns_append]
  rfl

public theorem vibesatArm64_supportsAll :
    ∀ f ∈ vibesatHostInlMod.fns,
      Func.supportsSource armLegalTarget f.earlyOpt.body = true := by
  intro f hf
  rw [vibesatArm64_fns_eq, vibesatArm64Chunks, ← SegChunks.allFns_eq_chunksFns] at hf
  exact SegChunks.supportsAll_allFns vibesatArm64Segs f hf

public theorem vibesatArm64_linkCheck :
    checkLinkList armLayout vibesatArm64HostExt vibesatArm64Chunks = true :=
  linkCheckBoolArm64_eq

/-- Certified AAPCS64 Arm64 linked host certificate for `vibesatHostInlMod`. -/
@[expose] public noncomputable def vibesatArm64HostCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      vibesatHostInlMod vibesatArm64HostExt [] 0 2048 :=
  { chunks := vibesatArm64Chunks
    linkCheck := vibesatArm64_linkCheck
    fns_eq := vibesatArm64_fns_eq
    supportsAll := vibesatArm64_supportsAll
    maxBound_le := SegChunks.maxBound_allChunks vibesatArm64Segs }

private noncomputable def solveBytesBoundValArm64 : Nat :=
  vibesatArm64HostCert.bound "vibesat_solve_bytes"

open Lean Elab Command Meta in
run_cmd do
  let ty ← liftCoreM <| Meta.MetaM.run' <|
    Meta.mkEq (mkConst ``solveBytesBoundValArm64) (mkNatLit 1648)
  let pf ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEqRefl (mkNatLit 1648)
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := `LeanQbe.T.Examples.Vibesat.Link.Arm64.solveBytesBoundValArm64_eq
    levelParams := [], type := ty, value := pf
  })

/-- Exact AAPCS64 Arm64 frame stack bound for `vibesat_solve_bytes` (`1648` bytes). -/
public theorem vibesat_arm64_solve_bytes_bound :
    vibesatArm64HostCert.bound "vibesat_solve_bytes" = 1648 :=
  solveBytesBoundValArm64_eq

/-- AAPCS64 Arm64 `vibesat_solve_bytes` fits inside `arm64KissatAbi.maxStack` (`1648 <= 2048`). -/
public theorem vibesat_arm64_solve_bytes_bound_le :
    vibesatArm64HostCert.bound "vibesat_solve_bytes" ≤ arm64KissatAbi.maxStack := by
  have hge := arm64KissatAbi.maxStack_ge
  have hbd := vibesat_arm64_solve_bytes_bound
  omega

/-- AAPCS64 Arm64 host `FnSpec` given an external guest `FnSpec`. -/
public theorem vibesat_arm64_hostCert_solve_bytes_fnSpec
    (h : armTarget.mach.Host) (k_h : Nat)
    (hc_h : vibesatArm64HostCert.code.IsInfixAt (armTarget.mach.prog h) k_h)
    (hu : armTarget.LabelsUnique h)
    (hguest : armTarget.FnSpec h "vibesat_wasm_xorgauss"
      Vibesat.Spec.vibesatWasmExternSpec vibesatArm64GuestBound 0) :
    armTarget.Defined h "vibesat_solve_bytes" ∧
      armTarget.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_hostCert_solve_bytes_fnSpec vibesatArm64HostCert h k_h hc_h hu rfl rfl hguest

/-- AAPCS64 Arm64 linked `FnSpec` for acyclic `sccChunks` lowered from any valid Wasm guest. -/
public theorem vibesat_arm64_linked_scc_chunks_fnSpec
    {cfg : Wasm.WNormConfig} {bs : ByteArray} {wm : Wasm.WModule} {qm : Module}
    (hdec : Wasm.decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : Wasm.WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [Wasm.WValTy.i32, Wasm.WValTy.i32, Wasm.WValTy.i32],
        results := [Wasm.WValTy.i32] })
    (guestChunks : List (Chunk armTarget armLegalTarget [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = Chunk.acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hext : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk armTarget armLegalTarget [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : Wasm.lowerFn wm wf ∈ cEntry.fns)
    (hble : cEntry.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (h : armTarget.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (armTarget.mach.prog h) k_g)
    (hc_h : vibesatArm64HostCert.code.IsInfixAt (armTarget.mach.prog h) k_h)
    (hu : armTarget.LabelsUnique h) :
    armTarget.Defined h "vibesat_solve_bytes" ∧
      armTarget.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_linked_scc_chunks_fnSpec hdec haux hwf hnm hmem hty guestChunks hacyc hsub hext hcalls
    hnd hcEntry hfEntry hble (by decide) vibesatArm64HostCert h k_g k_h hc_g hc_h hu rfl rfl

/-- AAPCS64 Arm64 linked `FnSpec` from an acyclic guest `LinkedCertScc`. -/
public theorem vibesat_arm64_linked_certScc_fnSpec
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
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (h : armTarget.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (armTarget.mach.prog h) k_g)
    (hc_h : vibesatArm64HostCert.code.IsInfixAt (armTarget.mach.prog h) k_h)
    (hu : armTarget.LabelsUnique h) :
    armTarget.Defined h "vibesat_solve_bytes" ∧
      armTarget.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_linked_certScc_fnSpec hdec haux hsub hwf hnm hmem hty hfEntry guestCert hacyc hble
    (by decide) vibesatArm64HostCert h k_g k_h hc_g hc_h hu rfl rfl

/-- AAPCS64 Arm64 linked `FnSpec` from an acyclic guest `LinkedCert`. -/
public theorem vibesat_arm64_linked_fnSpec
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
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (h : armTarget.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (armTarget.mach.prog h) k_g)
    (hc_h : vibesatArm64HostCert.code.IsInfixAt (armTarget.mach.prog h) k_h)
    (hu : armTarget.LabelsUnique h) :
    armTarget.Defined h "vibesat_solve_bytes" ∧
      armTarget.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry guestCert hble
    (by decide) vibesatArm64HostCert h k_g k_h hc_g hc_h hu rfl rfl

/-- Closed AAPCS64 Arm64 host `FnSpec` combining `guestCert` and `vibesatArm64HostCert`. -/
public theorem vibesat_arm64_closed_linked_fnSpec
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
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let h := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    armTarget.Defined h "vibesat_solve_bytes" ∧
      armTarget.FnSpec h "vibesat_solve_bytes"
        (Vibesat.Proofs.Full.vibesatHostEnv "vibesat_solve_bytes"
          [i64, i64, i64, i64, i64] [i64])
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_closed_linked_fnSpec armLayout armLabelClean hdec haux hsub hacyc hext hexits hwf hnm
    hmem hty hfEntry guestCert hble (by decide) vibesatArm64HostCert hsmall hndG hokG hdisj rfl rfl

/-- End-to-end AAPCS64 Arm64 Kraken UNSAT theorem over arbitrary valid DIMACS bytes. -/
public theorem vibesat_arm64_solve_bytes_unsat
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
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop)
    (hargs : arm64KissatAbi.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : arm64KissatAbi.stackPre s ra)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      arm64KissatAbi.entryFrame s ra (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R)
      (armTarget.mach.mem s)) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    Eventually (armTarget.mach.step hh) (fun st =>
      armTarget.mach.pc st = ra ∧
        (arm64KissatAbi.retGpr (armTarget.mach.data st) = 0#64 ∨
         arm64KissatAbi.retGpr (armTarget.mach.data st) = 10#64 ∨
         arm64KissatAbi.retGpr (armTarget.mach.data st) = 20#64) ∧
        (arm64KissatAbi.retGpr (armTarget.mach.data st) = 20#64 →
          ∃ cnf, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (arm64KissatAbi.retGpr (armTarget.mach.data st) = 10#64 →
          ∃ cnf α, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        arm64KissatAbi.calleeSpOk s (armTarget.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          arm64KissatAbi.exitFrame s (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R)
          (armTarget.mach.mem (armTarget.mach.data st)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesat_solve_bytes_unsat_of_fnspec arm64KissatAbi
    (vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall)
    (vibesat_arm64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      guestCert hble hsmall hndG hokG hdisj).2
    cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre

/-- Simplified AAPCS64 Arm64 UNSAT soundness theorem matching `Kissat.unsat_correct` shape. -/
public theorem vibesat_arm64_unsat_correct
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
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop)
    (hargs : arm64KissatAbi.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : arm64KissatAbi.stackPre s ra)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      arm64KissatAbi.entryFrame s ra (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R)
      (armTarget.mach.mem s)) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    Eventually (armTarget.mach.step hh) (fun st =>
      armTarget.mach.pc st = ra ∧
        (arm64KissatAbi.retGpr (armTarget.mach.data st) = 0#64 ∨
         arm64KissatAbi.retGpr (armTarget.mach.data st) = 10#64 ∨
         arm64KissatAbi.retGpr (armTarget.mach.data st) = 20#64) ∧
        (arm64KissatAbi.retGpr (armTarget.mach.data st) = 20#64 →
          ∃ cnf, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (arm64KissatAbi.retGpr (armTarget.mach.data st) = 10#64 →
          ∃ cnf α, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesat_unsat_correct_of_fnspec arm64KissatAbi
    (vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall)
    (vibesat_arm64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      guestCert hble hsmall hndG hokG hdisj).2
    cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre

/-- Top-level AAPCS64 Arm64 UNSAT run witness theorem matching `Kissat.run_unsat` shape. -/
public theorem vibesat_arm64_run_unsat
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
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    let b := vibesatArm64HostCert.bound "vibesat_solve_bytes"
    Eventually (arm64KissatAbi.T.mach.step hh) (fun st =>
      arm64KissatAbi.T.mach.pc st = arm64KissatAbi.init.ra0 ∧
        arm64KissatAbi.T.mach.getGpr (arm64KissatAbi.T.mach.data st)
          arm64KissatAbi.init.ret0 = 20#64 ∧
        ((fun m' => Kissat.Spec.nvM6UnsatCnf.Unsat ∧
            (bytes Kissat.Spec.nvM6CnfPtr Kissat.Spec.nvM6UnsatBytes ⋆
              region Kissat.Spec.nvM6UnsatWorkPtr Kissat.Spec.m6NvWorkLen ⋆
              Std.ExtHashMap.emp) m') ⋆
          arm64KissatAbi.T.Exit arm64KissatAbi.init.sp0 b ⋆ Std.ExtHashMap.emp)
          (arm64KissatAbi.T.mach.mem (arm64KissatAbi.T.mach.data st)))
      (arm64KissatAbi.T.mach.mkState
        (arm64KissatAbi.init.initState b
          (Kissat.Spec.m6NvPayload Kissat.Spec.nvM6UnsatBytes)
          (as := [i64, i64, i64, i64, i64])
          (Kissat.Spec.nvM6CnfPtr,
           BitVec.ofNat 64 Kissat.Spec.nvM6UnsatBytes.length,
           Kissat.Spec.nvM6UnsatWorkPtr,
           BitVec.ofNat 64 Kissat.Spec.m6NvWorkLen, 16#64, ()))
        (arm64KissatAbi.T.mach.labelAddr hh "vibesat_solve_bytes")) :=
  vibesat_run_unsat_of_fnspec arm64KissatAbi
    (vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall)
    (vibesat_arm64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      guestCert hble hsmall hndG hokG hdisj).2
    vibesat_arm64_solve_bytes_bound_le

end LeanQbe.T.Examples.Vibesat.Link.Arm64
